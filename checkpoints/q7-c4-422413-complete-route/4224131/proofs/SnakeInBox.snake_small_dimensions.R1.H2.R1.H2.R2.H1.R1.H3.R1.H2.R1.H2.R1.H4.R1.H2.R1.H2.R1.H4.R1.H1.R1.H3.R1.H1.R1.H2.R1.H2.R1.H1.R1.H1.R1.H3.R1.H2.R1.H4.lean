import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 90119) (lf 1515577) (lf 127558852821190) (lf 123155772080156)) (node (lf 1253523) (lf 1441222253865304120) (lf 136355885383892) (lf 12214747190)) (node (lf 1384611) (lf 15906480269) (lf 3522863) (lf 16107044954)) (node (lf 1360121175480811558) (lf 123709622509781) (lf 3309933) (lf 1360121175480811558))) (node (node (lf 11208351879) (lf 136902151184567) (lf 136904835915945) (lf 1597603)) (node (lf 14563942553) (lf 1728707) (lf 68726792364093) (lf 12885917760)) (node (lf 100617059377319) (lf 925773) (lf 3547567) (lf 16108003440)) (node (lf 106114751783081) (lf 12765570287955624935450) (lf 3408249) (lf 106114751783081))) (node (node (lf 13624270987) (lf 12684976283) (lf 68726792478797) (lf 1335410)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 8657969249) (lf 16107724912)) (node (lf 860201) (lf 7852499029) (lf 3424599) (lf 16107061360)) (node (lf 12148170899) (lf 123709890863261) (lf 3473791) (lf 12148170899))) (node (node (lf 927837190347636870) (lf 12953559213) (lf 16175136944) (lf 131953073193006)) (node (lf 15101075617) (lf 15638143177) (lf 3490073) (lf 13825441870)) (node (lf 783720904639398026) (lf 1540282755446358086) (lf 3514795) (lf 783720904639398026)) (node (lf 9002857885867424759956) (lf 63229100089443) (lf 15369175064) (lf 9002857885867424759956)))) (node (node (node (lf 1335431) (lf 66524816023607) (lf 1908841) (lf 10469851164)) (node (lf 14429905049) (lf 106115288670369) (lf 13872528070710125199448) (lf 13087801408)) (node (lf 1482921) (lf 113813078204559) (lf 3408183) (lf 15033213024)) (node (lf 1360121175480811558) (lf 123709622509721) (lf 3441009) (lf 1360121175480811558))) (node (node (lf 13356032135) (lf 136902151184565) (lf 9150634525732254580904) (lf 737315)) (node (lf 50029725442059) (lf 1679555) (lf 14020102025498287898684) (lf 14362894422)) (node (lf 100617059360903) (lf 50033618231379) (lf 3293509) (lf 16644874360)) (node (lf 132504104607913) (lf 53332555817037) (lf 3539321) (lf 132504104607913))) (node (node (lf 7453250302387237781643) (lf 1466523) (lf 110016382146554406048989228) (lf 100067235512366)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 3187075) (lf 16644595832)) (node (lf 12416589993) (lf 16443416787) (lf 3211609) (lf 1015922)) (node (lf 7852171315) (lf 6510338127) (lf 10200834072) (lf 7852171315))) (node (node (lf 1269907) (lf 106115557138589) (lf 1666395641519816786) (lf 105565330604086)) (node (lf 123708011454617) (lf 50033081278475) (lf 3178789) (lf 15369683030)) (node (lf 7315365933) (lf 118761685926086) (lf 3424615) (lf 7315365933)) (node (lf 34638441930791) (lf 893029) (lf 10201481240) (lf 34638441930791)))) (node (node (node (lf 1597579) (lf 35737953443865) (lf 66528037642281) (lf 10469998620)) (node (lf 1499271) (lf 106115221553312) (lf 136905641238745) (lf 123158187999296)) (node (lf 1876149) (lf 13893157006) (lf 3522871) (lf 131956428636256)) (node (lf 96218744414351) (lf 136904298930377) (lf 3359091) (lf 96218744414351))) (node (node (lf 2885902347) (lf 136902151184537) (lf 58830516477995) (lf 1876131)) (node (lf 10537361555) (lf 1876169) (lf 210015311609918) (lf 15033983072)) (node (lf 6715398561535624495238) (lf 63228026183699) (lf 3408207) (lf 131956831289446)) (node (lf 1080969475564880040) (lf 68725718605901) (lf 3391869) (lf 1080969475564880040))) (node (node (lf 112161729912970) (lf 35738221977629) (lf 130307430383788) (lf 113261375242286)) (node (lf 1319055) (lf 118211393151111) (lf 3350935) (lf 13825163342)) (node (lf 25841543503883) (lf 14564368533) (lf 3473755) (lf 25841543503883)) (node (lf 12685058227) (lf 1843297) (lf 105563317338136) (lf 12685058227))) (node (node (lf 15944596496403) (lf 4362592303) (lf 2007157) (lf 117659958689846)) (node (lf 352291) (lf 1679437) (lf 3162411) (lf 14362230870)) (node (lf 15906218155) (lf 66526963769431) (lf 3211625) (lf 15906218155)) (node (lf 1396146674501828646) (lf 1941733) (lf 95667980976156) (lf 1396146674501828646)))) (node (node (node (lf 1105927) (lf 106115288719541) (lf 136905372803303) (lf 12215148598)) (node (lf 963870386017157254) (lf 680003) (lf 136905573990584) (lf 12885770304)) (node (lf 56628540153895) (lf 794703) (lf 3408193) (lf 15435874405)) (node (lf 96768768655502) (lf 9150562459341049888920) (lf 3277173) (lf 96768768655502))) (node (node (lf 11476770955) (lf 9150418326558640242840) (lf 1630361895557480490) (lf 1335402)) (node (lf 10478164998020038606868) (lf 1026937276964864194) (lf 8658067521) (lf 15436636262)) (node (lf 1384489) (lf 117661905731730) (lf 3539279) (lf 16107044970)) (node (lf 63225610002451) (lf 68725987057693) (lf 3359103) (lf 63225610002451))) (node (node (lf 11745222791) (lf 68723839311901) (lf 132507057856689) (lf 11677769774)) (node (lf 12953329821) (lf 8486430125394151096454) (lf 3547567) (lf 13825294414)) (node (lf 11745468587) (lf 1761367) (lf 3375457) (lf 11745468587)) (node (lf 12416622741) (lf 123709823844512) (lf 117657945423896) (lf 12416622741))) (node (node (lf 99516339658901) (lf 11806492703664705601592) (lf 68727329415253) (lf 15369420854)) (node (lf 1400995) (lf 14832738507) (lf 3408175) (lf 827482)) (node (lf 15906349229) (lf 53332287332377) (lf 3391851) (lf 15906349229)) (node (lf 12416639155) (lf 1612345848116297766) (lf 13087506460) (lf 12416639155))))) (node (node (node (node (lf 9518817198302440800262) (lf 66524279136309) (lf 127558852821158) (lf 10469810204)) (node (lf 1253511) (lf 106115557171377) (lf 134705476960436) (lf 136351656640566)) (node (lf 1417379) (lf 1062970472097464460) (lf 3277107) (lf 933978)) (node (lf 166029410254886) (lf 136903762043093) (lf 3285391) (lf 166029410254886))) (node (node (lf 13355835527) (lf 136901614297257) (lf 136905372803273) (lf 13825761358)) (node (lf 972878685320454292) (lf 1859779) (lf 14020102025498824900700) (lf 13825065027)) (node (lf 127005338443943) (lf 925793) (lf 3178821) (lf 933989)) (node (lf 132503030849705) (lf 12765570287405265141786) (lf 3424633) (lf 132503030849705))) (node (node (lf 11476885643) (lf 1548459) (lf 68726792478765) (lf 16644333688)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 8657969217) (lf 933955)) (node (lf 11879653543) (lf 7852433429) (lf 3473751) (lf 136355548954736)) (node (lf 12282388627) (lf 121510263619740) (lf 3506559) (lf 12282388627))) (node (node (lf 1204243) (lf 12953559197) (lf 132506990739632) (lf 11677876270)) (node (lf 106113677893785) (lf 1663051) (lf 3522841) (lf 14362034262)) (node (lf 1417261) (lf 14564384979) (lf 3539297) (lf 1417261)) (node (lf 1499191) (lf 125359560868002) (lf 126454038577176) (lf 1499191)))) (node (node (node (lf 1597575) (lf 66524279136297) (lf 66528037642343) (lf 131951865233436)) (node (lf 1499283) (lf 106115490054320) (lf 13872528070710125199416) (lf 113262583201856)) (node (lf 1876137) (lf 13893189830) (lf 3424567) (lf 15369764960)) (node (lf 97318524510375) (lf 136903762043081) (lf 3457393) (lf 97318524510375))) (node (node (lf 204807) (lf 136901614280857) (lf 9150666052578913616040) (lf 1335386)) (node (lf 10537361555) (lf 1745091) (lf 1056863) (lf 737347)) (node (lf 127005875364007) (lf 63228026200147) (lf 3342661) (lf 1015909)) (node (lf 864788446912544936) (lf 68725987057755) (lf 3187075) (lf 864788446912544936))) (node (node (lf 95118293049483) (lf 1400987) (lf 132507057627309) (lf 105564793733166)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 3260675) (lf 1015875)) (node (lf 15637815465) (lf 14295916693) (lf 3359067) (lf 16644014200)) (node (lf 4094107701) (lf 6376087639) (lf 10939990040) (lf 4094107701))) (node (node (lf 1466515) (lf 106115557073053) (lf 1666395641519816754) (lf 12214362166)) (node (lf 1008911880453062808) (lf 113813212455051) (lf 3260709) (lf 126458199326806)) (node (lf 1351139265865949226) (lf 1777753) (lf 3457383) (lf 1351139265865949226)) (node (lf 34638307680295) (lf 958565) (lf 136349643374616) (lf 34638307680295)))) (node (node (node (lf 1335443) (lf 66524816023593) (lf 13282160193960349040680) (lf 11677319203)) (node (lf 1761415) (lf 869298094524989600) (lf 136904835801273) (lf 12885729344)) (node (lf 1026919682631073954) (lf 113813011087502) (lf 3162431) (lf 15033319520)) (node (lf 792729753094504590) (lf 123709622395033) (lf 3391859) (lf 792729753094504590))) (node (node (lf 5033517067) (lf 136901614182553) (lf 1630362445917470794) (lf 15435874339)) (node (lf 10537361547) (lf 1745101) (lf 8658067577) (lf 1597541)) (node (lf 8486285992611741450374) (lf 117661972979906) (lf 3440975) (lf 15435972710)) (node (lf 1080969475564863656) (lf 68725718605853) (lf 3416479) (lf 1080969475564863656))) (node (node (lf 11745222795) (lf 68723839311925) (lf 1974385) (lf 117659421818926)) (node (lf 1269903) (lf 127007486173319) (lf 3449251) (lf 123159127523406)) (node (lf 58827026571307) (lf 16443482325) (lf 3490139) (lf 58827026571307)) (node (lf 12148170901) (lf 12987084341976450695256) (lf 10201096216) (lf 12148170901))) (node (node (lf 29139004497941) (lf 4228309039) (lf 68727597867123) (lf 12214550582)) (node (lf 417827) (lf 630859) (lf 3244331) (lf 136353804124246)) (node (lf 12685025453) (lf 53332287348761) (lf 3309929) (lf 12685025453)) (node (lf 1396149973103861798) (lf 2007269) (lf 100066027552796) (lf 1396149973103861798)))) (node (node (node (lf 319495) (lf 136901614297269) (lf 132506789404873) (lf 12885426211)) (node (lf 1253401) (lf 811075) (lf 136904768684216) (lf 131954281152576)) (node (lf 30239724199943) (lf 925775) (lf 3440961) (lf 15436914790)) (node (lf 96218677297294) (lf 9150593986187708924056) (lf 3309941) (lf 96218677297294))) (node (node (lf 13624254603) (lf 9150449853405433495704) (lf 1941613) (lf 16107044899)) (node (lf 1279072875734867988) (lf 1630279) (lf 8658034801) (lf 868419)) (node (lf 3825541159) (lf 6241820755) (lf 3211601) (lf 933994)) (node (lf 11289650596080848748562) (lf 68725718556701) (lf 3383707) (lf 11289650596080848748562))) (node (node (lf 13892706439) (lf 68723570810909) (lf 16175169768) (lf 15369355310)) (node (lf 15100813469) (lf 8486466154191170060422) (lf 3383707) (lf 131955220676686)) (node (lf 96218878664843) (lf 12617996333166656897094) (lf 3408225) (lf 96218878664843)) (node (lf 16443187381) (lf 123709823844512) (lf 10201284632) (lf 16443187381))) (node (node (lf 954848893111279762) (lf 11806492703664705601592) (lf 68727329415221) (lf 126456051843126)) (node (lf 1466531) (lf 15906480331) (lf 3440943) (lf 1876058)) (node (lf 8707709976289488486540) (lf 66526426865689) (lf 3441003) (lf 8707709976289488486540)) (node (lf 12416639143) (lf 1612345848116068390) (lf 113260167282716) (lf 12416639143))))) (node (node (node (node (lf 1138823) (lf 35737953558569) (lf 127558852591782) (lf 15369207836)) (node (lf 1499289) (lf 106115557171361) (lf 2039929) (lf 12214829110)) (node (lf 1482915) (lf 1695823) (lf 3326259) (lf 16643981402)) (node (lf 166030416928810) (lf 123709622509769) (lf 3375473) (lf 166030416928810))) (node (node (lf 1368199) (lf 136901614297241) (lf 136905372803241) (lf 14362001443)) (node (lf 1269787) (lf 1459221260487196738) (lf 14020102025498824900668) (lf 13826023502)) (node (lf 100616656707719) (lf 1513271053890732108) (lf 3195205) (lf 1876082)) (node (lf 132504104607919) (lf 1810525) (lf 3449251) (lf 132504104607919))) (node (node (lf 13624369291) (lf 1548443) (lf 68727060930637) (lf 1015843)) (node (lf 8117414157133615939732) (lf 12027664488512300269574) (lf 8657838145) (lf 1597554)) (node (lf 12416524455) (lf 14564368595) (lf 3490135) (lf 16107143280)) (node (lf 819754100241744018) (lf 6510338139) (lf 3539327) (lf 819754100241744018))) (node (node (lf 3422724115) (lf 12685058205) (lf 64329148555347) (lf 136351119769646)) (node (lf 123705863938201) (lf 50033081294923) (lf 3391773) (lf 123159664394326)) (node (lf 4094009387) (lf 14564384967) (lf 3359079) (lf 4094009387)) (node (lf 34638441930803) (lf 827491) (lf 10201415704) (lf 34638441930803)))) (node (node (node (lf 1204363) (lf 66524279136281) (lf 62129454243881) (lf 10469916700)) (node (lf 1761427) (lf 106115490054304) (lf 13872528070710125068344) (lf 117660629778496)) (node (lf 1482925) (lf 113813011087502) (lf 3473719) (lf 126458870415456)) (node (lf 97318524510351) (lf 136904298930389) (lf 3482023) (lf 97318524510351))) (node (node (lf 335897) (lf 106115288604825) (lf 59930565173323) (lf 15033720928)) (node (lf 10537361547) (lf 1679561) (lf 1056831) (lf 1597530)) (node (lf 127005338427527) (lf 63228026216531) (lf 3211591) (lf 1876092)) (node (lf 1080961229026328744) (lf 53332555816989) (lf 3219847) (lf 1080961229026328744))) (node (node (lf 94568470126730) (lf 103366039781530) (lf 131957302001868) (lf 11677491246)) (node (lf 1319067) (lf 127008023060679) (lf 3285391) (lf 1597564)) (node (lf 15637881001) (lf 14832836821) (lf 3391835) (lf 15637881001)) (node (lf 7852236853) (lf 6376087631) (lf 95667712540696) (lf 7852236853))) (node (node (lf 1728659) (lf 864795044384964764) (lf 1666395641519685682) (lf 13087719478)) (node (lf 1335331) (lf 113263389532354) (lf 3309861) (lf 14362165334)) (node (lf 11879686315) (lf 66526426882133) (lf 3506535) (lf 11879686315)) (node (lf 11437260579666835947558) (lf 1876195) (lf 10201563160) (lf 11437260579666835947558)))) (node (node (node (lf 1597587) (lf 66524816023577) (lf 13282196222757368004648) (lf 11678277678)) (node (lf 1761463) (lf 581699) (lf 136905574121688) (lf 15369502784)) (node (lf 1368103) (lf 6510207053) (lf 3350935) (lf 136354475212896)) (node (lf 96768768688294) (lf 136904298930329) (lf 3424627) (lf 96768768688294))) (node (node (lf 9597722763) (lf 7084382990303170461848) (lf 1630362445917470762) (lf 15436374118)) (node (lf 1269907) (lf 1876173) (lf 8658067569) (lf 1876163)) (node (lf 8486322021408760414342) (lf 963886882651390098) (lf 3457359) (lf 136354877866086)) (node (lf 1466419) (lf 68725987057749) (lf 3441021) (lf 1466419))) (node (node (lf 13892706443) (lf 35738221912093) (lf 7584194665) (lf 11677679662)) (node (lf 10738679950) (lf 127008023044231) (lf 3482023) (lf 15369617486)) (node (lf 58827026554891) (lf 14832803989) (lf 3539291) (lf 58827026554891)) (node (lf 16443154611) (lf 123709890961569) (lf 13087473688) (lf 16443154611))) (node (node (lf 46731190542357) (lf 1432179870104207406) (lf 66528306159701) (lf 123157516910646)) (node (lf 811043) (lf 893005) (lf 3391789) (lf 14362312790)) (node (lf 11879686285) (lf 66526426882073) (lf 3342697) (lf 11879686285)) (node (lf 1396149973036711974) (lf 1892455) (lf 105563585773596) (lf 1396149973036711974)))) (node (node (node (lf 4765048839) (lf 106115288719529) (lf 132506789404841) (lf 12886237248)) (node (lf 1261056277933662228) (lf 1630403) (lf 68727329366109) (lf 12885835840)) (node (lf 56628540203047) (lf 7584096333) (lf 3473729) (lf 1876074)) (node (lf 106114751783085) (lf 12765570287955625001034) (lf 3252619) (lf 106114751783085))) (node (node (lf 10403045515) (lf 9150449853405299277976) (lf 68727060930667) (lf 16107462768)) (node (lf 103914654638221) (lf 56630687948871) (lf 8658034785) (lf 1597546)) (node (lf 7046766631) (lf 5704933397) (lf 3359063) (lf 16643981418)) (node (lf 11289920812058490978322) (lf 68725718491165) (lf 3408255) (lf 11289920812058490978322))) (node (node (lf 113811198697607) (lf 68723570745373) (lf 132506990739632) (lf 126455514972206)) (node (lf 12953329817) (lf 14564270279) (lf 3375385) (lf 13825359950)) (node (lf 11611234443) (lf 1540282755513507922) (lf 3440993) (lf 11611234443)) (node (lf 12685058197) (lf 15101296800) (lf 123155503644696) (lf 12685058197))) (node (node (lf 954862087250813074) (lf 1441222253865320508) (lf 112434528969722038816768052) (lf 12214681654)) (node (lf 1859747) (lf 15906611405) (lf 3457327) (lf 15435874394)) (node (lf 1433647) (lf 66526963769369) (lf 3457387) (lf 1433647)) (node (lf 12282388647) (lf 1612345298024710182) (lf 117658213859356) (lf 12282388647))))) (node (node (node (node (lf 1204359) (lf 35737953558553) (lf 127008761233574) (lf 126454307012636)) (node (lf 1761433) (lf 106115557105825) (lf 66528306077785) (lf 12885450816)) (node (lf 1417385) (lf 1504253957890457670) (lf 3359031) (lf 1015898)) (node (lf 166030416928806) (lf 136904298930391) (lf 3408241) (lf 166030416928806))) (node (node (lf 1630343) (lf 106115288703129) (lf 8855486620552901755048) (lf 14362632278)) (node (lf 50029725442067) (lf 1646787) (lf 14020102025498824769596) (lf 14362001475)) (node (lf 127005875314855) (lf 1728595) (lf 3227973) (lf 16643981413)) (node (lf 132504104607917) (lf 53332555817045) (lf 3506553) (lf 132504104607917))) (node (node (lf 13624500363) (lf 1466539) (lf 68727060930605) (lf 1335420)) (node (lf 8117414157133615939724) (lf 12027736550504384708614) (lf 3162371) (lf 16643981379)) (node (lf 15637749927) (lf 14832804051) (lf 3539287) (lf 16643981426)) (node (lf 1482805) (lf 6510338135) (lf 85772107743256) (lf 1482805))) (node (node (lf 1220755) (lf 12684992669) (lf 64329148424243) (lf 11677958190)) (node (lf 123708011454621) (lf 58829979639883) (lf 3522845) (lf 14362124374)) (node (lf 7315234859) (lf 14430134471) (lf 3408231) (lf 7315234859)) (node (lf 31339772796967) (lf 860261) (lf 131951596797976) (lf 31339772796967)))) (node (node (node (lf 1335435) (lf 35737953542169) (lf 66527500754985) (lf 136349911810076)) (node (lf 14429905043) (lf 106115489988768) (lf 13872528070709319761976) (lf 12885639232)) (node (lf 1876141) (lf 13893189774) (lf 3506487) (lf 15033253984)) (node (lf 97318524477583) (lf 123709622493337) (lf 3539313) (lf 97318524477583))) (node (node (lf 1138699) (lf 136902151184553) (lf 59930565173291) (lf 1335397)) (node (lf 1286299) (lf 1745097) (lf 778303) (lf 15033172035)) (node (lf 127005875298439) (lf 50033618214931) (lf 3359055) (lf 15435907174)) (node (lf 1080969475564880044) (lf 68725718605909) (lf 3375485) (lf 1080969475564880044))) (node (node (lf 112160656171146) (lf 1548349) (lf 131957302001836) (lf 13087653934)) (node (lf 10805797007) (lf 127008023109831) (lf 3326211) (lf 117661569302606)) (node (lf 1400875) (lf 16443449557) (lf 3440987) (lf 1400875)) (node (lf 12416622771) (lf 6376054863) (lf 100065759117336) (lf 12416622771))) (node (node (lf 14161436819) (lf 4362592311) (lf 1666395090623021106) (lf 113261912113206)) (node (lf 319523) (lf 112163810721930) (lf 3326245) (lf 131955757547606)) (node (lf 12684992683) (lf 48934106603545) (lf 3539303) (lf 12684992683)) (node (lf 1396149973103861810) (lf 1908965) (lf 10940022812) (lf 1396149973103861810)))) (node (node (node (lf 873787397950750854) (lf 66524279021593) (lf 13282196226605860028456) (lf 12214255651)) (node (lf 14429905031) (lf 614467) (lf 136905574121656) (lf 126456722931776)) (node (lf 30239724216359) (lf 7584096335) (lf 3375425) (lf 15033401440)) (node (lf 96768768688270) (lf 8265118743802991411352) (lf 3506547) (lf 96768768688270))) (node (node (lf 10403029131) (lf 9150449853405433594008) (lf 1630362445917274154) (lf 868387)) (node (lf 1269899) (lf 1876181) (lf 8658067553) (lf 15435874371)) (node (lf 8486322024707295297670) (lf 116562394103954) (lf 3490127) (lf 15436054630)) (node (lf 63225610018867) (lf 68725987057741) (lf 3539325) (lf 63225610018867))) (node (node (lf 113811198697611) (lf 68723839311917) (lf 1657395039200706664) (lf 123156980039726)) (node (lf 10805813401) (lf 7896134315035445444742) (lf 3514795) (lf 126457662455886)) (node (lf 10994466657705893576714) (lf 16443416725) (lf 3318163) (lf 10994466657705893576714)) (node (lf 12685090997) (lf 15101296856) (lf 113259898847256) (lf 12685090997))) (node (node (lf 99516339626131) (lf 1581121) (lf 66528306159669) (lf 12214640694)) (node (lf 1368227) (lf 7315628109) (lf 3359023) (lf 15033172058)) (node (lf 15906250925) (lf 66526963769429) (lf 3359083) (lf 15906250925)) (node (lf 101717107957927) (lf 1612345848116297798) (lf 10469531676) (lf 101717107957927)))) (node (node (node (lf 1171591) (lf 106115288719513) (lf 136904835915977) (lf 1597475)) (node (lf 12416458905) (lf 1663171) (lf 68727329366077) (lf 136352327729216)) (node (lf 56628540137479) (lf 794701) (lf 3522881) (lf 16107044965)) (node (lf 132503030849709) (lf 12765570287955625000986) (lf 3375481) (lf 132503030849709))) (node (node (lf 11476787339) (lf 1548467) (lf 62129722712109) (lf 933923)) (node (lf 121508719730837) (lf 47834057990151) (lf 8658034753) (lf 16107044931)) (node (lf 7046897705) (lf 7852466261) (lf 3408215) (lf 1015914)) (node (lf 12282405043) (lf 123709890928797) (lf 3441023) (lf 12282405043))) (node (node (lf 13892968591) (lf 12953559221) (lf 16175169712) (lf 11677810734)) (node (lf 15100813465) (lf 15638012103) (lf 3424537) (lf 136353267253326)) (node (lf 11745452171) (lf 1540282755513507910) (lf 3490145) (lf 11745452171)) (node (lf 16443220149) (lf 15101264032) (lf 10201374744) (lf 16443220149))) (node (node (lf 954862087519248530) (lf 1441222253865320504) (lf 136905641074869) (lf 131953610063926)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 3506479) (lf 868442)) (node (lf 1360121175480811558) (lf 12691900403601495457816) (lf 3506539) (lf 1360121175480811558)) (node (lf 101167352135846) (lf 128108608413863) (lf 10469720092) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x145c2b2c5bb0ac9 0x1d3e2d284fa8e9b 0xfc18747518ad2 0x1c3420587148ea7) (w 0x1d5e1be85e28eab 0x179a3acc5bb0a2d 0x1d6e3a1871106fa 0x1c3228fc4d90a3d)) (q (w 0x168a3abc7350eae 0x1d7e28d875d8b4a 0x16223b0c27f0916 0xc422c4c5a30b4a) (w 0x16ec27b4763803e 0x9c4137864889ef 0x1d9e2d2855c8ecb 0x102c24447698b46))) (q (q (w 0x136c2dc84b08ed7 0x1dbe2dd859e8edb 0x15643b8c5bb0b71 0xc8c39847738962) (w 0x1dde26a856a8eeb 0x1dc42cf477987fa 0x1dee3b584b10ee3 0xc2a3b7c76f0a0d)) (q (w 0xb3c185477d8576 0x1e060a3842a8eff 0xb4415c82eb002d 0x10418847838592) (w 0x1e1e19187388f0b 0x169a3c4c2eb0571 0xf418744d789ae 0x1e3608e81808f17)))) (q (q (q (w 0x1e3e3a183230e29 0x1e4638083ad0c15 0xc4a3c9c5c30961 0xaec18847958576) (w 0x1e66191869a8f2f 0x1e6e1e283c70dc5 0x1e6c37283cb0ded 0xb7c1ff84288f37)) (q (w 0x1e7e175830a8f3b 0x102c247858908ad 0xf722c4c4b3087a 0x4ac20147a181d2) (w 0x1e9613186a08f47 0x156a3d3c39307bd 0x3523d4c5b10b66 0x189c00b47ab80be))) (q (q (w 0x17c33747ad8d52 0x14c00b47af8c92 0x192433686190f63 0x1b343d886668f67) (w 0x136c2d747b18c8e 0x157e2b0855e8f6b 0xa423dbc58d0a69 0x158429b47b98352)) (q (w 0x1eee269850a8a6f 0x1ef62d885b30a31 0x16ec2a547bf84fa 0x1c5a3e1c5590f83) (w 0x18ac00b47c58972 0x2c4059862b8d5a 0x1c1c1e586f48f8f 0x191c36680168f93))))) (q (q (q (q (w 0x1a2430e80168f97 0x18b435880168f9b 0xa94268852a8c5b 0x16fc25847cf89de) (w 0x195402f86d08b7f 0xf341e786e28fa3 0x18ac02a86d08fa7 0x1f5e26a84fc8fab)) (q (w 0x1f6631680550da5 0x189c3678055002d 0x1f6e3ec83c70d52 0x1f6c1e483cf0dc9) (w 0x37406a8081010e 0x19c41e586728fb7 0x1ba41e586fa8fbb 0x18c631880168fbf))) (q (q (w 0x1f8638583c50df5 0x1f8e38b83c50e0d 0x7ca3f2c5bb0a0d 0x135c246476f8ede) (w 0x1d7e3af848c89af 0x1f9e0f987e50a2d 0x14f23f4c5a50a81 0x1fae2cf853d8b76)) (q (w 0x1fb63368619002d 0x13f43f7c58d0b81 0x140227ec1870962 0x14060c384d989b2) (w 0x135c2a247f18a8e 0x1fce0ce828e89af 0x1a3433882090de5 0x19c41b886828feb)))) (q (q (q (w 0x14f42ac47f78cea 0x1fee2d985b08ff3 0x19d434882090e29 0x97c0d081128ffb) (w 0x5cc37486270ca6 0x2dc02a80d48fff 0x199c0ce81129003 0x65a401c72d0c8e)) (q (w 0x1334281480580be 0x199a266c4eb037a 0x44a401c8030342 0xa92313c6e90c4e) (w 0x191c08948078a46 0x9cc40146478e5a 0x134427748098d0a 0x14c06a44d181fe))) (q (q (w 0x9cc05b864b09df 0x202e04086690f9a 0x18aa406c0810f99 0x5a407c62d078a) (w 0x186633686190102 0x204632b815f0c59 0x1942409c0550f99 0x18aa40ac05500a6)) (q (w 0x1a2a40bc0b7016a 0x9cc32548139026 0x1a2c334805f1033 0x9c413787ae9037) (w 0x9bc3f6481b9036 0x207605b80b50f9a 0x207e348826f0ce9 0x14ba410c1a50515)))))) (q (q (q (q (q (w 0x16cc2a6452f8b76 0x1a7a411c53f0a9b 0xc42412c4b90966 0x6943a24827859e) (w 0x106437548298cce 0x12cc38a482b8dde 0x1ddc2a1482d896e 0x142a418c3fb105f)) (q (w 0x20ce0c3874f8e9e 0x20d62f684b50bcd 0x7741aa80bf00fd 0x2fe14e82da80ff) (w 0xc2c14f82f90571 0x19c03f483787ba 0x20e62d2853280ff 0x66a41dc2eb061d))) (q (q (w 0xb6c023883d8256 0x20fe02b8311061e 0x2106399832d0df9 0x12c413e87590b71) (w 0x66a3acc2590b73 0xcb434e484382be 0x96433348458d1e 0x96439f48478be2)) (q (w 0xa8c20348498c12 0x5c40ca484b853a 0x5a426c19f08be 0x5a30ac6150c9e) (w 0x1c3a311c6a50c46 0x57c0cb484f87c2 0x3dc099485180ae 0x4840d081988267)))) (q (q (q (w 0x170e2b085c290a7 0x21561f783f3092d 0x162a42bc2e108c1 0xdc4332458b89aa) (w 0xecc37b48598ca6 0x15da42dc6010e2e 0xb4c18845778b76 0x217e204846090bb)) (q (w 0x42411b4861891e 0x43411c42378476 0x16942ca423b820e 0x12bc255827e8b2b) (w 0x16ee2dd859090c7 0x1182432c43b08bd 0xb441884867829a 0x21ae0a481aa90d3))) (q (q (w 0x21b614e829f0615 0x21be25387bd04f5 0x21c62c985b30a11 0x123a2c8c7b50b21) (w 0x134c2da47b58b3e 0x5a2d1c5a3094e 0x1142439c093011a 0x9c188487587e2)) (q (w 0x21e63fd85a090ef 0x1e5243dc48b0946 0x1d3c0f6479585c6 0x1bda43ec1890e9f) (w 0x131a43fc6d3079a 0xc27488818b56 0x54c0aa888381fe 0x20ce41981ec910b))))) (q (q (q (q (w 0x167a2c9c5b30b25 0x10ec22d48878b76 0x1f6c10685dc9113 0x1f6e0f187150ffa) (w 0x61a445c24f0949 0x131c001488d895e 0x69423044c78992 0x223e01483108993)) (q (w 0x218a448c47308d9 0x224e28384db0a2e 0x17aa44ac7bf094d 0x192a44bc2070412) (w 0x1b4244cc6490412 0x21fe43f83c50792 0xff244dc05f061d 0xee4251489d823a))) (q (q (w 0x228626a850c913f 0x1ff410680dd0bb9 0x1c42451c71503c6 0xc8c36d48a58636) (w 0x22a63b4848e914f 0x1b22455c40b091d 0x1b4a456c6890412 0xb2418548af914e)) (q (w 0x15f62c6857c9163 0x22ce0b78173032d 0x15aa45ac143032d 0x16cc2bc48a19142) (w 0x83406e85d88af3 0xa2a45bc1e30fea 0xc8c3a048b9843a 0x1c341e286fc9177)))) (q (q (q (w 0x1c3c1e286fe917b 0x1d3e08e874e917f 0x1b82460c40907ed 0x17c30a48c388e6) (w 0xdd424748c580b6 0x22ae25588aa918f 0x1a6a464c43d0951 0xf2c34748cb88b6)) (q (w 0x83434f48cd8d1a 0x1a2c1e6868e919f 0x234e1a383d691a3 0x1a6a46ac0951199) (w 0x16942b448d78636 0x1dbe3b7848a91b3 0x4da46dc34d0571 0xc3c3bf889b00b6))) (q (q (w 0x187434783cd0d16 0x204a46ec8d5119a 0x21ca409c68b00b6 0x18743448197008e) (w 0x4d40a188dd119a 0x233430e82cf026e 0x237e468802911aa 0x237446f830911a1)) (q (w 0x51c1f1840091bb 0xf34345805f0262 0x237446a86950d1e 0x234246fc6890c3a) (w 0x187446f813700be 0xc4434548d591aa 0x235446e868f079a 0x237e08681b291ab))))))) (q (q (q (q (q (q (w 0x115a46ec8dd0621 0x23860c083f9085e 0x234446a802111b9 0x117c0a5842891a3) (w 0xe1415c48d588b6 0x36c1ee48dd8702 0x23961c882b891c7 0xae2465c43b1195)) (q (w 0x102c46548e7868e 0x16bc24584a30812 0x120a465c4ab0b3e 0x23a624a849b03b6) (w 0x1a62475c4730d39 0xdd424648ed87c2 0x6ba478c47311df 0x1a5a0d7c1b1020e))) (q (q (w 0x126434f41b191da 0xf141eb869091db 0x136c47588ca91e7 0x12bc10681f30a0e) (w 0x22840f948cb823a 0x102410088a187f6 0x232c34f84950932 0x66c1a9864b023a)) (q (w 0x12bc18780470f06 0x174404a866911a2 0x23440983a5010e 0x1a5c15d861d10e6) (w 0xf3434586a1059e 0x1a3c47986890d2a 0x102423884948f07 0x16142d784570946)))) (q (q (q (w 0x102424d48cb8956 0x13ec2b588e091a3 0x136c26984d50b0a 0x7cc283850b0a1a) (w 0x12bc255820d0816 0x1e0c18844d3823a 0x2341e688130d16 0xbac18644d58d1e)) (q (w 0x1a5426a836511ba 0x21cc1e286910d16 0xf34409861d0d12 0x109a26ac68f011a) (w 0x141e24a8499029a 0x10da285c14b0935 0x1354466461d8afa 0x1e0e14e830a89ab))) (q (q (w 0x1eb2439c05f0625 0x4ca466c62b0796 0x172c00b48e1828a 0xe1c1ef45cb8baa) (w 0x1b541e686fa91d7 0xa440eb828e91e7 0x42408681ad11eb 0x136c2d784a891ef)) (q (w 0xc440852289b7 0x1c40158523854a 0x1c12440c09d00ea 0x5a47cc6df079a) (w 0xf3431141018202 0x52411c48fb8c56 0x23a247ec28f051a 0x19ba47fc49507e6))))) (q (q (q (q (w 0x176a480c673079a 0xf72481c5d7079a 0xe641ef490581c2 0x1b3a483c2ad0566) (w 0x24263e986d10796 0x352485c409092d 0xc84440490d80d2 0x1f3e3e780fe921f)) (q (w 0x244614881730519 0x244e32883cf0ca5 0x1c0437f84d30e09 0x134e32a85db0dfa) (w 0x245637583cb0df9 0x245e32983cb0ca9 0x24662ec83cb0bb5 0x12ac21e83b30951))) (q (q (w 0x1bbc1e587009237 0x19441e48656923b 0x12dc26286a08793 0x248616e82d6923f) (w 0x1982491c0450625 0x249e32889258636 0x24a624a814d0931 0x1232266c4cd01fd)) (q (w 0x11cc3b8c4b10ee2 0x1dce3b983d29257 0xe74496c54d0b79 0x12dc1d5892f8962) (w 0xba42914931878a 0x96413d42e585ca 0x1d7c13d42e98972 0xbf4228475f897e)))) (q (q (q (w 0xe7426d854a88a3 0x152e0d4845c89b7 0x1182499c43d0865 0x38c14649358832) (w 0xcbc1948522926f 0xe4c1c782b8865f 0x24e610a827e8727 0x1142472c38d11c9)) (q (w 0x24ee230845b02ee 0x66a49ec3ab0741 0x1143c548b5916a 0x1f0e3e183d28f17) (w 0x15842cb493f873e 0xc1a4a0c55308d2 0x250e2a085a50a66 0xf4a4a2c3190cad))) (q (q (w 0x19822a0c5410ece 0x10742014767862e 0x14ac1524947824e 0x25261be83d28a57) (w 0x4ca4a5c3190ca1 0x170c2a2494d8286 0x156c1e945c38962 0x12c24a7c5b10b66)) (q (w 0xee43b949518b7a 0x25561d5866692a7 0x1dca4abc9450ca1 0x16cc2de49598756) (w 0x16f625885b18b62 0x1fbc2b5495b8946 0x15842a2456b8962 0x12c42d884a88a8b)))))) (q (q (q (q (q (w 0x1fbe1a983d68b63 0xc1a4aec0df07bd 0x14d62e0858d0a6a 0x14422c6c51f05d1) (w 0x7bc2e285118a42 0x2586106895f8962 0xc2a4b1c02706d1 0x122a4b2c30f0046)) (q (w 0x53414849678402 0x25ae0d4846112d3 0xf5a4b6c0e90519 0x14d4258496f86d6) (w 0x258c16c83688a6b 0x25ce1b5836892e3 0x259416d49758576 0xe1c1eb42db8616))) (q (q (w 0x7fc012813292ef 0x25ee18d865092f3 0x25f633083230cad 0x192a4bfc2fd07ad) (w 0x102c1fb498181c2 0x15743f4835c9307 0x100c0a2849a930b 0x49c20149878842)) (q (w 0x149c15249898842 0x1f0e3e1839c8a4f 0x1004201802905ad 0x263616984069317) (w 0x1e062008781080d 0x17324c7c4190929 0x192444c820d01d2 0x2646110864a9133)))) (q (q (q (w 0xf0407088470c95 0x109a4c9c3d707be 0x2241cd4995828e 0x14a4152439b86d2) (w 0x265e10a85cc8a53 0x105a4ccc0e107bd 0x4f61fb83fd027a 0x116a4cdc38712e1)) (q (w 0x154a4cec3f70812 0x1dec33045538ac2 0xe044b8499f8cba 0xe0632783c91226) (w 0x19821e4c0950ec9 0x15a2489c65d1306 0xdac1ef45699072 0x12c4496839e9073))) (q (q (w 0xf741a683de925b 0x268e16783689343 0xfe24d2c41908b5 0x15341ce49a7822a) (w 0x26ae10a875e9353 0x4c24d6c20704fd 0x3dc09b413181ee 0x12061f98480826f)) (q (w 0x120a19ac2a10669 0x3f41f1448387e6 0xb5e14e82d687c7 0xcda0e2c0fb0389) (w 0x3e40b043378542 0xcce150833282c3 0x4d219cc2a10671 0xfbc3ce413581ee))))) (q (q (q (q (w 0xb6614e82d88f3b 0xbb2177c29f05dd 0xfbc21342ed853e 0x10ae1f7842a884f) (w 0x113a226c3f10899 0xfbc214444f87e2 0x231602a88c48853 0x1daa490c29d1241)) (q (w 0xf9c209476b8976 0xb1e14a82c68827 0x105a20ac3e70829 0xfac23e441787ce) (w 0x6f607981bc88fb 0x11220ddc0f30375 0x3c40ab444987d2 0xb1614a82c482af))) (q (q (w 0x1bca49ec3c51279 0x4441f48b7916e 0x22160788884907f 0x2562172c29705c9) (w 0xa641974959878a 0x24fe1e2893e865f 0x1d6241bc2ad106d 0x133c00147598972)) (q (w 0xe2658002899f 0x3fa265c4e901fd 0x13b407f44e989d6 0x5ae27a816a81ff) (w 0xa9213ac51304e9 0x171425842a58a4a 0x12c62e084b089d7 0x5aa272c5b309c9)))) (q (q (q (w 0x169426f416b8b66 0x13862b084e089bf 0x139a271c52109c5 0x16ac27844e78a42) (w 0x9d62d5827489db 0x149a152c5ad0549 0x160c00144f18b3a 0x13a62c184e88007)) (q (w 0x141227ac5570a51 0x145426745058a2a 0x3de07b8016899f 0x5a082c105002d) (w 0x3b400b40fd81fa 0x3e607c801681db 0x5a07dc0fb002d 0x18bc00b41038206))) (q (q (w 0x145631a80168a27 0x5a290c641002d 0x17bc00b45258c7a 0x14a632180168a4f) (w 0x44a00bc639002d 0x3c08940098012 0x4e0098112801f 0x18c2089c6210225)) (q (w 0xfb41f145578d6a 0x15860a3879c87c7 0x3b207ec2a301f9 0x1acc28940ed8c3e) (w 0x44e35a81128a27 0x148228ac6b90a29 0x1b0429245218d8a 0x149e2fc85268a4b)))))))) (q (q (q (q (q (q (q (w 0x5a294c6c90a51 0x1441f40178d7a 0x167625b89588b07 0xfda2d2c2b5106d) (w 0x1d944c045ab905e 0xdb61b684f48b5b 0x16ce1ba80df0b99 0x11822e0c54d0a61)) (q (w 0x21d40bb81070852 0x22622f7c8d50b8b 0x2407d45f9812a 0xe941ee461f801e) (w 0x18be2a689508c43 0x117a318c2e7125d 0x103c3e7463585fa 0x18f6068830e8c73))) (q (q (w 0xd72320c76d0a2d 0xe62321c48d0fd6 0x1ace1ee83d701be 0x1ad613180af0189) (w 0xc2c3cec04105dd 0x268c32848378622 0x11840bb8874907f 0x15f4258489988b6)) (q (w 0x24be32f86611266 0xc3a4acc25709a1 0x211c13e49af85c6 0x192c49c85cc9363) (w 0x12a24d9c0e701ca 0x5dc43549b58f7e 0x26e62718880936f 0x31c03381dd00f9)))) (q (q (q (w 0x190413f49bb8186 0x4c0048614937b 0x21448349bf801e 0x10f42d849c1812a) (w 0x24ea2d8c65f0cc2 0x10ec4da49c38832 0x7fa4dac41908b6 0x164425149c58286)) (q (w 0x11cc1f0843d08d2 0x271e127828e8b23 0xb924e4c08d01f1 0x17041ce42e58662) (w 0x272e3fd85668b83 0xf8421e89130946 0x273628f827a9227 0x273e1cf882306b9))) (q (q (w 0x195448b83cd107d 0x10f417384da907f 0xe742a9856c93a3 0x274e17382bd07ee) (w 0x196c114822f137d 0x16462c8865e93ab 0x197433084731225 0x194c1b482bb0cbe)) (q (w 0x198432e8591065a 0x14f42d9835a8b23 0x1e0425182bb0b5e 0xcb432f83e3087a) (w 0x1994239865b0c9e 0x197a489c6610cc6 0x276625189d7887a 0x244c32989a3124d))))) (q (q (q (q (w 0x198c33283df0b22 0x8342454591874a 0x25420585cd0c92 0x245c41f865d010e) (w 0x27642da875d0b22 0xd1c1a683a50cc2 0x198c33284730caa 0x193c32d82b90cce)) (q (w 0x114408384288b23 0x128a489c8d51132 0x1fec1ce8469085a 0x16843e085bb085b) (w 0x1222493c4730b3e 0x226420489270b66 0x194c196865f07be 0x11cc32a834d074a))) (q (q (w 0xae433386630cca 0x16ce2c8864f0cb6 0x122a4edc0950b59 0x276c3b6859f0bf2) (w 0x16cc1ef88990812 0x198c3328473069a 0x193c32d82b90cce 0x20fc48945b38b22)) (q (w 0xd1c1a685910b66 0x1646327865b0572 0x16ce2db851f0501 0x88432588470952) (w 0x16de10086670b5a 0x16c407082590c95 0x197c21e83df0b6e 0x17c433383a50cc2)))) (q (q (q (w 0x17e605f83108b6f 0xbbc489c041000a 0xf844e9865105b6 0x16dc4c7865d0cbe) (w 0xefc1d28653065a 0x102424c86630caa 0xd341a98591092a 0x16de327865b0572)) (q (w 0x198428389a312f5 0x26442d649db8cb6 0xfdc46c85bf0792 0x19741ef865f07c2) (w 0xda415d89db131e 0x126433183470b6e 0xd4c2c884950812 0x193c32d82b9069a))) (q (q (w 0x73c0eb824c8b5b 0x3341878235008e 0xf7c462861501c2 0x258c043808d012a) (w 0x16b448b883f0702 0xd4c2c889290932 0x196c15c834d068e 0x16461eb83818c9e)) (q (w 0x16b6048808b0c29 0xecc2dbc2591129 0x262c32e483f88e6 0x3da4c8c409112b) (w 0xe041ee49db8042 0x190e10686428703 0x9642d1c5a30919 0x15d24eec4730766)))))) (q (q (q (q (q (w 0x150a4efc413099e 0xf841ad84330afa 0x278619682e7057a 0x199a4b4c14b12d1) (w 0x36c2f849e393ba 0xdd44f1c21513c6 0x38432580df0b9a 0x279e239866693cb)) (q (w 0x111622384450f9d 0xa4414681730359 0x27a6127828c888f 0x195407089e30c95) (w 0xdac1c785cd0702 0x193c32d82b90b22 0xa3a1c0c6630cca 0x278e0d3838f84c2))) (q (q (w 0x16424dbc9b708b5 0x196c15c8381071a 0x1efc48d43818c9e 0x16ca2c8c4af04b2) (w 0x264c32584a7042a 0x11cc1eb83a51332 0xe0406f85cd0cce 0x1efe1ef86630cca)) (q (w 0x24da48dc9410739 0xf844c84937843e 0xb9c493891b0912 0x194c196865f07c6) (w 0x198c23986510c9e 0x102449d86609237 0x1d742d7848913b2 0xe9432d854f0f82)))) (q (q (q (w 0x12344dc85a8924f 0x2a44e08649041a 0x197c17389270742 0x17c448d83890b9a) (w 0x193432c83a50782 0x19441c082f10c26 0x11cc3df836b0caa 0x199c1ee86650cc6)) (q (w 0xa9429682c69237 0x249e32d89be858f 0x128a209c13f0825 0x1b419b4941887a) (w 0x5a4224499186d2 0x22220b4c4a3094e 0xb7c22d44498812 0x1224209848c9327))) (q (q (w 0x26fe26885748827 0x5a24a7c94f094d 0x131a0b4c4f50b02 0x11cc4a04581805e) (w 0x101c16f84029383 0x26164c283d293b3 0x10024f5c3b907a5 0x27941ee49ed8576)) (q (w 0x19541968631074a 0xc6432b86650cbe 0xd6a4f2c6630ca6 0x265c49549ef857a) (w 0x26cc4d8864a932f 0xa3403f80a29367 0xdac1c4899680ff 0x265c4d983d8932f))))) (q (q (q (q (w 0x195c4f284eb0a3e 0x199c331864b0632 0xe141ef43d98cca 0xb344c8491b9236) (w 0x8544de4997855e 0xabc1e180e50b9a 0x246c1ea87bf055a 0xc6432b89e5060a)) (q (w 0xf6632583d90cca 0x22624d9c38507ad 0xf6220dc2ad0836 0x27c618c8657120a) (w 0x1efc4f883d51235 0xc6432b89e5060a 0xf7c07383c28f7f 0xab4157838507ae))) (q (q (w 0x195c1ec89e50f7e 0x2a419743d98632 0x1efe110828a8153 0x4c248dc7a90951) (w 0x279620184010052 0xae24f8c36b0931 0x10021c1c38b0706 0xb744c549f3883e)) (q (w 0x8c414849f58802 0x27e61a988e893ef 0x23a24fdc419131e 0x126a4fec2af0846) (w 0x160440349ff8462 0x132c27681568b03 0x16fc2ca846889db 0x280e0a484609403)))) (q (q (q (w 0x120a502c40907f5 0xe941eb4a0783be 0xabc15983809413 0x283617c89769417) (w 0x283e21381090905 0xb0401884410a45 0xf841fb84390866 0x24f43b384190cba)) (q (w 0xcc42a988d90af2 0x1e4c2df89510656 0x184c32686590c62 0x197c173866307b2) (w 0x1d9e20486550756 0x10ec21e845b0cc1 0x16bc24a84710946 0xeac32f83d90eda))) (q (q (w 0x195c33387670caa 0x23a420c89248ecf 0x1d9c50583d90cb6 0xaf44c88652924b) (w 0x10cc21d899d0576 0x254449788d90af2 0x249432e83e10b7e 0x197c17386630cce)) (q (w 0x1d9e3b38a0b0caa 0x27ba172c32b05c9 0x24be2e18925865a 0xcb43c9854506b9) (w 0xdac4a283870ca6 0xf6433186550ece 0x1d9e2af857e87b3 0xa2a4a2c3a50951))))))) (q (q (q (q (q (q (w 0xb8c3be499d84c2 0x1f041ad839d0efb 0x1dcc32b49ef8a7a 0xb3c2004a1186d6) (w 0xc2c16e82da9427 0x19741f083f6942b 0xc2c3bf8a178576 0x268c50b83689433)) (q (w 0x28641718931064e 0x10241ec86510cbe 0x285e33185bf11b2 0x126250dc43d08ad) (w 0xb443b14a1d88fe 0x1d8e50b866685a3 0x10ec22d89d70cc1 0x11c43b685af0946))) (q (q (w 0x195c3338763092a 0x106409947639422 0xaec1b049d7884a 0x15141ec86510616) (w 0x1e4c2a9839d05c6 0x1d8c3298663065a 0x28461b9835c8ec7 0x1dca3b1c7630ca9)) (q (w 0xbd40b44a1790b2 0xb244c841698946 0x11cc2534a1f855e 0x1da63b483d29443) (w 0x1dcc1be80870b99 0x14b250bca170cca 0x285c32b452d854a 0x4641fc47638ec6)))) (q (q (q (w 0xcb44f74119881e 0x288e15d83f6942f 0x115a512c0210261 0xa32513c4970812) (w 0x166c23e4a298442 0xbe446d459b89ea 0x73419f859a91b7 0x116a0e6c4a90946)) (q (w 0x108c44c433f85f6 0x1e741884a2b8572 0x3523cec2cf0efe 0x28be1898a2d808a) (w 0x117a2e2c2fb0b89 0xcfc44c4a31834e 0x17162e288d4867f 0x152a519c2e30625))) (q (q (w 0x7740514a35883a 0x77617c88e68147 0x195c3b183ab0ca9 0x239e20c8a128ec7) (w 0xcda3b1c7630ccd 0x1b44d14a37868a 0x100417087809473 0x165e2a285969477)) (q (w 0x4c24f9c2cb13e5 0xcb41ae4a3d8286 0x2906196835a947f 0x1d7a4cfc473133d) (w 0x238c3b14a4388e6 0x11cc1968642948b 0x291e16e88368c87 0x29141e0838107be))))) (q (q (q (q (w 0x29161ec86510ec6 0x208e1ce882306c1 0x29163b180db1489 0xb3c33288d5133d) (w 0xf643288763070e 0x29024cfc36b0cb6 0xaec4cf86530b86 0xf0c15685a505fa)) (q (w 0x282c1ef83dd06d6 0x19541ec86510ec6 0xc422e1ca450cce 0x10ec4ad4a4981a2) (w 0x19942398a49133e 0x19443b18387070a 0x199c32a83b307b2 0x267e2e18a450be2))) (q (q (w 0x27bc32585171361 0x267c329832d01c2 0xf64328876306d6 0x17c433386550766) (w 0x23a24cfc5c3148a 0x270450c86650812 0x254446c87fb0cbe 0x19541d986610b7e)) (q (w 0xf0c17c85f10cce 0x282c4cf83d7148a 0xf6432887630cb6 0x197c2b58a189363) (w 0x25fc4d8845b0812 0xf5c52283c305f2 0xf643288a0b133e 0x211c2d8456b8ec6)))) (q (q (q (w 0xecc2e180e10c96 0x1d8c2f886670caa 0x20fc33245b1948a 0x38432585b113f6) (w 0xab417c856b05b6 0x170c4cf83d70786 0x19443b18a0b0caa 0x17c4327865b07b2)) (q (w 0xf663318667148a 0x14aa2b5c3750cc9 0xa320ddc1bb0a0a 0x2754070850584be) (w 0x109449384b90c96 0x12d433084b30cca 0xb9c32f45b187b2 0x117c0d385b08b87))) (q (q (w 0x19844ab84b90c96 0x16c23b1c3d9096a 0x196c32788e50896 0x12cc33284b50cc2) (w 0x255c3b1899907b2 0x16c61ec84b90c96 0x197c1f189e11129 0xe441c386530cc6)) (q (w 0x69c4ea849b06d6 0x16c422d84610876 0x255c32886550c9e 0x12cc33284b50cc2) (w 0x199c1ec84b90c96 0xae417e845a8b63 0xf6425b86668ec7 0xf6425c8980912b)))))) (q (q (q (q (q (w 0xbf44d28a1492af 0xe1c4ab83dd05f2 0x199432d864f11ca 0xf6425a86610966) (w 0x266444a86570b62 0xf6433384b90c96 0x10021ecc8950cae 0x8bc24d45b18832)) (q (w 0x22560a584468c97 0x246e1dc891b07a5 0x125c4abc34f0905 0x253e1dc894e9303) (w 0x267e084810d0359 0x168a4d8c4ad129d 0x194a4f7c4ad08e6 0x9844ea4a1986e6))) (q (q (w 0x292e0ba81ac948b 0x2936012806d01ed 0x19d4527c3190cdd 0x294e191867494a3) (w 0x19fa52ac3230cfd 0xc6c3374a578636 0x296e529867e94b3 0x173a52ec2150d05)) (q (w 0x1a0c3fb837d010e 0x9643424a5f87a2 0xf041df82b894c3 0x1fb2532c3d714c7) (w 0x299e33c8013001e 0x11a2530ca610be5 0x63c51e4a6988e6 0xeb449f4a3d8042)))) (q (q (q (w 0x299e0048a6694d7 0x29b623081470329 0x1fb2537c19f032d 0xcd2538c093011a) (w 0x4d40cd4345868a 0x48c2014a73916a 0x29de06d80d494eb 0x21942514a79815e)) (q (w 0xc4253dc5a10ff6 0x250c4924a7d80be 0x2d43f64943857a 0x1d341fc4a7f816e) (w 0x299e33c8a668e9b 0xa32540c22d0521 0xa32541c269044e 0x51c09a4a8584d2))) (q (q (w 0x2a263ae876a950f 0x652529c0e114a5 0x97c5334a8b8246 0x13640c24a8d84c2) (w 0x2a4625b8772951f 0xd3420d89c30731 0x19ec1ef83dd14ae 0x2041838671057a)) (q (w 0x1ecc17383cd011a 0x19f433c801f0f5e 0x89c1168a6694af 0x2a5646c83f89527) (w 0x141a4fcc9f90929 0x712474c8e9141e 0x21c40f94a0f83aa 0x126c238820108d2))))) (q (q (q (q (w 0x29341b44871892a 0x1ac00f80fa949b 0x1406280856e952f 0x21fa2b7c4d90311) (w 0x224c0f74a9980be 0x1f9c13f4893840e 0x2a6e049862c8fcf 0x234408882714e5)) (q (w 0x21fc0be80950126 0x3ea54cc79b1532 0x81c3f34a9d80d6 0x2a7e1678a728fcf) (w 0x224a550c31b0da5 0x10642644893895e 0x3e407b819a9547 0xa7414f8872954b))) (q (q (w 0x2a9e02f886890e7 0xc3c167804714e5 0x2343158aa98622 0xf1c3718aa7012a) (w 0x2a641e2887f00be 0x28be02a8a2e9533 0x2aae049808d0c55 0x100420381470261)) (q (w 0x21fc02a8aaa955b 0x24c40b4aaf8f36 0x2abe3cd8aaf01aa 0x1f64316878b01a9) (w 0xc143cd8093011a 0x2abe55783c510fe 0xae2558c7550e21 0x16c42e4ab39076)))) (q (q (q (w 0x2ad6170840490bb 0x176455bc08d0b95 0x2aee16784069573 0x2ab255ec427092d) (w 0x1e2c4074abf859e 0x11a2560c869016a 0x11cc3b74ac387c2 0x12ac38a87db0eaa)) (q (w 0x4741fa8713095e 0x28ca3aaca990cae 0xf84465893306ca 0x13e427b8579087a) (w 0x195c08e870f111a 0x25433a87551532 0xc423aacac10126 0x1d54389476f86ca))) (q (q (w 0x1a4406c871710b6 0x1f9428b827f0eab 0x2abc25784ab03e6 0x195c04a8675023a) (w 0x81c3aa488d9532 0x2abc04385dd111a 0x1d5619180950cea 0xb12446c8550e51)) (q (w 0xfe2162c2950a5a 0x164c236452d8812 0x17741e285da9197 0x195c1e286549467) (w 0x2b1e19186f6958b 0xfb41f78a130e35 0x19d41e286729593 0x2b1654c8ac49597))))))))) (q (q (q (q (q (q (q (q (w 0x1d563aa88271179 0x2b3638883c50e01 0x2b3e38983c50e05 0x1f6e3ed83c50e09) (w 0x4418882c91565 0xa6c1f288829567 0x2b460d3899c9107 0x109424c847f001e)) (q (w 0x81c10684d50fb6 0x1ddc28681f30402 0x22f408e83e107f2 0x22fc1f18acf157e) (w 0x2b2c54c84af0812 0x28cc5628ac1012a 0x203c5598011010e 0x1d545668093011a))) (q (q (w 0x126c3ed47558fc2 0x1c523edc201041a 0x2b3a566c705078a 0xff445fc8bf07c2) (w 0x4740f9850d0eee 0x268c1b488bd0576 0x2acc56284af0692 0x1f6c3f0808d101e)) (q (w 0x24c0438a330eaa 0x1f8656080951596 0x2ace18982e30871 0x1f8e56784730fc5) (w 0x47445e82cf0809 0x2afa562cac5022a 0x11a2569c01107c6 0xda41938acf0fc6)))) (q (q (q (w 0x2b3445f83fd0576 0x14343bb87e1092a 0x2b140f985090b26 0x28cc3aa87db095e) (w 0x2b4c45e8acb010e 0x254049808d101e 0x14363b78a991582 0xfbc1f8845b0e41)) (q (w 0x75c14282348eab 0x21fa3b7c4991252 0x14b424b450d8a1a 0x8401184068a5b) (w 0x1f6e239848a8047 0x143628680d1155d 0x1f86048808b0f59 0x1f8e002800d0131))) (q (q (w 0x203e0ff80911539 0x1e6a43fc8790949 0x474386450d8a1a 0x226416f83108f37) (w 0x22fe20c8402917b 0x11cc1be8a7b0919 0x11cc1be85a29253 0x12bc25587e68b47)) (q (w 0x37c26a89191467 0xf7a53dc50d01c2 0x20c3154a99872a 0x2b062ed8aaf8102) (w 0x2332562c3cb1466 0x354188802700d2 0x269444a4acb9212 0x241a44ac291092e))))) (q (q (q (q (w 0xae444a8acd8102 0x1ab43ef82dd017e 0x1f541ef834d02fa 0x2424565805b0fa6) (w 0x129c23884a90876 0x12ac1468707049e 0x2b3e28683dd074a 0x1fec56785a5106d)) (q (w 0xf741a6818709f2 0x143448484af07be 0xf2c53d8ac50d1e 0x1c141c683de958b) (w 0x14345578919041a 0xbf45038894959f 0xf7c1ee828d11ca 0x81c106868f0e0a))) (q (q (w 0x2b0435687df0a1a 0xf2c5574ac1959e 0x163c2c684d4959f 0x10242488457112a) (w 0x1bfc1f1843d0806 0x2b3c1cc89a5123a 0x1c1c1e082fd0bfe 0x2b0425784ab0572)) (q (w 0x47448a817d022a 0xf2c3ef86ad158a 0x163628683dd069a 0x4542c682cb1569) (w 0x2424562811d122a 0x1c0a2c6c50d07be 0x12bc1e583751486 0x24741a184448b1f)))) (q (q (q (w 0x125c1b58419013a 0x1be423881c90932 0xc921a1c6ab0c52 0xeec22282a50a76) (w 0x1f4c28683d1077a 0xf2c35586290df2 0xeee0db8702864b 0x12ac1a18325094d)) (q (w 0x115c48e43258796 0x125c1a1c4090832 0xeec19284a508e2 0xf2c12c858f0e0a) (w 0x137c28c87fb1126 0x9fc28e858b0a36 0xc9625784ab040e 0x1c1a1a1c4ab0685))) (q (q (w 0x17fc26a8919064a 0x163406d80e101be 0x2b1408e8117122a 0x18aa192c3cb0a1a) (w 0x19cc407808b004a 0xc961e586ad064a 0x2441dec08b1199 0x14ee2398706888b)) (q (w 0x6e4381458d8e06 0x61435586f9110a 0x13dc1dd858f8dfe 0x45c13f88930a2e) (w 0x2abc48c8a330236 0x8041e584af0956 0x135422287dd064a 0x124c1f189e49127)))))) (q (q (q (q (q (w 0x5f41e586ad045e 0xab42d280bf159a 0x16c3e987d50786 0xf7c1ee834d1212) (w 0x111428688931596 0x134a44ac3cb064a 0x239415c88370596 0x114c44a83c10726)) (q (w 0x24240be86ad0fbe 0xf2c1ef83dd069a 0xb2e22287dd0a1a 0x89c17e8a310025) (w 0xb840a683990572 0xb2c48e893b0926 0x1f4c3ea86ad0fbe 0xf741a6890900b6))) (q (q (w 0x224c1e58acb07be 0xbba165c3250a1a 0x13dc2c744d385f2 0x29ec1dd81170236) (w 0x9fc28b87e503de 0x135419282010956 0xb2c257850d01c2 0x111433942cb8796)) (q (w 0x1182165c3cb0596 0xf8c2014325936e 0x1c141ba890e8777 0xbc35586290df2) (w 0x246406d85ff0596 0x9fc28d84df01be 0x12bc1e584ab0402 0x13de28680e109aa)))) (q (q (q (w 0x1aac31486f9121d 0x163e100802f0796 0x10542b883210549 0x12142c7836f0282) (w 0x1aac37c83f509ee 0x246406d85ff0596 0x9fc28d84df01be 0x12bc1e584ab0402)) (q (w 0x50628680e109aa 0x9540a9843f02d5 0xbac05f830c82d7 0x1f7c28688e50722) (w 0x9564848055000a 0x134403982510175 0x12ac13f851909ca 0xdbc48740bb895e))) (q (q (w 0xf5c1d280bb0a56 0x18a437c832104aa 0x246401786ad0d56 0x5ac28d84df01be) (w 0x9fc28c82cb0dfe 0x38426a84af0956 0xf2c28680db0bfe 0x2454205840d0e0a)) (q (w 0x24741e582010282 0x14340be80e1064a 0x50621e87c88177 0x2ec22b816b8dfe) (w 0x162c0be8325123a 0x12ac100827f0a3a 0x38426a84af0796 0x50422b40bb8a1a))))) (q (q (q (q (w 0xc4416f89128283 0xb2c02a83f5061e 0x231a128c0bb1212 0x5ac48e43258956) (w 0x1c140b5c4190686 0x10241288915064a 0x14743ae858b0176 0x12ac100827f0a36)) (q (w 0xf2c06f8919095e 0x2ee28680e109aa 0x17e20a0c4ab0281 0x1bfc0a0891d0846) (w 0x162c192870502d6 0x9fc28d851d0eba 0x15400284af0956 0x37c48c89090596))) (q (q (w 0x143407084d50796 0xb7c05f41418812 0xc3417583c282d7 0x9541eb849906a6) (w 0x5ac286890900aa 0x143406d86ad000a 0x23943f7849884a3 0x107c18782eb0572)) (q (w 0x50410a870504a2 0xb2c02a86ad0fbe 0xf2c06f89191212 0x2ec28680e109aa) (w 0x94641d88e48283 0x1ab43ef850d0936 0x242416580550796 0x277a05dc1410176)))) (q (q (q (w 0x27448780710056 0x18a437c83f5005a 0xdd401783cb0d56 0x10cc0a9888284ab) (w 0x1c40158889086e 0xc3c171809d00e6 0x102c20786ff123a 0xbc3148255122a)) (q (w 0x17fc48482cb00aa 0x15dc1ba814101b6 0x1d7419284df0a2e 0x12bc255827f0a36) (w 0xf2c05d8705042a 0x37c48c80e109aa 0xb7405f402b8a1a 0x242402a8a2c8177))) (q (q (w 0x24241658055061e 0x2b406a402b8056 0x1e2c013862a8283 0x1f4406a80690622) (w 0x242401587d30796 0x9561e183d682a7 0x26941cc42cb8722 0x10f405f83d7123a)) (q (w 0xab415982f905f6 0x53c37f82ef086e 0x15dc0f981150336 0x12bc17485170fca) (w 0x1f74103830f05c6 0x245c1888027088a 0x1f4c01587d11212 0x38426a80df1232))))))) (q (q (q (q (q (q (w 0xf2c28680db0bfe 0x66a16fc7c902a6 0xb7412a430d8496 0xbac3f18583055e) (w 0x1f44187831105be 0x242401589170fa6 0x54c06f83cb01b6 0x1c405c402b8a1a)) (q (w 0xf842354071814e 0x1a4418b868a814f 0x1b6c18c87108173 0x1d9440c866882a7) (w 0xb7e3cd867484ab 0x2af2192c27314a1 0x2e434d43438212 0xdbe19186908173))) (q (q (w 0x130c3a2440d8d36 0x3c0048520881f 0x674004443f8e4a 0x3e40ca44df8342) (w 0x3dc089800f0012 0x1396089800f0012 0x13de00780090c55 0x15c60af8053032d)) (q (w 0x20c2b8855709c9 0xdc449f45578102 0x65401e89da8b07 0x374147403d832e) (w 0x8b4113855704c2 0x98413989268aaf 0x374147858f951a 0x8b4113821f0aae)))) (q (q (q (w 0x17e607d824c8aaf 0x20c06a818d00a6 0x188a3b2c0810226 0x1494552805f0636) (w 0x2043b28083016e 0x89c0ce8113034a 0x155c1418289045a 0x1e6e0e2824c8ecb)) (q (w 0x1e6c05b80830c29 0x1f46493816d0102 0x1e6c3e9c08314fd 0x9cc549816d0102) (w 0x155c14187650fa2 0xa0e1168227043e 0x2322272c01309c9 0x155e12c83b30b66))) (q (q (w 0x1d96256887f0915 0x243e8c0130f99 0x1fbe34a815902be 0x1f4240cc31b0d15) (w 0x1f4634a8009001e 0x1d9621e840b0ec9 0x1a4243fc0590f99 0x90c0ca48838632)) (q (w 0x67c46b881a9113 0x1f443f781950336 0x20407c47ef84aa 0x6540cc815f00b2) (w 0xa0c0a482550d12 0x57c04181049127 0x224c3f786890336 0x41244ac28304aa))))) (q (q (q (q (w 0x1a2444a805300b2 0xa0c44987ef04aa 0x14c43f47ef8102 0x56c02c80f890ff) (w 0x224e0cf81950332 0x1fba44ac3190d15 0x20c09a47ef810a 0x12323f7c7ef028a)) (q (w 0x2143f747698ed2 0x2d405b87cc8fdf 0x954096880a918f 0x233618c881a9017) (w 0xa0c3f7809f1015 0x276416b47ef810a 0x20443f825485af 0x1f32405c283010a))) (q (q (w 0x20c04082551086 0xa0c3f7880b010a 0x1a5c15e868c8fdf 0x5240a281949017) (w 0x24fe15d8406921f 0x160e256832d0b05 0x26a24dbc7790aa1 0xcd24d4c531065a)) (q (w 0xc8c39049db868e 0x28b618c86e093bf 0x352518c3190db9 0x20c040809f0f66) (w 0x1fbc1378271010a 0x1f4e3f7826f0fa6 0x1fbe0a481450325 0x1842453c319114d)))) (q (q (q (w 0x66a519c3ab075a 0xc643114a518252 0x2abe05b80b514f7 0x2ad605b80b50c59) (w 0x1f4a55ec31b0a49 0x12b45354ac1810a 0x1b4418b870094d7 0x1c141be85da958b)) (q (w 0x16ce2d98a209597 0x4d2566c45f0855 0x65c0ca8059028a 0xf4c3b38438959f) (w 0x12bc25683ad05ce 0x2b4e51887128ecf 0x57c56ac0931391 0x1a64137867c95af))) (q (q (w 0x2b6e516871695b3 0x38456ec3190d61 0x19b256fc8730d4a 0x2b7c3e6826f012a) (w 0x57c0498ad7002a 0x8a4117800895af 0x22bc45388a495bf 0x21fc13787b2914b)) (q (w 0x207243fc17d00b2 0x23443f80d50126 0x2b86121828e903b 0x25440e8ae3831a) (w 0x2b9412580d495cb 0xf0c1ee4ad795ae 0x2abc31682ab0552 0x2dc0578aa510e6)))))) (q (q (q (q (q (w 0x2abe04680d50126 0x3dc0eb82610225 0x2b3c0ca828f1516 0x2b9e0d28abc95cb) (w 0x17c3118ad715ca 0x2abc029809500b2 0x25440e4aaf811a 0x334126481d955e)) (q (w 0x8d40e781d7155f 0x2b5c40e887f0fde 0x1e6a3f7c0951582 0x33c572c24d039e) (w 0xa241428095032e 0x1fbe56b881d0fde 0x1fba40ec319103d 0x25544f747ef811a))) (q (q (w 0x1954331865706fa 0x80433285cd0cce 0x204a56bc24f1582 0x25412a4ae991ae) (w 0x9cc4ea4aeb8fde 0x8bc114822114ce 0x934037879a93ab 0x1bc0ae8ad480df)) (q (w 0x8a411080cd0542 0x2bac14287ef13aa 0x1a941f0876680df 0x18b429080170622) (w 0x145455580f90a4e 0x4c4202814f02ba 0x3441b584930f36 0x8bc1b4808d0126)))) (q (q (q (w 0x2754142806f01c2 0x1fbc57582210452 0x1d9e0ae89c880df 0x24c3b3808d0f35) (w 0x8a4110806f053a 0x2bac14287ef13aa 0x9cc30a406f819a 0x1e6c05b809314fe)) (q (w 0x884046828f02da 0x1fbc4ea82610452 0x364037476795d6 0xc1a037caeb0ece) (w 0x1b422e0c4af0b82 0x25411d47678632 0x19ca56ac06f1582 0x3a576c65504e6))) (q (q (w 0x1bec576821d0432 0x2bbe57587ef0c56 0x19944be89290cc5 0x80425685cd0cce) (w 0xc3c19249299582 0x1fbc01f80471252 0x1bc04a80e10512 0x36456a8aef1466)) (q (w 0x25405b8ae515d6 0x1fb2192caeb050a 0xc9430ac61504e6 0x19d2192c7ef012a) (w 0xc94494c65704e6 0x2bac07087ef012a 0xc6436f4325811a 0x17fc1dc870695ab))))) (q (q (q (q (w 0x230c36e4a339466 0x2bbe19187429187 0x2bc625784ad0ed1 0x1852192c0930649) (w 0xecc4f74af3812a 0x199c332866315eb 0x2bd43404af78be2 0x9cc2f986830d0a)) (q (w 0x11442a54af595ee 0x1d94494867f07b6 0x19f433d8a5f08e6 0x42c34186850d02) (w 0xf7c56b454b86d6 0x2bd41b5854b04e6 0x8e40a681450806 0x80412781d704c6))) (q (q (w 0x2b04037823b15d6 0x254576801107c6 0xc94046809315e6 0x25401f8ae50fde) (w 0x24c57980b701aa 0x1be3f78325011a 0x73c08681610499 0x12bc2568642864b)) (q (w 0x12bc4e7454b86ea 0x19fc13986608c87 0x19c413986528ecb 0xecc1968642939f) (w 0x1a0c342868106ea 0x198a56bc5cf0be6 0x173433286670a96 0x2bc5768ad704e6)))) (q (q (q (w 0x9541148325014a 0x1bc56087e3139e 0xecc1b5864295af 0x29405785f107be) (w 0x2a5c1264ae58cce 0x25f45728a9781aa 0xcb449389e302da 0x193c14786630292)) (q (w 0x1bc3f189cf04aa 0x2b965768ac115ae 0xdac1b983df1251 0x1a041d9832d0c86) (w 0x29405785f30d0a 0x299c0b68aed152e 0x19b42e7828f0292 0x95456b8ae504e6))) (q (q (w 0x1bc56087e3139e 0x11f422084a28c87 0x13a426885990a56 0x2740398075005a) (w 0x158c2ad84e30ff6 0x1a141b983b907a6 0x185c2e785f30cfa 0x12bc256866b0cee)) (q (w 0x1e6a23ecac10402 0x28fa274c24d00d6 0x16661b985418a82 0x12bc25685cd0cc6) (w 0x173c2cc847c8c2f 0x8ec242861704e6 0x28cc274816102c6 0x334494832515da)))))))) (q (q (q (q (q (q (q (w 0x1f8c32180d901c2 0x95456084af095a 0x19ea192c06f139e 0x80457a447d87c2) (w 0x1a0c1ba8263049e 0x954192826113aa 0x1bc4e78ac10b9e 0xdd457b459995da)) (q (w 0x93c52282630cca 0x273c1008255064a 0x166413985cd00de 0x166413986551582) (w 0x12bc2568984864b 0x95412f858e8b33 0xb0c23d88848b1f 0x16ec1b0843508d2))) (q (q (w 0xf842d7853d0aee 0xecc21e88c9065a 0x17cc33e86810cf6 0x12b4324866b0cee) (w 0x281c24b4577895e 0x25f42a58a0b0cca 0x15dc13985cd0cc6 0x6a40a587650806)) (q (w 0x97c2c788090272 0xf8c51e824f04c6 0x12b40408291051a 0x54576832504aa) (w 0x185404689cf00c6 0x7c06a413981aa 0x15452c87648aef 0xa442c781a901aa)))) (q (q (q (w 0x15dc09c8255064a 0x1854139897a8c2b 0x6a43b280d500aa 0x15dc09c83250522) (w 0x954146858f04aa 0xc941468245064a 0x9040c9413984aa 0xa0c2824245851e)) (q (w 0x6742f387210012 0x175a141c1a50342 0xa0c18885778636 0x17440138025048a) (w 0x4e402c80d50106 0xc642eb424584de 0x91404185ce8507 0x5f404087b2848b))) (q (q (w 0x29fc06a458f8272 0x163e12285cf0b1e 0x2a9230ac0b701a9 0x6840ce825f0226) (w 0x18543e68291051a 0x1f4c04086178272 0x17c57386228c87 0x21fc3d9c29100a6)) (q (w 0x190c04081390fa6 0x1f4e0e0824c8c87 0x6740d0801304be 0x90c4874809831a) (w 0xa3c0eb82610026 0x178405a88090522 0x174409c80530b96 0x9142c7826f0c86))))) (q (q (q (q (w 0x190c30a85ca930b 0x2614122858f04de 0x142122c985121a 0xbfe06080c505fe) (w 0x1eca2c7c87f01a9 0x4e402c80990fde 0x185606a82450136 0x17d2321c32d0b31)) (q (w 0x163a3d9c5f304de 0xc322c7c1390c2a 0x4e453f8615804a 0x941868138930b) (w 0x21fc4c2826f0f9a 0xc362c780b70272 0x163a4c2c3190d9d 0x185609c80590c2a))) (q (q (w 0x34c04c87ef0c2d 0x9dc122809b0272 0xc362c78615061a 0xfb415883ef1315) (w 0xa440a28013026a 0x163e00a800704be 0x1856339826f0d1d 0x1c8430bc31b0da9)) (q (w 0x1a8413786848fdf 0x2916486830c93ab 0x1a0417389a914ad 0x29924d4c6710ce6) (w 0x100451f841f06d6 0xaf42a786970fd2 0x208c1ce869f0576 0x1a7442282e70a96)))) (q (q (q (w 0x9bc34a868d0d1e 0x12bc466881f1352 0x206c046824502fa 0xf8c56c8139148a) (w 0x207220fc30d002a 0x206c20f83a507ba 0xf0a20fc9d5148a 0x235a466c2ad055e)) (q (w 0xaf434b84010832 0x152c411869f0576 0x9bc346869d108a 0xecc18c881f1352) (w 0x2b6430a83e305ce 0x12bc20f87b313aa 0x23400a824502fa 0x4e4522881b061a))) (q (q (w 0x107e519885a848b 0xf7240dc3190db1 0x163c0ca481f919a 0x6943f788088b1f) (w 0x5454b82610b1e 0x291402f808d001a 0xc3405a82450272 0x4e4522824515c6)) (q (w 0x91611782908273 0xc36011812d0331 0x163e00f80250331 0x125c24c82e11329) (w 0xabc4ca849a8fdf 0x216e3f78483069e 0xa4e0a281430525 0x11824cac41908b9)))))) (q (q (q (q (q (w 0x280c24d49a9884a 0x291617383a09407 0xb622b4c56907ed 0xb6619b8991000e) (w 0x124c0a682e10855 0x2a5e210840294af 0x267256bc02d0f9d 0xbe441b4ad98442)) (q (w 0x1d2a571c2db017e 0x20b64168717097a 0x1f1648f87c50d21 0x26f248fc22103fd) (w 0x12c2572c4c5040e 0x208a3bcc3e10ef2 0x216432b4ae7865a 0x1a0c1ba85ce90b3))) (q (q (w 0x172c1ba852895d7 0x2bde0bc845e95eb 0x177257cc2210935 0x1c5257dc37106ea) (w 0x2bf657d85eb06e6 0x2bfe372837d0bb1 0x2c061b983df0d21 0x1bca581c9f907ad)) (q (w 0x1cfa582cafd15fe 0xdcc3674b0785ce 0xc5c0a94b098bae 0x272c1fc41539612) (w 0x1c3c1b985e49397 0x17a41b987129617 0x2c3e01f8194961b 0x662554c0571551)))) (q (q (q (w 0x8fc0ff4b0f961e 0x28fc2cb846e9623 0x51c0cc4597865a 0x2345524b138296) (w 0x2c5e0b58310962b 0xc3a45ec2ad1179 0x5a58cc2ad05de 0x1c7456f800f0026)) (q (w 0x2c1256fc22f0452 0xe8a58dc36b0936 0x12bc17383e1136e 0x26de19682bd0d7a) (w 0xadc1f783970929 0x188a58ec2b107e6 0x1a3258fc0f710e6 0x299a590c67104de))) (q (q (w 0xf7a591c1a9034e 0xdc0284b2591ba 0x1fb201bc0c50196 0xf8a028c0810106) (w 0xd6401540c58546 0x32e1a98a068057 0x1f821f1c3f108a1 0x87c5494451812a)) (q (w 0x2a0e0718a828fc3 0x236a549cafb15fd 0xa840ee48db853e 0x146042805083bb) (w 0x187a35ac0d90d69 0x12cc510461f8026 0x232625a88c89443 0x95251fc3cb147d))))) (q (q (q (q (w 0xf34492487f90fe 0x27f615889fc924b 0x27722d2c2b30b49 0xfac2cd49dd8966) (w 0x24be1e6892e8b37 0x26b2554c0051551 0x21543f749ad84de 0x1dee25d877a8fdf)) (q (w 0x20fa495c4b31255 0x12d42c8483f8966 0x21be25c886e8b23 0x253a411c3cb1045) (w 0x9bc3f3494f896e 0x18e61f386388fcf 0x2b922abc4c30aad 0xf3c4e94ae584de))) (q (q (w 0x24e625f893893a7 0x284230fc1130c3d 0xf2c5204a11878e 0x287e1c58a1e9483) (w 0x26b24e0c4bb1381 0xf3431849ad8986 0x250e1e789428c63 0x2b9a2d1c4b30b45)) (q (w 0xf3c4f04ae78796 0x285e1e58a1693c3 0xbba262c4c51369 0x9644374045808a) (w 0x290423984d6936b 0x2bee249845c89af 0xbfa535c32d14d5 0x3413480770156)))) (q (q (q (w 0x9a651086828157 0x2a1a17fc3e107f1 0x246a57fc02907fe 0x17ea48dc4af095a) (w 0x8641454b278632 0x2cae15688749653 0x160a4a1c2e71285 0x86449345838756)) (q (w 0xfc422e4b2d843a 0xaf439b4b2f87de 0x2cac2144b318dc2 0x26c625789b09657) (w 0x2fa3f7c12b0fdd 0x2cd653e8b339632 0x10ae20189d90855 0x1b4a4ecc31b0dad))) (q (q (w 0x1d2a59bc31b0646 0x232259cc7370816 0x26fc20a4b3b8766 0x26fe596828c882b) (w 0x125a59ec1431621 0x4a407b4b3f8832 0x2445524b41901e 0x77c24b4b438116)) (q (w 0x2d1e02e8876968b 0x2d26399840b0e8d 0x14525a5c0131549 0x67426f800f0026) (w 0x1a5c10c84df8342 0x4c2944b4d8e36 0x2d3e3948009001e 0x5240ce82190442))))))) (q (q (q (q (q (q (w 0xb5e16b840696a3 0x2d4e439805f1685 0x2d5637b8a3f0dc9 0xb9c1d14b578e26) (w 0x1bc423986f496b3 0x2d76173843896b7 0x2bc25afc8891041 0x90c5364b6186fa)) (q (w 0x2d8e0a3888894db 0x15860cc85610621 0x160e29085830f95 0x2d96130825f09c9) (w 0x281a5b3c1a715b1 0x1efc57c8497069e 0x22e25b4c1a9084a 0xdf448d48b98352))) (q (q (w 0x2dae19684689237 0x2db61be83b915e1 0x12925b7c3c111b9 0x12b421e83e11396) (w 0xdee1bd82c49397 0x1ca439284730e59 0x1f2c239843e96e3 0x2400780130a52)) (q (w 0x13c0bd4b7196e2 0xc6c36e404f889a 0x3f25bac74116e7 0xfb4004800f0026) (w 0x2de60df861e96ef 0x3c5bdc01301ed 0x6744ce4b7d8226 0x1d14239874096ff)))) (q (q (q (w 0x183c1d987049703 0x18341d987029707 0x2e1e0908b64970b 0xcc5c4c16509d9) (w 0x1ec0f0403381e2 0x2e3623986829717 0x2e3e11781a10515 0x260a575caeb0ce1)) (q (w 0xd4c4744b9187c2 0x1e0e3c18a1491d3 0x285613281bf0499 0x2e4e13180b10499) (w 0x2522469c8d3066d 0x28fa4a4c4af095a 0x6fc2414b9586ea 0x2e660598a14972f))) (q (q (w 0x2e6e0e180690499 0x272e239840b1395 0x11825cec32d13a5 0x2cac2304b9f8316) (w 0x2e8609382d69657 0x16f625985bd1441 0x1ea61e987a91441 0x2be25d1c1a908bd)) (q (w 0x6845454ba59302 0x125c4ab849a974f 0x2eae11784211753 0x1fe074807f07b5) (w 0xc4416880410b95 0x1061b4806d0616 0x25941878055156d 0x240c48c838511b6))))) (q (q (q (q (w 0x28e42e54ab78bc2 0xc4417c805511ba 0x17542f082cf0efe 0x2eb648c885d0a1a) (w 0x15941fb82bb0081 0x27e4204827d0a2e 0x12bc25585e107c2 0x174412c8bad0bc6)) (q (w 0xf7c06d85c701c2 0x17a42868919070e 0x15455c40418bca 0x2464168802b061e) (w 0x179c2c885d0975f 0x2ebc1ef85c501c2 0x2eb42f085c7119a 0x1042868ab70bca))) (q (q (w 0x36c1ef40418bb6 0x143455b8041175b 0x2ade52483de8083 0x17b25d7c2c9070a) (w 0x2ae2020c9030082 0x172a481c3590126 0x158255cc08b0122 0x4c2e5456180be)) (q (w 0x178400485e1001e 0x3c00480169763 0x3e25d9c71d0026 0x188a5dac0130012) (w 0x1b54009800f0012 0x1b5c08e866e976f 0x29ee53d862c9773 0x27925cec3e11739)))) (q (q (q (w 0xfc422d4bbb8832 0x2efe0078bbd87de 0x1bda5e0c3e10df9 0x13925e1c6d305ce) (w 0x4744504bc5965e 0x12f41be87729143 0x2f1e28687130bd2 0x149c31683ad0c55)) (q (w 0x4c004862c9793 0x14525e5c70b001e 0x1c6c00780130012 0x10fe009843e979b) (w 0x4742b7c56f09d5 0x1a0c08e8734979f 0x2f4e0458b4097a3 0x125254cc0df1531))) (q (q (w 0x26f21f9c3f307de 0x15c45e94bd58412 0x2f5e06f87a697a7 0x1b925ecc0e101a9) (w 0xed427a4bdb8646 0x2566129895897bb 0xed61db83b50a55 0x26321dbc3b717b9)) (q (w 0x2c4c215498d825a 0x80c2684bdd8806 0x2d6c24544d18416 0x2c605887ac97bf) (w 0xb5a5f0c57d0869 0x2d43d64be38046 0x2a5e0918a9697cb 0x2f9e0d1819f0c4d)))))) (q (q (q (q (q (w 0x189a5f4c3170ddd 0xa3c148826b045a 0xda5f5c0e31506 0xde542890703b2) (w 0x2a0c0d0819d0c4d 0xc6c3674a8597d6 0x7440e7882097d7 0x2fbe543846097db)) (q (w 0x25b2543c021150d 0x374540496d844e 0x105e20b83f897e3 0x117c42b82fd0571) (w 0x2fce114828c90af 0x23941ef4bf58c4e 0xf745fcc3c117ef 0x2ff600f806097f7))) (q (q (w 0x215a27ec11d09f9 0x15241bf4857869a 0x163c54e42a5854a 0xdfe09581ff161e) (w 0x7fa2a4c3e108dd 0x269a0e8c1d103ae 0x11cc30849a78812 0x16743474bff8c1a)) (q (w 0x8242f94c018d42 0x2b561b88ad49807 0x30163a583ab0e09 0xf4a603c3230e89) (w 0x21943a14ad595aa 0xa5414c836090cb 0x302e02b88b49813 0x2272606c2590bf5)))) (q (q (q (w 0x9645934c0f857a 0x304e02e819a9823 0x305659383b91459 0x106433f4ad595aa) (w 0x6a44d44c178cf6 0xc8c1b887429833 0xd4c5cb4c1b87a6 0x32e0658498983b)) (q (w 0x1d9a60fc4b50e21 0xe5a3b3c3d30756 0x126424b834d05c2 0x308e1d585409843) (w 0x297644b8a5d0b9d 0x225e44b88cf0ba1 0x233e2e882710b99 0x2ed6089800f1769))) (q (q (w 0x309608e82bd0ef1 0x7fa21fc725087d 0x9c432b4c2781ee 0x249432e4c298d22) (w 0x249632a86510cc6 0x1c02615c8d70d15 0x1d12616c7450756 0x16f2617c60b04b2)) (q (w 0xf9c2444c3184b2 0x50c22e4c3387d6 0x30de20c849a986b 0xa8e151829d0801) (w 0x25442a682f30741 0x2de44bc4c398752 0x2c605980b096f3 0x309a61dc9590769))))) (q (q (q (q (w 0x10742304c2781f6 0x30fe25f8bd4987b 0x1262620c4c30b71 0x2f0c3874c43972e) (w 0xe84172839e988b 0x2306460849a85cb 0x311e36c843d0db5 0x31262fd8265176d)) (q (w 0x183a625c17315ed 0x82436f4c039806 0x8245a74c4d8cde 0x4c2934c4f94ce) (w 0x1492628c00f0012 0x314e00780090026 0x18ec38f86bf0f9d 0x1f3e1d3852a8c77))) (q (q (w 0x315639f83ab0dfd 0xd7262bc2bb1559 0xeb42fa432f865e 0x316e0b68bb498b3) (w 0x1d1217fc11d05fd 0x4e2260c4c1096e 0xc6c3a24c5d81ba 0x4c27b4c5f8dc2)) (q (w 0x314e3908c5289ef 0x31862eb837d0dbd 0x1bec27b4c638632 0x318e63183d289ef) (w 0x31962f6837d0e95 0x1b82633c3b90c1d 0x28b2634c5fb0772 0x30b2516c3d30756)))) (q (q (q (w 0xeac6324c2d8646 0xdcc37a4c6b98c6 0x319c3a54c6d8bda 0x31ae6358a2c98cf) (w 0x874084814b1749 0x31c610e87b898df 0x10fa639c3730bc5 0x2d6c2534c759256)) (q (w 0x1f263bc6f50de6 0x1f606080c706aa 0x187a063c47f072d 0x11542444355911a) (w 0x11562df875d12b6 0x1d143808c230e81 0x1c1c565876688ff 0x30b41e9476798d6))) (q (q (w 0x31e6191875a9847 0x10642d8836515f1 0x191c63a8b4e98f7 0x1d14495874098eb) (w 0x28ec4cb878098fb 0x1e061fa82cf1592 0xd3c16e8c7b072d 0x106459f85b115f2)) (q (w 0x21545b38b78932f 0x31f43a14a3b8442 0x1e4c2af8c229593 0xa2c0938b1096f3) (w 0x2da263dc21d0352 0x8fc1454b69843a 0x31fe1f0873c98fb 0x3c089800916f5)))))))))) (q (q (q (q (q (w 0x1ed63b687b496f7 0x7fc4bc81430515 0x320e0d48c3c9903 0x1dfc22f82fb106d) (w 0x2da451d4c85859e 0x4c07b891e990f 0x9c1b289208027 0x77c0508a289243)) (q (w 0x106459f8af9174a 0x322e20c8af89913 0x32364cf81df0f7d 0x3142647c43d12b5) (w 0xdc44a74c518c0a 0xd3c1b283969923 0x265e06289969927 0x32562f383730ddd))) (q (q (w 0x1bb264bc311114d 0x323424b4c999616 0xc8c64a4c8d974a 0x3276239877a9937) (w 0x1dcc2cf886118cd 0x265c64348618eda 0x150431549978442 0x319e045852108a2)) (q (w 0x2d6c20489ed06bd 0x156429e8af1091e 0x27b61e9855d0eba 0x1d1c37985410e09) (w 0x53c0c149ed93da 0x97c0ff824d022a 0xf4c2b184d9037e 0x3744cb8b05019a)))) (q (q (q (w 0x5f41e880d9083e 0x2d3c5ca84f68307 0x327e5d8843f0c4e 0x156429e8c7b0306) (w 0x3744cb8b0507a6 0x3641e8841f02fa 0x2dc45b0418395a2 0x27b25b0cbb1169e)) (q (w 0x15643b681830402 0x3744cb8b0507a6 0xf4420f817d018a 0x1b420c1c09501b2) (w 0x210415e86dd147e 0x14f44c2859906be 0x1124f6c3d30ab2 0x21c481404585f2))) (q (q (w 0x2ae60428ab89207 0x137a62ecc5d04a9 0x43405544df8e36 0x1c6e0848baa8157) (w 0x9fa03fc22d00fd 0x12dc44f4bab8986 0x3286471850c913f 0x1052651c27104fd)) (q (w 0x3c4276441587ce 0x2e260788b8889db 0x30fa27ec27309f9 0x9cc4504c3f84e6) (w 0x2f561378bd49143 0x150260dc3c71835 0xf3c61243c5878a 0x15061108ba4879f))))) (w 0x14d242dc85510b5 0xf1c56a4535879a 0xcbe1e5832e878f 0x486c0e11219)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,338959124386399942990484963506260068614278),(11,80273610948714),(17,127008760782983),(21,778327),(25,30225912776724953459679272),(27,337597496985612415992382253595610322280600),(30,7158129430352400441490),(32,121506236194840),(34,14832722075),(39,594272881010551378407863845002),(40,10268786742),(55,14429921343),(56,85837127803408787347546131),(62,465519862336850895076083253388),(63,1013428676367556761),(81,7969844721339317092505),(83,13651113095330943262770),(84,2028466291749516060031442428846086),(85,869294244623523987),(88,963856642323038294),(92,1080987069697228864),(93,1035947225669755014),(95,1035945575462789254),(98,227),(99,616568194535689516738900566168),(101,1121517817747185848),(118,80273610948643),(123,873790146729820294),(124,873792345753075846),(125,873796743799586950),(126,124804368777350),(127,14905419600110310195234),(128,873791246241448070),(129,873793445264703622),(130,873797843311214726),(137,107214464712872),(140,13208413748962376736809),(152,819750800968704134),(153,1035923583082487942),(154,1035927981128999046),(155,1035927981531652230),(156,12215124031),(158,891425031574052344718624047174),(160,87971467477131),(169,72543814282106352517783641),(171,1342097980676988938),(176,95669055742090),(180,63140926257732844179407102635525439554),(181,1049465171377447046),(193,4888632701115625447745041591943215),(215,131954281685166),(216,1035933475129811008),(221,247613398103490328662056001554),(222,1378164161628233746),(226,100067639189650),(230,517250467903357363642553964616033355006018),(232,103916131229862),(238,1026942225236975816),(283,1116998273120780440),(285,1116994424628682904),(290,1121502421899878560),(296,616563056637849638863633498251),(298,105565331505215),(308,940909389972882971943957397558),(314,1751935443647512622),(321,113259899002904),(329,869298093518282912),(337,15571148995),(338,297135835857889432578000699416),(354,30226318708691662163992582),(355,252569994332926266641738121222),(357,9187491975185439465628),(360,14430101639),(363,8523413693231168536710),(364,69521204589671502350762184),(365,8486466158039662133442),(367,8486511180284925698087),(370,57491443542418452453636188618092658694),(372,11806479192865823457309),(374,13826097355),(375,13691871370),(383,108203104088588605979025455),(390,1040455770549117063),(402,101717040807999),(407,6936831699963037776089677675184134),(409,14363033811),(410,117661972979858),(411,14228807826),(412,14363025554),(415,16175136971),(417,75264635363109004216041653),(418,119311374639250),(426,6789212565475876470904),(438,122408203798455938494070850),(439,123158188138560),(445,2454419176951481875081331552231430),(447,8523269561548874842287),(448,8301953677456122576942),(449,9187505488733838868674),(455,106114684657824),(457,8412728726838417309849),(461,614085967264501865862003212471),(474,15053106169082507141186),(475,14942425704640249831490),(477,127558852559014),(478,963870934833348703),(482,38689869415704834284912727),(483,106394622638975221047763031),(484,118209177460799),(487,2596433187819015547555592005935151),(492,95663820357678),(497,15906611372),(505,16711983320),(518,131956429291584),(519,131950053392449),(521,931039717589282765553613455448),(522,36271648864090106494255138),(523,891425031574052344718489354278),(525,16175128777),(527,15033663581),(531,1080992019110232232),(532,1117020816129196200),(533,9150666051479267508390),(534,4650209049288385189583074884517069763633700946),(543,98967590600818),(546,117660026224735),(547,8855306451275415355552),(548,16174129257),(550,16108069068),(551,16108069036),(552,12282052694),(554,2596457950851521356260047210610750),(574,8486321992267675230262),(575,72540272047817111015981143),(576,16645005524),(577,16443408564),(600,233105055793214),(608,16107184225),(610,5050916748228279694518374927679548),(611,14351864145614343323654),(612,132506721984687),(613,14315123789751604543522),(614,282280554021248159845097685010),(615,15089733908562725388294),(616,123617129618052973334986786),(617,14832722058),(618,12885680192),(619,2596457950851484363689409118781496),(620,3547439),(621,2596457946921700691196017059119164),(623,8486371567602402451558),(624,3514649),(625,3547417),(626,8412526042313250930856),(627,3547421),(628,846776797584769178),(629,237503102304318),(630,30225064158939170161885194),(631,96218006110347),(632,1787984033285242946),(634,1824012830304206914),(635,98967590600794),(638,576517383460937775),(640,197366498320422),(642,106115221594272),(643,75264635363109006095352008),(645,1121515066820534441),(646,1835103),(648,3547447),(649,80273610948709),(650,1035908187906162790),(655,3547457),(656,80273610948722),(657,247613398103490317664657686534),(658,1080944184179867760),(659,702641815480746012),(660,1116972981198831736),(661,1837523629186318402),(662,108208048433037489554079782),(663,3383631),(666,4722776353871411855422),(667,3514703),(669,66528306159706),(670,3383639),(672,1121523863517585588),(674,3514711),(676,13651108587333000773682),(677,309521584070549423609587621913),(678,3416411),(681,3514715),(683,37783101309053012338475037),(687,3514721),(688,1117020814585495727),(690,3383655),(692,1508763056686776390),(693,9150368735829206351897),(695,4722789855322632962086),(696,11812593803),(699,113259899133976),(700,3416427),(702,3481963),(704,344177557166221396392374583302),(705,2961573514087466152907283383181338),(708,37783396483988588098945080),(709,3481969),(710,8121131098),(711,11812593799),(712,37783101309055213106634781),(713,3416435),(714,3449203),(715,34760233299147434503102514),(716,3579082729849721864255),(717,36272091640008665385680948),(718,563003285842886718),(721,309521584070576447955929595929),(722,1013423729370775712),(725,1544791853705740358),(726,100616992014382),(728,1121528813870399686),(729,316950433453550337912641912888),(731,38690238436154699650940957),(732,576512433712513084),(733,3383667),(734,37783396492988639789695036),(735,230906032537662),(736,27808651527896491276943423),(737,783676368243744814),(738,9150670554529273569480),(741,684627416971264024),(759,9150670554529273577672),(764,58639838992777838612004998),(778,105565330817087),(779,15369617521),(780,819739254083076150),(782,1914089222441615402),(783,1026919683100868776),(784,15100805213),(785,927821796849270862),(787,963869287847886934),(789,80273610948698),(790,1008886590141939808),(791,190773858123838),(792,38689574245281106435366974),(794,132505983885488),(796,2454431560583041301546289728946210),(797,72539681625894415052931112),(798,13893189793),(800,176480206962750),(801,34760196396652087829258303),(803,98967590600828),(805,1121523865061171369),(857,9150598491436738052296),(858,120959232352404),(909,136904701386921),(934,1445712661903589414),(935,91579931144341311065571375),(936,2941231),(937,113813010866315),(938,1876080),(939,9150621011629736509529),(940,563001634830401565),(941,9150666047626010296409),(942,3449209),(943,36574286084320138648584248),(944,38690090862208707044294712),(945,72846340947973834312057026),(946,1080963977804906559),(947,106394622638973022024507486),(948,316949224343182218854402818104),(949,13872496542763753201752),(950,227057741840446),(951,75264635255000071962632344),(952,38690090862203211029659704),(953,4722803383716721393726),(954,131956831207521),(955,3481959),(956,316947410622438425180156444710),(957,36574286196931022201487422),(958,13892149319),(959,127008023109834),(960,9150666051479267893455),(961,1035947225669820618),(962,113813078196363),(963,16106995809),(964,68916594069877852527411339),(965,13892804747),(966,11142297325370740170794),(967,136355549806712),(968,1080949679992873053),(969,235304079048766),(970,113808983547975),(971,13892698183),(972,131954281029696),(973,6936795525814429106322),(974,127008023109836),(975,113813212414091),(976,123709823656089),(977,1044962122311065775),(978,103914385932352),(979,123708548317337),(980,2596457950851484390714305753579580),(981,113811198836890),(982,963850593868234838),(983,819733752497750062),(984,657604169671082030),(985,864791194482761756),(986,38690090808160015501213752),(987,3481935),(988,1085473625417785504),(989,3449143),(990,3121473),(991,1121502422705299632),(992,3383643),(993,316941969976585272188461531210),(994,15033958529),(995,86322065752154),(996,14362312799),(997,80273610948732),(998,864771402066083904),(999,123314123386407214983512130),(1000,864790096045736000),(1001,846776247157735571),(1002,657604169670803534),(1003,3481903),(1004,8264798949191549976654),(1005,113643749973274493660758072),(1006,117659958763574),(1007,15369683039),(1008,869296444452053046),(1009,117659959230603),(1010,3383607),(1011,576496490122625049),(1012,3449175),(1013,3088727),(1014,819735405792378934),(1015,75264635363083714307678375),(1016,188570405298214),(1017,869298093920985248),(1018,9150548936445525671993),(1019,9150593984536427307062),(1020,2892119),(1021,3416445),(1022,9150593972441799458873),(1023,7896075762191498395694),(1024,13892845707),(1025,869293696008290350),(1026,113811266068650),(1027,1747451636638908482),(1028,68915892958479666493153423),(1029,8486466149785069477952),(1030,864775250356781120),(1031,873799495061913738),(1032,8264911540831501680686),(1033,864771402401169472),(1034,78624410157102),(1035,10402971738),(1036,113262583488576),(1037,13825294433),(1038,1008911881861718079),(1039,123708548317340),(1040,1085473625686343855),(1041,3394610784962907553862),(1042,136352327803005),(1043,127008023109774),(1044,869292043183980590),(1045,9187528005075795230806),(1046,16644833409),(1047,2941271),(1048,1544791853705510950),(1049,2287648496959042740262),(1050,131951596937240),(1051,13893206214),(1052,15100805209),(1053,113813211955339),(1054,1040432130981970062),(1055,37783396492986988710314013),(1056,126450683011155),(1057,96218408665227),(1058,105558955417664),(1059,783712101432008750),(1060,85769021038653),(1061,15503745190),(1062,132502896615590),(1063,1008869545362612320),(1064,113811266068619),(1065,869295345141883022),(1066,16711983288),(1067,8892357585753643434160),(1068,9150593984535890436142),(1069,9187559539074112323751),(1070,15503843463),(1071,16174678121),(1072,41210956365848918770812401175008624696),(1073,175928236318776),(1074,1116989472665108589),(1075,132503567728809),(1076,118211392684167),(1077,864792845160399020),(1078,1695939),(1079,37783211921949166332772408),(1080,5050894460773731803735195015110694),(1081,13893132463),(1082,15906472108),(1083,13892698247),(1084,3121529),(1085,316950433453554850310979813432),(1086,18740416487088478128259110),(1087,864791193812328511),(1088,46525008311332839658697686173943537674),(1089,123158187860032),(1090,2170465435547780508135207559380998),(1091,3088755),(1092,103915661418662),(1093,14020376746725965987948),(1094,15369437304),(1095,113810661818503),(1096,13651153631026661179442),(1097,8892204438074592379026),(1098,113262583357504),(1099,1116998270905163831),(1100,16175136972),(1101,13893189807),(1102,13208332681418425950255),(1103,14020088509751603503133),(1104,3837386676579871416367),(1105,9150593955393597546551),(1106,16107962574),(1107,16107815009),(1108,13023977843318680387640),(1109,113643491664804369251631160),(1110,1116999922856960055),(1111,131956429406286),(1112,118211393175753),(1113,103915594293390),(1114,96218677321870),(1115,9150548919396652752951),(1116,1085473625686335657),(1117,16107061345),(1118,132505044328590),(1119,1121528813870399654),(1120,108208048306936699987705926),(1121,113257818792014),(1122,113809252540462),(1123,105563519238208),(1124,14020088508102268911676),(1125,1878064824006098994),(1126,14832705692),(1127,864786796167815192),(1128,136903694680169),(1129,123709555368082),(1130,9150670557827942875336),(1131,131954280882240),(1132,3449191),(1133,1026942225639629000),(1134,8412728726839155589314),(1135,1080969475833340072),(1136,1035929630799093894),(1137,15101296797),(1138,9187505493132019597506),(1139,9187564043226314367183),(1140,616568195126043881590753001672),(1141,136904298913952),(1142,9002983991055238496320),(1143,113643749955257344492765209),(1144,930969599781064652067789275161),(1145,15369617503),(1146,106115020226720),(1147,1080970025589129376),(1148,136353267253343),(1149,927821796849270879),(1150,74960522106096258303393944),(1151,136904768684244),(1152,113261912252470),(1153,14429536280),(1154,15101296833),(1155,9150598488137598763160),(1156,14362984543),(1157,136905573728361),(1158,123708011339918),(1159,101716571013289),(1160,106115221528736),(1161,8486466158039729242251),(1162,126458199326815),(1163,117659421892654),(1164,117657945497624),(1165,309521583812322014981077049369),(1166,131955757547615),(1167,1121502422369714342),(1168,14564311239),(1169,932353984919879819),(1170,103371644007161887487352878),(1171,810743601982406702),(1172,1008906383766847551),(1173,37783396492988639521259576),(1174,38689094629935189986885658),(1175,316947410474810426097557692478),(1176,4612122917624525439038),(1177,13356005721448725102666),(1178,136905372786864),(1179,869298094457725081),(1180,1441218405574623257),(1181,132506722271453),(1182,12765709902292852490266),(1183,127008760971335),(1184,114852675792886373922201692),(1185,34760565381073157921366095),(1186,14020520861914041778236),(1187,1085494518957400233),(1188,12987052816778924646425),(1189,113261375397934),(1190,1035925232752582790),(1191,37783211944483109133058077),(1192,228707009282110),(1193,38690238350587407786033181),(1194,783679667718283310),(1195,16443449524),(1196,123617277192009961460531234),(1197,38690238436163497690366014),(1198,15101264025),(1199,4722789855323237048370),(1200,38690090763106424826773529),(1201,118761685926023),(1202,13893189767),(1203,13872784779737511657576),(1204,128106058031264),(1205,132504104542368),(1206,1013416031648391321),(1207,15101296729),(1208,69521204589670402503540930),(1209,118211594469465),(1210,118211593576519),(1211,136904298954967),(1212,8486331036855090659496),(1213,113261375529006),(1214,131956429144110),(1215,130307229155533),(1216,1121523865128206516),(1217,13208413754460270772294),(1218,117661569392726),(1219,1121523315976634537),(1220,1121523315976364201),(1221,70126220951341723301773506),(1222,1040455772629491847),(1223,1121530463808970968),(1224,118761685942470),(1225,132506990485703),(1226,1121528814205984944),(1227,75264524610566625814757528),(1228,15101264065),(1229,616563661100750440629039333570),(1230,106115221553325),(1231,131953543487662),(1232,15101239456),(1233,1040450275608510671),(1234,136905372827879),(1235,1612416770911297634),(1236,136905372336297),(1237,36574286084320138648584217),(1238,1441214007528054809),(1239,13892698187),(1240,37783211944479808920453149),(1241,123709823836361),(1242,37783211921949166332739613),(1243,3955354630054308924487659705122842),(1244,71946493730719355727982996201805127690),(1245,66498742218954119836795020),(1246,576512433712513080),(1247,58337607596431973335433262),(1248,114852565094406983399596124),(1249,1121528813870416093),(1250,828762948696940713),(1251,106114684551229),(1252,968380583989297286),(1253,2535600816706752625042968336105510),(1254,15975456864323064266808),(1255,963870387493060671),(1256,21270183513565901537836806884918157372),(1257,2170475350252355925755882562535503),(1258,105565331095615),(1259,9187564044322335940742),(1260,126457662546022),(1261,121510397894802),(1262,309521584070549424159477661725),(1263,16108003425),(1264,284758853980834210783664201807),(1265,132504104575136),(1266,8560329705972183711912),(1267,783692863468625966),(1268,106115221422141),(1269,106390195055573523063570461),(1270,4665484109441100853802643839713343),(1271,309521584070553927758970847288),(1272,136905573728345),(1273,1121523315976560841),(1274,70126220951343373106135234),(1275,1121502421899804825),(1276,1121523865866707160),(1277,9187564043226448634072),(1278,136905372664009),(1279,1121523865061171353),(1280,38689906390261073732845630),(1281,1121528813937426601),(1282,1612416766616059942),(1283,16443408573),(1284,15101263965),(1285,1013427025824710702),(1286,1121520016703463627),(1287,134702389682322),(1288,1540284404713799705),(1289,1044962122311327951),(1290,824258249020907674),(1291,124829228345221518832894039),(1292,7895990143215137570841),(1293,13577380167729594327144),(1294,1121515068766748853),(1295,136903627759817),(1296,14020088512500852293692),(1297,1612398074985767010),(1298,819750800968704143),(1299,111230362982074064168689772),(1300,1121502422705299616),(1301,9187564041576107311298),(1302,106393072761159820635758680),(1303,113812742340747),(1304,13825359969),(1305,10469777501),(1306,1085497268072095913),(1307,14564352146),(1308,1040450275608486035),(1309,75264524637588223578980520),(1310,100067437764751),(1311,1540294300586934359),(1312,12618090910408166268998),(1313,309521584070535900716010537016),(1314,104576031423286146071388186),(1315,119310904819913),(1316,13893157025),(1317,1080961229026295949),(1318,7969961822627082592394),(1319,113261912268854),(1320,824254950485901447),(1321,869294794446086198),(1322,131953609941046),(1323,131957033476281),(1324,113261912399926),(1325,131956429209654),(1326,1116992773347090489),(1327,1116992769656299574),(1328,819740898450972726),(1329,8412728729037172129949),(1330,8412728726288393060509),(1331,819754099772031030),(1332,13651153631026661310546),(1333,284755528844466903999616098330),(1334,1085471425857708201),(1335,1085463729074946190),(1336,118209714929718),(1337,8486322025257252274310),(1338,1044962122311000233),(1339,123705595478158),(1340,15100780686),(1341,1008919576027676806),(1342,13893157039),(1343,100065961099318),(1344,869291496448458905),(1345,106115020071065),(1346,7896075754493575372886),(1347,1049465169229701263),(1348,15532703509397612847192),(1349,1040428282691272873),(1350,869298644146520118),(1351,238048428548138),(1352,4612122919274464084030),(1353,1008923974476701785),(1354,1896072624640639014),(1355,1121523315976298665),(1356,16711950489),(1357,1008924523830001760),(1358,106664641511558),(1359,532376786146502467953674535046),(1360,123159127662688),(1361,1121528813870129327),(1362,7158124910807975280774),(1363,118211392954503),(1364,968387731553378443),(1365,14429536346),(1366,8523413684433464967302),(1367,103366039781537),(1368,9150666050929376960608),(1369,109415424518961254791659562),(1370,123155705282656),(1371,123709555335366),(1372,12282052632),(1373,1040455773166624934),(1374,1080944184179867727),(1375,69823804979453883109982342),(1376,12416393279),(1377,13651113095330943262802),(1378,131955220553818),(1379,15033311322),(1380,74962255757717230634647608),(1381,1116976276981891161),(1382,9150648038178524889256),(1383,8486335539904828006570),(1384,132504104665261),(1385,15034073202),(1387,247613398103490327562007363609),(1388,1121502422369697965),(1389,15034073212),(1390,15033983055),(1391,1121502422503882858),(1392,106114684641440),(1393,69521389052605890301542534),(1394,436900845263970329),(1395,4243165518152533098566),(1396,1080969473484251200),(1397,9150548930945954291766),(1398,100067235807295),(1399,136355548954721),(1400,36574286124867380446748728),(1401,7932883658303880609855),(1402,74959009283906837427200087),(1403,132503836164269),(1404,1121523865061171383),(1405,9187564045974489211056),(1406,1117015863091470423),(1407,128106460790951),(1408,65289078529539154387664921),(1409,1121523865866739928),(1410,1117015867252736089),(1411,68175828475979),(1412,7896134288640320413774),(1413,1008889886528970839),(1414,1008889887065841751),(1415,96768768655499),(1416,103916198355110),(1417,128104850071694),(1418,7932973746239615090822),(1419,8597218683924583137414),(1420,113812943519882),(1421,8560298174177856389209),(1422,1121522216330772632),(1423,6457112607209724887118),(1424,963875885588070463),(1425,8892199938323725557814),(1426,8412728725738905682080),(1427,113260167438364),(1428,869298094457921712),(1429,74962293214230104172232872),(1430,7121276478999942758446),(1431,16175112368),(1432,1035941172315086919),(1433,69521130766659259036942470),(1434,69521130766646064897409158),(1435,15034073201),(1436,1117019159747502185),(1437,114852565058373786857340957),(1438,851281496925151401),(1439,1121530463808970936),(1440,7158165463547801387146),(1441,873798944769032330),(1442,1121523863249158325),(1443,13892968583),(1444,1117019159076413545),(1445,4624869764775942602002249773301894),(1446,69520060747404500412448832),(1447,1116991675178483832),(1448,7121276479000144109688),(1449,113811735830666),(1450,12618581870389326774360),(1451,1540354232225103960),(1452,104576031423285595711594522),(1453,117655865303126),(1454,13355924648408021327914),(1455,8892199939422968733862),(1456,5030483292109766036076178774155320),(1457,1049442628838744233),(1458,8412584596255299461288),(1459,1121528811319910573),(1460,1121528811319910569),(1461,13651113095330339184727),(1462,309521584107469920160161439769),(1463,68917073748281861346967709),(1464,1116991675178483829),(1465,13825359985),(1466,16107815026),(1467,124806650757288),(1468,8855013669465511100478),(1469,1026919682631073959),(1470,8412526040113757872262),(1471,106115221545133),(1472,131949516464240),(1473,1116978477884440669),(1474,85770296508509),(1475,68915893012527261544734887),(1476,30225396227355194209665034),(1477,4949432886693967323635782427803794),(1478,9150404784419448447030),(1479,1121502422705234089),(1480,108203325485551235583762502),(1481,869292596027170963),(1482,12618117945200271351833),(1483,134704402981043),(1484,824258249020907659),(1485,103366375325843),(1486,284758551638698843234070356047),(1487,1085495065290563751),(1488,69823804974949733793865862),(1489,132506990420137),(1491,1040437628540108969),(1492,136904768422068),(1493,1441214007528112184),(1494,15101264029),(1495,123709488226505),(1496,810742502202212376),(1497,98967590600810),(1498,1026919682631098536),(1499,927840490828922958),(1500,8486430115490425069607),(1501,75264524642109965081100456),(1502,1974501),(1503,1085466477786890379),(1504,1035891143395270746),(1505,1008919573410086987),(1506,8892141388229699272872),(1507,8264825958693344084030),(1508,8264843986837359870045),(1509,1008905284121591904),(1510,1035926881885814886),(1511,38689426680319771282890794),(1512,9150620988537844391975),(1513,873799495061995695),(1514,576527279065669687),(1515,15101141145),(1516,123708011397262),(1517,123159664533590),(1518,74962256293718159898493070),(1519,113646922826765969847402552),(1520,1914089222441812010),(1521,8523413693231168536719),(1522,963855541670559830),(1523,8892294512816187367510),(1524,1080981564823355471),(1525,117661569523798),(1526,1085473625216540847),(1527,8892366571509669748870),(1528,106114684625049),(1529,1121502422705283232),(1530,616558824216758743311718809686),(1531,9187505493131147100320),(1532,75264044999739702894657693),(1533,9187505493130475733149),(1534,113261375774858),(1535,85770028097564),(1536,864744460675186750),(1537,9150404801458388541468),(1538,136347495702621),(1539,16107143265),(1540,188022797295683),(1541,932341341543014539),(1542,7600761188634916823101),(1543,108202661326189092844003375),(1544,7600761188636191891517),(1545,932341341542989959),(1546,113260167438429),(1547,9187527987483609186358),(1548,136905372475561),(1549,106394622792082213135155287),(1550,134705006960819),(1551,1080987064529297504),(1552,75264635291046463315312792),(1553,12987588762177347764312),(1555,7158165463545855164550),(1556,1008911881324986431),(1557,131955221332032),(1558,16106922077),(1559,1080949679992610877),(1560,309521584070562937157383077917),(1561,1693423836756484184),(1562,1085497268139008167),(1563,1121528813870317752),(1564,38689205319406831163392026),(1565,2535548817784198396374167327146018),(1566,132506654736553),(1567,544987236320862255),(1568,508958439301955644),(1569,9187451442787450806451),(1570,123159127523403),(1571,1080977168656080974),(1572,7600909833267183206428),(1573,16174784685),(1574,9150512902143969075257),(1575,74960116241692341310070841),(1576,810742502202245148),(1577,1080962878159519856),(1578,7114334301),(1579,8523413675636834746439),(1580,7084252339178893434944),(1581,1026919682966642856),(1582,100067236323391),(1583,16107815036),(1584,9150512885652569923662),(1585,871584748658466996424765325404),(1586,1116976278793887833),(1587,453127767263529811158693019736),(1588,927827291655610446),(1589,871584748658466996424765325403),(1590,963853891463290969),(1591,1121502422369706153),(1592,1085473625350676640),(1593,8486186877131357364311),(1594,614072667493867892439263985720),(1595,114857103412291026710872124),(1596,9150666047626010173529),(1597,1085494516742807721),(1598,106115221577904),(1599,1116958686003912803),(1600,69520355917831526730317998),(1601,132506654875817),(1602,1085494518219399344),(1603,9187564042674343698606),(1604,75264524642091823273533593),(1605,9187564043225643098295),(1606,75264487753107275481800878),(1607,316950433269073898224575283262),(1608,309521584107469937204672299037),(1609,9039913521744646299800),(1610,8855401009271242760281),(1611,131954684051553),(1612,1008923974476578905),(1613,1080981568514433113),(1614,309521584070648511599563440190),(1615,103372308125980642222866584),(1616,14765236319),(1617,1441222253865271343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eaa055c0d90155 0xf345224ad584e2 0x135e25984d6948b 0x2f521e5c3cb0b2d) (w 0x2cbc42b4597897e 0xf3e13983ce90af 0x321a172c3cd05c9 0x265e11089971912)) (q (w 0x10fc27b83c50c4d 0xf44131825f083e 0xaec0fd8406974b 0x2d3c27b862709ae) (w 0x80410c8647087e 0x2c144f180c518f6 0x135e1e8817d132e 0x2c1426b8ba50519))) (q (q (w 0x5f41e88c7b132e 0x254042818313c6 0x6a40df8c9e8307 0x135e568828b049a) (w 0x21d426b828708bd 0xc3c29e804705d6 0x1dcc1e989ed0ab2 0x60c568841f18ce)) (q (w 0x5f44cb8b0501b2 0x33406880dd07a2 0x5c45b041838122 0x934430845f083e) (w 0x864144828503f2 0x3340c18201043a 0x5f44cb8b0501b2 0x60e04a80dd07a2)))) (q (q (q (w 0x2dc46288c910c4d 0x97c0d48647169e 0xa34148824f04c6 0x27ac62844d793c6) (w 0xd407c824c90c3 0x35403e801f03f2 0x218405782630116 0x2c1424685a70abe)) (q (w 0x44c3238b4f16e2 0x80410e82190fc2 0xf444cb81e309ae 0x2540c189e302fa) (w 0x11441b98c668307 0x1bba26bc0911572 0x11fe64d832308fe 0x2dc4628843d113d))) (q (q (w 0x1f865d98c530c8e 0x2186048808b01f1 0x11fe0c180dd08fd 0x1a9a4f6c2b3106d) (w 0x2e9614a86c31482 0x1d0c3778b8111dd 0x2cf42234bab8bce 0x5f459ec28d0522)) (q (w 0x2eaa23fc47f0306 0x308c2ae875d0646 0x2eae1e88b050402 0x22c03e8a4b051d) (w 0x86410e80af04c6 0x60c5d54a4b843e 0x25423f821f0442 0x11fe0b88bb48307))))) (q (q (q (q (w 0x5825d5c0851609 0x10f43874bd582da 0x270450b85ae9847 0x1c3c55086f7083e) (w 0x10b2550c7150e2e 0x2d5a216c54d0b26 0x107c196842d0a7e 0x11cc372870f0dee)) (q (w 0x38406c87170e26 0x37457e87150306 0x2bf60c180e10dca 0x285a5f5cbeb0ddd) (w 0x11c45e1849906d6 0x107c19684a3073a 0x161c3e087fb0dee 0x10f420484570b0a))) (q (q (w 0x8844cb8711191a 0x5f438987170dca 0x2bf406c81830e1e 0x265e60e83d68b0f) (w 0x161a57ec4091435 0x292c146458781c2 0x1c440be8aa104c6 0x1b942c38b050306)) (q (w 0x60c38980850306 0x2f2c10c85049543 0x60c5508c7113c6 0xf841e54aa18b0e) (w 0xf7c4d08398984b 0x292c644c81f18f7 0x2a840be8085167a 0x14f45ca4aa18b0e)))) (q (q (q (w 0x189c477859f0a7b 0x2ec45b88b4f09ee 0x2cf61008219087e 0xecc510853d0b5d) (w 0x2ec45a784f70c4e 0x97c628843f0c8e 0x2cf4146824f04c6 0x2a840428c7113c6)) (q (w 0x24ac59c453d8b0e 0xdd43134aa18f6a 0x2d3a59ecc751762 0x10fa646c26104be) (w 0x2d3a648c26104be 0x2cf61008219167a 0xd54004800f0025 0x121412f8c6f0226))) (q (q (w 0x4e0b9822110aa 0xa421aac17d088d 0x884514ca290026 0x14f62c3853d1937) (w 0xd7c51f82bd0df9 0xf7c5238c7a8b0f 0x30243534c9f920e 0x684070897c994b)) (q (w 0x25f40908b10994f 0x87429e8ca70516 0xeac1e24b1181c2 0x32a60af8860994f) (w 0x7f41264cab90e6 0x4a458f80b7195b 0x17c655819b1736 0x135c3584cab860a)))))) (q (q (q (q (q (w 0x135e0af818d1686 0x32b60cd80cd1959 0x32b4029805914f5 0x107c65584d71736) (w 0x70c07d44d781b2 0x13c12682a91957 0x65c02980cf00b2 0x2d8459e404f82b2)) (q (w 0xa2c02782011796 0x25f458884d71652 0x37406c841f0a7a 0x2bc41918b80809f) (w 0x2db462844d7985a 0x2bc65b886471762 0x2a863da8aa11691 0x2cf637583750bc5))) (q (q (w 0x1152027c0e1009d 0x314c1dc83711362 0x31443138b710c8e 0x98c12f82611796) (w 0x26c222ac78f049e 0x2c4422a478f88e6 0x1dac5e64455809e 0xdd425285b50eba)) (q (w 0x191c6298bb1087a 0x9845d9862716e2 0x32343b5c24f04be 0x97c13089269363) (w 0x4ac425837e9693 0x115407489b11692 0x2c440278285050e 0x85c5b6404f8a7a)))) (q (q (q (w 0x184c32b84730996 0x96c12e86630cb2 0x7dc067824c842f 0x13940b88195032e) (w 0x69410c845f165e 0x85a0fbc8b91042 0x11cc4a783d904ea 0x199c32b85cd0be2)) (q (w 0x9dc0f181f70cc6 0x37406c81f70cca 0x14f402780dd160a 0x195c3c785f083ef) (w 0x85e33183d90cce 0x2cbc5b280d110a5 0x85c332425b850e 0x13c29e8b0504b6))) (q (q (w 0x3740fb8263049e 0x7de595845e809f 0x2f2a027c0e1009d 0x8645a88c7515e2) (w 0x6740d0828d0402 0x85e58281a11362 0x2f2c5a78af118e9 0xa441308201043a)) (q (w 0x2c1410b88f5051e 0x16d41b88a88842f 0x1f845a78b7109be 0x97c3ff8c531796) (w 0xa441468b7f0342 0x85e4be8217043e 0x3141dd89690855 0x2eca12dc12b1096))))) (q (q (q (q (w 0x2c144018c530b12 0x5245a8819d169a 0xa3c49b82010432 0x96c10b8263051a) (w 0x14f44be804f04ee 0x9d610c828c842f 0x14f422ac81f0701 0x132e0278217120e)) (q (w 0x314c31383750b11 0x2d345d988031762 0xa34100821916a2 0x137e0ce81a104ee) (w 0x14f426581a11362 0x96c22a44cb809e 0x13c29e89070996 0x137a10bc085042e))) (q (q (w 0xa3449b8a4b04b6 0x13c29e821704c6 0x2d3c12d876a842f 0x98410f821d165a) (w 0x85c47a828f0522 0x2b2210bc04f0a7a 0x2d244df421d9542 0x69447a8bc4843f)) (q (w 0x85c4f18c71043e 0x1bd2027c53d009e 0x1fca10bc71706e2 0x254027421f84d6) (w 0xfe400e82c4809f 0xa74155839a803b 0x122c2058bcc84b7 0x111a135cc5316e2)))) (q (q (q (w 0x2af4311439b8286 0x132e4e2897888ab 0x2f2a26fc9d90e61 0x14f63138b4f06e2) (w 0x1d0c37783710e21 0x1dae1d687048b13 0x96a3c7c1591769 0x2c3a12dc2a70542)) (q (w 0x102c3ed47e18242 0x31943ad859f0bd2 0x8743b6837d0eae 0x1f3410a85ca8eb7) (w 0x25f413887988fb7 0x2c145bc479987a2 0x327434e47f387a2 0x1e643f948038d42))) (q (q (w 0x200c34d4799809e 0x99c12647f38d2e 0x66c0d981fd1007 0x14c0af8571116a) (w 0x2dc06a80eb016e 0x13c26b87db00a6 0x22c3cc83d1160a 0x17b42ce85da89af)) (q (w 0x2c143f9875b042a 0x25402784d707a2 0x9c433044d7810a 0x1674380475b8d36) (w 0xeb41e247998e8a 0x1fce4398aa48fb7 0x214e04a83d11755 0x22e605a80af0a4d))))))) (q (q (q (q (q (q (w 0x8f2044c0890b95 0x309c08081050136 0x1a3a044c25b0112 0x2d64345409b98b2) (w 0x149212dc6990d1e 0x2bba483c0b7016a 0x2dc29444d789ae 0x1f6c34e4937816a)) (q (w 0x1e94126494f8d1e 0xf2c1e281b50756 0x225402a830f008e 0x1a64346869707c2) (w 0x1a341b8894f0bea 0x3aa3d2c69d0d1e 0x15406a8895810a 0x24924a7c3d1009e))) (q (q (w 0x216432983d30ff2 0xdc44c2485987a2 0x253c42c82710ee6 0x225644a84ee90b3) (w 0x2904492c0550f2d 0x1e4c49785450bf6 0x17f4306827106e2 0x253e1d685f10c0e)) (q (w 0x145c49c80850bb5 0x253c32a82710eda 0x13c1e8889510b2 0x22564aa83c490b3) (w 0x176249cc6630ca6 0x85415d85e91482 0x147c3f48ca30622 0x24e413884eb0b7e)))) (q (q (q (w 0x1540a080d7160a 0x9c44a5493987a2 0xd5e1ab80c89297 0x253e3b685591459) (w 0x10fc1e283ab0c8d 0x302c0cf8b990c4e 0xc3c49c8571008e 0x21640428b0500aa)) (q (w 0xf4426b804f0f4a 0x252e4a5894e9273 0x2e6445a819f177d 0x252c0af80530ae2) (w 0x21640428b051272 0xf4426b804f0f4a 0x252e15e86dc9273 0x190613886411945))) (q (q (w 0x22d45cc819f09ed 0x253e0af80530ae2 0x8544a786410ca9 0x216404289390bb6) (w 0x25426b804f0f4a 0xcc417a81ba89af 0x94c216895b08d6 0x254463b821716b6)) (q (w 0x1db42d785bf0b2a 0x1e9637886e70d4e 0x30c23a9c0470ea5 0x216638385ff083e) (w 0x6ea3d2c3e10f49 0x18c500846f08ee 0x1cdc3e583e1065a 0xea462a86f50e92))))) (q (q (q (q (w 0x16745d28c33074e 0x1d743c985450ee6 0x1e92031c5bf0b2a 0x1bac37886ed0756) (w 0xe9e19685488377 0x319c1d5808b0f95 0x1a321d4c4d710a6 0xdc41bb82170376)) (q (w 0x1a62031c3d100c6 0x6ee34b869d0ef2 0xea426b808b0c55 0xd7c4a587328753) (w 0x84c13f4477947e 0x135e0d187e08427 0xab415a82fb11a9 0x23ba2a4c8370616))) (q (q (w 0x4840ca47a5842a 0x202c34547e18346 0x24e605b83a890a7 0x2d431585830f59) (w 0x1f1c42c4583814a 0x160c031868f0e06 0x2d4044406387a2 0x13c0f1893900c6)) (q (w 0x1522031c3a907a2 0xf845ae40898576 0xf141d5874a8753 0x1bcc0428b050e8e) (w 0x18c38283d1012a 0x160e1eb850c80c7 0x6640cd81490f1d 0x1f1e12c8a428f1f)))) (q (q (q (w 0x123a42cc0c5080d 0x15943ae83f706f6 0x218c19085170a36 0xc8610a84ab0816) (w 0x1b5a1bdc0050889 0x1b6a49cc6fd079a 0x16324a5c701079a 0xdea2c6c8c3079a)) (q (w 0x17c3f9437b812e 0x16a428f88628fe7 0xc9c4b948ab9156 0x260c56184890576) (w 0x16d42b285bb0eba 0x102c1f084ab0b5e 0xda24a7c4731382 0x8f24aac2a1053a))) (q (q (w 0x4140808c27010a 0x25a62c887c8847b 0x35426a80db0bfa 0x154376878b17b2) (w 0x247401586e30a1a 0x25ce04a802b08a2 0x25ce4b980951211 0x17162e283ef067d)) (q (w 0xbf444c83ef0bdd 0x17be2a482c911aa 0x5ac05f82ad1131 0x8544ee49798a92) (w 0x328407085fd09aa 0xac371850d07ba 0x25cc1bd89789307 0x1e0c175844492f3)))))) (q (q (q (q (q (w 0x1aa43ef850d11ca 0x2b8a222c9790056 0xdec22283d713fa 0xac35489730a1a) (w 0x1116484809512f2 0x25ce38383cd0dc1 0x1bb2222c0950889 0x3842fe84d512d2)) (q (w 0xac371850d01b6 0x25e60428c9e92d3 0xef24c2c50d12d2 0xe4446d830f00aa) (w 0x25a41ef83dd130a 0xdee28687df06f6 0x11843d1844b0355 0x1bcc4d2841911ca))) (q (q (w 0x1bc43e489471306 0x37c0708919018a 0x1f7c1eb83dd06d6 0x1bbc28684450d52) (w 0x1f221dec02b06f6 0x135410a8b5b136a 0x36c07089190bfa 0xac28684af01be)) (q (w 0x143437989790f47 0x25e61de83a50056 0x269420c82fd1131 0xdec37783bd12f2) (w 0xdee48484450056 0x28e452680fd1575 0x2541bd42cf859e 0x17ec1e685fe86f7)))) (q (q (q (w 0x9642c6875e877b 0xbec51e845e888b 0x1dfc55d88270f3a 0xb3a4bcc0c50f02) (w 0xb3e3bf879d05d6 0x1c7413588791381 0x1c8439687250e52 0x9ae088810b021e)) (q (w 0x21e63bf82f90f39 0x12ac43d45ef8bde 0x141e474850690f7 0x1ccc30387c70e6d) (w 0x23a652c867e8f8f 0x12bc5c08c2f0ebd 0x143407084d501b6 0x11144b9475f9156))) (q (q (w 0x5447d4445895e 0xef2455c00b0022 0x135406d8445888a 0x240444b88f906d6) (w 0xf74070838906f6 0x444048fb8a1a 0x26161bd89009307 0x69404983651559)) (q (w 0x237417e837b11aa 0x1fec253824f051e 0x8341b5848d0b42 0x25cc1d283890082) (w 0x23e447988ab0b1a 0x23ec1ea84ab130a 0xf3437f49b18a1a 0x252c623843d136b))))) (q (q (q (q (w 0x1fec25189b11297 0x1634062848d0b42 0x8341d2836b0956 0x25cc1c4804111f2) (w 0x168647d89850a1a 0x135446e83c10889 0xdac47988ab0b42 0xe2402088f9041a)) (q (w 0x111647d89850a1a 0x14322d0c9b50db1 0x11142c148fb9332 0x9642c6886e8b07) (w 0x160c1d28a63077a 0x23e4455820912e6 0x23ec26a890111e6 0xdec28684af088a))) (q (q (w 0xdd42eb44459212 0x37c52e82e88b07 0x16361bd850d095e 0x1cb430285570ea9) (w 0x1c0a3aac6fb0e3a 0x11cc5c0873b0aae 0x102c43d48f997fe 0x30bc3048607087a)) (q (w 0x12bc47c886f04b2 0x159408f83f890f7 0x2ce41f085170642 0x1cfc3a2873710c6) (w 0x21ec3a4872b0d0a 0xe942f780410f02 0x36c0628359060a 0x37c07084d514ba)))) (q (q (q (w 0x152208fc37b0a1a 0x1f1c3af844506ca 0x47c1eb836b12f2 0x37c07084d514ba) (w 0xdec28684af01b6 0x253c00b411f888a 0x148428a87cb0a4a 0xc3c4b28055011a)) (q (w 0x25e41d285ef11b6 0x143408f83df07ba 0x235208fc44506f6 0x1fec254843b12f2) (w 0x16342ab85190e86 0x2e0c26a889704b2 0x36c06f80e10c1e 0x1c14222850d0956))) (q (q (w 0x1cf43a5837b0d06 0x1542944321823e 0x236c046830f12ca 0x47c19083df07ba) (w 0x1d5208fc4450a1a 0x37c07084d5112e 0xdec33c850d01b6 0x8345de826a8643)) (q (w 0xf741c483a50082 0x19e43ce832107be 0x12ac08f82b50e52 0x47e222837b0a1a) (w 0x1bca135c045061d 0xe9408f802b0f46 0xc8628683d707be 0x13522c6c00505dd)))))))) (q (q (q (q (q (q (q (w 0x38445b85fd13ba 0x17be379850d01b6 0xc3c4b280550f59 0x31ec1ee808111b6) (w 0xdac222850d0bde 0x1b8c3ef87dd0642 0x47c01586f106f6 0xdec3f182ee8643)) (q (w 0x47c19087c8888b 0xc8602d8876823f 0xf3636e83cd0e05 0xf5c1ef80db1199) (w 0x143408f8909070a 0x47c2868baf0bdf 0x1bcc1d287a28eab 0xf5a3afc02b0eaa))) (q (q (w 0x17bc156875f148e 0x1d5464f811f0a1a 0x17bc08f850d17ae 0x17be4f38662823f) (w 0x1d5604e807315ad 0x444085823510a9 0xd1c15d89908ebf 0x24e44cd83e107ee)) (q (w 0x22ac2d0894b13f6 0x27e42048973079a 0x12a447989090a1a 0x96425585190ff6) (w 0xba428b8565074a 0x81c1de84af12e6 0xf54466837b1202 0x135406f804101b6)))) (q (q (q (w 0xef608f850d01c2 0x24221e6c41913e9 0x143408f83bd12ee 0x2aa450682ee877b) (w 0x47c1bd850d1136 0x434435845e8b43 0x126425482350876 0x21bc28c84710ff6)) (q (w 0x12bc255825905d2 0x135406f811f06f6 0x14341ea83a501c2 0x4743a68ca28f3b) (w 0x181c2f8874d87c2 0x1e8e25586090c1a 0x1cfc39b874d0ccd 0x12ac3d1879d0e92))) (q (q (w 0x27ec20484d501b6 0x3843af89f9084a 0xf5408f837b01be 0x1e742f9474d8a1a) (w 0x109406d874d0d0a 0x37c070875f13f2 0x14341ea811f06f6 0x17cc23885b68e9b)) (q (w 0x80410384990d0a 0x12bc25585a10e9a 0x1041d284d501b6 0x47c06f80e1077a) (w 0x10628683d506f6 0x287c02082cf0a0d 0xf541de886d05a2 0x143406f80e10ebe))))) (q (q (q (q (w 0x1112020c37b023e 0x23344fd82db05f2 0x3843af83d501b6 0x47c1de86a901be) (w 0xdec01580410a1a 0xb3c4b4891c859f 0x2ef451540418082 0xaec53e8916859f)) (q (w 0xf841fc83f7023a 0x269422d89150812 0x15943fd84a90876 0x155c28b8519123a) (w 0x12ac1d9825905d2 0x1bc437183bd095e 0x81c01580db0bfa 0x37c48c837b0fba))) (q (q (w 0x135408f804112ee 0x1bb437a850d01c2 0x47c02089770056 0x50c4d440418a1a) (w 0x2eec20c8403077b 0x111c24989e4888b 0x24742c884d50e36 0x1b8c16d80c51386)) (q (w 0x226c3e4837b0dda 0x2fe42fe839111b6 0xf743ef86a91212 0x1041ef83870056) (w 0xf6a015c11f0a1a 0x3841ed404181be 0xdee0af8a72823f 0xae21edc90d0131)))) (q (q (q (w 0x19a2255c7210d82 0x12cc3a244af912e 0x291438344d58976 0x1792283c73f0dc2) (w 0x12d43a1450d841a 0xc5c3a245578966 0x1686015862e8b23 0x9122dbc0931539)) (q (w 0xac5e7462f8352 0x1e7601589d08e9b 0x1a6a074c0e907bd 0x9123d1c4b50972) (w 0x1d2a285c22f0a16 0x308c38847c789aa 0x1f760d082448f93 0xa323efc02b0ee5))) (q (q (w 0xb9c4994863839e 0x21de52e827e90df 0xac37b8acb0ee5 0x42c1f789e48ee7) (w 0x12f43b9487b87da 0xf4a3b9c7050dee 0xac2dc43d38056 0x1d2c25f86a08b73)) (q (w 0x30343704825904a 0x22ae138827c912f 0x1a3a2abc5570f8d 0x28ea3e3c7070972) (w 0x22aa466caf9084a 0x1ef445548f384b2 0x1b4c25b86e08f7b 0xb54096840691f3)))))) (q (q (q (q (q (w 0x1f263e4871685ab 0x1a823dec7bd1191 0x3e2207c7a3081e 0xac2cb47a382be) (w 0x23ee0158c3e8b2f 0x24061a3834d12e1 0x2426398811d0cfd 0x24562608c1f0e2d)) (q (w 0x24b247bc8f711f9 0x240416c49178056 0x230c36f490192e2 0x1da601587689233) (w 0x25e04b808f01f1 0xe821adc02b06b5 0xac1cf43a18056 0xe76015839c873f))) (q (q (w 0xd821afc02b06bd 0xac1ae43618056 0xe8e01583a286bb 0x1d62183c02b060d) (w 0xac26d47598056 0x2476015892a89b7 0x2582495c02b12bd 0xac3b6492d8056)) (q (w 0x1dc601587708edb 0x16fa275c02b09d5 0xac4a845bf8056 0x1e4e01587929273) (w 0xf62258c02b0961 0xac3bc43d98056 0x252e0158a008ef3 0x1dea4a7c02b15c9)))) (q (q (q (w 0xac4ad477b8056 0x16f601585bc92a3 0x15ba4adc02b1521 0xac27e456f8056) (w 0x257e0158c3889fb 0x318a4b0c02b1811 0xac63549698056 0x25e60158c4092e7)) (q (w 0x8720c1c02b0305 0xac647421d8056 0x161e0158586930b 0x1d9a4cdc02b13d5) (w 0xac3da47678056 0x254e01589528f6b 0x10b24d8c02b1949 0xac027442d8056))) (q (q (w 0x1ea601587a8809f 0x6ea320c02b0c81 0xac12d41bb8056 0x11de015847684b7) (w 0x1f0a4dac02b1379 0xac03147c38056 0x18e00f8a508057 0xaf44dec2e7060d)) (q (w 0x271625b8748937f 0xb6a426c84d07b1 0x1a724e8c2fd134a 0x27763a484b901c2) (w 0x116c21f84930a09 0x215c17e81a9034e 0x1c941ef83dd11ca 0x1d2425c869d0d8a))))) (q (q (q (q (w 0x109432549dd93ba 0x279e1148a1c8c97 0x1a324f5c54506bd 0xd6a500c6f50972) (w 0x16ae59887370b56 0x287634284b90cd1 0x28ae39b84b90d2d 0x17d2418c83106b5)) (q (w 0xa741e64a2d81b6 0x12e434a43cd8b62 0x12e43444a398e5a 0x1edc1834a3b8d9a) (w 0x4743f8835e9487 0x15a418347f1895a 0x12e43454569857a 0x142694a478dc2))) (q (q (w 0x1cfa269cae305b6 0x7741b44a4b8972 0xf8c23141dd8616 0x4d2526c1070292) (w 0xaf43f84a518042 0x8bc11484e494b3 0x65c0108bee9513 0x2a1c0cb4a91832a)) (q (w 0x32c1eb4a87832a 0xf5c31a83c28197 0x314c25a86468787 0x2a8611782290c6b) (w 0x2eea561c4b50e91 0xde42954aa39546 0x2b2e0ed82349593 0xef620c83bd0775)))) (q (q (q (w 0x18c571c0c505ad 0xdfe095837f02da 0x6ca468c8d108ad 0x5dc49a4ae5967e) (w 0x4fc20a4177934a 0x20c0408520882b 0x2bc615d835e95df 0x29ba57ccaf9009d)) (q (w 0x25141ee4b1180a6 0x251621e876d0b5e 0x932595c7fb1271 0x9c44bc4b2d829e) (w 0x1fa44b7835a92f3 0x220c1d283070a66 0xb9c2e082bd05ce 0xdcc535435b857a))) (q (q (w 0x29ae51f868e92df 0x2ce6609805701f5 0x2e6405988030fa1 0x200e196835a8167) (w 0x1fac4774b4d8d32 0x1a3c1ad86988fd7 0x2d34345435b908a 0x2e5423987ea91df)) (q (w 0x1a5c59a88ee8fd7 0x23be347825506b2 0x102420c8a1b0d35 0x10da50dc4ad0806) (w 0x1a6c4d7c43d135e 0x286c1ff818b08c2 0xd842a1858b0afa 0x1a3c19683110576))))))) (q (q (q (q (q (q (w 0x2d3634c814f0d42 0x28b634883b31459 0x1fa42a98a11073a 0x1a6a5a8c57b0afe) (w 0x10dc21d843d132a 0xb5c173818b16a2 0x53c34c8b4d0d16 0x8d40eb86a1049a)) (q (w 0x9541ac88ef152e 0xcb411b85d10272 0x1c34e80c50d1e 0x20403580b5001a) (w 0x2656045813901a2 0x2b925a6c3730fb5 0x152c3e8869f03be 0x1a8445a819711de))) (q (q (w 0x1c12188b30d3a 0x1a3c2e88669001a 0xeac5164ae584aa 0x30dc53e8c2a945b) (w 0xd741b0836b0576 0x11c4516842d0a7e 0x1a7c54b87d103c2 0x1a7447786a10a96)) (q (w 0x9340ac80c5108a 0x2654347869915ca 0x95409c85d101a2 0x1ac03380810cd2) (w 0x1c00680b50116 0x162c50d48ef895a 0xe7434b869f0aa2 0xcb4401854b018a)))) (q (q (q (w 0x28b434e869905ce 0x9434781390cd2 0x29f434580830ba2 0x95447787cd004e) (w 0x2bfc64b45518d42 0x1a7c09a849b186e 0x1f6c1b8819b116a 0x2842fa86910d3a)) (q (w 0x1f8c56080d701be 0x1a3c2a8800502be 0x21fc12a8359095a 0x235a2a8c13911de) (w 0x1a2c16b81fb186e 0x31404883590c7a 0x17441ba869f06d6 0x1a2a31ec551010a))) (q (q (w 0x18f434b830f06b6 0x15341ce463d81a2 0x28b419682e70a7e 0x1a8443fc699147e) (w 0x1a3c31e869d0d16 0x2b9a31ec0d1061e 0x3443508a2d0f2e 0x235e34e863d05c6)) (q (w 0x281c1b5837511d9 0x7f4350824d10fe 0xacc34b82d703f6 0x235c34582ed1006) (w 0x2142e888c706b2 0x11c062869d0d32 0x154404887cd0c7a 0x17d231ec68f11de))))) (q (q (q (q (w 0x1534059839d0766 0x2e8416b853f03fa 0x1a5c51f82e70d42 0x3141ad868f108a) (w 0x154409803f0d3a 0x1f34463835901aa 0x154434c88ef0122 0xdac58040b38c7a)) (q (w 0x2142e8863d0166 0x1fe41af40b38aa2 0x12b41b9899b06b7 0x18f609584068aa3) (w 0x17023fcc2d314f9 0x24c463480385ce 0x4e243fc0b30d1a 0x25434648d7812a))) (q (q (w 0x2343e648ed8166 0x23be059868d0126 0x1a34046836311a5 0xaec4de48d38166) (w 0x14bc4d183690d16 0x28844f785af06d6 0x77c59f869f095e 0x9b40d98135145a)) (q (w 0x66c45a869d0d42 0x93412781971166 0x24c06888ef02be 0x1a3c06f80db00de) (w 0x1a3446b887f0d32 0x234c47682550166 0x9742208ad68a5f 0x10b451084a30656)))) (q (q (q (w 0x11cc0f885090ff6 0x6cc59f869f095e 0x4d408681c7145a 0x7143508699022a) (w 0x66c45a869d141e 0x1a1c30d8693032e 0x36c2fa806f095a 0x1a3c33480df0ba2)) (q (w 0x3440468093036a 0x14bc2db815f11ae 0x95434480b30d1a 0x23ba0e2c88311da) (w 0x25412a868b1552 0x2ce0e280b30d1a 0xe8a0e2c32d122d 0xf844e941f1865a))) (q (q (w 0x106406289f484bb 0x28ec06d8bfa8a13 0x14be3e28a39104a 0x344188802702d5) (w 0x239419f82fb134a 0x103c1c38a391476 0x255a2dbc7c5104a 0x21ac0d584970212)) (q (w 0x226c20c8177126a 0xe441c385b705b6 0x103c3e288251476 0xf7417c89d08b6f) (w 0x23941c883870b6e 0x103c51c88251476 0xf8439f45b78f8a 0xcb439b84090b56)))))) (q (q (q (q (q (w 0xbf43e389a508b6 0xe1c500836b13ba 0x28e44128a3b11ca 0x16ae2db87c5081e) (w 0x4543e3832d1061 0x6ac02980390336 0x10242128175009a 0x277422d845f0606)) (q (w 0x23941c38a0106d6 0x103c51c88251476 0x27843e3404d8f8a 0x10ec20789dd0e7e) (w 0xe1c5008b31009a 0x16ac39b87c5104a 0x14bc2db8a4706d6 0xe1c2078a3b0a12))) (q (q (w 0x1362db87c5104a 0xf8422d84090ad1 0xb8c52389dd0e7e 0x13417d89a50e6e) (w 0x103c51c8a3b11ca 0x1f1441283871402 0x28b41ee404d8b6e 0x6aa181c4b9074a)) (q (w 0x5dc49a84030286 0x1a2c3c1889b0832 0x14261c382e305ce 0x16c24989d7101d) (w 0xc2c188833f05d6 0xdac51f452f94fa 0x103c4ee83871402 0xe722b4c7c5104a)))) (q (q (q (w 0x15a429f854d0a12 0x13425c86990606 0xe1c500832d018a 0x1f14412840f13ba) (w 0x28e4581404d8f8e 0xc0e3e28825009a 0xc0c21189fb09a5 0xf5c51c8a3b104a)) (q (w 0xc0e026840f0f8a 0xcb412e8a4b0d31 0x280449d84090f8e 0x28ac1d28303148e) (w 0x277451c83d713f6 0x2094207804d0f8a 0x3c0048b4a84bb 0x41455483d88607))) (q (q (w 0x23450e82351142 0x102451584ad012a 0xaec16889f9084a 0x28ec4fd890103ba) (w 0x27c20789fd1472 0xd4c24c820107be 0x209412e87c507ae 0x17c43541dd809a)) (q (w 0x257411a44b9821a 0x17c0d544b98972 0x120e24c8483021a 0xc3c24180950971) (w 0x7741e182b9141a 0x28ec4fd890114ca 0x28e41eb89f9084a 0x1343e2825d13fa))))) (q (q (q (q (w 0x2ed2026c40f104a 0xd720eec2330456 0x8ce08e83f9105e 0xe0c05d858d0f05) (w 0x291212ec86d106e 0x106415143c38aa6 0x120e52e84ae881f 0xae446e82e113e9)) (q (w 0xfe44178476895f 0xc1a25cc1d1022a 0x14262bf84d38a6e 0x262a16cc2d90665) (w 0x15a620c83338546 0xd821cfc32d073d 0x9541ec457f865a 0x16ae626868a8b1b))) (q (q (w 0xd822dbc4b50dc1 0x2cac25246898a8a 0x1f1e46589388f8b 0x9fa407c9cd09d5) (w 0x2d92412c277009a 0x187425848319502 0x21fe25a86f48c3b 0x1e9e3d38a6307b9)) (q (w 0xf4a441ca830f35 0x75c5a248cb8756 0x23b65f3893491a7 0x23be12f82610c4d) (w 0x125624a8acb0935 0x1f124aec57d0961 0x2f6a3e2c43d096a 0x29440ca498b81c2)))) (q (q (q (w 0x21fc27e4995832e 0x31da4dec6530ce2 0x1bcc48e87f513d2 0x2736378876d0b5e) (w 0x23cc346871b088d 0xdac4e68bfb0bfa 0x1aa41ee83df074a 0x13ac28f86530dd2)) (q (w 0x26f43758453139e 0x17644d6868c937b 0x147c4de80df01c2 0x21fc4e7867109d6) (w 0x27924d6cbdb0dea 0x5161dd80c5028a 0x1aa40a28afd0dd9 0x273c258858b135a))) (q (q (w 0x47437586f5096a 0x7ca2c5c6530ce2 0x26f633884eb0a22 0x12d44d68201139e) (w 0x1db22c5c58b0dea 0x23424d6cb21009a 0x80402686ed087a 0x1bd44d685850fea)) (q (w 0x1b9446586e291a3 0x1bd4468836b072a 0x81c2ec87f5009a 0x26b42ac868d0ce2) (w 0x26b60968c1291a3 0x2c8434688d11369 0x38414648d1809a 0xa424e6c17d0ffe))))))))) (q (q (q (q (q (q (q (q (w 0x1b944e689d181c2 0x162c4de82010646 0x262c09c49bd91a2 0x234443f89bd1317) (w 0x87c01b88fc937b 0x1b942fe8a8501ce 0x27041d283ab0766 0x1bc4376858b0de6)) (q (w 0x1db42d786e30dea 0x2fd201bc87f1316 0x1b942fe80e7043e 0x27065c783ab0766) (w 0x189c0ac819d0329 0x26142388a270452 0x10f401b8b8f1382 0x1db437a86e30b0a))) (q (q (w 0x4542c5898b10fe 0x1b9201bc6ed137a 0x454444487f81c2 0x5f401b87ff137a) (w 0x237a01bc8d10b16 0x2dc5f2458b8212 0x73c230818b049a 0x23b437947ff91a6)) (q (w 0xa424b87ff11a3 0x1bcc20c84030802 0x23460ed88d08fff 0x118419f8a3d061d) (w 0x1ffc4688c3713ea 0x1bcc20c84030d52 0x1d823ffc0370dde 0x9323b0c68d0fea)))) (q (q (q (w 0x17f412781b50162 0x1444174827b03da 0x1fd424585a90a3e 0x12143388b210d1a) (w 0x2d401e40b18966 0x1aa40f681b5049a 0x1b9213dc195022a 0x2b0402f80e112e6)) (q (w 0x169c288855f04f6 0xa3c100848b0b52 0x19c405888ef1042 0x8437a84b3090a) (w 0x1bbc0ca8115032e 0x1bbc545885f006e 0x165c3464021806e 0x1b8c01081a50163))) (q (q (w 0x8601b86ef0ce2 0x122c13dc4090775 0x1fd413f851b0eba 0x6940c58b210d1a) (w 0x121401b86ef0d52 0xeac3b4427f8966 0x39c10086e5160a 0x121447a8a831042)) (q (w 0x3943d340e78966 0x1214590876081cb 0x157c4a4887e8a37 0xecc2cf85a70eda) (w 0x89c2fe848b0bb2 0x1b8c41080e70402 0x146c47a84b30486 0x30f423086270812))))) (q (q (q (q (w 0x2d6c010815904fe 0xdc37787ff0966 0x222414540218dea 0x39e230814d028e) (w 0x694242815903ee 0x146e0d28a9084ff 0x2c401b86ef04fe 0x105a058c0210ce2)) (q (w 0x2564235857503ce 0x16e43bb8595040a 0xf8425885bf136a 0x1bac31286e70dda) (w 0x19c40268b210d1a 0x8437a80370de2 0x23bc14541e78162 0x1ba40ac89a91512))) (q (q (w 0x79c13fc51b034a 0xdc37780b10de6 0x9fc37740b18042 0xcc21a41e7806e) (w 0x15f4102849f0866 0xf8425889b50b72 0x134590868d0dda 0x11cc23d86f303ce)) (q (w 0x1bd401086eb0162 0x5f437886710dce 0x255c61b4021818a 0x2f7c3794033967e) (w 0xa2c10082290163 0x222a0f3c62711de 0x534379828b16b6 0x1bd420481e7084a)))) (q (q (q (w 0x1b8a0f3c43b08b2 0x6e437988910662 0x46c37588851776 0x71c0c384fd022e) (w 0x69c0d481850c4e 0x1bbc33886a70dce 0x136406286f1006e 0x273c2df859509d6)) (q (w 0x2c208bc0210ca6 0xb9c21983e11056 0x79c4ce82010dc6 0x118422f84090876) (w 0xdc37786f5022e 0x16bc2cf86ed0de2 0x273c258857d0eda 0x100a058c0210d9e))) (q (q (w 0x13f408a86eb1056 0x13642cb86f3030e 0x31401b867109d6 0x1a340108653139e) (w 0x28f41dd40b18162 0xcfc156830f05b6 0x118405886a91132 0x194a058c0370dde)) (q (w 0x8434687f50c82 0xdc37780b10832 0x167c45b848a822f 0xa3208dc6f30eda) (w 0x1db408d859f12ce 0x19c408b88ef16b6 0x10742048021139e 0x1bbc05884190de6)))))) (q (q (q (q (q (w 0x13f433840b1806e 0x8405886eb0ca6 0x18bc4778bf48043 0x1bcc37280e113c6) (w 0x1bd402684b3096e 0x8601b86ef0042 0x266a01bc2e70c39 0x89c41040b19152)) (q (w 0x1fdc1dc87a8822f 0x1a0434286830cea 0x139208dc82d0be6 0x96a0f3c26704ca) (w 0xb9c1d14205908a 0x19cc337867d065a 0xe8e12c85b884ff 0x4e220bc2f90615))) (q (q (w 0x52462d447b81be 0xf7224fc28f051a 0x27ac3c9451b90ae 0x254230ec2bd0b53) (w 0xb7446d46e988e6 0x155a16ec30f0622 0x1b6a3b0c3df070e 0x1cc6398878314b2)) (q (w 0x4c330867f0776 0x50c0d0814b051a 0x134360822f048a 0x132009c36b0dde) (w 0x1cc437747a79222 0x674330814506d6 0x19fc52b804d0d82 0x314c3d38221071e)))) (q (q (q (w 0xbe402687610026 0xf7c39086c111ca 0x8a4282401387ba 0x155c009804d071f) (w 0x13407080138e22 0xe1c48047318e22 0x1d643a2476192ee 0xcb440147f58c16)) (q (w 0x243c0b98c528fff 0x13a401c1d7032a 0x15c4292482b8aae 0x52443fc08b0122) (w 0x6cc587414998a6 0x222e3608b429113 0x222c00f808b0a49 0x4240fd88891117))) (q (q (w 0x9320a4c1490432 0x1c843c7880301a6 0x56408681f903f6 0x241c12640d38292) (w 0x14c031819b03fa 0x18e0318b9b0a4a 0x48443f81730365 0x13c031823f03fe)) (q (w 0x32a2031c0d30aae 0x2302031c0630d82 0x16fc30e88d906d6 0x1fba0a4c2bd07c2) (w 0x7f4126885b03be 0x14483806301a6 0x222c0af8053107a 0x222c0af80530336))))) (q (q (q (q (w 0x1cfc1d9860880c7 0x8664ae843881a7 0x1c523c7c0951551 0x1fbe34886750b2e) (w 0x2c5a0bcc17907c5 0x17c5a98005012a 0x29f4046816a9007 0x2d1c3a9887301f2)) (q (w 0x66c57f8a7c90b7 0x17c20c880310b6 0xa6c21986ba90b7 0x27743a3487f852e) (w 0x222625a84b30e82 0x10fe0d381a9087d 0x16fa445c20703e5 0x31bc63e4891952a))) (q (q (w 0xb8462148a983f2 0x6fc5d48427055e 0x22de0cf861e884f 0x1f860df87e1032a) (w 0xe1c460c9970931 0x6fc30f842706fe 0x7e442a87e10022 0xf2a1bfc1fd02be)) (q (w 0x6d43158b9713e2 0x3ec155852103f2 0x212c28a83e10386 0x70c29080fb03fa) (w 0x212e0e1801708a2 0x1b6436b83a70d9d 0x1c321d3c6d10dba 0x3074610484f909e)))) (q (q (q (w 0x1b941e586f691a3 0xaf42bf48df8e26 0x212e048884a91db 0x1f82477ca6b0d19) (w 0x29c37f490f82be 0xd5c5cb40a78e06 0xd440644357983a 0x1f406d839711a2)) (q (w 0x2540e182670096 0x108c42580b7010a 0x21545d484250c3e 0x2d5a0e1c1bf03f2) (w 0xd462df87e90fbe 0x198c32986430ca9 0xd440598c2904e2 0x2540fe890f083e))) (q (q (w 0x321c1c68351809a 0x215442581fd121e 0xdac0fc81bf0066 0x309432a46438386) (w 0x198c329865f0cba 0x244613880b291a3 0x187630e884106b9 0x1bd42fe87590d19)) (q (w 0x16541d3861d1293 0x234448885bf0fd2 0x13400882b90a5e 0x6d40e1864306d6) (w 0x7f44878c870846 0x212c04a800502d6 0x6fc01988551752 0x210423641c383f2))))))) (q (q (q (q (q (q (w 0x25245858b0d0292 0x1342df8595074e 0x30a44888a188847 0xd44211852f919e) (w 0x243c6438085036a 0x70c24c847103fa 0xcc0b58a2f10aa 0x6fc0fc8ba9000a)) (q (w 0x1c5a1a8c84b012a 0x3ac1a8442398da 0x7f44878c87010a 0x6fc01988551096) (w 0x12c1ab403383f2 0xf5c019435184ce 0x70c24c8c1d06a2 0x6fc5d484250c3e))) (q (q (w 0x212c05b81f910aa 0x70e02a83108067 0xd46389884f11bd 0x212c00280bb0385) (w 0x15442141c3812a 0x190e48a818286af 0x7e4188816b0935 0x2540e18055000a)) (q (w 0x24443c941c39096 0x1f2422b48cf809a 0x1c4246fc04d0e22 0x7e4460490f992a) (w 0xfbc02a801104a2 0x7f40e180c50806 0x2b9c37242519096 0x190c20f86f70e26)))) (q (q (q (w 0x5ec0d780d912fa 0xb8c01d82eb089a 0x57405b805501aa 0x12c56c80ea8077) (w 0x3ac06a404b82ea 0x99c01d4175816e 0x2dc06a804b0092 0xea0bdc15d00aa)) (q (w 0x1240bd817504c2 0x187c0ae82510096 0x100c4c482bb07de 0x3541ab81c3080e) (w 0xcc0fe81bf00aa 0x212c05b8085012a 0xb5c213403b818a 0xcc00281fd03f2))) (q (q (w 0x314454884b012a 0xe9c30e8be88097 0x233c2df85450b2a 0x13446883511222) (w 0x243c18b88de82eb 0x16141d38b1b0812 0x14bc2df876d0b2a 0x13406282d702ea)) (q (w 0x12c0428095000a 0x7f442580330076 0x66a0bac1b503f2 0x7f40ba815f00a6) (w 0x309436c41759096 0x27645b9831b0da2 0x11b419680a682f7 0x64c0a5837e814f))))) (q (q (q (q (w 0x25ec42581fd02be 0x3442c989391222 0x11c424883df014e 0x5d40258ba9009a) (w 0x6d40df81f90076 0x12641b5817a814f 0xcc01d84df014e 0x522053c1b503f2)) (q (w 0x1ce433086db1222 0x137c02680a700c6 0x7e4019803b0096 0xb5c019803b16ea) (w 0x25401d80c5000a 0xec5f581fd1096 0x2252019c0950066 0xf6402686570a5e))) (q (q (w 0xd2419b403b8ca6 0x1a6c617827c8097 0x28dc0258498814f 0x5d61b280be8293) (w 0xa420bdc4bd0ed1 0x21b4352419381ba 0x70e20786c0835f 0x9c0af8a9f0fc5)) (q (w 0x1bdc15d8ae683f3 0x364389841f14fa 0x234171802101c2 0x9bc05981e30272) (w 0x2a94554809884a3 0x3745a3805f10e6 0x78c09c8251066f 0x2c7a128c26f0166)))) (q (q (q (w 0x17c0cc88510b1e 0x176c2a887068693 0x1544306437f8bfe 0xdfc57385e90e92) (w 0x36453e841f0576 0x9bc05980dd01c2 0x78c04680210272 0x4e41718251066e)) (q (w 0x94613780b303c6 0x226a19bc0690f55 0x384457425184a2 0x9bc05981e30272) (w 0x118420480b086ff 0x318410684ad0dc2 0x1b4c06c85fb0dbe 0x4e406e85d701c2))) (q (q (w 0x9bc05981a503c6 0xf1436840b186fe 0x1bc0108b090dba 0x31a44d48b651042) (w 0x36436a84ad0162 0x4e406e80e10da6 0x9bc05981a503c6 0x1992058c25106fe)) (q (w 0x117c212843b1236 0x17345a4824f08c2 0x2cc0f1827318ba 0xc94145425184de) (w 0x195c06c85f104a2 0x9cc0f1813901c2 0x2db2128c26f0166 0x31742e6820d0bde)))))) (q (q (q (q (q (w 0x38432b80d90be2 0x9bc05981e30272 0xb121bfc2730cce 0xfdc0f482c59306) (w 0x138c2b28a1707f2 0x266c17885630ab2 0x1264204836b04ba 0x12b42388479092e)) (q (w 0xb141fe41e98772 0xcac0f581e50882 0x10b4235889f065a 0x138c2b285bb0ff6) (w 0x266c2b185590ab6 0x7961f083b9095a 0x23418782eb15e5 0x273c16782d101a2))) (q (q (w 0x7941b5837313ce 0x19741f0865503d2 0x249c06286631776 0x9440d382890352) (w 0x199c1bf866512fa 0x1964326865b0c26 0x17c462e85cd0c9e 0x4e4070865701b2)) (q (w 0x197c13780b303c6 0x2c605882730ca2 0x79632480b70b59 0x93c33089cb0cc9) (w 0x51c12684611752 0x4cc47081fd0212 0x198c3338115129a 0x19920f4c65d0cbe)))) (q (q (q (w 0x282c1c080db0596 0xa14100803b0fd6 0x199c256824d03fe 0x173432986550cc6) (w 0x7a417580d5010a 0x231404a830f008e 0xee04885ad0116 0x6d4019856b0795)) (q (w 0x21432985cd0076 0x198c32e83e1012a 0x1faa01dc6550cbe 0x199c05984ad042a) (w 0x2d342f840478cc6 0x7a607080d90cae 0x329a0f5c83b0701 0x27cc0f58c290a5e))) (q (q (w 0x3540f480470cca 0x173404585ad118a 0xec04a8653010a 0x12b433180c50caa) (w 0x192432881e50cce 0x21462e403b8162 0x8840668a28808f 0x2ea20f2c4ad009e)) (q (w 0x98412f8bcb028e 0x13c64d80e10442 0x1d4c12641e9895a 0x1b4c31681e903d7) (w 0xcc0ff8c9b01c2 0x13c11080910116 0x12b40c181e5095a 0x294c33f41e59222))))) (q (q (q (q (w 0x9461458b2303d3 0x9445468c1914a9 0x4e407086750382 0x2a3460c81e8850b) (w 0x9345ea828a83d3 0x4e4488828503d2 0x1f4a0f4c325001a 0x4e4145825117aa)) (q (w 0x1ea43404251801a 0x93c34283b9050b 0x7a4341837d04a2 0x19d402385cf095a) (w 0xc9406c85f301c2 0x24440f280b10272 0x297c14241e98076 0x294c3b289a90d06))) (q (q (w 0x2a3414386850772 0x38433a84ad049e 0x244409c80d90be6 0xe0c0ba879e84a3) (w 0x294c09c41758932 0x17145078174850b 0x22f43a9830f049a 0x6a409880c51576)) (q (w 0x94414582850eca 0x154192866d0cf2 0x24443f680470132 0xec0f2866f03d2) (w 0x1f6c34041758162 0x24c33883730ce6 0x11c2e784ad02ea 0x3642f980e10cea)))) (q (q (q (w 0x79405889110272 0x25bc33841758076 0x3642f988690d02 0x244409c80e10cea) (w 0x29453f80cf0ce6 0x19bc09c85cf02ea 0x2c401d804703ca 0x11e1b983c48077)) (q (w 0x2aa43f64175895a 0x5d40108aa7011a 0x19cc34283ab0d02 0x5d6058866f0076) (w 0x79612688b30365 0x29cc45a8a0f186e 0x2841a4815f0932 0x21c08d80510106))) (q (q (w 0x20433485f304b2 0x173c06e8ac101ae 0x5f43d783d102ea 0xec33780cd0d0a) (w 0x82028c0b10272 0x7e457387ed011a 0x29f45a382e30576 0x36c2f983b31136)) (q (w 0x19cc028867508f6 0x4e43d786810d0a 0xec0be80b10cde 0x22d40fe81e480a3) (w 0xd2405b815f06ae 0x2d0a058c00d00be 0x17c4398bd90f16 0x226c45e8912819b)))))))) (q (q (q (q (q (q (w 0x2d0c0af80b1107a 0x33402f8873012a 0xc3a066c03b00a2 0x5d658b811b867e) (w 0x2e645d4802b1795 0x20f458b81fb01d6 0x2c43d5819f116a 0x2dc2b8815f06ae)) (q (w 0x25404880cd095a 0x21cc0288b43010a 0xc42058c03b00be 0x17c4018af90176) (w 0x20f2066cb53000a 0x2d4c04a80cd0ea6 0x17c02884ad0162 0x205442140b18076))) (q (q (w 0x144048808b0c46 0x336058803b02fa 0xdac1ba84990dbd 0x10b4469891883cb) (w 0x28fc25c853f0812 0xcb40ef83b303ca 0xf843688bb71892 0x93437086d91166)) (q (w 0x33409081fd03f6 0x57c41e86dd0dae 0x188c2eb8815016e 0x1b3c048808b010a) (w 0x5f402880b1012a 0x2ea01dc4ad0076 0xa7c189405186ca 0x34422340b1853a)))) (q (q (q (w 0xa4205dc221024e 0x16dc36d40cd8736 0x7962598646824f 0x22243a441e9969e) (w 0x946416804e83f3 0x109a142c4b30dbd 0x8843df8c8118de 0x7fc0a38540858b)) (q (w 0x98411f825f1796 0x3da165c2510442 0x2e6c12683ff1246 0x4340b685410176) (w 0x8840ff812f035a 0xcc3df8c6f058a 0x60c35886d30596 0x94448a803b07b2))) (q (q (w 0x2ca40c58aae8177 0x4840948b7d04be 0x2ec5bf803303fe 0x94411088551936) (w 0x20ac0708c9a8177 0xcc48f40bb8176 0x3840508c92825f 0x322c59f85b10836)) (q (w 0x2ca441084cb018a 0x945b48b7d04be 0x326c0978b670066 0x4be05d822110aa) (w 0x794646418384a2 0x3840c141e584be 0x7a40f282748307 0x60c63889e304eb))))) (q (q (q (q (w 0x2ee09780bb009e 0xf4a097c1a31879 0xcc0ff418386e2 0xb2e1c483d6858b) (w 0x49609282230589 0x22e2167c3f108fd 0x3840264313816e 0xd2625b899a864b)) (q (w 0x1321bfc4c31155 0x56c58843819542 0xe6e139878c82b7 0xea1d3c4b71195) (w 0x170401d44278632 0x11b626188f2889b 0x60223dc4b311e1 0x12fc109427184e2))) (q (q (w 0x11fe5de893a8427 0x25c2248cbbd11a9 0x21b416d44b992aa 0x27d225ec91305b7) (w 0xfcc4fc44bf8546 0x6ee05981ba8987 0x1e7226fcc8b1199 0x12d43de4541896a)) (q (w 0x156e0a68a4c8aa3 0xc0a2b1c4b30fd5 0x9d402641138226 0xc0e02f8b3484eb) (w 0x254a2b2c4b51309 0x2554480456b896e 0x29e02680a68b1f 0x9f210ec4d50439)))) (q (q (q (w 0x14213bc277009a 0xe042ab4051804e 0xef620783bc8703 0x6ea0f2c1e50099) (w 0x9cc3a641bb809a 0x164e25986e889ab 0x127a10ec4850439 0x209a071ca8301c6)) (q (w 0x2ea011cabf0046 0x38412845b78632 0x1c14259870684a3 0x2ee18d80ba8b83) (w 0x9d22f7c25113c5 0x13c2f7825118e2 0x1f601a807c809f 0x1c42027c04f1055))) (q (q (w 0x182a05dc0bb0b6e 0x4a128c611096a 0x326c02742758636 0x2ee05d85b781c2) (w 0x106c43a84cb08c5 0x13c05d8221055a 0x6945c388208997 0xb1405d8485111a)) (q (w 0xe5a2f7c04f0442 0x125c265834f012a 0x17bc26f89d70142 0x2d9c64d80250066) (w 0x2ec0278221058a 0x213c448404f8b6e 0x1f7a05dc70d0e26 0x50c61e4221982a)))))) (q (q (q (q (q (w 0x30d4201434f8262 0x8343b84397883a 0x29d40a58a8a8997 0x16de583870689bf) (w 0x23e42db84b71889 0x1a6c10487428bdf 0x14245ae46138cfe 0x187e1d586e08a13)) (q (w 0x1b42321c5970e95 0x68c45b461f8c3e 0x193e59c819a8c93 0x13aa328c9b30921) (w 0x39232cc1f50a22 0x2843d5465b977a 0x1ac65c287488ce3 0xf4a36ac34d0ec5))) (q (q (w 0x1e1445843b5876a 0x12d427e42c98592 0x1ba617e84908db7 0x12c23a6c5a11489) (w 0xaf45c847639486 0x1342d082048ecb 0x176c103868e840b 0x1d963b285148b43)) (q (w 0x1a3c38287a50bb5 0x10ca3b4c04d0dc6 0x1edc25847718afa 0x13c07081388f0b) (w 0x7600e83f68f1b 0x8542f9804f0be9 0x12dc1e3479d841a 0x1e763ce85c68f4b)))) (q (q (q (w 0x10ca3d4c15914dd 0xfe2179c2f305ea 0x254209dc13f0276 0x11f433e413f896e) (w 0x66c4478a7285eb 0x2cc600447d80be 0x1ef653188e28f5f 0x303a29ac2bb0a69)) (q (w 0x13542df843111b2 0x10c615e8785060e 0x2cc026880b0ec5 0x1356347869905ce) (w 0x2d7401882c10a45 0xc1c17983310656 0xb9c31883e1148a 0x154c258857d0f6e))) (q (q (w 0x102c17f42f38f26 0x1d8e02c85148a47 0x1f323c2c4091445 0x181a3dbc04f0122) (w 0x14ea3dfc73704b2 0x11ae237846b065a 0x11be21482e107bd 0x1b9a29dc0250589)) (q (w 0xf9437c872316d6 0xc8c48743e587d6 0x1f4e2a2835c87d7 0x1cfa3edca931355) (w 0x15c1bd47eb896e 0xc8c3004803800a 0x22c04885268c03 0x11cc2b286088a4f))))) (q (q (q (q (w 0x37c310480b8c1e 0x202a310c6011016 0x1e7448e836b1412 0x1806300860f0c42) (w 0x18863ce847b0b8d 0x1e765bd8b77117d 0x2aec55f8a2510d1 0x20562128a029017)) (q (w 0xb5a0a0c0d90281 0x31442c882b804e 0x229c20c87a49077 0x22923d2c03b060a) (w 0x17742a587150832 0x152e01d83050f4a 0xd74421cc730e19 0x1e942a586749097))) (q (q (w 0x1f043f485591096 0x37420f839d0a9e 0x152e19680e101b2 0x10642d78a210cc9) (w 0x15041ce86610f82 0x17c442382e70766 0x9bc34046658cbe 0x244433147a58166)) (q (w 0x18f404a882a9097 0x314425882b8256 0x1e9601d83050f4a 0x20ae01d83051055) (w 0x1504199841b0cc1 0xcb4182865f0cca 0x211c2f883b30ca6 0x24443d2882b0166)))) (w 0x198606280950076 0x9c0af89c905ad 0x16ca332c4070336 0x2d9c68314ba))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1080951880157102176),(11,80273610948714),(14,7261360160768999016161786257326156),(16,14362787926),(17,8523413693780991590574),(21,9150620989088540393569),(25,16711606451),(27,38689611206323248063561770),(29,639039),(30,7158129430352400441490),(32,123709823844505),(34,14832722075),(35,38689869415704834284904473),(37,16443400338),(38,1572993),(39,1581239),(40,15436816583),(49,131953677688944),(55,14429921343),(56,85837127803408787347546131),(62,3813538712263482532463274011779211),(63,1013428676367556761),(68,1117025214175764551),(75,968380584794873994),(77,864776896872423488),(81,7969844721339317092505),(83,11806997176648268120126),(84,2028466291749516060031442428846086),(85,106115020071059),(88,13893132430),(89,12885426239),(92,1080987069697228864),(93,69521499345704132775755814),(95,1035945575462789254),(98,227),(99,616568194535689516738900566168),(101,1121520016770441400),(102,8855306451275415347360),(105,85769021268059),(113,8412584595705207955609),(114,1026944423119003801),(115,1085473624880963753),(116,123709555220633),(118,80273610948643),(123,873790146729820294),(124,873792345753075846),(125,873796743799586950),(126,124804368777350),(127,14905419600110310195234),(128,873791246241448070),(129,873793445264703622),(130,873797843311214726),(137,8412526041763293757582),(139,8892199941622327533721),(140,13208413748962376736809),(141,132506722099342),(143,123709823844545),(146,136901479964807),(147,131955220815950),(151,132506654728361),(152,819750800968704134),(153,1035923583082487942),(154,1035927981128999046),(155,1035927981531652230),(156,12215124031),(157,1612345298024603689),(158,891425031574052344718624047174),(159,4612208495364301094974),(160,106113409335435),(162,8560329688380199059630),(164,136903359135890),(169,72543814282106352517783641),(171,1342097980676988938),(173,132502896615563),(176,95669055742090),(180,63140926257732844179407102635525439554),(181,1049465171377447046),(186,8892366589103935963270),(187,136905372786861),(188,15906611389),(189,4464634536726975152184),(193,12987084355170791555159),(201,106115221553305),(215,1597518),(216,1035933475129811008),(221,1035933472109625382),(222,1378164161628233746),(225,136904701403248),(226,38689869393186286123597850),(230,517250467903357363642553964616033355006018),(232,103916131229862),(238,9187505471138766872729),(242,1116996622980808833),(243,8412566574709897232541),(244,1116991675178483841),(245,932348488905343115),(248,12765664862997775466522),(251,9150670554525783654568),(252,15100551282),(258,7600923297329841684506),(265,1441218405574623273),(267,1008923972597653593),(268,4722848421910810181674),(270,8855473049821239558200),(271,869290946961080477),(272,7600761190285459521598),(281,257522661627172376928806428719),(283,1116998273120780440),(285,1116994424628682904),(286,74960559017599351705911430),(290,1121502421899878560),(296,131951865372700),(298,105565331505215),(301,12766074746088867758106),(302,9187514501980541804748),(308,940909389972882971943957397558),(309,121509927673998),(312,1360122824748253222),(314,1080951880156971087),(315,175926223028284),(317,127006613487721),(319,104579684274942151886290970),(321,113259899002904),(322,1117005965943611470),(329,869298093518282912),(337,15571148995),(338,297135835857889432578000699416),(354,136901547188390),(355,252569994332926266641738121222),(356,118211393167499),(357,123709823836313),(359,130304208887976),(360,14430101639),(362,1040455773166362759),(363,8523413693231168536710),(364,8486475167988299972808),(365,1035945575932575944),(366,1026942225639661710),(367,8486511180284925698087),(370,7017998479299053705295266750611462),(372,11806479192865823457309),(374,13826097355),(375,13691871370),(377,174243681686432774924282416076835116269602),(378,1035927977571672118),(383,108203104088588605979025455),(385,8486466158037849686150),(387,183623744045126),(390,1040455770549117063),(393,10402971676),(400,1695879),(402,15100813441),(407,6936831699963037776089677675184134),(409,8560329705974331457736),(410,117661972979858),(411,113811198836883),(412,14363025554),(415,16175136971),(417,75264635363109004216041653),(418,119311374639250),(420,1585335794821431325),(423,8892371075109162901638),(424,8486511197877112078386),(426,8855306451275012636719),(427,113811198886027),(429,194069708595270),(430,188022394642514),(431,188022394642502),(432,188022327492678),(438,122408203798455938494070850),(439,123158188138560),(445,8486322025255373201542),(447,1441214007528095791),(448,131953811882113),(449,9187505488733838868674),(455,136902151151776),(457,8412728726838417309849),(459,1085497268072366249),(461,1360143716006092842),(462,1558296054712647754),(463,12765664863547799822362),(464,1558296054712582170),(465,576529476142743581),(467,1585335794821455960),(468,109412029908202684592807978),(474,1010265462251925879490217705538),(475,14942425704640249831490),(477,127558852559014),(478,136905372786857),(481,15827788350986566361114),(482,38689869415704834284912727),(483,106394622638975221047763031),(484,118209177460799),(485,4243192539750364536882),(486,75264524642109967430238414),(487,316947410622438421332469669935),(489,1585337444088905816),(492,11677450286),(493,68009973429081232607658118),(497,15906611372),(498,24832032869),(501,8855446079355061280857),(505,16711983320),(518,131956429291584),(519,136905372786883),(521,931039717589282765553613455448),(522,36271648864092855810228258),(523,121509928083654),(525,16175128777),(527,15033663581),(529,1008923974476726361),(531,794687),(532,1117020816129196200),(533,9150666051479267508390),(534,8458081755156015649691427482067026),(536,316944992623153177491218554927),(543,1085473625149415538),(546,9187564043226314096814),(547,8855306451275415355552),(548,16174129257),(550,3394610782213591580735),(551,16108069036),(552,12282052694),(554,1080977170065604742),(565,13651135613328476004402),(566,11806479219254303776797),(567,9150634525732052992160),(571,12618608887587433807959),(573,113643639274792352479641625),(574,1035941725963935914),(575,16175136989),(576,16645005524),(577,1116998272919207993),(584,1117025214578606280),(586,75264192533143952200892568),(591,8412584595705812050080),(597,1080980472493310064),(599,4685801187414060821794567914881218),(600,28455206974),(604,8486475169637500305608),(606,1035945575932559499),(607,8560329705974532849870),(608,16107184225),(609,136904768725208),(610,5050916748228279694518374927679548),(611,14351864145614343323654),(612,132506721984687),(613,38690090862199910749888537),(614,282280554021248159845097685010),(615,15089733908562725388294),(616,123617129618052973334986786),(617,235850546364486),(618,1035945574924935232),(619,1085468127255666827),(620,3547439),(621,316950432973831408656149200956),(623,1040455770481967273),(624,3514649),(625,3547417),(626,8412526042313250930856),(627,3547421),(628,846776797584769178),(629,28992077886),(630,30225064158939170161885194),(631,96218006110347),(632,1787984033285242946),(634,1824012830304206914),(635,98967590600794),(638,70375656841263),(640,197366498320422),(642,106115221594272),(643,1558358729090105370),(644,32342381646400779262148650),(645,1121515067424448672),(646,684613670927802423),(648,3547447),(649,80273610948709),(650,1035908187906162790),(653,8892344072754194415776),(655,3547457),(656,80273610948722),(657,886401642377635721902182293551),(658,1080944184179867760),(659,100615784054812),(660,1116972981198831736),(661,1837523629186318402),(662,108208048433037489554079782),(663,67707741969669577639665727),(666,7342380652121786236990),(667,3514703),(669,136901547188359),(670,74961665921321318558793817),(672,309519165923766794971811274812),(674,3514711),(676,1117025214175764678),(677,317175237287510161383727921589965004816447),(678,3416411),(680,37783101309053562094321711),(681,3514715),(683,16644964481),(685,132505983721641),(687,3514721),(688,1117020814585495727),(689,37783396492986990186659865),(690,4612208498113751253054),(692,75264524642109967228846280),(693,563003285641347101),(695,576494840318345254),(696,11812593803),(699,113259899133976),(700,3416427),(702,3481963),(703,1540294300586926150),(704,344177557166221396392374583302),(705,7600743172038122463310),(707,12618608837559453409359),(708,9150666047630171045977),(709,131954281717937),(710,105565331505198),(711,8486497688185728516296),(712,131949717626959),(713,4612231017211466842174),(714,3449203),(715,8120705079),(716,3579082729849721864255),(717,36272091640008665385680948),(718,563003285842886718),(720,864774697379110967),(721,309521584070576447955929595929),(722,1013423729370775712),(724,576509136654090302),(725,9150512907648506642489),(726,100616992014382),(728,1121528813870399686),(729,41209759644252718845222431937782054966),(731,8322146379),(732,70373106761788),(733,3383667),(734,4612231017210392854588),(735,28186771518),(736,16644055130),(737,783676368243744814),(738,1117025214175731912),(741,684627416971264024),(759,123159127793739),(764,58639838992777838612004998),(768,74959156763271189135605788),(777,9150666030035837517881),(778,105565330817087),(779,15369617521),(780,819739254083076150),(782,103371643655833837485285438),(783,113256207982670),(784,930978063257944152151251673116),(785,927821796849270862),(787,963869287847886934),(789,80273610948698),(790,1008886590141939808),(791,1121528811319795872),(792,38689574245281106435366974),(794,1080962878159519873),(796,2454431560583041301546289728946210),(797,72539681625894415052931112),(798,1040455772025577647),(800,70373106712623),(801,136347763875895),(803,98967590600828),(804,8892357563211104788655),(805,1121528812863496361),(807,62569069307998211073687698),(808,74962293209726507833589975),(812,576494840855281702),(813,1085491218274820249),(816,69822550456713641412223039),(818,69823804938914339168239758),(824,977394930338185369),(836,235851083300934),(856,10469916765),(857,9150598491436738052296),(858,120959232352404),(874,72846340947973834647601346),(877,563012082740944943),(884,9150670554528803823816),(909,136904701386921),(920,131950053294176),(934,38689574245281106233901082),(935,91579931144341311065571375),(936,2941231),(937,13892935819),(938,381132868086458432547363594226829717905433),(939,9150621011629736509529),(940,68723839320093),(941,1080969475363045439),(942,3449209),(943,1121522214183026840),(944,75264118786712700003614914),(945,8486290484115130105958),(946,487322567697236210098364656279447784841295),(947,12987624833859011477601),(948,113648177592711585935032410),(949,1116958684795871261),(950,27717009470),(951,75264635255000071962632344),(952,1914089222441812042),(953,9150593950445527056446),(954,131956831207521),(955,3481959),(956,38689869460746876463071270),(957,4464634545523806371902),(958,13892149319),(959,127008023109834),(960,9150666051479267893455),(961,1035947225669820618),(962,1612416773058781282),(963,16106995809),(964,68916594069877852527411339),(965,13892804747),(966,15101075519),(967,118211392954507),(968,1080949679992873053),(969,28723642430),(970,113808983547975),(971,13892698183),(972,1080925489730355262),(973,6936795525814429106322),(974,75264524642111064458494120),(975,113813212414091),(976,123709823656089),(977,873794546454118534),(978,127006478843967),(979,101166680899713),(980,132502896615566),(981,113811198836890),(982,963850593868234838),(983,105559626547264),(984,657604169671082030),(985,864791194482761756),(986,4722911475605067776056),(987,100615112966208),(988,1085473625417785504),(989,3449143),(990,1026944423521960093),(991,1035913683047817277),(992,3383643),(993,38689205310399632647012426),(994,4612208498113751007292),(995,4722888963653842223154),(996,131956428611680),(997,80273610948732),(998,864771402066083904),(999,123314123386407214983512130),(1000,864790096045736000),(1001,235851150450770),(1002,657604169670803534),(1003,3481903),(1004,8264798949191549976654),(1005,4543789635498434097596882527682585),(1006,1121502421832769696),(1007,576514084792107070),(1008,72846193171336169176514726),(1009,117659959230603),(1010,3383607),(1011,576496490122625049),(1012,3449175),(1013,8657911905),(1014,819735405792378934),(1015,1117015865776586848),(1016,38991658108215575714390063),(1017,932341339932147846),(1018,1080949679992610878),(1019,9150593984536427307062),(1020,127007485976711),(1021,3416445),(1022,9150593972441799458873),(1023,284758551195922939519928156223),(1024,13892845707),(1025,1035941725963935883),(1026,113811266068650),(1027,1747451636638908482),(1028,68915892958479666493153423),(1029,69823804979453883109982376),(1030,864775250356781120),(1031,576496490592567352),(1032,8264911540831501680686),(1033,864771402401169472),(1034,136905372663977),(1035,10402971738),(1036,113262583488576),(1037,13825294433),(1038,1008911881861718079),(1039,123708548317340),(1040,1085473625686343855),(1041,3394610784962907553862),(1042,175926223028280),(1043,127008023109774),(1044,869292043183980590),(1045,1040455771018879039),(1046,16644833409),(1047,2941271),(1048,68915893012523413186805913),(1049,2287648496959042740262),(1050,131951596937240),(1051,13893206214),(1052,15100805209),(1053,127007955992742),(1054,1040432130981970062),(1055,37783396492986988710314013),(1056,126450683011155),(1057,8486511163792654278743),(1058,105558955417664),(1060,85769021038653),(1061,105564794142783),(1062,1085462629092671534),(1063,1035951067315855456),(1065,8486466157489234174016),(1067,1085489020795371696),(1069,1121528814004461743),(1070,15503843463),(1071,16174678121),(1072,106664910217354),(1073,869298094323687584),(1074,1116989472665108589),(1075,132503567728809),(1077,864792845160399020),(1079,109412398870107956041179215),(1080,5050894460773731803735195015110694),(1081,13893132463),(1082,15906472108),(1083,96723215973969597569703998),(1084,127008425828559),(1085,127008962429102),(1086,18740416487088478128259110),(1087,24294293571),(1088,46525008311332839658697686173943537674),(1089,477901681393059214771201712274),(1090,2170465435547780508135207559380998),(1091,3088755),(1093,11437274093764252844057),(1097,8892204438074592379026),(1099,927827290380312637),(1100,16175136972),(1101,13893189807),(1102,13208332681418425950255),(1104,3837386676579871416367),(1105,9150593955393597546551),(1106,16107962574),(1109,1441222253865304111),(1110,1116999922856960055),(1113,103915594293390),(1114,96218677321870),(1117,16107061345),(1118,132505044328590),(1119,1121528813870399654),(1121,113257818792014),(1123,105563519238208),(1124,14020088508102268911676),(1127,28724166703),(1129,136904768463029),(1131,14429716543),(1132,3449191),(1133,1026942225639629000),(1134,8412728726839155589314),(1137,15101296797),(1138,9187505493132019597506),(1139,9187564043226314367183),(1140,131955221250102),(1141,136904298913952),(1142,12618090917005437362255),(1143,12618536822298425098304),(1146,106115020226720),(1147,614090802156015483349516943512),(1149,66524816007215),(1150,74960522106096258303393944),(1151,136904768684244),(1153,14429536280),(1154,15101296833),(1155,131951798304880),(1156,8855473083357954695207),(1157,136905573728361),(1158,123708011339918),(1159,8855446079355061403737),(1160,12885418031),(1162,16107962497),(1163,4722780864068645797914),(1166,4612231017210124419128),(1168,14564311239),(1170,13892673607),(1172,1008906383766847551),(1173,576494840922431538),(1174,4722911452513108901913),(1175,316947410474810426097557692478),(1176,4612122917624525439038),(1177,13356005721448725102666),(1178,136905372786864),(1179,136349844815992),(1180,27918336062),(1182,12765709902292852490266),(1183,127008760971335),(1184,114852675792886373922201692),(1185,34760565381073157921366095),(1186,557121379434135203824248799292),(1187,1085494518957400233),(1189,4722888963654916128830),(1191,53330676473881),(1192,4722929496601989447742),(1196,123617277192009961460531234),(1197,563003285909995582),(1199,4722803382066447106074),(1200,22951944259),(1201,118761685926023),(1202,13893189767),(1204,106394622638973022024507484),(1205,132504104542368),(1206,1013416031648391321),(1209,106394622638973022024507483),(1210,118211593576519),(1211,136904298954967),(1212,62126769537071),(1215,130307229155533),(1216,1121523865128206516),(1219,1121523315976634537),(1220,1121523315976364201),(1222,1040455772629491847),(1223,1121530463808970968),(1224,118761685942470),(1225,132506990485703),(1226,8486322025807343861928),(1228,15101264065),(1231,131953543487662),(1232,15101239456),(1233,1040450275608510671),(1234,136905372827879),(1235,1612416770911297634),(1236,136905372336297),(1238,1040445325121503367),(1239,109415424266750330212802602),(1240,22952984643),(1242,70373106761784),(1243,3955354630054308924487659705122842),(1244,71946493730719355727982996201805127690),(1245,66498742218954119836795020),(1247,12322906983029065572431),(1249,1121528813870416093),(1250,8657977441),(1251,106114684551229),(1256,123708011643056),(1258,105565331095615),(1259,9187564044322335940742),(1261,121510397894802),(1262,1121528813466951794),(1263,16108003425),(1265,132504104575136),(1266,8560329705972183711912),(1267,1121515068766822581),(1268,106115221422141),(1270,14295883974),(1272,136905573728345),(1273,1121523315976560841),(1275,1121502421899804825),(1277,9187564043226448634072),(1278,136905372664009),(1279,1121523865061171353),(1282,1612416766616059942),(1283,16443408573),(1285,1013427025824710702),(1286,1121520016703463627),(1287,134702389682322),(1288,1540284404713799705),(1289,1044962122311327951),(1290,824258249020907674),(1295,136903627759817),(1296,14020088512500852293692),(1302,7084274872570193076288),(1303,113812742340747),(1304,13825359969),(1305,10469777501),(1306,1085497268072095913),(1310,100067437764751),(1311,1540294300586934359),(1312,12618090910408166268998),(1314,12765628834750780792858),(1316,13893157025),(1319,113261912268854),(1323,131957033476281),(1325,131956429209654),(1326,1116992773347090489),(1328,819740898450972726),(1329,8412728729037172129949),(1331,819754099772031030),(1332,13651153631026661310546),(1334,1085471425857708201),(1335,1085463729074946190),(1336,118209714929718),(1337,8486322025257252274310),(1338,1044962122311000233),(1339,123705595478158),(1340,15100780686),(1341,1008919576027676806),(1342,13893157039),(1343,100065961099318),(1347,8597218666330316988586),(1348,75264044855604722401665196),(1350,869298644146520118),(1351,238048428548138),(1352,8892366571509669814442),(1355,1121523315976298665),(1356,16711950489),(1357,1008924523830001760),(1358,106664641511558),(1361,75264524642109965819363496),(1365,14429536346),(1366,8523413684433464967302),(1367,103366039781537),(1368,9150666050929376960608),(1369,109415424518961254791659562),(1370,123155705282656),(1371,123709555335366),(1372,12282052632),(1373,1040455773166624934),(1374,1080944184179867727),(1375,69823804979453883109982342),(1376,12416393279),(1377,8657977457),(1378,131955220553818),(1379,15033311322),(1380,123314123386405014953541657),(1382,9150648038178524889256),(1383,8486335539904828006570),(1384,132504104665261),(1385,15034073202),(1386,1441214007528063023),(1389,15034073212),(1390,15033983055),(1391,1121502422503882858),(1392,106114684641440),(1393,1040449175492542598),(1395,4243165518152533098566),(1396,1080969473484251200),(1397,9150548930945954291766),(1398,100067235807295),(1399,10268786802),(1400,188029843734615),(1402,74959009283906837427200087),(1403,132503836164269),(1405,9187564045974489211056),(1407,128106460790951),(1410,1117015867252736089),(1412,7896134288640320413774),(1413,1008889886528970839),(1414,1008889887065841751),(1417,128104850071694),(1418,7932973746239615090822),(1419,8597218683924583137414),(1420,113812943519882),(1422,1121522216330772632),(1423,6457112607209724887118),(1425,8892199938323725557814),(1426,8412728725738905682080),(1427,113260167438364),(1430,103366039650347),(1431,16175112368),(1432,1035941172315086919),(1433,69521130766659259036942470),(1435,15034073201),(1437,114852565058373786857340957),(1438,8486466127797655748697),(1439,1121530463808970936),(1440,7158165463547801387146),(1441,873798944769032330),(1443,13892968583),(1447,1116991675178483832),(1450,12618581870389326774360),(1451,1540354232225103960),(1454,13355924648408021327914),(1455,8892199939422968733862),(1457,1049442628838744233),(1458,8412584596255299461288),(1463,68917073748281861346967709),(1464,1116991675178483829),(1465,13825359985),(1467,124806650757288),(1469,1026919682631073959),(1473,1116978477884440669),(1476,30225396227355194209665034),(1477,4949432886693967323635782427803794),(1478,9150404784419448447030),(1479,1121502422705234089),(1481,869292596027170963),(1482,12618117945200271351833),(1484,824258249020907659),(1485,103366375325843),(1486,284758551638698843234070356047),(1487,1085495065290563751),(1489,132506990420137),(1491,1040437628540108969),(1492,136904768422068),(1494,15101264029),(1496,810742502202212376),(1497,98967590600810),(1498,1026919682631098536),(1499,927840490828922958),(1500,8486430115490425069607),(1501,75264524642109965081100456),(1502,1974501),(1504,1035891143395270746),(1505,1008919573410086987),(1507,8264825958693344084030),(1508,8264843986837359870045),(1509,1008905284121591904),(1510,1035926881885814886),(1512,9150620988537844391975),(1513,873799495061995695),(1514,97318457401482),(1516,123708011397262),(1518,74962256293718159898493070),(1520,1914089222441812010),(1521,8523413693231168536719),(1523,8892294512816187367510),(1526,1085473625216540847),(1528,106114684625049),(1529,1121502422705283232),(1531,9187505493131147100320),(1533,9187505493130475733149),(1534,113261375774858),(1537,9150404801458388541468),(1538,136347495702621),(1539,16107143265),(1541,932341341543014539),(1544,7600761188636191891517),(1545,932341341542989959),(1547,9187527987483609186358),(1548,136905372475561),(1549,106394622792082213135155287),(1556,1008911881324986431),(1557,131955221332032),(1561,1693423836756484184),(1563,1121528813870317752),(1565,2535548817784198396374167327146018),(1566,132506654736553),(1573,16174784685),(1575,74960116241692341310070841),(1576,810742502202245148),(1577,1080962878159519856),(1578,7114334301),(1579,8523413675636834746439),(1583,16107815036),(1595,114857103412291026710872124),(1596,9150666047626010173529),(1597,9150598488137263218840),(1599,1116958686003912803),(1601,132506654875817),(1602,1085494518219399344),(1604,9150598488134578831512),(1606,1116998823144915064),(1608,106115557032050),(1612,1008923974476578905),(1615,9150598488137732980888),(1617,1441222253865271343),(1620,106664910250155),(1621,873798945037435014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211e20089210929 0xda418b83870ce9 0x52442383ff182e 0x1bc04680870b66) (w 0x9641d983f5095a 0x34433281230f66 0x19b43d28139018a 0xec18280b304de)) (q (w 0x9a2332c66104aa 0x19fc3e085b10b5e 0x208c2a0839d0576 0xb9c3328021065a) (w 0xecc12c867d018a 0xec3d286610f66 0x2072134c0b304de 0x150601d813901b6))) (q (q (w 0x314415466184d2 0x30a429787c28ccb 0x20e41ae452f895a 0x153c3f4852f01b6) (w 0x2444329832d073a 0x30a2297c03b05ce 0x14bc46b80db084e 0x214488865f0cc6)) (q (w 0x14be33082690cca 0x2144dd80350b59 0x2bc06d8a0b14f2 0x153e48884ad0cae) (w 0x14bc1d283ab0cca 0xd42134c2690cc2 0x6d40198b050056 0x2dec15a82ec86a3)))) (q (q (q (w 0x2f40cd88b50092 0x2141a8824d04ce 0x57c53c8a1509de 0xc14256800500a6) (w 0x12604a80af0076 0xe941d588e30c59 0xaf419682e71046 0x2442288521002e)) (q (w 0x9a4024803b0116 0x29e40458762817b 0xeac0238732856b 0x2142f182b50e1a) (w 0x25402480bd0dd6 0x11e13484ad0a82 0x2b9c28a82bf0b01 0x129c23c808b0122))) (q (q (w 0x1f0427385af00e2 0x136c1ce84410aaa 0x2141d982e70bc6 0x181c399872f1082) (w 0x1adc38c86330f7e 0x2cc01d84ad0dd6 0x12604a804704d2 0x129c10a84410b35)) (q (w 0x147c3fd82810952 0x26fc25685390a62 0x934459826d038e 0x14c0af819b03fa) (w 0xca404580910a42 0xb9c2268299065a 0x2cc12c83b3008e 0x1c601d8049057a))))) (q (q (q (q (w 0x11c439e890b07f5 0x129c510811503f6 0x57c3bb87fb0336 0x5c2a1853f00a6) (w 0x12b4045809106c2 0x1cec196803b057a 0x9641d9804900e2 0x269c22e40718166)) (q (w 0x45429640bd832a 0x7440eb81df18ee 0x6fc28c824d0ff6 0x10ec05e8be70502) (w 0x12b43bb857d0866 0x2f604a86f107c2 0x12b405e851d0501 0x18c173804904b2))) (q (q (w 0x1bb405983b30636 0x1aa4654803b012a 0x110c27640bd812a 0x159c2bc8b5d0866) (w 0x934469840907f2 0xb1401781bf022a 0x2f4c3798b4117ce 0x85410782110116)) (q (w 0xc6c03180bd0402 0xb9c1f080b31222 0x12437386ed0076 0x2543548ca90de2) (w 0x2f604a80850bb2 0xec2f487ff0bc9 0x7441d985c683a3 0x2364437813c83a3)))) (q (q (q (w 0x14c429985730af2 0x250c1ba830709ea 0x11341d783b107c2 0xec17382bd065a) (w 0x182430185f70c1a 0xec15e81d100e2 0x1c60428049008e 0x11c03880bd0bf9)) (q (w 0x2dc2934071812a 0x4f615e8ae6817b 0x5c29082e708a2 0x2dc05e83b30122) (w 0xec0248071016a 0x141bd4049808e 0x82038c13901a2 0xb9c340813d14e2))) (q (q (w 0x1ecc1d980710cfa 0x9bc01d80490cf6 0x11e02382690166 0xaf419685c30899) (w 0x197401d83c90ca6 0x24442f883b30166 0x11c4258269008e 0x163404a86528093)) (q (w 0xeac2a740719222 0x2444023858d074a 0x170c09e40498092 0x1c401d89110cba) (w 0x12413480471096 0x38418c8928808f 0x13c024c03b0272 0xdcc2cc4071808e)))))) (q (q (q (q (q (w 0x4f61438b64817b 0x2cda0e8c49307bd 0x4e4070803b060a 0x18da107c047009e) (w 0x84607880f516ba 0x36420f8b9d0a95 0x11c027813901c2 0x1c4c230803b05ce)) (q (w 0x109c38881a50e1e 0x83c027813901c2 0x4f2134c04700e2 0x1bc410846116c6) (w 0x1c440d282690042 0x38403884270e16 0x83c023804f0272 0x109c264871084d3))) (q (q (w 0x38410782690812 0x11c02780710272 0x1c606e89e2808f 0x2cbc09e811709c9) (w 0x2a1c1218820822f 0x13c08b8c83029a 0xa3a038c07108c2 0x1c659780711062)) (q (w 0x11c4b9876d0ab1 0x122c2398712841f 0x1c5445185bf0eba 0x20b42b0820f0cea) (w 0x1184204804f008e 0x564544407180e2 0x106409e89951042 0x2cbc02780711352)))) (q (q (q (w 0x534272407188c2 0x2cbc14888f513c6 0x1c62308071041f 0x9a6387874d0da5) (w 0x272140c0570a51 0x148215ac755067a 0xbb606a8093016e 0x2ab41c383850dd1)) (q (w 0xf7c59283dd0e82 0x14dc1838b730576 0x1c0c0fc82e70f26 0x154062873b0dba) (w 0xbb400f852100a6 0x4e43628725011a 0xc1a176c04f01c2 0xb9c29b873318ae))) (q (q (w 0x198c36e87930862 0x14c02a80c50e76 0xca6381804f0d02 0x232421d8ba30e81) (w 0x1cec3b685af0952 0x934358824f1922 0xca42908a9d1726 0x1b1400f874903f2)) (q (w 0xbb4378804f0272 0x2914054860c867b 0xe941e082f10c62 0xf744d08733095e) (w 0xc1c15e82bf07be 0xb9c3c985370aa6 0x1c94391863f0dba 0x1cec06287030d8a))))) (q (q (q (q (w 0xcf45ea8ae08153 0x15402d8521016a 0x4e40fc80a900be 0xafe17686f1009e) (w 0x1c0c0fc86b10e99 0x25b443c8c9e867b 0x270c1a8c3dd04be 0x1c941ee84fd0e66)) (q (w 0xdee21f868103f2 0xf2638180470e91 0x21c25983290de1 0x3543a4808315de) (w 0x2bba194c0dd0792 0xca63a38329016e 0x1c6c3a086db0e65 0xa3464887490c5e))) (q (q (w 0x13c340866301ba 0x1112118c3290462 0x5440014329818a 0x13340de8503030a) (w 0x2740f980650036 0x138c28881c90822 0x24b426587b509b2 0xbb4378837509d6)) (q (w 0xf2439186c30c7e 0x1a043a3820d0cc6 0xe11885e9009e 0x6c07f8151098d) (w 0x13d4403818500ca 0x724208809d03e6 0x138c2888341063a 0x24ac26587b509b2)))) (q (q (q (w 0xdf410684eb0fbe 0x18fc3a380030e26 0x1a041e487230d86 0x198c11885e9009e) (w 0x1c6c52b84468007 0xaec0c38115080a 0x13f42d484d90e66 0x13c34083c909d6)) (q (w 0x1bc44cc836b0cc6 0xc8c38980e105da 0x127a001c7410006 0x2b0c001401b97e6) (w 0xeb438140038e82 0x15bc217801c80cb 0x10ec08e845b0812 0x1d2447381cd0e66))) (q (q (w 0xde437880c50e76 0x1fec3a3831f161a 0x24e45e387df11b2 0xf2439186c30b7e) (w 0xc142f4804f0d02 0x1c4c03281518e26 0x198c118800301c2 0x542032c0d90c1a)) (q (w 0x54600186630462 0x1c4c0a883ab0e91 0xdec42b41518e06 0x198c36283dd07be) (w 0x5440018065009e 0xdd413d87b480cb 0x61c3a38733022a 0x10fc100822909fa))))))) (q (q (q (q (q (q (w 0x1a04362828f051a 0xf2427584d9009e 0xdd451a861c82a3 0x18bc25487470876) (w 0x98c64887490d62 0x1bc40a883c9049e 0x16fc3f480e105da 0xf2436e89390ff6)) (q (w 0x17a4331806515a6 0x13aa001c0030462 0x7e438940658792 0xb12001c003138a) (w 0x1f7a0a8cc370266 0x6f618a8ac90f9e 0x1a7402686410cc5 0x146c1ef41c98006))) (q (q (w 0x13641e48186839b 0x454331804d00ca 0x81c3408201058a 0x1a742f482150e8e) (w 0x147c34e8ca30006 0xc026866300ca 0x82404286808463 0xc118869d0e8e)) (q (w 0x7261188a990392 0x35457780551461 0x96430680af01ae 0x724001869d0e26) (w 0x147c03241c98462 0x1a741e481c904fa 0xe3a48003009a 0x13ba032c2071369)))) (q (q (q (w 0xaec1ad40ad815a 0xc3818a7d074e 0x2d1c51841c98e92 0x2c340e442318006) (w 0xf44577808d0de2 0x72651882310a42 0xcfc42d83ff0851 0x226c53e8053117a)) (q (w 0xd5c60588bb0006 0x28c40e4800302be 0x1c60d280708393 0x8c620c8b9f117d) (w 0x1d2434e83a30c19 0xc0298bd914ee 0x1c4c05b81f90792 0x38415f427b8392))) (q (q (w 0x81c407427d97b2 0x17a4340827d0d3a 0x1a41e48aef0116 0x1c4c126824f03f2) (w 0x1a43628a9d0392 0xe6213ec27b0a42 0x28402883650832 0xacc17c83dd07ae)) (q (w 0x2c6418782ef067e 0xafc4d78740857f 0x53c13d873b0622 0x12c42be874904fa) (w 0xf240e4871303f2 0x96453b860c857f 0x117c0d2869d0b72 0xdc21d843d0e82))))) (q (q (q (q (w 0x1cec00182bf0dba 0x53c13d852100d2 0x7e4381874904fa 0x1a61e481c90e26) (w 0x17c06880a90de1 0xf240fc8069011a 0x14840e487130006 0xf24032406984f6)) (q (w 0xcf453e86dc80cb 0x19434e8bd9014a 0x29e42f4868103f2 0xc1e48aef0122) (w 0x7c01380050e76 0xe0e4871300d2 0x64a032c2dd07bd 0x17c16b4069834a))) (q (q (w 0x1f603e80d48153 0x12c423a87770039 0x177c25d840b0ef6 0x2374178836b06b2) (w 0x17ac2f085d50076 0x18e200ec003070e 0x129421a81cb02ca 0x167c2d7857d0912)) (q (w 0x252c3b684b10676 0x11cc259891d0b26 0x172424885ed0876 0xf842f582f10ba6) (w 0x742f340d18bc6 0x178c00183e101a2 0x23741c3838506d6 0x17942f085d50076)))) (q (q (q (w 0x32140478a3c803b 0x7c3c08abb0b96 0x209c1758387018a 0x23742eb801d0efe) (w 0xc6c00ec5e10baa 0x17b402385da811f 0x102429a840081a3 0xb9c3b6859f0912)) (q (w 0x17b42ed84730966 0x17ac1b58003018a 0x34400e85e5070e 0x23e04785e682cb) (w 0x17420c9c4730f89 0x1dc20e4c26f0f1a 0x12c421d83e105ce 0x34424880030bb6))) (q (q (w 0x17b425985e50bc6 0x59400e83850bd6 0xa00ec387011e 0x173a047c5eb08e6) (w 0x12cc2e6804f09fa 0x5962f585e30bda 0x8040b281a513a1 0x173408e81f282cb)) (q (w 0x59424584090992 0x13ac3b685110b3e 0x12cc02785cf0392 0x17b404785e30bd6) (w 0xefc4c9899082cb 0x10ec12c85c714c6 0x17841d284a3094e 0x17b4259801d0baa)))))) (q (q (q (q (q (w 0x743b685af07ae 0x12cc04781650ba2 0x23e06885ed0bd6 0x27f42c7416592ee) (w 0x596047801d02ca 0x4d45d888a11099 0x174402789e70b9e 0x126415d82010eb2)) (q (w 0x178c1a3835306d2 0xf5c182803b05a2 0x173a09ac01d102a 0x173427e81f9812a) (w 0x4d415c8a0d1136 0x298c2e384c30812 0xf5c1ef832513fa 0x17842f1808f02ca))) (q (q (w 0x23e2f6801d0baa 0xf5c1b483471321 0x20fc07085d0826b 0xc4fd85eb008e) (w 0xb3453185c70bb6 0x17841eb83df026a 0x175400e808f0bda 0x5960e481f8811f)) (q (w 0x179c06a80550aed 0x72648180b7011e 0x1342dc82590bd9 0x36c2e381650ba2) (w 0xf8443741658392 0xf7c07081648393 0x38445241f9803a 0x9f656e86a484f7)))) (q (q (q (w 0x1c1215fc04f11ed 0xd8419685db06ea 0xc8c48442cd86be 0x2ecc56f850485bb) (w 0xc9431789e305db 0x1ce439f84b30e7a 0xbe63f5870f009a 0xbe617c84b50e7d)) (q (w 0x13c5ec87e317f9 0x1b3425986c8863b 0x44408581e8863f 0x18444dc85548677) (w 0x3c439586cb0a0e 0x24da19ec2f902aa 0xd4419e84b30126 0x73c1268491014a))) (q (q (w 0x7a40f2828d0402 0xbf41d2845f0352 0x23741ee82f10782 0x155c4f1831f0676) (w 0xe1c1c4801d070a 0x761b5814f009a 0x25b41cc82e108fd 0xb861a6804d04be)) (q (w 0x7a40d4855b0521 0x1342ab89e305c2 0x1024196823285c3 0x2f341f0847f09ee) (w 0x27743178b23134a 0x4a119c04d009e 0xcba009c3d1096a 0x61c16184fb0fd2))))) (q (q (q (q (w 0x1cdc08e84ad0fe2 0x13c34280210e56 0x1c1c1dd82c3809a 0x4c36688e505e2) (w 0x18d408581430296 0xa443d383e30466 0xdac17c815501e2 0xb84026804f0042)) (q (w 0x1b340a24013803a 0x50e0268493009e 0x50c25a81c30289 0xb84249804f02fa) (w 0x50e0268013003a 0x22040f987e509b9 0x19fc2f3890904a2 0x13c256871f0d7e))) (q (q (w 0x278c119432f809a 0xbc41e082fd065e 0xdac17c815501e2 0xb841ca804f0042) (w 0x1340098201003a 0x8cc44c84aa8467 0x4c2498391069a 0xb0a119c01d05c2)) (q (w 0x1b3438388e505e2 0x50c11984b50e5a 0xdac17c815501e2 0xe020a1c01d05c2) (w 0xa3c130817908c6 0x13400984930286 0xb841c7801d05c2 0x4e1ee801d009a)))) (q (q (q (w 0xf7a00ec2850dc1 0x12d433f40138026 0x50e026804f0d0a 0x191a0aac839147d) (w 0xe3c0bccbcb096e 0x20b402689e30c5e 0x1b02009c013122a 0x1caa119c6cd096a)) (q (w 0x2452142c71f096a 0xb8602682c381c2 0x12dc39b42fd8026 0x13c194432f8e1a) (w 0xcee026882d0653 0x1a1219ec25f02f1 0x1a121a0c6830966 0xc941a3c675096e))) (q (q (w 0x4a1a6c04d009e 0xd4e4168351864a 0x8fc14582011065 0x4740da804d095a) (w 0xd340628445065e 0xd4c1a8801302fa 0xd6e026804f05fa 0xcf602682610679)) (q (w 0x125c204850105fd 0xa240d3817903aa 0xd6c001804d095a 0xd4c1a8832f023a) (w 0xbe400982fd069a 0x53c557801285f3 0xd6c0d482f88027 0xcf217cc2fd009a)))))))) (q (q (q (q (q (q (q (w 0x13417e83511832 0xcec17c434d86a6 0xbf41a8834d0026 0x1fac387401382fa) (w 0xe6c3a882fe85f3 0x134027834685fb 0xc48582fc8677 0x75459f832f0676)) (q (w 0x6a441681790452 0x4c17c804d034e 0x2f343a7839a83ab 0x2c8c5bb81e9088a) (w 0x13c2568201039e 0x6a40da801302fa 0xa3217ec04d034e 0x1340ea82fd064a))) (q (q (w 0xbf602784e883ab 0x5b40e7804d0492 0x754026828d0702 0x754026891501c2) (w 0x756256887c82db 0x75408e8177065d 0x20b419d822f02f2 0x8040e78325122a)) (q (w 0x4c026828f0516 0x5b611f816d036a 0x756026804f0681 0xcf40268c191059) (w 0xaec18585ee847f 0x47427d88d907fa 0xc1f0843905c6 0xe6c27c857905f2)))) (q (q (q (w 0x20b40be8329065e 0x926009833b009a 0x12b427d87bb03e5 0x8bc546811d0312) (w 0xa44100804f095a 0x1340098249064a 0x62443381e48313 0x13419282610522)) (q (w 0x12cc39a41898492 0x79464182f98e6e 0x1112194c04d04c2 0xc943178bcd16ee) (w 0x13c130825f0652 0x9240c48329809a 0xc94147418982fa 0x624124832f809a))) (q (q (w 0x6a41c78bcc8313 0x3142228325034e 0x6240be804f0492 0xe3c591433b809a) (w 0x624192833b023a 0xcee026804f0492 0x13da176c2ed0099 0x1341c78bb716ba)) (q (w 0xff417182bb0616 0x15e44ee83e10872 0x60427d88d909f2 0xca41464181895a) (w 0xbb40c08bcd0452 0x13c06284450676 0xc940d381a902fa 0x4c02681890492))))) (q (q (q (q (w 0x2f540028aac8303 0x294183824d0576 0x1340278a4505ce 0x1cfc259873c85db) (w 0x153429b82ec8653 0x740c284f909fe 0xf7463d83a51016 0xca402784ad0836)) (q (w 0x9244b68013064a 0x7942e080c503d2 0x1340c481a70352 0x5b60c0816d02fa) (w 0x2d741fe80890039 0x13e427d857911b2 0xbe408e839b07c2 0x4c00185c102da))) (q (q (w 0x4e0c0832903aa 0x76260831b0e61 0xb0a044c1270026 0xf740b6c04d0026) (w 0x1320c0c013122a 0x626009838104c2 0x40c4b28275024d 0xbf405a8045016e)) (q (w 0x43c0c081890036 0x155c02683810452 0x4c0b684c10466 0x2260098088808b) (w 0x236c04483bb05b5 0x24541198557070e 0xa440a5810b019a 0x5f40098045088e)))) (q (q (q (w 0x24541ef804d02da 0x2fda044c16d0026 0x42c1198089055a 0x1142238557122a) (w 0x1340b6817d0026 0x4c48a816d07ba 0x42c08786348027 0xe1c25c40458222)) (q (w 0xa2a044c2a1054e 0x8e43d340cd839e 0x5b6026804f03d2 0xae2074c39501d1) (w 0x5e20c0c9e713fa 0x626026822f0452 0xdac1c38a3f0041 0x796107846083ab))) (q (q (w 0x4c1ec84c90aad 0x2d7a107c04d095a 0x694107814d028e 0x4c1ec8557009a) (w 0x23d40b6414d895a 0x4c1ec8557034a 0x5b60a6804d095a 0x56c0ca808101ed)) (q (w 0x5b404181e902de 0x534070832f11ea 0x20b42ab831f034a 0x134256801307b2) (w 0x53406e89f6829b 0x3a448a416d809a 0x4c1ec816d034a 0x3a60a6804d095a)))))) (q (q (q (q (q (w 0x4c1ec81a50039 0x17c093804d095a 0x12b400983d9034a 0x940cd401d809a) (w 0xf7c1c3801d07b6 0x13c0d2891501c2 0x134256801307b2 0xf6200ec0e9029a)) (q (w 0x962568013032e 0xad431d84b50c89 0xbc4016807300ea 0xdac472809d06ba) (w 0xa141198915029a 0x15144b084e1008a 0x4540f9850f07be 0x245402680e10286))) (q (q (w 0x840ca84ad04a2 0x58c0278201011a 0x1640298103043e 0x3841488381004a) (w 0x12b400983d9122a 0x3a441a8233009a 0x24d40a64025803a 0x13c00e80251522)) (q (w 0x134256801307b2 0x6a012c243003b 0x534022802505c2 0xe02012c04d003a) (w 0x5bc544402d82b2 0x740a68291051e 0xf6402681a5165e 0x5e2039c4ad0026)))) (q (q (q (w 0xa2c24c864b03be 0x53403983250312 0x4c1ec8025034a 0x740b7804d095a) (w 0x8a4167845e80eb 0x69403a8821171e 0x4c1ec804d004a 0x9600e814d095a)) (q (w 0x5bc0b88afb1041 0x12b400983d9009a 0x96012801d029a 0x245402683250521) (w 0x8fc145402d805a 0x1cc01283250312 0xf64016814d009a 0x9600e84ad0026))) (q (q (w 0x2ed412f83250035 0x6840ce8915008a 0x53400e8025034a 0x12b4026801307b2) (w 0x314c4a28bb28027 0x4e4127825f0c8e 0x4c0ce81a1009e 0x17c13587aa8037)) (q (w 0x314c18d8bb707ba 0x741148c88803b 0x6840ce801b051a 0x26b43c585288037) (w 0xc1401d85b8803b 0x4c646869f049e 0x4ec5c48ab2804b 0x1cf43bc83e10576))))) (q (q (q (q (w 0x15f45cd8529005e 0x16e425881cb0eee 0x4540948735136a 0x5f4393819b107a) (w 0x13c34f83050076 0xb600980250006 0x15c02e8b9b0a51 0x932016c025005a)) (q (w 0x1962022c02500d6 0x1b24022864f022a 0xb434183050076 0x4c012824d036a) (w 0xf40c78310804b 0x9401486c9016a 0xb40c7801d14e6 0x1b2401280b5007a))) (q (q (w 0x304c140819a803b 0x7601280b5003a 0x7600e805f1169 0x252a012c0130b71) (w 0x15f42198631093a 0x4c17380470962 0x55c27884f28053 0x4c1738219005b)) (q (w 0xe943288714807b 0xf40188a45127a 0xa4196832b0de6 0x1d0c21d84410886) (w 0x154c2be81c90866 0xb9c3c984b10432 0xf843a58705008e 0x1b1c39a80030e7a)))) (q (q (q (w 0x7436f817d0e4e 0xb1c18340318026 0xb9c39386c70002 0x1104000c02d0e0a) (w 0x14dc0be87270d8e 0xb9c21981670f26 0x1c14258857d16ba 0x9945a7402d8026)) (q (w 0x93c2538b8304ce 0x192422f403d8026 0x1294022c7430876 0x1db42d787290f8a) (w 0x401b404d8026 0x1b1c1d8804d0942 0x1e4c29b817d0e4e 0x137c5a781630e0a))) (q (q (w 0x2542000c01307ea 0x1ca40008941008a 0x6009876d0b5e 0x1c5409a838910ed) (w 0x4c18383190576 0x10f43a18bed0d3e 0x1163a5870505ce 0x32438a803514f1)) (q (w 0x25441d28b830756 0x7040e98529008a 0xf41268001037e 0xb543a5802d08ca) (w 0x7436f80c509be 0x13ac28f87930a6e 0x1bcc195876d0b5e 0xc41fa8705065a))))))) (q (q (q (q (q (q (w 0x16449b40018026 0x1e342138714805b 0x9bc0458682807b 0x14c294803d0d3e) (w 0xc6c432403d80b2 0x4c39e8705006e 0x6340a780458dbe 0x2e0a026c05f007a)) (q (w 0x1c543a5841b0f7a 0x18c418d83190e86 0xc400187050002 0x1cf43648729009a) (w 0x17c36f802d007a 0x64c34d40018026 0x9e2016c6a10d32 0x6940f2403d8026))) (q (q (w 0xcb4239894a809b 0x281424d40578026 0x1ce00983d280bb 0x123a03ac0130919) (w 0x4c244409d8026 0x49e009848a81d3 0x115a09ac0130945 0x4c252413b8026)) (q (w 0x53600984a68287 0x24aa0abc0130fbd 0x4c3b641638026 0x5b6009841282cf) (w 0x16fa0bcc01309d5 0x4c49c41898026 0x74e0098792831b 0x18c20f2c0130961)))) (q (q (q (w 0x4c49741e98026 0x86600987e6841f 0x252a10fc0130ef1 0x4c2b742338026) (w 0x9260098c32847f 0x13f2128c0131945 0x4c0b4426b8026 0x9d6009895e82d3)) (q (w 0xf1213cc0131835 0x4c1e342818026 0xad600983ce850b 0x1d9a15cc01312d1) (w 0x4c3da42c38026 0xb56009842c858f 0xaa170c0130c81 0x4c43b402b8026))) (q (q (w 0xbe6009891685db 0x26d20e2c0130389 0x4c455431f8026 0xde0098036864b) (w 0x16a20c1c0130305 0x4c05d43298026 0x88600982208177 0x203a197c0130f8d)) (q (w 0x4c265433b8026 0xd0600983b4867b 0xbca134c01304d1 0x4c2d942f38026) (w 0xd360098430868f 0x18b2009c0130379 0x1eec0c441bd8116 0x185402389d486a3))))) (q (q (q (q (w 0x1bdc023871686a7 0x2ce13780b286b7 0x2912137c76b0e29 0x109c0b343658136) (w 0x2d921bcc2c30ab2 0xdee0d28b2f14da 0x10645448159150d 0xe060d28b2f009e)) (q (w 0x156403882b90e2d 0x107c2b0877302ce 0x208403784c90702 0x36407080dd06f6) (w 0x1a1215cc1a5009a 0x2c521bdc673008e 0x24c439805f1006 0xae402788a50723))) (q (q (w 0xe643c088a48733 0x11521ccc2b9018a 0x2f64029805f011a 0xe6615c80930732) (w 0x22941cdc0e111d5 0x1cfa15cc2b90732 0xe421ccc6ff008e 0x13c15c805f104e)) (q (w 0xecc1e181d28573 0x2943e58391808e 0x188c00b88170626 0x24c05b87f30747) (w 0xae615c83b1816a 0xcea1dac54d0319 0x20943e643bb840e 0x172c10380930572)))) (q (q (q (w 0xae43e680b3010e 0x2cc0b385170126 0x93c01243bf8572 0xf0e42f81268783) (w 0xefa1e2c473024d 0x2543f643bf811a 0x24c1df808d078f 0xf26012840c877f)) (q (w 0x174434f84830b45 0x17d41b5856a879f 0x2dec0ef82650932 0x6d4100824d1166) (w 0xf3c1a881f503e6 0x1a3c3508691145a 0x13bc04380250d2a 0xae41a98003116a))) (q (q (w 0x66c08a83b1012a 0xf3e1df805302be 0x1fec26288c90cfd 0x9dc1d58519068e) (w 0x19f433986850cea 0xc04383cf0cd2 0x24c0af805314e6 0xefc04a82b906a6)) (q (w 0x232460b8494868f 0x146434187fb070e 0x17cc13b883f0766 0x19a433e86730d0a) (w 0x5241b443cf86a6 0x7cc24a820115fe 0xf4e08a8351070e 0x28b41e985bd0d3d)))))) (q (q (q (q (q (w 0xf3c10c868f0d42 0x341a38a7702ca 0xc45a84ef010e 0x29cc1fa82b906a6) (w 0x45404983b1012a 0xefc029815f0336 0x58c530866882cb 0x29dc2c58b3f0906)) (q (w 0xd4c0498a73010e 0x6d402985710572 0x2543cd81cf141e 0x594127824d001a) (w 0x8661d883bf02be 0x25433a878f149d 0x7d210cc219077e 0x9340da821906a2))) (q (q (w 0xd4c08a8165049e 0x57c02980950336 0x59615c83b1077e 0x2f8210cc12b1075) (w 0x1b641a3c1e507c2 0x10d21d8c03b0dae 0x7942be80371782 0x11c1398828879f)) (q (w 0x954576837b0516 0x9560378165012a 0x1bd42bd87e911d9 0xb9c02384370e6e) (w 0x1bdc1b8870487a7 0x10244bf88ff07f3 0x23642c383f706d6 0xf8421a857b0fd2)))) (q (q (q (w 0xf4c37186fd057a 0x954159843b079e 0x90c43a844f08a6 0x5c40a7843b079e) (w 0xf3e21d814f0762 0xdac16cc2d90971 0xf4e3b0870f0b3a 0x49a1fdc6ff0d7a)) (q (w 0x196c31c81f9042a 0xebc12b82530e1e 0x164c0a183ab01a6 0x1a641fd873d08e6) (w 0x18dc35d843b009e 0x1bfc39f86bd0e5e 0x59c2d781890eba 0xdac19e42538732))) (q (q (w 0x1c3c32d81f907ae 0x11cc2c983ab01a6 0x1bfc39f83990d7a 0xebc1e9873c875f) (w 0x1af421d82530cfa 0x1cfc1cc844f07c6 0xacc15683cf0dfe 0x94e0b8887505e2)) (q (w 0x1cf423881dd0931 0x1c3c62a8371027e 0x83c1b5897f1932 0x1cfc37f82530dda) (w 0x5c41f888750732 0x1cbc21d814f0762 0xebc16b413f879e 0x19f4222834f0e7a))))) (q (q (q (q (w 0x25416b41dd818a 0x45411f4253818a 0xf640ee8253047f 0xf8c227839902be) (w 0x5c40a7843b000a 0x25c10c41dd827e 0x1de03b80c8812f 0x116418683bf05ad)) (q (w 0x58422780c50806 0x94e09f81dd02e2 0x80410488210d31 0x4d42da875d024e) (w 0x1024239807701a6 0x24d423082cf0e7a 0x62c091812d01ee 0xc0404b867d04a6))) (q (q (w 0xf8c43a844f0e7e 0x7740b0824b0486 0x4fc0b8843b0dfe 0x2e7c20141358d7a) (w 0x35404380ea83bb 0xb2c11b8b8a81d7 0x112075c48101d6 0x2f0c1eb836b058e)) (q (w 0x32403c84830586 0x10dc0e9855f01d6 0x2f0a022c1e50afa 0xa2c11382c317b2) (w 0x157c2be8437008a 0x95416781d303ca 0xb5c204841d08b2 0x10ec222834f0806)))) (q (q (q (w 0x4d409f80c5029e 0xe4021800d000a 0x57c1238243007e 0x114c43a82b307c6) (w 0x214022c171089e 0x3140fd82d681d7 0x94e24081e1012a 0x16c410d892102a1)) (q (w 0x1ec1294151928e 0xacc123824301d6 0x251c1678151001a 0x5c42278875008a) (w 0x31409f800502be 0x157c1618b5480f7 0x1952075cb050a8a 0x54633383d9008e))) (q (q (w 0x7fc0a88911047d 0xb3c03d80c903b2 0x113c022804f128e 0x90c123815f07c6) (w 0x5c40a780430072 0x78201cc13f018a 0x90c123823700ce 0x1160c882d68087)) (q (w 0xacc24080810085 0xc3407c80970462 0x107416782a908b2 0x4fc062816103ba) (w 0x5c401c8875089e 0x230c23985b68087 0xdc382407b824e 0x15f421b807b0dbe))))))))) (q (q (q (q (q (q (q (q (w 0x8040c481e50eba 0x53c21d80430516 0x11642048231026a 0x4fc062816103ba) (w 0x5c401c8243089e 0x1c143ae847a8087 0x804140855d0e0e 0x107c582835b050a)) (q (w 0x384010828b01a2 0x95409c835301ba 0xc3407c80770086 0x25c20e8459059e) (w 0xc04229823103ba 0xf8c43a844f0552 0xe40b0824b0486 0xc0b880c5027e))) (q (q (w 0xc3c02f81608073 0x5c443a82fb0ea6 0x15f40f240398072 0x1de20a813a8087) (w 0x1a5c34c82ff0cd1 0x74c2a982e480f7 0xe1c0ab8674812f 0x17cc2b586848193)) (q (w 0xe9406440d186d6 0xf5414640c986d6 0x964334856b0cea 0x24742de8201049e) (w 0xe9406486830d0a 0x19d2064c5f306d6 0x24742b58a5d0712 0x1a0c1bd85f306d6)))) (q (q (q (w 0x342093c6690d0a 0xe1c33a80d186f6 0x19d44828126826b 0x4d41bd80c901a2) (w 0x24d40d284448193 0x151451f867281a3 0x841bd836b03a6 0x19e407240c98192)) (q (w 0x622072c0c90cda 0x4d651f81278fd2 0x120a09fc8e30191 0x24742de820113d2) (w 0xe945fd86850d06 0x19b433c80e5027e 0x32406d813906d6 0x3965d680030193))) (q (q (w 0xcba09fc41911d1 0x2a3c0bc4161865a 0x41c0ac899482e3 0x77626a868a83b3) (w 0x8c602782930261 0x2a6a11fc32316a9 0x15cc0b64247811a 0x19ac33b83b7171a)) (q (w 0x167434242538d06 0xdac064867506f6 0xe4400b40c98ce6 0xc4c40b8b1f0f96) (w 0xcca12ac0a50102 0x2d5a149c2b107de 0xaa60c482210fd2 0x2472158c27306f5))))) (q (q (q (q (w 0x4d43838705041a 0xb3e09a85da8597 0xb9608288ad0fd9 0x2c004812d1125) (w 0xfb41494007800e 0x164096819a8527 0xc0658486d285ff 0x1e72186c21505c1)) (q (w 0x67c61b898f03b6 0xcb450841a38346 0xcbe602871483b7 0x188a054c0a917b9) (w 0xe260f8801705ce 0xed405280b5102e 0xf6104803c875f 0x2042a3851f05d9))) (q (q (w 0xb4c19687a306c2 0x2c453e87050576 0x52c0d984190d3e 0x17c0cd81990806) (w 0x2c606283050076 0x7cc28785450599 0x743d180810906 0xc1401d88730d06)) (q (w 0x12541b58328803b 0x1a240e942d38246 0xec04082d285db 0xb4e1ff82bb060a) (w 0x13bc338809f0935 0xb4c3f980b70fc6 0x263415d83ff003a 0x29f40588115018a)))) (q (q (q (w 0x20f41ab8860803b 0x2c602f88730256 0x29f415d81270599 0x204093c3050076) (w 0x2c4010801d090a 0xbac1ff8898803b 0x22d40d9830f0622 0x1fcc3d183570ae2)) (q (w 0x17c439801d0ff2 0x1f8c06e84ee803b 0x2c7454442d3816e 0x49e010828b024e) (w 0x326448785650845 0x2ed40f084710652 0x62c144842b163a 0xaec09381a1034a))) (q (q (w 0xc1401d82430622 0x19c54e80810042 0x36420f8873018a 0x21743f9890d066e) (w 0x17c00e80b105a6 0x65c143824c824f 0x2d419b8a9d024e 0x74169885d0fe6)) (q (w 0x76439805f0162 0x2c65db831b18a5 0xebc041801b1149 0x4e40d2802105a6) (w 0x9ec06a80af009e 0x229200dc01d034a 0x13c0cc812d07b6 0x37412a80d4824f)))))) (q (q (q (q (q (w 0xb4c0cc812d024e 0x1c12093c01d009e 0x169c1ad809d0502 0x3ac20f82a90402) (w 0x118409e84091042 0x38406c8b05165e 0x49c0268935022e 0x7400d81990246)) (q (w 0x93200dc04f0042 0x30f42728bed008a 0x7414780cf018a 0x1160d28b2f00b2) (w 0x2cbc0228c8316c9 0x3140544045834a 0x2c402c871b0246 0x6c12f8045003a))) (q (q (w 0x33c066824c808b 0x6440c78b7b051e 0x31414982d70246 0x7400d804500b2) (w 0x18ac23981608037 0x7457140458f62 0x70402240a980b2 0x1161d7824d036a)) (q (w 0x3dc058c31b0385 0x93400081c10c46 0x1641a983af008a 0x4ac010819100a6) (w 0x2c605886a4808b 0x2040f981350b41 0x4fc1b580b101ee 0x6243dd88d30932)))) (q (q (q (w 0x77c1a98021022a 0xecc2de40b183ae 0x1a84066c68f0bea 0xecc0408620819f) (w 0x3ae0c4875d0b7a 0x1da208bc03d0d09 0x45c23980eb0102 0x6240bc875d0a3e)) (q (w 0x1fb2075c3530042 0x5e4075851f007a 0xd4c0588001019e 0x2dec022824f03ce) (w 0x48c095818f0526 0x7402c80530152 0x20417240458036 0x33434f40a98906))) (q (q (w 0xeba058c0250d42 0x33605b824105fe 0xd4c12782650161 0x44c3ed85e08163) (w 0x3ae3e88b71169e 0x35c075812f0791 0x354058826d14f2 0x8400e824f019a)) (q (w 0xb434f40b186a6 0x5e428f8277019b 0xcea075c353025e 0xd4c07587d1189e) (w 0x1744020869081d7 0x247423d836b06e2 0x15d41b6816c822f 0x45c10584d101fe))))) (q (q (q (q (w 0x186c0c4875d08a6 0xb423986870d26 0x50c1d282f70886 0x1a7c34c84730b7a) (w 0x1fec01286690d42 0x71c1a983f5031a 0x7ca016c02101d6 0x3ae08a87ed06a2)) (q (w 0x12041578acd0665 0x9340f0818b0072 0x2040e08067046e 0x8405483af01d6) (w 0x4b408480c506a6 0x7d414286748073 0x6240b387bb0ab2 0x93406b80df036a))) (q (q (w 0x57c05b84ef0fc6 0xd4c01081150072 0x20441b8891c8073 0x20c3e5852905ca) (w 0x24fc19440a98102 0xd4c01080a9160a 0x2a60cd815f018a 0x6243f4893f0599)) (q (w 0xebc06a40eb8042 0x2a4075808301be 0x57c06283530042 0x14f201cc0390336) (w 0x96448e860514f2 0x191c5a781130412 0x29d2054ca670fa2 0xb401c80a91626)))) (q (q (q (w 0x11400e80b1018a 0x6ca016c01b06a6 0x31454b8199117e 0x1a3c51681e88073) (w 0x1a2c3508699108a 0xdc25081e88153 0x19cc2d081f2806f 0x225c53c83008163)) (q (w 0x212453c8b0a81d7 0x1a1444585ec81ff 0x3ac01b80fe822f 0x2c408b832d026a) (w 0x840c487bb0152 0x37c4524037822a 0x28461b40b1806e 0x35401b80b10456))) (q (q (w 0x840968353075e 0x7040fa87ec806f 0xdc0a7824d036a 0xd4c0c487bb075e) (w 0xde010812d022a 0x8ac0508c370365 0x15c405b84ef0fc6 0x15a41e689fc8143)) (q (w 0x35401280a88163 0x93c01b40a9875e 0xe409680a10152 0x840628a970226) (w 0xb400e829306a6 0x7410c80450036 0xecc1cf401b82a2 0x19e43c680b2806f))))))) (q (q (q (q (q (q (w 0x11609a86fa8073 0x277a050c2bb106d 0x11c39640a9977a 0xdac02240eb8df6) (w 0xf8402b872911fe 0x191c1f782b7179a 0x44408786270df6 0x102022c0030216)) (q (w 0xdd416a85e1074a 0xdac1f9872916e2 0xfb420082bb1482 0x43c085864707de) (w 0x1fa4022832d0222 0x1bec0758189031a 0x42c088810f0c4e 0x11604a871d0006))) (q (q (w 0x15e3af839507e5 0x44408585970fa1 0x15c3948679021e 0x2a43854045808a) (w 0x9ac5e64045808a 0x114027887a80af 0x42c087817d00ae 0x11402786790222)) (q (w 0x92c00e847c81d7 0xf643d5810f0572 0x384027803901d6 0xc054870b008a) (w 0x765de87210c2e 0xc2a01cc06d0671 0x11600e82c90f12 0x1452054c2170e95)))) (q (q (q (w 0xc8c16f40eb84d6 0x37c1a283de81ff 0x2ada085c06d0132 0x42a087c36306ce) (w 0xf5a085c10f0642 0x42c04a806d13b6 0x42c04a806d068a 0xe604a80388217)) (q (w 0xbb2087c20103fd 0x44619383050076 0xe403683210131 0x48e49887ca822f) (w 0x91a093c2b30669 0xd9c08582a1008a 0x42e1b38a48808b 0xc1401d81231555))) (q (q (w 0x48e049806d064e 0x114091810b145d 0x27b408b836705c6 0xb82022c11706ce) (w 0x284176410b8ffa 0x8419383050076 0x11404381270072 0x35c056404580da)) (q (w 0x8415d811080db 0x114185803906ce 0x11616e82de8073 0x145400b811d043d) (w 0x38c44140a18fda 0x502071c01d04c6 0x8b43dc411180aa 0x117c22581f6822f))))) (q (q (q (q (w 0x1a142ce86728247 0xac416782cb0cea 0x4b600e8392824f 0x22007c01d001d) (w 0x741c14009803a 0x4fe00e88da825f 0x2d920a0c01d1011 0x745fd4143803a)) (q (w 0x5b600e8bb482c3 0x44a0c5c01d16dd 0x745444113803a 0x64600e825c831f) (w 0x127a0cbc01d03cd 0x745bd4199803a 0x70600e87e08343 0x1920e1c01d0da9))) (q (q (w 0x743ce4065803a 0x4f600e813c838f 0x2fda0c0c01d0301 0x7400341d7803a) (w 0x7600e81a2800f 0x14ea0d1c86703ed 0x10c49941e18436 0xa6c53440438d96)) (q (w 0x165400181e78532 0xf0a0fbc2730312 0x50c410859f0402 0x79c32685bb034a) (w 0x1b2c64181f708e6 0x31455141f78006 0x7dc3638c8303c6 0x82e01c89a283ef)))) (q (q (q (w 0xa5c14a84d303a5 0x1a8c0fb80b3042f 0x17c3d4801a8433 0x5f4001821906b2) (w 0x79c443809c8457 0xdac20486c70412 0x1a9c1058a1311ce 0x7dc34386cb0456)) (q (w 0x27600180c50432 0x10ec4d883971015 0x6342a2857910fe 0x31404e858d119e) (w 0x8640fb80b303c6 0xff43bb81e4813b 0x79e18c86ae83c7 0x79a0f1c11d03c5))) (q (q (w 0x79e01d80b30f1a 0x174c2fb83b90179 0x36435786a70d96 0xa643c6816501ba) (w 0x10ca05ec04d042e 0x23642be83f70892 0x7de14a818903ca 0x2f4059829b052e)) (q (w 0x2f635d809d0d6e 0x1aec14d803b03ed 0x2f414b809d0d6e 0x193413981e2817b) (w 0xa5404e86b7017a 0x10c35d409d8536 0x27435f829b052e 0x2544d8404383ce)))))) (q (q (q (q (q (w 0xa5418385330fd2 0x1a8c021866b052e 0xe7424e887e8087 0x634119854d0af2) (w 0xec14c829b052e 0xc36586ab060a 0x4940b640438086 0x814346409d83c2)) (q (w 0x4961038250817b 0x786049808d0f95 0x301a0b7c16f02d9 0xcea0f1c3eb0b3a) (w 0x59c28b837f0c26 0x16ac18f41e79222 0x13c031875a83ef 0x1a65608068840b))) (q (q (w 0xa073c1a501cd 0x5f411d81a3005a 0xe0423041a382ca 0x39c09e88210346) (w 0x13c0d280690272 0x4e2024c04f0092 0x13c01d830504f6 0xc6c10240498092)) (q (w 0x124488815080d3 0x54209cc66501cf 0x20bc476413d82ca 0xf8435681a387fa) (w 0x2d0400b8003057a 0x22c01d84510a2a 0x4e407381150122 0x1cdc1f081a2840b)))) (q (q (q (w 0xc1402386f51662 0x27c416641a38076 0xff42b6854506be 0x1bf437183e1057a) (w 0x22cc08981df0346 0x14c001824d0732 0x4e401d820502be 0x48408a8085012a)) (q (w 0xa0d1c1fd01ce 0x114428a8b41136e 0x68c05280b7102e 0x22c09c803b022a) (w 0x1ab20d1c09101ce 0x2bd435e83e10796 0x22c54e84510a2a 0xc16280850122))) (q (q (w 0x68c0ff81b50272 0x57c0e080688273 0xec0d181ff0272 0x11c37a406981ce) (w 0x4e6034806f0dc6 0x68e01d82e70a11 0x1f2c023c0470c55 0x706048815f0116)) (q (w 0x197c1f081a30ca9 0x1244888003029e 0xec09c82bd0382 0xec182883a8273) (w 0x197201dc06900de 0x24440e0803b0272 0x11c3d8403b8092 0x14c04580491222))))) (q (q (q (q (w 0xec07380910336 0x2cc1bd806903f6 0x35c142403b8092 0x12601d831e808f) (w 0x1baa034c03b1049 0xec1e0406f9086 0xec0b883d88167 0x4e601d818c81cf)) (q (w 0x920c6c03b0775 0xec0b340258076 0x7120d1c55902cf 0x1e4403941c18076) (w 0x71610082e080e7 0x23448787990e21 0x1fd20efc03b0102 0x55400141ff8076))) (q (q (w 0x23437781d30a8a 0x1c040ff869b01c2 0x4d20aac03b03be 0x23437787011072) (w 0xec0ef815501b6 0x62c1ee41558006 0xec0c3418b87be 0x5fe01d817e830f)) (q (w 0x9da0c2c03b0309 0xec0f741df8076 0x7ce01d81f283df 0x7d20f6c03b03d9) (w 0xec3ac41f58076 0x85e0218884840b 0x24c20abc03b02ad 0xec17442198076)))) (q (q (q (w 0x8b601d891c8457 0x58a11bc03b0b39 0xec41f41638076 0x5e601d81788477) (w 0x74a0c4c03b0311 0xec0f241d38076 0x7a601d81e883cb 0x14aa120c043099d)) (q (w 0xec10742438086 0x91e01d8870841f 0x8ca10fc03b043d 0xec2de42338076) (w 0x95601d895a8497 0x9d20b4c04302d1 0xec10e425d8076 0x9b601d82c6843b))) (q (q (w 0x84a139c03b05f1 0x10c15242138076 0x2ee01d80ba84eb 0x29a110c03b0441) (w 0xec19d40a78076 0x9ee01d833c84ef 0x9a2140c0430681 0x10c17942698076)) (q (w 0xec1a642878076 0x10c01d80128513 0xa4e01d86008027 0x64a021c0431875) (w 0xec06741938076 0x28601d80a0819f 0xf20b8c03b02e1 0xec176403d8076)))))))) (q (q (q (q (q (q (w 0x4d601d8134852b 0xd1a04bc03b012d 0xec06642978076 0x2f601d80bc819b) (w 0x7da0f1c03b03c5 0x14440f9403b8076 0x19fc0a8890902f2 0xa6602788fc83ef)) (q (w 0x8f2044c0890ec1 0xd3c09b423d809e 0xb60b2802c826f 0x61a03ec00d00f9) (w 0x93c13b429b822a 0x74c23387d28543 0x58e106827b02c6 0x82403a846703dd))) (q (q (w 0x7600e893480eb 0x1d2a0f7c2010091 0x175a104c5ed042a 0x39a10ac6df041a) (w 0x53c07e829d0c7a 0x51c0d040e781f2 0x2ab4151840702b2 0x59400d4147853a)) (q (w 0x51c556810d02fa 0x3e414e80fd0006 0x53c0b840e781ce 0x5960d780f8828f) (w 0x74a0b8c2370f95 0xa13dc2bd09a6 0x18ac0a780170752 0x14540b281e50afa)))) (q (q (q (w 0x14440fa40e781ce 0x6a43bf846e8547 0xe141c381c3027e 0x4fe1ef83dd039a) (w 0x5e20d4c305035e 0x182a0d7c2df0546 0x5e20e1c6110526 0x11cc07441cd8a3e)) (q (w 0x1e413280c081d3 0x30610381f280f3 0x31540ab42939206 0xa3c57b8bb28547) (w 0xa9606e811711ea 0x2ecc11380a30519 0x37408b82a5034e 0x28e3c382a306d6))) (q (q (w 0x1e1c39f80710dfd 0x314011407187a2 0x17208bc071009e 0x7cc1b482010576) (w 0x8dc1b5805d8072 0x62428888d90e7e 0x1cbc08e86ff02f2 0x19f40388151022e)) (q (w 0x32641514071809e 0x206c1e880a300e2 0xc239817a80e3 0x19f4106873f18aa) (w 0x1c439e837d009e 0xcca038c0a30bca 0x67c0a840a38836 0x5660ac8150822f))))) (q (q (q (q (w 0xd720bdca3f0e09 0x1d743dd87e900ea 0x1a6103806880eb 0x31e59f80c7186d) (w 0x1b420d3c3190c3d 0x6243f481350b0e 0xa365378150844f 0x1d63f4807502f5)) (q (w 0xa20bdc19f03b1 0x9640ef419f865a 0xc5c0c186de83b3 0x926124872683bf) (w 0x20da151c0f71575 0xc8c3fe42a5882e 0xabe31e81508553 0x77e0c181df0e85))) (q (q (w 0xc5412183770501 0x3be07782708487 0x5a2134c2690ded 0x16bc1d5823706ee) (w 0x1714187416982ce 0x23b43824281917a 0x21ac61b42b18e6a 0x5dc1e68935003a)) (q (w 0xace1c589fc803b 0xa8a15bc3a71589 0x143439e42a381fa 0xb1e2c186de8573) (w 0x34602780c501a1 0x7ca164c0710e1d 0x20840a842cb841a 0x1941848782859f)))) (q (q (q (w 0x6a41ef83dd054a 0x5a6239816880cb 0xcbc1b882b70b21 0x5520d4c1df0c3e) (w 0x2b3c14841df8646 0xa3a148c04f034a 0x69414888f502de 0x1b7c30f818282df)) (q (w 0x1ce19180728523 0x82e1b5820b0ead 0x1c1a152c89b02a1 0xc020edc5ed03b6) (w 0x183a110c2210632 0x5dc0e342d38c42 0x58e1ba8162838f 0x4c2090c12102a1))) (q (q (w 0x4a40a8413182fa 0x16602c81508253 0x542030c17d00c1 0x6940a84195832a) (w 0x6ae0be81aa834b 0x5420cdc19b02a1 0x4ac0a8415f82be 0x14e02981508257)) (q (w 0x54202fc05f02a1 0x5f40d6419d833a 0x4ce0be8132835b 0x279216ac8b302a1) (w 0x29cc0a842dd82fa 0xba653e815085cb 0x2afa176c17d1559 0x5040a842f382fa)))))) (q (q (q (q (q (w 0xbde5a081508283 0x275a17ccb4302a1 0x20f40a8430182fa 0x50e0a181508613) (w 0x2eea181c30302a1 0x5f44cf431582fa 0xca62778150863f 0x1112197c4d702a1)) (q (w 0x44c0a8433582fa 0x63e0c781508227 0x5420adc15b02a1 0x65c0a84337900a) (w 0xce64ca8150832f 0x2f520a2c17d0289 0xd5c0a8433b82fa 0x8e0be8022867b))) (q (q (w 0x54209bc17d026d 0x2b40a843419006 0xafe0be82be815b 0x542018c03102a1) (w 0x5f418e40018002 0x8c60be8230863b 0x5421a2c7a302a1 0x5ec0a8406d80da)) (q (w 0x1e003815082f7 0x54217fc2ff02a1 0x1340a8402d805a 0x5f60be81f6809b) (w 0x542031c06302a1 0x5bc0a841f7974e 0x5463ee815082df 0x5821a3ca990bd9)))) (q (q (q (w 0xdc409a416181b6 0xd3634f86910d1e 0x1b404180810f95 0x108425f898680db) (w 0xd4610385e2869f 0x1a2c34781c90d31 0xd4e34b86a10d36 0x1de21e825700ed)) (q (w 0xc3c15d8a05067d 0xdcc3d742578622 0x3dc45f43578ba2 0x9406640fd81fa) (w 0xd665998310819b 0xd6e02a8af10621 0x6aa03bc1cb00ed 0x5de4c4893502ee))) (q (q (w 0x11da07ec40f01f9 0x161a0e5c6d1058e 0x72c15e82b1167a 0x23b434741cb859a) (w 0x23b431142b18d16 0x24411e42c78c56 0x2b606d808b015a 0x7a2044c9fd0111)) (q (w 0x23b42f1423d865a 0x3a1aec5d70bb6 0x1ff2197c15b065e 0x1f2414b4317862e) (w 0x7fc34d42978e1a 0xa5e14b870e83ff 0xb121afc0250cd1 0x11a2090c2230242))))) (q (q (q (w 0xbd617a8685171a 0x19ba1b1cc7f0e69 0xd9e33d86730752 0x26a40c78143059d) (w 0xcac13a4143834a 0xbbc10c82f1065a 0x6e4120418f85c6 0x90c08c8958834b)) (q (w 0x1bfc383803d07c2 0x1c1431486f90dfa 0x5e428f86730da2 0x7943bb81670ab2) (w 0x6e6048802a807b 0xc42120c8bd0979 0x90e1f0811b0f0a 0x2760ac809d0689))) (q (q (w 0xd62167c3ad0381 0x17c1a082e9004e 0x3741614027827a 0xf434742e9809a) (w 0x1cf40b4873e807b 0x107c03681da82d3 0x5a417381e90432 0x114c174803d065a)) (w 0x1fa401082910352 0x16541f281670ab2 0x36c13d0312 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136349039394862),(1,114),(3,8892371074009248358446),(4,98967590600839),(7,98967590600843),(9,15052993577442152669209),(11,80273610948714),(13,1040449173210423342),(14,75264524642109967228846272),(16,14362787926),(17,8523413693780991590447),(18,532540),(19,126457730220078),(20,37783175096033157212422223),(21,1117019163707097185),(22,9150625492140961980462),(24,1117019162834567214),(25,16711606451),(27,104576695600647841765367834),(28,1728719),(29,9150512907648506642497),(30,614087780321099807087578062938),(32,123709823844505),(33,309515236545922655257369051170),(34,8855473106452396498983),(35,106394622638977971504554071),(36,532536),(37,16443400338),(38,132504104468526),(39,1581239),(40,15436816583),(41,9597706286),(43,8486313016408595161135),(44,9597673518),(46,7261870236195257180381788319965222),(47,13892706350),(48,927820147581829167),(49,131953677172782),(50,8892366595151250333856),(52,175926222970905),(54,614087780985245644135905108014),(55,8486511197880870289497),(56,12952879201),(57,1585399020699525208),(58,127248592617462622073659447),(59,61147023404446352143336132103339712546),(60,6678442016945235763340),(61,886434588447329560670866243631),(62,56826155070416369027842187),(63,1013428676367556761),(68,75264524637605817979953358),(71,1085491219684065304),(75,284756435575738609517805649926),(77,864776896872423488),(78,9187352347651857334318),(80,569507429583138232027809628207),(81,8892375605650315198670),(83,1441283835040071792),(84,1117015867252506713),(85,106115020071059),(86,9150598477141006065710),(88,9187564043226314358990),(89,1548353),(92,1080987069697228864),(93,1035951066577633318),(94,963883582840373274),(95,1035945575462789254),(96,1396151622304055321),(98,227),(99,5050916748231932676825507436077208),(100,119309226369078),(101,1121520016770441400),(102,1117024661869060156),(103,7084252352374509142076),(104,136905372786881),(105,85769021268059),(113,7121262953906067153042),(114,123707273224246),(115,94018043199622),(116,13872514559911175979096),(117,8486159875327285190703),(118,80273610948643),(119,1360122824748253219),(123,873790146729820294),(124,873792345753075846),(125,873796743799586950),(126,9187564043220945027206),(127,8486511180286066548775),(128,873791246241448070),(129,873793445264703622),(130,873797843311214726),(133,74961665822243221167153199),(135,100617260679225),(136,113812406771851),(137,810742502202130478),(139,132503030833198),(140,13208413748962376736809),(141,132506722099342),(143,123709823844545),(144,136901479964718),(145,9150670554527729844392),(146,1441187618577834009),(147,614085966046746488785211154479),(148,100616522227758),(149,127005875298350),(150,1013429226861772953),(151,1121515618656944322),(152,819747502366441519),(153,1035920284480225327),(154,63228026224727),(155,1085467576962695215),(156,416),(157,202317723697256),(158,1761326),(159,72846082635002309433106592),(160,7121240434258193014830),(161,1121528811319820334),(162,8560329688380199059503),(163,1400879),(164,136903359135890),(166,1711436585662906428),(168,1121502421430042670),(169,72543814282106352517783641),(170,16107331696),(171,6510313560),(172,11611234350),(173,132502762119214),(175,11476754478),(176,136904298741917),(177,544998782669348889),(178,770195809891303502),(179,413),(180,74957644071705401122103387),(181,1049465171377447046),(182,98967590625448),(183,8892366577556446773294),(184,5387070839945555566680),(186,8892366589103935963270),(187,75264524642109965752262703),(188,432),(189,1085493966248714286),(190,8855473083357954768943),(191,166029410254886),(192,75264524574543876848099509),(193,1585333595798208599),(194,20267261994),(195,20267261990),(196,420),(197,1013428126678778013),(198,35738154885145),(199,33731959675088826044587666723668959256),(200,1121522765616767180),(201,4612231017211802509372),(202,96768433111086),(203,851277097871843374),(204,869298094256513184),(205,93469629595694),(206,106114751766574),(207,37783175096033157212463183),(208,98967590600871),(209,353),(210,123616908054458805644247046),(211,13825220701),(213,864788446778294319),(214,1080961228892078127),(215,69521499588894111855689775),(216,1035933475129811008),(220,136354878382177),(221,1035933472109625382),(222,1008906931107053664),(224,517964540790104090),(225,1117024659453141020),(226,12415672367),(227,1121528813870022824),(228,896306371617738378730550288463),(229,846825948758482372526382932055),(230,321),(232,1121524415420899488),(233,428),(234,103372345069028727178813531),(235,1121520015965175968),(236,175930249584669),(237,12618257561738132856919),(238,1035945575865385024),(239,16107331681),(240,14429536380),(241,8855446079355061280859),(242,424),(243,74962256118053577792389167),(244,481935743771099215),(245,932348488905343115),(246,1396146674501828646),(247,1515585),(248,12765664862997775466522),(249,170428060852262),(250,170427993702438),(251,1040437628204556334),(252,123709487775768),(255,131954281513072),(258,8389140509),(260,1116976278793625657),(261,74961665925839760250421337),(263,4243215057748501389391),(264,199017712181283),(265,175929981149225),(266,9150512885651294593079),(267,264949393471234821048244518918),(268,563003285842837578),(270,1080990362527006776),(271,517972787932479526),(272,8265105228602304299105),(275,1035941171711115351),(277,1441220604597829661),(278,563016481593032760),(280,7121289981001792012335),(281,63779392733266),(283,68725987041368),(285,4612231017210325770269),(286,4243233072696968011855),(287,12618581870389326913624),(288,8892366589103935963275),(289,108207753118476035049742439),(290,1121502421899878560),(291,616564265231168433073143865382),(292,206724829847640),(293,563016481593065532),(296,175926222979119),(297,511825889608668849076150633836966855770166),(298,68725987049560),(299,13208954238095219023910),(301,12766074746088867758106),(302,53332421484570),(308,1008919572671856666),(309,6912663599),(310,66527433523256),(311,1117015860944019485),(312,1360122824748253222),(313,50583642456090),(314,36271464338121268625244184),(315,4362567736),(316,12987624852547017867351),(317,56630687948874),(318,15034073283),(319,104579684274942151886290970),(320,1117025214175764622),(321,113259899002904),(322,12987624833859279659095),(323,284758551601791844287769075746),(324,3948067150369521066031),(326,1085462629361762350),(328,12987624833855320154190),(329,11437949675490471501862),(330,5839142982),(331,8855473106447900606506),(332,9150454358654194024600),(333,20268245039),(336,12684107832),(337,69823399115048315239088262),(338,13893189678),(340,9150593972441799598137),(343,1040455772025577518),(344,103370758500363520059301952),(345,136905372655817),(346,34760565381070958293868591),(347,12987588805060180320344),(348,1116976277585600567),(351,74962256122560482330738735),(353,1585403422101930081),(354,136901547188390),(355,846813251937981101380261961815),(356,15033966698),(357,1396182408629633049),(358,12618689922695523131462),(359,4243188036150669582362),(360,14430101639),(361,931005868699490840600908587036),(362,103915459821614),(363,8523413693231168536710),(364,8486475169637634523336),(365,1035945575932575944),(366,8560329705972183662639),(367,8486511180284925698087),(368,4362534959),(370,8486322022506594091054),(374,8523413684433464639535),(377,69823804979453883109654575),(378,111834788935341736169455670),(379,7158165463545855164462),(380,873798942554406958),(382,869298094256504986),(383,127005002620974),(384,9187564044321865908271),(385,8486466158035366625326),(387,183623744045126),(388,1040432130646196270),(390,66524815941657),(393,10402971676),(394,75264524642109965081051183),(395,74961665822243222308118585),(398,68009973487634075211726895),(399,131953543487535),(400,1695879),(402,175926223011887),(404,87971266125870),(407,1085468127590965294),(409,8560329705974331457736),(410,9187564043226314096687),(411,113811266027566),(412,8486322025807008301102),(413,97318255804463),(414,113810594684974),(415,16175136971),(417,75264635363109004216041653),(418,873792345753042990),(419,136904298168344),(420,1585335794821431325),(422,9150593972437303091264),(423,9187519004480456212649),(424,8486186877129209618487),(425,109416642148220497774403648),(426,8855306451275012636719),(427,864774697849118784),(429,1540344881343037527),(430,103371644007149794671386648),(431,105565330571318),(432,188022327492678),(433,1117019159479083107),(434,7018189138990618557812818802376730),(435,896338109278121436934127927338),(439,123158188138560),(444,136353267515489),(452,7018223798290547864202894191026202),(455,136902151151776),(456,4612167953620597448730),(461,136904298913985),(462,1558296054712647754),(464,1558296054712582170),(465,927826745188499590),(467,1585335794821455960),(468,109412029908202684592807978),(478,136905372786857),(482,13872514559911175979064),(483,968354193495605302),(498,24832032869),(508,1117015858930720855),(518,131956429291584),(519,136905372786883),(525,16175128777),(527,15033663581),(552,12282052694),(554,1080977170065604742),(565,13651135613328476004402),(566,11806479219254303776797),(577,1116998272919207993),(604,8486475169637500305608),(606,1035945575932559499),(620,3547439),(628,846776797584769178),(635,98967590600794),(643,1558358729090105370),(645,1121515067424448672),(648,3547447),(649,80273610948709),(650,1035908187906162790),(655,3547457),(657,886401642377635721902182293551),(658,1080944184179867760),(660,1116972981198831736),(667,3514703),(670,74961665921321318558793817),(674,3514711),(676,1117025214175764678),(680,37783101309053562094321711),(681,3514715),(687,3514721),(689,37783396492986990186659865),(700,3416427),(702,3481963),(703,1540294300586926150),(708,9150666047630171045977),(709,131954281717937),(711,8486497688185728516296),(714,3449203),(720,864774697379110967),(722,1013423729370775712),(741,684627416971264024),(764,58639838992777838612004998),(777,9150666030035837517881),(780,819739254083076150),(785,927821796849270862),(789,80273610948698),(790,1008886590141939808),(791,1121528811319795872),(801,136347763875895),(803,98967590600828),(857,9150598491436738052296),(858,120959232352404),(909,136904701386921),(937,13892935819),(946,487322567697236210098364656279447784841295),(951,75264635255000071962632344),(954,131956831207521),(955,3481959),(958,13892149319),(968,1080949679992873053),(970,113808983547975),(971,13892698183),(973,6936795525814429106322),(975,113813212414091),(976,123709823656089),(982,963850593868234838),(983,105559626547264),(987,100615112966208),(989,3449143),(991,1035913683047817277),(997,80273610948732),(998,864771402066083904),(1002,657604169670803534),(1003,3481903),(1004,8264798949191549976654),(1009,117659959230603),(1012,3449175),(1014,819735405792378934),(1015,1117015865776586848),(1019,9150593984536427307062),(1022,9150593972441799458873),(1024,13892845707),(1030,864775250356781120),(1033,864771402401169472),(1034,136905372663977),(1035,10402971738),(1036,113262583488576),(1039,123708548317340),(1043,127008023109774),(1051,13893206214),(1060,85769021038653),(1063,1035951067315855456),(1065,8486466157489234174016),(1070,15503843463),(1072,106664910217354),(1073,869298094323687584),(1079,109412398870107956041179215),(1099,927827290380312637),(1102,13208332681418425950255),(1106,16107962574),(1118,132505044328590),(1119,1121528813870399654),(1123,105563519238208),(1124,14020088508102268911676),(1127,28724166703),(1129,136904768463029),(1132,3449191),(1141,136904298913952),(1142,12618090917005437362255),(1143,12618536822298425098304),(1149,66524816007215),(1155,131951798304880),(1159,8855446079355061403737),(1168,14564311239),(1170,13892673607),(1179,136349844815992),(1187,1085494518957400233),(1191,53330676473881),(1201,118761685926023),(1202,13893189767),(1205,132504104542368),(1206,1013416031648391321),(1210,118211593576519),(1212,62126769537071),(1216,1121523865128206516),(1219,1121523315976634537),(1228,15101264065),(1251,106114684551229),(1265,132504104575136),(1273,1121523315976560841),(1278,136905372664009),(1279,1121523865061171353),(1283,16443408573),(1287,134702389682322),(1295,136903627759817),(1305,10469777501),(1310,100067437764751),(1311,1540294300586934359),(1314,12765628834750780792858),(1323,131957033476281),(1325,131956429209654),(1340,15100780686),(1341,1008919576027676806),(1343,100065961099318),(1356,16711950489),(1368,9150666050929376960608),(1370,123155705282656),(1372,12282052632),(1374,1080944184179867727),(1379,15033311322),(1384,132504104665261),(1386,1441214007528063023),(1389,15034073212),(1396,1080969473484251200),(1397,9150548930945954291766),(1403,132503836164269),(1410,1117015867252736089),(1419,8597218683924583137414),(1427,113260167438364),(1430,103366039650347),(1437,114852565058373786857340957),(1450,12618581870389326774360),(1451,1540354232225103960),(1481,869292596027170963),(1482,12618117945200271351833),(1484,824258249020907659),(1492,136904768422068),(1497,98967590600810),(1499,927840490828922958),(1500,8486430115490425069607),(1505,1008919573410086987),(1508,8264843986837359870045),(1510,1035926881885814886),(1512,9150620988537844391975),(1516,123708011397262),(1521,8523413693231168536719),(1528,106114684625049),(1537,9150404801458388541468),(1544,7600761188636191891517),(1548,136905372475561),(1557,131955221332032),(1573,16174784685),(1576,810742502202245148),(1577,1080962878159519856),(1583,16107815036),(1596,9150666047626010173529),(1597,9150598488137263218840),(1615,9150598488137732980888),(1621,873798945037435014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c3437b88ed0da5 0x9c0c487e900da 0x1b6001813d0042 0x188a0d4c3ad1489) (w 0x29418988170722 0x4d2174c0b5016e 0x1bdc3728085160a 0x6e609e80030372)) (q (w 0x1b8c36781a90bf9 0xb3c2fd41a98dda 0x121c11942cf8da2 0x1ddc196820f07ee) (w 0x1c3c0f2800307c2 0x1b9438682bd0dee 0x6e4036420f8da6 0x6e61b9822680db))) (q (q (w 0x14c119c2c70a29 0xd74040834505ca 0x74c2a280210372 0xb1e0018027027a) (w 0xc172c1b906b9 0x74c16385450106 0xb1e09e8021004e 0xb3a177c08305c9)) (q (w 0xcb414a42cf8632 0x1c3436982bd0dee 0x8416380270006 0x234c5d442bd827a) (w 0xcf458b824d03f6 0x22c17c809d0066 0xaf4036805f0122 0x57c430409d827a)))) (q (q (q (w 0xb1e04582f682bf 0x89413b83570d19 0x93412782c70402 0x57c027813d1956) (w 0x9442981ba844b 0x66c1268115049e 0x4f402780530066 0x24411281bc85e3)) (q (w 0xaf404e815f05e2 0x244181406d80da 0x12405e409d827a 0x294027813d013a) (w 0x2dc1638201016e 0x25b2036c2bd00da 0x76434241bd84be 0x39633480e50be6))) (q (q (w 0x19fa0ecc3670cf9 0x1a0c33e86850326 0x7360e680e48327 0x5641c7815102d9) (w 0x896130879a82db 0xaf600b87650c45 0x841ef80df0395 0x4f401381d30a8a)) (q (w 0xbe61b5822685ef 0x84036802705ee 0x16404c42f7827a 0x1152181c13d01aa) (w 0x37c04080830652 0xbde17b80028633 0x5b418181410671 0x506070815117b2))))) (q (q (q (q (w 0x841ae80690399 0x5e428f81d30a8a 0xbdc0a0813d004e 0x5041a9806980da) (w 0x7942be806d0632 0x506001802705ee 0x8403482b10d2d 0x4f401381d30a8a)) (q (w 0x5ec0a18a990006 0x1a603682f70282 0x50644b818d0bad 0x314c5db81c90c8d) (w 0x50e27b8bcd1766 0x50c130819d051d 0x9c0f2857d0006 0x3841c7815102de))) (q (q (w 0x205a0a1c2f700da 0x20c1d281518382 0x10605283950082 0x7040f882e701a5) (w 0x17fc2d0822a81a7 0x504069816d8e0e 0x5e428f81d30aa6 0x9fc05e804101a7)) (q (w 0x2bc052806d0042 0x9c0e985530286 0x9e09e82f700d2 0x1a3c2fa83910d41) (w 0xa020c6990d16 0x93c0664027804e 0x1a6001804f049a 0x5060cb82670365)))) (q (q (q (w 0x9a094c12901ed 0x1a4013414382be 0x7f40cd40698286 0x50c0348cab00a6) (w 0xd12034c0270122 0x9c03480b50122 0x27605b809c82df 0x2dc49b82bd0f59)) (q (w 0x1640cd417b816a 0x7943bb809d02f6 0x5bc0018063027a 0x1a405b80b50252) (w 0x2cc0674059804e 0x13c126824f015a 0x50c03680310006 0xcbc6554031804e))) (q (q (w 0x9c0488031037e 0xe243d6403180b2 0x74c2a98091102e 0x29405b80b5013a) (w 0x4f401380030062 0xb542c581128063 0xb1a02cc05f066e 0xd4c13b82f10402)) (q (w 0x13c126824f00b2 0x7942be812102be 0x16601380310006 0x18e0188033004d) (w 0x17c1528b17067d 0x9dc0ee4069827a 0x4f402782c70402 0x164034824d049e)))))) (q (q (q (q (q (w 0x9c048815f00c6 0x18c02c806905e2 0x9c018809102be 0x24411984508063) (w 0x2f40f782c680b3 0xc405280b7013a 0x9e013804f027a 0xc612f82610341)) (q (w 0x18e13382650341 0x1a3a034c11715ed 0xa2a036c6a1006e 0xef40e3409d8452) (w 0xb400140ad804e 0x48601381590227 0xa3c094c0dd0471 0x6c0ce82610516))) (q (q (w 0x9c09081f70006 0x4340894143827a 0x50e013814302bf 0x13a20a0c14109d1) (w 0x13a20b7c05f05aa 0x4840a180cd049e 0x336013815f0006 0x9c0ac82ff0205)) (q (w 0x44c090c0b5016e 0xbf2066c027019a 0x4340ac812104c2 0x44e013813d0036) (w 0x1682065c38d0195 0x281c24c81f303aa 0x40c04082350196 0x93c16a835f00a6)))) (q (q (q (w 0x151406282d7022a 0x22940c487bb03a6 0x44c06682ff02de 0x43408381590242) (w 0x14e013813d0036 0xd1a065c1f50cd1 0x5b4103821100ee 0x212444b80e50092)) (q (w 0x55404080cb004a 0x14c126879b036a 0x15f43dd88a50282 0x62408a85170b0a) (w 0x31416b816703ca 0x41c066848507ea 0x564090816f05fe 0x4f400d8113021a))) (q (q (w 0x2b42029c003004e 0x2b4083804d0252 0x33a026c053021a 0x32e127826704ee) (w 0x7b42048aeb04d9 0x32c12681b50666 0x144420d80810906 0x4340b780c502f2)) (q (w 0x65408a828d0002 0x4f400d8159022e 0x2b40038103009a 0x434083815b0242) (w 0x14c09e80270036 0x3145f140018006 0x6c0ac830900be 0x9c000812b027a))))) (q (q (q (q (w 0x1140bf40018006 0x3142003c1e50fae 0x2ecc32384f71676 0x19a429186988037) (w 0x7b2013c6970d3e 0x272026c1b70406 0x932029c25f063e 0x186a02fc25f10c6)) (q (w 0xb8204ec0f101de 0x2a451f40ad840e 0x2e542f640a98e0e 0x60a065c7070e96) (w 0x4ec03b84110086 0x74c2af8ad512f2 0x59c2c281790a3e 0x94c0c140cd887a))) (q (q (w 0x1a0c01086750fee 0x3be14d82c4819f 0x1244bc858500ed 0x4ec38f407782ce) (w 0x2ea2078c3e707d2 0xb1418081330212 0x1c141d3874a820f 0x3a435041138e2a)) (q (w 0x11ac31240e98d3e 0x1c52079c0f301ea 0x7c03040f58056 0x9642a8411781aa) (w 0xb5c1a781308243 0x76c0a982b68253 0x4ae010855f0a8a 0xa8a099c2b50e1d)))) (q (q (q (w 0x2eca09dc82700aa 0x40408180ed019a 0x18b43e687cb020a 0x33600085130a4a) (w 0x29c14a832d158d 0x35c176851f0576 0x20043f180c502f2 0x409d8021019a)) (q (w 0x552066c8a507ea 0x1dc38740ed86de 0x27407681df0e2e 0x3340aa817909b2) (w 0x21741fa84850002 0x25d43d74077914a 0x19a408e81bb0072 0x171a066c6910d2e))) (q (q (w 0x81c2f685e708da 0x53c00340ed84a2 0x4ee0b285f8800f 0x9343cd8a0f0685) (w 0x1241278201000e 0x40668a1f004a 0x296a003c077114a 0x1f8c06b87bf04d6)) (q (w 0x94127813b1002 0xc140008007081a 0x61a003c077114a 0x5540bc84d901fe) (w 0xc8400380770002 0x253c13a4007914a 0x9740e081570656 0x231c2898bc904e6))))))) (q (q (q (q (q (q (w 0x29455a8a7f102e 0x1de05a80af016e 0x1a44347809b0381 0x1c1c12c85fe8137) (w 0x7fc04d81c112f2 0x22941688021083e 0x1c03b80af014a 0x9c2003c001090a)) (q (w 0xb1408a81fd165a 0x25e4024824f0402 0x1de0bc84d90002 0x1c041d38085121d) (w 0x103403b87110e8a 0x1c04a81d30abe 0x3fe0e087ac80ef 0x2d440b8bc9012a))) (q (q (w 0x1dc05280b7015e 0x122003c0070122 0x9a03bc03b062e 0x122013c0c505e6) (w 0x1c08ac0870906 0x9bc13c4141881a 0x296c60187fd11f6 0x20043f180d70092)) (q (w 0x50e0e9855f0042 0x4ec02481df0ff9 0x5040f3824f0286 0xc140038001081a) (w 0x5064528321114a 0x1c043c88019012d 0xec07887110a4a 0x59c2c280b900ee)))) (q (q (q (w 0x660bc84d9013a 0x24dc53f88fb118d 0x26c16880208077 0x25e154804880ef) (w 0x1dc04b86130091 0x2bc05a80190076 0x40a080a5016e 0x162451f4019800e)) (q (w 0x74c2a280950dde 0x2c1411f403b8e02 0x74c2a28095010a 0x1c01d8019000e) (w 0x102412340078032 0x1a5c0d8807b023a 0x144414940198cd2 0x1f3428a8179023a))) (q (q (w 0x201dc0fd078e 0x6940094077866a 0x22742e881f50582 0x236434b81b1023a) (w 0x1a3c0bc81890a22 0x1a4c34886690d16 0x253c2f140138c36 0x2ee406085d6812f)) (q (w 0x81c1d485e4813b 0x25c08e81f30b42 0x5e428881d9013a 0x93204bc1390af2) (w 0x5243b78235039e 0xdac25c88150096 0x2c9a025c2b302ae 0x2b6c06182010456))))) (q (q (q (q (w 0xb6401a81490696 0xdac06a858f0972 0xacc0d381570096 0xbc0098097029e) (w 0x302025c1790a3e 0x12c33a85dd05be 0x21c00981790a22 0xec01780c500ee)) (q (w 0x2eca009c0070002 0x188c3f68515056a 0x3f408281010206 0x30440a6402f8002) (w 0x35c24c841f08e2 0xee0b385af013e 0x1e6a025c205164d 0xd402580790166))) (q (q (w 0x2b6c01d80d5007e 0x84113836b03ba 0x6e414180c5003a 0xee062801d0042) (w 0x1bdc427819f0e1d 0x7456d803b0da6 0x4c010802f018a 0x15141724013800e)) (q (w 0x4cc386402f83a6 0xbc01dc6d30cea 0x23401080c500ee 0x1c00080130102) (w 0x4c04383788027 0xb5a04bc0130fde 0xad439b409d826e 0x5a417382f50432)))) (q (q (q (w 0x157c01e8291065a 0xf60c4859503a6 0x27401e810b0d21 0x31404b802107ca) (w 0x114c00081890b2a 0x49a009c013000e 0x45a01ec021160a 0x84002803d008e)) (q (w 0x74c2a282ee808f 0x84062800700ee 0x11a04bc0130126 0x404980970346) (w 0x20c01e40478026 0x8415a870d0162 0x19d4062870f0126 0x400980470da6))) (q (q (w 0x11e04a8013800e 0x3c0ae8c4b0499 0x1514045803300b2 0x41c10d822303a6) (w 0x4c06280010162 0xb5a019c047000e 0x83c07a40598536 0x31402c402b8056)) (q (w 0xcc015817909b2 0x2440098001008e 0x283c0f540138026 0x94100824f0932) (w 0xaec02880a105c2 0x23400080c505e6 0x1f6411b81e08057 0xdac188879f0faa)))))) (q (q (q (q (q (w 0x3340158369025e 0x406282f3060a 0xce0098039011a 0xcc24182e10199) (w 0x406282f3010e 0x3ac30c40338026 0x11e04c817500aa 0xcec0d581730499)) (q (w 0xcfc17d842508be 0x14605f883705b6 0x144156819113f9 0x1dc023800d00d6) (w 0x1c01980c50002 0x24941b0400d8026 0xfe4127832d0276 0x33c1a68075064a))) (q (q (w 0x157c18284530002 0x59c2cf81790a3e 0x340548189000e 0x8400981d30a8a) (w 0xfd402340518066 0x1c019800100a2 0x8b408940478026 0x11c0408b050906)) (q (w 0x157c2a2800d0152 0x36019802103a6 0xce09d80b30f99 0x3600983210019) (w 0x18b4315837302e1 0x11e04584511572 0x10640fd80c71751 0x1bd2028c8bf13e6)))) (q (q (q (w 0x84c1ad80250086 0x44c124815701e6 0x167c2ca88ef16aa 0x6242a2855f0a3e) (w 0x2c140e9817902ce 0x10c02882408087 0x254042804700aa 0x3400980c5000e)) (q (w 0x17fa003c00d0122 0x107c0e08707040a 0x1a3c1b28698801b 0x9a2009c6910d16) (w 0x4c20f85070096 0x29405781d30aa6 0xb3c0d44013800e 0x10e0e9855304d2))) (q (q (w 0x41408182a300ad 0x2dc0008a7f0202 0xb440098007016a 0x26a009c0950026) (w 0x2bc0528021001a 0x3fa006c013000e 0x3404888171792 0x2dc05780b50026)) (q (w 0x3a003c007014a 0x361c782fd04c2 0x4e027810d0449 0xb0c3698bc3060d) (w 0xaec0e985370abe 0x13c45282ed00ee 0x21c1648001018a 0x52c4c04047800e))))) (q (q (q (q (w 0x34122850b045e 0x12e06a838f007e 0xdac0648255035d 0x93456d84b9036a) (w 0x3c114825f0292 0x36420f81470026 0xacc60c8a7b0096 0x1c023804f114a)) (q (w 0xcc410b40518002 0xea408c80290582 0x1c5438b821f009a 0x1bdc16f870d109e) (w 0xb0c38486d30cea 0x144446c857900a2 0x5e40c481390abe 0x4027804703a6))) (q (q (w 0x23400380870592 0x13c04e80008053 0x1452023c007018a 0x13631187ed0512) (w 0x354317803f0019 0xa0c06e80e3050a 0x11c026803b0372 0x840b38559114a)) (q (w 0xb24000804f0052 0x4a401d400d800e 0x20401e8021018a 0xee0008007009e) (w 0xec0958077005d 0x74c0068081007a 0x406280290042 0x24c006c007009e)))) (q (q (q (w 0x107c11e86f68053 0x36416482210da6 0xa4010811701ba 0x13c000800d000a) (w 0xba4038400d800e 0x40408281030c8e 0x2d405b8007156a 0x10a014c093001a)) (q (w 0x2940578029083e 0x1743ba400d801a 0x74c2af807306d6 0x62446c81790a22) (w 0x14c127879a8053 0xa5c38888c9029e 0x59c2d780290e2e 0xb2452d8045083e))) (q (q (w 0x31e40394029809e 0xbc55880ba805f 0x74c2af80450052 0x98c09d4029809e) (w 0xa2017c3050222 0x13c00080c505e6 0x34049802f010e 0xbac0c04029800e)) (q (w 0xee02a800f061e 0x144428a811d00b9 0xbcc0c488d902f2 0xea01ec093018a) (w 0x1fb201dc7530026 0x55c1b5803b007a 0x306402780930002 0xb7c12b870c8077)))))))) (q (q (q (q (q (q (q (w 0x2364182803b0fb2 0xbcc017841f0312 0x24c0278001018a 0xee0038029001a) (w 0x90c15d80550141 0x23640ab820b0a92 0xf606282f30312 0xb7c38a82cb0bb9)) (q (w 0xa401d803d0cea 0x5e4288802f083e 0x406282f30592 0x340438093009e) (w 0xe82014c08d000e 0x205c5e480a10efa 0x2d405780b7014a 0x31401181d30aa6))) (q (q (w 0x13c000802905a2 0x1f8a014c00d000e 0xee027880101ba 0xc2c45f816b13fd) (w 0x14f429285cb031e 0xc8c1b9818306d6 0x18b43e5862b02ae 0x40c080810501ee)) (q (w 0x314017841f07ca 0x6242ca81670ab2 0xa401d804f0042 0x173a017c007001a) (w 0x55c1b9806f04d6 0x78a01ec04f0042 0x2c142ed8987062a 0x840ab837306d6)))) (q (q (q (w 0x1162bf86f68087 0xe9451980670d69 0xaec0228043008f 0x74c2a280c505da) (w 0x13c01480210002 0x10e003802f0102 0xcb41b582471609 0x2ec37b8b570812)) (q (w 0x151433a82df109e 0xf2022c02103a6 0x2040218045008e 0xa4000804f005e) (w 0x360068321000e 0x29402781510041 0xa400680af083e 0xdcc1a4402f800e))) (q (q (w 0x1bdc38385ff0bb6 0x20c0b381c10ab2 0x294057841f005e 0x13c0148021001a) (w 0x28f45f84007800e 0x7c02782310062 0x6645c9400d81aa 0x1a7a014c2630156)) (q (w 0x1744350868f0ac6 0x3b440c402f8906 0x5e40e6851f014e 0xf61d981208063) (w 0x10e00380310001 0x10c09b88bf0111 0x40628007070e 0x1161288c2a8087))))) (q (q (q (q (w 0x11e35083c50d3d 0x102414384030d2d 0x1a6434780470766 0x1a4c34585f50d42) (w 0x11409b82e10c36 0x5e40b3851f0b3e 0x406280430906 0x10c06d818a8087)) (q (w 0x3b40724043800e 0x3941358350808f 0x5e428f81dd05c2 0x10e0218098809b) (w 0x27409484830089 0x2340bc851f009a 0x406280070086 0x43c150824c8087))) (q (q (w 0x32ac07c80f70f9a 0xc342ec40458086 0x80407740518de6 0x14e0bc804909b2) (w 0xb840ee40579856 0x15c05881070402 0x2e6202bc001018a 0x61406d807d029e)) (q (w 0x317c12782050386 0x5e426c8c2b004a 0x102405181dc80b3 0x1a3434f837501d2) (w 0x59c2cf80c50ba2 0x167c10282d280bb 0xfc126406782ce 0x32c0338a7900c6)))) (q (q (q (w 0xb5c0e9854503fa 0x822031c051128e 0x18c0e5406780ce 0x151402c805d00a2) (w 0x314022805703a6 0x40038043012a 0x6ea021c0430116 0x11c0728697023a)) (q (w 0x1ea022c1790a3e 0xc3c015833f0812 0xe1c1b482bb008a 0x8c0c488d9000e) (w 0x10c01c8001018a 0x454013817c8057 0x36c01584830502 0xcc46c880100aa))) (q (q (w 0x31400080230312 0x2640038043060a 0xbb400c4023811a 0xcb40ea82950576) (w 0x151406280010d1e 0x840c488d903a6 0x9ac3df4019800e 0x11c19a80e5004a)) (q (w 0x31400081610032 0x8c0bc851f000e 0x120c170802e8033 0x8c01080010032) (w 0xa543ca839c8033 0x74c19683b30aa6 0x1a34574868f0bea 0x12f2011c0530d42)))))) (q (q (q (q (q (w 0x204c45e811b0832 0x41a012c3050f6e 0x8c0128177038a 0x584000808b018a) (w 0x1443464023800e 0x1543cb82cc804b 0x74c2a283050066 0x6404a8023004a)) (q (w 0x6404580010086 0x132011c0930033 0x45c06d8031003a 0x140008321018a) (w 0x1601180070032 0x142418049005d 0x6404880230042 0x1454c8006800b))) (q (q (w 0x2ba404e81dc8033 0x48c18d8612803b 0xb8444b82d7025a 0x1e409883df0356) (w 0x93c3cd8109021a 0x5e428f801d064a 0x21c030803f006a 0x3540408083018a)) (q (w 0x4003808501be 0xca00cc019000a 0x20c00c83051002 0x1c002808101be) (w 0x176c0b18704800b 0x8745e840198ce6 0x760bc851103e6 0x1c141b1886f0e85)))) (q (q (q (w 0x83415c82150e96 0xdac49082ed003a 0x15e406281931332 0x93c4b5804f0272) (w 0x4c02f8299001e 0x384030804b007e 0x2f6404681f9003e 0x23ac11c8354803b)) (q (w 0x200409f8101020a 0x13c000808d003a 0x1c5ec801f01c2 0xb740e88354803b) (w 0x75a011c04f0e36 0x401180bf0b4a 0x8e00380e1103e 0x8c013c0d100c9))) (q (q (w 0x327c062800701c2 0x26418e806b0052 0x3840278001003a 0x760038bd9003e) (w 0x4c1b5807f001d 0x1845f1803f044e 0x13c01080c5037a 0xe94127824a801f)) (q (w 0x1e8409d87cb0a52 0x2a6400783050076 0x740408087001a 0x40708bd9003e) (w 0x17d2002c005000e 0xe1c4b1400d80da 0x1f3412d8327017a 0x4940478020801f))))) (q (q (q (q (w 0x3c02381cd01a6 0x233c0bc85530a3e 0x2d405b80a5000e 0x3e00280af0002) (w 0x4e07b810f05c1 0x7605a80b70745 0x3e0078091000a 0x4e46380fb0025)) (q (w 0x7e24182e10081 0xb8404a80670049 0x294057801f0082 0x3e0028001001e) (w 0x1a3200fc0071532 0x190c0e6400d801a 0xc941708c0304b2 0x29402081790a3e))) (q (q (w 0x3c00f8085015e 0x3e00280070002 0xe6c4cc82f90041 0x278c004401f809e) (w 0x295c0a240098c5e 0x266400f871b06aa 0x1c070804f0002 0xe3c00e8009001e)) (q (w 0x14007800701c2 0x7e01b80ca8013 0xe9408f836b0269 0x13c01080190382) (w 0x3c0048007014a 0x1400e8093000a 0x24041801c8013 0x2b43f64009800a)))) (q (q (q (w 0x2d405b88c70b96 0x11c168800c801f 0x233c0bc85530a3e 0x3605780a5001e) (w 0x5c3e5803d120d 0x24440b8313118e 0x2d405b8001001a 0x3600280070012)) (q (w 0x1ec0e681f102d9 0x10242a9851f11b2 0x8446781790312 0x2594168811b05c6) (w 0x4007807700b6 0x3400280af014a 0x3e0628009000e 0x400780910025))) (q (q (w 0x3e00280b5016e 0x241c00d81ad138d 0x2bc05b81030202 0x16bc00380e1016a) (w 0x4e002800102ce 0x3841c780090642 0x3c0708027000e 0xa02007c009000e)) (q (w 0x92a00bc05b10ba 0x8ec49b401b84b2 0x205c18988c70f96 0x2d405b800d002e) (w 0x360078009000a 0x3c004813f18f5 0x1c00680e1103e 0x62004c005015e))))))) (q (q (q (q (w 0x154c0498021003e 0x97c00981d30a8a 0x38400481c3057e 0x4007800d009e) (w 0x1405780a5000e 0x1e0038a990003 0x1f2c1d9801b1019 0x205c18980b7016a)) (q (w 0x40418007126e 0x7040104007800a 0xecc003804f010e 0x20c40b83130f96) (w 0x29405b80b50002 0x2c000c003000a 0x1e1538000800b 0x2004c29d0001))) (q (q (w 0x44000400b8556 0x3e00a8000801b 0x39a008c29f0001 0x4e0068005001e) (w 0x140078abd0d49 0x200ac00d0002 0x14176401784fa 0x1ae200cc009018a)) (q (w 0xf1c04a801904d6 0x14007800d0002 0x7a41d286b2800b 0x1ae42078003065a) (w 0xb9c00286a904f6 0x5c35286bd0d5a 0x40058007002a 0x1a4052879a800b)))) (q (q (w 0xc01681f1021a 0x9ec35c840f055e 0x74c2a986ad05ce 0x1af4002813d0d52) (w 0x3c00980150d4a 0x600080c50012 0x4400080090615 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h55 h59 h75 h79 h93 h95 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1394,(R (R Z2641 u119 119) u123 123),Z3952⟩,⟨(R u79 (R u75 Z539 75) 79),(R (R Z1632 u16 16) u24 24),(R (R Z3012 u121 121) u126 126),(R Z4047 u121 121)⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),Z3543,(R Z4129 u109 109)⟩,⟨(R (R Z1151 u24 24) u55 55),Z2250,Z3816,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z126 65),Z1427,Z2682,Z3992⟩,⟨(R u75 Z598 75),(R u98 (R u65 Z1694 65) 98),Z3197,(R Z4078 u126 126)⟩,⟨Z948,(R u40 (R u8 Z2027 8) 40),Z3620,Z4146⟩,⟨Z1213,(R Z2300 u61 61),Z3859,Z1213⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1481 93),Z2761,(R Z4012 u121 121)⟩,⟨Z718,Z1765,(R u63 Z3272 63),Z4096⟩,⟨(R u18 (R u4 Z986 4) 18),(R u34 Z2134 34),Z3719,(R Z4162 u121 121)⟩,⟨(R u93 Z1267 93),Z2370,Z3884,(R u93 Z1267 93)⟩⟩,⟨⟨(R Z349 u72 72),(R u93 Z1528 93),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4030⟩,⟨(R u79 Z813 79),(R u98 Z1839 98),Z3437,(R Z4113 u126 126)⟩,⟨(R Z1072 u117 117),(R (R Z2196 u11 11) u59 59),Z3763,(R Z1072 u117 117)⟩,⟨Z1337,Z2499,Z3933,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1401,Z2647,(R Z3956 u117 117)⟩,⟨(R u75 Z548 75),Z1649,(R Z3092 u59 59),Z4066⟩,⟨(R u82 Z907 82),Z1997,Z3574,Z4133⟩,⟨(R (R Z1155 u7 7) u55 55),Z2256,Z3828,(R (R Z1155 u7 7) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1433,Z2697,(R Z3997 u109 109)⟩,⟨Z627,(R u98 Z1731 98),(R Z3201 u61 61),Z4082⟩,⟨Z960,Z2065,Z3639,Z4150⟩,⟨Z1226,Z2331,Z3864,Z1226⟩⟩,⟨⟨Z244,(R u125 (R u93 Z1492 93) 125),Z2776,Z4017⟩,⟨Z722,Z1777,Z3318,Z4100⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3726,(R (R Z4166 u121 121) u126 126)⟩,⟨(R u18 Z1297 18),(R u63 Z2390 63),Z3920,(R u18 Z1297 18)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1538,(R (R Z2933 u59 59) u61 61),Z4035⟩,⟨Z822,Z1867,Z3488,Z4117⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3787,(R u18 Z1094 18)⟩,⟨Z1346,(R u34 (R u18 Z2560 18) 34),(R Z3937 u121 121),Z1346⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1411,Z2665,(R Z3960 u126 126)⟩,⟨(R u79 (R u75 Z555 75) 79),(R (R Z1657 u95 95) u128 128),Z3111,Z4070⟩,⟨(R u82 Z914 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3579,Z4137⟩,⟨Z1167,Z2266,Z3833,Z1167⟩⟩,⟨⟨(R u1 Z211 1),Z1439,Z2719,Z4004⟩,⟨(R u93 Z650 93),(R u98 Z1737 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4086⟩,⟨Z964,Z2083,Z3682,Z4154⟩,⟨(R Z1233 u72 72),Z2337,Z3874,(R Z1233 u72 72)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1512,(R (R Z2804 u117 117) u126 126),Z4022⟩,⟨(R u79 (R u75 Z755 75) 79),Z1790,Z3328,(R Z4104 u109 109)⟩,⟨Z1026,(R u98 Z2158 98),Z3738,Z1026⟩,⟨(R u82 Z1319 82),Z2435,Z3925,(R u82 Z1319 82)⟩⟩,⟨⟨Z460,(R u63 Z1562 63),Z2965,Z4039⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z3517,(R Z4121 u121 121)⟩,⟨(R u82 Z1109 82),Z2229,Z3794,(R u82 Z1109 82)⟩,⟨(R (R Z1365 u11 11) u59 59),(R u98 (R u82 Z2586 82) 98),Z3943,(R (R Z1365 u11 11) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z1421,Z2678,Z3984⟩,⟨(R u75 Z562 75),(R u34 (R u1 Z1668 1) 34),(R (R Z3120 u123 123) u128 128),(R Z4074 u117 117)⟩,⟨Z926,(R u40 (R u8 Z2020 8) 40),Z3615,Z4141⟩,⟨(R (R Z1180 u95 95) u119 119),Z2273,Z3847,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1444,(R (R Z2726 u55 55) u61 61),(R Z4008 u117 117)⟩,⟨(R Z694 u16 16),(R u98 (R Z1745 u66 66) 98),(R u63 Z3268 63),Z4092⟩,⟨Z970,(R (R Z2116 u109 109) u121 121),Z3688,(R Z4158 u117 117)⟩,⟨Z1251,Z2345,Z3880,Z1251⟩⟩,⟨⟨(R u79 Z343 79),Z1516,Z2898,Z4026⟩,⟨(R u79 Z806 79),Z1795,Z3339,(R Z4109 u117 117)⟩,⟨(R u93 Z1051 93),Z2170,Z3758,(R u93 Z1051 93)⟩,⟨(R u82 Z1328 82),(R (R Z2483 u104 104) u111 111),Z3929,(R u82 Z1328 82)⟩⟩,⟨⟨Z497,(R Z1628 u24 24),Z2971,Z4043⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),Z3538,(R Z4125 u109 109)⟩,⟨(R u82 Z1120 82),Z2236,Z3803,(R u82 Z1120 82)⟩,⟨(R u75 Z1370 75),(R (R Z2616 u55 55) u59 59),Z3948,(R u75 Z1370 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1398,(R (R Z2642 u119 119) u123 123),Z3953⟩,⟨(R u79 (R u75 Z543 75) 79),Z1643,(R (R Z3016 u121 121) u126 126),Z4048⟩,⟨(R u82 Z902 82),(R Z1955 u104 104),Z3559,(R (R Z4130 u109 109) u121 121)⟩,⟨(R (R (R Z1152 u7 7) u24 24) u55 55),Z2252,Z3823,(R (R (R Z1152 u7 7) u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z127 65),Z1429,Z2690,Z3994⟩,⟨(R Z617 u68 68),(R u98 (R u65 Z1695 65) 98),(R Z3198 u61 61),Z4079⟩,⟨Z950,(R u40 (R u8 Z2031 8) 40),Z3632,(R Z4147 u121 121)⟩,⟨Z1215,(R Z2302 u61 61),Z3860,Z1215⟩⟩,⟨⟨(R u65 Z237 65),(R u125 (R u93 Z1482 93) 125),Z2762,Z4014⟩,⟨Z719,Z1766,(R u63 Z3273 63),(R Z4097 u121 121)⟩,⟨(R u82 Z997 82),(R u34 Z2137 34),Z3721,Z4163⟩,⟨(R u93 Z1273 93),(R (R Z2380 u109 109) u126 126),Z3885,(R u93 Z1273 93)⟩⟩,⟨⟨Z406,(R u93 Z1529 93),(R (R Z2911 u104 104) u128 128),(R Z4031 u121 121)⟩,⟨Z815,Z1852,Z3439,(R Z4114 u109 109)⟩,⟨Z1076,(R u75 Z2200 75),Z3764,Z1076⟩,⟨Z1341,(R (R Z2539 u117 117) u121 121),Z3934,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1403,Z2652,Z3957⟩,⟨(R u79 (R u75 Z550 75) 79),(R (R Z1654 u95 95) u128 128),(R Z3093 u59 59),Z4067⟩,⟨(R u82 Z909 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3575,Z4134⟩,⟨Z1156,Z2257,Z3829,Z1156⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1436,Z2699,(R Z3998 u109 109)⟩,⟨(R u79 Z645 79),(R u98 Z1732 98),(R u63 Z3235 63),(R Z4083 u109 109)⟩,⟨Z961,Z2070,Z3641,(R Z4151 u126 126)⟩,⟨(R Z1229 u72 72),Z2332,Z3866,(R Z1229 u72 72)⟩⟩,⟨⟨Z281,(R u125 (R u93 Z1493 93) 125),Z2795,Z4019⟩,⟨Z723,Z1778,Z3323,(R Z4101 u126 126)⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3733,(R Z4167 u126 126)⟩,⟨(R u18 Z1299 18),(R u63 Z2394 63),Z3921,(R u18 Z1299 18)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1540,(R (R Z2934 u59 59) u61 61),Z4036⟩,⟨(R Z829 u72 72),Z1882,Z3493,Z4118⟩,⟨(R (R Z1100 u6 6) u24 24),Z2223,Z3789,(R (R Z1100 u6 6) u24 24)⟩,⟨Z1352,(R u34 (R u18 Z2561 18) 34),Z3938,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1412,(R Z2670 u36 36),Z3981⟩,⟨(R u79 (R u75 Z556 75) 79),(R Z1658 u128 128),Z3117,Z4071⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2010 u111 111) u119 119),Z3606,(R Z4138 u121 121)⟩,⟨(R Z1176 u95 95),Z2267,Z3835,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z213 1),Z1440,(R (R Z2721 u55 55) u61 61),Z4005⟩,⟨(R u93 Z652 93),(R u98 Z1739 98),(R u63 Z3265 63),Z4089⟩,⟨Z966,(R (R Z2111 u109 109) u121 121),Z3683,(R Z4155 u121 121)⟩,⟨(R Z1234 u72 72),Z2339,Z3875,(R Z1234 u72 72)⟩⟩,⟨⟨(R u79 Z340 79),Z1513,Z2859,Z4023⟩,⟨(R u79 (R u75 Z761 75) 79),Z1791,Z3333,Z4105⟩,⟨Z1027,(R u98 Z2160 98),Z3739,Z1027⟩,⟨(R u82 Z1322 82),(R Z2458 u16 16),Z3926,(R u82 Z1322 82)⟩⟩,⟨⟨Z471,(R u63 Z1571 63),Z2966,(R Z4040 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1906 34) 40),Z3521,Z4122⟩,⟨(R u82 Z1113 82),Z2230,Z3799,(R u82 Z1113 82)⟩,⟨(R (R Z1366 u11 11) u59 59),(R u98 (R u82 Z2587 82) 98),Z3944,(R (R Z1366 u11 11) u59 59)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1424,Z2679,Z3987⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R (R Z3122 u123 123) u128 128),Z4075⟩,⟨Z934,(R u40 (R u8 Z2021 8) 40),Z3616,Z4142⟩,⟨(R (R Z1181 u95 95) u119 119),Z2275,Z3848,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1445,Z2753,Z4009⟩,⟨(R (R Z697 u6 6) u16 16),Z1746,(R u63 Z3269 63),(R Z4093 u117 117)⟩,⟨(R u18 Z972 18),(R u34 Z2122 34),Z3690,(R (R Z4159 u117 117) u121 121)⟩,⟨(R Z1256 u29 29),Z2348,Z3881,(R Z1256 u29 29)⟩⟩,⟨⟨(R u79 Z344 79),Z1519,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4027⟩,⟨(R u79 Z807 79),Z1796,Z3341,Z4110⟩,⟨Z1052,(R Z2191 u59 59),Z3759,Z1052⟩,⟨(R u82 Z1329 82),(R (R Z2484 u111 111) u128 128),(R Z3930 u109 109),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z507 u66 66),(R Z1629 u16 16),Z2972,Z4044⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z3539,(R Z4126 u109 109)⟩,⟨Z1126,Z2239,Z3805,Z1126⟩,⟨(R u75 Z1375 75),(R (R Z2619 u55 55) u59 59),Z3949,(R u75 Z1375 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1399,(R (R Z2645 u119 119) u123 123),Z3954⟩,⟨(R u79 (R u75 Z544 75) 79),Z1644,Z3071,(R Z4049 u126 126)⟩,⟨(R u82 Z903 82),Z1958,Z3561,(R Z4131 u109 109)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),Z2254,Z3826,(R (R (R Z1153 u7 7) u24 24) u55 55)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1430,Z2691,Z3995⟩,⟨Z618,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z3199 u61 61),Z4080⟩,⟨Z951,(R u40 (R Z2032 u36 36) 40),Z3633,(R Z4148 u121 121)⟩,⟨Z1217,Z2329,Z3861,Z1217⟩⟩,⟨⟨(R u65 Z238 65),(R u125 (R u93 Z1483 93) 125),Z2767,(R Z4015 u126 126)⟩,⟨Z720,(R Z1768 u36 36),(R u63 Z3274 63),(R Z4098 u121 121)⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3722,(R Z4164 u126 126)⟩,⟨(R Z1285 u121 121),(R u63 Z2385 63),Z3886,(R Z1285 u121 121)⟩⟩,⟨⟨(R u1 Z414 1),(R u93 Z1532 93),Z2920,Z4032⟩,⟨Z816,Z1854,Z3452,Z4115⟩,⟨(R u18 Z1081 18),(R u75 Z2205 75),Z3784,(R u18 Z1081 18)⟩,⟨Z1342,(R u34 (R u18 Z2551 18) 34),(R Z3935 u117 117),Z1342⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1404,Z2654,(R Z3958 u121 121)⟩,⟨(R u79 (R u75 Z551 75) 79),(R (R Z1655 u95 95) u128 128),(R Z3094 u59 59),Z4068⟩,⟨(R u82 Z910 82),(R (R Z2006 u104 104) u111 111),Z3577,Z4135⟩,⟨Z1158,Z2261,Z3830,Z1158⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1437,Z2706,Z4000⟩,⟨(R u79 Z646 79),(R u98 Z1735 98),(R u63 Z3236 63),(R Z4084 u109 109)⟩,⟨Z962,Z2076,Z3644,(R Z4152 u126 126)⟩,⟨(R Z1231 u72 72),Z2333,Z3868,(R Z1231 u72 72)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R (R u93 Z1494 93) u95 95),(R (R Z2800 u117 117) u126 126),Z4020⟩,⟨(R u79 (R u75 Z751 75) 79),Z1780,Z3324,(R Z4102 u126 126)⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3735,(R u82 Z1011 82)⟩,⟨(R u18 Z1306 18),(R u63 Z2396 63),Z3922,(R u18 Z1306 18)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z1552 u126 126),(R (R Z2935 u59 59) u61 61),Z4037⟩,⟨Z830,(R (R Z1899 u109 109) u117 117),Z3495,(R Z4119 u117 117)⟩,⟨(R u82 Z1103 82),Z2226,Z3791,(R u82 Z1103 82)⟩,⟨(R Z1363 u59 59),(R u98 (R u82 Z2577 82) 98),(R Z3939 u126 126),(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1413,(R Z2671 u36 36),Z3982⟩,⟨(R u79 (R u75 Z557 75) 79),(R u34 (R u1 Z1663 1) 34),(R (R Z3118 u123 123) u128 128),Z4072⟩,⟨Z917,(R u40 Z2013 40),Z3613,Z4139⟩,⟨(R (R Z1177 u95 95) u119 119),Z2268,Z3837,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1441,(R (R Z2722 u55 55) u61 61),Z4006⟩,⟨(R u93 (R u79 Z656 79) 93),(R u98 Z1740 98),(R u63 Z3266 63),Z4090⟩,⟨Z967,(R Z2112 u109 109),Z3684,Z4156⟩,⟨Z1235,Z2341,Z3876,Z1235⟩⟩,⟨⟨(R u79 Z341 79),Z1514,(R u40 Z2871 40),(R Z4024 u109 109)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1792,Z3335,Z4107⟩,⟨Z1039,(R u98 Z2161 98),Z3741,Z1039⟩,⟨(R u82 Z1323 82),Z2474,Z3927,(R u82 Z1323 82)⟩⟩,⟨⟨Z472,(R (R Z1574 u15 15) u29 29),Z2968,Z4041⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1917 34) 40),Z3528,(R Z4123 u126 126)⟩,⟨(R u82 Z1114 82),Z2233,Z3800,(R u82 Z1114 82)⟩,⟨(R (R Z1367 u11 11) u59 59),Z2594,Z3946,(R (R Z1367 u11 11) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1425,Z2680,Z3988⟩,⟨(R (R Z588 u11 11) u16 16),(R u98 (R u65 Z1689 65) 98),Z3194,(R Z4076 u121 121)⟩,⟨Z935,(R u40 Z2025 40),Z3617,(R Z4144 u117 117)⟩,⟨Z1210,(R Z2297 u61 61),Z3854,Z1210⟩⟩,⟨⟨(R u65 Z231 65),Z1446,Z2755,Z4010⟩,⟨Z711,Z1763,(R u63 Z3270 63),(R Z4094 u117 117)⟩,⟨(R u18 Z974 18),(R u34 Z2126 34),Z3716,(R Z4160 u117 117)⟩,⟨(R Z1260 u29 29),Z2349,Z3882,(R Z1260 u29 29)⟩⟩,⟨⟨Z345,Z1520,(R (R Z2907 u119 119) u128 128),Z4028⟩,⟨(R u79 Z809 79),(R u98 Z1827 98),Z3432,(R Z4111 u121 121)⟩,⟨(R u93 Z1057 93),(R (R Z2193 u11 11) u59 59),Z3760,(R u93 Z1057 93)⟩,⟨(R u82 Z1331 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3931,(R u82 Z1331 82)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1630 u16 16) u24 24),Z2989,(R Z4045 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),Z3540,(R Z4127 u109 109)⟩,⟨Z1129,Z2242,Z3806,Z1129⟩,⟨(R u75 Z1381 75),(R (R Z2620 u55 55) u59 59),Z3950,(R u75 Z1381 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1400,(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨(R u79 (R u75 Z545 75) 79),Z1646,Z3085,Z4065⟩,⟨(R u82 Z906 82),(R (R Z1984 u7 7) u55 55),Z3572,(R (R Z4132 u109 109) u126 126)⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),Z2255,Z3827,(R (R (R Z1154 u7 7) u24 24) u55 55)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1432,Z2696,Z3996⟩,⟨Z625,(R u98 Z1730 98),(R Z3200 u61 61),Z4081⟩,⟨Z952,Z2064,Z3635,Z4149⟩,⟨Z1223,Z2330,Z3863,Z1223⟩⟩,⟨⟨(R u65 Z239 65),(R u125 (R u93 Z1491 93) 125),Z2768,(R Z4016 u126 126)⟩,⟨Z721,(R Z1770 u36 36),Z3317,Z4099⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3724,(R Z4165 u121 121)⟩,⟨Z1288,(R u63 Z2388 63),Z3918,Z1288⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u93 Z1534 93),Z2922,(R Z4033 u126 126)⟩,⟨Z819,Z1866,Z3458,Z4116⟩,⟨(R u18 Z1083 18),(R u75 Z2211 75),Z3786,(R u18 Z1083 18)⟩,⟨Z1343,(R u34 (R u18 Z2557 18) 34),Z3936,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1406,Z2656,Z3959⟩,⟨(R u75 Z554 75),(R (R Z1656 u95 95) u128 128),(R Z3096 u59 59),(R Z4069 u109 109)⟩,⟨(R u82 Z912 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3578,(R Z4136 u117 117)⟩,⟨Z1161,Z2262,Z3832,Z1161⟩⟩,⟨⟨Z194,Z1438,Z2707,Z4003⟩,⟨(R u93 (R u79 Z647 79) 93),(R u98 Z1736 98),(R u63 Z3246 63),Z4085⟩,⟨Z963,Z2077,Z3680,(R Z4153 u117 117)⟩,⟨(R Z1232 u72 72),Z2335,Z3873,(R Z1232 u72 72)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1500,(R (R Z2801 u117 117) u126 126),Z4021⟩,⟨(R u79 Z752 79),Z1789,Z3327,Z4103⟩,⟨Z1023,(R u98 Z2157 98),Z3737,Z1023⟩,⟨(R u82 Z1316 82),(R u63 Z2399 63),Z3923,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u63 Z1560 63),(R (R Z2938 u59 59) u61 61),Z4038⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1903 u109 109) u117 117),Z3496,Z4120⟩,⟨(R u82 Z1107 82),Z2227,Z3792,(R u82 Z1107 82)⟩,⟨(R (R Z1364 u11 11) u59 59),(R u98 (R u82 Z2583 82) 98),Z3942,(R (R Z1364 u11 11) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1414,(R Z2673 u36 36),Z3983⟩,⟨(R u75 Z558 75),(R u34 (R u1 Z1666 1) 34),(R (R Z3119 u123 123) u128 128),Z4073⟩,⟨Z922,(R u40 Z2019 40),Z3614,(R Z4140 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2271,Z3840,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1443,(R (R Z2724 u55 55) u61 61),(R Z4007 u117 117)⟩,⟨(R u93 (R u79 Z658 79) 93),(R u98 Z1742 98),(R u63 Z3267 63),Z4091⟩,⟨Z969,(R (R Z2115 u109 109) u121 121),Z3686,(R Z4157 u126 126)⟩,⟨Z1239,Z2343,Z3879,Z1239⟩⟩,⟨⟨Z342,Z1515,(R (R Z2881 u24 24) u55 55),Z4025⟩,⟨(R u79 Z804 79),Z1794,Z3337,Z4108⟩,⟨(R Z1044 u29 29),(R u98 Z2163 98),Z3756,(R Z1044 u29 29)⟩,⟨(R u82 Z1325 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3928,(R u82 Z1325 82)⟩⟩,⟨⟨Z491,Z1606,Z2969,Z4042⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),Z3536,(R Z4124 u109 109)⟩,⟨(R u82 Z1115 82),Z2235,Z3801,(R u82 Z1115 82)⟩,⟨Z1369,(R (R Z2615 u55 55) u59 59),Z3947,Z1369⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1426,Z2681,Z3990⟩,⟨(R u75 Z597 75),(R u98 (R u65 Z1692 65) 98),Z3195,Z4077⟩,⟨Z937,(R u40 (R u8 Z2026 8) 40),Z3619,Z4145⟩,⟨Z1212,(R Z2299 u61 61),Z3858,Z1212⟩⟩,⟨⟨(R u65 Z232 65),(R u125 (R u93 Z1480 93) 125),Z2757,(R Z4011 u121 121)⟩,⟨Z716,Z1764,(R u63 Z3271 63),Z4095⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),Z3718,(R (R Z4161 u117 117) u126 126)⟩,⟨(R u93 Z1262 93),Z2368,Z3883,(R u93 Z1262 93)⟩⟩,⟨⟨(R u79 Z346 79),(R u93 Z1527 93),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4029 u117 117)⟩,⟨(R u79 Z810 79),(R u98 Z1828 98),Z3434,Z4112⟩,⟨(R u93 Z1063 93),(R (R Z2195 u11 11) u59 59),Z3762,(R u93 Z1063 93)⟩,⟨(R u82 Z1332 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3932,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z1631 u16 16) u24 24),Z3007,Z4046⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),Z3542,(R (R Z4128 u109 109) u117 117)⟩,⟨(R (R Z1150 u7 7) u24 24),(R Z2247 u36 36),Z3808,(R (R Z1150 u7 7) u24 24)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2630,(R Z3951 u109 109),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
