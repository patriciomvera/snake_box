import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 68723839311901) (lf 66528306159669) (lf 13825065027)) (node (lf 32437673615371) (lf 113813078204559) (lf 3359035) (lf 32437673615371)) (node (lf 1384489) (lf 119311441666201) (lf 3449251) (lf 1384489)) (node (lf 7852171285) (lf 127558852821158) (lf 524323) (lf 7852171285))) (node (node (lf 1269909) (lf 811075) (lf 1711436585662906428) (lf 133054732320846)) (node (lf 10478164998020038606868) (lf 133605361361107) (lf 3293509) (lf 10478164998020038606868)) (node (lf 102266259734699) (lf 53332555817037) (lf 10201071640) (lf 102266259734699)) (node (lf 828762948696850582) (lf 7181459531) (lf 119858445107246) (lf 828762948696850582))) (node (node (lf 1237015) (lf 126457663258823) (lf 3424537) (lf 128657491050586)) (node (lf 87971601760398) (lf 14832804051) (lf 3244381) (lf 87971601760398)) (node (lf 166029410254886) (lf 6510321753) (lf 102265050841116) (lf 166029410254886)) (node (lf 66524816023593) (lf 13429720636300764741676) (lf 12214640694) (lf 66524816023593))) (node (node (lf 14429708439) (lf 128657491853515) (lf 3309863) (lf 16242221170)) (node (lf 1876141) (lf 118761685926086) (lf 3244397) (lf 1876141)) (node (lf 11289920815357093109794) (lf 1941733) (lf 102265185058846) (lf 11289920815357093109794)) (node (lf 103916399583387) (lf 15839592624) (lf 128655343566906) (lf 103916399583387)))) (node (node (node (lf 4765048839) (lf 103916399599773) (lf 112434676543674628493180980) (lf 15435874371)) (node (lf 10671595675) (lf 13893157006) (lf 3522875) (lf 10671595675)) (node (lf 15637749927) (lf 1558296054712647754) (lf 3219847) (lf 15637749927)) (node (lf 12685090997) (lf 1908841) (lf 786467) (lf 12685090997))) (node (node (lf 1466519) (lf 1876169) (lf 3260675) (lf 14362083414)) (node (lf 6936696433977169445004) (lf 14698602707) (lf 3162443) (lf 6936696433977169445004)) (node (lf 1417261) (lf 68725718605901) (lf 119856968712216) (lf 1417261)) (node (lf 101167352037526) (lf 130307900334251) (lf 126455514972206) (lf 101167352037526))) (node (node (lf 47832447000599) (lf 15638143177) (lf 3522845) (lf 827488)) (node (lf 10805805208) (lf 16443482325) (lf 3440993) (lf 10805805208)) (node (lf 96218744414351) (lf 106994141352965631956762658) (lf 117658213859356) (lf 96218744414351)) (node (lf 101717107875993) (lf 15906480301) (lf 133053121708086) (lf 101717107875993))) (node (node (lf 10330573028832560988180) (lf 7315497035) (lf 3359023) (lf 1876092)) (node (lf 30239724216359) (lf 118761685827734) (lf 3285391) (lf 30239724216359)) (node (lf 12550840499) (lf 57731273482279) (lf 117658348077086) (lf 12550840499)) (node (lf 103366643761306) (lf 1666395641519816754) (lf 548928) (lf 103366643761306)))) (node (node (node (lf 5033517067) (lf 175926223011896) (lf 1693419988130267224) (lf 1015875)) (node (lf 14698127515) (lf 1728595) (lf 3440961) (lf 14698127515)) (node (lf 32438747504683) (lf 121510733439179) (lf 3506557) (lf 32438747504683)) (node (lf 16443220149) (lf 15638257833) (lf 983075) (lf 16443220149))) (node (node (lf 1728691) (lf 1630279) (lf 3350935) (lf 128657222615126)) (node (lf 157232243359766) (lf 1744981) (lf 3424599) (lf 157232243359766)) (node (lf 12684992683) (lf 68725987057693) (lf 128653061865496) (lf 12684992683)) (node (lf 66524279136309) (lf 129758144512170) (lf 11677958190) (lf 66524279136309))) (node (node (lf 47832446984199) (lf 58829979607051) (lf 3490079) (lf 16241279072)) (node (lf 811043) (lf 48934106587159) (lf 3162467) (lf 811043)) (node (lf 96218677297294) (lf 133056343867619) (lf 126454307012636) (lf 96218677297294)) (node (lf 33539064487963) (lf 876591) (lf 12482797626) (lf 33539064487963))) (node (node (lf 119309428072601) (lf 14832738507) (lf 3309875) (lf 15436054630)) (node (lf 100617059377319) (lf 66526426882133) (lf 3424627) (lf 100617059377319)) (node (lf 133603213631667) (lf 6913024039) (lf 15369224222) (lf 133603213631667)) (node (lf 35738222026797) (lf 133605898215603) (lf 786496) (lf 35738222026797)))) (node (node (node (lf 11678236815) (lf 175926223011896) (lf 68727329366109) (lf 13825253454)) (node (lf 120409073901723) (lf 12470512453668838203458) (lf 3178821) (lf 120409073901723)) (node (lf 102816082665643) (lf 120960977551514) (lf 86871619387416) (lf 102816082665643)) (node (lf 1396146674501828646) (lf 7315742795) (lf 11677466670) (lf 1396146674501828646))) (node (node (lf 10537345173) (lf 127007486189767) (lf 3383707) (lf 14630518874)) (node (lf 88521357615255) (lf 7852466261) (lf 3391835) (lf 88521357615255)) (node (lf 15906250925) (lf 121510666338508) (lf 86871887822876) (lf 15906250925)) (node (lf 66524279136297) (lf 1941613) (lf 113261912113206) (lf 66524279136297))) (node (node (lf 100615985504407) (lf 129207314784459) (lf 3227941) (lf 15436914790)) (node (lf 1417385) (lf 1540279456911376406) (lf 3211625) (lf 1417385)) (node (lf 32439284441139) (lf 893029) (lf 10469998620) (lf 32439284441139)) (node (lf 1414163272303001626) (lf 1648375744579616814) (lf 12483035194) (lf 1414163272303001626))) (node (node (lf 1269787) (lf 1062970472097464460) (lf 3424567) (lf 16241328242)) (node (lf 100067236446375) (lf 66526963769429) (lf 3252619) (lf 100067236446375)) (node (lf 4094074931) (lf 128108608643239) (lf 10604183582) (lf 4094074931)) (node (lf 68723570860077) (lf 133605831098546) (lf 15704342592) (lf 68723570860077))))) (node (node (node (node (lf 319495) (lf 68723570810909) (lf 68727597867093) (lf 14362001475)) (node (lf 50029859659787) (lf 13893189830) (lf 3391803) (lf 50029859659787)) (node (lf 7046897705) (lf 119311374647496) (lf 3506553) (lf 7046897705)) (node (lf 12416622771) (lf 1044962122311188646) (lf 13825064995) (lf 12416622771))) (node (node (lf 1466517) (lf 1459221260487196738) (lf 1711436585126035516) (lf 13825409102)) (node (lf 1279072875734867994) (lf 14698586323) (lf 3342661) (lf 1279072875734867994)) (node (lf 1053944579064430763) (lf 68725987057755) (lf 10201096216) (lf 1053944579064430763)) (node (lf 101167352135846) (lf 7181459499) (lf 11677728814) (lf 101167352135846))) (node (node (lf 30238650343447) (lf 126458200129735) (lf 3522841) (lf 133055537627226)) (node (lf 87421510402190) (lf 16443416787) (lf 3318163) (lf 87421510402190)) (node (lf 97318524510375) (lf 193520556802136) (lf 10469507100) (lf 97318524510375)) (node (lf 66524816023577) (lf 15906726093) (lf 15369420854) (lf 66524816023577))) (node (node (lf 14429905047) (lf 128657491869899) (lf 3244331) (lf 983141)) (node (lf 1876149) (lf 972895731106496662) (lf 3309933) (lf 1876149)) (node (lf 102816619602099) (lf 2007269) (lf 10603724830) (lf 102816619602099)) (node (lf 102816351084699) (lf 1990771) (lf 133053390143546) (lf 102816351084699)))) (node (node (node (lf 335897) (lf 103916332548268) (lf 134706483601589) (lf 15704342595)) (node (lf 102815008792731) (lf 6510207053) (lf 3350935) (lf 102815008792731)) (node (lf 12416589993) (lf 1558296054712647706) (lf 3375485) (lf 12416589993)) (node (lf 12416622741) (lf 66527500754985) (lf 15435874339) (lf 12416622741))) (node (node (lf 1728663) (lf 1745101) (lf 3285391) (lf 14362124374)) (node (lf 8117414155484147122316) (lf 16309215443) (lf 3162451) (lf 8117414155484147122316)) (node (lf 7315234859) (lf 68725718605853) (lf 10201333784) (lf 7315234859)) (node (lf 100617260679318) (lf 130307900137643) (lf 128654538260526) (lf 100617260679318))) (node (node (lf 30238650327047) (lf 127557845983430) (lf 3359007) (lf 1876064)) (node (lf 319523) (lf 16443416725) (lf 3490145) (lf 319523)) (node (lf 96768768688294) (lf 106994141370980030466244642) (lf 119857237147676) (lf 96768768688294)) (node (lf 101717040857256) (lf 1067481769849749676) (lf 12214796342) (lf 101717040857256))) (node (node (lf 119307817394327) (lf 761933) (lf 3522863) (lf 128658296356966)) (node (lf 56628540153895) (lf 118211594469526) (lf 3309935) (lf 56628540153895)) (node (lf 133603213615283) (lf 7047274567) (lf 119857371365406) (lf 133603213615283)) (node (lf 102816283967642) (lf 1666395641519685682) (lf 13825065024) (lf 102816283967642)))) (node (node (node (lf 11544002701) (lf 175926223011896) (lf 1693419988130267192) (lf 117661569302606)) (node (lf 120409073885339) (lf 63228026216531) (lf 3506497) (lf 120409073885339)) (node (lf 58827831894059) (lf 121510733373595) (lf 3539325) (lf 58827831894059)) (node (lf 1499191) (lf 1049465172316979368) (lf 1015843) (lf 1499191))) (node (node (lf 945853788618670228) (lf 56630687948871) (lf 3449251) (lf 133055269191766)) (node (lf 157232243359766) (lf 6241820755) (lf 3490135) (lf 157232243359766)) (node (lf 11611234445) (lf 105180088500219139439820828) (lf 133051108442136) (lf 11611234445)) (node (lf 35737953558569) (lf 1062978719843958954) (lf 102266795671606) (lf 35737953558569))) (node (node (lf 10671562903) (lf 99740291179273090748661770) (lf 3522847) (lf 983136)) (node (lf 368681) (lf 48934106488855) (lf 3309923) (lf 368681)) (node (lf 11879702701) (lf 133056612303075) (lf 128653330300956) (lf 11879702701)) (node (lf 33539064422427) (lf 843855) (lf 113262180548666) (lf 33539064422427))) (node (node (lf 828750302635278484) (lf 15906480331) (lf 3326259) (lf 133056611369066)) (node (lf 127005338443943) (lf 66526963769431) (lf 3506547) (lf 127005338443943)) (node (lf 16308953267) (lf 6912794663) (lf 126454441230366) (lf 16308953267)) (node (lf 35738222026781) (lf 134156727894226) (lf 827456) (lf 35738222026781)))) (node (node (node (lf 13825720463) (lf 581699) (lf 68727329235005) (lf 15369617486)) (node (lf 14698373275) (lf 120410953392339) (lf 3195205) (lf 14698373275)) (node (lf 129204361732267) (lf 120410617757850) (lf 95667712540696) (lf 129204361732267)) (node (lf 1396146674501828630) (lf 7315742763) (lf 11677491246) (lf 1396146674501828630))) (node (node (lf 12147957909) (lf 127008023060679) (lf 3178773) (lf 14630559834)) (node (lf 88521357615247) (lf 7852499029) (lf 3440987) (lf 88521357615247)) (node (lf 15906349229) (lf 121510666338460) (lf 10469269532) (lf 15906349229)) (node (lf 66524279136281) (lf 68726792478797) (lf 117659958689846) (lf 66524279136281))) (node (node (lf 118208171548823) (lf 129207314800843) (lf 3260709) (lf 15704342629)) (node (lf 1482921) (lf 1540278906820018198) (lf 3309929) (lf 1482921)) (node (lf 63225610018867) (lf 958565) (lf 10603487262) (lf 63225610018867)) (node (lf 1414163272302936090) (lf 1941737) (lf 12483076154) (lf 1414163272302936090))) (node (node (lf 32437673631771) (lf 1695823) (lf 3506487) (lf 16241361010)) (node (lf 126455515512999) (lf 66526426865689) (lf 3375481) (lf 126455515512999)) (node (lf 7852171315) (lf 128108608413863) (lf 10604216350) (lf 7852171315)) (node (lf 68723570860061) (lf 2007157) (lf 16241279040) (lf 68723570860061))))) (node (node (node (node (lf 2617434119) (lf 68723570745373) (lf 68727597867061) (lf 14630469699)) (node (lf 50031738740763) (lf 113813011087502) (lf 3440955) (lf 50031738740763)) (node (lf 11879653543) (lf 119311240331416) (lf 3539321) (lf 11879653543)) (node (lf 12685058227) (lf 127558852591782) (lf 14362001443) (lf 12685058227))) (node (node (lf 1728661) (lf 1679561) (lf 3162371) (lf 13825441870)) (node (lf 103914654638229) (lf 16309199059) (lf 3162439) (lf 103914654638229)) (node (lf 128654538801323) (lf 53332555816989) (lf 113259898847256) (lf 128654538801323)) (node (lf 101167352135830) (lf 13355929156955920744490) (lf 11677769774) (lf 101167352135830))) (node (node (lf 47830836387863) (lf 14564270279) (lf 3391773) (lf 14630715482)) (node (lf 88521357631641) (lf 14832836821) (lf 3375457) (lf 88521357631641)) (node (lf 97318524510351) (lf 1859683) (lf 10469531676) (lf 97318524510351)) (node (lf 94298575369917379513745432) (lf 15906726061) (lf 126456051843126) (lf 94298575369917379513745432))) (node (node (lf 118209782210711) (lf 1679437) (lf 3309867) (lf 1876088)) (node (lf 125356406571176) (lf 118761685926038) (lf 3342701) (lf 125356406571176)) (node (lf 12282405043) (lf 1892455) (lf 10603749406) (lf 12282405043)) (node (lf 103366643826858) (lf 64329148424243) (lf 12483231802) (lf 103366643826858)))) (node (node (node (lf 2885902347) (lf 103915929829532) (lf 134705476960436) (lf 16241279043)) (node (lf 120407194837147) (lf 794703) (lf 3375425) (lf 120407194837147)) (node (lf 15637881001) (lf 1558296054712582170) (lf 3391869) (lf 15637881001)) (node (lf 16443187381) (lf 1621353597059760168) (lf 15704342563) (lf 16443187381))) (node (node (lf 1466523) (lf 1876173) (lf 3293443) (lf 15369683030)) (node (lf 1302559) (lf 16309248211) (lf 3359063) (lf 1302559)) (node (lf 7315365933) (lf 68725987057749) (lf 15369175064) (lf 7315365933)) (node (lf 1515577) (lf 129207851638955) (lf 133052584837166) (lf 1515577))) (node (node (lf 47830836371463) (lf 1663051) (lf 3408159) (lf 15435874400)) (node (lf 352291) (lf 9003002018649834406036) (lf 3514795) (lf 352291)) (node (lf 96768768688270) (lf 133606435250403) (lf 10469769244) (lf 96768768688270)) (node (lf 101716906541208) (lf 876647) (lf 12214829110) (lf 101716906541208))) (node (node (lf 119307817394325) (lf 893005) (lf 3162419) (lf 133056342933606)) (node (lf 30239724199943) (lf 1777753) (lf 3359091) (lf 30239724199943)) (node (lf 16308936883) (lf 7047274535) (lf 10603986974) (lf 16308936883)) (node (lf 1548349) (lf 1666395090623021106) (lf 14362001472) (lf 1548349)))) (node (node (node (lf 13691617421) (lf 21475369020) (lf 1693419988130136120) (lf 119860592590926)) (node (lf 12550660251) (lf 12470404365078758056002) (lf 3522881) (lf 12550660251)) (node (lf 90068884478223274941366282) (lf 120960977617098) (lf 3383707) (lf 90068884478223274941366282)) (node (lf 31339772698647) (lf 1925227) (lf 100067235512366) (lf 31339772698647))) (node (node (lf 1220629) (lf 12027736546106338197510) (lf 3514795) (lf 14362280022)) (node (lf 19193389082) (lf 5704933397) (lf 3539287) (lf 19193389082)) (node (lf 15906218155) (lf 121510733455517) (lf 10201530392) (lf 15906218155)) (node (lf 35737953558553) (lf 129758144315562) (lf 12214337590) (lf 35737953558553))) (node (node (lf 12282175639) (lf 120410416455883) (lf 3178789) (lf 1015904)) (node (lf 434217) (lf 1540279456911474758) (lf 3342691) (lf 434217)) (node (lf 11879702697) (lf 827491) (lf 133051376877596) (lf 11879702697)) (node (lf 32439015923739) (lf 843823) (lf 117660227125306) (lf 32439015923739))) (node (node (lf 7969822190145161576596) (lf 15906611405) (lf 3359031) (lf 15704457322)) (node (lf 127005875314855) (lf 53332287348761) (lf 3539315) (lf 127005875314855)) (node (lf 16308986035) (lf 13208337187768711561254) (lf 128653464518686) (lf 16308986035)) (node (lf 68723839311931) (lf 134156727894194) (lf 1876032) (lf 68723839311931)))) (node (node (node (lf 13825851535) (lf 614467) (lf 1711436585663037532) (lf 126457662455886)) (node (lf 1286173) (lf 133605092925651) (lf 3227973) (lf 1286173)) (node (lf 129205167038635) (lf 1810525) (lf 100065759117336) (lf 129205167038635)) (node (lf 1396146674501730326) (lf 59930565173323) (lf 113261375242286) (lf 1396146674501730326))) (node (node (lf 12147990677) (lf 127008023109831) (lf 3277077) (lf 15369715802)) (node (lf 87971601793174) (lf 7852433429) (lf 3490139) (lf 87971601793174)) (node (lf 1433647) (lf 121510666272924) (lf 95667980976156) (lf 1433647)) (node (lf 66524816023605) (lf 68726792478765) (lf 119858981978166) (lf 66524816023605))) (node (node (lf 118209782161559) (lf 119860593524939) (lf 3309861) (lf 15705350250)) (node (lf 1876137) (lf 119311441748167) (lf 3342697) (lf 1876137)) (node (lf 63225878470707) (lf 1876195) (lf 95668115193886) (lf 63225878470707)) (node (lf 1414162721943142426) (lf 1941681) (lf 15369453626) (lf 1414162721943142426))) (node (node (lf 50029859676187) (lf 647243) (lf 3522871) (lf 1015928)) (node (lf 126456052383911) (lf 66526963769369) (lf 3408249) (lf 126456052383911)) (node (lf 7852204085) (lf 127008828350631) (lf 12214255651) (lf 7852204085)) (node (lf 68723839311925) (lf 68727597867123) (lf 983104) (lf 68723839311925))))) (node (node (node (node (lf 4764917767) (lf 103916399665309) (lf 112434528969722038816768052) (lf 786499)) (node (lf 50031738707979) (lf 13893189774) (lf 3506491) (lf 50031738707979)) (node (lf 12416524455) (lf 1794139) (lf 3187075) (lf 12416524455)) (node (lf 16443154611) (lf 127008761233574) (lf 14630469667) (lf 16443154611))) (node (node (lf 1269911) (lf 1745097) (lf 3187075) (lf 119861129461846)) (node (lf 121508719763613) (lf 133605361377491) (lf 3342663) (lf 121508719763613)) (node (lf 128655344107691) (lf 68725718605909) (lf 117657945423896) (lf 128655344107691)) (node (lf 828762948696850582) (lf 130307900334283) (lf 15369355310) (lf 828762948696850582))) (node (node (lf 30238247673863) (lf 15638012103) (lf 3490077) (lf 14630748250)) (node (lf 10805821596) (lf 16443449557) (lf 3408225) (lf 10805821596)) (node (lf 97318524477583) (lf 106993846205060452603936802) (lf 113260167282716) (lf 97318524477583)) (node (lf 101717107974297) (lf 130307900154029) (lf 128655075131446) (lf 101717107974297))) (node (node (lf 1253401) (lf 630859) (lf 3326251) (lf 1015909)) (node (lf 1368103) (lf 972895731106496662) (lf 3211631) (lf 1368103)) (node (lf 133602945179827) (lf 7047274595) (lf 113260301500446) (lf 133602945179827)) (node (lf 103366643826842) (lf 1666395641519816786) (lf 12483264570) (lf 103366643826842)))) (node (node (node (lf 5033385995) (lf 175926223011896) (lf 66528305946681) (lf 983107)) (node (lf 12550643867) (lf 794701) (lf 3408193) (lf 12550643867)) (node (lf 1400875) (lf 1558295504352788506) (lf 3416479) (lf 1400875)) (node (lf 12685058197) (lf 15638257865) (lf 16241279011) (lf 12685058197))) (node (node (lf 1728667) (lf 125358554317000) (lf 3326211) (lf 126458199326806)) (node (lf 157232243359766) (lf 1089990970954121427) (lf 3408215) (lf 157232243359766)) (node (lf 11879686315) (lf 68725987057741) (lf 126454038577176) (lf 11879686315)) (node (lf 35737953558581) (lf 129758144512202) (lf 11677925422) (lf 35737953558581))) (node (node (lf 47832447049751) (lf 58829979639883) (lf 3440927) (lf 15704342624)) (node (lf 417827) (lf 1761367) (lf 3539297) (lf 417827)) (node (lf 96768768655502) (lf 128658297356515) (lf 15369207836) (lf 96768768655502)) (node (lf 1531963) (lf 876623) (lf 12482773050) (lf 1531963))) (node (node (lf 119309428007061) (lf 7315628109) (lf 3277107) (lf 15436021862)) (node (lf 88859811084653856798556166) (lf 53332287348821) (lf 3391859) (lf 88859811084653856798556166)) (node (lf 12550856883) (lf 6913024071) (lf 10604027934) (lf 12550856883)) (node (lf 35738222026805) (lf 134706483716307) (lf 14630469696) (lf 35738222026805)))) (node (node (node (lf 113811198828687) (lf 21475369016) (lf 1693419987324829752) (lf 13825212494)) (node (lf 14698143899) (lf 12470512451469814947906) (lf 3547567) (lf 14698143899)) (node (lf 90068884532266470469812234) (lf 120960977617050) (lf 85772107743256) (lf 90068884532266470469812234)) (node (lf 30239992635415) (lf 7315742819) (lf 102266258800686) (lf 30239992635415))) (node (node (lf 1243039680132513813) (lf 118211393167559) (lf 3547567) (lf 14362312790)) (node (lf 19193389078) (lf 6241853525) (lf 3359067) (lf 19193389078)) (node (lf 12685025453) (lf 121510733389981) (lf 10201563160) (lf 12685025453)) (node (lf 66524816023607) (lf 129207784521898) (lf 12214362166) (lf 66524816023607))) (node (node (lf 14429659287) (lf 129206509478091) (lf 3195173) (lf 15435874405)) (node (lf 10773348927599370633250) (lf 1540279456911474710) (lf 3359079) (lf 10773348927599370633250)) (node (lf 1466419) (lf 860261) (lf 10469965852) (lf 1466419)) (node (lf 1414163272303001642) (lf 647215) (lf 119859250413626) (lf 1414163272303001642))) (node (node (lf 972878684850667668) (lf 15906480269) (lf 3408183) (lf 15704490090)) (node (lf 127005875364007) (lf 66526426882073) (lf 3309941) (lf 127005875364007)) (node (lf 1482805) (lf 128108608643271) (lf 133051511095326) (lf 1482805)) (node (lf 68723570860085) (lf 134156727763122) (lf 15435874368) (lf 68723570860085)))) (node (node (node (lf 113261375897743) (lf 680003) (lf 1711436585663037500) (lf 128656685744206)) (node (lf 51131384569877) (lf 14430150867) (lf 3260741) (lf 51131384569877)) (node (lf 129205167055019) (lf 53332555817045) (lf 102264782405656) (lf 129205167055019)) (node (lf 1396146124410372118) (lf 59930564976683) (lf 117659421818926) (lf 1396146124410372118))) (node (node (lf 117108525703317) (lf 117661570236615) (lf 3375385) (lf 126458467762266)) (node (lf 87971601793166) (lf 14564368595) (lf 3539291) (lf 87971601793166)) (node (lf 3154468903) (lf 121510263619740) (lf 100066027552796) (lf 3154468903)) (node (lf 35737953443865) (lf 68726792233005) (lf 12214599734) (lf 35737953443865))) (node (node (lf 12282224791) (lf 128656686547147) (lf 3326245) (lf 16241279077)) (node (lf 1482925) (lf 118211661586583) (lf 3359083) (lf 1482925)) (node (lf 11289668611578937106466) (lf 1908965) (lf 100066161770526) (lf 11289668611578937106466)) (node (lf 103916399648939) (lf 1908913) (lf 126456320278586) (lf 103916399648939))) (node (node (lf 50031738724379) (lf 647239) (lf 3211577) (lf 50031738724379)) (node (lf 126456052433063) (lf 119311441764505) (lf 3424633) (lf 126456052433063)) (node (lf 7852236853) (lf 127558852821190) (lf 12482723875) (lf 7852236853)) (node (lf 68723839311917) (lf 66528306159701) (lf 1015872) (lf 68723839311917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112a26bc51509ad 0x19fe246844b8a2a 0xbf429746818166 0x1a1628a848c8d07) (w 0x2ca343c67f0429 0x10dc24a4689810a 0x1932345c217092b 0x124a341c66f0d06)) (q (w 0x1a362288217086a 0x1244347c50109fd 0x1a4e04285d88d23 0x8ba34ac34d06fd) (w 0x145423446978602 0x1a6628084c888d3 0x112c262469b89fe 0x13ea34fc0b70d3b))) (q (q (w 0x145426246a18a2a 0x120628a84808d47 0x124410b46a5898a 0x1054353c4ff0866) (w 0x1aae28084908d53 0xc52350c6a108e9 0x8c414146ad84b6 0x1ac60d681a48d5f)) (q (w 0x692359c23d0505 0x6aa35ac05502e6 0x1ade0b983f906fa 0xa1a35cc4350a05) (w 0x10dc22946bb84ae 0x21435fc0b50d7b 0x1b0e08783b08d83 0x692362c11f02a1)))) (q (q (q (w 0x13c34446c782e2 0x1b2e11882888d93 0x1b360608027017d 0x5340a8810501f9) (w 0x1b4602081a48d9f 0xc5a369c0850169 0x4340d146d5812e 0x11b236bc0f5070a)) (q (w 0x194061446d8a0e 0x1b6e0db81988db3 0xdee123837b0725 0x103236ec1f50421) (w 0x10c05b46df831a 0x1b8e240848c8dc3 0x1b960fa821303ae 0x88c26084f90939))) (q (q (w 0x3dc1c043338666 0x130633f80b6893b 0x143c26346e7842a 0x5c05f46e98a1a) (w 0x165400b85b88dd7 0x1bbe26684ca8ddb 0x10cc23c46f18926 0x1434287848e8867)) (q (w 0x12da379c21508f3 0x1bde26286f58a2a 0x120a37cc435090d 0x1bee22684838a1e) (w 0x175a37cc6f90979 0x142a37ec08f0122 0x10c425146ff8dea 0x1a5a380c45f0446))))) (q (q (q (q (w 0x5c2d1469785fe 0x145423a47038c2e 0x1ae635c84148e0b 0x1232348c6910829) (w 0x1c260ce87078e0a 0x11ea385c15703b1 0x1404258470d886a 0xb64388c44f0e1f)) (q (w 0x1c5628a84ac8e27 0x10cc227471789f6 0x11ae21b846a8e33 0x18d235cc6b90965) (w 0x1c6e2f685bb036e 0x172a38ec0f70355 0x1c7e2df85bb05e6 0x1432390c7150989))) (q (q (w 0x10d422847238a1e 0x114634284ac886b 0x16fc2f881b70ca5 0x1c9e00b814c8e4b) (w 0x116c0b0842b08dd 0x116e31680e48857 0x392394c4990445 0xf541c6472b8cd2)) (q (w 0x35c218845e8e5b 0x7a401681e48863 0xb62397c11908bf 0x14c05e4731895a) (w 0xfd239ac0950e67 0x85239bc35d06c6 0xaa417247398de2 0x1cf600b80c28e77)))) (q (q (q (w 0x12e239fc34d0761 0x1d0e25787418a1e 0x2ba3a2c34d07f1 0x8f414447478e32) (w 0x2be35e80ae8e93 0x1d2e07983910709 0x2da3a6c0190511 0x3dc1c2474f8e26)) (q (w 0x1d4e07b81508ea3 0x1d562b983d30acd 0x1d5e2b383cf0ae9 0x1d660fa81f30ab1) (w 0x1d6e2aa81f30bc5 0x1d7629e82010b61 0x1d7e2a982010ced 0x16643b0c3d70bd5))) (q (q (w 0x1d9634680b68ec7 0x1d9e30983d30c5d 0x1da62a6807d0c71 0x1dae1ae836307e5) (w 0x95c08d83c70765 0xf1e1e483e08767 0xf2617f829f05c9 0x1543b6c16f0349)) (q (w 0x167c17985ae8edf 0x1dce1e8864e8ee3 0xcac31c47758b46 0x92a3bbc54d0caa) (w 0x4ec1da424b871e 0x145426f47798262 0x10e4246821689bf 0x13c628084f08ef7)))))) (q (q (q (q (q (w 0x14542764485890a 0x2f23bec48d09db 0x1e0602d877f818a 0x10843c1c4790425) (w 0x13ea3c3c2010f0b 0xd841e547898902 0x60c0c481e68797 0x1e3639184fc8f17)) (q (w 0x1e3e10986e303b1 0x104a3c8c5070849 0xbf420a47938712 0x1e5e1fe85788f2b) (w 0x13ea277c50f09dd 0x1a8420a479989da 0x19d40db85f88f37 0x1e5e3cb857a8f3b))) (q (q (w 0x109621384250001 0x105a213c3fd07d5 0x49a3cfc19d0d42 0x7d410a47a1825e) (w 0x1bce37984208f47 0x11d23d2c2c1067d 0x6dc29a477b8ef6 0x1b8c0ed47a7836a)) (q (w 0x179408985ae8f53 0x16540db85988227 0x10de21b84888f57 0x30a244c1bb0f29) (w 0xd741a847958082 0x1eb6240850a86a3 0x85a3d7c3310839 0x1a6c20b47b1836e)))) (q (q (q (w 0x39c08781508f67 0x1ede0db85628f6b 0x1ee604d82a90635 0x66a3ddc2370505) (w 0x6ec02187478e8e 0x1a5c02b82e28f7b 0x1efe04d831685c7 0x1f0609881370299)) (q (w 0x7623e1c1050299 0x8e414447c582ba 0x1aae35582128f8f 0x1264255c5070955) (w 0xa5611182950f93 0x1892254c5070951 0x25c32247cb87fa 0x1f3e12d831a8f9b))) (q (q (w 0xe0a3e8c389082d 0x39c0ce47d38712 0x1f5e0ab81a48fab 0xdfa3ecc1bb0bf9) (w 0x8dc17447db8472 0x1f7e0c681cc8fbb 0x6923f0c2a70635 0x8ba3f1c0fb020e)) (q (w 0x7ec2a147e5846e 0x1fa6162822e8fcf 0xb923f5c017050d 0x95411747ed848a) (w 0x1fc604b80c28fdf 0x10523f9c0d90399 0x3e41c047f585ee 0x1fe63f181aa8fef))))) (q (q (q (q (w 0x10e621c850b0845 0x88c00087910931 0x1e460c8840c8933 0x7aa3fdc1710355) (w 0x1c0406b47fd82e2 0xd3e1ae834e8e03 0xcf239cc7390685 0x39219dc33b0456)) (q (w 0x6ac0c4811d020e 0x5c40f381eb034a 0x200615382e48fff 0xc5c401c2c907e5) (w 0x96c14148058542 0x1fb63f682ea900f 0x1032215c42b01ad 0x20261fb82e5058e))) (q (q (w 0x2cc405c69d0685 0xc6c1388316901b 0x204602280b2901f 0xd42409c17107f1) (w 0x5940d2481586fa 0x2066287844c902f 0x206e0cd8719016d 0x84a40ec2010425)) (q (w 0x2640f346918d22 0xc2421c84b6903f 0x206640c84b88873 0x2086042830d0d12) (w 0xc32411c1c3042d 0x792412c24f00fa 0x2ca413c1870322 0xbd4389482980f6)))) (q (q (q (w 0xbaa415c811008a 0xc8c186482d847a 0x1f0e3e18150905f 0xf141d8812f07c1) (w 0x1bde37b83429063 0x5c42cb48338616 0x20de0b883f4906b 0x7a2386c70d0965)) (q (w 0x66a41cc59703da 0x1a641a147198e32 0x20ee16c86998962 0x133423d8373033d) (w 0x2da41ec04f0996 0x2ca41fc2d70e22 0xe02420c04f0e26 0x88a421c0f50722))) (q (q (w 0x131c1a144a38946 0x1074422c50d0a1e 0x1cc2424c323108f 0x1cc6262883d0a2a) (w 0x20f61fd88490b61 0x1cc602787310685 0xb1c425c06305c9 0x213e02e851a909b)) (q (w 0x2136426817307ed 0xfdc428c02905c9 0x104c1b6819c90a7 0x143c27e84770f56) (w 0xee4191841d0a1a 0x1041fd85a90b2a 0xb1c17285a30b62 0xd0c351847490ab))))))) (q (q (q (q (q (q (w 0x11e421144758336 0x16640fa82130d47 0x16c419181750b2e 0xbfc28d81bb0772) (w 0x215e42a83f70b2a 0xc8c2ca87ab08e9 0xb9402081570b62 0x16543d5881a90b3)) (q (w 0xbf428d805b0aba 0x215c172804110b2 0x16bc42a83f702ae 0x21362d185a1109a) (w 0x213442ac2430505 0x215e1e985a8909b 0x1672259c4cd0965 0x16a4426885987a6))) (q (q (w 0xb2401683f6909b 0x2136426831b062a 0xe9c1f983b91079 0x107242dc5a10b46) (w 0x1dc42d1485d8a16 0xb418b485b90b6 0xb24428885b10bf 0xe9c1f983f9058e)) (q (w 0x125440e484d909a 0x1eac29e885b899e 0x2f406283430b32 0x11f624b847c90c3) (w 0x132c26685110845 0x218e0fd81d88a23 0x219620b836d0db5 0x105c355c6ab09fd)))) (q (q (q (w 0x21a61b582d890cf 0x165241dc0491075 0xe0407380f5033e 0x11dc1e280e50722) (w 0xc8c20e850d0a1e 0x168c02083b90b4e 0xb1c20583fb05ca 0xfcc2d883f902ae)) (q (w 0x20f2286c84d069a 0x168428685a30ee2 0x21341a683f30772 0x20f601688048a1b) (w 0x21341a683f90a1a 0x213612082e08a1b 0x8ba435c69d0169 0x143628685a70786))) (q (q (w 0x13da436c04f0165 0x88c20484a10986 0x21be08581a88813 0x21c6264870f05ad) (w 0xe02439c02b0349 0xc41fa487581ea 0x21e6262834290ef 0xdfa37bc6f70611)) (q (w 0x6440f3487b847e 0x21fe152822e90fb 0x143628685a70786 0xc12440c0850619) (w 0x220e17082eb00ba 0x1032250c4a10445 0x22161f983f9030e 0x146a443c1c30425))))) (q (q (q (q (w 0xbf4172888980ae 0xf4404488b85da 0x1040ba80330a7a 0x2dc2cb807900fa) (w 0x22362d386d3016a 0x169c04a87ff10c1 0x4bc1c983e08fff 0xc143ff812101b2)) (q (w 0x22342ae806105ca 0xd0c267849708a6 0x95c1da88551116 0x16bc2d3822f0a1a) (w 0x16a2229c5a30646 0x114c42c47ff90b2 0x2022229c5b10b52 0xb4013812101be))) (q (q (w 0x14341da880f0136 0x16842d3822f04b2 0x1f24111480988a6 0xad442cc2990f93) (w 0x112425680a105aa 0x133c26284970a2a 0x1dc42ce83430466 0x804404859f10aa)) (q (w 0x16c429e85a30b32 0xc5403c831d066e 0xf8c2d2859b101e 0x114c2d0825904ca) (w 0x8ce2d485a7045e 0x12da15ac4cd0979 0x13c0cd44538d0a 0x66c1698416895b)))) (q (q (q (w 0x2f2169c5950f56 0x215225bc08b0052 0x12dc05381e9075a 0x1654398855d0116) (w 0x55c2cf85a902e2 0x1a940ec44b78b3a 0x218225ec0850686 0x145628d80530112)) (q (w 0x15740b985951076 0x12dc2cb81f5097a 0x55c2cf8307067a 0x12f225bc5a30646) (w 0x16540b8859703ea 0x12f619181570e62 0xb32342c85b0685 0x8cc11584b70046))) (q (q (w 0x215c2d187710b32 0x12de1fb85af07e6 0x1eac28a804908e9 0x167c19e81730b2a) (w 0x165a19ec5a302ae 0xb4c050817100fe 0x125c281847b0892 0xdac26584cf099a)) (q (w 0x55c29e875d0686 0x1eca050c5990646 0x146c0e1834306d6 0xb3401a80a1007e) (w 0x12f42ae84b7067a 0x168c19187710b32 0x16a42d782330456 0x16c41fb859f060e)))))) (q (q (q (q (q (w 0xc8c2648342806b 0x10540b987aa8143 0xb36050850109fe 0x10443442d387f6) (w 0x10540d687ab034a 0x140425884ff0822 0x168c3b882d30142 0x16bc01a83fb0b62)) (q (w 0x219201ac59f0b52 0xb4e2cc85950f56 0x1334281847b02e6 0x168c19183430996) (w 0x55c17685a90b5e 0xd416383f70b62 0x7d441a40358466 0x140c23d821305a6))) (q (q (w 0xd0c26584cd0926 0x1a5c28d85990386 0xfdc0ab885305da 0x16bc119822b0b4e) (w 0xd42d183230b52 0x1eac0e1884e85a7 0x1404050433d8b32 0xcf4050c41509fe)) (q (w 0xfec16382e51116 0x16bc11985a305a6 0x215201ac5b1006a 0x16a41e9859d04b6) (w 0x2132169c0350b42 0xb1442944758d5a 0x168416987ff0d5a 0x11d2258c233006a)))) (q (q (q (w 0xb4c25882c70592 0xd611980350b42 0x8ce0ef81310241 0x8ac12e883d07f1) (w 0xfe43b882cc85a7 0xb362d783f307f6 0xb3423ac23d05c1 0x16c4169825b0b42)) (q (w 0xd341d783f3058e 0xb362d180350a1a 0x2212169c7ad0841 0xd41a685a7059a) (w 0xb360e18690806b 0x12e4287844d0169 0xdee1af837a8963 0x103225bc3630dbd))) (q (q (w 0xd7c1c9440d86c6 0x12e616487908727 0xe3208ac0cd0229 0x874129438d86ae) (w 0x45e066811684a7 0x582203c35b080d 0x33c0af4161819e 0xf061ac83c082bf)) (q (w 0xa5a14cc21f0531 0x32c0774297843e 0x8d610d823481df 0xd1a1a4c0d10691) (w 0x3441a5434781a2 0xd2e1ab872c81a3 0x92a1e4c0570791 0x10b4000424b8472))))) (q (q (q (q (w 0x10be2178000885b 0x35a000c4290001 0x115c06b442988aa 0x115e22c80d688ab) (w 0x88a06bc45d01ad 0x127c11144598936 0x117627383d88447 0x11121ecc4eb07b1)) (q (w 0x140422044458a1e 0x111e26684468883 0x1122221c4970885 0x141c2684449892e) (w 0x126e28384a4892f 0x116222ac50908a9 0x13e422b44598a12 0x6274800088af))) (q (q (w 0x10b2111c4e90445 0x130c250442d8986 0x119e2458466893f 0x10ba239c48b08e5) (w 0x8841a4442f8916 0xd1e11083468693 0xd22068c22101a1 0xd541a3434986aa)) (q (w 0x3461aa80d0868f 0xdea1a9c35d06a5 0xd8c25c437b8212 0x128603f88628917) (w 0x84a252c7ad083d 0x10c40d44b983e6 0x130e1c58700897b 0x492265c02b0ff1)))) (q (q (q (w 0x13360f581e70262 0x10b423844d1805e 0x105438b82d688e3 0x13a61e685a889cf) (w 0x21b2275c68f082d 0xb0440144f980fa 0xfd416183f889ff 0x141e027881a8a03)) (q (w 0xa0a284c0b50ab9 0x2064187450f84c2 0x1b7e0ff84308a2b 0x2092380c24d050d) (w 0xa44416472d8656 0x1e4621784d48e63 0x16723ffc48d0429 0x93e126824f0d66))) (q (q (w 0x55c401c29107ed 0xe2407383849013 0xc3240dc2311033 0x17c0d248258962) (w 0x55c358483582e6 0x20f624a82129077 0x139a426c6ff0615 0x213421044e78092)) (q (w 0x1072426c1fb00fe 0x1c8c18483e7073a 0x11462288216873b 0xff419582010de5) (w 0x213e02482d68de7 0x139a368c1570da1 0x127c26d44e78376 0xbdc022883e90a7)))))))) (q (q (q (q (q (q (q (w 0xf0424f84e290af 0xe3242dc12d09c7 0x1e441a3486189b2 0x218e1b783e68f23) (w 0x96c18c486585aa 0x112c246882290d3 0x2136195884c9047 0x107a445c15707d1)) (q (w 0x7d4348488d8e46 0x10bc2538234911f 0x224603c8318894f 0xb92449c07910d9) (w 0xcac18548958522 0xc4265489780fa 0xa5e3e482968997 0xb923e4c1030719))) (q (q (w 0xa44184489980b6 0xebc12683089137 0x227601a834d0522 0xba444fc02b05c1) (w 0x138627083c09143 0x228e11d838f06fd 0x228a452c35306fd 0x143628688a7869a)) (q (w 0xeba454c34d1109 0xa6416a48ab869a 0x10443e48414915b 0x13ec22c84d90f93) (w 0xf0c12c83ae89b3 0x22c64228420915f 0x22ce10986f10685 0x169c45482270069)))) (q (q (q (w 0x22de02080b6916b 0x22e620a81ad0edd 0x91e1c382470701 0xd0a45dc04f016d) (w 0x7cc39c48bd90e2 0x23060c8840c917f 0xca461c3310685 0xbc18c48c58072)) (q (w 0x232601681a4918f 0xc5c1fb80790e15 0x233614882d49197 0x1342467c28d0b45) (w 0x1c5446648d18062 0x23560b881a291a7 0x8ba46bc1ad0425 0x45219bc337066a))) (q (q (w 0x85a231c45708c6 0xf0c1d748d9835a 0x2376463831491b7 0x6aa46fc091062d) (w 0x7d439c48e182de 0x239615683f891c7 0x133a473c2910ded 0x10c05948e98d16)) (q (w 0x224618e889091d7 0x84a476c17103cd 0x21dc1f948ef83fa 0x34424b842890ef) (w 0x23ce12b828291e3 0xa0a47ac24d0d5d 0x23d418448f7849a 0x23d638a86f505aa))))) (q (q (q (q (w 0x8f41bf48f990f2 0xa0c122885491f7 0x23fe15f86ac91fb 0x129a480c2550d65) (w 0xc241858007001e 0x1422253c2d705aa 0xa4418d8079012e 0x1426141823105aa)) (q (w 0x1572481c1350241 0x112c370490580c2 0x1ca42548252920f 0xb2416186ac9213) (w 0x213e17a884e9217 0xc62486c00f1211 0x2dc482490f866e 0xa4417589058082))) (q (q (w 0x1af437a89118612 0x9341a184cf098a 0x233c2ce823d0d66 0x1c11a491385da) (w 0x23e2003c2d705aa 0xac17442358526 0x129a48ac475047a 0x244c48a44a78526)) (q (w 0x2282489c8cf0b3a 0x13b443248a1846e 0xb1447f48658e2a 0x245e11c828291ff) (w 0xba248cc25b0d65 0x222617682fd1112 0x1eac3ebc7d707d1 0x10541b381ad067a)))) (q (q (q (w 0x1324276868f0822 0x236a19ec343098a 0xf2411748db84ae 0xbf4450851b11b6) (w 0x16a41a8833d05da 0x16842d883fd1226 0x168c467859d0b4e 0x246419ec5af0b5a)) (q (w 0x482489c8cf0b3a 0xebc1db81350f72 0xcf4489835104b6 0x167219ec8cf0b3a) (w 0x1ab211ac8cf046a 0x1082463c25b118e 0x1d7445846e98dd2 0xcdc2d883fd0b32))) (q (q (w 0x96c1418239118e 0x16b42d382350b42 0x244e2cf88cf0b3a 0x16c41fe886510f1) (w 0x21e2432c5a90526 0x8c404d831b11a6 0x4d42cf82830242 0x168412d83af076e)) (q (w 0x1dc4489835110ca 0x233c2ce833d0b3e 0xcf62d785ad0b46 0x3e414d80631059) (w 0x1acc1248255045e 0x219608485a7122a 0x1d74469c3fd0841 0x244e2d383370b62)))))) (q (q (q (q (q (w 0x8ac44186f51135 0x92413080f910f2 0x16ac48a86b3049e 0xe1c47d81091112) (w 0x16842d185af047a 0x8f447d838710ca 0x1a6e34d8342849f 0x220e1bf83890822)) (q (w 0x7d43ae86fd062d 0x131c39184211226 0x8e416a82910686 0x1c541fe88830462) (w 0x167443c85b10b32 0x1dc411a85a1119e 0x233c2ce824f0b3e 0xcf41a985af0b46))) (q (q (w 0xcf42d584e90b5a 0x93e03c80b4846b 0xd219ec29311e9 0x13dc203475d846e) (w 0x9c43f44407893e 0x89c048833e84e3 0xd4356831b044a 0x105227bc2a704b6)) (q (w 0x105a43cc3fb0f56 0x16543d586db1032 0x20662cc815702e2 0x1eac0e188b90a35) (w 0x16641fb83fb082a 0x22263d582169107 0x101a44dc85f07ed 0x212a0bfc17f0572)))) (q (q (q (w 0x5fc20e484b8556 0x1d74170417f8846 0xab404d831a8ebb 0xd416e82829173) (w 0xafc01a491384ae 0x1a5446d8239045e 0x1b4a48dc5a7069a 0xaac3ae491d9016)) (q (w 0x247e15582e48ebb 0x167a490c3cd0b55 0x1aca47cc5a111f2 0x239c416492384c2) (w 0x93412a80570b42 0x16ac27482ed0d66 0x8941158913060a 0x233c2ce82350b46))) (q (q (w 0x229c44e85a091cf 0x20b2286c4f70a1a 0x143449182a7120a 0x8bc14e80348a1b) (w 0x934488489d8b4e 0x168444e82450506 0x14342d4892109ee 0x133c26286bd0dea)) (q (w 0x8d42d188e70686 0x13de17688cf0b3a 0x1436112822b0605 0x166402087fb1111) (w 0x108c1dc83e09113 0x239e3d18596913b 0xdf416c85991112 0x1674183850f0462))))) (q (q (q (q (w 0x24162d88715119e 0x22d4482885f0b41 0xb1415f83f307ee 0x220a42fc2ed058e) (w 0x166447382ad02ea 0xe3c122891b0a1e 0x167411a885f0606 0x14342cf85b1119e)) (q (w 0x133c24a85af09ee 0xd0c264868f098a 0x85242fc2ed0b46 0xeb42cc87a31072) (w 0x1e401a8227110a 0x168447a830d0522 0x233c2ce85a704b6 0x93437a82ed0b62))) (q (q (w 0x217c2d488fd1242 0xd0c26784c5092a 0x233c2ce82350b46 0x13de27b859f05da) (w 0x7d4211839b03ad 0x16a43ae89209073 0x1d76467859d122a 0x169c1a688db10fd)) (q (w 0x96c47c485f806a 0xa443b8885f10aa 0xd6467859d006a 0xfec2cb81f50841) (w 0x21562cc83f71106 0x206442fc8390b2d 0x16ac2cc885502ae 0x133c21b847d0b62)))) (q (q (q (w 0x132434784c70e46 0x6ac43c48198686 0x222442f485587ee 0x1664020885502ae) (w 0x165c409859490bf 0xfe40ab88390db6 0x166442f80e706fa 0x16ac40c823105b2)) (q (w 0x10dc23e84950b62 0x1c8c2628715099e 0xd0c264868f098e 0xa843f785089033) (w 0x206414888f50b42 0x133c26286bd0e2a 0x233c2ce85a70686 0x13a401a87710b3e))) (q (q (w 0x1f6a01ac0350b56 0x16523edc34d071e 0x1b4c02785970ffa 0x5d40f547ef816e) (w 0x6b441a87aa9033 0x20642cb81f50426 0x22141d687ef0aba 0x23d4186829100f2)) (q (w 0xa0c126825b0b42 0x16c4467859d0b4e 0x6923d5c5990dea 0x1fbe0b883f7096e) (w 0x1fbc07f817510a9 0xb54020829111ce 0x1f6c3d5823105b2 0x233c2ce82270b62))))))) (q (q (q (q (q (q (w 0x16a207fc5990e2a 0x3fc2d583cd0496 0x132424a86bd0d1e 0x167c1a184cf098a) (w 0x16743ae80350ee2 0x8d42d184f7119e 0x1bd425340358b5e 0x3fe1a184c50e2a)) (q (w 0xe1a0afc46f02bd 0x8d611e88fb10ca 0x1684237c31d118d 0x16742d180350646) (w 0x8d427444a7919e 0x168c01a83230b42 0x16742cf85ab0b62 0xa8c18b4235919e))) (q (q (w 0xe3c11780b500f2 0x237a27bc5a706fe 0x13dc11882d50522 0x14f418e850904aa) (w 0x167419185a10662 0x136438a844b119e 0xcb4197836507fa 0x16942cd85a3006a)) (q (w 0x129c1a982350b5e 0x16ac27485ad0b62 0xb3c3b885b1094e 0x168c2538353046a) (w 0xaa418b42358b62 0x14f411a855d011a 0xc8c2d0831d0662 0x129e2d180350b62)))) (q (q (q (w 0x13440e1888f0b2d 0x2f406285990a36 0xb5c1f5804102ae 0xff426c871509da) (w 0x166c2d283650b5e 0xc5c14884a70b3e 0xc74046831904b6 0x1574467859d0b42)) (q (w 0xcc429e85ad046a 0xd4191832d065e 0x2482253c5a30b62 0x14f4046831904b6) (w 0xc8c2d0831d0662 0x233c2ce85a3006a 0x16a41a084a689a3 0x16c411a855d09a2))) (q (q (w 0x237a11ac5a3006a 0x14f411a84a7855a 0x16c419185a10662 0xd601a831d0b46) (w 0x8d601780271059 0x1ca4268c49b000d 0x13a608280f889b3 0xb5227bc29305ad)) (q (w 0xff434845098526 0x15760ba81e68a37 0x17c05e4597811e 0x168e37c81da8b3b) (w 0x22c22d2c1570345 0x1a6c20b45a78662 0x16ae03f830a8b53 0x16fc37cc28d0b71))))) (q (q (q (q (w 0x7b40f485b28ebb 0x1ce419185cc8ee3 0x16e23d5c1e903da 0x16e23edc5c7079e) (w 0xc8c47147ef87ae 0xa4444c871e90ab 0x1ffc17686f50616 0x1e8c3b8485f80fe)) (q (w 0xa342df4771842a 0x314044873290cb 0xc8c18c85bc90f3 0x12343d1487f863a) (w 0x2226156831a9107 0x1362342c3310d09 0xff4197832310b2 0x1bbc20a83430806))) (q (q (w 0x124424987150d1e 0x1ce226cc217091a 0x14fc42cc2010662 0x13640e1851d10f2) (w 0x16fc2e685cb0e3e 0x17042db83d707aa 0x219437644d9859e 0x13662da84d9111f)) (q (w 0x7b40fa81e70b65 0x16f41918739116b 0x20b417680310552 0x17140308915046a) (w 0x223c1eb83d50b72 0x16ec2df85b50b9a 0x70c2e544d989b2 0x233e08f81ea911f)))) (q (q (q (w 0xeda473c1f30429 0xc942df48f5869a 0x23f60fd842291f3 0x23e40f9885f117d) (w 0x14fc06485bd0b66 0x1b340448097012a 0x1e8a366c5b509b2 0x1b342df46a38d46)) (q (w 0xc8c36a85bc8d9b 0x30c01585bf063a 0x22d242fc4d90d9a 0x16ea45ac5b50d9a) (w 0x14c030851d05ea 0x241612d85bc91f3 0xa445a87390b69 0x30c47c85cd10be))) (q (q (w 0x13662df84d90d9a 0x1b3617e81c31165 0x23ba42fc081085d 0x5f421041bd837a) (w 0x1e8a0bec1fd0426 0x21fa45ac1f50f52 0x50243fc323120a 0x10a421280b7000a)) (q (w 0xc340ff81c10106 0x1c8c10a821702fa 0x125423586bd0dea 0x11ae26784c5098e) (w 0x15c1e487e505d1 0xbb438f82fd0a3a 0x16523f2c5cb0b86 0x16dc087846b023e)))))) (q (q (q (q (q (w 0x13642af85c10afa 0xd0c0fa85b30f56 0x21fc2e587e50e72 0x96c2de8257049a) (w 0x1bd4126882f00f2 0x16d412d85bd098a 0x1eae0f6821488d7 0xd0a235c46b0b99)) (q (w 0x20c21647e58fca 0x23be0c281ea90ff 0x170c07248f983d2 0x24461fe83e6920b) (w 0xf342e284a71149 0x14fc141825b0b8e 0x92419183310b7a 0xc7443285b9048a))) (q (q (w 0x51c27448a58b9a 0xf841d3828289d3 0xe141bf85b909d2 0x21942dc82890b8a) (w 0x16ca1d3c2450492 0xe94211817503a6 0x137c39183f7016a 0x1314263840d0d7a)) (q (w 0xf2c1a180df099e 0x157c1dc82ad0b9a 0x13a4376824d07c2 0xf4414482830a1e) (w 0xd141d385c706a6 0x894176837f070a 0x16e41228249044e 0xe9e2e288a510ca)))) (q (q (q (w 0xbb4141846b0685 0x229443285b9048a 0x16fc1d383cd0b8e 0xb1c15f889a874f) (w 0x8bc287c50f058a 0xd4c27483e104e6 0xe9c2e1837f070a 0xa2414183cd0b8a)) (q (w 0x21962e383cf0b72 0xc0c02b82ab1059 0x8ac287489b860a 0x1e43b8450f9136) (w 0x141424a86bd016a 0xff41c384110292 0x16d428785c906a6 0x157c1d382ed0b9a))) (q (q (w 0xf442ca82890dda 0x172c1c483cf0b72 0x171c1e685c510ca 0x1bb619288328a1f) (w 0x219616382bf07e5 0x16fc191846b0fc9 0xa0c40385bd0b9a 0x11ae115875d0a1e)) (q (w 0x170c11788f30df1 0x16fc23583a70a1e 0x143e0fa88d288d7 0x219244dc11f03d1) (w 0x31c03948a5869a 0x246e0a9814c9227 0x248604b80530185 0x1dc240ac3e31029))))) (q (q (q (q (w 0x2d42d98079023e 0x125426c855f0da6 0x16d41a184cf0d7a 0x17223b8c5cd0646) (w 0x16ec1818509114a 0x16541ea85c5047a 0xd0c26287150ee2 0xe9c17685cd0646)) (q (w 0xc0a2cac46b0462 0xe9c2ca85bd11fe 0x8f41a888ae8ee3 0x23fc117846b0ee2) (w 0x170c1d385950b7a 0x7ec1fd85a68ee3 0x173429f85b307ee 0x1f84048809b005a))) (q (q (w 0x1dc4181825b054e 0xbb42ca85bd11fe 0x70c20a4595874e 0x16562ca85be8ee3) (w 0x54247fc39b083d 0x1ba2492c14f0f42 0x17243f286e987fa 0x7d429f83f70662)) (q (w 0x17342da8091005a 0x1efc2d983170b96 0x95411782c7057e 0x23742df83a70b86) (w 0x1f9416283028fcb 0xf342e2823d074e 0x1f9623585950b8e 0x17242d9817507ed)))) (q (q (q (w 0x131435e833d0da6 0xafc1918343099e 0x16fc18185cd058e 0xe9c17684d90abe) (w 0xf342e2823d0b76 0x16f423585950b8e 0x1143a743038fca 0xc0e18186f8867b)) (q (w 0x16fa1d3c0f30701 0x5c14443038606 0xec4139825c88d7 0x3f237cc3b70b2b) (w 0x3cc0a547e58212 0x24a603e80b4924f 0x14e2495c019050d 0x39c3cf492d8402))) (q (q (w 0x24be1bf83870712 0xf9a498c2c5062d 0x24c411747998f32 0x1fc603087f09263) (w 0x24ce0f987a90429 0x1e1249ac1850419 0x1c2410b493783ea 0x9141204709836a)) (q (w 0xaa4120c2eb05ca 0x24ee15383f89273 0x6a2498c80f1261 0x42407c493d81ee) (w 0xeba07cc37f070e 0x2f2481c3b71206 0x8f41c3493f80c2 0x250e11e80f89283))))))))) (q (q (q (q (q (q (q (q (w 0x76424384470145 0x121624283ea888f 0x6624a2c15d07d5 0x23ec32c494782ba) (w 0xa224a4c35d06be 0x8f41c242dd85ba 0x123438281989297 0xb9411d8930929b)) (q (w 0xbb4174493185d6 0xa7c16282e4929f 0x25c01580c2858b 0xfec17b877092a3) (w 0x6a401481a28ee3 0x1e363c6841e92a7 0x75a4aac02b07ed 0x1a420acc15903ee))) (q (q (w 0x9cc1db495787f6 0x13c16b49598762 0x2576100854c92b7 0x174c2b3807b0a8d) (w 0x25861e283b092bf 0x174a4b1c0970e65 0x15c40724965851a 0x1e363c6841292cf)) (q (w 0x17d44b4c11901c9 0x25b62fa80e492d7 0x25be1fa8501096d 0x30a4b8c28d0be1) (w 0x21324b9c053012a 0x17aa426c29307fa 0x25de2f88975851a 0x25e644c80710181)))) (q (q (q (w 0xc6a34dc69b0829 0x91c11f497b8062 0x6ac016859c92fb 0x26061a6838092ff) (w 0xfda4c1c18903c9 0x41c0a54985805e 0x5c12f49878216 0x17624c4c31b101e)) (q (w 0xa34312498b92ca 0x263e1468620931b 0x7a24c8c28d0bb1 0x260a4c9c1190f82) (w 0xc942ac49838306 0x2542ec49958646 0x25e602c8978932f 0x26662ab82fd0a2d))) (q (q (w 0x266e32282fd0a51 0x26762ec83250a81 0x24fa4cfc2ab0481 0x203c12f493f812a) (w 0x26243f8425f8636 0x262608f80990552 0x1a6a4d0c98f0ca1 0x263432a49a387fa)) (q (w 0x269e1918832934b 0x30a4d4c03103d5 0xa3430a49ab803a 0x26be1468622935b) (w 0x26542a583310c8d 0x26c63e58620932b 0x10042c984c30ce1 0x79a4d9c35707fa))))) (q (q (q (q (w 0x1a6427b49b58052 0x1be608f86f88d33 0x200a4dbc11f076d 0xa3430949b987f6) (w 0x1dde4ca87769377 0x8424c2c9850ab9 0x54c4b3494d929a 0x46c4b049bd82aa)) (q (w 0x3640938986937f 0x111622280a29383 0x24c18b49c3891e 0x271e191856a938b) (w 0x272612482450d29 0x24324e5c0f31205 0xb54184830b05e2 0x107428587150dea))) (q (q (w 0x15ac05585390656 0x15bc2b282ad005e 0x10340c882910ad2 0x2214012887707f6) (w 0xee413a82770af6 0x8ac13282571156 0x9ec1a683950ae2 0x272c1c042778af2)) (q (w 0x4d40ba89670722 0xbc61a688ab076e 0xe2425087890821 0x4cc05587f70a72) (w 0x55c090823301b2 0xe441f042338ac2 0x8cc4df89bd12ce 0x1b6c2b142338756)))) (q (q (q (w 0x144c1c0847d01ce 0xee44b3841d0722 0xbcc11983b112c2 0x157c0ab856d0646) (w 0xbc40ba8173005a 0x102c165856b0af6 0xa941f986ad07f6 0x9dc11784ff0a02)) (q (w 0x8f411c85690af2 0x8ce118834d0ae2 0x15b213bc805045d 0x8cc178c567051a) (w 0xeae17b84e68467 0x8ba273c22b04b9 0x21dc20583c3071e 0x15c409a84ff92ce))) (q (q (w 0x1a541a683870212 0xc8c2b647898466 0xbcc2b6490d8612 0x243425d868f0822) (w 0xab4155856b0ad2 0x102c442857b0522 0x15c443b857907f6 0x8cc34a8389069a)) (q (w 0x12ee3c488ab049a 0xfd425d82c30819 0x3e2161c34d0062 0xb0c1fc478982e6) (w 0x12ec4b3811b0f12 0x1a541a683870212 0x258427f42c38466 0x1a541c381090ae2)))))) (q (q (q (q (q (w 0xd3416183b10466 0xbcc17b852a8213 0x14d417a86528467 0xbf429342c38466) (w 0x17c4bf44bb8c52 0xb0c25d863489ff 0x14cc17a86508f13 0x24361a783f89157)) (q (w 0xa1a4b0c1090aed 0x1dda130c22504c2 0x12ea4bfc31d062e 0x1dac44242338466) (w 0xa5e10f82968977 0x2422203c35b080d 0xd5c2614885843a 0x24261ff89b28987))) (q (q (w 0x261212ec25d075d 0x1774072498582ea 0x140420683f49367 0x14241fe86b8937b) (w 0x272e18e83168d73 0x9724e6c25b050d 0x8b61ae822d06c2 0x167212ec1850349)) (q (w 0x5cc0d549cf8112 0x98412149d180be 0x1d42130c46b0487 0xc3a4e9c3890462) (w 0x11fc0e248f791ee 0x23242ce41c588aa 0x16405e445580be 0x275609083b088ff)))) (q (q (q (w 0x3924ebc1fb11a5 0x25f41c349d98cca 0x1cf402f88c892fb 0xff431b48c980be) (w 0xafc03b49db8c66 0x277608d814a857f 0x1bfe44b86ff0841 0x69244bc02703cd)) (q (w 0x5c44b749df80ba 0x278e14983e693c3 0x199433083fd0cd1 0xd7407249e581ca) (w 0x27a60b180e493cf 0x27ae2ab832b0c89 0xa1a4f6c3fd0b95 0x25ec0f349ef828a))) (q (q (w 0x47c22f497b8136 0x27ce15383f293e3 0x1fa24fac17103c9 0x91617282eb048a) (w 0x1f4a3f4c2f709ed 0x9c0f547d38462 0x27e603181a493ef 0x272a4fdc0f70345)) (q (w 0x3d44f449fd8522 0x10824ffc1a50352 0xd0a4dcc30b1372 0x4242ba46e98dd2) (w 0x1243cf4a018aee 0x24f23cfc1bb05ee 0x5740cd4a0380ca 0x260c4c389e6940b))))) (q (q (q (q (w 0x21f643e8836940f 0x282610a847911a5 0x772468c8d107ed 0xc5403c8291090a) (w 0x197407244858632 0x283630d80e49417 0x283e1ea83d10cd5 0x113a508c07b0a95)) (q (w 0x21450844f189e2 0x13c02185269423 0x1fc04285389427 0x285e03e8540942b) (w 0x284c28e80450b75 0x286632580e49427 0xc5a50dc65901c9 0x2876153880f048a))) (q (q (w 0x204a50fc04f0339 0x22e415681eb075a 0x1243844a218136 0x28960da82129447) (w 0x452513c3dd0761 0x28a60eb81d9001a 0x28ae0b989550349 0x25124aac02912a9)) (q (w 0xf4430f49458526 0xcac37f4a2d87ae 0x5c41fb46ff8402 0x28c60188850945f) (w 0xc323f9c0df0fe5 0xfd44ed45a38b46 0x23c2519c15707f6 0x1752478c3fd080a)))) (q (q (q (w 0x28d60f681f513e2 0x127a51bc5ed0c6e 0x25342dd4a39865a 0x276c1fa815702ce) (w 0x1a3c1b8841307f6 0x70407282110922 0xd1431681010716 0xefc21141018c6a)) (q (w 0x344269849f065e 0x34617c83fd11e2 0xc8c1d7825b0c4d 0x107c21083718772) (w 0x123c39180d10717 0x16143158603042a 0x17b431b86290c6a 0x1d9c1a28631146e))) (q (q (w 0x17b41b28a370202 0x4063188345137e 0x189c12d80910631 0x152439c831d0646) (w 0x18dc31485ed10b2 0xd940808767146e 0x5844a641018c62 0x55c0bb89bc91e3)) (q (w 0x1b7a4a6c94d11e2 0xf542cf46df83fa 0x276a080c1011477 0x40251ec3fb106e) (w 0xcb42514101879a 0x3dc4a94a3f865e 0x290e0d6871b1483 0x2784409802b0d8d))))))) (q (q (q (q (q (q (w 0x28e61978a389027 0x10841368403093d 0x18ac3018a390846 0x107a522c1f50c52) (w 0xdc61fe88d306e2 0x123c3918a450c69 0x1e8c080834709a6 0xff44a64a458baa)) (q (w 0x107c2dd871b13b6 0x18d41dc80e701ee 0x47c1d88a270296 0x11cc318862f068a) (w 0x73c080834709aa 0xe24433494d948a 0x39c074838101a2 0x28f42dd871b11e2))) (q (q (w 0x16143158603080a 0x1354239862f068a 0x73c3148101068e 0x18d44a6859f148a) (w 0x184c31a83710716 0x18a4318834507ae 0x123c391894d0b3e 0x8bc073824681a3)) (q (w 0x16ec38d82a111e2 0xfec2028a3d07e6 0x40431783450c5a 0xa8631a8633039e) (w 0x28e424f826d0839 0x18ac301841505f2 0x1b6a1b8c6350c52 0xfd42dd815701d2)))) (q (q (q (w 0xdc41fd89db147a 0x1c1426986350382 0x1a3c2478723091a 0xd1451a859f0922) (w 0x7fc2188631148a 0x4041a384d50c56 0x34606881fd0b0a 0x16ec1b8c76f0a4d)) (q (w 0x7fc21881b3037e 0x85c0d6821503fa 0x3440dfc5850c56 0x4041a384d5148a) (w 0x75c519841e81a3 0x7d41a283a3072e 0x18d424787230902 0xa821c5c0d1091a))) (q (q (w 0x24c18c847304aa 0xd24313854909aa 0xff418e83230662 0xe5c309841f0846) (w 0x1c8c0808629079e 0x17540688635091e 0x24c13b42558716 0x39c3138265048e)) (q (w 0x134c36d8309093e 0xd242dd81570522 0x28f420d83f507e6 0xfec4ed83fd0806) (w 0xd14316862b0c06 0x8042a481010c5e 0x271401881e68203 0xc7419186270126))))) (q (q (q (q (w 0xe841cb8101083a 0x1c8c37a87050c52 0x3442468635091e 0x15240f6838b0baa) (w 0x1752068c2550402 0x167a080c0d10f46 0x70c1b8425587a2 0x85c13bc1ad0e36)) (q (w 0x34606881010c6a 0x79a080c391074d 0xd2604782a182d2 0x18da077c00501dd) (w 0x10c2068c5ed01a2 0x21a20d8c1b90362 0x9c46743718126 0xe8e0b788e10717))) (q (q (w 0xcc431383710a91 0x6aa1b8c31d0646 0x225c36343a78082 0x85410b81ed035a) (w 0xab43df440582e2 0x16163c1841e88e7 0x1c6a1d1c0f70745 0x10162f68217080a)) (q (w 0xcc431384a70a91 0x28aa2ddc31d0646 0x2352363c42107f6 0x1e0e0d6871b01ee) (w 0x8040f3808f0a91 0xcb414a486983da 0xf9c2108323065e 0x18ac301863313b6)))) (q (q (q (w 0x18d431b862901a2 0xfec2dd8420852b 0x43c0eb815707ea 0x17b40fa86290e7e) (w 0x16ec21148f18c6e 0x18a447883b9129b 0x23c631b85ed03ea 0xbe4519c2970611)) (q (w 0x189c42a832304da 0xee41d7824d04b6 0x1bd431a86290c56 0x17b431b87a3091a) (w 0x107c1fd8876947b 0x7d44788767147a 0x123c391848d0902 0xf8c2f686370f46))) (q (q (w 0x55c1d386e691e3 0x43c00b81d70ad2 0x12040fa814b029e 0x17b431b87a3091a) (w 0x138c09489e6874f 0x149c201826d038e 0x16ec36684210d8e 0x18d431b862b0c06)) (q (w 0x3c42f68629072a 0x6ac0c689548253 0x54c22d81670346 0x1d9c09483a702aa) (w 0x1c8c14a88f1069a 0x1e8c24684ed091e 0x4a62f6863703ea 0x1e436988890c4d)))))) (q (q (q (q (q (w 0xeb400b88b50ad2 0x112c0a5814f021e 0x17b431b87a3091a 0x189c0428568874f) (w 0x1e44aa82ad0e7a 0x149c09588b48a4f 0x100c13683f709c6 0x16ec0b6842107f6)) (q (w 0xe9c0aa815308b6 0xe5431a862b0c06 0x1e8c247872303ea 0xe9e2f686290c6e) (w 0xf82363c15501f9 0x4a41d386c70fca 0x23c41a687670772 0x13b42478723052a))) (q (q (w 0x18dc0fa87a3091a 0x1c8c14a894d0bda 0x1e8c246848f09da 0x17b4314863703ea) (w 0x96c51986268253 0xee413683b5049a 0x28dc21143a78c56 0xdc41a182f9074e)) (q (w 0x18a431a86370ece 0x1bd439186ef023e 0x1014246848f0926 0xf8c09485d5069a) (w 0x123c391894c874f 0xec438d820f0772 0x18dc1d38813146a 0x175408f85ed0c52)))) (q (q (q (w 0x222c0f243a78252 0x1e1424681ed09da 0xdc41d1871b042e 0x47c2f6862901a2) (w 0x18d44ed81290baa 0xe9c1a886370c66 0x123a202c6291376 0xec410a83b9111a)) (q (w 0xe9c4ed8405146a 0x18dc09485d5023e 0x28ec094c6350bda 0x10161ea862e874f) (w 0x1b1e094859f069a 0x23c23b3c3d70c25 0xe9c31748898d8e 0x8bc0ba8500874f))) (q (q (w 0x39c0a0488b848e 0x26f2445c10f1116 0xf6c3fb80db02ea 0x18b446d888b0762) (w 0x123423481290b3e 0x1754409871b042e 0xe9c2f686c71112 0xe9e094859f0ece)) (q (w 0x123c27687230529 0x17b40fa87a3091a 0x1e1214ac3a70c6e 0x9dc2f6863710d2) (w 0x18a41b886350bda 0x9b41e042778c6e 0x142c0df841d09ca 0x18dc27a84ed092a))))) (q (q (q (q (w 0x9da0dfc5ed072a 0x7fc0df83e902ae 0xf5c30983711412 0x18cc4ed82950baa) (w 0x344094859f074e 0x18d42f686370c52 0x18c41e6862e8253 0x76a13bc129037f)) (q (w 0xfec1cd83f70a4e 0x18a42dd84210846 0xa5631b85ed03ea 0xa542dd81571071) (w 0x1c8c2f686370c52 0x1e8c246848f0902 0x18dc2f681290c62 0x1e445a42958baa))) (q (q (w 0x189c148839b062e 0xc7419183e7083e 0x123c50484ed0e46 0x1e8c31989db091a) (w 0xf3c2cf8613052a 0x3442ea81f507a2 0x18c431a85ed0c52 0x189a14ac6370252)) (q (w 0xa5c1fb8309055a 0xbe41fd83bb0732 0x21a439c84210846 0x18dc31a862b0b76) (w 0x5d41f186290bda 0x123424786f50e46 0x18c42f68783042e 0x95413b82950252)))) (q (q (q (w 0x18c213bc1290c62 0x189a14bc129079a 0x282418e83230f7e 0x17b431a863710d2) (w 0xfa414881570c52 0x18cc14a80d107ce 0x34613b863513b6 0x13d424a8a43042d)) (q (w 0xa5c31785ed01a2 0x3dc0d685a481a3 0x18c4068825484ef 0x260c0e640d18252) (w 0x2042124129930e 0xa5622b84e084ab 0xed214bc4950db9 0xed21b8c3c304ae))) (q (q (w 0x1b4a1d3c3c304b2 0xeee0fa87ff0896 0x121c22bc4350da5 0x149e00b89cc89c3) (w 0xe7e211839f0619 0x167e39187411371 0x10922d2c0e70db5 0xcc422345bb8096)) (q (w 0x83a223c1fb00f6 0xc942d5420f8d02 0x123424087c48c5b 0x1c6e12d89028d8f) (w 0x3a60dc80e90331 0x125e2148497068d 0x167a3b3ca130ad1 0x6923c1c323010a)))))))) (q (q (q (q (q (q (q (w 0x1c2c3c147f792de 0x46c1da470b810a 0x4bc09c83b48f07 0x1a2436881d89073) (w 0x854246844b0902 0x43443a46d1810a 0x21d6020807690d3 0x68a142c24d0509)) (q (w 0x1522444c1850312 0x12543d1488b8de6 0x220e2258882911b 0x2472472c17311c9) (w 0xff42ac48f18646 0xf3c31049038aaa 0x6dc29f494d8ce6 0x11c623881609307))) (q (q (w 0x26e633e83230c89 0x13ec109841b0829 0x26ee35e88ba8837 0x8324edc00f1109) (w 0x28260f381eb0262 0x28ce246844b1175 0x28d610d821f05b5 0x21b2067c0cf08e1)) (q (w 0x1082238c04f0e32 0x8042a347198646 0x19dc08f85b0946f 0x1d522d8c3cf07ae) (w 0x22ea084c7570212 0xf5c30b4a3b9016 0x26ee4dd84ce947b 0x1872494c6bd1251)))) (q (q (q (w 0x2032521c3d707aa 0xc8c4d6480d80fa 0xc8c34c49ad8686 0x1e9c447851c948b) (w 0x1e9c3ec85208a3b 0x284c02485188fb3 0xf3c298488f859e 0x53a524c525148f)) (q (w 0xc944054a4b81e2 0x8c428444f989f2 0x2036192880c9017 0x22ea3b5c76b0cc1) (w 0x19840724a4d8e22 0x271e4e3857a949f 0x15ca528c2ef0945 0x3d44a94a019402))) (q (q (w 0xd6c1ab841094a7 0x295e0f9868694ab 0x2966313804f0b79 0x1074210826d10b5) (w 0x296e36f8a3e90b7 0x19d252ec18701c9 0x99c4ed41138226 0x71c0b389de93b7)) (q (w 0x6dc179841694bf 0x260e4c1855694c3 0x298e2dc81b70c45 0x241648281b713b1) (w 0x1d2532c2f30e71 0xa4c1f6403f807e 0xc8c3204a6782ba 0x21c2164a698cee))))) (q (q (q (q (w 0x20c128830e810f 0x29ae19180fe84a3 0x12fa536c12f01c9 0x1b4c2bd49299252) (w 0x24a43964a6f8bce 0x149417e86228e5b 0x392538c28d1253 0xbf42f24a738c7a)) (q (w 0x29c6538834294eb 0x29de29b82fd0cf9 0x155a53aca750a3d 0xcc43124a798662) (w 0xc8c4c64a7b8a8e 0xc8c53b4a7d8686 0x29e433e4a7194e2 0x29c65388a7c94f3))) (q (q (w 0x19b253ec7110d11 0x19c42c5860914d6 0x242c25b4a6b8c7e 0x242e485840c94ff) (w 0x29c4323899b1359 0x29be5378646935b 0x29c62f380850c8d 0xba2540c22b0609)) (q (w 0x26742eb4a83847a 0x2a1603e85d6933b 0x1ba240bc055102d 0x2a261988a8783f6) (w 0x2a2e41486890a95 0x1e9618c87a50635 0x2a361ea83d714d5 0x223a1a4c2070691)))) (q (q (q (w 0xa444b488f8326 0x21f60b1887c912f 0x972510c1751441 0xd64271425d8312) (w 0x23460ba88d089c7 0xfca14ac3590529 0x5bc0f34a8f869a 0x2a4e09a80e49523)) (q (w 0x762376c07f0dd9 0x75a54ac4bf086e 0x13bc1ce4a978256 0xbcc2ec439d8e82) (w 0x21342a645d58baa 0x6000815e909b 0x57e33b83cd0ce1 0x2a6633983cd0cd9))) (q (q (w 0x2a6e32683d30c2d 0x240a54ec3d30c49 0x2a7e211841f0662 0x2a86211831d11b9) (w 0x18de32a82f30c6d 0x177a551c3230685 0x154a552c5e1079a 0x1902553c551079a)) (q (w 0x1762554c63f079a 0x18fa2d4c5e50b52 0x27bc1da4aab8646 0x76440485aa93df) (w 0xc522d5c4810dea 0x1ec0ec4315854e 0x2252556c1fb1013 0xcac4eb489585da)))))) (q (q (q (q (q (w 0x2abe1e7861c93af 0x286254eca9d0ce1 0x2ac622d89d905e6 0xa44559c31d0d59) (w 0x2ade2ea85e4956b 0x191242bc29110ad 0x5bc4fc4ab9864a 0x2af60b989f89577)) (q (w 0x13ae227836b09d5 0x26f255fc0630e75 0x1f8c3fd487d90fa 0x36c07d4ac182e2) (w 0x3ee53f890b034e 0x5bc0d3c0630ff1 0x26543ac88b28ff3 0x232406181ad0112))) (q (q (w 0x1c62459c065002e 0x6aa485c323108a 0x1f8c4704a7f8062 0x2b0e26583168fc7) (w 0xc64148831d1179 0x17439d48bd8636 0xbcc17e80d10a42 0xb940684ac585da)) (q (w 0x1a42563c2ed05e6 0x5bc0f54ac98d62 0x20aa566c11f1597 0x8ba275c81109d6) (w 0x20461e486971142 0x20ae02f873d135d 0x1cf2380c7011041 0x1bc0e6482180be)))) (q (q (q (w 0x6ac01980f10316 0x5cc1558abd1096 0xf44320418b80c6 0x31423f48a18b42) (w 0x26be507803488ff 0x15d22d0c3d50b41 0xf342fc4abd879a 0xf5431f4acf8bee)) (q (w 0x1f8e0b787e295a3 0x29aa569c2f30c65 0xf541eb862f05e6 0x19aa535c0350ff2) (w 0xe7428483e706de 0x1314263871509da 0xc8c1fe82930686 0x2b560df815f1532))) (q (q (w 0x2b5656a82f3037d 0x268a56bca6b159a 0x57c54c89a38646 0x196c305885a95b3) (w 0x2a6419183fd073a 0x85c247872302be 0xbe41728291159e 0x6b40318ad905da)) (q (w 0x29ac5668ad71576 0x47c1a7887c873b 0x19c243ec17103d6 0xbcc4858a6b87aa) (w 0xd44aa80d107f6 0x7b443e8ac10ff2 0xe761ce817103ce 0xe742d0c5a10c7d))))) (q (q (q (q (w 0x21f45668aa890fb 0xc8c2f3439d873a 0x2b5e0e0821690fb 0xbcc0af8855159d) (w 0x2b761ea85de95b7 0x22342fb4adf806a 0xc8c1a183d5099e 0x2b8e1e9852495c3)) (q (w 0x242a546c2f31519 0x19c41fe8ae583ea 0x17dc2ef866d15cf 0x2b1a574c03507aa) (w 0x34457480630996 0x132e1ce8035151a 0xf542ef8ae10ce1 0xe7406882f3006a))) (q (q (w 0x69e2658173034e 0x1424265c36b0821 0x131426487150d1e 0x179c1fe83230686) (w 0x2a3617985df0bc6 0x18944d88ae50bd5 0x13b43cb83e695cb 0xd0c41984c5010a)) (q (w 0x11343a088f695d3 0x2ba44e380850da6 0xdbe149823106de 0x13141a1832314dd) (w 0x142425a87150d7a 0xf4c572882106de 0x3440d38a8d05e6 0x2b9c2fb48f7873a)))) (q (q (q (w 0x34454682f311ee 0x1b042bb48f7873a 0x18841a18821099e 0x19b433d83d30646) (w 0x3441798a8d11ee 0x1f5a47bc39d034e 0x104420a8367035a 0x1324276868f0faf)) (q (w 0xff41a18ae7898a 0x178c2f38ae98646 0xff45374aeb8bbe 0xf4c572882115ce) (w 0xd0c26786bd00c6 0x17dc287867095db 0xd0c263872315da 0x105a287c06315d6))) (q (q (w 0x100448484310382 0x10040f882148803 0x18442c986670946 0x13bc347848d0fae) (w 0x29bc226844f0896 0x17fc1e98ae51042 0xc7c19083230ce2 0x10060318aeb0a1e)) (q (w 0x143e2fd88550cf5 0x23dc0318aeb0802 0xf82200c39d034e 0x26cc3ebc153078a) (w 0x29d41e681c70bc2 0xff449b49b38bbe 0x57c56789378646 0x20441d9896c95db))))))) (q (q (q (q (q (q (w 0x17d429085eb038e 0x71c4df872a8767 0xbf41d9893714ee 0x24dc33843b3835a) (w 0x2bb41d983d30bee 0x22721d9c1ad06a2 0x293c24781530e46 0xc8c0fa81c70426)) (q (w 0xecc2fd867b0a66 0xdec4d981ad05fa 0xc453f89f901e2 0x10041768ac705d2) (w 0x69c1ce88f700c6 0x25543b8851e8767 0x200c16a440180aa 0x16a420a836b07f6))) (q (q (w 0x1a3c20081a5035a 0xd0c26284c90e2a 0x5cc0c5832301a2 0x10062e785df0bce) (w 0x208426786c10ac5 0xf4c19185eb0686 0x28aa2d4c5f70bfe 0x133c1fd849511ae)) (q (w 0xc8c0fa83431216 0x13ae0e184ea8ee3 0x93428ac5150da5 0xa441e2811b076a) (w 0x71c0e480330e56 0x14dc02a86b50072 0x21448e877709d6 0x1dc431288210af6)))) (q (q (q (w 0x16a406883d315b6 0xecc1ce840102e6 0x1dc433844eb834e 0xecc20085a909d6) (w 0x344179839d034e 0x69e0d383b30316 0xece0aa80f10295 0x52200c1c70349)) (q (w 0x59410580ab11b6 0xcc15f82ae8417 0xc743bb80390416 0x70c29480551162) (w 0xff40fa851b035a 0x190c2eb85ef0c8e 0x18544df80d105e6 0x2b4401a8aa907a6))) (q (q (w 0xd441ce81a70c7e 0xafe1ea8034855f 0xc740d280230415 0x146c458854b035a) (w 0x18540318ae71186 0x7d432183fd07a6 0x82e2f785d70c8e 0x82c4cd88db1021)) (q (w 0x2aa41e989bf0c2a 0x18f41a882af0b42 0x82e1ce81a70c7e 0x6b40e186b50a51) (w 0xa441b582d4855f 0x1c5434783f7082e 0x1a44246849107f6 0x7d40b982af0426))))) (q (q (q (q (w 0x17bc06882f30c8e 0x1682157c5d70c7e 0x69c10582af0316 0xf542cc418b873a) (w 0x69e2fb8acf159a 0x5bc01586b10a35 0x7b40d383171532 0x2a620d3c18b1522)) (q (w 0x69c18e88b107fa 0x69e0af8a9103da 0xff4458831d1585 0x82c1ea866c8417) (w 0x2a440f68a6b006a 0x62c0d38acd006a 0x2a64374815e834f 0x62c55f81be8417))) (q (q (w 0xabe0d382f305da 0xd43fc82f30809 0x69e1578acd034e 0xd4157c3d50bed) (w 0xf5c38d861c873b 0x101601a835107aa 0x26ba275c1f50dd1 0x10160c581a7080a)) (q (w 0xbb41798abf01a1 0xee418e88468b53 0x96c358c3af0632 0x17dc56783d30bd6) (w 0x17ec56285ff07fa 0xc4439477186a2 0xc740d683171007 0x2a940fa820b0a36)))) (q (q (q (w 0x174a105c15f1532 0xb52408c5df07a6 0x124438a868f0996 0xaa406887a3091a) (w 0x1e643e444cb8522 0x28e426984db068e 0xa4426586090cae 0x20440fa86e907fa)) (q (w 0x20440fa86e91396 0xe541fe86b104b6 0xc744228aa08997 0x96c1d783190772) (w 0x19b40fa83d30c42 0x82c1a884cb0bc6 0xac53f44cb8ee2 0xa1c18d83b70292))) (q (q (w 0x19c41e9862504b6 0x1dc41a8820b0996 0x16a40c581a7080a 0xab418b41a78316) (w 0x12da105c18b034e 0x5cc41a83f70592 0x69445b8108880b 0xb241a784b704b6)) (q (w 0x5cc20283f707f2 0xc741a184cf0d7a 0x62c2d4818b0636 0x1ac6557866a8997) (w 0x69c10582ad0995 0x9c172418b8316 0x2b540d689f8834f 0x62c0168aa915b2)))))) (q (q (q (q (q (w 0x9c0178ac68417 0x82e0c5820b0997 0x1dc62ff83310a85 0x2a9c1fe87590b4d) (w 0x2a640af8aa5159e 0x82c2d4809b0122 0xa040a6420b8316 0xbc51383b705d6)) (q (w 0x1fe408f86f9004e 0x1f2614989a68f33 0x18fc33680ff0c5d 0xf541eb858b0c12) (w 0xc3454f86468c5f 0x117c12683b903da 0xd408f83b70762 0x131c37a87230c5e))) (q (q (w 0x23c4ca8343098a 0x18ca317c35100f2 0x189c04785ed1116 0x1e64317863705e6) (w 0x189e0c583510416 0x189a317c2f30dd1 0x143a313c18b0136 0x1e664ca88330526)) (q (w 0x1f262fd87c90bfd 0xdbc16a86c10969 0x15ec1e9829315ca 0x1f2442a86710cf6) (w 0x1e454687990112 0x7d4564436f81a2 0x190c32385d707fa 0xb41b787998bde)))) (q (q (q (w 0xdbe0c58627004e 0x17dc2fd8ae90bfd 0x211642a8aea8f93 0x105c19081f11211) (w 0x123448e8887082a 0x113c22585370d1e 0x3c40728a6f038e 0x6940d5857b035a)) (q (w 0xf5401a89bf1166 0x19a4308867b0bce 0xd443e488450ce2 0xdbc120802d0416) (w 0x62c313802f004e 0x62c01680270f32 0xdbe0c584cb0c4e 0x17fc2a18771150d))) (q (q (w 0x169a265c5cf0bf6 0x2acc45845a78402 0x15041e987590a8e 0x240a2d3c5a70aa2) (w 0x76a2d3c5a710b2 0xc7408783430d4a 0x189412d86ad076e 0x19c42f383d30eb2)) (q (w 0xbc04884cb0b4e 0xdbc2d4835100f2 0x82e0c5820b0c4e 0x1ac41e683d30c3d) (w 0x132e55e857286df 0x62c01680270fed 0xfe22d3c34f0416 0x29aa2d4c02d005e))))) (q (q (w 0x2b1c2d08adf15c2 0xbc01387e3006a 0xe4c3eb45a18316 0x12dc078822713ce) (w 0x6940d583f7031a 0xb4013802f0b52 0x169c0c585a10c4f 0x3ec52145a18416)) (q (w 0x9c01783f7006a 0x82c2d3818b005a 0x82c2d386270b42 0xf542d740fb8316) (w 0x20ac0c5c0fb0cde 0x20b81f6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602537183590800769030),(3,103375185313602399407587406),(26,1425454),(31,65289853400915678606860438),(67,122407096840672632358789126),(80,37783396497493888617611320),(87,238046348001302),(103,34456821090472030252384262),(104,1753174),(107,14905419600110310195234),(116,11437526291494759424041),(119,10847144907794660253719),(124,1040455772025569454),(125,126456119107681),(127,19109721485375914416294164928947306530),(128,127008761045161),(132,133604488495134),(137,1053944579064004651),(138,10994736874783114616842),(139,10994736881380184383498),(148,842274846889296024),(172,11585118260682304167978),(175,15705358460),(176,1378164162030895155),(190,14020966716625669070901),(191,63140865398124028221031242144504447042),(197,126456119541857),(211,118761685926043),(216,123617129618052973334986786),(222,1441220608355999797),(223,128658297241686),(226,2028399433919380983149711151349784),(261,1035928530280726625),(263,2398346976348290105366),(273,1805998431794724930),(278,129207985979598),(281,117657945710681),(282,127008023109787),(288,1035946125889749142),(289,70730646931632093518160014),(290,8412710711340798935190),(291,127008761258150),(293,127008090218697),(295,19194404895),(296,12765628834200420605963),(297,12175328513094859710474),(298,117570471193471488694116358),(302,103916131229846),(303,1053962723422486682),(304,579425459663930110099156361358),(312,1026942225639629000),(315,1040432130981044275),(322,113812742193227),(330,32947139636544433371283490),(331,1950127362490720312),(332,1522279352254496851),(336,103366643851418),(343,15435563055),(346,3514715),(351,1425511),(353,10201276503),(354,121510465020054),(358,4464634531777360658457),(361,1418702609883824188),(366,977399330801049742),(369,8412683686993852940441),(376,13825720350),(385,14564114486),(394,1094495670428688586),(409,247617025508246573941046919196),(411,1026942225773822109),(413,14832844956),(414,396364600662286361),(419,194620672491619),(420,12550840477),(421,197919139815464),(423,15705358563),(424,16242229475),(425,16242262243),(439,15705358542),(440,129206509478058),(445,15637995687),(453,1058448728716075159),(454,197919140266024),(457,128108541313192),(462,15436464192),(463,7708172341677700124820318760296474),(465,1058472918575931567),(467,129207314784426),(469,4464634531228745654297),(473,100617059385513),(477,562999985562935327),(480,1639370194860736556),(483,127557107581101),(484,14430150809),(485,130307833036972),(492,1819512530419695662),(512,824258249557745814),(514,1094496219580260511),(515,36272091640008665385680948),(516,307044495029306091031446962228),(518,16443408564),(525,1020159311048953521966351392824),(530,1751936541212622854),(531,13651153631026661179442),(532,14315123789751604543522),(533,282280554242613596177798856738),(534,1823994135250550790),(535,1842008533760032774),(536,15089887040847405711394),(537,3449143),(538,3514655),(539,3547451),(540,37782916774058281973399612),(544,3449113),(545,3547417),(546,1878051626175143962),(547,4612122900030191558685),(548,3547421),(549,3383583),(552,23018872888),(553,2842945),(554,101167351988383),(555,235851351547935),(556,1769969634775760962),(557,963869287847886934),(558,1765469334891249710),(559,12617998506),(561,2150183021712667094620374800023562),(563,3350827),(564,3383599),(565,113812742463647),(566,3186995),(567,129207314800733),(568,3209985700644520189978),(569,133605428519099),(570,1040450275608510671),(572,3121473),(574,3547447),(575,824246153520562329),(576,3383611),(577,3416379),(578,544759813427198308464242081834),(580,13872496542762679066649),(581,16443482301),(586,3547457),(587,262474119626695491017844785186),(588,30226244885679970417983494),(589,3187015),(590,1044962122311065775),(591,1824012830304206914),(592,11585118278274758623261),(593,1837523629186318402),(594,1418702609883955260),(595,133605428519069),(596,3187019),(597,3187027),(598,11437373169657520209951),(600,23287029786),(601,3514711),(603,16443408569),(604,1441187618846343197),(605,133605831114962),(606,252231819058208793),(608,21542199318),(609,2454431560583041301546289728946210),(613,128658296782878),(614,1053945129088696474),(616,117580653989884650916036686),(619,3383655),(620,12215115830),(623,3383659),(624,173179188764703),(625,4021867635813772705836),(627,119861063303371),(628,100067437764751),(629,309521584070576447957808717883),(630,3383667),(631,3416435),(632,3039519),(635,12618090910408166268950),(636,29319808829440772280672285),(639,100616455323807),(640,133605831123122),(643,391843957598208031),(644,12618090910408166268998),(646,14564376781),(647,8928737595365364793403),(648,1589839395187032124),(650,3357676757270472679450),(653,37783396492985339442855992),(654,100065759207481),(659,1058466322848276639),(686,133603280773274),(706,4612208495362153349176),(714,8670987648019868508330),(715,133603280773277),(718,100616052662426),(719,1032515441575152628765896966170),(721,27808651491857247890653210),(722,11437733493362508881970),(724,16309305499),(725,8377239354492949303023205873852442),(728,102815813828687),(733,117570471175457090184601610),(746,963872582959571002),(790,12765583798204147130397),(791,37783396492990289057341500),(795,117656066662489),(831,2629919),(832,176473696845846),(833,126454038577241),(834,4612122915974116999197),(835,19260776508),(836,1288079525166702614),(837,29058670648),(838,19260776504),(839,3449209),(840,4464634531777360658488),(841,837722313356206107),(842,1094503917638443206),(843,1026940026482163865),(844,34760196396652087829258262),(845,4464634536726975152184),(846,2892063),(847,23689682966),(848,3088695),(849,4612172457769041363003),(851,25300574264),(852,544999332492353592),(853,207262304403512),(854,1058466873409683663),(855,13893189703),(857,127008023109834),(858,133603012305049),(859,8966158066798841749654),(860,309521584070549424160954171448),(861,129206509478030),(862,3547423),(863,29058392090),(864,238050374803487),(865,129758144512043),(866,1058448728514674830),(867,11843327642267988451354),(868,10551947485560669921311),(869,13892698183),(870,4464548965583463874585),(871,1035927981598785678),(872,55617339620467223978008607),(873,157236270161951),(874,120960977617055),(875,1040440377856114857),(876,968374535870169230),(877,11437526296992653131814),(878,1441220604597854264),(879,123617277192009961460531234),(880,157233854013465),(881,2629947),(882,4611978784842518511658),(883,35738154688534),(884,37783396492990289057349692),(885,932341340871843994),(886,3579078226249758760989),(887,3514721),(888,2892097),(889,4612231017210325770269),(890,3383643),(891,3579082731499056414794),(892,8670987648019868377263),(893,2580767),(894,86322065391674),(895,37783211917454912755327005),(896,62567150454755190760529942),(897,716150962276384814),(898,3383607),(899,2629943),(900,292764214899187734),(901,8458542304514273450104985848602655),(902,2810167),(903,3449175),(904,2810143),(905,1292581477405999126),(906,3383639),(907,3088727),(908,14020088509750865256508),(909,8670987648569691291822),(910,1040432131183337622),(911,117659958714422),(912,2892119),(913,3416445),(914,12214599737),(915,932341891634380959),(916,1747451636638908482),(917,98967590600828),(918,4612167953620597465117),(919,103366643802285),(920,1040449725315334227),(921,87971601793177),(922,102815075917977),(923,16309330098),(924,436899747295928380),(925,120411020517526),(926,932341340804694166),(927,1094504467595583658),(928,3416411),(929,2842967),(930,1094503917571162290),(931,2066283061724846440470),(932,127008023109774),(933,127006881996969),(934,113812742455454),(935,396364600662286358),(936,1044962120432017583),(937,1040432130981970062),(938,126457662914590),(939,128656686170142),(940,85766269542459),(941,8929061886975671803965),(942,13825916982),(943,1053928081825734717),(944,13824950319),(945,13825851456),(946,35737886253078),(947,7896026205551489368087),(948,981870487116439579),(949,15369650290),(950,102816686727318),(951,102816686727321),(952,85768417288256),(953,15704260655),(954,15704899680),(955,14631010397),(956,129206173802669),(957,20871389240),(958,3039553),(959,716158662750707862),(960,968361341596418201),(961,1062978718233125037),(962,4612208486566060326968),(963,4612208486566060294173),(964,14362542169),(965,102816753819802),(966,37783396497499936803749944),(967,2398346977999235465242),(968,32040297801471359153422342),(969,1693481561117065272),(970,87421510336535),(971,86869271273502),(973,1400686012351053880),(974,128649974456375),(975,4464580488031405129753),(976,128655344148651),(977,175930249584699),(978,986400482137440410),(979,83567246254135),(980,1445688469694529562),(981,21476384833),(982,3121467),(983,14020088509751603503133),(984,175929981149239),(985,1589837195895308344),(986,96216797241383),(987,711635265403674654),(988,120410953302203),(989,118211393175753),(990,4464359791307088150553),(991,120960977617083),(992,103915594293390),(993,96218677321870),(994,11585073225236054728730),(995,127007486189710),(997,927808051544481870),(998,87421577265242),(999,1058466323049865370),(1000,1693481561116835896),(1001,1040455769877454919),(1002,1396207697464320022),(1004,10201014327),(1005,128656686366774),(1006,972895730905194646),(1007,134702590918808),(1008,1094495120404332698),(1010,128108541165735),(1011,702630265642000443),(1012,103367622207080622914215958),(1013,113813010899103),(1014,118211594494102),(1015,113261911916591),(1016,120410952949902),(1017,12416557208),(1018,13872496542762007986201),(1019,1094498966547349654),(1020,1035946124346056878),(1021,1094477526070509718),(1022,1094477526070542490),(1023,27649384508),(1024,1094495120471548054),(1025,14161477815),(1026,1094498968963555482),(1027,129207314800838),(1028,11584825526706189361181),(1029,12618469225971206258775),(1030,3579078226246335963158),(1031,120410617782426),(1032,126457663143994),(1033,133605830910135),(1034,124807925784691),(1035,101167352160409),(1036,133603213525146),(1037,127000640020519),(1038,1441220604597829661),(1039,986391685037965471),(1040,932345739924988058),(1041,157788039290905),(1042,414381198463459354),(1043,134702725243050),(1044,1288061931101593622),(1046,1040449725517127830),(1047,12765709902292852490266),(1048,129208187371693),(1049,3579082731499056414746),(1050,133603012305055),(1051,1099011914909311159),(1052,129206173704365),(1053,100615380738099),(1054,238048629981240),(1055,396364601467592726),(1056,3247018808627060531226),(1057,127008761110697),(1060,4612208495364301086808),(1061,133605160050871),(1062,386275075653531635507761176635),(1063,12618009843415447429145),(1064,118761685926067),(1065,1625854446699905090),(1066,4612122917624928018491),(1067,950326047667380249),(1068,563003285641371677),(1069,940872213068874027727917318210),(1070,1855551773738893404),(1071,123615100291544634567647238),(1072,215511326310440),(1073,13651113095330674655303),(1074,133605831155925),(1075,4464580488581832212536),(1076,1040455771153162409),(1077,23689682970),(1078,1288077325875011610),(1079,824256049930616982),(1080,1589819052812550166),(1082,972878684850651159),(1083,16376553698),(1084,10671595673),(1085,8560329705974331457736),(1086,837722863246729274),(1087,122407096840658888262115334),(1088,12765561280205473407007),(1089,157788307726395),(1090,32040223946947669793529866),(1091,1441218405574606873),(1092,103916131229862),(1094,238052656554043),(1095,711652309847171095),(1096,120410079993883),(1097,1288114711418036255),(1098,118207567044691),(1099,12617998487),(1100,972895731106177177),(1101,1058449279075868826),(1103,118761685827735),(1104,128657491607642),(1105,127008761372873),(1106,1094503917571219669),(1107,1094503917571203273),(1108,8966176092744169717970),(1109,1089954680358510679),(1110,846853145309220565352855535686),(1111,129207784661197),(1112,4612208489316651565116),(1114,562985691508981786),(1115,19194372127),(1116,133605361270971),(1117,157236001693727),(1118,66196141802114400809312278),(1119,3579082729848245280797),(1120,16443408573),(1121,1585335794821431325),(1122,7748434238013682426006),(1123,129207382008015),(1124,932346290217803935),(1125,777500098112323837167787278395),(1126,1540347076943732806),(1127,1058448728716075162),(1128,1099011915446182062),(1129,14020088512500852293692),(1130,1094477526137757862),(1132,21476352065),(1133,129207784562893),(1134,14765744330),(1135,120960977617053),(1136,102816619479190),(1137,4612122918174683832379),(1138,133605831172279),(1139,175926223003677),(1140,23689961528),(1141,1288059732078313497),(1142,1094478076094898330),(1143,851283146058317978),(1144,4612122917624927969311),(1145,129206509478086),(1146,1094503917571096746),(1148,102816485294234),(1149,1044962122311327951),(1150,14020088505352482938909),(1151,14020088509751536091179),(1152,1040451924875927757),(1153,1089956879851757596),(1154,6715425585332478287929),(1155,227052842377241),(1157,4612208489316584456252),(1158,1094503367748239538),(1159,8412701696994047139994),(1160,13651153631026661310546),(1161,6789113473638415384724),(1162,127008090284239),(1163,127007486197961),(1164,1058472920723677391),(1165,96218878656654),(1167,133605160050838),(1168,120407194804366),(1169,8634116677871190270156),(1170,1053944579131490446),(1171,1040428282691272873),(1172,927825092632322126),(1173,113813010890910),(1174,5829873757557927419934),(1175,571996609764109550677930729494),(1176,69823878784448976383066262),(1177,292766414190911514),(1178,103915862720668),(1180,1035948325248549014),(1181,1094498968963571890),(1182,1040432681274695830),(1183,118210050654367),(1184,1040455773166624934),(1185,8523413693780991590574),(1186,111829918476942290041921591),(1187,11437499272096421175334),(1188,125908511481958),(1189,1044962121573064870),(1190,133056612122738),(1191,118210788769881),(1192,120410684514446),(1193,12349530278),(1194,16376553623),(1195,9039449580055466311736),(1196,129207784546474),(1197,12617969311018801094687),(1198,702630267789516861),(1199,7600896314770914394139),(1200,1058472916629209118),(1201,120407261962393),(1202,113262180704314),(1203,810742502202261534),(1204,8412557569709665771688),(1205,6899893027719043416128),(1206,98967590600768),(1207,133605830893746),(1208,647232),(1209,102815008759950),(1210,13825220672),(1211,1687616),(1212,64987511270063823201181838),(1213,120410080772283),(1214,1040455773099507878),(1215,115459191160925),(1216,1094503917638443174),(1217,819740898450939932),(1218,134156727582907),(1219,101716571013289),(1220,8080642281020750913695),(1221,13825949754),(1222,13825441889),(1223,133054732320865),(1224,12482895930),(1225,842269349196808334),(1226,119857237205085),(1227,87421577068602),(1228,702645111263797276),(1229,981868288160776281),(1230,981886983817895994),(1231,1094501167718318230),(1232,16242032754),(1233,37783396492990288990240824),(1234,1687676),(1236,116011027480730),(1237,927837191421509782),(1238,1585386929427513441),(1240,1089984367642452046),(1242,103366643630231),(1243,1058470170803527855),(1244,119854821285981),(1245,194069641224223),(1246,133605830852786),(1247,129207784300717),(1248,1053944579802652841),(1249,1445706061947576346),(1250,990912328639144093),(1251,981871586695684126),(1252,1094503917571219657),(1254,129207314800782),(1255,100616052662429),(1256,133602945056927),(1257,1040432130981437511),(1258,8707921672960638042284),(1259,114852565094406981922807837),(1260,98967590600824),(1261,3911160149773885464603),(1262,1058442681200779430),(1263,968375087236792473),(1264,1094498966815842487),(1265,13651113095330339184727),(1266,1089970077414260853),(1267,124806650757288),(1268,8412557571359201657000),(1269,981870489063325789),(1270,819723859510845494),(1271,8707921662516351344815),(1272,129205234262191),(1273,1099011914909573335),(1274,1094478076094898346),(1275,102816283967639),(1276,118209849516210),(1277,1040432681274720431),(1278,120406858768467),(1279,69823878640316744065187990),(1280,711631420401696798),(1281,8523364137141049614495),(1282,11437499272096421175318),(1283,8375664084311025746090),(1284,842272098311438490),(1285,1053941280395296874),(1286,927840490828922958),(1287,15705358383),(1288,981870484633411611),(1289,963870386016215063),(1290,711654509138894875),(1291,6862891406993494630427),(1292,98967590600800),(1293,1035926881885814886),(1294,8966144560948835467414),(1295,11437373169657520111647),(1296,1094503916765667511),(1297,391848905400434713),(1298,1441187618913443865),(1299,129207784317098),(1300,777516413555760094553181634604),(1301,134156727550135),(1302,15705161775),(1303,1099011913835569335),(1304,14497276083),(1305,176477455179807),(1306,188022327369750),(1307,7600761188634916823101),(1308,14942425704640249831490),(1309,3579082729849721643039),(1310,13825212463),(1311,15053106169082507141186),(1312,127005942538415),(1313,15436726319),(1314,37783175050993312446734358),(1315,128653061644312),(1316,128656686120984),(1317,824255500577480846),(1318,188572083085343),(1319,1089970077414260850),(1320,123314123386405015691821122),(1321,127005942538409),(1322,206716307021912),(1323,157784281145373),(1324,8043744286519219970071),(1325,2535548817784198396374167327146018),(1326,1103507265045233832),(1327,1094492919233421465),(1328,113643491624268673533354039),(1329,927841584031473721),(1330,4464548965584940310588),(1331,111829881506892948957519927),(1332,1053962166686457949),(1333,15436054575),(1334,1026919682966642856),(1335,1288149352678932604),(1336,981886981669904411),(1337,981883686357368922),(1338,837753100084912186),(1339,83571206004825),(1340,85769960824925),(1341,927827291655610446),(1342,1544784703926820886),(1343,116010759012502),(1344,119310770569368),(1345,1040450275608486038),(1346,8043618117555973234715),(1348,37783396492990288788676637),(1349,10552519480646496935958),(1351,1099011915513651410),(1352,103366643867802),(1353,1067478468093370536),(1354,1562782060006227994),(1355,11585046203638290464813),(1356,133056612319346),(1357,15436726368),(1358,15436726396),(1361,1585335794821455960),(1362,128658297012282),(1363,128658296766492),(1364,128658297274458),(1365,8486484127351483146333),(1366,11585118260681968443421),(1368,963869287847886937),(1370,1058466322847604819),(1371,117660227149882),(1372,981850695974756381),(1373,118210050850999),(1376,8966153550553756844182),(1379,945838393240854617),(1381,102816619511962),(1382,1058448729051619482),(1383,15705358400),(1385,8929187968523784953945),(1387,175929981149225),(1390,126456319918127),(1393,113259899052056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d22d0c3d50cdd 0x7d438545a7879a 0x18c50e45af8906 0x19a656685a68c4f) (w 0x115c24987a30cf9 0x19bc33485e508af 0x62c2fe820b0af2 0x7620c5c0fb0c8a)) (q (w 0x124c24382131076 0x121e03189388417 0xf9a334c2a90f7d 0x1e43e246a58efa) (w 0x1d9e44787668d63 0x1e661fd81ed0d21 0x1b523e4c061123d 0xff43c247d7855a))) (q (q (w 0xfec3c247e38402 0x1e4611087909057 0xc2a3ecc7d90b69 0x7d4366483b810a) (w 0x1fc0fd85a2908b 0x21ce0dd892e908f 0x1a0651280430d01 0x222e2f583cf0bf1)) (q (w 0x223e32083cf0c29 0x16bc44ec48f0f45 0x17ac1e985f68b5f 0x235e14686549167) (w 0x67247bc1b70db9 0x1c2a484c1b901d6 0x2234267470b8906 0x24de28e8216923b)))) (q (q (q (w 0x24e630b83cf0c9d 0x15ea2d5c07f0b55 0x28dc312492d925a 0x174c1e785e0934f) (w 0x79c0b58968935f 0x5d4266416b83d2 0x26ce04788ec92d3 0xd24e5c3d50c99)) (q (w 0x10c3b24a3787ae 0x133c24a87b0950f 0x2a7e3b28566951b 0x19d24d8c9b10c45) (w 0x19da550c623079e 0x1282557c625079e 0x234a4ebc9d70f5a 0x20923d6c1d90f5a))) (q (q (w 0x18c0d5482584fa 0x6b40ab878e9567 0x1e3e07b893d0356 0x157a057c0af097d) (w 0x211a3b3ca130ece 0x1af405b48478656 0x2af603f85a29427 0xb6a48fc057123d)) (q (w 0x1f940a547118e22 0x2cc3448a168fcb 0x2afe1918642942f 0x1b72561c1b5150d) (w 0x2d2562c6d30cfe 0x239e4738ac98cfe 0x1d92568c2670611 0x1ec05a4ad5835a))))) (q (q (q (q (w 0xace159849895b3 0x1a1224cc2a91059 0x71c5274adb835a 0x141435e86e095bf) (w 0x10cc50f4ae1882a 0xbdc2fe4ae5889e 0x2ba6191830895cf 0xb62575c4f70bdd)) (q (w 0xac12f46cb8d96 0x5241444aed8136 0x2bc607d85fc95df 0x1fa41fe87170fe9) (w 0x12bc3a083088e2f 0x2bce07b83868fd3 0xd257aca4d05b5 0x46c48d4af782aa))) (q (q (w 0x5742834af981ca 0x148402485b48a0f 0x4b409581da95f7 0x1f6628e87d895fb) (w 0x145257fc49d0069 0xa4c1854515810a 0x2a2c50b85d69603 0x14ac3b48680942f)) (q (w 0x193a545c5f10b7e 0x1c1c50f4b03879a 0x2c1e08d80e4960b 0x1f42584ca630bd5) (w 0x1d9c3b247d18376 0x3f607e814a9617 0xc320bcc1790855 0x55c2d2442b864a)))) (q (q (q (w 0x13a627482888b4b 0x2c3621183990619 0x2c3e104820701c9 0xed2588c0b70abd) (w 0x23f40ed83b9021e 0xa44674b1383f6 0x10ae03f842a962b 0xcf258bc28f0e51)) (q (w 0x1044144b1985ee 0x168e0fa85a29637 0x1fa628482930fd1 0x2c7633b832b0aa5) (w 0x2c7e2f281b70b9d 0x2c862e488bb0aed 0xf3401a88cf0c9d 0x23fc0eb4b2387aa))) (q (q (w 0x249a47fc4830e46 0x1c345024b2582aa 0x2c9e024870d85b2 0x2ca650287070db9) (w 0x852595c259121d 0x5c5904ac99592 0x53408286c4965b 0x1dec36d4b2f823e)) (q (w 0x71c539477b836e 0x58c0d24b318392 0x13c57a4b33838e 0x2cd60a980e495eb) (w 0x58e0b183b30296 0x11e610a84790e31 0x17ec575caeb0bd9 0x2ce64e3856c966f)))))) (q (q (q (q (q (w 0xec24aec95d0be1 0x1e2c0724b3b823e 0x12416c4b3d820e 0x3025a0c2f5167f) (w 0x2d0e00b86eb004e 0x179a5a2c0f511c1 0x5240f54a45948a 0x20ec1f28718968f)) (q (w 0x120c3a0872303b2 0xc8c3698085089a 0x151c10489b29077 0x6b40e4868513ce) (w 0xf4401a4b498bd6 0x2d2446a80f71697 0x5c44de834d0c3e 0x188c30982f30c4a))) (q (q (w 0x2d2c30f4b4d8c2e 0x204c46a834d01ee 0x185c07d8b4d038e 0x8c44664b4d8c46) (w 0x1b5c38a8a2f119b 0x1a44506848d07f6 0x7b41048207110e 0x151c0b880fb1366)) (q (w 0x2d3429281c30d0a 0x188c30b861305e6 0x2712443c5eb0c4a 0xc741918615054e) (w 0x151c4d981ed0d9a 0x17ac17e81c30d0a 0x2d241be894e938b 0x277c02e89bd0356)))) (q (q (q (w 0x3ec4e2852514be 0x185c3128623110e 0x167c247488782e2 0x1e43228a790426) (w 0x2b34510820903da 0x2b041a789e70e5e 0x6b44f081c70392 0x17f40b886b500aa)) (q (w 0x1e1c2ab494f8cfa 0x234404783fb14f2 0x278438e834d099a 0x5c435a8055035a) (w 0x253c4e2c67d0bfa 0x212c068878905e6 0x1a6c4e249df85da 0x6b41fd818d039a))) (q (q (w 0x6944ca8a2f01ea 0x26c047802f0356 0x148252fc171004e 0x1544aa81ad12ae) (w 0x5c407b871d11aa 0x204a4abc8ed03da 0x255c2668813869a 0x18c175495782e2)) (q (w 0x14d25a4c23d0556 0x277c52f8957138a 0x3ec4a7853492af 0x20ac517494f92ae) (w 0x7b404d802f0eee 0x6b439788cf0412 0x2ccc1a7810701ca 0x1fdc0d581a51582))))) (q (q (q (q (w 0x17c402a81710e6e 0x41e4a7852b0caa 0xfec2a687770f0d 0x1334468808f0136) (w 0x1fdc0d2834d035a 0x14ac08380550e3a 0x5c44a785f10caa 0x1fcc0c68a18820f)) (q (w 0x6945608a2f01ea 0x5c4013802f0356 0x25a440989ca8e5f 0x225a397c0350e5e) (w 0x1c743c489550f32 0x70c03381711692 0x9c59147998ca6 0xd3c08f81289027))) (q (q (w 0x193440987f7034a 0x19c0b8872f0f32 0x6aa094c1070be2 0x1cbe4aa8a2b167a) (w 0x4c40f6869107f6 0x70c52f87fd11da 0x1e660b8873705fa 0x1ff409881710e5d)) (q (w 0x11cc322472f91da 0x204e1fd848b1216 0x297c47681ed0e5e 0x1e6433e81710e6e) (w 0x11cc48585ee8f33 0x1cbc0f683fb0916 0x1e642ff8a5f11da 0x5c439b8b490f12)))) (q (q (q (w 0x1e66094810700ce 0x1cba409c1ed1025 0x692397ca2f005e 0x26cc44b855715b6) (w 0x1e22409c1711026 0x1cbc40982ed1096 0x3ec33e81710e6e 0x19c094879915e2)) (q (w 0x1b9a083c887020e 0xbcc1a14129809e 0x1cbe027876482e3 0x2a4a3ccc8970185) (w 0x23a41a1481386c2 0x205e0e388169057 0x982231c0cd08c5 0x87c1594261802e))) (q (q (w 0x221e08f814c8567 0xf2a4a7c1b70ec9 0x4341c249578276 0x1dfe046877e9367) (w 0x1a6a4e2c3fb0d35 0x1edc2af49cb85e6 0x277e37881708f6f 0x28ae2b1856d0426)) (q (w 0x1b6a52fc29115e9 0x25c50e4a938e0e 0x2b6e0dd869a9583 0x1532591c07903b5) (w 0x28445424b3380fe 0xc6437e8540950b 0x1bf6183831d0662 0xc2a3d9c7b31545))))))) (q (q (q (q (q (q (w 0x10c2de44b18962 0x12242e64b4d8a52 0x2d3e32a867d0a6e 0x2d4628f81c30bc9) (w 0x174a5a9c4350dc1 0x2d562b38615010a 0x2d5e155817507f1 0x15e2082c10510dd)) (q (w 0x2c7c2d9486f8f6e 0x2d66163840c963f 0x179a5adc3230c49 0x2d763ac85410402) (w 0x2cd25adcb5b0c29 0xf4c3374b3582aa 0x7d43514b5f8c46 0xc8c46385ee8d47))) (q (q (w 0x99c4424b61863a 0x2216096829484cf 0xafa5b1c0890191 0xeda5b2c257136e) (w 0xc5a409c3af1026 0x230a19ac08d066a 0x17b417a8b410e42 0x17fc23582310fe2)) (q (w 0xcd42a147f1802e 0xa8c2f885210fe2 0x8bc3e38ace866b 0x20842da8335101e) (w 0x17d404b89210f9e 0x5c4a84335802e 0xc8c2ff4335866a 0x1fc60ab871c8f8f)))) (q (q (q (w 0x178c2ec80ff0bad 0x15ca410c57f0ba2 0xc5a4a8c5c5009e 0x2d9e15382e5004e) (w 0x15e25b4ca3f0685 0x27d25b5c5190386 0x9bc1994125824a 0xaac5a4890c8667)) (q (w 0x1abc16d490d82e6 0x275e0ae89d68d5f 0xc325b6c2930755 0x2dbe03f821508a6) (w 0x17e42e387b10ce9 0x1f450a854096e3 0xc2a508ca110bae 0x1d6c10a40af815e))) (q (q (w 0x17f45128534942b 0x282e1e78a0a944b 0x26ce07a89b311a9 0x2dce2bc82f70a31) (w 0xb625bac1c30a85 0x2dde227870f04fe 0x1c7228bcb750a2d 0x16a25bac173004e)) (q (w 0x1ea425c4b79869a 0xbfc17247a983e6 0x219442842ff853a 0x2a8a14ec29d0a02) (w 0x4ec50c48518de2 0x11c42b64a198312 0xf741da4b7b8b7e 0xff457043b584b6))))) (q (q (q (q (w 0x16d42fe82fd0bfe 0x1a5a1eec5210fb2 0x2b86541823d11e6 0x2dc1ba8195082d) (w 0x132435e84d70d1e 0xd0c1c484cf098a 0x27bc3f583e10ac6 0x236c1a283d5006a)) (q (w 0x17fc2da823116c2 0x95c2fe8af10506 0x17dc17686970786 0x6562f585f515c2) (w 0x20b2169c2d303b5 0xdd61ce89ab1352 0xdd61ba873d12ed 0xf0e39e811f1115))) (q (q (w 0x250c1a983ad0d65 0xd41ea85f71356 0xdd61f183750786 0x17ac15680970f9d) (w 0x5d446743c392e2 0x25c63e788b289af 0x26a61b282ad0122 0xd944b8c2ad12e1)) (q (w 0x17c40b885fc93df 0xc7456c844b098a 0x26c2e7801b0d5a 0x26a42a189ef055a) (w 0x25b24d4c3c30ac6 0x7c0c380f3137e 0x1f3c54783f912fa 0x17dc1a682ad16f2)))) (q (q (q (w 0x7e1e182cf1352 0x24ec0148b791439 0x7c2f685f5069a 0x22c2167c971030f) (w 0xc742f885ff03f6 0x9041fd82ed0d5a 0x9c2e783f71002 0x2442a1809b005a)) (q (w 0x7c2f682a7059e 0xbf434d401f830e 0x18426b8018830f 0x17c424485fc859f) (w 0x113c34783fb0a42 0x17bc2e780850166 0x16d41678563003e 0x15c014806307ee))) (q (q (w 0xb3e155804100c2 0xbb42f887c70685 0x112c26282e50787 0x17bc04282ab0166) (w 0xc123e3c5cf003e 0x5cc01983f70596 0x14843e380430b6a 0x904175823705ca)) (q (w 0x17c2165c2ab059e 0x9ec17282cb032a 0x65615582cf0482 0x6542b180170739) (w 0x65615582cf0482 0x17dc0ca84d7057d 0x112c26283c2832b 0xb9400b8563016a)))))) (q (q (q (q (q (w 0xbc0138079133e 0xafc00f85ef032a 0xff44a241958bee 0x22944e4822e8597) (w 0xa8c19b88de859f 0xf0e17985fc873b 0x1f1e2f782930a29 0x13d2458c3d10bf1)) (q (w 0xbcc42848df8d16 0x278c3154945842e 0xd6c1aa863b0cbe 0x25c617982d48c57) (w 0x6a40d5810d13d1 0x6b456249a986be 0x1b7433f86889393 0xb3611982cc8cff))) (q (q (w 0xd424f1c09b1595 0x9c3e749e9968a 0xf82565c02b13df 0x24d444d427584ea) (w 0xc644ca4935919e 0xf3c2a34b45863a 0xf7e1ef838096c3 0x16a415688050975)) (q (w 0x6b4401898296fb 0x155c4e5854c96ff 0xfd41fd82ab0a92 0x1ddc2a18b7f0062) (w 0x2d744854b8196fa 0x15242a6854305e6 0x5b42ac840d053a 0xfcc1fc83fb02ea)))) (q (q (q (w 0x155c5be854b1702 0x23a64748aa287e7 0x2e0618e88dd0eed 0x6b428b86b51305) (w 0x247c06846b58aae 0x155c17682f31332 0xaac35b82ea923f 0x15241fd89ca8d6f)) (q (w 0xac031895512fe 0x1ad40b9871d16ea 0x150c2a6855701f6 0x15241e8853c8a93) (w 0x155c07d834d0aa6 0x2d7229ec54d07e6 0x1a4418e877708e6 0xbc1fb83fb0d36))) (q (q (w 0x260c2a68557123e 0x154a2a4c5430a7a 0xf4c2a343a5874a 0x2e0e48f854c8d6b) (w 0x2d1412683ad0749 0x137c37783430832 0x84c348848d0926 0x7ac0f3810f03da)) (q (w 0x15341f983450aae 0x150c29e89830ab2 0xd0c1568776874b 0x150436e84930dde) (w 0x15642a68b83074a 0x15242a1853d1306 0xfec48f869a874b 0x15241d283f712fe))))) (q (q (q (q (w 0x14f44c1854d0aae 0xb44bf43a58a86 0x20ac1f983a507e2 0x1c5424a841a874b) (w 0xe942a643f1896a 0x247c2a1853d1306 0x79c5ae43a58a9a 0x150c5bf878503da)) (q (w 0x155c2ac89030eee 0x28c41d282a9005e 0x106635a855087e7 0x34402b83f3158d) (w 0xbb42ab82f31332 0xb44276842687e7 0x1532168cb29091a 0x1e2c03a43f387e6))) (q (q (w 0x1d601780251412 0x1d4019803b1411 0xe9448186a880eb 0x106e2a183f30aae) (w 0x15645ae897f0dd1 0xfcc1d285550aae 0x1540d2802d0a9a 0x155c28b81ad16fe)) (q (w 0x260c3b785431306 0x155c20d81ad0a2e 0x1bc436e43a58a86 0x8f4274894087e7) (w 0x137e030882c8837 0x4e131801304f1 0x1d22131c2ab09bd 0x3dc4be4279802e)))) (q (q (q (w 0x13a617e87b289bf 0x145e4a0823d15dd 0x10410a8707033d 0x2a840a8873d01ce) (w 0x152600b8aa08a7b 0xf342e587530cdd 0x17f433a85490a7a 0x1e4089810f0af2)) (q (w 0x44e2f281d303aa 0x19ca0e9c2f31185 0x2454319453d87a2 0x19ce17688ab0a93) (w 0x1ad62fd81c30cf1 0x105c15d88530695 0x1bbc1a18679082a 0x85c24884930d1e))) (q (q (w 0x183414786730d6a 0x19b42fd85330cbe 0x2c31085ad07aa 0x2e3288533051a) (w 0x190a339ca830c65 0x5c4551831d118e 0x16b235ac65105e6 0x644e646f18a7a)) (q (w 0x2b4328898f0033 0x2b449547078de2 0x1ece2d683d70c42 0x1af40f68a911641) (w 0x215426788210e72 0x2b43288aa30646 0x1c1c1eb83d50c86 0x18ca410c5ad0bf6)))))))) (q (q (q (q (q (q (q (w 0x1ce402082f315c2 0x2c32886610dce 0x18841ea866d0de2 0x20ae2d685fb07ae) (w 0x194431982f31041 0x2452410c67b0cf2 0x1ecc12b88210d2e 0x19b4378800b0cc2)) (q (w 0x16b41eb862107aa 0x20ac1008555011e 0x19ec19183bb0bc6 0x1c1c33c86430ca2) (w 0x31439946f18bf6 0x8042f185550116 0x15dc00585fb03ea 0x1ad42a447078de2))) (q (q (w 0xbb433686210cf2 0x190c55183d507ae 0x14f424986ef0ca2 0x16b42fd8707042a) (w 0x18cc35a86788a93 0x273405d87cf0552 0x1bbc29e898f12c6 0x17ec2d682150926)) (q (w 0x1c1c37885770016 0x2e33d85490ca2 0x17ea05dcabf0cf5 0xa44fb453d842a) (w 0x1a1402b8ad28a93 0x172436681b70a66 0x19ec2aa897f0cf2 0x2c3c5820713f6)))) (q (q (q (w 0x7b401580270052 0x2c08c8a4f0bf6 0xd4c54c8101136a 0x1526013800b0a92) (w 0x2c2a480290715 0x152605b85768717 0x6721c5c38b0ca1 0xf4c31045ad8376)) (q (w 0x25fc36685328d6b 0x19441ce83c903ea 0x8bc2fd86790552 0x19ec330866d1146) (w 0x1f3c35a439d915e 0x18cc15485e3073a 0x10402f8548873b 0x12040eb81570e3a))) (q (q (w 0x43c109848d0896 0x3dc520814b035a 0x1522109c00b06a2 0x293a35ac04100a6) (w 0x47c08c83530202 0x54c52746f18016 0x1c1e00583530202 0x1cce55686fb15b1)) (q (w 0x4541e0846709c9 0xf061988650822b 0x2b64225848d0a79 0x178c2aa81fb0aee) (w 0xf0433d44678cf6 0x270c10a43c18aaa 0xbcc34244e583f6 0x19e431981b70f67))))) (q (q (q (q (w 0x155432880c900b6 0x273454c80f70b92 0x1e403f873d0c86 0x178c2aa83c109ca) (w 0x2c23380170cf6 0x190c4e6892489cb 0x544087893300fe 0x5c2aa85e309ca)) (q (w 0x119e2fd84670016 0x2682272c2f7167d 0x22d42fd446788ce 0x5c05a85769043) (w 0x208433d482b8016 0x214e02486329043 0x178a45ac1c915bd 0x1f40428555161e))) (q (q (w 0x5a437849038cc2 0x27c40f481e71532 0x1bc454c491f8016 0x293a378c00b023e) (w 0x47c4678927030a 0x2ddc05b49278016 0x172445a893c9257 0x104022804f0a66)) (q (w 0x24ce05b88b58016 0x1c724b1c2f30cf1 0x1c9c59049998306 0x290407d49a18016) (w 0x85c0d681b70b92 0x17224e1c00b0bf6 0xe2c0d681b30eda 0x27de07b88e08edb)))) (q (q (q (w 0x2a504c0f701f5 0x28542fd4a83965a 0x190c21584bf092a 0x2c3f5824d04b6) (w 0x10ae4c7809d039e 0x258c1e0c3c10e71 0x106c2fd86330eb6 0x253454c80170ea6)) (q (w 0x2c04e842b06a6 0x214c384442b839e 0x39c2e4841b0bf6 0x2a6400b81510ea6) (w 0x1d6e0058353129a 0x19ec3d18453105d 0x93412d86430bf6 0x14cc3ad800b0fd6))) (q (q (w 0x43c215855510f2 0x226a215c98f1042 0x24d2229c2070116 0x293c2298853812a) (w 0x114e005815502a6 0x253450ac0950e79 0x114e005838b08a6 0x14c3d0875b0a65)) (q (w 0x1e4005894d0e7a 0x1d6e22985e30856 0x1e43e7850f0c85 0x1d6c22985e30856) (w 0x18431988ab131e 0x263a287c02b00a6 0x1e4005850f0e7a 0x10ae22985e30856)))))) (q (q (q (q (q (w 0x10402f87090b91 0x5c0a780e70a66 0x2082229c00b0856 0x47c2f1810f00f2) (w 0x17ea287c00b0e4e 0x2c287873d08a6 0xe2c50a44538856 0x1b7433d450f8016)) (q (w 0x6d40ce8705091a 0x208403c87950bf6 0x3dc2e4850f0bc6 0x53c07384531532) (w 0x2c3938017021e 0x114e4c785330856 0x1a12287c1bb0cf1 0x19e4563875b836e))) (q (q (w 0x2b3401885c90cf6 0x1cf44a685fb119e 0xe2c22988790aaa 0x20823cac0950016) (w 0x1e542f18727021e 0x263c03c800b0856 0x14c23380bc8857 0x10ac3ca845310f2)) (q (w 0xcdc035824a8857 0x4c409980ab0152 0x155432181270072 0x178c410807b010a) (w 0x10ac2bb86610716 0x1ae087894d1532 0x190c19b838f07c1 0x4d409980850156)))) (q (q (q (w 0x178c09388210262 0x247a09ac10f0cc2 0x198401c8135161e 0xd4c080842b0aee) (w 0x2ba09ac00b1532 0x145c03e8633009e 0x10ac2bb800b0c86 0x92e54c894d06a6)) (q (w 0x13c4b1887103a5 0x19e412584990c66 0x19ec2e482910662 0x5a401d871d0066) (w 0x1ac21585770de2 0x1554005894d1532 0x1ec410403b826a 0x4d42aa803b0bc6))) (q (q (w 0xee087842b0aee 0x1f642e484511681 0xa2407b82310bf6 0x14cc4a6800b029e) (w 0x1f442e4406b9532 0x8c43478af30706 0x52405b833d089e 0x22ac022867900d6)) (q (w 0x14cc1a9842b0aee 0x18ca035c00b1532 0xd4c01d806b0a2e 0xee005894d1532) (w 0x113c219850f0339 0x10ac2bb80430dc2 0x1a3c53085fa80d7 0x126405d8342826b))))) (q (q (q (q (w 0x18cc48a805705da 0x113c22584c5026a 0xe2400580f70b92 0x240c22f85e28177) (w 0x18cc24c86430da6 0x2ec4158b210d6a 0x19e4080842b0aee 0x1724035853306a6)) (q (w 0x52c07b814d01ce 0x1ae4a68a990016 0x2684179804f0e25 0x23ec1bf86330462) (w 0x1724215857700d6 0x2c33c814b01ee 0xec1a9894d1532 0x1ae2158b208077))) (q (q (w 0x190a05dc42b0a91 0x233a09ac0850552 0x2d409a85e30062 0x2c05d804105ca) (w 0x18cc01d842b0aee 0xde41f040bb80d6 0x52c4ac813b026b 0x2c4f8811f124e)) (q (w 0x2cac321424b8076 0x178c03d80850aaa 0x14cc34b83010496 0x15dc33080b50dc2) (w 0x18cc2e4803b0856 0x19e2035c0bb00d6 0x2ee225848d1386 0x24cc1ce406b80d6)))) (q (q (q (w 0x190c24682130896 0x19ec042821703ea 0x17ec21585771042 0x46c0878a41035a) (w 0x3dc0a5811f0bc6 0x1ae005803b00d6 0x46e03580fb0cf1 0x112c3218a830739)) (q (w 0x1ec40db848d158a 0x172433d842b0aee 0x2082109c6790bc6 0x27340878643010a) (w 0x10ac2bb800b029a 0x19b41e986210076 0x84c2fd424b80d6 0x18841a885e30496))) (q (q (w 0xec035866d07a6 0x251431942138236 0x19e41758643036e 0xc42fd828104b6) (w 0xe2c44388cf136e 0x19ec08d85c90426 0x18841a8803b0016 0xee035866d07a6)) (q (w 0x2d2035c27f1081 0x1e421585770176 0x1db42f1403b8076 0x163c33d87a314b6) (w 0x17ec10b865f0c1a 0x70433c40bb8a7a 0x107208dc5fb042e 0x197c306817f081e))))))) (q (q (q (q (q (q (w 0xd0c08d88850cf6 0x14f410b828f0176 0x112c391848d098a 0x15dc2c780b5089a) (w 0x5dc2fd83950856 0x2c0a98155149e 0x96c41c40bb8076 0x226c2f180850c86)) (q (w 0x10ac2bb800b026e 0x46e05d80790076 0x190c4e681450769 0x2ec2158577010a) (w 0x226a0bfc03b0016 0x5fc2f1811f11de 0xec0058155149e 0x263c08d80bb00f2))) (q (q (w 0x7b410383c08177 0x2ec2fd8a990e0e 0x258c150811b8076 0x1e2c49e841b0c66) (w 0x1c1c4a683530016 0xe2c05d803b1532 0xbb44b1867282ff 0x84e05d8a99129a)) (q (w 0x92e3a481471281 0x84c08d814508bd 0x46e01d800b0716 0xa86227870f0d95) (w 0xa84059807902fd 0x92c31988b50236 0x15dc005838b0426 0x37c4a683530856)))) (q (q (q (w 0x2ec01d8a990e0e 0x1b9c0fa867a8237 0x37c2158577116a 0x2ec2fd8a990e0e) (w 0x46e08d85e30076 0x2a6408d824b0c65 0xec05d8353129a 0x281a005c6510016)) (q (w 0x9a408a403b826e 0x1a8c186812b0022 0x2ee3d1848d0dea 0x52c4fd803b03c9) (w 0x1f1c005403b81ee 0x93400d873f1596 0x4562b188390272 0x46e2f78a7d166d))) (q (q (w 0xbdc08d87cf0035 0x25b40c685fd07ee 0x158c2f68521022a 0x17c015806300aa) (w 0x1d4c0a58987004e 0x27ec1d185cf01ee 0xc6a08ac71d0082 0x2acc3e7897d075a)) (q (w 0x454013802b01ee 0x2b9c2f641158e3a 0x4e43a2811a8273 0x1041d185cf022a) (w 0x158c01580f71566 0x1c7402a852100be 0x46e1d483e0822b 0x21a4082810d130e))))) (q (q (q (q (w 0xa44a98183039a 0x19e033811501ee 0x4542fa81651669 0x72458341058b32) (w 0x414520814b0306 0x3dc2fa80670a42 0x17ba033c599022a 0xf0c2ff831b0d72)) (q (w 0x250414085ed0be2 0x17f40d68af30462 0x2c4458a4101ee 0xb42cc806706a6) (w 0x19c07b89250062 0x26d44d441058b32 0x41408c81df03c6 0x19c1a9849d01ee))) (q (q (w 0x222444b41058b32 0x1543f9410d92d6 0x27ec434810d024e 0x19c1a981050e3a) (w 0x158a082c59901ee 0x17c2f685211632 0x8c42fe806300aa 0x1664033835315e6)) (q (w 0x1c740c18b34821b 0x4140a5810d127a 0x4162cc80f70bea 0xbdc20b89d305b1) (w 0x113c347870f0bfa 0x1540d68521016e 0x1c744fd85ed0082 0x5c2b18173121a)))) (q (q (q (w 0x43608280670b32 0x43608680671115 0x28bc2b188570bd9 0x1484492805f1566) (w 0x6340e3871d0bfa 0x29040aa896d02ce 0x4343a9814f025e 0x414033859901ee)) (q (w 0x4363ef83f680cf 0x232a08ac07f0a85 0x2dba093c00b054e 0xfda097c1f50656) (w 0x14ba09cc2c90582 0xc8c2d1416587aa 0xc7c190872882ff 0x92e49d800a8427))) (q (q (w 0x14ba134c2cf16cd 0x1c2c005433d95c6 0x14a417b864486f3 0xe0e16c82db0526) (w 0x29721c5c3cb07c1 0x22ec068439d86c6 0xa1611882848747 0x3421dac3f90015)) (q (w 0x1eac22f43c1809e 0x9344f5830c8787 0xf2e32289b70cfa 0x85c0d689130fb1) (w 0xf2c1a881070bfa 0x11342258741091a 0xd942bc827b016a 0x23c01380790b4e)))))) (q (q (q (q (q (w 0xf2e04a809b0042 0x112c24683c30bf9 0x1c7431a85cb10da 0x15e41e5866f046a) (w 0x1e4013802d012a 0x2cc04a85788787 0x2dc2bc43cb80f2 0xf2c0f5440f802e)) (q (w 0x8540c2848d0896 0x17f40f687c113b2 0x5c37385788797 0x7a42fe81ed0796) (w 0x5540a543cb8786 0x1a5c5b285a68837 0x10c31a853500ee 0x8e0118665009e))) (q (q (w 0x67c23d8435081d 0x7ac0ab80290046 0x39c00b8579130e 0x206407983510cde) (w 0x3c42e587c30786 0x13c1e540238836 0x15e407e882d0c6a 0x27642e5873d026e)) (q (w 0x23e40b780290062 0x8c1e1845f03d6 0xf0e16388c08047 0x2cea1e5c02316bd) (w 0x4ec0a58aa1026a 0x276401181e9026e 0x23e459281358796 0x6a09bc11f0796)))) (q (q (q (w 0x4dc04a811f0046 0xf2e080866e8277 0x106e311828d0ca5 0x2064005442b802e) (w 0x119e4cf800a88a7 0xbac1fb83c3112d 0xb860ba82ab05c2 0xddc460822b0715)) (q (w 0x15721fcc3f9069e 0x16a41fa85011182 0xfbc1fc450f82ea 0xfbc52f83f687df) (w 0x172c11880230232 0xfbe31a827b020e 0x194c33e83b90f5d 0x2d4226872307c2))) (q (q (w 0x261403c855707f6 0xddc1f7855d0b2e 0x5d42bc850f069e 0x8f41a78b5687df) (w 0x514215813b07de 0x101a1f7c41b0046 0x80421082ef051e 0x29e439184c51186)) (q (w 0xd24226844b0aae 0x19f407288bb02ee 0x19bc3a585fd0ca6 0x183c08385cb079a) (w 0x46413d85790cca 0xb8431a83e30046 0x106c215867507de 0x71c07242e18276))))) (q (q (q (q (w 0x14d40b781a10392 0x199402780450b96 0xf3433743ef8082 0x19d41f786351282) (w 0x52408c842b0af2 0xb841a9841b0046 0xf341e543ef8276 0xfe614083868797)) (q (w 0xac17680c700e9 0x25ec18d88bd161e 0x1aba03ac1690136 0x250431a86450526) (w 0x2c32980750a2f 0x19bc1fc89410c6a 0x10ac1e580e5079a 0xb841a986650cea))) (q (q (w 0x4ec01181190292 0xfbc207844f0e1e 0x1f6440e40758836 0x19f40d085570bfa) (w 0xc6c3c58b0f0056 0x5a4332809b12f6 0x1c3c24680750a2e 0x2c207844f0896)) (q (w 0x3941e6866f07f2 0x199433a83ef0796 0x4640a482e106a6 0x1d609d841b0046) (w 0x2c3209dcac70685 0xd2170c7410e46 0xeec2e9431b919e 0xf2e1eb86250c2a)))) (q (q (q (w 0x7621f7ca4d05b1 0x279a1fcc08503ea 0x102c547440f840e 0x7b44f8440b9152) (w 0x145c24982148a2f 0xf5c01a83cf0cd6 0x54c4ee451787a6 0x14f60fa883a8a67)) (q (w 0x15264d88b5b0d35 0x2a153c2a70015 0x5b4005416782ce 0xfd61fa800a82db) (w 0x2a1fbc3f70015 0x5d4005434d869a 0xd4e1f1835282eb 0x2a152c2a50015))) (q (q (w 0xaac00542ad855a 0x5ce0b9800a8557 0xd422aac7e10015 0x2014005435187c6) (w 0x12ee25d800a8aef 0x2a2c7c7fb0015 0x229c00545999152 0x172634a800a8b47)) (q (w 0x2a2f1c8350015 0x232c00545018a02 0x17d643b800a8bdb 0x2a2fdc84b0015) (w 0x2194005460d9172 0x18ce452800a8c43 0x2a253c4a70015 0x2614005455d8aba))))))))) (q (q (q (q (q (q (q (q (w 0x190e4b7800a8c6b 0x2a328c9e10015 0x27cc005465f937a 0x19b61f189e48cc3) (w 0x2a339c8370015 0x2354005467993ea 0x1a56517800a8cf7 0x2a357c8010015)) (q (w 0x234400546b5943a 0x1b2e510800a8d73 0x2a370c9550015 0x23d4005459f8b3e) (w 0x1c1e3fb800a8de3 0x2a239c4730015 0x2a3c00541098212 0x1016202800a8e17))) (q (q (w 0x2a389c8e50015 0x16a400546278c4e 0x165e2cb800a8b53 0x2a18ac3150015) (w 0x5ac00545ab8b56 0x1cfe3e4800a82d7 0x26c23b6c9690015 0x1f5c005479587c6)) (q (w 0x1eae3fe800a8f43 0x2a3d7c9810015 0x41c00547c791da 0x1cde39b800a820f) (w 0x2a3e4cb490015 0x2d9c00547d19366 0x496092800a8faf 0x2a3efc90d0015)))) (q (q (q (w 0x16bc00547e196ae 0x1fde560800a8b5f 0x2a3fdcb790015 0xb3c00546b78d6e) (w 0x98e131800a859f 0x18aa00fc01f0015 0xf8c4f4462b87c6 0x135e26b800a8ffb)) (q (w 0x2a14ec29d0015 0x2dd400542ff85fe 0x20165be800a9003 0x2a40cc9d10015) (w 0xf8c0824195832a 0x436086800a820b 0x2a3a2c7450015 0x9a400541398272))) (q (q (w 0x143e287800a84d3 0x1522005c40b0015 0x2ae432943e387c6 0x1526153825e8817) (w 0x29c40782c5067d 0x2cd40a542c58cd2 0x1be411682eb102a 0x117c49f873d058a)) (q (w 0x25447c81eb0062 0x1ba409a422d80c2 0x25fc17686770c9e 0xdbc5928b0f05ca) (w 0x7b404a88f90e7a 0x8b432e806108be 0x4d604a81eb0062 0x5a4072810106dd))))) (q (q (q (q (w 0x46404a80610e7a 0x4d408f83530cba 0xb9403680c8845b 0x79c019c033014a) (w 0x18449f822d00db 0xcec00940a5812a 0x40411783db161e 0x79c1b788a30702)) (q (w 0xd4c052829f0062 0x47c4c481490cba 0x30c39e81350232 0xca009c09500c2) (w 0xce0ba855d0556 0x254030893f0026 0x2960db87e28027 0x17ac53187950825))) (q (q (w 0x5241c0836e826b 0xaac018835303d6 0x1dec1ba422d872a 0xd4c1c080e70856) (w 0x904036815702ea 0x24fc39e8193045a 0x1840618013072a 0x1a3c09a422d812a)) (q (w 0x6dc10883cf0922 0x79c0f6841b0326 0x64c155803106ea 0xe2404a80610e7a) (w 0xf3c1f18938826b 0xb94176842b036e 0xdd41ca873d0186 0x1b214fc0950326)))) (q (q (q (w 0x4d412f829f02ea 0x1cf40098395045a 0x4e04a8061127e 0xce0308033127d) (w 0x13640b78b4711c1 0x25400980610186 0x7ec1cf81da8027 0x24c2036c07f0656)) (q (w 0x25da09ac0970552 0x1c1450241fb84f2 0xbcc322422d891a 0x12940eb429f8c72) (w 0xf601e80aa858b 0xbcc0b887210a11 0x18b42ab40ab864a 0x894540433b8ca6))) (q (q (w 0x234c199841e86eb 0x20c05a433387fa 0xf6e01683f6873f 0x272a0e5c1890395) (w 0x106e2f285d9163e 0x10ae28284171541 0x3f606c811901f9 0x18e208ac1150bdd)) (q (w 0x1fc32244a59666 0x18b6355841280ff 0x1dee58486230bd6 0x155a3f1c1b70c59) (w 0x3bc0cc407f80fe 0xa435a40ef8336 0x170c125c24b0b52 0x9c18186ae903b)))))) (q (q (q (q (q (w 0x2c42410c2a7062e 0xc4c35a804100c2 0x16fc1a184cf0d7a 0x208418e82ed0b86) (w 0x2d404b855e8627 0x1af4189855500f2 0xbb42df8343099e 0xd3a189c821063a)) (q (w 0x2074153847513de 0x1712189c3130d5e 0x20741a6847587a6 0x171a40ec3130b72) (w 0xc4c2dc881d079e 0x6740ae8b1e8627 0xd7c43d481d833e 0xff41d542298452))) (q (q (w 0x208636283528757 0x2a82114c35d0451 0x213a415c93905e6 0x26e432948358526) (w 0x117c0a48798906f 0x282c506484b812a 0x6dc108484f82aa 0x17fc14983aa90af)) (q (w 0x125442b85ef0a42 0x11ac1188383096a 0x5c1ef814e90cb 0x7b440f486986a6) (w 0x12cc24683830422 0x1f640ce847b0e0a 0x30c0b489730082 0x172c2fe809513b2)))) (q (q (q (w 0x3cc0738231002e 0x23e21c1c46b10d2 0x289c4f38871812a 0xe0c08f8887165e) (w 0x17c4fb4383802e 0x123442b833490ef 0x6740f6870510ca 0x21a407384d90f32)) (q (w 0x2c5402089730fb2 0xe0c00b80950186 0x25f21c1c87701a2 0x219608f879986a6) (w 0x8a404a88f91669 0x1e4a434c14b0706 0x2194434479387fa 0xcac5b048658706))) (q (q (w 0x392434caaf163a 0x3cc0a4822910e2 0x222a114c38310ca 0x2bb4447485390a6) (w 0x123c39188d310d2 0x233c5508aaf042a 0x7b4103818510a6 0x6161c180950186)) (q (w 0x276407282cd0a59 0x53a429c96d0cda 0x214c59780f3109e 0x2fc0c2820d018a) (w 0x6161c181ed012a 0x55c149881f111d 0x13d240fc3e907ce 0x222c1cb881f107a))))) (q (q (q (q (w 0x2c245508aaf07fa 0xf3c5848585079e 0x2a8455783fd1116 0xff44158414872f) (w 0x171c3ce86ab1542 0xe5e557888b072e 0xe5a355c84b0d89 0x61435580d10706)) (q (w 0xb6c3e98412872f 0x123424887150d1e 0x14c3ec42db842e 0xa4c12f888e80a7) (w 0xd4c05c82db0522 0x1d7c1e789a68173 0x14c02080b885b7 0xb6c04580c3017e))) (q (q (w 0x2a84557888b07fa 0xe5c35580d11096 0x14e1148383030a 0x14c07b882109bd) (w 0x14e01a83830452 0x2e65ae87e70bfd 0xd205fc9df10ad 0xf5432e81859676)) (q (w 0x8a61b0835d079a 0x1c144a343979436 0xd7412d83ae8d57 0xdfc32c46c586c2) (w 0x12cc16a82290462 0x1d7e1af835d08f6 0x1242b8877f0a59 0x1d7c0cd84ad0082)))) (q (q (q (w 0x241455886850a9e 0x1cdc0ab864b12da 0x198422d876b0522 0x170c06e80e301c2) (w 0xd8e1ae83630ce6 0x186a339cb4b0cb9 0x2d2c1eb865d0d8a 0x12741cb46c5806a)) (q (w 0xd7c1ae86c5072f 0x1d7e07180e101ba 0x186c47d8ab10d51 0x197411483cf0cb2) (w 0xd841af835d1676 0x1cac1b1866d0cca 0x374071896d120a 0xd8e36280e10ebe))) (q (q (w 0x116c4b380e7143d 0x23ec1c187050702 0x8a4427848d0cb2 0x3744b6835f042e) (w 0xd7459d80e101c6 0xd841af83e106c2 0x3744b68193120a 0x170a114c0e101c6)) (q (w 0xd7c1ae8229072e 0x8a607180e101ba 0x93422d8ab10fd1 0x197430d88131292) (w 0xdfc1188b4b07ae 0x3741ae80e30cb2 0x192c191835f01c2 0xd8c31e83d5006a))))))) (q (q (q (q (q (q (w 0x38c07080dd0e56 0x1cda114c229006a 0x1baa114c22902ea 0x153c2968571018a) (w 0x2af43668079010a 0x96c31e832302fe 0xec4409810f049a 0xf341e9865d0c36)) (q (w 0x7d4325836106ba 0x38407180dd12da 0x37439582290bba 0xafc33280e301c2) (w 0xd844ea867282ff 0xafe1ae80e10452 0xd8e39b80310ed5 0x120c32e86c303ad))) (q (q (w 0x5744a3847711fe 0x170c48283630cda 0xe0407382bf093a 0xd7c1ae817f0cb2) (w 0x8a42ee81f506c2 0x38406e872b12da 0xf542b940dd81c6 0x38e581864c81c3)) (q (w 0x173a0bfc6370cf9 0x5fa05cc0b916ba 0x8a6209841707fa 0x1a5a117c0dd045d) (w 0x37417142bf81ba 0xd7606e859885c7 0xcda072c0dd01c9 0x374498433781ba)))) (q (q (q (w 0x9c606e827086bf 0x27fa122c0dd0489 0x37435a436181ba 0xdfe06e890e86c7) (w 0x5aa1c1c0dd0c4d 0x37457c416b81ba 0x116e06e8a6c872f 0x2cf20b1c0dd02c5)) (q (w 0x37459a447781ba 0x153e06e87f68a5b 0x9a2167c0dd059d 0x374005426981ba) (w 0x4d606e81348017 0x16b206ec0dd0495 0x28cc42b424b8092 0x2d2c1ea8a008ae3))) (q (q (w 0x2bd43014599806a 0x87c11089108b5b 0x13c5268a348b87 0x186e1e786008bbb) (w 0x4ea313c9150c05 0x215a31ec027005e 0x17a431e855d03da 0x12fc37a8495098a)) (q (w 0x87430283230612 0x122c1fb463d843e 0x11cc156855d0917 0x183c303863d0136) (w 0x189a31ec1750c22 0x13ec20a82ed05e6 0x6dc1fe85c309da 0x17a430786070c22))))) (q (q (q (q (w 0x183a313c63d0c36 0x181c30286ed05e6 0x148c06280970a8a 0x104024873d0182) (w 0x2d2c00b85d1043e 0x181231ec61b0c4e 0x87403c830f012e 0x12e42a2464b843e)) (q (w 0x17a430780c5036e 0x186c5a586eb0ba2 0x24940da87d48cb3 0x1d0432586590a46) (w 0x12d4257849508fa 0xe5400b863d146a 0x186c3138b4b0bd2 0x192e0e884ac8c7b))) (q (q (w 0x12b443681d10421 0x6dc30741d18bd2 0x125435e847d03a2 0x15940278a35096a) (w 0x189c2e885e90c7a 0x240428a860483a3 0x245410f821d057e 0x84456185228423)) (q (w 0x189c2e881d10c06 0x1c22108c5e90c36 0x9e42b2462781ce 0x2d2c0e886030422) (w 0xa3430041d18c36 0x26fc080839c8423 0xa9c1a6870b0e8a 0xe745748604873b)))) (q (q (q (w 0x123437a84ed0b86 0x183c30881b7042e 0x182c10f821d0bd2 0x86c2d6860703a2) (w 0x236c167439d843e 0x237c2e1461b869a 0x1acc2d645c3836e 0x182c10f821b04b6)) (q (w 0xb2413445ad83a2 0x168c4578661045e 0x16b43004269869a 0xb261ce859b07ae) (w 0x181c2d1c3230ded 0xbb410f821d0c22 0x177430185ad922a 0x1802164c2c90c0a))) (q (q (w 0x166c16485dd87ae 0x114416a42c9873a 0x16941fa439d85e6 0x10541c483fb0f5e) (w 0x1c5423e84fb14c2 0x6dc17982d5096a 0x86c2f4860f0c0e 0x744305834d043e)) (q (w 0x186c48a44518c06 0x4c2cd83d70c02 0x182c164856508a2 0x125447b42c983a2) (w 0x18441918309097e 0x8742f4860f0c0e 0xd3406e8605043e 0xb242e881d10c16)))))) (q (q (q (q (q (w 0x170c30841d188a2 0x7460e885e90c1e 0xb2610f821d15d1 0xb243028acb0d5d) (w 0x180410b848d0dea 0x184430385e907a6 0x1eec19b445185da 0x1696153825b0d5a)) (q (w 0x18042d285a30c09 0x1144342854507a6 0x181c2f4821f043a 0xf3430544518c22) (w 0x180a31ec60908a2 0x6dc2e1863d073a 0x17a430786070c22 0x7460e8821f0436))) (q (q (w 0x25c21cec34d1285 0x1f3a2e1c21f0436 0x19663fd863d855a 0x1d1232ec3fb0dc1) (w 0x198639e802b0052 0x1c4a332cb4b0c15 0x70c228466d869a 0x182415f860f0a46)) (q (w 0x17a413487d704b2 0x1adc2434451862a 0x16dc22887df00c6 0x22fc2a2445183a2) (w 0x26c04882ed0ba2 0x16dc2f485fb0706 0x114418e860703a2 0x114639081708707)))) (q (q (q (w 0x19ce30785fb8b86 0x279a1e2c3c50f05 0x1a5e1e283b70766 0xbcc2f483f10c21) (w 0x16da356c5c30bf6 0x2904357c1d101f6 0xe0c30186ad035a 0x1ab60e885b70c0e)) (q (w 0x19941eb88c70c01 0x17ec18e86ad0b36 0x183c30383830c06 0x17ee0aa814e8707) (w 0x210c321816701c9 0x166c1a68a41137e 0x16dc1e783d70c16 0x170a356c60103a2))) (q (q (w 0x184430382c90e86 0x180c30783830c0a 0x1c1a356c6ad122a 0x5cc32f46b582ce) (w 0x18cc1ae802b0d6a 0x1ab40e885b7069a 0x188420685f48c67 0xd84091440d8d5a)) (q (w 0x37c0b386430e3a 0x188425d802b081a 0x18cc35681d10b6e 0x4940c48360881b) (w 0x59c06f871d0246 0x290409281228977 0xfdc16384b71182 0x37c0b384bb0056))))) (q (q (q (q (w 0x1bc40080a881bf 0x1514099813100e2 0x270442389e7039a 0xe0c302821d0ba2) (w 0x1be0e885b7021e 0x1bc2c7802b0d29 0x2d645a580f71482 0x7442db840d01be)) (q (w 0x18cc30586110d5a 0x2a6503865080df 0x123437a82c90c0d 0x54c05485d10dba) (w 0x3dc520814b035a 0x18140e885b70bd2 0x1bc5a586110706 0x183a037c6330c16))) (q (q (w 0x1be303806f0d5e 0x2a610f821d0a29 0x181430882ed0b45 0x182c3048919122a) (w 0x5c2cd8b4b07aa 0x84406fc21f043a 0x7442db80890db2 0x7444e785b68247)) (q (w 0x17c46c81a4824b 0x55c0e885b70bd2 0x12bc24a84ef07da 0x148c17a82d5096a) (w 0x88410d8125018a 0x181c0918603043e 0x37c3a4412380de 0x166c1eb860101bf)))) (q (q (q (w 0x7442db80650e3a 0x18441988672824b 0x48c2a281250c06 0x71c06441258c0e) (w 0x282430741318342 0x30409186070262 0xf542cd805f002e 0xf4c30081d10b6e)) (q (w 0xe5c0aa8a4a8247 0x18042cd80170246 0xf341e983d50c16 0x1822091c1d10b6e) (w 0x183a091c123024a 0x24f2092c6030b86 0x18041eb859b11b2 0x17a4092806501be))) (q (q (w 0x181206fc1d10b6e 0x1cf403c830f139a 0x18042cd805f002e 0xf341e983d50c16) (w 0x12cc15a80df0c12 0xfb427a84f3092a 0x88410e812302ae 0x1bc0e885b7043e)) (q (w 0x7cc40440df8c0e 0x181c07d860e8247 0x1592098c1d10b6e 0xdfa054c0df0152) (w 0x151403c8133922e 0x1f3a0d0cad9016a 0x10401580b300f2 0x12d435e81a0838f)))))))) (q (q (q (q (q (q (q (w 0x181412d8919024a 0x181c06f85650152 0x2a62ee85d10262 0x2384401877908ed) (w 0x7442db87cf1522 0xf5c300809b04b6 0x16b409840a98152 0x1d0c09241a18c0a)) (q (w 0x18040d086110592 0x181c054860507ae 0xb2450984be8153 0x10430380df0aca) (w 0x1812092c6110152 0xf5c30081251596 0x2a609e86650152 0x37c2b288b71279))) (q (q (w 0x236409881d10b6e 0x1af4054859b0bd2 0x55c1f684f5092a 0x1be037821f0442) (w 0x1c744fd804115a9 0x17a406f856500de 0x2a42cd81d10b6e 0x1043f8406f8262)) (q (w 0x37e04d8acc8153 0x49611c8257045d 0x2a8a079c0f30bf5 0x103c0b541318d3a) (w 0x74634680b48343 0x392108c3110489 0x47c597899311f2 0x87612d85548437)))) (q (q (q (w 0x87e19c82c10489 0x7b432a859712b9 0xc8418f84088443 0x92447d42c180de) (w 0x18c24c4249922a 0x17c04489aa8593 0x6060c082c0861f 0xd34155829d06b9)) (q (w 0xc4647982be853b 0x55606c81550715 0xce6104811d08bd 0x2b621c1c71d0069) (w 0xfec210438b8d0e 0x103634e81708813 0x6e41c6c4dd0719 0x12b2207c4110362))) (q (q (w 0x7d437344ad8f36 0x3dc1408924895f 0x1bec09144b395e6 0x9fc1f741239052) (w 0x8b425c43ef809e 0x12ee07b8818845b 0xf226ec02f07ed 0xb84226403d84ba)) (q (w 0x2a8c0bd82c089e7 0x1a3c26284150686 0x11c4291c44f0896 0x148c3a3454590da) (w 0x1bc21640b38166 0x10be037842e885b 0x127a111c06f0445 0x1bc394449f80de))))) (q (q (q (q (w 0x128e03784a28a47 0x109222cc06f08b1 0x1bc203442580de 0x1556037887e880f) (w 0x217a07fc06f01fd 0x1bc261456580de 0x138e03784e28987 0x28fa2cdc06f1471)) (q (w 0x1bc2dd45a380de 0x95603782548b5b 0x33a2dbc06f10b5 0x1bc04340cf80de) (w 0x16ee0378a50810f 0x2da22e1c06f162d 0x1bc00045d180de 0x17760378a5a8003))) (q (q (w 0xcca109c06f0425 0x55c0cd406f80de 0x1a404f83428667 0x113c2258441098a) (w 0x6d4021868111d6 0x110604a855c813f 0x28422f4c09d1509 0x18c35b45fb815a)) (q (w 0x180604a821a80c7 0x21b21c9c393078d 0x1e121e3c04f0e22 0x28ac2bc46038662) (w 0x23dc33a460590de 0x19dc2e385f90bc2 0x18261e885c68c0f 0xc5a2bac3d10ae9)))) (q (q (q (w 0x20e41c9460b854e 0xdc4359812101b2 0x1b9a06cc257044a 0xf940cd42578082) (w 0x2d21c9c1b7082a 0x340ec460f94e2 0x1b1c10a461183ae 0x7e457e84228c43)) (q (w 0xb5c4fe83428c67 0x123424987150dde 0xc841f288328c87 0x109411181610106) (w 0xdc21d843d08da 0x5ec0348003057a 0xc483843e8007 0x140c23d8489033a))) (q (q (w 0xbf402184bd16a6 0x188c0dd85248007 0xf3c3938546806f 0x23ec55741619696) (w 0x105c20a838907fa 0x5ee1a9870509f6 0xfa209ac0610269 0xf4c555422386d2)) (q (w 0x24f215ecb5b153a 0x1ed40ee43699332 0x6dc2e643e58db6 0x10ee0ae87bc884b) (w 0x10f63e286e310ad 0x10d41cf85ad0425 0x84e19185930cce 0x179453a8adb0a3d)))))) (q (q (q (q (q (w 0x148c2d680b6887f 0x85a236c4350516 0x10940e844898926 0x12f624d8522884b) (w 0x173a32fca410069 0x234a332c5ef010a 0x2443e746738646 0x60c1fb46818552)) (q (w 0x125c1f44183831a 0x8ec11740e981d2 0xf6e15583da831b 0x116a24bc9250069) (w 0x116e0a781510216 0x119a343c2ed1229 0xb7417546ad80ae 0x2d0c01a42dd85d2))) (q (q (w 0xa24118870c8d5f 0xff44e543418682 0xcce19983f68d6b 0x19da35bc47d0335) (w 0x1244347841507fa 0x1b0c0c98b708d87 0x191c42c86388d87 0x12c2362c54b0bde)) (q (w 0x54c01a44b180f2 0x46608c80348d8f 0xd2260c4c10db9 0x13c416546e39326) (w 0x13dc32242cb8d92 0x17c41ee856289e3 0x13de0fa851a87bb 0x1bae15e88451539)))) (q (q (q (w 0x2a8a376c27f164d 0x1bac40843f387e6 0xdac1b9879e8dd7 0x29540c087f486e7) (w 0x13ec03483431546 0x12d438a8443098a 0xd2034c0491682 0x8240b541818436)) (q (w 0x10d405b41a18342 0x3fc43185088437 0x1c54191829307fa 0x110e55184c509da) (w 0x10cc387839305ad 0x29142eb43938d1e 0xd41e587628a13 0x1bee148883e8797))) (q (q (w 0x1c1e45684ab0a45 0xd2284c5090bb1 0x26dc01a47099236 0x1c4645d85be8e1b) (w 0x174a349c6930c71 0x1c4e0278ab71256 0x1d92390c48d0f61 0x1ca62f887278e4a)) (q (w 0x1422395c0790c41 0xe4c2784509956e 0x13c63878aeb0e1e 0x251a39bc1c913b1) (w 0x1a861c484170d42 0x110c48581f50b01 0x19ba3a1c2f307fa 0xf342e345a78b4e))))) (q (q (q (q (w 0x132c4a8804f0e8b 0x3f60a980fc8ebf 0x110a0a9c77d0f45 0x116c49e476385e6) (w 0x2adc42485e688b7 0x1b223b5c5d90bae 0x1df6191840d881a 0xaca2a2c1b70a89)) (q (w 0xb644ad819d0012 0xfc419780810e0a 0x23dc05f820f091a 0x1c82004c1b703ea) (w 0x160c00447218896 0x26bc027892b0c32 0x20ac4458aa10fb6 0x14440b841098212))) (q (q (w 0x1e0e027875c8a23 0x22ca004c2f30011 0x2b9445d45178a2e 0x5360a680348f37) (w 0x116e07b836908b5 0x2bcc123829d047d 0x1f12123c34d01ee 0x17f42e5867d03ea)) (q (w 0x1ed6020878e8f3f 0x116a2fdc5fb142e 0x1f5602087bd8036 0x20923ebca7f158d) (w 0x1743eb47e7906e 0x19fc13b83f88faf 0x9de344844d0906 0xd44c8810511ae)))) (q (q (q (w 0x9ec05687d507ae 0x20921fcc3d7006a 0x11b2344c93914d2 0x1bbc1a1839f05f2) (w 0x1234249887d0896 0x16cc2bf85db0f62 0xe7e2ec85cf0bca 0x6dc3a382130911)) (q (w 0x209419185cd02ba 0x7d421e4213810a 0x84c32a85bf08db 0xc8c4124213810a) (w 0x1d1e2f885ff0913 0xe7c04287e70426 0x1ed413b421387f2 0x1e7a13bc08503ea))) (q (q (w 0x2aba1cfc08509c2 0x19c12389af04ee 0x1c4c06843f9806a 0x16fc24485cc89c3) (w 0x2cc14e86368913 0x342059c6670caa 0x1c4e0278637853a 0x214389867f0165)) (q (w 0x9ec34440b3836e 0x2cc3a34689879e 0x2143f384890d12 0xf5c10983f91322) (w 0x70c28d421384f6 0xfe632285291336 0x95e59882571279 0x1c8c037809d0bf5))))))) (q (q (q (q (q (w 0x123424782fb0896 0xfe40e186dd0d22 0xff40fa82570a52 0x18ec07b85330c8e) (w 0x1ba04ec6450bae 0x1c8c2f485650b46 0x123c025843d056e 0x2ca40fa86910f0a)) (q (w 0x6dc32383fd11ee 0x18ec2c3809d0b7a 0x18da12bc6450bae 0x91c2de87130012) (w 0x191412b86390c8e 0x18ec2eb85ef111e 0xf5c01a82130b0e 0x23dc312421384f6))) (q (q (w 0x17ac2e986230b72 0x188c3eb892884af 0x1c3c405828285f7 0x1b4c28a844f049a) (w 0x17a617984898526 0xbcc0ae81b716f5 0x21405684890e3e 0x9dc21e85b88bf7)) (q (w 0x188c31283cb03ea 0x2b42f585d316aa 0xafc13282948797 0x1a6c0fe8b510382) (w 0x2124191890b025a 0x15fc48a82ed0bb2 0x3fa096c3950bca 0x15fc2ec8ab70646)))) (q (q (q (w 0xff41b2812d01a2 0xe643f4412d8bca 0x1dac11880d10646 0x2bcc4a085d9156e) (w 0xd4c2f08b4b01ee 0x17942f383fd025a 0x4b610983cb0b9e 0x29ba132c4570bf9)) (q (w 0x23cc15f85371046 0x245411e80ad0776 0x17c447885fe852b 0xa5648a82ed052a) (w 0x17a42f883bb0ca9 0x19da14ac29501a2 0x34222bc5f90776 0x9dc4a0817f0912))) (q (q (w 0xf445a5810501ee 0x99414a835308ae 0x4b610983cb025a 0x245417680a10bb1) (w 0x13c28440a18bca 0x179c1fe80a101a2 0xf2c2f285b3163e 0x14da050c12d0426)) (q (w 0xc4429042658622 0xc0c21d826508da 0x17fa14ac915047a 0x3442fd85b50596) (w 0x6dc0bd86da8597 0x1044360850482f7 0xe240bd85ff07fa 0x5744a088fb01ce))))) (q (w 0xa54176830306a6 0x2141cf82cb122a 0x84c1e5812d0142 0x193c17988408143) (w 0x1892096c6750b8e 0x84c2e985eb0776 0x2f7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987304116371462),(1,164713282907300581937537245383196120678425),(3,103375185313602399407587406),(4,170161290062386625613588299056110062788630),(5,1058472920119418994),(9,118210050777247),(12,1058466322848268446),(15,1058466318552809536),(17,932347938948333688),(25,968376734893424754),(26,1425454),(27,927825091356991543),(29,69823841746828046554751146),(30,66497672402373436857565324),(31,65289853400915678606860438),(41,69823362131476081516896302),(49,127008022913138),(51,127005874454574),(52,20106885871129542798877226544669319193),(53,3247018813574862856218),(54,940939013525403961419945697309),(55,63140865400600210235890985673886760988),(58,102816082419832),(63,981870488727281691),(67,14942272559708702466054),(78,39050758152598426233751668463868846111),(79,240186966387719739778397323289),(80,8523377649034879262751),(82,37783396492987538466070557),(84,1040432130980995095),(85,36574249231378683204780061),(87,3394610782210705539094),(89,4766938221730504706169249938726943),(92,12483526717),(93,2535563671553438754935985641185306),(95,36573585126071831024336951),(103,4206118886174890213382),(104,1753174),(107,14905419600110310195234),(108,8670938102376586231982),(110,124259512541298),(111,1058466321506164911),(112,126454440779806),(113,15705358432),(114,12081004712),(116,276895188119542529707702894009510433681369394770706466),(119,767611684168065468537604784168),(121,127005338443918),(124,1040455772025569454),(125,126456119107681),(126,1035930730847658157),(127,2332729673507802052770283804803106),(128,127008761045161),(130,1040432126954569774),(131,102816619053134),(132,4746593934772442394437470393213015),(134,7748465774756885626994),(137,8633913962000344662043),(138,981870484969185307),(139,10994736881380184383498),(140,102815948431406),(141,1058473471016042667),(145,2398342469450127876118),(146,8671010162719537586375),(147,777500097263769103972054827067),(148,391848905736118303),(150,70728875539728030952054810),(151,4612095886679771406365),(152,1292601819042373720),(153,8523382164185217736858),(154,127008291610783),(155,1058448728514576504),(156,121510330515570),(157,12987453666284765192284),(166,96768432914478),(169,203967796092987),(170,1053969869845160105),(172,11585118260682304167978),(175,15705358460),(176,6494019613304059420700),(177,6899906540717217235110),(178,126454038126616),(179,100617462112370),(181,6936818041063652671602),(182,12148170866),(184,1585333595798208599),(185,12282388594),(186,12550824050),(188,282280554353321082217820389410),(189,8523377660034760269855),(190,14020966716625669070901),(191,14362312793),(192,1058448727105191982),(193,115461137539186),(194,1062978719843835950),(195,4464634536726974890009),(197,1035947773344825441),(198,1040449725651321031),(202,8671005660764881961024),(208,68613440133636077340803186),(211,118761685926043),(216,123617129618052973334986786),(222,1441220608355999797),(223,128658297241686),(226,2028399433919380983149711151349784),(227,10552596076484711604255),(229,103916265455784),(232,35737886253082),(233,12987070844371909402653),(253,1040449723167924288),(261,129361814882671981649944602),(263,2398346976348290105366),(264,8154447287109207810198),(265,1040451373172908063),(269,28789956630),(270,8670956121173276180594),(271,995415378846384278),(272,102811988394045),(273,111829918476949987696984103),(276,13872915380278011953208),(278,34759015656393339046174742),(279,14228750536),(281,117657945710681),(282,127008023109787),(288,1035946125889749142),(289,70730646931632093518160014),(290,995413729243398294),(291,8671010159419391860850),(292,1040455773166624969),(293,11437526309087280939033),(295,19194404895),(296,12765628834200420605963),(297,12175328513094859710474),(298,14351832620417824284678),(299,1441265142939959374),(302,103916131229846),(303,1053962723422486682),(304,70730646931632093517963423),(305,1040449725315407986),(306,71032398757675186586091544),(307,3911160149773885464586),(308,1058472920723677298),(312,121510599155912),(314,127558181560496),(315,571983612963016482072044199967),(316,1040449725315539103),(322,113808983547975),(331,1950127362490720312),(332,1522279352254496851),(334,129208120172658),(335,119852807954519),(336,10589363421503380185110),(338,14295916658),(339,120410953375858),(341,14430134386),(342,14698569842),(343,15435563055),(345,30226576958603992139644934),(346,3514715),(350,1035947774887862365),(351,119311441690777),(352,307044495029306098179413598260),(353,10201276503),(354,37783211994004011390222378),(356,1040451924875927735),(358,64683139704580399499280409),(359,1058472920589369458),(360,436943330768375441550184389349291197915186),(361,37783211921946417352228890),(365,1053955572971872317),(366,968387732626915470),(368,126035128862779262621941786),(369,968389382297403545),(376,13825720350),(381,64987363687094684259917902),(383,968391028141899890),(385,14564114486),(391,927842140230508701),(392,8670947113974021800089),(393,986406528108871734),(394,990912328974811250),(397,1058448728715903022),(409,93700753977060328970051606),(410,986402129592967232),(411,121510733349021),(412,129205167038621),(413,12765849526525684760635),(414,126457662865432),(416,34396654777853945666835569495631126550),(419,194620672491619),(420,12550840477),(421,197919139815464),(422,129208120270962),(423,15705358563),(424,15436898419),(425,15705333875),(430,1058472920253874290),(431,8523382168583801094294),(432,8523238036351483216022),(433,986406526230118514),(436,1040432131384664214),(439,15705358542),(440,129206509478058),(441,4464575984432851640345),(442,14564303000),(444,1032479775902164654429017956383),(445,15637995687),(447,986399382491603098),(449,1040432131183132718),(453,292766965087592477),(454,224307419332648),(457,1042382087327481035551121268758),(459,1058444880223993998),(462,71032915266509249380204658),(465,157244524519455),(466,1277980),(467,129207314784426),(469,37783396492984790827851801),(473,100617059385513),(474,124258908258418),(477,562999985562935327),(480,117651435413527),(481,16443449533),(482,129206173687981),(483,3210102802481504575514),(484,14430150809),(492,1819512530419695662),(493,134154848264306),(494,819742003801514048),(495,127008761061542),(497,539804121272765986385594794040),(498,52178486814857015110190098567072727066),(503,396364601266462751),(504,103670001262959567227592760),(505,37782510941183410327478328),(506,134155586650226),(507,134154512908402),(508,539787800921775141481546784828),(512,824258249557745814),(514,995410978652020850),(515,4427745561524495286324),(516,1711502556964552764),(517,119854821253149),(518,299610809352798466244438581279),(519,62476170260686008290953789120025296930),(524,126457662898204),(525,6863008514329983770682),(530,6715173355708886540314),(531,13651153631026661179442),(532,14315123789751604543522),(533,15939040835254534996024),(534,222653386407942),(535,224852409663494),(536,15089887040847405711394),(537,3449143),(538,3514655),(539,3547451),(540,37782916774058281973399612),(542,36574249087246450819522586),(543,56220658944749553590943799),(544,103366643671154),(545,2535600816706162257166770866077730),(546,1878051626175143962),(547,4612122900030191558685),(548,3547421),(549,3383583),(552,1544801199151874135),(553,102815746965618),(554,101167351988383),(555,1053900593028358175),(556,216060746432588),(557,1040432130981806222),(558,1765469334891249710),(559,12617998506),(561,262473513392659557448776220682),(563,1035946125620854898),(564,3383599),(565,113812742463647),(566,37783396492972694656442394),(567,129207314800733),(568,3209985700644520189978),(569,120960977428594),(570,126456051654710),(571,842274846687944858),(572,4612208489316584267836),(574,3547447),(575,824246153520562329),(576,3383611),(577,3416379),(578,544759813427198308464242081834),(579,1035948325248549047),(581,995410979054829682),(586,3547457),(587,1053944578527313966),(588,1040451924875927702),(589,3187015),(590,1044962122311065775),(591,222657816199244),(592,11585118278274758623261),(593,224307083640908),(594,981870487116668955),(595,120960977182834),(596,3187019),(597,3187027),(598,299616551602849651702133833759),(599,562985691508891670),(600,698108525884882975),(601,579425762190501391540126408879),(603,16443408569),(604,1441187618846343197),(605,1040432130981879922),(606,179776862715980),(608,4611978784842518355990),(609,299613227610234533879222730786),(613,128658296782878),(614,1053945129088696474),(616,117580653989884650916036686),(619,1058448728514576498),(620,12215115830),(622,134152365236338),(623,8523413693231168676015),(624,7896134307329400561695),(625,490950639137423404),(626,12618117929805699014681),(627,119861063303371),(628,37783396443450693088903193),(629,309521584070576447957808717883),(630,3383667),(631,3416435),(632,1042411407431183614644270325782),(633,86745039725303814443991066),(635,37783396492985339442847800),(636,29319808829440772280672285),(639,100616455323807),(640,124259109585010),(643,4243142982560129671199),(646,14564376781),(647,15168135282),(648,37783396461465091665748028),(650,409872651033993247),(651,1927667098177724495),(653,37783396492985339442855992),(654,100065759207481),(657,213311967363148),(659,1058466322848276639),(662,12081045679),(665,129204361732262),(670,37783175050993310903001119),(674,164715609117155299606560010454332373983258),(676,8634062633025789968498),(679,986406526565662834),(682,14942272545964605792262),(686,103366643630194),(690,15089702383366206349318),(696,4464503914743447609375),(698,128653464035358),(699,1017933926604423282),(706,4612208495362153349176),(711,842273746773524594),(714,8670987648019868508330),(715,103366643654770),(716,95668115750942),(717,1824026575273467997),(718,100616052662426),(719,1032495794575179479632694444058),(720,15436021807),(721,1837537374155579485),(722,8670956121173276205170),(723,15705358456),(724,15167873138),(725,1022612221130992629449635618845),(726,14351814606019314769930),(727,37783138157505163483897887),(728,102815813828687),(731,114852565071884036587880532),(733,15052993577442018517068),(737,213311967469652),(740,1058473471284658290),(744,15054128499942016950360),(746,963872582959571002),(750,309515236545922655257369051170),(753,101167351980146),(758,777500097263769101223275757627),(762,16376414322),(768,1058448728514617486),(769,37783211944467164335374365),(770,6715326462154775167006),(771,1441280536102748266),(772,128655074705455),(773,990912328974418034),(774,120410080764018),(775,1288149352678653983),(776,1414163272303001611),(781,1058472920589394034),(784,4243043903918284660762),(787,752136875589967894),(789,1666451723256750181),(790,4464634540573453680696),(791,37783396492990289057341500),(793,114859537981668596111482906),(794,134153036587122),(798,1058466322848104562),(801,97024377391585950889074710),(805,767549120744280908782603853851),(808,1017916332539568242),(812,1058472920723611762),(814,10134397042),(815,127005942538286),(816,71032915230462858631528562),(818,981886977643372571),(820,120960977658043),(822,1058472920723415154),(825,114852565094406982325723196),(828,846779546565165170),(829,842274297670320242),(831,37782289463144991978414102),(832,1058466323385409693),(833,126454038577241),(834,4612122915974116999197),(835,127008023109721),(837,29058670648),(838,19260776504),(839,3449209),(840,4464634531777360658488),(841,981886979790856219),(842,1098993770350174322),(843,8670879542385613070506),(844,34760196396652087829258262),(845,4464634536726975152184),(846,2892063),(847,23689682966),(848,576916632556178036795283791910),(849,563009333223759931),(850,1445719259778662482),(851,25300574264),(852,544999332492353592),(853,15237528551280588808230),(854,1035946125620879474),(855,113810192195630),(856,11585253399457786454071),(857,127008023109834),(858,37783396492990289057341496),(859,1950089428668399638),(860,1099006964489633906),(861,129206509478030),(862,3547423),(863,29058392090),(865,70726625077493881601720375),(866,119857237147736),(867,11879686190),(868,10551947485560669921311),(869,1058466321506164850),(870,4464548965583463874585),(871,1035927981598785678),(872,55617339620467223978008607),(873,157236270161951),(874,120960977617055),(875,1040440377856114857),(876,968374535870169230),(877,11437526296992653131814),(878,1441220604597854264),(879,123617277192009961460531234),(880,16375799922),(881,842268248410013742),(882,4611978784842518511658),(883,35738154688534),(884,37783396492990289057349692),(885,569518312129340218169608380441),(886,284752808613758270704017924121),(887,3514721),(888,1058472919582457970),(889,4612231017210325770269),(890,3383643),(891,3579082731499056414794),(892,8670987648019868377263),(893,950307905725521942),(894,66196141946244982651985978),(895,37783211917454912755327005),(896,62567150454755190760529942),(897,716150962276384814),(898,3383607),(899,6936866365004294652356235629264966),(900,95119165472814),(901,1099007517198532722),(902,1058470170803527726),(904,1288129555429253151),(906,3383639),(907,309521584070549423609117614102),(908,14020088509750865256508),(909,8670987648569691291822),(910,1040432131183337622),(911,117659958714422),(912,157788039290935),(913,3416445),(914,12214599737),(915,819707913101893654),(916,100062000832534),(917,5719008612545263525943),(918,4612167953620597465117),(919,391848905467682847),(920,1040449725315334227),(921,562982392370028573),(922,102815075917977),(923,6826119564971933376632),(924,436899747295928380),(925,120411020517526),(926,932341340804694166),(927,118761685508210),(928,3416411),(929,309521584070576447407985901627),(930,128655075106870),(932,127008023109774),(933,127006881996969),(934,113812742455454),(935,396364600662286358),(936,1044962120432017583),(937,1040432130981970062),(938,126457662914590),(939,128656686170142),(940,85766269542459),(941,37783396411920546150146077),(942,13825916982),(943,8634112154476527411223),(944,13824950319),(945,309521584070576447407985901602),(946,35737886253078),(947,963870386419859479),(948,981870487116439579),(950,1053945128820097138),(951,102816686727321),(952,85768417288256),(953,15704260655),(954,15704899680),(955,14631010397),(956,129206173802669),(957,7600878277279171067964),(958,309521583406466636955775328287),(959,986375740105891990),(960,968361341596418201),(961,927841584635174935),(962,4612208486566060326968),(963,4612208486566060294173),(964,14362542169),(965,102816753819802),(966,37783396497499936803749944),(967,571983612963129057768741756954),(968,3911169165216524091398),(969,13873000950870357991480),(970,113257550340174),(971,86869271273502),(972,8634116675671562698867),(973,391843957598109727),(974,128649974456375),(975,11585374999400195514394),(976,120960977199218),(977,175930249584699),(978,986400482137440410),(979,83567246254135),(980,2398342472749400956954),(981,842273747041992818),(982,309521584070553912365539541018),(983,1058473471284396146),(984,175929981149239),(985,37783396411919996394340381),(987,819742001720664094),(988,120410953302203),(989,118211393175753),(990,8523323604194110455958),(991,120960977617083),(992,103915594293390),(993,96218677321870),(994,11585073225236054728730),(995,846779546565034098),(996,1040449725315604594),(997,927808051544481870),(998,87421577265242),(999,1058466323049865370),(1000,8523287577596651708530),(1001,1040455769877454919),(1004,12215058489),(1005,128656686366774),(1006,972895730905194646),(1007,1053960524197716082),(1008,124259243876466),(1009,4464634540573453680695),(1010,8597218666330316988586),(1013,113813010899103),(1014,118211594494102),(1015,113261911916591),(1017,12416557208),(1020,1035946124346056878),(1021,129208119681138),(1022,8375664083211111284851),(1023,27649384508),(1024,1040432130981847154),(1025,14161477815),(1026,15168397426),(1027,129207314800838),(1030,3579078226246335963158),(1031,120410617782426),(1032,126457663143994),(1034,124807925784691),(1035,12282405017),(1036,100616455315570),(1037,127000640020519),(1038,93698614028647538784256022),(1043,134702725243050),(1045,128656685604951),(1046,1040449725517127830),(1047,12765709902292852490266),(1048,129208187371693),(1050,103367400765086945107173401),(1051,14630715485),(1052,129206173704365),(1053,37783175050993310567456799),(1055,396364601467592726),(1056,3247018808627060531226),(1057,127008761110697),(1060,4612208495364301086808),(1062,386275075653531635507761176635),(1064,1445724206372970584),(1066,4612122917624928018491),(1067,1441218405574606903),(1068,563003285641371677),(1070,1855551773738893404),(1072,215511326310440),(1075,4464580488581832212536),(1076,1053955572972101723),(1077,23689682970),(1078,1288077325875011610),(1079,100066161795102),(1081,571996609764109550677863374870),(1082,972878684850651159),(1084,10671595673),(1088,12765561280205473407007),(1089,157788307726395),(1092,103916131229862),(1093,15705161792),(1094,238052656554043),(1095,128657491869786),(1096,120410079993883),(1097,1288114711418036255),(1098,118207567044691),(1099,12617998487),(1100,972895731106177177),(1101,1058449279075868826),(1102,228706807717947),(1103,118761685827735),(1104,128657491607642),(1105,127008761372873),(1110,846853145309220565352855535686),(1111,129207784661197),(1112,15703998511),(1113,15436726336),(1117,157236001693727),(1118,66196141802114400809312278),(1119,3579082729848245280797),(1120,16443408573),(1122,7748434238013682426006),(1123,129207382008015),(1124,932346290217803935),(1126,1540347084392824919),(1129,14020088512500852293692),(1133,129207784562893),(1134,14765744330),(1136,102816619479190),(1137,4612122918174683832379),(1139,292766413452714010),(1140,4612122917624928018488),(1145,129206509478086),(1147,11806479223652350386231),(1148,102816485294234),(1149,1044962122311327951),(1150,14020088505352482938909),(1151,126035128903319903525101618),(1152,1040451924875927757),(1156,11437526317883373985814),(1157,4612208489316584456252),(1161,6789113473638415384724),(1162,127008090284239),(1163,127007486197961),(1164,1058472920723677391),(1166,194072191443003),(1168,120407194804366),(1169,8634116677871190270156),(1172,927825092632322126),(1173,396364601266266134),(1174,711654507394080798),(1175,571996609764109550677930729494),(1178,8670811983992618975386),(1179,175934075502657),(1180,15705161824),(1182,1040432681274695830),(1183,118210050654367),(1184,1040455773166624934),(1185,8523413693780991590574),(1187,11437499272096421175334),(1189,1044962121573064870),(1191,544971292730974230),(1193,12349530278),(1195,130307833036989),(1199,7600896314770914394139),(1200,1058472916629209118),(1202,113262180704314),(1209,102815008759950),(1210,13825220672),(1211,1687616),(1212,64987511270063823201181838),(1213,120410080772283),(1214,1040455773099507878),(1215,115459191160925),(1217,819740898450939932),(1221,13825949754),(1222,13825441889),(1226,119857237205085),(1227,87421577068602),(1230,981886983817895994),(1233,37783396492990288990240824),(1234,1687676),(1235,927827290380312637),(1236,8597025012095827361942),(1238,1585386929427513441),(1239,128656686399546),(1244,119854821285981),(1245,194069641224223),(1247,129207784300717),(1248,1053944579802652841),(1250,9039449585005080805432),(1251,981871586695684126),(1252,6825858307258097033247),(1253,4464634536726975143992),(1254,129207314800782),(1255,100616052662429),(1259,37783396492986988307603485),(1261,3911160149773885464603),(1265,120409074098346),(1270,819723859510845494),(1272,129205234262191),(1276,118209849516210),(1277,1040432681274720431),(1281,8523364137141049614495),(1282,11437499272096421175318),(1283,8375664084311025746090),(1287,15705358383),(1292,1067457027952148576),(1297,391848905400434713),(1298,1441235451695824951),(1300,777516413555760094553181634604),(1302,15705161775),(1304,14497276083),(1307,1425487),(1309,3579082729849721643039),(1310,13825212463),(1312,127005942538415),(1313,15436726319),(1315,128653061644312),(1316,128656686120984),(1321,127005942538409),(1323,157784281145373),(1324,8043744286519219970071),(1328,113643491624268673533354039),(1329,927841584031473721),(1330,4464548965584940310588),(1331,111829881506892948957519927),(1332,1053962166686457949),(1333,15436054575),(1336,981886981669904411),(1337,981883686357368922),(1339,83571206004825),(1340,85769960824925),(1341,927827291655610446),(1343,116010759012502),(1347,292764765795901465),(1348,37783396492990288788676637),(1349,65893172486485231494725663),(1350,194071923007543),(1352,103366643867802),(1353,11843354666614263267366),(1354,1562782060006227994),(1355,11585046203638290464813),(1357,15436726368),(1358,15436726396),(1359,7600770169994775822358),(1360,15705161848),(1361,1585335794821455960),(1362,128658297012282),(1363,128658296766492),(1364,128658297274458),(1367,15705161852),(1369,118209782366374),(1370,1058466322847604819),(1371,117660227149882),(1373,118210050850999),(1378,4612095881731566403615),(1379,945838393240854617),(1380,35738154688538),(1381,129207314800791),(1382,1058448729051619482),(1383,15705358400),(1384,1558296054712647757),(1387,175929981149225),(1390,126456319918127),(1398,1053962723153895575),(1400,126456118911040),(1401,1040455772025577647),(1402,391858252256043039),(1403,11879653422),(1405,819738700904136727),(1406,1414190210337841178),(1407,1044962122311065646),(1408,12765664863547799822362),(1410,11843201539279130247199),(1412,113261912113209),(1413,64684246675877799494352927),(1417,7708093146764150929878369727389722),(1421,1288112510515535901),(1423,102266795671609),(1425,1414215499172503594),(1426,127005338452137),(1428,37783174906860530037088278),(1436,119857371389982),(1440,12618009843414642122777),(1445,1425515),(1446,8043600154838469697559),(1447,1693453525650997364),(1453,981897974974750798),(1455,15436726392),(1457,88521357615256),(1461,711652308370792478),(1462,36574286205931623916429337),(1465,711652309981650974),(1472,13557268573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc11c838f0b91 0xd3446d81730a02 0x2843e4817a852b 0x176455b8aa28597) (w 0x6b41cfc68b099e 0xb2c5a585e71482 0x5ec14a85cf0bc2 0x35443043cb8142)) (q (w 0xc7c19082c108b2 0x195420a84170686 0x1414333867d02fe 0x6b413b868b099e) (w 0xd9409e8a4100ce 0xd41e8845681ab 0xa541e582cb01aa 0x23a206ac0a102f6))) (q (q (w 0x179c58f85d905da 0x15c41642778b9e 0xdd412685150522 0x9dc48a89230d66) (w 0x5ec05089150c36 0x2c7c1cf427781aa 0xb0606a85cf0bce 0x2ce33e80b30b99)) (q (w 0x5fc32a85450b99 0x20bc39242cb8cce 0x220441b82cb158a 0x934369844d0e82) (w 0x19f2190c0850506 0x13cc36442cb8596 0xdd604285cb106e 0xc8c55182e1098d)))) (q (q (q (w 0xb86042871f0b7e 0x6dc1e5c04f0cfd 0xb2c0fa837505c2 0x2141908231025a) (w 0x17f43be85f0810b 0x214096c5b50bfe 0x4b41dd80b2810b 0x9dc06882c1010a)) (q (w 0x21606a817b0142 0xa7c52081ad0a35 0x2741a9894101a2 0x175c32381f501ee) (w 0xc441fc409d8c8a 0x28648a823d0c72 0xdec40b883114e5 0x1d345298953102a))) (q (q (w 0x146c0d6863907f2 0x191405080d1053e 0x228405685d703ea 0x1a04ec647013a) (w 0x148c24d84ab0532 0xa7c0b8828f065a 0x344322863b0c72 0x1a2c25a84cf0f92)) (q (w 0x191c1b28a41035a 0x2282050c615013a 0x185404e80a1052a 0x27604285ef0426) (w 0x23ec17680e70d41 0x2962050c9151282 0x7d4594851b0d0e 0x175c10986150c8e))))) (q (q (q (q (w 0x191404e85bd036e 0xf82059c0850bde 0x1acc1448273028e 0xe245a5894b1246) (w 0xbb430d84170c82 0x34206ac915047a 0x1a3c06a812d8ae2 0x191c0fa88f70922)) (q (w 0x2742de81b70166 0x18542eb85ef0c8a 0x2ada042c213010a 0x34204ec2ed122a) (w 0x2ce17682f3122a 0x16ea06ac2b10249 0x15438e41258862 0x5ee257867c828f))) (q (q (w 0x1ef402084af1349 0x142164213815a 0x7541a3814109a6 0xc5c14883eb07ce) (w 0x1c8c469831d03ab 0x1e4040846909da 0x2b24373848d091e 0x1e5431281f50f46)) (q (w 0xd41eb85830c46 0x2141ca83650426 0x2a40eb42139316 0x12342258481016e) (w 0x2040ea40a98432 0xe5405a86e700f2 0x123427684690896 0x1c8c210831d042a)))) (q (q (q (w 0x7560fa8215091e 0x1204308804b0859 0x57459481f507b2 0x16e45848625091a) (w 0xd94146858304ae 0x9de216846484e7 0x262c109839504e5 0xadc391806e84e7)) (q (w 0x1ccc28d8785091e 0x7d41fe815d11ee 0x194c32a85bf0e4a 0x754312406f8c92) (w 0x9cc1eb85830f2a 0xc1c1b2898b00de 0x134a037c213010a 0xa441f683470b36))) (q (q (w 0x7561ca831d062e 0x1a8c15c812b09c5 0xa2c0ea87390842 0x1204276872303ae) (w 0x1884246848f00f2 0x7d40ae83950f46 0x75621785a28257 0x204066804b06ae)) (q (w 0x1b9459487e30f0a 0x3360fa83fd08da 0x188c17982fb01a1 0x9ce1238a368427) (w 0x9a413984e10b65 0xd7214cc06f010a 0x9542bb804d0df6 0x9ca12ac34d00f2)))))) (q (q (q (q (q (w 0xbcc495427380de 0x344139878302f6 0xa64037808504d2 0x91c2b885be82f7) (w 0x3440fa83d7006a 0x1bc04282690caa 0x5ee0bd86530532 0xa4413584bd000d)) (q (w 0x1c54377870b02e2 0x123424983fb0806 0x7d41b286dd0d22 0x19b4584424785e6) (w 0x9a431280d1048e 0x188c2e98619010a 0x1be037817b0c2e 0x290400cc0ad0031))) (q (q (w 0x29fc01687ce82f7 0x64135c0f70e3a 0x1b74246844b038e 0x179433e817b035a) (w 0xcdc05c86e88033 0x231a0bdc8c7063a 0xc7445f41c7866e 0x179c0e3855911ba)) (q (w 0x246406882f302f6 0x1532139c25b122e 0x71c2ec81f50716 0x6448b82730caa) (w 0x66037808504b6 0x155a135cacb04d5 0x3440278123038e 0x17942e5891902ba)))) (q (q (q (w 0x21412d89170032 0x113c449412380de 0x3440278393117a 0x96c04e85b31232) (w 0x6dc03c847084e7 0x2e42e6837f02ba 0x2fc2e6429983ea 0xa64158c2f30dd2)) (q (w 0x9cc48c80d108de 0x21412d89170032 0x2ca2091c12300de 0x344139c655009e) (w 0x17642df87251232 0x64042806f0246 0x66042806f0cb2 0x39c27a847d1039))) (q (q (w 0xba41c283e90082 0xc04451823b068a 0x111c2a18337071e 0x16d40ae85ff07fa) (w 0x17f404288dd0b9e 0x22f403c806a80df 0x1bc06882f3009e 0x1d8408285b507ba)) (q (w 0x17c42fe8085015a 0x1cea035c0190bd6 0xfba037c2bf00ae 0xf7403780d105e6) (w 0x9643b081050b6a 0x17f404280ad00d6 0x1ae00c85eb0be2 0x9fc29182551081))))) (q (q (q (q (w 0x26ec0b8828b065a 0xbcc3b080670b6a 0x1ac13485ff01a2 0x173c2f98581010a) (w 0x642f585f10bfa 0x17fc179817a80d7 0x96c48c891701a2 0x1ac2f885fd00df)) (q (w 0xa1a091c019010a 0x1ac12d8123003e 0x15da00cc0850032 0xd72035c34d0ff6) (w 0xb7c53f4123855a 0x1e3c52b8b1a82f7 0x141211dc1f500f6 0x1542984255911a))) (q (q (w 0x104c0d681c3127a 0x12741c483cf04aa 0x23fa12ac3fd06a6 0x6b427e89fb02ae) (w 0x187c10984f70822 0x2abc0fa83fd04aa 0xd4c24e80f70712 0x28b401a89af1542)) (q (w 0x196c2c681d48427 0x6dc0668aae83ab 0x26bc10987db02ba 0x33600c8aa11272) (w 0xa2c25182f90ba1 0x33400c888a8427 0xc0c0db80a0819b 0x2b5c2ee4255922a)))) (q (q (q (w 0x146c4e58505092a 0x254c1fe81ad0822 0x127407b83890bce 0x17642f0809d1696) (w 0xd4c2ed857f0bca 0x155c19b88dc84d3 0x12cc11c867d0476 0x9a433a8b4b15e6)) (q (w 0x8ee1a982c901a2 0x10442cd84db0695 0x1ba444682f30a0a 0x2d2c33b81f507fa) (w 0x6b40e08a41006a 0x70616480d105e6 0x12741c486a70451 0x19da114c3530592))) (q (q (w 0x70427b82291696 0xb2406882f304d2 0x6b427b41c18476 0x196c5a58a410cce) (w 0x34413482f30382 0x2a20e0c23b0592 0x7d41fe878d0736 0x29041c48655035a)) (q (w 0x7043278775093a 0xb2406882690476 0x2ca433e40a986a6 0x126402080570fb2) (w 0xef409241c18b96 0x496289842304da 0x19f40fa81290b95 0x17940e0812981a2))))))) (q (q (q (q (q (q (w 0x21400c80cd0152 0x179c1fe86a88383 0x334054809d163e 0x8a60e080850032) (w 0x24418e86fb062d 0x21d41798a890a7e 0x7d415883030072 0xbcc2e68a890a7e)) (q (w 0x6b428e8725036e 0x2a4114825501a2 0xd4c06681c1010a 0x141c2e640398032) (w 0x16fa11dc2f309ee 0x34401c823b04e6 0xd4c0e0822904aa 0x21400c80cd0152))) (q (q (w 0x17e41e881048073 0x41648082be8153 0x28424c80570fb1 0x28ea050c5b50bfa) (w 0xbcc0fc81b10b46 0x22ea0d8c5810be6 0xff40ae88ff089a 0x16d40d885fc8383)) (q (w 0x17fc1fe81c1095a 0x57405080d105e6 0x3341a980a90b6a 0x17e42fe85cf010a) (w 0xe601c85f10032 0xab40b981470219 0x2d2c050ca411382 0x6433a80850153)))) (q (q (q (w 0x6455040cd8072 0x27c0828534821b 0x27e48a82ed00f6 0xc0426784951449) (w 0xbb418e83370686 0x155c33e81f5094e 0x2142f28915013e 0x4342f281290b96)) (q (w 0x27e01c8653019a 0x17b2031c03900c5 0xe2418e8751119a 0x1c54377842b02e2) (w 0x124c24a83fb0902 0x7d436e8691091a 0xd452081ad155e 0x6404282f3145a))) (q (q (w 0x18c068898b0072 0x18e00c8939013e 0x2d42b2804b016d 0xf3c32d858d0426) (w 0x124c377848d0896 0xe6c3d440cd91ee 0x151c4af8a7b11fa 0x2442a4410d815a)) (q (w 0x1c8c066861f021a 0x6dc55788f7091e 0x42455740918626 0x2b44b2809101a2) (w 0x27c01c8019010a 0x18e00c893900c6 0x2992048c0a90bc1 0x129c2a940a983ea))))) (q (q (q (q (w 0x19dc054831d0662 0x6404880a11696 0x24604282c901a2 0x21404880a10ee9) (w 0x18c04f80390032 0xcc4253853e8123 0x1c7c2e688e3063a 0x1a6a066c3130b66)) (q (w 0x8d4305831d0cba 0x245415382ed105a 0x42439780d08213 0x24403180cd036e) (w 0x3360428039013e 0x105402083fb0665 0x245415382ed105a 0x1244382868f025a))) (q (q (w 0x19540fa88f7091a 0x3342ec85bf0e4a 0xe404f809100c6 0xf440334063810a) (w 0x24603180190bf2 0x42204fc06312ed 0xa9c17580570fb2 0x17c4048809f047a)) (q (w 0x18c04280390bfa 0xc7434f8170813f 0xd0c2538770819b 0x1e4436844b098a) (w 0x13c37d80cd062e 0xe404f80d105e6 0x2442da85f10bfa 0x171201cc08500c6)))) (q (q (q (w 0x12041f240638e8a 0xbe42db40858e0a 0x3ec23a82568123 0x1e1428981b7092a) (w 0x7d45af83fd11a6 0x2a6a04fc811153a 0x4ac2e240cd81f6 0x1b6a084c3d30cae)) (q (w 0x12340ae836d0e0a 0x95c30e85b90ef6 0x27c15e80cd0212 0x2d7c54d83fd03ea) (w 0x42601c8811153a 0x19f40fa883b0c89 0x2244211410d8bca 0x123c240872303b6))) (q (q (w 0xee408787a3091a 0x4a612d83af076e 0x179433e81f5021a 0x110a086c03906a2) (w 0x4ae2bf80d1156e 0x85c24787230b6d 0x3ec58f869b05f2 0x4b61fe85db0646)) (q (w 0x106c1f88ab505ad 0x16cc0688ab7009e 0x2942a04147963e 0x16cc0a386810dfa) (w 0x4b42eb825b01f6 0xe5401c85e707fa 0x10920a3c109021a 0x43401c8a7101f6)))))) (q (q (q (q (q (w 0xdb435541b18212 0x6dc47b87e3091a 0x7d41fe863f0b7a 0xe40d880fb0a7a) (w 0x6c60a38109021a 0x1f3c05c80790879 0x8ec06882a90d02 0x1eec06841c1836e)) (q (w 0x1e9418e837f0a22 0x10dc0ed80790632 0x27b40fa841f0a26 0x3ec08781c10b9a) (w 0x96c1d783b70772 0x4340a381b1115e 0x436084803906a2 0x7d41fe80bb05a5))) (q (q (w 0x6b40fa86d08177 0x18e4349846d0b7e 0x4342ec86530caa 0x107c57e84e2828f) (w 0x123424784810e46 0xca419381470dba 0xe5431c86930176 0x19540fa865307fa)) (q (w 0x43432683d50bb2 0x19540fa81290072 0xd44084810d0bb2 0xe40af80bb8072) (w 0xe405d85a68213 0x12c47f81d4821b 0x2ca43c2848f0102 0x5740db88f708da)))) (q (q (q (w 0x4341fe80fb00c6 0x2ec552810903ea 0xe405d80e30072 0x130a05dc5ff0103) (w 0x2bd40684109865a 0xa0c3dd85b50462 0x150c148837f15e2 0x199403d87cf04b6)) (q (w 0x2b3c45985cf00f2 0x13d203dc0810072 0x6e4231410d8d7e 0x77441784130022) (w 0x113c24187410d1e 0xfa41b380b5089a 0x1eb40fb81f9021a 0xc8c07d85b502ba))) (q (q (w 0xf341fe85cf0be6 0x2172008c5f707aa 0x12140ee831d0902 0xee407d85b502ba) (w 0x96c1db83af021e 0xd4403d80110bde 0x17f405d83fd0b9e 0xe40408acf1166)) (q (w 0x1b6a008c0810be2 0x59c200407b81d6 0x2ee23781708103 0xaac02b8a311189) (w 0x43635d822e81d7 0x4a648481790335 0x16b4067807b0851 0x1ee04181290096))))) (q (q (q (q (w 0x33e1ad8359083d 0x1ea0a3c0fb0bb1 0x11ec10c81bd03fe 0xa44568407b8926) (w 0x1042d682e50a46 0x2a8c10d82ed05f2 0x15fc2ed85d90646 0xad42f281470b66)) (q (w 0x1ec21a83a30dde 0x15fc2ed85d70106 0x17942ef81470b66 0x2a9440880790c7a) (w 0x7fc219812880f7 0x4a6058820f089e 0x131418588951545 0xc8c226844b0e82))) (q (q (w 0x4a40208179816a 0x17642f2857f0bb6 0x2c7c03d85b3073e 0x179c2f285df028e) (w 0xf6a094c0390022 0x1bf40d8c78507f6 0x179c2d2821d0172 0x1a7405d41b984b6)) (q (w 0x17640dc80d110da 0x2c7c03d81290bae 0x2a942f381470b66 0x4401c85e51022) (w 0x6dc23a8b0880f7 0x51e07d86548253 0x51c2e687210c1d 0x190a0a3c0390cfa)))) (q (q (q (w 0x1e447341b980f2 0x6f62d2821d0ab2 0x6dc42b864b10d9 0x1af423e80fb0b9a) (w 0x195405d84cf092a 0x2a740af81bd01a2 0x4401c867d028e 0x16bc322414780f6)) (q (w 0x1ec0a380110ca6 0x18e44e486d0837b 0x16f20e0c1f501f6 0x8ba0eac1b70b5e) (w 0x4ea0edc2bf0fba 0x12c2b282ab0b46 0x124c37784c10082 0x16f42c38723019e))) (q (q (w 0x75436e848f06f2 0x123422580b503ea 0x43209dc1d50dba 0x2b12086c2ff046e) (w 0x70409d86390e4a 0xe403d8147037a 0x21542de413b8022 0x220eac2f3036e)) (q (w 0x161c31d85bd14b2 0x2617981d507e6 0x18e42df87250795 0x51c0de81c10012) (w 0x4ec068803900f6 0x4e425b89f88013 0x87418a802d07b6 0x9c105402d84b6)))))))) (q (q (q (q (q (q (q (w 0x4e603c80b1086a 0x6a40b380f101c9 0x20439b413b834a 0x10402285350276) (w 0xf1401680d10272 0x155a0b3c63d04b6 0x6a603c85a511ce 0x6a4068888310d9)) (q (w 0x18f403c81670b96 0x169c5af83d5006a 0x10220b3c1f50cde 0x55c30583f7063a) (w 0xa9c107819b00f2 0x66c02082408337 0x1c140fa82a70626 0x1b742478723091a))) (q (q (w 0x6a60dc820e8337 0x66c068878305e6 0x2a6c06681290dba 0x51c004816703ea) (w 0x4a601c801100f6 0x10401581390f9d 0x2040e480e48273 0x112c05b80450a56)) (q (w 0x4ec0d686dd091a 0x3ec01680d10272 0xb612d83c503ea 0xc540db831d0361) (w 0x20612d821d0626 0x2c605880791179 0x4e6392891d0175 0x112c37780bb0e21)))) (q (q (q (w 0x4e436e848d0926 0x4a4016808101a2 0x51c004816703ea 0xb601c801100f6) (w 0x2b2c06880d90489 0x231c18e80a9055a 0xd452183d50c9a 0x51c0048167005a)) (q (w 0xb601c801100f6 0x344179875f0351 0x18c06e88f7036e 0xb41a780e301f6) (w 0x7d401c80ad02ce 0x44004807b028e 0x1c02016c5ff0013 0x434290407b8646))) (q (q (w 0x1ec020804305ba 0x1034068407b832a 0x22cc07d85b500f6 0x17c42f785cf0646) (w 0x2401c85fd005a 0xe40048acf0022 0x22cc00f89cc805b 0xb401c80090022)) (q (w 0x2601c8009159e 0xb94174829b0319 0xbcc34e80b08023 0x4200fc25b0176) (w 0xff43224011857e 0xb3a016c3e90c8e 0xa41da40398a1a 0x227c0ed407b8056))))) (q (q (q (q (w 0x2a61178237057e 0x299a056c0e70495 0x14a2058c0510f22 0x1bbc4d6410d8496) (w 0x4e61798a888253 0xb60ae8a670059 0x188c494803707c5 0x188c5ad8170806f)) (q (w 0xbb448a86828277 0x152c29d80fe828f 0x6363f5803482cf 0x251a0cac1bb0dd9) (w 0x19f40dd841706da 0x133c23e85370ce2 0x191a0cdc4c90d1e 0x18920d4c537106a))) (q (q (w 0x65629b867d032a 0x104a0a3c1470f11 0x5741fe89470446 0x3c607880348363) (w 0x7208fc11f0069 0x52c01a401d827a 0x53e0a780348297 0xd2090c13d0241)) (q (w 0x3dc01a415182a2 0x5260a4803481ef 0xd200bc0170069 0x50c01a4145828a) (w 0x6e63e080348287 0xd20ddc7c30069 0x1b3c01a41bd8e96 0x75623580348383)))) (q (q (q (w 0x250a07cc13d01f1 0x1be401a41db827a 0x84e4df803483bb 0xd210dc73d0069) (w 0x1d4c01a42239192 0x8ee13080348453 0xd2120ca030069 0x4f435c4245940e)) (q (w 0x406080803484c3 0x1c6a134c13d0ff1 0xecc01a4273827a 0xa6656680348517) (w 0x13320b5c16b0069 0x4f43b6429b827a 0xae61cb8034854f 0xd2160c7e50069))) (q (q (w 0x226c01a42cf93e2 0xb7e592803485a7 0xd2170c9fb0069 0xcd401a416382c6) (w 0xbee296803485d3 0xd2180c6010069 0x135c01a431189be 0xc8640080348627)) (q (w 0xd2199c9350069 0xec01a4137826e 0x1d603a80348077 0xd2011c0230069) (w 0x9e401a43358a66 0x3f607e803484f3 0xd20fdc1fb0069 0x4f42cc40138026)))))) (q (q (q (q (q (w 0xd2e09e839c866f 0xd21abc6610069 0x37c01a43598d2e 0x3ce079803481bf) (w 0xc3a0d0c1a10069 0x55401a430f827a 0xd7625d803482ab 0xd206cc13d01b1)) (q (w 0x149c01a413d86d2 0xda622d803486cf 0xd2135c26b0069 0x21401a40a18142) (w 0xd14533834c806b 0x139440d824a810b 0xde637780ba86eb 0xb12043c08701ad))) (q (q (w 0xedc1d7810f0772 0x2ce43c240d784b6 0x1d52162c57b03ea 0xd443cb82c501ae) (w 0x15842bd81f502ba 0x240c9886f0ac6 0x20405d80d086f7 0x15e436e84930dde)) (q (w 0x158c2b081f510de 0x206004856d0012 0x14e457e807901d5 0x108c2d5826d09c6) (w 0xfec2b484810e46 0x123424782ed05f2 0x1b741f987850c0a 0x14642b5886f072a)))) (q (q (q (w 0x15b40fa85790d9a 0x15ec0408b390ac6 0xdec3aa80090ac2 0x1aba040c0090326) (w 0x1e410d40eb818a 0x281401a837b8082 0xe2e39f80d0870b 0xbfc054438f85da)) (q (w 0x14843ec81868153 0xff44eb8543018a 0x16a20c3c3230326 0x86c0e0818d075a) (w 0x111217fc01700c2 0x3ac2a181150172 0x105c1b6824b0a42 0xe5e1ea82e90b9e))) (q (q (w 0x150c08a80b90145 0x1a3c1cb87d901d6 0x131c264844908fa 0x3441798171099e) (w 0x17bc191818705fe 0x64c1ea86af05d2 0x17fc2f885f70102 0x130a051c8b30b9e)) (q (w 0x29dc1ff8417051e 0x7bc27d80eb169e 0x10f401a80b903e2 0x64c030821b00f2) (w 0x5742c98017036e 0xdec21e40358bce 0x6dc2ac8759045a 0x1241a08170822b))))) (q (q (q (q (w 0x45407585370336 0x6dc01a80d102fe 0xd633885e7002e 0x1d643bb82ed0e71) (w 0x86c04480970e7e 0xde43bb418780c2 0x1d6425c80bf0926 0x1a20cdc1b70ab2)) (q (w 0x14dc1b3864706e6 0x3440bf819b01d6 0x179c3388035030e 0xd604080a3036e) (w 0xe5409689cd0bad 0x2241d2412d802e 0x184176821b0d0a 0xdac03441878e7e))) (q (q (w 0xd9c28f85d709d2 0x1754342854101d6 0x177c096818701a2 0xd404080a3036e) (w 0x35c38c863e80d3 0xd440ae83fd0362 0x3ac1b6810c81af 0x2ec1f987770c7e)) (q (w 0x34417980bf14c2 0x1a3c37780d7030e 0x124c38284ed0e46 0x7d4246848f0922) (w 0x20401a806911ee 0x2c4a01ac0a3036e 0xc542a88079063a 0x1a612d85a5043a)))) (q (q (q (w 0x2a8c341805b0151 0x34406c80690c7e 0x2ec1f9863e80d3 0xf5406b806905e6) (w 0x13b4391868f0dde 0x124424987050902 0x23dc0fa848d091e 0x20401a8a6b15ba)) (q (w 0x2a7401ac0a3036e 0x162c00282b280d3 0x251c3088427065e 0x57404f8b290362) (w 0x13b42408705036e 0x33c248868f091a 0x7d447b848f0e46 0x25c030836281af))) (q (q (w 0x1bac356852481b3 0x187206cc28d01b2 0x12ac456836b04fe 0xfcc197832d0a46) (w 0x344179817114c2 0x1bbc06780d701b2 0x124c38a87230d1e 0x7d4246848f0922)) (q (w 0x20440db806911ee 0xd604080a3006a 0x123415d87150e0d 0x6dc42b80bf0d22) (w 0x86c0878b2280d3 0x111206bc0610382 0x3ac2a68777094a 0xdb443340d98bb2))))))) (q (q (q (q (q (q (w 0x36429582330496 0x1c0c06b80d1139a 0x120454d83d507a6 0x7d4246848f0e0a) (w 0x1764326865511ee 0x64c05181b7006a 0x1e43cf40358102 0x2d7c240821b030e)) (q (w 0x19f40fa8219091a 0x86a051c0610bfa 0xbb41c58b5f0e56 0x344030867d03ea) (w 0xd42fe80810bca 0x3ac53c873881af 0x28c3d380d716be 0x19f42f281f501a2))) (q (q (w 0x20401a85fd0ca6 0x1fc31940a38326 0xb0c13680eb09c6 0x20dc551842305de) (w 0x1bbc00b89cd0c8a 0x124c5af84810e46 0xe5410c848d091e 0x35e33e81f50ca6)) (q (w 0x273403f84451139 0x5c075855714f2 0x19f40fa865316be 0x20405180d70f4e) (w 0xf5401a85fd0bca 0x155a01ac0350cde 0xfa2040c645025e 0x86a051c35b06aa)))) (q (q (q (w 0x123402084810d62 0x35e0fa86dd1652 0x14da06cc08304cd 0x120454b410d8152) (w 0xee421c410f89c6 0x4b61db83b1049a 0x12d40da80490d6d 0x1a62097c1a90a6e)) (q (w 0x3ac2908afb05ea 0xba42b141878a86 0x2cc27b857a8363 0x15840c985790f6e) (w 0x70601a80190ac6 0x123415b826f021d 0x7d427b85850f0a 0xe542bd879711ee))) (q (q (w 0x28a2087c15d0af2 0x118423280ef01a6 0x43c2b140ef885a 0x64c2bc87b70ac2) (w 0x1e02087c0350032 0x231c2e941ef8112 0xc74191828d0bae 0x17640f7843f03e3)) (q (w 0x3440f889ca8433 0x2c7c2f285d90432 0x180c2a041f18326 0x179c1fe81f10172) (w 0x17642f285cf163e 0x21e457d41f18326 0x1054282847d140a 0x17fc06883fd05e6))))) (q (q (q (q (w 0x1f6210cc19303f6 0x17f40c9821910f2 0x17fc09c80d08433 0x17c410c854303f6) (w 0x43c0f880350bfa 0x87613c898c8433 0x23dc06b81290925 0x7bc0db8135043a)) (q (w 0x184415984268253 0x11c24084ed04de 0x2ca424685850f0a 0x195447b83fd03ea) (w 0x4a429585890c92 0x11e0db815d03de 0x21e40ca8367025d 0x6dc0ae82f309ee))) (q (q (w 0x23dc16884f68253 0x3440948655025f 0x11e0db815d008e 0x1844065800501dd) (w 0x1c142408947140a 0x11c05c8857091a 0xd41b28395036e 0x86408781f102ba)) (q (w 0x75406a8458800b 0xa34311845d031a 0x143318653051e 0x43c01a8365072a) (w 0x298407387d2800b 0x1a3c36d82d5010a 0x1244382871509da 0x5741498217091a)))) (q (q (q (w 0x13b40744047836e 0x7e426784c508fa 0xff44858aa303ee 0xe5448c85ff0bde) (w 0x5742f9858106ca 0x96c0468132810b 0x2a242f7854301ab 0x21406885ff0e86)) (q (w 0x17c41eb87610166 0x158c2fe85cf000a 0x175a042c0350032 0x1a6c18e8323118e) (w 0x174c04e85e707fa 0x3a62f28b1f0bb2 0x642b681c10acd 0x4fc36d40ef806a))) (q (q (w 0x7d4382848103ae 0x64c12b8625091a 0x184398410f87ae 0x1ec424684ed07da) (w 0x5740c98255068a 0x11c06a86468253 0x34432a817f0336 0x43c09480d1025e)) (q (w 0x3bc0ae8035036e 0x1912023c00507ae 0x245448c82ed10aa 0xdfa06ac3d70c46) (w 0x20e4090408d811a 0x1e941bb83a704ea 0x23446e87cd100e 0xc1c12d8273122e)))))) (q (q (q (q (q (w 0x120430880b0811b 0x2ca414b848d09ea 0x2c60fa815d0dba 0x127c21883bf0d45) (w 0xb2087c4d309aa 0x6bc087834702a6 0x3fc17780b10366 0x3440468645106e)) (q (w 0x194c311867d01aa 0x3bc02385910cc6 0xd941ca819301d2 0x141eb8085006a) (w 0xb618e8784800b 0x11e02880ed033d 0x10416c823101f1 0x5242ca86f0810b))) (q (q (w 0x2c4be802b0186 0x1fec40280e506ae 0xd341098101053a 0x1ae03581228017) (w 0xfec385803107e9 0xfa046c34d1396 0x55c2508543018a 0x8e407c403f8a02)) (q (w 0x21401f80b1845e 0x1c5404681ad0fb2 0x2a8c26784c5086e 0x17bc17988db0646) (w 0x173c2f887610bfe 0xa7401c80d1069a 0x1ac00c89610016 0x175c191808c8073)))) (q (q (q (w 0xa7406885d90bce 0xa94385403f80d6 0x6dc20a808587f6 0xd414e80d105e6) (w 0x2360db86a7000a 0x2d6c058c8db0161 0x2342fa83fb1396 0x1ac14e80d1069a)) (q (w 0x25840c9800b07ae 0x6dc01a80050032 0x75c09f8198811b 0x12340ab87050902) (w 0x2c40fa88f70a02 0xfc04686170caa 0xd341eb8039036e 0x1400c89610016))) (q (q (w 0x1e1201cc193006a 0x21a01fc1f5010a 0x11c0eb81d90222 0x6bc3ff87050902) (w 0x14040ab803f0366 0x7d41eb86230162 0x17f42c886630cfa 0xe432288370bca)) (q (w 0xa74068834d00d6 0x1400c89610016 0x1eba002c193006a 0x86a00cc0e70712) (w 0x243cb4035812e 0xfe00b84968073 0x2482023c239045d 0xa1437b406b802e))))) (q (q (q (q (w 0x175c4ce82930156 0x1d242a080d100d6 0x21600b85d901d6 0x21e0028627092d) (w 0x6dc0ae87050709 0x2a54580408d802e 0x102c322807f03e6 0x2ae075806b0aae)) (q (w 0x169c26581b701ad 0x283c567815f0012 0x2c6002836f154a 0xbcc197836b00d1) (w 0x37406880bf14c2 0x38c058834f060e 0x1c8c06784910d1e 0x7d42d388f7091e))) (q (q (w 0x140af8acf154a 0x2a8c0b8838e8187 0x19ac0618aa914d2 0x124c37780e30162) (w 0x57c00484cb11ee 0x142d38aa5159e 0x35611881d48187 0x2fc179832f00d2)) (q (w 0xd3c18380dd01a2 0x1c8c06780e30162 0x2426588f7091e 0x7d42d3836f141e) (w 0x140af8acf154a 0x51c0628aa680d3 0x1a45548aa300da 0x1c8c37780c3079a)))) (q (q (q (w 0x123c24984810dea 0x1abc07188f7091a 0x57c00485a70996 0xdbc5528a0f159e) (w 0x1b7c1c64069800a 0x34419181868163 0x6c40fd8a890bde 0x158c2f883d10166)) (q (w 0x17e444585ff0bfa 0x1a400281930b9e 0x35427240c38012 0x1a6c068851f07e2) (w 0x27413c808507fa 0x2c7c2ec856107a2 0x17844d785e70bca 0x1400480690326))) (q (q (w 0x1241a040858186 0x3ac26281710a6e 0x5c0db808d01a2 0x19f42bd8279022a) (w 0xe02046c655155e 0x75c07381130f26 0x120434789470f8a 0x1b7424684910e0a)) (q (w 0x141a9800900d2 0x2a8206ac1f502ba 0x35443781b704f2 0x1400480690326) (w 0x161413782b281ab 0x44c1fe88d3084e 0x75c30880a30196 0x13b439189470f8a))))))))) (q (q (q (q (q (q (q (q (w 0x123c02887050902 0x1436e8b29091a 0x1460fa815d0012 0x6dc3d380ab1541) (w 0x354068805110de 0x1a40028193011a 0x2140ae80c30012 0x1e7405984f680a3)) (q (w 0x28b43b986770cea 0x30c042805107a2 0x125a028c069000a 0x150c0758521015a) (w 0x10dc37a872300da 0x133c26284c708fa 0x7ec2f780d11546 0x17c405981b1002e))) (q (q (w 0x222c2ff85fd0ac6 0x1a400285cf0bf2 0x9e403440858012 0x21a046c005135e) (w 0x147c04680d10092 0x5c342854101d6 0x2c7c2ec8561013a 0x140c989af0bce)) (q (w 0x126042800900d2 0x2e405f806b0eed 0x14557865510f2 0x288c073803e80d7) (w 0x9e4068806b0a6e 0x14557867d0af6 0x1ae042800900d2 0xd0c043c31d094d)))) (q (q (q (w 0x1a14377856b0a72 0x1b74059849307e6 0x21bc2bc856d0eae 0x2403480050326) (w 0x214024806b00a2 0xe6413e8252811b 0x12a41858309001e 0x9b444c85230522)) (q (w 0x2a8c21182ed05f2 0x16c2a7888f0646 0x24a2007c1f5019e 0x16e55082fd148e) (w 0x223c1fd831d024d 0x16c1f986910686 0x1bd439186ef001e 0x123424784930902))) (q (q (w 0x24e455081b711ee 0x562007c1f504f2 0x108c14784070736 0xbbc33a8a790f0a) (w 0x123424081f505e6 0x16e36e848f0e46 0x16e02d86850749 0x21640fa888d0249)) (q (w 0x260c331859114f2 0x6dc0d781b30f3a 0x16e0c980eb00b6 0x2d0402080350a51) (w 0x1c540ea823105b2 0x1e2436e83f3091a 0x3c068805b0fb2 0x144042804900d6))))) (q (q (q (q (w 0x2340c9800500d2 0x1b4490863880b7 0x193c00b80eb0a9a 0x14ac1ba841680db) (w 0x1c8c347806d0f12 0x1c1424087150dea 0x1b74246848f0922 0x34402d87250ca6)) (q (w 0x124035808d001e 0x140348051010a 0x9fc268405b8326 0x17b414882d50a46) (w 0x223c1ad83fb0902 0xc741f8832d065e 0x2fc1f98691091a 0x2a8441581b711ee))) (q (q (w 0x3c068805b1272 0x12403581f5011a 0x1441b28005010a 0x21c2a9400f80d2) (w 0xfcc34283430c82 0x1e7424980b30dde 0x178433b86070cea 0xf4451687730bf2)) (q (w 0x1440028193001e 0x2bc42f8400580d2 0x12600284d8801f 0xda2028c1ad0cbd) (w 0x17c01a405b80be 0x5c02f80c0806b 0x1ae121828880d3 0x157a02dc01700b5)))) (q (q (q (w 0x1426c80050012 0x242bc80fb00db 0x2d8a042c0090ada 0x8bc10d80690792) (w 0x5c02f82dd046e 0x175c09585e680d3 0x18e2043c5e50bb2 0x2363298655109a)) (q (w 0x23407d80810cf9 0xa1c044824d001e 0x34402f821b002e 0x1b40428367010e) (w 0xc14172400f84f6 0x8dc017822b12f2 0x3c16e80690446 0x21402f821b002e))) (q (q (w 0x1ce4071400f80da 0xb9405c877705da 0x1b64567802f0112 0x3c01a806b00ca) (w 0x3e042801700da 0xae2034c7df00d5 0xbc40c818301e2 0x5c02f821b0446)) (q (w 0x1ac01a806880d7 0x1b40078085002e 0xd6036826b001f 0xe401a80510589) (w 0x3c00480670ac2 0x3c036805b00da 0x7d40d6862c806b 0x19c2bd80390cbe)))))) (q (q (q (q (q (w 0xd41a98aff0712 0x15842bc800f00da 0xd424b80170012 0xd6036800f01ee) (w 0x15b201cc06b12c1 0xe0c02a8b731546 0x1bbc2bd856b02e6 0x15842bd86dd0926)) (q (w 0x34432f81ad00ce 0x2401c80a10f92 0xfc007806d006a 0xd407b80090072) (w 0x384007c06d001e 0x193201ac0490012 0xf5401cc66f01f6 0x13aa01ac035001e))) (q (q (w 0x258448c857b138e 0x1ba4237856a807f 0x3442bd81f50886 0x9ec2b680b3007e) (w 0x15842ad856312c2 0x15d400480350af2 0x136401fc009001e 0x6b44014005800a)) (q (w 0x34434d8065105a 0xff42f784430646 0x9ec2c085ff00de 0x12601a80b3007e) (w 0x201c3e7837d14fd 0x3c139805f012e 0xf2028c03f006a 0x3243f981cd002a)))) (q (q (q (w 0x2f44798071043e 0x29fc401802f01ea 0x8f448a8065105a 0x56028803f006a) (w 0x123424d8715000d 0x14dc0e182170b86 0xc7c3bb808908fe 0x199c32380ff0526)) (q (w 0xfc1b2827b0b26 0x2cc00a80d100a2 0x1e0028049006a 0x6b42a580c508a9) (w 0x2a2427b874307f2 0x21c068800703ea 0x9ec028803f002a 0x1402480350166))) (q (q (w 0xf606289ce800f 0xff401e82cd0a55 0x17c4046865503ea 0x5404380d1000e) (w 0x9ec0028051007e 0x1fc15a820a800f 0x51c02c803d0676 0x26e414981f501fe)) (q (w 0x17f42c886530cfa 0x34404380070c8a 0xd9413d8051002a 0x1e01a8005007e) (w 0x1400382950069 0x56458800e800f 0x1dfc2984049800e 0x13dc54481c30aa6))))) (q (q (q (q (w 0xf442f0867700be 0x1c00780b30092 0x126002803f006a 0x124028c3d10ce9) (w 0x19da024c007001e 0x2cc2f08a6909d6 0xd40038049002a 0x3c028800f07a2)) (q (w 0x1c0078773000e 0xab420287a0802b 0x1600a8005007e 0x178432088550ced) (w 0xf4400780b31162 0x1401a8007001e 0x1c007877300a2 0xbc2003c487000b))) (q (q (w 0x2a6a004c009000a 0x1062007c8b3013e 0x2d7c54d8a9d0272 0x1c3bf80d11022) (w 0x560368059000a 0x5401e8777001d 0xb32007c06d000a 0x2a7419e81f507fa)) (q (w 0x14459881116be 0x1e007806d000e 0x22cc54d82bd013d 0x1e0048005000e) (w 0x210a007c0710399 0xbec14583910236 0xcd402f813d01ca 0x13fa00ac0f70012)))) (q (q (q (w 0x5ec172813d001e 0xe1c18880650482 0x3dc00a83531086 0x1c004800500da) (w 0x3e0028974800f 0x1c8c469830f14f5 0x18940fa87a3091e 0x3c1eb85d30c46)) (q (w 0x1c0368009000a 0x1e0038005147a 0x1403680cd16bd 0x17c40e985fe801f) (w 0x143b040158bfa 0x3c1ae8008806b 0xd401ec06d000e 0x2400385e2806b))) (q (q (w 0xa7412380d08013 0x189430b8009035a 0x28b42e986230c32 0x1401e803507ae) (w 0x16036800f000e 0x1ec43374007839e 0x1412d860c8013 0x96c3868351001f)) (q (w 0xc412f4035800a 0x1201ec00503d6 0x81c002403f82d2 0x14608e80048093) (w 0x1202cc11f0009 0x26c002405b82ea 0x1a6049800480cf 0x12035c0990009))))))) (q (q (q (q (q (q (w 0x22c002406d83c6 0x1c604a800480df 0x1203fc08f0009 0x7a4002408183ca) (w 0x21e0f38004810b 0x45a044c1eb0009 0x464002408b800e 0x23e0ef8004811b)) (q (w 0x12049c2090009 0x1cd4002409583c2 0x2663b78004812f 0x1204dc58f0009) (w 0x1efc002409d904e 0x2862298004813f 0x12051c45f0009 0x1c4cb40ab91c2))) (q (q (w 0x2ce4b98004815b 0x1205cc1dd0009 0x1b8c00240c18c6a 0x32e49f80048187) (w 0x12066c78b0009 0x225c00240cf8ca2 0x35e33c800481ab 0x1206ec67b0009)) (q (w 0x1a5400240e992f6 0x3be1b0800481d7 0x12078c2450009 0xd24002410f84c2) (w 0x44e36580048223 0x1208ac4730009 0x9a400241178b62 0x46e55d80048233)))) (q (q (q (w 0x1208ec2990009 0x165c002411f9522 0x48e0b580048243 0x12093c29b0009) (w 0x1eac0024129854e 0x4be16780048257 0x12099c2d30009 0x2bb400241398636)) (q (w 0x4fe0c28004827b 0x120a9c7c70009 0x41c00241598cd2 0x5760b18004820f) (w 0x120b1c4770009 0x1f8400241698fa2 0x5d6180800482d7 0x120bdc9a90009))) (q (q (w 0xc4c00241838ffa 0x61e4f18004830b 0x12000c0070001 0x4dc002418d8666) (w 0x64e2878004826f 0x1201dc03b0009 0x1d4002419591f2 0x8e011800480eb)) (q (w 0x1207ec0fd0009 0xcc002419b8aba 0x4e00980048067 0x12029c0530009) (w 0x5bc00240df81be 0x67e0d0800482df 0x120d0c7b90009 0x88400241818302))))) (q (q (q (q (w 0x70619c80048363 0xa0e1c4410009 0x145c0024003800e 0x30c0dd80e4800b) (w 0x30e15683b4800f 0xbcc18e8159037d 0x6dc1fe851b0f0a 0x18c56785a702be)) (q (w 0x38c04381ed00b2 0x6dc3c341bb80b2 0x2a9c56783fd0662 0x38c03185a702be) (w 0x6ec02c81cf80d2 0x30e02c834f0186 0x169c0af81b70d69 0xc404f831d00c6))) (q (q (w 0x84456780e301a2 0xc4074809f101e 0x30c047806d0052 0x23e061805b00b2) (w 0xd4033801b0301 0x16d44368562806b 0x27e24a86bd042a 0x30e02d80670111)) (q (w 0x39440782c102a9 0x654044803105f6 0x3f604781cf01fa 0xd604780c3006a) (w 0x23e2d380fb01c5 0xd601a80c381be 0x21a06fc05b0101 0xcbc08441bb9462)))) (q (q (q (w 0x1c8c347841d0826 0x123c24881ff03fa 0xff40db82170b0a 0x161c31f86470bde) (w 0xa040c041098b7a 0xc34148807905ce 0xb8a0e7c24d0612 0x60409c82810062)) (q (w 0x2dc0218537049e 0x1cbc24680d10896 0xdc42ff81b7042e 0x1040e741d580b2) (w 0x34435e86f5016e 0xbb417985130a16 0xff41918849083a 0x73c0ea85cc839f))) (q (q (w 0xec41db83b90212 0x42602c802306a2 0x2dc02080a91699 0x1cbc24680d10896) (w 0x16f42f781b7042e 0x4320e7c05906e2 0x112c05b80410086 0x17fc0db8217091a)) (q (w 0x5e60138178821b 0x28403c8023021a 0xb2c2ff410d80b2 0x22ec22584c51546) (w 0xdc408680d105e6 0x4240e780a100f2 0x43601a80590046 0x164050807902f1)))))) (q (q (q (q (q (w 0x344435817082f3 0x4342e6832302f2 0x4240508079039e 0x42602c8023006a) (w 0x144c437868b0ac5 0xec43cb83b9083a 0x4362bd805906a2 0xa4417681a701a1)) (q (w 0x1bbc1858aa302e2 0x85c24684930dea 0x28403c886f0ac6 0x15ac4e3857b021a) (w 0xd402c80230212 0xca419384c28213 0x1c8c347841d0826 0x123c24881ff03fa))) (q (q (w 0x1c942f882170b0a 0xd441d883fd0772 0x18e432a85890c9a 0x14aa086c0590046) (w 0x2dc02080430152 0x1cbc24680d10896 0x43439285f1042e 0x15b42df805906e2)) (q (w 0x2e2054c0350212 0x104233410986a2 0x85c246844b016e 0x4365af88b3036e) (w 0x10d426280050275 0x43406888bb0896 0xf4c2dc40058212 0x2a43aa80050b8a)))) (q (q (q (w 0x160548a9b006a 0x7b4176807f0375 0x1e1434d8aa7037e 0x2b3c0db80a51396) (w 0x2aa40af83fd0646 0xd400280a98b4e 0x6fa086c00500c6 0x169c1a782f302d6)) (q (w 0x6dc4748aa88277 0x169c0af8acf0276 0x18c0868005006a 0x1600280e3000a) (w 0x16405c80fb0045 0x4b4149862880c7 0x286432a877713f2 0x1fc04081ed0516))) (q (q (w 0x164002811d02de 0xd431c8351027e 0x1401a835100c6 0x12dc27383588103) (w 0xbc0d280eb0312 0x4ac06b827b004e 0x164040810702e6 0x169a01ac005006a)) (q (w 0xd4047408181f6 0xe841f64005800a 0x5f412883090002 0x1bd42768723009a) (w 0x1314263869f092a 0x632000c293099e 0xa436a80bd014e 0x84c09c81330062))))) (q (q (q (q (w 0x141a880fd00d6 0x42400b8174806b 0x13405484d8809b 0x1340718005006a) (w 0x86a01ac005006a 0x1ac0c2834f00f6 0x6141b78005006a 0x136002803500d6)) (q (w 0xd400280710309 0xd4009823a806b 0xd41b78005009a 0x202026c0c3006b) (w 0x9ec083835100c6 0x2b40c080e280c7 0x62a031c01700c6 0x1340318a9b00e2))) (q (q (w 0x1a002c035000a 0x24b42b14007832a 0x454156848a806b 0x18e156825e809b) (w 0x9240d0827102b1 0x13140e9407b922a 0x112c2ff85430be2 0x1812040c8bb0ae2)) (q (w 0x1d414080811702 0x18ba047c14f070e 0x2a62ff85f10ee2 0x2a442b81b71609) (w 0x1af409282a0815b 0x13c3cd88bb0366 0x17f433e867514f2 0x2b433185910ca6)))) (q (q (q (w 0x15e43d9857a815b 0x2b42b6856310de 0xe9404780e70292 0x404072811102ee) (w 0x7b4046805906a6 0x16fc19886e8811f 0x172c2e6853f0e3e 0x140a183de815b)) (q (w 0x44404780ac8187 0x1641a9810101ca 0x23e06881ed011a 0x1641a9807b0186) (w 0x52414440c3800a 0x83a06bc23d1282 0x2a415881b70ed2 0xf1a071c04f0eee))) (q (q (w 0x19142ab829300fa 0x514144823101c6 0x1ddc056808f0c0a 0x23408080e50222) (w 0xd4c06b80d103da 0x1404380c300b2 0x23e14f86c480fb 0x404072803f00f9)) (q (w 0x1641a9808d000a 0x244c3c4883e80fb 0x7b43ab80ad009e 0x3940c780490396) (w 0x23402c83530202 0xa4409e82a901a2 0x16403e800504be 0x222c0528aae8187)))))))) (q (q (q (q (q (w 0xe943bb8aa10fb6 0x2abc43488d281d7 0x215c2478723111e 0x12407540fb9116) (w 0x40407280870186 0x1402c835300fa 0x19cc557407d811a 0x123c3918939111e)) (q (w 0x2a843ed888b10ae 0x16f4396853e8187 0x157c2e385cd0b72 0x3ee16d80fa81fb) (w 0xd4c080803f01c9 0x16403e808d000a 0x2a42b88604807f 0xbac4bf80ad01a2))) (q (q (w 0x70419a821306fa 0xc401481ed01ca 0x4dc09c8133032a 0x1f601f800505be) (w 0x2b2080c01b02a1 0x1e12071c0d101c6 0x15ec3cb85390656 0x4262b1886f0ad6)) (q (w 0x1812086c03f0111 0x34418e80ad0102 0x39403d83170126 0x65401181ed0062) (w 0xd4c16f803d010a 0x38c41680ea80f7 0x1d401480930212 0x1c0f6803101ca)))) (q (q (q (w 0x1ec16f8085032a 0xa60db879a800f 0x16fc55183230001 0x62be80d10e3e) (w 0xfc00280070219 0xf0c1fb400780fa 0xb5a01fc2ab122a 0x1d9c0a38a8b08a2)) (q (w 0xfdc370829100e6 0x6440c78777018e 0x23407281cb033e 0x1ee06881ed0326) (w 0x16f42df83230a21 0xfdc1488af50b9a 0xf8411583b91182 0x2bdc0de823102aa))) (q (q (w 0x1641b2807b0722 0x13401f80d103da 0x1cc0a384f880f7 0x63c1d280c70dc2) (w 0x3940e5819f0322 0x172c322865301e6 0x2341b2807b00ea 0x13401f80d10326)) (q (w 0x1cc59c860480e7 0x7b401f80d1009a 0x14003819b00b6 0x1c02c8063007f) (w 0x64415583f6809b 0x39400d80f280c7 0x21c046800500c6 0x2fc49c4063800e))))) (q (q (q (q (w 0x1ddc44580fd1542 0x1ee4ab83e080e7 0x2bdc0de823f044a 0x1cc02480e50722) (w 0x7b4026806301a2 0x23402c8005010e 0xfe003805b007e 0x282026ca9310ad)) (q (w 0x19c003c007007e 0x1d04580829e807f 0x13c226844f09e2 0x42da406390da) (w 0x18c2e385cd0b7a 0x1812000c0d10eee 0x1fc3bb8001006a 0x1e400280d701a2))) (q (q (w 0xfc02c8353000e 0x269c10081168003 0x30c03f888b074a 0x401f8059000e) (w 0x5c40d888568003 0x112c24684c5002a 0x804485403590da 0x16f42da871f0b7e)) (q (w 0x8042cf40638b9a 0x11342fe867d0c8a 0x15ea01ac86d006a 0xd42b1886f0f0e) (w 0x1ddc06883fb00c6 0x19c11a80c1074a 0x1b404a80790242 0x1b60028001000e)))) (q (q (w 0x2abc49c882b0eb5 0x1ce3ed8aa11116 0x400380950241 0x12dc489830480fb) (w 0x3043f682e5058e 0x1f4013802f0042 0x60008007012a 0x2abc49c882b0261)) (q (w 0x1e417880b5111e 0xfc0368059000e 0x12000c00101a2 0xbc1754021846a) (w 0x38c0844027804e 0x1fc097806d83da 0x1c01180670042 0x218002)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100067035037742),(1,20106601917395090494755535584776912921),(2,1884206),(3,100066162589742),(4,1441278331441389623),(5,1058472916696317998),(7,129207314800754),(8,8523382168583398432918),(9,14429708334),(10,193519885484061),(11,113810124955694),(12,1058472913676345383),(14,13825597487),(15,581898014790249665552722419734),(16,8670902059832517222446),(17,113810862964782),(19,14430027931),(20,4464503914743111925791),(22,8154023894309080105016),(25,118208171556978),(26,4422006034707830199568265136807962),(27,65894057912166030145863735),(28,15436537958),(29,8523418179786486661166),(30,1053962723153756314),(31,120408738349102),(35,1040448076048335047),(36,12685058205),(38,4464404832802530803750),(40,15772000427),(41,8523359626942741372974),(44,15771983918),(45,1466482),(49,8043744286520964988957),(51,1794203),(52,14698127515),(53,14698143899),(54,539806541633464184383145451635),(55,10671595675),(56,1302683),(57,1053955574716882973),(58,9597550638),(61,1053969869845274800),(63,1286299),(66,12617859226),(68,11946770586),(69,1342130966025822218),(70,11611234350),(71,119857237147735),(72,7707625170971742271572856013553753),(73,12684992669),(75,10738720921),(76,12349530265),(77,100616455241842),(78,16443154602),(79,15975700109831910686746),(80,11409768562),(81,1540266),(82,37783396492987538466070557),(84,5755929149780049526844),(85,12282282134),(86,7896026204449494499382),(87,3394610782210705539094),(88,309516747887696139478324543522),(89,10671562894),(92,1058470171877425198),(93,106394143082204136831983703),(101,14429716639),(102,12416622746),(103,124257230577778),(104,1753174),(106,1540247),(108,262473514831676750677806407707),(110,101167352037490),(111,12617859186),(112,126454440779806),(114,12081004712),(116,14698496188),(119,1040432681274671254),(120,1022418831782789166),(121,127004935569454),(123,127005875298350),(124,1040455772025569327),(125,579421832443488152381188218935),(126,70730204155713533485744182),(127,2332729673507802052770283804803106),(128,927834992868048942),(130,8523382169683648700569),(131,12281856078),(135,134156122996783),(136,1482909),(137,129207314604146),(140,126458267099183),(141,14429913271),(142,129204898447406),(143,12617965722),(145,846769099258085422),(147,128654807089199),(148,128653196148783),(154,127008291610783),(156,129204562903086),(163,113809654857817),(165,96768433111086),(166,96768432914478),(169,103366375194738),(174,824257149509353518),(176,6494019613304059420700),(177,101716369662106),(178,126454038126616),(179,36224627225794167420335244284315418652),(180,1040440377856041074),(182,12148170866),(183,1499315),(184,1585333595798208599),(185,12282388594),(189,1049439330035351702),(191,14362312793),(193,1022417732069671027),(195,14698340522),(197,1035947773344825441),(201,1851506),(212,846816878936737813310948958263),(220,103915459821614),(222,127006881947694),(224,15772000413),(225,12617769074),(226,2028399433919380983149711151349784),(227,1058466322848481437),(232,35737886253082),(237,8523413693780991590447),(269,932332544376094766),(276,1040432130646196270),(282,127008023109787),(302,103916131229846),(305,1040449725315407986),(306,71032398757675186586091544),(315,164379270135814),(334,129208120172658),(335,119852807954519),(341,14430134386),(343,15435563055),(351,119311441690777),(356,1040451924875927735),(367,127005002899502),(368,1040432681274720302),(376,13825720350),(385,14564114486),(391,927842139223859247),(400,1040432129639333934),(411,86869069389854),(419,194620672491619),(421,71032915266509249379713071),(422,129208120270962),(425,15705333875),(430,1040432129907769390),(431,8523382168583801094294),(447,986399382491603098),(457,1042382087327481035551121268758),(466,1277980),(469,37783396492984790827851801),(480,117651435413527),(494,819742003801514048),(495,127008761061542),(497,539804121272765986385594794040),(507,134154512908402),(508,539787800921775141481546784828),(519,62476170260686008290953789120025296930),(531,13651153631026661179442),(532,14315123789751604543522),(549,3383583),(564,3383599),(572,4612208489316584267836),(574,3547447),(586,3547457),(600,698108525884882975),(620,12215115830),(622,134152365236338),(630,3383667),(631,3416435),(632,1042411407431183614644270325782),(640,124259109585010),(646,14564376781),(653,37783396492985339442855992),(682,14942272545964605792262),(698,128653464035358),(718,100616052662426),(720,15436021807),(726,14351814606019314769930),(770,6715326462154775167006),(772,128655074705455),(789,1666451723256750181),(815,127005942538286),(837,29058670648),(838,19260776504),(839,3449209),(845,4464634536726975152184),(850,1445719259778662482),(852,544999332492353592),(865,70726625077493881601720375),(867,11879686190),(875,1040440377856114857),(880,16375799922),(883,35738154688534),(884,37783396492990289057349692),(887,3514721),(889,4612231017210325770269),(890,3383643),(891,3579082731499056414794),(895,37783211917454912755327005),(898,3383607),(900,95119165472814),(906,3383639),(907,309521584070549423609117614102),(911,117659958714422),(913,3416445),(915,819707913101893654),(916,100062000832534),(928,3416411),(935,396364600662286358),(942,13825916982),(944,13824950319),(945,309521584070576447407985901602),(946,35737886253078),(953,15704260655),(955,14631010397),(956,129206173802669),(962,4612208486566060326968),(964,14362542169),(970,113257550340174),(971,86869271273502),(972,8634116675671562698867),(974,128649974456375),(979,83567246254135),(984,175929981149239),(997,927808051544481870),(999,1058466323049865370),(1004,12215058489),(1005,128656686366774),(1015,113261911916591),(1023,27649384508),(1030,3579078226246335963158),(1034,124807925784691),(1035,12282405017),(1046,1040449725517127830),(1051,14630715485),(1057,127008761110697),(1064,1445724206372970584),(1067,1441218405574606903),(1068,563003285641371677),(1079,100066161795102),(1081,571996609764109550677863374870),(1084,10671595673),(1092,103916131229862),(1093,15705161792),(1095,128657491869786),(1112,15703998511),(1117,157236001693727),(1120,16443408573),(1123,129207382008015),(1133,129207784562893),(1145,129206509478086),(1149,1044962122311327951),(1157,4612208489316584456252),(1162,127008090284239),(1163,127007486197961),(1164,1058472920723677391),(1172,927825092632322126),(1175,571996609764109550677930729494),(1179,175934075502657),(1191,544971292730974230),(1200,1058472916629209118),(1211,1687616),(1217,819740898450939932),(1226,119857237205085),(1233,37783396492990288990240824),(1235,927827290380312637),(1250,9039449585005080805432),(1253,4464634536726975143992),(1261,3911160149773885464603),(1270,819723859510845494),(1287,15705358383),(1302,15705161775),(1313,15436726319),(1316,128656686120984),(1329,927841584031473721),(1332,1053962166686457949),(1347,292764765795901465),(1350,194071923007543),(1359,7600770169994775822358),(1360,15705161848),(1361,1585335794821455960),(1367,15705161852),(1369,118209782366374),(1379,945838393240854617),(1381,129207314800791),(1403,11879653422),(1408,12765664863547799822362),(1413,64684246675877799494352927),(1436,119857371389982),(1440,12618009843414642122777),(1446,8043600154838469697559),(1461,711652308370792478),(1462,36574286205931623916429337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2e401388150201 0x23c3bb8b00804f 0x12fc0f6809e80fb 0x9c068807d0146) (w 0x8401f807900fe 0x28a010c001000e 0x1fc011806700da 0x1c0028001046a)) (q (w 0x400d814c8047 0x222c07d8aa08037 0x8c01f807f01fa 0x18a010c0070042) (w 0xfdc302803507f6 0x7b406883a50eee 0x37c11a807f005e 0x1403c806700b6))) (q (q (w 0x6c00380010042 0x5b404e84dc8037 0xb7c00d86c701ca 0x1c0008021000a) (w 0x89c46086e08003 0x3340728169047e 0x9ec06e809b02a6 0x5cc559808d020e)) (q (w 0x222406a400781ee 0x210c1c080e502f6 0x3dc02c808d06a6 0xf7a00dc0050002) (w 0x57436382e101e2 0x407b801b0296 0xc84003401b800a 0x5cc32f80cf0076)))) (q (q (q (w 0x600280010036 0x1e00b81b90109 0x200dc02b0435 0x134054402180e2) (w 0x70426c81ed02ae 0x39c06880a30272 0x14c04686c70296 0x5842a940238026)) (q (w 0x292404b8073018a 0x2abc44783fd16da 0x344011803d0fb6 0x1b1c3848075000e) (w 0x840098053011a 0x70a003c001000a 0x5c11f822500f6 0x3cc1c88af7037a))) (q (q (w 0x2c009808d01ca 0x8e0008005000e 0x401180710141 0x6c0394023800e) (w 0xe940b6819107ee 0x34406d81230092 0x1c00580230026 0x40388001000a)) (q (w 0x47400b8798800f 0x14c04680210452 0x1c07b80010026 0x4003835d000a) (w 0x161578001800a 0x1e0ad81af0331 0x18fa005c0b10825 0xd1c3e784d30aaa))))) (q (q (q (q (w 0x13b421383e90522 0x1d940e8848d032e 0x290c1ca80ed042e 0x6dc1fe83d50b16) (w 0x5e15487ce8027 0x123427d800b10ad 0x7fc3c2400b836e 0x19342d683230852)) (q (w 0x2d405b80070106 0xa406880170c7e 0x112c0db8a430026 0x19c41fe800b0e0a) (w 0x41ea858b0cae 0x2e1ea85c4800f 0x123423480130281 0x22a009c1b7042e))) (q (q (w 0x34c025800d04ee 0x1c05b81d10026 0x410b848d0896 0x6dc2b9858b072a) (w 0xf5433885f70cde 0xf5400040078002 0x2003c0070b8a 0x2a8a003c007141e)) (q (w 0x113439183230122 0x22006c44b098a 0x17dc05a844b091a 0x41ea800700f2) (w 0x1c0708000800f 0xb2003c0010016 0x9641bf8319134e 0x263128011044a)))) (q (q (q (w 0xb9414886a5042d 0xd1c30b83e305da 0x2430a855509a6 0x1e542c1839506ca) (w 0xf0405a80790c46 0x10c02585250d1a 0xf5c5318a9f0082 0x26003800112ee)) (q (w 0x400483d70acd 0x4651680008013 0x36418440098012 0x4e19182ef015e) (w 0x6d4021880d0005 0x17fc32386550cfa 0xbb42c9866704ca 0x14ac4d185348007))) (q (q (w 0x1e9c3b28043169a 0xc47982bf07ba 0x246411e891505da 0x19f2001c0070012) (w 0x5e2ff817f0726 0x1ffa00ac0150a85 0x543b289830402 0x96c48b81c7002e)) (q (w 0x112c262844f009e 0x1ca200ac0d11176 0x5c14f82930026 0x1134277862b0e82) (w 0x22ec227804f09e2 0x9ec001801501a2 0xe0038009072a 0x17bc2f887630bf9)))))) (q (q (q (q (q (w 0x40c20840138b02 0x17e43ce8764802b 0x5e068804f07a2 0x24001835303b6) (w 0x103a001c001000e 0x1a3c374869b040a 0x2ec29c84c90662 0x1e5c2bc81c705e6)) (q (w 0x246448b85690ada 0x156c004836504b6 0xc003857b0ade 0x15e4437869a8037) (w 0x15b459c82ed0f2e 0xc0048007122a 0x1d8c2bc40218036 0x156c004827b0ada))) (q (q (w 0x15ac01085690af6 0xc2ba80030036 0x263ae80038002 0x1a3c4e580150389) (w 0xcc410082050406 0x14fc05680450992 0x1c7c0e3801f0176 0x96c48b85cb13da)) (q (w 0x3442e685c10afa 0x562df8303122a 0x542de87630b95 0x9ec2e6857d0b7e) (w 0x1824181891501a2 0x1c001855f0012 0x19c08f40038002 0x3d402880e4800f)))) (q (q (q (w 0x6940d58089019a 0x109c148835e8013 0x200ac00902ae 0x1c30a401b87ae) (w 0x2dc373800d03da 0xe5431285eb0c32 0x105402e8928800f 0x1244276868f002a)) (q (w 0x188c2f58217091a 0x540d6811a802b 0x5631286230f96 0x6c31187cb000d) (w 0x6b404c40078006 0xbcc29286a9003f 0x17ac00a8613008a 0x8603c86230f96))) (q (q (w 0x185423c81ed023d 0x1f2c2f580790042 0x52010c6250c46 0x24c08f401580ce) (w 0xe940d6806901de 0x184c17988590d52 0x188c3e585eb002a 0x3405a40238c4a)) (q (w 0x10401080230c2a 0x1f2c30c8395000e 0xc00d86250c46 0x6c30b8001145a) (w 0x365218000800f 0x49a003c2f1000e 0x200dc00102de 0x3340e640218232))))) (q (q (q (q (w 0x5bc36b811b046a 0x8f448a88f3057e 0xc01080070006 0x1bbc55187728043) (w 0xe2417684110a06 0x23ec48a83fd0c82 0x283c33a86770592 0x1c001802106a6)) (q (w 0x692010c00107a2 0x19c56580ab02c6 0x8e0b7818700a2 0x39402884b10111) (w 0x5bc04c88170392 0x191407f8293028e 0x9ec2c88653106e 0x8c068800107aa))) (q (q (w 0x9e00180070042 0xf82009c0130bfd 0x210c0d183a90216 0x24c07280f50722) (w 0x1fc08f81110112 0x5fc32a80ff0eee 0x5bc06885930c8e 0x146c00f83f88053)) (q (w 0xe9200fc3fd1216 0x7b4100811f00fe 0x14aa00fc2f3003e 0x10402a81ad0e2e) (w 0x39407a80ab0346 0x1fc088811f0126 0x18e414986ff0a9a 0x5bc01483fd003e)))) (q (q (q (w 0x8c01380d10026 0x8400083d504f6 0xf5401c80070006 0x6a00fc0030002) (w 0x1d8c3b9402780ce 0x18c433b80270c82 0x8400f86750b1a 0x1c13d800107a2)) (q (w 0x2dac34d401f8006 0x23cc1768b39057e 0x15e411e89151232 0x8c2b540218ada) (w 0x15b401085690ec6 0x9ec2bc857b0f2e 0xc00f85630ab6 0x7c00080e1000e))) (q (q (w 0xe000801f0aea 0x324003c01d0165 0x76000859d061e 0x62c032816f0011) (w 0x7400140098006 0x14340668076803b 0x29c064833f041a 0xa8c01280bd0ef2)) (q (w 0x96c46380e90552 0xa00fc7cf1596 0x4d401b402180be 0x22003c5b9000e) (w 0xc0008007002a 0x1aa2003c00300e2 0x184c1798a630f2a 0x290c5168623000e))))))) (q (q (q (q (q (q (w 0x185c00e800107ae 0x2600083d70ec2 0x18542a3832501fd 0xbcc004806b00de) (w 0x185c31180070c26 0xc5218a2d0b06 0x1e00083d707aa 0xc414183ad0111)) (q (w 0x40ed823d105a 0x154406281468013 0xff419186f30d36 0x19343378671036e) (w 0x2431f85c50bee 0xc00f80610196 0x26003800107aa 0x241a981db141d))) (q (q (w 0xc22004c0070002 0x123437a807d13b6 0x155c1498201042a 0xbbc14f817f0cc6) (w 0x2654068801305e6 0x164c07f8646802b 0x133c24a82150402 0x265400a834302ce)) (q (w 0x173200ac0d10026 0x12341fe87150352 0x7641b82170d52 0x8e2678495126d) (w 0x1e243ec801d0686 0x4c1ea801510f2 0x5606883d107ae 0x21e43bb80a50a99)))) (q (q (q (w 0x195414983ab0a56 0x542df86390ca6 0x41eb80030026 0x1c001801f01a2) (w 0xbcc36140138012 0x1dcc2e3879d0cea 0xf4400480d10026 0x62c32640098002)) (q (w 0x14407281831086 0x47c00f808904ba 0xf54001802102de 0x6c00480070002) (w 0x1c400140078012 0x8c43a74003800e 0x41a6896101f2 0x64a003c0d10006))) (q (q (w 0xf5c0834009869a 0x67400c84168027 0x12d438a847d09f6 0xd3443982311682) (w 0xc004401585ea 0x440008a430013 0x6e45880008033 0x9ec08380010696)) (q (w 0x17c200ec0190006 0x3441e885f9002a 0x17f43ec8001003a 0x9ec08385b50086) (w 0x158c29080030032 0x11a00ac001055e 0x402d80f90a02 0x76001827b020e))))) (q (q (q (q (w 0xd2c2988a870b8d 0xf44001827b020e 0x41c3ec8b0b0002 0xc00a801904f6) (w 0x7e0018001066e 0xf542e28a870a5d 0x7c00a87d90002 0xc00c827b020e)) (q (w 0xc19b8000802b 0x43a00ac015003f 0x19d40a386a907f6 0x1f6400483d10bf2) (w 0x9ec083800106ca 0xabc010c0030032 0xc00740258002 0xa62d08000804f))) (q (q (w 0xae00180710065 0x8c5514015802a 0x193417b86710c7e 0x9c068800107aa) (w 0x840128029002a 0xc00c827b020e 0x283c010800102ca 0xa7200ac0210002)) (q (w 0x253c33740198006 0x1e17980068043 0x8e06885f10bfa 0xb62012c3d70c45) (w 0x24bc3458231096a 0x9402781b705e6 0x1c9c001834d0002 0xc4b0804f0046)))) (q (q (q (w 0x343ae801901a2 0xc0898003001e 0x185c0038622801f 0x64068804f07ae) (w 0x1e00087ef0002 0xd3400388db0039 0xf5401040078006 0x2b1c4e240198002)) (q (w 0x10402d82ab07ee 0x19c40db83230032 0xf54337864d0c7e 0x1400580030002) (w 0x3e003800f0002 0x14005804f0031 0x4003800f01a2 0xc0008013003e))) (q (q (w 0x2e0008a2d000f 0x5400581051229 0x18240038001002e 0x1bda007c0070002) (w 0x1dcc1e8864114d2 0x93402b882d0522 0x245411e82ed0506 0x3c00a80010016)) (q (w 0x1c0008017000e 0x283c00380010c12 0x4c00f80070002 0x6a003c0010006) (w 0x98c008400b8012 0x1ac094400f8006 0x5c2008c0030002 0x1dcc33a8a69151a)))))) (q (q (w 0x3c068801107a2 0x426c80090016 0x2e0068009800e 0x1ec2002c0090009) (w 0x19c431f82f310a2 0xf542e2866f0c9a 0x1401580d1004e 0x2c00480070002)) (q (w 0x4c0048001141e 0x30002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h67 h69 h73 h95 h120 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1516,Z2969,Z4079⟩,⟨Z632,Z1997,Z3589,Z632⟩,⟨Z970,Z2258,Z3861,Z970⟩,⟨(R u18 Z1308 18),(R (R Z2642 u119 119) u123 123),(R Z3987 u96 96),(R u18 Z1308 18)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u34 (R u1 Z1669 1) 34),(R (R Z3200 u61 61) u64 64),Z4111⟩,⟨(R Z694 u16 16),Z2096,Z3639,(R Z694 u16 16)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2331,(R Z3925 u96 96),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1388 u95 95),(R u55 Z2712 55),Z4024,(R Z1388 u95 95)⟩⟩,⟨⟨Z512,(R (R Z1795 u67 67) u97 97),Z3434,Z4128⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2148 98),Z3745,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R u40 Z2446 40),Z3945,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩,⟨Z1412,(R Z2776 u56 56),Z4042,Z1412⟩⟩,⟨⟨(R u73 Z551 73),(R (R Z1903 u69 69) u97 97),Z3505,Z4148⟩,⟨(R u82 Z912 82),(R (R Z2217 u111 111) u123 123),Z3813,(R u82 Z912 82)⟩,⟨(R Z1260 u9 9),(R u98 (R u82 Z2586 82) 98),Z3965,(R Z1260 u9 9)⟩,⟨Z1481,(R u120 (R (R Z2908 u104 104) u119 119) 120),Z4060,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1534,Z2990,Z4091⟩,⟨(R u73 Z645 73),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3596,(R u73 Z645 73)⟩,⟨(R u82 Z1000 82),(R (R Z2297 u47 47) u61 61),Z3868,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2647,(R Z3999 u112 112),(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1737 98),Z3323,(R Z4115 u112 112)⟩,⟨Z718,(R u73 Z2103 73),Z3661,Z718⟩,⟨Z1076,Z2337,Z3930,Z1076⟩,⟨(R (R Z1392 u95 95) u123 123),Z2733,Z4028,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z522,(R u98 Z1839 98),Z3458,(R Z4133 u112 112)⟩,⟨(R (R (R Z829 u72 72) u96 96) u112 112),(R u98 Z2160 98),Z3760,(R (R (R Z829 u72 72) u96 96) u112 112)⟩,⟨Z1167,Z2512,Z3950,Z1167⟩,⟨Z1428,(R u120 Z2795 120),Z4047,Z1428⟩⟩,⟨⟨(R Z588 u16 16),(R u34 Z1911 34),Z3536,(R Z4152 u126 126)⟩,⟨Z922,(R (R Z2221 u111 111) u123 123),Z3823,Z922⟩,⟨(R u73 Z1267 73),Z2598,Z3970,(R u73 Z1267 73)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),(R Z4065 u96 96),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z3092 u59 59) u64 64),(R Z4101 u126 126)⟩,⟨(R u73 Z651 73),Z2064,Z3616,(R u73 Z651 73)⟩,⟨Z1025,Z2307,Z3878,Z1025⟩,⟨(R u82 Z1332 82),(R u120 Z2680 120),(R Z4013 u124 124),(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1746,Z3328,Z4119⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z2117,Z3719,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨(R u82 Z1107 82),Z2345,Z3935,(R u82 Z1107 82)⟩,⟨Z1398,(R (R Z2748 u119 119) u125 125),(R Z4033 u126 126),Z1398⟩⟩,⟨⟨Z532,Z1872,Z3465,(R Z4138 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2174,Z3765,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2538 u81 81) u97 97),Z3955,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1453,(R u63 (R u55 Z2821 55) 63),Z4051,Z1453⟩⟩,⟨⟨Z610,(R u98 Z1936 98),Z3560,(R Z4157 u126 126)⟩,⟨Z948,Z2226,Z3837,Z948⟩,⟨Z1274,(R u55 Z2607 55),Z3974,Z1274⟩,⟨Z1502,Z2958,(R (R Z4070 u96 96) u112 112),Z1502⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z1632 u16 16) u24 24) u64 64),Z3194,Z4106⟩,⟨Z660,(R Z2089 u9 9),Z3632,Z660⟩,⟨Z1051,(R (R Z2326 u111 111) u125 125),Z3919,Z1051⟩,⟨(R (R Z1363 u31 31) u59 59),(R u55 Z2703 55),(R Z4019 u96 96),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z486 73),Z1778,Z3341,(R Z4124 u112 112)⟩,⟨Z751,(R u34 Z2131 34),Z3735,Z751⟩,⟨(R u82 Z1115 82),(R (R Z2376 u112 112) u126 126),Z3940,(R u82 Z1115 82)⟩,⟨Z1403,Z2753,Z4038,Z1403⟩⟩,⟨⟨Z544,Z1886,Z3491,Z4142⟩,⟨(R u82 Z906 82),(R (R Z2195 u47 47) u59 59),Z3794,(R u82 Z906 82)⟩,⟨Z1236,(R u34 (R u18 Z2560 18) 34),(R Z3960 u126 126),Z1236⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R u55 Z2829 55) u56 56),(R Z4056 u112 112),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z618,(R Z1955 u104 104),Z3575,(R Z4165 u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),Z2235,Z3854,(R (R Z964 u67 67) u81 81)⟩,⟨(R u18 Z1293 18),Z2624,(R Z3979 u124 124),(R u18 Z1293 18)⟩,⟨Z1509,(R (R Z2964 u123 123) u125 125),(R Z4074 u96 96),Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1519,Z2977,Z4081⟩,⟨Z633,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3591,Z633⟩,⟨(R u18 Z985 18),(R (R Z2270 u112 112) u124 124),Z3863,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),(R Z2643 u119 119),Z3993,(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z3201 u61 61) u64 64),(R Z4112 u124 124)⟩,⟨(R (R Z695 u6 6) u16 16),(R u73 Z2097 73),Z3641,(R (R Z695 u6 6) u16 16)⟩,⟨(R Z1071 u81 81),Z2332,Z3926,(R Z1071 u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u55 Z2713 55),(R Z4025 u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R (R Z1796 u67 67) u97 97),Z3439,Z4130⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2151 98),Z3756,(R (R Z776 u95 95) u111 111)⟩,⟨Z1156,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3946 u96 96),Z1156⟩,⟨Z1413,(R u120 Z2782 120),Z4043,Z1413⟩⟩,⟨⟨(R u73 Z554 73),(R (R Z1904 u69 69) u97 97),Z3521,(R Z4149 u124 124)⟩,⟨(R u82 Z914 82),(R Z2218 u111 111),Z3816,(R u82 Z914 82)⟩,⟨Z1262,(R u98 (R u82 Z2587 82) 98),(R Z3966 u96 96),Z1262⟩,⟨Z1490,Z2912,Z4062,Z1490⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R (R Z1548 u96 96) u126 126),Z3001,Z4093⟩,⟨Z647,(R u40 Z2013 40),Z3613,Z647⟩,⟨(R u82 Z1007 82),(R (R Z2299 u47 47) u61 61),Z3873,(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),Z2656,Z4005,(R u82 Z1328 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1739 98),Z3324,Z4116⟩,⟨Z722,(R u73 Z2106 73),Z3697,Z722⟩,⟨(R u18 Z1083 18),Z2339,(R Z3931 u112 112),(R u18 Z1083 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2736,Z4029,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z529,(R (R Z1850 u68 68) u104 104),Z3460,(R Z4134 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2163 98),Z3762,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2513,Z3951,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z2804 u126 126),(R Z4048 u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z598,(R u40 (R u34 Z1916 34) 40),Z3543,Z4153⟩,⟨Z926,(R (R Z2222 u111 111) u123 123),Z3824,Z926⟩,⟨Z1268,(R u55 Z2600 55),Z3971,Z1268⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R Z4067 u96 96),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4103⟩,⟨Z654,Z2076,Z3618,Z654⟩,⟨Z1038,Z2311,Z3879,Z1038⟩,⟨Z1341,(R Z2697 u124 124),(R Z4015 u126 126),Z1341⟩⟩,⟨⟨(R u73 Z455 73),Z1763,Z3333,Z4121⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z2122 34),Z3722,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1108 82),Z2351,Z3937,(R u82 Z1108 82)⟩,⟨Z1399,(R Z2749 u119 119),Z4034,Z1399⟩⟩,⟨⟨(R u73 Z539 73),Z1875,Z3467,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u18 Z890 18),Z2179,Z3773,(R u18 Z890 18)⟩,⟨(R u120 Z1212 120),(R (R Z2539 u81 81) u97 97),Z3956,(R u120 Z1212 120)⟩,⟨Z1455,(R u63 (R u55 Z2823 55) 63),Z4053,Z1455⟩⟩,⟨⟨(R Z612 u68 68),(R u98 Z1937 98),Z3561,Z4159⟩,⟨Z950,Z2229,Z3840,Z950⟩,⟨(R u73 Z1277 73),(R u55 Z2613 55),Z3975,(R u73 Z1277 73)⟩,⟨Z1503,(R (R Z2959 u123 123) u125 125),(R Z4071 u96 96),Z1503⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R u34 (R u1 Z1663 1) 34),Z3196,Z4107⟩,⟨(R u73 Z663 73),Z2091,Z3633,(R u73 Z663 73)⟩,⟨Z1053,(R (R Z2328 u111 111) u125 125),Z3922,Z1053⟩,⟨(R (R Z1364 u31 31) u59 59),(R u55 Z2704 55),Z4020,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z488 73),Z1780,Z3412,Z4125⟩,⟨Z752,(R u34 Z2134 34),Z3737,Z752⟩,⟨(R u82 Z1120 82),(R (R Z2378 u112 112) u126 126),Z3941,(R u82 Z1120 82)⟩,⟨Z1404,Z2761,Z4039,Z1404⟩⟩,⟨⟨Z545,Z1892,Z3493,Z4143⟩,⟨(R u82 Z907 82),(R (R Z2196 u47 47) u59 59),Z3799,(R u82 Z907 82)⟩,⟨Z1239,(R u34 (R u18 Z2561 18) 34),Z3961,Z1239⟩,⟨(R (R Z1471 u31 31) u61 61),(R u128 (R u120 Z2896 120) 128),Z4057,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z621,Z1958,Z3578,(R Z4166 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),Z2239,Z3858,(R (R Z966 u67 67) u81 81)⟩,⟨(R u18 Z1297 18),Z2630,(R Z3980 u126 126),(R u18 Z1297 18)⟩,⟨Z1510,Z2965,(R Z4076 u96 96),Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1520,Z2978,Z4083⟩,⟨Z634,(R (R Z2006 u104 104) u111 111),Z3593,Z634⟩,⟨(R u82 Z997 82),(R (R Z2275 u112 112) u124 124),Z3864,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R (R Z2645 u119 119) u123 123),Z3995,(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u98 Z1735 98),Z3317,(R Z4113 u126 126)⟩,⟨Z709,(R u73 Z2100 73),Z3642,Z709⟩,⟨(R (R Z1072 u69 69) u81 81),Z2333,Z3928,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2725 u61 61),Z4026,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z519,(R u98 Z1827 98),Z3452,(R Z4131 u124 124)⟩,⟨Z804,(R u98 Z2154 98),Z3758,Z804⟩,⟨Z1158,Z2488,Z3947,Z1158⟩,⟨Z1415,(R u120 Z2783 120),Z4044,Z1415⟩⟩,⟨⟨Z557,Z1905,Z3524,(R Z4150 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2219 u111 111) u123 123),Z3817,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u73 Z1264 73),Z2594,Z3967,(R u73 Z1264 73)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2922,(R Z4063 u124 124),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1552 u96 96) u126 126),(R (R Z3017 u124 124) u126 126),Z4097⟩,⟨Z648,(R u40 (R u8 Z2020 8) 40),Z3614,Z648⟩,⟨(R u82 Z1011 82),(R (R Z2300 u47 47) u61 61),Z3874,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),(R (R Z2670 u36 36) u56 56),Z4007,(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1740 98),Z3325,Z4117⟩,⟨Z724,(R u73 Z2109 73),Z3716,Z724⟩,⟨(R u18 Z1094 18),Z2341,Z3933,(R u18 Z1094 18)⟩,⟨Z1394,Z2745,Z4031,Z1394⟩⟩,⟨⟨Z530,Z1852,Z3462,(R Z4135 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2166,Z3763,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2525,(R Z3952 u112 112),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1446 u96 96) u124 124),(R u63 (R u55 Z2817 55) 63),(R Z4049 u126 126),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z604,(R u40 (R u34 Z1917 34) 40),Z3553,Z4155⟩,⟨Z934,Z2223,Z3833,Z934⟩,⟨(R u73 Z1271 73),(R u55 Z2601 55),(R Z3972 u112 112),(R u73 Z1271 73)⟩,⟨Z1500,(R (R Z2938 u59 59) u61 61),(R Z4068 u96 96),Z1500⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z4104⟩,⟨(R u73 Z656 73),(R Z2086 u9 9),Z3619,(R u73 Z656 73)⟩,⟨Z1046,(R (R Z2323 u111 111) u125 125),Z3881,Z1046⟩,⟨Z1349,Z2700,Z4017,Z1349⟩⟩,⟨⟨Z459,(R Z1769 u36 36),Z3337,(R Z4122 u124 124)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u34 Z2126 34),Z3724,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1109 82),Z2362,(R Z3938 u124 124),(R u82 Z1109 82)⟩,⟨Z1400,(R (R Z2750 u119 119) u125 125),(R Z4035 u96 96),Z1400⟩⟩,⟨⟨(R u73 Z541 73),Z1880,Z3488,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u18 Z891 18),(R (R Z2191 u47 47) u59 59),Z3774,(R u18 Z891 18)⟩,⟨(R u120 Z1215 120),(R u34 (R u18 Z2551 18) 34),Z3958,(R u120 Z1215 120)⟩,⟨Z1464,(R u63 (R u55 Z2824 55) 63),Z4054,Z1464⟩⟩,⟨⟨Z614,(R u98 Z1948 98),Z3572,(R Z4160 u124 124)⟩,⟨Z952,Z2230,Z3841,Z952⟩,⟨(R u73 Z1280 73),(R Z2618 u59 59),Z3976,(R u73 Z1280 73)⟩,⟨Z1504,(R (R Z2960 u123 123) u125 125),(R Z4072 u96 96),Z1504⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R u34 (R u1 Z1666 1) 34),(R (R Z3198 u61 61) u64 64),Z4108⟩,⟨Z671,Z2093,Z3635,Z671⟩,⟨Z1058,Z2329,Z3923,Z1058⟩,⟨(R (R Z1366 u31 31) u59 59),Z2706,Z4022,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z491 73),Z1789,Z3417,Z4126⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z2137 34),Z3739,(R (R Z773 u95 95) u111 111)⟩,⟨Z1129,(R (R Z2379 u112 112) u126 126),Z3943,Z1129⟩,⟨Z1407,Z2762,Z4040,Z1407⟩⟩,⟨⟨Z548,(R (R Z1900 u69 69) u97 97),Z3495,Z4144⟩,⟨(R u82 Z909 82),Z2198,Z3800,(R u82 Z909 82)⟩,⟨Z1248,(R u98 (R u82 Z2577 82) 98),Z3963,Z1248⟩,⟨(R (R Z1473 u31 31) u61 61),(R u128 (R u120 Z2900 120) 128),Z4058,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z622,(R u55 (R u40 Z1961 40) 55),Z3579,(R (R Z4167 u124 124) u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),Z2242,Z3859,(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1303 18),Z2636,Z3983,(R u18 Z1303 18)⟩,⟨Z1513,Z2966,(R (R Z4077 u96 96) u124 124),Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1532,Z2989,(R Z4085 u112 112)⟩,⟨Z638,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3595,Z638⟩,⟨(R u82 Z998 82),Z2276,Z3866,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R (R Z2646 u119 119) u123 123),Z3997,(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u98 Z1736 98),Z3318,Z4114⟩,⟨Z713,Z2102,Z3651,Z713⟩,⟨(R (R Z1074 u69 69) u81 81),Z2335,Z3929,(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z1391 u123 123),Z2732,Z4027,(R Z1391 u123 123)⟩⟩,⟨⟨Z520,(R u98 Z1828 98),Z3456,(R Z4132 u126 126)⟩,⟨(R (R (R Z827 u72 72) u96 96) u112 112),(R u98 Z2157 98),Z3759,(R (R (R Z827 u72 72) u96 96) u112 112)⟩,⟨Z1161,Z2511,Z3949,Z1161⟩,⟨Z1423,Z2789,Z4045,Z1423⟩⟩,⟨⟨Z565,(R u40 (R u34 Z1906 34) 40),Z3525,(R Z4151 u126 126)⟩,⟨Z917,(R Z2220 u123 123),Z3820,Z917⟩,⟨Z1265,(R u55 Z2595 55),Z3969,Z1265⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),(R Z4064 u126 126),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z1627 u16 16) u24 24) u31 31),Z3087,(R Z4099 u124 124)⟩,⟨(R u73 Z650 73),(R u40 (R u8 Z2026 8) 40),Z3615,(R u73 Z650 73)⟩,⟨Z1023,(R (R Z2302 u47 47) u61 61),Z3875,Z1023⟩,⟨(R u82 Z1331 82),(R u120 Z2679 120),Z4011,(R u82 Z1331 82)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3327,Z4118⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R Z2111 u97 97),Z3718,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨(R u82 Z1103 82),Z2343,Z3934,(R u82 Z1103 82)⟩,⟨Z1395,(R (R Z2747 u119 119) u125 125),(R Z4032 u124 124),Z1395⟩⟩,⟨⟨Z531,Z1866,Z3463,(R Z4136 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2170,Z3764,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2537 u81 81) u97 97),Z3954,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1447,(R u63 (R u55 Z2820 55) 63),(R Z4050 u96 96),Z1447⟩⟩,⟨⟨Z607,(R u34 Z1922 34),Z3559,(R Z4156 u124 124)⟩,⟨Z940,Z2224,Z3835,Z940⟩,⟨(R u73 Z1273 73),(R u55 Z2606 55),Z3973,(R u73 Z1273 73)⟩,⟨Z1501,Z2946,(R Z4069 u96 96),Z1501⟩⟩⟩,⟨⟨⟨Z346,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z3096 u59 59) u64 64),(R Z4105 u112 112)⟩,⟨(R u73 Z657 73),(R Z2088 u9 9),Z3620,(R u73 Z657 73)⟩,⟨Z1048,(R (R Z2325 u111 111) u125 125),Z3918,Z1048⟩,⟨Z1355,(R u55 Z2701 55),Z4018,Z1355⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1777,Z3339,(R Z4123 u126 126)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u34 Z2128 34),Z3733,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z2364,(R Z3939 u126 126),(R u82 Z1113 82)⟩,⟨Z1401,(R (R Z2752 u119 119) u125 125),Z4036,Z1401⟩⟩,⟨⟨(R u73 Z542 73),Z1881,Z3489,Z4141⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2193 u47 47) u59 59),Z3784,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R u34 (R u18 Z2557 18) 34),(R Z3959 u124 124),Z1235⟩,⟨(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2826 55) 63),Z4055,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R Z615 u68 68),(R u98 Z1950 98),Z3574,(R Z4161 u126 126)⟩,⟨Z961,Z2233,Z3848,Z961⟩,⟨Z1288,Z2623,Z3978,Z1288⟩,⟨Z1507,(R (R Z2961 u123 123) u125 125),(R Z4073 u96 96),Z1507⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R u34 (R u1 Z1668 1) 34),(R (R Z3199 u61 61) u64 64),Z4109⟩,⟨Z690,(R u73 Z2094 73),Z3637,Z690⟩,⟨Z1064,Z2330,Z3924,Z1064⟩,⟨(R (R Z1367 u31 31) u59 59),Z2710,Z4023,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z498,(R (R Z1794 u67 67) u97 97),Z3432,Z4127⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2145 98),Z3741,(R (R Z774 u95 95) u111 111)⟩,⟨(R u55 Z1142 55),(R (R Z2381 u112 112) u126 126),Z3944,(R u55 Z1142 55)⟩,⟨Z1411,Z2773,(R Z4041 u112 112),Z1411⟩⟩,⟨⟨(R u73 Z550 73),(R (R Z1901 u69 69) u97 97),Z3496,Z4147⟩,⟨(R u82 Z910 82),Z2211,Z3801,(R u82 Z910 82)⟩,⟨(R Z1256 u9 9),(R u98 (R u82 Z2583 82) 98),Z3964,(R Z1256 u9 9)⟩,⟨Z1478,(R u128 (R u120 Z2903 120) 128),Z4059,Z1478⟩⟩,⟨⟨Z628,(R u55 (R u40 Z1964 40) 55),Z3582,Z628⟩,⟨(R (R Z969 u67 67) u81 81),Z2253,Z3860,(R (R Z969 u67 67) u81 81)⟩,⟨(R u18 Z1306 18),(R (R Z2641 u119 119) u123 123),Z3985,(R u18 Z1306 18)⟩,⟨Z1515,Z2968,(R (R Z4078 u96 96) u126 126),Z1515⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
