import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2576202 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352135846) (lf 132506789159081) (lf 136353804124246)) (node (lf 87421443301523) (lf 106115557171377) (lf 3514795) (lf 87421443301523)) (node (lf 88521357631641) (lf 133605092925651) (lf 3457393) (lf 88521357631641)) (node (lf 4094009387) (lf 53332555767837) (lf 16644333688) (lf 4094009387))) (node (node (lf 11208417415) (lf 136901614297269) (lf 1085498367919587504) (lf 1876092)) (node (lf 7896026205551489900690) (lf 1646787) (lf 3260709) (lf 7896026205551489900690)) (node (lf 1368227) (lf 1761367) (lf 100065759117336) (lf 1368227)) (node (lf 131403384971431) (lf 14967038159) (lf 12214681654) (lf 131403384971431))) (node (node (lf 113810124955787) (lf 9150449853405299277976) (lf 136905641320629) (lf 113810124955787)) (node (lf 10671595675) (lf 127008023044231) (lf 3326265) (lf 10671595675)) (node (lf 56628540203047) (lf 53332287348761) (lf 10469851164) (lf 56628540203047)) (node (lf 1466419) (lf 860261) (lf 15369502784) (lf 1466419))) (node (node (lf 14161207443) (lf 68723839311901) (lf 1024059) (lf 14161207443)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 3539287) (lf 8117414157133615939724)) (node (lf 7046897705) (lf 123709622395033) (lf 136350046027806) (lf 7046897705)) (node (lf 12416622771) (lf 1071984270166999238) (lf 1597564) (lf 12416622771)))) (node (node (node (lf 1597575) (lf 1515577) (lf 7315742763) (lf 15033253984)) (node (lf 100615582834823) (lf 106115490054320) (lf 3424537) (lf 100615582834823)) (node (lf 123705863954585) (lf 133605092909203) (lf 3342709) (lf 123705863954585)) (node (lf 15906218155) (lf 15101305037) (lf 13087653934) (lf 15906218155))) (node (node (lf 145138219417606) (lf 101717107875993) (lf 1990771) (lf 15436054630)) (node (lf 1253401) (lf 1745101) (lf 3359023) (lf 1253401)) (node (lf 10773348927599370633250) (lf 119311441748119) (lf 113259898847256) (lf 10773348927599370633250)) (node (lf 1071953480082833550) (lf 193520556802136) (lf 13087752250) (lf 1071953480082833550))) (node (node (lf 113811198697607) (lf 3959775259) (lf 1693419988130267224) (lf 113811198697607)) (node (lf 10671579283) (lf 15638012103) (lf 3506497) (lf 10671579283)) (node (lf 127005338443943) (lf 136903762043093) (lf 100066161770526) (lf 127005338443943)) (node (lf 102816485367955) (lf 1941733) (lf 12885917760) (lf 102816485367955))) (node (node (lf 29139004497941) (lf 103916399665309) (lf 8389566557) (lf 29139004497941)) (node (lf 157232243359766) (lf 999912930287337614) (lf 3490145) (lf 157232243359766)) (node (lf 12416589993) (lf 14967087315) (lf 12483584058) (lf 12416589993)) (node (lf 16443187381) (lf 1071983720075411622) (lf 15369617486) (lf 16443187381)))) (node (node (node (lf 1335443) (lf 66524816023607) (lf 16175194319) (lf 15033401440)) (node (lf 118208171532435) (lf 581699) (lf 3359007) (lf 118208171532435)) (node (lf 123708011454617) (lf 7852433429) (lf 3473785) (lf 123708011454617)) (node (lf 1433647) (lf 1008927826794610844) (lf 131953073193006) (lf 1433647))) (node (node (lf 10403045515) (lf 136902151184565) (lf 134156727894226) (lf 1015914)) (node (lf 101715631349909) (lf 56630687948871) (lf 3277107) (lf 101715631349909)) (node (lf 1482921) (lf 999917878962176198) (lf 10201415704) (lf 1482921)) (node (lf 106114751783081) (lf 1013431976714764448) (lf 15369453626) (lf 106114751783081))) (node (node (lf 927837190347636870) (lf 846779546229620890) (lf 136905641107641) (lf 927837190347636870)) (node (lf 12550627475) (lf 13893197963) (lf 3260741) (lf 12550627475)) (node (lf 127005875364007) (lf 123709622509721) (lf 113260301500446) (lf 127005875364007)) (node (lf 133602945163411) (lf 1612345848116297766) (lf 15033983072) (lf 133602945163411))) (node (node (lf 954862087519248530) (lf 851282596235411612) (lf 1949918) (lf 954862087519248530)) (node (lf 122606352326811) (lf 8781650092016033906830) (lf 3342691) (lf 122606352326811)) (node (lf 1400875) (lf 14967005339) (lf 13825761358) (lf 1400875)) (node (lf 1396146674501828646) (lf 13282196222757368004648) (lf 133054732320846) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 94300641405253634983526424) (lf 16040714415) (lf 16242221170)) (node (lf 118209782210711) (lf 1663171) (lf 3490079) (lf 118209782210711)) (node (lf 319523) (lf 14832836821) (lf 3416479) (lf 319523)) (node (lf 20267261990) (lf 15101321375) (lf 113261912113206) (lf 20267261990))) (node (node (lf 13624369291) (lf 136902151184537) (lf 2007157) (lf 136355683172466)) (node (lf 17044376608787) (lf 127008023060679) (lf 3473719) (lf 17044376608787)) (node (lf 1876149) (lf 1777753) (lf 10201563160) (lf 1876149)) (node (lf 132504104607913) (lf 106994141370980030466244642) (lf 12483264570) (lf 132504104607913))) (node (node (lf 1812127763) (lf 102816283967642) (lf 136904768684216) (lf 1812127763)) (node (lf 121506840682651) (lf 893005) (lf 3277139) (lf 121506840682651)) (node (lf 1384489) (lf 136904298930389) (lf 126454441230366) (lf 1384489)) (node (lf 3825639475) (lf 128108608643271) (lf 16107724912) (lf 3825639475))) (node (node (lf 47832447000599) (lf 175926223011896) (lf 3326211) (lf 47832447000599)) (node (lf 999887088878043286) (lf 794701) (lf 3309929) (lf 999887088878043286)) (node (lf 102816082649227) (lf 122060556288154) (lf 1335402) (lf 102816082649227)) (node (lf 101717107957927) (lf 136904835915977) (lf 15369683030) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 101167352135830) (lf 136904835670185) (lf 14362312790)) (node (lf 100615582834835) (lf 106115557171361) (lf 3547567) (lf 100615582834835)) (node (lf 106113677910173) (lf 16309199059) (lf 3482023) (lf 106113677910173)) (node (lf 11879686315) (lf 53332555702301) (lf 1015843) (lf 11879686315))) (node (node (lf 13355901063) (lf 106115288719529) (lf 132507124990128) (lf 15435907174)) (node (lf 7896026202252887867526) (lf 1745091) (lf 3309861) (lf 7896026202252887867526)) (node (lf 1400995) (lf 1540279456911474710) (lf 102264782405656) (lf 1400995)) (node (lf 792729753094504590) (lf 14967038111) (lf 131953610063926) (lf 792729753094504590))) (node (node (lf 113811198697611) (lf 1531963) (lf 1103514964915290292) (lf 113811198697611)) (node (lf 102814874558603) (lf 7896134315035445444742) (lf 3350935) (lf 102814874558603)) (node (lf 88859811084653856798556166) (lf 66526426882073) (lf 131951865233436) (lf 88859811084653856798556166)) (node (lf 92487031319405306755432466) (lf 958565) (lf 12885770304) (lf 92487031319405306755432466))) (node (node (lf 12013756563) (lf 106115557187765) (lf 942187) (lf 12013756563)) (node (lf 8117414155484147122316) (lf 1695823) (lf 3318163) (lf 8117414155484147122316)) (node (lf 11879653543) (lf 136904298930329) (lf 10604216350) (lf 11879653543)) (node (lf 12685058227) (lf 1071984270166999206) (lf 117661569302606) (lf 12685058227)))) (node (node (node (lf 1204363) (lf 35737953558581) (lf 68727060930667) (lf 131956428636256)) (node (lf 118207768879239) (lf 106115490054304) (lf 3490073) (lf 118207768879239)) (node (lf 123708011454623) (lf 16309182611) (lf 3375481) (lf 123708011454623)) (node (lf 12685025453) (lf 15101304989) (lf 123156980039726) (lf 12685025453))) (node (node (lf 2885902347) (lf 136901614297257) (lf 7852679219) (lf 16107044970)) (node (lf 10330573028832560988180) (lf 1876173) (lf 3457327) (lf 10330573028832560988180)) (node (lf 1417379) (lf 122610110881943) (lf 117657945423896) (lf 1417379)) (node (lf 1071952929991475342) (lf 123710025179297) (lf 113262180548666) (lf 1071952929991475342))) (node (node (lf 113811198828687) (lf 103916399648939) (lf 1693419988130136120) (lf 113811198828687)) (node (lf 102815008776331) (lf 15638143177) (lf 3522881) (lf 102815008776331)) (node (lf 100616656707719) (lf 119311441764505) (lf 102265185058846) (lf 100616656707719)) (node (lf 133603213615283) (lf 2007269) (lf 13825065027) (lf 133603213615283))) (node (node (lf 46731190542357) (lf 103916399599773) (lf 8389566525) (lf 46731190542357)) (node (lf 19193389082) (lf 1071970524325265550) (lf 3514795) (lf 19193389082)) (node (lf 15637815465) (lf 14967087259) (lf 12886237248) (lf 15637815465)) (node (lf 12685058197) (lf 1908841) (lf 126457662455886) (lf 12685058197)))) (node (node (node (lf 1597587) (lf 66524279136281) (lf 16175194287) (lf 868453)) (node (lf 118209782145171) (lf 680003) (lf 3408159) (lf 118209782145171)) (node (lf 1008894837821505688) (lf 14564368595) (lf 3539321) (lf 1008894837821505688)) (node (lf 166029410254886) (lf 1843423) (lf 11677958190) (lf 166029410254886))) (node (node (lf 11476787339) (lf 136901614280857) (lf 134156727894194) (lf 133057014022256)) (node (lf 119307817394325) (lf 12027736546106338197510) (lf 3326259) (lf 119307817394325)) (node (lf 1876137) (lf 999917878962176150) (lf 131951596797976) (lf 1876137)) (node (lf 132503030849705) (lf 123709958095008) (lf 12483117114) (lf 132503030849705))) (node (node (lf 927837191354310794) (lf 103366643826858) (lf 136905574121688) (lf 927837191354310794)) (node (lf 12550627467) (lf 927853687049044106) (lf 3293509) (lf 12550627467)) (node (lf 127005875298439) (lf 136903762043081) (lf 117658348077086) (lf 127005875298439)) (node (lf 133603213598867) (lf 1612345848116068390) (lf 1876163) (lf 133603213598867))) (node (node (lf 1237015) (lf 864795044384964764) (lf 3162371) (lf 1237015)) (node (lf 88521357582479) (lf 7584096335) (lf 3359079) (lf 88521357582479)) (node (lf 58827831894059) (lf 14161633435) (lf 14362632278) (lf 58827831894059)) (node (lf 1396146674501828630) (lf 136905372803303) (lf 136353267253326) (lf 1396146674501828630)))) (node (node (node (lf 10134610055) (lf 94300641436780481642561560) (lf 1080995317645164718) (lf 16643981413)) (node (lf 118209782145159) (lf 1728707) (lf 3522847) (lf 118209782145159)) (node (lf 352291) (lf 16443449557) (lf 3383707) (lf 352291)) (node (lf 166029410254886) (lf 1827031) (lf 117659958689846) (lf 166029410254886))) (node (node (lf 13624500363) (lf 136901614182553) (lf 68727597867123) (lf 16241361010)) (node (lf 17044376608779) (lf 127008023109831) (lf 3506487) (lf 17044376608779)) (node (lf 1026919682631073954) (lf 53332287348821) (lf 102265050841116) (lf 1026919682631073954)) (node (lf 864788446912544936) (lf 1035953273856082082) (lf 13087801408) (lf 864788446912544936))) (node (node (lf 5570453523) (lf 1548349) (lf 1121530463204868280) (lf 5570453523)) (node (lf 121508719730843) (lf 14832738507) (lf 3359063) (lf 121508719730843)) (node (lf 3825541159) (lf 123709622493337) (lf 10604068894) (lf 3825541159)) (node (lf 7852171315) (lf 131407277777095) (lf 16241942642) (lf 7852171315))) (node (node (lf 47830836371475) (lf 175926223011896) (lf 3350935) (lf 47830836371475)) (node (lf 999887088878043278) (lf 925793) (lf 3342697) (lf 999887088878043278)) (node (lf 783720904639398026) (lf 120960373571738) (lf 16107462768) (lf 783720904639398026)) (node (lf 101717107957911) (lf 136904835915945) (lf 14362165334) (lf 101717107957911))))) (node (node (node (node (lf 1204359) (lf 101167352037526) (lf 8855486620552901755048) (lf 15369764960)) (node (lf 87421443301511) (lf 106115557105825) (lf 3383707) (lf 87421443301511)) (node (lf 123705863954589) (lf 16309215443) (lf 3539313) (lf 123705863954589)) (node (lf 12684992683) (lf 68725987057693) (lf 1335420) (lf 12684992683))) (node (node (lf 13356032135) (lf 106115288719513) (lf 132507124957360) (lf 131956831289446)) (node (lf 7896026205551489900678) (lf 1679561) (lf 3326245) (lf 7896026205551489900678)) (node (lf 1466531) (lf 1540279456911376406) (lf 105563317338136) (lf 1466531)) (node (lf 1071953480082866342) (lf 14966972575) (lf 136351656640566) (lf 1071953480082866342))) (node (node (lf 96217938911367) (lf 4094124075) (lf 1117027413064843444) (lf 96217938911367)) (node (lf 12550643867) (lf 8486430125394151096454) (lf 3375425) (lf 12550643867)) (node (lf 100617059377319) (lf 66526963769369) (lf 10469998620) (lf 100617059377319)) (node (lf 102816619602099) (lf 1876195) (lf 131954281152576) (lf 102816619602099))) (node (node (lf 14161240211) (lf 106115557187757) (lf 942139) (lf 14161240211)) (node (lf 1302559) (lf 131405532717255) (lf 3375457) (lf 1302559)) (node (lf 12416524455) (lf 136903761928345) (lf 11678277678) (lf 12416524455)) (node (lf 16443154611) (lf 1044962122311188646) (lf 123159127523406) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 35737953558569) (lf 130307430383788) (lf 133055940280416)) (node (lf 118209782161559) (lf 106115489988768) (lf 3522841) (lf 118209782161559)) (node (lf 106113677893785) (lf 8929188018558074372242) (lf 3424633) (lf 106113677893785)) (node (lf 15906250925) (lf 14832803997) (lf 15369355310) (lf 15906250925))) (node (node (lf 11476770955) (lf 136901614297241) (lf 134706483716275) (lf 16241279082)) (node (lf 101715631349911) (lf 1026937276964864194) (lf 3506479) (lf 101715631349911)) (node (lf 1482915) (lf 119311441649815) (lf 123155503644696) (lf 1482915)) (node (lf 106114751783085) (lf 123709890961569) (lf 117660227125306) (lf 106114751783085))) (node (node (lf 783713206178758790) (lf 103916399648923) (lf 1693419987324829752) (lf 783713206178758790)) (node (lf 10671579275) (lf 13893214411) (lf 3547567) (lf 10671579275)) (node (lf 127005875314855) (lf 123709622509769) (lf 105563719991326) (lf 127005875314855)) (node (lf 102816619585683) (lf 1892455) (lf 13826023502) (lf 102816619585683))) (node (node (lf 99516339658901) (lf 106115557138589) (lf 8389369917) (lf 99516339658901)) (node (lf 19193389078) (lf 1071978770998050958) (lf 3539297) (lf 19193389078)) (node (lf 15637881001) (lf 14832787659) (lf 1597603) (lf 15637881001)) (node (lf 16443220149) (lf 66528037642343) (lf 13825294414) (lf 16443220149)))) (node (node (node (lf 873787397950750854) (lf 66524816023593) (lf 16040911055) (lf 1876074)) (node (lf 100615985488007) (lf 811075) (lf 3440927) (lf 100615985488007)) (node (lf 1008911880453079196) (lf 14832804051) (lf 3187075) (lf 1008911880453079196)) (node (lf 166029410254886) (lf 15101321431) (lf 105565330604086) (lf 166029410254886))) (node (node (lf 13624270987) (lf 106115288604825) (lf 134156727763122) (lf 136355548954736)) (node (lf 972878685320454292) (lf 118211393167559) (lf 3359031) (lf 972878685320454292)) (node (lf 1482925) (lf 999917878962077846) (lf 133051108442136) (lf 1482925)) (node (lf 132504104607919) (lf 123709958062240) (lf 131953878499386) (lf 132504104607919))) (node (node (lf 927837191354310790) (lf 103366643826842) (lf 136905574121656) (lf 927837191354310790)) (node (lf 10478164998020038606868) (lf 1679437) (lf 3342661) (lf 10478164998020038606868)) (node (lf 8486285992611741450374) (lf 119311441666201) (lf 123155906297886) (lf 8486285992611741450374)) (node (lf 6863008549520194945170) (lf 1612345298024710182) (lf 868419) (lf 6863008549520194945170))) (node (node (lf 30238650343447) (lf 1581121) (lf 3195139) (lf 30238650343447)) (node (lf 122606352326807) (lf 794703) (lf 3424615) (lf 122606352326807)) (node (lf 102816082665643) (lf 122060556353738) (lf 15033720928) (lf 102816082665643)) (node (lf 1396146674501730326) (lf 132506789404873) (lf 13825441870) (lf 1396146674501730326)))) (node (node (node (lf 11208351879) (lf 106115288719541) (lf 202317723697256) (lf 16644874360)) (node (lf 6715326495144419672198) (lf 1859779) (lf 3178789) (lf 6715326495144419672198)) (node (lf 417827) (lf 16443482325) (lf 86871619387416) (lf 417827)) (node (lf 97318524510375) (lf 1827023) (lf 123157516910646) (lf 97318524510375))) (node (node (lf 112161729912970) (lf 7084382990303170461848) (lf 112434676543674628493180980) (lf 16644014200)) (node (lf 32437673631771) (lf 118211393151111) (lf 3522871) (lf 32437673631771)) (node (lf 1368103) (lf 48934106603545) (lf 113260167282716) (lf 1368103)) (node (lf 1080961229026328744) (lf 1089996469384528034) (lf 113262583201856) (lf 1080961229026328744))) (node (node (lf 10403111059) (lf 35738221977629) (lf 1024115) (lf 10403111059)) (node (lf 121508719763613) (lf 15906480331) (lf 3424599) (lf 121508719763613)) (node (lf 335911) (lf 136903762026649) (lf 131951999451166) (lf 335911)) (node (lf 4094107701) (lf 131407277777063) (lf 16644595832) (lf 4094107701))) (node (node (lf 47830836371463) (lf 21475369020) (lf 3449251) (lf 47830836371463)) (node (lf 999887088878010510) (lf 1728595) (lf 3285391) (lf 999887088878010510)) (node (lf 837764100167843978) (lf 122059885199514) (lf 16241680498) (lf 837764100167843978)) (node (lf 101717107859607) (lf 136905372803273) (lf 131955757547606) (lf 101717107859607))))) (node (node (node (node (lf 1335431) (lf 100617260679318) (lf 9150634525732254580904) (lf 126458870415456)) (node (lf 100615985504407) (lf 869298094524989600) (lf 3211529) (lf 100615985504407)) (node (lf 106113677910169) (lf 14430134419) (lf 3277173) (lf 106113677910169)) (node (lf 11611234445) (lf 15101305045) (lf 105564793733166) (lf 11611234445))) (node (node (lf 891803995751956615) (lf 136902151184567) (lf 132506990739632) (lf 136354877866086)) (node (lf 7896026205551422750854) (lf 1745097) (lf 3211559) (lf 7896026205551422750854)) (node (lf 1859747) (lf 1540278906820018198) (lf 13087473688) (lf 1859747)) (node (lf 1071953480082866318) (lf 1843297) (lf 12214829110) (lf 1071953480082866318))) (node (node (lf 113810124955783) (lf 4094124059) (lf 2039929) (lf 113810124955783)) (node (lf 102815008776339) (lf 14564270279) (lf 3440961) (lf 102815008776339)) (node (lf 96218610196615) (lf 123709622509781) (lf 10940039198) (lf 96218610196615)) (node (lf 133602945179827) (lf 1908965) (lf 136352327729216) (lf 133602945179827))) (node (node (lf 14161436819) (lf 106115557187741) (lf 876603) (lf 14161436819)) (node (lf 157232243359766) (lf 1071978770998051014) (lf 3440993) (lf 157232243359766)) (node (lf 15637749927) (lf 8265118743802991411352) (lf 12215148598) (lf 15637749927)) (node (lf 12685090997) (lf 1071984270166769830) (lf 13825253454) (lf 12685090997)))) (node (node (node (lf 1597579) (lf 35737953558553) (lf 16175194343) (lf 136354475212896)) (node (lf 100615985488019) (lf 106115221553312) (lf 3391773) (lf 100615985488019)) (node (lf 123708011454621) (lf 6241820755) (lf 3449251) (lf 123708011454621)) (node (lf 15906349229) (lf 14832738461) (lf 11677810734) (lf 15906349229))) (node (node (lf 13624254603) (lf 106115288703129) (lf 134706483585203) (lf 16643981418)) (node (lf 119307817394327) (lf 1630279) (lf 3522863) (lf 119307817394327)) (node (lf 1417385) (lf 118211661586583) (lf 15369175064) (lf 1417385)) (node (lf 132503030849709) (lf 123709958095064) (lf 123157785346106) (lf 132503030849709))) (node (node (lf 927828394254614662) (lf 103916399583387) (lf 136905641238745) (lf 927828394254614662)) (node (lf 12550660251) (lf 13758980235) (lf 3178821) (lf 12550660251)) (node (lf 100617059360903) (lf 136904298930391) (lf 13087522846) (lf 100617059360903)) (node (lf 133603213631667) (lf 57731273252903) (lf 14362001475) (lf 133603213631667))) (node (node (lf 117108525703317) (lf 106115557073053) (lf 1958111) (lf 117108525703317)) (node (lf 88521357615255) (lf 1071978770998018190) (lf 3309923) (lf 88521357615255)) (node (lf 1044936280432255142) (lf 14832787611) (lf 13825064995) (lf 1044936280432255142)) (node (lf 1499191) (lf 13282160193960349040680) (lf 131955220676686) (lf 1499191)))) (node (node (node (lf 1105927) (lf 66524816023577) (lf 16040911023) (lf 16108003440)) (node (lf 118208171532423) (lf 1630403) (lf 3473695) (lf 118208171532423)) (node (lf 1008911880453062808) (lf 16443416787) (lf 3219847) (lf 1008911880453062808)) (node (lf 20267261994) (lf 15101321423) (lf 13087719478) (lf 20267261994))) (node (node (lf 11476885643) (lf 136902151184553) (lf 133605831098546) (lf 16107143280)) (node (lf 1269787) (lf 127007486189767) (lf 3424567) (lf 1269787)) (node (lf 1876141) (lf 999917328870719638) (lf 136349643374616) (lf 1876141)) (node (lf 132504104607917) (lf 1859683) (lf 133053390143546) (lf 132504104607917))) (node (node (lf 3422724115) (lf 103366643761306) (lf 136905573990584) (lf 3422724115)) (node (lf 103914654638235) (lf 761933) (lf 3162439) (lf 103914654638235)) (node (lf 8486322021408760414342) (lf 136903762043033) (lf 15369224222) (lf 8486322021408760414342)) (node (lf 8929043885775664726162) (lf 131407277777123) (lf 1597546) (lf 8929043885775664726162))) (node (node (lf 47830836387863) (lf 175926223011896) (lf 3285391) (lf 47830836387863)) (node (lf 87421577519247) (lf 925775) (lf 3211625) (lf 87421577519247)) (node (lf 102815948431499) (lf 122060556353690) (lf 1876131) (lf 102815948431499)) (node (lf 1396146124410372118) (lf 132506789404841) (lf 123159664394326) (lf 1396146124410372118)))) (node (node (node (lf 13355835527) (lf 101717107974297) (lf 132507124990184) (lf 1015909)) (node (lf 7895918115861830975622) (lf 1459221260487196738) (lf 3195173) (lf 7895918115861830975622)) (node (lf 811043) (lf 14832803989) (lf 10939990040) (lf 811043)) (node (lf 131403519221931) (lf 1826975) (lf 15369420854) (lf 131403519221931))) (node (node (lf 96217938911371) (lf 9150418326558640242840) (lf 136905641320661) (lf 96217938911371)) (node (lf 102815008792731) (lf 127007486173319) (lf 3211577) (lf 102815008792731)) (node (lf 30239724216359) (lf 66526963769431) (lf 117658213859356) (lf 30239724216359)) (node (lf 1080969475564863656) (lf 827491) (lf 123158187999296) (lf 1080969475564863656))) (node (node (lf 12013723795) (lf 35738221912093) (lf 1024107) (lf 12013723795)) (node (lf 121508719730837) (lf 13758980237) (lf 3490135) (lf 121508719730837)) (node (lf 466985) (lf 136904298930377) (lf 133051511095326) (lf 466985)) (node (lf 3825639445) (lf 131407143526567) (lf 1015875) (lf 3825639445))) (node (node (lf 47832447049751) (lf 21475369016) (lf 3482023) (lf 47832447049751)) (node (lf 999886538786652302) (lf 12470512450370236071954) (lf 3441009) (lf 999886538786652302)) (node (lf 1417261) (lf 1810525) (lf 16643981347) (lf 1417261)) (node (lf 100617327796375) (lf 136905372803241) (lf 133055269191766) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1242279c51b09e5 0x1906262863f8a36 0xfb4307464381d2 0x146c26246458c0e) (w 0x1926320827c8c8f 0x1322265c4830995 0x192e24c827f0902 0x131c326c50f0a19)) (q (w 0xd561aa82ac8c9f 0x139a328c51b0951 0x1392286c50d0a1e 0x195607686538c7e) (w 0xb9a32bc6470951 0xbec31546598576 0x126e241849a8cb7 0x65c05b817104ad))) (q (q (w 0x121424884a901d6 0x2240a782048923 0x19760e782528953 0x140e2558503092d) (w 0x65a32fc2fb0b69 0x74c00a417382e6 0x8440f84661824a 0x19960f484448cc7)) (q (w 0x66c333c50301d5 0x19ae0f081d48cd3 0xeca336c1110761 0x1904076466f8726) (w 0xed2338c27d0c83 0x13ac274467386c2 0x116a33ac4c909d3 0xf2c30e823906c6)))) (q (q (q (w 0x11f425b445b878e 0x16142f0801488fb 0x16ec2b58014896f 0x15d42e880148ad7) (w 0x16a42b480148aeb 0xa7c23d84d48ad3 0xd2c1aa45a9894a 0xd5618283308697)) (q (w 0x161a255c47f0955 0x522c3c5bd0832 0xa6c1ba45778aee 0x146c25a45bb8532) (w 0x193e327844a8ba3 0x12ea33bc5d10989 0x143c26e46798902 0xc9433dc49509bb))) (q (q (w 0x146e28d84da8cfb 0x11f424a467f8a16 0x126433c81f68d03 0x165c2b380148d07) (w 0x120e24184ae8acf 0x16742cd833f0b49 0x12062408498895f 0x136a24cc1670275)) (q (w 0x84430744db8c8e 0x127a2cbc59d0b7e 0x12fe09484bf0a2e 0x191e065804101f5) (w 0x16142c981ad0275 0x19f407346858c42 0x70c23b84b081cf 0x6c42c944778942))))) (q (q (q (q (w 0x15cc09d46858d0a 0x133c14f45738bf2 0x18842c2813a899f 0x4a423d84a48b0b) (w 0x129604080f888f7 0x60c12945f9818e 0x1262343c2650512 0x115c22c83cb0882)) (q (w 0xf2c21944998242 0x94a345c3c50d13 0x1a3e12a868d806e 0x1a462c581790ae9) (w 0xcda01fc03f01fd 0x3fa349c2970536 0x11c234ac04b074a 0x6d414446978832))) (q (q (w 0xe5e1cb84708d33 0x4ea34dc2bb05dd 0x115c22c81ed02d6 0x494100469d8316) (w 0xd8c22d869d0242 0x444145828f088e 0x37c038445b844a 0x132038c1eb063e)) (q (w 0x13617782e7006a 0xdd20f5c67d01d9 0x73c2a5431f85a2 0x158c22e84610abe) (w 0x1a7632580ec8cfb 0x5210cc4bf0431 0x5225fc5650b12 0x10c22b2c5cd0ae2)))) (q (q (q (w 0x3b22b8c3c50796 0x5522c4c1990a06 0x6c40d441558242 0x714129469f828a) (w 0xf2c22a46a184c6 0x73410146a3878e 0x11fc28046a58106 0x140615f82ee88ff)) (q (w 0x8fa353c3eb0849 0x9fa11fc12f026a 0x17f2354c485098a 0xf2420646ab85f6) (w 0xbbe01182ee8d5b 0x1abe0f081e704a9 0x95412c818502f5 0x127428a84728d63))) (q (q (w 0x170a239c1290002 0x9f224ec62f0422 0x7ca359c1970cae 0x12d2242c485096a) (w 0x1aa60f984b58d52 0x45a35ac25b04f5 0x84429b411781ba 0x33c1bb46b7841e)) (q (w 0x1aee109844a8d73 0x3f21eac14107a9 0xbdc30540fd808e 0x1afe108827e8d7b) (w 0x14ca360c2fb0bdd 0x8442a646c385f6 0x1b1e36085e48d8b 0x7ca364c06101f1)))))) (q (q (q (q (q (w 0x1b2e13d86778cee 0x1b360c2818b034d 0xa22367c3170619 0x33c12c46d18446) (w 0xa6414d837c8da7 0x1b5e08580f88dab 0x964358c1230d61 0x1b6e0b882588db3)) (q (w 0xcd236ec2130b8d 0x1b861a686df856a 0x13d2371c30506f9 0x106417644f58a1e) (w 0x196620a86588dcb 0xab2373c3890559 0xb3415646e98632 0x1bb606480fe8dd7))) (q (q (w 0x101a377c36d075d 0x1bc620f842302d6 0xd1e1a3834d0559 0xcda379c41108e1) (w 0xd7c15646f5857a 0x1bde097824086bf 0x1b9a37cc2db06ed 0xd0c22546fb870e)) (q (w 0x1bfe0e082588dfb 0xb9a11ec1690479 0x12ac0cb47018822 0x80c0b281548e07) (w 0x149c28f80148e0b 0xa3c0f3828c8a3f 0x7540f1828a8a4f 0x105c1dd466b8cd6)))) (q (q (q (w 0x1c260f684448e0f 0x95a385c1cf04b1 0x16a4094470d84ca 0xa3c0c5828a8b53) (w 0x1c460f682728e1f 0xb0a1ddc3c50775 0x73c1034713858e 0x1c5e18e84308e2b)) (q (w 0x115a38cc3410751 0x4a20b6c45302da 0x10ae0ed842b08ee 0x11de074867b0645) (w 0xdf2329c6530751 0x1dc07446f98df2 0x1c760e784368e37 0xddc1ba803905a5))) (q (q (w 0x7cc34080ec8073 0x1c86130827a8e3f 0x1032327c64f04f5 0x33c12a42e185c2) (w 0x1c8e1f98424881b 0xd6e1b0835b0559 0x94a1acc35906bd 0xcda1afc1e503da)) (q (w 0x10ca1b0c3a10576 0x30407d4725839e 0x7cc33c84de8e4f 0x1a0634081f28cf3) (w 0x1ca6191867b01d9 0xbaa26ac4d5053d 0x8a410242eb88de 0xdfc1d4472b8296))))) (q (q (q (q (w 0x1cbe02080fe8e5b 0x3ea26fc4eb09bd 0x12f2398c0ff015e 0x8c19944bd899a) (w 0xce41d747338662 0x1ccc16283308e6b 0x1cde1a783ae858b 0x80c39cc02102a9)) (q (w 0x4c439c473b8402 0x162a39cc2010406 0x3a22c5c59105f6 0x1374191459180fe) (w 0x88c10044e789ce 0xf8c0b284588e7b 0x71c219473f87f6 0x9416147418882))) (q (q (w 0x9523a1c3e107c6 0xfcc229474583da 0x1d260b384048e8f 0x1112269c4d3053d) (w 0x1d2e218843703ca 0x7ca3a6c0d306f9 0x99c12a474f80fe 0xeba3a9c0bf0ea3)) (q (w 0xaec19847558726 0x1d661f9841e8eaf 0x8023adc20f04fd 0x115a3aec2030042) (w 0x49c1dd475f844e 0x110e1e584428777 0xb0a1dec1270779 0x4940eb42c3852e)))) (q (q (q (w 0x5f6091817c83af 0xc320bdc12302f5 0x4840ab430d8536 0x75609281d482af) (w 0x1112332c3cb0cc9 0xa6416944458796 0x10161e3840485a7 0x1b8a203c3c7080d)) (q (w 0xe8432c46e38736 0x1b3e14d86ce8cb3 0x1c4a383c1270e0d 0xc743844713852e) (w 0x1cde1ca87368e13 0x10f21f7c3c107dd 0xf041f8443d8786 0x70e08e81c287e3))) (q (q (w 0x50a17fc29305fd 0xa4415941438232 0x47e08f83b88567 0x1bd218fc39d063d) (w 0xe5437043b98742 0x1bd6044872a8dc3 0x10aa335c1250cd5 0x11e400043c38786)) (q (w 0x623a80008857 0x4a223ac49f0251 0x128c09444798942 0xa7e268829e8253) (w 0x1222247c519091d 0x13ac24544898a1e 0x1236266848c8917 0x224fc51509ad))))))) (q (q (q (q (q (q (w 0x145c23a40018a2e 0x11e627e847888eb 0x134a14fc4fd053d 0x130c25944a189c6) (w 0x12ce26184c08947 0x52215c4c30855 0x4b400a41218242 0x49e0938014825b)) (q (w 0x52091c1230029 0x4ac00a4125824a 0x13062a380148257 0x52261c57d0029) (w 0x160400a44cd8af6 0x562bc801489a3 0x4ea003c0070275 0x4409d400d801a))) (q (q (w 0x4ee2b6813a8023 0x47e1df8295023d 0xeea14ac5d30aed 0xf141de43bb853a) (w 0xefe1e28706877b 0x49a269c3cb0e11 0x174c09d4127853a 0x13062a784c08277)) (q (w 0x1332261c5db0985 0x177426844cd8bb2 0x562eb801489a3 0x11c208ec11d0785) (w 0x101c21243c38726 0x101e356818d025e 0x135e00680070249 0x1c7a271c41105d9)))) (q (q (q (w 0xdc0bd44eb80ea 0x2c03286d889fb 0x145603b80ec8a1f 0x10da28bc3150e2d) (w 0x1c7a18bc433062e 0x1054238451980fe 0x10940c686ac8a8f 0x1ec215454f883e)) (q (w 0x5ea03dc0ed00fa 0x18fc075442b8066 0x9ec2bbc4c50adb 0x15ee20784708af3) (w 0x340088007097d 0x74404782028afb 0x16060b1820083a3 0x174e0e786b10e15))) (q (q (w 0x11da2edc3890e6d 0x1e4191447780ee 0x1ac600e81208bbb 0x1c1e0db82650519) (w 0x15f2384c01f066d 0x11ec27d457d8b1a 0x9ec33a83a889f7 0xfa416483e28b1b)) (q (w 0x1c5e32a83a88ceb 0x3b2395c03b05a5 0x139c1d4476180fe 0x1114332873889cf) (w 0x1d8e0f684448e73 0x143a3b2c3850751 0x117c2c7406780ce 0xe541da450f8b26))))) (q (q (q (q (w 0xfd42a7458f869a 0x8021fac2a5081e 0xe34156454f839e 0x89c144438d871e) (w 0x1da6104827e8ecf 0x1dae1a983490559 0x1d0e1f082c70e85 0x1db61b2835d0559)) (q (w 0x2d23b7c239051d 0x110c22b40df81be 0x1dce11c84588ee3 0x96c320c64104f5) (w 0x1dde0e682068eeb 0x1de613481c504a9 0x11623bdc1ed0885 0xb4c1bd477d8456))) (q (q (w 0x1e060e782548eff 0x1e0e22081cb0869 0xa223c2c0cf04ad 0x73c39d478784ca) (w 0x1e2e001809c8f13 0x55232cc2cd0cb1 0x17723c6c3ff07e6 0x2ec03d45dd8682)) (q (w 0x44c147407b81d6 0x143628683a88f1f 0x1ba23c8c2270515 0x10fc218479385b6) (w 0xdf23cbc3010f2b 0x101a3ccc30b01a2 0x151a16ec6f105ba 0x23c07c4407873a)))) (q (q (q (w 0x1e6e11b84588de3 0x11543cec31b0885 0xb7e16f803c8f3f 0x1e8601080610241) (w 0x16723d1c2f50b31 0xbec2d147a585f6 0x1ea60bc82568f4f 0x16623d5c171032d)) (q (w 0x1e942d147ad85ee 0x1ebe10b85a48f4b 0x16361a282170b19 0x167c008800d0acd) (w 0xc4c2184567800e 0x6bc0d347b18636 0x1ed61ce82ec8f67 0x7aa373c3190dcd))) (q (q (w 0x41407d47b780ee 0x159a3dcc399017e 0x8d414745678b3e 0x1eee117828a8b3f) (w 0x1ef60e584410865 0x1efe12b806304a5 0x11742d781cf0c19 0xbec2aa47c188c2)) (q (w 0x4f40cc47c38aba 0x24604886ec8f8b 0x1792376c05f0249 0xc1421b47c785ee) (w 0x10c40f284368f93 0x60423947cb860a 0x1f2c0ea843688e7 0x104c23841d5860a)))))) (q (q (q (q (q (w 0x140620a85008f9b 0x1bfa15cc2b90559 0x1bfe0ca81f702e2 0x6523e7c6a30c39) (w 0x6dc3c346578cae 0x7400f83e88fa3 0xc3418a83788fa7 0x2c05147d58e9a)) (q (w 0xeec21947d78006 0x41c20a830d0e22 0xbb41bc83150202 0x2c168874d0fae) (w 0x3fc12c818502f6 0x50430342ed819e 0x1fc33843158b3a 0x1f6e03f85888fb3))) (q (q (w 0x150a3eec07f0645 0x1f7e2da855d017a 0x1f862e282fb0b7d 0x178a3f1c3050861) (w 0x15523f2c5fd05e6 0x1c26147e78a32 0x15a23f4c619001a 0x1fae2d8800d000e)) (q (w 0x692252c0c90949 0x3400381230242 0xc435847ed8276 0x16aa358c1a7034a) (w 0x443f547ef85ea 0x1fc617d86048fd7 0x48a07ec3a501f9 0x1efc35847f38276)))) (q (q (q (w 0x1efe00887ec8d63 0x1542358c6b104ad 0x3426047ed85ee 0x155c0088557000e) (w 0x1fb63f6855c8feb 0x1c00680110ad5 0x22410347f78b82 0xc5c33247f9829e)) (q (w 0xbd42de47fb8866 0x112a3ffc5bf0ffb 0x19d4161450d8a1a 0x20060f382528ceb) (w 0x200e0b481650349 0xb4a402c2af07d1 0x201e1be86f90096 0x17d2404c2fb0c2d))) (q (q (w 0xbd42f8480b85ea 0x5d43668256901b 0x20060f088008d9b 0x203e0b481650345) (w 0x10ca360c2f50d81 0x105c2384811877e 0xdf437c82d29027 0x205e02280fe902b)) (q (w 0x24240cc3a3012e 0x20640918307100e 0x5e41d180cf0daa 0xe8e40586108123) (w 0x1a403c14f040d 0x1af240cc231046e 0x17ca363c6c70d82 0x103c1dd481b85ea))))) (q (q (q (q (w 0x14b417a8528903b 0x20860d8813a903f 0x2052411c2f50bc5 0x1b26005839f0d92) (w 0xa3a412c2f50bd9 0x1ccc04e4827846e 0x840d4409d8666 0x1bb423788298036)) (q (w 0x156a415c2050402 0xb2c3a4482d88be 0x1162417c45508ae 0x110c18d82a70e92) (w 0xdc12a4749905e 0x20c60f281ed06be 0x1542419c3ed0839 0xffc212483585ea))) (q (q (w 0xf8e1fd83e2906f 0x1e1a174c2eb05d1 0x89c10042eb844e 0x20ee0c784229073) (w 0x14b241ec22708b1 0x183a296c33f0686 0x14b629685370682 0x18042fb83450a55)) (q (w 0xb2416246018a5a 0xcc0d2483f8662 0x59c0d448418352 0xb2422c484382d6) (w 0x5243df48458662 0x1bb2423c3c50776 0x212612a825702f2 0xa2a425c37f06ed)))) (q (q (q (w 0x19ba426c23904ce 0xd34373484f8716 0xef614e83bc869b 0x1e821dfc29d077d) (w 0xc743bd46e78536 0xbe01782de8ef7 0xd5216fc3c905c1 0x103c3ac42e18736)) (q (w 0x1d6614c879286ab 0x1d5a3c9c10d1099 0xe7c39347578742 0x135e00884d68e4f) (w 0x201a252c39f0949 0xd4c42247a18136 0xe62dd803886a7 0x1a6a2ddc5710e95))) (q (q (w 0x1a8c417469b8742 0x32606486c88e97 0x152176c39d05d9 0x292029c0530006) (w 0x135a02ac0a1000a 0x105434d40a18276 0x135e1318444814b 0x10ca2d8c5b10fd5)) (q (w 0x1c2234dc317088a 0x1efc2be46c98036 0x109421183c7031e 0x1fae17a853c8e13) (w 0x1efc403c21d0511 0x88c10e857c905f 0xf1c1e48420908b 0x17d415886288843)))))))) (q (q (q (q (q (q (q (w 0x214600d8204909b 0x11c236bc3990dad 0x13ec1f84853873e 0xef61de83e089f7) (w 0x115242ac3df0865 0x794101485783da 0x44268485988aa 0x134630e8007001a)) (q (w 0x1ed21f4c67507d1 0xe4c409467585a2 0x21761c9837890b7 0x1c2242fc0d90225) (w 0x1efa430c19104c6 0xbaa431c26504c6 0x17412a4865836e 0x13f627e825490cf))) (q (q (w 0x21a613181350d42 0x1fea368c1b90da1 0x5341dd486b839e 0x58c2a7486d8d36) (w 0x44093486f8f12 0xf161e28007001a 0x482438c1c50141 0x4ec00688738022)) (q (w 0x21de0d6878690eb 0x98c350819d0511 0x21ee0d8828890f3 0xe5a43ec8130775) (w 0xc14399487f8832 0x95c13588709103 0x714128488384b2 0x84101488584d2)))) (q (q (q (w 0x80a443c1cf0a9e 0x52e010814b10e2 0x1ba2444c1e90865 0xccc19b8693058e) (w 0x222e089828a8dd3 0x27a428c01d10a1 0x110a446c34f06c6 0x2212221c1cf038a)) (q (w 0x17412c40c38186 0x223e0e68203110b 0xf42448c3290e39 0x1e7c41e43ed87da) (w 0x158a449c3ff0f3f 0x1e7422c482d905a 0x10541cb489588aa 0x1d163a28724872f))) (q (q (w 0x225e01b803b0dc5 0x14bc00680110a3d 0x5228fc52f000e 0x1854008800d000e) (w 0x4400381228a5f 0x226e1e2869a9133 0x159244ec2270446 0x17a4008800d000e)) (q (w 0x5ce2558172913f 0x22862d884670a5d 0xf261e383c9083d 0x107e23284630b65) (w 0x14ae03f80750a55 0x3400880070ae9 0x148403b859a9147 0x1814451452b8a56))))) (q (q (q (q (w 0x1fa600887e88b37 0x189a451c1410b11 0xdda2d2c5a50282 0xe6c18286f90dd2) (w 0xb2416582e08c4f 0x494168883e8593 0xb8421a83d900be 0x1d6418e85171102)) (q (w 0x189c37182c9055a 0xe6c1bb86f90daa 0x1fc0fa42c9860a 0x1ba600d80f883eb) (w 0x15523acc3fb0f35 0x1c0c24b483f8b12 0x229e25587aa914b 0x22a6308845d0c19))) (q (q (w 0xe6c2aa807f0bed 0x128c28448ab873e 0xf2c1e384528947 0x94c0fc81a48a13) (w 0xa6c15185ba83f3 0x5dc32e48ad853a 0x73c21a417784ca 0x83c33b875a915f)) (q (w 0xcce02f83328cef 0x19ca458c3bf02f5 0x4d437b48b38212 0x22d6325871a8def) (w 0x3ea0a3c1470351 0x1aca45bc3990216 0x1f4c1f448b982e2 0x1f4e1c2853e87d3)))) (q (q (q (w 0x11520c9c13d0325 0xd8c22b48bb87e6 0xf8e0a483e2917b 0x115a05ec0bd0a7d) (w 0x1a62118c4410462 0x17ea29fc1e303c2 0xeba45fc5ad08ce 0x190c13b435b86b6)) (q (w 0xebe1c9837684ef 0xed21fec3fd0849 0x141c21e464386b2 0x230629585528a0f) (w 0x80a337c10b0cdd 0x1f1410247fb8ff6 0x230e07680730f8b 0x131403986510f89))) (q (q (w 0x19c2328c27d0ce2 0x7943a447c580e6 0x210441548c58e96 0x78c0f382009057) (w 0xfcc0da873a918f 0x65c28748c9844e 0x18bc22f863c9197 0x206e19f881a919b)) (q (w 0x1d82467c39f0229 0x8440fa84bb0902 0x234e234864e91a3 0x235617a839d0be5) (w 0x20d246bc39d0f45 0x2366262863f0ec2 0xe7446c86bf0ff9 0x1d8246cc8d511ae)))))) (q (q (q (q (q (w 0x40446c48db8936 0x5c40c948dd919e 0x2dc0398257040a 0x9f407580ed04b6) (w 0x64e26584830936 0x10941f584690891 0x220c0bc856491bf 0x17344158145029e)) (q (w 0x31435282f50bd2 0x237c36045cd873a 0x64c27685130752 0x20d41ce85cd0a1e) (w 0xe743fe45cd873a 0x173646a85cd0ffb 0x1734415c39d1015 0x5e4061889e8b9b))) (q (q (w 0x17bc2b281af0366 0x1a9417d82f5073a 0x60c44140c38952 0x11742f841bb8376) (w 0x6ec0b1854f0953 0xbd4062839d0bd2 0x23861ce883491bf 0x20ac2e680c311bd)) (q (w 0x30c19f88d48187 0x233c2e6c10111ba 0x23761cf88d891ab 0xea246fc2f5113d) (w 0x1934274844b08d2 0x82413f84c70992 0x5d413581f888d3 0x48410347bf8f7e)))) (q (q (q (w 0x4ec0088007001a 0xbec31b48e390e2 0x1efe31087bf035e 0xfac31b81bb0849) (w 0x3ac22682fb016e 0x1314263863f0c9a 0x158c47187bf04fe 0x82419f84690c42)) (q (w 0x61c0714469822a 0x2dc441c8830f7f 0x9fc262863f01d6 0x18742b084d104d6) (w 0x134608a820908d2 0x31430ec26b1105 0x45426885c10fee 0x170640d83a889a3))) (q (q (w 0x2c4056839f09a1 0x235446e821f0452 0x9640c2827289a3 0x140c0cd47f784aa) (w 0x206e0b8850381da 0x80c12c813d00e6 0xbf445748838402 0x63c0c4825691ab)) (q (w 0x237635787f68313 0x1d82471c4630c61 0x9ec472c4c50c7e 0x155412a825b11cf) (w 0x16423f3c7e70382 0x165c3f380b70c96 0x192e2df85550b3a 0x1a44039813d0b11))))) (q (q (q (q (w 0x1bd435282030402 0x9a4135859b0452 0x15543e0825904aa 0x40432580c50202) (w 0x134646784d10c22 0xa461488293064d 0x1924149c76111ad 0x1a4612a825b0c97)) (q (w 0xbc1ae830d06f5 0x7940e480e308ae 0x4d4134806d0396 0x1b61ce86c0805f) (w 0xea419c845907fe 0x235c3b0863f09ca 0x79645287608393 0x2840ba850f0b42))) (q (q (w 0x11b412b81710392 0x117c017864b04b6 0x134434886a30642 0xbe08088e1018a) (w 0xd7603f86810b21 0x159c262807f0909 0x121612d826b04f6 0xb405082ab0079)) (q (w 0x121412b80e3030e 0x23942b3403d8382 0x95412d826b04f6 0x95a01ec0c5007a) (w 0x1fd413580c50f7e 0x8cc11d80b1007a 0x404268802f0412 0xf612d87d8805f)))) (q (q (q (w 0x952058c1e50a1d 0xbc415403d807a 0x59c30e8870805f 0x115405780b3040a) (w 0x2ce11686a308ae 0x8ce37a861d000d 0x38e12b802d01c5 0x21c40b387c50409)) (q (w 0x494071825b04d6 0xa8c03784590466 0x71405984430f3a 0x8b435286a3039e) (w 0x59c00687f280df 0x9ac057808908b2 0x954101820104d2 0x1a8c062806f04b2))) (q (q (w 0xbc268822d0d4a 0x2ce080867c80df 0x2bc3fa816708b1 0x80c100826904d6) (w 0x1bc06280b304aa 0x1344017822d0202 0x1be15883d4805f 0x143c059c8a501d9)) (q (w 0x8ce0e0851881c7 0x1d82017c02f119d 0xbc3fe42698ca6 0x184422f8608805f) (w 0x13b2017c02f0547 0xe1440542ab91b6 0x12162e083d58fd6 0xe7424282ab0f45))))))) (q (q (q (q (q (q (w 0x13460dc88368557 0x1b041f982f50bd5 0x159e1d483390ee6 0x159c30ec3850fd5) (w 0x11f427281f70282 0x1fc3b084950c7e 0x282325c1c111ae 0xce429f877307fe)) (q (w 0xa4a329c3a90d82 0x194a149c4ed0936 0x143c43b82930c3a 0x8e422387cf0c96) (w 0x227a149c39d1016 0x5c41e9835f0562 0x115c0cd83eb07fe 0x1b0419c81410ee6))) (q (q (w 0x12ac27283a90ace 0x125424b863f09ea 0x1a1c46b82390ec2 0xffc384419b8472) (w 0x6d434c877304c6 0x8e41d486c10672 0x159e3b085a087a7 0x143c1e984ed0936)) (q (w 0xf54405845f0336 0x23840868293073a 0xaac470419b820e 0x66e083810d0336) (w 0xa4e3c381830e19 0x2032155c8310019 0x202c0e7839d08ba 0xf560cd83d3873a)))) (q (q (q (w 0x1174261461d805e 0x12640b382ab096e 0x2bc04487730ebe 0x187410182010d0e) (w 0x66c11286a50d46 0xe7440642ab805e 0x1cc32a84848987 0xf4c1ce861d8406)) (q (w 0x66c112810d0556 0xbc083882d005e 0xbec19f8634805f 0xbc15142ab8752) (w 0xf4e3e08610805f 0x12b422f84810acd 0x5c40ba850f032e 0x192e1fd83e68acf))) (q (q (w 0x72635181c90141 0x11740e481cb0985 0x95c415837f0ace 0xbc08a80dd01b2) (w 0x130e1ce85c08393 0x72641681c911b1 0x159e06e80d904a9 0xe7c0e485c1822a)) (q (w 0x117c2d341c9805e 0x82411986538b42 0xdac46e42338392 0x8cc41645678ace) (w 0xbc1cf81c90ace 0x8ce18e84428393 0x13b422f81930b85 0x238c31d45678752))))) (q (q (q (q (w 0x21c40ba850f0ace 0xce4057820502ce 0x8b43e7845708aa 0x8cc0e7837f088e) (w 0x36406e82570392 0x117431c4567805e 0xe7c23481cf0c73 0x173411480ad038a)) (q (w 0x170a340c1c90ace 0x1a06340869188be 0x1a042e484690c79 0x159c2e680ad0452) (w 0x4540e481c5073e 0xbc1cf85c1073e 0xe7c33e81c8822b 0x11742af4115822a))) (q (q (w 0xe7c08a85c08393 0xf561ea8115805e 0x187424c877b08ad 0x80412a80af105a) (w 0xdac14983d50406 0x4340cd8225073a 0xa8c017839f022a 0x83c03c86ca805f)) (q (w 0xc641658366822b 0x18aa0cdc45708aa 0x148218cc5ed05e6 0x14921b5c6b70f5e) (w 0x14721eac6b70dba 0x11a6190852b00f2 0x14d228ec0770ca9 0x3444c452188ba)))) (q (q (q (w 0x1da40c945358276 0x19ec3b041938996 0x13f627e82528abf 0x22e22b3c6190fd1) (w 0x170612a825904b6 0x8022e6c4630c65 0x1c006861d8242 0x18cc231862a8cab)) (q (w 0x1ade22f85fa8d03 0x17da365c39b1045 0x98431b46dd8736 0x124426246f58a86) (w 0xe0426a449184fe 0x91438143818706 0x11842d74245892e 0x1c261cf88348e07))) (q (q (w 0x18f2386c39f0aa9 0x84434e47698d7e 0x47602d811c8ee7 0x86226ac33b09a9) (w 0x66412e825f02b6 0x12b4264827d04fe 0x1314124856c8433 0x1c5a124c27d0d66)) (q (w 0x11ec102838100e6 0x97c1048215027a 0x9f413f819904ba 0x91412380ea842b) (w 0x143c1ce87ef0492 0x91e3338196848b 0x1162124c39d0e11 0x1eac12b44c987e6)))))) (q (q (q (q (q (w 0x19c424b825b0956 0x15b62cc807f0ec2 0x17d444181cf0951 0x12a628780c5045a) (w 0x17bc22681bb0d4d 0x30c17d82090452 0x144c25485f3067e 0x17a4062856d0326)) (q (w 0x394237839d0bc6 0xcec1d440c38a1e 0x4a417c83810942 0x97412f820d08f6) (w 0x18fc338869d09ca 0x14f42cc876100fe 0x178c2e5856f0bce 0xa2072c0c3073a))) (q (q (w 0x1f4000848702be 0x3b424880b90176 0x1944240825b01d6 0x131410a40018432) (w 0x1ec24b863f0956 0xa6261833f0702 0x2a4223822d0001 0x15bc2e585e303de)) (q (w 0x17ca000c50f0bce 0x64c27680010052 0x172c2b785e70a7a 0x30c072839d0bc6) (w 0xa5c1f040018a1e 0x11042c24029853a 0x1f60e584fc80f7 0x1cea05cc46d11a5)))) (q (q (q (w 0x3442b240bb90e2 0xbd400040c381a6 0x18dc23085b48003 0x16ac23085f481cb) (w 0x57e05086548253 0x520c9c1250c39 0x9120ddc56908ce 0x1092000c39b0002)) (q (w 0x624438421587ee 0xbcc31941898846 0x600082a28433 0x922122c44308ad) (w 0x11bc1f442498002 0x18dc22f862a8677 0x84419f844c87c3 0x17b420585ee87d3))) (q (q (w 0x166410885f28847 0x1c00884cc8887 0x110445d444d801a 0x924000870c88db) (w 0x2012000c39d0ffe 0x10b422a4249827a 0x5ce0b98496890f 0x18b2248c1830a69)) (q (w 0x107c2db84a988ce 0x17fc23185fa883f 0x144e22e88e28987 0x144c316845f0c75) (w 0x96413285348a7b 0xbd4094456584aa 0x6dc05084fc8253 0x1f60db807d0372))))) (q (q (q (q (w 0x16ca2b4c1ed0865 0x16e22b6c45f08c2 0x1f22b7c46708be 0x237c03ec13904c6) (w 0x4383876f0372 0x1f603e85268b33 0xa3c11a80a11135 0x282293c46f0842)) (q (w 0x6e41e2869b0792 0x16641e4c46f0a4e 0x1f6000870700fa 0x1f4237802f0d95) (w 0x1eea03ec1290a7a 0x117c297452784c6 0x1f603e86c08b33 0x16ae30484670b5d))) (q (q (w 0x6e43b745af80fa 0x149c38383c90b36 0x179429e80010d7a 0x1b72000c5af00fa) (w 0x1f42d78001005e 0x440af400188de 0x1194254402f8276 0x17d417b863680fb)) (q (w 0x2f605e85ac82bf 0x1132000c39d0001 0xbcc2f643c98c2e 0x2f605e80ea889b) (w 0x230a232c1b90f1d 0x158a254c4830936 0x148a2d6c5390a2a 0x16b4230854b0a3a)))) (q (q (q (w 0x1802230c4ed0936 0x154a28ec3a70736 0x180a05ec39b017a 0x2f2291c39b0fa6) (w 0x148c1d484ed0936 0x428e8461017b 0x154a2a5c3a70322 0x13b423084a90736)) (q (w 0x154e1ce812888c3 0x6dc062877911bd 0x6f406282928b5f 0x64400081130b5e) (w 0xa241458553074e 0x14e41a086028b5f 0x16be1ce85ae8b6b 0x62623784210311))) (q (q (w 0x9540c481b711bd 0x1b43658485018a 0x16bc2a98227043a 0x1de40174189873a) (w 0x12a42ab80c50526 0xa2c0c880010226 0x14542b94293874e 0x12a63fa851f0736)) (q (w 0x16b428fc45f0a61 0xe6c261867d0a2a 0x40628255039e 0x13b424d83a70322) (w 0x158a261c5530312 0x95c05b80eb0392 0x425481830cba 0x44c14683a70322))))))))) (q (q (q (q (q (q (q (q (w 0xe9c0c880010986 0x13b4149821d0936 0x1b20c4c5530312 0x62411182890372) (w 0x2c02e877e8313 0x27c0cd82a90626 0x11541fc832b06ce 0x80c39d875d0ebe)) (q (w 0x1e3a0cdc1e303da 0x9bc1d381910002 0x66c01781890316 0xe9c0c880010d46) (w 0xe1429d419b8312 0x18421a807d0b72 0x2f41d48321013e 0xe9c0c880010a3a))) (q (q (w 0x7b4101875d0a96 0x1f60c4826d03c6 0x16c429781730951 0x9bc0c5878e82e7) (w 0x40cd807d02e6 0xe740c483a70322 0x1c9422e861880fb 0x5ce2c283c50796)) (q (w 0x1f41318265005e 0x9bc450407d8312 0x152c24280bc8337 0xe9c0c880010a3a) (w 0x159a05ec39d0336 0xf14435819b88ba 0x89c05e82650b0a 0x1f60c4807d043a)))) (q (q (q (w 0x1f423784d100d9 0xbf416e837a817b 0x3b424a84dd0646 0x35c10286cb00e6) (w 0xa3c0b383f70802 0x4cc23781b9084a 0xdfc0c4807d0446 0x405e851d0752)) (q (w 0x118403683a70322 0x99c1d381910002 0x20d403e82230312 0x153c3cf406d873a) (w 0x88c098816302d6 0x9b62d686028393 0x1b41d484850a45 0x64400080bd0a3a))) (q (q (w 0x88c2324293874e 0x644000807d00da 0xedc1f642dd874e 0x4f40a6869b0bd6) (w 0x17bc2f8854f039e 0x862195c1310be6 0x11741958883039e 0x3ac13680b705ba)) (q (w 0x13b4272849b09e6 0x644000839b0526 0x1b4138882d0446 0xe9c03e812f0262) (w 0x1b61ce80bd0312 0x107417984230be9 0x1ff41cf806c80fb 0x80c0a9809e80db))))) (q (q (q (q (w 0x28205ec73b0402 0x15ec42641898f9e 0x17d417987b70c6e 0x15b42b786308433) (w 0xf7c3a0801084db 0x153c3c48687017a 0x11c411386a3039e 0x2c02e85d2817b)) (q (w 0x73c4438203013e 0x1e2440e886a8527 0xf8216ec57b08e2 0x117c18c432b85e6) (w 0x1b416e83410432 0x1c5210cc19104ea 0x54c28083ed8036 0x5dc12a80d1024e))) (q (q (w 0x1a6c1dd83c504ca 0x2f40e7821910d2 0x1b4054832104da 0x86629e819104ea) (w 0xa4a0dec1bd100d 0x88c19080a90322 0x86629e826d0432 0x1c3c144826f0225)) (q (w 0x1f8c1e580a1036e 0xe9c39d81c7117e 0xdd2089c57b0776 0xf7c21b426f90be) (w 0x121a200c83907ef 0xf6c17043d787ae 0xcb41f24423907a 0x1f8c211844f03fe)))) (q (q (q (w 0x7fe182840107ae 0x16ea1fbc3f70401 0xc6c16244018f62 0x1b02211c665054e) (w 0x1b405482190226 0x1f8a089c19104ea 0xeec45f83050846 0x22b413a806d0af6)) (q (w 0x86408986c1044e 0xddc18288228227 0xa2413880d701ba 0x4bc09881b9051e) (w 0x1b408986c10446 0x1aaa06bc21904ea 0x44e13a806d0de6 0x9be182826f0dc5))) (q (q (w 0x9bc211c2990dd5 0x28438783530f2e 0x1f2c18285710f92 0xb84172837484df) (w 0xb9618287b10a2e 0xb942dd822704dd 0xc1423885470776 0x9c4445426f874e)) (q (w 0x1e4222ec12f0262 0x1b8c1ba80d901b6 0xd4c22e8423060a 0x151c1dd82e50b76) (w 0x88c182857108e2 0xe9c06b811304de 0x864054827500da 0x4d40f681bc81af)))))) (q (q (q (q (q (w 0x8041ef869b0866 0x28444e40d9881e 0x21b439e40db843a 0x87444e41138262) (w 0x2f40ff873a837b 0x2f623881cf044e 0x174093809b0fc9 0xf14132817704aa)) (q (w 0x21a405e82dd0d36 0xf7c1dd41ff839e 0x1c54113886b04df 0xeea16ec1cf0406) (w 0x2f40ff869b0a8e 0x73c434847105ba 0x1c741828292817b 0x88c39e814d0776))) (q (q (w 0x64406b81cf017a 0x864054827500da 0x35e0cd8584817b 0x66e11388590f3d) (w 0x89c35188650175 0x2f605e853c8177 0x1dc20ffc1c510d1 0x1e7c20282a70596)) (q (w 0x866113873b038a 0xb9611181311125 0x21ca15dc2bb0669 0xcd6006813b000e) (w 0xa22211c1910835 0x1176100873b02c6 0x2ea10ac1b90429 0x2f4416446185ca)))) (q (q (q (w 0x11961dd886a817b 0xcb6011832d0e25 0x1b405e857b0d85 0xfcc41e448584ea) (w 0x11c42088128890f 0x196a254c27500da 0x12a432f84a908ce 0xeec44884988953)) (q (w 0x153c34382030526 0x12142908227039e 0x2f40c885390a6e 0x3437344858952) (w 0x11c434381ff07ee 0x5340e782030f9e 0x89429e83f78a9e 0x9d403684a9090a))) (q (q (w 0x20f408944c38322 0x80c0b3828f015e 0x73c2a7878910de 0x121411284c30322) (w 0x8cc1bb44d18952 0x2bc04684570d9e 0xa3c41c8205049a 0x4c40e487490512)) (q (w 0x1a8c23086a50432 0x89413a806d0322 0x18e431e408d8952 0x130c24284d1011a) (w 0x11c408980d8811b 0x147c29c40d9839e 0x14f205ec0bd040b 0x111c05e822501b2))))) (q (q (q (q (w 0x1b42548191011a 0x5dc1e2421984ea 0x44c43481210d36 0x8ce0e7854f115a) (w 0x6440e781130f11 0x89410c808d088e 0x23629e84a9017a 0x9540b880b7048d)) (q (w 0x99c0868286817b 0x2f605e865c8433 0x89614c82d10325 0xa1e25b845f0029) (w 0x89c456812b01b5 0x109a06dc2950446 0x12641b382a50d5a 0x219441c886f07fe))) (q (q (w 0x26404382270176 0x207416e869b062e 0x73c238857b03fe 0x2ee1cd8880810f) (w 0x22aa14ac3c70591 0x7bc23442a58726 0xb261cc88b283df 0x1d12230c05f10cd)) (q (w 0xffc4644469838a 0xf061e084fa890b 0x1e7a254c3bf108d 0x1a8c3a444c3844e) (w 0x13ce35188c489a3 0x14f227dc21d10f1 0xd43ea4501810e 0xe9c280808c8a2b)))) (q (q (q (w 0x9b413a806d0322 0xec174841a8a03 0xd9c15082c70326 0x12641fb874b087e) (w 0x9642a78887088e 0x11c40e7825504ca 0x3641dd869a8327 0x3bc12a82630326)) (q (w 0x41c10181d101e6 0x3bc16e4193839e 0x64c141847104aa 0x23c09140ef839e) (w 0xbec1f04193812a 0x1b4077853c8507 0x14040c883a704ea 0x962150c08d04da))) (q (q (w 0x6c28a8193024a 0x1b5407d80f90de2 0x23413682a1019e 0x8ca163c27500da) (w 0xa3a0e8c1d1110e 0x74422383f710de 0x9d40368191058e 0x1b6150826d011a)) (q (w 0x99432e81830519 0x1b416381cf037a 0x36a036c26d0542 0x119412a8153018e) (w 0x6f4113826502ee 0x14f40e787150406 0x234136806d0132 0x266112837880db))))))) (q (q (q (q (q (q (w 0x1b220e8c18302f5 0x102c3044225860a 0x1124288847f1066 0x1f1a119c6450c0e) (w 0x8cc30742a18a8e 0x183c308843b0542 0x41c2fb852d0c1a 0x1b4305810b00da)) (q (w 0x3bc38142338216 0x42c30881910466 0x42c454423380da 0x21c13642a180da) (w 0x42c0c882330542 0xa8603688a88467 0xb1e29c884d0f6d 0xa8a1fbc0c50ea1))) (q (q (w 0x99405e440b80da 0x73c34d8113078a 0x20b40c8826d03fe 0x180a05ec2330a7a) (w 0x21c07742338d6e 0x1a1c24c80af0526 0x89c0e7854f0406 0x64405e82a10e06)) (q (w 0xa4a043c06d0c22 0x42c29e826d044e 0x64405e808708b6 0x2f614d8430810f) (w 0x3400881211071 0x72409d8189000e 0x89c351844704c6 0x5ac261400d8316)))) (q (q (q (w 0x121422a40118262 0x3be11381e303da 0x73c32e81830379 0x21c146828b04da) (w 0x364437413b8a7a 0x14f409d828104da 0xa442e7416b8322 0x6f613281bc8307)) (q (w 0xa3c29e826d039e 0x21e043813b02d6 0x4ee2fd83430a61 0x153a0b5c22301ad) (w 0xefc435869b09f6 0x72623881cf0a1e 0x78e308833f0c05 0x14f404381c904d9))) (q (q (w 0xeec0ff869a810f 0x1a6a0e4c53d039e 0x73c2a781a10d42 0xeec29e886b08e2) (w 0x73c29e41c98392 0x7260e4826c8523 0x42c2ae87df01d5 0xf140bb80da8527)) (q (w 0x36404d80930d36 0x105c16e811303fe 0x14f41368471039e 0x1cea043c0870392) (w 0xbcc30440d98b02 0x5de087829281b7 0x27c009805d1091 0x8040ce82528393))))) (q (q (q (q (w 0xa4e0ba8534833b 0xd7a0cec8710339 0x21ac34d854f0342 0x22b40e783bf1022) (w 0x73c382871485bb 0x5e406982588877 0x9540e6812288cb 0x195c13e450184ae)) (q (w 0x145606884cc8a23 0xde417e837f09cd 0x106417844e786fa 0x1476049877685e3) (w 0x172228fc1cf0d01 0x5140d2452184fe 0x6ce20981b30a47 0xb4a280c7a90a01))) (q (q (w 0x10da01fc03f0d2a 0xba2032c06300ca 0xb341ac42d38046 0x6ac0b4829286b3) (w 0xdcc17441ab8352 0x14b6066872e8527 0xdd229bc17904b1 0xa5c19842cf859e)) (q (w 0xa641ac42978536 0xb3e16780388533 0x168a0f7c1ef1181 0x134c14543598f5a) (w 0x152e3eb80fe8a77 0xae207ec08501f9 0x133215cc2e1052e 0x1652063c0c70196)))) (q (q (q (w 0x83c34e40cb87aa 0x154e0dc882685c3 0x10c22abc1110769 0x9fa1ecc45307b2) (w 0xccc04e456786d6 0x15b633086d88667 0x52620b81490c95 0x8621f1c41707c5)) (q (w 0x5042d14219846a 0xdc32e456f8c4a 0x24c09140378f02 0x1e6a049c2070f42) (w 0xa7405e457187fe 0x14ac0f78548817b 0x71e0e3818883df 0xc9a11ec23d084d))) (q (q (w 0x16242a844278cf6 0x55e00e81568a57 0x6fa2b9c0730d39 0x104c3d941bf9176) (w 0xc005809e8b03 0x640ad84728b5b 0x6640cb80590056 0x126c24180ed01d6)) (q (w 0x103c391401983ba 0x1661aa818d0057 0xf020c6c3a10575 0x6413e419782c2) (w 0xfa200cc4cb04fe 0x128c0e142bb87d6 0x33c1bc4355887a 0xefc0f481aa8783)))))) (q (q (q (q (q (w 0x221c1f4c71d115e 0x11ce28d8322887b 0x20520e6c1cd1109 0x1bf2251c0d100c2) (w 0x3741bc45af8cfe 0x23522d8c78104e6 0x109c07445b78872 0x7dc1248326884f)) (q (w 0x926237847d09ba 0x3fa2dcc55f064d 0x61429a45bb9052 0x5b622b81e702da) (w 0x16f2065c36b0195 0x1dc191436b8886 0x88c43d40778686 0x110c0ce82888887))) (q (q (w 0x2104027419d90ee 0x672221c69f028a 0x218a2e5c13904c6 0x79c42b459f8b3e) (w 0x5ec215854a8b9f 0x9940d686b08a97 0x41b345e782ea 0x17a60f7869c86cf)) (q (w 0x55e0d381570349 0x17ae24184bd0dfd 0x7c21ccc3990001 0x15a427e41f1896a) (w 0x15a60e58135103a 0xb9e1ce841505cd 0x75e183830503ad 0xa3414581690921)))) (q (q (q (w 0x1246082884e860f 0x13322f7c6fb0e6d 0x79c10145f181a6 0x51430b88710792) (w 0x8242bb87208bef 0x934063855d0406 0x171431b814f016e 0x17dc135854304ca)) (q (w 0x150c38586808a87 0x14022a1c5f7030a 0x14062a1814f0bb2 0x5d42a1865d0d01) (w 0x21c434685148aef 0x150c0a286170aee 0xf22280c14f0a02 0x79c0d288030316))) (q (q (w 0x140438a8680834b 0x87c11483c88a03 0x133406385368a2b 0x31e280808f012a) (w 0x5e4407803104b1 0x17f42d78076899b 0x10cc3e482fd0872 0xefc2318633086e)) (q (w 0x157431586350412 0x14de28081fb018e 0x20a404987750391 0x1cc2ec85371006) (w 0x5a4063855d0412 0x133411185c50a66 0xf2428081fd03f6 0x23c0e444cd8a2a))))) (q (q (q (q (w 0x1476280801b0a3a 0x4b40bc803104a1 0x7f42ec801b0a3a 0xc60f3850103f6) (w 0x11da096c1791001 0x2dc21e825185fa 0x118c35781c90c66 0x64c2fe855d0686)) (q (w 0x18ac09688010126 0x18d426681e70062 0x7ec0fe86170bb2 0xc628a85330a02) (w 0xc4110822b0791 0x96c05b82768063 0x31c12982590aba 0x14040fd820900e6))) (q (q (w 0x89c2e2803102ea 0x69416e8680818f 0xc40ba8253018e 0xc628081fd03f6) (w 0x53c2f840c78402 0x14040e68259018e 0xeec38e40c78a3e 0x5e42a781510dce)) (q (w 0x140401885cd025b 0xb7a018c0c70c56 0x3414740c7831e 0x20ba006c2270f22) (w 0x172a0c7c46f10c6 0x9940fc41a5843a 0x11bc43b81ad02ea 0xbf415784268393)))) (q (q (q (w 0xde41ba82f1016e 0x344033881483f3 0x12d433140678016 0x78418341fb8422) (w 0x1e433b41e18516 0xb7e1c083a884ef 0x27a178c07f0b71 0xf4a1bac34f117a)) (q (w 0xf262c5838180da 0x101415382cb0489 0x9160e281cf112a 0xb2e000839b013d) (w 0x158c2da82c70c05 0x27a163c2e30c22 0x1ae21e9c76b0eda 0x1bd413e4405873e))) (q (q (w 0x11fc262841d0b8a 0x115a213c4970c7e 0x34c04c437586ea 0xa8428740998006) (w 0xc2150c1c9039e 0xe042c5819d0fe2 0x166c036857c8063 0xa2401886d1036a)) (q (w 0x143a018c2a1038a 0x6cc430419d8702 0x92c237819d036a 0x35c0d88522833b) (w 0xf240e281cf08de 0xa84018824b033a 0xa840e281cf02d6 0x6940a2802e8063)))))))) (q (q (q (q (q (q (q (w 0x15d403684be81af 0x1d74101868f08c2 0x206c447416b8062 0x3d4287882d0596) (w 0x98c0178163051e 0x1d7434380d702d6 0x80c0398201027a 0x4e40b9402f8062)) (q (w 0xc401786870266 0x11bc0da8420805f 0x181403688451012 0x94a06bc02f026e) (w 0x7240c785350502 0x211207ac223043a 0x88c10e859b00da 0x3c404682a282c7))) (q (q (w 0x88c10e8565060e 0x3d40b1826504a6 0x143c017803101ae 0xc401780d701ea) (w 0x14d2018c26d005f 0x11b2046c1650d5e 0x1e419240d78442 0x16c407d40f18682)) (q (w 0x42c29540f58076 0x42c44641638bca 0xc61c9803082d7 0x117443780110489) (w 0x143a008c2270ece 0x13ec43a41738816 0xa441008145029e 0x1a8c0b9818f90ee)))) (q (q (q (w 0x9b40178087044e 0x89c351818e82e7 0xe4c1368087031f 0xe4c043419d82e6) (w 0xf0c0b941a582e6 0x71614888388367 0x89c27983dd0335 0x726148826c8337)) (q (w 0x58c20a81ff09a1 0x6cc0e4820300e6 0x89c0ce850f074e 0x71409e8173001a) (w 0x1b620b1c26d034a 0xd3c0b585ad00ba 0x221c34382030932 0x42c0e28163039e))) (q (q (w 0x694113800d08b6 0x1761368173033a 0x58e2fa845f0bd9 0x6ce02e819d8822) (w 0x6cc23883ab005d 0x71400682270932 0x6ce136805d10ca 0x21d4131869903fd)) (q (w 0x21940a581b305ca 0x9b411386a3038a 0xba02ec08700ba 0xc402e402f8726) (w 0x1760ce84708063 0x1c520cec6710aa1 0xfb2012c0250046 0x614230401d803a))))) (q (q (q (q (w 0xd0c32741b3839a 0x7fe1e28688838b 0x73c3858185011a 0x1c720b2c1e702ca) (w 0x91609181270536 0x1c72125c65d08c2 0x73403081b31162 0x5943c042818016)) (q (w 0x5960e78203040e 0x1941df83df0875 0x14140820702ca 0x9bc2384281839e) (w 0x1c72137c1cf040e 0x7401282938526 0x11c40a9841b0543 0xb960e7820702ca))) (q (q (w 0x17417280d30241 0x81c0b284710502 0x73c137871d0536 0x53c20c80c284df) (w 0x73c103816504de 0x824443420788e2 0x18fc26286b50186 0x2dc2de855101d2)) (q (w 0x4d40e7826b0fee 0xeec15040c38062 0x9bc069812a84df 0x10541dd871d0536) (w 0x1fdc03982810186 0xc409a81cf04d6 0x4d413587f7019e 0x552061c1cf0062)))) (q (q (q (w 0x231c05e881110aa 0x3d205ec13103da 0x1c2c122870b0066 0xa040188273017e) (w 0x81c04a80bd0186 0x130207ac1cf08e2 0x1cc018856b0ce2 0x6742de412b8502)) (q (w 0x96c069812a82ab 0x4ae23880f5040e 0x27c0cec32f05d1 0xe3c1e980b484d7) (w 0x264269871100e2 0x14d413582290b62 0x106c38e84330796 0xec00781790776))) (q (q (w 0x4ac38582450066 0x81c06182810062 0x11c405e80f500ba 0x10540aa405d839e) (w 0x96c039803100ba 0x17607a8471040e 0x146c32785b700ed 0x9e42f984c50686)) (q (w 0x154429485e30456 0x82401885bd113e 0xeec14985d280e3 0x940018071082a) (w 0x17ca012c887003a 0x178c21c822b038a 0x20442c3889f0a52 0x79c01281910832)))))) (q (q (q (q (q (w 0x221c044809b0412 0x30c07a805d0012 0x11c40e7803104b6 0x22c44444025840e) (w 0x9ba02ec6f70482 0x22d42f14071882a 0x1c42de85510a52 0x22404d80950412)) (q (w 0xdc05b824b110e 0x11c410380250f02 0xa4410040258062 0x26602380fe80e3) (w 0x174457837108e1 0x874110821f03d2 0x197401b87810262 0x4b4101405d8a7a))) (q (q (w 0x197427e805d016b 0x1c2a02ec1350a7a 0x544069850f1172 0x221c1dd830b024e) (w 0x231c2e18725115e 0x96c13181ed03ce 0x1c9a02ec53d00ba 0x27c1cf83c101ba)) (q (w 0x2f629e8273060a 0x30e2fd813b0645 0x21741bc839f0595 0x143c2e085c281eb) (w 0xeb4006412b849e 0x44c304849901ea 0x4ac036873d0446 0x14bc001800b0076)))) (q (q (q (w 0x93c0c281650db2 0x44e287805d0a7a 0x8242bc81bd0b85 0x33c00a855b110e) (w 0x2dc12d80d301a2 0x44e29e81130e16 0x80c0e680d30029 0x4ae127853d110e)) (q (w 0x203c0d1818b0a5d 0x34400a801d029e 0x14f4127812b01a6 0x30a095c11300ba) (w 0x10e428d88af05fa 0x4ec13d864f098a 0x8a404985c30c5e 0x82404682230456))) (q (q (w 0x5d40bc812d0a5e 0x4ac0b2870b00e6 0x185429e825b0226 0xfa2046c05d0bae) (w 0x4ec2ad801d04a2 0x14c40c9824b0bf6 0x8a438a80930c5e 0x2d429781450456)) (q (w 0x1742eb861502ea 0x1e0405b865d006e 0x150202ec53d011a 0x18c426280c50e42) (w 0x2dc2e1871b0c7e 0x1822049c5310412 0x1b411380870726 0x26c04485fb0126))))) (q (q (q (q (w 0x175c0c9824b0ab6 0x14f432e80370f02 0x2dc0b886688127 0x24c38a813d0f02) (w 0x23402e850f0cba 0x33c2ad405d8a7a 0x14f4046878100ba 0x221c125820280bb)) (q (w 0x14f4046803700ba 0xde01b824a80bb 0x5440e681b302f5 0x1b9c38e83bb024e) (w 0xda4238408d8a7a 0xf7c0f688af01ea 0x614127800b078a 0x5e401d853d006e))) (q (q (w 0x14d2049c14d011a 0x24c21984690796 0x614127854f029a 0x14f44438203006e) (w 0x11641d680f48127 0x1b414784d70c22 0x153c046800b006e 0x1b6287853d110e)) (q (w 0x3741c6836501bd 0x9cc39c80bd01ea 0xcc0c2800b001e 0x1b409984690e3a) (w 0x10cc18b878902ce 0xec04980d90776 0x93c2a7808d02f2 0x14f41018887006e)))) (q (q (q (w 0x1c2a036c05d08be 0x80c046806d01a6 0x1b629e88870a9e 0x1722046c0d3096d) (w 0x18fc262827b037a 0x20b430185390e36 0x82402e845f0a7a 0x22404a825b00da)) (q (w 0x73405b808d0136 0x117c29e865d0e16 0x8ac16e408d80ba 0xc0bd8585028e) (w 0x8242904093803a 0x89c0178086816b 0x1c6c31f84c5016a 0x117c41686030a72))) (q (q (w 0x22404d806d00ba 0x6aa017c0b7012a 0x24c0cf816903fe 0x1e0435786d9030a) (w 0x14f4001801d005e 0x1b40fe805d08be 0xa04238401d811a 0x21e0ff8534805f)) (q (w 0x1d32044c4730989 0xe7c019803b017a 0xdc0c2808f0326 0x1904416408f8a7a) (w 0x88c45685c9011e 0x614043822b0452 0x7401b825b03ce 0x117c29e8073011a))))))) (q (q (q (q (q (q (w 0x76036820900ba 0x8b41038755058d 0x1f241b7837108a2 0xeec38e84330ff6) (w 0x344067812102a6 0x17422f85e101a6 0x740b2871500da 0x166200ec26d0a7a)) (q (w 0xde0c886850362 0x15a202ec39f0781 0x103c10a406d8826 0x2361ce852c810f) (w 0xb3a047c3a50131 0x2c2514093863e 0x26614b82c4812b 0x132014c0290e85))) (q (q (w 0xe740fc404d8006 0x2d6176840c8137 0xae205ec50902d9 0x6c422140df8736) (w 0x4861a880ba8227 0x1f2419b82c10775 0x8cc039839b060a 0x3a629e859101d2)) (q (w 0x26a095c3570175 0x1924074409b8092 0x18c42a085a104c2 0x31405b801d0b86) (w 0x9b406980d1050e 0x4ee04d8592825b 0x5162138409048d 0x1f7426a885b0c21)))) (q (q (q (w 0x50c0fb81c300b6 0x109c0a282d90b26 0x10a41e684c907e2 0x5c05b82430a7a) (w 0x177c06980d1050e 0x111c24a84dd08fa 0x12c423d820900fe 0x11d427b84a708f2)) (q (w 0x151413e825f04ba 0x160c30f826d018a 0x18fc262827f041a 0x143a0a1c45f0b92) (w 0xc9c426809b1146 0x10dc17e837306de 0x137429e83bb0c52 0x34414380e9092a))) (q (q (w 0x1fc05b826d01a6 0x18420a2c01d0b4e 0x50c19c836305be 0x974106847b028a) (w 0x8cc13e827f04be 0x15142ef85c90256 0x131430f8583018a 0x169c074863f09ca)) (q (w 0xa1c00e812d08be 0x2dc13680d301a2 0x1d6c29c41438a7a 0x18fc26285c90286) (w 0x4b422f85a701d2 0x34c0688287003a 0x13143b480b704da 0x17242d380e90c7e))))) (q (q (q (q (w 0x2dc00e812d08be 0x9b406980d1050e 0xe4c2ab8538825b 0xc8419c81e30686) (w 0x14ec1d841438c7a 0xaca0a2c3930222 0x7dc1e783ef05e6 0x136424f82ff00b6)) (q (w 0x128414f84cf09f2 0x16e1d48383061e 0x514145831b09ad 0x16c308814d8222) (w 0x58410482130a72 0x10d421c84490896 0x50c19180e705fa 0x5c29e84290c7a))) (q (q (w 0x139423e864d025a 0x125426e81830c7e 0x34c068828701d2 0x1514190807f016e) (w 0x5e30f826d018a 0xeec40e839702bd 0x14f41c98471086e 0xdbc39a87dc80b7)) (q (w 0x125426e805b05fa 0x34c068828701d2 0x16e1c980b704da 0xc3c0ae80690b51) (w 0x177438c80ab0706 0x206429c85b502fe 0x188419081830472 0x17d2073c61f0b06)))) (q (q (q (w 0xf1420380870656 0x9b421b87830776 0x50409d41438a7a 0x16141fd8629109a) (w 0xc9c19c823108b2 0xbf41b9836f0fba 0x7d407386870286 0x137423e848900fe)) (q (w 0x3a431f84e5092a 0x2dc06980d1050e 0x14f413680c50a8a 0x16c308812d002e) (w 0x16142b8828281cf 0xbf43ee83390462 0x39c10486870286 0x14f400b805b0c22))) (q (q (w 0x3a424a84dd025a 0x9b406980d1050e 0xcf410d4017816e 0x13bc27884a10966) (w 0x7dc1e881d9023e 0x26c287814103ea 0xac41b9836f0bda 0xeec31182d5086e)) (q (w 0x10fc0ac83fb055a 0x115c29783eb0806 0xc9c19c823108b2 0x9d400484290fba) (w 0x13740c184f508fa 0x1fc05b80e9092a 0x111c30986150642 0xbdc1f0405b8a7a)))))) (q (q (q (q (q (w 0x101c04385ed0137 0x10dc3c183bb078a 0xa1c343805b05fa 0x117c13680d301a2) (w 0x16e096853d002e 0x94c0b881751195 0x4b402d881904ca 0xa1c07484970956)) (q (w 0x185405b80d301a2 0x16e136801708be 0x21e191811d0895 0xcfc3048111060d) (w 0x5d4287813f010e 0x5fc132823f04a6 0x1854121801d026a 0x1a043c2090c5e))) (q (q (w 0x10d2003c235045e 0x14c417e86fd0872 0x21c00380e78186 0x14f410481f506ba) (w 0x18bc30a807f0642 0xc84073853c800f 0x51430440878c5e 0x112c073c339067e)) (q (w 0x182208ec62f0872 0x1f7419c833f0cda 0x47e17e837106de 0x14f4043811d086a) (w 0x18ba043c62f00fe 0x53430440e781ce 0x47c21a80e70eca 0x1c04382130a62)))) (q (q (q (w 0x117c2a0805b0c5e 0x11f426e84e5002e 0x3a424a863f0c9a 0xa1c06280b70a7a) (w 0x9b409680d301a2 0xaa41ce872a800f 0x134c26b837706f6 0x78a00bc25504b2)) (q (w 0x96c269864f075e 0x84412a84390c7a 0x14f421a80170b92 0x18f400e865304da) (w 0x1fc3b985c8802f 0x14e202dc3930aae 0xce40f1805b00ee 0xbf42af83210fba))) (q (q (w 0x1c190863d002e 0x194a00bc01d0ca6 0x172202dc01d0ec2 0x1614104823711ce) (w 0xce400b85cf08b2 0x96412a818504b6 0x9b400e8653000e 0x2c409856c80ef)) (q (w 0x21e136853d000a 0x524143801f0351 0x5e420b83e30952 0x1614071801f84da) (w 0x19c42e440e382e2 0x21c071826301cf 0x96c00b85e100fe 0x1c12c8255030a))))) (q (q (q (w 0x21e136801d0ca6 0x79c2208263037d 0x614136853d0262 0x39e0d880e681c7) (w 0x1c12c81710161 0x2c6136801d0ca6 0x1fc07180e70b09 0x522071c18504b6)) (q (w 0x38c058411d856e 0x96412a8017010e 0x9b400e8653000e 0x143c0a08502810f) (w 0x9b412c817100fe 0x194c00380870c52 0x126c02d40b1803a 0x1064024884280b7))) (q (q (w 0xc9c3ee884d00ee 0x5e4143805b09c2 0xbf418585850162 0x21c1dd84370f7a) (w 0x61429e801700fe 0x194c003825904aa 0x2f203bc26d003a 0x213419c814900f6)) (w 0x1fc19387dd055e 0x39c00f407b830a 0x10dc3c183bb078a 0xfc26d0a7a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(3,801725951662022687),(6,1121502422638190752),(8,616566683599667826651366351022),(10,80273610948714),(11,1116990572444966943),(12,130869909619371662761017375),(14,1499314),(15,338956133298846304105051739992181442863126),(18,1094496767792570446),(20,71939646596776410427867342),(21,136905372786864),(23,1094496767792570515),(24,12953509966),(27,869293696008708268),(28,999920077649854668),(30,56523849801476330251280415),(31,67102910174520934988464278),(38,71939277553793149131014283),(41,113261375897743),(42,963870386419859607),(44,136905372786861),(45,238056213504031),(46,120959836577951),(50,133605830647955),(51,999912379524694163),(54,1094507216642728117),(55,108202661326189092844003375),(56,102816686727334),(59,999896982133334047),(61,3813766390565668828251620893119195783423778847),(62,13577884615418080723041),(68,1445703864736694294),(70,113810125013131),(71,932332544376094855),(72,968376735967305887),(73,122060556353675),(74,999912379524505747),(76,69521425955105635693084872),(77,1966159),(78,549710667370013839713662861458),(80,1026919683100868776),(82,127008023109774),(89,25841342078998),(90,4340948218881719101721666196332686),(92,4612231005115496538168),(93,133605160050823),(94,1121530462130905259),(97,103371053468128013053476886),(99,15906611389),(100,113260436381843),(101,1116998272919207993),(107,9187573055923462529205),(108,8486331036855090684078),(109,123152886480975),(111,73450766964290252902662348),(114,16107651184),(116,10552339325116261589018),(119,75264524470952838343073969),(120,12618009843414642122777),(122,66498373347121390960132230),(126,932333094467477639),(137,589321725500818631656786346118),(138,3210026235790281293849),(139,8265136746105329164440),(142,9187518994034223079593),(144,1094498418938814599),(145,873792345753075846),(146,873796743799586950),(147,124804368777350),(148,13825949793),(149,1121529912307687559),(150,105565062914079),(163,8781442908838773768327),(164,1121523314097250473),(165,68915671629080378624761991),(171,71939572589096243238879400),(177,1687630),(178,1094477526070411414),(181,616562149648228911029689663622),(185,15033966775),(187,86447051553017398090276976),(189,95669055742090),(190,102266125508746),(196,6789212565475876470904),(198,1040450275608486038),(199,1121502422638190767),(201,7158160953350030549130),(203,36271648864092855810228258),(205,5050919226832647649456245804687510),(206,7933050325029493072014),(210,16644579511),(221,102264380407942),(227,73449032767664997121982584),(228,1499315),(232,97318457401482),(234,8966135551548611543186),(235,968389930576674995),(240,8412584595705744941216),(242,391843407305457695),(245,396364600662286358),(247,963870386419859479),(248,292764765796057126),(253,544971292731129894),(258,1245208),(268,7121285482350571135129),(274,1094496769671291015),(281,1753174),(286,596758434119064598669413482648),(290,73449143448125039587704966),(292,8539466439748039542110470267093014),(308,3579082729849721643039),(310,186),(315,391848905400533017),(320,1094506113641406611),(321,1966177),(323,9799024774),(328,12550856883),(330,133606300901530),(332,9187505493132019622091),(335,1805998431794724930),(337,1835104),(338,122601989398551),(341,12987624852547017867351),(349,113647623771502378138214455),(353,963883583378350214),(356,123708548309145),(361,932356183674699911),(368,292764214429425686),(371,127007486197958),(372,113813011087502),(373,9187347846252058771629),(375,8781650092012610896007),(376,391858252256043039),(390,1089988771796639890),(394,8486511180284925698087),(396,131955220627553),(405,16106922063),(406,119310837670039),(409,549710667370013839715072196760),(410,1026919682631073959),(413,69823805015486530030190735),(419,8412728726839155589314),(421,8412692696941886718105),(422,8412728729038313152706),(425,9187478466036227449016),(426,307044495029234019142147137554),(428,131955221250102),(429,68917073752787109503582361),(430,3209985700644520189978),(431,134702725243050),(432,1040449725517127830),(435,67708074123674889355853998),(437,9150512907648506642489),(442,616567892340979451651708567686),(460,122607224742041),(465,15034073212),(476,968389382498336903),(477,1884387),(478,1090001967278514374),(482,124806650757288),(490,1116998270905163831),(491,75264598465117808737321139),(492,75264635376620353927921863),(496,1966192),(506,16175128777),(507,106115422896285),(510,1121528814339956912),(512,1117026313419038930),(514,120960373448863),(515,1892559),(518,103366643826847),(527,1982650),(529,1080995317645164591),(533,95669055742095),(546,136355885252788),(550,113257281831009),(557,1121520015226888345),(562,102816284008587),(574,3449143),(576,3514655),(577,3547439),(578,75264524651099022461124785),(579,9187564043225643098295),(581,3514649),(582,3547417),(583,3416349),(584,15100797085),(590,1116998267818156087),(594,87971601784979),(599,9150593984536427307062),(601,3350841),(606,3547447),(608,711649014735487006),(609,9187568547373482696884),(613,3547457),(616,75264561576132708304060583),(617,136355885326525),(618,123314123386405015691821122),(619,9150688559029829476539),(621,2810177),(622,3449175),(623,3514711),(625,1085489569880162446),(627,67102836166825372690341910),(628,3514721),(629,252231819058208793),(634,3449191),(643,14757953769650516557876),(644,16711983320),(646,4464634536726975152184),(647,1425454),(648,292766964282376230),(649,115),(651,133605831188693),(652,391843957598208031),(653,3383639),(659,869297544567718041),(663,98967590600810),(666,1026919682631098536),(670,242),(671,1085473625216540847),(675,15503966415),(677,4503224825360030010990379807228056),(681,1121528811319795872),(687,188572083085343),(691,1441288232415461441),(694,73449401720558119835222150),(695,8855473083357954695207),(697,83017490432031),(701,16175128798),(704,1085463729074946190),(706,98967590600828),(708,25841073643542),(710,4464548965583463874585),(711,123709488177312),(712,1288077325875011610),(715,9150593972441799458873),(719,4827778044664656202240418783690905),(722,9150620988537844391975),(725,15033909344),(730,963853891463290969),(733,589326560576871754073241665671),(743,136904768463029),(744,3383607),(749,136904298913997),(750,12618009843415447429145),(755,8781523983528879317165),(756,64684246675877799494352927),(757,130873119749151757873496086),(759,9187505493131885347010),(764,8191196629828960985235),(768,1117015867252736089),(787,1094500068206264470),(799,3383583),(801,75264044999740253321838752),(803,8191286716664982528139),(806,3449209),(809,1490998),(812,127008023109837),(813,16106995809),(816,8965991420966902775942),(818,136355885252793),(821,7121280982050149761170),(823,123709823656095),(824,35738154688534),(825,1013431975439237273),(826,130855776403595),(827,292764215704494102),(828,1544765462205054998),(833,1292563332980850710),(837,16309330098),(840,12885925952),(841,122060220686486),(843,14899863727),(844,1085473625686343855),(845,1117026313418735794),(846,35737886253078),(852,292764765796057110),(861,13872496542762075086873),(863,175929981149239),(866,7084261359569871495198),(867,16107962574),(868,999917328870269063),(870,8781492448434943377550),(873,102816283967647),(874,14899765402),(875,1013416029702013078),(876,842270998531358858),(877,102816283836459),(879,8191327264457946112150),(880,1013428127551529110),(881,133605092835482),(882,999912930287149198),(884,8191075032088930541703),(886,873796744135131270),(887,1013431976446288075),(889,16175055055),(892,122059885224090),(893,1026944424931295426),(896,1085489569880162502),(901,1094477526070542490),(904,1103487474507022492),(908,1585320401323089945),(910,1094498968359362743),(911,252231819058208790),(915,87971601817742),(916,396364601467592726),(918,193528878342232),(920,8191331737267690741902),(921,999917878962176135),(923,136904298954967),(925,8486331036855090659496),(927,9187550532427432263849),(931,1121530463808970968),(934,999914579554689163),(935,11437373169657520209951),(936,869297544366366874),(937,869297544366383261),(938,15101296856),(939,1040450275608510671),(940,1121523315305357481),(944,157236001693727),(945,136355885252797),(946,1585335794821431325),(947,1121502422705299632),(949,9187505488733838868674),(950,9187505488733100589209),(958,1121523865061089449),(961,1121529911972421813),(962,103366643761311),(965,6715326495144419672203),(966,9187564044322335940742),(968,1121502422705299616),(969,1121502422637977753),(970,1121529913046376658),(972,1094496768799236243),(978,131956429209654),(979,131953609941046),(986,130855776895118),(987,396364600662286361),(988,1013412731167154318),(990,1121529913046163637),(993,131956429013022),(996,133605831139506),(997,133605831139509),(998,16175055023),(999,15369437304),(1000,1085473625619234989),(1005,391843407305424927),(1006,12617969311018801094687),(1008,131956429291584),(1009,134156727894231),(1014,131955221053470),(1019,7084391996402779259034),(1020,824256600088977543),(1032,9003105614084372316335),(1033,15503966383),(1034,999914579822854282),(1035,8191142586083341156487),(1039,123159127982104),(1040,7195099482442733838508),(1042,13825294433),(1045,14966292577),(1046,1294366),(1050,113260301656094),(1053,1085498364765012141),(1054,1121523865061171383),(1055,8264852966542716223510),(1061,122059884806237),(1062,1035941172315086919),(1064,101167351849095),(1065,1949855),(1069,15503990959),(1086,15235530927),(1087,15101190319),(1099,133605092581515),(1105,463901001343295510),(1107,28522668079),(1115,1013416029702013070),(1123,103916131229862),(1126,2031736),(1128,4464503914743111925791),(1131,122607761104950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576202,get4 s2576202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xbf402d84e100f5 0xc00286d9003e 0x96c00b807f0a7a 0x1c12c8255030a) (w 0xe74136801d0ca6 0x13742ee401f80ee 0x40768539092a 0xbf4185828702f2)) (q (w 0x184403f826d0a7a 0x1394396405b8726 0xec2da863f06f6 0xc8436c800101da) (w 0x16c1c9861100fe 0x1c12c8077003e 0x1ee00e865304da 0x52416183f50655))) (q (q (w 0x1e0c1dd83c500f6 0x17d400f805b086e 0x1dc1c9839d0c22 0x9b412a8259030a) (w 0x7432980070642 0x194a00bc53d002e 0x9b436d801d03ca 0x7e00e8653000e)) (q (w 0x7432980070079 0x5c22f85c304da 0x16e15882f0807b 0x12620c8049028d) (w 0xa1c024805b0bd9 0x188c21b82fd0616 0x14d40bc853d0776 0xdc00b845f0c2a)))) (q (q (q (w 0x96412a818504c6 0x9b400e8653000e 0x12601e801f0a1e 0xce419f87590c5d) (w 0x139442d86090eca 0x14d402480ed0c7e 0xf43a882630a82 0x143c12a8259030a)) (q (w 0x5c22f8615003e 0x194c136800700fe 0xe6c4094007803a 0x5e29e87c90776) (w 0x17b41f0834f01b5 0xc6c052857b088a 0xa1c1af86c90176 0xe6c06980d103a2))) (q (q (w 0x1f241dd8305086a 0x8cc00b826d0a7a 0xec36c401f800e 0x9b429e86e304b2) (w 0x19941444017802e 0x1d94304834f09ae 0xce418d863f09ca 0x150414380bb01d2)) (q (w 0x34c06280d1003e 0x194c1368017016e 0x1c1198305086a 0x7e318853d003a) (w 0x18bc1ea850d0c11 0xce41a5876b068e 0xddc1bf831d01be 0x194c00f812d0df2))))) (q (q (q (q (w 0xeec14e868b0736 0xc1421a84390f92 0x14f400e80070466 0x15ec1958610803f) (w 0x14e435d863d069e 0x294045864d0bea 0x3a419c8337092a 0xa1c36480bb0582)) (q (w 0x5c05b80d301a2 0xeec21c801f08be 0xe6c18287c9086a 0x9b429e80070466) (w 0x1b62003c01d0ca6 0x96429e8091112e 0x9b4003882d019e 0x11440b78534802f))) (q (q (w 0x67c0d081ed089e 0x6141cf86d51022 0x96429e868b081a 0x9b4003882d019e) (w 0x83c044827a803f 0xf629c80790b92 0x742a5801f10a5 0x9642068185073e)) (q (w 0x9b4003882d019e 0x21440b401f802e 0x33c1cf8179050e 0x10ac398404984da) (w 0x1db437c830b0092 0x6141cf86d5003e 0x20b40678259081a 0x14f4345826d000e)))) (q (q (q (w 0x41c38880bc803f 0x12421580fb0202 0x10340c2801f073e 0x1c41680cf04b2) (w 0x1be401f401f84da 0xc2c04087990db2 0xe7c29e801f0016 0x9b4003882d019e)) (q (w 0xab408e8534803f 0x1e0c40a831d0776 0x101421b84350df2 0x5e429e868b0daa) (w 0xe7c00e801f0a96 0x96400b840d030a 0x9b4003882d019e 0x20b41cf887c807f))) (q (q (w 0x1de429882c80b7 0x1dc20984190d8d 0xe7c00e801f0a96 0x5c12c840d030a) (w 0x9b4003882d019e 0x42c3dc87f680ef 0x3ec02d87bd00ee 0xfc1858287008a)) (q (w 0x14f400f854b02f2 0x9642068185073e 0x9b4003882d019e 0x18f200fc01d002e) (w 0xf629c803d0686 0x1e413d84db0185 0x117c29885c30c5e 0xa1a01ec3d5007a)))))) (q (q (q (q (q (w 0x1b5c025801b0192 0x9b406788b70216 0x10142698434807f 0x20b4136840d0a7a) (w 0xf2025c01f000e 0x194c36c803f0092 0x103412d80cf04b2 0x8cc1368007105a)) (q (w 0xbf400f801d002e 0xfe29e804b0616 0xcc2a5810901f5 0xe7c00e803f02f2) (w 0x33c12c840d030a 0x5c1368007105a 0x3fc03984e68067 0xe7c36c842b0076))) (q (q (w 0x33c12c840d030a 0xcfc1368007105a 0x5c119801f119a 0x16ea019c0330546) (w 0xf40228263006e 0x5e40248811050e 0xc2c18187630066 0x8cc00f804b05fa)) (q (w 0x96412d8185002e 0xe7c067840d0daa 0x9b43298007105a 0xd52003c01d0a7a) (w 0x7cc0ed831100ae 0x1e410986bb0156 0x138425e848d0686 0x16aa00bc51b0a16)))) (q (q (q (w 0xcfc286401d8252 0xce1ce8696803f 0xc201bc6c50a91 0xbdc018403d85ea) (w 0x62419a8200807f 0x69411384470f9e 0xfc01e860a808b 0xe4c0cd8470807b)) (q (w 0x1cc05b820302ca 0x5dc07680eb00e2 0x42c2ae81a5044e 0xfe01f80e48093) (w 0x122006c1a5001a 0x664256848105ee 0x1c40a8850f027a 0x340d28227007e))) (q (q (w 0x98c02240498062 0x12e0d282eb0ece 0xfc0d2818f0021 0xbc0b540118092) (w 0x59c3be82030756 0x12c0a5829109a2 0x44142826504c6 0x3401f80710092)) (q (w 0x69411384470f9e 0x460d68820801b 0xef2006c00d0079 0x103c24380d7065a) (w 0xb8c10180d9090a 0x1140d282270062 0xbe00681b70372 0x111c0db81b9038d))))) (q (q (q (q (w 0xf600681a5044e 0x104c29f883b0089 0x89c00681b50d32 0x17bc04f403f834a) (w 0x3c005803f0406 0xa3c0858113009e 0xb8c20981b507fa 0x3422387cf0062)) (q (w 0x89c428817308b6 0x3bc0224031834a 0x1e442a9828f0316 0xfe00681a5044e) (w 0xbe00681b5005d 0xbc01e8291083d 0x340188580805f 0x6940178767030a))) (q (q (w 0x9c41408424807b 0x20f42e784c302d6 0x5cc01f810f001a 0x804010802f0ece) (w 0x69411381c90406 0xdd4005817c8093 0x104c01881ed034e 0xffc3c6804b008a)) (q (w 0xfc085800d0092 0x84017876702e6 0x89c0e482030402 0xf439d4021834a) (w 0x7240158021025e 0x694113800d005e 0x8621f83d8801b 0xae18481d3086d)))) (q (q (q (w 0x18d2017c0370ac1 0xc62d185c50422 0x170c2d086bf0c5d 0xf60e084ea806f) (w 0x1a01fc1c1000d 0x892022c53d0396 0x1ba439340498736 0x11c2025c0c1073e)) (q (w 0x9429e404f873a 0x15e00d82ee804b 0xb34174405b8822 0x1de208804e80e3) (w 0x14f400381cf04d9 0x206200873280f7 0xa9c1a483010131 0x8419840878736))) (q (q (w 0x861cd876b055a 0xf2044c59f0519 0x1bec1d9403d8426 0x27e1c986730123) (w 0x14f2052c8970a79 0xaac30740b18f92 0xc5403f883e8177 0xbec2b740bd8b3a)) (q (w 0x32603a82048187 0x14f206bc8a30c51 0xbf41db80d9886e 0xe541a7809881b7) (w 0x38e34180ec8133 0x1c072c6610a79 0xcea002c00b000a 0x12f436681f7027a))))))) (q (q (q (q (q (q (w 0xfe427080a106ce 0xa43ee83c707f6 0x1fc0e0846f0672 0xf841f5807c8017) (w 0x13fc005874708a6 0xbf41b883030492 0xe4c15181c10862 0x8cc1cf882d00fe)) (q (w 0x1141ce86530736 0x2e003826d039e 0x1f61f082fb0545 0x1cfc1e580a100b2) (w 0xe4c022800b08de 0xa202cc26d000e 0xe740058059089e 0x20b2005c39b08de))) (q (q (w 0x12ec240839f0ec2 0x70441686530e9e 0x8241cf8233000e 0x9b40e7839b08aa) (w 0x2e003800b085a 0xe4c00583f30d8d 0xffc195400b873a 0xe740b183930546)) (q (w 0x16622f86228053 0x39e0b182b1109a 0x81411d802908b1 0xa8c0f583390682) (w 0x20b4329807f0726 0x2c1ce80e7073e 0x1c13681cf0466 0x6bc04d40298736)))) (q (q (q (w 0x284000817502ae 0xce41a08509040a 0xe4c151802908de 0x73c119839d02c6) (w 0x1c13680450736 0x157c19240298016 0x20b4329807f0052 0x2c1ce80e7073e)) (q (w 0x1c13681cf0466 0x442f3400b8736 0x4609b846f0112 0x14f2014c3050a79) (w 0x10c429e40e98396 0x3be181853c81d7 0x14f207fc4290619 0x10fc29e4101885e))) (q (q (w 0x44e371853c821f 0x14f208ec71d0a79 0x75429e411f8a2e 0x4b63e5853c8253) (w 0x14f2097c69b0a79 0xa5429e41318fc6 0x4ee313853c826b 0x14f209fc3d70a79)) (q (w 0x37c29e406580ca 0x50e2b6853c81bf 0x14f20a2c70b0a79 0x91429e406d80da) (w 0x5260b2853c828f 0x14f2095c12b0a79 0xac29e414b8f2a 0x86010853c8057))))) (q (q (q (q (w 0x14f2090c1210a79 0x21c29e40818102 0x126024853c810f 0x2052005c00b0a79) (w 0x65c20e414d8052 0x19402f813a829f 0x143a02fc1290162 0x117c30a40658d2e)) (q (w 0x4e409b81330b0a 0x4ce01f871e8253 0x1bb409182590375 0x18414d801b0082) (w 0x29c1ce80568247 0xd6a02bc07b00c2 0xa6c174836d059a 0x6c011839d00aa))) (q (q (w 0x4a403d8061014e 0x194c22f80d6814f 0x1684451862281af 0x2f614180bc826f) (w 0x29c11987c30a1e 0x15c20a84190822 0x1a02bc02900f6 0x1bbc17440a78dda)) (q (w 0x191a0a8c3a10273 0xb240484153874a 0x18414d80a30212 0x3cc0a840918252) (w 0xe94194832f076a 0x5c2e340f380ae 0x117c23385250b2a 0x22dc26580370ace)))) (q (q (q (w 0xc8c1b980ff09c2 0x4e419c83130532 0x11c011808505d2 0x1cc07982330122) (w 0x15c1d2806105fa 0x1f200bc07b0252 0xe9403080a300b6 0xa402b807b002e)) (q (w 0xb4414d80a6806f 0xde02b8037010a 0xdc16980610375 0x11c1698142808f) (w 0xa6c01b87b50832 0x2ec2f584ec808f 0x139c257833f0b4a 0x16e119837906fe))) (q (q (w 0xc542cb81f10b7d 0x40422b805b0b3a 0x41c05780ad0382 0x18403980a3016a) (w 0x15c1d280fb002e 0x105420c850f0822 0xc03d80370f6a 0x9b401b819d008e)) (q (w 0xba2001c0570246 0xc02b80f7006e 0x5c01181ba802f 0x18400180cf019a) (w 0x4a4156400380ae 0x8e094834a802f 0x28201bc1290ed5 0x4a409d40478252)))))) (q (q (q (q (q (w 0x16e09480de80af 0x222030c1290df5 0x4a401040898252 0x246094809e8043) (w 0x190a04fc12903c1 0x4a402f40a18252 0x29e094834c80bf 0x632057c45f0bbd)) (q (w 0x2d601b87570006 0x7ea057c0af0ba9 0xe4401c40bb8282 0x25e04b808e8073) (w 0x494066c0d304d9 0x15c19b80630582 0xe6c34980070052 0x761ce801c80c7))) (q (q (w 0xa7a018c0310d39 0x2bc00c40d3815e 0x2be05784d48033 0x53206fc00d0cd5) (w 0xc1be40f38736 0xadc02640f7811a 0xe7402186e4809b 0x1b84030404385a2)) (q (w 0x48e178865281ff 0x23407f8233105a 0xdf41bc82fd0006 0xb441ce82e9055e) (w 0x20b2046c00f00f6 0x143c03d8415017a 0x23604686750086 0xb4404681130465)))) (q (q (q (w 0x138c168839d01ee 0x182046c2d1073a 0x10c007839d009a 0xe741bc404d882a) (w 0x35c09b40bd85a2 0x35c03f865281af 0x1ec41682330a1e 0x10405e804d0086)) (q (w 0xc07f404d811a 0xe7405e804d06fa 0x44a026c2d1001e 0x30c2c440bd85a2) (w 0x48a061c7a700fe 0x30c38080d7855e 0xdf417e80bd0466 0x143c03d82d1073a))) (q (q (w 0x10e02682a30086 0x8cc02180d705cd 0xdf417e80bd00f6 0x10441682d1073a) (w 0x1842020c0cd011a 0xdda021c3931056 0xac02f404d8052 0x2f622780ea811b)) (q (w 0x95a061c1090121 0x2fc3a98267013e 0x49c092812e813f 0xe0018330817f) (w 0x41c00384a501bd 0x3f441240d78486 0x6c429740df820e 0xe6429380110112))))) (q (q (q (q (w 0x2092008c10708de 0x442fc801502a6 0x41c06b85b301be 0xe6c37988248023) (w 0x39404583b8802b 0x1c22680290082 0x17c00a862b0bae 0xc6200ac00d0776)) (q (w 0xe6c00a857b0a8e 0x77c0ee80d4802b 0xd740fb815b0436 0x11f4249848f00fe) (w 0x168202fc591092a 0x542fd800d04d2 0x862044c0110ab6 0xb4297817b0362))) (q (q (w 0x3a412b80e1030e 0x4341fb8267018a 0xdfc1c2854104da 0x12cc057402d8c62) (w 0xddc05b805f05f2 0x150400381c10202 0x184c000826d0f26 0x16840548275074e)) (q (w 0xb4008855b001a 0xcfc317823908ae 0x35619c80150bf6 0xce17a80330bd9) (w 0x542fd826901aa 0x442ad800d0b42 0xb404440d5805a 0x1be405b805e8113)))) (q (q (q (w 0x2bc0e081010966 0x15041c882d5000e 0x184c000826d0f26 0x342d08275074e) (w 0xb4008855b0152 0x18bc11c8457063a 0xce400a85fb067e 0x4601980d50112)) (q (w 0x209402784110cb5 0x84153805a802b 0x34c2834021806e 0x1aec035806905ae) (w 0x142c05583a90eca 0x12ec2e8848b09d2 0x1c28981c103e6 0x207a016c3450426))) (q (q (w 0x70406d4033873a 0x13e0a0806f03ee 0x2e42c6846b003d 0x19e4078401f842e) (w 0x40c04f405f8382 0x1ae03d88d680d3 0x2334037c2130265 0x1ec1cd839f03de)) (q (w 0x1ae1cf882d00d6 0x183c1cf806f0aa9 0xe7c0f7806b0b3a 0x1ae1c9839b00f6) (w 0x2c03583930065 0x1ae077814a8067 0x1be08d81190329 0x51c08e83710289)))))))) (q (q (q (q (q (q (q (w 0x3440a44089824e 0x11943fc80890106 0x601980010522 0x20e1ce82f502c5) (w 0x16742cb82a50265 0x41cf80830aaa 0x42000c00b003a 0x10c01982a308be)) (q (w 0x15ec000c3930002 0x4600084708017 0xe1c1c480a700b5 0xce00087cc803b) (w 0x406c80930249 0x8c36f80168087 0x120c037801880b7 0x1be1fc80168033))) (q (q (w 0x82041c1110121 0x1822010c0290bb6 0x402d4015802a 0x5c15a80230006) (w 0x403240038002 0x8e03c802c802f 0x3ea02dc00101f1 0x437c40658002)) (q (w 0x246000874c8113 0xd4a04ec0010139 0x4425409f8002 0x24e0008092814f) (w 0x252054c0010665 0x403340958002 0x96000802480cf 0x282040c0010101)))) (q (q (q (w 0x401c40a18002 0x6000804c8073 0x14a026c19100a1 0x21fc28740518322) (w 0x2ae0c8842a80a7 0x1b62019c0330a1d 0x6440a140af8322 0x19e0c88066816f)) (q (w 0x13205cc19101e9 0x12c02d80b9006a 0x4141c580c10e4e 0x136072826c8097) (w 0x9b202dc0c504d9 0x93413640b9819e 0x246048826c8183 0x9b2062c78504d9))) (q (q (w 0x1fdc13640cf8fa2 0x1a6034826c81a3 0x9b2057c0af04d9 0x101413640b7816e) (w 0x25604a826c81a7 0x9b202ec05d04d9 0x1b4136406780ce 0x96012826c80db)) (q (w 0x9b206ac14904d9 0x11413640d7881a 0xae015826c808b 0x9b2002c00504d9) (w 0x5c36340d98da6 0x4b404080be802f 0x24a040c029011a 0xa40408445023e))))) (q (q (q (q (w 0x5a040c12d0262 0x1a442e440178066 0x24e04d8162811b 0x266014809f0131) (w 0x26405080ad0151 0x176c01480570162 0xcc049409b869e 0xc9a00bc01700a6)) (q (w 0x19da019c2b1009e 0x2543c5404f807e 0x812029c05701e6 0x3241704093841e) (w 0x20b4102808d0ca6 0x64c06a409580f6 0x27e0e480b901b2 0xe406280dd00c9))) (q (q (w 0x3cc044803b006a 0x2e401481130002 0xe60058087006b 0x1e400380e700bd) (w 0x8cc3298205041e 0x1b1c005808d0072 0x3ca01cc2a3012a 0x17e05c80c5014a)) (q (w 0x34a043c00b0d8d 0x75c098805f09a6 0xeec022c007008a 0x22601c8095010e) (w 0x2334102801f0745 0x8cc04686010546 0x9da00fc0890072 0x8cc00382050382)))) (q (q (q (w 0x5c04684230042 0x8f201cc01f0022 0x26402f8135018e 0x1b400580b90e6e) (w 0x229c25c405f8022 0x1e412d81f3018a 0x24c044c205022a 0x3440e0805f0466)) (q (w 0x5c046803900da 0x25424880110172 0x200fc653003e 0xfc0444001803a) (w 0x8cc00f80cb011a 0x763298017012a 0x194c02b8073009d 0x2e4046801d040a))) (q (q (w 0x45c032401d812a 0x61401d80ab00ba 0x2e404f80d901ae 0x740e48095002e) (w 0x144409e88c6803f 0x61412d804b04e6 0x36406b806702e2 0x23404a80170392)) (q (w 0xd8200ec01f003a 0x2d200fc0290ae6 0x81201cc01d0cb2 0x43c037403b809e) (w 0x194a01fc45708b2 0xb8c012803b8076 0x9401c81ef011a 0x1c201cc01d05c6)))))) (q (q (q (q (q (w 0x13401b82bd0092 0xa401580b1013a 0xde02082e3004a 0xdc0f7803b0119) (w 0x7417180250776 0x32c00f40378072 0x741718025006e 0xdc06585e9011a)) (q (w 0x23400e82e3004a 0xeec040401f905a 0xb8c0128037003e 0xdc06585e9003a) (w 0x23400e82e3004a 0x19dc102401f905a 0x23c0e080730ca6 0x2e402080b7015e))) (q (q (w 0x23400b82e3004a 0x13200ec01d003e 0x1c05c8041012e 0x960198016803f) (w 0x103c1f082f30545 0x9c02140338022 0x1164080838907b6 0x4409f8457007e)) (q (w 0xbf405e83e4804f 0xce43db8729055e 0x4f409f8051004e 0x70427581f70412) (w 0x8cc02a8007000a 0x125423e80330042 0x44006801701da 0x8140b18075003a)))) (q (q (q (w 0x4420787ec804f 0xcc01383588067 0x74008800d081e 0xa240dc8046804f) (w 0x2740608451019e 0x14c01480b10262 0xac008806d001a 0x5c00e80110846)) (q (w 0x164314402b8776 0xac11980250067 0x125423e84dd09ea 0x58c01380c901da) (w 0x20b400e800d0ca6 0x1c01e8204804b 0x340128653119a 0x96203882d003a))) (q (q (w 0x704019814101c5 0x20b4003820500ea 0x343298025002e 0x10540434025803a) (w 0x7c01a40118022 0x29a013c3bb00d6 0x13a4191871905fa 0x5040fb84bb09be)) (q (w 0x18442da803300f2 0x117c0138233040a 0x1c00a80b90382 0x9e01280170022) (w 0x233430f802d0a89 0x18c03982050546 0x117c013802500d2 0x1512015c01d002a))))) (q (q (q (q (w 0x1844466861f0046 0x5422f8233040a 0x11401583ba802b 0x340138015003e) (w 0x5600e802500d2 0x18400d858f0145 0x2e433786d7116e 0x3400a810b000a)) (q (w 0x34329801d004a 0x1f6c119400d803a 0x1fc02b8232802b 0x14140a7401b80e6) (w 0x6410581810812 0x1fc28c86710166 0x24416d83908033 0x4ac01482870086))) (q (q (w 0x54002806b001a 0x5c1dd80330282 0x228c01940158022 0x16c00d801d802e) (w 0x20b43298011002a 0x134020836a8023 0x1cc04582f30d52 0x70400683e100c6)) (q (w 0x186c2bf8018802b 0x704354849d0422 0xf34018807f000e 0x54119807f002e) (w 0x18c1194015800e 0x165c354807300fe 0x1f8400381c1002a 0x1aa200ac7a50022)))) (q (q (q (w 0x233400382110382 0x2e00580148033 0x23400ac07f0031 0xeec04082330ca6) (w 0x1aa2005c0110016 0x662a4806300e6 0x4f432682bb07cd 0xafc13f81f1098e)) (q (w 0x20d420a80410982 0x7042a480190466 0x6405d85588033 0x5c00380050382) (w 0x1584017854d0a92 0x1ec008800b0aaa 0xfc1c487548017 0x8cc03f86a90412))) (q (q (w 0x70400683630042 0x48406682868023 0x6002800d0002 0x4400080150465) (w 0x23432980070016 0xa1c066809a8003 0x342ed812b0006 0xe1dd806b000a)) (q (w 0xc119807f0039 0xe32980010016 0x233404088d10465 0xeec01981410006) (w 0x5c329808d0002 0x23a000c07b105a 0x2e402080b7010a 0xa8a001c00d002e))))))) (q (q (w 0xc002c16305ea 0x3400080c30002 0x1f403b80048003 0xc041800c8007) (w 0xe00480018002 0x2002c00f0001 0xc14340018026 0x50002)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h61 h95 h109 h117 h123 h125 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2576202 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1389 u95 95) u123 123),Z2692,Z4122⟩,⟨Z539,Z1643,Z3337,Z539⟩,⟨Z804,Z2093,Z3829,Z804⟩,⟨(R u18 Z1081 18),Z2342,Z4014,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1424,(R Z2907 u128 128),(R Z4152 u126 126)⟩,⟨Z561,(R u98 Z1730 98),Z3493,Z561⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,Z3923,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1168,(R u127 Z2425 127),(R Z4045 u117 117),Z1168⟩⟩,⟨⟨Z341,Z1446,Z2995,Z341⟩,⟨(R u109 Z648 109),Z1792,Z3587,(R u109 Z648 109)⟩,⟨Z935,Z2230,(R Z3956 u117 117),Z935⟩,⟨Z1235,(R u34 (R u18 Z2557 18) 34),Z4072,Z1235⟩⟩,⟨⟨(R u65 Z447 65),Z1516,(R u63 (R u61 Z3128 61) 63),(R u65 Z447 65)⟩,⟨Z721,(R u98 Z1948 98),Z3724,Z721⟩,⟨(R u18 Z985 18),Z2267,Z3979,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),(R Z2641 u123 123),(R Z4102 u126 126),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1394,(R u61 Z2709 61),(R Z4136 u117 117)⟩,⟨Z546,(R (R Z1654 u95 95) u128 128),Z3434,Z546⟩,⟨Z810,Z2106,Z3849,Z810⟩,⟨(R u82 Z1109 82),(R u109 Z2357 109),Z4021,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1428,Z2912,(R Z4157 u126 126)⟩,⟨Z565,(R u98 Z1739 98),Z3536,Z565⟩,⟨(R u18 (R Z900 u2 2) 18),Z2200,Z3928,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1180 u95 95),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4052,(R Z1180 u95 95)⟩⟩,⟨⟨Z345,(R u61 Z1467 61),(R (R Z3092 u59 59) u64 64),Z345⟩,⟨(R u109 Z657 109),(R u98 Z1828 98),Z3618,(R u109 Z657 109)⟩,⟨Z950,Z2252,Z3964,Z950⟩,⟨Z1267,(R u98 (R u82 Z2586 82) 98),(R Z4078 u126 126),Z1267⟩⟩,⟨⟨Z471,Z1532,(R u61 Z3183 61),Z471⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z2006 u104 104),Z3762,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1007 82),(R u109 Z2303 109),Z3986,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R Z2646 u123 123),Z4107,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1401,(R u127 Z2840 127),(R Z4140 u126 126)⟩,⟨Z551,(R u34 (R u1 Z1663 1) 34),Z3460,Z551⟩,⟨Z822,(R u34 Z2137 34),Z3862,Z822⟩,⟨Z1129,(R Z2381 u126 126),Z4030,Z1129⟩⟩,⟨⟨(R u65 Z231 65),Z1433,(R (R Z2959 u123 123) u125 125),(R (R Z4161 u117 117) u126 126)⟩,⟨Z603,Z1763,Z3559,Z603⟩,⟨(R u82 Z907 82),(R Z2217 u123 123),(R Z3935 u117 117),(R u82 Z907 82)⟩,⟨Z1213,(R Z2484 u128 128),Z4058,Z1213⟩⟩,⟨⟨(R Z349 u72 72),(R Z1494 u95 95),Z3113,(R Z349 u72 72)⟩,⟨(R u109 Z663 109),(R u109 Z1893 109),Z3637,(R u109 Z663 109)⟩,⟨Z961,Z2256,Z3969,Z961⟩,⟨Z1277,(R (R Z2616 u55 55) u59 59),Z4086,Z1277⟩⟩,⟨⟨(R Z510 u66 66),(R Z1551 u126 126),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z510 u66 66)⟩,⟨Z754,Z2010,Z3774,Z754⟩,⟨Z1023,(R u109 Z2315 109),Z3994,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2671 u36 36),Z4111,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1418,(R u127 Z2852 127),Z4148⟩,⟨Z557,(R u98 (R u65 Z1692 65) 98),Z3465,Z557⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2154 98),Z3875,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u127 Z2418 127),Z4038,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1439,Z2965,Z4165⟩,⟨Z619,Z1780,Z3577,Z619⟩,⟨(R u82 Z914 82),Z2223,(R Z3939 u126 126),(R u82 Z914 82)⟩,⟨Z1226,Z2513,(R Z4064 u126 126),Z1226⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),(R u1 Z417 1)⟩,⟨Z701,(R u40 (R u34 Z1917 34) 40),Z3703,Z701⟩,⟨Z970,Z2261,Z3975,Z970⟩,⟨(R u18 Z1290 18),Z2623,Z4096,(R u18 Z1290 18)⟩⟩,⟨⟨Z522,(R (R (R Z1628 u24 24) u31 31) u64 64),Z3327,Z522⟩,⟨(R Z773 u95 95),(R u40 (R u8 Z2026 8) 40),Z3799,(R Z773 u95 95)⟩,⟨Z1063,(R (R u109 Z2326 109) u125 125),(R Z4008 u117 117),Z1063⟩,⟨Z1369,Z2681,Z4117,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1390 u95 95) u123 123),Z2693,(R Z4123 u126 126)⟩,⟨Z541,Z1644,Z3339,Z541⟩,⟨Z806,(R u109 Z2096 109),Z3830,Z806⟩,⟨(R u82 Z1103 82),Z2344,(R Z4015 u126 126),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1425,(R (R Z2909 u104 104) u128 128),(R Z4153 u117 117)⟩,⟨Z562,(R u98 Z1732 98),Z3495,Z562⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2193 u47 47) u59 59),Z3924,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),(R u127 Z2427 127),Z4046,(R Z1176 u95 95)⟩⟩,⟨⟨Z342,Z1447,(R Z3016 u126 126),Z342⟩,⟨Z652,Z1794,Z3613,Z652⟩,⟨Z940,Z2233,Z3957,Z940⟩,⟨Z1260,(R u34 (R u18 Z2561 18) 34),(R Z4074 u117 117),Z1260⟩⟩,⟨⟨(R u65 Z449 65),Z1527,(R u63 (R u61 Z3135 61) 63),(R u65 Z449 65)⟩,⟨Z722,Z1958,Z3756,Z722⟩,⟨(R u82 Z997 82),Z2268,(R Z3980 u126 126),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R Z2642 u123 123),Z4103,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1395,Z2755,Z4137⟩,⟨Z547,(R (R Z1655 u95 95) u128 128),Z3437,Z547⟩,⟨Z813,(R u109 Z2109 109),Z3858,Z813⟩,⟨(R u82 Z1113 82),(R u109 Z2359 109),Z4025,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1429,(R u61 Z2919 61),(R Z4158 u117 117)⟩,⟨(R Z588 u16 16),(R u98 Z1740 98),Z3540,(R Z588 u16 16)⟩,⟨(R u82 Z902 82),Z2203,Z3929,(R u82 Z902 82)⟩,⟨(R Z1181 u95 95),Z2468,Z4053,(R Z1181 u95 95)⟩⟩,⟨⟨Z346,Z1478,(R (R Z3094 u59 59) u64 64),Z346⟩,⟨Z658,(R u98 Z1839 98),Z3619,Z658⟩,⟨Z951,Z2253,Z3965,Z951⟩,⟨Z1268,(R u98 (R u82 Z2587 82) 98),Z4079,Z1268⟩⟩,⟨⟨Z472,Z1534,(R u61 Z3184 61),Z472⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R Z2007 u104 104),Z3763,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1009 82),(R u109 Z2306 109),Z3988,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z2647,Z4108,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1404,(R u127 Z2841 127),(R Z4143 u117 117)⟩,⟨Z554,(R u34 (R u1 Z1668 1) 34),Z3462,Z554⟩,⟨(R Z825 u72 72),(R u98 Z2145 98),Z3864,(R Z825 u72 72)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R u127 (R u109 Z2411 109) 127),(R Z4033 u126 126),(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩,⟨⟨(R u65 Z232 65),Z1436,(R (R Z2960 u123 123) u125 125),Z4162⟩,⟨Z604,(R Z1769 u36 36),Z3561,Z604⟩,⟨(R u82 Z909 82),(R Z2219 u123 123),Z3936,(R u82 Z909 82)⟩,⟨Z1215,(R (R Z2485 u104 104) u128 128),(R Z4060 u117 117),Z1215⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z1495 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R Z350 u72 72)⟩,⟨(R u109 Z664 109),(R Z1901 u117 117),Z3639,(R u109 Z664 109)⟩,⟨Z963,Z2257,Z3970,Z963⟩,⟨Z1280,(R (R Z2619 u55 55) u59 59),Z4090,Z1280⟩⟩,⟨⟨Z512,(R Z1552 u126 126),Z3317,Z512⟩,⟨Z755,(R u40 Z2019 40),Z3784,Z755⟩,⟨Z1038,(R u109 Z2320 109),Z3996,Z1038⟩,⟨(R (R Z1364 u31 31) u59 59),Z2678,Z4112,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1420,(R Z2855 u117 117),Z4149⟩,⟨Z558,(R u98 (R u65 Z1694 65) 98),Z3467,Z558⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),Z3881,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u127 (R u109 Z2420 109) 127),Z4039,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1440,Z2966,(R Z4166 u126 126)⟩,⟨Z620,Z1789,Z3578,Z620⟩,⟨(R u82 (R Z916 u66 66) 82),Z2224,Z3945,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1229 u72 72),(R Z2537 u117 117),Z4066,(R Z1229 u72 72)⟩⟩,⟨⟨(R u1 Z426 1),Z1500,(R Z3123 u128 128),(R u1 Z426 1)⟩,⟨Z707,(R u98 Z1936 98),Z3716,Z707⟩,⟨(R u18 Z972 18),Z2262,(R Z3976 u117 117),(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),Z2626,Z4098,(R u18 Z1297 18)⟩⟩,⟨⟨Z525,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3328,Z525⟩,⟨(R Z774 u95 95),(R u40 (R u8 Z2031 8) 40),Z3800,(R Z774 u95 95)⟩,⟨(R Z1072 u117 117),(R (R u109 Z2327 109) u125 125),Z4010,(R Z1072 u117 117)⟩,⟨Z1370,Z2682,(R Z4119 u117 117),Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1392 u95 95) u123 123),Z2696,Z4134⟩,⟨Z543,Z1646,Z3341,Z543⟩,⟨Z807,(R u109 Z2102 109),Z3832,Z807⟩,⟨(R u82 Z1107 82),Z2345,(R Z4016 u126 126),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1426,(R (R Z2910 u104 104) u128 128),Z4154⟩,⟨Z563,(R u98 Z1735 98),Z3496,Z563⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2195 u47 47) u59 59),Z3925,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1177 u95 95),(R u127 Z2428 127),Z4048,(R Z1177 u95 95)⟩⟩,⟨⟨Z343,(R u61 Z1456 61),(R Z3017 u126 126),Z343⟩,⟨(R u109 Z654 109),Z1795,Z3614,(R u109 Z654 109)⟩,⟨Z948,Z2242,(R Z3960 u126 126),Z948⟩,⟨Z1262,(R u98 (R u82 Z2577 82) 98),Z4075,Z1262⟩⟩,⟨⟨(R u65 Z450 65),Z1528,(R u63 (R u61 Z3137 61) 63),(R u65 Z450 65)⟩,⟨Z724,Z1996,Z3758,Z724⟩,⟨(R u82 Z998 82),Z2269,Z3982,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R Z2644 u123 123),Z4105,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1399,(R (R Z2804 u117 117) u126 126),Z4138⟩,⟨Z548,(R (R Z1656 u95 95) u128 128),Z3439,Z548⟩,⟨Z815,Z2114,Z3860,Z815⟩,⟨(R u82 Z1115 82),(R u109 Z2362 109),Z4027,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1430,Z2947,(R Z4159 u117 117)⟩,⟨Z597,(R u98 (R Z1745 u66 66) 98),Z3542,Z597⟩,⟨(R u82 Z903 82),Z2205,Z3931,(R u82 Z903 82)⟩,⟨Z1210,Z2474,Z4054,Z1210⟩⟩,⟨⟨(R Z347 u72 72),Z1479,(R (R Z3096 u59 59) u64 64),(R Z347 u72 72)⟩,⟨(R u109 Z659 109),(R u109 Z1880 109),Z3620,(R u109 Z659 109)⟩,⟨Z952,Z2254,Z3966,Z952⟩,⟨Z1273,Z2594,Z4080,Z1273⟩⟩,⟨⟨Z497,Z1538,(R u61 Z3187 61),Z497⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R Z2008 u104 104),Z3764,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1011 82),(R u109 Z2307 109),Z3992,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),Z2652,(R Z4109 u117 117),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1412,(R u127 Z2849 127),(R Z4144 u117 117)⟩,⟨Z555,(R u34 (R u1 Z1669 1) 34),Z3463,Z555⟩,⟨(R Z827 u72 72),(R u98 Z2148 98),Z3866,(R Z827 u72 72)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u127 Z2414 127),Z4035,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1437,(R (R Z2961 u123 123) u125 125),Z4163⟩,⟨(R Z617 u68 68),Z1777,Z3572,(R Z617 u68 68)⟩,⟨(R u82 Z910 82),(R Z2221 u123 123),Z3937,(R u82 Z910 82)⟩,⟨Z1217,(R (R Z2486 u104 104) u128 128),Z4061,Z1217⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z1496 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),(R Z351 u72 72)⟩,⟨(R Z694 u16 16),Z1905,Z3641,(R Z694 u16 16)⟩,⟨Z966,Z2258,Z3972,Z966⟩,⟨Z1282,(R (R Z2620 u55 55) u59 59),(R Z4093 u117 117),Z1282⟩⟩,⟨⟨Z518,Z1606,Z3319,Z518⟩,⟨Z757,(R u40 (R u8 Z2020 8) 40),Z3787,Z757⟩,⟨Z1051,(R (R u109 Z2323 109) u125 125),Z4000,Z1051⟩,⟨(R (R Z1366 u31 31) u59 59),Z2679,(R Z4113 u126 126),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1421,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4150⟩,⟨Z559,(R u98 (R u65 Z1695 65) 98),Z3488,Z559⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3919,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1156,(R u127 (R u109 Z2422 109) 127),Z4041,Z1156⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1441,Z2990,(R Z4167 u126 126)⟩,⟨Z621,Z1790,Z3579,Z621⟩,⟨Z917,Z2227,Z3949,Z917⟩,⟨(R Z1231 u72 72),(R Z2539 u117 117),Z4067,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z443 65),Z1512,(R u63 (R u61 Z3125 61) 63),(R u65 Z443 65)⟩,⟨Z713,(R u98 Z1937 98),Z3719,Z713⟩,⟨(R u18 (R u4 Z973 4) 18),Z2265,Z3977,(R u18 (R u4 Z973 4) 18)⟩,⟨(R u18 Z1299 18),Z2627,Z4100,(R u18 Z1299 18)⟩⟩,⟨⟨Z530,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3333,Z530⟩,⟨(R Z775 u95 95),Z2064,Z3823,(R Z775 u95 95)⟩,⟨(R Z1074 u117 117),(R (R u109 Z2328 109) u125 125),Z4012,(R Z1074 u117 117)⟩,⟨Z1375,Z2690,Z4120,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1393 u95 95) u123 123),Z2697,Z4135⟩,⟨Z544,(R Z1653 u95 95),Z3352,Z544⟩,⟨Z809,(R u109 Z2103 109),Z3847,Z809⟩,⟨(R u82 Z1108 82),(R u109 Z2356 109),Z4019,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z139 u68 68),Z1427,(R (R Z2911 u104 104) u128 128),Z4156⟩,⟨Z564,(R u98 Z1736 98),Z3500,Z564⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2196 u47 47) u59 59),Z3927,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1179 u95 95),Z2435,(R Z4049 u126 126),(R Z1179 u95 95)⟩⟩,⟨⟨Z344,(R u61 Z1457 61),Z3071,Z344⟩,⟨Z656,(R u98 Z1827 98),Z3616,Z656⟩,⟨Z949,Z2250,Z3962,Z949⟩,⟨Z1265,(R u98 (R u82 Z2583 82) 98),Z4077,Z1265⟩⟩,⟨⟨(R u65 Z452 65),Z1529,(R u63 (R u61 Z3139 61) 63),(R u65 Z452 65)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R Z2005 u104 104),Z3760,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨(R u82 Z1000 82),Z2271,Z3984,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R Z2645 u123 123),Z4106,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1400,(R u127 Z2837 127),Z4139⟩,⟨Z550,(R (R Z1657 u95 95) u128 128),Z3452,Z550⟩,⟨Z819,(R u34 Z2122 34),Z3861,Z819⟩,⟨(R u82 Z1120 82),(R u109 Z2364 109),(R Z4029 u117 117),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1432,Z2948,(R Z4160 u117 117)⟩,⟨Z598,Z1746,Z3543,Z598⟩,⟨(R u82 Z906 82),Z2211,Z3933,(R u82 Z906 82)⟩,⟨Z1212,(R (R Z2482 u104 104) u128 128),Z4056,Z1212⟩⟩,⟨⟨(R Z348 u72 72),Z1481,Z3111,(R Z348 u72 72)⟩,⟨(R u109 Z660 109),(R u109 Z1887 109),Z3632,(R u109 Z660 109)⟩,⟨Z960,Z2255,Z3968,Z960⟩,⟨Z1274,Z2604,Z4081,Z1274⟩⟩,⟨⟨Z498,Z1540,(R u127 Z3260 127),Z498⟩,⟨Z751,(R Z2009 u104 104),Z3773,Z751⟩,⟨(R Z1021 u68 68),(R u109 Z2309 109),Z3993,(R Z1021 u68 68)⟩,⟨Z1341,(R Z2670 u36 36),Z4110,Z1341⟩⟩⟩,⟨⟨⟨Z88,Z1413,(R u127 Z2850 127),Z4146⟩,⟨Z556,(R u98 (R u65 Z1689 65) 98),Z3464,Z556⟩,⟨(R Z829 u72 72),(R u98 Z2151 98),Z3868,(R Z829 u72 72)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u127 Z2416 127),Z4037,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1438,(R (R Z2964 u123 123) u125 125),(R Z4164 u126 126)⟩,⟨Z618,Z1778,Z3575,Z618⟩,⟨(R u82 Z912 82),(R Z2222 u123 123),Z3938,(R u82 Z912 82)⟩,⟨Z1223,Z2488,Z4062,Z1223⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1497 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R u1 Z414 1)⟩,⟨Z700,(R u40 (R u34 Z1916 34) 40),Z3642,Z700⟩,⟨Z967,Z2259,Z3974,Z967⟩,⟨Z1285,Z2621,(R Z4094 u117 117),Z1285⟩⟩,⟨⟨Z519,(R (R (R Z1627 u16 16) u24 24) u31 31),Z3324,Z519⟩,⟨Z761,(R u40 (R u8 Z2021 8) 40),Z3794,Z761⟩,⟨Z1057,(R (R u109 Z2325 109) u125 125),Z4004,Z1057⟩,⟨(R (R Z1367 u31 31) u59 59),Z2680,Z4115,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1423,(R (R Z2906 u104 104) u128 128),(R Z4151 u126 126)⟩,⟨Z560,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3489,Z560⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),Z3921,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1159,(R u127 (R u109 Z2424 109) 127),Z4043,Z1159⟩⟩,⟨⟨Z340,Z1444,Z2994,Z340⟩,⟨Z647,Z1791,Z3582,Z647⟩,⟨Z922,Z2229,Z3950,Z922⟩,⟨(R Z1234 u72 72),(R u34 (R u18 Z2551 18) 34),Z4070,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z446 65),Z1514,(R u63 (R u61 Z3126 61) 63),(R u65 Z446 65)⟩,⟨Z716,(R u98 Z1938 98),Z3722,Z716⟩,⟨(R u18 (R u4 Z984 4) 18),Z2266,Z3978,(R u18 (R u4 Z984 4) 18)⟩,⟨(R u18 Z1302 18),Z2633,(R Z4101 u126 126),(R u18 Z1302 18)⟩⟩,⟨⟨Z531,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3335,Z531⟩,⟨(R Z776 u95 95),(R Z2089 u45 45),Z3828,(R Z776 u95 95)⟩,⟨Z1076,Z2329,Z4013,Z1076⟩,⟨Z1381,Z2691,Z4121,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
