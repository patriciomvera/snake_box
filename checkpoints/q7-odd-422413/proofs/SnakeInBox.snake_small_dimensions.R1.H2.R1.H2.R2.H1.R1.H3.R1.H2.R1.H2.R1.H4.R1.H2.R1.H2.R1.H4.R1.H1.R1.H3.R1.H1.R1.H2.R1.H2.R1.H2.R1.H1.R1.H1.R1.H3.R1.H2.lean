import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138553901154406) (lf 90119) (lf 90119)) (lf 92487031301390908245950482) (lf 1794139) (lf 3522875)) (node (lf 954862087250813074) (lf 33539064487963) (lf 1612345848116297798) (lf 3539315)) (node (lf 10478164998020038606868) (lf 118211393167559) (lf 1657395039200706664) (lf 102265185058846)) (node (lf 8486285992611741450374) (lf 1728595) (lf 14020088509751603462204) (lf 138550679928886))) (node (node (lf 11208417415) (lf 7852204085) (lf 120960977617050) (lf 3342667)) (node (lf 87421443301523) (lf 1548349) (lf 13282160193960349040680) (lf 3441021)) (node (lf 1288081172555055126) (lf 1908937) (lf 133605898215603) (lf 12482723875)) (node (lf 58827026554891) (lf 133605361344659) (lf 3187075) (lf 827456))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 139103053766813) (lf 3473755)) (node (lf 3825410069) (lf 139100905971869) (lf 1630362445917274154) (lf 10201071640)) (node (lf 811043) (lf 129206509461643) (lf 112434676557187076642734132) (lf 16241279011)) (node (lf 11879686315) (lf 16443482325) (lf 3473695) (lf 117661569302606))) (node (node (lf 1204243) (lf 66524816023605) (lf 1859683) (lf 3441003)) (node (lf 87421711769747) (lf 581699) (lf 110016824881924623227781164) (lf 102265050841116)) (node (lf 56628003282983) (lf 15906480269) (lf 66528306077753) (lf 131953073193006)) (node (lf 97318524510351) (lf 16711868629) (lf 3440943) (lf 138552827412566)))) (node (node (node (node (lf 1335431) (lf 138554169589866) (lf 1335431) (lf 1335431)) (lf 133603213631667) (lf 52232909905947) (lf 3440961)) (node (lf 30238650343447) (lf 1414163272303001626) (lf 128108608643271) (lf 3252619)) (node (lf 103914654638221) (lf 118210990497927) (lf 16175136944) (lf 119857371365406)) (node (lf 7046897705) (lf 63228026216531) (lf 139104597278908) (lf 119859250413626))) (node (node (lf 204807) (lf 16443154611) (lf 68725718605909) (lf 3211601)) (node (lf 118207768879239) (lf 68723839311931) (lf 132506789404841) (lf 3408255)) (node (lf 87421577519247) (lf 50033081278475) (lf 1099011914909499570) (lf 13825064995)) (node (lf 129205167038635) (lf 1089990970819895442) (lf 3416479) (lf 16241279040))) (node (node (lf 112161729912970) (lf 100617327796375) (lf 14832738461) (lf 3514795)) (node (lf 32437673631771) (lf 1532079) (lf 129758144512202) (lf 119856968712216)) (node (lf 1859747) (lf 1053962173263995018) (lf 139104664576213) (lf 16912449571)) (node (lf 12685025453) (lf 52232641470487) (lf 3195173) (lf 128656685744206))) (node (node (lf 14161191059) (lf 66524279021593) (lf 106994141370980030466244642) (lf 3244397)) (node (lf 120409073885339) (lf 1459221260487196738) (lf 139104127639757) (lf 119857237147676)) (node (lf 56628003266567) (lf 52232104534087) (lf 1693423836756508728) (lf 102266795671606)) (node (lf 11745452199) (lf 1761433) (lf 3162419) (lf 131956025983066)))) (node (node (node (node (lf 89070240874630) (lf 136355683172466) (lf 89070240874630) (lf 89070240874630)) (lf 8929061901273753084066) (lf 12765570287955625000986) (lf 3547567)) (node (lf 47832447000599) (lf 12685107371) (lf 1044962122311188646) (lf 3449251)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 63228563054643) (lf 131951999451166)) (node (lf 15637815465) (lf 133605092925651) (lf 25636634718) (lf 131953878499386))) (node (node (lf 5033517067) (lf 16443154581) (lf 14832853205) (lf 3408215)) (node (lf 118209782145171) (lf 68723570860077) (lf 136905372803241) (lf 3539327)) (node (lf 88521357631641) (lf 120410416455883) (lf 66528306159701) (lf 14630469667)) (node (lf 129205167022219) (lf 7852433429) (lf 3547567) (lf 14362001475))) (node (node (lf 96217938911367) (lf 35737953558581) (lf 6376087639) (lf 3359079)) (node (lf 32437539397643) (lf 1433759) (lf 129207784521898) (lf 131951596797976)) (node (lf 1417379) (lf 761933) (lf 139104933028021) (lf 11677466670)) (node (lf 15906218125) (lf 1540282755446259734) (lf 3211559) (lf 138552290541646))) (node (node (lf 12013756563) (lf 136901614297257) (lf 133056612294818) (lf 3457393)) (node (lf 120407194820747) (lf 14228750536) (lf 139104396091565) (lf 131951865233436)) (node (lf 127005338443943) (lf 113813011087502) (lf 136905574121656) (lf 117659958689846)) (node (lf 132503030849709) (lf 2040021) (lf 3424567) (lf 16107044965)))) (node (node (node (lf 4765048839) (lf 4094074931) (lf 121510733373595) (lf 3342661)) (node (lf 30238650327047) (lf 12550824091) (lf 66528037642343) (lf 3219847)) (node (lf 1288081172555055126) (lf 1035941177416278150) (lf 1666395090623021106) (lf 11677319203)) (node (lf 58827026571307) (lf 133604958691475) (lf 8658034801) (lf 548928))) (node (node (lf 13624254603) (lf 31339772698647) (lf 139103053766869) (lf 3539287)) (node (lf 118209782145159) (lf 68723839311917) (lf 1925227) (lf 10939990040)) (node (lf 88521290514584) (lf 120410282221707) (lf 64329148440629) (lf 15704342563)) (node (lf 4094009387) (lf 16443416787) (lf 3391773) (lf 16107044931))) (node (node (lf 783713206178758790) (lf 35737953558553) (lf 6376054815) (lf 3539303)) (node (lf 32437673615371) (lf 1441222253865304120) (lf 68726792478765) (lf 86871887822876)) (node (lf 1482925) (lf 15906480331) (lf 1117027414004367540) (lf 119858445107246)) (node (lf 20267261990) (lf 14430036119) (lf 3309867) (lf 128657222615126))) (node (node (lf 15944596496403) (lf 1116994424628740248) (lf 958565) (lf 3391859)) (node (lf 6862900449933387776138) (lf 56630151012359) (lf 1135037413930401964) (lf 10603487262)) (node (lf 127005338427527) (lf 7583948877) (lf 14020102025498824900700) (lf 128655075131446)) (node (lf 32439284441139) (lf 1646745) (lf 3359035) (lf 128658296356966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131957099724906) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133602945179827) (lf 52233044189259) (lf 3350935)) (node (lf 1237015) (lf 33539064422427) (lf 1612345848116297766) (lf 3178869)) (node (lf 1279072875734867994) (lf 127007486189767) (lf 16175169768) (lf 10603724830)) (node (lf 8486322024707295297670) (lf 50033618231379) (lf 139104664527069) (lf 12482773050))) (node (node (lf 13355901063) (lf 12416622771) (lf 120960977551514) (lf 3440975)) (node (lf 100615582834835) (lf 35738222026805) (lf 13282196222757368004648) (lf 3539325)) (node (lf 88521357615247) (lf 1663051) (lf 134156727894226) (lf 12483584058)) (node (lf 90067113590792198824411146) (lf 1089990970954121427) (lf 3293443) (lf 15435874368))) (node (node (lf 13624369291) (lf 12416639155) (lf 16980353237) (lf 3490139)) (node (lf 1261038683667218452) (lf 139100905906333) (lf 1630361895557480490) (lf 10201096216)) (node (lf 1368227) (lf 129207314768011) (lf 139104933028083) (lf 16241680498)) (node (lf 12684992683) (lf 16443416725) (lf 3490079) (lf 119860592590926))) (node (node (lf 3422724115) (lf 35737953443865) (lf 63229100089443) (lf 3457387)) (node (lf 120407194837147) (lf 614467) (lf 139104396091627) (lf 10469507100)) (node (lf 56628540153895) (lf 1062970472097464460) (lf 1693423836756607080) (lf 133052584837166)) (node (lf 11879702695) (lf 14430150809) (lf 3457327) (lf 14630559834)))) (node (node (node (node (lf 1204363) (lf 133057014022256) (lf 1204363) (lf 1204363)) (lf 133602945163411) (lf 52232909840411) (lf 3473729)) (node (lf 47830836387863) (lf 1414163272302936090) (lf 128108608413863) (lf 3375481)) (node (lf 6936696433977169445004) (lf 127007083520135) (lf 1990771) (lf 10604027934)) (node (lf 11879653543) (lf 50033618214931) (lf 139104060407996) (lf 12483076154))) (node (node (lf 335897) (lf 12685090997) (lf 68725718605853) (lf 3342675)) (node (lf 118209782161559) (lf 33539064504349) (lf 136904835915977) (lf 3441023)) (node (lf 10671579279) (lf 58829979607051) (lf 133605831098546) (lf 13825761358)) (node (lf 129204227498123) (lf 6241820755) (lf 3449251) (lf 16643981376))) (node (node (lf 96217938911371) (lf 12282290327) (lf 16980353181) (lf 3162467)) (node (lf 50029859676187) (lf 1532063) (lf 129758144512170) (lf 10201374744)) (node (lf 368681) (lf 1053962173398212746) (lf 139104664576181) (lf 16912769148)) (node (lf 11879686285) (lf 1540282755446358086) (lf 3227941) (lf 131955220676686))) (node (node (lf 10403111059) (lf 101717107974297) (lf 133606435250403) (lf 3342701)) (node (lf 102815008776339) (lf 1679561) (lf 139104127639725) (lf 10469810204)) (node (lf 56628540137479) (lf 1504253957890457670) (lf 16712114409) (lf 12214337590)) (node (lf 96218744414351) (lf 16711868617) (lf 3309875) (lf 133055537627226)))) (node (node (node (node (lf 1105927) (lf 138554706460786) (lf 1105927) (lf 1105927)) (lf 8929061900174174208146) (lf 12765570287955624935450) (lf 3178821)) (node (lf 30238650327059) (lf 103916399648939) (lf 127558852591782) (lf 3473785)) (node (lf 1302559) (lf 127008023044231) (lf 1666395641519816786) (lf 133051511095326)) (node (lf 15637881001) (lf 118211795902611) (lf 8658067577) (lf 133053390143546))) (node (node (lf 9597722763) (lf 1499191) (lf 14832853197) (lf 3424599)) (node (lf 100615985488007) (lf 68723570860061) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 10805829789) (lf 129206509478091) (lf 66528306159669) (lf 14631067738)) (node (lf 6862972516324592599178) (lf 12544308438262509879316) (lf 3383707) (lf 14630469699))) (node (node (lf 113810124955783) (lf 31339772813337) (lf 6376087631) (lf 3424615)) (node (lf 50029725442059) (lf 102266796621982) (lf 1941613) (lf 133051108442136)) (node (lf 1482915) (lf 893005) (lf 139104664330421) (lf 11677491246)) (node (lf 1433647) (lf 12617996332616565440534) (lf 3309863) (lf 119861129461846))) (node (node (lf 14161240211) (lf 136901614297241) (lf 827491) (lf 3482023)) (node (lf 120409073901723) (lf 1630279) (lf 132507057627309) (lf 133051376877596)) (node (lf 127005875314855) (lf 13893189774) (lf 2072701) (lf 119858981978166)) (node (lf 132503030849705) (lf 1745049) (lf 3473719) (lf 16241279077)))) (node (node (node (lf 10134610055) (lf 3557187605) (lf 120410684874907) (lf 3211591)) (node (lf 47830836371463) (lf 12550758555) (lf 62129454243881) (lf 3375485)) (node (lf 1288081172555055126) (lf 1035945575462789254) (lf 134706483716307) (lf 11678277678)) (node (lf 58827831877675) (lf 133605361377491) (lf 8658034753) (lf 13825065024))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 121510733455517) (lf 3359067)) (node (lf 7895918115861830975622) (lf 68723839311901) (lf 59930564976683) (lf 95667712540696)) (node (lf 319523) (lf 129206375243915) (lf 68727597867093) (lf 15704809578)) (node (lf 7315234859) (lf 14295916693) (lf 3359007) (lf 16241279043))) (node (node (lf 927837190347636870) (lf 66524816023607) (lf 6375989279) (lf 3342697)) (node (lf 50031738740763) (lf 175930450911292) (lf 68727060930637) (lf 10469269532)) (node (lf 98967590600866) (lf 13758980237) (lf 1135041812513849524) (lf 11677769774)) (node (lf 166029410254886) (lf 118211661586583) (lf 3391789) (lf 131955757547606))) (node (node (lf 29139004497941) (lf 1116994424628641944) (lf 1892455) (lf 3424627)) (node (lf 8043618172539944263826) (lf 56630687883271) (lf 1135039063399170220) (lf 10940039198)) (node (lf 127005875298439) (lf 925775) (lf 14020102025498824900668) (lf 131953610063926)) (node (lf 63225610018867) (lf 2039961) (lf 3391803) (lf 131956831289446))))) (node (node (node (node (node (lf 1138823) (lf 133056611369066) (lf 1138823) (lf 1138823)) (lf 133603213615283) (lf 51133398278219) (lf 3375425)) (node (lf 30238247673875) (lf 32439015923739) (lf 1612345848116068390) (lf 3309941)) (node (lf 88521223397517) (lf 113812943986823) (lf 132506990739632) (lf 113260301500446)) (node (lf 1384489) (lf 47834460741651) (lf 139104597410012) (lf 113262180548666))) (node (node (lf 13356032135) (lf 12685058227) (lf 120410617757850) (lf 3457359)) (node (lf 118207768879251) (lf 35738222026797) (lf 136905372803303) (lf 3359103)) (node (lf 10805829787) (lf 50033081294923) (lf 134156727894194) (lf 524323)) (node (lf 90068884478223274941366282) (lf 981902380739747986) (lf 3326211) (lf 15704342592))) (node (node (lf 13624500363) (lf 12282388647) (lf 14832803997) (lf 3539291)) (node (lf 828750302635278484) (lf 851282596235411612) (lf 130307900334283) (lf 113259898847256)) (node (lf 1400995) (lf 981897982156300426) (lf 136905641320661) (lf 16643981347)) (node (lf 11611234445) (lf 1761367) (lf 3522847) (lf 13825253454))) (node (node (lf 1812127763) (lf 66524816023593) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 120407060603027) (lf 680003) (lf 132507057873101) (lf 113260167282716)) (node (lf 30239724199943) (lf 1695823) (lf 13872528070710125199416) (lf 136351119769646)) (node (lf 97318524477583) (lf 1761481) (lf 3506479) (lf 126458467762266)))) (node (node (node (node (lf 1335435) (lf 136355548954736) (lf 1335435) (lf 1335435)) (lf 133603213598867) (lf 50033349713947) (lf 3506497)) (node (lf 30238247673863) (lf 1414162721943142426) (lf 127558852821190) (lf 3408249)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 64329148555315) (lf 126454441230366)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 1139544861982818492) (lf 126456320278586))) (node (node (lf 1138699) (lf 16443187381) (lf 68725718556701) (lf 3391829)) (node (lf 100615985488019) (lf 68723570860085) (lf 136904835915945) (lf 3473791)) (node (lf 10671546511) (lf 99739700883462732043010058) (lf 2007157) (lf 14362001443)) (node (lf 129205167055019) (lf 7852433491) (lf 3482023) (lf 16912449600))) (node (node (lf 113810124955787) (lf 828762948696850582) (lf 139103053717661) (lf 3309923)) (node (lf 32437539397651) (lf 1499311) (lf 129758144315562) (lf 126454038577176)) (node (lf 10773348927599370633250) (lf 1679437) (lf 134706483601589) (lf 100067235512366)) (node (lf 15906250925) (lf 1540282755446358038) (lf 3309861) (lf 133054732320846))) (node (node (lf 12013723795) (lf 136901614297269) (lf 128658297348258) (lf 3375473)) (node (lf 120407194820755) (lf 1745097) (lf 130307900154029) (lf 126454307012636)) (node (lf 88858040197222780681601030) (lf 113813078204559) (lf 16712114361) (lf 12214362166)) (node (lf 11745452175) (lf 14430052505) (lf 3359031) (lf 136354072559706)))) (node (node (node (node (lf 2617434119) (lf 138555109113976) (lf 2617434119) (lf 2617434119)) (lf 8929061901273685835922) (lf 12765570287405265141786) (lf 3195205)) (node (lf 47830836371475) (lf 103916399648923) (lf 127008761233574) (lf 3539321)) (node (lf 52228882915351) (lf 1035945575865450695) (lf 1666395641519816754) (lf 136350046027806)) (node (lf 1400875) (lf 133605361361107) (lf 8658067569) (lf 136351925076026))) (node (node (lf 10403029131) (lf 31339772796967) (lf 16980353243) (lf 3473751)) (node (lf 118208171532423) (lf 68723839311925) (lf 1117020816129196200) (lf 86871619387416)) (node (lf 10805829785) (lf 113813212455051) (lf 68727329415253) (lf 15435874339)) (node (lf 8633913990596238000266) (lf 1745107) (lf 3424537) (lf 15435874371))) (node (node (lf 113811198697607) (lf 66524279136309) (lf 6376087583) (lf 3457383)) (node (lf 50031738724379) (lf 175926223011896) (lf 68727060930667) (lf 136349643374616)) (node (lf 1417385) (lf 7315628109) (lf 1135043461982863572) (lf 113261375242286)) (node (lf 166029410254886) (lf 14430134471) (lf 3326247) (lf 14362124374))) (node (node (lf 14161436819) (lf 833265998702641304) (lf 860261) (lf 3539313)) (node (lf 120409073868947) (lf 56630687948871) (lf 139104127393965) (lf 136349911810076)) (node (lf 127004935774343) (lf 13893157006) (lf 68727329366077) (lf 12214640694)) (node (lf 97318457409704) (lf 16711852185) (lf 3506487) (lf 16643981413)))) (node (node (node (lf 11208351879) (lf 7852171315) (lf 120960977617098) (lf 3342663)) (node (lf 47832447049751) (lf 102816351084699) (lf 66527500754985) (lf 3391869)) (node (lf 157236471259162) (lf 1646791) (lf 134706483716275) (lf 12214255651)) (node (lf 32438747488267) (lf 120410953375891) (lf 8657969217) (lf 14362001472))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 139103053766861) (lf 3391835)) (node (lf 7896026202252887867526) (lf 139100906021045) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 352291) (lf 129207314800843) (lf 68727597867061) (lf 16107044899)) (node (lf 7315365933) (lf 1810645) (lf 3408159) (lf 16643981379))) (node (node (lf 927837191354310794) (lf 66524279136297) (lf 1810593) (lf 3359083)) (node (lf 50031738707987) (lf 175930450911288) (lf 68727060930605) (lf 95667980976156)) (node (lf 1368103) (lf 15906611405) (lf 1135043461982617780) (lf 126455514972206)) (node (lf 97318524510375) (lf 118211594469526) (lf 3359023) (lf 133055269191766))) (node (node (lf 46731190542357) (lf 1116994424494424216) (lf 57731273482279) (lf 3473779)) (node (lf 8043618172539944263818) (lf 12027664488512300269574) (lf 1974385) (lf 95668115193886)) (node (lf 6715398561535624495238) (lf 925773) (lf 14020102025498824769596) (lf 133053121708086)) (node (lf 32439284424723) (lf 16711753881) (lf 3473723) (lf 133056342933606))))) (node (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 133602810945683) (lf 51133398278171) (lf 3408193)) (node (lf 47830433718291) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3342709)) (node (lf 103914654638235) (lf 127008023060679) (lf 16175169712) (lf 117658348077086)) (node (lf 3825541159) (lf 63228026200147) (lf 139104597409980) (lf 117660227125306))) (node (node (lf 891803995751956615) (lf 12148170901) (lf 1810525) (lf 3490127)) (node (lf 87421443301511) (lf 35738222026781) (lf 132506789404873) (lf 3383707)) (node (lf 10805829775) (lf 58829979639883) (lf 134156727763122) (lf 1335360)) (node (lf 129204361732267) (lf 1089988771796639890) (lf 3350935) (lf 16107044928))) (node (node (lf 94568470126730) (lf 12282388631) (lf 16980353229) (lf 3318163)) (node (lf 1269787) (lf 1532087) (lf 130307900137643) (lf 117657945423896)) (node (lf 1466531) (lf 1053955576194228362) (lf 136905641320629) (lf 16644333688)) (node (lf 15906218155) (lf 52232641470535) (lf 3178789) (lf 126457662455886))) (node (node (lf 12013707411) (lf 66524816023577) (lf 106994141352965631956762658) (lf 3178861)) (node (lf 120407060603019) (lf 811075) (lf 132507057873069) (lf 117658213859356)) (node (lf 56628540203047) (lf 5302214727) (lf 1693423836756607032) (lf 138550143057966)) (node (lf 11879702671) (lf 2040023) (lf 3522863) (lf 128657491050586)))) (node (node (node (node (lf 1335443) (lf 138554572243056) (lf 1335443) (lf 1335443)) (lf 6863008549520194945170) (lf 12765570287955625001034) (lf 3522881)) (node (lf 47830433718279) (lf 12685107379) (lf 127558852821158) (lf 3424633)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 64329148424243) (lf 128653464518686)) (node (lf 12416589993) (lf 120410953392339) (lf 1056863) (lf 128655343566906))) (node (node (lf 2885902347) (lf 16443220149) (lf 68725718491165) (lf 3359063)) (node (lf 118208171532435) (lf 33539064438813) (lf 136905372803273) (lf 3506559)) (node (lf 720663361889681550) (lf 99740291233316286277107722) (lf 68727597867123) (lf 14362632278)) (node (lf 129204361715851) (lf 7852499029) (lf 3514795) (lf 13825065027))) (node (node (lf 113811198697611) (lf 1515577) (lf 139103053652125) (lf 3342691)) (node (lf 50029725442067) (lf 1499295) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 1384611) (lf 630859) (lf 139104933028053) (lf 102266258800686)) (node (lf 15906349229) (lf 1540278906820018198) (lf 3326245) (lf 136353267253326))) (node (node (lf 14161207443) (lf 101717107875993) (lf 133056343859362) (lf 3441009)) (node (lf 102815008776331) (lf 1745101) (lf 139104396091597) (lf 128653330300956)) (node (lf 88859811084653856798556166) (lf 13893189830) (lf 16712016057) (lf 113261912113206)) (node (lf 11745419407) (lf 16711868569) (lf 3408183) (lf 138553095848026)))) (node (node (node (lf 4764917767) (lf 3825639475) (lf 121510733439179) (lf 3293509)) (node (lf 47832446984211) (lf 12550824107) (lf 1908841) (lf 3187075)) (node (lf 157232243359766) (lf 963883583378350214) (lf 1666395641519685682) (lf 138549069316126)) (node (lf 32438747504683) (lf 120410819158163) (lf 8658067521) (lf 138550948364346))) (node (node (lf 11476770955) (lf 31339772796951) (lf 14832853149) (lf 3490135)) (node (lf 118209782210711) (lf 35738221912093) (lf 1117024664621220008) (lf 10200834072)) (node (lf 10805813401) (lf 129207314784459) (lf 68727329415221) (lf 15436374118)) (node (lf 1417261) (lf 14832804051) (lf 3522841) (lf 15704342595))) (node (node (lf 113811198828687) (lf 35737953558569) (lf 6376054863) (lf 3506535)) (node (lf 32437673615379) (lf 1441222253865304120) (lf 62129722712109) (lf 138548666662936)) (node (lf 1482921) (lf 14832738507) (lf 1135043461982863540) (lf 117659421818926)) (node (lf 20267261994) (lf 14430134423) (lf 3162411) (lf 126458199326806))) (node (node (lf 7748434236364146507923) (lf 1116994424628740264) (lf 893029) (lf 3359091)) (node (lf 120409073868939) (lf 47834057990151) (lf 1080994218401956012) (lf 138548935098396)) (node (lf 127005875364007) (lf 113813011087502) (lf 68727329235005) (lf 126456051843126)) (node (lf 1466419) (lf 2040009) (lf 3522871) (lf 16912449637)))) (node (node (node (lf 13355835527) (lf 4094107701) (lf 990912328639266970) (lf 3162443)) (node (lf 47832446984199) (lf 846779546229620890) (lf 66528037642281) (lf 3416479)) (node (lf 157236471259158) (lf 15638012103) (lf 134706483585203) (lf 12215148598)) (node (lf 58827831894059) (lf 133605092909203) (lf 3162371) (lf 14630469696))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 121510733389981) (lf 3440987)) (node (lf 3825410071) (lf 139100906021021) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 417827) (lf 120410416439435) (lf 112434528969722038816768052) (lf 16107462768)) (node (lf 1351139265865949226) (lf 2007253) (lf 3440927) (lf 16912449603))) (node (node (lf 927837191354310790) (lf 66524279136281) (lf 1802400) (lf 3391851)) (node (lf 50031738707979) (lf 1441222253865304120) (lf 110016824868412175078228012) (lf 100066027552796)) (node (lf 30239724216359) (lf 14832738445) (lf 2039929) (lf 128654538260526)) (node (lf 11879702699) (lf 1761493) (lf 3408175) (lf 136353804124246))) (node (node (lf 86321931657363) (lf 33539064487979) (lf 56631493189671) (lf 3506547)) (node (lf 8043618172539877081226) (lf 12027736550504384708614) (lf 8657969261) (lf 100066161770526)) (node (lf 8486322024707362447522) (lf 184725470298188) (lf 14020102025498287898684) (lf 136351656640566)) (node (lf 63225878470707) (lf 1117010369560772760) (lf 3506491) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194240bc47709bd 0x1a9c2dd48198d4e 0x178240ec6051037 0xf41b9481f8d22) (w 0x208e0e283629043 0xb6a412c6a70c09 0x36c08d4827903a 0x20ae01e80589053)) (q (w 0xb74307c5b10c1d 0xb742d7860c905b 0x1a44347460d8b86 0x19ba418c609105f) (w 0x1232337c68f0d22 0xfb4178483388d6 0x20d635385dc87db 0x164241bc4990ac5))) (q (q (w 0x1a2a41cc5b30d4a 0x1a9c352483b8d4e 0x20fe40c868a907b 0x210624c88370902) (w 0xb72421c6a70bf1 0x1a3e34785ab0c12 0x16b432a48458ace 0x20f641e868a908f)) (q (w 0x212e41b88498b22 0xb74426c8250bb9 0x20ec2f6484f83b6 0x214619e841c9077) (w 0xdba429c2f306dd 0x63425b4855861a 0x2166353866c90af 0xdca42dc33505e1)))) (q (q (q (w 0xcfc211885d8076 0x21862d885c490bf 0x1a243344863823a 0x75226fc4df0b96) (w 0x20d433645cb82ce 0x1a2600e83748cd3 0x21962d985dd03ad 0x1ac2433c6af0b21)) (q (w 0x17162e285910b62 0x21a62f186730b81 0x1ba2435c2a70de1 0x1c02436c2d9054e) (w 0x762437c6fd035a 0xe841a4487182ce 0x36c08e48738022 0x21de0cf81d690eb))) (q (q (w 0x4243cc6fd0e02 0x17a2106c147041a 0x53410085c70d2e 0x21ee12d823a8bd3) (w 0x157243ec2a905ad 0x19bc280487f845a 0x164c26a84990ad2 0x220e044811e9103)) (q (w 0x161a442c223041d 0x1812443c1c3038e 0xb6414388899086 0x1e7c21a87ac9117) (w 0x223e2718502911b 0x47a448c5430a4d 0x225616d8893903a 0x1a6a44bc72f0021))))) (q (q (q (q (w 0x19cc31248998b66 0x189e32486268c4b 0x16ac2f8489b8bca 0x16ee44c85ba913b) (w 0x227e34e869f0c0d 0x114438448a185b6 0x39407380109147 0x229e353863a914b)) (q (w 0x17ea454c5af0bfd 0x22b62de88ab8d3e 0x42454c8a90c85 0x229c34d47338e66) (w 0x22c63a58010915f 0x42459c7270021 0x169c30c47238e46 0x22de2e782e9116b))) (q (q (w 0x117a45cc6ab0b21 0xfcc17888bb888e 0x110c17848bd87f2 0xcc421148bf888e) (w 0xf8c1f648c1887a 0x114c22b87d287c7 0x230e21a845e87db 0x764462c5ad0bc5)) (q (w 0x20d434d48c78c16 0x3f400580fa9193 0x1c5c22c87e081f7 0x1c1422c87c081fb) (w 0x1c0c22c879c9197 0x116c22b8706919b 0x3c400848cb9196 0x1a9c2f648cf81da)))) (q (q (q (w 0x234e418856691a3 0x8fc46ac8d10c09 0x23660fb828891af 0x18ca46dc5af0be9) (w 0x237e2df88dd8d22 0x1a9c31748e187a2 0x16fa472c68b11c7 0x1c7c00848e7913a)) (q (w 0x23a633986ac8e3f 0x178e0ec85910bc6 0x7642f3c5b10bcd 0x1f7a476c63911d7) (w 0x23be3ce877104b6 0x1a72478c43d05e1 0x16bc2e148f38d3e 0x18be412862e8b5f))) (q (q (w 0x56a08cc8e10231 0x1d2c0ad472f8e5e 0x5342d385ce8e97 0x173e19f84228b4f) (w 0x23d63cd804d1165 0x23de07780eb0021 0x53216fc8d705bd 0x150c29244df89be)) (q (w 0x23ee23584ca91f3 0x18f247ec8c705b5 0x23fe318863d8d3e 0x24062cb85930f55) (w 0x240e381859b0e29 0x241640084a5101d 0x1f7a483c30d06e9 0x16743d549098b36)))))) (q (q (q (q (q (w 0x18942e0490b8b32 0x1f6c25287d6921b 0x5c42548492921f 0x244e42386349223) (w 0x17c248ac59b0ea1 0x8fc0ec85f1903e 0x1bf422c8756903f 0xdbc01f8058922f)) (q (w 0xd5c178491986ea 0x47a48dc45f06de 0x1bf43ab88e191c2 0x247e3488622923b) (w 0x24863aa845b0df9 0x1f4a451c8a30e0d 0x228e451845908aa 0x1bda491c33f0839))) (q (q (w 0x1a92492c2a9054e 0x249e2c882db104a 0xa9c37649298576 0xa9c3c9492b8f1a) (w 0xaec3b3492d8de6 0x11543f6492f8dba 0x116c3e749318e2a 0x11643ef49338e2a)) (q (w 0x183408f49358e2a 0x24de38d80108c1b 0x1c3a395c72b0021 0x47a49cc71308c6) (w 0x140a49dc1d910d2 0x50c0c0493d89e6 0x62c0c685088303 0x1c3406486ec927f)))) (q (q (q (w 0x192435749418f1a 0x47a4a1c5c30d5f 0xc8428449458b8a 0x25262d68670928f) (w 0x252e0e181cf0999 0x1a2c4a6c6a70cb9 0x25461888374929f 0x254e159819f0515)) (q (w 0x9e613d815704f1 0x9ee2c788c705b9 0x181416e495582ce 0x19a428049578b66) (w 0x19ee348867a8cd3 0x216628088590cb9 0x19da4acc58f05b9 0x134c283495b8d4e))) (q (q (w 0x5540ac827692bb 0x257e0c781f484ef 0xb624b0c30f004d 0x25962be8963913e) (w 0x259e3b981670fc9 0x17ba4b4c94d0d35 0x19da4b5c6790d3e 0x1a2c2b448999132)) (q (w 0x2d4057801092db 0x25c6011837492df 0x15e44b9c8f30d19 0x181416c49758aca) (w 0x25e6444828892ef 0x17c411d497b85b2 0x17c40ed497d83b6 0x7fc0cf897c8be3))))) (q (q (q (q (w 0x25fe34b859e92fb 0x26060a680030b8e 0x159a4c1c1990342 0x14bc38a49858a62) (w 0x19e634f8678930f 0x8f24c4c95b0d15 0x159a4b5c51512d6 0x19de33b85b30d16)) (q (w 0x20ec2b3498b8b1e 0x262c28b83c9047a 0x67c0ed43c98b1e 0x263626985029317) (w 0x1c5a4c7c60505b5 0xaec16d4987930e 0x75c42682da9323 0x26562c782a91327))) (q (q (w 0x167e2d0859f0005 0x422d0c33f06e5 0x8f2056c0b3015a 0x1a2c0fb85b30bda) (w 0x265e296857a8167 0x15a24ccc52f0a2d 0x25624cdc23f1076 0x26762f685b30c0a)) (q (w 0x17ec4cfc69f0bbd 0x268e15482da9343 0x17b2450c8a10af9 0x269611e895792ae) (w 0x269e12c825b0da9 0x5fa4d4c8890515 0x67c3b2417f8286 0x96c3a849ab8f2a)))) (q (q (q (w 0x1ac00849ad8e9a 0x16c430049af8036 0x18060b384868b63 0x1a6a237c14908dd) (w 0x16b42f949b19086 0x10402184d09367 0x26de269857a936b 0x13424dcc33d06ed)) (q (w 0xf224ddc03d007e 0x96c16e49bd8a5e 0x25b624c896c937f 0x132a4e0c4990ad1) (w 0x16b430549c389c6 0x271e2968584938b 0x25ee2c782a712f5 0x19c616e89c50ce1))) (q (q (w 0x14b44e2c2a10b11 0x272e27185849393 0x1c0a4e6c1ff12f5 0x10e447849cf84b6) (w 0xdba4e8c41d11e3 0xefc2ac49d38602 0xb6446a823c93ab 0x27660b3897c93af)) (q (w 0x198a4edc0f50841 0x277e2fe89dd8ce6 0x27862c5822f0b09 0xa224d9c9b30ca9) (w 0x277c14549e383fe 0x16124f3c4c113cb 0x1a7c32f49e989a6 0x12fa4f6c5ef13d7))))))) (q (q (q (q (q (q (w 0xdd24efc28b13be 0x28400849ef8606 0x16c414340a7814e 0x27ce253850293e3) (w 0x75c4cfc99f0cbd 0xf042c549f58986 0x27e6296856693ef 0x27ee2d485df03ad)) (q (w 0x1f4230fc6970c3d 0x15c49b49fd8a5e 0xcf421249ff80a6 0x233402b87509403) (w 0x27062c789c09407 0x22ca502c4d50afd 0x1074211807301e2 0x15c1678182940f))) (q (q (w 0x10cc178830306e6 0x1c9c0128a070862 0x115c3cd833d119a 0xdbc3ce84510f3e) (w 0x1e7c22b879b067a 0x1e6a504c79d08a2 0x1e7422b8a0b86de 0x283e28187a6941b)) (q (w 0x10cc508c31d05e1 0x233c2118a138862 0x1e7c3938a0d004a 0x2856466879d08a2) (w 0x1e6a50bc25f0f55 0x162c3d64a1986ea 0x130415082b309a6 0x941ba4a1b8516)))) (q (q (q (w 0x28763ce84570f36 0x11c417883030919 0x441988873072e 0x27bc1784873867e) (w 0x63443984210862 0xb3c168817d0306 0x1c9c50e88cf0662 0x1e6c50a8a09119a)) (q (w 0x1e74228879f08ae 0x123423089f490e7 0x5f43c1818d033e 0xdb416782cb0306) (w 0x21cc02b80531406 0x115c3cd88cd0e4e 0xc8c50487a50f3a 0xf7c1784873942a))) (q (q (w 0x28261ee830113eb 0xcfc1988011073a 0x285638184550f3e 0x22cc22a833f0f3d) (w 0x287605b80b10e06 0x1c9c50e82cf1429 0xb3c3814a1590e6 0x28543cd8a1d88b6)) (q (w 0x287e1da82f0942b 0x2862510c3e51412 0x288e00e8025143a 0xda42434a15942a) (w 0x16ac32f86530986 0x76c2ef85e10b52 0x1e9a2d5c463033e 0xe6c212465f86f6))))) (q (q (q (q (w 0x289e3488652944b 0x108a334c66903b1 0xc041788a298866 0x22cc42e836f071e) (w 0xbc2515c79b073a 0xec21983710602 0xbc2516c4251246 0x10c420e4a2f8866)) (q (w 0x28ce219841c9463 0x440588a359412 0x1e7c5158a31145a 0x1e6c167870308aa) (w 0x1c9c50a8a23143a 0xacc3714a1590e6 0x8401283dc943b 0x28b61de82f09447))) (q (q (w 0xdca51bc8cf0849 0x28cc1784a3980ae 0xc0422a879f1462 0x60c51c836f0e06) (w 0x21cc42a8a150e4e 0x7401283709477 0x28da51dca3b147b 0x114c381879f1446)) (q (w 0x1c9c51d879b08b6 0x14c47a4a3790e6 0x28ee1b988f58f36 0x114c22a879b0e06) (w 0x21cc1c783930f3e 0x11543814a3f946e 0x28ac0c1879f1472 0x1c9c3cd8855147a)))) (q (q (q (w 0x28ae51b8a1510e6 0x1eb251ec3e505e1 0x14b429782a10b12 0x1a2c2fd85670512) (w 0x17b42f785b30b52 0x3cc3c181ff0476 0x97c2198423018e 0xf9436087ab05e2)) (q (w 0x5742c783e907ce 0x1c0c51f8a150ed6 0x1e7c1cd87a908b6 0x21cc51b8a2b08a6) (w 0x17b619889f48b53 0xb4438184550f3e 0x1c9c18683010306 0x942d48a1510e6))) (q (q (w 0x28de22e84209457 0xe3c459833905e1 0x60c1838a37073a 0x94467812f05a2) (w 0xb440c14a3f8e4e 0xbc421884209483 0xce452083071487 0x233c51f83db12de)) (q (w 0x116c22987030f3e 0x21cc3938a2b0f36 0x28ae01285a9142a 0xdb418cc31d0631) (w 0x140c32f4a3f804a 0x122c1ef82f106b2 0xdb43cd8a3f060e 0x122e2d488731456)))))) (q (q (q (q (q (w 0x1c0c22d85ed0f35 0x21cc1ce83dd015e 0x12322f6c48b0b52 0xe4c178833308e2) (w 0x5f41ee818d073e 0x1e6c381805712de 0x17b43cf845308aa 0xfc008848b142a)) (q (w 0x28ae43987270b52 0x28aa51fc3e510e5 0x60a515c87307ca 0x28543938a2b03de) (w 0x1e7c2298a188307 0x440c1848b0bda 0x17b643983e50e4e 0x60c245c48b06e9))) (q (q (w 0x1e7c19c89f48307 0x17b451f887308a6 0x60c3cd45ed8b52 0x7424541838bda) (w 0x25f43d2448b8306 0x97c19b87830ea2 0xbc43d582cb05a2 0xf941f387a90d82)) (q (w 0x288c1c7839b07d2 0x28543b5887302ba 0x116c38181830b52 0x122c3cd84530f3e) (w 0x270424b8a0e8307 0x122e2d9868b0ad2 0x16a62fc865d1435 0x140c28381910969)))) (q (q (q (w 0x134c26a87a70bdb 0x17f42d686630982 0x23322d6c2b30516 0x17e6504845f024a) (w 0x3ec32ec12508bd 0x114c3cf40fb8662 0x198e19983370f36 0x1e74439c3df1479)) (q (w 0x1e724fac79b08ae 0xcf43cf84511442 0x1c0a4fac66313ea 0xd5c3cd845b0cba) (w 0x17e207dc35701f6 0xd1c1a4841b0832 0x3ee4fa804301f6 0x233420cc30f07b9))) (q (q (w 0x1c9c20d80e3114a 0x1976099845e8bf3 0xd2422a83570e06 0x116c3cd4a0f8f3e) (w 0x283c07185f90e06 0x1c0a2fcc9f50086 0x1e6c1a5845b01e6 0x1064459434b8086)) (q (w 0x106c07980f5119a 0x258447b4a0f8086 0x114422a879d0e06 0x3ec1a58a0f0f3e) (w 0x60c39389f50bf2 0x276424a87a281f7 0x97c33187a508e2 0xf941ea87ab05e2))))) (q (q (q (q (w 0xe6c1c787a907ce 0x28dc3c187510ed6 0xb2c16882cf0d82 0x1e7c3ce812f026a) (w 0x116c22984570e06 0xd2e07d81830e4e 0xcfc1ce89611165 0xf7418e8a428bf3)) (q (w 0xcc407d81830bf2 0x8fa2fcc34b0f36 0x17c6048825f0be2 0x2842331c3f705e1) (w 0x11742108375076a 0xcc42fc88cd025e 0x17e61a5879b01f6 0x16cc2c2868b13f1))) (q (q (w 0x16b42d4825f0f5a 0xf9c186819f0f56 0xccc06a83750f4a 0x1b8c360835706b2) (w 0x28843c187510ed6 0xb441678133026a 0x1c0c1f2812f0596 0x1e7c22884550f3a)) (q (w 0x3ec1a5879b0bf2 0x246a07dc3230b1e 0xdb417582ef024e 0x288407d84550e06) (w 0xd2e3cf84510f3a 0x17c22d4c9fb0bf5 0x1dac3d1819f02ce 0xb2c16784930f06)))) (q (q (q (w 0xfe41fb86c10f56 0x1e744668a030642 0x60c21882f110e6 0x1e9419880fb06da) (w 0x23322d6c34b067a 0x16b422f8873024e 0xd2e07d834b0662 0x117a2d6c15504f9)) (q (w 0x3ec1ee8417024e 0x114c3cf845b0e06 0xd2c3cd84570f3a 0x17e61ab84208be3) (w 0x233c008839d10e6 0xfc39385f1003e 0x1e7c22d870301f6 0x1e6c22b879d08a6))) (q (q (w 0x9c50340fb8696 0x116c38180fb0306 0x60e07d83710f36 0x49c381845b1415) (w 0x60e07d818308be 0xd2e3cd80fb06dd 0x60e0c1879f08a6 0x21ca2f8c3b705e1)) (q (w 0x114c3cf85fb8866 0x3ec50681830696 0xd2e11282c48307 0x22cc46680731469) (w 0xdcc00f803b119e 0x1e7c0c180fb0e4e 0xf5407d841c91ef 0x115c3ce81830f3e)))))))) (q (q (q (q (q (q (q (w 0x28ba4b0c8f70f36 0xc244b089f58862 0x115c381879d119e 0x1c9c47b879b08b6) (w 0x1daa184c79f0306 0x284c0c148f7859e 0x1e7c18484230f3e 0x23ac34a430981f6)) (q (w 0x27e6093837292c3 0x114c3cd80fb08be 0x27ee18484550e06 0x67c23084cb0f49) (w 0x19440ed8487032a 0x1eac12f848b0bba 0xfa41f3835d0d82 0x1e0c3b5816710e6))) (q (q (w 0xbcc2c782cb059e 0x1c0c51c87510306 0x1e6c42a87a308aa 0xc24228879d08a6) (w 0x1e9207dc9fb01f6 0xdc20c1c7a308c6 0x22cc01188730662 0x1e6c39389af00d6)) (q (w 0x25bc381845b0842 0xc262fd80fb0e4e 0x1072245c5fb0841 0xc24245c48b0086) (w 0xf5c07d43098bf6 0x234433643098612 0x12144d9823e8bbb 0x26ce1118274935f)))) (q (q (q (w 0xf64439833506e1 0x23d4393896f0f36 0x115438180af08a6 0xc2607d83090f3e) (w 0x8c09484571431 0x1e74228879f119e 0x3ec3938309119a 0xc74096837492df)) (q (w 0x10c417888cd01f6 0x108422b879b0662 0x1e74228879f12de 0x23d44b8412d8612) (w 0x2b4096806f017a 0x3ec393833f014e 0x1e7c22b879b119a 0x29e184879d08a2))) (q (q (w 0x233407d806f1475 0xc243ce84570f36 0x8c1b840ad814e 0x1092011c8cf0252) (w 0x3ec3938023015a 0x1e7c22b879b119a 0x29c184879d08a2 0x75c464857e8047)) (q (w 0x29e2c7819f09aa 0x2702056c8c503ad 0x4205ec16712c2 0x1a6c2bf40fb8d72) (w 0x25fc309412d8b66 0xa4184c2e90006 0x1f6061807d00f2 0x16ce0fc81fd1301))))) (q (q (q (q (w 0x1ae63e784530fd9 0x1dba0a7c14f0021 0x277a393c77308a6 0x114c36448c9833e) (w 0x11443e048cd8d8a 0x1f23e0c3ed0f86 0x22dc0a6437d86fa 0x16a62d4828a916f)) (q (w 0x1f62467c3bf0b09 0x1d5a4b0c7c908ae 0x1f2a4b7c75508ae 0xa224b8c7db08ae) (w 0x11443c4497f8b62 0x11443f249df8f0e 0x11443ac49fb8fae 0x11443644a038eae))) (q (q (w 0x96435d4a078d8e 0x10ac2bf4a0b8e9a 0x1fa2506c58f09aa 0xc5a507c7db08a2) (w 0x10c1bb4a13863a 0x1d8250ac04d025e 0x286e3aa8a1986f6 0x1084510c3c10a45)) (q (w 0x25e416d4a23872a 0x28ae19e836e92f3 0xf72517c4350b11 0x26b44d24a35863a) (w 0x26963a687510eca 0x46a2fcc5f90849 0x14aa51bc4590116 0x22b408e4a3b8412)))) (q (q (q (w 0x159a51ec2a90512 0x14bc51fc591107a 0x291631e86a89483 0xc22523c591081e) (w 0xd1a524c3250652 0x292e210841d0086 0x239e11e88e7023d 0x29362cb82bb05b1)) (q (w 0x293e2cd88d305b1 0x1462528c35d09f1 0x12f2142c4c3050a 0x12942844a5389aa) (w 0xe2c1c1830894ab 0xfe41f982f08613 0x295e13382dc8717 0x2942331c3f10cc5))) (q (q (w 0x29462848503039a 0x2966353866d0a01 0xf7252dc0c90235 0x7448c4a5d861a) (w 0x10c42e4a5f86ea 0x16444a1811c90bb 0x298627484c89287 0x7dc2934a638666)) (q (w 0x236e46d863694cb 0x18cc348862306d5 0x1d8427187668c47 0x47a319c5990b26) (w 0x462533c3cd11be 0x170c0904a69813a 0x12a424741218c92 0xba2535c1730b87)))))) (q (q (q (q (q (w 0x44436e46198c32 0x15e42bd842b0542 0x1644357863694db 0x20a2537c3d10d5f) (w 0x1aa42c84a718b8a 0x29d615f86dc94e7 0x1aa634e869f0d51 0x29e62bc8a778b22)) (q (w 0x1a9c53dc69b0af5 0x13ec0ba85c294fb 0x94247417582b6 0x164447486548b87) (w 0x1d8424c88e98902 0x120441f856894ff 0x2a063ae87610932 0x21ca541c89f0afd))) (q (q (w 0xaa43a74a8585de 0xdba544c751150f 0x18da545ca850636 0x2745374a8d8c92) (w 0x1a94154812c951f 0xb2c2c887510e9e 0x1aa42bf412d8dfa 0x6c410646a98b22)) (q (w 0xaa44bf86b08363 0x1d3c2c8812d080e 0x1d9c31b82cb0796 0x2a0443384e30c92) (w 0x2a3c37e8751135a 0x148c293846103ee 0x114c269874d077e 0x18de3ae875505ea)))) (q (q (q (w 0x1d4435282a914f9 0x1d9c163874f0b22 0x114c269852d0a92 0x194253ec7590eaa) (w 0x194624c848114b2 0x25fa52cc75d0ec2 0x1d4435880db0552 0x2a4616785910dfa)) (q (w 0x29642718a938ece 0x11840fb82090e9e 0x18dc53e85230a4e 0x1d9417a845309a6) (w 0x1d541ef875707e2 0x29663ae87591516 0x29f6107800b0365 0xa34545c5b10d61))) (q (q (w 0x26c42bf4a958b22 0x1d3c1598289152f 0x7dc038801101ee 0x1c6c45286dd018e) (w 0x10e41e087670a4e 0x2964212841d084e 0x212c3b0443989a6 0x296616586fc914b)) (q (w 0x131454cc3bf0a45 0x17da21cc4391537 0x8f435885f78c22 0x24412f8a9d8b22) (w 0x2a8652b8750953f 0x824548ca910e9d 0x280c1df852703ee 0xdba551c759150a))))) (q (q (q (q (w 0x1d92552c373003e 0x2a9431b8aa787e2 0x1d6454287571546 0xb2c54446378872) (w 0x36c4bf4a898dfa 0xb3c2c886fd0d62 0xa3c112874f041e 0x1c6c45f85890542)) (q (w 0x1524293800703ee 0x1d9c5428a030872 0x10e654d87590c6e 0x10e231bc2b30511) (w 0x6ca21cca9b1462 0x17dc120497f853a 0x10e42358a989463 0x10e43198aa68873))) (q (q (w 0xdbc552831a8873 0xf40d881b2950b 0xf9c32887649537 0x1c6c54d84d108c2) (w 0x1d92328c75d0ec2 0x14b423083e71082 0xbcc32885270a56 0xdbc1b98aa5150a)) (q (w 0x1d9c3ae87610b2a 0x13a427284ed1436 0x134c21c82f106b2 0x2a8e1bd87548ca3) (w 0x29f24bfc04112fd 0x123c01281730362 0x56c2ae84ad091a 0x148c29584d10452)))) (q (q (q (w 0x13a4276865108d6 0x1c6c21c82f106b2 0x194604e811a8873 0x1d8455183d506dd) (w 0x192c34b861294fb 0x2a14551461385d2 0x1d8421c835914fa 0x29f450f843894fb)) (q (w 0x29f42728a1e94fb 0x12642404a7d8872 0xbc4276815a9547 0x1342553c3b90a8e) (w 0x13b40058aa98366 0x2aae17883a506b2 0x2ab62568173091d 0x2abe2a382030a49))) (q (q (w 0x108a558c4e9143d 0xd7427684d112fe 0x11ac1ca82f106b2 0xbcc04e891c92ff) (w 0xb2c246874d0dfa 0x2a9c55584ad155a 0x29f4235871b0772 0xf9c3ab84510802)) (q (w 0xed41d24aa78872 0x2a9c29280751557 0xf9c53e846b0802 0xa6c0d94aa78872) (w 0x13b426884230082 0xe54178835906ba 0x10e438d8aa70eb2 0xc5a553ca7d08d6))))))) (q (q (q (q (q (q (w 0x1234559c48f004a 0x2ade1888494956b 0x125255cca9b06e5 0x29b242bc48d10ae) (w 0x1a43b385250a5a 0xd741b0807300ea 0x134c17883a509d2 0x100453e846b0872)) (q (w 0x2aee1ea843894db 0x1a7434f86310795 0x10e41c08a6d0d3b 0x1004501875705e6) (w 0x29f423588571576 0x29b621c83b5154e 0x55c00884b70b85 0x1344211855d0082))) (q (q (w 0xd64274835d0a4a 0xe541d082f112fe 0x2a9c42b8a6d0eb2 0x29f423584390e36) (w 0xd0455c84d08b87 0x12524bfc46b0022 0x25fc536c3110d12 0xd14554497f88d6)) (q (w 0xc5c0be8494954f 0x80c1028aa7000a 0x11ac55a84a902b6 0x139c38d897e954f) (w 0xe441dc8525154e 0x13941788399072a 0x10e438d85c309ce 0x198a2e1ca7d08d6)))) (q (q (q (w 0x1d9c2ca876109ca 0x170c31987651562 0x150c2c244398872 0x18ce41084cc8b87) (w 0x25fe3a780db0519 0x16543b388bf0b85 0x2a9e1998a8494fb 0xf9c50d8aa985e2)) (q (w 0x28ce19b8a329437 0x22c35d4ab18eb2 0x185e30b82e89573 0x2a0455dc2670d75) (w 0x1d842cc875107d2 0x2af622a85909503 0xdbc23082f31501 0x15a2540c3330992))) (q (q (w 0x20f612f8abd107a 0x120429684610a45 0x1a443458653106e 0x166435286ab0d4e) (w 0x8a42ae4abf8932 0x1642560c5230a56 0x1d843b28599157e 0x22d42ea4abf8eba)) (q (w 0x14ec134816d05d2 0x194c41b85690906 0x1aac35386910d16 0x1bf441e8abd0d4a) (w 0x16643ad87190ea6 0x2b0423087650932 0x21242b446a58ae6 0x2dc3a6825f0d4f))))) (q (q (q (q (w 0xbcc17c83dd0d4a 0x12642cc8453157e 0x2ac43ae87610eca 0x2a043aa83e90d76) (w 0x1d94178834d0872 0x1ab42c840b79436 0x1d5417a88e885f3 0x12642cc84511552)) (q (w 0x11843ae87610eca 0x1d5c50d85731582 0x2de1788ab1016e 0xdcc14880330365) (w 0xccc266894b06c6 0x1a9642485628067 0x14b4019875508a6 0x1c6c45f85850b16))) (q (q (w 0x12642cc82f10872 0x1d743b08a1b0eca 0x2742019c0b70ece 0xcc3ac46ab866e) (w 0xbc405b87670d56 0x2de16d87508067 0x56c54d85470a4d 0x140c28384b10382)) (q (w 0xccc2668373154a 0xcec0e081b28d57 0x14ac26484cb052e 0x22d62cb8750907b) (w 0x195433986ad0b22 0xbd441e84610902 0x141c24b83e70eae 0x1aac3aa84530a06)))) (q (q (q (w 0xbc43ae84390e36 0x10e42f646558066 0x56a32ac6550066 0x8944a585030962) (w 0x170c293858706ae 0x19543b385ed0a86 0xcc17884390e36 0x32c53a874e8cab)) (q (w 0x704283467381b6 0xa6c02081b30d57 0xcdc266871b0bf2 0xbc401986550eb2) (w 0xb1c3a640338872 0x190e32486428cab 0x192601982ef0cc5 0x1d3a356c0f70849))) (q (q (w 0x2a2c2c8483d94b2 0x1aae35584cc91d3 0x1d8231dc8250c75 0x29fc3ae48258bda) (w 0x1d7253ac5ed1437 0xefc01948a5914a 0x65414b897e94ff 0xf7c019497f83ee)) (q (w 0x1d3c54482869503 0x7dc0ca829712fe 0x1d341638a9092ff 0xfcc35d8a89953e) (w 0x149c0fb88510eb2 0x16143b38a810eae 0x1d9453f8439077a 0x29d2545c0330c92)))))) (q (q (q (q (q (w 0x1d5c545875505ea 0x19243b284391502 0x29fc29184610eba 0x32c06a883c94eb) (w 0x2a064748288907b 0x6cc1678159041d 0xa5c020807101f2 0xcf421d84cd084a)) (q (w 0xf7c4b74a8b90a2 0x2a2c1ef8a029523 0x29fc2938a751522 0x29d601984390e36) (w 0x132c26480450689 0x18ce1a0863294ff 0x2142329c91f0ca5 0x161248fca030862))) (q (q (w 0x2a462a48a8b8886 0x1d9453a85930ece 0xce21c80330c92 0x19262c88a450821) (w 0x1612522c3bd08bd 0x70c0d94a75917e 0x15ac55a4a9b8526 0x162c5608ab187ce)) (q (w 0x2a6417883570666 0x13240228a9b0a46 0xcc47d846b0a56 0x140a019c71b0872) (w 0x99c527471b894a 0x2afe065811c957b 0x1d92561c25905b9 0xca53eca7d0b32)))) (q (q (q (w 0x5242364ac5943e 0x84e0a3821288db 0x11c20bec14302f9 0x5140d944718292) (w 0x6d60a281b48367 0x84210ac1470429 0x51c1074211828e 0x22160a38884841f)) (q (w 0x2a6a4ffc04d13fd 0x4f40d24a9b828e 0x20de2cc8836834b 0xbfa250c4750941) (w 0xb8c19742ff85c2 0xcb6171832c865f 0x1502251c4750945 0x11e429f454188f2))) (q (q (w 0x80609f82008a7f 0x13820b6c13b02d9 0xb941c644e188ee 0x68e09e81a2871b) (w 0xbf20b7c13b02dd 0x50423342fd85c2 0x11960a0846488cf 0x20a2234c14108d1)) (q (w 0x1664420482988aa 0x4fe09f85e89083 0x29222f4c13d1305 0xb9418442e385c6) (w 0x260e175891a8613 0x2472494c5971251 0x240ba491d922e 0x168e2d1800282eb))))) (q (q (q (q (w 0x532001c5a50005 0x17240a645a58b8e 0x5362e6814c8b8f 0xba20dfc5db037d) (w 0x18b41d942e98c2a 0x164635885908767 0x6fa2dcc69f0b71 0x1a7c1d941bf8d3e)) (q (w 0x16d634885b48767 0x192a2dbc6110b6d 0x1a5c2eb45c98d2e 0x171e34c85c68b9b) (w 0x168a174c69905d1 0x191c30b45a38c8e 0x175630185d48baf 0x42001c6030005))) (q (q (w 0x54c00841438286 0x5260a4801082a7 0x420a2c1450021 0x5440084147828e) (w 0x176e37d801082a3 0x42301c7370021 0x1cfc00846118e86 0x185e3a380108c2b)) (q (w 0x56a008c73b0021 0x340ad40098012 0x3e007815a801b 0x11920adc2e708cd) (w 0xb9c234446585ce 0x56e239815a88cf 0x119a232c47308c9 0x165c43e446788e6)))) (q (q (q (w 0x18b622c865088d3 0x1202323c459151d 0x23741e5464b9226 0xcc1c086519172) (w 0x1a5e45a87668d23 0x17b4281856b14ea 0xbd43488a7d0ec2 0x280c3ab8aa90eaa)) (q (w 0x2b14177875d0872 0x1d9c474897e8d23 0x147c2908a750996 0x192234cc0330872) (w 0x9343a6469f907a 0x15a40ae824f04be 0x126441246b18906 0x22e4513882f0d62))) (q (q (w 0xfa41eb87650d76 0x1494230875d07ce 0x1a6634c80330872 0xf9c2f688a50ec9) (w 0x1a6634c84390a5a 0x1bf419989ff06e5 0x1a6422984550eaa 0x1a665628033073e)) (q (w 0x29f43b083e70bd9 0x1d6421c86910d32 0xa6c41181b28d23 0x133421984230082) (w 0x2b1421c8691066e 0x1a660bd820e8d23 0xc4c0d9849502b2 0x1d40a38297074a))))))))) (q (q (q (q (q (q (q (q (w 0x1a5441e88628d63 0x4dc2b186fd0dba 0x2ad41ff8497026a 0x1bee3b2875508a6) (w 0x26b42b2868f0ea1 0x123424a849702f6 0x1bec1cf83d5028a 0x14942968ab10eca)) (q (w 0xbbc022845f0d62 0xcdc3ac83570666 0x132401988fb143e 0x1a3e348843908d6) (w 0x1d40a383130749 0x1cde48a87648df7 0x1a3c35885251562 0x287c17783370666))) (q (q (w 0x132447d80450066 0xce348843908d6 0x142221cc8ab0511 0x13e40e68155096a) (w 0x18da347c5ed096b 0x11b4291463781aa 0xbc41df86918066 0x1cee4a485008d63)) (q (w 0x1ac617883b50d61 0x1cfe0068009028d 0x1aec37e80db146d 0x117c3a1c1370266) (w 0x22ac31b86dd0892 0x1d1e4338a730b5e 0x1b74411c44908bd 0x209653988ab0c6e)))) (q (q (q (w 0x97c54e808914b1 0x114c48d875490c7 0x1d3245ac75905de 0x218e0fb820910c6) (w 0x1d3c41288bb0ecd 0xfa435d88b510c6 0xe940fb875907aa 0x1d9a412c2ef00ea)) (q (w 0x1b7452682d9138a 0x22437e81330ea2 0x183c3a689ad153a 0xa9c16c48638b22) (w 0x1d4436e8267116b 0x1d3c43a86fd0266 0x16bc30788630412 0x218e0fb88670b22))) (q (q (w 0x22ee37e89ff06e9 0x218c22984550eaa 0xf541f4845d0d76 0x149403a83a5104a) (w 0x1ac4177803308da 0x20963b286910eb2 0x218e1d280750a49 0x209434888e987ce)) (q (w 0xcc35882ef08da 0x20961ae85068d23 0x1d84489c4ef14e9 0x164c2cc897f8ece) (w 0x27144748764938b 0xbbc23686910a46 0x1aea348c0330d62 0xfa430788e99542))))) (q (q (q (q (w 0x229441b8a030d2a 0x17b2452c75d0ec2 0x2b0445289c589de 0xcc35882ef08da) (w 0x229634887650a5a 0x12f250fc49d116d 0xc240a6832b09b2 0x94c0b5847f0bae)) (q (w 0x9041e88383030e 0x1d3404883cd153a 0x27ac54685f70412 0x29cc43385910e9e) (w 0x1d5c50186bb0e8e 0x14ac0fb83e707f6 0x11b438c87530eb6 0x1d64358834d0eba))) (q (q (w 0x150c3b380330ebe 0x18120b5c691114a 0x115442443839072 0xb2c4d686fd0ace) (w 0x1a442968765058e 0xb3c37e447f8eb2 0x16bc2b389ad10ea 0x1d9441c88670d16)) (q (w 0xe7c1ea88ba89b3 0x114c50184550eaa 0x1d6423f874f09b2 0x11fe348816b0a5a) (w 0x24437e82cf0e99 0x1d1e1e6808b09b3 0x212635d8867151a 0xf9c1fd87571406)))) (q (q (q (w 0x5ae0b5838108fe 0xa2c20984bb0b01 0x11fe455863d11e6 0x1cdc2c0c5430d2d) (w 0x1aea0b5c69102d6 0x3e409a8751157a 0x162c1508295020e 0x14ac03887651582)) (q (w 0xa2214ac5230a5a 0x3cc3a787510552 0x22ac2d78a370dfa 0x25bc35d8a7310ce) (w 0xf9c1fd87670eae 0xd6422f82950a86 0x31c0fb83390662 0x17e4291852b083a))) (q (q (w 0xa5621982ef08da 0xf32348c3390845 0xa22452c56711ca 0xcc454248bb8192) (w 0xf2c17a875511cb 0x1d5c1c08867151a 0x5ac14a875d0736 0xffa524c0330d62)) (q (w 0x245c52cc45f026a 0xe6c21982ef1492 0x5ac01986b1052a 0xcc44ff83709493) (w 0xbd404587550dfa 0x1abc1e583cd05e6 0x1abc472896e8d5f 0x1d5c52483fb0d76)))))) (q (q (q (q (q (w 0xa541c0839b0742 0x1ac40b580330eba 0x47a14ac73702d7 0x165c4bf46af8116) (w 0xa542c087510b3a 0x16f20b5c6b102d6 0xedc51042958872 0x14941dc852a8873)) (q (w 0x16f604e88e68b03 0x1ac61b5890d0239 0x104a486c8ff0829 0xc9c4338643107a) (w 0x288608e86fc92ff 0xdbc524c03f0691 0x2a2c5494a7d86ea 0x82425e874f09a6))) (q (q (w 0x2a7c17c874d13ba 0x198c3ab86bb0eca 0x149c0fb83df07e6 0x1d641df832708c2) (w 0xef43af83651496 0x13e2547c03305e2 0x13e62818509039a 0x99c16c881d0e85)) (q (w 0x1d3c22f8751058a 0xa8414781cf044a 0x2a243b38a8b0b12 0x198c3ab86bb0eca) (w 0xbc41de83df07e6 0xbe2544c52703ee 0x1d7c3b08a5313ba 0x1bf451e87509527)))) (q (q (q (w 0x1d3c063845f024a 0xb3c08380f89543 0x1624112820f08be 0xa640388aa10ece) (w 0x2a243ac84211246 0xbc41de852703ee 0xbc41df8a8f0eaa 0x13da544c2f11532)) (q (w 0x2a2c547c589039e 0xbc41da8a889517 0x2a6609284209513 0x2a861ca83911405) (w 0x1b743a789ad12f5 0xb3c0fb80c70ea2 0x149c21080e30596 0xefc50189170eca))) (q (q (w 0x2a2455083df0cc6 0x169a544c2f1077a 0x22bc20942b98572 0xacc21580d50afe) (w 0x2a8652b86ba915f 0x1aa2474c13711d1 0x15cc36e892f0856 0xe0c16e46a98ea2)) (q (w 0x1aec562c2671563 0x1d943a886a9026e 0x1be03783a48d53 0x14aa563c46114a5) (w 0xc3274ac988c2 0x16ec08e4acb82b6 0xb1c3a782b30afe 0x20f409686470e9a))))) (q (q (q (q (w 0xb1c543412d8856 0x22c3a688950b77 0x1d4437e86bb0c8e 0x112422f8133026e) (w 0x1d5c179812d0dba 0x15fa096c85506de 0x229c34d87510576 0x20f6215883d0826)) (q (w 0x209a44aca0b1561 0xb1c3a787430552 0x1aa41f38757112a 0x20f436e81370ea2) (w 0x4b4191835708be 0x2a240b58a190eaa 0xcc3af876109aa 0x181440d811c825b))) (q (q (w 0x36c15482d90d53 0x48443347438e9e 0xaa441388288243 0x8741004a878e9e) (w 0xaa414485eb08fe 0x1034202874f0b46 0xf2c16380950136 0x22ac546874d07a2)) (q (w 0x1d4c53988670c8e 0xbcc195850b0e32 0xc8c193875506de 0x15a2100c6fd0eae) (w 0x125c195c2dd1062 0x4dc36e44058a06 0x134c1ae883d08be 0x2540cd813e881b)))) (q (q (q (w 0x210c08d828b0512 0xaa416d86051036 0x984163874f01b6 0x101413289ad04b6) (w 0x1bf43a88201081a 0x4fe3ab850b0eb6 0x125c2b4883108d1 0x1d3c4d6845f14a2)) (q (w 0xb2c16781350ea2 0x1d7c3b283ff027e 0x2a242b982ef0066 0x22c505860c827f) (w 0xb1c54342018d76 0x80635d808b0402 0x103637e82cf1129 0x4fc1fd87510402))) (q (q (w 0x2244a2413f8eae 0x1d3416387428403 0x11a2100c2670402 0xf9c3b282670c0a) (w 0x1d3c41c83e90d76 0x1d4410086fd0596 0xf9c1f487650d76 0x124a096c12d027e)) (q (w 0x32c4a1413f82ba 0x4dc37e86dd0403 0xffc22f847f826a 0x1d9c544844705de) (w 0x209c08d45eb825a 0x1d44150808b0ce6 0xfec35d8751081a 0x1d5c2f585430b12))))))) (q (q (q (q (q (q (w 0x2a240968767088e 0x10365628750825b 0x4b41f486bb0eca 0x22da096c12d07ce) (w 0x32c51b419b8336 0x19ce49789268bd7 0xd642c547438ea2 0x31c15084230ea7)) (q (w 0x209e2198943124e 0x12a441ec1c903e9 0x13bc28185070b16 0x1bf44138742912b) (w 0xbbc1ff8135026e 0x1d643a8843308be 0x2a4a413ca89025a 0x1d9c5608461080a))) (q (q (w 0x293a4a1c7510eca 0x26b62c5852d0542 0xc8c1ac894314ea 0xe6c35d841d04ce) (w 0xcc3a8882707d2 0x4b43ac843305de 0x1d3a019c7651512 0xb6436e82a901d2)) (q (w 0x2512413c267149a 0x4cc33949438116 0x31c1c084208ce7 0x22c51b83cd1417) (w 0x16bc54686730dfa 0x1aec219845f10ce 0x4e2339c75107f6 0x49437e4a878226)))) (q (q (q (w 0x117c08383fb150e 0x150c1ac85890846 0xf9c3ab86730b86 0x4b43ac84330066) (w 0xe7c1ee40339512 0xdd44ff80af025b 0x11543aa86fd061a 0x2a1e3ac8a0308a6)) (q (w 0xdcc20e83a113fd 0x2a4e48b896f0662 0x2d4562c31307b9 0xcc449080ed126e) (w 0xe6c2fc841d0672 0xcc54384331526 0x1cda019c16b1512 0x2a1e01982f107e2))) (q (q (w 0x2a26019859d0ea1 0x129428184ef0d2d 0x24543b28a890ec2 0xce0198a8702d6) (w 0x22920b5c60f05b1 0xe0c16c48a58122 0x1418d8374922b 0x2a261a48a87807e)) (q (w 0x18bc16e4a93950a 0x1bf4133808b079a 0x4dc09987510d76 0x10ac15d88a08c5f) (w 0x71c27d48a18a5e 0x1324567c4d1159b 0x2b4e450875095a3 0x229256aca2d08bd))))) (q (q (q (q (w 0x238c3a348a584be 0x162415082d90c0a 0x2b4c3a8876704ce 0x2b541c4862f0dba) (w 0xfcc1df87570d76 0x1d9451682f107be 0x299a317c0330ec6 0xc32d47478116)) (q (w 0x16ec3a644a18942 0x99c29788a5149e 0x2b4e15089148b77 0x1a2c16c89c90acd) (w 0x2b5631c88e30c1e 0xf2c25e89dd0c69 0xe2419382f508c6 0x20dc4a78a5295af))) (q (q (w 0x4624a7c52f08c6 0xe0c4134ad985ea 0x2174552893695b7 0x2b4c51749378836) (w 0x1d441338adb0ece 0x234c4134ad38842 0x1d9c297875104ce 0x209e2108a4b1396)) (q (w 0x234e40d860514ad 0xfcc1df8ad30d75 0xbc43178759076a 0x12f2317c765145a) (w 0x14bc4a6876713d2 0xb64527850d0c0a 0x1d4413382a712f6 0xc8c01987630eca)))) (q (q (q (w 0x38c3af874f0dba 0x247c35d80c701e6 0x245c4b7841d0842 0xed41f983bf1406) (w 0x28b4178862f07be 0x247e064811c8c5f 0x20e430289a30ea1 0x137426d88b693d3)) (q (w 0x99c1548a4e89b7 0x18bc1f882f0916f 0x2a3e54785848c5f 0x153c2c24ad38a9e) (w 0x2b4619e8ad08a9f 0x162a55fcabf0df9 0x1d1c35d4adb845e 0x8bc2ac4747826e))) (q (q (w 0x2b7e00f83dc95bb 0x139428184970d49 0x2b742c546a58a5e 0xd5c2644add8b0a) (w 0x291e1938a4695c3 0x1136226844f05e1 0x2b74227c3bd119d 0x2b8e26a8578919f)) (q (w 0x2b9618384a70919 0x2b02573c31f0a05 0xbdc1b54ae988d6 0x2bae23584c885ef) (w 0x2bb62a483910a45 0x184e25e861302b5 0x1082577c54b0a49 0xcdc2644af181c6)))))) (q (q (q (q (q (w 0x2e45624af389ca 0x196e2d3865a95eb 0x108a571c52f15c5 0x1042684af78686) (w 0x2bee1a18af98846 0x2bf624a831f091d 0x29fa57fc09d023d 0x2c062358aeb06ae)) (q (w 0xe9a581c321111d 0x28cc582c42300e6 0x2c1e1778433066e 0x209e1fc88270d75) (w 0xfe435d85bb0ea1 0x16ee1c087570eca 0x1a9631786a50ec9 0x1d1e09987470df9))) (q (q (w 0x13e24f4c9e90ecd 0x27a43a74b098642 0x149c06388d88e9f 0xbd450d48d98842) (w 0xaa449349e98eba 0x2c2e18e88329437 0x2c22586c033094e 0x1402587c03305d6)) (q (w 0x2c1d24b1189a6 0x1a943b14b13868a 0x1b7449487508d4b 0xbbc22f83ff026e) (w 0xe2452349298c5e 0x24a421384330eb2 0x1d5c31786a50ebe 0x16ec41346a58ec6)))) (q (q (q (w 0xbac3b1876506ca 0x209e13387508b77 0x23cc2be892f0ea1 0x16ec213843714e6) (w 0x15543b287630a5e 0x15563b386a505da 0xfe435d88a50ca9 0x1d5c2aa87590712)) (q (w 0x1a943b287630a5e 0x29ba2aac7670e9e 0xf2a2ddc2f50122 0x16ec3ae465585ea) (w 0x1d5c1fc8b0d0d76 0x1d3c163874d0066 0x250c37e45bb8aaa 0x15542dd8b0e8d4b))) (q (q (w 0x16ee55d8a408aab 0x16ea2aac5551431 0x1d442aa85bb87d2 0x1d3e3b287670ec6) (w 0x15543a783e50065 0xbac25384f88aab 0x24a619184228e9f 0x1a7a537c4650a25)) (q (w 0xf943ab469f8712 0x10d436e87590d3e 0x117c21388bf0896 0x1aea34fc7630aaa) (w 0xe9c206c3e9081a 0xd6420e842300e6 0xbbc3b2855515ba 0xbbc23f83fe9577))))) (q (q (q (q (w 0x13bc56e447f8c5e 0x1d64206847e961b 0x1a7c3b2862f1576 0x1cc1a3842288ff) (w 0x2aee52583a70016 0xb6429682a1145d 0x16443078267147e 0x2c563b28b0f8ea2)) (q (w 0x2b7455d84e31431 0xbb4175855506ca 0x4d45504b1788fe 0x8042c886fd0c1e) (w 0xe243a887470dba 0x1d8c3ab8b170eb2 0x11fc1f2869f0eca 0x29fc253846e8403))) (q (q (w 0x25fa23fc4e3111e 0x1d6422586dd084e 0x1a7e2aa8201086a 0x1a7c3af847f1431) (w 0x80445f8447086a 0xf32100c55506ca 0x1d7a23fc3f91572 0x1b742138b0312fe)) (q (w 0x117c21a87590896 0x1a7e2aa82010066 0x97c04785d502d9 0x12141e8864f04d2) (w 0x126417a84670ad2 0x12e4419875d13d2 0x2374100850b0eca 0x1d8445c882f144e)))) (q (q (q (w 0xde40698308811f 0xc9c52382f70826 0x1d5c35d808f0ebe 0xf941fc831d0642) (w 0x29cc17c863d0c4a 0x1b7421387190eb6 0x117c21a87590896 0x1d842aa82010066)) (q (w 0x272416c408f8d3e 0x1d441338269947e 0x15543b285910c1e 0x80401983f90d76) (w 0xbc2047c08f08ba 0x2b32100c43f0876 0xde626484d106ba 0x161221dc02502f9))) (q (q (w 0x10ec246443f89de 0xbd41b5443b891e 0x175627284c88aab 0xf861f583e105e1) (w 0x134427680410365 0x12ac24643eb8992 0x123418e8ab48d3f 0xff41fa82f08e33)) (q (w 0xff6272850287eb 0x162a3a3cb050839 0xbc23adc4eb1296 0x394210494b89d2) (w 0x27a619b8a6092ff 0x68e2d285cd0345 0x173645c867b0a25 0x198a50cc3810bf1)))))))) (q (q (q (q (q (q (q (w 0xf9c3ab87590ce6 0xa8405b4673811e 0x19cc3a383590b16 0xf9c21988390c0a) (w 0x23c3ac866307e2 0x19ce161858a816f 0x7d2530c497111d 0xc8c2644aa18382)) (q (w 0xbb4177862e9573 0x19561c48654959b 0x1d5c1c483fb1091 0x1d8c047884987ce) (w 0xe8429540b7816e 0x2c5e47885c2960b 0x83a58cc1cf0b11 0x22408d4b1b8532))) (q (q (w 0xd741ac841c963b 0x2c864238480963f 0x170a591c4f10b0d 0x23c4592c2f109de) (w 0x218c2914b27872a 0x2dc1fb803290c7 0xccc1b7408f811e 0x103c1918852816f)) (q (w 0x214e47188a70796 0x229e42883b50e8d 0x2a12594c30d0919 0x2142595c36f063a) (w 0xa440d94b2d876a 0x2cc61988854965f 0x1d1a4ffc9ff1441 0xccc1784a218662)))) (q (q (q (w 0x2cd60e381b29667 0xf061e083b910a1 0xbc2569cad305e1 0x108a2a7c8f10a9e) (w 0x13a456e4b378402 0x20842684b3985e2 0x2cb259dc3411043 0xc0c1b74b2d877a)) (q (w 0x175619985d4967b 0x108c49bc073126d 0x15f259fc33d10a2 0xba430d4b418a5e) (w 0x12740b184828c37 0x2d0e287823c82c7 0x14fa5a2c39905e1 0x28b229fc5d70d0a))) (q (q (w 0x190c209468586ae 0xd041b94a2d90ce 0xe442a28522968f 0x2d2e1ac85029693) (w 0x13e25a6c4a510aa 0x2a9a5a7c2f1095e 0x113c1784aa785d6 0x2d4e2718b0316a3)) (q (w 0xc3442a8a4906e9 0x2d561808a7c9493 0xd6425a4b5785d6 0x2d2e5a584f8896b) (w 0x149a25ac4b50bd9 0xd5c2f84b598a5a 0x25fe1d0897e8be3 0x215a5adc3b50751))))) (q (q (q (q (w 0x2c325aec48d0642 0xc0c34f4b0d85de 0x47407686fc8d3f 0x5f24ffc0c713fe) (w 0x9c42b84b5f8316 0x24dc20e4b61895a 0xdd249bc3311182 0xe241e64305860a)) (q (w 0x2d961c483ca96c7 0x293a352c6a50ead 0xe245334b678a5e 0x16ec3b24a678116) (w 0x16ee533875707ce 0x1d5c04588d3023d 0xcc1fb83e50eca 0x1aec3ac85bb0ec6))) (q (q (w 0x22c179891c8b77 0xf9c198875706de 0x2112469c6fd0cc6 0x234c3b282670a5e) (w 0x4dc35d87510266 0x250c3ab484588be 0x21143b1803307ca 0x1d4437e86bb0b76)) (q (w 0x1d5422f8133026e 0x22922ddc767011e 0x25b2422c52f0712 0x234e3b287611072) (w 0x1814294838110a5 0x55c0fb82dd0aba 0x13140fa89a50ea2 0x234c281850909ce)))) (q (q (q (w 0x21143b188330eba 0xb3c3a6809104be 0x1d9c3ac84270d4a 0xe2c35d87650642) (w 0x29f433188730eae 0x18bc18e836f086e 0x1d5456685bb0892 0x17144ff4529811e)) (q (w 0x14a629487428b77 0x28822e2c18b03e9 0x11b4560462f8866 0xf9c21987468d4b) (w 0x49c37e47438cc6 0x22fc59c484594ce 0x1aec422845e90a7 0xdd41f2875707f2))) (q (q (w 0x21160478755063a 0x23741e6847f09b1 0x2114213840f0c7e 0x1aec1b783890646) (w 0xf941fc831d0eae 0x23c3aa8acd10a6 0x11fe3b188490a52 0x1d9409a840d07fd)) (q (w 0x2b3429488bf08be 0x117c47486dd157e 0x21843078529117e 0x103642487650b22) (w 0x1034175831d14f9 0x1d64047875508fe 0x249c3a8440d8ec6 0x140c2b5858d0542)))))) (q (q (q (q (q (w 0xfdc33188bf09de 0x2c0c53e447f8a52 0x1d9226cc2eb063a 0xfe435d83f7104e) (w 0x1d7424c86a70066 0x23c3aa8a7d1066 0xc74190876105d6 0x103401983f70eca)) (q (w 0x1d54206803309b2 0x28ba206c529011e 0x13dc0ac81cf0ab2 0x1a9e21a866315ba) (w 0x10741ea85bb06e1 0x1a9c19888c10e8e 0x14a42068435167e 0x16ee0478755159a))) (q (q (w 0x1d941c58b0f0d75 0x10d42dd847f126e 0x23c3aa8529081a 0x1aec1fb8b14811f) (w 0x1034047803307f2 0x103634b808f8a52 0x117c23fc3f7117d 0x133401b80468a53)) (q (w 0x117427483630eb6 0x16c414540378cc6 0x15ac41e858c8b77 0x141c34bc5030322) (w 0x1d442ce876109de 0x23c1fb8663117e 0x23e0478737081a 0x140a206c3b51495)))) (q (q (q (w 0x1a9e27785850ad6 0x1222adc3bf0ab5 0x35420846dd86b6 0x1cde23588568823) (w 0x1dfa413c37b0edd 0xa9c16d483d84ce 0x212623584d0908b 0x15fa469c38308d1)) (q (w 0x127c26d48e98566 0x213642681d6923b 0x24de06b80d90005 0x250e15489a91345) (w 0x1116224844505e1 0x1c7a4b6c35309c1 0x124a4d2c00f001a 0x7945af49a983c6))) (q (q (w 0x79c28349ff803a 0x269600489a49443 0x2afe1df83b50a45 0x77c2834acd88d6) (w 0x2c560f68372961f 0x107259cc33d114d 0x162259fc42300e6 0x22c4704b5f8582)) (q (w 0x2da61fe866291c3 0x2d9a5b5c171091d 0xdd25b6c2670552 0xed4037405780ae) (w 0xbd4311865480df 0xe2448686548c47 0x105447f83ca921b 0xcae24c832a91ff))))) (q (q (q (q (w 0x2dbe2b4883f0909 0x2dc60e481cd0b15 0x2b3e575846b159d 0x1c645b9c32105e1) (w 0x14925bac46b159a 0x75a5bbc2050a8e 0x3544a94b798bce 0x32c22a811c96f7)) (q (w 0x2dfe18182f096fb 0x23225c0c2b30db1 0x26c450248c98566 0x10824a9c2b312a6) (w 0x2c2425a4b8391e2 0x25ae0ff896a970b 0x14525c3c1cb008d 0x7bc52f4b8983fe))) (q (q (w 0x2e2e19083750926 0x125424b815d1335 0x293c011499b891a 0x1cee2c7873a971b) (w 0x76a5c7c25912a9 0x67c4ca4b918bce 0x163c12c89d69727 0x8f25cac2a713af)) (q (w 0xb724cec259133a 0x1b40a348d791ae 0x148c114820e972f 0x96446b4b998a56) (w 0xa9c12c82de91af 0xc641ee42df8b1e 0x2e761cd852a9737 0xe6c29182290a55)))) (q (q (q (w 0x2e860dc8980973f 0xe6c5cf820f0a55 0x290e2fc8a429747 0x123424a818d02f9) (w 0x6740b28980974b 0x76410f8257054a 0x179c16e82db03ae 0x20b43324ba78c1e)) (q (w 0x26864d0828a905b 0x25425d4c3b50831 0x2cd42644bab80a6 0x267c2604b3589a2) (w 0x2ebe1908492975b 0x125251aca351485 0xc345d24bb1861a 0x10ac1598a969767))) (q (q (w 0x260254bc58f16f6 0x144a0b4c16902c2 0x7fc28b4bb588c6 0x2ee626984cc976f) (w 0x186c17e4bbb8646 0x20fc4e042fd85c2 0x20fe33c85168c37 0x26025dec1ff0475)) (q (w 0x1c8a173c2e708e6 0x234411d49818552 0xacc3784bbf8c0a 0x2f0e15489d69783) (w 0xc661ee801f0631 0x2f1600e801f0929 0x2f1e1ee83071485 0x2cd25e4c56b0b09))))))) (q (q (q (q (q (q (w 0x2e4c4074bcb86da 0x2f363c887611006 0x2f3e1d383b70845 0x21924dec1ff1379) (w 0x2f463028865833e 0xb724b9c9730af5 0x210c4c74bd3909a 0x12942474bd5850e)) (q (w 0x140c2e5890e97af 0x7e4156828697b3 0x163c04888d6855b 0x4d40118a0717b7) (w 0x208c1c54bdd9146 0x1ba415d88fc9047 0x1b2445e87ef1046 0x2f74228858f17b6))) (q (q (w 0x1e7a5eec4510f3e 0x96c3cf4bdf84b2 0x2f7c36483fb0fda 0xc0c342845e97c3) (w 0x1f9a5f1c37306ea 0x1fac57580231726 0xfec4ef87ed137a 0x246c1b68be10596)) (q (w 0x2f740b389fb17c6 0x22fc3f788a30f82 0x117c1de82f106ba 0x13343f34be188a2) (w 0xacc4ca80a7032a 0x228c16589df0046 0xffc4cac71b141e 0x11241ae86e917c2)))) (q (q (q (w 0x22fc178836d0fde 0x59c4fd8be31236 0x109c22887c117ba 0x2eba48dc45f077a) (w 0x57448d8be18606 0x1f045ee816713f6 0x1f9c2f489929237 0x125c3f5848f08d6)) (q (w 0x159c2b48b670a7a 0x20bc22887b30fc6 0x2f8e2c782dd0c12 0x30c50783b109b5) (w 0x14b410e8571094a 0xec63d987310fc6 0x136c174862906fd 0x1f8c1f6842f085a))) (q (q (w 0xba622887b30e62 0x228c0fc82cb13bd 0xec4174857c83f3 0x283a174c4510b1e) (w 0xdfe24b84a50a02 0xba42bd852d0ae2 0xaec5f187ed03f2 0x23cc048899d08a2)) (q (w 0x252430485b50c0e 0x163c12c82dd0c16 0xba62c7837e83f3 0x198c2388333006d) (w 0xde24785710a86 0x228c09987c105d2 0x143c29387ea85d3 0x124c17983cf0702))))) (q (q (q (q (w 0x159c2b4852d092e 0xdfe0fb84510b1e 0xdc25588bf1791 0xdfc3f682e909a6) (w 0x267409987c108a2 0x20bc30288e30122 0xb7430589490c12 0x163c09a8a0704b2)) (q (w 0x1cca01bc8a30046 0x1fbc0fc80611756 0x1ba40118a07006e 0x27ec48d8133026a) (w 0x5740b3816502be 0x11443e088a317ba 0x7e61678772806f 0xde22888a3006e))) (q (q (w 0x1fba174c15d04f5 0x15fa1bfc7eb0a5e 0x14242138a0f123a 0x125c29e853b08be) (w 0x1f8c2c785690ace 0x22f43f787b30e62 0x181c30488f3105e 0x257c3f782a905ae)) (q (w 0x1fb413c8277117a 0x93c0e984510b1e 0xb2c4ef82cf006e 0x2caa13bc8a30046) (w 0xd5c1ae86e9132a 0x109c3e086630892 0x9dc29487ef08be 0x7fc5ca427788a2)))) (q (q (q (w 0x11c419989f88763 0x57424786630a16 0xb74302883503b2 0x228c011824f0b1e) (w 0xdc2b787c104ee 0x2441638772879f 0x6840cf807d13be 0xf3c3f5846b0fce)) (q (w 0x1ecc39887e3091e 0x4d450381330dd2 0xd342b786090b6a 0x7640ae81d70cc6) (w 0x163c16e8605106a 0x8c2288037049e 0x7e21e7c8a304ee 0x7641e789fb02ce))) (q (q (w 0x163c16e8605106a 0x228c0118037049e 0x2440fc43cf88a2 0xfb616788a283f3) (w 0x9dc09a83cf04f2 0x6fa01bc8a3006e 0x6fe15b819909ae 0xcd433185690fd9)) (q (w 0x228c026858f06e6 0x163c2b442778f82 0x20bc24b8276856f 0xdc2c782dd0c12) (w 0x198a13bc02308a2 0x1fb41e7c373066a 0xdc026827704ce 0x114409a8a070f82)))))) (q (q (q (w 0xf3a13bc8a30046 0x1f044518037009a 0x1e401484a0879f 0x7e401580c306fa) (w 0x1ecc39887e308f6 0xb9a015c02d08a2 0x263426084bd0332 0x30c03d80790052)) (q (w 0x283c1b9832303f2 0x2d1c24c849d0fce 0xb4398802b13f6 0x1ba43e08037009a) (w 0x18144a682770266 0x182441782b70b6a 0x1fb4133858f05ba 0x281c0118451079e))) (q (q (w 0x216a015c8a3026a 0x117c1b983bd063a 0x228c026802b06ea 0xc6a015c7c1006e) (w 0xb44451407b863a 0x2702015c02b1406 0x99c0fcc2dd1062 0x1e408042778b1e)) (q (w 0x118c28a4079819e 0x4062578502819f 0x162420b83e110c5 0x149414b828f09a2) (w 0x15c215bc5430a46 0xadc173c88516e6 0x150c292852300ea 0x56f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(17,778304),(21,119861129502807),(25,133604085973038),(27,8043744262330300162095),(43,113812742463647),(55,119861130453143),(60,85837127803408787347546131),(61,126458200121478),(62,46525008281619256032265559588387078154),(71,11677712430),(83,309519165923780306318972641327),(86,28521652266),(89,1697955469567909910),(91,129206509478086),(94,36574175471426183073554479),(103,13651113095330943262770),(125,684627416971264024),(126,1135024764445753439),(128,136905372827849),(140,3468379737509964496918),(144,576512431430516758),(150,1094492920239800467),(159,127558852591655),(161,91819019944070),(162,94018043199622),(163,98416089710726),(164,124804368777350),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,99515601338502),(173,194621209362531),(177,13208413748962376736809),(180,17115838850114959986196219847254360074),(181,1950129011758170168),(182,10846928735012546469894),(183,10847144907794660253702),(186,623993417178057513059625566343),(190,819750800968704134),(191,1035927981531660455),(192,1035923583082487942),(193,1053968764360220736),(205,17780452892580513592883336991614500898),(209,2028384577127457100133599765872650),(210,10994736874783114616842),(216,8966176068551625236614),(217,837765199746654346),(218,1053944578930204810),(223,126034686140906647232815133),(252,38690090848697360419659832),(256,121510733349021),(262,1094477525801844870),(263,837769598330101906),(264,1089973376620331187),(265,1089973376486105234),(266,1089973376620322962),(308,792358097817877920942008049720),(315,4464621029226829062169),(316,136351858475160),(317,427877702486581286),(322,7505387856700126030729720984199195),(330,1292566082363998234),(342,11585118260682304167978),(347,626472924476849519759399157942),(348,1012672734756945604285477224482),(367,235228254685754509524822335510),(369,247615514018881117781284241414),(371,616567891861454193123051069586),(372,752153368935727151),(379,12322848427437011320839),(380,28455207006),(382,30226318708691662163992582),(383,1468229559387742214),(386,113812943519879),(388,247615514129579597171806781446),(396,8486470663288824971407),(405,4722911480553876758584),(406,12175256455500821782538),(407,12175328519691929477130),(421,851282596168302748),(444,9298240006267967611082),(447,9298249004114326233178),(449,21542994014),(453,1671321),(454,12470404365078758055954),(472,284754923422195782868470538262),(473,15385107025613780828180),(480,1103511116020621519),(484,299616552599009877521965965362),(496,16711868620),(497,14430077081),(501,71032730754029767500349595),(502,119861130223711),(506,16711778457),(510,132506923630797),(514,8892393563416928198712),(518,8634067138824910782668),(520,104575551798932480008347677),(524,968389382498336903),(540,133605831188693),(541,8560329705972183711912),(543,1139544862318362829),(546,14832697501),(550,139103053611165),(551,16980476117),(562,194620672491619),(563,194621209395299),(564,1441220604597854264),(566,15705358563),(567,16242229475),(568,16242262243),(575,16980582621),(581,990912328974876811),(593,1621361843598311464),(602,76171477306278366437531848),(620,1139543211507310793),(621,2535581007852255610587576606720034),(623,2515288693821595256373964144181282),(624,13429788193594314162220),(636,1135039612953886924),(660,16980582560),(671,297140974715023048832253968436),(672,13724936103172250435636),(679,9335174027361318961352),(682,12322888963682485264458),(685,138554908754100),(704,133605831123122),(712,28992077918),(719,14351864145614343323654),(720,120410415939723),(721,14942159955973048975366),(722,14315123789751604543522),(723,15089887040847405711394),(724,270248416389709850),(725,284758551601769319140658896934),(726,1116994424494465176),(727,3514655),(728,3547451),(729,16616688732438838669006218255830958086),(730,3449113),(731,3547417),(732,3416349),(733,1950091627960025114),(734,3468379729814993911839),(737,1139547611231781084),(738,97318457409703),(739,14499591230488700059682),(740,3187043),(741,1360143716006092842),(742,4722888963654916227154),(743,990912328437547147),(746,1085496717980852429),(747,1824012830304206914),(749,711649014735487006),(750,3023159),(753,70375052795942),(755,3547439),(756,2170465435547780508135207559380998),(757,10551947485558790660121),(758,1117025214578606280),(760,121510196502728),(763,3547447),(764,120410617782426),(765,14832853207),(768,13208332681418425950255),(769,1035908187906162790),(774,4722789856972504293398),(775,3547457),(776,1089951383434608754),(777,60149879271389650554228627357041246274),(778,1080944184179867760),(779,1116972981198831736),(780,1837523629186318402),(781,13245307242607689850936),(783,3187019),(785,34760417766588171531444298),(786,3481935),(787,3514703),(790,1288077325875011610),(791,8929210537655790067917),(793,129758144356491),(795,11585118278274758623261),(797,2842945),(798,3416411),(801,3514715),(803,576508585757302815),(804,4722789871818260496410),(805,1544791853705740358),(808,576512435189071942),(809,2941263),(810,103367400792110192407535695),(813,13318999609771288756258),(814,14765252765),(815,16106774592),(817,2040012),(820,4722875449008145686566),(823,3088753),(824,202868485791800),(825,1139540462862180509),(827,1670905838619754552),(828,3416435),(829,3449203),(834,14832722120),(836,113812742398087),(839,76171477306278366437540040),(840,990912328303329419),(843,76473745654671269990637742),(844,69822329082286605218234503),(846,1715923140913807430),(847,1121523315976560841),(850,76171477315285565692346578),(851,1139547611097432269),(852,176477924745242),(853,1085497268340605101),(854,986403780672577675),(855,1288081176313192473),(856,3468343710914586075162),(860,1117012568180719711),(878,111611974099082),(893,69823509818040105039192202),(908,1044962122311319758),(909,136905372827879),(911,819735405792378934),(913,837749804301860922),(915,981897980679020598),(917,927821796849270862),(919,963869287847886934),(921,981864992377716826),(923,74962367014719950362837190),(925,1914091971288039519),(927,810746350761476242),(929,1121529362820792522),(931,8929215044004330766538),(933,1135006073687965820),(935,1135039612953878729),(937,1139531665762771132),(941,1139539913106604205),(992,119861130412127),(1035,13429788191944845393964),(1036,3383655),(1037,3383583),(1038,2629919),(1039,252231818856939542),(1040,1058470171139195019),(1041,10738704537),(1042,132505983885488),(1043,113261912399926),(1044,1288079525166702614),(1045,783720354011013254),(1046,199569950908472),(1047,3449209),(1048,3088705),(1049,1094503917638443206),(1050,3383599),(1051,1693419988130340967),(1052,27717009502),(1053,3088695),(1054,9150404751430072582169),(1055,1878064824006098994),(1056,4464634545523806453830),(1057,3383611),(1058,1441222253865295901),(1059,3481959),(1060,1094503917571096746),(1061,4722911482203815600222),(1062,21542330410),(1063,4722659247634904334374),(1064,1058466873409683663),(1065,9335169527061300281544),(1066,127008023109834),(1067,9150666051479267770566),(1068,1634877041063854184),(1070,13892804747),(1071,120960977592459),(1072,3547423),(1073,9003105606939157643476),(1074,227056332267567),(1075,28723642462),(1076,2482463),(1077,8855139778499468304443),(1078,792347517355773034457530327096),(1079,8670739917045080899614),(1080,166033168457775),(1081,1761484),(1082,1288081176581857311),(1083,166033436925999),(1084,11142671185719375781918),(1085,11437526296992653131814),(1086,11806492736650255753272),(1087,1135043461982617785),(1088,4612231016111888195640),(1089,1288081174165708825),(1090,837771247731761298),(1091,139104596893867),(1092,2629947),(1093,38688024574646132826062890),(1094,121504357105728),(1095,139104396075240),(1096,1139547611231568050),(1097,176477924745238),(1098,9335137995815588044974),(1099,963850593868234838),(1100,3121523),(1101,2744623),(1102,3449143),(1103,3121473),(1104,38690238458685343916367901),(1105,119861130018911),(1106,316949224343168704206558650393),(1107,73148683047312037466726602),(1108,2842939),(1109,3416379),(1110,2580767),(1111,316950432973840415854866948125),(1112,1134987379708313724),(1113,80273610948672),(1114,11806492703664504242205),(1115,4612231017758336704537),(1116,28186771550),(1117,11584825526706189361181),(1118,16979853465),(1119,16980353224),(1120,1139531116141191322),(1121,16980336800),(1122,3481903),(1123,21542330406),(1124,309517654766519280688571850778),(1125,117661569892447),(1126,981897978665754648),(1127,1139547061408858332),(1128,3383607),(1129,4722929484504475590712),(1130,2629943),(1131,4722659247084544401430),(1132,777500098112323837167787278395),(1133,2810167),(1134,3449175),(1135,2810143),(1136,423386198426509337),(1137,3383639),(1138,8486488679886425268424),(1139,3468240117676453912598),(1140,114852675792881974466011165),(1141,29058523174),(1142,23018725414),(1143,1117010367546572857),(1144,139103053766856),(1145,3416445),(1146,716152614697943104),(1147,10670833718),(1148,1139547611231699122),(1149,1094504467595583658),(1150,576496490458243110),(1151,28413114460223453268590618),(1152,16644055165),(1153,136350046101534),(1154,9298280537558256320614),(1155,127008023109774),(1156,1117010363989803073),(1157,16644055153),(1158,284757342343890301185591689242),(1159,9187528005075795230806),(1160,1085494517078286505),(1161,1139544862318239944),(1162,576512433712496696),(1163,963865988372881454),(1164,932353986195079302),(1166,20771641885508748347590385332159676450),(1167,1288081174434144285),(1168,927837191353917486),(1169,990912328639307915),(1170,1134992872366907451),(1171,70375052943420),(1172,120960977158219),(1173,8486340029205837258813),(1174,8929061886975671803965),(1175,9297942725251046023214),(1176,1117012564959494239),(1177,1117005967889727583),(1178,1117010365936238687),(1179,123615100291544634567647238),(1180,8929278060856559296542),(1181,423364206046470166),(1182,132506722082989),(1183,16174620839),(1184,8486340030308973068315),(1185,4722929468561154195482),(1186,70375052664854),(1187,16174882992),(1188,3481969),(1189,1139541013624946888),(1190,3383659),(1191,37783396492999086157127754),(1192,127007485706375),(1193,2596457948433337581042625440620570),(1194,3800457156886654279727),(1195,170982648586296),(1196,175928236318776),(1197,3383667),(1198,16174678125),(1199,101716705263788),(1200,1053959974374162527),(1201,1715941831134904376),(1202,38690238436154699650924600),(1203,8486484158686758821927),(1204,3121515),(1205,35063091961346402097225750),(1206,1639378441600868396),(1207,963883581632667694),(1208,1080981572138434655),(1209,13909421561056567590972),(1210,316950433453554850310979813432),(1211,1855553419583389752),(1212,4722659249834732961818),(1213,28714386558320192837099546),(1214,34760565182895530648657958),(1215,1094495670428213395),(1216,56220437682920204058239037),(1217,954876934214959264),(1218,13872528070710057934904),(1219,9298275992726473170974),(1220,3088755),(1221,1360145915297783846),(1222,16175136877),(1223,226507985788988),(1224,1441222257891876893),(1225,576496490458243114),(1227,14020628948305098670140),(1228,13651153631026661179442),(1229,571996609764141094017264181270),(1231,2973999),(1232,1364623676401860634),(1233,1441222257891876923),(1234,819754099772031030),(1235,1116976274834137143),(1236,1044962120431968431),(1237,9150422825756194070571),(1238,76473598058191879439654968),(1239,31435871654542306642804758),(1240,3121467),(1241,833265998635532440),(1242,129207784136843),(1243,14020592919508079771708),(1244,1058466322848465038),(1245,129207784038539),(1246,309521584070567438007828676663),(1247,1441222257623441463),(1248,13872496541113814605880),(1249,1139543212648317098),(1250,9335169526511208865992),(1251,139104060407925),(1252,139102985822269),(1253,1139544862318485724),(1254,284754923422195783419971215386),(1255,711635265403674654),(1256,1139531116342493384),(1257,118211393175753),(1258,136355885498548),(1259,28714386562823242708623382),(1260,34760565381055563587575855),(1261,990912328639144083),(1262,3481963),(1264,139104060407989),(1265,11585073225236054728730),(1266,1634839654044090394),(1267,32644945066126123295129626),(1268,1139539913509396685),(1269,3416427),(1270,2974007),(1271,127007486189710),(1272,1950091627960090666),(1273,132506990731465),(1274,14832853192),(1275,1139545411738575036),(1276,113813010784415),(1278,9298086821201158496334),(1279,100067437764751),(1280,1058466323049865370),(1282,114852675792884724251983932),(1283,981902376712265752),(1284,968389382498779286),(1285,120960976576539),(1286,940872212958198064136441004061),(1288,14228750535),(1289,117661570228358),(1290,7637843847213575487627),(1291,1116927895785627673),(1292,120410281820243),(1293,576529478088925243),(1294,702630265642000443),(1295,20106703344301110340738612848971055138),(1296,132506990272655),(1297,1094498968963555482),(1298,1094495120404332698),(1299,3449191),(1300,120410282213530),(1301,129207314800838),(1302,4722789871818260430874),(1303,139104597270716),(1304,1950088878576943126),(1305,129207314825421),(1306,986406529988247702),(1307,1288077324264357913),(1308,113813010899103),(1309,1094498968359362743),(1310,37782400143609433833070618),(1311,576527280542302264),(1312,4722929499351238295608),(1313,120410617741466),(1314,1745056),(1315,38689574254288856049926223),(1316,8634116677871190270156),(1317,8634067138824709456076),(1318,1441220604597829661),(1319,544999330948808760),(1320,1135039612953886941),(1321,13356005721448725102666),(1322,136905372786864),(1323,1441222257623441433),(1324,9150575970139932000415),(1325,10551960980964509982742),(1326,1040449725517127830),(1327,932353986195153054),(1328,139104396075113),(1329,1139539913509298381),(1330,134156727762995),(1331,4243174525351787487257),(1332,3468379737511575150618),(1333,1085494518957400233),(1334,127008761307271),(1335,111838699131638170830815314),(1336,4722789871266356781078),(1337,27918336094),(1338,139104597409992),(1339,25569525854),(1340,4722929496601989464156),(1341,15200693646216236204092),(1342,1053962173465329862),(1343,8707921672962785788108),(1344,4722789854223926706202),(1345,11843386224800560807996),(1346,1035945575932575944),(1347,8486466158039729242251),(1348,579425459663930110101102878920),(1349,76473561182725833756418252),(1350,3514711),(1351,9335151511563212128460),(1352,139104530301141),(1353,70730646931632093518201032),(1354,4722789853673566847002),(1355,309517654766505787482681237533),(1356,990912328638931103),(1357,851278747542053002),(1358,4722789852024635015190),(1359,38690090763120168722120729),(1360,97318457401512),(1361,13208413754460270772294),(1362,13893189767),(1363,1058472370632253645),(1364,8671005660219757420744),(1365,119861130453138),(1366,1121523315976364201),(1367,1121529913046130869),(1368,70375052943416),(1369,70126220951341723301773511),(1370,8560329705974331457736),(1371,1040455772629418119),(1372,129758144512075),(1373,599233709292125307270466224332),(1374,544999330948808729),(1375,16309305557),(1376,9298276039463033012434),(1377,1441222253865263129),(1378,1040449725516660871),(1379,13356465095208189386826),(1380,133604757094499),(1381,282281160218219458583758716934),(1382,133606435250389),(1383,76171292834334579537576138),(1384,76171182131347190535807180),(1385,76473745650166570851860680),(1386,103674724075318043650564152),(1387,284758853980834212433132970063),(1388,31133308234819159015505942),(1389,1139545411738632373),(1390,9335169527061367455956),(1391,968389378673074311),(1392,1062978719844114637),(1393,940873120095347694268727517276),(1394,1085494518957662409),(1395,132506990485703),(1396,76171477315286115515269330),(1397,1094504467595583690),(1398,1139544311555875029),(1399,1139544311555596466),(1400,990912328638914717),(1401,1085496717980950733),(1402,1040449725516931207),(1403,1058466873409224843),(1404,8670987649120252543115),(1405,1058470172011749515),(1406,127008761258150),(1407,1288081176313389087),(1408,73450951463264434129682638),(1409,139104396075209),(1410,1094498968963268755),(1411,1090000317138518221),(1412,1135039612953657545),(1413,1094503917638443209),(1414,9335169527061703000269),(1415,132506990272683),(1416,1657454963591094376),(1417,65894353330339971014951115),(1418,113813010899115),(1419,9335174031210750632136),(1420,1139544862049927341),(1421,819754100241686674),(1422,10551960978765486702617),(1423,130306826453197),(1424,1914087023150121030),(1425,1139544862318100653),(1426,76473745663681218024734920),(1427,76473745663681217957617864),(1428,1044962122311327951),(1429,126458200187082),(1430,129207314849999),(1431,851275998628765834),(1432,1040451924875927757),(1433,1058462474557808840),(1434,8670987639222433071242),(1435,986399382491603098),(1436,8929282598548832698575),(1437,129207784562827),(1438,127007486197961),(1439,120960977551507),(1440,114852675792889122835365948),(1441,93696068076206599713513494),(1442,1094490721619607699),(1443,129206508961931),(1444,1121529913046393045),(1445,1135039612953886923),(1446,9187564043225576104141),(1447,9298280541963685626060),(1448,139104060276936),(1449,139104396075212),(1450,8634058129426230116553),(1451,1053962174002225353),(1452,133604757094517),(1453,133055538421906),(1454,1117024664487215302),(1455,1139544860908757149),(1456,1121530463137489065),(1457,12618090912057635037206),(1458,12618090912057635037254),(1459,4612231017208580898872),(1460,136905372819688),(1461,1044962122311000233),(1462,4612231017208580890649),(1463,38690090808164962095530022),(1464,139102986313901),(1466,8966176092743230144716),(1467,1121529913046163637),(1468,29058523178),(1469,94905289007702009469853725),(1470,157236269932573),(1471,1040448076048335047),(1472,5829873757557658968094),(1473,1139531116342476954),(1474,76171477306278366437540043),(1475,97317249196170),(1476,13651113095330338922551),(1477,1040445326866563230),(1478,544999332962074680),(1479,3800457156886587105305),(1480,238047421874214),(1481,4612167955818681425967),(1483,98416425255046),(1484,8966135548799832473746),(1485,8486470663288824971398),(1486,1094498968963571890),(1487,1094498968963571893),(1488,16616688737389691836617105506075492358),(1489,73450582456316567458594962),(1490,8523413684433464967302),(1491,71947061667895796566174990947026485266),(1492,968391031765778567),(1493,127007485845639),(1494,1364650067902414890),(1495,127007083511974),(1496,1040455773166624934),(1497,69823804979453883109982342),(1498,13651113095330943262802),(1499,13651113095329265180727),(1500,129206173646957),(1501,129204025663563),(1502,11437499272096421175334),(1503,1445686270402904102),(1504,8855139785649448001595),(1505,309513724207903388367862308886),(1506,127008760782983),(1507,8523382168583801094294),(1508,1139547610761994460),(1509,581900130410785320858819879050),(1510,623994323982922527991430635585),(1511,73148092724475682144600210),(1512,176478797389871),(1513,576496490189807658),(1514,4722659249834732961834),(1515,1121528813870399654),(1516,50183407757630316922675749002483720234),(1517,3505273222910215241753),(1519,981834200615673881),(1520,127007486189734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8942678293041d 0x13a42c2858706ae 0xc6c55f82b68637 0x150c292852300ea) (w 0x63c28484fa856f 0xc842b8827502aa 0x2ddc26583f505e2 0x1d415b82e7052e)) (q (w 0x9d655f85250a46 0xb9e265835909a1 0x1c443d38a3d101d 0x250c3e8431b8f22) (w 0x1e121bec59d06f6 0x165454a43cf86f6 0xc6c1e7837d0f5a 0x1bec4658423018e))) (q (q (w 0x5e416884950626 0x7dc0a281b3154a 0xa5c1078159032a 0xf5418b431b80ea) (w 0x140d78b3b174a 0x1394259831b06fb 0x55c175835d06b2 0x1d41738297041e)) (q (w 0x141c24a84b28637 0x6cc1ea81df03d2 0x132419b833b10c6 0x55c0ac85710636) (w 0xb9c14b820f110a 0x1d415b827505d6 0x9d655f85250a46 0x28a214bc09d0799)))) (q (q (q (w 0x324378431b866e 0x132a216c7910e22 0x1674407442f89ce 0x1f2c2aa87fa893b) (w 0x13ec17788628943 0x1041bc84c90846 0x27c42c844b3808a 0x1842287c2a9099f)) (q (w 0x1c8a2aac00d0012 0x18a6007800d0012 0x176a391c37b0e09 0x216e0078009001a) (w 0xaec21589631409 0x25ce4b985649237 0x22ca391c7230e21 0xdec3cd4995801e))) (q (q (w 0x240068994933b 0x14942c0887e932b 0x12c02888b290ff 0x277e57e83168097) (w 0x1e724f8c46b0929 0x123a4fdc7a305ea 0xedc1d24a0388d6 0x15664fb8558941f)) (q (w 0x20324fbcb190b09 0x132a514c7cf06f6 0x12251ec1a709d6 0x15642ab404986c2) (w 0x15661e787908aaf 0x1f2282c4e30a09 0x17e41a3407d811a 0xe4c178408d884a))))) (q (q (q (q (w 0xe4e1ac8872868f 0x161a4fec9fd0f99 0xfc5124b198a86 0xca4192830896e7) (w 0xc961ae84f68613 0x1f0a194c37b0da1 0xc942c44b9586f6 0x2efc16b43258b0e)) (q (w 0x2f760e3885a977f 0x2f8e1a180e70845 0x232a5f2c4990a01 0x2b6c4e54be787ba) (w 0x160c2814adb89c6 0x2fa635386628b07 0x198a5f5c4e30b0d 0x244e257856b1226))) (q (q (w 0x140c5f6c4ef0cc5 0xc9c20949139226 0x2fc6074842097df 0x2aaa329c6530901) (w 0xd64292807507c2 0xc8425b4aab898a 0xb5a0c9c56f0326 0x67c25f456f909a)) (q (w 0x2c2e1908b0a909b 0x28fc12f83e90d69 0x114c2ed820b0dfe 0x27a457587090676) (w 0x1c54560859909d2 0x14ac291852d159a 0x2c59a4bf388d6 0x2fd60b98171041e)))) (q (q (q (w 0x14ac2a381b110b6 0x176a5fbc46b0a46 0x12ce03a851f0966 0x19421bec37d0bb5) (w 0xdf400583a1006e 0x216c0b981710dfa 0xe0425985250a8e 0x1c1c23582e717ee)) (q (w 0x13a438b859509da 0x2b34178833315d6 0x12cc29240378e22 0xdc247437d8a46) (w 0x2bac274837d0ad6 0x2b3417885d50666 0xc4418682f308d6 0xccc5a240378606))) (q (q (w 0x71c0d58aeb0bb6 0xde1818311006e 0xd0417883990bb5 0x11ac01b84d105ce) (w 0x123a01bc3030622 0x2fdc42d837d895a 0xb9c1998aeb09da 0x148c2a2854705e2)) (q (w 0xc0c188846b006e 0x10ac34e8578806f 0x1c2445181110db2 0xe0438383a100e6) (w 0x12ce59d85da8733 0x14b42ae822f0731 0x12cc1d0806910c6 0xd8427487171582)))))) (q (q (q (q (q (w 0x2bac2cc84d306ba 0xbbc2ea83330e22 0x4421b0c71508d6 0x123a1ccc6d90542) (w 0x6c442d84a917ea 0x2bac2688acf038e 0x44436c44b388d6 0x13ec45781d1039e)) (q (w 0xbc2276c71709a6 0xc0c01b8361157e 0xbcc235830d0622 0x10045f98344806f) (w 0x1c221b0c0370e0a 0xc5c3888361178e 0x5c42478afd0952 0xdc235885b0366))) (q (q (w 0xbbc5604361808a 0x2f1c58083450b16 0x69c21d831f062e 0x1b41b081550386) (w 0x1d4103820b00e2 0x131c01b846b000e 0x72442d4361808a 0x1946254858b0a0e)) (q (w 0x1a760aa82cd0365 0x152c1078651096e 0xbbc37d8ac110c6 0x2ad42638b01068a) (w 0xd842ed830b0626 0x19462358037008a 0x31c14381111701 0x70c5398a951156)))) (q (q (q (w 0x164c34e885b038a 0xf0c2a4820f0e2e 0x10e41ca85230a9a 0x232c328833705e2) (w 0xd842ed83130616 0x1c5401b846b0e02 0x7160fb8045032a 0x11ac19b8a2305e1)) (q (w 0x1bec2c58ac086c3 0xd84580834505de 0xa4c106829d0616 0x131c01b846b038a) (w 0x1c1d241c5808a 0xe7c2ed420d862e 0xcdc10642938626 0xe842ed429d85e2))) (q (q (w 0xa74175830b14fe 0x71429585810526 0xdc23584c7008a 0xe841a185da838b) (w 0x762328cb1306c3 0x1bf4191836b1136 0x8a4275885b02e2 0x1944291852b1582)) (q (w 0xc2c57e88cb02ba 0x1c1417982ed060e 0x71417384cb006e 0x2f1c18b469d88d6) (w 0x1bee003807100da 0x2ad40aa842f096d 0x1bec2ed831302ea 0xe54291854d0a92))))) (q (q (q (q (w 0x160426580370686 0x714173869d05e2 0x10ac1cc46fb88d6 0x20e434d85790af6) (w 0x1c5c29683c30b26 0xc5c1c88aed0a46 0x114c00280390086 0x10e437d8709068a)) (q (w 0xb9c269869d05e2 0x1c1423581c50996 0x12ca0e2c715006e 0xe4457685230a9a) (w 0xe4623582ef0b02 0x13a41ccc3d51581 0x1418b839105e2 0x11ac0e28aeb006e))) (q (q (w 0xe444a58ac08787 0x2bac23583130526 0x13a45604391838a 0x2b3423582f1041a) (w 0x2bac01b83c30722 0x15240ba43c3838a 0xbbc1ca85230a9a 0x2bcc1bd871082eb)) (q (w 0x1c1418b817505e2 0x134457581c7006e 0x5d61e1846b038a 0x5d451280410721) (w 0x11ac0e284d10786 0xdec284871082eb 0x5d618e8174838b 0xb9c57584ad17b9)))) (q (q (q (w 0xc74178829d156a 0x151401b846b0526 0x6ca18bc1750a8e 0x123c01281710362) (w 0x5d4235885b095a 0x9410585da8723 0x69c2b5848f0876 0xbc4173839102aa)) (q (w 0x14ac0ba85470a8a 0xc5e18b831d08d6 0xe46292820304e9 0x2b3414e43c388d6) (w 0x1d410782cd166a 0xa7623585230a4a 0xf0c14e820904e9 0xa4c03a85db0616))) (q (q (w 0x11ac18b85230a4a 0x23ea149c175006e 0x2ab442d84eb110e 0x150c15b85250406) (w 0x2aac291429d88d6 0x6ac26584d10686 0xc2e23581750526 0xb9c18585451421)) (q (w 0x80c556885b0356 0xc2e23581750526 0x83c0d882e71421 0x1423585450a8e) (w 0xc2c0ba82930016 0x5d4235830b04ea 0x216c0c581c48363 0x19420e2c705038e))))))) (q (q (q (q (q (q (w 0x134417382f1060e 0x14ac1498005006e 0xc2e23581b10b02 0x11457580370389) (w 0x6ac42d84ad091e 0x14942a382930616 0xde23581750362 0x5d627284a705e1)) (q (w 0x5d425b82eb159d 0x16042a381b18a96 0x2e9442d82030a4a 0x1140d781ab15d6) (w 0x11ac24a818d000a 0x176a0d5c0371066 0x14940d9807502f2 0x7162a38b770a46))) (q (q (w 0x8142ed81790365 0xa4e291852500ea 0x714149854d0361 0x6340e384c710b6) (w 0xdc419846b092a 0xb1c0d941b18356 0x2e4434a430b82ee 0xc5e381825b0aca)) (q (w 0x57441984970dfa 0x1c5c2c9852d032a 0x152c18586ff0e2a 0x6ac0ac81c50526) (w 0xf0e2358037092a 0x109c36c81370219 0x12ce20a840f01aa 0x18fc328c82f0ac5)))) (q (q (q (w 0x228c45286b50966 0xe7c03987090e0e 0x5e443785db06c2 0xc2c37f83c303a6) (w 0x2b0438b83810b26 0x153411782310a96 0x71414987150a5a 0x125c235849502b2)) (q (w 0xc8c0d580371066 0x176a0e2c1b115d6 0x8c603a822f8d32 0x14942c0856b0ab9) (w 0x15cc0d481ab0462 0x12540c681c510b6 0x8c601b883308d6 0x8bc003820b1749))) (q (q (w 0x109c2c5422f892a 0x16644338643081e 0x6c457583230e22 0x228c38a83810386) (w 0x8c438b8543073e 0x14ac1d087090a4a 0x6a40d581a7045e 0x12540c681c510b6)) (q (w 0xa4e01b883308d6 0x176c0bd83170dfd 0x141c38882930b32 0x8c438b85430e2a) (w 0x8bc292852b0a5a 0x7040d381a90dfa 0x6ac0d881c510b6 0x6340ae8497032a))))) (q (q (q (q (w 0xdc419846b092a 0xa742718b5c834f 0x11ac0d384cb006e 0x5dc164820e8353) (w 0x125c33441ab82b2 0xdc24a815d1066 0x11ac0d384cb09a6 0x157429281ab0dfa)) (q (w 0x12540c684b705da 0x1c442ca80371066 0xb9c27d81590e2e 0x11ac0d384cb0352) (w 0xbc42a282748363 0xb9c01b88330956 0x13b20e2c46b034e 0x824380822f0086))) (q (q (w 0xeec0158709038a 0x148c0d58707072a 0x151421c85811692 0x5640d884ab05e2) (w 0x20cc38884fb0b2a 0xb9c2658037092a 0x11ac0d384d10646 0x5d20d4c1a90e2e)) (q (w 0xdc41981a9159a 0x6a623581a70996 0x5d442d82070b01 0x20cc24a818d085e) (w 0x11ac0d384cb006e 0x151439b41ab8352 0x12ac17841b185da 0x216c27581b11582)))) (q (q (q (w 0x63403a82070a46 0x132c01b8833092a 0x6a423581a705ce 0x13ac2ae41a98356) (w 0x152c27d41b190b6 0xbc425581b102b2 0x6ac0d485250b02 0x6340d384cb05ce)) (q (w 0x11ac01b8833092a 0x69e06a8a2c806f 0x8a428f80750425 0x6ae44c857a8353) (w 0x14220d8c0370e25 0xb3c38041c58962 0x13a42c54207858e 0x8be21b845e8413))) (q (q (w 0x28aa118c5fb08bd 0x154c17842938606 0x1c9c2fd8770853b 0xaa18bc36508ae) (w 0xf5c037402b878a 0xe601c86dc80df 0x1cfa1b0c5971345 0x164c5a043bb801e)) (q (w 0x10be2ca8a048787 0x2d8a14bc459052d 0x116c08e44b388a2 0x147e22a887489db) (w 0x2bfa2a6c4530ca9 0x16645f2455388b2 0x19a617789828cab 0x254a29fc4790a7d)))))) (q (q (q (q (q (w 0x166442546998b2a 0x1b762c98a408d3b 0x239217bc45705ed 0x164c45046fb85d6) (w 0x212e2cb89648e7f 0x243226dc47709b5 0x114447f485b88a6 0x21d623a891c90df)) (q (w 0x5a2443c45514cd 0x11d450f41698276 0x226e22c88e09133 0x246a185c30b0499) (w 0x115c56c48a18b3a 0x1d0e1f88742914b 0x2b52202c59b0809 0x166c52b48af8b36))) (q (q (w 0x174002805e91c3 0x17e2288b6480bb 0x250a228c59915c5 0x167456148e58b2e) (w 0x24362298a4691ff 0x286a311c4570c45 0x165c287491b8b2e 0x247622b8ad68a1f)) (q (w 0x249a195c59d0655 0x15742924943854e 0x6c56f494b8b02 0x1400380f892a7) (w 0x20cc2358ab292cb 0x268e23184829307 0x1212502c33d06e5 0xbd4400448585ea)))) (q (q (q (w 0x23cc2174a1b8fa2 0x123c57e84b6943f 0x200424c8814945b 0x132402281b29483) (w 0x17440b64a478996 0x128e32d84a294af 0xf0a182c0530609 0xb9c27d465b8566)) (q (w 0xb142c44a678996 0x3400786169557 0x277c24a4ab38012 0x1f7429787e093bf) (w 0x2b0e19e8aa4956b 0x141a56ac4f10a0d 0xe242894ad789c6 0x13c42ab8b2295b3))) (q (q (w 0x2b8e224887295bf 0x202c576c37b0f99 0x2c4e1bd87d095ff 0x24006800f0291) (w 0x2d0600781429647 0x2d16407852f1015 0x2bb6589852f15d9 0x2c4e37a842b0fd9)) (q (w 0x68a5a4c42b1729 0xcc433141a38372 0x7860f0837296c7 0x148a5b2c4990ac9) (w 0xec2ed4b778736 0xf9c1fd80ba9703 0x6e00d8b80972b 0xf0a52bc5c714ad))))) (q (q (q (q (w 0x15ea5c0c59314ee 0xdc387495d92ba 0x7fc11e4bc78e26 0x6ae0d5851497bb) (w 0x2fce13682711645 0x165c15481ff0355 0x1040228a248357 0x13340ca85a897eb)) (q (w 0xacc06a80a70d9e 0x17b436882cb0d7e 0x1ad451c86bb10aa 0xd7422486b308aa) (w 0x281c1f288730d0a 0x16a621386c9119a 0x1af433a816711d5 0x126426a82cf0a02))) (q (q (w 0x15c52886bb0da2 0x1ad42c985730d9a 0x1b1451586cf08b2 0x1afa475c6c708ae) (w 0x15fc5fbc2b30596 0x1b025fcc4d50b26 0x183c2c98bf705b6 0x2fde2138bf90d46)) (q (w 0x115436385fb0d91 0x2fdc35a4bf988b2 0x29245034bf797f2 0x2fdc35984370892) (w 0xd5c4394bf78d9e 0x1b525fdc85517f3 0x1d3c3688bf707ee 0xbc436b83031456)))) (q (q (q (w 0x281c2188433086a 0x23ac36a4bf797f6 0x2fdc331831d0642 0x1b5c219843105e2) (w 0x105c1b748eb886a 0x10cc43988ea97ef 0x23ac1f38a0691d7 0x22fa2d4c8eb0b52)) (q (w 0x16a436b8bfb87ca 0x1b1a2d4c8eb140e 0x233436284570bf6 0x227c1e145a98b52) (w 0x231c16b489f85b6 0x3c0048144918f 0x1f1c0b3876e91d7 0x2ff62f38876940f))) (q (q (w 0x1ba25ffc8c510ed 0x47428f8c018192 0x67c5d688769807 0x267e4cf81d8975b) (w 0x15c2602c4a50875 0x67c4f34c078a86 0x300606d8c0093cf 0x302604e80890d8d)) (q (w 0x1de24d7c167135d 0x1b62605c769033e 0x1c12606c0d501b6 0x1e1a382c45308aa) (w 0x303e35f87010116 0x302435e808b0ee1 0x75c434851e9823 0x155600785549827)))))))) (q (q (q (q (q (q (q (w 0x305626983230981 0x164260bcbfd0b21 0x30660b38b919722 0x306e3bf81670ffd) (w 0x1a1260ec39b1469 0xe6c2108a250642 0x1ac622d86b0944b 0x2c7260fc59505f1)) (q (w 0x19c432a4b1d8192 0x308612c82d88ce3 0x6920fec1fd0481 0x6961438289005e) (w 0x42e085835f0219 0x2eda056c0ad0b81 0x59c3fc435f8712 0x17060ec88770ef2))) (q (q (w 0x2a0e23485971505 0x2032469c59711a5 0x21325dbc59d0b36 0x96c5584c2389aa) (w 0x16b60ac85ac984b 0x147a508ca1106dd 0xad415c4c2790c2 0x30a630283608573)) (q (w 0x5ba55bc179156d 0x2ef400a81a50296 0x210c4688bdd03fe 0x97412a85a68297) (w 0x1f7455a8b8882df 0x258e4b1857a834b 0x2cfa5c4c9dd097d 0x5644a54c2b867a)))) (q (q (q (w 0x1540278896985b 0x30c64778468985f 0x15c2619c0d90b3d 0x232c4694c35894a) (w 0x30e61b988ca986f 0x2f56154859717a9 0x28121bec17106f9 0x246c46588a303da)) (q (w 0x308261dc7d90f3a 0x3243734c3d8706 0x1f6c4878508987f 0x2e2460f4c4188f6) (w 0x12241ba4c4389aa 0x1642623c509188b 0x11444b45bb8b76 0xe840f6837312a2))) (q (q (w 0x23ba624c8cb1146 0x234c3ed824f186a 0x6543ce8c491886 0x310e25c846d08c2) (w 0x117a625c1df1881 0x310c2934c4d826e 0x310e3c38c3b0a4a 0xe9421184271095)) (q (w 0x6d400580450082 0x1604295894b02b2 0x6d63c382a90ae6 0x135425f89690af5) (w 0x77c0f68c470fb6 0x118423688d31196 0xaa42cb88ef036a 0x14b425c81950f3a))))) (q (q (q (q (w 0x6d63c38c3b1886 0x20e434d81df12b9 0x2d3a4aec2a90b2e 0x257446588a30df6) (w 0xc8c58a495d8ae6 0x253441c84c11196 0x1f6c26a857b0d36 0x654154859712ba)) (q (w 0x3124564495d8972 0x1a6c4a68839097e 0x257462584d50af6 0xaa42cb81b50a8a) (w 0x1e1c61d81950f3a 0x1e720dacc430a5a 0x2c3c3ed495d9862 0x118c25f84d309aa))) (q (q (w 0xaa414385fd13ba 0x7742474969832a 0x243e3eb890f1882 0x2cfc09b804101f1) (w 0x228c191845f0846 0x10bc28784c1084e 0x1a6c2fe89dd09aa 0x65415482871086)) (q (w 0x25a448740418f0e 0x3084363895d0082 0x7fc14388430c0a 0x12e40da87dd08e2) (w 0x165c3b881951876 0x1063c3879d0552 0x28842f68ae706e9 0x2a141768a10836b)))) (q (q (q (w 0x1a8c30784688a1f 0x134c292852d0af6 0xaa42cb88fb08d6 0x6d4262850e8bfb) (w 0x232c48a490f954e 0x165c154890f12bb 0x29da4b4c5fd0a4a 0x134c19e857b1146)) (q (w 0x165c48781b509a2 0x165c154895d0552 0x6d62fe89690a5a 0x225a2fecc2d14cd) (w 0x30bc61c490f80aa 0x232c451833d0742 0x134c4b98b5912bb 0x232c451833d099a))) (q (q (w 0x11ac3eb849911a6 0x23bc0da87db0bfa 0xaa42cb85730fbe 0xccc26641b58f3a) (w 0x234a4b4c4e50bfb 0x1b1a4aec52712ba 0x2aa253bc25907f6 0x25742a28c3707ee)) (q (w 0x20e22a2c7d914ee 0x15ec34f869b1196 0xb9c2c0852d05e2 0x23ec23584d304ea) (w 0x165c3b881b50a8a 0x6d63ec879d0552 0x52a2a2c5f71779 0xbc2d185d30bb2)))))) (q (q (q (q (q (w 0xa1c14480150126 0x2344421823b17ba 0x1cb43d8897703fe 0x13320a5c2a90b2e) (w 0x1a8a2e9c4e5066e 0x15ec0d5847d0a8a 0x1f7c4778ab512e6 0x1e7415485970ae6)) (q (w 0xa220d5c7710fba 0x210c41c8bdd022a 0x7fc154859711a2 0xaa42cb89770fba) (w 0x232c19e88a2822b 0x9641fa86c68a8b 0x132c26981ab022a 0x1dc43eb846f05ce))) (q (q (w 0x1e720d5c7070f3a 0x1dc43ee87070296 0x176653b88ee8297 0x1e740d5847b0296) (w 0x74c0da87710fb2 0x140c5108c448297 0x6d648f86e68357 0x243a48fc4d30e35)) (q (w 0xc745958375067e 0xe84487c6fb05e2 0x232c451852b0b02 0x165c48a84b908da) (w 0x1e743b885d90552 0x108c42e8896922b 0x10cc198895d954a 0x25ce1ca83a105e2)))) (q (q (q (w 0x14ac29689b70355 0x181c47989730a4e 0x165c2b9874f05b2 0x258e29689628357) (w 0x10bc191842712b9 0x181c4a688f314a6 0x11841d082d90c0a 0x258c2cb85250a4e)) (q (w 0x228c0d587db09aa 0xaa42cb88d31196 0x1dc448a85d90972 0x4520a5c14b0f3a) (w 0x1dc4383879d0bb2 0x6ae5b387dc822b 0x1e1c020814b0229 0x45640d851e8083))) (q (q (w 0x52e1548597131e 0x17fe2ff85af0a3d 0x2a0248ac0db0512 0x1c1c3e988a301b6) (w 0x14ac2c083a492bb 0x1061688040874b 0x12ee2bf84bb0825 0x18ba4b1cc270b21)) (q (w 0x3244bc462f85de 0x28024bbc6e712e7 0x2642cf497981ca 0x30845e18892931f) (w 0x165c3b886c71822 0x4dc4bb48938552 0x165c02081f71126 0x1e1c383879d0552))))) (q (q (q (q (w 0x26de1fd88ee92ef 0xa24421860505b2 0x257411786e70192 0xaa42cb804103ee) (w 0x25dc3c387070f3a 0x1040fb87871126 0x10616887070f3a 0x1f82282c4a90a09)) (q (w 0x3092449c041117a 0x324081495d8b36 0x45a4bbc6070b72 0x288616a86051036) (w 0x2a9e09082811539 0x3132449c1371125 0x12f43ec4ac98896 0x134c2308323098a))) (q (q (w 0x45e0638116898b 0x131629284c50b09 0x1f4c21181071185 0x1f7a58ac7071052) (w 0x131429685430ace 0x206c4a6882f162a 0x304461086050c12 0x1c1c3b886c704b2)) (q (w 0x2fb42e14b158542 0x166c2ce87df0fb6 0x2a9c61e4b15962a 0x1dc436382591822) (w 0x2f840f78374954f 0x25fc48783ff063a 0x166c55388cb1146 0x16242a185490fbe)))) (q (q (q (w 0x10438387e1162a 0x1e74449844b0f0e 0x293a0f7c0410fc2 0x14b42a187df11de) (w 0x1e1c0da8706921f 0x217407c41b59036 0x232c45183a10846 0x18144a684c5036a)) (q (w 0x1b9c15388ef05b2 0x7bc293879d0f0e 0x1f7c2cd80410fc2 0x1f84487879d07f6) (w 0x1b9c3ce82a70082 0xa220dac78703de 0x16c416a8a5b046e 0x1044322860f10c2))) (q (q (w 0xe0421a87d31146 0x3243ce82a70ee2 0x3092262c4270e0e 0x1f7c2cd84351146) (w 0x1dc426285270a86 0x1043f081b50f3a 0x6d63c381ef0dce 0x96406482a71441)) (q (w 0x1e7438386e70d8e 0x1e1c0f781b51822 0x15020dac7070ee2 0x25cc38343ad875a) (w 0xa9c3b887dd03fe 0xfec3ef44c58f3a 0x1b9c26286458b36 0x1e1c0da879d1126))))))) (q (q (q (q (q (q (w 0x8941148588921f 0xb644bd86a892e7 0x1aa6064879d11de 0x170c2c481cf0695) (w 0x1b9c26286a90a86 0x7dc38387e11126 0x19143c38041121e 0x1242c6434b8f3a)) (q (w 0x19c0ac82290222 0x854108800b00e2 0x4440e88048842b 0x2e64005807100ce) (w 0x16242c5851d0352 0xa9c37382150093 0x1e1c487834b0542 0x6a63ce80410fc2))) (q (q (w 0x7dc0ff81b50fb9 0x239a0dac7710f0e 0x1c1c60889d704b2 0x7ba10ac6c70ee2) (w 0x1b9c15087e10092 0x6a43ce8215054e 0x1263c38041036a 0x20a43e981170841)) (q (w 0x14b428b83810e0e 0x17bc2d786790b12 0x1243ee8bdd0bea 0x304412c82150542) (w 0x1dc43c381a90d8e 0x1c1c3ce80410fc2 0x24543e94049836a 0xb5208bc7070882)))) (q (q (q (w 0x228a0d4c79d136e 0x25dc0d441ef886a 0x109c38381170dce 0x6a622586e6822f) (w 0x45e3ce8117054e 0xa9c06482951639 0x45c363844b0dce 0x1e1c0da804903de)) (q (w 0x1e7402087e10ee2 0x181447040418e0e 0x45e2a185888093 0x1692020c2d10081) (w 0x16645b241b5855e 0x9d42698996842b 0x104169429591f6 0xd2e4108b34855f))) (q (q (w 0x262c3ec44c5867a 0x2e9455f8b7e8a2f 0x6aa2fac46b0baa 0x1f843ce87df11de) (w 0xaa42cb88c68357 0x2eac2fa464582ce 0x2bcc5ba41ab8356 0x67400145f588d6)) (q (w 0xa1c0b280650c9e 0x2ef45ee89e308ca 0x1ec43ee81a503fe 0x17d43e041a58e5a) (w 0x6943eb88d30356 0x1814468884312b6 0x12e4157864508d2 0x1e7415487df11de))))) (q (q (q (q (w 0x1dc402087570fc2 0x55c4a541ab8f0e 0xa1c0ae81f7145a 0x125c21d46a983aa) (w 0x299c26981550a02 0x1f6c354819511f6 0x25240d2846b0356 0x20d4468884312b6)) (q (w 0x1914302860b0fae 0x1d5c3b884b908d2 0x1f843ce82a90b2e 0x23bc3ef87870082) (w 0x251c1ae82f0834b 0x2f4423441ab8a0e 0x23bc0d287d90d53 0x1043f0879d0eae))) (q (q (w 0x29dc32241a58f0e 0x12945b446458fc2 0xaa42cb856e9043 0xa5623582949127) (w 0x53423285370a29 0x19400185a30c9e 0x2ef45ee816502be 0xa543ee89e303fe)) (q (w 0x224c0ca819d032e 0x2344421895b11e6 0x1ec423486050c0e 0x165c3b8872d0faa) (w 0x29dc3eb84b90552 0xa563f087710c8a 0xa543ec8a770d51 0x1d5c3b8879d034a)))) (q (q (q (w 0x6963c387e10082 0x8ea14ac46b0695 0x1f6212ec25d02be 0x35c619434b90ee) (w 0x14de0b385e281af 0x57c06bc0d70b49 0xab40ed82b102ca 0x16c42f38a95050e)) (q (w 0x24c4c745e38b22 0x143e37d850e8127 0x6740b2815f0b65 0x1bec33145b3832e) (w 0x1aa658386628c8b 0x198a267c19f099d 0x234e22f88938892 0x243e2d285c908c9))) (q (q (w 0x146228bc46b0a2d 0x11941d6c515075a 0x16942d385c90d0e 0xade23582b6922b) (w 0x59c32a85dd10f5 0x125c28087da8bbb 0x23ec24789c309a6 0x14cc28a497788d6)) (q (w 0x263e326814d08ca 0x83a4cbc19703a9 0x166c46349b780ea 0x213a553c16713af) (w 0x2a9c0b3859b04fe 0x138c2ee87da962b 0x172a2eec58b09a6 0x17743ec8b1d833e)))))) (q (q (q (q (q (w 0x2c5443d85f3118a 0xa8415386e70896 0x275a2eec167154e 0x1d5c3ef879d11de) (w 0x16cc2b745f38082 0x1cb43ea87b10be6 0x1f7c3ce88ef0b36 0x1e1c3b880410eae)) (q (w 0x263c4bb87dc8be7 0x6540ce81970b46 0x8f4144828700ca 0x2344421895b1292) (w 0x1f6416b86050c16 0x1f5c39687d50f62 0x57c0b2815d0bba 0x222a4bbc59b177e))) (q (q (w 0x166c2f98977033e 0x6943ef879d11de 0x1e1c3b880410eae 0x222e58582f08be7) (w 0x23bc2ee87d709d2 0x162c02087570fbe 0x1b9c22585890a92 0x17cc150879d054e)) (q (w 0x1e1c3b881ff0fba 0x166c4274977834a 0x56c416884c909f 0x213c0af85a50b92) (w 0x162c26989770fb2 0x1cb43ea81ff04fe 0x1f7c47785dd0b36 0xa843b880410eae)))) (q (q (q (w 0x1b9c22582a3054a 0x1e743c385f3054e 0x1974451415b834a 0x20b660887068bbb) (w 0x8f422f8133026e 0x1f7c225859b12ae 0xa9c373815b0ee2 0x1e1c3ce88ef0be6)) (q (w 0xef40d5415b834a 0xa9c0d481168357 0x17643b841a98542 0xadc3ec45d98f3a) (w 0x15bc2d988c68be7 0x1dc439687d50f62 0x67c2f987d68adf 0x2efc14385f382ce))) (q (q (w 0x181442187710ade 0x2984241456f85ae 0x145c3eb846d109f 0x13bc5ec451788c2) (w 0x23e428b85b30cc6 0x1cb43ea87b103ee 0x17cc11d45178fb6 0x210c40c8517050e)) (q (w 0xb54302883511a2 0x6a42ec856f0b3a 0x56c0d287710f0e 0x145e02087570f3a) (w 0x146429c84090719 0x193431584650a2a 0x65c2d18003122a 0xa1c032819f033a))))) (q (q (q (q (w 0x256c41c8bdd13c6 0x5940af88d11086 0xb5c5df860502ce 0x4cc469438d83fe) (w 0x14e615386e70813 0x67c3eb88210fb1 0x210c5de828702ce 0x1f6c16a860511a2)) (q (w 0x1f543d8838d0b3a 0x1d5c2af85730e5a 0x29dc29c877103fe 0x1e7415785170fba) (w 0x69402087710f0e 0x56e166804182b6 0x13320d2c2cf0e0d 0xb6a157c1c1039a))) (q (q (w 0x145e3ec838d97a2 0x15be02082cd0ead 0x8b6116822b0b0d 0x11322d9c4630a31) (w 0x176660381170642 0x2bba2f9c191111d 0x1936235862b8406 0x100439f85dd0dcd)) (q (w 0x1e7448d87868bbb 0xaa42cb89928e7f 0x231e0cf879d0f0e 0x1cfc3f048ef8fb2) (w 0x228c14a850e8e7f 0x10416785451196 0x145c39f856f03a6 0x1e1c3f082a90b2e)))) (q (q (q (w 0xd8214ac56f0f3a 0x1772287c6a30c1e 0x165c3e9889f084e 0x232c5968a108a2f) (w 0x145c58382cf0a8a 0x1e743c382a90082 0xa5439f87e10fba 0x1f842b788ef0fbe)) (q (w 0x206c61442958f0e 0x2abc0e3872e8a2f 0x11ac4248aeb155a 0x232c45186450e86) (w 0xa5439f82cf0a8a 0x231c3ab42958082 0x1f643f0878702b6 0x21946144295852a))) (q (q (w 0x1b9c56486c68adf 0xb6c16e82a704ce 0x4540d245dd8b36 0xa5402085dd0c0a) (w 0x4563c3879d0fbe 0x2c122eec51f0e0d 0x166c1c146a38416 0x1f621c1c79d0fbe)) (q (w 0x3134363472f90ca 0xb7415382670dce 0xe0c39fc59b05b6 0x1f7c08a87d3086a) (w 0x45614a879d0f0e 0x1043c382cf0bb9 0xa9c37343839036 0xe0e1c187d28bbb))))))))) (q (q (q (q (q (q (q (q (w 0x170c432c4e90cc5 0x1d5c39786a9086a 0xa543c38383059a 0x198a1c1c041022a) (w 0xa9c373844b0412 0x2f22354c2db0542 0x138c3318b69088e 0x1e1c354859d0fb6)) (q (w 0xa2a354c2950f3a 0x6940cf80db0bfe 0x1d5c3e987d90f0e 0x1c1a0d2c6a90082) (w 0x67c0d285391826 0x1e1c3e9815b0eae 0x181435487d90f3a 0x1d5a0d2c1150706))) (q (q (w 0x1e1c02082cd182e 0xe0c30286a90fb2 0x2fa43ed4383822a 0x69421a83830b3a) (w 0x45614a879d022a 0x1020d2c59b17c9 0x2b721c1c11507da 0xf0442884c90a36)) (q (w 0xd2c46585850a8a 0xb6c3028835059e 0xe0c21a858b0542 0x1043c3815b0eae) (w 0x4542c782950f3a 0x199430788e08697 0x14e64ea8a2e8783 0x1e1c2ffcbd10e7d)))) (q (q (q (w 0xe0c21a87df0f3a 0x138c3ec815b0eae 0x1772354c34b052a 0x1b1c16d88bd026e) (w 0x19c433a82670c1e 0x2cb45bf45dd8caa 0x17fc3ec84e91456 0x163c3c385dd0fae)) (q (w 0xd2c26987df022a 0x1f6c14a8383086a 0x56c3ab879d0d52 0xd2e16788ca82b7) (w 0x56e08a804102b6 0x170c2eec62f0cc5 0xe322ffc865086a 0x1a7c56941a98352))) (q (q (w 0x1f640d4862f08e2 0x1d5c5f486450bfe 0x10d416788cb059a 0x4542c7815b0706) (w 0x1e740208787052a 0x67c4d08876822b 0x1bcc29786f682b7 0xa5612d86de8353)) (q (w 0x1c0a1c1c5af0aa5 0x21a40ed438d8aa6 0x95c16e45ff823e 0x1aa617a86008ceb) (w 0x124a397c9450e05 0x20f435e473f895a 0x285c360483d934e 0x24435a4869934e))))) (q (q (q (q (w 0x23aa44fc3c51822 0x150c43148c7801a 0x17f627485fc91d7 0x2df2477c8df0965) (w 0x237c2a949578b5e 0x264e1a184cc92ef 0x203a4d0c65f0f35 0x199a4ebc6f10576)) (q (w 0x24343db4a118b3e 0x158a3d9c2e50f66 0x75a486c47908ea 0x2743b94a178506) (w 0x8a41dd47d38fa6 0x1400380fe94c3 0x29de06d876881ff 0x28e03f80a30189))) (q (q (w 0x14224d5c9ab100d 0x16744934aa78952 0x2bbe056811c955b 0x1212582c1ff1501) (w 0xa5437a448582ce 0x269412d8ab2852b 0xb0c1608628934b 0x2c56220858a8c53)) (q (w 0x34004800f0c29 0x21e643c870e969f 0x168a56ac1c915a9 0x13bc38d4b5981be) (w 0x37606e8b5896cb 0x231a5acc51f0e05 0x2efe0c88b7f8382 0x201c40889d90f29)))) (q (q (q (w 0xeec00783a493b3 0x1bd45bd87ec9787 0x2dee3ca8807102a 0x2f263c8819f1005) (w 0x2f663cb851f0e2d 0x1e1a5f2c0c909d9 0x147c35a4be9987e 0x304e0458a5a97db)) (q (w 0x291a60bc33d1669 0x2f643f74c2589c6 0x1e5c06d87ee97b3 0x297e1868a5e984f) (w 0x522614c1d31231 0x2d72616c0b10172 0x67c4044c2f861a 0xd642114c318f2e))) (q (q (w 0x297e52f8bb09867 0x3600680091681 0x2154283835914f9 0x6442474b41861a) (w 0x5142684c3782e6 0x6e094801a9873 0x18a2094c233113d 0x116c49d4629857e)) (q (w 0x30ee2ce82dc913f 0x128a221c4431515 0x56456f44a388ea 0x68e09e81a29517) (w 0x1aba2dec4590b79 0x116453446af88ae 0x19c62ce867094d3 0x6a56fc45b1289)))))) (q (q (q (q (q (w 0x114c5f7401b80d6 0x110e2a4844297df 0x26fa541c2a91505 0x2d6c4a94c3d8b36) (w 0x30fe0e388c696b7 0x23c42c48b0d0539 0x1b5c50d889a853b 0xbcc4dc4c418e2e)) (q (w 0x310e06a86f69373 0x31163c4842b0dc1 0x19be32a866f106d 0x1f82623c52f0dad) (w 0x6417e4c419882 0x14c417e4c498906 0x7860f084cc9897 0x21ca626c42d09d9))) (q (q (w 0x31461cd8c4f9466 0x22ea629c39b0839 0x10ac32d48bb8566 0x1e245be86e08cb7) (w 0x3156225845e96fb 0x214262bc195050d 0x5145334851886a 0x3166133832a94cf)) (q (w 0x180c459861501f6 0x1ce43db84da81f7 0x1ede220842089b7 0x16ca62dc04f0b41) (w 0x271417845b38712 0x270c0e18a8a98bb 0xd642f64c5f984a 0x318653e836f05d6)))) (q (q (q (w 0x9a641c860504d1 0x1e6a33bc2670ced 0x1cc2954c6393f6 0x25ec3c2407380e2) (w 0x1c3a4bdc4570dca 0x3f4472819f1586 0x10dc01185dd022e 0x1774083845e8bbb)) (q (w 0x1c044b28917086e 0x27dc55545dd818e 0x452472c543086a 0xb3416785dd08b2) (w 0x17761f382c70696 0x177416382cf01fd 0x1c3c22c87d881ff 0x1f665b184228bbb))) (q (q (w 0x1e1c3ed86990dcd 0x232a34cc45917d2 0x2162555c2cf0c8a 0x21662c78c2309aa) (w 0x1c5c0f788c115a5 0x81c51585dd10b2 0x129423084590e22 0x125408a84970956)) (q (w 0x2aac0bd83110926 0x232c166891701fe 0xfb41f382c7059e 0x1c2422d87c281ff) (w 0x1c1616781ef8e0a 0x45207fc3e701fd 0x1ad242cc02312f6 0x2a94198838b11c2))))) (q (q (q (q (w 0x232c43c88350c0a 0xb3401180ff126a 0x2b0c08a8459059e 0x1ad24bdc2cf1196) (w 0x8c22c82770716 0x2aae26a866e84ef 0x25924bdc2c712f5 0x162c4618107059e)) (q (w 0x27d42ae808d163e 0x28ec1ef83e510e6 0xe6c5cf8b770832 0x25ec05c80ff000a) (w 0x28ee1988aa4811b 0x2e41f28ba905e2 0x19bc3e54ad392f6 0x24cc391845b0f8e))) (q (q (w 0x25940838a2f0a5a 0x134c1ac845f0846 0x2b4c43982ef15ba 0x2344bd80ff086a) (w 0x1cec349466f88da 0x1c4462c86b48d27 0x27f455587d08e77 0x2aae22d87c90f96)) (q (w 0x2dde386845b0f8d 0x3fc4998aab0e45 0x2343378ad316ee 0x116c3e5408d88da) (w 0xb1c046466f8e22 0x116c362408d859e 0xaec5b34aab8d6a 0x1c4c38b86d9173f)))) (q (q (q (w 0x3a607481109753 0x17417480b9004d 0x8c58f826707aa 0xbac49989210bda) (w 0x21cc1f48aab01fe 0x2360468ad312f6 0x1e4c4028b931025 0x20242d587d085d3)) (q (w 0xaec37045ab8f2e 0xba42d58b670552 0x1d9c4978b668b57 0xb3c04649218ec6) (w 0x11c424a408d859a 0x5ec57a83130736 0xfaa046c97b011a 0x11bc439831b066e))) (q (q (w 0xb1c4bd808d18a2 0xb1c10943eb859a 0x12dc0c98157049a 0x133415781b2925f) (w 0x5d416382cd0a0e 0xf944398337125e 0x2bd41898493071e 0x23462883eb02f6)) (q (w 0x1c002897b0172 0x163c0fc408d81fe 0xfae04683ec83f3 0x24be3f284550e19) (w 0x25ee3f784550e2d 0x11543f48c590d91 0x3fc49880230e76 0xfac04683e9125e))))))) (q (q (q (q (q (q (w 0x1f9422987c68e77 0x2b4e0038b5a8f8f 0x29d239dc2cf0e75 0x1f2a5adc2eb09d2) (w 0x31825c9c7e908a6 0x23407f8705061e 0xdfa39dc73b07d6 0x21ca1bfc9fd08a6)) (q (w 0xb3c0f7830f016e 0x1cee39d83eb011a 0x148424981930499 0x5ec05c87051762) (w 0x2341ef83a90626 0xfac39d8af5000e 0x11ac4af8b408327 0x93416785ad03de))) (q (q (w 0x64c24a8521059a 0xc4c1f483df0752 0x2e439d817b15ea 0x1c07f808d07d6) (w 0x29e49280a6811b 0x108c01d807b06e1 0x29c07e40ff867e 0x3fc2138435086e)) (q (w 0x116410387110bb6 0xb340118115122e 0x1a8c04685dd058e 0x29e1a582cf08da) (w 0x52400d83a11401 0xb3408a8c1708b2 0x2ea00dc08d058e 0x13437d808d0716)))) (q (q (q (w 0x29c502801b0016 0x281416780588037 0x3fe05382cd011a 0x11641278a83040d) (w 0x6040118115049a 0x134c27d80fd02aa 0x13342908427086a 0x2cec01e84250846)) (q (w 0x13c026885d058e 0xcf437d801b01fe 0xd2c053808d140a 0xe6c123852a8037) (w 0x51c2198922807b 0x1a8c046803d1412 0x1caa01ec39b0a56 0x2e6a053c5db08b6))) (q (q (w 0x234295803d048e 0x116c3e8403d8736 0x313c23640ff8e2e 0x6e00d839b007a) (w 0x6062ed84550e65 0x64e3f484550e21 0xea63ac84550df9 0xf9c1ef806f1581)) (q (w 0xfae1f38ac080df 0x148636484550d69 0x1e222d6cc590045 0x16b429046fd88aa) (w 0xf9c1f489310e57 0x6c1f6892f0326 0x253c388401b859e 0x1f721f6c70d0e26))))) (q (q (q (q (w 0x11642ed4733929e 0x116438645db912e 0x1354338473b8fae 0x1f6c22c87108faf) (w 0x8c13387d6912f 0xf1c4ad8bb48faf 0x261c41b88410d16 0x24d422c87131272)) (q (w 0x18bc13b8934878f 0x45433188a31196 0x6c465862f058e 0x9de44b873b1146) (w 0x10921e3c3c70bb9 0x2ac07d4841979e 0xb12055c08d0c2e 0x9f42c488bd026e))) (q (q (w 0x2ac12689d5058e 0x54c0a182770036 0x10d40a78151028e 0x2ae13b83e7011a) (w 0x2cfc5cd83311411 0x10d405580b1073a 0x19c2055c277011a 0x282207dc4d304ce)) (q (w 0x2b7213ec3e5068e 0x6c498802301f6 0x14841778193125e 0xf9445f827d07d2) (w 0xf9c13b81ef0162 0x9dc04680ab0302 0x163c32886a08157 0x260401140fb8932)))) (q (q (q (w 0x14bc07d857b058e 0x185445884d50b1e 0x185a008c08d0022 0x1844301801107ce) (w 0x2ac13b801b011a 0xd1e198827c8023 0x2e6c1a385fb167d 0x23400880b1073a)) (q (w 0x1f5c497401184ee 0x9dc4bd83e90a42 0x115438743478326 0x2ac1a386038fce) (w 0xf9c49840ab8022 0x4613b80110156 0x2ae053833d1871 0x28cc5cd885115a1))) (q (q (w 0x23405580b1073a 0x4413b801b08de 0xb1c1668b348157 0x604058827d0666) (w 0x23400880ab03de 0x4613b801b08de 0x233a055c43510bd 0x10d41eb8873163e)) (q (w 0xfa42d68aaa8303 0x2ac3378b771266 0x9dc1f382770022 0x9f642f80108157) (w 0xd1e13b89d305e1 0xd1a07dc0fb08a1 0x10c42198011067e 0xce420e427d84fa)))))) (q (q (q (q (q (w 0xf5e1eb848a868f 0x1f22228c45b0f99 0x1c4a245c70f08b6 0xf5c13b445188a2) (w 0x262441b43d78022 0xf9c499852f176a 0xf5c5cd83810b5b 0x3fc3378277011a)) (q (w 0x122c00d84510156 0x3ea13ec27d16ee 0x17ec13e40fb8a5e 0x11bc57c427d84ee) (w 0x4413e801b0686 0x9f41a180ab06f2 0x46008801b08de 0x64c49783e90e55))) (q (q (w 0x46008893104ee 0x6e3f584550e25 0x4613b83e70021 0x14e2055c9590045) (w 0x10d44678159039e 0x9dc59c84f684ef 0x9f63178435119e 0x1d1a1ebc0f10b9d)) (q (w 0x1f3a27bc2ef06b2 0x2d9a29cc7df08ae 0x184640087fd1256 0x2caa008c2cf0021) (w 0x228c04685db067e 0x24e41e0884c8ca3 0x45422c82070d6a 0xb3416389170046)))) (q (q (q (w 0x1a8c46784d30bba 0xe2c5a9893508da 0x1bec39d84350cc6 0x194632888a30022) (w 0x198c59585451709 0x2c22338c8a30df6 0x117c59589f50a8a 0x19c2350c8a30df6)) (q (w 0x3172328c0110ca2 0x1bee1f383df07ca 0x1cae1b783d50839 0xf9c1f2845d096a) (w 0x117439547d78df6 0x8c400887d7067a 0x1bec00842318ca2 0x1bf410347d78ca2))) (q (q (w 0x2d9c00d46fd858e 0x11b463083d507d6 0x14842f6826709ca 0xf7c1f288731262) (w 0x21464bd83e707d2 0xc042f6835d0d1d 0xaa4428430198c2 0x8c43eb897b0dfa)) (q (w 0x8c632880110046 0x2d2a328c1110271 0x2cac19e84b50642 0x6b60d681f48d1f) (w 0x1a42118c2cf0461 0xaec527469181e2 0xd2e118834a8dfb 0x3de19c80f70845))))) (q (q (q (q (w 0xe0401186771769 0x1e1233bc58f163e 0x2d9c5d482a908b6 0x1f5e22880ff04ce) (w 0xf4228852f0ced 0x3fc272846d0916 0x21cc5558c5d0bda 0x24cc1f483df07ca)) (q (w 0x7bc5bb801107ce 0x1f42008c2310696 0x4201ec7ef08a6 0x2db435a4011859e) (w 0x45422c87010e26 0xa9c4f242318046 0x108436c84c3018e 0x1a8c1d0897f08c2))) (q (q (w 0x4401b85dd033e 0xde4518b3f0646 0xdc118827d01f9 0x176c59f83310716) (w 0x245c22c820710be 0x24d41668023022a 0x228c46582c7011a 0x217c59f85da8697)) (q (w 0x2341a586630662 0x81a1a5c8cb1146 0xb3448b8699175a 0xc8c44b84d5058e) (w 0xc0c515836f0bba 0x10c421b80fd05e2 0xd2c21384350866 0xd2e00888cb1146)))) (q (q (q (w 0x233c26983c10981 0x67c11886b501fa 0xcc401b85dd0716 0x2cfc10383230a8a) (w 0x45448b85db08b2 0x24d4166885f0046 0x232c45182c7011a 0xb3442f8058806f)) (q (w 0x1c6c331835906e6 0x232c451808d006e 0xdba01bc34b0022 0xbc43a783030a8a) (w 0xdc21a84330862 0x4446588a30696 0x81e0268b46806f 0x4b201bc2cf006d))) (q (q (w 0x4b62388149185a 0x2ec40bb82cf14bd 0xfc43980b7025a 0x23442a830d06ea) (w 0x276a118c0370022 0x3de07b80a7073a 0xe6c1ea847110ad 0x14b41508abc8697)) (q (w 0x2c7c2c2858b0046 0x25345638ac08783 0x30ec07286050fae 0x10741918339014e) (w 0xf0407f80f70842 0x99c1ef808d10e6 0xdc1f48aab1266 0x116c38046778462)))))))) (q (q (q (q (q (q (w 0x19dc01146998f0a 0x19bc008848b0696 0x19de118803707ca 0x214c01180e70fad) (w 0x28cc59f839b014e 0x19dc16383370636 0xf7c1f288731556 0x8c4499803707d2)) (q (w 0xd1c52540e7811a 0xdc2fd80e6868f 0x39e01b83e7059e 0x19de3aa84530eb1) (w 0x39e11880e70e09 0x114e37284530dd1 0x1e5c3b3892511f9 0x22dc34c46e98b1e))) (q (q (w 0x3fc29782c70046 0xf9c4998451161a 0x39c1f48aab10e6 0x1c1611882cf006e) (w 0x2b045a584890259 0x28cc1e0841d068e 0x21cc55587050736 0xf9c49983e907be)) (q (w 0x7bc0738011006e 0x17ec0468231059e 0xdc11882cf03de 0x1e1c22c87008023) (w 0x1bfc22d876e806f 0xb74011408d8022 0x14bc2b386950c1e 0x11442c78b0d01fe)))) (q (q (q (w 0xfa4555825f10e6 0x23446583e71266 0xacc04486d881cf 0x29c34c80e517ba) (w 0xc4c2fc834701ee 0x21cc1f288570696 0x23cc2bd86950bee 0x2aac12f85670d1a)) (q (w 0x135404688cb07d2 0x14bc2c7866f0916 0x2c7a07bc0ff1266 0x39c07b8add0696) (w 0xf941ef845108e2 0x39e46583e710e6 0x144c2308af316b9 0x14bc2b3868b12b6))) (q (q (w 0x28cc07f838107aa 0x11442c780e710a6 0x97c43983e507be 0xf9c49983e91556) (w 0x1072073c08d1196 0x256c5da8381096a 0x3fc29785670d16 0x21cc1f2858f161a)) (q (w 0x24cc1f48aab04be 0x122c04688cb07ce 0xbf207bcb7708a2 0x253c1b383ab0f8a) (w 0xd341e280fb0b5a 0x120c551801910e6 0x97c4e0868b1032 0x23446583e91556))))) (q (q (q (q (w 0x114424584630932 0xda423c8c4a825b 0x134c1c084bd176a 0x3fc0c08add17ce) (w 0x120c1798019025a 0x20644a6895b1546 0x19bc24c89c10d16 0x1144245846301ee)) (q (w 0x21cc1a683df078a 0x24cc1f48aab04be 0x2ddc04688cb07ce 0xa6c17340f781ce) (w 0x256c4cc81ff0d32 0xe0433789c10d16 0x28cc18d8af301fe 0x2ddc23780f710a6))) (q (q (w 0x21cc555825f01ce 0x11441f483df07ca 0x232c1f38933011a 0x3de12d802281cf) (w 0xcc4439412d811a 0x1bfc07b89bc8303 0x1caa118c01108b2 0x1dc214dc0e70302)) (q (w 0xbf600886ff08b2 0x19c21a5c4590e25 0xd9e2ed847114da 0x1cca1b4c47114d9) (w 0x225c1b4873b078e 0x198c49a85db06ce 0xa6c2ee80fd0c5e 0x107419180e71246)))) (q (q (q (w 0x1164118871286cf 0x8c60088041006e 0x3f411889db06cd 0x39c3178663126a) (w 0x1d3c5ae42318536 0x11643994367863a 0x1cec34783ed112e 0x1d1c1ff832306ce)) (q (w 0x24d41c58231076a 0x3f4073862f0cc6 0x8c614d85dd08e2 0xd9e0738545114d) (w 0xa7416082bd12c9 0x124425384a90012 0x264a88311003a 0x1c4c49c852d12d5))) (q (q (w 0x11640948869145e 0x25940208037020e 0x4e214ec2fd0022 0x2439d829d17e2) (w 0x117c13b84710716 0x198c1b3823104fa 0x1084073829b0c5e 0x22ac15089e28013)) (q (w 0x8f429685ef0b12 0x1ad40ff825f0792 0xdc22c81290e26 0x242ed89db0082) (w 0xbf40088421018e 0x8c442f89350716 0xa6c317866306ce 0x79c48c400981ce)))))) (q (q (q (q (q (w 0x1c18e894706ea 0x241da83a707fe 0x198c1b3823104fa 0x39c14d862f0716) (w 0x2ad4297834a8013 0x27fc283403781fa 0x2ec44838a4906b2 0x11543b940e790aa)) (q (w 0x68a118c0110dfe 0x12f4018847502ce 0x7ec24084870af6 0x134c0b184bf03fe) (w 0x17b423180cf05e6 0x23cc073892f18c2 0x1a3440c894d12b6 0x148412f85670d16))) (q (q (w 0x442c783e907ca 0x14bc11881ef1146 0x24301801b1262 0x1a4c41b40cf88e2) (w 0x64c24c84d50a5e 0x33c617801b125e 0x180c49881ef1146 0x21ca067c4710012)) (q (w 0x139443941638666 0x58c42a85ed04ef 0x58c42a429b87ca 0x1a5430780aa853b) (w 0x148412f88370157 0x24bc11888a307d2 0x228c14d8193053a 0x6c498852f03de)))) (q (q (q (w 0x33e004897b019e 0x8c215ec8731145 0xf9c067434b81ee 0x30ba067c0091146) (w 0x233a073c47101ce 0x29f41b7836786b2 0x1a2c40c8aa305e6 0x118c37d81931382)) (q (w 0x441a580e7125e 0x33c0f7801b1146 0xf9c00489310c06 0x214a1a5c0091146) (w 0xd2c1f383df07ca 0x2600488a3019e 0x2b12067c4050045 0x1c411e80a70106))) (q (q (w 0x159c296852703ee 0x199433085f7105e 0xfa4555825f0b1e 0x33c33740a7811a) (w 0x2aac12f80a714a6 0x1074021832307d2 0x234004839b0842 0x2c7c560846108da)) (q (w 0x24cc07f8a4b05de 0x604004839b0916 0x10e004839b083a 0x12f2046c0f705f9) (w 0x15a4230868b129a 0x2d2c1788497157e 0x163c20e8b1f0646 0x28ec2ed40a789a6))))) (q (q (q (q (w 0x29c1ca83a105e2 0x2342ee874f019e 0x29e00488cb10be 0x232c1ff831d1715) (w 0x17dc094823c81ef 0x7dc14c86650082 0xefc2308527097a 0xcc41c580f7157e)) (q (w 0x44210841d0646 0x23417e88cb0012 0x28ec1c540ff926a 0xe541d080f70bb6) (w 0x29c44b84d501fe 0x1774465800910be 0x29e02180fd126a 0x1cec3478881112d))) (q (q (w 0x1774465808d014e 0x10e02180fd126a 0x217c59f8aa50bb5 0x27b425e40a79196) (w 0x12340ae8461047e 0xd2e190831d17c2 0xda629682a11719 0x2c7c2c2858b025a)) (q (w 0xe6c02189331496 0xe6c20e81810012 0x134c07f412d8012 0x2407b80cf072a) (w 0x245a07fc935011a 0xdd40f3802312aa 0x2afc178831d128e 0xe2c07f873b08da)))) (q (q (w 0x232c00480a70662 0x24d404685dd05fa 0x2f448b40ff825a 0x14ac0398b1a817b) (w 0x2f21e0c0110842 0xf041d085db00aa 0xdd407b873b08da 0xcfc44b808d05fa)) (q (w 0xc74547854b0716 0x29c198844305e2 0x3fc09688cb126a 0x20b2021c0430012) (w 0x2d8c053408d8252 0x10e02183e71196 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,133055672205407),(6,98967590600871),(7,98967590600851),(8,1499231),(13,1089990967195222111),(17,778304),(21,14630510679),(25,133604085973038),(27,76171255823710503226482783),(28,13624508557),(30,1135026966690234463),(32,117660227911766),(33,1053963273781887071),(36,226507516026905),(37,788217355763310656),(43,113812742463647),(46,113261375897743),(47,1540294300586926150),(55,9298253512118510477463),(57,133605830647955),(60,85837127803408787347546131),(61,126458200121478),(62,381132867843024945417094249919360106840071),(70,7896026205551489114135),(71,11677712430),(73,117570471175457090184601610),(81,6789226065828391362707),(83,8117553798411898306655),(85,25300820024),(86,19260629034),(89,1697955469567909910),(91,129206509478086),(103,1085497260689317944),(107,16616688732437931716369072554770653190),(110,122407096840672632358789126),(115,614091408131751979286225608886),(116,66499000599488434212601996),(125,309521584070648513799190732892),(126,1135024764445753439),(128,136905372827849),(133,7564011834922329391252),(138,14362820694),(139,1139547611231649980),(140,3468379737509964496918),(144,576512431430516758),(159,127558852591655),(161,91819019944070),(162,94018043199622),(163,98416089710726),(164,124804368777350),(165,562999985562935327),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,99515601338502),(173,481918149437284378),(177,129207046365387),(180,2089335797133173826439968242941962),(181,1950129011758170168),(182,10846928735012546469894),(183,123617129618052973334986786),(186,8892398125847945208020),(190,819750800968704134),(191,1035927981531660455),(192,120410953343179),(193,1053968764360220736),(201,1080983767940464735),(205,17780452892580513592883336991614500898),(209,247606446115881703097323814922),(210,13577348635934797389889),(211,38689094629935189449990173),(212,9298248970029465772060),(213,16175046832),(214,8670811985092130726056),(216,1058472916629209118),(217,837765199746654346),(218,960671695881713977011655163933),(223,126034686140906647232815133),(226,136905372336297),(240,8707921662516351344815),(247,119860593147999),(252,4464621029226829062200),(254,11437247068317056942099),(256,121510733349021),(259,129206509101195),(260,1139539913106628796),(262,65894353330339971014918343),(263,837769598330101906),(264,1089973376620331187),(265,1089973376486105234),(266,13872496542763753201720),(278,139104060121269),(279,14698152093),(280,119857371406390),(302,11437526291494759424041),(308,76472675234545006568546360),(314,9187577560622870315190),(315,132507057873111),(316,136351858475160),(317,427877702486581286),(318,76473708765688921155354831),(322,7505387856700126030729720984199195),(329,1058472920723611849),(330,9150404801458388541468),(331,1540278906819895327),(333,1117025214511374543),(334,129208120172751),(342,11585118260682304167978),(343,129206173704365),(347,9335174031210683621558),(348,123617277192009961460531234),(350,119860458930271),(367,235228254685754509524822335510),(369,247615514018881117781284241414),(371,129207784546474),(372,623994928445832302319528058927),(379,1504250109599760391),(380,28455207006),(382,117658348150838),(383,1468229559387742214),(384,5111781311226121239408386097471695),(386,113812943659143),(388,247615514129579598823825883142),(389,571983915489858026226276548746),(395,995395579582996534),(396,8486470663288824971407),(397,129207314784410),(402,9335151511563211866284),(404,131951596527640),(405,544997684231544888),(406,12175256455500821782538),(407,12175328519691929477130),(419,8634067138824709456011),(421,4685749186372307429646506394050582),(431,111829918476942290041921591),(432,175930249584699),(435,9335169527060293591243),(436,1103485820675547192),(444,9298240006267967611082),(446,1121523315976298665),(447,76171255841751290015031391),(449,235851083079711),(453,1671321),(454,1288116360685551671),(456,9187577560622870315189),(457,15906562251),(460,76171477315281166639202503),(466,8966135553199758000274),(468,981880386882363438),(470,921139219441970303187357696050),(472,284754923422195782868470538262),(473,15385107025613780828180),(477,98968060395688),(481,14020088512500852293692),(487,113262180835386),(491,990912328437588107),(496,16711868620),(497,14430077081),(501,9298253512118309126354),(506,16711778457),(510,132506923630797),(514,1085497260689072184),(516,16711409821),(518,8634067138824910782668),(520,104575551798932480008347677),(524,968389382498336903),(534,8855274911783164182555),(535,14020088508102268911676),(540,133605831188693),(541,8560329705972183711912),(543,1139544862318362829),(545,9335147007963584700620),(546,14832697501),(550,139103053611165),(551,16980476117),(553,981897978934190108),(562,194620672491619),(563,194621209395299),(564,1441220604597854264),(566,15705358563),(567,16242229475),(568,16242262243),(575,16980582621),(578,108202698242195238399959087),(590,1135039056150757441),(592,827016490278240978391689519178),(593,36271648864090106494255138),(601,1540294300586926102),(602,76171477306278366437531848),(605,517286689427102108695301729244003095109658),(610,8670987648569691291822),(615,38689574254271261716135983),(620,1139543211507310793),(621,579393721486876037111995596840),(623,2515288693821595256373964144181282),(624,13429788193594314162220),(630,157235464626202),(635,8929291605748087439565),(636,1135039612953886924),(642,9335137998015349260457),(647,209465354231867),(651,157788307726395),(655,157236270161951),(656,981871590386688024),(660,16980582560),(667,576517383460937775),(668,1117010369157464159),(671,36272091640008665385680948),(672,13724936103172250435636),(674,1058463573800632415),(678,12618090917005437362255),(679,9335174027361318961352),(681,157236001693727),(682,1089970077414260850),(683,9150688575525389566132),(684,131955221282874),(685,138554908754100),(695,563008781655957551),(704,133605831123122),(705,1139545412074275037),(712,28992077918),(719,14351864145614343323654),(720,120410415939723),(721,14942159955973048975366),(722,14315123789751604543522),(723,15089887040847405711394),(724,121506236194840),(725,23021349496669269998912485467912591598636881010726),(727,3514655),(728,3547451),(729,111829881547431942942285874),(730,3449113),(731,3547417),(732,3416349),(733,4722789854223926640666),(734,391843957598208031),(736,11142887389289425362991),(737,1139547611231781084),(738,97318457409703),(739,14499591230488700059682),(740,3187043),(741,1360143716006092842),(742,4722888963654916227154),(743,990912328437547147),(745,1085496717511073962),(746,1085496717980852429),(747,1824012830304206914),(748,9335174031207529119901),(750,1053959971152937055),(753,1427417850506677007530128195947216313386287135),(755,3547439),(756,2170465435547780508135207559380998),(757,10551947485558790660121),(758,1117025214578606280),(760,121510196502728),(761,1139543212647915689),(762,73451135930705171090948302),(763,3547447),(764,120410617782426),(765,14832853207),(766,1139539912234213546),(767,3468199578132176691222),(768,13208332681418425950255),(769,1053962170176192607),(774,4722789856972504293398),(775,3547457),(776,5111766452619332590152425167921208),(777,60149879271389650554228627357041246274),(778,1080944184179867760),(779,1116972981198831736),(780,1837523629186318402),(781,13245307242607689850936),(783,3187019),(785,4243215057748434214986),(786,3481935),(787,3514703),(788,1139514620849135674),(789,1139544311555612853),(790,1288077325875011610),(791,1089991520709894349),(793,129758144356491),(795,11585118278274758623261),(797,2842945),(798,3416411),(801,3514715),(802,1121522765751042255),(803,576508585757302815),(804,4722789871818260496410),(805,1544791853705740358),(806,9335147005214604058805),(808,544750442739652453675023106188),(809,1508763056686776390),(810,1657391190910009447),(813,114852565094406981922807837),(814,14765252765),(815,16106774592),(817,2040012),(820,113813212414112),(825,1139540462862180509),(826,1441222253865263145),(827,981897980142149678),(828,3416435),(829,3449203),(834,14832722120),(836,113812742398087),(839,76171477306276166676168911),(840,990912328303370379),(843,76473745654671269990637742),(846,544999334170386526),(847,1121523315976560841),(848,623994626066929597993777872991),(849,1094498968963309715),(850,76171477315285565692346578),(851,1139547611097432269),(852,108202661326189092844003375),(853,1085497268340605101),(854,986403780672577675),(855,1288077327485624345),(856,355825057190371354),(860,1117012568180719711),(878,563016481593081912),(884,623978001270613306174673002534),(893,139104396034263),(894,4612231017758336679965),(908,1044962122311319758),(909,136905372827879),(911,819735405792378934),(913,131955221053470),(915,981897980679020598),(919,711639116177473558),(923,74962367014719950362837190),(925,1035945572643422303),(927,1121523314097201318),(929,136905439797450),(931,8929215044004330766538),(933,1135006073687965820),(935,1135039612953878729),(937,1139531665762771132),(941,1139539913106604205),(985,8634058081589755764803),(987,1139531116342124698),(992,119861130412127),(995,1035947774887903327),(1001,8043744286519219970071),(1004,1121517268192845978),(1035,13429788191944845393964),(1036,3383655),(1037,3383583),(1038,2629919),(1039,252231818856939542),(1040,136905372819687),(1041,10738704537),(1042,132505983885488),(1043,113261912399926),(1044,1288079525166702614),(1045,783720354011013254),(1047,3449209),(1048,3088705),(1049,1094503917638443206),(1050,3383599),(1052,27717009502),(1053,3088695),(1054,1116992773347090489),(1055,1878064824006098994),(1056,8929210537655118545042),(1057,3383611),(1058,1441222253865295901),(1059,3481959),(1060,1094503917571096746),(1061,4612208486566060326968),(1062,13355929156955920621615),(1063,108208195993507317894889510),(1065,9335169527061300281544),(1066,127008023109834),(1068,529900603356744320251706359834),(1069,34760417753075173089165338),(1070,13892804747),(1071,120960977592459),(1072,3547423),(1073,9003105606939157643476),(1074,139104932962539),(1075,28723642462),(1076,136349642858551),(1077,8855139778499468304443),(1078,792347517355773034457530327096),(1079,3357699279667662995482),(1080,166033168457775),(1081,1761484),(1082,2535600816102142132265419658395682),(1083,166033436925999),(1084,11142887365099633491998),(1085,11437526296992653131814),(1086,11806492736650255753272),(1087,9298276039463032791218),(1088,4612231016111888195640),(1089,1288081174165708825),(1090,837771247731761298),(1091,517963990765395993),(1092,2629947),(1093,1094503917571178700),(1094,121504357105728),(1095,139104396075240),(1096,1139547611231568050),(1097,16711917725),(1098,9335137995815588044974),(1099,1080981568917209183),(1100,2454431560583041301546289728946210),(1101,47833453682713),(1102,3449143),(1103,355810211635912726),(1104,37783101309053012338475037),(1105,119861130018911),(1106,3800421135784538750998),(1108,2842939),(1109,3416379),(1110,2580767),(1111,12655605966224876904504),(1112,1134987379708313724),(1113,80273610948672),(1114,11806492703664504242205),(1116,28186771550),(1117,11585118260681968443421),(1118,16979853465),(1119,16980353224),(1120,1139531116141191322),(1121,16980336800),(1122,3481903),(1123,98967590625448),(1124,309517654766519280688571850778),(1125,117661569892447),(1126,981897978665754648),(1127,1139547061408858332),(1128,3383607),(1129,16711418013),(1130,2629943),(1131,4722659247084544401430),(1132,777500098112323837167787278395),(1133,2810167),(1134,3449175),(1135,2810143),(1136,175929981149209),(1137,3383639),(1138,76473745663669121114865820),(1139,3468240117676453912598),(1140,114852675792881974466011165),(1141,76473745663672971553325268),(1142,23018725414),(1143,1292596321081548822),(1144,139103053766856),(1145,3416445),(1146,716152614697943104),(1147,10670833718),(1148,1139547611231699122),(1149,1094504467595583658),(1151,1441214007528054809),(1152,16644055165),(1153,136350046101534),(1154,9298280537558256320614),(1155,127008023109774),(1156,1117010363989803073),(1157,16644055153),(1158,206716776947813),(1159,262474119626695491017844785186),(1160,1085494517078286505),(1161,16980582641),(1162,4125806661722910743014263376384913609589063714),(1164,932353986195079302),(1165,68725785501755),(1166,34760602292582301121044559),(1167,136905372786797),(1168,623994926232087909331838107694),(1169,990912328639307915),(1170,1134992872366907451),(1171,70375052943420),(1172,120960977158219),(1173,8486340029205837258813),(1174,8929061886975671803965),(1175,1035947771666677855),(1176,1117012564959494239),(1178,1117010365936238687),(1179,123615100291544634567647238),(1181,423364206046470166),(1182,132506722082989),(1183,16174620839),(1184,8486340030308973068315),(1185,576512433712488477),(1186,70375052664854),(1187,16174882992),(1188,3481969),(1189,9298276039463032750258),(1190,3383659),(1192,127007485706375),(1193,118211594018951),(1194,3800457156886654279727),(1195,235851351318557),(1196,175928236318776),(1198,66526762246199),(1199,101716705263788),(1200,1053959974374162527),(1201,576512435457318943),(1202,837756402579759239),(1203,8486484158686758821927),(1204,1085496716705767594),(1206,1639378441600868396),(1207,963883581632667694),(1208,1080981572138434655),(1209,139102986346675),(1210,316950433453554850310979813432),(1211,188572083085343),(1212,8670956118424497135763),(1213,1135026963469008991),(1214,34760565182895530648657958),(1215,1094495670428213395),(1217,73450914556265487358607560),(1218,13872528070710057934904),(1219,9298275992726473170974),(1221,1360145915297783846),(1222,16175136877),(1223,549957784193497929607120731413282958934050),(1224,1441222257891876893),(1225,1062978719373934731),(1226,98967590600768),(1227,1360119526213394470),(1228,13651153631026661179442),(1229,571996609764141094017264181270),(1230,13825351744),(1231,24360902694),(1232,16107814976),(1233,13208386729564038815782),(1234,74960116241692341310070841),(1235,1116976274834137143),(1236,1044962120431968431),(1237,9150639005139001606187),(1238,76473598058191879439654968),(1239,31435871654542306642878486),(1240,3121467),(1241,833265998635532440),(1242,129207784136843),(1243,950361788171845811),(1244,1058466322848006215),(1245,129207784038539),(1246,309521584070567438007828676663),(1247,1441222257623441463),(1248,13872496541113814605880),(1249,1139543212648317098),(1250,9335169526511208865992),(1251,139104060407925),(1252,139102985822269),(1253,1139544862318485724),(1254,284754923422195783419971215386),(1255,711635265403674654),(1256,1139531116342493384),(1259,9298239962829606625341),(1260,5030636815413651565931780060405807),(1262,3481963),(1263,8523413693231168536710),(1264,139104060407989),(1265,11585073225236054728730),(1267,32644945066126123295170586),(1268,1139539913509396685),(1269,3416427),(1271,127007486189710),(1272,1094503917571063974),(1273,132506990731465),(1274,14832853192),(1275,139104597278893),(1276,113813010784415),(1277,1035945567341568064),(1279,100067437764751),(1280,1058466323049865370),(1281,1094503917638443174),(1282,129207314800782),(1283,8486430115490425069607),(1285,120960976576539),(1286,940872212958198064136441004061),(1287,995415378779332754),(1288,13466420430076284846086),(1289,117661570228358),(1290,7637843847213575487627),(1291,1360120626530344987),(1292,120410281820243),(1293,9298194954321929101383),(1294,702630265642000443),(1295,15385147569556775731260),(1296,2398346976348290105366),(1297,1094498968963555482),(1298,1094502817254269082),(1299,3449191),(1300,136355549659256),(1301,129207314800838),(1302,9150666051479267508390),(1304,1950088878576943126),(1305,129207314825421),(1306,986406529988247702),(1307,1288077324264357913),(1308,113813010899103),(1309,120410416455815),(1310,1139539913509036205),(1311,576527280542302264),(1312,9298276032309361516649),(1313,120410617741466),(1314,1745056),(1315,8707921672960638042284),(1316,8634116677871190270156),(1317,8634067138824709456076),(1318,1441220604597829661),(1319,544999330948808760),(1320,1135039612953886941),(1321,13356005721448725102666),(1322,136905372786864),(1323,2028374673607142817089751238328326),(1324,9150575970139932000415),(1325,10551960980964509982742),(1326,1040449725517127830),(1328,134702188298408),(1329,1139539913509298381),(1330,134156727762995),(1331,623994324019996159026714984582),(1332,391851654179446810),(1333,1085494518957400233),(1335,111838699131638170830815314),(1336,4722789871266356781078),(1337,27918336094),(1338,139104597409992),(1339,6863008500583537827867),(1340,4722929496601989464156),(1341,15200693646216236204092),(1342,1053962173465329862),(1343,8707921672962785788108),(1344,4722789854223926706202),(1346,1035945575932575944),(1347,8486466158039729242251),(1348,579425459663930110101102878920),(1349,9335169527061702738093),(1350,3514711),(1351,9335151511563212128460),(1352,139104530301141),(1353,70730646931632093518201032),(1354,4722789853673566847002),(1355,309517654766505787482681237533),(1356,990912328638931103),(1357,851278747542053002),(1358,4722789852024635015190),(1359,38690090763120168722120729),(1360,97318457401512),(1361,13208413754460270772294),(1362,13893189767),(1363,132506654736553),(1364,8671005660219757420744),(1366,62128715735100),(1367,1121529913046130869),(1368,70375052943416),(1369,1116991675178483832),(1371,1040455772629491847),(1372,129758144512075),(1373,599233709292125307270466224332),(1375,16309305557),(1376,9298276039463033012434),(1377,129207314800775),(1380,16979828889),(1381,282281160218219458583758716934),(1382,133606435250389),(1383,76171292834334579537576138),(1385,1089990971020664967),(1386,139104395698349),(1387,139104396075184),(1388,13651113095330339184727),(1389,1139543212648267957),(1390,9335169527061367455956),(1391,70374046031894),(1392,1062978719844114637),(1393,14832820381),(1394,1085494518957662409),(1395,132506990485703),(1396,76171477315286115515269330),(1397,1094504467595583690),(1398,9298248997517256466545),(1399,423364206314905626),(1400,990912328638914717),(1401,1085496717980950733),(1403,1058466873409224843),(1405,1058470172011749515),(1406,127008761258150),(1407,133057014775922),(1408,73450951463264434129682638),(1409,139104396075209),(1410,38689869402176441069002778),(1411,1090000317138518221),(1413,133606435250377),(1414,9335169527061703000269),(1415,132506990272683),(1416,1657454963591094376),(1417,9150566931049000927325),(1418,1139540462795194525),(1419,9335174031210750632136),(1420,1139547611231781052),(1422,11142315362309506523183),(1423,130306826453197),(1424,1914087023150121030),(1425,124806650757288),(1426,76473745663681218024734920),(1427,76473745663681217957617864),(1428,1044962122311327951),(1429,126458200187082),(1430,129207314849999),(1431,851275998628765834),(1432,1040451924875927757),(1433,1058462474557808840),(1434,8670987639222433071242),(1435,986399382491603098),(1437,129207784562827),(1438,127007486197961),(1439,120960977551507),(1440,72846414748459278966317232),(1441,93696068076206599713513494),(1442,9298249016208954138736),(1444,8043708226387663626269),(1445,1135039612953886923),(1446,9187564043225576104141),(1447,1080962878159519856),(1448,139104060276936),(1449,139104396075212),(1450,8634058129426230116553),(1451,1053962174002225353),(1452,1288116360953987131),(1453,139104597401805),(1454,1117024664487215302),(1455,1139544860908757149),(1456,1121530463137489065),(1457,136903896195275),(1458,1139547611097522381),(1460,136905372819688),(1461,1044962122311000233),(1463,38690090808164962095530022),(1464,139102986313901),(1465,8966104026349072146571),(1466,8966176092743230144716),(1468,29058523178),(1469,6369300612288459218998474782474287),(1470,10552519497145681133599),(1471,98967926169768),(1472,4612231017210527318076),(1473,1139531116342476954),(1475,97317249196170),(1476,1914089222441812010),(1479,3800457156886587105305),(1480,576512432504389670),(1481,1080983771161690207),(1482,1121483178768482438),(1483,98416425255046),(1484,8966135548799832473746),(1486,1094498968963571890),(1487,4612231017208580866077),(1488,16616688737389691836617105506075492358),(1489,73450582456316567458594962),(1490,8523413684433464967302),(1491,71947061667895796566174990947026485266),(1493,127007485845639),(1494,486447588594638895),(1495,127007083511974),(1496,1040455773166624934),(1497,69823804979453883109982342),(1499,136355549028417),(1500,129206173646957),(1501,129204025663563),(1502,11437499272096421175334),(1503,128105185681579),(1504,8855139785649448001595),(1505,73450582451812417672675496),(1506,127008760782983),(1507,1040418382992457758),(1508,8855491099955487432747),(1509,581900130410785320858819879050),(1510,623994323982922527991430635585),(1512,176478797389871),(1513,576496490189807658),(1514,562985691509047338),(1515,1121528813870399654),(1516,10552672637127211860092),(1517,3505273222910215241753),(1518,11437499272096421175318),(1519,981834200615673881),(1520,127007486189734),(1521,1058466873409249419),(1522,1288072928096935965),(1525,1139544862318485692),(1526,10552249262471979163672),(1527,12765628834750780792858),(1529,1121521114201645228),(1530,1094495120404078731),(1531,995415928333787334),(1532,14832820427),(1533,16980353239),(1534,238051448545327),(1535,233653402034223),(1536,981870484633411611),(1537,10552519480648845975583),(1538,75264524642109965081100456),(1539,1139547611231748280),(1540,963853886832238615),(1541,8633913996085943459883),(1542,711654509138894875),(1543,7896044219949998620695),(1544,963870386016215063),(1545,86441664482177448642060313),(1546,1630433370859986986),(1547,71032730817082911062605962),(1548,4722830405312002252842),(1549,9150620988537844391975),(1550,1094495120403939478),(1551,233104854622302),(1552,11806492703664571342873),(1554,76473450479738993033724076),(1555,9298140900131283918875),(1556,932353985121140783),(1557,1058466873409659027),(1559,9150666051479267893455),(1560,9298212957725321977899),(1561,1067474072664383642),(1562,1121530463808970936),(1563,1040455771018895529),(1564,8670987639219748421766),(1565,175929444278328),(1566,175929981149239),(1567,130304208887976),(1568,76170813101879124959625340),(1569,9297861642867312123931),(1570,8043618171438351753274),(1571,9297843626821280489496),(1572,59485062437019639940397353020015870023),(1574,708174244883314844923282972703),(1576,133606435152087),(1577,1094495670428688586),(1578,16979853469),(1579,1414224295265525810),(1580,544997684231544857),(1581,120410416210059),(1582,9335169526511208923336),(1583,626472622208528154501192302766),(1584,74962293200719308108980422),(1585,1035945575864393792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f60218c510011 0x10c05e8545014d 0x29e440892e8087 0x2f642a8359019d) (w 0x1bec63083d507d5 0xf7c1f380bd08da 0x20c52e40bd90e6 0x740a1823f073e)) (q (w 0x15a424b849302ba 0x199433085f7105e 0x162a067c30d0b1e 0x294c4bd858506d2) (w 0xd6419a8461019e 0xc344838b5d0646 0x21cc00481ef10aa 0x24c41f4852104be))) (q (q (w 0x64c11888a307ce 0x2ac4e040cf8086 0x24c41f4852104be 0x10c11888a307ce) (w 0x2f4067892f0326 0x8c41f4852104be 0x228c0f783e71262 0x2602186030012)) (q (w 0xea423081ed09a1 0x2dbc40c81671546 0xbcc4e084990d16 0xdcc1b7825f125e) (w 0xfa40b1852110aa 0x64c49882310b1e 0x7bc1f380090536 0x17ec004c0431146)))) (q (q (q (w 0x2f8435088968087 0x8fc2bc815d09aa 0x1a5434685f711e6 0x28ac12f85dd0ace) (w 0xe2c18e85a9011a 0x109c008858f08ba 0x232c21a80fd05fa 0x24218843305e2)) (q (w 0x10d401b80ab8086 0x24d201bc0430012 0x10c21980370cc6 0xe2c2d440378012) (w 0xbf4004843304be 0x1d3c34740cf8086 0xd2a07bc31d1456 0x3fe18e836f0646))) (q (q (w 0x11b44e080b30a49 0x225c26a80ff0e76 0x28ac29685dd01ee 0xe2c18e80ab011a) (w 0x10d407e82fd0022 0x10c421982f11196 0x24d406780370012 0x2fdc56040378086)) (q (w 0x1d3c27c846d063e 0x10e2188433086a 0x242198663006d 0x21541ab8a48806f) (w 0x228c00480ab8602 0x24ba059c03703de 0x2cc0c98c2f01f6 0x24c4213860308e2))))) (q (q (q (q (w 0xf9445f897b0036 0xdc00488a303de 0xd7442a85ec8037 0x3ee43980cf86ae) (w 0xdc0f780091146 0x22fc1ab837881fb 0xa7423788730012 0x7bc1f2801b01fa)) (q (w 0x2d5200dc0371146 0x2405988bf088e 0x2ce01b81ef1146 0x16a442a825f014d) (w 0x8c40f783e90d0a 0x64c30188a31262 0x2445f897b0166 0x163c4ba40a7806e))) (q (q (w 0x228c5ab80a68167 0xde2053c03703de 0x3f621c8ac10be2 0x2a8a07fc45d0011) (w 0x16a4179825f0c36 0x241f482bd0cd2 0x7bc49882311146 0x1184235892f006e)) (q (w 0x3fc07d819301fa 0x6c4518009117e 0xf9401b81ef014e 0x228c1f380371146) (w 0x3b451a4009806e 0x141c25481f502a2 0x10741ac83391696 0x445d283d907aa)))) (q (q (q (w 0x21cc58684710012 0xde09280088037 0x1dfc35e82670809 0x25f417440a78022) (w 0x1d943ca88070046 0xd640538869080a 0x57401b84230596 0xfa400d8313092a)) (q (w 0x11c4004845f0046 0x1ffa00dc873161a 0x59c2d540a78c22 0x24011813313b2) (w 0x3ec490876481f7 0x2322053c869014e 0x1de43a6876908c6 0x1e043be86df0eee))) (q (q (w 0x31c07980a70022 0x108c00480230266 0x6c25a85ed09a6 0x21cc586845f07d2) (w 0x200200dc00905a2 0x29e3fe86ed173e 0x1dea07dc9550ffd 0x275c52740fd904e)) (q (w 0x8c09980ff968a 0x2bb42b341298012 0x4a44ac8609105e 0x21a451480230b1e) (w 0x4b61f4801101fa 0x4b446781251865 0x4a2096c8730012 0x64e011812983f2)))))) (q (q (q (q (q (w 0x6e22f801b0259 0x6c1cd80371485 0xdfc37e401b88be 0x13bc2024037807a) (w 0x27343c2412d8046 0xd601a804683df 0x5740ec82d10ced 0x181441a8471091e)) (q (w 0x15a424b89c10f8e 0x2e4c4ac8609105e 0x4cc2298037025a 0x1ae42c7802310e6) (w 0x4400d872710d2 0x11e004845f07d2 0x2443b82cb1889 0x114c5268605106a))) (q (q (w 0x4b41688032825b 0x134c2bf842b0fce 0x23cc15d8009080a 0x8c01e8a4d0c0e) (w 0x21ea096c58f08a6 0x26b421f41f982ce 0x8c099812d09de 0x15fa118c00908be)) (q (w 0x136a14ec58f1692 0x14ec29e829d09aa 0x100c309429d8576 0x403e42bd875e) (w 0x34c56584bc8003 0x1e400081030816 0x1ca43e187c9057a 0x134c150837b0f5e)))) (q (q (q (w 0xa7401e8a750b12 0x159c486849f0a5a 0x20bc2da89c10ad2 0x18244a685b911e6) (w 0x2e4c4ac86050c0e 0xd34023850b0462 0x114c466886910e6 0x8c00d87270d72)) (q (w 0x442c7845f0266 0x1e5a00dc3e90012 0x9dc20240478596 0x49418d887280f3) (w 0x64c053407d8012 0xf7c628885281a7 0x6c03e845e8207 0x2ba41ea883280fb))) (q (q (w 0x233412f83df006e 0x1ae4008872707d2 0x14b43e38b5b0327 0x15a42b389c1092e) (w 0x2e4c4ac8609105e 0x4cc229802300f2 0x6c004858f08be 0xfa4466825f10e6)) (q (w 0x1f435c80110e4e 0x125c0c987c68037 0x182441785691382 0x233412f858f149a) (w 0x1ae4008872707d2 0x1e4069407d807a 0x34e00480230266 0x64e00883170edd))))) (q (q (q (q (w 0x8c62c787b30f5d 0x9de43a842f0e71 0x8c413b812d1725 0x293c29e853b006e) (w 0x109c30388f30afe 0x182441785690576 0x21cc2248453149a 0x163c45f803d0046)) (q (w 0x16a42fd86b904be 0xde00d819307d2 0xdc03e80791725 0x16a435c825f0046) (w 0x112422988bf07d2 0x6c0c985fb10e6 0xbbc1ca8a4a8037 0x27d452c8008806f))) (q (q (w 0x216201ec01b0f82 0x20f406380f314ca 0xe541df80230842 0x117c01e8133026a) (w 0x1f044fa80090022 0x115c3e840798036 0xf4177840c80fb 0xf600d87c113ea)) (q (w 0x1f343b781ef0dc9 0x3cc41e804108ae 0x4cc2108023018e 0x4422f838b076a) (w 0x2c1c17887c10012 0x1f044fa8079007a 0x54c4a5401b8036 0x28541b88053028e)))) (q (q (q (w 0x1bc560839f07aa 0x2fe4004885508da 0xf600d845d148a 0x4409a883d1499) (w 0x22fc01e406f8012 0x8c41e80bc807b 0x1e600d801107d2 0x2f60048127120d)) (q (w 0x4b63bd81f90ff5 0x1fe437682bb1419 0x7dc096832b0fca 0x20bc2b3852d0a4a) (w 0x181c30488d111e6 0x15c01982dd0c0a 0x2f42368ac107aa 0xf7c00d858f00f2))) (q (q (w 0x117c011883d0266 0x4401e83e90012 0x20045c7876680f3 0x10141ac88551472) (w 0x443c088730046 0x4b600483e90dae 0x20bc2b480bd1481 0x4b440789590c12)) (q (w 0x20f400d858f00f2 0xf41f4845f0046 0x2dec3b240798022 0x17b418682cb00ae) (w 0x210c479857f09a6 0x22843028607101a 0x1bd421582bb00de 0x1e43f68815100e))))))) (q (q (q (q (q (q (w 0x20f4099801b0b1e 0xfa4004845f0046 0x2203cc011007a 0xb2c107412d85a2) (w 0x148c2928225073e 0x11b400480110b12 0x1dfa0f7c45f017a 0x7bc296856701f6)) (q (w 0xcc16e8609105e 0x20f403c80bd025a 0xf422f83e90046 0xf600d80110b1e) (w 0x2d1440288a10fd5 0x2ca03cc1a90a5e 0x1bbc37684d50932 0x1e442582bb13ae))) (q (q (w 0x6c25a89f880f3 0x39c05381290012 0x4cc09a8023107a 0xf400d80090022) (w 0x1e621380788167 0x1e4407832b1001 0x11140118011107a 0x117c1f480e70156)) (q (w 0xf400d80110166 0x134c07385ec80f3 0x181c40688f30afe 0x21a415d806f1142) (w 0x4d437a8b130046 0x6c004858f0266 0x443bf87ed007a 0x1be03c8807102a)))) (q (q (q (w 0x2a5c059c2cb0f29 0x28e437a84d50eca 0x2ac3428445101a 0x2054403806f08be) (w 0x6c00480790fda 0x28e44aa876080df 0xd9c008877b0012 0x53203cc0230ff6)) (q (w 0x261429985d7037e 0x1cd43fe875d093e 0x24342b486ed0f6a 0x182441785671382) (w 0x2ae2c782dd0c0e 0x2ac3678c590ff1 0x7ec24d85e88157 0x75411d8483010a))) (q (q (w 0x306c000846311ae 0x204436a86f50ffe 0x1d143de87f5100e 0x234440c85b50efe) (w 0x18240558765106a 0x1e409682dd0c0a 0xd3401186fb107a 0xfa4439813301ce)) (q (w 0x442c788bf08be 0x1bc01e801b0012 0x1ffc4aa87648003 0x13340ca8bd2807b) (w 0xdcc093845f06ba 0xcc2c7816310e6 0x8c1f4883d025a 0x1be00880090036))))) (q (q (q (q (w 0x33c0538c5901fd 0x6c42985a9088a 0x1e6008883d00de 0x21cc03c80d308bd) (w 0x215403783df10a6 0xfa441e801b02c6 0xf43bf406f8022 0xfa4008883d00de)) (q (w 0x240b18a3910aa 0x600080230036 0xdc201ec15114cd 0x107421183d50246) (w 0x6044fa845f0012 0x102000c0010036 0x4015801b8596 0x22037c0090022))) (q (q (w 0xac00880410596 0xed454c806e80f3 0x2422f813507fe 0x603789f50002) (w 0x1be2368bab0291 0x2042c12706e9 0x4400d80ab87ca 0x15f205ec02b0012)) (q (w 0x33e40789d7168a 0x2bda01ec1490079 0x1f43f040d381e2 0x1b9c22b86e480fb) (w 0x3ee5ba8a0681cf 0x2f6c0ae8493140d 0x25bc22b876f0d8a 0xc7416582d10082)))) (q (q (q (w 0x4409a80230642 0x3fe05580010012 0x29344b88a1f0c0d 0xfe441e832114a2) (w 0x258403e80010022 0x2f421b80e7084e 0x115c3e641238156 0x3ec3e641298fba)) (q (w 0xaec4de82df0246 0x115c04880e70f0a 0x20f42d48193086e 0x117c011804112de) (w 0x1f416582d107f2 0x417580090022 0x3fc0558539017a 0x3ee05e80ff1186))) (q (q (w 0x21207fc1271409 0x2407d8001063a 0x2eac02b8ba4810b 0x400480110606) (w 0x2704053412381f6 0x764529875e814f 0xb2c0ae8bcd0dd2 0x10d4191846117c2)) (q (w 0xb74302894d106a 0xe842108043086e 0xdbc19f806f01da 0xc0c02b8a2b0246) (w 0x4441e80fb0002 0x2405e80230b1e 0x10c1fc80008087 0x117c21a80f68087)))))) (q (q (q (q (q (w 0x2ac07d80bd0002 0x105c35240f7810a 0xbb418e8b2b1456 0x10c05580fb0002) (w 0x21422f4043817a 0x48c21a80428247 0x29c0674043817a 0x574479882f0922)) (q (w 0xb7413d86070c12 0x28ac02b84711242 0x242c78321063a 0x3dc07d80bd0002) (w 0x2f421b84270086 0x2441d880b2814f 0x1f7c3bf88110dea 0x24008883d014e))) (q (q (w 0x2f421b80430156 0x21422f80230b52 0x3ec13e80bc810b 0x10e02180f70156) (w 0x402183f90109 0x41f387c08003 0x1e145e889608087 0xaec22b833705b6)) (q (w 0x1f4020896f0cc6 0x11741f3842301ce 0x163c16582d1024a 0x8c09980010022) (w 0x1dba021c0430012 0x1f6008877108ae 0x21636284570d8d 0x4401583e70035)))) (q (q (q (w 0x1f62015c0010012 0x10c015845d024a 0x301a021c0010012 0x25241158501092e) (w 0xb64079860b11ca 0xa8412c89710846 0x198c26984ef06b2 0x45c3e0807d010a)) (q (w 0x163c22e83e70b86 0x2409a80230266 0x23e2053c0430002 0x3cc03788e5044a) (w 0xf5c5b187d9167e 0xf9c08b807901fe 0x402180a708ba 0x1c62021c0090266))) (q (q (w 0xec43c24079894a 0x4402084570122 0x21409482cb00fa 0x4cc00083e701ce) (w 0x10c0048023026a 0x6440e081ac8013 0x4628384cb0a06 0x1294247818b0389)) (q (w 0x2d8c3a34023980a 0x11741f883e70012 0x2601580430002 0xfdc021c9f508bd) (w 0xac000800900fb 0x3ac07786148003 0xae2718a7e8013 0x1fba042c8690ed5))))) (q (q (q (q (w 0x165440640a79886 0x44a240ab8b26 0x18f45f7879e8167 0x21dc0ad85df0552) (w 0x33e000891a817b 0x258a073c0011831 0xabc41240eb8002 0x96c23440ef86ae)) (q (w 0x16542cb87a681ef 0x3fe5ac879e81f7 0x48e3cd859b0f9d 0x4a63f6859b0f3d) (w 0x4b64858bb70f4d 0x1daa0b1c0011071 0x6460008085153a 0x1e9a0c9c4e30bd9))) (q (q (w 0x449341a990d6 0x20542cd87ac835b 0x165c3cf41bf9202 0x32c57741c58fde) (w 0x7be00086e30e06 0x1b420b8c1710e7d 0x43bd87111106 0x3ec24e87ac83f3)) (q (w 0x7ee000895c81f7 0x1dea115c0011561 0x1832118c7fb02ce 0x9de044825f8002) (w 0x18da13dc0010c91 0x46a13ec65b1362 0x408f411b8002 0xa7600083ca823f)))) (q (q (q (w 0x104a08ec0010239 0x420742af8002 0xb6600083d0857b 0xf3216fc00107a5) (w 0x420a42e98002 0xc06000836a85fb 0x239a18bc0011275 0x436e432b8002)) (q (w 0xd2e0008a5a866b 0x2a7a1b3c0011539 0x451f43698002 0xdc6000859086d7) (w 0x29ca1bfc0011171 0x443343a98002 0xbe600082f88763 0x4821e0c0011529))) (q (q (w 0x404741218002 0xf1e00084a0811f 0x10420d3c001034d 0x42e643c98002) (w 0xf3600089428797 0x29e21e8c0010d39 0x460143d38002 0xf660008b8087af)) (q (w 0x307a1f5c0011501 0x425d43ed8002 0x102e00084ce8807 0x2e42206c0010bc5) (w 0x429b440f8002 0x104e000872e8823 0x2ab220ac0010b75 0x4582442f8002)))))))) (q (q (q (q (q (q (q (w 0x10e600085fe8867 0x462224c0011825 0x453841198002 0x6000826888a3) (w 0x462134c9570761 0x165c3d441198116 0x26ca229c9131026 0x30d42848bf3031e)) (q (w 0x13cc272846d094a 0x2445188658831f 0x1dac3d1848102ce 0x115663186c10f3a) (w 0x20040488259135d 0x1f8436b8a1b0f02 0x1c0a22ac4550b2e 0x318c36084579136))) (q (q (w 0x4541678c410b2e 0x7c40198455058e 0x2c941fd83e71646 0x116623081f707ee) (w 0x24432b8a8d05b1 0x1b043b587a30902 0xb44620445b98c6 0x23c22d845d8b2e)) (q (w 0x814101804108aa 0x2c941fd83e708b2 0x2aa423081f707ee 0x140c23684970962) (w 0x198c0c785070e36 0xfdc1f385270a46 0x23437f418f87f6 0x165c3ce408d9822)))) (q (q (q (w 0x192c14e42058fc2 0x116650d880108ab 0x165c63184550f45 0x2aa424b820508b2) (w 0xfdc1f3846d16d2 0x28dc381445588c2 0x108c22f80c7024a 0x277425e8327038a)) (q (w 0xba431c863510c2 0x1e943cd876b0122 0x28dc38b445b8d82 0x108c22f80c7024a) (w 0x277425e8327038a 0xba431c863510c2 0x1b5c3c087d10122 0x116e22d85971012))) (q (q (w 0x116c1b981e712bd 0xd642848bf3040a 0x30d423584d309e6 0x198c22a871b094a) (w 0x2c941fd83e708c2 0x11560c7838107ee 0x123442f83110285 0xf9c2528079091e)) (q (w 0x122e1f38644890f 0x5fe0f1824502fd 0x444248c2cb0271 0x5640e4820f0102) (w 0x89c16886508937 0x126c1dd81f5044a 0x91c02e8026844f 0x5fc11382cf059a))))) (q (q (q (q (w 0xce428384b1028e 0xd641ad8b4b0836 0xc5403a8b2507f6 0x117c1fb83e70916) (w 0x41401a40278cc6 0xd628383630396 0x1c0a02ec2431109 0x46c082c7170b2e)) (q (w 0x234174863910c2 0x12c41dd82030082 0xd4279805d0ae2 0x108c0638299024a) (w 0x117c3318af3004e 0xe041fb8b2507f6 0x63c2928075090e 0x9e1f3845510c6))) (q (q (w 0xd63c085970ed5 0x17636085970dad 0x5fe40085970f45 0xc020c7c1330dc5) (w 0x2ff433242278c4a 0x123c0cf8461097e 0x26540f9893f0066 0x134c28487a50f06)) (q (w 0x15ac1fb85470a06 0x9343c04243804e 0x237416c80830122 0x147417984bf0cc2) (w 0x123c249819f08c2 0x1d2c0f9818b0066 0x81440486d70f2e 0xfec1f382430b2e)))) (q (q (q (w 0x2c94284856d0a8e 0x15ac28184d307ee 0x18c2f44243804e 0x12fc10c802900c7) (w 0x277416a80c3047a 0x18d430785b70bee 0x24412c82d90c72 0xb1c23082f3006a)) (q (w 0x62c019848f0926 0x1b5c3a5818503e6 0x8143df87f71012 0x18a10cc5090b2e) (w 0x30c11e80290436 0xd94214832c80c7 0x175c1c2845b0766 0x187c01480c10b46))) (q (q (w 0x18c12985a5029a 0x17dc2db86311696 0x6640d084bd0c72 0xb6431a89dd097e) (w 0x1dac28184d30122 0x1b043d2846105e6 0x1eb43d087250f32 0x123c24982c7040a)) (q (w 0x6140f9818b0066 0x2c8c24383a48053 0x864014800f0776 0x140c1a684d30486) (w 0x14b41fd83e70cc6 0x9c2b585090a8e 0x198c49e83f7164a 0xb62007c0270ad6)))))) (q (q (q (q (q (w 0xa6048816711da 0xa43b582cf08ad 0x814360817f18c6 0x18e4ca81f30066) (w 0xa462082cf0f01 0x1d2c50d81f30066 0x165c102817f0dae 0x140c2798b2b00c6)) (q (w 0xf9c33185091696 0xa72019c3fb07ee 0x237406380a71432 0x75c49285e102b6) (w 0x18e4048c310f2e 0xfdc592800f0065 0x2da4013856b0a8e 0x2f0a007c0270ad6))) (q (q (w 0xc02013c8630a8e 0x1e6a019c2f50ca6 0x1aaa060c7d10b2e 0x218408f40c389ce) (w 0xfc400741858c72 0xb1c01a400f88a6 0x23c0bf802900c6 0x6540f740638b2e)) (q (w 0x2f43d284cd059e 0xd4163878301aa 0xbd402e81c50052 0x1b8c3d6817f0182) (w 0x1c6c3428b2b040a 0x109c1fb844507f6 0xd6007866306ba 0x414065808b1149)))) (q (q (q (w 0x1b8c01a808f05a2 0x3040bf8205038a 0x11141fd805d1656 0xd7438d83f70d0a) (w 0x18a01ac00f0cc6 0x5fc17a8aa1099a 0x12c4060803508ba 0x1c6c0d585031656)) (q (w 0x198c222805d06ba 0x8141fb83fb0d0a 0xb7a01ac3e7001e 0xfdc4fa406391be) (w 0x11fc01ac00f006a 0xbd4014400f801e 0x2f645483c88053 0x5fe28f881d10f9))) (q (q (w 0x47a0d5c2cf0ef9 0x207408e41ef8106 0x86e06488450433 0x442121c2cd011d) (w 0x32408e406980d2 0x2b6056811e8223 0x2ee002800b0175 0xbc00a81871741)) (q (w 0x4740ec81d700ca 0x87c43085e7023e 0x1961ce8a5c802b 0x73638d81cd14a9) (w 0x91e0cf8361102d 0xb6a129c1890945 0x5630782dd002a 0xba214cc8f30751))))) (q (q (q (q (w 0x67c1e04185830a 0xcb6045811e862b 0x8ac36982590355 0x166c00041ab87de) (w 0x1b4c19cc2670003 0xef41f883f31022 0x15c4244836e86b7 0x28aa116c551045a)) (q (w 0x4241624385863a 0x117c1b1875b0522 0x132411688bf0412 0xbac19984e90bfa) (w 0x3cc21141098cc6 0x63e215818e81e7 0x2d605a80af1165 0x46a116c38904f5))) (q (q (w 0x221c381406380c6 0xece1c482fc84f7 0x23a1e4c97705bd 0x23bc51b441b83e6) (w 0x11561fd86d70116 0x12945b484710e31 0xfec1f38c4108af 0xdbc179889a88b7)) (q (w 0x2d8c44381c488bb 0x4cc38b845b08ba 0x81401a850b11a6 0x6fc1fd805d07ce) (w 0x32c22a445b81f6 0xd422e8b63038a 0x1bdc07d83e7040a 0x6fc1fd805d08b6)))) (q (q (q (w 0x116c053804688ab 0x6fc5b18455020a 0x21c10e85e8808f 0x144c28c808f02c2) (w 0x15c24184c30966 0x211c4ee88dd0cf6 0x190431f82f305f6 0x118c02382fd10de)) (q (w 0x71424b89050712 0xccc5b188091696 0x81427e80350646 0x198c1fd805d07ce) (w 0x3ec3fb87bf037e 0x156a023c455020a 0x257c0fa857102ae 0x28e425281cd14aa))) (q (q (w 0xd42858047150a 0x3ec0df83f707ce 0x2022023c455020a 0x125c22c84630992) (w 0x140c1c4880108de 0x27d41ae81c50e36 0x8141fb80350a16 0x3ec0df866307ce)) (q (w 0xb4409c4057808e 0x12c40e581f502c3 0xfec281850706c6 0x3ec0df866308be) (w 0x24743a181c48397 0x72c26984e51012 0x81401a850b1002 0x11c060845b07ce))))))) (q (q (q (q (q (q (w 0x3ec0df866300ae 0x3ec01a850b08ae 0x15e02381bf07ce 0xca0e5ca1109c1) (w 0x118c019c503092e 0xc8c06080351012 0x15c1ac871b1002 0xf9c10280fb0cc6)) (q (w 0x1e5a10ec047037e 0x71442d80a70022 0x2004237821d160e 0x15c19183590e36) (w 0x142c22d80470182 0x198c1f38205006a 0x302008c0fb037e 0xfdc1f88aa90c46))) (q (q (w 0x165c5b484a50f46 0x142c58381c50022 0x81433180fb006a 0x117a023c1bf07ce) (w 0x15e2cb8427031e 0x12942378ab9008d 0xd42858b6909ca 0x11e07d81bf0cc6)) (q (w 0x73452a85c5091d 0x1e6c5958a39094a 0x63e1f38323064e 0x174259809111ed) (w 0x814008859707f6 0x6fc07d803507ce 0x18f40c782bc843b 0x1e9402b821d0c62)))) (q (q (q (w 0x11c23880110b2e 0xf9c10283890a16 0x15e0df80fb006a 0xd402b88870209) (w 0xfec02e83e7040a 0xca02bc0fb037e 0x118c3a1832306b2 0x81401a850b0f46)) (q (w 0x165c02387a507ce 0x198c02b81c50022 0x1e406080fb037e 0x142c023847107ce) (w 0x18bc0df80fb006a 0xf9c3318057038a 0x6fc07d80350a16 0x141c0f388948023))) (q (q (w 0x22fc178890709de 0x4b41ef83e518ba 0x1e0a019c01107ce 0x166c3c1403583f6) (w 0x166c40840478f2a 0x16743d440578f52 0x12bc549405d9016 0x141c52a850909de)) (q (w 0x7fc2de407995ae 0x3ee1fb812c8183 0xc741ba81270271 0xfe4008843508be) (w 0x201c2cd87a4820b 0x11c15f80e8831f 0x55c0038081175a 0x4404781f500b2))))) (q (q (q (q (w 0x2acc2cd89948103 0x394034842081d3 0x15407482c102a6 0x19740c7808103e6) (w 0xfdc21a83f9020a 0x134c1768375128e 0xcfc191831d1456 0xc8428184f10072)) (q (w 0xdbc26c80fb0022 0xe6008831d01f6 0xe2c08381250271 0x441df858908be) (w 0x206168808e80d3 0xbc41da80691705 0xcc4008803911e2 0xb144b9852480d3))) (q (q (w 0x4e4079869100de 0x45c5ad810709ea 0xbc422f8b170a86 0xfc42118b3f0e8e) (w 0xcc09683fb086a 0x1be03480110072 0x2cfc1da8b27074d 0xe401988f113a2)) (q (w 0x1be03780690022 0x5440a7815301d1 0x10d4552885f167e 0x1a6008806900de) (w 0x226c36a859b0d81 0x4e42c482bf022a 0x240c178838b077e 0xcc027804d112a)))) (q (q (q (w 0xe400888bf08be 0x226c093871480df 0x4162cd83f30daa 0xd8c09b8b870a0d) (w 0x22fc17883ff09de 0x166c08287de820f 0x226c0938702820b 0x4143ce86c1024b)) (q (w 0x2a14037810707e6 0xdcc1b782f30066 0xe400888bf08be 0x2a145b282f080df) (w 0xcc01c806f07e2 0xbcc092406f8022 0x1e74360836f06e6 0x14a41fd80330b3a))) (q (q (w 0x416037812d0022 0xbcc44d81270e21 0x1f6c368836f06e6 0x4b41fd8529020a) (w 0x1be019801100de 0x19f44ee84ff0979 0x271c289410588c6 0xe242318105020f)) (q (w 0x198c1ac85c300ba 0x1e7419180110f4e 0x1a14034879f0066 0x72a082c03900de) (w 0x6640d08087002e 0x12cc02f82bd06aa 0x2a3432184bd0986 0xe2433e867f13ba)))))) (q (q (q (q (q (w 0x13bc34b8078810f 0x2a2403480330022 0x1e8c0348033020a 0x74c01c806f0d0a) (w 0x271454440798972 0x1e4092c12d020b 0xe401980110972 0x4b203cc06f00d2)) (q (w 0xccc5a982f107e2 0x53e03780390022 0x170c02e82d104f5 0xfec33186c106b2) (w 0x1e7c019879d0022 0xe4037868500d2 0x53c3d28079011e 0x2a1c353834880f3))) (q (q (w 0x1a1403480330022 0x1e40a7803900de 0xcc008814f024a 0x1e603780690072) (w 0x44096814f0209 0x1bc03480390066 0xe434286a6820b 0x1bc08286630022)) (q (w 0x23c0438106824b 0x200c3dc873d0ae6 0xafc2c340878712 0x20a428987910a5a) (w 0x18e431888610cf2 0x1c4409c808b0966 0xe24231808705a2 0x1fec368880300ba)))) (q (q (q (w 0x170c09287db0fd2 0x53c331852906b2 0xe401980110d0a 0x1674037832300d2) (w 0x1e608283fb00f2 0x4cc37a859b0dc5 0x21e06a80db1206 0x1624082c2bf0921)) (q (w 0x21c43741078022 0x41c08a80470712 0xb344f3808e824b 0x63c0238087041e) (w 0x149c4b98a9109a6 0x15c2c482a1076a 0xfc1ba82f3024a 0xbbc1a4800b148a))) (q (q (w 0xfcc0a780690252 0xfc4019806f0646 0xa3c1df83bd0022 0x49402b85270b12) (w 0xfc1ba8a4505e6 0xfcc0a783490252 0xefc1de83b507e2 0x1a4019801105de)) (q (w 0x42092c06f0646 0x3a20a8c12d112a 0x12a40a881f113c2 0x1a141ac85070a06) (w 0x4409683ff0716 0x1e403780390066 0x16743c14125824a 0x167437141518f22))))) (q (q (q (q (w 0x35443741538de2 0x16743f441998712 0x167438141a18f3e 0x36c32e81bf8e22) (w 0xe240cc886f02a6 0xbcc082811502a2 0x11c402e856b091a 0x6842e185850b16)) (q (w 0x53c3318b6506b2 0x4941fd868508be 0x1a4037832300f2 0xce00880330072) (w 0xe6368859d0d81 0x1a63ce859d0fb5 0x1e72037c9f316a1 0x198c0c740799212))) (q (q (w 0xcc3318122820b 0x15e2298056824b 0x1e8c2cd86630ffd 0x11c0438288829f) (w 0x12f4332828f0b62 0xc9c5228abf08c2 0x4940198a4b0252 0xa8454884d3020a)) (q (w 0x149c0fb83bd0b12 0x441778b53077e 0x1daa0ccc3b507e2 0x1dfa0e2c6c10122) (w 0x7142cd86d50122 0x21c08380468397 0xefc318863d05fa 0x4941938a4507e6)))) (q (q (q (w 0x66402b8389020a 0x292c09483df00f2 0xef417783b516a6 0x41e1f880110066) (w 0xb1c023808713cd 0x233c2c484d30542 0x4141938a45077e 0xbcc24a8177011e)) (q (w 0x12cc0e5847100be 0x41c2a6814f07e6 0x15c1ef8079024a 0x2d4c52581290332) (w 0x4401983bd076a 0x212023c2ef07e2 0xc8438c4085907a 0x2aea043c2f110e6))) (q (q (w 0x109c15e4107886a 0x18c4269863d119e 0xc9c2a6891d0712 0x53c03c81070252) (w 0xcc091801110e6 0x111c5864107831e 0x1dfc2cd876a824b 0x41c2388086831f)) (q (w 0xcc008812516a6 0x198c02bc057008e 0x41c22386a6820f 0x317202bc0570022) (w 0x3c023801108f6 0x41e19080570a16 0x6663ff859b0f45 0x6642548ad501d1))))))))) (q (q (q (q (q (q (q (q (w 0x2784285800f020e 0x140c00880570b16 0x124c0ae881e820f 0xcc0918029029e) (w 0x11c178831d0642 0x1e40e58085031e 0x142c007838b10e6 0xe2c36a802980ae)) (q (w 0x53e02b850b001e 0x22c05682c71355 0x1b54047887300f2 0x15c285800f0716) (w 0x2b41678902815b 0x4408384ef029e 0x23c02b850b001e 0x1b041678028815b))) (q (q (w 0x23c1c580ad0b36 0xa6008810709de 0x226c0ae849318c5 0xa4481808b113e) (w 0x21cc03c80330246 0x11c178831d0642 0x2b42cd86c1011e 0x4408384ef0716)) (q (w 0xa602b850b001e 0x152c2c482c102c1 0xa44a381f301d2 0x13c4277838b05e2) (w 0x3c0088047020e 0xa622f80570a16 0x12a42c581c9118d 0x223c56b88fb15b6)))) (q (q (q (w 0xa45818c5d09c6 0x142c0078011008e 0x267c047402980ae 0x11840ae81e3097a) (w 0x21c4a3849309a6 0xc74190804700de 0x41421a8129064e 0xa445f8b03088e)) (q (w 0x142c00781230022 0x218a007c03300ae 0xc84007846d0b06 0x22fc21a8bfb1606) (w 0x4402380570052 0xa6166877a801f 0x234164882902a1 0x199416681bf10c2))) (q (q (w 0x134c23084bd05a2 0xfec1f385c311d6 0x4b41f882f1088e 0x1004008800f01f6) (w 0x54c3148588808f 0xf9c03485eb1052 0xbc422383fb0072 0x3c07d812d07e2)) (q (w 0xb440df40578022 0x1c642b5800f00ae 0x4b41f3803306fa 0x16743fd4057801e) (w 0x18d431283c680df 0x1e6193838905d2 0x167427f891d0f45 0x18e4430805700f2))))) (q (q (q (q (w 0x12e4238803305d2 0xc9c023805d0712 0x3c09683e700d2 0x15e03787a2808f) (w 0xa42ce82cd0389 0xf9c03480470122 0x3c09683fb0072 0x1be007865e808f)) (q (w 0x167403cc2cf0ef5 0x22c04881bf00de 0xf9c03483fb0072 0x7e2043c00f025a) (w 0x21841fd82cb058e 0xf9c03482e90c72 0x5441bd800f025a 0x21c023808f033e))) (q (q (w 0x4b41f380690712 0x18e42f381d7001e 0x1a41c4808705d2 0x23c007812d07ce) (w 0xb1c0a84087808e 0xb5412c88770ef6 0xa841fd80390f4e 0xbc40088447022e)) (q (w 0x3c09680fb07e2 0x199430785e706f6 0x23ac2698461097a 0xf9c043805d0b86) (w 0x4b41f882f1088e 0x1004008800f01f6 0x11e023808f064e 0x54406382a102b5)))) (q (q (q (w 0x1d1c0798423022e 0xbc4008844707ce 0x3c09683f101f6 0x199c17b859e810f) (w 0x3442f2896d0c4e 0x2eb443b81b7019a 0x15cc0a882c502b6 0x4b41f380690022)) (q (w 0x3c0a987b90e7a 0x27842c582cb0542 0x21c19183590cba 0x4422380470342) (w 0x4b41f880fb05e2 0x21e2ce8081001e 0x31c17488df0235 0xd6458f84230702))) (q (q (w 0x15e2468056815b 0x284c33c851308c6 0xe9c17480070c62 0x11c402e80330702) (w 0x15ac29684b90b86 0xe404580ad0b0a 0x1a404381bf07f6 0x111c02381a107ce)) (q (w 0x4407d83f105e2 0x15a074c00f025a 0x31c08c82f305ea 0x11c42b580e90bf2) (w 0x22c05685c30b0a 0xf9c0348087037e 0xbc422383fb0072 0x12e407d812d07e2)))))) (q (q (q (q (q (w 0x4400780470342 0x16743e5404780de 0x1e2019c0330f36 0x18e430782d504b2) (w 0x24403c40578b3a 0x221c0df80570966 0x17458382a10342 0x200c27485c30b16)) (q (w 0xe41f380690b3a 0xfc4178844707f6 0x11c00880fb025a 0xca008c00f0066) (w 0x3e008800f0cbe 0x16a008c1ff0481 0x189c180403385a2 0x11e27886728073))) (q (q (w 0x15e277869f05e1 0x17043c684110ed1 0x1a61c482de80bb 0x270c07781c30b15) (w 0x19ec1bf406f89e2 0x252417c40878a2a 0x3be04582e881d3 0xdc2079ca8d05bd)) (q (w 0x16bc08e40fb802a 0x20fc1d441058762 0x4660b58370820f 0x23a091c323055d) (w 0x3c16e41298592 0x53e4ee82f8825b 0x13542ca816314f5 0x54e09a88bc82a3)))) (q (q (q (w 0x6c38387d501f5 0x1d5c3ce872d0f62 0x1544192401b801e 0x134c0d2415b82b2) (w 0x104164801a82c3 0x10609b88228037 0x15fa0b5c1630c09 0xd5c1b7418f8532)) (q (w 0x3c436879e8333 0x69606481048343 0x6b20dbcbfb119d 0x72615381bf801e) (w 0xf4a0c7c2a9031d 0xc7434241cb8a5e 0x7c61b9837508be 0x2d3a081c3e50205))) (q (q (w 0xea20fcc26b04de 0x53c2614205801e 0xb643e98708829f 0x96c3c1421d80be) (w 0x8ac381426f8f2a 0x6843c4427b801e 0x1fa406d87908343 0xa6615481ac851f)) (q (w 0xf0215fcbff05f1 0x22b445d42c183fe 0xb762ca83b085ab 0xbb616c88db17b9) (w 0xbde5ee88d510f9 0x1ea416781fb0ef9 0x5ae0b5887c85f7 0x204c3d480cf0f25))))) (q (q (q (q (w 0x15c38d43258596 0x1c6202bc10908e2 0x129400784710356 0xc943d4835b00ae) (w 0x129444782fb1022 0x15e17d8811064a 0x1be5a9806f1849 0x103a0d5c2cb05a2)) (q (w 0x6ac1a4c805033e 0x15c23787fd02ce 0xb2c3c982cf0efa 0xb440478325001e) (w 0x6ae1a4879280af 0xc961b2805715fd 0x70e2c581c30995 0x204419281090f99))) (q (q (w 0x1e4c067881305f6 0x162a084c7a90596 0x31c087855503a2 0xa3409884ad089a) (w 0x56c369848f15fa 0x16c412c815d046a 0x8ac20786f30542 0x67c1e6842f06e2)) (q (w 0x1df40848471100a 0xbec408800f059e 0x15c40580cf1026 0xb4404782cb0f26) (w 0xfd436941098f52 0x8ac15082590412 0x204c17d8811085e 0x59c0d58793019e)))) (q (q (q (w 0xb3c3be81090ffa 0x3c02b880b0f52 0x43e16582d1011e 0x110426881230fd5) (w 0x24b432181950506 0x109c21783b1081e 0x1ff40b381ab021e 0x33c409810908de)) (q (w 0x3c3d480571016 0xb2c047877d0f26 0x204a02bc2d1059e 0x1e4c49682a90896) (w 0x23a084c00f035a 0x3c07d410f81f6 0xb34049877c8247 0x2cc08e876301b2))) (q (q (w 0x14040c485a50246 0xa94151858b09a6 0x204c33688610542 0x58c1b8822b035a) (w 0x1d043f987bb019e 0x3c3c980570e26 0x3c15f40938212 0xa9406b811c81b3)) (q (w 0x218404c825104ae 0xdc4059822b035a 0x138c2274099801e 0xd5c38d8adc81af) (w 0x138c26680d705e2 0x26a206bc9c308de 0x138c5738ad7094e 0x35e4e1846f01ae))))))) (q (q (q (q (q (q (w 0x35c084c1df15ad 0x35c14c881281af 0x1eec087880b001e 0x15c38987410fe6) (w 0x2643be40d7801e 0x201406c8763059a 0x1fcc3dd809301ae 0x1e4c02b87130e82)) (q (w 0x86416d40938f52 0x43e2f98ad681af 0x9da0d5c089023d 0xfe442941d184b2) (w 0x2741e4421987e6 0x9de0d68702846b 0x1a2043c463010d 0x3c1d8406985ea))) (q (q (w 0xa3608f87108507 0x23a14cc2c70f05 0x151c61a42fb802a 0xb343b4432584da) (w 0x1c603881448693 0xd2a0a2c8dd06fd 0x21c3d442d585aa 0x21e00787a50f46)) (q (w 0xbc21aac1f3154d 0x10f4586435b928e 0x15241ca852686c7 0xe9e5b8850686eb) (w 0x110a1d4c5430a45 0x167416d42ef85de 0xf06225865c877b 0xd1a1e3c35d09ed)))) (q (q (q (w 0x167412f43479246 0x5fe2cb817e8793 0x86217bc59705ed 0x1448c421987f6) (w 0x8761e2821c879b 0x91a0c8c00f0321 0xd7405641bb8376 0x91e00782da815b)) (q (w 0xf4e08f881b0c0a 0x63a0e5c5930395 0xf9c081418f8b2e 0xfc600784128207) (w 0x2c621f9c13508bd 0x50a209c58906ba 0x273c37f44438d12 0x114e1898b5c889f))) (q (q (w 0x10d40db83930845 0xe4e4b983ba836f 0x13942838bbf0a05 0x2243b943bb85ce) (w 0x99c3ca44558d92 0xf5c5be44578d7e 0x113e227871487af 0x2032137c26f0ed1)) (q (w 0x11663bd87a704b6 0x157222dc3bb0055 0x73c2e143bf877e 0x145c08e41cf822e) (w 0x121e075878288bb 0x1c0c244c00f0f3e 0x12460528076891b 0x249437082bb0f2d))))) (q (q (q (q (w 0x126e2a58b5e8927 0xa72024c0490dad 0x30fc268449d85ea 0xf942f6449f8992) (w 0x3c407688b28943 0x12a604e83c88947 0xe42257c38105d1 0x12c624f83918a8e)) (q (w 0x12d635a82670e29 0x6a13ec1ff04f9 0x2c8417c44bb87ce 0x18ec15744bd88c2) (w 0x201a16dc0d505b6 0x130e3d28779137e 0x1b82113c22705f1 0x30043c480cb181a))) (q (q (w 0x12ae25588be8197 0x132e37282a70f35 0xd7a267c19f0829 0x19e445589e31392) (w 0x1eac61086d489a3 0x2f7c36444db801e 0x139e53b877289c3 0x520f9c1f30a09)) (q (w 0x1fc43dc84f3801e 0x9da27ac7a70e7a 0x1abc3604277801e 0x189417c44f78f36) (w 0x13fe1fe887289f3 0x1b8a240cc490901 0x1692282c6b304ce 0x145e1288257132e)))) (q (q (q (w 0x7f2073c19d01cd 0x61c24141fd812e 0x13ac0e145218312 0x13ae23580728387) (w 0x14ce3c784630f19 0xbc229bc36316a5 0x22ca1c2cb2d070a 0x1972052c0a50152)) (q (w 0x43c0fa40a9888a 0x3b4500410f95ae 0x14e63cd88f50742 0x89a05ac0b51839) (w 0xca113c00f13f6 0x14e41b28227178a 0xb2c59a40338646 0xcc21283a10096))) (q (q (w 0x1272019c46b1376 0xec42128a8d0702 0xcc3d182270646 0x14e4007879d0256) (w 0x128c5b980b48067 0xce019839b12a6 0x1e8c025c00f0821 0x23c00e89f1016b)) (q (w 0x14647b801f00a2 0x46c3b580db0531 0x3c1b888610822 0x1dac16384868237) (w 0x23c08d809d0257 0x1e7c0288703001e 0x7c4f887a30f3a 0x51416f411b803a)))))) (q (q (q (q (q (w 0x27427c83010612 0x1e6c63182cd0ed6 0x3c3ce811b00aa 0x27c400987250f42) (w 0x144381801d003e 0xb24244411b8f3e 0xc5a14cc0510e06 0x4ac36081670112)) (q (w 0x1e8c0078299011e 0xfa43cf80510e06 0x7400f89f10236 0x46c00f8a2a8237) (w 0xa661cd89528257 0xa642128323044d 0x3c0a2849c85bf 0xb1c21b8964828b))) (q (q (w 0x29a4191876b083a 0xe0416f80c70d62 0x1e7438187a3028a 0x4ac3cd8c630532) (w 0x27c408d829900a2 0x22ca00ec01d003e 0x1e6a00fc03b01ca 0x10941918a01044e)) (q (w 0x7e00e801f00a3 0xe84459843717c5 0x11ec1e2801d003e 0x46e0d28782803f) (w 0xbcc11a876b058e 0xcc381800f1456 0x10941c0801f0dc6 0xd3c197412b807e)))) (q (q (q (w 0xc31080c90d62 0x32403180950136 0x1c0c20087250f32 0x8d43b540638dc6) (w 0x318c0318783058e 0x10941c0812b0f36 0x1c0c25c802d007e 0x7c23d83c50066)) (q (w 0x22cc1d08050805b 0x11ec1e2801d005a 0x22cc07a811a805b 0x7c371802d0076) (w 0xcc381801d001e 0x9042fb8370803f 0x277c0fb809d02ba 0x1a8c500852b0ed6))) (q (q (w 0x26ec45983a109d6 0xf1400f87a308d6 0xcc381801d001e 0x1b42758c1c803f) (w 0x11ac4dd8b9d1166 0xb600f879d003a 0x3c60e80830165 0x7c3ce80330e06)) (q (w 0xc6451983848067 0xcc01d88b300d6 0x7c3ce839b003a 0x3c059401d805a) (w 0xb61e887a6803f 0xae2718ae10055 0xbf2019cacd1115 0x1e9201fc38901b6))))) (q (q (q (q (w 0x1463c1800f057e 0x18e166808f058e 0x3c19e80eb0f3d 0xb3c38182c70f06) (w 0x18e4598aa500c6 0x1f8c3f98ad90fa9 0x104a035c47908e6 0xccc59a40958a86)) (q (w 0x2ce51d86628137 0x1b5c38b8c27146d 0x198c342875281eb 0x6b41508aa507ee) (w 0xa0c2d780cf01ea 0x1c0318115001e 0x1c0207ac3fb000a 0xfec07a8c0f003e))) (q (q (w 0xb1c05983e7059e 0x2e605c84188167 0x3a626a80e90ca9 0x263a07ac3811331) (w 0x58c345411b842e 0x1b8416386de8257 0x1bd437180cf03f6 0x2e941ed8b98828b)) (q (w 0x345918bd6842f 0x141c0f081b2801b 0x25a419984e50186 0xe7c0578a5c8187) (w 0x241c029804d0292 0x786128846880a7 0x12fc5ea850d0a7d 0x16c41f689dd055a)))) (q (q (q (w 0xaa40a883af06e2 0x66c26a818f06a2 0x183c234825706a2 0xaa40a883af06e2) (w 0x1ef43a284d5031e 0x201c27e80ab0fea 0xdc430781e10f2a 0x2ae3ca84fd0156)) (q (w 0x10a049c2c90125 0x98c115404387f2 0x15e02b8712831f 0x43e0878ad51515) (w 0x1fcc00780fb0f51 0x15c3b187410f76 0x3ee02a895080af 0x8f20cdc35309bd))) (q (q (w 0x17dc04481210502 0x24c02b41e186e2 0x22ec456811080af 0xc3c02a83768127) (w 0xa041b34055867a 0x89e00781210232 0x1e0a11ac2cd0ea1 0x354371426390ee)) (q (w 0xa1619182848533 0x142c4298c4707a1 0x12f456042ad8daa 0x7b459742bf8ae6) (w 0x162c3ad84cd0c66 0xafc36b88bf09d2 0x1b3424c82ad00ae 0x21541b982f307aa)))))))) (q (q (q (q (q (q (w 0x21cc1f28333016e 0xf9c36a859907be 0x2c4453a40b78d8a 0xf440b1852d0cda) (w 0x1b4424c859907ca 0x1b341f386d50df6 0x1b3c2c980e883db 0x1b42074c3e70daa)) (q (w 0xf9c1ac80e90bda 0x1b5c366887307ca 0xe641b740e983da 0x7b423683df0d8a) (w 0x1202074c0e907ce 0xf4417c8531108e 0xf1436585990932 0xf9c36a8873069a))) (q (q (w 0x6e444c41ed80ae 0x158c2bd84bf043e 0xeac345869b13ba 0x72c1e5816305f2) (w 0x134c2978593066a 0x1adc4e285ed0dae 0x118c36a834d0d86 0x7b436841b98d9a)) (q (w 0x3a402b84630372 0x21cc1f383e50d9a 0xb3c48c40e98d9e 0x2d044ff81e50373) (w 0x11c45698c2f1762 0x241c18683e70a16 0x1b1407488550662 0xbec35a41e590e6)))) (q (q (q (w 0x117c09381e70d82 0x1b2c36186b71682 0xcc41b8890706ae 0x21cc36280e910aa) (w 0x146c0f78a5c83cf 0x294c35a86d714ea 0x1b445ae846100a6 0xbe443089dd03ce)) (q (w 0x1b3c1f283e706e2 0x21541ac8323061a 0x15c43986c501d2 0x1b42029c00f03ca) (w 0x1b14029829b016e 0x2de1bd805387ce 0x2dc36884e50941 0x1af205bc87307ce))) (q (q (w 0x1b0452382c703f6 0x11ac47d81c103be 0x4ac2b140e989ca 0x214c36b852f0b26) (w 0x1b541f280e900ae 0x141c1fe849707ce 0x2dc1ef887309ca 0xf6415d86c081d3)) (q (w 0x1b5c3598b0100ae 0x22fc22289f506ba 0x1724537412b884e 0x6f443a85a5070e) (w 0xae436041c18a5e 0x7040e584290c32 0x1b2c36186b7043e 0x6242cc837f0cf6))))) (q (q (q (q (w 0x21d42eb811a8383 0x15f42bd842909ba 0x1b2c36186b70382 0x19ec0b1869b0a5e) (w 0x46e0c4859906fe 0xf54289846116b9 0x46c3648a330702 0xdfc345867b0ac6)) (q (w 0x15c297833502c6 0x11ec25c8873069a 0xf9c36a8599016e 0x2ba208dc0e90da2) (w 0x15cc08d873707aa 0x2dc1ef83e507ce 0x21452740e981d2 0xa440d982cd0d82))) (q (q (w 0x23ec15081c30676 0x162c235852d0992 0x1b5c4298b5b09d2 0x2dc09583df01d2) (w 0xf9c36a805306ca 0x5205bc3e510e6 0x1b0436586c30d6e 0xb2c35a82c90d76)) (q (w 0x236200ac00f06e2 0x46e29680e98736 0x15ec24b898d0da1 0x15a095c56302a2) (w 0x14b429780e981d2 0x1afc1f386d50256 0xdc42d883e513ea 0x540b1869b0d16)))) (q (q (q (w 0x1b02095c0b70d9e 0x5435f812b0552 0x6dc1cd8b828257 0x15a0c4c3e507ce) (w 0x20f40ff836b0236 0x133c04782cd0d7a 0xdc42d886d507d6 0x162c27783288237)) (q (w 0x21cc1f3811b0542 0x5435f80530d9e 0x31c1f289f5016e 0x1b0409586d70312) (w 0xb3c5f6411b801e 0x1b0436a8001010a 0xf9c007837110c2 0x46c36480150d7e))) (q (q (w 0xb6a095c3e5117e 0x1ad20c4c2a90856 0x62435980a90296 0x5435f83e50d82) (w 0x14c08d86c9064e 0x1b5c2c980b70d9e 0x561f386d50256 0x1b5a029c2b307b1)) (q (w 0xacc1f540b7819e 0x101c083411b8b2a 0x14bc0ff83d90866 0x52e4f880568257) (w 0x103204ac09500ad 0x2e7402b4189833e 0x7062a9801a836f 0x520efc3e70b5e)))))) (q (q (w 0x10d421041e58112 0x7b604486be83cf 0x15a0f7c36f0edd 0x1184288829b8a56) (w 0x19ec48a42ad8702 0xafe5ad86628573 0x134216dcb0100ad 0x224402b42df884e)) (w 0x7960f28c0885f7 0x6b217ec44f04f5 0x3c3c887a70352 0x9a60078268835b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139531660124495928),(1,15089733908562725388294),(4,8855279415932480438384),(6,9187564043223227007144),(7,129),(8,11437499272096353927190),(10,14429650968),(13,14362787926),(14,1094503916765306944),(15,253974),(17,9187564043226314096814),(19,616567590146571189319584022696),(20,131953140301878),(21,76473450479738995382894798),(22,1080930438807871552),(25,133606435250380),(26,102262702030903),(27,8966171583096624423118),(28,235850546364486),(30,9298240006262598221958),(31,104576326557677776622018591),(32,1286297),(33,14698152089),(35,1139543211641249949),(36,15201252107413974097985),(37,6912663599),(40,128655343222831),(41,4612231017210392829981),(42,8670956121173276352647),(43,1982578),(46,91282533493061179851931695),(47,1540294300586926150),(49,932345737978658880),(50,8523382168583599734931),(52,103367400792108542871592982),(53,1666464917665529957),(55,9335137998015013798062),(56,806238351946498182),(57,133605830647955),(60,131952066560054),(61,126458200121478),(62,16711901344),(64,1302574),(66,136351656902713),(67,8929278100439850025010),(70,963870386419859479),(71,1425454),(73,562982392370028573),(74,1139547608681250930),(76,30225580753349874091835423),(77,71032730763038616022532234),(81,6789226065828391362707),(82,968358042658750528),(83,9298140883638609731611),(84,13423075485),(85,614088988508747883508341940279),(86,8744743091962502176790),(89,136903090692231),(90,126448132612143),(91,1134990673343635480),(92,968389382498607239),(93,963857191877664907),(94,11621863147636018077725),(96,4243142982560129671199),(97,8892389103253648261258),(101,8043618172539943247899),(103,8389140539),(105,1058466873409265803),(107,576496490458112026),(108,7181131823),(110,122407096840672632358789126),(115,4722830386070548766731),(116,777500097263769103972054827067),(117,70374851567647),(119,1540278906819698713),(121,1932092074401251350),(122,13651540942794041221170),(123,11806479223652350386231),(125,127007485976711),(126,131955221250102),(127,1288149350799114299),(128,136905372827849),(129,139103993290967),(130,8590188570),(131,576524531696025650),(132,1139543212647899307),(133,7564011834922329391252),(135,9335169527061703123118),(136,157234122448925),(138,14362820694),(139,1139547611231649980),(140,70373106745400),(141,4612194957624229470234),(142,19193389082),(143,19193389078),(144,70370824765462),(145,3689646088054599073823),(146,1139547061408899277),(148,1531950),(149,316950433453550337362550546487),(150,21475369016),(159,127558852591655),(161,91819019944070),(162,136349911851036),(163,98416089710726),(164,124804368777350),(165,1058472919313989746),(166,14905419600110310195234),(167,576519582752784426),(168,563013732679901244),(169,16979845273),(173,9335174029561348718773),(176,13577871057889954422849),(177,3383424),(180,2089335797133173826439968242941962),(181,576529476142719032),(182,10846928735012546469894),(183,123617129618052973334986786),(184,1121523314097250473),(186,8892398125847945208020),(190,819750800968704134),(191,4612095881731566403615),(192,120410953343179),(193,1053968764360220736),(194,47834258989078),(196,174245343221420068151800719575267477307423),(199,70373106589721),(200,9150404799259298119702),(201,9335169526511544615112),(204,121509928083654),(205,307042076882518938999410982946),(208,11806898094157930905656),(209,247606446115881703097323814922),(210,70372703854621),(211,4722780864068108902429),(212,1080949679992578107),(213,157233854013465),(214,131953878859888),(216,1058472916629209118),(217,837765199746654346),(218,960671695881713977011655163933),(219,1017933926738837618),(220,932353986799190150),(221,901317066687058527838989049899),(223,532540),(224,1288147153386397727),(225,1139539913509404845),(226,819738700904136727),(228,4362559517),(229,563016481593196636),(230,136905372786861),(231,1139547611231649965),(232,576496490122567705),(239,1932181141553864735),(240,38687876996188294187573273),(242,83566574952471),(243,139102919475354),(246,6862873374452841963543),(247,909835988594442294),(248,13892845710),(249,9335137998015349252265),(252,8855270421928506237040),(253,8120705079),(254,11437373171306787553299),(256,121510733349021),(258,416),(259,129206509101195),(260,1139539913106628796),(262,65894353330339971014918343),(263,837769598330101906),(264,1089973376620331187),(265,1089973376486105234),(266,13872496542763753201720),(267,40379986168199147558125788063388024966),(268,139104463184025),(269,576496490391003165),(270,103371201177208933120139334),(275,2398342472750273388566),(277,8590467128),(278,4722884447410435317786),(279,14698152093),(280,8855473083357954695207),(282,12281446446),(289,1499182),(291,21475369020),(297,36271648864092855810228258),(302,11437526291494759424041),(303,576496490189676566),(305,1360189349228445743),(308,6107160605),(311,1116994974383554617),(314,9187577560622870315190),(315,10603692062),(316,136351858475160),(317,10603659294),(318,37783396492986988307603485),(321,428),(322,7505387883296789250697935456788507),(326,1288161445427413014),(327,8855419042361449373723),(329,1058472920723611849),(330,9150404801458388541468),(331,1540278906819895327),(332,702611573944311835),(333,124258908258418),(334,188022327492678),(342,97863179329587),(343,1558296054712582170),(347,9335174031210683621558),(348,4694475664285441633123424192337446827991564322),(350,1558296054712647754),(351,139104933019883),(352,4722884429266077171738),(362,4611951758295274070038),(364,188022327394326),(365,71335294367430789385797746),(366,28723617905),(367,8458391237142673787398800298926106),(369,247615514018881117781284241414),(371,129207784546474),(372,188022327492630),(374,34759827362673827502284822),(375,1139544312495554773),(379,37783174906860530037088278),(380,3473536),(381,1139547609016713330),(382,136351656951838),(383,1468229559387742214),(384,183623744045126),(386,113812943659143),(389,571983915489858026226276548746),(394,4722848400468722704410),(397,129207314784410),(402,9187573055923462529205),(405,252231819058208790),(406,157236001497113),(410,68727597850680),(412,1139531660124495897),(419,1053963273782313099),(420,102266325909558),(421,1288061931101593622),(426,132506654728361),(429,132505379897520),(431,111829918476942290041921591),(432,175930249584699),(433,9335169527061702992077),(436,4722911466257004249113),(440,3539072),(442,1139544311086096562),(444,9298240006267967611082),(446,1121523315976298665),(447,3440768),(449,235851083079711),(453,1671321),(454,1288116360685551671),(456,1121529913650462901),(457,1139531664017686696),(466,8966135553199758000274),(467,1139543212715376813),(468,1139547611231699154),(470,921139219441970303187357696050),(473,12765664862997775466522),(477,1085496717980836020),(478,175929444278332),(479,138555110105268),(480,16979845277),(481,14020088512500852293692),(483,1090001416650145997),(484,508942495779119126),(485,576524531696156754),(486,932353986195079307),(487,113262180835386),(488,66528239034471),(489,35738154688534),(491,1288149352678916127),(492,563016481593065532),(496,16711868620),(497,14430077081),(501,576493741612089370),(504,10603724822),(505,14765252761),(506,16711778457),(513,63145347830456800377835441619514777626),(514,1085497260689072184),(516,16711409821),(517,4722848401019082522671),(519,70371898638374),(522,576493741612023834),(525,132503030800430),(534,8855274911783164182555),(535,7583834172),(537,4722884429816101527578),(540,211692274780987414),(541,8560329705972183711912),(543,1139544862318362829),(545,932353985725218954),(548,10551929455767118389273),(550,139103053611165),(551,1116992773749678110),(552,576510784042164246),(553,9150666051479267893383),(554,8043600154838469697559),(555,9150422813657874776121),(556,1117024661197946937),(557,76473450479738995181469876),(558,562985691508891674),(562,194620672491619),(563,194621209395299),(564,1441220604597854264),(566,15705358563),(567,16242229475),(568,16242262243),(575,16980582621),(578,108202698242195238399959087),(580,119859250200607),(581,136904634491087),(582,119859250970688),(584,64987511238522682488291475),(585,1135009371148263485),(589,1139544311152943261),(591,1058470170803470504),(592,1117025214578606295),(596,4169356009563826348063),(597,1139547610560651485),(599,188030649032726),(600,9187573052624592257192),(601,1540294300586926102),(602,9150296712868308394014),(605,16711598166),(609,11807033228536776228970),(610,8670987648569691291822),(613,927827290380279867),(620,1139543211507310793),(621,11807033183452638183479),(624,981868287690743863),(627,8043618185727237677083),(629,1094503917570711699),(630,157235464626202),(633,130869909619371662761017375),(634,1950190587563335711),(635,10552465435253824552991),(639,132506923630807),(642,702645112874147868),(647,209465354231867),(651,64473683330876377718920003313610309666),(655,157236270161951),(656,1612345298024603689),(660,16980582560),(665,8634112156672665083962),(667,9335169527061703123163),(672,13724936103172250435636),(679,9335174027361318961352),(681,157236001693727),(683,9150688575525389566132),(684,131955221282874),(695,563008781655957551),(704,133605831123122),(719,14351864145614343323654),(720,120410415939723),(723,15089887040847405711394),(727,3514655),(728,3547451),(729,111829881547431942942285874),(737,1139547611231781084),(739,14499591230488700059682),(741,1360143716006092842),(743,990912328437547147),(745,1085496717511073962),(746,1085496717980852429),(748,9335174031207529119901),(755,3547439),(758,1117025214578606280),(762,73451135930705171090948302),(763,3547447),(764,120410617782426),(765,14832853207),(766,1139539912234213546),(768,13208332681418425950255),(775,3547457),(778,1080944184179867760),(779,1116972981198831736),(787,3514703),(789,1139544311555612853),(790,1288077325875011610),(791,1089991520709894349),(793,129758144356491),(795,11585118278274758623261),(798,3416411),(801,3514715),(803,576508585757302815),(806,9335147005214604058805),(810,1657391190910009447),(814,14765252765),(817,2040012),(826,1441222253865263145),(828,3416435),(829,3449203),(849,1094498968963309715),(852,108202661326189092844003375),(854,986403780672577675),(855,1288077327485624345),(908,1044962122311319758),(909,136905372827879),(911,819735405792378934),(913,131955221053470),(923,74962367014719950362837190),(935,1135039612953878729),(941,1139539913106604205),(987,1139531116342124698),(1037,3383583),(1040,136905372819687),(1045,783720354011013254),(1047,3449209),(1048,3088705),(1049,1094503917638443206),(1053,3088695),(1054,1116992773347090489),(1056,8929210537655118545042),(1058,1441222253865295901),(1060,1094503917571096746),(1062,13355929156955920621615),(1063,108208195993507317894889510),(1065,9335169527061300281544),(1066,127008023109834),(1070,13892804747),(1072,3547423),(1073,9003105606939157643476),(1074,139104932962539),(1080,166033168457775),(1081,1761484),(1083,166033436925999),(1084,11142887365099633491998),(1087,9298276039463032791218),(1092,2629947),(1094,121504357105728),(1097,16711917725),(1102,3449143),(1111,12655605966224876904504),(1112,1134987379708313724),(1113,80273610948672),(1114,11806492703664504242205),(1117,11585118260681968443421),(1118,16979853465),(1119,16980353224),(1120,1139531116141191322),(1121,16980336800),(1122,3481903),(1123,98967590625448),(1127,1139547061408858332),(1128,3383607),(1129,16711418013),(1130,2629943),(1134,3449175),(1136,175929981149209),(1137,3383639),(1140,114852675792881974466011165),(1144,139103053766856),(1145,3416445),(1148,1139547611231699122),(1151,1441214007528054809),(1155,127008023109774),(1159,262474119626695491017844785186),(1160,1085494517078286505),(1161,16980582641),(1162,4125806661722910743014263376384913609589063714),(1167,136905372786797),(1172,120960977158219),(1173,8486340029205837258813),(1179,123615100291544634567647238),(1184,8486340030308973068315),(1188,3481969),(1189,9298276039463032750258),(1203,8486484158686758821927),(1212,8670956118424497135763),(1215,1094495670428213395),(1217,73450914556265487358607560),(1219,9298275992726473170974),(1221,1360145915297783846),(1224,1441222257891876893),(1225,1062978719373934731),(1226,98967590600768),(1228,13651153631026661179442),(1229,571996609764141094017264181270),(1230,13825351744),(1232,16107814976),(1233,13208386729564038815782),(1234,74960116241692341310070841),(1235,1116976274834137143),(1242,129207784136843),(1243,950361788171845811),(1244,1058466322848006215),(1249,1139543212648317098),(1253,1139544862318485724),(1262,3481963),(1264,139104060407989),(1265,11585073225236054728730),(1268,1139539913509396685),(1269,3416427),(1271,127007486189710),(1274,14832853192),(1275,139104597278893),(1280,1058466323049865370),(1281,1094503917638443174),(1282,129207314800782),(1285,120960976576539),(1287,995415378779332754),(1291,1360120626530344987),(1294,702630265642000443),(1296,2398346976348290105366),(1297,1094498968963555482),(1298,1094502817254269082),(1299,3449191),(1302,9150666051479267508390),(1306,986406529988247702),(1310,1139539913509036205),(1313,120410617741466),(1315,8707921672960638042284),(1317,8634067138824709456076),(1321,13356005721448725102666),(1322,136905372786864),(1323,2028374673607142817089751238328326),(1328,134702188298408),(1329,1139539913509298381),(1332,391851654179446810),(1333,1085494518957400233),(1338,139104597409992),(1342,1053962173465329862),(1343,8707921672962785788108),(1349,9335169527061702738093),(1350,3514711),(1351,9335151511563212128460),(1352,139104530301141),(1357,851278747542053002),(1360,97318457401512),(1361,13208413754460270772294),(1362,13893189767),(1367,1121529913046130869),(1369,1116991675178483832),(1371,1040455772629491847),(1373,599233709292125307270466224332),(1375,16309305557),(1377,129207314800775),(1380,16979828889),(1383,76171292834334579537576138),(1386,139104395698349),(1387,139104396075184),(1389,1139543212648267957),(1390,9335169527061367455956),(1391,70374046031894),(1393,14832820381),(1394,1085494518957662409),(1396,76171477315286115515269330),(1397,1094504467595583690),(1400,990912328638914717),(1401,1085496717980950733),(1405,1058470172011749515),(1406,127008761258150),(1409,139104396075209),(1411,1090000317138518221),(1413,133606435250377),(1415,132506990272683),(1418,1139540462795194525),(1422,11142315362309506523183),(1423,130306826453197),(1425,124806650757288),(1426,76473745663681218024734920),(1428,1044962122311327951),(1432,1040451924875927757),(1433,1058462474557808840),(1434,8670987639222433071242),(1435,986399382491603098),(1437,129207784562827),(1438,127007486197961),(1439,120960977551507),(1441,93696068076206599713513494),(1442,9298249016208954138736),(1446,9187564043225576104141),(1447,1080962878159519856),(1449,139104396075212),(1453,139104597401805),(1454,1117024664487215302),(1456,1121530463137489065),(1460,136905372819688),(1461,1044962122311000233),(1466,8966176092743230144716),(1468,29058523178),(1471,98967926169768),(1473,1139531116342476954),(1476,1914089222441812010),(1482,1121483178768482438),(1483,98416425255046),(1484,8966135548799832473746),(1489,73450582456316567458594962),(1490,8523413684433464967302),(1491,71947061667895796566174990947026485266),(1495,127007083511974),(1496,1040455773166624934),(1497,69823804979453883109982342),(1500,129206173646957),(1501,129204025663563),(1502,11437499272096421175334),(1504,8855139785649448001595),(1507,1040418382992457758),(1508,8855491099955487432747),(1509,581900130410785320858819879050),(1514,562985691509047338),(1515,1121528813870399654),(1516,10552672637127211860092),(1520,127007486189734),(1522,1288072928096935965),(1525,1139544862318485692),(1529,1121521114201645228),(1530,1094495120404078731),(1533,16980353239),(1536,981870484633411611),(1541,8633913996085943459883),(1544,963870386016215063),(1546,1630433370859986986),(1547,71032730817082911062605962),(1550,1094495120403939478),(1552,11806492703664571342873),(1556,932353985121140783),(1557,1058466873409659027),(1559,9150666051479267893455),(1560,9298212957725321977899),(1562,1121530463808970936),(1563,1040455771018895529),(1564,8670987639219748421766),(1565,175929444278328),(1566,175929981149239),(1570,8043618171438351753274),(1574,708174244883314844923282972703),(1576,133606435152087),(1577,1094495670428688586),(1578,16979853469),(1579,1414224295265525810),(1581,120410416210059),(1583,626472622208528154501192302766),(1585,1035945575864393792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2642082c00f0209 0x3c16b4309801e 0x1e44551878c85af 0xc5e2358390861f) (w 0x84a18cc39b00ad 0x80c02b42138a16 0xc9e2a380568407 0x15a194c54b00ad)) (q (w 0x148c02b432f8a4a 0xcee29380568667 0x11c21a6c46b00ad 0x147402b434f8a16) (w 0xd5e2a1805686a3 0x15a21b2c00f0acd 0x3c2b14367801e 0xdde007856486d7))) (q (q (w 0xe8a1c2c39500ad 0xe8402b43878a16 0xe56007857e8723 0x15ea1ccc00f0a01) (w 0x3c2be439b801e 0x8462858210873f 0x97a105c20b00ad 0x142c237425f801e)) (q (w 0xe8e51180568743 0xda21d5c5c300ad 0x2a4402b4369801e 0xf1600786468763) (w 0x15a177c2ef00ad 0x142c56e43db95d2 0xfb6419805687cb 0xdc20b1c00f02c5)))) (q (q (q (w 0x3c1bf4371801e 0xbe600782f886ff 0x4821fec58100ad 0x2bac02b4121801e) (w 0x10362858aba880f 0x2c1a208c86300ad 0x142c42944138a16 0x107628588ce8833)) (q (w 0x15a214c73700ad 0x25fc02b4445957e 0x11be5d1805688d7 0x15a13ac27500ad) (w 0x3c4224471959e 0x121e007899a8903 0x155a24ecb7500ad 0x3c0d344a38a16))) (q (q (w 0xf2e00783ca834f 0x15a25ec87f00ad 0x252c02b44bf91f2 0x133e4c180568993) (w 0x2d12268c50b1515 0x2e6402b44dd8a16 0x13e65fa805689bf 0x30821f5c00f07d5)) (q (w 0x289402b44fd801e 0x143660e80568a03 0x102a201c00f0805 0x45c02b440b801e) (w 0x14462ec8056822f 0x15a28dc64d00ad 0x2abc02b451d8c56 0xe961d280568a47))))) (q (q (q (q (w 0x18ba15bc2b700ad 0x212402b45258a16 0x103e007840e8a4f 0x1052295c00f15bd) (w 0x3c33a4415801e 0x10ce00784328a63 0x23a229ccc5100ad 0x3c115453b801e)) (q (w 0x14f635180568457 0x114229fc50b18bd 0x142c1e34451801e 0xd8e2858362878f) (w 0x15a039c07300ad 0x314c02b4037806e 0x49628581248a87 0x2e9a116c00f0459))) (q (q (w 0x3c02e4545801e 0x9e013805680bb 0x15a1d4c3a900ad 0x3c45a4547964a) (w 0x86e007821a8a93 0x742160c00f0581 0x280c02b41d1801e 0x53e007814e8a97)) (q (w 0x15a0d2c00f0349 0x142c0434325864a 0x8662858218810f 0x15a083c00f020d) (w 0x3c06b437586ea 0x1536285884081af 0x15a0e7c1cf00ad 0x3c08c449b8936)))) (q (q (q (w 0xc5600783148233 0x130a075c00f01d5 0x12c402b44c3801e 0x39e00780e68963) (w 0x15a0c7c00f031d 0x13ac02b45559616 0xce019805689d7 0x43a00ec01d00ad)) (q (w 0x142c035410f8a16 0x85e10b805680d7 0x782285c50b0a6d 0x3c0b541e1801e) (w 0x14de2fa805682d7 0x622095c00f0255 0xc5c02b400f801e 0x6260d4879080af))) (q (q (w 0x4620d4c6050259 0x100c145431784b2 0x35606a842b0566 0x2e2205ec0bd0c6d) (w 0x268a145c2f908c6 0x94c1cc44038932 0x1dac0ff808684a7 0xc560ff8314810f)) (q (w 0x1e041ec82bb0ed5 0x109c1f3877f17f6 0xfa441e42bb8dbe 0x6fa1ecc77f066a) (w 0x43c045578542 0xfa43b5808507b2 0xaee1f3877f0576 0x91a000c0850001)))))) (q (q (q (q (q (w 0xdec0f743d98542 0x49420e877b06b2 0xfec1fc838b117e 0xa0c546805f05e6) (w 0x17e15d87730036 0x17c35e80bf0455 0x1dcc1418a8d0966 0x17e3b582bb0036)) (q (w 0xce41e3838b0d79 0x10d415d877f083a 0x6fc3b540bf80be 0x198c1e3858b0542) (w 0x17e15d805f086a 0x17e02f80bf0ed5 0x2fe3b481c90ed5 0x181436f83090ed5))) (q (q (w 0x17e02f878102c6 0x17a092c1350109 0xcd404281ef8082 0x304400f42bb8abe) (w 0xaec3bf83e707f6 0x7c37f42bb8dfe 0xc2637f83e71822 0x1daa19cc0c70241)) (q (w 0xc243bf844b0002 0x2b2402f82bb0f02 0x602f82bb0f02 0x8ba054c3f90151) (w 0x23741bf422f8266 0x17c32e80008577 0x1dfc04283348613 0xc2422588d30f02)))) (q (q (q (w 0x17c000813303de 0x17e042822a8003 0x31c08241ef8ed6 0x234c05481ee8613) (w 0x155c08b40a98266 0x1dac06787810896 0x24a220ec0010ed2 0x1040f744b3886e)) (q (w 0x6a220ec41d03df 0x48c3a641a99036 0x1db438e87750592 0x1dac20e80a90dfe) (w 0x13c421a83a68153 0x155e5bc8370874f 0x8aa14cc2990f3d 0xc745d7455b84de))) (q (q (w 0x1cc036850c863b 0x1daa036c46f036e 0x1da405486df0436 0x11be08886de80e7) (w 0x842160c0df0581 0xedc1c34563844a 0xede1528914870f 0x8aa2b2c2670455)) (q (w 0x96c16b456784b2 0x124c50e87ac8ad3 0x8b42bb81068adb 0x15de0ff83890866) (w 0xa2a2bcc8f30409 0x7dc197428b89aa 0x3ce07982828af7 0x124e2b684930f05))))) (q (q (q (q (w 0x75a2b6c25904bd 0x105c507457d9862 0xdc42f3805c8aff 0x167c15581b48b03) (w 0x7fc06880cd0816 0x3360af8165062a 0x1ea068c09d003d 0x8e4115415f87aa)) (q (w 0x8e62d78282836b 0xf8201cc0390505 0x175401942ab969a 0xd342624583869a) (w 0xb8415d829c8b0f 0x160c29b429d85ca 0x270c5bf8ad68577 0xb861a68a6b0a36))) (q (q (w 0x56410184bd0615 0x1ef42b286c282b3 0xa743d883e707d2 0xd34222429d8f32) (w 0x5d4550850685cb 0x1554178842905ce 0xd341f6818d05ca 0x9d20bcc14b02f2)) (q (w 0xfb41a681790ad6 0xca0bcc14b02f6 0x52c0f4827585ce 0x7a60bc834d174a) (w 0x11c213ac34d04e9 0xff40ba84b705d6 0x127c10185230a3a 0xd3413a8045080e)))) (q (q (q (w 0x7a40a583ed031a 0x80e1a68b5c831b 0xd34122856b065d 0xb840ac84c88617) (w 0xc2c101824b048a 0x7a41f6814b069a 0x6e41a24159831a 0x6340ac852705ce)) (q (w 0x52c0bc81e902ee 0xd042674159869a 0x28b425b80250286 0x961a684fb02aa) (w 0x8320a1c4e90065 0x29fc175817787aa 0xd340ac81430762 0x6361818b3282f3))) (q (q (w 0x20bc302837709b5 0x79408f85bf1036 0x2b2404284970362 0xb345b582d1083a) (w 0xa841488a9b058a 0x278414d852d14c2 0x2d6c2c583ab0386 0x63453f82db02f2)) (q (w 0x50c1d88407008a 0x11613a8159069a 0xf6c1f3856b099d 0x5641a681770666) (w 0x29fc175811f808a 0x101c0ac834d031a 0x47a0a1c34d088a 0x2c0d9411f85ca))))))) (q (q (q (q (q (q (w 0x298421d83a5058e 0x1424208818b03ba 0x2bf418f830708e2 0x1140ac834d05d6) (w 0x9d40a181c7098e 0x23421c417785ca 0xfec22f81270362 0xb1c0be81570aba)) (q (w 0x5740f5808f0136 0xc441ae8045032a 0xc3420882f11676 0x5dc08f8373069a) (w 0x9d40a184c702b2 0x12b42ae409b85ca 0x9c516412782ae 0x26c208848f024e))) (q (q (w 0xbc408f85d5061a 0x50c0e382e502ee 0xd340ac8275008a 0x1160d4811c804f) (w 0xbc204dc39d1469 0x2cfc07c411f871e 0x33c3c440f98846 0x50e0fd8780824f)) (q (w 0x1c5d980b100c9 0x5661a684c88163 0xc4c1ee8319004d 0x203407b879082ef) (w 0x5e640787a70ef6 0x13e42868071036d 0x5dc01982e7004e 0x116408c4071869a)))) (q (q (q (w 0x5f60b18605077a 0x4ec0da877509e5 0x23141b8852b03b2 0x20320c5c29d05f2) (w 0x14aa0c6c77b03f6 0x27412f41a98116 0x6d6288880e8367 0xc02015c02b15b5)) (q (w 0xac22d41b985c6 0x84189814a8057 0x8e4146402182ee 0x3b4184871082ef) (w 0x77604e8176838f 0x17e433141e98e22 0x203a0f5c391038e 0x71c0f342038f6e))) (q (q (w 0x5ac407420d8722 0x1e443d38459041a 0x15e41cf416b8466 0x1e9c19d82a90a5a) (w 0x83640783910416 0x5ae3bd81eb02d5 0x109c21a820d0f21 0xe440b581c70842)) (q (w 0xf840ee87da82d7 0xe442fc82c70ef6 0x63438881c702d6 0x5ac165816b058e) (w 0x13d41b8416b8f4e 0x776166808f031b 0x83616781eb8e22 0x1c4404981e7101d))))) (q (q (q (q (w 0x8e63c886f1026a 0x1e9c04e82a907a5 0x4c43db8711101e 0x1e440e380c50472) (w 0xb5437840c58ef6 0x19c0fb80c48473 0x1d4003800b172e 0x8340b582110446)) (q (w 0xc8452140678fb6 0x71c1b4880d0ae2 0x1dec368807503ee 0x84411187db00ce) (w 0xb3c38840c582d6 0xa0c2d786af041b 0x1f6c03386d1018a 0x2e5c51a40c58f96))) (q (q (w 0x1d4003800b0447 0x71c51a4245838e 0x1c0058b97018a 0x80c0c440c580ea) (w 0x23c5e4840b17aa 0x200c3c887a7059a 0x1edc0c442039402 0x203c15487a68497)) (q (w 0x200c3c8840b0496 0x10dc11c871084eb 0x1c4404e84210f22 0x8e63ed82030ef6) (w 0x10b43d384591441 0x203c3db815b0496 0xb44388809d0472 0x158c1088275011e)))) (q (q (q (w 0x28040fb82030ef6 0x5ac03a81c7018a 0x1c4203ac2450fb6 0xb2c3ed877b0706) (w 0xacc2d88c56818b 0xf1c4078681099a 0xbc447885190de2 0x305c1498461166e)) (q (w 0xe040b587910016 0x80e0e38417072e 0x80c11cc0d91005 0x23c0b5879103fe) (w 0xd3c0038ba48497 0x10941b6816b1402 0xb1c3c84275838e 0x9d424a815d1316))) (q (q (w 0x200c212808f06da 0x280417c88c5069e 0x203a13ac16b038e 0x27bc5c182011782) (w 0x1e440e3842104ea 0x15d42c6880e8403 0x14b419184c109a6 0xe0412581070846)) (q (w 0xbe415089dd0402 0xd3c5e4840b0162 0x1e440ff81c71006 0x80a058c08f02d6) (w 0x30ac19e8a0110aa 0x1e440ff81c70162 0x6143ed40b182d6 0xb44388809d0702)))))) (q (q (q (q (q (w 0xb343bd839d0fb6 0x6160c68710820f 0x6361658107011e 0x8c460b8bc9081d) (w 0xb3c3bd80b10742 0x634083808f0016 0x8e404740b182d6 0x281405880588403)) (q (w 0x41c00580070402 0x23a058c18d0f22 0x28040478bc90aae 0xb44083c1c70162) (w 0x6340418176831b 0x80e04482f682ef 0x5ac03a82290421 0x80e12c820280eb))) (q (q (w 0x5dc03b807f0da2 0x1c443c8816b0f4e 0x203c1198075031a 0x6b40e380b10f6e) (w 0xb24014c1070052 0xa416380c480eb 0x13f43d340c58506 0x58c302877b0542)) (q (w 0x17e416383e30da2 0x31405881c70052 0x41c111829e820f 0x1fec231814f032a) (w 0xc8c03a80c51766 0xd3c01482c7084a 0x1c0588a011006 0xa60b581c70016)))) (q (q (q (w 0xb2c16381e90ef5 0x20c29540758fb6 0x1c4403a839d146a 0xa43e581c70596) (w 0x19c0d486d080eb 0xa43e582450fb6 0x1f6a033c71100ea 0x1dea058c71101a2)) (q (w 0x2c638880b103ba 0x16bc38881ab0da1 0x3132062c77b0506 0x7ac062849100fe) (w 0x1f2c0e382830b5e 0x19c38880750052 0x23a014c0b1073a 0xa741b882d10a8a))) (q (q (w 0x1843d387f10e7a 0x1e401480750f22 0x159c3d340298052 0x158c08583f480cf) (w 0x2e9203ac07f00ee 0x12c3fd834d1796 0x1dec00580070402 0x1d203bc08f0f22)) (q (w 0xa8422c810d070e 0x1bc403f8247025a 0x1dc0b186050902 0xa4165812f0f22) (w 0x1d609a80a10f4e 0x4c412382cb0311 0x16c09740778f4e 0x1d40b1860500ee))))) (q (q (q (q (w 0xb44050800b000e 0xfca02dc2cf07d2 0x2ee429d4075884e 0x6545e4869b0646) (w 0x1fa420a8163034e 0x1e441598029018e 0xb4445e880f011e 0x1bc40038009026a)) (q (w 0x1e03a805b01c2 0x1522004c0af00e1 0x19c368405b84b2 0x1e167877b000e) (w 0x1b440f483e90fb5 0x2882033c00700ce 0x1f6c15482670116 0x224c571880f101a))) (q (q (w 0x1e443d3845f0896 0x19c3bd82c7051e 0x1b4401480070e22 0xb1c0bf879080eb) (w 0x1c38880290fd2 0x203c033877b0f4e 0x112c161858880ef 0x28c0fc824f00ee)) (q (w 0x1de03a80670ef6 0x2b2403b826b077d 0x1d4033877b0146 0x1dec03a80a304e6) (w 0x1174388406780ce 0x112c0e74075800e 0x1e441478075101e 0x9b413882c7169e)))) (q (q (q (w 0x1e9c00387110052 0x1dec0f2825e80eb 0x4dc003871100ea 0x1d612780670f4e) (w 0x9e4163828f0089 0x1c44014824f00ea 0x19c3d38137000e 0x2034133804480eb)) (q (w 0x1c388828f0da2 0xaa40da40458052 0xa3c02280d70542 0x1c38880290f22) (w 0x1d403387a7026e 0x15b43684045858e 0x1dec03ac1e50f4e 0x1c440338137008a))) (q (q (w 0x48c0474045800e 0x1de1668067853a 0x1c38887f10e7a 0x11641b240798f4e) (w 0x238c3458c5509ba 0x1f6c4068389052e 0xa43f483e907f6 0x1e43bd80070e22)) (q (w 0x117a022c137008a 0x11403a407f95c6 0x1c38880790ef6 0x1bc413487e8808b) (w 0x1c3888029008a 0xe14e8002808b 0x24da03ac29d0b3d 0xa740b44079853a)))))))) (q (q (q (q (q (q (q (w 0x28e14e80dc8143 0x262058c29d09e5 0xa740914099853a 0x3e14e800e818b) (w 0x32a066c29d0199 0xec2d040cb8226 0x1e0c0d286e28077 0x31206ec70301af)) (q (w 0x312070c6eb0db6 0x86c083c78b0e42 0x72436c410b81c2 0x23c06e810b0e02) (w 0x42e067871681bb 0x474086ca17048d 0xdc42d7860f0bce 0x13c06e41238506))) (q (q (w 0x37618183cc809f 0x108c21b804f0b41 0xec16782c7067e 0x1e0c219876a8077) (w 0x4b624981be809f 0x1e943c780f7100d 0x27d207bc8090ef2 0xdba06ecc5b01ba)) (q (w 0x168402680dd02be 0x162e78005067e 0x143568a010b01 0xec62d808f067e) (w 0x168402685cf01ba 0x30ac61c400590ba 0x2cfc0028149000a 0x37618c84208077)))) (q (q (q (w 0x30e27286330185 0x4be12d8b4306c9 0x1e5a021c1350085 0x1e0416387ef01d6) (w 0x12440a41318e2e 0x8cc16781308093 0x53e1b087168263 0x1e1438086af0d7d)) (q (w 0xa1c017828882d3 0xfac11b8120805f 0x5de19e803a82d7 0xd3426f417f9586) (w 0xe617a8038831b 0x14520d3c1af1325 0x22242b441a988fa 0x22400f41ab93c6))) (q (q (w 0x1e7c06d8782835f 0x71e1ce8978836b 0x14520a2c27d0289 0xf8a0e4c25d121e) (w 0x107a0eec319163e 0x26a072c39d01ca 0x1eb204dc0af01da 0x1e0c37187ab00a6)) (q (w 0x2ae0558814815f 0x179c0b186050219 0x5c404740ed86e2 0x5c61548316821b) (w 0x1aa412081f70559 0x4bc17441e982ce 0x4be417889d11ba 0x1e220f5c5530b7e))))) (q (q (q (q (w 0x145428981ff0712 0x7ae04e81ea83ef 0x125c1b3883b1779 0x4604e801083f3) (w 0x1c52014c0290c29 0x14b41e5420183f6 0x49e09387ee8423 0xdc4047837b09e9)) (q (w 0x4ee09d81d48437 0x96c0d9413d827a 0x1ce04e80728367 0x193a0eac2f3090d) (w 0x1c0a001c4670006 0x55c0fa42018402 0x134456b8beb0946 0x1052111c3d909c6))) (q (q (w 0x30f41a44229832a 0x19c3ca83710c1e 0x8aa033c7210f16 0x19c3c1423788ae) (w 0x10422a423981d6 0x1cc403b41a18342 0x10436440778fc6 0x1f8c39880c4848b)) (q (w 0x96c0d082268497 0x92c04782cd0ee6 0x1e7c3f683710c1e 0x1b8a0d0c2390f12) (w 0x45211cc6c10082 0x20e041809d00e2 0x2c8a087c2cd021d 0x29f2023c0470936)))) (q (q (q (w 0x124c51041998332 0x20c41b5424b8196 0x14bc281849706c2 0x134c287839a84bb) (w 0x97629782a904ba 0x2ec4594815d03f1 0x1d1404c877e83f3 0x3ac3cf425f8fea)) (q (w 0x11d423b839881d7 0x9ae091808e84d3 0x3120a1c0cf0285 0x2aca136c7f50e8a) (w 0x26d428041f383e6 0x6dc1248b970a96 0x9261a680710042 0xb340478123020d))) (q (q (w 0x9d604e82f684e7 0x452097c09d025d 0x2c3c2e9427981a2 0xf7c27f887302ea) (w 0x24c40a417585a6 0x24e21b84350dea 0x7ce1d38adb03e5 0xb5436a80410de9)) (q (w 0x24c0f988150406 0x9b404e81ff011e 0x24e08a87950efe 0x24c08a81b30ed1) (w 0x684089827302ea 0xa5413a86f68367 0x6ac00041f38dbe 0x6ae24981f30192)))))) (q (q (q (q (q (w 0x10400080850181 0x24c0d9850b0356 0x44c0d08175022a 0x97c3ca409384e6) (w 0x19c081814282eb 0x40e13981750342 0x1e443b4826f0951 0x6ae12d82268287)) (q (w 0x50c00081b3813a 0x24c0ba8103022a 0x92415d409384e6 0xca081c1a10126) (w 0xf6a0a1c34d13d2 0xd3421883790afe 0x940aa8a4682eb 0x5ec0a58afd145a))) (q (q (w 0x92459a803d066e 0x2bec166834d0a7a 0x14f4081814302ea 0x24c1a681a10492) (w 0xe14275818c804b 0xaea081c34d0746 0xf220a5c34d00da 0x4820bdc79104de)) (q (w 0x4620c6c6df0192 0x97c249818d04b6 0x6340d580a8831b 0x52c0a1817b04be) (w 0xd34036811500e6 0x960d08093004a 0x5fc049cb3d13e9 0x2b243d6414b867a)))) (q (q (q (w 0xf2c045852f0d82 0x193c30e846505fe 0xc8c180801700f2 0x189c21084230702) (w 0x35c14180c7086e 0x12e423d852b020a 0x1eac3c187250342 0xf0a00bc0250f36)) (q (w 0x10dc21a888d0926 0x8e203cc401084e 0x14ac082808b0192 0x68412481150f06) (w 0x35e00b80250f36 0x35c3b5808307e1 0x52c0128113002e 0x47c52540178342))) (q (q (w 0x961a78ae506c6 0x20e13781110529 0xdc42f388770469 0x446067881481af) (w 0x121a08fc0cf1011 0x2cc418683e303da 0x19405280848297 0x1dac3d5800503f2)) (q (w 0xa9c0b5854880cb 0x2960b186050192 0x5ee3a287f50131 0x11041698911008d) (w 0x185c188891082ff 0x126c169846b1566 0x63600283a70882 0xd1c0a38149036d))))) (q (q (q (q (w 0x6ae18c844108d6 0x1b40d5831302fd 0x13c419489a482ff 0xbc20d5c58b0b12) (w 0x26941ba8329087e 0xd540d58ad50726 0x35c3d241ab91e2 0x35e00b82730f06)) (q (w 0x3e4198838b0271 0x33c40741ed800a 0x80e02086be83f3 0x68421a874f13e9) (w 0xed42064235802e 0x6841b180251496 0x20a012c235002e 0x35c14181190b5e))) (q (q (w 0x960128493046b 0x10411cc1e5003d 0x35c01280010493 0x8d41e78188804b) (w 0xdec265425f804a 0x9411a818904be 0x409b8238846b 0x35c0d088c3046a)) (q (w 0x40fd80aa846b 0x58c302823502f2 0x9606b8017004a 0xd6c17881e30639) (w 0x101456a8ab283c7 0x13bc0d589e10b16 0xdc1aa81e305d6 0x20c08c4037886a)))) (q (q (q (w 0xdc14185af0926 0x35c00b811305a6 0x2a201bc1a1004a 0xde06b80370492) (w 0x8aa041c0d70ab5 0x16bc23780a5052a 0x96c0bd41ab8506 0x162c0ee811482f7)) (q (w 0x89c150809d03ca 0x6ac054817b0232 0x9406b84350106 0xfa40f240258342) (w 0x6cc113817b822a 0x4b405480ab04b6 0x58c30281790106 0x5c01b80250157))) (q (q (w 0x7940c8402581ae 0x2f9412486e2806f 0x16bc3b5879b0f06 0x9601280d70506) (w 0x45201bc0370ed5 0x18b4213852d01d2 0x124c064853b02a2 0x1eb426a87830dc6)) (q (w 0x4bc30488e081d3 0x21406087950d7e 0x21cc000838b022a 0x30606b81a106c6) (w 0x89c41e80410529 0x20c000809d014a 0xd3c0608c2f022a 0x20e00b80d7004a))))))) (q (q (q (q (q (q (w 0x79426f88af095d 0x11c0c68115010a 0x7bc0bf804108d6 0x10d4461835503da) (w 0x20c16980170342 0x11e06b8113004a 0x2f82060c1810a85 0x3041ff83030886)) (q (w 0xbbc0f6804108d6 0x10d404188c3008e 0x9400280170226 0x7ac08a40478342) (w 0xd3c3ca826f0296 0x940d080170002 0x235416b408381ae 0x4be04281e5047a))) (q (q (w 0x7cc17980c914d1 0xfa4198811506de 0x7fc249812f0716 0x68402380010106) (w 0x122097c0d7004a 0x79411e82f711a2 0x7fc0978041010a 0x35c02380010106)) (q (w 0x111407d81488003 0x30409b846b07fe 0xb4c4fa845f03da 0x302024c0050e9e) (w 0x12405540838bf6 0x68408980470002 0x601280d7002e 0xe2c04281e50655)))) (q (q (q (w 0x1dac3c181ff06c6 0x11e0d080d70002 0x16bc020834b0dc5 0x4541418037013a) (w 0xd3c0128047185e 0x1dac3c181ff002e 0xbb201bc0d70002 0xd3c020808503aa)) (q (w 0x27416a86e3013a 0x2adc4598065022a 0xdc3d6800f011e 0x94002834f03fe) (w 0x1e0c3d087250342 0x1dac00b87a50f56 0x9e2007c0d70002 0x43b5800f0106))) (q (q (w 0x606b81a1004a 0x270a007c1fb0f29 0x41d0853f0212 0xde1c08284804b) (w 0x452023c1fb0eed 0x2b2443986d5065a 0x1bd4225858b09d2 0x6fc3ca82a1054e)) (q (w 0x472024c2830b5e 0x169c34383ad0502 0xa0c2d782a3054a 0x6fc032c37f0cf6) (w 0x289c3a287f50a42 0x201c115846306fe 0x1ffc3ca88150092 0x10436640498002))))) (q (q (q (q (w 0x159436b40838dda 0xe2a055c4930082 0x30602083d706c6 0x35e11b82830b5e) (w 0x16bc06082cd0d79 0x96c133826b0506 0x30606b80490456 0x1b5c02081a50ded)) (q (w 0x1e5c055811904ce 0x66a055c0490182 0x9841328655037a 0x35e336822b0183) (w 0x1c843c580fb82c6 0x1e3402480ab0f22 0x295a084c4b90002 0x99432a84d7018a))) (q (q (w 0x58c336825b04c2 0x6411587210f16 0x1e3c2998403061e 0x1e343c881bf0212) (w 0xdfc51380ab0092 0x30436641098002 0x99c36886cb0d6e 0x19b411584b90432)) (q (w 0x2ac02481bf02c6 0x14b41e840c18002 0x195422584d30b1a 0x44e36886cd0a0a) (w 0x642e880c502d9 0x118c20185c71546 0x24ac37786db0dd6 0x96c1bf8a270312)))) (q (q (q (w 0x99c0898ac904ca 0xa9c15081630cda 0x6fc11582a50546 0x2ac02481090182) (w 0x3ec40040c18002 0x12e440787490fee 0x3040008049037e 0x15f40b641098156)) (q (w 0x96c13285c70ba2 0x1d243fb83710bce 0x1e5c15282a30032 0x118c55184030456) (w 0xdfc51388011012 0x30408481bf101e 0x6605580490002 0x8dc024c0410259))) (q (q (w 0x6406780190ae6 0x2ae21b81768033 0x10d406384230369 0xdc0f340c1836a) (w 0x1e0c06381b50182 0x8144f5837f0cf6 0x940c187a5023a 0x1eb400082830b5e)) (q (w 0x19543d340258032 0x58c33687a30f56 0x9600c8001004a 0x10d42c283b907c9) (w 0x47406381b503ce 0x16bc3d6802509a6 0x1082012c0190506 0xe6c213828101ea)))))) (q (q (q (q (q (w 0xde063852f0396 0x1b0407784a10229 0x108409b84d30702 0x1e422f86e3006e) (w 0x1e0c06381b50192 0x2a340b1869b0f56 0x41bf867b0506 0xa0c2d78025023a)) (q (w 0x14bc3d1802d0032 0x400c87ab004a 0xa840b0858a8033 0x7ec03b84e6804b) (w 0xb603380db0fda 0x10436586b70189 0x274113403781c2 0x1e614a86df00ef))) (q (q (w 0xb3403c82970839 0x4540778037011e 0x640f383810632 0xa0c54680c9018e) (w 0xe040778114806f 0x10dc36b842101ba 0x32401b86f70082 0x31c0338283151a)) (q (w 0xbc2016c019005a 0xb4082403787f2 0x2e40a381b6805b 0x1e629e80050632) (w 0xb601680cf00cd 0x3ca033c01d1409 0xe0408a8c630116 0x10421085390d82)))) (q (q (q (w 0x31c06486e3086e 0x1e6c276808b8f06 0x281405cc2830b5e 0x64016801d0002) (w 0x1e403640c18342 0x1dac29e806280db 0x108421b86e280c7 0x41403cc0c70192)) (q (w 0x1b8a06ec7830632 0x31c06480390966 0x1e6c06e8115023a 0xa0c2d787a30f06) (w 0x1b04198803681bb 0xe1421b80ef0846 0x32403c86e30702 0x18b40314037818e))) (q (q (w 0x140368115006e 0xa0c2d78a8d01ba 0x1e0c0d080c108da 0x660008019005a) (w 0xb61578bbb0729 0xde1a8824d05a5 0x18e2f3813d0161 0x2002036c4e30755)) (q (w 0x2c7c2c240c197aa 0x14642968381151e 0x147c35f40c98a2a 0x22408a83ef08aa) (w 0x2f206ec01f013a 0x1bc440783890856 0x2bcc17840bd8fd2 0x42070c34d0206))))) (q (q (q (q (w 0x504001401182ce 0x12e025878c8007 0x452077c09d02f5 0x1e12039c0730a72) (w 0x1a63c6878900d2 0xf2066c0cd1315 0x153201ec09b08a6 0x2e00580f10686)) (q (w 0x1194327816f0669 0x14bc09585150562 0xdfc33d81ff08f6 0xdc42f380cc8137) (w 0x27c0f480f2819b 0x1aa407381fd0006 0x17dc25c816705ea 0xe1bf8a2706e2))) (q (q (w 0x39e25f89b70751 0x14bc5de81a906ed 0x1407c40f183fe 0xb7c11640f5867a) (w 0x1afc04880688213 0xcf404980f48123 0x1660e9805881eb 0x7d2089c1d31055)) (q (w 0x74c169411d83a6 0x4be0e9843a8257 0x291a0a5c1d31669 0x74c43c415183a6) (w 0x5b60e984c482c3 0x8a037c1d300dd 0xdf4047402383a6 0x5de51e808e82df)))) (q (q (q (w 0x23a0bcc1d3042d 0x74c10d405580aa 0x23e0d3808e82f7 0x88a01bc1d3006d) (w 0x74c2c3417f83a6 0x65c15882868303 0x16c433d82550392 0xdc41bf83350bee)) (q (w 0x64100418983fe 0x1eaa0c8c081031b 0x14b42bd41118222 0x1a2c10a8bbd0476) (w 0x11841b885f702c6 0x289c24c81670906 0x54c042419786fe 0x8cc3d187a7032e))) (q (q (w 0x59c427419783f6 0x1bc61e84610f46 0x18145138035032e 0x6440c6816306fe) (w 0x10ac114802c832f 0x58c34d879f0532 0xb637182830c86 0x71400d419b8926)) (q (w 0x1fe099807f0082 0x10c0e285390f39 0x8fc03f8493005a 0x58c345823301e2) (w 0xdfc33d83710bee 0x3c63d687a30f06 0x21402080430335 0x1e8c3d6816701e2))))))))) (q (q (q (q (q (q (q (q (w 0x7ec0c682330f06 0x269a042c1970322 0x1c543d5822b02a6 0x1e5408880850032) (w 0x8cc0954085810a 0x1d4341854081e3 0xaf41d78221013e 0x8ec12081fd01be)) (q (w 0x59c084838906be 0x1c943d1879f03fe 0x17dc10285730f06 0x19ec141864306e2) (w 0x1cd448a411186fe 0x12c0ff82a510e2 0x10bc298822b043e 0xdc42f381630c0a))) (q (q (w 0x1d20cbc37f0cf6 0x145c084801301be 0x1fa430a8bbd03fa 0x1cf400387910462) (w 0x52c1918111032e 0xf8400d820700d6 0x8cc1d0816d14c6 0x8142b9855f0972)) (q (w 0x19ec1b885f70bce 0x1452003c08506fe 0x1e6a009c47908e6 0x37e3c187a30006) (w 0xe840428a630cc5 0x6d41c080788213 0x218404e862d01e6 0x1c0a03cc78306e2)))) (q (q (q (w 0x318c03c80f38102 0x21411983e70036 0xf9c04240798212 0x42608485588223) (w 0x1ad203bc07704f5 0x9640cdc55307f6 0x1de1b8886100ee 0x44400d81090102)) (q (w 0x1e6042823300f2 0xafa084c22b0f05 0x21403c811186ae 0x1e0c062870080f3) (w 0x65a0d0c7210f16 0x4c2b9855f0972 0x696042837f0cf6 0x69439e80c50e21))) (q (q (w 0x6840ff8013016a 0x69603c837f0cf6 0x19ec009855f032d 0xfec36841a786fe) (w 0x69c1188bbd04b2 0x1c02581ff1342 0x15cc25c8233034a 0x21403c83710bee)) (q (w 0x1b02003c0850222 0x6c00f808907de 0xdc44308233071a 0xea03cc703010a) (w 0x22619e8ac306f2 0xdc443080cf17b1 0x1c0b68079034b 0x65a0d3c04b0742))))) (q (q (q (q (w 0x19ec009855f019e 0x1e20d4c1ff06fe 0x159c35f40798102 0x7020d9c0410357) (w 0x77c16e41b587ce 0x8cc3cb87910e02 0x2620dbc085000e 0x4c06787170e92)) (q (w 0x6dc0ff837f0cf6 0x6de0408079000e 0x6a4388818b0f95 0x12c11981a7016a) (w 0x62e25c8085036e 0x1e7c31b84090dc5 0xbc03a41a78f5a 0x145c12081fd013e))) (q (q (w 0x8c400d82a908d2 0x6a41f3880f0e7a 0x179c0b186050466 0x4c1b885b10bee) (w 0xdfc33d804b03fe 0x26740b681a6805f 0x7fc0c5802f0f4e 0xe8400384b90096)) (q (w 0x2140db83710b62 0x1e8c0088702805f 0x71c02a88b08023 0x29437b81c1000a) (w 0xdc443082330e2e 0x1c5ec4055819e 0x124a0c5c37110c2 0x8ac0df82590406)))) (q (q (q (w 0x19a0d3c783000e 0x69c017800700aa 0x1d243fb809880ab 0x1cc090808b019e) (w 0xbc003823300aa 0x53c3814055834e 0x1814003805500e7 0x114202ac1a702c6)) (q (w 0x3002045c79f01de 0x11a40b580db048a 0x18140c582a902e2 0x1540d3808b02c6) (w 0x58c30281a700e6 0x156119812b000e 0x1e8c00e89b90c01 0x18140b68461048e))) (q (q (w 0x2041bf8a2702c6 0xbc02a822f0926 0x37c25d401d800e 0x740df80850466) (w 0x204003822f0926 0x1eb200ec02f00aa 0x124c0df802d805a 0x204025801d0812)) (q (w 0x1e042800700aa 0xe40080030fa1 0x27c03a819d0581 0x1b5c1f7801b03fa) (w 0x2ef4120851704b2 0x1d2440087ef02ce 0xdc42fb85e70466 0xdfc33d81ff0026)))))) (q (q (q (q (q (w 0x30c331401d8f5a 0x2faa017c085000e 0x106c5bf82a10aa2 0x270c0ca8ad7050e) (w 0x33c068871680ab 0x1d6075870280e7 0x2bcc27181010a9d 0x9640f084fc8117)) (q (w 0x58c30287170dae 0x1f4401c880081d7 0x33c00e4039819e 0xe1b08002803b) (w 0xc5a015c08b0055 0x4cc35f808b8926 0x1f40688701026a 0x48604087008203))) (q (q (w 0xac0808069013a 0x1c11983e70036 0x2a3403c83a1005e 0x262015c0850506) (w 0xdfc33d81ff0026 0x4cc04586d682d7 0x29c219408b826a 0x22c03e88d30926)) (q (w 0x33c3a4816b0e2e 0x16c401581ff00aa 0x1c1d0808506e2 0x14d41cf402b80f2) (w 0x1042498c450372 0x1a4048809f012e 0x6c17a81010f12 0x1e0c3c283e70f2e)))) (q (q (q (w 0x8cc390878b0f1a 0x1a6c1d0800700de 0xa0c546862702c6 0x156042802f0056) (w 0x1fc02184930059 0xf9c00d8011038a 0x8cc3d181670482 0x17dc1d0800700de)) (q (w 0x460ff808506e2 0xc8c078800b0295 0x8cc1f3801b0072 0x441d0800700de) (w 0x214017802b00aa 0x1bc02a8011003a 0x1c04283a10056 0x4623f806c8017))) (q (q (w 0x8cc04081b50e01 0x76042837110c2 0x6c242849716d1 0xdfc513801d07ce) (w 0x1c017878d0f0a 0x122200ec233010a 0x1ca015c7030172 0x741f3801b0022)) (q (w 0x2c040802b0466 0xae0428007005e 0xf9c00d800301bd 0x7401581630c0a) (w 0x214119800b0022 0x802001c02f000e 0x1e0408003002e 0x1e52005c0930075))))) (q (q (q (q (w 0xa9415c4011806a 0x10bc1bf825704a2 0x1fd4406822b019e 0x34c01e401d8e8a) (w 0x26c28a879f08c2 0x2b8c1e087ad0a5e 0x1e8439281ff0972 0x441bf867b0f56)) (q (w 0xae00180170402 0x1e7c1c0843715e1 0x8643d6809b1332 0xac00d83690d82) (w 0x7fc10084b90466 0x19ec3d587a10e4a 0xc00b801106fe 0xb61ef84188057))) (q (q (w 0xb601682eb10e5 0x46c2138a0b0f3d 0x2bc0a2802f9332 0x1eac0ff802d0f5a) (w 0x443d3837f0cf6 0x14a016c02b0dc6 0x8643d68145005e 0xb400d83690d82)) (q (w 0xdfc33d802b0dc6 0x7fc11987ab0f4e 0x740fd802b8022 0x12e400881ff0056) (w 0x13a00ec00308f6 0x113447882a10532 0x14b458189cb17d6 0x1e0c03784610a2a)))) (q (q (q (w 0x622015c37f0cf6 0x8cc01587ad0a5e 0x1c94001847b0972 0x1c3c181ff0f42) (w 0x5fa015c7ab003a 0x2052016c1630c0a 0x18140fd802d06c2 0x74003800f02c6)) (q (w 0x240bc40078056 0x261a6802100e2 0x1c0018143004d 0x55c1078158801f) (w 0xf6c2538391025e 0x2041a6810301c2 0x127200ec0170362 0x34c0a58021866e))) (q (q (w 0x741ed839102ea 0x2401381810206 0x5c0d8800f0102 0x1c1198003069a) (w 0x432004c3e1000f 0x1d6c0a48b230626 0x23c4f080f901ca 0x24274843d066e)) (q (w 0x8cc00380030256 0x3e2b386b48013 0x7da00bc4ad0e31 0x231a00ec37f0cf6) (w 0xb9c0a889e102de 0xae33184e9088e 0x5dc0e184ab025d 0x2782016c02b02aa))))))) (q (q (q (q (q (q (w 0x38c162402f90ca 0x104c18d82090012 0xbc119802d0cc6 0x260038003086a) (w 0x243ad83370cc5 0xba004c007086a 0x1a01acb2308fe 0xf9c00340398cc6)) (q (w 0x434179821c8077 0x7dc33f8a8d0256 0x13a42c2852d0036 0x11840048039088e) (w 0x1c1198003005a 0x55c10482c50812 0xb401a8039088e 0xec1198003000e))) (q (q (w 0xf9c00e801a806b 0xe422389f70a5a 0xb42308009006a 0x2600380030466) (w 0x218411980dd0e05 0x240d2800706e2 0x14c412883b6803b 0x198a016c22b085e)) (q (w 0x1afa01ac3e70a4a 0x1c01cc25907f6 0x74435f403b8f06 0x27401d824b0082) (w 0x6c01a80090f06 0xee119800707ce 0xec24984090e01 0x243c18791085e)))) (q (q (q (w 0xd400e403b800e 0x15da00ec03b000e 0xf63d6879f0532 0x124c01e842f0179) (w 0xec0ff801d0812 0xd41f3801b0012 0xc4108233000e 0xd64d0801d800e)) (q (w 0x234c09b85670029 0x542098662802b 0xd40048007025a 0x69400e8558802b) (w 0x5600a80350012 0x1c00484090259 0xa004c035002a 0x2600480071042))) (q (q (w 0x22400b80210961 0xd3415b802707ce 0x241198003000e 0x15c1dd8032802b) (w 0x1c004834d002a 0x33c07540038006 0x36c1f784e0800f 0x118c03281050232)) (q (w 0x19ec0ff80130abe 0x1814298857306fe 0x844547400982c6 0x10d40f388c10702) (w 0x31c0828120802b 0x15640018533002a 0x6fc15a81a2802b 0x1e5c1458a530062))))) (q (q (q (q (w 0x1e442988015002f 0x1e34299878f0f06 0x27ac0b186050f16 0x12ea00ac003040a) (w 0x8cc387801900ee 0x1c3a00ec0810006 0x4dc36640218132 0x1c34082894104b2)) (q (w 0x4c01084630456 0x5041bf867b03fe 0x1bba010c0030306 0x1b32018c6cf00b6) (w 0xc4231822b04b2 0x60c01081350266 0x181446184350192 0xc1bf867b02c6))) (q (q (w 0xce2010c01503fe 0x10421b841f03ca 0x146419186e30702 0x1e940c18a531176) (w 0x16c43d687a701e6 0x27ac1bf867b06e2 0x540ff8003040a 0x29404140318042)) (q (w 0xce115870d04b2 0x1a01ac019130d 0x5401080310092 0x16cc25d40158102) (w 0x4140d980ca8043 0x54c0d540318f06 0x1e0c00a80310e02 0x1e0c3c88531002e)))) (q (q (q (w 0x1e2c3c685330f1e 0x8144f581630c0a 0x8400c40178006 0x1e8c381879f0f4a) (w 0xc1bf867b0466 0x7fc040801d0063 0x6a00ec015002e 0x1c2411980d10012)) (q (w 0x740c680210e62 0x8cc04080310066 0x7fc00a837f0cf6 0x14bc3d54009802e) (w 0x1e7c3d280870042 0xdfc33d87a30f5a 0xd40108126803b 0x19ec01984630a2a))) (q (q (w 0x7fc00e811f06fe 0xc0048233002a 0x12c004c081002e 0x1e8c58e87a4802b) (w 0x4c0cb8802802f 0x5400b867b03fe 0xdc42f3837f0012 0x2400a801703f6)) (q (w 0x7600183710bce 0x134c0518b1512cd 0x76c129814d02ca 0x11c495822b0a62) (w 0xa8c1528b1d0ff6 0xc54205813b0542 0x4c00b801d033e 0x1814119801503fe)))))) (q (q (q (q (q (w 0xdc42f381630cda 0x24001837f0cf6 0x2d400440178ae6 0x200c0d480f6803b) (w 0xc0b186050466 0x5400b801d0012 0x67c58e80c08043 0x5c00a802103fe)) (q (w 0xdc42f38009003a 0x2400080f28013 0x6c2a980f2802b 0x2184119801507ce) (w 0x204227401586e2 0x611582330002 0x8cc1f3819b0035 0x412c837110c2))) (q (q (w 0x20400480150456 0x8ac01c87828003 0x1c0c0da8018802b 0x5e1b888610466) (w 0x7600180510001 0x86119812b0001 0x9ba018c1070e01 0x18143c88c3b07f6)) (q (w 0x23fc35f878302c6 0x181411987830f22 0xf04371403382c6 0xdfc33d8013019a) (w 0x40ff87a50e4a 0x8601980210006 0x181411980d90985 0xb4401403582c6)))) (q (q (q (w 0x7fc00981630c0a 0x179c09e837f0cf6 0xd42af887706e2 0x15cc1b885e708f6) (w 0xc00080090042 0x21dc08f40098066 0x179c0198009003a 0x6000800306e2)) (q (w 0x12fc073822502b5 0x2600080030466 0x4600880150f05 0x1e7a009c01901e5) (w 0x114400d8a75015a 0xf9c1fb866301de 0x4c1ab80810e06 0x5600080110466))) (q (q (w 0x1b8c07480d50f3d 0x1e943d380110002 0x21840b1869b0f5a 0xa0c32183710b62) (w 0x5407980410006 0x5411c80f2802b 0x43417983c4802b 0x20424d82771646)) (q (w 0x4e415081cf08da 0x6c45f80950a52 0xf9c1fb83fb0cc6 0x8cc0c880090102) (w 0x1bda00ec0010006 0x440528041019e 0x42c003801d002a 0x2040088015003a))))) (q (q (q (q (w 0x4200ac0f1000f 0x760018007006a 0xa8442681bf0f49 0x22fc53a811709a6) (w 0x241ab846107ee 0x8144f580010022 0x60018007003a 0x1c3d280d90021)) (q (w 0x22c46940078006 0x4421780cf0926 0x1c000801d002a 0x1c000801103f2) (w 0xdc42f382628003 0x7ec00187a50026 0x201c06c8794800f 0x1e00180070322))) (q (q (w 0x2600389130001 0x218411983ef0381 0x1e0c12c86bf06e2 0x4609080190212) (w 0x179c008823300b9 0x1bda008c00306e2 0x29406780eb0082 0x42c00880170012)) (q (w 0x2040088009002e 0x30c42e588008027 0xc00483710bce 0x4600880cf0026) (w 0x4600880b50025 0x9041fd81c50975 0xd3c0ff8bd702ba 0x4fc11f40138466)))) (q (q (q (w 0x30d416c824f05e6 0xfec00d8327038a 0x142420d83e7132a 0x12941198013039a) (w 0xdc42fb8011000e 0x43c18283151a 0x247c42640138006 0x27ac009802308c2)) (q (w 0x8cc3c187a5040a 0x1c00880030002 0x96405b86be8003 0x4003822b07f6) (w 0x2fc36f40018012 0x90c001c0010152 0x4942a486de800f 0x58c06b817c8013))) (q (q (w 0x1dec3bf8777019e 0x1dac3b4871d0eea 0x10ba008c4b90002 0x1c0c38680cf01f6) (w 0x1c5438086f90e16 0x12e416780190e22 0x3643bc40118022 0x4400380010ed2)) (q (w 0x5606c870e8027 0x4400380190e02 0x8aa008c013059e 0x643818041096a) (w 0x4c24086d88027 0x58c30287030e02 0x240f840138032 0x1da43b580130152)))))))) (q (q (q (q (q (q (w 0x2600081630c0a 0x75c0ec819d0141 0x1c7c15182a500c2 0x179c004804d048e) (w 0x4c0b183710c0a 0x1ddc3ba87690ed6 0x1e02004c0070002 0x58c30283610326)) (q (w 0x30542f64017860a 0x5c6058779154a 0x81400489eb060a 0x1c000876b0ed2) (w 0x4c16780130022 0xe641a981ba8013 0x19ac23285150ac2 0x75c2d3827f0c9e))) (q (q (w 0x181433685e70cf6 0xdfc15182a504ca 0x10bc115816306e2 0x408786fe8023) (w 0x5e00c80090362 0x1c4400b825d0e2d 0x1c0c25c81b10022 0x1c5438086f90e16)) (q (w 0x64003800908f6 0x640038701002a 0xe16780028013 0x4ac00340098012) (w 0x760d08006802f 0x1c1d0816d00e9 0x18c1b84021803a 0x1c2407683b28047)))) (q (q (q (w 0x19e4191806b0046 0x2cec102814b0c7a 0x2453183e1022a 0x7400383a102da) (w 0x5b40d240238042 0x8401180070742 0x164502401d803a 0x44c2fe4021800a)) (q (w 0x1a011c3e1120e 0xfc364402d8062 0xfd40c783230d6a 0x134c2fe8915099a) (w 0x155c129819504fe 0x19b42f3806b027a 0xa8c152863d0cf2 0x8ac102816306e2))) (q (q (w 0x11ec25c855f085e 0x8c08a80210ae6 0x1c00480170166 0x7408880088047) (w 0xa4249842e8067 0x2cc00280670156 0xcc00e8009002e 0x1a014c48d003b)) (q (w 0xd63c58721018a 0xa40d2802d0051 0x123200ec033003a 0x2e541264029805a) (w 0xac5f98b4f02e6 0x185410983410eb6 0x12340148023008a 0x1c01088bf005e))))) (q (q (q (q (w 0x741fb80170166 0x2ac07a40218012 0x2400b80b3091a 0xcf40054023803a) (w 0x2e00480170166 0x33c3a487f70189 0x84011802d0216 0x740058027000e)) (q (w 0x7600380510017 0x7401a8123000d 0x82c1c882fa803b 0x5240a3832e8043) (w 0xd5c05980050042 0x8601a8782800b 0x1c04003800b0029 0x30c5a9400b803a))) (q (q (w 0x6642a340158016 0x11b41d4844502be 0x2cc00284d9002a 0x160058009002e) (w 0x47200ac0cf0911 0x208452a834f186e 0x1ec614401d839a 0x2400b80b307ce)) (q (w 0x5c00e8023800e 0x760058009000e 0x122c09880150041 0x740048017000a) (w 0x16405d8036800b 0x29ac138817316c2 0x198c1ac8373001a 0x73438d832507f6)))) (q (q (q (w 0x2cc00e80050556 0x2c0048007002e 0x36302814e800b 0x244c387856f0e2d) (w 0x1c0438180231042 0x2c0038009000a 0x6439180058006 0x2e00289a08013)) (q (w 0x56002800101f9 0x10d421789490049 0x1c0c388810b05f2 0x6438a870d0e02) (w 0x764f48662802f 0x1c381817b0f35 0x740b04021800a 0x840188123029e))) (q (q (w 0xbe446283a1000e 0x5e00b81630c0a 0x9a415380c50db1 0x1444085401d885e) (w 0x6fc091824f0542 0x8e00380310456 0xc4011801d0359 0x2524462800b027a)) (q (w 0x5c003800905f2 0x2e07f87828013 0x2c00381230061 0x1c8c00482830b5e) (w 0x2600a82cf000a 0x155c0cf8011178d 0x1c0c38586f908f6 0xb3c00c87150e02)))))) (q (q (q (q (w 0x8340048015000e 0x762005c0150032 0x8ac17c88c5030e 0x24540628bc68023) (w 0xa940cf827f0022 0x33c13485570546 0x84018813d085e 0x25242af800908f6)) (q (w 0xdfc33d82f9118a 0x5416780070016 0x2416781848013 0x4a003c007002a) (w 0xf9c009400987f6 0x1b7c22486bc8017 0x90c00087690152 0x454004837110c2))) (q (q (w 0x1427b40018016 0x4409181688023 0x400482830b5e 0x60058115000a) (w 0x58c0068913000d 0x400987030e02 0xe16380018006 0x2002c1290001)) (q (w 0x1dd405840018596 0x6bc38140078e3a 0x1bfa004c6c10ed6 0xc004400b801e) (w 0xfc400f800a8013 0x17c00183e7011a 0x2600080090006 0x2e00d80d10ed5)))) (q (w 0x22006c3fb0011 0x344003400987d2 0xdc4002801b0016 0x3417e40058012) (w 0x8003000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h96 h97 h108 h112 h114 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4157,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1259,Z2276,Z3596⟩,⟨(R Z509 u66 66),Z1453,(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨(R Z694 u16 16),Z1777,(R (R Z2881 u24 24) u55 55),Z3965⟩,⟨Z966,Z2064,(R Z3202 u61 61),Z4049⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨Z539,Z1500,(R Z2670 u36 36),Z3876⟩,⟨(R (R Z750 u7 7) u31 31),(R u108 (R u98 Z1839 98) 108),Z2958,Z3985⟩,⟨Z1039,Z2109,Z3318,(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),Z2365,Z3738⟩,⟨(R u4 Z579 4),Z1545,(R (R Z2724 u55 55) u61 61),(R Z3925 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,Z2991,Z4011⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3464,Z4103⟩⟩,⟨⟨Z406,Z1407,Z2488,Z3805⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z2779,Z3945⟩,⟨Z924,(R u98 Z1950 98),Z3086,Z4030⟩,⟨Z1158,(R u108 Z2252 108),Z3539,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1274,Z2289,Z3616⟩,⟨Z518,(R (R Z1470 u31 31) u61 61),Z2623,Z3854⟩,⟨Z711,Z1781,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3971⟩,⟨(R u18 Z985 18),Z2076,(R (R Z3226 u125 125) u128 128),Z4055⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u82 Z1323 82),Z2335,Z3690⟩,⟨Z547,Z1504,Z2680,Z3882⟩,⟨Z761,Z1867,(R Z2963 u125 125),Z3993⟩,⟨Z1058,(R Z2115 u97 97),Z3331,(R Z4076 u96 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1381,(R u112 Z2370 112),Z3763⟩,⟨Z621,(R u127 (R u95 Z1594 95) 127),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),Z2997,Z4015⟩,⟨(R u82 Z1113 82),Z2183,Z3489,Z4109⟩⟩,⟨⟨(R u65 Z441 65),Z1414,Z2513,Z3813⟩,⟨Z654,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2787,Z3951⟩,⟨Z936,Z1969,(R (R Z3096 u44 44) u59 59),Z4034⟩,⟨(R u95 Z1166 95),(R u112 (R u108 Z2256 108) 112),Z3553,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4165,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1283,(R Z2299 u61 61),Z3620⟩,⟨Z522,(R u95 Z1475 95),(R Z2643 u119 119),Z3861⟩,⟨Z722,Z1791,Z2932,Z3977⟩,⟨(R u82 Z1009 82),Z2093,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4061⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1334 82),(R u112 Z2356 112),Z3718⟩,⟨Z554,Z1509,Z2691,Z3886⟩,⟨Z804,Z1880,Z2968,Z3997⟩,⟨Z1069,(R u34 Z2137 34),Z3339,Z4081⟩⟩,⟨⟨Z343,Z1395,(R u63 Z2394 63),Z3784⟩,⟨Z626,(R u127 (R u95 Z1599 95) 127),(R (R Z2752 u119 119) u125 125),Z3936⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1916 34) 40),Z3004,(R Z4019 u96 96)⟩,⟨(R u82 Z1121 82),(R (R Z2195 u44 44) u59 59),Z3500,Z4113⟩⟩,⟨⟨(R u65 Z449 65),Z1429,(R (R Z2539 u97 97) u114 114),Z3829⟩,⟨Z659,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z3957⟩,⟨Z950,(R (R Z2006 u104 104) u111 111),(R (R Z3119 u123 123) u128 128),Z4039⟩,⟨Z1212,(R u112 (R u108 Z2261 108) 112),Z3575,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1293 18),Z2311,Z3641⟩,⟨Z529,(R u95 Z1485 95),Z2652,Z3868⟩,⟨(R (R Z746 u7 7) u16 16),(R Z1795 u97 97),(R (R Z2938 u59 59) u61 61),Z3981⟩,⟨Z1027,Z2100,(R u63 Z3269 63),(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1349,Z2361,Z3724⟩,⟨Z558,Z1515,Z2700,Z3921⟩,⟨(R (R Z824 u72 72) u96 96),Z1887,Z2975,Z4007⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3452,Z4095⟩⟩,⟨⟨(R Z347 u72 72),Z1400,(R u63 Z2401 63),Z3792⟩,⟨Z632,(R (R Z1629 u16 16) u31 31),Z2762,Z3940⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R Z3015 u114 114),Z4024⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u108 Z2205 108),Z3524,Z4119⟩⟩,⟨⟨Z460,(R Z1443 u96 96),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨Z665,Z1765,(R Z2804 u114 114),Z3961⟩,⟨Z962,(R u40 Z2014 40),(R Z3198 u61 61),Z4045⟩,⟨Z1236,(R u112 (R u108 Z2267 108) 112),Z3589,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4158,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1265,Z2278,Z3613⟩,⟨Z512,Z1455,(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨(R (R Z695 u6 6) u16 16),Z1778,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3966 u96 96)⟩,⟨Z969,Z2065,Z3220,(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3683⟩,⟨Z541,Z1501,(R Z2671 u36 36),Z3879⟩,⟨Z752,Z1852,(R (R Z2959 u123 123) u125 125),Z3986⟩,⟨Z1044,(R Z2111 u97 97),Z3325,(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1368 95),(R u112 Z2367 112),Z3739⟩,⟨(R (R Z588 u16 16) u44 44),Z1546,(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,Z2992,Z4012⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),Z3465,Z4104⟩⟩,⟨⟨(R u1 Z414 1),Z1411,Z2499,Z3806⟩,⟨Z648,(R u34 (R u1 Z1666 1) 34),Z2781,(R Z3946 u96 96)⟩,⟨Z926,(R Z1955 u104 104),(R (R Z3092 u44 44) u59 59),Z4031⟩,⟨(R u95 Z1160 95),(R u108 Z2253 108),Z3540,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1277,Z2291,Z3617⟩,⟨Z519,(R (R Z1471 u31 31) u61 61),Z2630,Z3858⟩,⟨Z718,Z1782,Z2912,Z3973⟩,⟨(R u82 Z997 82),Z2077,(R (R Z3227 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R u82 Z1325 82),Z2339,Z3706⟩,⟨Z548,Z1506,Z2681,Z3883⟩,⟨(R u95 Z764 95),Z1872,(R (R Z2964 u123 123) u125 125),Z3994⟩,⟨Z1059,(R u34 Z2122 34),Z3333,(R Z4077 u96 96)⟩⟩,⟨⟨Z340,(R u95 Z1384 95),(R u112 Z2371 112),Z3765⟩,⟨Z622,(R u127 (R u95 Z1595 95) 127),(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨(R u18 Z890 18),(R Z1904 u97 97),Z2998,Z4016⟩,⟨(R u82 Z1114 82),(R (R Z2191 u44 44) u59 59),Z3491,Z4110⟩⟩,⟨⟨(R u65 Z443 65),Z1423,Z2525,Z3817⟩,⟨Z656,(R u98 Z1735 98),Z2788,Z3953⟩,⟨Z937,(R (R Z1984 u7 7) u55 55),(R u108 Z3111 108),(R Z4035 u96 96)⟩,⟨Z1167,(R u108 Z2257 108),Z3560,Z4130⟩⟩⟩,⟨⟨⟨⟨Z88,Z4166,Z88,Z88⟩,Z1286,(R Z2300 u61 61),Z3632⟩,⟨Z524,Z1478,(R (R Z2645 u119 119) u123 123),Z3862⟩,⟨Z724,Z1792,(R (R Z2933 u59 59) u61 61),Z3978⟩,⟨(R u82 Z1011 82),Z2094,(R u63 Z3265 63),Z4062⟩⟩,⟨⟨(R u65 Z221 65),Z1341,(R u112 Z2357 112),Z3719⟩,⟨Z555,Z1510,(R Z2696 u114 114),Z3918⟩,⟨(R u112 Z807 112),Z1881,Z2969,Z3998⟩,⟨Z1070,(R Z2140 u44 44),Z3341,Z4083⟩⟩,⟨⟨Z344,Z1397,(R u63 Z2396 63),Z3787⟩,⟨Z627,(R (R u95 Z1600 95) u96 96),Z2753,Z3937⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1917 34) 40),Z3010,Z4020⟩,⟨Z1129,(R Z2196 u59 59),Z3505,Z4114⟩⟩,⟨⟨(R u65 Z450 65),Z1430,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z660,Z1746,Z2795,Z3958⟩,⟨Z952,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3177,Z4040⟩,⟨Z1215,(R u112 (R u108 Z2262 108) 112),Z3577,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1296 18),Z2320,Z3644⟩,⟨Z530,(R u95 Z1487 95),Z2654,Z3873⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1796 u97 97),Z2946,Z3982⟩,⟨Z1032,Z2102,(R u63 Z3271 63),(R Z4067 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),Z2362,Z3733⟩,⟨Z560,Z1516,Z2710,Z3922⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,Z2977,Z4008⟩,⟨(R u18 Z1083 18),(R u98 Z2152 98),Z3460,Z4097⟩⟩,⟨⟨(R Z349 u72 72),Z1401,(R u63 Z2402 63),Z3800⟩,⟨Z634,(R (R (R Z1630 u16 16) u24 24) u31 31),Z2767,Z3941⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1938 98),(R Z3016 u114 114),Z4026⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2211,Z3528,Z4120⟩⟩,⟨⟨Z471,(R Z1445 u96 96),Z2594,Z3837⟩,⟨Z667,Z1766,(R Z2805 u114 114),Z3962⟩,⟨Z963,(R u40 (R u8 Z2021 8) 40),(R Z3199 u61 61),Z4046⟩,⟨Z1239,(R u112 (R u108 Z2268 108) 112),Z3591,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4159,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1268,Z2281,Z3614⟩,⟨Z515,Z1464,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨Z699,Z1779,(R (R Z2907 u119 119) u128 128),Z3969⟩,⟨Z970,Z2068,(R (R Z3224 u125 125) u128 128),Z4053⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨Z542,Z1502,Z2678,Z3880⟩,⟨(R u95 Z753 95),Z1854,(R (R Z2960 u123 123) u125 125),(R Z3987 u96 96)⟩,⟨Z1046,(R Z2112 u97 97),Z3327,(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1378 95),(R u112 Z2368 112),Z3741⟩,⟨(R Z612 u68 68),(R Z1547 u96 96),Z2732,Z3928⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),Z2994,Z4013⟩,⟨(R u82 Z1108 82),Z2170,Z3467,Z4106⟩⟩,⟨⟨(R u1 Z417 1),Z1412,Z2511,Z3809⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),Z2782,Z3949⟩,⟨Z934,Z1958,(R Z3093 u59 59),Z4032⟩,⟨Z1161,(R u112 (R u108 Z2254 108) 112),Z3542,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4163,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1280,Z2294,Z3618⟩,⟨Z520,(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3859⟩,⟨Z720,Z1789,Z2921,Z3975⟩,⟨(R u82 Z1000 82),Z2086,(R Z3229 u128 128),Z4059⟩⟩,⟨⟨Z194,(R u82 Z1329 82),Z2348,Z3708⟩,⟨Z550,Z1507,Z2682,Z3884⟩,⟨(R u95 Z767 95),Z1874,Z2965,Z3995⟩,⟨Z1064,(R u34 Z2125 34),Z3335,(R Z4078 u96 96)⟩⟩,⟨⟨Z341,(R Z1391 u123 123),Z2374,Z3773⟩,⟨Z624,(R u127 (R u95 Z1597 95) 127),(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3001,Z4017⟩,⟨(R u82 Z1115 82),(R (R Z2193 u44 44) u59 59),Z3495,Z4111⟩⟩,⟨⟨(R u65 Z446 65),Z1424,(R (R Z2537 u97 97) u114 114),Z3826⟩,⟨Z657,(R u98 Z1736 98),Z2789,Z3955⟩,⟨Z938,Z1997,(R u108 Z3113 108),Z4036⟩,⟨(R u95 Z1169 95),(R u108 Z2258 108),Z3572,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1287,(R Z2302 u61 61),Z3633⟩,⟨Z525,Z1479,(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨Z737,(R Z1793 u97 97),(R (R Z2934 u59 59) u61 61),Z3979⟩,⟨Z1023,Z2096,(R u63 Z3266 63),Z4063⟩⟩,⟨⟨(R u65 Z225 65),Z1343,(R u112 Z2358 112),Z3721⟩,⟨Z556,Z1513,(R Z2697 u114 114),Z3919⟩,⟨(R u112 Z810 112),Z1882,Z2971,Z4005⟩,⟨Z1074,(R u108 (R u98 Z2145 98) 108),Z3434,Z4091⟩⟩,⟨⟨Z345,Z1398,(R u63 Z2398 63),Z3789⟩,⟨Z628,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2755,Z3938⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),(R Z3012 u114 114),Z4022⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u108 Z2198 108),Z3506,Z4116⟩⟩,⟨⟨(R u65 Z452 65),(R Z1441 u96 96),(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨Z663,Z1763,Z2799,Z3959⟩,⟨Z953,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3195,Z4042⟩,⟨(R (R Z1229 u72 72) u96 96),(R u108 Z2265 108),Z3578,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨Z531,Z1490,Z2656,Z3874⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u108 (R u98 Z1827 98) 108),Z2947,Z3983⟩,⟨Z1037,Z2103,(R u63 Z3273 63),(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),Z2363,Z3735⟩,⟨Z562,Z1533,(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,Z2978,Z4009⟩,⟨(R u18 Z1094 18),(R u108 (R u98 Z2154 98) 108),Z3462,Z4099⟩⟩,⟨⟨(R Z350 u72 72),Z1403,(R u112 (R u108 Z2474 108) 112),Z3801⟩,⟨Z637,(R (R (R Z1631 u16 16) u24 24) u31 31),Z2768,Z3943⟩,⟨Z917,(R u98 Z1948 98),(R Z3017 u114 114),Z4028⟩,⟨Z1156,(R (R Z2222 u111 111) u123 123),Z3536,Z4121⟩⟩,⟨⟨Z472,(R Z1446 u96 96),Z2598,Z3839⟩,⟨Z668,(R Z1768 u36 36),Z2859,Z3963⟩,⟨Z964,(R u40 (R u8 Z2027 8) 40),(R Z3200 u61 61),Z4047⟩,⟨Z1247,(R u108 Z2269 108),Z3594,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1271,Z2283,Z3615⟩,⟨Z516,(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨Z700,Z1780,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3970⟩,⟨(R u18 Z972 18),Z2070,(R (R Z3225 u125 125) u128 128),Z4054⟩⟩,⟨⟨(R Z139 u68 68),(R u82 Z1322 82),Z2329,Z3686⟩,⟨Z543,Z1503,Z2679,Z3881⟩,⟨(R u95 Z758 95),Z1866,(R (R Z2961 u123 123) u125 125),(R Z3988 u96 96)⟩,⟨Z1053,(R Z2114 u97 97),Z3328,(R Z4075 u96 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u95 Z1379 95),(R u112 Z2369 112),Z3756⟩,⟨Z618,(R u127 (R u95 Z1592 95) 127),Z2736,Z3929⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),Z2995,Z4014⟩,⟨(R u82 Z1109 82),Z2181,Z3488,Z4108⟩⟩,⟨⟨(R u65 Z440 65),Z1413,Z2512,Z3810⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),Z2783,Z3950⟩,⟨Z935,(R u40 Z1959 40),(R (R Z3094 u44 44) u59 59),Z4033⟩,⟨(R u95 Z1163 95),(R u112 (R u108 Z2255 108) 112),Z3543,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1282,(R Z2297 u61 61),Z3619⟩,⟨Z521,(R u95 Z1474 95),(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z721,Z1790,Z2922,Z3976⟩,⟨(R u82 Z1007 82),Z2091,(R u63 Z3235 63),Z4060⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),Z2349,Z3716⟩,⟨Z551,Z1508,Z2690,Z3885⟩,⟨(R Z772 u111 111),Z1877,Z2966,Z3996⟩,⟨Z1065,(R u34 Z2134 34),Z3337,Z4079⟩⟩,⟨⟨Z342,Z1394,Z2375,Z3774⟩,⟨Z625,(R u127 (R u95 Z1598 95) 127),(R Z2751 u125 125),Z3935⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1906 34) 40),Z3003,Z4018⟩,⟨(R u82 Z1120 82),(R (R Z2194 u44 44) u59 59),Z3496,Z4112⟩⟩,⟨⟨(R u65 Z447 65),Z1428,(R (R Z2538 u97 97) u114 114),Z3828⟩,⟨Z658,(R u98 Z1739 98),Z2793,Z3956⟩,⟨Z940,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u108 Z3117 108),Z4038⟩,⟨(R u95 Z1172 95),(R u108 Z2259 108),Z3574,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1290 18),Z2307,Z3639⟩,⟨Z528,(R u95 Z1484 95),Z2647,Z3866⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R Z1794 u97 97),(R (R Z2935 u59 59) u61 61),Z3980⟩,⟨Z1025,Z2097,(R u63 Z3268 63),Z4064⟩⟩,⟨⟨(R u65 Z226 65),Z1344,(R u112 Z2359 112),Z3722⟩,⟨Z557,Z1514,(R Z2699 u114 114),Z3920⟩,⟨(R u112 Z816 112),Z1886,Z2972,Z4006⟩,⟨Z1076,(R u98 Z2148 98),Z3439,Z4093⟩⟩,⟨⟨Z346,Z1399,(R u63 Z2399 63),Z3791⟩,⟨Z630,(R (R Z1628 u24 24) u31 31),Z2757,Z3939⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R Z3013 u114 114),Z4023⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u108 Z2200 108),Z3517,Z4118⟩⟩,⟨⟨Z455,(R Z1442 u96 96),(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨Z664,Z1764,(R Z2802 u114 114),Z3960⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),Z3196,Z4044⟩,⟨Z1235,(R u112 (R u108 Z2266 108) 112),Z3579,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1299 18),(R Z2324 u111 111),Z3661⟩,⟨Z532,(R Z1498 u125 125),Z2665,Z3875⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R u98 Z1828 98),Z2948,Z3984⟩,⟨Z1038,Z2106,Z3317,(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),Z2364,Z3737⟩,⟨(R u4 Z573 4),Z1536,(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,Z2989,Z4010⟩,⟨(R (R Z1100 u6 6) u24 24),(R u108 (R u98 Z2157 98) 108),Z3463,Z4101⟩⟩,⟨⟨(R Z351 u72 72),Z1404,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3803⟩,⟨Z638,(R (R Z1632 u16 16) u24 24),Z2778,Z3944⟩,⟨Z922,(R u98 Z1949 98),Z3071,Z4029⟩,⟨(R u95 Z1157 95),(R u112 (R u108 Z2250 108) 112),Z3538,Z4122⟩⟩,⟨⟨Z486,Z1452,Z2610,Z3840⟩,⟨Z670,(R Z1770 u36 36),(R u40 Z2873 40),Z3964⟩,⟨Z965,(R (R u40 (R Z2032 u36 36) 40) u48 48),(R Z3201 u61 61),Z4048⟩,⟨Z1248,(R u108 Z2273 108),Z3595,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
