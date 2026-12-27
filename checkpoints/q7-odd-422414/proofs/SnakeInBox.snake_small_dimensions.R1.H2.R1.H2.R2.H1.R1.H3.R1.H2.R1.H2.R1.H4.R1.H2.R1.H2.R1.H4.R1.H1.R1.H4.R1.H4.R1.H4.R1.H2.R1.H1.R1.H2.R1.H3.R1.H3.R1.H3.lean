import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2571626 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953460911) (lf 16980517101) (lf 155655)) (node (lf 88520417992845) (lf 103366643826842) (lf 139104060407996) (lf 88520417992845)) (node (lf 32437673615379) (lf 1679437) (lf 3391851) (lf 32437673615379)) (node (lf 106113677910169) (lf 999920078253801626) (lf 136351656640566) (lf 106113677910169))) (node (node (lf 13355901063) (lf 133602945163411) (lf 132507124957360) (lf 13355901063)) (node (lf 14161436819) (lf 12953559197) (lf 3408159) (lf 14161436819)) (node (lf 102815008776331) (lf 16309199059) (lf 3416479) (lf 102815008776331)) (node (lf 11745419399) (lf 1135028616763637916) (lf 128656685744206) (lf 11745419399))) (node (node (lf 13624369291) (lf 101717107957927) (lf 13724918087124272185396) (lf 13624369291)) (node (lf 12282175639) (lf 1679561) (lf 3162419) (lf 12282175639)) (node (lf 8117414157133615939724) (lf 14564352151) (lf 113259898847256) (lf 8117414157133615939724)) (node (lf 102816082649227) (lf 15637995687) (lf 133057014022256) (lf 102816082649227))) (node (node (lf 96216999387275) (lf 136902151184567) (lf 136905574121688) (lf 96216999387275)) (node (lf 119307817394325) (lf 15638143177) (lf 3342661) (lf 119307817394325)) (node (lf 999886538786652302) (lf 16711885001) (lf 105563719991326) (lf 999886538786652302)) (node (lf 1360113478899417102) (lf 1630362445917470794) (lf 1360113478899417102) (lf 1360113478899417102)))) (node (node (node (lf 1204363) (lf 132504104607919) (lf 1974511) (lf 1204363)) (node (lf 792721505079378060) (lf 35738222026781) (lf 3162371) (lf 792721505079378060)) (node (lf 50031738740763) (lf 15906611405) (lf 3375473) (lf 50031738740763)) (node (lf 106113677893777) (lf 68725718605853) (lf 128655343566906) (lf 106113677893777))) (node (node (lf 110511187435657) (lf 133053390676114) (lf 134706483716307) (lf 110511187435657)) (node (lf 116558434312338) (lf 1135012671898730652) (lf 3522847) (lf 116558434312338)) (node (lf 120409073868939) (lf 16309182611) (lf 95667175669776) (lf 120409073868939)) (node (lf 3825541159) (lf 1827023) (lf 1785946) (lf 3825541159))) (node (node (lf 9731940491) (lf 101167352135846) (lf 139104933028053) (lf 9731940491)) (node (lf 100615985488007) (lf 1630279) (lf 3391803) (lf 100615985488007)) (node (lf 10551681742394114621454) (lf 14967005383) (lf 136349643374616) (lf 10551681742394114621454)) (node (lf 1548459) (lf 16040648871) (lf 1548459) (lf 1548459))) (node (node (lf 113809185431687) (lf 136352328261814) (lf 136904768684216) (lf 113809185431687)) (node (lf 119309428072601) (lf 58829979639883) (lf 3539279) (lf 119309428072601)) (node (lf 35736342749213) (lf 136903761928345) (lf 128653464518686) (lf 35736342749213)) (node (lf 1071953480082866342) (lf 1071986469458690250) (lf 1071953480082866342) (lf 1071953480082866342)))) (node (node (node (lf 9597689991) (lf 16174686353) (lf 16040943791) (lf 9597689991)) (node (lf 10134659219) (lf 68723839311925) (lf 3482023) (lf 10134659219)) (node (lf 120407194837147) (lf 1504245711217672206) (lf 3539313) (lf 120407194837147)) (node (lf 864779649745649808) (lf 139103053766861) (lf 119859653066816) (lf 864779649745649808))) (node (node (lf 80396297311661228071944203) (lf 1499191) (lf 134156727894226) (lf 80396297311661228071944203)) (node (lf 30238650343447) (lf 1441187618913386528) (lf 3309861) (lf 30238650343447)) (node (lf 8043618171440365453450) (lf 16443416787) (lf 119856431841296) (lf 8043618171440365453450)) (node (lf 1400875) (lf 23757471843) (lf 1917034) (lf 1400875))) (node (node (lf 13758505101) (lf 1515577) (lf 138555110105300) (lf 13758505101)) (node (lf 6715326495144419672198) (lf 1695943) (lf 3350935) (lf 6715326495144419672198)) (node (lf 1288046537603203086) (lf 999917878626533526) (lf 113260167282716) (lf 1288046537603203086)) (node (lf 1450125) (lf 130857454583974) (lf 1450125) (lf 1450125))) (node (node (lf 113811198697611) (lf 1414163272303001642) (lf 1711436585663037500) (lf 113811198697611)) (node (lf 7969822190145161576596) (lf 120410282221707) (lf 3490139) (lf 7969822190145161576596)) (node (lf 18143888220177) (lf 1558296054712582170) (lf 105564793733166) (lf 18143888220177)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)))) (node (node (node (lf 10134610055) (lf 32439284424723) (lf 1657386792527921200) (lf 10134610055)) (node (lf 12013723795) (lf 139101174472891) (lf 3457291) (lf 12013723795)) (node (lf 120407060603019) (lf 7583948873) (lf 3187075) (lf 120407060603019)) (node (lf 30239724199943) (lf 139103053652125) (lf 136352327729216) (lf 30239724199943))) (node (node (lf 10403045515) (lf 3691405351) (lf 133605831098546) (lf 10403045515)) (node (lf 87421443301511) (lf 106115490054304) (lf 3408175) (lf 87421443301511)) (node (lf 121508719763613) (lf 16443482325) (lf 85772107743256) (lf 121508719763613)) (node (lf 15772016811) (lf 15638225095) (lf 2064508) (lf 15772016811))) (node (node (lf 43432789811215) (lf 35737953542169) (lf 2039929) (lf 43432789811215)) (node (lf 84122774184073) (lf 860233) (lf 3506497) (lf 84122774184073)) (node (lf 8191075032088930599054) (lf 122059885166742) (lf 131951865233436) (lf 8191075032088930599054)) (node (lf 1941645) (lf 16712081641) (lf 1941645) (lf 1941645))) (node (node (lf 113811198828687) (lf 103916399648939) (lf 139104664395965) (lf 113811198828687)) (node (lf 32437673631771) (lf 981897982156300426) (lf 3162467) (lf 32437673631771)) (node (lf 88521357631641) (lf 121510733373595) (lf 105565330604086) (lf 88521357631641)) (node (lf 62126769446959) (lf 16175177963) (lf 62126769446959) (lf 62126769446959))))) (node (node (node (node (lf 141838208024582) (lf 11879702673) (lf 16175177933) (lf 141838208024582)) (node (lf 88520417992841) (lf 103366643761306) (lf 1139544861982818492) (lf 88520417992841)) (node (lf 50029859659795) (lf 14832738507) (lf 3457387) (lf 50029859659795)) (node (lf 106113677910161) (lf 999919527894007962) (lf 113262180548666) (lf 106113677910161))) (node (node (lf 13356032135) (lf 133603213598867) (lf 132506990739632) (lf 13356032135)) (node (lf 46731190542357) (lf 16980123837) (lf 3440927) (lf 46731190542357)) (node (lf 120407194820747) (lf 14295916691) (lf 3539325) (lf 120407194820747)) (node (lf 12282290311) (lf 1827035) (lf 131955220676686) (lf 12282290311))) (node (node (lf 13624500363) (lf 101717107957911) (lf 139104933028083) (lf 13624500363)) (node (lf 100615985488019) (lf 1745097) (lf 3326259) (lf 100615985488019)) (node (lf 8117414155484147122316) (lf 14967054535) (lf 1245208) (lf 8117414155484147122316)) (node (lf 129205167055019) (lf 16040878279) (lf 136355548954736) (lf 129205167055019))) (node (node (lf 113809185431691) (lf 136901614297241) (lf 136905574121656) (lf 113809185431691)) (node (lf 101715094446217) (lf 14564270217) (lf 3211591) (lf 101715094446217)) (node (lf 1318945) (lf 14564270233) (lf 113260301500446) (lf 1318945)) (node (lf 1360113478899384334) (lf 1630362445917470762) (lf 1360113478899384334) (lf 1360113478899384334)))) (node (node (node (lf 9799024774) (lf 132503030849681) (lf 16175194319) (lf 9799024774)) (node (lf 792721505079378056) (lf 68723839311931) (lf 3195139) (lf 792721505079378056)) (node (lf 87421711769747) (lf 14832738445) (lf 3408241) (lf 87421711769747)) (node (lf 106113677861009) (lf 68725718556701) (lf 131953878499386) (lf 106113677861009))) (node (node (lf 109960827576454) (lf 4094074931) (lf 134706483716275) (lf 109960827576454)) (node (lf 116558702747794) (lf 1581121) (lf 3178789) (lf 116558702747794)) (node (lf 8043492070650799079562) (lf 1089990970819895442) (lf 102264245534736) (lf 8043492070650799079562)) (node (lf 7046766631) (lf 1826975) (lf 128657491050586) (lf 7046766631))) (node (node (lf 10537246859) (lf 101167352135830) (lf 138555110105330) (lf 10537246859)) (node (lf 10671546503) (lf 179225227747334) (lf 3473723) (lf 10671546503)) (node (lf 1288047087694594070) (lf 14967005335) (lf 86871887822876) (lf 1288047087694594070)) (node (lf 1400973) (lf 130857454813382) (lf 1400973) (lf 1400973))) (node (node (lf 96217938927759) (lf 136351858475160) (lf 2072701) (lf 96217938927759)) (node (lf 119309428007049) (lf 58829174300683) (lf 3359067) (lf 119309428007049)) (node (lf 18144022437905) (lf 1117012018828214424) (lf 131951999451166) (lf 18144022437905)) (node (lf 1071953480082866318) (lf 1071986469458690218) (lf 1071953480082866318) (lf 1071953480082866318)))) (node (node (node (lf 10134560903) (lf 132504104607889) (lf 1958095) (lf 10134560903)) (node (lf 10403094675) (lf 68723839311901) (lf 3514795) (lf 10403094675)) (node (lf 102814874558611) (lf 1071978770998051014) (lf 3342709) (lf 102814874558611)) (node (lf 864779649745617040) (lf 121510733389981) (lf 1572928) (lf 864779649745617040))) (node (node (lf 10403029131) (lf 3825655859) (lf 134156727894194) (lf 10403029131)) (node (lf 10256632912558071889926) (lf 1441187618644951072) (lf 3326245) (lf 10256632912558071889926)) (node (lf 8043618172539877081226) (lf 14832836821) (lf 1179664) (lf 8043618172539877081226)) (node (lf 58827831894059) (lf 16309379299) (lf 1966192) (lf 58827831894059))) (node (node (lf 13758603405) (lf 35737953558581) (lf 991347) (lf 13758603405)) (node (lf 1253401) (lf 13893165191) (lf 3375425) (lf 1253401)) (node (lf 122606352326811) (lf 122060287918230) (lf 119857237147676) (lf 122606352326811)) (node (lf 1941681) (lf 130857051930790) (lf 1941681) (lf 1941681))) (node (node (lf 96217938911367) (lf 1414163272303001626) (lf 1711436585662906428) (lf 96217938911367)) (node (lf 7969822186296669536392) (lf 129206375243915) (lf 3539291) (lf 7969822186296669536392)) (node (lf 35736342732825) (lf 1558295504352788506) (lf 113261375242286) (lf 35736342732825)) (node (lf 26941189333009) (lf 68727060930667) (lf 26941189333009) (lf 26941189333009)))) (node (node (node (lf 11208351879) (lf 11289920813158069854226) (lf 132507124990184) (lf 11208351879)) (node (lf 14161207443) (lf 12685107357) (lf 3211543) (lf 14161207443)) (node (lf 120409073885339) (lf 7583948817) (lf 3219847) (lf 120409073885339)) (node (lf 1324087979945549830) (lf 1135028616763703500) (lf 138551351017536) (lf 1324087979945549830))) (node (node (lf 11476787339) (lf 3691405335) (lf 2007157) (lf 11476787339)) (node (lf 100615985504407) (lf 106115489988768) (lf 3457327) (lf 100615985504407)) (node (lf 6936696433977169445004) (lf 14832803989) (lf 86871619387416) (lf 6936696433977169445004)) (node (lf 12550758539) (lf 15638225063) (lf 131957099724906) (lf 12550758539))) (node (node (lf 43433863553039) (lf 35737953443865) (lf 136905641238745) (lf 43433863553039)) (node (lf 101715094462613) (lf 14564270279) (lf 3522881) (lf 101715094462613)) (node (lf 999887088878043286) (lf 1777753) (lf 138548935098396) (lf 999887088878043286)) (node (lf 1062952877965000844) (lf 16175145161) (lf 1062952877965000844) (lf 1062952877965000844))) (node (node (lf 7600770206283894702214) (lf 103916399648923) (lf 139104597410012) (lf 7600770206283894702214)) (node (lf 50029859676187) (lf 1053955576194228362) (lf 3211625) (lf 50029859676187)) (node (lf 88521357631633) (lf 999920078253867210) (lf 113261912113206) (lf 88521357631633)) (node (lf 62125695688721) (lf 16980484331) (lf 62125695688721) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 16174686383) (lf 16980484301) (lf 1138823)) (node (lf 720655664502898824) (lf 102816283967642) (lf 1958111) (lf 720655664502898824)) (node (lf 32437673615371) (lf 15906480331) (lf 3539307) (lf 32437673615371)) (node (lf 88521223381137) (lf 1810525) (lf 119859250413626) (lf 88521223381137))) (node (node (lf 84122371432583) (lf 102266796662930) (lf 1990771) (lf 84122371432583)) (node (lf 86321931657363) (lf 139101174472861) (lf 3473695) (lf 86321931657363)) (node (lf 120409073901723) (lf 16309248211) (lf 3383707) (lf 120409073901723)) (node (lf 100067236438150) (lf 14967070927) (lf 136353267253326) (lf 100067236438150))) (node (node (lf 15944059559947) (lf 101717107859607) (lf 136905641320661) (lf 15944059559947)) (node (lf 10671546515) (lf 1745101) (lf 3424567) (lf 10671546515)) (node (lf 8117414157133615890572) (lf 14967054487) (lf 128653061865496) (lf 8117414157133615890572)) (node (lf 129205167022219) (lf 16040878247) (lf 138554572243056) (lf 129205167022219))) (node (node (lf 87420906365063) (lf 136902151184537) (lf 136905573990584) (lf 87420906365063)) (node (lf 119307280490633) (lf 15638012041) (lf 3293511) (lf 119307280490633)) (node (lf 18144022470681) (lf 16711884953) (lf 119857371365406) (lf 18144022470681)) (node (lf 1360112928808026126) (lf 1630362445917274154) (lf 1360112928808026126) (lf 1360112928808026126)))) (node (node (node (lf 1105927) (lf 12953460881) (lf 16175194287) (lf 1105927)) (node (lf 792721505079361672) (lf 33539064504349) (lf 3350935) (lf 792721505079361672)) (node (lf 87421711769739) (lf 1062970472097464460) (lf 3457393) (lf 87421711769739)) (node (lf 725166411895472272) (lf 139103053766869) (lf 138550948364346) (lf 725166411895472272))) (node (node (lf 109961364447366) (lf 7852171315) (lf 134706483585203) (lf 109961364447366)) (node (lf 1237015) (lf 1441187618913452080) (lf 3195173) (lf 1237015)) (node (lf 8043618172539944263826) (lf 14564368595) (lf 105562780467216) (lf 8043618172539944263826)) (node (lf 3825541129) (lf 14966972575) (lf 131956025983066) (lf 3825541129))) (node (node (lf 10537279629) (lf 101167352037526) (lf 136355885498580) (lf 10537279629)) (node (lf 12282224791) (lf 1646791) (lf 3506491) (lf 12282224791)) (node (lf 1288047087694594062) (lf 14966907031) (lf 102265050841116) (lf 1288047087694594062)) (node (lf 1941675) (lf 130857454813350) (lf 1941675) (lf 1941675))) (node (node (lf 113810124972175) (lf 136352328261784) (lf 68726792364093) (lf 113810124972175)) (node (lf 6789122479188201341064) (lf 120410416455883) (lf 3391835) (lf 6789122479188201341064)) (node (lf 35736342749209) (lf 1558296054712647754) (lf 136350046027806) (lf 35736342749209)) (node (lf 1071953480082833550) (lf 1071986469458493610) (lf 1071953480082833550) (lf 1071953480082833550)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 1958063) (lf 11208302727)) (node (lf 12013707411) (lf 12953559227) (lf 3547567) (lf 12013707411)) (node (lf 120407060603027) (lf 1071978770998018190) (lf 3252619) (lf 120407060603027)) (node (lf 19596214312) (lf 139103053766813) (lf 128655746220096) (lf 19596214312))) (node (node (lf 11476770955) (lf 3825655847) (lf 134156727763122) (lf 11476770955)) (node (lf 100615582834835) (lf 106115288670369) (lf 3211559) (lf 100615582834835)) (node (lf 121506840682651) (lf 16443449557) (lf 128652524994576) (lf 121506840682651)) (node (lf 12550791339) (lf 16242262243) (lf 1982578) (lf 12550791339))) (node (node (lf 1171471) (lf 35737953558553) (lf 991287) (lf 1171471)) (node (lf 84628054144109948558278664) (lf 1630343) (lf 3408193) (lf 84628054144109948558278664)) (node (lf 122606352326807) (lf 118761350283414) (lf 1277980) (lf 122606352326807)) (node (lf 1548429) (lf 1908841) (lf 1548429) (lf 1548429))) (node (node (lf 113810124955783) (lf 1414163272302936090) (lf 1711436585126035516) (lf 113810124955783)) (node (lf 7969822190145161576584) (lf 120410416439435) (lf 3318163) (lf 7969822190145161576584)) (node (lf 35736342732817) (lf 122610379350171) (lf 1425454) (lf 35736342732817)) (node (lf 62125695688745) (lf 1639378441399517260) (lf 62125695688745) (lf 62125695688745)))) (node (node (node (lf 13355835527) (lf 102816619585683) (lf 1085498367919587504) (lf 13355835527)) (node (lf 12013756563) (lf 16980091067) (lf 3424537) (lf 12013756563)) (node (lf 102815008776339) (lf 1728595) (lf 3375485) (lf 102815008776339)) (node (lf 100617059360903) (lf 995415378645057692) (lf 119860592590926) (lf 100617059360903))) (node (node (lf 13624270987) (lf 3691307031) (lf 68727329415253) (lf 13624270987)) (node (lf 10671562903) (lf 106115221553312) (lf 3506479) (lf 10671562903)) (node (lf 8117288054694580748428) (lf 16443416725) (lf 100065759117336) (lf 8117288054694580748428)) (node (lf 15772115115) (lf 16040927431) (lf 136355146301546) (lf 15772115115))) (node (node (lf 43433863667727) (lf 66524816023577) (lf 136905641238713) (lf 43433863667727)) (node (lf 101715631349911) (lf 15638012103) (lf 3178821) (lf 101715631349911)) (node (lf 999887088878043278) (lf 16711885013) (lf 100066161770526) (lf 999887088878043278)) (node (lf 1433647) (lf 16712016073) (lf 1433647) (lf 1433647))) (node (node (lf 7600842263877932630150) (lf 102816351084699) (lf 139104597409980) (lf 7600842263877932630150)) (node (lf 32437539397651) (lf 1053962173263995018) (lf 3342697) (lf 32437539397651)) (node (lf 106113677910173) (lf 8191345281055680184474) (lf 1490998) (lf 106113677910173)) (node (lf 62126769446953) (lf 15906726093) (lf 62126769446953) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 106114751783057) (lf 16175194347) (lf 1204359)) (node (lf 792713258540826760) (lf 1548349) (lf 1949918) (lf 792713258540826760)) (node (lf 50029859659787) (lf 13758980237) (lf 3244397) (lf 50029859659787)) (node (lf 106113677893785) (lf 68725718605909) (lf 1523770) (lf 106113677893785))) (node (node (lf 110511187370119) (lf 133053122240658) (lf 64329148555315) (lf 110511187370119)) (node (lf 117108525703317) (lf 16980091037) (lf 3490079) (lf 117108525703317)) (node (lf 120409073868947) (lf 14698569875) (lf 86871082516496) (lf 120409073868947)) (node (lf 3288670247) (lf 14967070879) (lf 138552290541646) (lf 3288670247))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 139104664576213) (lf 86321394720907)) (node (lf 12282159251) (lf 14228750536) (lf 3359035) (lf 12282159251)) (node (lf 1302559) (lf 14564253847) (lf 131951596797976) (lf 1302559)) (node (lf 1450155) (lf 15235342503) (lf 1450155) (lf 1450155))) (node (node (lf 96216999387271) (lf 105565532897432) (lf 1121530463204868280) (lf 96216999387271)) (node (lf 119309428007061) (lf 1663051) (lf 3457359) (lf 119309428007061)) (node (lf 18144022470673) (lf 136903762026649) (lf 1294366) (lf 18144022470673)) (node (lf 96218744414351) (lf 1630361895557480490) (lf 96218744414351) (lf 96218744414351)))) (node (node (node (lf 2617434119) (lf 16174817457) (lf 1958123) (lf 2617434119)) (node (lf 1812127763) (lf 68723570860061) (lf 3449251) (lf 1812127763)) (node (lf 102815008792731) (lf 1695823) (lf 3482023) (lf 102815008792731)) (node (lf 864779649745649816) (lf 121510733455517) (lf 113262583201856) (lf 864779649745649816))) (node (node (lf 2885902347) (lf 4094107701) (lf 133605898215603) (lf 2885902347)) (node (lf 17044108140551) (lf 1441187618913452064) (lf 3227941) (lf 17044108140551)) (node (lf 8043618172539944263818) (lf 14832804051) (lf 113259361976336) (lf 8043618172539944263818)) (node (lf 7046897705) (lf 1859683) (lf 138553095848026) (lf 7046897705))) (node (node (lf 112710479126669) (lf 100617260679318) (lf 138554908754132) (lf 112710479126669)) (node (lf 12282159239) (lf 13490512007) (lf 3522875) (lf 12282159239)) (node (lf 1288047087694561294) (lf 122060287918278) (lf 105563585773596) (lf 1288047087694561294)) (node (lf 1548465) (lf 127558517047462) (lf 1548465) (lf 1548465))) (node (node (lf 113810124955787) (lf 1531963) (lf 1711436585663037532) (lf 113810124955787)) (node (lf 7969714099905612644488) (lf 113813212455051) (lf 3473755) (lf 7969714099905612644488)) (node (lf 35736342749201) (lf 1558296054712647706) (lf 138549069316126) (lf 35736342749201)) (node (lf 1071952929991475342) (lf 1071985919098699946) (lf 1071952929991475342) (lf 1071952929991475342)))) (node (node (node (lf 13355786375) (lf 32439284441139) (lf 16040714415) (lf 13355786375)) (node (lf 10403111059) (lf 106115557187741) (lf 3383707) (lf 10403111059)) (node (lf 102814874558603) (lf 7583948877) (lf 3449251) (lf 102814874558603)) (node (lf 1368103) (lf 139103053717661) (lf 131954281152576) (lf 1368103))) (node (node (lf 13624254603) (lf 3825655831) (lf 1099011914909499570) (lf 13624254603)) (node (lf 10268893331) (lf 106115490054320) (lf 3359023) (lf 10268893331)) (node (lf 103914654638221) (lf 14564368533) (lf 131951059927056) (lf 103914654638221)) (node (lf 11745452171) (lf 16040927459) (lf 2031736) (lf 11745452171))) (node (node (lf 25840603766799) (lf 66524816023607) (lf 942135) (lf 25840603766799)) (node (lf 84628054252200188107210772) (lf 598087) (lf 3473729) (lf 84628054252200188107210772)) (node (lf 122606352326799) (lf 122060287819926) (lf 128653330300956) (lf 122606352326799)) (node (lf 1941693) (lf 1621361843598065704) (lf 1941693) (lf 1941693))) (node (node (lf 113811198697607) (lf 1414162721943142426) (lf 139104664527069) (lf 113811198697607)) (node (lf 1269787) (lf 129207314768011) (lf 3514795) (lf 1269787)) (node (lf 35736342700049) (lf 121510733439131) (lf 131953073193006) (lf 35736342700049)) (node (lf 35737416622097) (lf 139104396091627) (lf 35737416622097) (lf 35737416622097)))) (node (node (node (lf 11208417415) (lf 133603213631667) (lf 132507124990128) (lf 11208417415)) (node (lf 14161240211) (lf 139100906021021) (lf 3359007) (lf 14161240211)) (node (lf 120407194820755) (lf 14698586323) (lf 3391869) (lf 120407194820755)) (node (lf 12282355879) (lf 1135028616763703452) (lf 1687630) (lf 12282355879))) (node (node (lf 11476885643) (lf 11437233557518980268054) (lf 68727329169461) (lf 11476885643)) (node (lf 10268893319) (lf 178126521466952) (lf 3522863) (lf 10268893319)) (node (lf 8117414157133615939732) (lf 14967054547) (lf 105563317338136) (lf 8117414157133615939732)) (node (lf 15771984011) (lf 16040927399) (lf 138554169589866) (lf 15771984011))) (node (node (lf 87420906365067) (lf 106115288719513) (lf 136904835801273) (lf 87420906365067)) (node (lf 101715631349909) (lf 13490512009) (lf 3195205) (lf 101715631349909)) (node (lf 999887088878010510) (lf 14564368537) (lf 102265185058846) (lf 999887088878010510)) (node (lf 1360113478899417126) (lf 136355549880520) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 7600842271574514024582) (lf 103366643826858) (lf 139104597278908) (lf 7600842271574514024582)) (node (lf 50031738724379) (lf 1053962173398212746) (lf 3359083) (lf 50031738724379)) (node (lf 88521357598865) (lf 999920078253867162) (lf 131953610063926) (lf 88521357598865)) (node (lf 62126769446929) (lf 139104396091597) (lf 62126769446929) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d22e3c325069d 0x15c22e4c53303f6 0x14b20fdc1fb03fe 0x7ee0fd852903f2) (w 0x134c0ffc525093d 0xc32296c14b0a53 0x149426945718396 0x1736084814a8b97)) (q (w 0x136226dc49509b5 0x173e25382b30926 0xc522e8c0f70501 0x4242c345d38032) (w 0x175e1d983ca8bab 0x12da2ecc363058d 0x149426345db8a4a 0x17762e584b6898f))) (q (q (w 0xc4a2efc2510495 0x125425445e185a2 0x178e0e181ee8953 0x78407b81b10505) (w 0x125c24f84b7029a 0x14262ed8508893f 0x12922f2c1f90565 0xd5a2f3c4bb0a1e)) (q (w 0x4240a645e9817e 0x17b60d981e08bd7 0x2a0b7c16f0a65 0x146426045ef8446) (w 0x13060ca821b0956 0xab22f8c0cd02c1 0x81420e45f38516 0x17de2f3814c8beb)))) (q (q (q (w 0xabc0a682870ba1 0x125c24884d3094a 0x11f224bc4b70976 0x134a25bc1c9039a) (w 0xfdc20d45d1898e 0x17ee0cf83cc8bf3 0x10d22fec36508d1 0x14a40a745ff8886)) (q (w 0x2f40af46018562 0x139e28784e68c07 0x1352247c48f0989 0x13aa262c51f0a42) (w 0x124c26644eb8a4a 0x181e29084c88c0b 0x181427846098942 0x161c14f85b88c0b))) (q (q (w 0x1836275851c8c17 0xae4307c1cf0579 0x184e0e982ba8c23 0x176230ac2a30902) (w 0x67c0f445d986be 0x12ee24884ba8c2f 0x4b230cc4d703c6 0x15ea096c12f0012)) (q (w 0x12fa097c5a508aa 0x80415d44bf892a 0x16960cf824e8af7 0x147a30dc391058d) (w 0x124c253451f8a42 0x187e1b284648c3b 0x15f42c982570b6d 0x78c24984bc8c43))))) (q (q (q (q (w 0x11542b64493894e 0x123425944a78aba 0xe40f7448d832a 0x157622184648967) (w 0xa5415b81c704fd 0xa0401f827e8adb 0x189601d82848c47 0x15e62bc84550b31)) (q (w 0x15f42ccc4550b6d 0x18a622184328c4f 0xac2315c3b307d5 0x47c0ad462d8c32) (w 0x18c60cf81ec8c5f 0x148427646338412 0x18de16883148c6b 0x129231cc44308c1))) (q (q (w 0x83c15d463b89ce 0x67c20a83d08c7b 0x19060cf81ee8c7f 0x156e14582890ab5) (w 0xa0a321c5cf029d 0x12ce24281c10966 0x19162aa80fb0b51 0x191e0f185e7029d)) (q (w 0x19261cc82a70285 0xc8e1af832306a5 0x2d605a821d0495 0x1432325c2e10841) (w 0xe242d444918922 0xfb2286c5550b72 0x13fa326c1c903ae 0x6cc13a45258a4a)))) (q (q (q (w 0x7dc159464f851e 0x194e30c82b28ca3 0x107a284c5090831 0x5e40ad465587e2) (w 0x13fa32cc0bd0caf 0xc7c1a844ff8b96 0x172e26282ae863f 0x9ca32dc0c50015)) (q (w 0x197e157865d8ba2 0xc25585190911 0x6cc0f24489832a 0x7842ee82b08957) (w 0x142e28f850a8cc3 0x12e2331c11f0015 0x132626486658a42 0x152612a82570a91))) (q (q (w 0x133a2e8c5d104e9 0x131c28e4495892a 0x199e03a815e899f 0x19a601f804107dd) (w 0xfba335c31b0b65 0xaca336c03b007a 0xe3430d425784ae 0x142628481e08c37)) (q (w 0xd42337c3350899 0x140a1a8c5d9016e 0x19ce26586718a1e 0x19d60e481cf03d5) (w 0x9d233bc1b307c9 0x1402339c3e50ce6 0x199428046798a42 0x199619c84808a03)))))) (q (q (q (q (q (w 0x15de2bb81f70a6d 0x15da33dc1dd03f2 0xfcc23a457783f6 0x19fe19283828cfb) (w 0xb1a2f0c4130bc1 0x113c23046818666 0x85c10c84888d07 0x1a1602f815c842f)) (q (w 0xa0a343c21f0509 0xcd423d4689852a 0x14bc0fb85728d17 0xe82205c5770816) (w 0x93a1cfc39f058a 0xc941a943a1843e 0x15de2ec85e88ae7 0x21a2f4c3390861))) (q (q (w 0x103c315468d8616 0x1a3e10381ea8c57 0x1a461c1830306fd 0x1282349c21f0871) (w 0x182413a45218a42 0x1a5e14982ae8d2b 0xf8234cc42d0899 0xf64210469b87e6)) (q (w 0xae234fc4850d3b 0x148427646a1830e 0x4241b885cd09db 0xba407d83708a43) (w 0x10840e9841a8d47 0x140c28784ee8837 0xba41f3836d0a07 0x107420182c68d4b)))) (q (q (q (w 0x3e40a5464b8c96 0x224008802c8d4f 0xb441ac46a9811a 0x7341f746ab8752) (w 0x138627082be8d5b 0x17ba357c4c508e9 0x841a946b1838a 0xa3c1394021869e)) (q (w 0x13e428c84dc8d67 0x26c12544dd857e 0x1466207848689f3 0x118235ac3df0795) (w 0x98412646b787b2 0x1aee221847a8d73 0x93235ec10904ed 0x4241b846bf84c6))) (q (q (w 0xd64060836a8d83 0x114421846c3869e 0x13c627b84f08d8b 0xbe227bc1290705) (w 0x10e1f583e90086 0xd3a363c3a3090d 0xea424346c985a2 0x1b3602c814c8d97)) (q (w 0x1192367c2550565 0x25405546d184c2 0x19fe1d1867e8157 0xc8a2f0c3a90bc1) (w 0x14c3244323816e 0x102e155840a8c93 0xc2001c48b0005 0x12b40ca40318932))))) (q (q (q (q (w 0x126625781948917 0xafa0cac4b10329 0x145c24e42bf89be 0xc62878030893b) (w 0x122a001c51b0005 0x146c15f448b8a36 0x126628a8498857f 0x130a256c4f509c9)) (q (w 0xcc434c44af89a2 0x130e30382728963 0x892268c0ff0d65 0xc2420f44df8486) (w 0xa0401f812a89cb 0xa140e4828089eb 0x145619785e88a1f 0x145e21983310871))) (q (q (w 0x146e188863b0299 0x121a2f4c0f702b9 0xf417e463b8812 0x121a17ec3150626) (w 0xf0c24343138826 0x13b41b94699869e 0x1b4e0eb847e8d67 0x3fc23a860d06e1)) (q (w 0xaea36ac28f0712 0x97415746d78542 0x1b6e1c486a28db3 0x10e236ec4510869) (w 0x142c23846df875e 0x85418e84348a17 0x1b8e20284808dc3 0x1b7a372c26d0495)))) (q (q (q (w 0x106a36fc215063a 0x8542ef441b87b2 0x1b9e14c84808bbf 0xd62374c32906b1) (w 0x147c23946eb85aa 0xfe420f46ed8942 0x1bc605683568ddf 0x57a379c01b0015)) (q (w 0x147c23846f580ca 0x83c14a82ba8def 0x1b4e369847a8df3 0xe241b746fb8892) (w 0x97c35046fd81f6 0x1bfe00e83588d43 0x1c061d580bd06a5 0xe5e1cb8399058d))) (q (q (w 0x1202381c3ab0c75 0x1c1e20f8705839e 0x11ba345c3330d15 0x26c195470987e6) (w 0xf2a385c357069e 0x1c36166840907b6 0xf2a387c2130575 0x68c1e94711859a)) (q (w 0x103c2eb471385aa 0x1c56108841e8baf 0x10c238bc3b307d1 0xd5a38cc4470642) (w 0x62415d471b8182 0x84e10982bc8e3b 0x17e238fc3070109 0x33c37545f9880e))))))) (q (q (q (q (q (q (w 0x1c8624684fc8dd7 0xb761e982dd0799 0x10a391c2990505 0x10e1d987170606) (w 0x17e2392c2d506ad 0x45c14145f985c2 0x92a394c1c50e4f 0xb34385472b813a)) (q (w 0x87c124472d8586 0xe4c1c782c68e5f 0x1cce06587248e63 0xada39ac2cf06ad) (w 0x8c0d2473784c2 0x93a011c3cd0796 0x3240d187398452 0x106e204841a8e77))) (q (q (w 0x1cf6166836106ad 0x1cfe1b0835d058d 0xb1a388c3dd0e21 0xaf21b3c36906ce) (w 0xce4341474184ca 0x1d0e13284688d07 0x9323a2c28b055d 0xac23a3c3570782)) (q (w 0x9140d247498516 0x11a41ab83cf003e 0xa742404245859a 0x274113474b87f6) (w 0x87412742278506 0x1d3e1e083548e9b 0x11a4232824d0662 0x11ca3a8c2630182)))) (q (q (q (w 0x6f413f45cb8b96 0xb842eb4753843e 0xf7423045d785b6 0x1d5e058814a8eab) (w 0x1d66184830506f5 0xec23adc3910d75 0x1d6439f43b189ba 0xa0226ec3250746)) (q (w 0x13743ad475d843e 0x100423e44dd8e7e 0x1d7e14a82b68eb7 0x1d861d9840f0e21) (w 0x17823b1c00501a1 0x174c1ab42ed85da 0xfe438a42d385a6 0x1bee37d82c68ba7))) (q (q (w 0x123238ac2c30739 0x7c420c41fd83fa 0x1d9623182b707aa 0x1a023b3c2610571) (w 0x31c1a947698606 0x1114218476b8652 0xca41a9476d8642 0x17e434582c68edf)) (q (w 0xb4417e45f987ee 0xdc4276815085fb 0xcb4195468b8212 0xd5c04d86c8865b) (w 0x1aaa3b8c2d10752 0x1ad23b9c09f012e 0xc4a3bac3cb05c2 0xca41a74777874a))))) (q (q (q (q (w 0x1dee2f782808ef3 0x9d23bec0c302b5 0x85412446058c0a 0x1e0605885208eff) (w 0xada3c1c1d308f9 0xcd4227478583e2 0x57a3c4c4630f0f 0xb841ef406d80da)) (q (w 0x1e3607f836e8f17 0x16023c7c1c10505 0xecc1f7458184ba 0x1e4e10381ec8f23) (w 0x1d222eec5dd03c1 0x1aaa3cac28b0ba2 0x19c0f646ab8652 0x1e660e182828f2f))) (q (q (w 0x1e6e0f681c703dd 0x1e76090811d0015 0xfbc1f5830505f1 0x1b5e10686d68f3f) (w 0x5123d0c2230501 0x1ab2049c1410126 0xaf2356c7170766 0x27413f47178306)) (q (w 0x75409f47a38506 0x3ec0a647a5827a 0x1ea61b285428f4f 0x19f2310c2550c42) (w 0x133e147864f099e 0x78a3d5c61b06fd 0x1a0c23047ad832e 0x26400c800a8d07)))) (q (q (q (w 0xb1c199837e8f5f 0x17462e882b08f63 0x2a3d9c32d06ad 0x89421c47b58132) (w 0x18be062862e8f6f 0x10e23dcc31b0a65 0xc943db47bb864a 0x1ec634887b08f7b)) (q (w 0xf4a3dfc19f0499 0x18842be47c1834a 0x198e09186628c43 0xf923e1c4c904e1) (w 0x3140ad45018a02 0x1f1e091815c8f8b 0x1f023e4c2cd058d 0xc241ce47cb85a2))) (q (q (w 0x10623e6c47f08fa 0x11941ea843b0a16 0x7e4367450b88d2 0x11e623c844e8d9f) (w 0x1f3e00d801d07a5 0xd641a982cd0f61 0x1f460fb87488f63 0x1dfa3e9c783056d)) (q (w 0x3243da477f832e 0xf323eac24d0492 0x4340ae47d787b2 0x11602284888fb3) (w 0x8941fd829d08f9 0x110c21984310142 0xfac18283ee8fb7 0x14260fc8508860b)))))) (q (q (q (q (q (w 0x1f7602d805d0a4d 0x1f742b180570a5d 0x1f763dc859e8a5f 0x190a3efc2930aa9) (w 0x10417c47e18162 0xc9424382830752 0xc141f783eb03ae 0x10c40508225037a)) (q (w 0xa0a1f7c40f0866 0x15823f1c3eb03ae 0x7a23f2c58f00ba 0x1cc0af47e78392) (w 0xe437940b98172 0x199a379c1eb03d2 0x1e8c3794667875a 0x1fae0da87e98506))) (q (q (w 0xcaa3f6c31b0ac5 0x11323f7c377065e 0x149a3f8c47d0672 0x145c22847f38636) (w 0x90413447f58866 0xfec3f8874a84d3 0xb241e9474b853a 0x1996332844c8fe3)) (q (w 0x93a3fbc02701dd 0x199422547f9813a 0x19963ce85868897 0x1f123fdc3250261) (w 0x4743e247fd8216 0x1a4417d47c58756 0x67412742fb8706 0x17c032800a833b)))) (q (q (q (w 0xf4620783d08707 0xa0a211c45d0845 0x1ffe090815d0076 0x1ebe0ae87af0501) (w 0x1eba400c44308f9 0x10442f147af8ffe 0x1ffe3dc85b28bc7 0x8406848038b3e)) (q (w 0x7c0f6480586a6 0x74c0f448078032 0x3ba404c485039a 0xa6415b480b8052) (w 0xf64204841c901b 0x203e1748370883b 0xf8a22fc45f0f15 0x103c356478b8366))) (q (q (w 0x20461d187b08d5b 0x10e2409c2d50015 0xf7416348158652 0x20660208132902f) (w 0x120a40dc2610ebd 0x92240ec397054e 0x75c20f481f84c2 0x208e13084689043)) (q (w 0x1fe606187f90ef9 0x209621680a10451 0x19023f6c7ed0ad5 0xa8c15b4641882a) (w 0xec0f448278402 0x92404c82289053 0x10442434229849a 0x20a641481ec9057))))) (q (q (q (q (w 0x1d5a416c79d0be1 0x1054243475782ca 0xf5c15f84fa905f 0xa5c15c44fb8356) (w 0xb7c015483184ca 0x5be0b785669067 0x1fba23cc33908f1 0xe8c2e347ef813e)) (q (w 0x17c61d585f08b8f 0x20c20b7c16f0b25 0xea43644831830e 0x18be1d5862e8d93) (w 0xb4a0cec0cf0339 0xaac31042d38752 0xbf61d482fc8c43 0x18da39dc0070e75))) (q (q (w 0x104c3e546378752 0x1d461ae87508f97 0x18da17ec41305f9 0x101c37746378826) (w 0x20b61d5882c880f 0x1bfa021c40f0085 0x7340f446ff8032 0x20de17486d4906b)) (q (w 0x93241cc835083d 0x42c3be483b8032 0x20f601f86f28217 0xf7e1e682dd07bd) (w 0x1df23f6c7ed0a4d 0xf5a395c0c30e56 0x67c12447218e42 0x20fe17483e68efb)))) (q (q (q (w 0xd4a420c401083d 0x25c09548438662 0x211e172802c908b 0x1fd2424c0c10495) (w 0x140c1f3484b843e 0x1004225875a8a07 0x21360e6827e8eb7 0x113a427c2010ebd)) (q (w 0x10409548518662 0x82429c7a30506 0xa6c1414855864a 0x19e03381ee90af) (w 0x9fa42cc40f07d9 0x7c125485b843e 0x11f242ec21f0e5e 0x1fbc23f444b8896))) (q (q (w 0xb6c34044b18962 0x214a42fc35306b2 0x6c41d437986f2 0x214e10f844e9077) (w 0x9fc14280390ce9 0x218e0e7882890c3 0x92a432c1d30895 0x1e244114867818e)) (q (w 0x118c3c384688f13 0x21a613384649047 0x154a435c6190559 0x5342f5886d81f2) (w 0x21c61ec846290df 0x14060d985010bd9 0x21ce151820f056d 0x19ca231c44308c5)))))))) (q (q (q (q (q (q (q (w 0xba42d446738366 0x42443648758b3e 0x1486174852090db 0x11f243bc29904fd) (w 0x108c23e48798532 0x1004151820f10e6 0x21ce22b857c8847 0x21ee07f81090a95)) (q (w 0x17aa0b5c16b0a65 0x16d243ec1e10bce 0x22062db887f88a6 0x16da43ec05710f9) (w 0xc943d8488388a6 0x17418847b18746 0x221e0c182ba910b 0x7a2444c33508a1))) (q (q (w 0x7e4158488b839e 0x9540b682ae911b 0xf5e0d583d6911f 0x2dc448c0bf0015) (w 0x225602e859e9127 0x1bf244bc05d0c8d 0xea42cf46fd89da 0x7dc02b86429133)) (q (w 0x110425785129137 0x165a10dc22d0436 0x17ca0fdc67b03f6 0xfcc3c5422d8d5e) (w 0x12be10382ba8883 0x144e13f824103d1 0xa5433dc1bb10b5 0x227610f84348d5f)))) (q (q (q (w 0xdc244fc20d0575 0x67c40446058c0a 0x21f60d9887c9143 0x56a148c2910919) (w 0x6c41f2448d8f5e 0x1f0e3e181de8f5f 0x2182451c4250451 0x2b40a548618382)) (q (w 0x135637b84d4914b 0x123237bc10d0d09 0x229e14b810f02fa 0x542347c1b10d1d) (w 0xf6c21048a98c12 0x81e103871c87b7 0x1a8a210c1d10275 0x7fc0a646a389da))) (q (q (w 0x22ae07c82728e3b 0x9ca456c44308fd 0x9c2457c2af0466 0x176c26381df0472) (w 0x8cc11a87c29163 0xa2c45884d30be6 0x1f6e1d987da8f87 0xf3a458c0a10449)) (q (w 0x7821e8c3d1076a 0x74c1f648b38bce 0x6cc13848b5838e 0x20a440387b4916f) (w 0x1ed60cf87bf0492 0x98c1ee836908d1 0x201e02e85ea86d3 0x19da45cc3850d81))))) (q (q (q (q (w 0x132413a467785d2 0x95a45dc1b30bda 0x704393425783ee 0x22f608b88568e4f) (w 0x179e0a785e703c9 0x75c45fc1cd0505 0x230e02b86469183 0x532462c29b0501)) (q (w 0xecc18248c78a52 0x232e14985509193 0x1072033c1c300cd 0x7ba466c1d7039e) (w 0xb94015407780ee 0x1d7c0e3868885cb 0x4e409a8280919f 0x234619c88528273))) (q (q (w 0x234e0da820303d5 0x14f62a485810a79 0x21022a4c05d029d 0xa7431142118422) (w 0x235611a81e28b03 0xe05980030935 0x89a059c29d1099 0xdd41404227839a)) (q (w 0xa7445f43758902 0x7dc02d86608937 0x121417b83ec909b 0x87c24d844a85ef) (w 0x16ca24dc29d0502 0xea42fe87dd07b2 0x235e1d58190917f 0x17414986ed0f4d)))) (q (q (q (w 0x164c2d4859f0aaa 0x119421d85b90ace 0x15d40b1850d06ca 0x22fc1d1817f030a) (w 0x8f40f146ed8752 0x226c45fc4d30bb6 0x15f429981f70ca2 0x5e429785670b26)) (q (w 0x9442ba83a902c6 0x171244dc8d70dda 0x16b2149c5590526 0x1a5a2acc55901f6) (w 0xe8c322805d118e 0x159c2c9859f0aaa 0x226c0c2817f0b72 0xea40b186ed04a2))) (q (q (w 0x1ada34bc6270aea 0x200c22b85b50886 0x1a5c2be83a906ca 0x127e24f84d28ddb) (w 0xa7c37685b704ae 0x16c0fb81910ace 0x167c2be85330756 0x15d41d481630b26)) (q (w 0x89c05942578d2e 0x8462428210844f 0x1792351c6a30f4d 0x8442d981f911aa) (w 0x134c25284bb0afa 0xe8c322814d03fe 0x167c2b3805d0ace 0x5fc0c281630b26)))))) (q (q (q (q (q (w 0x127e24f82b28423 0x2102376c485083d 0x84412b489b890a 0x8461d485750d2e) (w 0xd94232875110a5 0x1d44195874e84af 0x3042fe821f049a 0x1a5e1d1884906ca)) (q (w 0x1a5a463c3d908d1 0x2d61088263016a 0x79234bc3b30fe9 0xe8424b81b1032e) (w 0x2a24bc21f10b6 0x235e08b88d58226 0x87c1d088c50346 0x23162db84530b6a))) (q (q (w 0x87c24b82511091 0x12a43d344978182 0x134c07b871c91b3 0xa1c12882af0a1e) (w 0x21fc10f84971092 0x159c38ec05d0b6e 0x125a46dc3ab0b3e 0x58c46d48dd853a)) (q (w 0x84405a85750752 0x1a7c2d940b58b26 0x9ca108c1f103f2 0x1d3a264c1e30992) (w 0x17f4232824d104a 0x93234fc2631092 0xacc3a7c19704a2 0x115c2da48db83c6)))) (q (q (q (w 0x15f4470c7db11bf 0x1afa471c5b90b62 0x1afe0cb88e30182 0x11542be80c111b5) (w 0x78c3e886bf0b6e 0x7fc43e84bb09a6 0x14cc40381f7094a 0x14bc2c3859f0b52)) (q (w 0xeac05a857502c6 0x17f235fc3a30752 0x21242be47d187b2 0x85415782510466) (w 0x7fc30384d304e6 0x191440382890942 0x161c2cf85a90aaa 0x15d40b186bf030a))) (q (q (w 0x2d61d183a9016a 0x7fc25d84d311b5 0x2d42b346bf894a 0x89a05ac5930756) (w 0xa0a113c481115a 0x1c09548e38376 0x179414948e5800a 0x6ec42b4293855e)) (q (w 0x38e071808c91cf 0x23a600280070265 0x2062475c04f0279 0x4f2476c30d0126) (w 0xb1a1c7c38f014e 0xd9c232844906d2 0xe64371436784c6 0x18aa1b3c367054e))))) (q (q (q (q (w 0x45c4734369837a 0x8d411b889691cf 0x23be45f8642912f 0xa478c8970566) (w 0x78c0838103001e 0x134c0ff85db029a 0x22ba001c2b10c02 0x12840ff860709a6)) (q (w 0x3041b2869e8207 0x176e1fd8042820f 0x7922e9c4850ba5 0x16c2138c2710efe) (w 0x6c40d981db07f2 0xa1c11e886a87f3 0x17444b849f0c86 0x3dc11e81508d3f))) (q (q (w 0x12fc254828303c6 0x106428485110362 0x224c16a835482a3 0x10a4140862311ae) (w 0x121423080230856 0xda42d8402386ca 0x16cc0a883f107e6 0x17401183d507b2)) (q (w 0x16d42ba83a90b3e 0x15f422a85b708ae 0x1a7c0b485550536 0x15f42ba83a90b3e) (w 0x8442db40238b72 0xebc3f8415188aa 0x121443a83e70622 0x54401142118b3e)))) (q (q (q (w 0xe5a011c57d0aea 0x89c230836987ba 0xd942218555053a 0x1a7c2db85b502d2) (w 0xea42cf845508ae 0x8c0a8857d0b0e 0x8e2c385750afa 0xa0422982570b6d)) (q (w 0x125c07b82510b6a 0x1afc143814d093e 0xe8c2d480d30006 0x15d41d4859f00ba) (w 0x21220a8c0c10462 0x98c3a8846510a6 0x5a42aa88c506ca 0x16da0a8c0c102a2))) (q (q (w 0x1e9c229855506ce 0x16a446e86bf0b6a 0xea42cf805d0746 0x2352113c0c10aea) (w 0xe842c082810346 0x16dc22985b5043e 0x5a42aa860b06ce 0x161c0a8846b044e)) (q (w 0x1f420a8c0230182 0x1c742cf422784c6 0x1fa12bc5870752 0x2244608011022e) (w 0x134242841f011a 0x89c12b81690aaa 0x14cc0f883a9028e 0x5440fc85b303ee))))))) (q (q (q (q (q (q (w 0x161c01180b50aea 0x54647681408047 0xb1c1fe80530086 0xe8c1d487610eda) (w 0x225c2e542278766 0x1554286843b02d2 0x16d41d9822707de 0x2d42be862708ae)) (q (w 0x22ec2d8826f028e 0x167c02e85b90516 0x16a401181090752 0x17ca05ac5750746) (w 0x12ec26981e30e9e 0x1a5a113c4cb098e 0x114c13985b5042a 0x30408385b7044e))) (q (q (w 0xa2c45d85b104de 0xea42cf805d0b72 0x15d41d185a90212 0xb1c0e48304844f) (w 0x16d43b083b30eda 0x15f431380b508ae 0x121445d85b1044e 0x15d41d4859f00ba)) (q (w 0xa2c1d185a90212 0x16c205ac0230b72 0x7940cb82110ba6 0x132c25d84e70ce2) (w 0x76420f421184ea 0xea4242821107f2 0x16cc29988210746 0x2d40f881f903ee)))) (q (q (q (w 0x17424285b90516 0x4242ba83a90b3e 0x2d61d185a90046 0x16c41f888750a01) (w 0x189c46f87db1002 0xe8c1d4859f00ba 0x238431342118afa 0xa1c45d85b10afa)) (q (w 0xea42cf805d0422 0x8461d185a90212 0xfc431a88b90901 0x21d42f685010972) (w 0x89e2cf805d0b52 0xe8c1fd80430901 0x89c2d8887f0752 0x89e2db83a30752))) (q (q (w 0xc0b482a70aa9 0x8c40838227050e 0x167c02e80d30422 0x8c13785750752) (w 0xe05a83a30b52 0x7c40fc889b0b65 0xe2ba80b50006 0x2a011c4850f3d)) (q (w 0xfcc2d140b58346 0x7241f540d38b42 0x22c42194107890a 0x159a113c4310423) (w 0x164c00182578756 0xc1635883048007 0x1b021b3c1b30d79 0x11ba1f7c1b30a06))))) (q (q (q (q (w 0xa8c3ad43f98c1a 0x127e14a8280892f 0x13ca265c0f90299 0x83c420450391b2) (w 0xca41aa4509890a 0x2cc1ba45cb816e 0xd2c19f80f086eb 0x83c41082b68ba7)) (q (w 0x182e15182ba8be7 0x1a5e2be87410b31 0xbac018469f841e 0x7cc0cc8045042e) (w 0x7840f2828d0432 0x181c25d827504ee 0x3e40a684a1094a 0x155429985670a5e))) (q (q (w 0x58c0c3818b0302 0x1f72018c1b30b3e 0x1a7c2d98697041a 0x15d400185870062) (w 0x1ee2018c57d0b62 0xa5415d8045841a 0x167c00186f90b66 0x142440140318062)) (q (w 0x66600180310316 0x16a40f9c5030db5 0x14bc0cc85b90746 0x62c0c085550ace) (w 0x16c40188163030e 0xc62ba80030b3e 0x9c20ccc18b0425 0x12ec25086070366)))) (q (q (q (w 0x97c3af4213894a 0x1e142f64217841e 0x129410984bb050e 0x159c07c86cc8427) (w 0x58c0c381810aaa 0x14cc02d82130c22 0x161a0ccc25f0332 0xc2ba8199042e)) (q (w 0x62c3ee41998b62 0x16cc0228003057a 0xc412f859f0332 0x121437740318006) (w 0x116001820f0062 0xf403f80110119 0xaec0ea864d0112 0xc01884850316))) (q (q (w 0x11440140118756 0x83440140118022 0xe0018011008a 0x227a008c1670aa9) (w 0xea40014031852a 0x15fc22a85c28007 0x59e106818c808b 0x221a0ccc1350901)) (q (w 0x85e1518213841a 0x8662d380d308e9 0x9c60a684ed101d 0xcec05442eb81ee) (w 0x184219dc13b0282 0x641d045038312 0x9341e483588a13 0xadc0e881428793)))))) (q (q (q (q (q (w 0xef41a7464d8542 0xa8415a84208d2f 0x163408485ae8843 0x1ac60c486d68d3f) (w 0x212a35ec0cf0015 0x92c1d08261078a 0x31c35e43c5843e 0x1afe13087888d7b)) (q (w 0xefe35f83bf090d 0x170217ac2f50bc1 0x117c1e745c188a6 0x6ec00582d50e4a) (w 0xa04141821d0482 0x17062e085c28daf 0xdde09a837711c9 0xf2441282a30fa5))) (q (q (w 0xf0c38c836a8793 0x170e1a9835905b6 0xd4c1ac82db06d5 0x1bbe16686f08db7) (w 0x113633788430899 0x1b9c15d83770015 0x113442f847e86ef 0x9fc39182430962)) (q (w 0x112c4068405039a 0xa1c3b244b190ca 0x27c1bb466f8876 0x1a4c14081c7039a) (w 0xa6410f86af10b6 0x1a4e106873686ef 0x1612307c60f0ecd 0x21bc373c54d01f6)))) (q (q (q (w 0x83415e46f1829a 0x1d0608a800a8e3b 0x1d3e06087470bf9 0xf24424475186ca) (w 0xf26243825f0182 0x101a2fbc5f703c1 0x17c3e34407841e 0x1d860c1871c8eb7)) (q (w 0x1dfe1c180cd02bd 0x15423c2c83b0015 0x15462a985570cee 0xf3a2abc1230f61) (w 0x1dcc00543cf885e 0x1bfa3c4c03900fa 0xa8431e479f864a 0x1ee6086815a8c7b))) (q (q (w 0x7ea3e3c3a310a9 0x103c3c841fb83ba 0x17ee20a85fa8f23 0x1da1edc40907b5) (w 0x108c24b4077882e 0x108e0bd86f6882f 0x1ed224bc3a70eb5 0xeac3bf46f7882a)) (q (w 0xde61bc82828eb7 0x19a301c3ab0c05 0xa2c11640678822 0x1b5e06686d6845b) (w 0x1dfe37f801d0f65 0x216c3d9c1c70575 0x1fbc42f47b58532 0x11fc15b83090dae))))) (q (q (q (q (w 0x1134432844b076a 0x2d2226c299019a 0x216c140803f023a 0xa64226821f0742) (w 0x184c225444d819a 0x85c3c446d78532 0x56c0af86d70e76 0x1cac3c24217819a)) (q (w 0x3340ad815f0072 0xa94309847c8daf 0xc941278131085a 0xe400586ff0036) (w 0x184e066815b02be 0x1ed430983290b85 0x97c0668217090e 0xfcc2d842178dae))) (q (q (w 0x1cae28c85b08c27 0x1e162d983130fb9 0x2a3c4c4230015 0x10541ef47d1843a) (w 0x442b347d3833e 0x10542ba40118a66 0xa842bd47db890e 0x1f9e3f382ba8af7)) (q (w 0x1fbe100819f082a 0x826104819f1071 0x1e323f8c1650aa9 0x131c27582730dc2) (w 0x1e3610082b68dc3 0x1abc00548218542 0x121c1e280cf018e 0xdee192837a878b)))) (q (q (q (w 0x19cc1c2850d05ce 0xa3c07c83f3099e 0x15542c385670b62 0x1abe14788aa899f) (w 0x133a41dc1830f09 0xf142ba883b0a32 0x20bc2dc85b310fe 0x16e426785b29077)) (q (w 0x1c3fd86fe899f 0x222421b47fb8072 0x1dac1108359078e 0x1fec00583290ff2) (w 0x3340ad815f0072 0x10dc2678574886f 0x20ec4408519078a 0xf3c12743c5905e))) (q (q (w 0x1c940d182d508be 0x4340af800b0dfe 0x33436b810b02b6 0xf1435887848217) (w 0xf3e41486bc878b 0x16da085c10b086d 0x1e9a1e2c63b078a 0x16142a6852b00ae)) (q (w 0x12d4000819a886f 0x69c000c48b0982 0xd9c13a81e50456 0x12ec0cdc1b30bda) (w 0x42425084a50c0e 0x8ae14c84b0834f 0x200a22fc21506cd 0x10dc2af448b8306))))))))) (q (q (q (q (q (q (q (q (w 0x8ae11583c4886f 0xf0c35e842906b1 0xfc25b844d06ee 0x8ac10f885b0502) (w 0xf1428c8299090e 0xdde209848a8457 0x113602e81a7100d 0x9d413b828d0001)) (q (w 0x17240c4855501f2 0x181c25d81e103ea 0x53c2f384a1094a 0x16a419285c3015a) (w 0xddc2b3805d089a 0x121c1e484130b3e 0x161c0d98881084a 0x8ac2ba85b30e56))) (q (q (w 0x61e2823102c6 0xa6415d87b510c9 0x8ae0f8860a83eb 0x16a405683250b85) (w 0x174212844d029e 0x1552146c4130b3e 0x5ac0b283778d62 0x17b425e861d051a)) (q (w 0x150c2cf805d0456 0x21fc24383c90826 0x161c2db82170ace 0x40fa85750e56) (w 0x21ba000c3c50462 0x69e02e8165034e 0x631d882f0001 0x219a10bc21d10cd)))) (q (q (q (w 0xcd436d422b8442 0x1dac11080c7086a 0x4dc043428d8652 0x28439c41378116) (w 0xa741414335849e 0xa1c33043c58376 0xa1614282810362 0xdfa1e4c7d10501)) (q (w 0xa404244b1872a 0x130637084d2896b 0xf2219ec33d0285 0x28427c43c98f1e) (w 0x27404f8438899f 0x15a4407856289f3 0x179e28a839a8a57 0x9ca2f6c0ad0a91))) (q (q (w 0x136426682af0bbe 0x177e0da81ee89b3 0x2052305c0070efd 0x4a41c046618442) (w 0x125413a46d785e2 0x17940fc86188db7 0x1b863b8800a8c33 0xed400586bd0dd1)) (q (w 0x1dae0fc84188dd3 0x20b410f81210c49 0x1bd606586f48c4b 0x151a3b7c0c50edd) (w 0x171a2a3c53702ee 0x3dc13947718f92 0x169c40785ae8eff 0x641ab45bf8b7e))))) (q (q (q (q (w 0x201c2d0401d803a 0x134c0d981ff0b56 0x20da3c2c2b10f2a 0x16542c7859b07e6) (w 0x166e2cb854f0b22 0x15402e87930ae9 0x1e4e3f9856a8f1f 0x1f0a3d3c10906dd)) (q (w 0x1e042b347b58366 0x15f42d8854310ea 0x150c0b585668f03 0x1b04306867c82d7) (w 0x16c443a85670516 0x1f0e2c985b30b52 0x1f2605684f109b1 0xf9402a868f0ae9))) (q (q (w 0x19c429985eb100e 0x13cc277831b0952 0x21d42b383f30d82 0xf962d985a90b62) (w 0x153c29f81650ac1 0x14e60b685388a7f 0x1a3e07f828f0c09 0x21323f9c1b305d2)) (q (w 0x164429881b30516 0x102c3ca45318b56 0x16842c781090366 0x15d42d3859d0ac6) (w 0x213408485268817 0x6cc174828b0c0a 0x17ac27686c08a4f 0x13b617485270ac2)))) (q (q (q (w 0x42414581f70f09 0x13b42b485950a6a 0x14b2276c5310a5e 0xe6a293c88f0162) (w 0xdb2296c2c10586 0x6cc45b83e70dbe 0x149427584c705d2 0x150c0bb853286db)) (q (w 0x102c276857482ef 0x13b42cf440b881a 0x106c31344ed82de 0x67c10288388a4b) (w 0x13b42ba816f0816 0x102e3818525070a 0x1952276c7030acd 0x14742ba84750416))) (q (q (w 0x203c30284eb0366 0xe142d8810905d2 0xa2c2cf840b09da 0x102e2d485930812) (w 0x10c1d983090bcd 0x134c0ff880689d7 0x13ac20545318aea 0x14843e4880e8817)) (q (w 0x14d608485b10c4e 0x189c2ba80550c65 0x13cc25488070bd6 0x4242cf85b1101e) (w 0x18f22b0c3850812 0x106c1cf856102c6 0x16a4275840b09da 0x5ec401440b8b72)))))) (q (q (q (q (q (w 0xeac137810b09db 0xe141cf87c30c4e 0x431345618816 0x15d433886768ad3) (w 0x58c36087ef09de 0xfcc17483e50ace 0x16c42cf86270b66 0xe142b484850756)) (q (w 0x15862d485610816 0x15822cec28b0b25 0xdb428e456189d6 0x184c28545ab8cfa) (w 0x179e0fc82ad04a2 0x7e411682510a15 0x8b606985a30b1e 0x134c1b6c36d0b61))) (q (q (w 0x20bc2ba85b30bce 0x16ac2ca450b8756 0x15d4116850b0b2e 0x1f0c2ce83ab105e) (w 0x1584205838509d6 0x137e04c84de845b 0xfe61f983f9101d 0x142e33e860d101d)) (q (w 0xce428a83b708c1 0x8941db84328bcf 0x1472306c6d108c2 0x1cca1b6c47306da) (w 0x43400584738756 0xa1c15c82650676 0xc2c306843b06da 0x179c2ba859f0736)))) (q (q (q (w 0x9bc1c2882f0a32 0x5f41d584870ede 0x4362b0822d073e 0x4240d986db0a45) (w 0x8662b185a10432 0x118430683bd0ef1 0x10ec1b643bd890e 0x15d41c28219077a)) (q (w 0x10c210cc26f105e 0x16c21b6c4610772 0x10ec23780d3101e 0x1e9c18e834f06da) (w 0x17ac25086350a3e 0x6243f6852f0212 0xef6417857502c6 0xebc24a845f0865))) (q (q (w 0xba440783ef09e6 0x159c2d883ef8212 0x8ec1b3445f8b3e 0x1a2c2bf84f3092a) (w 0x42417483f9101e 0x159c1b3c5b100ba 0x1d9c22f843b0b3e 0x15d410c8287077a)) (q (w 0x8661cf8385105e 0x994358816b0f01 0xf921dec6d108ca 0xd9c2ba445f82c6) (w 0x159c150857b0ece 0xef421d859f08be 0xe7c2758219090a 0x1584116840b070a))))) (q (q (q (q (w 0x1b44113410d821a 0x89e1b6834e8433 0x4362dc810d0b51 0x189a116c1690a71) (w 0x1f0c13781790216 0x13ac1cf83850c76 0x434296833306d6 0x5e630985b28217)) (q (w 0x16742d985ab0b61 0x5ec03585e886cf 0x16cc40185b10a16 0x16a42ce83670aea) (w 0x42c20d859f0f86 0x42e1cf838509d6 0x3342f8813502bd 0xef635887dc86cf))) (q (q (w 0x102e0be863d0b66 0x106c2ba81790ced 0x19c42b485b1105e 0x102c2b386c109de) (w 0x167c2d882e9070a 0x19da205c39f0b52 0x102c085445f87e6 0x61c2bd410b89d6)) (q (w 0x147622d84308817 0xf94296c6b102d5 0xba434d43e5890a 0x167c1f2839e8a73) (w 0xd941c2841b0f86 0x43408583ab0ac2 0x16a440385668217 0x16e4275810a821b)))) (q (q (q (w 0xb3e16785768217 0x6cc07f82890c09 0x164c2d8855510ea 0x16a4417857507cb) (w 0xb341cb4561870a 0x158431380cd06ae 0xa2429a45778216 0x14d62c985550ace)) (q (w 0x164c2aa81690acd 0x14d629a859e82d3 0x15dc1c285a902d2 0x21d436085668aff) (w 0x1bbc290459d8b62 0x167c2d88567072e 0x150a2d5c10b070a 0xe5c0b682cd0e36))) (q (q (w 0x16ac31385930ace 0x16a42bf85770216 0xeac1c285348aef 0x130626082ae8a6b) (w 0x228425b888b08f9 0x67c3e9824f0856 0x15fe24280030182 0xf4a105c20b07b5)) (q (w 0xd540cf824f085e 0x11340568575059a 0x159c1cb84550a42 0xe142db86270b62) (w 0xeac1edc59f084a 0x15dc0858535090a 0x29405b80ee8a43 0x15fc10580028a6b))))))) (q (q (q (q (q (q (w 0x159c1cb816d0a86 0x5a40b786270b26 0x15dc08585210756 0x1c641ce420b8b52) (w 0x10e02183b30612 0x176c08545218216 0x1c52105c20b0aef 0x33c39a45ab8582)) (q (w 0x11841b485608bb7 0x1586085820b0886 0x15820bbc1770b25 0xa2426045618a32) (w 0x16a42c9855510f6 0x137c2ff44c182d2 0xdb41aa45e78696 0x110c1c284c08bd3))) (q (q (w 0x13061d5855d04a2 0x16a42cf83ef0acd 0xda426043ef8b62 0x42c105844308c2) (w 0x83c272420b8ac2 0x15a410543698812 0x111c1b4839c8983 0x58c257816a86d3)) (q (w 0x82624282088ac3 0x8242ba836907dd 0x10c08583ab070a 0x1e3c43742098216) (w 0x13cc29984a9033e 0x16cc2b3859d0636 0x159c2a181650b3e 0xe141d584850aaa)))) (q (q (q (w 0xfbe12f882686d3 0xda61f783690b51 0x15542b381a70a85 0xc2d885a90b3e) (w 0xeac21283690aea 0x189c10480430462 0x69e08584c10416 0xeac242856107b5)) (q (w 0x69c15286270d42 0x69e08584c10416 0x13cc25f84950335 0x159c2ce810900ba) (w 0x69c2ba85b10b3e 0x8c41d58425070a 0x16a42bb84c10c4e 0xd3c2f383548337))) (q (q (w 0xf741dc82c7065e 0x86415188010612 0x66c221855d08c2 0x66e085826f0416) (w 0x7a426d81f10559 0x67c27981b104a2 0x203c30287bf082a 0x3fc14485750182)) (q (w 0xf94313836b10ea 0x16c42cf85930aaa 0x66c19983850b56 0x69e2d4810b0086) (w 0x8261b383830fb9 0x8242b3816d0899 0x1154146863f0aea 0x167c21285b10c4e))))) (q (q (q (q (w 0xb6c2eb85b70a86 0x16cc1cb85d905c2 0xe6431d819b0b26 0x8262d4810b034e) (w 0x8c4226863f0ae9 0x159c2cf85b10c4e 0x150c0b685d70417 0xb8421285930ace)) (q (w 0x69c1cb83990bb2 0x66c10483430756 0xa0d3c5a90216 0xdac2b4862707de) (w 0x66c0d383330b56 0x14b410542098216 0xb8416d85690756 0x1094104839706c6))) (q (q (w 0x69e08581a70336 0xe5a104c10b0086 0x66c0d382090bae 0x20ba0d3c5a90216) (w 0x9cc10a8435067e 0x13cc0d984950aea 0x21d407f880f0c0a 0x110c2cf85b10aaa)) (q (w 0x110c19987cd050e 0xe14085819b034e 0x82e37b85748413 0x42c1cb82090b51) (w 0x14840cd81a706c2 0x66c0d38361072e 0x5cc2a5410b8216 0x66e29f822d0a76)))) (q (q (q (w 0x1d5a0d3c8cb0b4d 0x1bf421b420981f6 0x16142c6854d0abe 0x8b6262888c8433) (w 0x1dea146c1b50505 0x2fc39242a58e4e 0xb6e0858586855b 0xa92170c1a10f2d)) (q (w 0x143a152c8d70536 0x33c1d043678bde 0xfc46a43698346 0xa6c1c1c85b0eba) (w 0xb6c1cf862706d2 0x19621f2c41b07b7 0x10de08783ef8756 0x6841aa80190bbd))) (q (q (w 0x1306152841505aa 0x169c2d080d307c5 0x34c35285b081a7 0x6c41b784ef0ce2) (w 0x1316140827f01ee 0xc74217829b075e 0x200a260c3850982 0x6d40ed85218406)) (q (w 0x1cfc184830b0536 0xf4a260c5870982 0x14b620a82d50342 0x42c2c384c1054a) (w 0xa961cf83db07ca 0x188429c84ff0bc9 0x16e42d885930b66 0x13fe19d81630983)))))) (q (q (q (q (q (w 0x14ee1d7800b022e 0x167c29d81130f41 0xc2c1b283830aea 0x5bc260453f8e7e) (w 0x167c27f8135010a 0xd6406580130aea 0x1c16a83690dfe 0xd9439f830b0a7e)) (q (w 0xa941d785870d32 0x42c1f2839f07b6 0x12a40a6856689ff 0x214279816f0a5e) (w 0xe1407b813506de 0x13ce0bc85b886df 0x13fc18e842f0989 0x42c1f283af0b0e))) (q (q (w 0x14ec2cf44c5870a 0x10bc21580350bd2 0xa04141800b01a2 0xd61c188d70f42) (w 0x5bc29785f70acd 0x21407b81b103f6 0x4e4287827f0616 0x119419c842b0736)) (q (w 0xd54009801904ce 0x42c2c3836905aa 0x13fe1d580030aea 0xc27f842910d1) (w 0x13fe085858706d2 0x159c2a1816d0981 0xda427f859f0b26 0xeac0018575006a)))) (q (q (q (w 0xa941d78587098a 0x42c1f2839f07b6 0xe7c08585870536 0x8b6116867c806b) (w 0x1232260c3690705 0x21a2246c10f09da 0x6ec2f744c5885a 0x161c46b82810506)) (q (w 0xdbc262828089ff 0x7418e80bf0026 0x13fc23980210e4a 0x13042c3830b0aea) (w 0x862c3829b0b0e 0x143a140c8d706cd 0xd5418e842d06de 0xf4c434801f002a))) (q (q (w 0x161c16a83690f9e 0xc47382810aea 0xc2c01084850756 0x1743f040158b0e) (w 0x18842b3854303f2 0x7e2c9857d0b66 0x235c004833b02c6 0xe0c2ba859f0502)) (q (w 0x7a010c48d06ca 0x164c2b3854302da 0x7a087c59f021e 0x43c19d816309da) (w 0x1c1b485750b3e 0x7e1b2830b0042 0xcfc1a1851d0795 0xa6c00f4021890a))))) (q (q (q (q (w 0xe6c2c380150042 0xf6c15280350a2a 0x16a41f2839f0216 0xa3409a857a802b) (w 0x624401401f852e 0xa0c0b582ea8043 0x8415d81c70d62 0xe142d8856700ba)) (q (w 0x15d42cf8831052e 0x841d588a68043 0xf6c2d48587003e 0xf941cf810b002a) (w 0x7c414387e8802b 0xce444e401f855e 0x13ac00a4021865e 0xd619c8868802b))) (q (q (w 0x9c2085c73f0ea9 0x1a8c2ca410f80ba 0x10c00a41358a9e 0x7e00f82b28087) (w 0x21da140c4a90a09 0x10b4146c29909ea 0x4d42c842a58652 0xd61998034826b)) (q (w 0xd4175c29d0f99 0x189c22182db006b 0xcbc1754333802a 0xb6c1998365044e) (w 0xbae00a86270886 0x1fa201ac4430069 0xa740da880103a6 0xbac24280350006)))) (q (q (q (w 0xd600a862705b6 0x17a41d588e501a1 0x1e8c3e6832f044e 0x157413281cd0e46) (w 0xa6443c83090e7e 0x189c22182db006a 0x110c0854035802a 0x189c01a83970732)) (q (w 0xa7433d4035802a 0x89e1b4800b0217 0xbae01a82db002a 0x2433083c30dd1) (w 0xd424382eb000e 0x9b4115800a85d7 0xda410280030b02 0x8ae242821f09ca))) (q (q (w 0x4aa199c21f0dc9 0x42c1b38333018e 0x8ac1d583690afe 0x8400a82eb073a) (w 0xb3a085c03505b6 0x2174163826d0006 0xe6414f8383033a 0xb6c10f80210216)) (q (w 0x1d4a085c035002a 0x42c16d8043053e 0xd2021c035002a 0xd52085c0430002) (w 0x1d3412f83c706d6 0xa9410b80c70cc2 0x87c3e685ab051a 0x7d2010c2990042)))))))) (q (q (q (q (q (q (q (w 0x42c1d580210272 0xb6c10f80150086 0xca41134021806a 0x8416d8443113a) (w 0x197a00ac015006a 0x1efc1278251042a 0x218c2594021833e 0x177c2ba4035890a)) (q (w 0x42e1c4868e8087 0x1532095c2e90a01 0x16142c185890d46 0x6600c860a833b) (w 0x1792113c4130d95 0x7e444b81f911de 0x22fc159422b80ba 0xa96023813c853f))) (q (q (w 0xb3e2f585290e89 0xabc12881f10415 0x63a105c2b1111a 0x18da16dc087009a) (w 0x22cc0a742eb80aa 0x3c0d484888667 0x78c0f0808f005e 0x12a425f814f029a)) (q (w 0x102434e400f845e 0x22e16d808a805f 0x23e0d9874907e9 0x194a0d4c1af0e41) (w 0x3c15841af832e 0x236a007c4db0566 0x20f20f0c4db097e 0x39404642b18012)))) (q (q (q (w 0x56a16dc04f027a 0xde442c41818302 0xd9e03d86748673 0xbea1b7c06111a5) (w 0x10a04dc1270136 0x10e242805500ba 0x159a1bcc1e30ae9 0xe0e29985b110fa)) (q (w 0x17aa1c4c0f70299 0x149a1ccc1090d66 0x164c2be85430c8a 0x1c06487388737) (w 0x103410287ea873b 0xf960b6852687b7 0x7b20e1c1c3003d 0x23221fac4850402))) (q (q (w 0x70c2ba440d890a 0x8dc14f41c38ca2 0x11ce02e88f0853f 0x6d414a82010fd1) (w 0x12fe1408538891b 0x1772260c8cd07b5 0x13160fc85e500ba 0x13964388787118d)) (q (w 0x222a011c3b30045 0x13ae0e0819f082a 0x10540f780390791 0x7be0e084eb000a) (w 0x121424643c9833e 0x13ae0cf86b90002 0x13b60cf83a10b81 0xed420a87cf0c81))))) (q (q (q (q (w 0x87400581b50742 0x1b3227ac19f0792 0x15ac07b81c30a52 0x222c3cc85370a8e) (w 0x178c208806700e6 0x6d403b85a309ea 0x1efc12884ed04c6 0x87400584eb0b2e)) (q (w 0x67c12783c9033e 0x12cc41740678d7a 0x67c0f7806680e7 0x154c360854c80cf) (w 0x98430740778a96 0x7be30486ae8387 0x8040da82950a25 0x22a21e4c485109e))) (q (q (w 0x2232208c6af01f2 0x61440544b389a6 0x3c4171868089d7 0x20c07840ed81da) (w 0x44c09d408381e6 0x13943ee806681e3 0x90c10f806100e2 0x74c0cc818c80cf)) (q (w 0xa74467880d0c22 0x3ce0b6859280e3 0x1c74089c5430ace 0x1f420b6c16302d6) (w 0x10243eb40cf819e 0x636123821f076a 0x216417985f9118d 0x33c0c681c507ee)))) (q (q (q (w 0xcf4429418d8486 0x634272419991a2 0x1daa0c6c243043e 0xb8e2c985b309e6) (w 0x1ca179c3310655 0x1ce2ba80cf048e 0x33c0e080670c81 0x1cc13d83c480cf)) (q (w 0x19e2ba8067019e 0x90c06680c102d9 0x50c00180a880e7 0xcc608b83c48383) (w 0x1f3419ec45b07a1 0x11fa1c8c2c50722 0x1cfc1a38391067a 0x11242028816867b))) (q (q (w 0xcc419e846908ca 0x90c10f8247019e 0x71419c43478902 0x16ec13885ac8673) (w 0x9c42d443918ad6 0x159a138c5670b62 0x167c13883d180ba 0xa0c07b812904e3)) (q (w 0x11dc19c838500e6 0xd1c123833d08ca 0x33412180670662 0xf12198c21f019e) (w 0x9f6067833104fa 0x215a198c34109ed 0xce60678117038e 0xe7c19c81bb03b5)))))) (q (q (q (q (q (w 0xc2c18483450662 0x2344232873f0606 0xc2613e8243019e 0x119407083370151) (w 0x8740cc81430282 0x163c0d386008333 0x143413841a78ac6 0x6ec14180f70252)) (q (w 0x45c025819884e3 0x334067830904e2 0x9f403980670486 0x11bc20c85c48333) (w 0x1284252851f0922 0x9c40a4856684e3 0x11940fd852f0876 0x211c1a282b70116))) (q (q (w 0x14642078003116a 0x14341ea81dd015a 0x104094885907e2 0x1ca414180f70072) (w 0x9f44118199038a 0x90c0678005043e 0x1cc0c68067019a 0x22f4198839e8083)) (q (w 0x1cfc1818345078a 0x2142039c47908ca 0xdfc39f8465078a 0x11920a4c3a30dae) (w 0x11a434b832d05e6 0x9e40398149090e 0x874067804104f6 0x1e4a0ccc243043e)))) (q (q (q (w 0x14bc0d385930c02 0x7540c786a903f6 0x214c1618295039e 0x664001816d078a) (w 0x9ec14380ad08ca 0x33403381dd0082 0x5b612180cf031a 0x63e0fc88950c01)) (q (w 0x63c3f281350b1d 0x5a428c85670b66 0x5b41a28287015a 0x9e403981490a1a) (w 0x334033804104f6 0x90c10f80cf031a 0x10413d82790d12 0x7fc259859280e7))) (q (q (w 0x159c2d9859f0a92 0x2b4039829902d2 0x3340338041050e 0x9e413d8857031a) (w 0x1f7c2c940418082 0x106113804080cf 0x12140e286690fc5 0x126024808880e7)) (q (w 0xb8a067c19f0069 0x22540fc81e10a22 0x156402e8390826b 0xe8c28681350b46) (w 0x15d41ea85930ace 0x87c411804102d2 0x1d7c0018166826b 0xeec03981350386))))) (q (q (q (q (w 0xea410f82411046 0x1ce20d80cf11ce 0xa4c26b849105c5 0x239c0cd83d50b26) (w 0x94424283b5079a 0x66c1498592826b 0x4a446082f68293 0x19140a641678376)) (q (w 0x59c2cf85670086 0x4d40a484d303fe 0x98c130819b0aea 0x239c039824d04a2) (w 0x87c1d4841b019e 0xeec41140738082 0x1ce1d58072819f 0x93209ac153119d))) (q (q (w 0x9840208073016a 0xed41ef4073843a 0x121412082610e96 0x1c20a4c21f082e) (w 0xc0a4875f041a 0x1cc44040718792 0x54c0fa4073843e 0x4d43b341498936)) (q (w 0x1cc038814904c2 0x9842b64071852a 0x1c42b6407380e2 0x174365859e826b) (w 0xf8c28284a9029a 0x114c2da87f5075e 0x6c407b848509e6 0x54c2d8856702c6)))) (q (q (q (w 0x9fc0de849f0f66 0x5260398071052a 0x13e41d083c706a9 0xa34422836b013e) (w 0x120422381390b56 0x188c1ba847d0896 0x1ecc0a9825f039a 0x1c414a827f093e)) (q (w 0x52209ac073026a 0x7342428135083e 0x1c414a827f038e 0xf242ba80730b6e) (w 0x1b1c365801480e3 0x72430b4073890a 0x8042428737026b 0x80424281348273))) (q (q (w 0x19e441f8898826b 0x16a20a4c5eb0942 0x159c2d881490746 0x1540ab81b10372) (w 0x1f4c1fa81e9075e 0x4d415d8163033e 0x1c42c38201090a 0x80437641358272)) (q (w 0x42a09ac8a1026a 0xfac1f481b105ce 0x201c44c410b890a 0x5261d288028273) (w 0x4e40b1871d02d5 0x42413984cd0c3a 0x65c2644153828e 0x16c2aa824d01fe))))))) (q (q (q (q (q (q (w 0x14cc2e4817d02aa 0xeb42cf87610c22 0xe8c2d481530ace 0x16cc2c382610006) (w 0x16e03881350aea 0x54e10683ad0fb9 0x16e4215846d0ec9 0x65c240881f0452)) (q (w 0x12ec36081e3070a 0x129417386350922 0x4e445a83eb0942 0x7c40b184850706) (w 0x159c02b81c703a6 0x16cc13082b902a6 0x1c409a85750b0e 0xa1c39b820d0a66))) (q (q (w 0x15c0a485a880af 0x15e1438737041a 0x14cc2e4816b1185 0x18ac0674139828e) (w 0x181c32785b1020e 0x3e435385b90942 0x58c15181c903ae 0x1ac415e82b70aaa)) (q (w 0xc2ba8139041a 0x4d42d980710b0e 0x92c0568249032e 0x98402b805b042a) (w 0x159c0aa8610819f 0x16c10a824b019e 0x12142f9826100ae 0xfec240405784c2)))) (q (q (q (w 0xb9c360850d0546 0x1cc22685b10d5a 0xe8c2d484530b6a 0x59426584a10c6a) (w 0x16dc2a185870aaa 0xc1de859f00ba 0x159c2d983a90aea 0xeac03880570462)) (q (w 0xa842aa405b826a 0x58c0b581650e1e 0x150c02d83ab0ace 0x16c2067c1350006) (w 0x167c2d4844d080e 0x33c22983a90746 0x159c11885870b6e 0x4d42ba80570756))) (q (q (w 0x155202dc05b00e2 0x16c42dc859f0fe6 0x33e28685870b52 0x10542d288611089) (w 0x41e0ff88a481f3 0x4e620c82d90351 0x1d820a4c7170b91 0x110c3c1415384c2)) (q (w 0x55e0f786a682ab 0x167a036c18300d9 0xa8c34941658626 0x1dc14785ae82cf) (w 0x181c31a827306e2 0x1de436886f0942 0x9320b2c89902c9 0x98440f816d8082))))) (q (q (q (q (w 0x63e00d8508831b 0x6663ae81c90d0d 0x176a0b6c16d0491 0xe020d3c2c70e7e) (w 0x12c40b441a98746 0x7be1d1837a838b 0x10c20fac3ab0edd 0xeac41742298886)) (q (w 0x92620a82e08487 0x26a12fc0050c49 0x61416d409b8012 0x5260f8814884e3) (w 0x16a213dc4850b85 0x44432b427d8f02 0xa7423f428d874e 0xd6408f88128527))) (q (q (w 0xc941d185570f62 0x1f2c3e786368573 0x3fe07f855485b3 0x932000c05b0001) (w 0x19d415d42db869a 0x206c00042e18402 0x16cc0b387dc85c7 0x59e0008165061e)) (q (w 0xc6c29981890385 0x159c02e84110aaa 0x1f5410a8587015a 0x59440f818d049a) (w 0x16e42d9800104c2 0xd6217bc1670aea 0x88435f80570782 0x9842678167048e)))) (q (q (q (w 0x68c00588670002 0x15e000826105ee 0x15e02b8135105d 0x155209ac7ff02c9) (w 0x2b40c4856702ae 0x9340e18153042a 0x161c0008261103e 0x40c681c302c6)) (q (w 0x54e0b385b9026a 0x86a02dc05b0a31 0x11c407e838b084e 0x193c45b84410cfa) (w 0xa3c30386790a3e 0x7940a483d081fb 0x6cc07e84b903be 0x155402d81790b62))) (q (q (w 0x8c42c381350a06 0x65c000826108b2 0x15d42dc85b302ca 0x16e0b38153033e) (w 0x19ec0b38071077d 0x40a982e3039e 0x233402bc05b00ae 0x15a000c0010e6e)) (q (w 0x122000c001041e 0x137c21a40498072 0x16e222836c80af 0x33a038c19d0abd) (w 0x3f61d485750746 0x15742de825d0a89 0xabc1a281b304a2 0x42c984d904ea)))))) (q (q (q (q (q (w 0x12041f88550826b 0x134c09a82870512 0x7fc30e86070cf2 0x161c436886f0942) (w 0x5a403983a30752 0x3f400085930756 0x4d61d585750ace 0x14342c9800104f9)) (q (w 0x54e3f885428293 0x1c60a9814900e1 0x52635d81d71159 0x55e0b1813f0335) (w 0x2c414820507bd 0x1db42428661033e 0x16fa0b3c0030a5a 0x5120c4c56f0d3e))) (q (q (w 0x4b6099812d0066 0x95c2ba805d0269 0xea40388256826b 0x1c61d582ab0746) (w 0x1b620c6c0010c4d 0x59c269854301e6 0xa2c1398627098e 0x16dc084818d0b26)) (q (w 0x159c2dc85a90b0e 0x1db428b82150756 0x189a0b3c7190746 0x145c0b3821f0eda) (w 0x66e242830482cf 0x10b4166877506a9 0x1cc24286d3058e 0x10c422d8354833b)))) (q (q (q (w 0x12040e987ea8387 0x9a42e986c5053a 0xdbc24680ab0322 0xeac24288e7006a) (w 0x2ae001816700e6 0x2ac260836f0ffd 0xea42cf84850006 0x7a055c2230016)) (q (w 0x7e246859304aa 0xb1c43a819b0b61 0x17416482cd0622 0x134c00f85750f82) (w 0x52c25281ff09ce 0x239c0dd864502a6 0x167c0b383a3090a 0x2c4111800b0752))) (q (q (w 0x87c2be80ab0a86 0x3ca00fc3ab0ace 0x15242aa816b0d62 0x159c2a180b10412) (w 0x7c43af85928157 0x8fc0f1825104aa 0x128c252848f0976 0x150c02e80b10156)) (q (w 0x159c2d4859f0afa 0xc2ba83d3032e 0x87c00f852d05aa 0xe8c1d48485042a) (w 0x2cc240401f8756 0x6f401140b3853a 0x9fa079c4850cd2 0x13bc14d86710f5e))))) (q (q (q (w 0xba41fc83730a1a 0x16e42d981790b62 0xf6407985a90b3e 0x143c07b80b308a2) (w 0xc741a4843b0796 0x121400f84390866 0x59c03983a30752 0x1bcc0e9830c803f)) (q (w 0x4cc3e081b70066 0x1552079c8e91032 0xc1c0dc81c90382 0x1ab420683fd0216) (w 0x14e418c83b08217 0xdcc1c384ef0ce2 0x42c2d8887507f2 0x161c2dc85b30212))) (q (q (w 0x3cc2b385a90b3e 0x1174163824b0602 0x1094388862907b2 0x1cc1d583a30752) (w 0xd2c18e801f02ce 0xf2c219843b0652 0x3ce24284390692 0x1694125800304d9)) (q (w 0x3cc1a586270002 0x14bc03b40f38872 0x50c043850d0432 0xfec0eb81d302ae) (w 0x6fc17380370c56 0x159c35686690cda 0x6f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(1,14966702233),(7,130868618266211813188427790),(8,86871888756769),(10,133605495619790),(12,1089993170245247111),(14,122060287369351),(15,133605831205051),(16,453138950417373309717425946650),(17,73450914515725943349526666),(23,16712081584),(24,106115422748817),(26,1004405532986228875),(27,99976354899682385090561656429868771769858356042256221140125368367),(32,1121499123834839191),(33,8228090121269545263119),(34,136355549462640),(36,792721505750491275),(43,9003105598140916899991),(45,9187573042178359443655),(51,105563586273341),(54,8191286719963450228881),(56,5111746643463342229286691290185742),(57,16309280989),(59,2810190652146569483155411855225516885367054350),(65,65288783350142316842197135),(69,58034933307068459888263304),(71,60486364449180741304786930597185806368),(73,8117414157133615882380),(77,70730351788226114403623059),(85,86444025958170454651232303),(89,139102986395826),(90,100616522317962),(92,8191142586633432539271),(103,76170960693846115024601135),(105,896344759624742151614636867626),(113,55919313131750608111542412),(118,66800678634040638034854036),(120,56826413324833400558870668),(121,133605831205042),(124,539798381162802851699175424155),(126,9298212978070448881820),(127,85768014356507),(129,86742825904327642453377050),(131,1860069661379649562),(134,86446239594474299149639712),(135,264946977058585746925802479642),(137,105563720712225),(149,267427390608980068933149515790),(150,4462669911486872350414054666436754),(151,136353267761230),(154,4929204957030218927553231086354511),(155,6973661979718022447240),(156,111225603132089709711753264),(164,139104933011676),(168,39216688545571643131650155491791970444),(169,85772107784223),(170,1139547611231387825),(178,78),(179,133605831205077),(180,105563720744993),(181,86871620321313),(182,1121499123901980838),(183,105563720646689),(187,105563317993505),(188,131957099831405),(192,8191223650876633850006),(196,7018337715373481954060030612308060),(198,2031809),(199,1094477526070321287),(202,27112407080),(204,133603213631642),(206,42041866005991073075652469146686742678),(211,9187478464386557206663),(212,120960977551514),(215,50475051297868320851886094),(225,75264598438093461053292694),(226,626464763342010796788405190689),(240,1072111387911702669827462397966),(247,133605428519114),(249,309517351944682983435171766286),(250,133605159592083),(253,1080969473349263407),(254,1842034374364004401),(255,3383583),(259,869298093920854161),(261,11806740428032691372064),(264,9003105606938687652022),(265,106115489849489),(267,102816686727315),(275,207),(276,1139547611231699154),(277,34155069282441135797829663),(278,309519165923766780676683456544),(289,1433759),(290,75264192578196443430985902),(292,96768768483463),(299,1826846),(303,1094477526070452363),(308,1116998273120755879),(312,544759209075239204665674637457),(317,76473708770191970422423702),(318,4746623651378014341652055775993888),(320,2973983),(322,463043377573595008880301309966),(326,986375740105891990),(328,1842040971433844776),(329,139104597278907),(335,19647073926784454924361742),(338,66496823744058005491163275),(342,122060287451271),(344,1071953480082743435),(348,133605360918678),(351,216059672625224),(359,309512515282083774287235506190),(361,130856380915847),(364,1071980970021142702),(365,1004412130660114598),(366,130857051955366),(368,1071962825931620494),(370,128102769434758),(373,1695759),(374,14698537165),(377,1103514964244193426),(378,14698537099),(381,70730351788228314701971594),(382,128657491878092),(393,1818831),(399,8191340775806986666134),(401,122060086124691),(406,1089990971155439762),(409,14508844018487257410486286),(410,8929174493463661822102),(413,56825417187140972361957516),(424,8191300236812263563411),(435,589321725353208640922564247686),(436,133603213631623),(439,1071959527396614283),(443,12953198620),(444,1360182748199043086),(452,1288114707726852110),(455,66196547657538609962229900),(459,139103053611165),(460,27506087995559712257204238),(461,539799892283084789995461148703),(462,8929061901822569209991),(464,1094477526070509718),(482,139100771532939),(487,8781474434586324025495),(491,1621361843598065703),(493,132503769145519),(495,1117024664956977318),(498,2398346975798534291481),(503,87421711761561),(506,1004408831521112206),(508,309520072839559989372977274906),(517,106114617417881),(525,2040049),(526,136905372827824),(528,7121276475700266877076),(529,999886538987937931),(539,102815008792729),(550,2312459641490674747247342876098591),(559,896306371543924372040243961903),(561,1139547611231748280),(569,23878683261842879380979743),(580,234209172063862790),(581,1080977173219909791),(584,3481969),(585,1292559484488826894),(586,3547451),(587,986376289995858059),(588,26642645032),(590,3449113),(595,136351656951838),(596,3547423),(597,11142315338119445266446),(598,3318087),(599,869298093920878737),(602,7416311777693990502540),(603,16980541611),(605,3481903),(607,86745039752333659015438415),(608,136905372426415),(609,1878034033922162714),(610,279798327561762288056119066655),(616,11585118278274758623261),(618,1445724207648178236),(621,3547457),(622,1139547611231641817),(624,224306009833544),(629,65289410557456870878118033),(632,3514715),(633,138554573144173),(636,133605830647955),(637,4427691501835755520039),(645,309519165923766794971609792538),(646,138553096110173),(647,12550815898),(652,1925342),(653,23879015370781403396653070),(655,3416445),(656,131955221209263),(658,1974454),(660,2629919),(661,856725236946700783730016108570),(662,15168036999),(663,927828394320977935),(664,97022716900882642953830431),(666,7969714102104837218440),(668,109412398870107956041179215),(670,1116992773347090489),(676,10551893420373096783894),(685,1134992872366907451),(696,1062970472097464491),(697,1094496769940324502),(700,136352328237120),(701,106114617442461),(716,2031671),(717,5111761502069282085085689812615227),(722,100617260753046),(739,133605361385670),(741,1094493469995638931),(742,10551947470165694996502),(743,1292568830941724704),(744,19647258443765338347929626),(746,102260688543771),(748,14564294809),(752,1695946),(754,11806425149669892284448),(757,10551947470165694996494),(758,10552217697139460145183),(760,100615985512590),(762,1085498367919587503),(763,14508844018487257410519054),(765,127558516924591),(766,136904768422041),(767,1139547611231568050),(769,87971601784974),(771,3416379),(776,12953518240),(778,139102986444960),(779,1071957328440713386),(780,34154552733070276633559054),(781,139103053766856),(782,3514655),(783,136905573728409),(784,119309225959481),(787,2031798),(789,133606502391978),(790,19647258394225192422604814),(791,120407261962387),(792,1071957328440713358),(794,3416411),(795,1695886),(796,1139547611231748312),(797,1974494),(798,132504104468637),(800,100617059385486),(801,19647110820264355939139598),(802,119857236664347),(803,14508844000472858901004302),(804,1139523416203935892),(805,8892402627797231239344),(806,8117436688325892325524),(813,87421308977286),(814,1445688469694595098),(815,19647258443769736931311642),(817,120407194820742),(818,87421577379898),(819,932333094467453063),(821,16106774545),(823,911199131667582832104218394685),(825,32644945066126123295170586),(826,130854568714382),(828,3416427),(830,14020088508102268911676),(831,133605361270938),(833,9298280542513307295960),(834,8191075032088930558091),(838,8154384215269987958920),(840,999919527894032538),(842,1292566082363932698),(853,133604555538579),(854,16309379274),(856,12953297041),(858,9150666055327558467782),(859,136905574195416),(862,12282159242),(865,74961592125354319019557047),(866,9298276039463033012434),(868,14497235151),(871,96718234826095207838384153),(873,16980541660),(874,4612172457219889520669),(878,9298276039462093471922),(880,118761148465286),(881,139102986543292),(883,8043618171433854951451),(885,122059885043847),(888,86446239720617418101612558),(889,8781442908838840983698),(890,999887088877969543),(891,101167352119471),(892,132504104689824),(893,1139547609688015048),(895,122059884716167),(896,118761349963929),(898,139104060407985),(899,1139543212849725660),(900,14020088509751939129436),(901,8929224050653963911366),(902,16175087817),(904,136905171419337),(905,130857051807879),(910,106115221422225),(911,7564079388915934544008),(917,1818730),(918,1089993170245845193),(919,1094477526137757862),(920,121510733349021),(925,1089973376687267975),(926,136904097472662),(927,16711885004),(928,986374640459923590),(929,1121523865061171353),(930,11806479192865622130720),(931,8597182656225532633238),(932,11806479192865622065184),(934,842273746773524627),(935,9187478466584238284953),(936,1121518365355466905),(940,1067475172176052429),(941,824246703410528401),(945,6715326495144419672203),(948,121510599155912),(949,13577312604388730609711),(952,1094495120471523532),(953,13892804755),(955,1794255),(958,101167352135855),(959,1414215499172503602),(964,8191070527389254688902),(965,13355929156955920621615),(966,106115490054319),(968,133606435012778),(973,130853629116558),(974,102815008776326),(975,1094496769939726471),(978,990879889489084564),(980,16711884824),(981,9335052420824927109274),(982,1360178899908419598),(984,133605360877718),(986,37782879758955350617096239),(987,8966135548799832473746),(988,8191075032089131925643),(989,133605831172274),(990,8966135553747634798738),(991,101167352111254),(994,102815075917971),(995,133605361385607),(1004,8191075032089131860107),(1005,1818670),(1006,13825605745),(1011,8781519470582597730464),(1013,1071960077957988527),(1019,65289410570967669760229511),(1020,8191178618729053544595),(1022,999887088878067859),(1025,16107815056),(1026,67103352927907749632868498),(1028,130307094601894),(1032,120410617364630),(1038,1139544861982654621),(1040,106115221545117),(1042,134704335896755),(1044,1071953480082833547),(1045,15772401839),(1047,1818799),(1048,1121502422637977753),(1049,109411071762566),(1050,1071987015254663334),(1055,13355924648408021327914),(1059,128103306305670),(1067,102815746990234),(1078,981870484633411611),(1079,86446239585456102966550542),(1080,136905574195384),(1081,1491059),(1082,119860592730187),(1085,711654509138894875),(1089,2031731),(1090,12322780866295170981919),(1096,84122774159498),(1098,113252852031503),(1100,1826894),(1104,130307094667439),(1105,837770698042949747),(1110,1139547611231649980),(1117,32340979549718945017839630),(1131,102814874558598),(1137,103366643630219),(1139,12550643851),(1140,981886983952621703),(1141,66498483964537087903039633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571626,get4 s2571626 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571626 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51401c80870325 0x74c0ec80cf0286 0xc03983ab0752 0x21e1d180010aea) (w 0x532085c3a9019d 0x159c2cf805d0926 0xfc0b181db03e2 0x21c0a1814501ee)) (q (w 0x15d403983ab0752 0x162a01fc0fd0096 0x107c2d685bb089a 0x109402e862d03f2) (w 0x1243d2404b8b3e 0x159a024c16302d6 0x73c0eb80490096 0x8c407e803f050e))) (q (q (w 0x211c01b8593032e 0x68c00581670152 0xf4c0cf80030aea 0xf2c19482250002) (w 0x3cc10a831d0692 0xe8c1d58073003e 0x209436984850752 0xde079801f00e6)) (q (w 0x10141ef82470339 0x167a01fc4850802 0x185c1d48003026a 0xa9c0e481cf0c56) (w 0x1214221803f0902 0x117416d403f80e6 0x12624283cd07a6 0x12e1a183c108d1)))) (q (q (q (w 0x12c043c1c30795 0x121402482470482 0xfc22840498862 0x3cc00f81670092) (w 0x21ba01fc0370862 0xf7a024c86d0d2a 0xb1c22184050e0e 0x59c039848505ba)) (q (w 0x9a2054c0370862 0xffc38340fd8546 0x21ba09ac70d058e 0x20c29e82af0a52) (w 0x1ec2b385930b0e 0xa8c33a816900aa 0x12041a1828701fa 0xb0432484050d6a))) (q (q (w 0x2a409a81a5033a 0xe8c1d484850886 0xeac218816700e6 0x25427c8009000e) (w 0xdc01f87b70132 0x21a041c0f3003e 0x14340384087890a 0x19d415080a980aa)) (q (w 0x76a07ec3a3090a 0x20603d81e70102 0x162c2a680fb07f1 0x160c2c2858d0b12) (w 0x2042b881ea81f7 0xbfc03983ab090a 0x2a2040c3a30752 0x7340ec81eb0286))))) (q (q (q (q (w 0x80407e82bb0102 0x1cc1d1848504ce 0x156c32f4081834a 0x159c07d886d0b36) (w 0xd9a054c50d02d2 0x14c3d28143030a 0x121404087430152 0xeac03983a30752)) (q (w 0x8a040c251034a 0x100c2fa40a98372 0xf0402580a90102 0xe8c1d48485034a) (w 0x144186404b8686 0x1214404879b00f6 0xea417f83ab00e6 0xe8c08540518746))) (q (q (w 0x64c0e781368103 0x14c09e864d0286 0x15d403f802d0102 0x1cc1d480510006) (w 0x1dc37340518756 0x14340fd852f0bee 0x50c01681690116 0xc2ba807f056e)) (q (w 0xc1c0d881c70392 0x1ab401180a905ce 0xf6422e80510ace 0xb1c043804b079a) (w 0x26404186c50e22 0x1c00484f9012a 0x10c421d803f0f6e 0x7c0798215006e)))) (q (q (q (w 0xeac1d183a9090a 0x12200fc16700e6 0xe409940238ab6 0xde030800a805b) (w 0xada01fc4850f35 0x99410081e90392 0x1ea024c4850006 0x5aa025c0070012)) (q (w 0x5040b440518006 0x13142d9407782c6 0x189a03dc5670b3e 0xf6c2904081843e) (w 0x20e1d484850fd6 0x2aa043c3b3003d 0x15f42d885b3097e 0xea42d4859f0b72))) (q (q (w 0x192a045c3ab0746 0xf641ae8267041e 0x21c04586b710e2 0x20404180030aea) (w 0xa4c10f83af090a 0x206039801f0856 0xeac0b4839b04ad 0xdbc40140838746)) (q (w 0x19d40f4801b0016 0xea424280830006 0x9e4143821f0446 0x20414a829b039e) (w 0x75c0e78485083e 0x106c2d940818102 0x128433c85390107 0x16a400185750156)))))) (q (q (q (q (q (w 0x142a045c5b10b3e 0x16cc143829b0a1a 0x22c0da84c104fe 0x3dc1d783ab0c4e) (w 0xe8c2d4801f0a1e 0x2cc2dc83a90b3e 0x2042d8857d00e6 0x43c2d8408b810e)) (q (w 0x15d412b85a90b3e 0x235c286816901f2 0xea4045800106d2 0xe8c28780f70756) (w 0x21c03980810166 0x9941dd84688103 0x1b72024c3650092 0x9aa043c33f06be))) (q (q (w 0x102c41088030836 0x22e00082a1040e 0x143413e80490c4d 0xea41d985870116) (w 0xe8c00083ab003e 0x19e441f40498102 0x16c408681b30942 0x22e2d4859f0b0e)) (q (w 0x15d41d980a9875e 0xe8c1d480490157 0x126040801f0756 0x58c358857b00a1) (w 0xf1c2e5800a80a3 0x19d40f4801b00c2 0x12141328003010e 0x83415d81c90c22)))) (q (q (q (w 0x58c1d580510022 0x95a043c01f0092 0x14404380b382a6 0x189a024c3ab0092) (w 0x1844059808784ca 0x41d5816300a2 0x21b414384c280a3 0x161c0c584af0942)) (q (w 0x15402586f100e2 0xe8c28683ab0752 0x3a413e858680e3 0xfd43c683c706aa) (w 0xecc03882e10cea 0x8541d583a9090a 0x89404c801f085e 0x14402480010102))) (q (q (w 0xea405583a30a1a 0x20400f83ab0746 0x13c4295407180a2 0x21ec26883b3099a) (w 0x15942b7855f0a96 0xe8c1d4850d00e2 0x854040801f0756 0xfb405440718092)) (q (w 0x14c0f582f90aea 0x12c15a81cb03b2 0x1ac409f81430c9a 0x25402880710542) (w 0x1241128009013a 0xeac1d183a9090a 0x4040801f00e6 0xb3406e83548093))))) (q (q (q (q (w 0xadc163826b01d2 0x10140e98429088e 0x1854240847f115a 0x1cc00080490546) (w 0x5243134049803e 0x1482038c07300a3 0x107c4014095840a 0x1d1412981fc8167)) (q (w 0xe1c26d84e10e92 0xc6418b850b0a0a 0x107c27985b307c2 0x16e414585b105d2) (w 0x15f42c385930212 0x2a074c5a90b3e 0x13404981410562 0x2540744093830a))) (q (q (w 0x24a079c3af0ace 0x24e0b781690492 0x2dc1aa83650c4d 0x6841e380370652) (w 0x25404980f31012 0xea41d183ab00e6 0x62207cc003090a 0x128431a851f08ea)) (q (w 0x164c37885870ab6 0x11a431340fb8a1a 0x50c0a080df01c2 0x159c02586f301f6) (w 0x7ac1dd805501f2 0xfc40e681d91012 0x1cc242809301e6 0x1240018071012a)))) (q (q (q (w 0xe8c1d5801f0102 0x1bcc3d240938752 0xd5405b80dd01b6 0xd942fe84610852) (w 0xc00f8073090a 0x7a41dd83c70c4e 0x25404981c90552 0x7c1d4848500e2)) (q (w 0xecc00180490102 0x1bcc19d4071803e 0x7ac02a804b01f6 0xfc40eb81cd03b2) (w 0x2541d980b30ace 0x12e0c9816b090a 0x15d41d9816b0151 0x7c1d183a90096))) (q (q (w 0xeac02480710102 0x164c31082ce8097 0xe8c2d485b90b0e 0xca4048809386aa) (w 0x50c04b80928123 0xfc403980fb0122 0x20241e381d903ae 0x7340f580370652)) (q (w 0x9240408049090a 0x7c10183a90766 0x159c1d183ab0096 0x3a42b340378756) (w 0xeac24280370123 0xecc0248081075e 0xe8c00f804b0406 0xa2c1f240378752))))))) (q (q (q (q (q (q (w 0x7ac0e680908127 0xeac242803700aa 0xecc0408049075e 0xea41d1804b0406) (w 0xe8c1d480ab003e 0x1c40898081003e 0x1cc02883ab0092 0x1bdc4508704806f)) (q (w 0xebc1d9808b0aea 0x1cc0a4826d0226 0x12e1d483a30756 0xf3a028c6310ae9) (w 0x15d4010819f012a 0x164c04581090516 0x159c2d485b90b0e 0x1214089804b0766))) (q (q (w 0xeac1d783a30752 0x164c01185868097 0xd542b380e70286 0x72c0e482d500ee) (w 0x20a40f4800b0362 0x154016847b012a 0xfc215842f0442 0x22840cf85a50f7e)) (q (w 0x1cc1d183a9090a 0x12c06080030756 0x7c0408049006e 0x8e2ec8534803f) (w 0x164a01bc8950acd 0x4b409f403f8126 0x164c0ba85328093 0x2742ff404b8aaa)))) (q (q (q (w 0x2940784071813e 0x304131874680e7 0x22e01e830c8103 0x1b82048c10709a5) (w 0xb4c2f08315007a 0x25633f80148127 0x20ba054c01f0c75 0x25c2d240ab803e)) (q (w 0xecc27c40978442 0x36e00f84868167 0x1e7a06ec1730aa9 0x14a42e640df8746) (w 0x76424140e18e8a 0x1d12074c2a7028a 0x32c32d40f18cba 0x3e600f851881e7))) (q (q (w 0x3f622b80fb8b6a 0x115c054c0a90b69 0x3cc355800a820f 0x602085c07500de) (w 0xa2c081410f817a 0x8ec11b80f08207 0x3c614581030b9a 0x40e22182110451)) (q (w 0x2a085c10b0c6d 0x1a4406580c50246 0x48e00f83250572 0x204203cc0790c6d) (w 0xc943de811f018a 0x47e20982d8818b 0x136c36786b10b25 0xc6c22f85330a0a))))) (q (q (q (q (w 0x167c08185b9019e 0x41c2d98575023e 0x16a42d883650a86 0x115c2da826f018a) (w 0x57a08fc2310b32 0x1ac0bd84230cb6 0x13cc36a85551006 0x1e443a81030b72)) (q (w 0x3142d4811f0a5a 0x9bc22b85b5003e 0x8c42cc85b1020e 0x115c05585b480f3) (w 0x33c35885328157 0x167c137846b0636 0x3140a485b8818b 0x141426d86cf0b26))) (q (q (w 0x2ac2ba81b307ce 0x42c091801510ea 0x16d42d88079075e 0x150c08385b308ae) (w 0x3e42cc873f06ca 0x1f6203cc4570b6a 0x15c23340c582fa 0xb1c02d834e80af)) (q (w 0x1ff202dc01f0e7e 0x4441f740f98756 0x47e00085928223 0x1df2049c2d10125) (w 0x104c0494123842a 0x4b63dd85b48127 0x16d2036c3ad00d9 0x5542da41358872)))) (q (q (q (w 0xc9c1d182fa826f 0x185a093c1270012 0xa2c1394143890a 0xc942da41558212) (w 0x59e1d985b482af 0xcaa0b9c4250769 0xc842da4175884a 0x60619485b482fb)) (q (w 0x16d20c4c42d0b69 0x11142da4191843e 0x66e1d085b48327 0x1cb20cec4250e15) (w 0x171c2da41a1884a 0x696212873a8347 0x16d20d8c4dd0b69 0x109422741b78f7a))) (q (q (w 0x7062128682837f 0x16d20e1c7c70b69 0x118c2da41c98e5e 0x7363d885b48397) (w 0x16d20ecc8ad0b69 0x9ec2da41db8f22 0x66212801883bf 0x16d20f2c4250669)) (q (w 0x13e42da41e784be 0x5600a85b483d3 0x16d20f5c1ef0b69 0x7d42da41ef8ee2) (w 0x7ee212839c83eb 0x16d20fec6390b69 0x109419641998332 0x63e0c785b4840b)))))) (q (q (q (q (q (w 0x16d2103c42505e5 0x1c42da41498292 0x25604a85b480e3 0x16d200fc01f0b69) (w 0x40c2da40db81b6 0x2ce05985b48207 0x16d2085c10b0b69 0x15c2da405b80b6)) (q (w 0x8262b985b480af 0x16d204bc0970b69 0x98c3a840df81be 0x8561d583568423) (w 0x1e2210cc15705f5 0x394042421b8dea 0xaf4075808c81cb 0x87e106808881d7))) (q (q (w 0x164a07fc0ff0b51 0x2a06ec54301ba 0xeac37a84970c5e 0x7a404c81cc8443) (w 0x200a04cc1b7025a 0xa5c15d412d82fe 0x5bc031800a82ff 0x24e1d4809280c7)) (q (w 0x61415241b78682 0x1be03780c4830b 0x1782062c1b70d91 0x34406285d905de) (w 0x52062c001000a 0x314401417582ea 0x3440c3863d0d62 0x5d2062c001000a)))) (q (q (q (w 0x1492068c2c50726 0x2ac2be41878002 0x83c20e40ab8002 0x7a639f8092836f) (w 0x1bea107c2890ba1 0x540a44223871a 0x8a62e7814c844b 0x1d6a0b0c06502c1)) (q (w 0x1d3a11bc17b01f2 0x9440d7423b84c6 0x8fe0b180f8835f 0x312104c3a30411) (w 0x54c2b340c58012 0x9061d586f482a7 0xdfa10cc3a30431 0x9438f424782ae))) (q (q (w 0x94e18e83988493 0x9560e381cf0505 0x94432080550451 0x67c0f888a3038e) (w 0x9760da8142838f 0x12dc23e81cf0285 0x1af212fc19f1012 0x7c12688a3006a)) (q (w 0x65c12888a2806b 0x97c22e803484c3 0x228a01ac19f0bf6 0x97e00f819f02da) (w 0xd2001c00304c6 0xb3c2dc81b902e6 0x50c0f6825100aa 0x114c2db819f04be))))) (q (q (q (q (w 0x15f40008593090a 0x7c12b85a908ae 0x97c2db40358746 0x8a4229814384a2) (w 0x7c4101853300b2 0x42c98109006a 0x16a42c384570afa 0xe8c00f82571132)) (q (w 0x78c1308228806b 0x115c2be80010b26 0x43425284bb006e 0x161c08480350aea) (w 0x7c44c82570b52 0x1661d583a30752 0x164041c1f90105 0xd42ba84530b6e))) (q (q (w 0x115c2be80010b26 0x20c2ba4035803e 0x42c9803504ba 0x16600f84530b6e) (w 0x1c4a041c1b510ad 0x239c0de800b02e6 0x1214142821d10ae 0x19140008593003e)) (q (w 0xd407b83a304ae 0x6d40418574836b 0x95c1d180f70c8a 0xde2041c059006a) (w 0x16dc0b686f7032e 0x129412884bb08a6 0x164041814d0452 0x164c01a8257003e)))) (q (q (q (w 0x17402840598002 0x95c242805900aa 0x14600f88731132 0x16dc25d87ad02d9) (w 0x8a422984a504a2 0x15f408f81b5029a 0x7c2ba803708ae 0xd412b83ab0752)) (q (w 0xaca02cc05103e2 0x7fc26984530286 0x16402881f1003e 0x952041c0010b26) (w 0x95c0cf80430712 0x16402880351132 0xd600f88730106 0x44c021c00110e5))) (q (q (w 0x15f400185b680a3 0xd4028845708a6 0x86c001c3ab003e 0x199c005401f81f2) (w 0x3e4001806f01e6 0x1460c3866a806b 0xd42cf801f0a66 0x1a14005403582c6)) (q (w 0xc13787c50cca 0xcc10f40598482 0x14cc001805f02ba 0x150c01a855502e2) (w 0x1c40ef406f82c6 0x27c07d80cf01b6 0x1b4035857508ae 0x3cc005815f02b6)))))))) (q (q (q (q (q (q (q (w 0x904110805900de 0xd42aa81710a66 0x42be81630006 0x11542be40358a86) (w 0xd4358815280d7 0x21a01ac03502d6 0x1c72036c0350002 0x2a036c06d02c6)) (q (w 0x4401a80b7018a 0xa84008406f80da 0x23a40e8817e80e3 0x8c41983508107) (w 0x20c005809f00a6 0xc09f81450066 0x1b4008803502c6 0xce03680110542))) (q (q (w 0x44041c1190e81 0x36e0368070810f 0x9c00b831f058d 0x2fc02985d901de) (w 0x36c09f8145010e 0xd40b180030066 0x1fda013c06d0022 0xaea019c363017e)) (q (w 0x21c07680710842 0x1cc41c9803300de 0x1b4008803502c6 0xb7c1ab4033804e) (w 0xd4015800306c6 0x52015c06f00da 0x1da401980430bc2 0xac01380ef06c6)))) (q (q (q (w 0x9e01a816300de 0xae2f084530029 0x4ec47488310b31 0xcc000857d03a2) (w 0x1b400881630542 0xa8415d8035004e 0x9e03681630022 0x3d41ab801705c9)) (q (w 0x31444840178006 0xd941328743002e 0xd401380a502c6 0x460c6806d0022) (w 0x75400580eb03e9 0x43c01c8213041a 0x5e00186030482 0x200c31e86f90261))) (q (q (w 0xe400b80df000e 0x180c05e8667021e 0x8043f340278006 0xf1c1e1810b00fa) (w 0x60404e8359026a 0xe400b80270016 0x2f408781630c06 0x115c00180350022)) (q (w 0x1caa008c0010afa 0x164c14581f71176 0x1542dc85870a66 0x2e42ba815b01ee) (w 0x10dc065800302c6 0x5e00880650096 0x9e00183650039 0x6240be817501d1))))) (q (q (q (q (w 0x1bac0fd801d01ce 0x5c313824d049e 0x44025828d086e 0x1d400d8065000e) (w 0x58c00180cb004e 0x8541028358802f 0x5c0af401b8006 0x5e06581630006)) (q (w 0x9e0b1800302bd 0x44013806502ed 0x176200bc0cb002e 0x7ac089816f0492) (w 0x70c00b801102c6 0xd8c089402781be 0x5a40e180270e62 0x220a013c0170022))) (q (q (w 0x44c013803386ca 0x502013c011002e 0xe60468035839e 0x13400ec01d0109) (w 0x5a40b78025004e 0x440b180030226 0x9400e4027802e 0x440b781630006)) (q (w 0x5c0088113002e 0x74026816e803b 0x440b480170022 0x4cc01c401d802e) (w 0x2140038005031e 0x5bc0b4804f02c6 0x1bfc00c80d100d6 0x16dc01380070006)))) (q (q (q (w 0x94042806906ca 0x5a42ec804f02c6 0x5c00e801102de 0x1600b80110226) (w 0xc193811506f9 0x16dc071861e800f 0x5040df81cf08a6 0x11c08c8185071e)) (q (w 0x58c0f580070016 0x5bc0b48113000a 0x1cf2003c46b0022 0x115c2db857d0182) (w 0xbd408c809508a6 0x14001800b0e62 0x1c00881690226 0x1cc42ec84ea802f))) (q (q (w 0xe4c00b80b7014a 0x5bc0b48113000e 0x7142dc40078022 0x5a40018327022a) (w 0xe541c040178022 0x5c00581190b72 0x5a40028003000e 0x12d416340078022)) (q (w 0x660238034802f 0xf4178838f002d 0x5a40898163008e 0x8a00bc01102de) (w 0x1e941c987310052 0x58c00b800b014a 0x5bc0b48113000a 0x5a400380830022)))))) (q (q (q (q (q (w 0x56a003c0050022 0x1400540178006 0x7600381630c5e 0x4440b1849702ed) (w 0x760038011003a 0x2f40ac805f0015 0xc00e80dd0096 0x58c31780050022)) (q (w 0x140038663000e 0x1fe41e38134800f 0x27400183590c4e 0x1c041b28883013e) (w 0x1c0b18131013e 0x56c00880dd017a 0x37405e800302c6 0x17c0af401d8022))) (q (q (w 0x37402580bd003a 0x7600881630006 0x8e00e8163003d 0x1ee4002823f0015) (w 0x5dc05e81630006 0x7600e80230022 0x23aa011c1f90f69 0xc8c1a982c7013e)) (q (w 0x9600180b7014a 0x234042802d0031 0x16944394019808e 0x4ec0e7808900fe) (w 0xc1a9809f0142 0x2dc004800502c6 0x54019801d014a 0xb1c02783030bc2)))) (q (q (q (w 0x9e0018323000e 0x1aa019c36309d5 0xfc43398575012e 0x16c417f82e9061a) (w 0x16a407b80090166 0x161c2db84530b3e 0x5141b28773050e 0x9c0278025027a)) (q (w 0x1c0b18033058e 0x2940018323016e 0x5a400e801102de 0x21ca004c01d0022) (w 0x220c00181c10102 0x24c00a81a1072e 0x740b48003000e 0xc11d40258022))) (q (q (w 0xce0e78088804f 0x58c09e8049005a 0x240058047000e 0x740b78169000a) (w 0x6201ac0250022 0x2c003816301b2 0x940b780050012 0x740088169006a)) (q (w 0x75c04580888033 0xd5c16682c7039e 0x11c00181630032 0x5bc00280090016) (w 0x5a401a80a7004a 0x54200cc01d0022 0x22401482c703a6 0x6403b802d010a))))) (q (q (q (q (w 0x11c0128035014e 0x58c0b4816f0016 0x7400380050022 0xb407240198012) (w 0x5a40b18077028a 0x1da4015402582de 0x16dc0038363004a 0x24005804706ca)) (q (w 0x640b78169000a 0x4aa012c011003a 0x9c42d883f103e2 0x114c00a81db061a) (w 0x184016859f0aea 0x154031803d0076 0xb1c00385a90b0e 0xd942db835f06c6))) (q (q (w 0x14004800b008e 0x7400c816f02d2 0x11c01280330022 0x240b4816f0016) (w 0x74002801102c6 0x1e008801d0226 0x1cc005811711c5 0x140b1804d0536)) (q (w 0x5bc0b48113000e 0x16402540058022 0x1c002801102c6 0x10dc00f81768013) (w 0x4400380050012 0x5ec00f400582c6 0x261ee861a800f 0x7f2008c1290789)))) (q (q (q (w 0xaea004c1490012 0x16a200cc2a3026e 0x244010401d8baa 0x15542d982890416) (w 0xa6001863a804b 0x48a010c0ad0041 0x181c070815504a2 0xa2c01085cd0942)) (q (w 0xc28c40218212 0x15412986c28057 0xc5416082c505ce 0xc16882fd0bc2) (w 0xce001882e805b 0x15d422680fb0b61 0x167c2c382310066 0xd644185a90c4e))) (q (q (w 0x104c2c3802b0059 0x1431385a9006a 0xd60018486805b 0x73201cc7770059) (w 0xccc2fb80ad01ee 0x51c01b81b303f2 0x10e01985748077 0xa42d885b30076)) (q (w 0x220c015802d0b0e 0xb62c98039000a 0x17ea01cc4d5055d 0x117440e403b82e6) (w 0x940e388a3106a 0x161c1ee8415033e 0x1264283808e804b 0x9642698419008f))))))) (q (q (q (q (q (q (w 0x8a40ff851104b6 0x4340fc85f7001e 0x150c0128575006e 0x161c1ea8147004e) (w 0x21cc2d9801d0b3e 0xb42cf85b3062e 0x11c09c40258052 0x1244269825b04b2)) (q (w 0x12940ff85f70452 0x150c2f5831703f2 0x167c2d4801d0b66 0xcc2ba80370b0e) (w 0xd940148459028e 0x96012802d004f 0xce001882b0075 0x15d401b81f90451))) (q (q (w 0x51c00e85b30066 0x9423482510052 0xb40138873005a 0x84298820a804b) (w 0x16a42dc85b30516 0x21cc010c5870b3e 0x82012c029004a 0xb40148025044a)) (q (w 0x16e4078857c8043 0x842c385a9003a 0x860168025044a 0x9600183610489) (w 0x7ba013c1b10011 0xce16082c306c2 0x41408080af0911 0x17dc199825904b6)))) (q (q (q (w 0xac2d881b300f6 0x84401b81f90a86 0x16cc0a3882f0aea 0xa42c3802d0006) (w 0x1a4424a877e805b 0xe40f785230466 0x15c21d819308e2 0x55c10481a30772)) (q (w 0x9da01bc0030516 0x6cc2558239003a 0x129430384bb0b62 0x15d42a4805d0942) (w 0xc28c8003105e 0x1874086403b8b3e 0x51c02e84ab097a 0x167c00185b10fb6))) (q (q (w 0x161c01d80fb047a 0x11e000857c8077 0x42be84570076 0x2c43d482088077) (w 0x115c0c6803b015a 0x16e40bc878a8093 0x1d642d881b70b0e 0xcc02d83af02ce)) (q (w 0x19e40ab8099004e 0x174024814f0942 0xec41785750002 0x1260018457031a) (w 0x2c42a083650411 0xa04069404b815a 0x3dc0db81b30296 0x59c34887590b62))))) (q (q (q (q (w 0x9c019805b075e 0x15d400081570132 0x12c0018583105e 0xec0c684570092) (w 0xc18980010afa 0x1262b3803b800a 0x1662025c0030559 0x33a00cc4570032)) (q (w 0x1442998221003e 0x159c055859f0aea 0x3f4113803b0032 0x122c0244019808e) (w 0xd6200cc019044e 0xc1a7401f8006 0x11e00186908077 0x1baa024c0030339))) (q (q (w 0xc3d5404d8006 0x1460018804809f 0x26a029c0030dfd 0xc0d340578006) (w 0x18e001873c80c3 0x91a032c00302c1 0x41c00c40038006 0x1a612185748033)) (q (w 0x15f2012c1dd0049 0x164c00cc0010032 0x1b6161822280d7 0x40a037c3f30271) (w 0x24a038c4570462 0x6cc03d407386ca 0x72c12885930b62 0x51c01a8413076e)))) (q (q (q (w 0x1c42c384570032 0x1c602180fd0b32 0x1e40a480090029 0x161c03882270ace) (w 0x26002859908ae 0xfa011c0230b71 0x7a42a182ed003a 0x16642c3801900e6)) (q (w 0xfa00ec0090b72 0x1cfc2a1804701ee 0x2640ab803706ca 0x1a42b3801d0042) (w 0x8c400c84f30b72 0x3f4004858708ae 0x16c200ec06b0b32 0x3f400e85b30046))) (q (q (w 0x1403580090b0e 0xb140364009820e 0x86117806e803b 0x15f2011c02d0acd) (w 0x8c035402d8012 0x8e1138019005a 0x8a012c3dd0049 0xf4005402d80d2)) (q (w 0x186c02781a9064e 0xf611b8802806f 0x18b40cb81e51021 0x15401b85b90516) (w 0x164c2c386630be2 0x242be80cd0032 0x6cc01585b0806f 0x155407f82890ba2)))))) (q (q (q (q (q (w 0x6940318037007a 0x161c06684530b6e 0x8c004857d044e 0x16cc00c859303f2) (w 0x134331402d805a 0xde0668157039a 0x8dc2aa80ff041d 0x3ec2d881b31006)) (q (w 0x10c2d981f9006e 0xb42be85870b26 0x89c00480190046 0x4a4004c029000a) (w 0x8e08d80088033 0x22016c1250011 0x47400440378242 0xfe13f8008807b))) (q (q (w 0x22023c1910011 0x874004404f8532 0x1a60dd800880c7 0x22035c29d0011) (w 0x1e74004406d8336 0x1c63a6800880df 0x2203ac1c90011 0x85c00440318062)) (q (w 0x1e6287800880ef 0x2202bc0570011 0x5b4004407b824e 0x106020800880fb) (w 0x2203fc1990011 0x44004408183ce 0x2602c80088023 0x31c03881af00ed)))) (q (q (q (w 0x2c371806080b3 0x1ac008801d0c36 0x81c197847e8023 0xfa00ec03b0092) (w 0x7c005804100d2 0xb2400e8205009a 0x1ac0088875110a 0x5cc01284e90b62)) (q (w 0x10c02e81f900b2 0x12a42f681e08023 0x10c0fc805d0022 0xac439811f0b3e) (w 0x1862008c5b31106 0x760fc862d0042 0x13f412882910071 0xf5c0d5807d087a))) (q (q (w 0xc5c00e819709f6 0x3c288876b0632 0x7e427985b10b72 0x167c02e8459023e) (w 0x44015804310e6 0xa42b385b31106 0x6a007c005044e 0x200a008c00b05aa)) (q (w 0x6e2f8800b00be 0x1541288619023d 0x1c42f8824b032e 0x6c03185b30186) (w 0x32403288028037 0x21cc00780430036 0x3c06680108037 0x6c01b802d007a))))) (q (q (q (q (w 0x14113800f10e6 0x60c004400f8052 0x3dc03f40099006 0x10c02e800f029a) (w 0x3c013401182ca 0x15f200ec2250037 0x8602185b30456 0xbc0f884730af9)) (q (w 0x8601086270086 0x73410c80570ec5 0x44c010859e804b 0x16ca010c5670b26) (w 0x65c03a40278152 0x7e42f281e304a2 0x134c013800f0086 0x4425284bb03fe))) (q (q (w 0x3c0b2804300ba 0x842c981130023 0x3c00e40218ace 0x14340168002803b) (w 0x1c033822d070a 0x16c42dc831b0a66 0x3c2d980050086 0x842c9802b003a)) (q (w 0xe01486270b3e 0x1b4003c03d0169 0x8404080cd00f2 0x89c0078003008e) (w 0x76400d80148007 0xc027818d001e 0x21415a866e802b 0xc2c34687090cfa)))) (q (q (q (w 0x146c17381eb070a 0x6e021805d001e 0x35c21f81ad0329 0xe2c051870901aa) (w 0xb2c27184ad057e 0x6c3ee401d85ae 0x14c00f8013003a 0x13cc1ad800d05aa)) (q (w 0x155400583010b72 0x8c00c805b00a2 0x1ec019815701ee 0x128428f8001004a) (w 0x129424884a3093a 0x10242d985b10a92 0x540158043006a 0xdda005c00f0006))) (q (q (w 0x16e42d487dd03e6 0x102400a85b30016 0x2c4021805d006a 0x167c001802b0b62) (w 0x42b3857d0a86 0x63400140018006 0x22000c2270002 0x401a84130052)) (q (w 0x190a000c0050006 0x167a001c647046a 0x16cc0fc847300e6 0x164c01480010086) (w 0xa7c00140098afa 0x2600485668007 0xbac001400b8af2 0x11411581f9025e))))))))) (q (q (w 0x15f402180090016 0xe00484a70052 0x159c00180110b25 0x1bc00b4003800a) (w 0x405e83650096 0xc000812d0006 0x160148627044e 0x1b403f8037000d)) (q (w 0x3c00180050176 0x62c01840038002 0xa440180010006 0x44e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h40 h48 h59 h86 h95 h107 h112 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2571626 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u86 Z1210 86),(R u86 Z2794 86),(R u1 Z9 1)⟩,⟨Z381,(R (R Z1496 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),Z381⟩,⟨Z630,Z1905,Z3803,Z630⟩,⟨Z809,(R Z2326 u125 125),Z4048,Z809⟩⟩,⟨⟨(R u65 Z129 65),Z1277,(R (R Z2910 u104 104) u128 128),(R u65 Z129 65)⟩,⟨(R u65 Z452 65),(R u86 Z1540 86),Z3462,(R u65 Z452 65)⟩,⟨Z658,(R u107 Z2093 107),Z3875,Z658⟩,⟨(R u115 Z962 115),(R Z2379 u112 112),Z4109,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z238 65),Z1369,(R Z2989 u50 50),(R u65 Z238 65)⟩,⟨(R u107 Z548 107),(R u98 Z1735 98),Z3553,(R u107 Z548 107)⟩,⟨Z721,(R u107 Z2200 107),Z3928,Z721⟩,⟨Z1063,(R u115 Z2630 115),Z4162,Z1063⟩⟩,⟨⟨Z329,Z1427,(R (R Z3118 u123 123) u128 128),Z329⟩,⟨Z604,(R u98 Z1839 98),Z3641,Z604⟩,⟨(R Z776 u95 95),(R u107 Z2257 107),Z3966,(R Z776 u95 95)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2721 u55 55) u61 61),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1217,(R u127 (R u115 Z2837 115) 127),(R u65 Z28 65)⟩,⟨(R Z403 u104 104),Z1503,Z3317,(R Z403 u104 104)⟩,⟨Z634,(R u98 Z1948 98),Z3826,Z634⟩,⟨Z817,Z2339,Z4060,Z817⟩⟩,⟨⟨Z185,(R (R Z1286 u81 81) u90 90),Z2946,Z185⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1549 u90 90),Z3467,(R (R Z509 u66 66) u90 90)⟩,⟨Z664,(R u107 Z2106 107),Z3900,Z664⟩,⟨(R u18 Z972 18),(R u127 (R u107 Z2425 107) 127),(R (R Z4124 u48 48) u112 112),(R u18 Z972 18)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1389 u95 95) u123 123),Z3003,(R u86 Z276 86)⟩,⟨Z555,Z1746,Z3591,Z555⟩,⟨(R Z745 u31 31),(R u107 Z2207 107),Z3938,(R Z745 u31 31)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u115 Z2639 115),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z333,(R (R Z1442 u84 84) u90 90),(R (R Z3122 u123 123) u128 128),Z333⟩,⟨Z610,Z1866,Z3688,Z610⟩,⟨Z780,Z2269,Z3976,Z780⟩,⟨(R Z1177 u95 95),(R Z2747 u125 125),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u86 Z1224 86),(R u127 Z2847 127),(R u65 Z115 65)⟩,⟨(R u65 Z434 65),Z1513,Z3335,(R u65 Z434 65)⟩,⟨Z648,(R (R Z1984 u47 47) u55 55),Z3832,Z648⟩,⟨(R Z827 u112 112),Z2363,Z4069,(R Z827 u112 112)⟩⟩,⟨⟨Z218,Z1341,(R (R Z2959 u123 123) u125 125),Z218⟩,⟨Z518,(R (R Z1630 u31 31) u64 64),Z3495,Z518⟩,⟨Z669,(R u98 Z2151 98),Z3908,Z669⟩,⟨Z1023,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R (R Z4136 u48 48) u112 112),Z1023⟩⟩,⟨⟨(R u86 Z289 86),Z1394,(R (R Z3017 u90 90) u114 114),(R u86 Z289 86)⟩,⟨Z559,(R u115 (R u107 Z1789 107) 115),Z3613,Z559⟩,⟨(R (R Z750 u31 31) u47 47),(R u107 Z2218 107),Z3949,(R (R Z750 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R u115 Z2645 115) u123 123),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z342,(R (R Z1469 u31 31) u61 61),(R (R Z3199 u61 61) u64 64),Z342⟩,⟨Z614,Z1887,Z3739,Z614⟩,⟨Z788,(R (R Z2300 u47 47) u61 61),Z4019,Z788⟩,⟨Z1182,Z2753,Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1247,(R (R Z2881 u55 55) u64 64),(R u65 Z125 65)⟩,⟨(R u65 Z446 65),Z1530,Z3366,(R u65 Z446 65)⟩,⟨Z653,(R u40 Z2017 40),Z3866,Z653⟩,⟨Z934,Z2375,Z4077,Z934⟩⟩,⟨⟨(R u65 Z231 65),(R u59 Z1356 59),(R (R Z2964 u123 123) u125 125),(R u65 Z231 65)⟩,⟨Z543,(R (R Z1655 u95 95) u128 128),Z3538,Z543⟩,⟨Z713,(R u98 Z2160 98),Z3918,Z713⟩,⟨(R u86 Z1053 86),(R u115 Z2623 115),(R (R Z4140 u48 48) u112 112),(R u86 Z1053 86)⟩⟩,⟨⟨Z309,Z1406,Z3071,Z309⟩,⟨Z593,(R u40 (R u34 Z1811 34) 40),Z3618,Z593⟩,⟨Z772,(R (R u107 Z2222 107) u123 123),Z3957,Z772⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u115 Z2678 115),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z346,Z1478,Z3222,Z346⟩,⟨Z621,(R Z1900 u97 97),Z3765,Z621⟩,⟨Z804,Z2311,Z4035,Z804⟩,⟨Z1191,(R u86 Z2783 86),Z1191,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u86 Z1211 86),(R u86 Z2795 86),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z384,(R (R Z1497 u95 95) u125 125),(R Z3229 u128 128),Z384⟩,⟨Z631,(R u98 Z1936 98),Z3806,Z631⟩,⟨Z811,(R Z2328 u125 125),Z4053,Z811⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R (R Z2911 u104 104) u128 128),(R u65 Z130 65)⟩,⟨Z472,(R u86 Z1541 86),Z3463,Z472⟩,⟨Z659,(R u107 Z2094 107),Z3879,Z659⟩,⟨(R u115 Z963 115),(R u127 (R u107 Z2420 107) 127),Z4110,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z239 65),Z1370,Z2992,(R u65 Z239 65)⟩,⟨Z550,(R u98 Z1736 98),Z3561,Z550⟩,⟨Z722,(R u107 Z2201 107),(R (R Z3931 u48 48) u112 112),Z722⟩,⟨Z1064,(R u115 Z2632 115),Z4163,Z1064⟩⟩,⟨⟨Z330,Z1430,(R (R Z3119 u123 123) u128 128),Z330⟩,⟨Z605,(R u98 Z1840 98),Z3644,Z605⟩,⟨Z777,(R u107 Z2258 107),Z3969,Z777⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1218,(R u127 Z2840 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z404 u104 104),Z1504,Z3319,(R Z404 u104 104)⟩,⟨Z645,(R u98 Z1949 98),Z3827,Z645⟩,⟨Z820,Z2348,Z4061,Z820⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1293 18),Z2947,(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z510 u66 66) u90 90),Z1606,Z3488,(R (R Z510 u66 66) u90 90)⟩,⟨Z666,(R Z2115 u97 97),Z3902,Z666⟩,⟨(R u18 Z974 18),(R u127 (R u107 Z2427 107) 127),Z4128,(R u18 Z974 18)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1390 u95 95) u123 123),(R (R Z3013 u90 90) u114 114),(R u86 Z281 86)⟩,⟨(R u107 Z556 107),(R (R (R Z1770 u33 33) u43 43) u51 51),Z3594,(R u107 Z556 107)⟩,⟨(R (R Z747 u31 31) u47 47),(R u107 Z2209 107),Z3940,(R (R Z747 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R u115 Z2641 115) u123 123),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z334,(R (R Z1444 u84 84) u90 90),Z3177,Z334⟩,⟨Z611,Z1868,Z3733,Z611⟩,⟨Z782,(R Z2275 u112 112),Z3977,Z782⟩,⟨(R Z1179 u95 95),(R Z2748 u125 125),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1228,(R u127 (R u115 Z2849 115) 127),(R u65 Z116 65)⟩,⟨(R u65 Z437 65),Z1516,Z3337,(R u65 Z437 65)⟩,⟨Z650,(R Z2005 u104 104),Z3849,Z650⟩,⟨(R Z828 u112 112),Z2364,(R (R Z4070 u48 48) u112 112),(R Z828 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u59 Z1345 59),(R (R Z2960 u123 123) u125 125),(R u65 Z225 65)⟩,⟨(R Z536 u43 43),(R (R Z1631 u31 31) u64 64),Z3496,(R Z536 u43 43)⟩,⟨Z670,(R u98 Z2154 98),(R (R Z3909 u48 48) u112 112),Z670⟩,⟨Z1038,(R u115 Z2525 115),(R (R Z4137 u48 48) u112 112),Z1038⟩⟩,⟨⟨(R u86 Z293 86),Z1395,(R u63 (R u59 Z3019 59) 63),(R u86 Z293 86)⟩,⟨Z565,(R u107 Z1790 107),Z3614,Z565⟩,⟨Z754,(R (R u107 Z2219 107) u123 123),Z3951,Z754⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R u115 Z2646 115) u123 123),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z343,(R (R Z1470 u31 31) u61 61),(R (R Z3200 u61 61) u64 64),Z343⟩,⟨Z615,Z1888,Z3741,Z615⟩,⟨Z789,(R (R Z2302 u47 47) u61 61),Z4022,Z789⟩,⟨Z1188,Z2755,Z1188,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1259 u17 17),(R (R Z2906 u104 104) u128 128),(R u65 Z126 65)⟩,⟨(R u65 Z447 65),(R u86 Z1534 86),Z3424,(R u65 Z447 65)⟩,⟨Z654,(R u40 Z2021 40),Z3868,Z654⟩,⟨(R (R Z941 u17 17) u51 51),(R Z2376 u112 112),Z4078,(R (R Z941 u17 17) u51 51)⟩⟩,⟨⟨(R u65 Z232 65),(R u59 Z1357 59),Z2965,(R u65 Z232 65)⟩,⟨Z544,(R (R Z1656 u95 95) u128 128),Z3540,Z544⟩,⟨Z718,(R u98 Z2161 98),Z3919,Z718⟩,⟨(R u86 Z1057 86),(R u115 Z2624 115),Z4158,(R u86 Z1057 86)⟩⟩,⟨⟨Z310,Z1411,Z3111,Z310⟩,⟨Z594,(R u98 Z1827 98),Z3619,Z594⟩,⟨(R Z773 u95 95),Z2223,Z3960,(R Z773 u95 95)⟩,⟨(R u86 Z1126 86),(R u115 Z2679 115),(R u86 Z1126 86),(R u86 Z1126 86)⟩⟩,⟨⟨Z348,Z1479,(R (R Z3224 u125 125) u128 128),Z348⟩,⟨Z622,(R Z1901 u97 97),Z3794,Z622⟩,⟨Z805,(R Z2323 u125 125),Z4038,Z805⟩,⟨Z1192,(R u86 Z2788 86),Z1192,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u86 Z1212 86),(R u86 Z2799 86),(R u65 Z24 65)⟩,⟨(R Z401 u104 104),(R (R Z1499 u95 95) u125 125),(R u127 Z3260 127),(R Z401 u104 104)⟩,⟨Z632,(R u98 Z1937 98),Z3809,Z632⟩,⟨Z814,Z2329,Z4055,Z814⟩⟩,⟨⟨Z172,(R (R Z1282 u81 81) u90 90),Z2912,Z172⟩,⟨Z486,Z1542,Z3464,Z486⟩,⟨Z660,(R u107 Z2102 107),Z3881,Z660⟩,⟨(R (R Z964 u81 81) u84 84),(R u127 Z2422 127),Z4112,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨Z249,Z1375,Z2994,Z249⟩,⟨(R u107 Z551 107),(R u98 Z1739 98),Z3575,(R u107 Z551 107)⟩,⟨Z723,(R u107 Z2203 107),Z3935,Z723⟩,⟨Z1069,(R u115 Z2633 115),Z4164,Z1069⟩⟩,⟨⟨Z331,Z1439,(R (R Z3120 u123 123) u128 128),Z331⟩,⟨Z606,(R u98 Z1841 98),Z3649,Z606⟩,⟨Z778,(R u107 Z2259 107),Z3971,Z778⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2724 u55 55) u61 61),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1222 86),(R u127 Z2841 127),Z88⟩,⟨(R Z405 u104 104),Z1506,Z3328,(R Z405 u104 104)⟩,⟨Z646,(R Z1955 u104 104),Z3829,Z646⟩,⟨(R Z825 u112 112),Z2361,Z4064,(R Z825 u112 112)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1297 18),Z2948,(R (R Z191 u66 66) u84 84)⟩,⟨Z512,(R (R Z1628 u31 31) u64 64),Z3489,Z512⟩,⟨Z667,(R u98 Z2145 98),Z3903,Z667⟩,⟨(R u18 Z984 18),(R u127 Z2428 127),Z4129,(R u18 Z984 18)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1392 u95 95) u123 123),(R (R Z3015 u90 90) u114 114),(R u86 Z287 86)⟩,⟨(R u107 Z557 107),(R u115 (R u107 Z1780 107) 115),Z3595,(R u107 Z557 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R u107 Z2214 107),Z3945,(R (R Z748 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R u115 Z2642 115) u123 123),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z335,(R (R Z1446 u84 84) u90 90),Z3197,Z335⟩,⟨Z612,Z1880,Z3735,Z612⟩,⟨Z783,(R (R Z2297 u47 47) u61 61),Z3979,Z783⟩,⟨(R Z1180 u95 95),(R Z2750 u125 125),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R u127 (R u115 Z2850 115) 127),(R u65 Z117 65)⟩,⟨(R u65 Z440 65),(R u86 Z1528 86),Z3339,(R u65 Z440 65)⟩,⟨Z651,(R Z2009 u104 104),Z3854,Z651⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2365,Z4074,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩⟩,⟨⟨(R u65 Z226 65),(R u59 Z1350 59),(R (R Z2961 u123 123) u125 125),(R u65 Z226 65)⟩,⟨Z541,Z1649,Z3500,Z541⟩,⟨Z701,(R u98 Z2157 98),Z3913,Z701⟩,⟨(R u86 Z1051 86),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4138 u48 48) u112 112),(R u86 Z1051 86)⟩⟩,⟨⟨Z300,Z1400,(R u63 (R u59 Z3025 59) 63),Z300⟩,⟨Z587,(R u115 (R u107 Z1792 107) 115),Z3615,Z587⟩,⟨Z757,(R (R u107 Z2220 107) u123 123),(R (R Z3952 u48 48) u112 112),Z757⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2647,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z344,(R (R Z1471 u31 31) u61 61),(R (R Z3201 u61 61) u64 64),Z344⟩,⟨Z616,Z1893,Z3756,Z616⟩,⟨Z791,Z2306,(R (R Z4025 u48 48) u112 112),Z791⟩,⟨Z1189,(R (R Z2778 u22 22) u50 50),Z1189,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1273,(R Z2907 u128 128),(R u65 Z127 65)⟩,⟨(R u65 Z449 65),(R u86 Z1535 86),Z3434,(R u65 Z449 65)⟩,⟨Z656,Z2064,Z3873,Z656⟩,⟨Z960,(R Z2377 u112 112),Z4104,Z960⟩⟩,⟨⟨(R u65 Z233 65),(R u59 Z1361 59),Z2971,(R u65 Z233 65)⟩,⟨(R u107 Z545 107),(R (R Z1657 u95 95) u128 128),Z3542,(R u107 Z545 107)⟩,⟨Z719,(R u98 Z2163 98),Z3923,Z719⟩,⟨(R u86 Z1058 86),(R u115 Z2626 115),Z4160,(R u86 Z1058 86)⟩⟩,⟨⟨Z320,Z1413,Z3112,Z320⟩,⟨Z597,(R u98 Z1828 98),Z3632,Z597⟩,⟨(R Z774 u95 95),(R u107 Z2252 107),Z3964,(R Z774 u95 95)⟩,⟨Z1129,(R u115 Z2681 115),Z1129,Z1129⟩⟩,⟨⟨Z349,Z1490,(R (R Z3225 u125 125) u128 128),Z349⟩,⟨Z624,(R Z1903 u97 97),Z3800,Z624⟩,⟨Z806,Z2324,(R (R Z4041 u48 48) u112 112),Z806⟩,⟨Z1200,(R u86 Z2789 86),Z1200,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1216,(R u127 Z2834 127),(R u65 Z25 65)⟩,⟨(R Z402 u104 104),Z1500,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z402 u104 104)⟩,⟨Z633,(R u98 Z1938 98),Z3813,Z633⟩,⟨Z815,Z2335,(R (R Z4056 u48 48) u112 112),Z815⟩⟩,⟨⟨Z176,(R (R Z1285 u81 81) u90 90),Z2921,Z176⟩,⟨Z498,(R u86 Z1546 86),Z3465,Z498⟩,⟨Z663,(R u107 Z2103 107),Z3897,Z663⟩,⟨(R u18 Z971 18),(R u127 Z2424 127),Z4113,(R u18 Z971 18)⟩⟩,⟨⟨Z275,Z1381,Z2997,Z275⟩,⟨(R u107 Z554 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3589,(R u107 Z554 107)⟩,⟨Z724,(R u107 Z2205 107),Z3936,Z724⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u115 Z2636 115),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z332,(R (R Z1441 u84 84) u90 90),(R Z3121 u123 123),Z332⟩,⟨Z607,Z1852,Z3684,Z607⟩,⟨Z779,Z2265,(R (R Z3972 u48 48) u112 112),Z779⟩,⟨Z1167,(R (R Z2726 u55 55) u61 61),Z1167,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u86 Z1223 86),(R u127 (R u115 Z2843 115) 127),(R u1 Z102 1)⟩,⟨(R u1 Z417 1),Z1510,Z3333,(R u1 Z417 1)⟩,⟨Z647,Z1958,Z3830,Z647⟩,⟨(R Z826 u112 112),Z2362,Z4067,(R Z826 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),Z2958,(R u1 Z211 1)⟩,⟨Z517,(R (R Z1629 u31 31) u64 64),Z3491,Z517⟩,⟨Z668,(R u98 Z2148 98),Z3906,Z668⟩,⟨(R u18 Z985 18),Z2488,Z4132,(R u18 Z985 18)⟩⟩,⟨⟨Z288,(R (R Z1393 u95 95) u123 123),(R (R Z3016 u90 90) u114 114),Z288⟩,⟨(R u107 Z558 107),(R u107 Z1781 107),Z3596,(R u107 Z558 107)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R u107 Z2217 107) u123 123),Z3946,(R (R Z749 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R u115 Z2644 115) u123 123),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z341,Z1447,(R (R Z3198 u61 61) u64 64),Z341⟩,⟨Z613,Z1882,Z3738,Z613⟩,⟨Z785,(R (R Z2299 u47 47) u61 61),Z3980,Z785⟩,⟨(R Z1181 u95 95),(R Z2752 u125 125),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1236,(R u127 Z2852 127),(R u65 Z118 65)⟩,⟨(R u65 Z443 65),Z1529,Z3341,(R u65 Z443 65)⟩,⟨Z652,(R u40 Z2014 40),Z3861,Z652⟩,⟨Z917,Z2374,Z4075,Z917⟩⟩,⟨⟨(R u65 Z227 65),(R u59 Z1351 59),(R Z2962 u123 123),(R u65 Z227 65)⟩,⟨(R u107 Z542 107),(R (R Z1654 u95 95) u128 128),Z3536,(R u107 Z542 107)⟩,⟨Z711,(R u98 Z2158 98),Z3914,Z711⟩,⟨(R u86 Z1052 86),(R u115 Z2621 115),(R (R Z4139 u48 48) u112 112),(R u86 Z1052 86)⟩⟩,⟨⟨Z308,Z1401,(R u63 (R u59 Z3031 59) 63),Z308⟩,⟨Z588,(R u40 (R u34 Z1800 34) 40),Z3617,Z588⟩,⟨Z759,(R (R u107 Z2221 107) u123 123),Z3956,Z759⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2671 u50 50) u51 51),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z345,(R (R Z1473 u31 31) u61 61),Z3220,Z345⟩,⟨Z618,Z1898,Z3763,Z618⟩,⟨Z794,Z2309,Z4030,Z794⟩,⟨Z1190,Z2781,Z1190,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1274,(R (R Z2909 u104 104) u128 128),(R u65 Z128 65)⟩,⟨(R u65 Z450 65),Z1536,Z3460,(R u65 Z450 65)⟩,⟨Z657,(R u107 Z2091 107),Z3874,Z657⟩,⟨(R u115 Z961 115),(R Z2378 u112 112),(R (R Z4105 u48 48) u112 112),(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1362 u31 31),Z2984,(R u65 Z237 65)⟩,⟨(R u107 Z547 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3543,(R u107 Z547 107)⟩,⟨Z720,(R u107 Z2197 107),Z3925,Z720⟩,⟨(R u86 Z1059 86),(R u115 Z2627 115),Z4161,(R u86 Z1059 86)⟩⟩,⟨⟨Z328,Z1426,Z3117,Z328⟩,⟨Z603,(R u98 Z1829 98),Z3633,Z603⟩,⟨(R Z775 u95 95),(R u107 Z2253 107),Z3965,(R Z775 u95 95)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2699 u84 84) u114 114),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z352,(R (R Z1495 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),Z352⟩,⟨Z628,(R Z1904 u97 97),Z3801,Z628⟩,⟨Z808,(R Z2325 u125 125),Z4046,Z808⟩,⟨Z1202,Z2793,Z1202,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
