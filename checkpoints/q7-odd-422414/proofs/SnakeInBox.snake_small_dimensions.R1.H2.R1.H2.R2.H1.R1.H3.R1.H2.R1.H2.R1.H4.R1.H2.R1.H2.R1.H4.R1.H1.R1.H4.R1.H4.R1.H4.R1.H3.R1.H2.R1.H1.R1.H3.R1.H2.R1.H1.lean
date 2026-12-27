import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (lf 12282355879) (lf 5973286921) (lf 129758144315562)) (node (node (lf 95117487743115) (lf 15369224222) (lf 95117487743115) (lf 95117487743115)) (lf 792729753094504590) (lf 62128917192783) (lf 9150688575524852891828)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 16443154611) (lf 53332287332377) (lf 3490077)) (node (node (lf 157232243359758) (lf 16241279062) (lf 157232243359758) (lf 157232243359758)) (lf 106115557187741) (lf 1843359) (lf 3277139))) (node (node (node (lf 1543626759) (lf 95667712540696) (lf 1543626759) (lf 1543626759)) (lf 1908905) (lf 99740291179273090748661770) (lf 139104396091597)) (node (node (lf 96216999387275) (lf 13825064995) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446953) (lf 132505178546321) (lf 16712114393)) (node (node (lf 48929945346069) (lf 13087801408) (lf 48929945346069) (lf 48929945346069)) (lf 16711606453) (lf 12765561280206010400794) (lf 3326247)) (node (node (lf 15100797073) (lf 138553498501216) (lf 15100797073) (lf 15100797073)) (lf 1581121) (lf 1843409) (lf 3309923))) (node (node (node (lf 13745036271623) (lf 138548666662936) (lf 13745036271623) (lf 13745036271623)) (lf 102816082649227) (lf 7315628109) (lf 132506990739664)) (node (node (lf 10035389090457605750792) (lf 16912449571) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030800529) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 14630469699) (lf 50031738724379) (lf 50031738724379)) (lf 1116998272919339160) (lf 53332555817037) (lf 3391803)) (node (node (lf 1008911880251703440) (lf 136355683172466) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1728707) (lf 15637995687) (lf 3457393))) (node (node (node (lf 2885902347) (lf 131951865233436) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 1504246261309030414) (lf 134156727763122)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (lf 102816619585683) (lf 5973401683) (lf 3178765)) (node (node (lf 120409073868947) (lf 13825130574) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 121510733455517) (lf 3260741)) (node (lf 1482921) (lf 1630279) (lf 136905372803273) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 13490512009) (lf 68727060930667)) (node (node (lf 25840603766799) (lf 136350046027806) (lf 25840603766799) (lf 25840603766799)) (lf 96768768655502) (lf 53331750395921) (lf 991319)) (node (node (lf 47830836371475) (lf 113262180548666) (lf 47830836371475) (lf 47830836371475)) (lf 16443220149) (lf 136904298930389) (lf 3440927)) (node (node (lf 1302683) (lf 14630559834) (lf 1302683) (lf 1302683)) (lf 103916399599773) (lf 123159933730974) (lf 3473755))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 129206375243915) (lf 9298240007368016167116)) (node (node (lf 96217938927759) (lf 14630469667) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849709) (lf 50033618231379) (lf 1711436585663037532)) (node (node (lf 10268893321) (lf 123158187999296) (lf 10268893321) (lf 10268893321)) (lf 12282306713) (lf 14832853203) (lf 3359023)) (node (node (lf 15100780697) (lf 16242221170) (lf 15100780697) (lf 15100780697)) (lf 175926223011888) (lf 13060808269526108487714) (lf 3309929))) (node (node (node (lf 9740205152083120300038) (lf 100066027552796) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 6862972516324592599178) (lf 14832738507) (lf 132506722107568)) (node (node (lf 7674638247921714299016) (lf 105564793733166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 5973385237) (lf 3227907)) (node (node (lf 50029859659787) (lf 1597541) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272303001642) (lf 51133398294557) (lf 3277117)) (node (lf 417827) (lf 696397) (lf 15570878630) (lf 3277173))) (node (node (node (lf 13624254603) (lf 10603487262) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 114912858267791) (lf 68727597867061)) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 5839151127) (lf 3244303)) (node (node (lf 1286173) (lf 15369617486) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 139103322218709) (lf 3342663)) (node (lf 1876149) (lf 113812943986823) (lf 1925227) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 131951059927056) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 14564270217) (lf 110016824868412175078228012)) (node (node (lf 43432789794827) (lf 12214255651) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688749) (lf 101553901283135817486237712) (lf 712759)) (node (node (lf 84023517546404981246148614) (lf 12483076154) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3691307031) (lf 136903761928345) (lf 3178789)) (node (node (lf 10671579279) (lf 133055537627226) (lf 10671579279) (lf 10671579279)) (lf 139101174472885) (lf 193520556802136) (lf 3318163))) (node (node (node (lf 10134610055) (lf 119856968712216) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 8043708269824413548682) (lf 1974385)) (node (node (lf 96217938911367) (lf 1876131) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783057) (lf 133605361361107) (lf 139104664527069)) (node (node (lf 1777817) (lf 131954281152576) (lf 1777817) (lf 1777817)) (lf 16711590041) (lf 121510733439131) (lf 3522863)) (node (node (lf 12953264273) (lf 16913309820) (lf 12953264273) (lf 12953264273)) (lf 1581233) (lf 860261) (lf 3457387))) (node (node (node (lf 900812294652559497) (lf 13087506460) (lf 900812294652559497) (lf 900812294652559497)) (lf 7315234859) (lf 15906513101) (lf 7718330419)) (node (node (lf 3422740499) (lf 11677646894) (lf 3422740499) (lf 3422740499)) (lf 32439284441139) (lf 14832804051) (lf 3350935)) (node (node (lf 102814874558611) (lf 16107044931) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648939) (lf 53332555767837) (lf 3440961)) (node (lf 1466531) (lf 1745091) (lf 66528037642281) (lf 3277175))) (node (node (node (lf 11476885643) (lf 102265185058846) (lf 11476885643) (lf 11476885643)) (lf 11142049619144025096206) (lf 13893165199) (lf 136905641320629)) (node (node (lf 86321931657363) (lf 119858981978166) (lf 86321931657363) (lf 86321931657363)) (lf 4094074931) (lf 53332287348821) (lf 3277079)) (node (node (lf 10478164998020038557708) (lf 136353267253326) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 68723570860061) (lf 139103322218653) (lf 3342667)) (node (lf 30239724199943) (lf 1646665) (lf 1630362445917274154) (lf 86871082516496)))) (node (node (node (node (lf 873787397950750854) (lf 85772107743256) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637749927) (lf 50033081294923) (lf 132507057873069)) (node (node (lf 43433863536647) (lf 12885426211) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446959) (lf 132505178595473) (lf 8121032793)) (node (node (lf 100615985488019) (lf 133053390143546) (lf 100615985488019) (lf 100615985488019)) (lf 12282290327) (lf 1117015867454455960) (lf 3326245)) (node (node (lf 15100797085) (lf 128657893703776) (lf 15100797085) (lf 15100797085)) (lf 139100905971869) (lf 15101305041) (lf 3473761))) (node (node (node (lf 13355901063) (lf 128653061865496) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 7315497035) (lf 1657386792527724592)) (node (node (lf 7600842271574581174410) (lf 16241279011) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 132504104607917) (lf 1089990970752647314) (lf 139104597410012)) (node (node (lf 32437673631771) (lf 13825065027) (lf 32437673631771) (lf 32437673631771)) (lf 864791196094234776) (lf 14698504347) (lf 3359031)) (node (node (lf 864778000343957648) (lf 138554169589866) (lf 864778000343957648) (lf 864778000343957648)) (lf 680003) (lf 1908965) (lf 3309933))) (node (node (node (lf 5033271307) (lf 123155772080156) (lf 5033271307) (lf 5033271307)) (lf 11879686315) (lf 1695823) (lf 134706483585203)) (node (node (lf 5570453523) (lf 15369355310) (lf 5570453523) (lf 5570453523)) (lf 102816619602099) (lf 16443449557) (lf 3547567)) (node (node (lf 120409073885339) (lf 16643981379) (lf 120409073885339) (lf 120409073885339)) (lf 103366643826858) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 10773348927599370633250) (lf 1745101) (lf 16175145161) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 113260301500446) (lf 42333143965709) (lf 42333143965709)) (lf 1360112928808026126) (lf 62127843434573) (lf 139104933028053)) (node (node (lf 17044108140563) (lf 128655075131446) (lf 17044108140563) (lf 17044108140563)) (lf 7852171285) (lf 53332287348761) (lf 3244315)) (node (node (lf 8117414155484147122316) (lf 827478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311901) (lf 9298167940976811344028) (lf 3490127)) (node (lf 11745435815) (lf 5973352521) (lf 130307900137643) (lf 100065222246416))))) (node (node (node (node (node (lf 548871) (lf 113259361976336) (lf 548871) (lf 548871)) (lf 11745419399) (lf 14027399367) (lf 1062978719843958954)) (node (node (lf 95118293082253) (lf 128653464518686) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 53331750412305) (lf 9298262528114529304756)) (node (node (lf 47830433718279) (lf 105565599039546) (lf 47830433718279) (lf 47830433718279)) (lf 1548469) (lf 66526963769417) (lf 3522845)) (node (node (lf 157232243326990) (lf 16643981398) (lf 157232243326990) (lf 157232243326990)) (lf 139101174472891) (lf 1794255) (lf 3539287))) (node (node (node (lf 2617368583) (lf 100065759117336) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 99740291233316286277107722) (lf 139104396091565)) (node (node (lf 113809185431691) (lf 13825761358) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446929) (lf 132506252353681) (lf 136905574121688)) (node (node (lf 1261056275853262868) (lf 113262583201856) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 12953510057) (lf 1558296054712647706) (lf 3309867)) (node (node (lf 15101075615) (lf 16107044965) (lf 15101075615) (lf 15101075615)) (lf 175926223011888) (lf 15101305049) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 86871887822876) (lf 22541666230281) (lf 22541666230281)) (lf 129205167055019) (lf 6241755149) (lf 132506990739632)) (node (node (lf 14026940559) (lf 16912769148) (lf 14026940559) (lf 14026940559)) (lf 132504104607889) (lf 5704933397) (lf 3162371)) (node (node (lf 32437673615379) (lf 14631329882) (lf 32437673615379) (lf 32437673615379)) (lf 1116998272785121432) (lf 68725987057755) (lf 3473723)) (node (node (lf 1008911880117485712) (lf 138554706460786) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 1859779) (lf 15571108038) (lf 3482023))) (node (node (node (lf 5033385995) (lf 133051376877596) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 1504245711217672206) (lf 133605831098546)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (lf 133603213631667) (lf 5973401671) (lf 3244301)) (node (node (lf 120409073868939) (lf 119860592590926) (lf 120409073868939) (lf 120409073868939)) (lf 35738222026805) (lf 139103053766861) (lf 3293509)) (node (lf 1876137) (lf 12027628456416746422278) (lf 136905372803241) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 9664503824) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 14564335817) (lf 62129722712141)) (node (node (lf 43432789811215) (lf 138549069316126) (lf 43432789811215) (lf 43432789811215)) (lf 96218677297294) (lf 62128917192777) (lf 991287)) (node (node (lf 30238650327047) (lf 12482953274) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 136903762026649) (lf 3473695)) (node (node (lf 1302679) (lf 15369715802) (lf 1302679) (lf 1302679)) (lf 139100906021037) (lf 1843297) (lf 3490139))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 129207314800843) (lf 8855504637150434525356)) (node (node (lf 113811198713999) (lf 14631067738) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783081) (lf 63228026216531) (lf 1711436585663037500)) (node (node (lf 1253527) (lf 12885729344) (lf 1253527) (lf 1253527)) (lf 16711606441) (lf 14832853195) (lf 3408175)) (node (node (lf 12953297041) (lf 16643981413) (lf 12953297041) (lf 12953297041)) (lf 21475369008) (lf 16309379299) (lf 3342697))) (node (node (node (lf 9740205152083657170950) (lf 102265050841116) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8633859947400709554314) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497287824) (lf 6241820693) (lf 3260675)) (node (node (lf 50031738740763) (lf 1876163) (lf 50031738740763) (lf 50031738740763)) (lf 1414163272303001626) (lf 51133398229021) (lf 3350935)) (node (lf 811043) (lf 11953940565911115726914) (lf 15168225446) (lf 3309941))) (node (node (node (lf 10403045515) (lf 10940039198) (lf 10403045515) (lf 10403045515)) (lf 8707709976289488486540) (lf 13893198023) (lf 112434528969722038816768052)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 8929043885775664726162) (lf 5839052823) (lf 3457297)) (node (node (lf 10478164980977407000588) (lf 128656685744206) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 33539064504349) (lf 123709890928797) (lf 3162443)) (node (lf 1026919682631073954) (lf 13490512007) (lf 59930564976683) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 133050571571216) (lf 1597579) (lf 1597579)) (lf 7046766601) (lf 15638012041) (lf 110016824881924623227781164)) (node (node (lf 43433863536651) (lf 12215148598) (lf 43433863536651) (lf 43433863536651)) (lf 35737416622121) (lf 132505178595533) (lf 1684412238985347126)) (node (node (lf 100615582834835) (lf 15369453626) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 1117015867454554312) (lf 3195173)) (node (node (lf 10671595673) (lf 136354072559706) (lf 10671595673) (lf 10671595673)) (lf 106115557073053) (lf 193520556802128) (lf 3375457))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 8634058123378647646346) (lf 62129722499121)) (node (node (lf 113811198697607) (lf 15704809578) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607919) (lf 133604958691475) (lf 139104664527037)) (node (node (lf 1269787) (lf 133053792796736) (lf 1269787) (lf 1269787)) (lf 16711688361) (lf 121510733373595) (lf 3162419)) (node (node (lf 15100747921) (lf 131957099724906) (lf 15100747921) (lf 15100747921)) (lf 1597507) (lf 893029) (lf 3506539))) (node (node (node (lf 1138699) (lf 113260167282716) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 15906611405) (lf 7718199347)) (node (node (lf 5570224147) (lf 119858445107246) (lf 5570224147) (lf 5570224147)) (lf 32439284424723) (lf 16443416787) (lf 3449251)) (node (node (lf 120407060603027) (lf 16107724912) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648923) (lf 68725987057741) (lf 3473729)) (node (lf 1859747) (lf 1679561) (lf 13282160193960214593576) (lf 3309943))) (node (node (node (lf 13624369291) (lf 105563719991326) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 936862535504150670) (lf 139104664576213)) (node (node (lf 810733705035423890) (lf 123157516910646) (lf 810733705035423890) (lf 810733705035423890)) (lf 7852171315) (lf 48934106603545) (lf 3375385)) (node (node (lf 12684861595) (lf 138552290541646) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 139103053717661) (lf 3359055)) (node (lf 10846928731713944436742) (lf 5973286983) (lf 1630361895557480490) (lf 9663963152)))) (node (node (node (node (lf 1105927) (lf 86871619387416) (lf 1105927) (lf 1105927)) (lf 1450153) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 43433863667727) (lf 12886237248) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688721) (lf 132506252353741) (lf 1693419988130267224)) (node (node (lf 100615985488007) (lf 136351925076026) (lf 100615985488007) (lf 100615985488007)) (lf 100617260679318) (lf 1794139) (lf 3162407)) (node (node (lf 10671562897) (lf 131956428636256) (lf 10671562897) (lf 10671562897)) (lf 139100905906333) (lf 1843421) (lf 3490145))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 6241787981) (lf 1657386792259289136)) (node (node (lf 7600842271574581174406) (lf 16241680498) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132503030833297) (lf 1744981) (lf 139104597409980)) (node (node (lf 50029859676187) (lf 13826023502) (lf 50029859676187) (lf 50029859676187)) (lf 1116998272919437480) (lf 990912328639266970) (lf 3424567)) (node (node (lf 1008893188419813520) (lf 133057014022256) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 811075) (lf 1941733) (lf 3342701))) (node (node (node (lf 1812062219) (lf 10469810204) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 44535523139599) (lf 133605898215603)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 133602945179827) (lf 16443482325) (lf 3383707)) (node (node (lf 102815008776339) (lf 16644595832) (lf 102815008776339) (lf 102815008776339)) (lf 103366643826842) (lf 105181121531399715324264476) (lf 3178821)) (node (lf 1417379) (lf 1876173) (lf 16175145129) (lf 3539321))) (node (node (node (lf 9887797121270329483274) (lf 10603905054) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524510375) (lf 53331750412361) (lf 139104933028021)) (node (node (lf 47830433718291) (lf 131953610063926) (lf 47830433718291) (lf 47830433718291)) (lf 1482931) (lf 48934106505241) (lf 3277083)) (node (node (lf 1302559) (lf 1876054) (lf 1302559) (lf 1302559)) (lf 95509714830349899516968988) (lf 9298167940976811278492) (lf 3539279)) (node (lf 12282306727) (lf 7047094345) (lf 129207851638955) (lf 102264245534736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664380944) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12282290311) (lf 14564270279) (lf 129207784521898)) (node (node (lf 918828891648401546) (lf 131951999451166) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 62127843434513) (lf 9298276040562678857908)) (node (node (lf 47832447000599) (lf 12482797626) (lf 47832447000599) (lf 47832447000599)) (lf 1482901) (lf 53332287234073) (lf 3359007)) (node (node (lf 1288046537603203086) (lf 16912449622) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 103916399665309) (lf 1794207) (lf 3359067))) (node (node (node (lf 4764852231) (lf 102264782405656) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 129206509478091) (lf 132507057627309)) (node (node (lf 96216999387271) (lf 704547) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783085) (lf 8265082710607389065360) (lf 2072701)) (node (node (lf 1261056275853262856) (lf 12885606464) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 12953510041) (lf 1558296054712582170) (lf 3326251)) (node (node (lf 10537345169) (lf 16108003440) (lf 10537345169) (lf 10537345169)) (lf 175926223011888) (lf 15101305041) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 10469269532) (lf 40133852274697) (lf 40133852274697)) (lf 129204361715851) (lf 7315496973) (lf 1085497268139327664)) (node (node (lf 114910844559503) (lf 100067235512366) (lf 114910844559503) (lf 114910844559503)) (lf 7084346957107568115856) (lf 6241853525) (lf 3187075)) (node (node (lf 50029859659795) (lf 15033172035) (lf 50029859659795) (lf 50029859659795)) (lf 1531963) (lf 53332555816989) (lf 3506491)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 630857) (lf 15571108006) (lf 3506545))) (node (node (node (lf 5033517067) (lf 136349911810076) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 14027448523) (lf 2007157)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 133602945163411) (lf 5973401623) (lf 3326221)) (node (node (lf 8043492070650799079562) (lf 123159127523406) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 35738222026797) (lf 121510733389981) (lf 3342661)) (node (lf 1482925) (lf 12027664485213765386246) (lf 132506789159081) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 15369109520) (lf 1597575) (lf 1597575)) (lf 7046766631) (lf 15638077641) (lf 68726792478765)) (node (node (lf 43433863553039) (lf 11677319203) (lf 43433863553039) (lf 43433863553039)) (lf 1450033) (lf 53331750363153) (lf 942167)) (node (node (lf 47830836371463) (lf 119859250413626) (lf 47830836371463) (lf 47830836371463)) (lf 3691405351) (lf 136904298930377) (lf 3490079)) (node (node (lf 1302671) (lf 128657491050586) (lf 1302671) (lf 1302671)) (lf 139100906021021) (lf 53332555800657) (lf 3539291))) (node (node (node (lf 11208302727) (lf 113259898847256) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 129206509461643) (lf 9298226494919463764140)) (node (node (lf 96217938911371) (lf 15033720928) (lf 96217938911371) (lf 96217938911371)) (lf 97318524493969) (lf 50033618214931) (lf 1711436585662906428)) (node (node (lf 1253525) (lf 15369502784) (lf 1253525) (lf 1253525)) (lf 16711606425) (lf 14832853147) (lf 3457327)) (node (node (lf 15100780689) (lf 16644874360) (lf 15100780689) (lf 15100780689)) (lf 12953559217) (lf 8929278099347788546210) (lf 3359083))) (node (node (node (lf 84122371432583) (lf 105563585773596) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 13758980237) (lf 1990771)) (node (node (lf 1812111379) (lf 13087653934) (lf 1812111379) (lf 1812111379)) (lf 8855301943827363070096) (lf 7852433429) (lf 3293443)) (node (node (lf 85232590957988797898440714) (lf 15704342595) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272302936090) (lf 68725718605853) (lf 3375425)) (node (lf 1368227) (lf 1646787) (lf 1908841) (lf 3342709))) (node (node (node (lf 11476787339) (lf 95668115193886) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 113813078204559) (lf 139104933028083)) (node (node (lf 29139004497941) (lf 113261912113206) (lf 29139004497941) (lf 29139004497941)) (lf 8929061900174174208146) (lf 12617969311018801217558) (lf 3522833)) (node (node (lf 10478164998020038606868) (lf 131955220676686) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723570860085) (lf 139103322218701) (lf 3244363)) (node (lf 1368103) (lf 13893165191) (lf 1630362445917470794) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 136349106503696) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 8560262142083443769480) (lf 139104396091627)) (node (node (lf 25840603750407) (lf 12482723875) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688745) (lf 132505178595529) (lf 2039929)) (node (node (lf 100615985504407) (lf 128655343566906) (lf 100615985504407) (lf 100615985504407)) (lf 12282388647) (lf 1008925627771322520) (lf 3260709)) (node (node (lf 10671595665) (lf 138553095848026) (lf 10671595665) (lf 10671595665)) (lf 139101174472877) (lf 193520556769360) (lf 3408225))) (node (node (node (lf 13355835527) (lf 10201374744) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 5436448843) (lf 1657386792527921232)) (node (node (lf 113811198828687) (lf 16107044899) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 17044376608787) (lf 136352327729216) (lf 17044376608787) (lf 17044376608787)) (lf 16711688345) (lf 14698569931) (lf 3309875)) (node (node (lf 15101075609) (lf 133056611369066) (lf 15101075609) (lf 15101075609)) (lf 581699) (lf 958565) (lf 3539307))) (node (node (node (lf 1006739467) (lf 10469687324) (lf 1006739467) (lf 1006739467)) (lf 7315234829) (lf 14832738445) (lf 134706483716307)) (node (node (lf 3422773267) (lf 123156980039726) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 14295916693) (lf 3482023)) (node (node (lf 102814874558603) (lf 16241279043) (lf 102814874558603) (lf 102814874558603)) (lf 102816351084699) (lf 53332555702301) (lf 3506497)) (node (lf 368681) (lf 1745097) (lf 13282196222757233557544) (lf 3342711))) (node (node (node (lf 13624500363) (lf 10603749406) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 1712209) (lf 139104664576181)) (node (node (lf 954862087250813074) (lf 12214640694) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094074901) (lf 53332287348809) (lf 3424537)) (node (node (lf 14832345243) (lf 14630469718) (lf 14832345243) (lf 14832345243)) (lf 68723839311925) (lf 139103053652125) (lf 3408207)) (node (lf 100617059377319) (lf 7047028807) (lf 130307900334283) (lf 10939924496)))) (node (node (node (node (lf 1006706695) (lf 10200834072) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 58829174300683) (lf 139104127639725)) (node (node (lf 81605370651179753903570950) (lf 1335363) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 62126769446957) (lf 132505178579089) (lf 136905641238745)) (node (node (lf 711652314142883974) (lf 138550948364346) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953510069) (lf 50033349713947) (lf 3211559)) (node (node (lf 12953313433) (lf 133055940280416) (lf 12953313433) (lf 12953313433)) (lf 7084401006900703232156) (lf 15101272273) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 133051108442136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 7315529805) (lf 132507057856721)) (node (node (lf 1187857) (lf 16643981347) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 5973385299) (lf 139104597278908)) (node (node (lf 32437539397651) (lf 704579) (lf 32437539397651) (lf 32437539397651)) (lf 1116998272919437464) (lf 1810525) (lf 3522871)) (node (node (lf 1008911880251736216) (lf 136355548954736) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 1630403) (lf 2007269) (lf 3285391))) (node (node (node (lf 2885804043) (lf 15369207836) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 1504246261309063238) (lf 134156727894226)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 16443416725) (lf 3178761)) (node (node (lf 102815008776331) (lf 16912449603) (lf 102815008776331) (lf 102815008776331)) (lf 103366643761306) (lf 139103322218715) (lf 3195205)) (node (lf 1482915) (lf 1876181) (lf 16712016073) (lf 3187075))) (node (node (node (lf 9887797121271134789642) (lf 119857371365406) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 97318524477583) (lf 62127843434569) (lf 139104664330421)) (node (node (lf 17044108140551) (lf 133053121708086) (lf 17044108140551) (lf 17044108140551)) (lf 12685058227) (lf 66526426882073) (lf 3375389)) (node (node (lf 17044242358287) (lf 15704342614) (lf 17044242358287) (lf 17044242358287)) (lf 106115557187765) (lf 1843419) (lf 3211601)) (node (lf 11342766215) (lf 5436416009) (lf 129758144512202) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 15638012103) (lf 1941613)) (node (node (lf 1171471) (lf 133051511095326) (lf 1171471) (lf 1171471)) (lf 96768768688270) (lf 62128917192781) (lf 991347)) (node (node (lf 30238650327059) (lf 13087752250) (lf 30238650327059) (lf 30238650327059)) (lf 2007221) (lf 66526963769369) (lf 3408159)) (node (node (lf 10671579279) (lf 123159932829786) (lf 10671579279) (lf 10671579279)) (lf 139100906021045) (lf 1695903) (lf 3391835))) (node (node (node (lf 2617434119) (lf 105563317338136) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 129207314784459) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 1335382) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 1728595) (lf 68726792364093)) (node (node (lf 1261056275853246472) (lf 119859653066816) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 16711688375) (lf 1558295504352788506) (lf 3375405)) (node (node (lf 12953297049) (lf 16241279077) (lf 12953297049) (lf 12953297049)) (lf 21475369020) (lf 1859683) (lf 3211625))) (node (node (node (lf 40134926082057) (lf 95667980976156) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022219) (lf 14027432139) (lf 132506990543024)) (node (node (lf 11879456909) (lf 102266258800686) (lf 11879456909) (lf 11879456909)) (lf 8855301943827497320616) (lf 7852466261) (lf 3195139)) (node (node (lf 32437673615371) (lf 15033983072) (lf 32437673615371) (lf 32437673615371)) (lf 33539064422427) (lf 68725718605909) (lf 3522875)) (node (lf 352291) (lf 696393) (lf 127558517047462) (lf 3539313))) (node (node (node (lf 9597722763) (lf 138548935098396) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 14027448519) (lf 68727329415221)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 5839151175) (lf 3211535)) (node (node (lf 8043618172539877081226) (lf 13825253454) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738222026781) (lf 139103053766813) (lf 3211591)) (node (lf 1876141) (lf 13893181639) (lf 9150666052578913616040) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 128652524994576) (lf 1204363) (lf 1204363)) (lf 3288670217) (lf 15638143177) (lf 68727060930637)) (node (node (lf 25840603750411) (lf 11678277678) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622125) (lf 62128917192721) (lf 942135)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 3691405335) (lf 136904298930329) (lf 3522847)) (node (node (lf 10671579287) (lf 131956025983066) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 1585320401323098192) (lf 3244381))) (node (node (node (lf 13355786375) (lf 10201251864) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 129207314768011) (lf 9298240007367613317292)) (node (node (lf 113811198697611) (lf 1335397) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849705) (lf 102158438002440724053245970) (lf 1711436585126035516)) (node (node (lf 1253513) (lf 128655746220096) (lf 1253513) (lf 1253513)) (lf 16711688373) (lf 121510733439179) (lf 3506479)) (node (node (lf 15101075613) (lf 16912449637) (lf 15101075613) (lf 15101075613)) (lf 1581245) (lf 827491) (lf 3391851))) (node (node (node (lf 900812294652502150) (lf 10469531676) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 14832771277) (lf 64329148424243)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 14564368595) (lf 3326211)) (node (node (lf 102815008792731) (lf 15705071722) (lf 102815008792731) (lf 102815008792731)) (lf 1414162721943142426) (lf 68725987057749) (lf 3408193)) (node (lf 1400995) (lf 1679555) (lf 66528037642313) (lf 3252619))) (node (node (node (lf 13624270987) (lf 100066161770526) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 13893197967) (lf 136905641320661)) (node (node (lf 10182981059645553156114) (lf 12214517814) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 1777753) (lf 3178773)) (node (node (lf 10478164998020038606860) (lf 133054732320846) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570860077) (lf 123709890863261) (lf 3293515)) (node (lf 30239724216359) (lf 927851487757353094) (lf 1630362445917470762) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 1384615) (lf 1663051) (lf 132507057873101)) (node (node (lf 43432789794823) (lf 12483584058) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622097) (lf 132506252353743) (lf 8121131097)) (node (node (lf 100615582834823) (lf 131953878499386) (lf 100615582834823) (lf 100615582834823)) (lf 12282388631) (lf 1117015867454554264) (lf 3309861)) (node (node (lf 12953313437) (lf 15369764960) (lf 12953313437) (lf 12953313437)) (lf 139101174472861) (lf 15101305049) (lf 3440993))) (node (node (node (lf 11208417415) (lf 15369175064) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 6241755211) (lf 1657386792527921200)) (node (node (lf 7600770206283894702214) (lf 16107462768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 106114751766673) (lf 981901281160872082) (lf 139104127525053)) (node (node (lf 17044376608779) (lf 138551351017536) (lf 17044376608779) (lf 17044376608779)) (lf 16711491737) (lf 14698569883) (lf 3326259)) (node (node (lf 15101075601) (lf 136355146301546) (lf 15101075601) (lf 15101075601)) (lf 614467) (lf 1876195) (lf 3244397))) (node (node (node (lf 2885787659) (lf 119857237147676) (lf 2885787659) (lf 2885787659)) (lf 90673421238059478307651596) (lf 15906480269) (lf 134706483716275)) (node (node (lf 5570256915) (lf 11677769774) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 14832836821) (lf 3514795)) (node (node (lf 120407060603019) (lf 16241942642) (lf 120407060603019) (lf 120407060603019)) (lf 846779546229620890) (lf 68725987057693) (lf 3522881)) (node (lf 434217) (lf 1876169) (lf 16712081641) (lf 3424633))) (node (node (node (lf 1155085) (lf 13087522846) (lf 1155085) (lf 1155085)) (lf 1360113478899384334) (lf 53331750412365) (lf 134706483601589)) (node (node (lf 1237015) (lf 15369420854) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 66526963769431) (lf 3522841)) (node (node (lf 14832607389) (lf 15033172054) (lf 14832607389) (lf 14832607389)) (lf 68723839311917) (lf 8265136760400524181660) (lf 3457359)) (node (lf 96218610196615) (lf 4899528713) (lf 130307900334251) (lf 95667175669776)))) (node (node (node (node (lf 4764803079) (lf 10939990040) (lf 4764803079) (lf 4764803079)) (lf 1384585) (lf 99739700883462732043010058) (lf 130307900154029)) (node (node (lf 81605370723237347941498886) (lf 1597603) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416572945) (lf 132506252353737) (lf 16712114409)) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (lf 12282405017) (lf 1558296054712647754) (lf 3309863)) (node (node (lf 12953313425) (lf 136354475212896) (lf 12953313425) (lf 12953313425)) (lf 9298023808193998979228) (lf 1843417) (lf 3539297))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (lf 129204227498123) (lf 5436448781) (lf 132507057856689)) (node (node (lf 10035389073414974177288) (lf 16644333688) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 132504104607913) (lf 6241820755) (lf 139104060407996)) (node (node (lf 32437539397643) (lf 1597526) (lf 32437539397643) (lf 32437539397643)) (lf 1116992775226982552) (lf 53332555817045) (lf 3359035)) (node (node (lf 1008911880251736208) (lf 138554572243056) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 1663171) (lf 15638225063) (lf 3375473))) (node (node (node (lf 5033287691) (lf 128653330300956) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 1504246261309063182) (lf 134156727894194)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 133602810945683) (lf 9003002018649834406036) (lf 3326217)) (node (node (lf 120409073901723) (lf 16913031292) (lf 120409073901723) (lf 120409073901723)) (lf 102816283967642) (lf 139103053766869) (lf 3227973)) (node (lf 1417385) (lf 1026937276964864194) (lf 16712016041) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 123155906297886) (lf 86321394720907) (lf 86321394720907)) (lf 96218744414351) (lf 44535523123217) (lf 9298276040563618513076)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 12148170901) (lf 66526963769429) (lf 3391773)) (node (node (lf 157232243359766) (lf 16107044950) (lf 157232243359766) (lf 157232243359766)) (lf 106115557187757) (lf 1843407) (lf 3162451)) (node (lf 100617059360903) (lf 7047159881) (lf 129758144512170) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23224e3c5b30c21 0x1ff24e4c29b0546 0x27264e487f70532 0x25c44e5c48108b9) (w 0xf7a4e6c9bd133e 0x1fac38249cf8816 0x5fc4e9c74d13a3 0x275e3f5874c93ab)) (q (w 0x26f44cd85071075 0x276e0a5817e93b3 0x27764c988891236 0x1d5a4efc0df06b5) (w 0x278e1d589e18db2 0x1c341d586d70ea9 0x279e099835a93cb 0x170a3ebc7d90fad))) (q (q (w 0x1fac39449e98b56 0x27b64e8879293d7 0x27c62ca89ef8306 0x1cfa4f9c9ed0b29) (w 0x1e4438b473f8fd6 0x27d61e581d90ec6 0x5fa4fbc2170635 0x275c39449f993e6)) (q (w 0x27f60c9887a93f7 0x27fe1df83c30bf9 0x1efa500c2190bcd 0x16ac2fe4a038fd6) (w 0x1c3e36c870e940b 0x18443af87cf0f6d 0x90c14546118796 0x281e112835c8f6f)))) (q (q (q (w 0x1ca40c082750266 0x1efa504c6db0e0a 0x4cc1ae4a0b93d6 0x283e14c83aa941b) (w 0x284639687c30e15 0x26f2509c36710c1 0x1a244cf4a158d12 0x28660f6831a942f)) (q (w 0x165250dc5ab0bfd 0x1a2449a4a1d891e 0x28860a58180943f 0x288e470868911a1) (w 0x2896344869111fd 0x28944c1868b11dd 0x28a61168274944f 0x2152515c86d10e2))) (q (q (w 0x25d441785450326 0x16542c984f70a0e 0x28be3a683aa945b 0x28c60e882e70031) (w 0xb5c38887dd0e65 0xda41d2473383b2 0x28d618386849467 0x28de14a85d10c6d)) (q (w 0x279a51cca110301 0xe9c0c08a3b86c2 0x1b6c36a874d0e16 0x60a394c7290e5a) (w 0xbec1744a3d81fe 0x96c12f86ba947f 0x290e39f874c9483 0xda4522c3a70692))))) (q (q (q (q (w 0x292630a8640948f 0x292e36a872d04ed 0x175c526c2010b89 0x29463368660949f) (w 0xea4529c9d30305 0x24dc1c0891c94ab 0xe5c1c6890294af 0x1c140c14a5794ae)) (q (w 0x1f943ca47058db6 0x296e2c98a598fc6 0x6252ec5e10d45 0x1f8252fc93f114e) (w 0x1e743cd4a618db6 0x164c532c75514c7 0x1dda534c3a914cf 0x1e743bc47778f86))) (q (q (w 0x1cea535c72f0ef3 0x27b42c946d38da6 0x1f8c3f2874e8e77 0x1b5c3aa83a894db) (w 0x55c00c4a6f8f36 0x1fac3c2415782a6 0x1d12539c79314e3 0x1f943a04a758dae)) (q (w 0x1e2a53cc70714ef 0x55c4864a7594ea 0x620abc907112e 0x554455c9431156) (w 0x55e0ab815902a2 0x164a4a1ca710fc1 0x257c00c4a7b8f2a 0x226c00c4a7d9186)))) (q (q (q (w 0x251c00c489b9242 0x225c00c48ad915a 0x15a41ef4897920e 0x1a3443d4a7f8ada) (w 0xa0a541c8871503 0x1b543964a858402 0x292e52587528e5b 0xf7c458c8b10031)) (q (w 0x1ce63f58738950f 0x1ae2544c2cf0695 0x2712545c5bb0b7a 0x1f1a546c9850d12) (w 0x1d5e3ab863b0db2 0x2a3e4b8868b11d9 0x2494548c69111cd 0x21bc348887a9527))) (q (q (w 0x23ac4498018952b 0x1cc636c87309127 0xc6a54bc6911201 0x158c1ef4a998402) (w 0x2a763f287e29537 0x25da36bc6d70e19 0x229c0f5470d942e 0x1d6c1e548a792f6)) (q (w 0x16ec2de86ba942f 0x26c446181ea953f 0x242c344891a9187 0x21ec34488889543) (w 0x21bc34588889547 0x7643688718954b 0x1c66035828a8da3 0xd6407283150032)))))) (q (q (q (q (q (w 0x197a553c23506ba 0x2aae2db8aa98b7a 0x2ab61ad807106b1 0x1182557c9eb0f25) (w 0x1d3436dc6db0ee6 0x2ace12186009563 0x24d236dc6db0f25 0x24ca55ac8e70d16)) (q (w 0x2ae64928ab78d1a 0x23ca55dc68d1339 0x2afe4bb8abd8d22 0x1dca560c66d0cbd) (w 0x292c1d44a6194c2 0x2b0e3f587729497 0x1f943c34ac58f26 0x2b262d58662958f))) (q (q (w 0x1a8a565c5d7137d 0x1ddc3854acd8cda 0x25fa568c461159f 0x18843234ad38bae) (w 0x2b46568818295ab 0x2b5e4d6868912f5 0xa2a56cc2010b91 0xd9c4334adb8402)) (q (w 0xd9c48c4add86d2 0xde44714adf90c6 0xf0c2e54ae1908e 0x27940c14ae3877a) (w 0x90438c835c95cb 0x223c46680188e33 0x24ec451801895cf 0x216409d89869147)))) (q (q (q (w 0x16dc2de865c95d3 0x2bb6312864095d7 0x2bbe205840f0c91 0x2382578c6d50f81) (w 0x261a579c8d109ee 0x2bd642c89a10a9a 0x105624a85d90829 0x2bde12d82670c01)) (q (w 0xd323f5c7eb0f59 0xcf257cc371045a 0xcfa19ec34103c2 0xeaa1a0c1df03ca) (w 0x282c31b4afb852e 0x2bfe50187ac95fb 0x192432184510c59 0x1eb2580c1e30442))) (q (q (w 0x2c0e1d387ad93ae 0xcee0ef81e50675 0xe9a162c21b0589 0x16ec3164b0594da) (w 0xbec181835a8c5b 0x2c263a683a6960f 0xe9c585ca430695 0x2c3e3ee86c2961b)) (q (w 0x2c460ec80050e22 0xea2114c229045e 0x12589c27513f6 0x1aaa361c6c50d86) (w 0x96412646c58cca 0x2c5e3f2872a962b 0x65440247418e82 0xe9a58dc8551633))))) (q (q (q (q (w 0x290c1a64b1d86c2 0x246c11688e09487 0x2c861b08a06963f 0x1d1a591c49507bd) (w 0x155c35446d98db2 0x1c403986048e8f 0x191c20684a4964b 0x1bc3024b278c86)) (q (w 0x280c3b94b2980da 0x1d4a501c63b0ee7 0xeac36ac7c10daa 0x2cb630a86b89657) (w 0x1ec254dc55f1535 0xc2435c4b2f8f86 0x9841434b318d7e 0x8541434b3384b6))) (q (q (w 0x2cde16a834a966b 0x1eba59cc22d0be1 0x181c35f4b3b8fca 0x2cfe2ec8640967b) (w 0x1eba505ca0b04e9 0x136c35f47af962e 0x1d6c3ee877e962f 0x1dae3ee876a8eff)) (q (w 0x2d061e5841f0eb6 0x24c25a1c3830d79 0xa5c4084b458c92 0x9b414c8b4791ba) (w 0x2d1e4e48b469693 0x18e25a5c6090d5d 0x2bf413b4b4d8c12 0x2d3e1b8884c95fb)))) (q (q (q (w 0xe725a8c1e50599 0x14341ef4b5384c2 0x2d5e0ef834296ab 0x1a0a5acc4d107bd) (w 0xe72341c6a3060e 0x77c1644b5b85fa 0x199435142c98596 0x207c00c42cb8b9a)) (q (w 0x2c3c3ad481f9056 0x2c423adc3cb000a 0xf7a587c2d105a6 0x16f4341449f893e) (w 0xb8c18d4b5d8d46 0x2d86171835e96bf 0x21525b1c37f06b9 0xe7a5b2c9750282))) (q (q (w 0xfba5b3c6b50612 0x29bc2c84b69880a 0x15e41ec857a94df 0x15ee3ce87c48af3) (w 0xc0c11e821703d5 0xb8c1ad835f0636 0x2db626d865c96d7 0x1fe25b7c2210d45)) (q (w 0x3225b8c8c50112 0x164222ac44f08aa 0x2dd60bf8b7393da 0x198a5bbc10102fd) (w 0x1f943834b7985c6 0xd2c53c818096f7 0x100c2e44b7d86d2 0x16ac32e4b7f881a))))))) (q (q (q (q (q (q (w 0x2e0e53c834c9703 0x7aa5c2c2670d71 0x2dbc35c830304ce 0x2e261bc83a6970f) (w 0x2e2e18086590d01 0x13a5c6c6090bd9 0xbe10f802f0812 0x1642204c5d70c91)) (q (w 0x2dec3c34b8f89ca 0x52c29289db0f0f 0x12b4254875a96f7 0x12b62848b548953) (w 0x149224fc49b093d 0x1e225aac41b0276 0x147c3d8c7b10f86 0x6025c8c41b0be6))) (q (q (w 0x22c2418b9393e6 0x2e5e09c817e972b 0xa2a5ccc5430a49 0x29cc2c84b35966a) (w 0x1dc25cec5231737 0x1421086cf0e96 0x15ee2bd879a8ee3 0x18ba3cdc2e30cbd)) (q (w 0x8541ae86490d66 0xc0410382e903be 0x2e8630e8684973f 0x19743318315173d) (w 0x101c20184b70b8a 0x16ac2ff83ef07aa 0x7ac30c85e6973f 0x197a5d1c6770cde)))) (q (q (q (w 0x8641ef8ba3062a 0x2e9e46684b6974b 0x198c1808ba103d5 0xf542ee8ba70cba) (w 0x172c10c8207174a 0x233446c888f0b86 0x10a40398b9f0b56 0x18142ff842d085e)) (q (w 0x16ac46688d9111e 0x19dc1744429801e 0x10a432e8663048e 0x2e7e007888f0b56) (w 0x2e862ca8ac508b9 0x17125d2c4810c69 0x2ea60fd8ba78bb6 0x19dc33981eb0c5e))) (q (q (w 0x16ac214865d047e 0x2eae1ec88d9111e 0x2e7a5d6c47b0b29 0x1e542c84b9f9756) (w 0x1aa43f1c7e30fca 0x97c1244bab8a86 0x16ac33186051462 0x2ebe44788cd173e)) (q (w 0x64172868b1189 0x198c33788e1111e 0x2ebc46685f50cba 0xe3442345f5973e) (w 0x16442bd863491c3 0x1d963b283ca973f 0x2e9a5d7c13302fd 0x2e9e0f5862f03fa))))) (q (q (q (q (w 0x170c5d8c03b0b89 0x19cc5d381df1746 0xf642d5865d0cee 0x17d646c888f0bea) (w 0xe9c33bca6d0d5d 0x23244638a6d86d2 0x296652c86a89747 0x9225d3c2471461)) (q (w 0x5fa5d9c2e9001e 0x27845c44bb593da 0x1d6439e4bb78f3e 0x2ee623a86348e7b) (w 0xd2a5ddcbb70b21 0xd644634bbd86e2 0x164a5dfc36106e2 0x13bc2c84bc18902))) (q (q (w 0x2f1624086389787 0xec0fd8ba71765 0x1a142ef85c30b8a 0x198c302830103d6) (w 0x186c30f85ab0cba 0x223c2fa83df0896 0x164a2fac8cd11b2 0xcb44104bb394e6)) (q (w 0x296e52d86ae978f 0x16525e4c35d118d 0x1f063e087c30f32 0x43c0bf4bcb8c6a) (w 0x172c01c831a979b 0x2f4610b85c4979f 0x9243024bd38bbe 0x12dc225861f001e)))) (q (q (q (w 0x39c5b54bd587be 0x16ac25b8bd501c6 0xc9c1718ba296d7 0x23145b584d30cbe) (w 0x146c2a188d10d22 0x181c46688d9111e 0x17125d1c5ab0bea 0x2f5e2ef8bd583f6)) (q (w 0x2f6633882db0cbd 0x187c4628bd703d6 0x12c446883df0d22 0x17d446688d9111e) (w 0x2e1c35e4bdb8b56 0x19b41ef84cf09a2 0x1c1f74b878c36 0xc5430285cb0862))) (q (q (w 0x134c317865f04be 0x1a444628b6b07b2 0x2f6c2d5857f11a2 0x236446685f5170e) (w 0x2f1c4624b6b911e 0x2f763488bc789f2 0x238c5b58ba311a9 0x223c5ed88d3170e)) (q (w 0x2dae2fa88cd11b2 0x147a3afc75f0795 0xec1f74b879736 0x17345cdc5c30b8a) (w 0x2f6e1f685ca9747 0x172a5b5cb6b1445 0x1a8a500c5c31402 0x134c5118bdf8bae)))))) (q (q (q (q (q (w 0x2dac30b83df099e 0x17d62fa88cd11b2 0x18025b5c66d0d71 0xd3a5f0c225082e) (w 0x6b43fb4be38296 0x19825f3c48517cb 0x14525f4c67105b6 0x52c2924beb865a)) (q (w 0x1d8e3b183ca97db 0x1a125f7c5a70cb9 0x2fc632e86630602 0x164a5f9c6d50751) (w 0x120c045845f158a 0x4ec47088c697eb 0x1dfc1e548e18296 0x1b6e36d85948eff))) (q (q (w 0x164a3c5c79d0f15 0x275c3c24bf78a7a 0x157c35c4785874e 0x17f403a843093af) (w 0x15a435c4bf98bfe 0x238a5fec67317f7 0x2ffe29e85430d72 0x922600ca7f0d71)) (q (w 0x2e6a601c35104b6 0x301635f8bf10d3e 0x301e32e866f1445 0x301a604c4750b29) (w 0x301432e4c078b56 0x286c33180751806 0xf7c2128449111e 0x17f446c88cd180e)))) (q (q (q (w 0x1902447c5f50b56 0x22c0c04c038bae 0x286607b8a18980b 0x81a176c1d105d9) (w 0xf0425b4207839a 0x1a062de8680896f 0xfba2d6c1d30b59 0x74417543ef877a)) (q (w 0x9260e7824885d7 0x92a126c1cf0499 0xefc218424b839e 0x12e61e084b88863) (w 0xba233fc5bd0cfd 0x16f451a42e983a2 0x1a162de8684946b 0x18aa219c3bf0865))) (q (q (w 0x16e42f3462b8b76 0x18be2dd862e8bcf 0x28fa314c5bb0c51 0xe845a34a3f83a2) (w 0x2c560e78b14968f 0x2e2a5b4c3bd16d1 0x71c1194b8b8b7a 0x174e2d885d28467)) (q (w 0x108a1f2c3b507c9 0xedc2104423876e 0x107e1db841e8843 0x19aa2eac5b10ba9) (w 0x72416b466b8b6a 0x184e2d9861285af 0x8c2257c3b9095d 0x7140f94231838e))))) (q (q (q (q (w 0x7ce1da83e2838b 0x10520e5c1cb0b51 0x72439943e387ce 0x16a61db8770882b) (w 0x12a20e3c1c70451 0x76c55342298772 0x1b3636680048953 0x12367c6cf0009)) (q (w 0x1b2400246c78d8e 0x1636580048d93 0x762365c71103b1 0x1c540ec47118e26) (w 0x76638b81d88e27 0xf2a12bc72704ad 0x1d841e547158eba 0x1c5e3e886928797))) (q (q (w 0x1a4a393c7d30d25 0x1f9437f46938faa 0x1bd63ec86f48dff 0x1c02375c7c30dd5) (w 0x1d6437647018f3a 0x1bde3ac86f68ddb 0x1c6a381c7590e05 0x1f7c363471b8fba)) (q (w 0x1c463ef87108d8f 0x1b2238ac7df0e29 0x1f3c3af46c98f9e 0x163de80048e67) (w 0xf2a389c7bd0e25 0x1e443b743cb8f7a 0x1b363c886cc8eb3 0x1b7a3aec7910ec5)))) (q (q (q (w 0x1d2c37246df8e96 0x1c863a587208dcb 0x1cda392c74b0e49 0x1d2c36747378e96) (w 0x7360e680188d9f 0x620eec1dd0031 0x73c00c41d383a6 0x7460e88018839f)) (q (w 0x620edc1db0031 0x22bc00c474b913a 0x1d8643580188ebf 0x623b1c8bb0031) (w 0x22fc00c476f916e 0x1e4645980188ee3 0x7aa00cc7f50031 0x440f5400b8016))) (q (q (w 0x5600a81ea8023 0x72a0f5c89f03d5 0x22c20e5c5af0776 0x16dc2d6479d9296) (w 0x1ef62698b8a8b5b 0x1d2a0e9c3c303a5 0x25243af474b8766 0x7ae4a581ea8ebf)) (q (w 0x1d8a3b0c8770ec1 0x254c3b7476392ae 0x1dc64ad87708edf 0x623c8c94f0f21) (w 0x81417440199002 0x1f3e07484b68f87 0xc1c35f825b0029 0x172c10c869f146a)))))))) (q (q (q (q (q (q (q (w 0x2407483ef0cbe 0x10c41ec8449096e 0x1d42bf857d1736 0x223c2d58a1b0bfa) (w 0x1f4646c88cd0bea 0xd2a3e9cac70ee9 0x5045de47d594ee 0x4400581d08fb3)) (q (w 0x1f7e0a58b768fbb 0x92a3f2c367074d 0x96c12547f580e2 0x39c400c35f06b6) (w 0x1e1c5bb486b801e 0x2276410813b16aa 0x227e16b86cd0e69 0x2f323eac7d50e0d))) (q (q (w 0x13445b648af8276 0x197c26986629163 0x22de56781809167 0x12b451148bb88c6) (w 0x1924131862c917f 0x1e1c29349498c82 0x1af4133862a9297 0xd6a5b6cbfb154f)) (q (w 0x4243674b8b829e 0x1b425dec183021a 0x250c2924bfb86ee 0xdc42a681410d5e) (w 0x302e3378bde980f 0xda45f94c0d9446 0x22cc18a85ca97e7 0x1a441f085a7118a)))) (q (q (q (w 0x2b0c3f5845d171a 0x1a8c2e686350f7e 0x18244688a230cde 0x2272607c8db11ba) (w 0x1fdc42381b30a9a 0x2374607848517ce 0x234446688d907be 0x233c20d858110da)) (q (w 0x236c2be88d30afe 0x15345aa489d8fa2 0xf7c606889c981f 0x2fba44ec8cd11b2) (w 0x2fbe29385ed094e 0x29fc3398c0d16d9 0x23641ef889d11c6 0x233445f87d1119a))) (q (q (w 0x19dc1d4489d91b2 0x23141718bbe8cef 0x17c434886af044a 0x301c59787e1118e) (w 0x15345aa878914e2 0x169c5d148bf8836 0x2cec3df8b8d0c6a 0x2d5630487751586)) (q (w 0x2d5422f808b17c9 0x182445f884717ce 0x160443688d1119a 0x236c2bf88cf0836) (w 0x175c5114b558fa2 0x234445f86070c82 0x190413182c4917f 0x6b451185d70812))))) (q (q (q (q (w 0x126c45f8847035e 0x233c4368b5511ba 0x236c44e857f0b02 0x169c5c648bf8fa2) (w 0x72c36787a296ab 0x1ec63d8852696db 0x4400a800b15cd 0x2efe25386609747)) (q (w 0x27445844be5859e 0x117a606c17f17cf 0x304604588b7916e 0x22de0458485116d) (w 0x1d3453887eb17dd 0x181c1b086b3074e 0x304e09d8b7697df 0x23841d78bef1191))) (q (q (w 0x288c3368b6b0d7a 0x1604467886d0836 0x22fc471856d0afe 0x1f4644e87d111b6) (w 0x1924303828d0ced 0x231a33bc5d70c82 0xe9c423836902b2 0x15f4469489d9712)) (q (w 0x142460547d18fa2 0x1f4e3e9851e917f 0x11725f7c9e1074d 0x182420d86a914c2) (w 0x237c34688d094c3 0x148a60bc7d1182b 0x193c2914c198f0e 0x117260dc6ad0fb2)))) (q (q (q (w 0x1af260ec6350ee6 0x97c3174c1f871a 0xcc0e64c218c0a 0x309630486349847) (w 0x1af430e83031745 0x236433c8b6f0d72 0x2a9e55386b8984f 0x18643214c298cf2)) (q (w 0x15340a08c1a9857 0x1d5e3ab83aa9837 0x30b609d854d0a45 0x1a02617c3090d7d) (w 0x30c635c86bf0612 0x1652619c4490bf9 0x2e8a61ac75514c6 0x29bc4644ba391b2))) (q (q (w 0xa341308ba30722 0xd8432086470bb6 0x188435c86bb089e 0x1dfe3bf84ae986f) (w 0x30e62b9857507bd 0x105c28f4c3b8d7e 0x223c2d584a70bfa 0x30fe1128a1a987b)) (q (w 0x1aa2620c2bb1745 0x17642e14c438c12 0x311e2538522988b 0x312620384030c81) (w 0x312e323840d0c85 0x1922626c28d0755 0x16ac5f84c4f8586 0x9406b8b6c98a3)))))) (q (q (q (q (q (w 0x149428f85ed00b6 0x1fac22e802588be 0x163c3c98ac314e2 0x298c2c84b6d8836) (w 0x281c4634c538f66 0xb6c33a865e940f 0xf7c258888e98ab 0x156262bc8d9119a)) (q (w 0x17f22acc7330f1e 0x165262cc617084e 0x1b443d54c5b8902 0x315e2138c568f57) (w 0x164262ec7e30d59 0x31861d38c5f94ca 0x117a631cbef0f3d 0x319e0438c65882e))) (q (q (w 0x17d412f83d30c5d 0x31a62d58a050c0a 0x2b9c10283eb0b95 0x1712635c5ab05ca) (w 0x29ba636c5cb080e 0x5641ad4c6f86ce 0x31ce2ab859098e3 0x16ac502844917f1)) (q (w 0x31de39d817e98eb 0x31e6205840f1491 0x12da63dc15506b9 0x21aa63ec431001e) (w 0x8f4317486b81d2 0xd7263fc6050bfa 0x183c31a4c81847a 0xf4c2ec89488c1f)))) (q (q (q (w 0x306660c817e9907 0x15862b2856107bd 0x11d4642cc630b25 0xdc452d46778cee) (w 0xec1034a5b8aae 0x322631086b8990f 0x321e2e28c870b85 0xbb618d82fb05d9)) (q (w 0x2322645c4ef0b29 0x31042524c8d8cee 0x310632186410436 0x170a647c5e107bd) (w 0x10145cd4c918bba 0x142c1ef4c938b86 0x113c4e745118a22 0x178434149cf89ae))) (q (q (w 0x185c3204c9587aa 0x326610d8ba2992f 0xeac5d182b91191 0x326e625828d0436) (w 0x324a64ec369074d 0x1b3438f4c9f8bae 0x18741c586be9943 0x19ec1c386bc9947)) (q (w 0xd7407282ea994b 0x1a0a654c359194f 0x170a341c3d5081a 0xb8418d4cab8b9a) (w 0x1aa41658634995b 0x1e5454e879915e2 0xe1416c835a8597 0x32c61cd86be995f))))) (q (q (q (q (w 0xcac5d14cb38c3a 0x178c10d8642996b 0x305a65cc615196f 0x2fcc31d4c1787aa) (w 0xe641cd8ba297e7 0x32f631386be9977 0x325a65fc36914dd 0x1e542c74c97893e)) (q (w 0x30f446e8ac70902 0x150c660c5f50bae 0x2812661c40f09de 0xf7c66188d3084e) (w 0x103c44785f5099e 0x324a661c8d9119a 0x330c662c8cd0b56 0x330e5118c1508b2))) (q (q (w 0x17d461e84811765 0x150c2eb85dd11ba 0x331e60a8a2311c6 0xd62664cb050d59) (w 0x231c665c2e3047a 0x2e8c664836106d2 0x3336193832b1192 0x16ac667cbd3190d)) (q (w 0x1a8c3328671199a 0x288c2a18cc7199b 0x330e4718cc3182a 0x175c2ee8c5718d1) (w 0x2b9c11f860498af 0x2e8c33184b50a6a 0x198a663c321062a 0x8146634cd1896a)))) (q (q (q (w 0x23142d58bd70b8a 0x234c62b88d10d22 0x305446a8a231986 0x17d45ff8cc098af) (w 0x116466284ef081e 0x31d45b54cc18cda 0x1a8c46685dd0bea 0x235422c851b1982)) (q (w 0x2a6c5b54c758cda 0x236446685f51983 0x101420789e89987 0x331e2ee86a2998b) (w 0x31d44698cc3198a 0x288c60a8c570cda 0x12043048b9e98af 0x189415d864a973f))) (q (q (w 0x12043048b6c8c97 0xda433b4b6d8a86 0xb8c5df851e98eb 0xda43c988c714e2) (w 0xc9c46486770b22 0x330e2a18a23182a 0x330a669c40b1905 0x1a44462841b0d42)) (q (w 0x236c2778b6d11ba 0x3054465888d0c9a 0x315c47188d11446 0x32ec4234b6d91aa) (w 0x32ee29e85450d7a 0x147a661cc35074d 0x2b0c53889cb09ce 0x3356240858f0f26))))))) (q (q (q (q (q (q (w 0x175c2ef88dd1976 0x278464d8c4099af 0x23743cf8c370c46 0x2e8c22c8cd50b22) (w 0x13bc66b832b0642 0x305433688db0836 0x234434888c51446 0x30de46a8c5716da)) (q (w 0x2ffc620c2670d79 0xcac5d18c370a7a 0x234434888c50642 0x288c60a8b6d0cda) (w 0x192c3fb4b6d91aa 0x2ffe23a84831292 0x182466a84e31839 0x17342eb88dd0902))) (q (q (w 0x279a60ec5430836 0x231c29289e785c6 0x1e4c1b0836914e2 0x232427c85911992) (w 0x199419683271042 0x150c5118c150d46 0x13843e989ca986f 0x231460e8c368fa7)) (q (w 0x288c47188d10d22 0x2fba60ec8db0836 0x2f1c66b4c3786c2 0x19b435188d10d22) (w 0x305420d8b6d183a 0x315c46d88d51446 0x19ac1e385d496db 0x1c4c38887c90f4e)))) (q (q (q (w 0x84417b83c784a6 0x2a7431c86a90d5e 0x163c3cc879515e2 0x19342408609173e) (w 0x2f1e07f817e973f 0x1fdc160864b1745 0x13bc34a8b9e8c97 0x231c1718c70973f)) (q (w 0x19dc1b0836915c2 0x305451183271192 0x235c5cf88dd11c6 0x1a444628c15111a) (w 0x2db446988d111c6 0x288c46a8c5711b6 0x6f40c38bc8973f 0x211c5a380c906ce))) (q (q (w 0x273c31182690822 0x1af435d8a9b0ace 0xeac1d3828d06c2 0x29042c8879f13c2) (w 0xc9c19588c91746 0x2e7c3368321065a 0x23344688691118a 0x234c46a8a2311b2)) (q (w 0x61e2778c1516da 0x232446383691985 0x3054330832705c6 0x231427786a11446) (w 0x288c208c8d10d22 0x8c25cfc8d50902 0x2e342f78369083a 0x72c4f087eb074e))))) (q (q (q (q (w 0x1c943d0879f0f26 0x93c3b2875d0b2a 0x14544648ba307e2 0xc8419683270656) (w 0x13bc32688cb11ae 0x1a4446285530a9e 0x288c60a818711a2 0x236c30488d50902)) (q (w 0x8c65cf84cf18ae 0x1046511841111a9 0x120c4a4864b0c91 0x23145f4841108ea) (w 0x8c446e85d70d22 0x235462b88e311a2 0x2faa208ca23182a 0x23746698411099e))) (q (q (w 0x234434888c50462 0x8c662b8a2311c6 0x1a4446283211969 0x2dac35e826711a2) (w 0x61c29e82310cda 0x16520c3cc151446 0xcb4410823189f2 0x18d43e28a630823)) (q (w 0x237424085cd0c12 0xd6a20eca230bae 0x1c96463864b85c6 0xe9c44e836106d2) (w 0x1044464879f13c2 0x104660a8a23064e 0x234434888c50902 0x2ffc5d147c591c6)))) (q (q (q (w 0x237419583210822 0x1a44462841d0f8a 0x236c51188e311a2 0x2a6c6208b6a8823) (w 0x231419085dd1746 0x1a8c5b788d10d22 0x234c0c384110cda 0x23644668c5716da)) (q (w 0x61e46a8a23182a 0x1982208c4811849 0xe9a20ec67105ba 0x186464c47c586ea) (w 0x1aea44ec6410c92 0x1f3c32f4b6d8c46 0x17743e847cf8cba 0x2e7e5118c15030e))) (q (q (w 0x2fe421885f90851 0x27a42d58c6907d6 0x18c41e98459119a 0x10a660a81870fa2) (w 0x2b0c53887eb0049 0x106c53086a90fc2 0x232c21488db0c12 0x1994471864d111a)) (q (w 0x1f442868b9f0d46 0x234c5118187182a 0x23245708cc8804b 0x61c2be80248853) (w 0x6b40db8428804b 0x238c01284850fee 0x14345cf86a30cca 0x288c60a81870fa2)))))) (q (q (q (q (q (w 0x19c444e8c82804b 0x237424f85e10d46 0x305c46c88cd004a 0x61c60a87d10a1a) (w 0x40457240259446 0x23244e4808b0853 0x6a40d787f71042 0x1604468886d035a)) (q (w 0x234c0c3854d108e 0x2522012c02511c6 0x17843518671113a 0x305c46c88cd093e) (w 0x1fde3e8850d07a6 0x1fdc46e857d0049 0x965118187182a 0x1434012866d198d))) (q (q (w 0x288c60a81870fa2 0x61e1b88c1a804b 0xf7a286c0651681 0x97c12447d1884a) (w 0x208610589f48fef 0x108244ec4d1184d 0x1aea530ca170ed6 0xcb46674ae18c3a)) (q (w 0x2f2661483de973f 0x15da5f5c57b0c71 0xa843684bf987aa 0x43c0c1429d853a) (w 0x17d62fa8c3c97ff 0x129c4478c6b0cc5 0x10ac21688d30a3e 0x23142d58c69082e)))) (q (q (q (w 0x12cc1ef4c178d22 0xf9c573888f1837 0x307646c88cd07da 0x18d431c8211078d) (w 0x1f2c33543c785ee 0xbdc2438c278eba 0x182435786a9078e 0x232c46b8c1711b6)) (q (w 0x193401288cf111a 0x1e4c53888e311ba 0x1e5454e879915e2 0x1a4410288c4982f) (w 0x223c1ef84b315ce 0x30744f485cb0bba 0x16ac6348425085a 0x309a447c8d9119a))) (q (q (w 0x197217bc2f7098e 0xbdc35444c78cde 0x124c59142f78d5e 0x12542f0894895cf) (w 0x124c576494987be 0xc8466689491746 0x23142eb8c0b0656 0x238c46c88cd0d22)) (q (w 0x23664f1879e919b 0xd7a4a4c21b0c91 0x11245ac4aed85ce 0x2e7e2eb8b9e9647) (w 0x2344012888f119d 0x52c50385ee911f 0x1f3c5ce85a70266 0x122c60b84bb0982))))) (q (q (q (q (w 0x1aa41b08665078e 0x1fac5788a9d0d5e 0x16443c987990f2a 0x234c468888d11ae) (w 0x238c46e86090c9a 0x1a5444788db17ba 0x160c2c3886d11a2 0xf1e5118025119e)) (q (w 0x233c4668cc50be9 0x16443c98a71004a 0x223627788cc8beb 0x17d601288cf0bea) (w 0xd7c2d382250be5 0x4cc28e82e316f2 0x13a44ed817f118e 0x1fac3cf870f094e))) (q (q (w 0x147634888c50f26 0xd6c1b083811919 0x52c42388c705c6 0x14745ce8c2d0266) (w 0x1e4c5388691118a 0x17d446d88e30b22 0x160c4698c15078e 0x233c468858710da)) (q (w 0x234444688d5004a 0x30541e38025119e 0x22721c0ca2311aa 0x16ac32e87cf099e) (w 0x160c60a8a230cda 0xf1e1c08025119e 0x4cc470814b0e49 0x14743488b9d118a)))) (q (q (q (w 0x2f74579451d8b22 0x23441e388db0a3a 0x160c469858710da 0xe0460a8025119e) (w 0x13dc2ca438191aa 0x14761028bda878f 0x17222fac2050b91 0x234a392c20507da)) (q (w 0x235447185430b06 0x211e01288cf0702 0x1b3a446c42d0491 0xf9c648488f8292) (w 0x23141958cba913b 0x234451186910cda 0x23541c08847182a 0x94467858311a6))) (q (q (w 0x15ee2bd863a8703 0xd6a423c48f143a 0x29d41a648c59462 0x942bf88ce918f) (w 0x19d435e40258702 0xf7c22986408703 0x1ae434e8640919b 0x98c35d48d38c42)) (q (w 0x123c5f58a1c91ab 0x236e2ab8c5c91af 0x148a46ec57b0b29 0x195c30148e18282) (w 0x238e2d58a008c07 0x1722503c2030511 0x150c65f4a238b9a 0x2f6e46c859495e7))))))))) (q (q (q (q (q (q (q (q (w 0x9d25eec24106b9 0x138c2ca4beb844a 0x155c5dd4c1588c2 0xde42ab8a6e9777) (w 0x103e20785c8982f 0x2ac260ec24306bd 0x299c5194ab187c2 0x16ac3024c298a86)) (q (w 0x31061b886ae987b 0x287262bc225050d 0x23f2634c2a311b2 0x1b545a64c6b8d1a) (w 0x174e2e9869a98e3 0x9d2646c50718c1 0x51c3674c9193f6 0xa4c3654c998286))) (q (q (w 0x290c5194c9b851e 0x2ac1434cb586d2 0x5140a486cc9977 0x164c5398520997f) (w 0x15bc2b583de8a43 0x15be21e86128ad7 0xe9a661c54518dd 0x127456a4ccd86c6)) (q (w 0xa3c14981d895ab 0x54008889299af 0x5641ae4cd991ee 0x33762a28b9c99b7) (w 0x32aa66cc00b19b1 0x133c32e4cab8b4e 0xe341ae44d989b2 0x3386052828899bf)))) (q (q (q (w 0x1362671c24306b9 0xaa41434ce58b56 0x33a626784b699cf 0xa2a675c2fd0d79) (w 0x12b2676c289162a 0x171264bc509192e 0xb741ac4cef83f2 0x17fc225843099e3)) (q (w 0x2b1422f4cf38c0a 0x145c1ea851899eb 0x146647b8cd88a2f 0x308266cc2e706b5) (w 0x197a610ca050b56 0xa0a67bc2dd0ce2 0x3941ac4cf983f2 0x50457c4cfb86ba))) (q (q (w 0x33f609d818095f3 0x282a67fc1ed04ed 0x1292505cb4d045a 0x290c1d44d01888e) (w 0x98417e839e9487 0x197418082e89a07 0x31c45194d058cc6 0xd6c4854c718546)) (q (w 0xa2a683c36106d2 0x190a684c1cf039a 0x8641034d0b84be 0xd32103c5c30b96) (w 0x1fdc2fe47418e82 0x1ebc2f847f78c0a 0x343630386008f5f 0x343e33284ef0d45))))) (q (q (q (q (w 0x1ea4fdc9fb04e5 0x172a688c6c90dc6 0xf7a689c033006a 0x46452f4d1595de) (w 0x8946864d178236 0x34662eb85c49a1b 0x346e168836d0691 0x1af268ec26b0021)) (q (w 0x14d430283510a52 0x197407487cf147e 0xd4626c866d0cbe 0x1f7430e838b0d75) (w 0x1a8c51f82fb0b72 0xf04074835116de 0xd46336865f0cba 0x347e2ff844b0c09))) (q (q (w 0x1fc2690c6910ff1 0x200a691c08d0136 0x349669188790112 0x2f2a693c4850c75) (w 0x33d42ca4bcb8902 0xa645724cf58902 0x34ae1bc88589a53 0x9240038b69040d)) (q (w 0x1e6457886369a5b 0x21e409c88529a5f 0x1a444bb4d319212 0x214c6978c729a67) (w 0x2b4a697cbcb12e6 0x34cc6978d358d22 0x2f2c4794d2f8b9a 0xa3469788ed11f6)))) (q (q (q (w 0x74468982030512 0xbfc0bc8d2d048a 0x177c3ee82fd05ba 0x181c22b861f0b9a) (w 0x30843028c930b76 0x14a42be8583140a 0xd443e785350a6e 0x197c32e80e90782)) (q (w 0x2bba17fc4d909de 0x16ec3ee83df0436 0x17f43028cf7047a 0x1f3c62c8535147e) (w 0x3a41e084d905fe 0x17fa17fc65f0cba 0x2f344424bcb8c32 0x2bc431b88fb15a6))) (q (q (w 0xeac3a6875313a2 0x34b654985cd168e 0x34be478869112e9 0x20143f68b770fe1) (w 0x14843c6848f0e1e 0x148669785431732 0x148469bca971309 0x34d447d4521957e)) (q (w 0x32469683350a42 0x161c14385cb005a 0x344c2bf846507da 0x4cc03981d10862) (w 0x105c253835106ba 0x9a413386070c0a 0x12c45e585ff04c6 0x1f7411e8d1f07be)))))) (q (q (q (q (q (w 0x3a451f8b6f05f6 0x1a8c2dc83c10cbe 0x1f3a016c65d05fe 0xb41ea865d0a6a) (w 0x1f7451f823d0c0a 0x1a8c2dc8b6f05f6 0x19741e080e905fe 0x120422f402d8cbe)) (q (w 0x21ca232c96105ff 0x1d8a290c9230136 0x34b64d480110016 0x34d615582a50015) (w 0x34e615582a50fb9 0x244c008800b112d 0x73c0e68282912f 0x34ee0f580110016))) (q (q (w 0xa1c141806b1845 0x225e00a88969847 0x308a69ec15d06b9 0x5469d4d3f99f6) (w 0x34fe69f835c9a77 0x220469d8d41846a 0x443b04d4390ee 0x117a6a2c8810016)) (q (w 0x546a24d478ee6 0x5444d4d459102 0x8d4120800b1a93 0x446a44d4b925a) (w 0x308a6a4c92d0016 0x45c18d4d4d8552 0x22cc51a4d4f83fe 0x2c444d4d518cbe)))) (q (q (q (w 0x18b6228862c9aa7 0x354a6aac6430c92 0x2c40e74d53815a 0xaa41418289046e) (w 0xd7c12d835a9aaf 0x356e1f6803c9ab3 0x172a6aecc6d07dd 0x16ac2e24d5f8b56)) (q (w 0x358e18183589ac3 0x32a26b2c21b19f1 0x134425b4ca98716 0x35a635e86611acf) (w 0x33b2340cb170d01 0x17fa58bc28b0472 0x35b611c8d6b8c3a 0x35be11a8b3306b9))) (q (q (w 0x358a632cac318c9 0x1a0433f4d6385f6 0x120c247896c8cff 0x150c2a288668d03) (w 0x5740ad88ac9ae3 0x127c3244d73921e 0x35de561845e9aeb 0x11726bcc6150c85)) (q (w 0x106c22f4d7b8836 0x35fe0af835c9afb 0x35c442b85571329 0x360e33686ba9b03) (w 0x90c6c2c4530c55 0x17126c3c6bd0d76 0x90c6794d898b9a 0x36363328bbe9b17))))) (q (q (q (q (w 0x362257acd8115e9 0x169c2f74d818b4e 0x336407386609b1f 0x364e30488829b23) (w 0x361635d8d850d79 0x365614182431aa9 0x12da6cbc5311acd 0x141c46b4d998afa)) (q (w 0x36766898a069b37 0x221a0fbc1f719c1 0x21ec551868d16d6 0xc401b82889b3f) (w 0x368e12f8d449b43 0x113c53f8a9b0aed 0x290426dc4db1872 0x369612d825f0d7e))) (q (q (w 0x98c0ef81e51a85 0x8e45e54d4384ce 0x36a61ec84a49b4f 0xa0a6d2cda50505) (w 0x9326d5c25f04c6 0x35946d6c28900da 0x86c10b81df1b5f 0x336e1c68cda9b63)) (q (w 0xf541e6849f1905 0x36d6344887a9b67 0x2224336868d110d 0x12a6dbc87b1b6a) (w 0x16542308401003e 0x2cb200fc4830182 0x1aea025c615185e 0x188c62582611b6e)))) (q (q (q (w 0x100622785768183 0x136e35d84db0d7d 0x21cc43f85451909 0x30be2eb8642965b) (w 0x367a596cb2d10f9 0x21dc44084db0d6a 0x300454d8b2c8d6b 0xe5442186b50d72)) (q (w 0x11d426d83610736 0x1ad6311888110ee 0x188c35a8c031545 0xe1c35d40c18182) (w 0x1a3c43746b58cf6 0x2dbc336832b110e 0x25262f18948965b 0x2cb443b8881139e))) (q (q (w 0x30061958a94965b 0x3512642c3211529 0x21ba596cc85165a 0x30046a24d9f8d22) (w 0x36de18186bc9803 0x2cb46008db98cf6 0x300620d887c965b 0xf7a6ddc41b0a49)) (q (w 0xe6435e4dbd8942 0x7140eb82d69b7f 0x354366871f0e6a 0x9d41a4834d0046) (w 0x1d344f5873f04e6 0xd3238fc22d074a 0x27ac39f827500b6 0xe9438f874d0e6b))))))) (q (q (q (q (q (q (w 0x8b439a471f845a 0x370611685ee8e6b 0x1fda6e1c54310f9 0x7ec0fc82e9001e) (w 0x198c3388ba71a8a 0x37162d588770cba 0x371e074858319d1 0x19c46a281fb1b3d)) (q (w 0x347c6e28dc70cbe 0x281430f887b0b56 0x220467283df084a 0x371c32f4dc990ee) (w 0x37242e24dc78cba 0xfb42d58dc70d3a 0x2f4c6a2469d87ce 0x37262d586711b8f))) (q (q (w 0x16ac1ec85830f9d 0xb6c5eb8d449b97 0x10b46e58c2106a2 0x197c5ef80e90ec2) (w 0xfb42d5869d1b92 0x1d842128c1a8d3b 0x1a7412f823f140a 0xf9c1f6888110ee)) (q (w 0xf7c25987608d3b 0x1a743028d1f085a 0xfb42d5888110ee 0x177c2e2469d87ce) (w 0x187c6e28d451837 0xf7c68f8425140a 0x1a7432e866f0ce2 0xfb42d5888110ee)))) (q (q (q (w 0xd840bc461f87ce 0x99c0bc88428d3b 0x181c3178c0704d2 0x187c5514c079116) (w 0xfbc00484b68c3f 0x37261ef84271b8b 0x31f425a842f0ec1 0x10c400383ee98fb)) (q (w 0x373614680c89b97 0x2814302825f1b8d 0x16ac1e983eb18fa 0x2a8c338866f0c3e) (w 0x28142ef8da29b9f 0xf7c6e48b9b1a3e 0x16ac44088771b9e 0x2a8c338866f0c3e))) (q (q (w 0x7e45d382489b47 0x35142ef85c50076 0x373e55185ab10ee 0x321c01d82e50ec1) (w 0x77c11c869f0b8a 0x21dc1ef8d1f1b9e 0x2a8c338866f1102 0x367a6e7c5ab0cc6)) (q (w 0xfac43d876105ca 0x16ac6d186631b9e 0x197c16d8d9e9b47 0xf642184dcf8b56) (w 0x2c5c3fb8dc90a6a 0xb26e4c5ab0cba 0x373c6a28dc905c6 0x344c01d8b9b0bbe))))) (q (q (q (q (w 0x3a443d876107d6 0x21dc6d1865d0cbe 0x2a8c30f85ab1102 0x18745208a1a87d7) (w 0x197c16d8bd71a8a 0x368e2d5866d06a2 0x33a435185dd07dd 0x10bc00780070cba)) (q (w 0x2a8c1f5823f0c0a 0x31b26e4c61f0b56 0x19bc1ef8dcf862a 0x351411f8d1f1b92) (w 0x220443b82db17ae 0x37262d58aa307d6 0x2f4c6678d431a89 0x17fc68f83df0bba))) (q (q (w 0x19bc33882e9174e 0x1c2d5888110ee 0x372455183eb001e 0x2a8c2d58dc9005a) (w 0x181468f8c7c9b93 0x198c1f580070c3e 0x187e2d58dc91166 0x19c430f823f1b8d)) (q (w 0x2a8c1f58dc90cbe 0x17641ef43eb8b56 0xf4c610461f8c2e 0x19c433a861f0bce) (w 0x351416d865f1166 0x91411f8a05040e 0x220443b800700ea 0x27a42d585cb0432)))) (q (q (q (w 0x80c1244c7d87d6 0x197c07482dd0ec2 0x172c0f283070cba 0x371e63e83eb0b56) (w 0x371c269869f0d09 0x1d82269c3eb13d2 0x1f0e07487618f86 0x31f43e184d30cbd)) (q (w 0x371c6a286a5047a 0x27a42d585cb0432 0xb9410344d387d6 0x1d862e587610012) (w 0x2a8a3e1c53d0d7d 0x197c269888b0cda 0x31f411c87610cc6 0x8646e38d45047a))) (q (q (w 0xfac4f485ab0b96 0x31f616d8aa489a7 0x18746a286750cbe 0x27a42e582191b46) (w 0x16ac26985ff07d6 0x8046a182e89b47 0xa6c57e4d4383ca 0x10b406487f11a4a)) (q (w 0x27a42e687611652 0x18141f585cb03da 0x16ac26985ff0c0e 0xb8c552486d90da) (w 0x1a1432f8d4310da 0x179c1ea840d0826 0xfac4f485cb0432 0x9a413181e5110a)))))) (q (q (q (q (q (w 0x17fc6d18d1f0c5e 0x301a436c5ab09a6 0xb8c438876100e6 0x12c426a887d152a) (w 0x22c4459865d1a86 0x21b42ee83df0cde 0x220443b862f03ca 0x17fc1f585cb13d2)) (q (w 0x134c30284171a3e 0x22ca3b0cda30b56 0x2f2c30f8d4518fa 0x220443b87610bae) (w 0xfac4f485cb0432 0x1d862d584d30bfe 0x187c6a282df1165 0x86444088771796))) (q (q (w 0x17fc1f589e90b96 0x21b63b085ab09a6 0x2a961ea866f11c5 0x2a945f885dd07bd) (w 0xb7c32e8d450c3a 0x864440887701d2 0x17fc1f589e90b96 0x1d842d584d31a3e)) (q (w 0x1874342476190da 0x19d43174aa59a8a 0xf7c2ee8aa503ca 0x21b43b0865f1166) (w 0x86426985ff1a3e 0x16ac1f589e90b96 0x59a1f5c88110ee 0xe6c360416780e6)))) (q (q (q (w 0x13f441244d39872 0x13f441947619236 0x13e44cf486d89ee 0x20ba552c86d107e) (w 0x260c57ec9770a0e 0x106c4dc4aa5954a 0x20b427c8960980f 0x266427c883898fb)) (q (w 0x20f427c899c9a87 0xa2403682829b47 0x37261f588869b8f 0x8641444dd18d0e) (w 0x178c6aa4dd3843a 0x16dc0fc8d3a9bab 0x16e428a86a29baf 0x37661eb85bd07ba))) (q (q (w 0x1c6c38a80030389 0x8342ea87a50f4e 0x19f41ef40038b62 0x1e961b38a688cfb) (w 0x376e1e983d90a29 0x2bf22d6c3c30b59 0xf04591486d90da 0x275e33989d695fb)) (q (w 0x32523eec0150fb9 0x16ec30f4b2387ae 0x2fc65758bf08c3f 0x309a3bfc3b90efd) (w 0xedc53045b58b6a 0x134e0f384d294c3 0x2ea613c1df1ba9 0x10c205cc0b9000e))))) (q (q (q (q (w 0x2ee2fe85ff00ea 0x36423eec1eb0fb9 0x16146b44c9585ce 0x364612f862a9ad3) (w 0x197a44bc913112d 0x33226eac8b30d0a 0x185447d4ddd86f2 0x16ac5d883ee9bbf)) (q (w 0x11442524bb193d2 0x25cc24188169bc3 0x1fbc24188529bc7 0x371c12f824c9bcb) (w 0xc7469d4de78506 0x4c00b889a9bd3 0x37b622384309bd7 0x37be1ed85bb0175))) (q (q (w 0x296c4c24df18b6e 0x190a6f9c85512ee 0x2d2a6fac5b90b76 0xb9418d4df7953a) (w 0x37ee6a98df98232 0xb946a4823703b5 0x17ba6f5cdeb05b6 0x31b42f34dfd8c12)) (q (w 0x1d41244dff8b8a 0x922700c5ff0bfa 0x286c502807504b2 0x1eae3d585d49c07) (w 0x342207ac4dd01e9 0x2592702c1190236 0x1af2703c809090a 0x347c3174e098ae2)))) (q (q (q (w 0x546844e0b8bfe 0x7ac69a80111a13 0x1dc269ac2a50556 0x26b40058011002a) (w 0x35766ae85ca9c1b 0x149a707c68d12ed 0x106c2f94e118836 0x385606f81649c27)) (q (w 0xd6a209c413009d 0x17dc3214e178fea 0x191c33984009c33 0x21ac11d81648803) (w 0x354270dc35b06b2 0x386c3304e1d85c6 0x188c35f4e1b85c6 0x188c33f8b6c9c3f))) (q (q (w 0x388e12f83589c43 0xa06140831506b1 0x2c008801503a5 0x8941ac4e258b6e) (w 0x38a616c87dc9c4f 0x592715c0150399 0x1ce67d835d00e6 0xf0c1df83cf18fd)) (q (w 0x4dc09a86ce879f 0x31fe15a8286826b 0xd7c1ae83891c51 0x38be052828a9c5b) (w 0x5c2718c1ab0fe1 0xb8c1ac417180f6 0xd5e0a883569c67 0x1aea71ac29d0ec9)))))))) (q (q (q (q (q (q (q (w 0xd841ac4e378cfe 0x14ce29980729c73 0x2cca1f4c3e908e5 0xa2a71dc35f00d6) (w 0x38ec1ac4e3d83fe 0x38fe1308dc69c77 0x1eda720c6070c6d 0x98c2ff4e439652)) (q (w 0x7ec6ae4e459c16 0x148c6c686ac9c8f 0x39263c587e11b1b 0x220a725c1611845) (w 0x3892726c88707d6 0x3892727cd631aca 0x3892728c333065e 0xd6a729c3210656))) (q (q (w 0x15fc1f74e55870e 0x4400a881e9caf 0x20de41b800b106e 0x198272cc4eb0305) (w 0x2e1435e4e5b90d6 0x397611a8cfa970b 0x397e00a800b039d 0xc8c730ce251ba9)) (q (w 0x2c4514e63864e 0x228e4b480150022 0x2884732c13910ad 0x1ebc5144e678302) (w 0x106c4c347af845a 0x52c7324e6992ca 0xc9c34785189ccb 0x4400a800b0ec6)))) (q (q (q (w 0x38942dd87dd1582 0x39ae199832f0c46 0x321a736c38306b1 0xc9c1368e6f8bae) (w 0x39c619783331c4a 0x2e8c1598df51a75 0x2e8e199832f1ce2 0x2604738c68f11dd)) (q (w 0x39d6046896e9ce7 0x20ba73bc2b90c85 0x39da73cc10f01fe 0x2e8c1ca86bb0d3e) (w 0x2c4564ba39cd6 0x23fa456c011002a 0x23f2735c9c10d1e 0x39ae73586870d16))) (q (q (w 0x39de4ce8687133d 0x39ee0a0814b1085 0x242a73ec13b1095 0x39fe41288710202) (w 0x39e4411810111dd 0x23e46be88ec9cf3 0x9d45088a209d03 0x3a1600880189d07)) (q (w 0x9d2456c9971159 0x546964997955e 0x9d4535845e955f 0x3a0e0448e8294d7) (w 0x3a1e4b7868d12c1 0x3a0a744c0891441 0x12643244e83845a 0x27be04d89ee9d17))))) (q (q (q (q (w 0x26c2314e8d9782 0x3a4609c8bc69d1f 0xea26b5c23d1ad5 0x12643224e938532) (w 0x3a5e22b862e9d2b 0x2b9274cc09b0305 0xd6a74dc2970112 0x1cdc3e64e9d8312)) (q (w 0xb5e17982d70cd6 0x25d442a85670d79 0x1a444c04737930a 0x16e435147cd8d1e) (w 0x19c68e4e9f8b7a 0x2724498406780da 0x86c16349c99692 0x2d263048dc0858f))) (q (q (w 0xa0a68ec00f05d1 0x2fc2750c359062a 0x2fc61e183c107a2 0x2d5a751c2e30cc1) (w 0x231c2924b5783ca 0x52c3448974918f 0x3dc544831a9d4b 0x85c4e8873f02fe)) (q (w 0xd8c66683430e9a 0xe8408f833d05de 0xff40778126867b 0x1b3c36187650dde) (w 0x6041a6859500ba 0x274439f86f514c6 0x1d542a285410a7e 0xe9c646874d0ea2)))) (q (q (q (w 0x27d2077c0fd01f2 0x1a6c1a183fb0412 0x14fc35e8665060e 0x16442ca853d0a82) (w 0x1d443aa87d714c6 0x25fa1fdc3a10d2a 0x119c3ae86490b9e 0x84410b85c903b2)) (q (w 0xc1c34d83430b9a 0x150429f86bd0cca 0x24f41d086950a7a 0x84614688a512f2) (w 0x326c373829f013d 0x17c36186c70d96 0x6045f680f901fa 0x1e4c3878a7102fe))) (q (q (w 0x234204fc5910f3e 0x1b2c14486c3011e 0x85c07c80fd010e 0xd0c0bf81810412) (w 0x1af43ed83070e1e 0xa3404f853d0422 0xd944c283fb0756 0xe8434a836106d2)) (q (w 0x25e449e8459023e 0x3bc4ea409f914a 0x25dc4ba809f074e 0x21b449e8979114a) (w 0xcf40bd8589023e 0x27e34486951d4a 0xd9c4c28e0910a9 0x8046d540ef86d2)))))) (q (q (q (q (q (w 0x1a2c1b1871e8423 0x7b46ff433d8d0e 0x894124827303be 0x16ac5028a1b00ea) (w 0x2a945ed43fb84da 0x28cc4c246e792ee 0x1e7c42a89e11872 0x25ec29e85930f4a)) (q (w 0x2240c046ef927e 0x27d62bf89608fb7 0x1d72704c08910f5 0xdd45fd4ea58a9e) (w 0x183e243860e97f7 0x18da753c19f1009 0xab44534ea99656 0x153c3b24eab854e))) (q (q (w 0x10bc3024ead8aa6 0x140e2818bac9d5f 0x1e8a5d6c5531d49 0x69440247a3853a) (w 0x9d401181c49d4b 0xffc2ca4eb184e6 0x271a759c48b0c6a 0x374c6ff49c784a2)) (q (w 0x26c43d4eb58b8a 0x153c2408b409d6f 0x38ea5a0c5430aa6 0x3acc5a04e3b8482) (w 0x2bc45318b4b169a 0x1d3c3a98755153a 0x297a5a0c6090752 0x31b41ef4eb982a2)))) (q (q (q (w 0x1b2c38d8eb09d77 0x3afe2c189609d7b 0x271c7584ec18902 0x1d943ae87210f72) (w 0x17442e784ff0882 0x18ec31c85950b26 0x1d4c3aa8af114c6 0x17462d587cc8b9f)) (q (w 0x260c34385ab1301 0x18ec34c85948e43 0x1d4c3aa8af114c6 0x271e3038c3e8d33) (w 0x1842582cb050d55 0x6ac42a44418882 0x30fe2a185928c23 0xf92761cd131ab9))) (q (q (w 0x2152762c6cf0ed2 0x52c43d4ec78aae 0x26c0c04ec992ea 0x3182766c87b1d97) (w 0x197a34bccc90d2e 0x31864be88ef0ba2 0x306a664c1470d85 0x3b3e2d58c1b83f2)) (q (w 0x31845138671114e 0x23bc3e6897d0472 0x187e30f864698c3 0x3b462d58ecf1ba9) (w 0x3552769c13910a9 0x2b4c76acc2f04be 0xcc44534ed792fe 0xaa466984cf0a2a))))) (q (q (q (q (w 0x25fc76b8bdf055e 0x3b66251864699a7 0x3b6e3048b030bdd 0x894352858b19a6) (w 0x395c2e44cd38bd2 0x36cc58a827b000e 0x25ec4bf8ad31dae 0x289c66989771db6)) (q (w 0x1a9432f86610b4e 0x17a4112892506d2 0x229a58ac90b18c2 0x3b5c669c2af0552) (w 0x1e8c5194db392fe 0x1fac68d85ef0396 0x1fa43f089e10db2 0x19c46d986090d56))) (q (q (w 0x25e458a8665144e 0xda435288ef114a 0x31842f48225124a 0x23bc3e6864d1216) (w 0x19943038b048f47 0x289c2e8802d0bfe 0x25f4492836911de 0x160c4ba4b159ce6)) (q (w 0x346e33b854318c3 0x154c2a785430a19 0x2d2c5c68edb1d66 0x116468d897f0c12) (w 0x2f7a286c979127a 0x201433284831916 0x192430382b50d56 0x30ba645c5d71806)))) (q (q (q (w 0x19c4355860719a6 0x16542778bdf0cca 0x1652645cc8b08ea 0x1aac687c5cd1a1e) (w 0x25fc30484110902 0x1b1432f4db39916 0x14344bf85a70c12 0x298c6d989611a36)) (q (w 0x1d543f58a9d15e2 0x289c3a6874f0ea6 0x2c12286c977074e 0x143c73c46c58cca) (w 0x22c4e88bdf0306 0x229c402874d0ce2 0xabc15482b51466 0x175c45f8d75051a))) (q (q (w 0x17b2582c93f12f6 0x25d40a5841b0f62 0x19842d384a70afa 0x182436286090cbe) (w 0x15fc4b08b0512fe 0x21ec1b4850d144e 0x1e8c3e68b15124a 0x25fa286c90b11de)) (q (w 0xe9c33b874f1bee 0x19dc4bf46c58a86 0x1ec60d088048f47 0x298c5138bc10f45) (w 0x12da3d1c3a70eaa 0x1e8a582c6631166 0x150c2c3896106d2 0x16144ba858112ee))))))) (q (q (q (q (q (q (w 0x242c28687a3924a 0x276c0d38e788a1b 0x148c3c6870f162b 0x346e0a58663094e) (w 0x37de25e83f90b69 0x164c2c882d1086a 0xd2c5cc85230d5a 0x29dc5638a9d0f26)) (q (w 0x395e2a1870713a2 0xd2c3a2873f1c91 0x1a2c72b89db061e 0x39260a5864d0a86) (w 0xaac152832f114d 0x3b5e45f849e9caf 0x363654e8ac71b19 0x215276dc393114d))) (q (q (w 0x36342a68edd835e 0x6d473c4edf8e0e 0x3b7a771c9db1dc3 0x39244bb8ee30296) (w 0xd3a724c93d11de 0x25f43bf85eb05a6 0xfe42e884bd05ee 0x346c2918591086a)) (q (w 0x24f42a18b990b26 0x1a2c0a5864d12f2 0x6bc4bb42d391de 0x2a745638a7705a6) (w 0x2c544e887930e0e 0x25d4724837110aa 0x21c62b42d390f6 0xa222f5c181069a)))) (q (q (q (w 0x4e476e4b15810e 0x346e72b8a2698af 0x22c724c1ab1009 0x3b440fc8dae9dbb) (w 0x3b461c78393114e 0x326403e8041017d 0xfcc2a98ead0dca 0x120c23085930b2a)) (q (w 0x6ac4538805049e 0x1ddc3c98333065e 0x1c2c4e88a270dd6 0x69c4178edd147a) (w 0x24f409c814710aa 0x242c47788a512f2 0x1e4c5e040418a1a 0x6c44024edf93a2))) (q (q (w 0x3b8e0bf8c051cf2 0x181c2a985b50d55 0x19c28285010b26 0x201405b8b950906) (w 0x3b44417832f0356 0x1a944bd893d034e 0x19e4b0864d10f6 0x10f41fc84cd0b69)) (q (w 0x1abc2c9816d0d5a 0x2154768c5570b22 0xa0c67c820300ce 0x1a2c1688225050e) (w 0x1e4c1a5834d144e 0x274437f8a77153a 0x10468d8ee30e0e 0x15f42c1897712c2))))) (q (q (q (q (w 0x193443d88ef127a 0x19e485850d05a6 0x10c05f805900f9 0x3ab42a981d90dca) (w 0x14142c9845f175a 0x1ddc3c98b950906 0x1c2c4e888050dd6 0x69c0c081ab105e)) (q (w 0x25dc4b080411dba 0x25e449e857d0b06 0xdbc42a850d114a 0x19c485837106da) (w 0x21ec286890b05a6 0x1c3c36c85ea8083 0x1661c78eda8087 0x10647780410f99))) (q (q (w 0xd34033ca790309 0xb4e2478c3e85a3 0x25846c6848314f5 0x16142c3897516ca) (w 0xe3e42a83710aae 0x67c0cb8977100a 0x104286890b0346 0x2c32020c8ef0f9a)) (q (w 0x1744722450d86d2 0x1a946d98c8b12fa 0x23bc4bb8a271d7e 0x1d4c578874f153a) (w 0xa341d4875514c6 0x52c11289750afa 0x1d3439f834b0692 0x104167828d0752)))) (q (q (q (w 0x242c43d892506d2 0x1a8c32b85c28dcb 0x114425285110806 0x29e62048c2f0bae) (w 0xea42e68ab113d1 0x31c41518bf312fa 0x22c2418a7912fe 0x25ec513858312c2)) (q (w 0x25d44bb8369127e 0xb3c402850d0296 0x242c02081a9034a 0x7b411282848a1b) (w 0x60c1898349010e 0x1d344e887390e7e 0xa164778e79074e 0x4e4586473986d2))) (q (q (w 0x1b9439c850d10aa 0x24941b48041059e 0xf7a286c90b10f6 0x1284372c5111816) (w 0x1f3239cc409093a 0x242a286c8ef0a1a 0x1d6a286c50d0f46 0x1334065802107f2)) (q (w 0x164c356843f00aa 0x5b40c0817f0b22 0x1b5c53187e102de 0xd2c3a2873f0e02) (w 0x861b881390aae 0x1022065c0e9147d 0x11d4247897f0566 0x52c2a18c768f47)))))) (q (q (q (q (q (w 0x2c5c0f6831294f3 0x3c45386d3016e 0x28fc17d87090012 0x160c4b0808b147a) (w 0xccc3d18a7912ea 0x23bc0d58805144e 0x21540d38e79105e 0x242c02082cf0042)) (q (w 0x143449e8979114a 0x1f540bf47a390f6 0x6bc2864a3f98ae 0x28fa53cc7a312ee) (w 0x1e8c4bb850d1dc2 0x29e442a837110f6 0x1e8e02082cf1216 0x28fe3d181970a19))) (q (q (w 0x29e63d1819d0a19 0x1f840b680ed1da1 0x1d1439f870114c6 0x25d45b287d90e03) (w 0x25dc2ab868b0b0a 0xb3c477893d0346 0xdc43d1850d0082 0x20bc326890b10aa)) (q (w 0x23bc3e68a3f14f2 0xe641cd88a68083 0x1e8e1d389248a1b 0xeaa51fc5db1af1) (w 0x312c61c4a7994ce 0x172a53dc6230d7e 0x260a558c28908e2 0x86c2864bf38d16)))) (q (q (q (w 0xcc45f94c3f930a 0x322e15482af114e 0x18e42c986070f85 0x1d4c3aa8af114c6) (w 0x123c68dc3ab0f87 0x30fc645897f1b67 0x1044c288ef051a 0x2dac5134c8b924a)) (q (w 0x379c6eb865e9da3 0x261476886b30c2a 0x2dac5f94ed18082 0xa8c24786390c0e) (w 0x1d4c5788ed112fe 0xe641cd81770f46 0x1044c288ef06c2 0x19b45134ed1924a))) (q (q (w 0x2fca76ec6bd1db7 0x3b744c24bf38cda 0x1622771c0411dc3 0x30e4577812f07c6) (w 0x24fc4bd8ee30ace 0x322c7688041130a 0x6a44bb81a5100a 0x25fc1518db287c7)) (q (w 0x20146458ed107c6 0x24940d481a512ee 0x19821f1c041130a 0x121c71a4c47988e) (w 0x13fe27f87649917 0x1af2623cac7188d 0x6fc45386750b36 0xe726d9c2b50552))))) (q (q (q (q (w 0x3b461308e358606 0x27d26d9c2af1b65 0x20140df89f5980a 0x19d413188a7055a) (w 0x3b9643d86bd0d7e 0x15424584c90eb5 0x121c53781070216 0x25dc5cb81810f86)) (q (w 0x27444528979127a 0x4e40b6816f0e9a 0xd9c1d4874f0dfe 0x34c261877e8993) (w 0x25d403c88e113b6 0x29fc2ae880507e2 0x5bc0b684c90366 0x29c437f8ee50a7a))) (q (q (w 0xea43a6874f13a2 0x25e47688db312fe 0x1934477893f12f6 0x24941b38041130a) (w 0x21ec1f188550272 0x38d203cc28d1216 0x261435c80d384ce 0x30c59944c98082)) (q (w 0x19d4359839d0c8e 0x164c021879e8187 0x14f435b864708ea 0x25dc0df80c30992) (w 0x24941b38041130a 0x242c43d88550272 0x1acc24f86468187 0x1044c284c90ce6)))) (q (q (w 0x191a264c97b127e 0x30c26486b70b4a 0xe72061c041130a 0x1ae41338a270662) (w 0x2612264c041130a 0x25822d2c0411db6 0x21c05581811dbe 0x14f4181839d1666)) (w 0x25dc0df85a50992 0x242c43d88550272 0xf8c03c80c312fe 0x993))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,479173073410974450647488144720672986374158),(16,2535548817783202240660741470543901),(18,1425454),(22,9187577560622870315190),(23,13355909257),(32,837769597994115158),(33,130872714015360478022459418),(37,1139543212648267957),(44,869298643206905942),(51,1418650926796947470),(57,65893947393870761792094364),(60,40379195055179428066966588810702561366),(79,67707889223806664147460121),(92,927837191354318991),(93,8707921672962785788108),(96,1139543208487010334),(97,330794507535215848534807960405992952528982),(101,116010960470195),(105,1067458677488173212),(119,73752776878049562263527483),(122,1103480874954039442),(154,123615100178952994481725446),(171,707150362641645626),(179,8043694749126906568850),(184,47193029763942231168648880212066566154),(195,940939013525403965817992208413),(226,1324087979945549830),(227,2170465435547780508135207559380998),(229,23757471843),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(236,14905419600110310195234),(237,873793445264703622),(238,873797843311214726),(245,107214464712872),(249,1468216364308684806),(251,792729753027223687),(259,1017922379652120710),(264,130304410247341),(276,2028466291749516060052333485178886),(280,1585320400987488281),(281,10994736874783114616842),(292,837765199746654346),(293,1053937981860438154),(294,1053944578930204810),(299,124523344187269095199424524),(320,56826413428426639160983694),(322,30243507041522034906717425104067117087),(334,123616834470152191827386402),(354,864788446912544912),(355,1080969475564880044),(356,1080969475564880016),(357,874060931337305936670510252112),(360,18136064199188363872485390),(361,12987070839973862924305),(363,36272091640008663909163026),(372,837769598330101906),(373,1089971177462849682),(374,8929061901822569136274),(379,517249969341432039186687935647780430217282),(383,12322934001327489499150),(413,136352328237229),(414,2454436501159933558788927737159714),(416,136351657074840),(424,9335174031210683580598),(427,6936818042713054355603),(448,1139544311153000629),(455,4929066288401898785232838732505105),(483,1585333595798167632),(485,14794739153262386675778),(487,1135039063264878779),(497,40379195055179428066957572265531875414),(498,1468220762355195910),(500,7674777890850203615367),(501,133606434652190),(503,113263121064070),(509,6125901792013389058371239960510511),(512,42041805158762564721035490984786788508),(516,136905372598448),(519,119310502117542),(520,111225787599529900205940815),(521,1049431082355728518),(522,282280554095039643588122443794),(526,1121529911972421813),(527,12175256455500821782538),(528,12175328513094859710474),(529,12175328519691929477130),(532,3210026229191600709646),(536,981897982156300426),(537,1053962173263995018),(544,2515288693821595332952751874785324),(554,8154384215269987958920),(562,100952906505339994402013198),(591,8892357587952331268290),(596,58639839069354977142349958),(598,9187505493132019597506),(599,12470512451469814947858),(603,119860996235410),(604,133055538421906),(611,1121529913046376658),(612,330791682925724805588578048823189111513174),(617,76473561164692741804105885),(620,133605831155925),(621,76473265980763713637466300),(639,1010195645752699359689353789506),(641,1585333595798102089),(646,1139514620849135702),(648,9187505488733100589209),(651,136354476007576),(652,819754099772031030),(654,124258706972807),(656,7600923336362504347663),(665,547230857286301562250231775387),(684,2515266406971510306941989988876316),(688,8412710713539151020189),(693,8412728729037172129949),(695,13429788193594314203180),(700,1135030266232520860),(701,1589832797848731696),(724,262466865186225991416331452422),(726,16242262243),(730,297140974714950986839901093940),(743,29324744180276378778952282307932850916983050731567),(744,15772442679),(745,931039717331005828322908766248),(746,1621361843598065704),(755,1117024664621220008),(757,777512789361363335492502020122),(762,127556637876359),(769,74055672631994578025996458),(775,13577366650333038387277),(776,106112603570204),(777,13429788193594314162220),(783,72846451650951326635409584),(788,1135039063399416012),(789,1080994218401956012),(790,1135037413930442924),(791,1135039063399170220),(805,1094478076094898330),(821,13724918087124272185396),(827,75264524164657480039145532),(830,76473598022154291630325941),(831,9150688575525389566132),(832,1080977166776803345),(833,76171514204266814009647305),(834,1135043461982617780),(841,1837534626315943990),(843,4612231007314788229180),(844,11843354693005361152048),(846,8117274542246028476477),(858,1139547610761617589),(865,14351864145614343323654),(866,616531922444022465032723374140),(867,14499438098204019736582),(868,14647012050793696149510),(869,14315123789751604543522),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,3449143),(874,3023169),(875,3514655),(876,3547451),(877,3579064711052628901902),(879,3350793),(882,616567590700018542028781011097),(883,74961665642046458440458288),(885,3481873),(886,3547409),(887,547229947234174516816582762544),(890,3449113),(891,3547417),(895,3416349),(896,428776553941988035361369268760574727241753),(897,3547421),(898,227051231690766),(902,16644833376),(903,3547423),(904,14499591230488700059682),(905,14794739135668052885538),(906,14499591248083033849922),(907,1801505829296980022),(908,846779546028261515),(909,3186983),(911,18943669321190374361728577888852500514),(912,136355214286934),(914,127557241856135),(915,1819520227806462006),(916,11179569179659203764238),(918,3481903),(920,3547439),(921,14647165200672710262850),(922,124825538748690652589318155),(923,9002857852875968266268),(924,616567590700018536529611923601),(925,157786428899408),(926,3547447),(927,3383611),(928,1364623676401860634),(931,14020088509751603503133),(933,80273610948675),(939,508963937866752048),(940,3318091),(941,2028448957264014187361744988487686),(942,14942313105852063088706),(943,80273610948709),(944,9150422813659485626426),(945,1089951383434608754),(946,15052993570294320398402),(949,3187019),(951,1080944184179867760),(952,1116972981198831736),(953,3023183),(955,3481935),(956,3514703),(959,282280555275775397087943393298),(962,23287308348),(963,2842911),(965,3514715),(968,1053922586415644778),(973,1099011914909311159),(974,125903880405126),(977,175934746050620),(978,29319845686888028321480733),(981,297137347420929252496962289698),(982,2974017),(983,32644945066125572801159182),(984,123705729138704),(987,1058448728514674830),(990,136355885244595),(992,202866405605456),(993,97025631923314147166126128),(994,175930249584693),(998,1982519),(999,1099011914909565140),(1000,71032804572534009650282690),(1001,2292152473388911681105456876044358),(1002,1292566082363998234),(1003,3449209),(1004,11585118278274758623261),(1005,1288055334031802385),(1006,1026919683100868776),(1007,10551947485560669724697),(1009,209463475404888),(1010,175926223003677),(1013,3383659),(1018,1053937981860438171),(1019,8670987639222433071242),(1024,8633918497494601515146),(1039,684627416971264024),(1040,16617053857906804222948496783695994914),(1051,810742502202212376),(1059,4169432588351825117201),(1077,1053958323832209555),(1078,123155503849561),(1094,71032029768738970384302251),(1095,1012662457632960654842441908230),(1097,819735405792378934),(1099,837768498281513018),(1101,864771402066083904),(1102,136904365957321),(1103,2312358119223893354409706884513798),(1105,927840490828922958),(1107,98967590600790),(1109,981864992377716826),(1110,1008905284121591904),(1111,10551947485560401289245),(1112,133605831188693),(1113,133605831123122),(1115,4169319985712931749905),(1117,2914918868503522131982),(1119,1121529914053107925),(1121,1135006073687965820),(1122,73449401725068866288173190),(1123,27808651491857247890653210),(1126,596757225045801650684908077250),(1129,76473745654662473696542925),(1130,1139544858761240749),(1131,4169450602750334599185),(1132,23689961520),(1133,4612208489316382900253),(1134,4169432588351825379376),(1136,12765561280206010277917),(1137,74962367014719950161510598),(1185,3121499),(1188,136905372598441),(1189,1292583126337929242),(1227,1589797059895312398),(1251,133606434250795),(1252,8855301942176215605295),(1253,12322934001327489499206),(1254,827018908498896205596313862214),(1255,1026942225639678146),(1256,3383583),(1257,2629919),(1258,176473696845846),(1259,1139544312226996437),(1260,9150666047626010296409),(1261,1288079525166702614),(1262,86447346669393529881427990),(1263,846779546229465235),(1264,3547457),(1265,29058670640),(1266,19260776496),(1267,1094478076094898203),(1268,133606435258566),(1269,3383599),(1270,2892063),(1271,1589814102325452822),(1272,3579064711049407283214),(1273,157786428866640),(1274,10552550967359102468113),(1275,100617260703894),(1276,3579064711049407315990),(1277,1445681871819456550),(1278,86321931141150),(1279,15839617219),(1280,9150666049830000328902),(1281,1508768004556062768),(1282,133606502392010),(1283,96768768458887),(1284,124828527693181698831540238),(1285,309519165923712734181814820878),(1286,103366643761179),(1287,175929444278319),(1288,2482463),(1289,8855139778499468304443),(1290,136355548889175),(1291,14315123807345938333762),(1292,100617259638807),(1293,133606502391978),(1294,1585329197751664657),(1295,136352327458880),(1296,1288079525166702606),(1297,13288915049),(1298,16644489303),(1299,2031798),(1300,11142315338119512449038),(1301,747772005199160331514836926478),(1302,12987489700029586481232),(1303,27649384496),(1304,8965991420966902775942),(1305,1441220604597854256),(1306,138555110105300),(1307,13577348635934796931113),(1308,166578092195854),(1309,102816283074587),(1310,1288059732078305294),(1311,1139543212647907497),(1312,139104596893867),(1313,2398346977998698528794),(1314,292766965087748138),(1315,562985691509047338),(1316,1139543212648366288),(1317,2398346971951317434382),(1318,127558516924591),(1319,1121528813534503087),(1320,1139547611231568050),(1321,176473696813070),(1322,2398346971950243561486),(1323,851266649557827642),(1324,1589839395724034140),(1325,4612172460518827057181),(1326,1121530463808848073),(1327,80273610948694),(1328,262473514573395310948597170186),(1329,3514721),(1330,2892097),(1331,176478126571600),(1332,3579082725450198777904),(1333,24181431311148993462222862),(1334,563009333223759931),(1335,3579082729848245289008),(1336,3383643),(1337,2892123),(1338,2842939),(1339,3416379),(1340,436899746759057456),(1341,626470506071623299811903905949),(1342,1134987379708313724),(1343,9335079445721964413122),(1344,10604142622),(1345,16241639454),(1346,100617126535338),(1347,64080595611984007657504902),(1348,1414228693312036890),(1349,16980418780),(1350,16913465468),(1351,136353267761230),(1352,105565330792512),(1353,12886392896),(1354,12215107614),(1355,138550679928919),(1356,100617260753046),(1357,9335079443522806939842),(1358,3416445),(1359,16980418748),(1360,16644522042),(1361,16644292638),(1362,136354475475033),(1363,9335151511563212128460),(1364,133606032556210),(1365,16309330098),(1366,103366643826827),(1367,8929251051358054056050),(1368,1017927327051800742),(1369,1062978718233223343),(1370,136352328237120),(1371,133053792575552),(1372,16241918016),(1373,133055940132951),(1374,123157516910679),(1375,15033876576),(1376,1139547611231699122),(1377,3383631),(1378,2892111),(1379,3416411),(1380,133606435078322),(1381,1135044010932404336),(1382,1139547611231748312),(1383,2744607),(1384,2951834874649078054926),(1385,136904834941014),(1386,1139543210634641553),(1387,2031845),(1388,127556637876399),(1389,100617059385486),(1390,1134992872366907451),(1391,8929061886975671803965),(1392,1139544861915447469),(1393,1597606),(1394,292760366138703886),(1395,8892357580805304344770),(1396,8265123215508995563547),(1397,16309330130),(1398,1094477525197996179),(1399,132505715417264),(1400,3481969),(1401,37782510941183410327478320),(1402,1135030266030686301),(1403,129206173802669),(1404,94905289007702009469853725),(1405,175926222905361),(1406,1026942225236975816),(1407,3023211),(1408,9298244509314483323049),(1409,24361050172),(1410,1094498968896159890),(1411,12550840474),(1412,27649384508),(1413,1445688469694595098),(1414,292766965087748122),(1415,16616688732438838669006218255830958086),(1416,2028404384168011861222355525255174),(1417,2398346971951317467150),(1418,96768768655375),(1419,6862977020473640075402),(1420,87421711204368),(1421,87416945999888),(1422,21476384833),(1423,9150422825756194070571),(1424,102814672461867),(1425,9298280542513911234761),(1426,129207784136843),(1427,72846488503903778604712080),(1428,129207784038539),(1429,24763703344),(1430,9335174030106943537182),(1431,3481963),(1432,139104060407989),(1433,103915594293390),(1434,96218677321870),(1435,11585073225236054728730),(1436,13355929156954310008879),(1437,3416427),(1438,139102986403949),(1439,132506990543049),(1440,170159960976375138586196315947073758691338),(1441,1139544860908855483),(1442,8560226104488653357120),(1443,1080959577744744497),(1444,109412398870107956040917039),(1445,14020088508102268911676),(1446,13577366650333239574576),(1447,7084252354570109820987),(1448,8855301946026721869968),(1449,7084401006900703273116),(1450,13356465095208189386826),(1451,136352328163480),(1452,8412710709141372993730),(1453,7084401006900636123292),(1454,9298280542513307254996),(1455,1094477526070509718),(1456,1094477526070542490),(1457,869297544030929050),(1458,981870486445580315),(1459,9039899997201130422428),(1460,119310837670022),(1461,1139547611231781084),(1462,1139544862318100653),(1463,136905573990569),(1464,6715398548333900587023),(1465,157786428899416),(1466,3579082729845963309078),(1467,1288077324264357913),(1468,1094498968359362743),(1469,3394610777814538117142),(1470,37781330205426611837419534),(1471,14027399334),(1472,134156727967954),(1473,1292566082363932698),(1474,139104597278893),(1475,3579082731499056414794),(1476,175930249584669),(1477,846779546229530781),(1478,13356005721448725102666),(1479,1585320401323089943),(1480,32342381650910976496230442),(1481,3579064711049407315982),(1482,3579064710499651502097),(1483,1288061931101593622),(1484,12765709902292852490266),(1485,1044959372189958338),(1486,3579082731499056414746),(1487,1121528813534429337),(1488,3579064711052628934726),(1489,139104932995265),(1490,13577312604388730871887),(1491,73450914385104509913620614),(1492,132506319249577),(1493,4612208495364301086808),(1494,122408351372412926619615298),(1495,157240564899862),(1496,1094503917638238408),(1497,190771777732688),(1498,194065882890262),(1499,194072191442973),(1500,1657439569421631592),(1501,563003285641371677),(1502,1012721393541574235948121702410),(1503,134156727500883),(1504,1585329197751697487),(1505,193528609906780),(1506,13577312604388260962352),(1507,1288059732078313497),(1508,5132066196407620016681475903127746),(1509,1085496717980573866),(1510,1288077325875011610),(1511,1017914133046411399),(1512,15571108009),(1513,16711958697),(1514,127558516924585),(1515,136904365760681),(1516,1121529913046130869),(1517,436897547735801904),(1518,846779546028163211),(1519,136905574195416),(1520,129758143275051),(1521,11584965138294637936671),(1522,134156726722611),(1523,19260776508),(1524,1121529911972389045),(1525,1360181098931675150),(1526,12765561280205473407007),(1527,29058670652),(1528,138555110088899),(1529,1139545412207296567),(1530,3579082724901046706193),(1531,193528878342224),(1532,8265136760399987286172),(1533,123617277192009961460531234),(1534,1139544312227045589),(1535,1288077325875011598),(1536,8043492043707663343646),(1537,136905372827856),(1538,1288072926217846801),(1539,9298212923638247186507),(1540,193528073035864),(1541,1121529914053034197),(1542,292766963208503318),(1543,104576695564619044209549341),(1544,2951834876848101343249),(1545,10551947485558790660121),(1546,106397794988025603334725646),(1547,4612122915974116933661),(1548,3394610782210705539094),(1549,136904365695145),(1550,1058448728716075162),(1551,1139544860908806301),(1552,9298253519816232632522),(1553,7158129430352400441490),(1554,13577366650333239771216),(1555,9298280541963685331113),(1556,37782510941179012280967216),(1557,1085496718383251629),(1558,12765709898993713274909),(1559,136905372827824),(1560,9335169527061367455956),(1561,1062978719844114637),(1562,176478126538832),(1563,29059686465),(1564,9335079443521531822237),(1565,76473265980758765432438941),(1566,133606435012778),(1567,851277646889189462),(1568,14020088505352482938909),(1569,14020088509751939129436),(1570,132506319397062),(1571,126039519800405633884971034),(1572,132506990485703),(1573,132506990485680),(1574,21476286529),(1575,1085495067505336465),(1576,76171477315286115313942738),(1577,199567870754904),(1578,1139544311555612853),(1579,8301904075180340404251),(1580,1085496717980950733),(1581,1585329197751664719),(1582,4612208489316651565116),(1583,176478126571608),(1584,13892272214),(1585,23689961532),(1586,1860098251903590414),(1587,1504313885569187919),(1588,508960090112925713),(1589,133053121486902),(1590,15168250022),(1591,29319845722916825340444701),(1592,37783101309046965024546833),(1593,1585335794821431325),(1594,75264524164657480039145531),(1595,3579082725447916797974),(1596,1139543212648243401),(1597,846779545692643467),(1598,927825092632322126),(1599,1085463728873414798),(1600,1058449279075852442),(1601,1135039612953690313),(1602,136901345656862),(1603,1044959370579132584),(1604,1139544862318362829),(1605,153824247165813226898073070772647151149090),(1606,4464548965583463874585),(1607,75264524651118265860980930),(1608,1445681871819456526),(1609,1044959372928204994),(1610,1099011912359174291),(1611,616566986015765833424005963970),(1612,123615100291544634567647238),(1613,117269494144196338226946082),(1614,175930249584699),(1615,9187564040476931244226),(1616,10883876259756947619846),(1617,1139539913106481325),(1618,1139547609687875765),(1619,73146948904729977818603690),(1620,76473487157030168680571050),(1621,13288415331),(1622,842273746773524627),(1623,842273747780214938),(1624,1139540462862180509),(1625,1139539913106366621),(1626,4611978784841981575194),(1627,136905372827817),(1628,1139547611097555113),(1629,932341891634380945),(1630,1139531665762648237),(1631,122407096840658888262115334),(1632,626472924476854024459007885506),(1633,29319808829428677921341469),(1634,133606435135689),(1635,136905573990601),(1636,963137300016918435382201303046),(1637,8966176069101918019757),(1638,175926223003701),(1639,1121523865732169902),(1640,1094498968963268755),(1641,1085466478122491990),(1642,279803768724232382397687652426),(1643,122105197422654854925770786),(1644,1094478076094660755),(1645,1139531114798727325),(1646,3579078226249758515226),(1647,1139513521471725722),(1648,792729752825897095),(1649,1058449279075868826),(1650,133606435135701),(1651,1085463729074946190),(1652,119861331779730),(1653,1139544860908757171),(1654,8633913992245169733770),(1655,127558516859049),(1656,1094478076094881962),(1657,8670987648019868237962),(1658,4169401058206027431950),(1659,1121529913046163637),(1660,96768768688297),(1661,103366643761299),(1662,1288079523287638030),(1663,1360178899908419598),(1664,8265082710607321956496),(1665,9298023808193931911324),(1666,8966135548799832473746),(1667,6567734513308464062525),(1668,4624869764775942602002249773301894),(1669,1085495065357689003),(1670,129206173147179),(1671,12987629288527217041488),(1672,1541626551262151097847801211600902),(1673,15167774855),(1674,72846193324476700395323568),(1675,824246153117778006),(1676,136905372745894),(1677,76471494575357099667628080),(1678,837769598330101899),(1679,129207784546474),(1680,100065222516752),(1681,711647911263723535),(1682,927828394320977935),(1683,13577312602188029493265),(1684,4169256920474741555214),(1685,8264843975289668640829),(1686,8929034874177625145458),(1687,14631223386),(1688,7600896314770914394139),(1689,15033172023),(1690,8412584591307564245134),(1691,16912924796),(1692,564559297937638673671957897362),(1693,8412526042313250930856),(1694,846779545692659851),(1695,7158183480145401471146),(1696,7158183480145401471149),(1697,8634085116382599127127),(1698,810742502202261534),(1699,1661872248267030542),(1700,864790096045736000),(1701,58035339234529919429312576),(1702,72844938756707061037490322),(1703,824256600088977543),(1704,1135043461848514738),(1705,7084337941660231131200),(1706,9298244509318241452204),(1707,72844938756707060769087634),(1708,102816283992218),(1709,7637699726526800527495),(1710,124258639724678),(1711,133606434980006),(1712,133606435258534),(1713,12550840490),(1714,11745444009),(1715,121510666330258),(1716,76473561196211341052076178),(1717,1139539913509134509),(1718,1139539913509036205),(1719,842269349196808334),(1720,1134992874514653275),(1721,8264857502583775559738),(1722,72846340947976033335263408),(1723,1860030631871332366),(1724,1139543212648366256),(1725,12322906976431257542726),(1726,12322906976431257542670),(1727,986391685037899935),(1728,11140931683),(1729,1139547611231781052),(1730,9335151511563211866284),(1731,626471413208682846405227020459),(1732,15167963241),(1733,71032730812578761746538634),(1734,1032515441575152628765896966170),(1735,1630427866926506026),(1736,1080994218401956011),(1737,8633787863964255625246),(1738,623994626140594960057253593254),(1739,121510196109458),(1740,123709286932626),(1741,36574175493945280184918033),(1742,124256626532487),(1743,100066162040862),(1744,96768768532615),(1745,8929233021562488823895),(1746,5132014193555540396952963253641382),(1747,1085496717980590253),(1748,8265100726655300206736),(1749,130303873360038),(1750,70729023428980979902275750),(1751,70729023428980979902259366),(1752,128655344132265),(1754,10604191774),(1755,139104597278901),(1756,139104932823221),(1757,12765628834750780792858),(1758,72846193301957052991029393),(1759,1139544860908757149),(1760,13355929156955920621615),(1761,8043492053604476100638),(1762,8043735295270669844679),(1763,96768768655499),(1764,129203220398110),(1765,8043708269824413597895),(1766,7674498634683864121393),(1767,124258304319667),(1768,129203220455454),(1769,128104850071694),(1770,9298276039463032750258),(1771,8375632554165831827623),(1772,136904567423128),(1773,123159866613912),(1774,563013731270271005),(1775,9335119983613550919734),(1776,8744765612167649624208),(1777,9298086833846011830353),(1778,7600761199081552486428),(1779,8744810635517526139046),(1780,68915892985501815422681256),(1781,4929100957977402469016370397888576),(1782,981899631557959818),(1783,1058471821681836238),(1784,129207985979598),(1785,76170591479687581155328059),(1786,16175112368),(1787,2434178864865062983163352722194484),(1788,1094475325906346131),(1789,601696894284332867983982583872),(1790,13356005721448725102634),(1791,1117024664151195814),(1792,8707921672960638042284),(1793,8966180598540001484974),(1794,58639654547857848767987850),(1795,8265069165717538734161),(1796,711616023278788623),(1797,9298240006267967209642),(1798,1116991675178483832),(1799,15033327712),(1800,12765628834200420999194),(1801,13355924648408021327914),(1802,8043492070650799120522),(1803,70729097265498520043225259),(1804,8892389116999019921579),(1805,332155970161831553097925803421914123976860),(1806,9298276039463032807607),(1807,1139543211641372845),(1808,76473708765689468830515373),(1809,1067456478330634413),(1810,124806650757288),(1811,103366643826731),(1812,8412557571359201657000),(1813,564559297457987292910505246854),(1814,68915671624569631903293594),(1815,788223404419457159),(1816,869281600037437456),(1817,1094478076094898346),(1819,9335169527061367193780),(1820,102816283967549),(1821,842270998598623371),(1822,824254950485901447),(1823,851276548451647627),(1824,1657454962584387632),(1825,8670987630975357599883),(1826,9298240006267967250602),(1827,1017926777765699718),(1828,106113408876560),(1829,66195846802871445708161179),(1830,86869069873182),(1831,1022419931495760042),(1832,136904432951468),(1833,136904432869548),(1834,1139513522210095258),(1835,1121502421967036502),(1836,1288077326948753422),(1837,73753441168057331587858579),(1838,846779546028318867),(1839,68915929865476964667949194),(1840,76171477315255875388407976),(1841,76171292622636806326075564),(1842,981870484633411611),(1843,10552519480646496935950),(1844,8265123242997524987979),(1845,16644980918),(1846,1139516821147631786),(1847,9187564040474582171816),(1848,12214755414),(1849,16241836118),(1850,8929151935873978343439),(1851,136355684024416),(1852,100065758928919),(1853,711654509138894875),(1854,6862891406993494630427),(1855,837756402310529047),(1856,827014676003959742973000204302),(1857,32342123247851515010080785),(1858,564555065922452710034360025104),(1859,16242032718),(1860,10551947470166701629457),(1861,1085495067438088337),(1862,34155733486838173420216342),(1863,12322780866295170981919),(1864,10551803352778528759833),(1865,1441214007528095791),(1866,8892393620597305114769),(1867,1135039063398908045),(1868,1288072927291629590),(1869,292759816382890001),(1870,103366643826847),(1871,16711983320),(1872,6936818045462236225706),(1873,1099011913835569335),(1874,86321931141136),(1875,106113543094288),(1876,508966138500620336),(1877,810745251450986582),(1878,123315045737123898500644930),(1879,1058470171944239243),(1880,91284746309640615218200616),(1881,13578388967448719925321),(1882,9150666048727065870478),(1883,711616025426518031),(1884,6899789433930282745942),(1885,8412733227689265610918),(1886,50180385215554181418736295569766285346),(1887,14697545806),(1888,986350447311372369),(1889,124258639724687),(1890,212947450041573385342862573574),(1891,702630267856855126),(1892,981871585957208091),(1893,1288072927291629594),(1894,10552249226187290042394),(1895,1121529913650045097),(1897,702608824829468699),(1898,76171514199766513990631595),(1899,75264598474123358590607554),(1900,1085497267669303441),(1901,139104664576182),(1902,1139544311153000630),(1904,8966108515107171434582),(1905,73450360955760151308394582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16963a689d113e9 0x6cc40282a30752 0x1e4061897f0992 0xf8c42a83670272) (w 0x1e6485887b124a 0x15da061cc4b1535 0x114c33084d10a52 0x132676d8edd0d76)) (q (w 0x6cc40285a50f45 0x1044c280790992 0x215409c892506ce 0x1e6485887b07c6) (w 0x2efa1f1c5290cc1 0x2fcc35e44c98cda 0x25d42b385a5987e 0xeac3a689d113b6))) (q (q (w 0x1ace477828d130a 0xe8c3a689d1178d 0x1acc42a83670272 0xe8e477887b051a) (w 0x60c04382170511 0x14341d3874d13a2 0x2494020898506c2 0x276c62387068d67)) (q (w 0x14f42b389750296 0x242c3598edb0d7a 0x1ace73c8041130a 0x1aca4facdd71bcd) (w 0x20bc43d8e790746 0x242c020892500f2 0xd9c5f38e908d67 0x1e441786b310aa)))) (q (q (q (w 0x21ec49288ef1216 0x14341c088a680f3 0x2efe2a288e08d67 0x39ca5f9c615185d) (w 0x188c4534c3f80f2 0x1af419b850c988f 0x26147398a270cda 0x99c5ad4db38082)) (q (w 0x289c3368b6b0d7a 0x30fc4c28db31ce6 0x1e44c04b5b8082 0x23bc48582cf05aa) (w 0x39e41d187cc80f3 0xa14477882f10f6 0x1f54748428590f6 0xd8477043a38272))) (q (q (w 0x1e45ad8925050a 0x23bc3e6890b0082 0x12f421a875a850b 0x41c085805f0fab) (w 0x2fb429185910b26 0x1e2c53189db1442 0x52c1a587450dae 0x15c44ba83f112ee)) (q (w 0x25e449e85671872 0x21ec49f88a512f6 0x4e45854b5b8a7a 0x23bc5ad88550f46) (w 0x1743ea47a390f6 0x16442c981070216 0x6041a78bed0a46 0x1cfc5388a6302fe))))) (q (q (q (q (w 0x52c3a6875513a2 0xd3c53a8bec8fab 0x42c361805d00be 0x52c0bf8181020e) (w 0x1b2c14f8ea480bf 0x22944bc893d00be 0xa7c20d849080bf 0x76414e877d0466)) (q (w 0x1d743b287150e46 0x164c03284bd086a 0xd3c5f685230b22 0x274453b8ac70f26) (w 0x1f541d5805f0e0e 0x25d41f889770296 0x21542b38c390ae2 0x1e8c1b2836706c6))) (q (q (w 0x22944bd8979127a 0x249413688ef127e 0x208202fc53d10f6 0xc4c2c88365097a) (w 0x33341d584350a46 0x2b1c3698793074e 0x1c244e887d518ee 0x52c4ed8b7b0e0e)) (q (w 0x15c44ba83f112ee 0x25e449e85671872 0x14f449f88a512f6 0x21541b383a280cb) (w 0x17c4178e7900ca 0x23bc4858079050a 0x21ec4928041130a 0x1960378a5e80bf)))) (q (q (q (w 0x27d203cc5a51309 0x1af42e883990736 0x289c3368ac116d6 0x1e4020898511de) (w 0x242c16782d51302 0x1e2085c04111de 0x23bc3e688ef0082 0x1af467c850c80f3)) (q (w 0x289c1a4866d044a 0x1f3402089851216 0xe9c3a6873f00f2 0x1e649288ef0216) (w 0xd844778ee30f99 0x15143d2407980f2 0x8ce33686bc8217 0x289c3e680d316d5))) (q (q (w 0x1e4020898511de 0x34e6318bc080f3 0x1e4142c2330f99 0x1044c288ef144e) (w 0x20142418a7880f3 0xe8e14682b5053f 0x18ac3e685d10f9d 0x1434453867b0d76)) (q (w 0xe8c14f82a7055a 0xa3429e85730aea 0x25fc15a8804853f 0xd9c3d280d30906) (w 0x14f4146829f10aa 0x312c35886a281a7 0x2e9214fc5e115de 0xd8c3d58d830c0e)))))) (q (q (q (q (q (w 0xe9c12982a106c2 0x1f344f08af10756 0x25e45e0879f0f32 0x229a150c695114a) (w 0xa844bf43a3866e 0x25ec61c83f1053e 0x132214fc53d127e 0xd2c5df8981059e)) (q (w 0x2c2439f8a71166e 0xa7c42a8b6506ce 0x25d44bb8a2701a6 0x161c2c2858112c2) (w 0x242c492805f00f2 0x17e020898511de 0x1e61108d791b61 0x311a069c8b71009))) (q (q (w 0xccc453429f80f2 0x289c1c883950543 0xa1402f8041130a 0x1044c28a2711de) (w 0x12462c38960850b 0x31da264c395114d 0x25d4402814b091e 0x21ec29e85670356)) (q (w 0x25845208cba8b4b 0x31dc4c084810cda 0x21540dd81391ce2 0xcd44538e790b4a) (w 0x25dc72b8333065e 0x289c5d1897f1216 0xa1443d853d00be 0xa142cd8041130a)))) (q (q (q (w 0x6345208286850b 0xcbc45387cd0cda 0x289c14283331cae 0x23bc020898500be) (w 0x9cc18683488083 0x19942778bde80bf 0x181c23a86ab0b2a 0x25fc5698c2f0c92)) (q (w 0x169604d8960850b 0x25fc56988bf1ae9 0x25fa358c93f12f6 0x271c35546d38532) (w 0x27ac39f8a9d00be 0x28cc1b4874d0e9e 0x2b4c66747238f9a 0xb433287230532))) (q (q (w 0x23444c287cd0ba2 0x1cfc02f472391de 0x1d34519477d93d6 0xce23d1c3690efa) (w 0x11440f284a10dca 0x30bc6138d550c92 0xa5c4bf8ad3100a 0x8b43d1828d0532)) (q (w 0x289c3e6872312fa 0x23bc485893f12f6 0x24944c2804111a2 0x1c8e14b87b08dcb) (w 0x39223d1c2c31d15 0x69c41747a58112 0x25f23d8c6d7147a 0xc3c0c147d5845a))))) (q (q (q (q (w 0x1cbc53b86d70692 0x392442a430f8e56 0xb4456981390536 0x9e40f683110b8a) (w 0xb462e8830f04ea 0x1fdc00784b71a09 0x22741ef84250b06 0x19bc168809b12c2)) (q (w 0x24fc4bd85d1005a 0x1b9402088d11216 0xcd441742d191de 0xd243a286d7147a) (w 0xc3e1878279061a 0x20864bf8ad31d15 0x1d663d08759083d 0x2d2c0e584370a86))) (q (q (w 0x2cbc3f08b490be2 0x2c3c1a487430e7e 0x20843048291052a 0x22944bc893d051a) (w 0x1d640e5429192c2 0x37042f884430a86 0x1f8430682570d5e 0xbbc24587aa84af)) (q (w 0x229c3048b4d0c6e 0xb0c15e82b712fe 0x18da14ac8a512f2 0x20843048b491b02) (w 0x1d0c5978257052a 0x9cc02f81ed03de 0x1efc4b0864d0d2a 0x52c630405f8efa)))) (q (q (q (w 0x17c3958a77069a 0x2244b088050522 0xc3c04780950136 0x10446882d112fa) (w 0x1934372890b130a 0x1ec4397405f91de 0xa460a18cc884af 0x1b2c1488067069d)) (q (w 0x7c4188830d03de 0xa56304863680cf 0x24f4033825704f1 0x23bc46888a512f2) (w 0xdc442a836d06de 0x17c1b888550f4a 0x242c4c2804111a2 0x1774667405f8dca))) (q (q (w 0xb43378d1f07be 0x8b44be80678ba2 0x24fc4bd805f044a 0x10446888ef1216) (w 0x23bc51387cd12ee 0xa34358405f90f6 0x95e13a829b04ea 0x215412b83710e81)) (q (w 0x6dc40281af0112 0x19a12bc87b18ae 0x25f4477893f12f6 0x289c12b8225045a) (w 0x1b9402f898511a2 0x23bc3e6890b0082 0x65c2c28b6480bf 0x1b9402f890b00cf))))))) (q (q (q (q (q (q (w 0xade2ab870084af 0xadc1a582cf071d 0x201442a882f06e2 0x24f40cf8197033a) (w 0x150c35642b78c9a 0x242c12b82b6857b 0x25dc372805f130a 0x23bc3e68a270d2a)) (q (w 0x17e372805f0346 0xa3414c8c2f12fd 0x8b42f782730c0e 0x95e2d385ab12fa) (w 0xade3be874d0749 0x2bbc267862107bd 0xa644bf8bdf185e 0x25f411682b7051a))) (q (q (w 0xb3c56086610ba2 0xade336893f12f6 0xb4647785d106a1 0x20145ef88211925) (w 0xa6414b897f15a6 0x2cbc1398257051a 0x8b41a487430e5a 0x24fc15b82d112fa)) (q (w 0x291212bc66d11de 0xadc168897d045a 0x10446888ef1216 0x19e457342b780be) (w 0x23bc15b87cc861f 0xdb62d58350856f 0xade49282b7144d 0x13bc4be8c531b81)))) (q (q (q (w 0x1f3c35185a70b56 0x15cc61c85670bba 0x360c11986070a7a 0x25dc49f897b0cda) (w 0x21541b087cd06df 0x249415b8a2706ce 0x10446888ef1216 0x19c43d42b780be)) (q (w 0xe44264406782fa 0xe3e5bf8b3e82fb 0x110e20b842b08c9 0x2f0a232c3951ca1) (w 0x17743d986a314c6 0x134430383df1b82 0x1af46c1853d08a6 0x2b0433085a708ca))) (q (q (w 0x25f4336893f12f6 0x37043038d828993 0x1af2232c5a708ca 0x32c32e460d9536) (w 0xd243a18b2f08ca 0x25f4116866d059e 0x2344485805f06da 0xadc1b684c90082)) (q (w 0x104468805f12ee 0x23bc3e68a271216 0x25404786cc8197 0x1b9607482e88d63) (w 0x18ac560865d03ca 0x1cbe33986bc8e03 0x25f422984650e01 0xdb43368d830466))))) (q (q (q (q (w 0xd8402088d11216 0xadc02f8ba30196 0x6c473c4465944e 0xa6c402819f10f6) (w 0x1322033c06704ea 0xc4a264c7cd059e 0x13241a780670e7a 0x25f411686d912ee)) (q (w 0x11943da873105a2 0x2e8c4bf88ef0f9a 0x234415b8a2700be 0x1b32033c90b0082) (w 0x1d241bd813f027a 0x21ea09fc1d90e26 0x215439b814b032e 0x7c40f7813f06d6))) (q (q (w 0x93c264834f00ce 0x1ed4116862b0db2 0x8cc232897d08a6 0x1f34168866d1b06) (w 0x25e449e8a271746 0x2344477890b114a 0x25dc02f86a50082 0x32c1b082b70742)) (q (w 0x32e30a864680cf 0xa5c4bf88050946 0x3aea09fc28d0532 0x21ea0f7c5ab0ce6) (w 0x15f44ba41f19cf2 0x15c442a42b78296 0xc4e1b083670466 0xc4c477830d04ad)))) (q (q (q (w 0x249415b8313161a 0x23bc48587cd10f6 0x19c02f804111a2 0x1f543be4257944e) (w 0x23bc1d2874d05a2 0x1c8c02f890b0626 0x2494513806704ae 0x23bc3e6804111a2)) (q (w 0x29fc2568cc68083 0x229c6c182330c4e 0x25ec197833302fa 0x19c02f866d127e) (w 0x23bc3e68041144e 0x17e50882748083 0x19e2a1814b1b19 0xa4414682251969))) (q (q (w 0x344c00d8d9d15b6 0x242c452893d1aba 0x326212bc0410402 0xade0bf8183012e) (w 0x6c29e80650a75 0x8940998c9915b6 0xb9432d8a470696 0xadc07b831b059e)) (q (w 0x140c7568a1704ae 0x153c4ba858312c2 0x1a5c10085430aa6 0x1d544e8873f14c6) (w 0x25e449e83a70e9a 0x242c1b48977114a 0x1a5a032c0411306 0x95e2c289750a86)))))) (q (q (q (q (q (w 0x260c485836912ee 0x108a032c06510f6 0xa413c8463045a 0x51c64c876b004e) (w 0x6040c18ead142e 0x160c4b0809b0a06 0x150c2a9854f12ea 0x27ac5618a630d2e)) (q (w 0xe9c3a6875513a2 0x25dc4528979127a 0x23444c1890b06d2 0x231a032c98500ca) (w 0x95c43d42d18836 0x26141b4897700ca 0x260a032c9831216 0x64c76342578d0e))) (q (q (w 0xc4e3438980861b 0x19412bc2571301 0xdae2d58d5c80cb 0x19a1bdcbad19ad) (w 0x1d3c39f814b1512 0x10e46fb40678e9a 0x164c35686af0f8a 0x1fa45f685230b22)) (q (w 0xa34021878d0f3e 0x150c0a580671466 0xda449e858312ea 0x19434a890b130a) (w 0x2e92021c9770c9a 0x2bc453186ab1a1e 0x1d3c3a98755153a 0xad432343a58902)))) (q (q (q (w 0x11d42418607100a 0x2f042c986af12fe 0x1d54531874f153a 0x180423a8c668847) (w 0x186411c8647050e 0xcac45344658552 0xc8445344a38642 0x119425144c9855e)) (q (w 0x110a232c74d1586 0x1c061438601010e 0x1c0638082390945 0x18ec1ff83cb0e2d) (w 0x16543038701051a 0x11944bf8481074a 0x1a541858979127a 0x2bc43a68ac30c9a))) (q (q (w 0x154c3aa8a630ea6 0x13221ffc4230a9e 0x69441744658552 0x201415b8c9901fa) (w 0x24f423d84831d5a 0x155c42a88a512f2 0xadc07e8c988993 0x20ba15bc5051d5a)) (q (w 0x13242ca82b7065a 0x25e449e84650bd6 0x1cfc4e88041114a 0x108c3aa8a630e9a) (w 0x18241d244c99216 0xffc4be84c912fe 0x242c4c28369074e 0x25844bb804100ca))))) (q (q (q (q (w 0x12c45f443ff8086 0x178c2f083df114e 0x191c32486190c2e 0x1622264c93f12f6) (w 0x10e43d804307fe 0xffe12c82630c01 0x182439a8b410be1 0xea43a687eb045a)) (q (w 0xe9a2f0c3690532 0xda42c1897500ce 0x25dc43d890b130a 0x130406c82d680cf) (w 0x2a741a585230d5a 0x28843838a77158e 0x323a2f5c5430296 0x1c0632386490c4a))) (q (q (w 0x1c04391c49d1b79 0x60c50c82788e6f 0x1d3416789d113d6 0x1cf61b483a7148e) (w 0x9dc0138c990d25 0x1d344e889eb0302 0x24f414683a914aa 0x19c4b0809b114a)) (q (w 0x193443d804311a2 0x26141b480650d2a 0x1d0648580410616 0x1d341128c650c01) (w 0x128c1d3873d0c32 0x194485898506d2 0x132423a809b0082 0x258404d85eb12ea)))) (q (q (q (w 0x21ec02188d100ce 0xda403286950c9a 0x1041858977130a 0x1cf2264c7411216) (w 0x26c264897d045a 0x10c468806712c2 0x242c020898510f6 0x181c22186008993)) (q (w 0xe94112897d1586 0xea45898a0b0e9a 0x13244bf82990902 0x258404d85eb12ea) (w 0x21ec02188d100ce 0x26141b489770616 0x10403286951216 0x150c63a40438c9a))) (q (q (w 0x26144bb858512ea 0x19e02180651216 0xe9616082bb114d 0xda41d384230921) (w 0x16144ba85431216 0x108e4c289770086 0xa6461484810921 0x25d421188d10993)) (q (w 0x26144bb890b0b0a 0x10e033897f0086 0x19e020846500c9 0x1d5454e8a630509) (w 0xa161b489770e9e 0xda403383a70c62 0x2344032890b130a 0x2584045844280cf)))))))) (q (q (q (q (q (q (q (w 0xb4c4ba85830c02 0x25dc1538263100a 0x2b0c5318a850472 0xe9c11c874d0eaa) (w 0x242c4c283690946 0x25fc02088d100ca 0x89456d442380ce 0x61c58d4465810e)) (q (w 0x29c454e8a6305a6 0x1d343a787550e7e 0x26044858369074e 0x25d44c289770086) (w 0x25fc211887b0b0a 0xa7431b418780ce 0x29343b286670b9a 0x154c2a786ab1d66))) (q (q (w 0x29b454e8af114c6 0xe9c3a787530eaa 0xda44528979127a 0xa764c080411216) (w 0x25da211c5cd1499 0x10c2d688d1053a 0x26140c3897d0c12 0x702021c06712fe)) (q (w 0x10419684a30576 0x19e4bf892500ca 0x1042518619185d 0x24944bf806700ca) (w 0x34424385a880cf 0x2f041a58095011e 0x28844ed8c2917da 0x1cfc4e885430296)))) (q (q (q (w 0x1d54531874d14e2 0x3461b482990752 0x61e21585a50885 0x2f040c082b70b29) (w 0x20bc75f809b0902 0x1044bc893d065a 0x1d5453189d100ca 0x22942f480d112ea)) (q (w 0xda414c83a90e9a 0x25dc021890b130a 0x19e43d892500ce 0xaec51480891009) (w 0x1d3414289eb051a 0xda402084a3074e 0x25fc032890b130a 0x25f42f0804312fa))) (q (q (w 0x25e449e887b00ce 0x10c4c289771216 0x13244bf4067924a 0x16144ba854318ea) (w 0x1944c2804312ee 0x10e49280671216 0x2884032c4650699 0xc0c35d40678296)) (q (w 0x1e2142c67501a3 0x8e45424079855e 0xc1c068429d8552 0x185414e88a701a3) (w 0x20bc294809e856f 0xc0c18f86610d7a 0x104485830705f6 0x312c1008da4813f))))) (q (q (q (q (w 0x188c15484438c8e 0x24fc4bd809f114e 0xc4c02080791306 0x11964bf887b1306) (w 0xc7c37384830921 0xa3415a8cd3100a 0x379a264c04112ee 0x136a142c2850402)) (q (w 0xa7c22145a59896 0x24fc4bd8285114e 0xc4c0208079056e 0x249423289830992) (w 0x2e1203cc97f0086 0x1d5453185930a7a 0x134c42a8367074e 0x191c625869f08ea))) (q (q (w 0x128c669829f0c86 0x104485893f0642 0x24944bb897f00f2 0x123c3e140798086) (w 0x229c1538261100a 0xa341d5821b013e 0x1a62142c31312ee 0x21ec2c389610902)) (q (w 0x25dc14683ab050a 0x260c04f8312850b 0x8843908a4c813f 0xa0c11c809f114e) (w 0x1044c182850402 0x2c43908d5c853f 0x21ec2c382010512 0x260c1428041053e)))) (q (q (q (w 0x21ec04f88a6850b 0x25844028587054e 0xeac34c8481091e 0x27e4c18977051a) (w 0x353c14fc11314bd 0x96c35d86570636 0x37fc12685ad16ae 0x8046e382831bce)) (q (w 0x36c404f80411b62 0x18c40218925050a 0x1f0a04fc8d100f2 0x2584142c3ab0902) (w 0xa0c237828d04c2 0x8e4300820115b6 0x25dc02084a30c3a 0x2bc4211863a856f))) (q (q (w 0x360c3a9848f0b5a 0x98c13083ab100a 0x108e020828d1d56 0x2014151848f0ddd) (w 0x1a7c6ae86c10156 0x16b45268c6d1a26 0xa0c6f3825b1b06 0x128c10084230512)) (q (w 0xadc020890b0642 0x25dc4688079013e 0x2f5203cc043124a 0x16ac62a409f8442) (w 0xd345f08524856f 0xea43a6873f14e2 0x25d45b2885506ce 0x24fc4bd8a9b1872)))))) (q (q (q (q (q (w 0xadc18944238a7a 0x136a221c0430082 0x28fc62588a704b6 0x25ec7018a1b0196) (w 0x110c1898615127e 0x10c03c898304da 0x286c4468a048887 0x18dc240860712c2)) (q (w 0x1d4c4f58af10b9e 0xc2c4bc893d0e9a 0x11962f4826d0082 0x1af40f7c61b03dd) (w 0xd9c42a8c390d7e 0x173423283a906c2 0x229c0fd85c518da 0x1a94485893f12f6))) (q (q (w 0x10415b85ab0532 0x11be4f58a2e88cb 0x7b411284c984e6 0x77c30e8dff1436) (w 0xa644c185ab08ca 0x25dc221831312fe 0x260c03c8043124a 0x119604489fc8887)) (q (w 0x229449e83610e3d 0x173e48580410616 0x181c6e089e30f69 0x31542d385cf0d76) (w 0x1934020890b0cea 0x17cc21c86128b9f 0x1cac59d84399b82 0x1c443dd871d1d62)))) (q (q (q (w 0x169c38f83650da2 0x8242ed81fb0b8a 0x24f419e85cf114e 0x1a9418588a512f2) (w 0x104485822d1306 0x29aa19ec64d0c62 0x1b9c4b084650836 0xaec23a8495100a)) (q (w 0x159c53d8b3f12ea 0xd9c35f88551872 0xcf4311871f06c2 0x22944bd893d0c9a) (w 0x8b4020830b127e 0xcf64c183131216 0xd241a6813d0829 0x1d0c5978438827b))) (q (q (w 0x169c42a87bb027a 0xbbc62a83990da2 0x10418588a512f2 0x1934485822d0d4a) (w 0x169c5818dc0827b 0x7ec32185c50c0e 0x128432444398bb6 0x18845ac44658bb2)) (q (w 0x4f433086bb0d7a 0x10e445382db0cea 0x104485893f12f6 0xf7a09ec4650c62) (w 0x1afc35e86210ce6 0xd841b388551872 0xb4224ac93f12f6 0x1ae44ba8b650a7a))))) (q (q (q (q (w 0x25841ef867313ae 0x136c24c849d0736 0x125409e86230c8e 0x242c116893f12f6) (w 0xa3c402831308ca 0xcf414682970526 0x1c7a09ec97d1306 0x3ac2168c2990d0e)) (q (w 0x8b4388871d08de 0xf9c20b8472867b 0x1afc2d38c390be6 0x21c0f686071bfe) (w 0x28a41398a3712c2 0x1fac57884750902 0x1d343a987c313d6 0x25ec19e82090756))) (q (q (w 0xd8414c822d127e 0xd9c42a836306ca 0xc2c4c1897f05a2 0x25e4452890b0082) (w 0x110c4be813d127a 0x1e40218977124a 0xb4613084a2827b 0xb4435f853d14f1)) (q (w 0x29246bc8475051a 0xb4602085d70c2a 0x1b3c2d6864d0d25 0x7b401180d50b8a) (w 0x1cd4139834d0692 0x2c4c3a689eb0e7e 0x229a19ec22d0752 0xa3461786230872)))) (q (q (q (w 0x242c452893d067a 0x175c19086950616 0x134a21cc97d0082 0x300c6248b9b061e) (w 0x2f5c2e188a70c46 0xd9c42a836f0b5a 0xc84168843906c2 0x242c49f897b0bae)) (q (w 0x286a168c04112ee 0x104251861d04b6 0x10e62518040861f 0x161443d4443827a) (w 0x21544858b650272 0x16140c3887a892b 0xd2c3298bbf12ea 0xe6c57b8855092a))) (q (q (w 0x29c418789810886 0xea43a6873f1586 0xa644bb890b06c2 0x249409e82d112fe) (w 0x21ea0c3c04300f2 0x1742c38a6117da 0x7b44ba8a4b04e6 0x20bc2e48ec10a02)) (q (w 0x121c4b0832d07ce 0x1f0c4f58a710902 0x25e41d48a6f0e9a 0x17a414c80411216) (w 0x1492187c5dd07e2 0x9cc115834714c2 0x14041f385c903da 0x1204243859112c2))))))) (q (q (q (q (q (q (w 0x1f0c4f58a7114c6 0xeac417874d0eaa 0x1044858979065a 0x25d42ee83f10532) (w 0xc3c1b388550ace 0x187435f853d0846 0x242c2f481870872 0xb444bf829912ee)) (q (w 0x1e44928043027a 0x21540a0841e830f 0x14342f9860b0902 0x177c32886370c76) (w 0x1db419e87270b9a 0x8c06a86cd0d92 0x2bc4139834d0692 0x27ac39f87eb0e6a))) (q (q (w 0xea4589874d0ea6 0xc2c452893d06c2 0x8b414c80410d2a 0x107a115c90b12fa) (w 0x194404e85f30296 0x1b2439386e90eda 0x182c240848f0d9a 0x18dc31d802301aa)) (q (w 0x2bc4139834d0692 0x27ac39f87eb0e6a 0xcf43a687530b9a 0x8b414c83a91626) (w 0x17140f684c8813b 0xc3e168897f0532 0x25ec18785dd1875 0x1734754430f927e)))) (q (q (q (w 0x11bc13981ed0b8a 0xdbc2d6830f0c0e 0x8ac04e836710aa 0xa640c3897d045a) (w 0x4f434a82d112fe 0x242c452893d00f2 0x24944bb80410616 0xa6414240798086)) (q (w 0x21ec0338974813b 0x10448585810afa 0x32743a689d10e7e 0x242c4c2836900f2) (w 0x602033c8d1124a 0x52c04d813d97ce 0x16044b0897510f6 0xda403c857f0afa))) (q (q (w 0x3b220c3c9251216 0x19a115c5810afa 0x2882033c985030e 0x15346c641878136) (w 0x1cfc0328180850b 0x196020890b13a2 0x3342168c5e507bd 0x188c251430f85ca)) (q (w 0xc6c17d8eaa867b 0x201446882010512 0x3014043809b01ee 0x1044e88a2113b6) (w 0x2c24485897512c2 0x8ac2c0887b124a 0x1e42be857f1216 0xc4c6d886b286df))))) (q (q (q (q (w 0x107e4c186150c46 0x379c20d82ad01a5 0x25ec35981ef12fa 0xc4c0208201127e) (w 0x10420f897f0422 0x21ec4c1897512c2 0x15f42bf822b0b02 0x21542b886bf01de)) (q (w 0x1e4492890b06ce 0x34e1b7836100ce 0x7ba20fc41b1671 0x107c4be813f19fe) (w 0x1c1c3858b3b0e5a 0x26c34381811302 0x1afc30380d311a2 0xd9c07788550ae2))) (q (q (w 0x25ec4c1836f06c2 0x8ac0338925127e 0x15fc4b0858110f6 0x242c03c857d12ea) (w 0x24940328b0881a7 0x1e42c0887b0456 0x84421c40659216 0xd9c42a85710d7e)) (q (w 0x104485806506c2 0x34c03c8067124a 0x29fc2cb8a5c80cb 0x127c60140ef8d72) (w 0x24fc4bd80ef0cf2 0x4fe507897e81df 0x27443a6892501de 0x15fc4b0809b0302)))) (q (q (q (w 0x1e4115858110f6 0x234403380d31216 0xcf409f40ef80ca 0x6044e8874d01de) (w 0x34c03288d10136 0x15fc115887b12c2 0x2494020890b0b02 0x3442032c06700f2)) (q (w 0x3f4222805704aa 0x5bc1a686af01f2 0x1c0c36c8a9d172e 0xdc43cf87950e1e) (w 0xa5c53740578272 0x2702033c93311be 0xb8c03cc6890d1a 0x27142a1899281a7))) (q (q (w 0xe141c4851881df 0x8ae2a18b72827f 0xea419ecb2104e9 0xdbe3cf89e10e62) (w 0x108e71682351c51 0x31ea138c1ed04e1 0x1a244c944398482 0x125634489708887)) (q (w 0x205224ec4e308c1 0x73418d44c98d12 0x7ac00a800b0022 0x2cc2c4450d9c52) (w 0x38b40ff81590516 0x173e1c482350952 0x38b42f2c25d02f1 0x27440c081330bd7)))))) (q (q (q (q (q (w 0xa5c04483ab0e9a 0x38341c485cf004a 0x1a244d6895b1112 0x3444d460b837e) (w 0x24b472e84390b9e 0xe242f545cf8712 0x60411589268bd7 0x2242f5813302b2)) (q (w 0x352427b85cf004a 0x24b44398937126a 0x3832115c1bf0c16 0x120c4b845cf8d12) (w 0x17ae2c8859309ee 0x1e7c4f08afb143d 0x173c6b780250bd6 0x64c2c2818915ea))) (q (q (w 0x4b4115818d0b0e 0x1324512831f0652 0x182e2ed8e8a8457 0xe7a309c58311d9) (w 0xe7e1ad835f04b6 0x194636486f90299 0x99c329c25f06b9 0x1a4e23a80c88ccf)) (q (w 0x1d6a34ccb07073d 0x434084843f00aa 0x4cc0bf818102de 0xc7c03c82e3073e) (w 0x1bfc5318593144a 0x1d5427a84f113a2 0xde45dd874d0e9e 0x21944448b890aae)))) (q (q (q (w 0x26ac45e8935138a 0x6940cd868912b2 0x274c0c040558456 0x15602a870c8457) (w 0x1fe447884830c25 0x17962f2835c8c27 0x2e742c884e91769 0x13842728c188d67)) (q (w 0x34bc2a186b98d66 0x1462360c13302b2 0x1ba61c486e7866e 0x1c3c5618e5908c1) (w 0x2b42377c79f0f26 0x1bbc2ca84e509c6 0x184c476808b0df3 0x1a443fc851b0b06))) (q (q (w 0x1ba42f285188c27 0x1b041988337025a 0x64c02a869110de 0x22452a45e5952e) (w 0x15419685e48d83 0x1ba62d58d1e8bcb 0x26fa38fc69118d5 0x35bc0124721985e)) (q (w 0x1942395c0870136 0x38ba048c091012e 0x196c01647358486 0x4dc0b8473d8cb2) (w 0x16d40bf86e305f2 0x10f434684e50e66 0x298c2c986af0d5a 0x1d544e886ff153a))))) (q (q (q (q (w 0x13d4278874d0e9e 0xde45dd8b89049e 0x23a442485190aae 0xcc419b869111ea) (w 0x1a540bd81bf017a 0x215a0b8c5e500aa 0x155c21ec8430b0a 0x175c47d47419ae2)) (q (w 0x120c5db85928e87 0x161c0cd88ed0ff2 0x1d04348884910de 0x30ba0b8c5e502e2) (w 0x2a5a2f2c26704c2 0x1a34431417182e2 0x1d6633b89ba8e93 0x2a4402a832d02e1))) (q (q (w 0x156196805482e3 0x2cc145417182e2 0x1b0614b86c08ed7 0x2aea0b8c1711579) (w 0x1540b8477d85c6 0x164427b881480ab 0x37941e341718bd6 0x378c1e345eb90ca)) (q (w 0x5c42f58557138a 0x1ec619a8a248f4b 0x1a0440184811021 0x1f5634689ba8d03) (w 0x1ec2446c13b16e9 0x15602a87b1864a 0x1c2c3cc8b8f0305 0x271e14b82750e5a)))) (q (q (q (w 0x15e24fac5df0b91 0xd6a4fec1930b0a 0x271a505c17702ea 0x146411a802516e2) (w 0xd7411286910ff2 0x6fc548817702ea 0xcc402a89fd0a7a 0x13940c14177866e)) (q (w 0x2eec395874d13a2 0x212428c88ed1712 0x14b454b869111ce 0x5dc0d285790b06) (w 0x289419b833100aa 0x15e4296869882ef 0x5dc6cf46999416 0xcb40bbc05513fa))) (q (q (w 0x1a640bb82e300f2 0x23ca0bbc7b100aa 0x5dc34cc6910efa 0x2d9c3308aba8e57) (w 0x14b41cf835b03ca 0x1cac50585790a52 0xd6a395c05502ee 0x15e42968699075e)) (q (w 0x1540bb872b034e 0x150c241896280ab 0x2a4a0bbc5910b2a 0x5dc3cf89e115f6) (w 0x1a444114177804a 0x5dc34cc4f90af3 0x86c1448a971a42 0x63417d8339042e))))))))) (q (q (q (q (q (q (q (q (w 0x1540e085850b0e 0x178c160864882ef 0xa9c143472b8932 0xa2a3d8c2350efb) (w 0x28c438f49fd8406 0x119c1f680c900fe 0x28462e48ae308e2 0x23ec73c809b1a51)) (q (w 0x1a44549886f11da 0x12845d8871e9433 0x286650c8649184e 0x1a4438f82e71125) (w 0x941448dc7014a 0x86c1108a111432 0xbec19c821f042e 0x5de02a8177032a))) (q (q (w 0x206a449ca651459 0x2892082ce79020a 0x3b3c69d417782ee 0x2d2c01288f90f62) (w 0xa3447d8a9d0532 0x164460b86770f2a 0x212416e84f906f2 0x1c7c47b88231202)) (q (w 0x6340e186911526 0x1540de858515ea 0x1f720bbca2502ee 0x2ac3d88a118656) (w 0xeaa50ccdd905b2 0x1f140c186b119ae 0x5143cf89e10e1e 0x150c35981010b22)))) (q (q (q (w 0x160c2c38991110e 0x1a344d388b912aa 0x26ec6268408945b 0x1e4c2ca84750902) (w 0x3a62519c2e30e9a 0xcf40334a378202 0x204c2a18297011a 0x16140c481951322)) (q (w 0x27444f58a37110e 0x94516896f1466 0xb8c34689c31572 0x161c50c81c080cf) (w 0x5641958422867b 0xcf619e8dd90b12 0x624144821b0845 0x19c100833d031a))) (q (q (w 0xb8c3468da3107a 0x19e02a8dd902ee 0x376416c8d6f1421 0xde414c8758867b) (w 0x368c4e18863182e 0xcf43468ab9004a 0x6342c2818915ea 0xb8c02a8067037a)) (q (w 0x7d4144406782ee 0x1a34696433d855a 0xb8c03380788847 0x4472f406782ee) (w 0x8cc175417783d6 0xe340a88175194a 0x5e430d80848eb3 0x97c00780f10496))))) (q (q (q (q (w 0x21611986bf05d6 0x1d341ae89d1175d 0x23ec507838b1482 0x19b419b8bdf0fba) (w 0x2a4c38f84e510de 0x13bc1988e9f0d22 0x3c602a8587004a 0x1f7250cc66d0f9d)) (q (w 0x3a7c1988a2d866e 0x24cc29e82329467 0x27443c9868d0b22 0x6943fe808917fe) (w 0x15145b94a3f871a 0x249c51f884d115e 0x271a457c87311ce 0x1fe45b882250a7a))) (q (q (w 0x6943ac835d0466 0x1aca4e3c025071a 0x1ace42485450276 0x1c7c697886f138e) (w 0x160c07888af0d22 0x2af402a8587004a 0x97c19b817681e3 0xd6454f8ca50d7e)) (q (w 0x3892457c38d1416 0x271e3368ac116de 0x28fe00a801102c9 0x1f462fe83bf0fa1) (w 0x271c1c58a4106b1 0x13bc198871f0cda 0x23cc359886e948b 0x22bc52286911a5e)))) (q (q (q (w 0x1542c3858301e2 0x1874039860081e3 0x1ace2c38583047a 0x1ae2457c6230c8d) (w 0x3c2522c5450276 0x294449940f1865a 0x22b2523c4a70956 0x2bea524c38b070e)) (q (w 0x29ae3cf8a6193c2 0x195c3e64a7585a6 0x25fc0988b9f17be 0x261401288ef14ea) (w 0x1d3457d4a79865a 0xd74112827513d6 0xe3404482970eb2 0x6944028a79065a))) (q (q (w 0x10fc2d44759804a 0x164c04a808f020e 0x33f40bf8b9902de 0x29c437f8a630d8a) (w 0x1d343a7875513a2 0x25dc2a288a5074e 0x10fe42a83790276 0x10fc2d4c32d11dd)) (q (w 0x249443d8459130a 0x1b162c3858312ea 0x283c36ac6d50c6d 0x25fc2e68a798532) (w 0x360c5ef86a30c0e 0x28cc1c587cd0cda 0x1b1419688ef0262 0x160c4ba80250eb2)))))) (q (q (q (q (q (w 0x25dc492858710f6 0x1cb413846c581e2 0x6041f6870b0b92 0x4cc0a88225039e) (w 0xd841ad8359155a 0x29d44bf8ad30cee 0x69440282970112 0x150c2c3887b127e)) (q (w 0x116421f858312ea 0x160c4ba892512ee 0x26142d4858710f6 0x9c636280f1004a) (w 0xd6412f8d830f99 0xcc419b88a70716 0x1b14138832d11de 0x9c651280f181e2))) (q (q (w 0x10fe4de8615136d 0x9c22d4c3290015 0x1432069c0f101a6 0x388a138c329063e) (w 0xe2c35946c58716 0x3c42c184428d67 0x17dc58280788eb3 0x1afc0a8825f0496)) (q (w 0xe341ad8359155a 0x29144324a759416 0x2232522c5871112 0x1a24522488d8a8a) (w 0x160c069875914ea 0x3c4386805501e2 0xc4e171831281a7 0xd843948beb06b1)))) (q (q (q (w 0xa5c04483130d2e 0x1a5a3acc9850a86 0x69442a8a4586f2 0x150c5138759100a) (w 0x1d664c18925130a 0x16a253ac0f1144d 0x54452f86c5060e 0xd6c55686bf0d7a)) (q (w 0x1a1c4c082e31416 0x260c4bd81bf071a 0x160c4ba887b0eb2 0x9407880d312ee) (w 0x37322d4ca750b0e 0xd840b783a900ee 0x2ab405186ff0e9a 0x297c38389d108ea))) (q (q (w 0x45c089817f18ee 0x4ec2a280f70252 0x160c4ba81a510aa 0x9e203bc58710f6) (w 0x115404380a38e52 0x19cc11282590aee 0x4bc0f686bf1c66 0xe2c36286b31c36)) (q (w 0xb8c03b827116be 0x16a40d286871302 0x21ec4c1875914ea 0x25ec4bb892512ea) (w 0x161c01280f101a6 0x2141ad40778b06 0x159c1c68159194a 0x8ca042c1bf19b6))))) (q (q (q (q (w 0x14b41ae40d386c2 0x3c61c5825f170a 0x19b407881311465 0x79412f8ca68253) (w 0x3c1258cfa825f 0x4bc6c2867b05d6 0x112c074853a825f 0xd4c35b862b05d6)) (q (w 0x3a6097838b070e 0x144400683bd040d 0x3a431086231466 0x16ec02a81290b5a) (w 0xf0c1a8871e81d3 0x187430d8a330a22 0x1542c485bb01d2 0x19741e1851081d3))) (q (q (w 0x14a42b18a3315d6 0x19b46c18b6b0716 0x1542c480e90e3e 0x4c44e340e980ee) (w 0x198429b8e550253 0xd62097c6c50cda 0x4bc38f41319c2e 0x3a403b80550b12)) (q (w 0x1afc296835a825f 0x19b41f18b6a85d7 0xd4e4d48aae86a3 0x3a409783510e3d) (w 0x3a603b80550b12 0x194a097c38b1901 0xb7451643e38716 0x112e1f1871f0b76)))) (q (q (q (w 0x11561c58d830e3d 0x16a635a86910dcd 0x16a230dc9970b25 0x1c7a225c44b08aa) (w 0xd6c72a838b0252 0x3a40c480550896 0x19e42d2870081d3 0xf8c1ae8b6d04b2)) (q (w 0xe2c70f41298716 0x4a422ac52d0897 0x5c42a285ea8b4b 0x1d42fc824a82e3) (w 0x1afc3de83e30a76 0xe340ac86bd06b6 0x317a2d4ccdb0ace 0x28922f5c3a70a7a))) (q (q (w 0xa645e240e981d2 0x1ca621786008ca7 0x38da3acc32d01d1 0xd6c3ee82e307c6) (w 0x15dc54543e3953e 0xf8a1eec3db07ba 0xca418f850d0716 0x6240c583dd0f7b)) (q (w 0x15403b85890326 0x1e24cbc75901d2 0x14b435f825f1c66 0x271e54f83e30a1a) (w 0x352454584f70bd5 0xe2c524850d1c1a 0xca418f89c706c2 0x3a43ac89970256))))))) (q (q (q (q (q (q (w 0x15ec5e0405580aa 0x150c4c740e98902 0x150c403412b937e 0xa5c534457b902e) (w 0x215457a83790906 0x24944b08985100a 0x17ae0df858512ee 0x191a074c29901d1)) (q (w 0x6044394759874a 0x1e7c4f0870f0756 0x349434089c90b26 0x12ec3804997804a) (w 0x11dc5fd800d0eca 0x205c00c847508f6 0xa4c3ff87f31016 0x2bec1d38593051a))) (q (q (w 0x79c3a687930756 0x1c065338afa8033 0x6043f889c78906 0x1cea00cc01913a2) (w 0x21cc3fe81810906 0x5540a889970032 0x660128d250266 0x9434089c90c35)) (q (w 0x191c22784a48c37 0x9740bc861b1896 0x199c1ae822504b2 0x9469283890032) (w 0x113e6e1888a8033 0x6412e853d02f1 0x16240ac896106ba 0xc4413b40198712)))) (q (q (q (w 0x3a6c30dc74d13d6 0x23cc404829715f6 0x349400c887f1252 0x9402a80770326) (w 0x15403b85eb025a 0x199c3ac4019804a 0x2f04099847512fe 0x274453181810b26)) (q (w 0x26c5c4874d0eaa 0x261443d88550aae 0x4b60f2892512c2 0x17ae4308379137d) (w 0x263a3acc06b02c9 0x283a4cbc8610276 0x92505cbc114ca 0x8ac5c4412d825a))) (q (q (w 0x66c09689768457 0x15403b8019034a 0x6419883a28033 0x1a2c40a401980aa) (w 0x4b21d1c483025b 0xe8c2c9879f14c2 0x6600c8a268747 0x164a042c0850b11)) (q (w 0x21544ba854506de 0x2140c985850312 0x2014241808d052e 0x15403b892512c2) (w 0x1fe2042c019004a 0x9455a83a3138e 0x26242ac436f951e 0x106c345843e8747))))) (q (q (q (q (w 0x10dc26283f30746 0x11842ca8653076e 0x1dec3cf87c708be 0x181c352848314c2) (w 0x4b629e86bf025a 0x1f1c74086531bbd 0x120c53086070ef6 0x1afc09687f911e2)) (q (w 0x2a3c1b78ab50a7a 0x34940b4838d0b52 0x2bea096c025037e 0x20144c184831126) (w 0x4b42c2892512c2 0x9402a8077010a 0x28243a640858032 0x1540428976825b))) (q (q (w 0xcdc2d288a6810b 0xdbe4bd893f0662 0x18ec0f683e11445 0x2b0c578827708c2) (w 0xea43a6875313d6 0x120414c809d06c2 0x21ec04d836f12fe 0x27649289610b12)) (q (w 0xdbe0bb8a3f06bd 0x2764bb819b0139 0x188c15d80c30895 0x4b609683aa8747) (w 0x164409a847709fd 0x298c0c085030b26 0x4d63a6875513a2 0x1d921f9c0c30d7d)))) (q (q (q (w 0x289a21fc5550aa2 0x9400c8085013a 0xcb400cc05500ee 0xa5c046812c810b) (w 0x824375801e813b 0xe241d488a70ea6 0x1b7c04e8361070a 0x1e7c28185931d5a)) (q (w 0x64c43d8a610ef6 0x120c4bc893d023e 0xa5c4b0808d12ee 0x21541868a44803f) (w 0x24944bb801f037e 0x16a42c4401f900a 0x62c3de409d8326 0x261404e81bf0312))) (q (q (w 0x260c4bd8019003e 0x1540128077010a 0xde42ab8696803f 0x4b204ec983130a) (w 0x9da096c09b06c2 0x1d3409a89eb004e 0x26c09683a914aa 0x18541898130826b)) (q (w 0x24fc4bd83f3061b 0x9414c897f051a 0xe1c19488a68627 0x25fc1d1831307e7) (w 0x25e449e81350532 0x215449f88a512f6 0x940cd887b034a 0x9c367843e826b)))))) (q (q (q (q (q (w 0x9dc28180cf026e 0x27444f58a630302 0xea452a874d0eaa 0x1afa096c09b025a) (w 0xe8c1f98983061a 0x14f4096829912fe 0x162443d809d026a 0x7c0d2819b10aa)) (q (w 0x25dc49289611306 0x25e44bd88a5127e 0x9400c8077127a 0x24ca00cc08500aa) (w 0x1c3c343818113ce 0x43c360401f8f3e 0x201c4ca805586d2 0x243a03bc90d11e2))) (q (q (w 0x2684479880900aa 0x2160a586b880ab 0x2a5a04ec69111c9 0x15404e80850a86) (w 0x160c00c802500ee 0x1de2c18d2e80ab 0xdb414b8e8311f1 0x274348871f0ff2)) (q (w 0x154032802500ee 0x1946cf801900ca 0x34ba02ac5870032 0x212203bc09d010a) (w 0x34bc04285450d22 0x19455e8583013a 0x161c02a81a51b3e 0x367a02ac01900ca)))) (q (q (q (w 0x184c55e412d8b0a 0x4d6032817b0b12 0x212424182970215 0x1a4447688f10ff2) (w 0x4b401285890326 0x19402a8135013a 0x640328abd0032 0x26c09c822a825b)) (q (w 0x23b443789011092 0x26d209ac09d0d22 0x8ae4a789b30e72 0x8ac1b68bf31375) (w 0xc360608b2c8457 0xd34346822d0455 0x1d341d4828d0532 0x60438389d114ee))) (q (q (w 0x212404d83670272 0x1a4447b88ed10de 0x6940128135013a 0x19402a812d0336) (w 0x640328a250032 0x378461740559526 0x13943778594825b 0x4d624189e50306)) (q (w 0x152115c39b1c3d 0x645504055865a 0x13dc661431380aa 0x20544f28e888747) (w 0x13221f9c4430d12 0xfce1f984c5852e 0x151427fc68910c9 0x69422180850a07))))) (q (q (q (q (w 0x194012831307e6 0x1c342c180550032 0x4d44b8431380aa 0x5ec6928689102a) (w 0x1541898065098a 0x13fa09ac019004a 0x26c24a43f386ce 0x219409c813c898b)) (q (w 0x6941f984c50d12 0x1940128aa1026a 0x1c3418980550032 0x161c551413580aa) (w 0xc4e09a8055027b 0x258c40182971985 0x64c2c2819b10a6 0x25c443c890909ee))) (q (q (w 0x1fec535817087e7 0x64c2c2819b121a 0x64c551417190e2 0x1fbc1d18806898b) (w 0x42c43243a3902a 0xe8c24186891326 0xfcc26281bf0b0a 0x15409a831302e2)) (q (w 0x42e00c802500ca 0x42c0b8c19b1545 0x1322085c055026a 0x94085829702e2) (w 0x4d402a801900ca 0x190a085c0550e1a 0x15140424135842a 0x19402a8a1e82e3)))) (q (q (q (w 0x2efa00cc0190216 0x106c407405589ce 0xea4137834c8217 0xd720cdc7550e8a) (w 0x1b140bb426f8712 0xef42e1431386b2 0xb7409843a38786 0x26442a2886287e7)) (q (w 0x13de11d835c898b 0x45c05382051ab5 0x55475c404d809a 0x1c004816489ff) (w 0xe9c50785ea8aa3 0x199c11e85fe8aab 0x447148e548ab3 0xdbe3ee836e8b4b))) (q (q (w 0x3a1227bc38909ed 0x30ba2d4c00b002a 0xc043ee461384be 0x1b7e15d8c2a8d2f) (w 0x15d61cd85751979 0x2714375c5430109 0x2c7c4db46ef9326 0x108603184208e73)) (q (w 0x1ef632386671c51 0x182a449c1330ccd 0xbbc66b460b8582 0x253e2d58e4685df) (w 0x21f24e3c22117a1 0x258a504c5830b0e 0x288e50488790b0a 0x4c40ad820503b5)))))))) (q (q (q (q (q (w 0x2fc45af835b155a 0x1e412b4a2d85c6 0x95e10281d280f3 0x25b2519c2dd06b5) (w 0x229a51fc96b0c12 0xe6444b4a45870a 0x1d2442a4a618736 0x2c00a876e8e93)) (q (w 0x96c7004a698022 0x1b9432f4a758bfe 0x112435f46e58cba 0x1aea544ca750bfa) (w 0x89430383590cae 0x169c2d685f30bda 0x2a4613385fe951f 0x8a2544ca890175))) (q (q (w 0x24c04c847708f6 0x24e231845d0a3e 0x120c32382bb0ff9 0x14f429d409988ea) (w 0xf4c4714229882e 0x2ad67198902952f 0x17f453a852b0d7d 0x2b461168be29577)) (q (w 0x262575c6211805 0x2c2e24089310c46 0x35ac30e8abb1511 0x2a262d582b71a92) (w 0x87455dc25902ed 0xd7c1bf8176961f 0x4e40c04b1b86b6 0x1c7e38f8e709643)))) (q (q (q (w 0x1c7e38f87cd11f9 0x22de20d813b116d 0x2cb63ee80151609 0x24544418e89101d) (w 0x21e47448802965f 0xe541c88e0c966f 0x2a7c18982ea9673 0xc4e19a8a2685d7)) (q (w 0x1f745824b3f8032 0x2d262c28b2c9683 0xbf617e83090cbd 0x27144328af91325) (w 0x26ca184c91b136e 0x2d2232fc917045a 0x1f747304b499c4a 0x298c5fb86be96b3))) (q (q (w 0x242404d887096b7 0x25842ab8e8c96cb 0x2cfa5b3c98510aa 0x172200cc019064a) (w 0x16ac17e4b3f87c2 0x33cc6f7817696eb 0x1a444534b7b9c4a 0x2e7e2d580789733)) (q (w 0x26325daced31215 0x2ab40b24b2f965e 0x39f435c4bb786b6 0x140e2818bc3810a) (w 0x20c441281871035 0xe646a44bc5905a 0x19b45b586bd04ce 0x240c52b864a8733))))) (q (q (q (q (w 0x295e35c80850266 0x14f449a832b0731 0x1a9455c8a570d12 0x40427c888d109a) (w 0x249c4398827124a 0x160c2c5826d0032 0x19d41918e0c8733 0x26f435f86bd0c46)) (q (w 0x1e7c2c88a1d0a7a 0x205404481830e1e 0xe5c08086890356 0x19d419188a694af) (w 0x25fc35f86bd0c46 0x2f462c88a1d0a7a 0x28840c089e71215 0x2245e8879f0e1e))) (q (q (w 0x295c4ba81ab100a 0x64552839700f2 0x2d024f3c58b04da 0x22aa52bc0151c4a) (w 0x22ae00a80110016 0x2d064178689107d 0x9b400c832713ce 0x2a8a4f3c5830b16)) (q (w 0x279e4f38bd1864e 0x2f564c9888d10c9 0x1a2442a888d12e9 0x1a240be4bd597aa) (w 0x2ce6191817d9672 0x2f863448101107d 0xf24261807b02d5 0x143718781095e)))) (q (q (w 0x33f4044808f0d92 0x2e743cf870f0e06 0x4ec2a2824f0b22 0x24f445380f901fa) (w 0x20bc42a8975114a 0x2f5418e832317c2 0xc9c55280790c9a 0x279c2c5826d0032)) (w 0x3dcbd10b06 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,15033811097),(15,7160166015890538674075336108662798),(16,2535548817783202240660741470543901),(18,1425454),(22,9187577560622870315190),(23,13355909257),(32,12483739734),(33,1135030264286101590),(37,1139543212648267957),(38,932345738448478343),(42,104575662474891122876833821),(43,58654720843010786032086032033536745488),(44,869298643206905942),(47,1292559484488859662),(50,12886425686),(51,76170591641860604691226711),(57,65893947393870761792094364),(59,65893320177501174644793375),(60,2031858),(61,76472195911967155054977071),(66,3579082731498989117471),(72,14955417426364607916704153666395979791),(73,3858483553205321746124342453967903797560074274),(76,596758432643239455994438869056),(78,102266795909178),(79,15168102569),(81,463043374289993495667569582094),(92,927837191354318991),(93,8707921672962785788108),(96,1139543208487010334),(97,626470506366924345523415040176),(101,1139543212648169648),(104,16980476085),(105,1139547611231649853),(116,34155991763780352464134191),(119,9298276025712023183453),(120,9335151509912937783469),(122,1103480874954039442),(130,6715326495140123959319),(133,8633724794875492786192),(148,626472924403031000673305338010),(149,9298239996914467348573),(150,616566985609833868914660343952),(151,1139539910891774106),(152,8633923006042299809964),(154,1085497268139008167),(158,16644694046),(159,6973711533059362496566),(171,707150362641645626),(179,8043694749126906568850),(184,3579078225698459213853),(187,1026919682631098536),(190,1139547058120138920),(195,10551947481162623344671),(205,129357461045743320324849679),(226,1324087979945549830),(227,2170465435547780508135207559380998),(229,23757471843),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(236,14905419600110310195234),(237,873793445264703622),(238,873797843311214726),(245,107214464712872),(247,626471715551038917278355177638),(248,819742003801276439),(249,1468216364308684806),(251,792729753027223687),(259,1017922379652120710),(264,130304410247341),(276,986403777450582091),(277,1139543211641249949),(280,1585320400987488281),(281,1139547611231649980),(292,837765199746654346),(293,1053937981860438154),(294,1053944578930204810),(299,1022417731935420554),(311,842268249483878554),(312,8412557571358731739286),(320,56826413428426639160983694),(322,1032515441575152628214060523546),(328,117570471193471488694116358),(330,13577366650333239771184),(334,1085496715094909101),(335,6752197464743073595478),(336,1121502422168338518),(347,1139544312159592629),(350,14020088509750865256508),(354,864788446912544912),(355,1080969475564880044),(356,1080969475564880016),(357,874060931337305936670510252112),(360,72846377841457033391915177),(361,12987070839973862924305),(363,36272091640008663909163026),(372,837769598330101906),(373,76472638611309126447677608),(374,8929061901822569136274),(375,122108185952827929656680482),(379,517249969341432039186687935647780430217282),(382,133605830926517),(383,12322934001327489499150),(388,6369300612288459218998474782474287),(390,1139547611096924190),(391,1094498968963309715),(393,12953501849),(413,136352328237229),(414,824254950418817166),(416,136351657074840),(424,9335174031210750632114),(425,1089970077414260850),(427,6936818042713054355603),(437,1094503915893080198),(438,1139547611231772854),(439,564566551271195428713596698780),(445,170157800778040553344717729201773397532706),(448,1139544311153000629),(455,132506990485670),(460,626460228873941446062953201711),(463,76169411027718040785748122),(465,1900739),(466,1085466478122246230),(483,1585333595798167632),(485,14794739153262386675778),(487,1135039063264878779),(494,1139536614840287388),(497,626472620216036571570293244058),(498,1468220762355195910),(500,7674777890850203615367),(501,133606434652190),(503,113263121064070),(505,73450877464594764864536748),(509,6125901792013389058371239960510511),(511,129206173704365),(512,42041805158762564721035490984786788508),(516,136905372598448),(519,119310502117542),(520,111225787599529900205940815),(521,1049431082355728518),(522,282280554095039643588122443794),(526,1121529911972421813),(527,109411771653779054783848495),(528,12175328513094859710491),(529,8929034874177625145431),(532,3210026229191600709646),(536,981897982156300426),(537,1053962173263995018),(540,846779546028187787),(542,85767947010076),(543,123314123386407213708361757),(544,2515288693821595332952751874785324),(545,136354072313943),(549,1139543211641364653),(551,9298140884736309698590),(554,9335137989216303423643),(562,132504641470609),(567,20334518320),(584,10671013966),(586,136353266982990),(590,12322825909438941618190),(591,8892357587952331268290),(593,136901479989334),(596,58639839069354977142349958),(598,9187505493132019597506),(603,119860996235410),(604,133055538421906),(610,8929206002163747922013),(611,1121529913046376658),(612,136349106233360),(617,76473561164692741804105885),(620,133605831155925),(621,76473265980763713637466300),(635,842268248611438731),(639,842259452384034902),(641,74960263707517303076347935),(646,68915671624575129729958038),(648,9187505488733100589209),(651,136354476007576),(652,819754099772031030),(654,124258706972807),(656,7600923336362504347663),(665,547230857286301562250231775387),(680,981871590655615111),(682,11807051246232075247663),(684,1058470169796780186),(688,8412710713539151020189),(693,8412728729037172129949),(695,13429788193594314203180),(698,139101979648157),(700,100065759387672),(701,9298140877039728304144),(722,626466575550026989830371754123),(724,8412526040113757683728),(726,16242262243),(730,297140974714950986839901093940),(743,1116991675178483799),(744,15772442679),(745,931039717331005828322908766248),(746,1621361843598065704),(752,2535581007247792759327058047754287),(754,136905372442797),(755,1117024664621220008),(757,9298239962829606625341),(762,127556637876359),(769,74055672631994578025996458),(773,132505044066449),(774,76473561128674390548431036),(775,13577366650333038387277),(776,106112603570204),(777,1121528810178977963),(781,11843057419692470886414),(783,72846451650951326635409584),(788,1135039063399416012),(789,1080994218401956012),(790,1135037413930442924),(791,1135039063399170220),(805,1094478076094898330),(808,1825580289944514897476308764278790),(809,111225344855148633803726895),(815,8855491099955487432747),(819,130304678666394),(821,13724918087124272185396),(827,75264524164657480039145532),(830,76473598022154291630325941),(831,9150688575525389566132),(832,1080977169931051089),(833,76171514204266814009647305),(834,1135043461982617780),(841,6493907013966452818001),(843,1103507265045233832),(844,819738701575430231),(846,8117274542246028476477),(856,122406174417886809864421391),(857,9335110961021469434012),(858,1139547610761617589),(860,3579082731498988888090),(864,2398346971400487747601),(865,14351864145614343323654),(866,1139541010403442861),(867,14499438098204019736582),(869,14315123789751604543522),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,1080911193931391023),(874,1445717610041507888),(875,3514655),(876,3547451),(877,3579064711052628901902),(879,1085496718383227025),(882,9003105606937009897652),(883,9187298302807128612918),(884,133606435037354),(885,4612122917624860860447),(886,3547409),(887,623996741243968666982792257567),(890,3449113),(891,3547417),(892,3579060207453001211918),(895,3416349),(896,3579082725450198671377),(898,227051231690766),(902,16644833376),(903,3547423),(904,14499591230488700059682),(905,14794739135668052885538),(906,14499591248083033849922),(907,1801505829296980022),(908,846779546028261515),(909,3186983),(911,1982646),(912,9298280539211013521520),(913,8892357580805304238225),(914,127557241856135),(915,1819520227806462006),(916,1062978719373934731),(917,1121528812259319953),(918,3481903),(919,1139544311153205436),(920,3547439),(921,14647165200672710262850),(922,8670811983992216232071),(923,616566985757421325704538464401),(924,9150639005139001606187),(925,157786428899408),(926,9187573052623585460403),(927,3383611),(928,9297861643417470869534),(929,1121524412534620214),(931,14020088509751603503133),(932,16241623068),(933,80273610948675),(939,508963937866752048),(940,8043492070650799079567),(941,2028448957264014187361744988487686),(942,14942313105852063088706),(943,80273610948709),(944,9150422813659485626426),(945,1089951383434608754),(946,15052993570294320398402),(949,932341341542989959),(951,1080944184179867760),(952,1116972981198831736),(953,3023183),(955,3481935),(956,3514703),(958,788225053955334286),(959,282280555275775397087943393298),(962,23287308348),(963,2842911),(965,3514715),(968,1053922586415644778),(973,1099011914909311159),(974,125903880405126),(977,1085495067438227601),(978,871585959134056323021737304151),(981,297137347420929252496962289698),(982,2974017),(983,32644945066125572801159182),(984,842269349196734606),(987,1058448728514674830),(990,4888625278009009232078075929624730),(992,202866405605456),(993,97025631923314147166126128),(994,175930249584693),(998,1982519),(999,1099011914909565140),(1000,71335294353922738880110792),(1001,2292152473388911681105456876044358),(1002,133057014005847),(1003,3449209),(1004,11585118278274758623261),(1005,1288055334031802385),(1006,1026919683100868776),(1007,10551947485560669724697),(1009,209463475404888),(1010,175926223003677),(1013,3383659),(1018,1053937981860438171),(1019,8670987639222433071242),(1024,8633918497494601515146),(1039,684627416971264024),(1040,9187410890596977344598),(1051,810742502202212376),(1059,4169432588351825117201),(1077,1053958323832209555),(1078,123155503849561),(1094,3579078226246335963158),(1095,1012662457632960654842441908230),(1097,130304678666267),(1099,837768498281513018),(1101,864771402066083904),(1102,136904365957321),(1103,2312358119223893354409706884513798),(1105,927840490828922958),(1107,98967590600790),(1109,8412697181297912905818),(1110,1008905284121591904),(1111,1139543210835968173),(1112,133605831188693),(1113,133605831123122),(1115,34156102417216046910119953),(1117,2914918868503522131982),(1119,1121529914053107925),(1121,1135006073687965820),(1122,73449401725068866288173190),(1123,27808651491857247890653210),(1126,596757225045801650684908077250),(1129,76473745654662473696542925),(1130,1139544858761240749),(1131,4169450602750334599185),(1132,23689961520),(1133,4612208489316382900253),(1134,4169432588351825379376),(1136,12765561280206010277917),(1137,74962367014719950161510598),(1185,3121499),(1188,136905372598441),(1189,1292583126337929242),(1191,8966176078997254119558),(1227,8855419025868774957083),(1251,1851561),(1252,8855301942176215605295),(1253,12322934001327489499206),(1254,827018908498896205596313862214),(1255,1026942225639678146),(1256,3383583),(1257,2629919),(1258,176473696845846),(1259,1139544312226996437),(1260,9150666047626010296409),(1261,1288079525166702614),(1262,86447346669393529881427990),(1263,846779546229465235),(1264,3547457),(1265,29058670640),(1266,19260776496),(1268,133606435258566),(1269,3383599),(1270,2892063),(1271,1589814102325452822),(1272,3579064711049407283214),(1273,157786428866640),(1274,136902486597798),(1275,100617260703894),(1276,3579064711049407315990),(1277,1445681871819456550),(1278,96218677100679),(1279,15839617219),(1280,9150666049830000328902),(1281,1508768004556062768),(1282,133606502392010),(1283,96768768458887),(1284,13892272158),(1285,4169401060405050613807),(1286,103366643761179),(1287,175929444278319),(1288,9187505470039792181420),(1289,8855139778499468304443),(1290,136355548889175),(1291,14315123807345938333762),(1292,9335174031210079535316),(1293,133606502391978),(1294,1585329197751664657),(1295,136352327458880),(1296,1288079525166702606),(1297,6040436766),(1298,16644489303),(1299,2031798),(1300,11142315338119512449038),(1301,747772005199160331514836926478),(1302,41875712506516143800695376186946347158),(1303,27649384496),(1304,8965991420966902775942),(1305,1094478076094881946),(1306,138555110105300),(1307,10551929466763308425241),(1308,166578092195854),(1309,102816283074587),(1310,1288059732078305294),(1311,8855491110951476633678),(1312,139104596893867),(1313,2398346977998698528794),(1314,6973711527561804357718),(1315,626472922595024844836840300608),(1316,9335061411529963667552),(1317,2398346971951317434382),(1318,127558516924591),(1319,1121528813534503087),(1320,1139547611231568050),(1321,176473696813070),(1322,2398346971950243561486),(1323,8966144560396730990760),(1324,1589839395724034140),(1325,4612172460518827057181),(1326,1121530463808848073),(1327,80273610948694),(1328,9334903783892463099962),(1329,3514721),(1330,2892097),(1331,176478126571600),(1332,8855464075063215849584),(1333,194068164763665),(1334,563009333223759931),(1335,3579082729848245289008),(1336,3383643),(1337,2892123),(1338,8707921672960839467182),(1339,3416379),(1340,508966138500620335),(1341,626470506071623299811903905949),(1342,1134987379708313724),(1343,9335079445721964413122),(1344,10604142622),(1345,16241639454),(1346,100617126535338),(1347,64080595611984007657504902),(1348,5132051339614958137781833346383936),(1349,16980418780),(1350,16913465468),(1351,896345061634804591300392607818),(1352,1058470169930997930),(1353,12886392896),(1354,12215107614),(1355,74962367014719950161551558),(1356,100617260753046),(1357,9335079443522806939842),(1358,3416445),(1359,16980418748),(1360,16644522042),(1361,16644292638),(1362,136354475475033),(1363,9335151511563212128460),(1364,133606032556210),(1365,16309330098),(1366,103366643826827),(1367,8929251051358054056050),(1368,1017927327051800742),(1369,1062978718233223343),(1370,73449327938090373499846714),(1371,133053792575552),(1372,16241918016),(1373,1026919682966642856),(1374,123157516910679),(1375,15033876576),(1376,1139547611231699122),(1377,3383631),(1378,2892111),(1379,3416411),(1380,133606435078322),(1381,1135044010932404336),(1382,1139547611231748312),(1383,2744607),(1384,94904624852840169098043423),(1385,136904834941014),(1386,1139543210634641553),(1387,2031845),(1388,127556637876399),(1389,100617059385486),(1390,1134992872366907451),(1391,8929061886975671803965),(1392,1139544861915447469),(1393,1597606),(1394,292760366138703886),(1395,8892357580805304344770),(1396,8265123215508995563547),(1397,1139547611097333965),(1398,1094477525197996179),(1399,132505715417264),(1400,3481969),(1401,37782510941183410327478320),(1402,1135030266030686301),(1403,129206173802669),(1404,94905289007702009469853725),(1405,175926222905361),(1406,1026942225236975816),(1407,3023211),(1408,9298244509314483323049),(1409,24361050172),(1410,1094498968896159890),(1411,12550840474),(1412,27649384508),(1413,76471642419525667053494336),(1414,292766965087748122),(1415,1049464069583937707),(1416,2028404384168011861222355525255174),(1417,2398346971951317467150),(1418,96768768655375),(1419,6862977020473640075402),(1420,87421711204368),(1421,68915893003518413156712602),(1422,21476384833),(1423,9150422825756194070571),(1424,1288061931101593614),(1425,9298280542513911234761),(1426,129207784136843),(1427,72846488503903778604712080),(1428,129207784038539),(1429,24763703344),(1430,73450656274819708553101480),(1431,708172432675303145588157923375),(1432,139104060407989),(1433,103915594293390),(1434,96218677321870),(1435,708163967980767366316370124847),(1436,1139547058120138935),(1437,3416427),(1438,139102986403949),(1439,15570616391),(1440,16644243480),(1441,1139544860908855483),(1442,8560226104488653357120),(1443,1080959577744744497),(1444,8966144539505473159327),(1445,14020088508102268911676),(1446,13577366650333239574576),(1447,7084252354570109820987),(1448,8855301946026721869968),(1449,7084401006900703273116),(1450,13356465095208189386826),(1451,136352328163480),(1452,76171477315282263801692328),(1453,15828445955703509360720),(1454,9298280542513307254996),(1455,1094477526070509718),(1456,1094477526070542490),(1457,869297544030929050),(1458,7600896314764337471503),(1459,5111677298568682889535607944765462),(1460,119310837670022),(1461,1139547611231781084),(1462,1139544862318100653),(1463,136905573990569),(1464,6715398548333900587023),(1465,157786428899416),(1466,133606434906293),(1467,1288077324264357913),(1468,1094498968359362743),(1469,71032435610616092207415434),(1470,37781330205426611837419534),(1471,14027399334),(1472,134156727967954),(1473,1292566082363932698),(1474,139104597278893),(1475,3579082731499056414794),(1476,175930249584669),(1477,846779546229530781),(1478,13356005721448725102666),(1479,1585320401323089943),(1480,32342381650910976496230442),(1481,3579064711049407315982),(1482,3579064710499651502097),(1483,1288061931101593622),(1484,98967590600759),(1485,1044959372189958338),(1486,3579082731499056414746),(1487,16644923619),(1488,3579064711052628934726),(1489,139104932995265),(1490,13577312604388730871887),(1491,73450914385104509913620614),(1492,132506319249577),(1493,4612208495364301086808),(1494,122408351372412926619615298),(1495,157240564899862),(1496,1094503917638238408),(1497,190771777732688),(1498,837755298369495067),(1499,65893393987040002270527634),(1500,1657439569421631592),(1501,563003285641371677),(1502,1012721393541574235948121702410),(1503,12765583798204147130397),(1504,1585329197751697487),(1505,56220806433131001501376543),(1506,708167596529302829302966247448),(1507,1288059732078313497),(1508,5132066196407620016681475903127746),(1509,1085496717980573866),(1510,1288077325875011610),(1511,1017914133046411399),(1512,106115154296862),(1513,16711958697),(1515,136904365760681),(1516,1121529913046130869),(1517,436897547735801904),(1518,846779546028163211),(1519,136905574195416),(1520,1116976276310319127),(1522,134156726722611),(1523,19260776508),(1524,1121529911972389045),(1526,12765561280205473407007),(1527,29058670652),(1528,138555110088899),(1530,3579082724901046706193),(1532,8265136760399987286172),(1534,1139544312227045589),(1535,1288077325875011598),(1536,8043492043707663343646),(1537,136905372827856),(1538,1288072926217846801),(1539,9298212923638247186507),(1540,193528073035864),(1541,1121529914053034197),(1542,292766963208503318),(1543,104576695564619044209549341),(1544,2951834876848101343249),(1545,10551947485558790660121),(1546,106397794988025603334725646),(1547,4612122915974116933661),(1548,3394610782210705539094),(1549,136904365695145),(1550,1058448728716075162),(1551,1139544860908806301),(1552,9298253519816232632522),(1553,7158129430352400441490),(1554,13577366650333239771216),(1555,9298280541963685331113),(1558,12765709898993713274909),(1559,136905372827824),(1560,9335169527061367455956),(1561,1062978719844114637),(1562,176478126538832),(1563,29059686465),(1564,9335079443521531822237),(1566,133606435012778),(1568,14020088505352482938909),(1569,14020088509751939129436),(1570,132506319397062),(1572,132506990485703),(1573,132506990485680),(1575,1085495067505336465),(1576,76171477315286115313942738),(1577,199567870754904),(1580,1085496717980950733),(1581,1585329197751664719),(1582,4612208489316651565116),(1583,176478126571608),(1584,13892272214),(1585,23689961532),(1588,508960090112925713),(1590,15168250022),(1591,29319845722916825340444701),(1592,37783101309046965024546833),(1593,1585335794821431325),(1594,75264524164657480039145531),(1595,3579082725447916797974),(1596,1139543212648243401),(1598,927825092632322126),(1599,1085463728873414798),(1601,1135039612953690313),(1602,136901345656862),(1603,1044959370579132584),(1604,1139544862318362829),(1605,153824247165813226898073070772647151149090),(1606,4464548965583463874585),(1608,1445681871819456526),(1609,1044959372928204994),(1610,1099011912359174291),(1611,616566986015765833424005963970),(1612,123615100291544634567647238),(1613,117269494144196338226946082),(1614,175930249584699),(1615,9187564040476931244226),(1616,10883876259756947619846),(1617,1139539913106481325),(1618,1139547609687875765),(1620,76473487157030168680571050),(1621,13288415331),(1622,842273746773524627),(1623,842273747780214938),(1624,1139540462862180509),(1625,1139539913106366621),(1627,136905372827817),(1628,1139547611097555113),(1630,1139531665762648237),(1631,122407096840658888262115334),(1632,626472924476854024459007885506),(1633,29319808829428677921341469),(1634,133606435135689),(1637,8966176069101918019757),(1638,175926223003701),(1641,1085466478122491990),(1642,279803768724232382397687652426),(1643,122105197422654854925770786),(1644,1094478076094660755),(1646,3579078226249758515226),(1647,1139513521471725722),(1648,792729752825897095),(1649,1058449279075868826),(1650,133606435135701),(1651,1085463729074946190),(1652,119861331779730),(1653,1139544860908757171),(1654,8633913992245169733770),(1655,127558516859049),(1656,1094478076094881962),(1657,8670987648019868237962),(1658,4169401058206027431950),(1659,1121529913046163637),(1660,96768768688297),(1661,103366643761299),(1662,1288079523287638030),(1664,8265082710607321956496),(1665,9298023808193931911324),(1666,8966135548799832473746),(1667,6567734513308464062525),(1668,4624869764775942602002249773301894),(1669,1085495065357689003),(1670,129206173147179),(1673,15167774855),(1674,72846193324476700395323568),(1675,824246153117778006),(1676,136905372745894),(1677,76471494575357099667628080),(1678,837769598330101899),(1679,129207784546474),(1681,711647911263723535),(1682,927828394320977935),(1683,13577312602188029493265),(1684,4169256920474741555214),(1685,8264843975289668640829),(1687,14631223386),(1688,7600896314770914394139),(1689,15033172023),(1690,8412584591307564245134),(1691,16912924796),(1692,564559297937638673671957897362),(1693,8412526042313250930856),(1694,846779545692659851),(1695,7158183480145401471146),(1696,7158183480145401471149),(1697,8634085116382599127127),(1698,810742502202261534),(1699,1661872248267030542),(1700,864790096045736000),(1701,58035339234529919429312576),(1702,72844938756707061037490322),(1703,824256600088977543),(1704,1135043461848514738),(1705,7084337941660231131200),(1706,9298244509318241452204),(1707,72844938756707060769087634),(1708,102816283992218),(1710,124258639724678),(1711,133606434980006),(1712,133606435258534),(1713,12550840490),(1714,11745444009),(1715,121510666330258),(1716,76473561196211341052076178),(1717,1139539913509134509),(1718,1139539913509036205),(1719,842269349196808334),(1721,8264857502583775559738),(1722,72846340947976033335263408),(1723,1860030631871332366),(1725,12322906976431257542726),(1726,12322906976431257542670),(1727,986391685037899935),(1729,1139547611231781052),(1730,9335151511563211866284),(1731,626471413208682846405227020459),(1732,15167963241),(1733,71032730812578761746538634),(1734,1032515441575152628765896966170),(1735,1630427866926506026),(1736,1080994218401956011),(1737,8633787863964255625246),(1738,623994626140594960057253593254),(1739,121510196109458),(1740,123709286932626),(1741,36574175493945280184918033),(1742,124256626532487),(1744,96768768532615),(1745,8929233021562488823895),(1747,1085496717980590253),(1748,8265100726655300206736),(1749,130303873360038),(1750,70729023428980979902275750),(1751,70729023428980979902259366),(1752,128655344132265),(1754,10604191774),(1755,139104597278901),(1756,139104932823221),(1757,12765628834750780792858),(1759,1139544860908757149),(1760,13355929156955920621615),(1762,8043735295270669844679),(1763,96768768655499),(1764,129203220398110),(1765,8043708269824413597895),(1767,124258304319667),(1768,129203220455454),(1769,128104850071694),(1770,9298276039463032750258),(1771,8375632554165831827623),(1772,136904567423128),(1773,123159866613912),(1774,563013731270271005),(1777,9298086833846011830353),(1778,7600761199081552486428),(1779,8744810635517526139046),(1780,68915892985501815422681256),(1781,4929100957977402469016370397888576),(1782,981899631557959818),(1784,129207985979598),(1785,76170591479687581155328059),(1786,16175112368),(1788,1094475325906346131),(1789,601696894284332867983982583872),(1790,13356005721448725102634),(1791,1117024664151195814),(1794,58639654547857848767987850),(1795,8265069165717538734161),(1796,711616023278788623),(1797,9298240006267967209642),(1798,1116991675178483832),(1799,15033327712),(1800,12765628834200420999194),(1801,13355924648408021327914),(1802,8043492070650799120522),(1804,8892389116999019921579),(1805,332155970161831553097925803421914123976860),(1806,9298276039463032807607),(1808,76473708765689468830515373),(1810,124806650757288),(1811,103366643826731),(1812,8412557571359201657000),(1813,564559297457987292910505246854),(1814,68915671624569631903293594),(1816,869281600037437456),(1817,1094478076094898346),(1820,102816283967549),(1821,842270998598623371),(1822,824254950485901447),(1823,851276548451647627),(1824,1657454962584387632),(1825,8670987630975357599883),(1826,9298240006267967250602),(1828,106113408876560),(1829,66195846802871445708161179),(1830,86869069873182),(1831,1022419931495760042),(1832,136904432951468),(1833,136904432869548),(1836,1288077326948753422),(1837,73753441168057331587858579),(1838,846779546028318867),(1841,76171292622636806326075564),(1842,981870484633411611),(1843,10552519480646496935950),(1844,8265123242997524987979),(1845,16644980918),(1846,1139516821147631786),(1847,9187564040474582171816),(1850,8929151935873978343439),(1851,136355684024416),(1852,100065758928919),(1853,711654509138894875),(1854,6862891406993494630427),(1855,837756402310529047),(1857,32342123247851515010080785),(1859,16242032718),(1860,10551947470166701629457),(1861,1085495067438088337),(1863,12322780866295170981919),(1865,1441214007528095791),(1866,8892393620597305114769),(1867,1135039063398908045),(1868,1288072927291629590),(1869,292759816382890001),(1870,103366643826847),(1871,16711983320),(1872,6936818045462236225706),(1873,1099011913835569335),(1875,106113543094288),(1876,508966138500620336),(1878,123315045737123898500644930),(1879,1058470171944239243),(1880,91284746309640615218200616),(1882,9150666048727065870478),(1883,711616025426518031),(1886,50180385215554181418736295569766285346),(1889,124258639724687),(1890,212947450041573385342862573574),(1891,702630267856855126),(1893,1288072927291629594),(1894,10552249226187290042394),(1895,1121529913650045097),(1898,76171514199766513990631595),(1899,75264598474123358590607554),(1900,1085497267669303441),(1901,139104664576182),(1902,1139544311153000630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe620b5c9a514d1 0x12044f9407b80f6 0x285424a8399946e 0x120409c8b928793) (w 0x20ec41688250136 0x3b2a1e4c3c91032 0x641e444af976a 0x22ba1e4c58b04da)) (q (w 0x1be470684750572 0xf2424a809b0d12 0x130e17180788793 0x16241e486c985d6) (w 0x162c1368019154a 0xc74193832302fa 0x1afc311897e8793 0x16442ca853d0902))) (q (q (w 0x2ed40c089d10f26 0x2584453809b0d92 0xc8c552817d0792 0x642c4831d064e) (w 0x25c20bec58b04da 0x2f421e4c82d0a0e 0x1a244b0417d82fa 0xa6c31c46c992e2)) (q (w 0x1a24578897f100a 0x6ac34085950f32 0x1b8e1cb86bf0c0e 0x20fc4c183991379) (w 0x2a94371858b154a 0x1b242c5826d0032 0x383434488a68dc7 0x1afc37186230e07)))) (q (q (q (w 0xe5c2c585890ace 0x1fec0c38806872f 0x1e064c588aa8dc7 0xc741938323072d) (w 0x141c3f6417d82fa 0x164c1e48483102a 0x5f45e843978b22 0x1c3c51b892482fb)) (q (w 0x13e449247ed8f3e 0x2c2c3f685951157 0x9b400c88271a92 0x12045a249e78b16) (w 0x1fb42ca4a6988ea 0x88449a850714d2 0x64413832b0436 0x240a3f6c58b04da))) (q (q (w 0x1e7c00f870f1442 0x159c2838591124e 0xc8435e89350a7a 0x1fb44f38303060e) (w 0x21cc29088271246 0x9b400c807b02fa 0xcac49a401f8b16 0x5f400f81bc8fdb)) (q (w 0x162c136801900f6 0xa6c30e83fa803f 0x20144bf897d1302 0x106c3438689033e) (w 0x260a03dcac308be 0x1ec432891b00aa 0x156561846114e2 0x1e4c02a818907c5))))) (q (q (q (q (w 0xe540cb879f0e62 0x388420086be80ab 0xe543118b6d0572 0x5f6221897480f7) (w 0x65c193807b00aa 0x1a0202ac58b0b0a 0x162c193805500f6 0x67c0cb85870b0a)) (q (w 0x2d2400a842280ab 0xc9c26443e3914e 0x1540cf808d100a 0x162c0cb83dd07c6) (w 0x1a042ca40558b0a 0xc9c2c58aa500f6 0x161c2c2819f032e 0x2e8c5a4807880f7))) (q (q (w 0x120429e816b1516 0x229c27c85950b22 0x6402a807b106e 0x125202ac58b04da) (w 0x161c02a8961064e 0x5dc7364055863a 0x156191805480f7 0x2ae21eec80d0b51)) (q (w 0x117c20d892f1512 0x120c2ca87931586 0x249c2c38923011a 0x6441384f90b0a) (w 0x154492858b04da 0x107c49743e3803e 0x2ae46c186070c3a 0xfee2ca87930fd6)))) (q (q (q (w 0x1541f181950ff9 0x290455a43e3803e 0xd0c585866d07f6 0x13e455c89231a92) (w 0x24942c58019104e 0x161c1368585124e 0x15da1fdc01f00aa 0x35a433084530966)) (q (w 0xc1c06882fb0d7a 0x162c1f18ab907f6 0xfee00f80550b0a 0x2efc1a582cf148d) (w 0xd0c1c589030282 0xfec1b083031a92 0x1e7c3c986d914e2 0xf8c42685450b22))) (q (q (w 0x209c27c8585124e 0x24942c5826d0032 0x24921f1c01f00aa 0x100649a83fb8d12) (w 0xf8c00f80550656 0x34946be8882803f 0x116444481ab1ba2 0x30f412f8a0480ab)) (q (w 0xf9402280be87c7 0x1fec370876900fa 0x6ac20c86c30d9e 0x3e407e8149049e) (w 0x2254482845f08c2 0x26c0c18181112e 0x1c3c0b48055030e 0x1e4c561879f0dda)))))) (q (q (q (q (q (w 0x38c40d586e280ab 0x1e7c38780550906 0x6ac2bd40558a36 0x146c2ca85910906) (w 0x1543878bc48833 0x6422c84190f3e 0x15628d858b04da 0x2cdc09e8e891009)) (q (w 0x16442a189848833 0x6ac20c89d10f26 0x2a8202ac0551542 0x4f420cc6890dde) (w 0x146c2c580550b12 0x210428389c480ab 0x6455280548847 0xc9c18e858b04da))) (q (q (w 0x146c2c5858880ab 0x215474480568887 0x20bc4c288a5127a 0x9b400c813d1216) (w 0x1c3c28d858b15ea 0x2bd42c884430f3e 0x2a9202bc51b0b16 0x110e2c5826d0032)) (q (w 0x15c2c48bc30279 0x146c02a8af50886 0x2fa02ac3270b16 0xf941e2804500fa) (w 0x1b0c23087690dc2 0x51c07e84831932 0x6040c188050286 0x229c04d824f0356)))) (q (q (q (w 0x21ec41788a5127a 0x5a42c5826d0032 0x2b0c3cf86ed0e1e 0x120c2ca8aa10f26) (w 0x20fa03ec9611c92 0x1c3c3448aa3146e 0x34940c140bf8f3e 0x288c41681010356)) (q (w 0x50e3cf870f017e 0x120c34481ab1029 0x15403e81430b2a 0x9b400c831d064e) (w 0xc7403e84950b16 0x10644ba407d864e 0xc9c03e8583027a 0x162c552407d80aa))) (q (q (w 0x2584257887a8287 0xf967638984878b 0x1e7c3878c610789 0x2dda1e2c3e50b22) (w 0x2e5a221c82d1a62 0x243442b84958202 0x288c22185831062 0xf143cf870f017e)) (q (w 0x162c13680190286 0x12be51b8818817f 0x15de546855710c9 0x155c4b945a98d12) (w 0x16a42c846e190a6 0x1f41e280bf0dc7 0x9b400c80550286 0x60a02ac3270b16))))) (q (q (q (q (w 0x150c6f1407d8112 0x2012376c5950b22 0x4aa377c9610906 0x1a042c1857b143a) (w 0xfa2095c5950b22 0xc8c02a43e98866 0xe5c2a1842280ab 0x210427c8984872f)) (q (w 0x1da66fa87bc8af7 0xd6c3b482b90b9d 0x1bbc3d2858902b2 0xc9c18e858b0256) (w 0xf92095c59508ea 0x164409581ab0b52 0x162c13680190286 0x1bb2095c32700aa))) (q (q (w 0x150c5464397872e 0x2a942c8817d0b53 0x64193812b0b06 0x1622095c58b04da) (w 0x1f6c43d45cf8a36 0x130c1ad46ed900a 0x20b408089608987 0x2a8c0c0817f0136)) (q (w 0x9b400c84c30266 0x1e7c193870f0b16 0x130a377c0550256 0x20123b4c1810266) (w 0x310c4be44c98992 0x1e8c35c898512fe 0x386c5af86650b7e 0x2bd41938ccb1c3a)))) (q (q (q (w 0x5fc07b80790b16 0x13240d584c30266 0x5f438187690112 0xc9c3778583027a) (w 0x1e543878a9d063a 0x154136812b0f3e 0x1b8c1e240558646 0x9b400c80bf0286)) (q (w 0x5b2095c5cf0b16 0x2fc2c841218242 0x162c3c0839315ea 0x16620c8058817f) (w 0x16457a8bc300ad 0x15e09e8aa5017e 0x162c09583930e05 0x1642c1805680b3))) (q (q (w 0x15e2c5826d0032 0x387402cc68706a5 0x15c1bf8e251c1a 0xc8c02a831d064e) (w 0xf2424089d880ab 0x15e2c585910b26 0x2d6205fc19700a9 0x11d46f9412b95ae)) (q (w 0x190c32486890c0e 0xc6c2d585bf0612 0x215209ecaa11aa2 0x1f641c9c8650d12) (w 0x2a3409e82cf02fa 0x1e7c36c818b1542 0x6455280790b22 0x162c05f8af504da))))))) (q (q (q (q (q (q (w 0x4f602a85850572 0xf1642a8af912f9 0x1e418e813d0255 0xb8c74e413d864e) (w 0xc74095813d06fe 0x4ae02a832700f2 0x2a8418486890789 0x37fa09ec17d151a)) (q (w 0x4f42d58dd5062a 0x1e7c36c8079063a 0x2fc57a832700ae 0x4ac02a85870b0a) (w 0x15e2c5826d0032 0x332c58d818f1459 0xc7473185b706fe 0x1e402b82e31c3a))) (q (q (w 0xc8c02a826d064e 0x15e5ac8aae80ab 0xfea05fca1512fd 0xc8449a801f00aa) (w 0x1022095c01f00aa 0x24d423a813d84c6 0x24c434486f90132 0x10c49185210732)) (q (w 0x6443988270b06 0x249204cc58b04da 0x16443cf870f16ee 0x264493814b0a86) (w 0x21cc4818827126e 0x22ac2c5826d0032 0x162c1368019104e 0x2640958d488133)))) (q (q (q (w 0x24d204cc01f00aa 0x4ae6a486890642 0x162c00f80550086 0x106c1f1892e8613) (w 0x139c0494399882e 0x2b0c53883990a3e 0x22642c88ab90f26 0xc24049c5431256)) (q (w 0x249c021892309f2 0x24dc04c85850b0e 0x6400f8055104e 0x32ba021c58b04da) (w 0x155c493884d02b2 0x2dcc51b40998a86 0x160c492892309f2 0x9b400c8873104e))) (q (q (w 0x2ebc65743098b16 0x22343cf884d0e1e 0x249427c81010b22 0x24dc04c8309124e) (w 0x7c02a8873104e 0x2662c5826d0032 0x564492806706b5 0x155c493884d0712)) (q (w 0x19e49b858b0a86 0xd6c1ccc13316ed 0x2134171870f0712 0x16444468ab70f3e) (w 0xf1649384f90202 0xf260c087871b75 0x19c18483c51249 0x209c43980991a92))))) (q (q (q (q (w 0x1542c5826d0032 0x32ba021c043003e 0x4ac4924067829e 0x161c04989228133) (w 0x13e449b8585124e 0x10c4928099104e 0x1542c5826d0032 0x1a243f64043803e)) (q (w 0x7c02a80430127 0x7e00f8055124a 0x7a021c70f146d 0x1f7456040558742) (w 0xc260188b5e8257 0xf1648e814b1329 0x383220cc4ef1811 0x120c40944c380b2))) (q (q (w 0x8443245cf92de 0x256445e89ab138a 0x1a1c4dd46b99236 0x1bbe04d8cf48dc7) (w 0x1be604d848113e1 0x35da371c6e31379 0x38aa3b4c7930906 0x1e0600881eb0016)) (q (w 0x2b823d1c8d51b09 0x3c08e47a5872a 0x212c09d890c8f7b 0x264a3edc1811cce) (w 0x123c5a645038a06 0x2036346882e8fdb 0x22ae5cb89db10ad 0x171246ac69500f1)))) (q (q (q (w 0x9d24f3c1fb043a 0x155c6f24a159472 0x1a244be4a2d9bc6 0x20ec27c897e9473) (w 0x29a65a5898e948f 0x242a544cd4312f9 0x296a557c82509f2 0x13e442a4a5b8c12)) (q (w 0x2ade2ab8ab59032 0x46418c8ae303b5 0x2b8673a881295af 0x3a5a111c2230825) (w 0x9b44e4441384d2 0x41618581049393 0x298227bc15509ed 0x1a943a04a61871a))) (q (q (w 0x38607089de8e83 0x1eaa341c3d70d05 0x79471045b18b62 0xb9e1738e5a8f57) (w 0x7ba220c5b30881 0x79c09441ef8b7a 0x277e08d8ad68253 0xd7239bc1e70e6d)) (q (w 0x79c53d45338a66 0x2a3e2f48a8e94f7 0x1cda341c40b0d05 0xe6c53d47378576) (w 0x2b5e241845e94f7 0x25fa57cc3d51b51 0x4640e747d58faa 0x97c0bb4b0b8236)))))) (q (q (q (q (q (w 0x1ee3ee807a9637 0x26da59bc14119b9 0x9641254a399472 0x2d663048998968b) (w 0x19725d7c0550e19 0x1d844854bc38782 0x2f161338e0a8ec3 0x4400a81cd1ab9)) (q (w 0x38945e8c1eb0016 0x25f427e883897ab 0x2fae17081d097c7 0x34fa5f9c2011bfd) (w 0x22221e7c243079e 0x218235cc99f0d72 0x2fde41d8885092a 0x245a5fdca9d1881))) (q (q (w 0x16425fbc97f17ee 0x2f944704c098a86 0xd2e39f8a710696 0x105438e80010389) (w 0x3702000c1c90e22 0x82c00085af0b66 0xd3413c825305e2 0x1cb41168a2915a2)) (q (w 0x1c1c3858a771676 0x28ac44140018296 0x82e6d682828393 0x36ea178c3231a75) (w 0x5042a28bc114e6 0x39ec732887c882b 0x26c00081868b5f 0x16ce11a8176830f)))) (q (q (q (w 0xc546e382830f3a 0x1fc0de471185c2 0x1f8c15e407f8192 0x12046bd471d8a86) (w 0xd741c585a48f3b 0x1f8c11d85a48fc7 0xd6c17081ce8b4b 0x27ec1d447e386ba)) (q (w 0x28ae2a28bc093f7 0x1f8a568c2451d5d 0x38444914be5871a 0x2192614c92f124e) (w 0x28463f4c2b8ace 0xabc0fa82829877 0x1f8e5ee87e2987f 0xdea061c6b70185))) (q (q (w 0xc04675437b8f8a 0x39407386628d6f 0xa2c10d85b297bb 0x92c6b145b38512) (w 0x3136120835e988f 0x19025dccaf11771 0x18da62ac5b90b76 0x1fac2f64c578532)) (q (w 0x41608281f098cb 0x7c61128e390d55 0x2392633c3791695 0x3412635c7f918e2) (w 0x31ee1e183c1002e 0x2ea640c2990ead 0x29a44c64c8f8c2a 0x29a604587ee931b))))) (q (q (q (q (w 0x205a653c14b0a45 0x1e1c6534cb58116 0x351c5a64ca793b6 0x1fec151808b090a) (w 0x32ee0d781ad1206 0x331e0a08371118d 0x164a2c7ca730b1d 0x120c04687698ed2)) (q (w 0x33263388bde94e7 0x1cee241873b1809 0x17b420883e11955 0x2b0c3f58af11af6) (w 0x182424087e10fce 0x36ea208c41b1696 0x22123f3cb4b1286 0x2d644cd49439b26))) (q (q (w 0x32ae304841e96b3 0x2b6a667c41b1719 0xd9c4634cd180e2 0x2164734822d0282) (w 0xd9c58448c79332 0x336e15a82889613 0x18546254cdd8402 0x2fe61e98bf899d7)) (q (w 0x33fe43c84811109 0x2fba687c5dd14fd 0x2e42688c78d06ce 0x231c4944b91845a) (w 0x284e5098930918f 0x2f1a1a5c1410695 0x30b443c4d218276 0x8d43ee4d2d90a6)))) (q (q (q (w 0x106c5fa4d4785ba 0x2c060ef8b0097eb 0xd6a462c4391189 0x33826a3c35d1a8e) (w 0x5440e74ce18406 0x356e719864b00e2 0x17ba6b4c15103a5 0x35c64b9896b147e)) (q (w 0xd624fac1f913e9 0x23145188151039e 0x317c50748c58872 0x35de3d68a0e98bf) (w 0x22120aac1551ad1 0x35a64458883199e 0x425accb591341 0x3fc74c4d7989ee))) (q (q (w 0x3fe47d88851076 0xe9c14683611a7d 0x22c1518ae49afb 0x35f66be83aa9b03) (w 0x2a3a6c9c70f0f69 0x3612547c7930fd6 0x220a6cfc3830682 0x38940954c019802)) (q (w 0x192c0388e328257 0xc6c1678b0c80e3 0x358c2864b0d8402 0xc471e450d9aca) (w 0x1c6671f87189b4b 0xa1c0c8871106bd 0x1c4614181ff03ea 0x926d4c41b0be1)))))))) (q (q (q (q (q (q (q (w 0xa1c0124dad8b66 0x2f0a6d9c087011a 0x18841ef8bc38786 0x36f65458b6b0cda) (w 0x41673c810510dd 0x370e1e185b7093d 0x2cb2663c54d198d 0x23b26e6c7cf0ce2)) (q (w 0x377e4b08dd18d22 0x18f624d863d0175 0x3786199832f1a75 0x25cc4b184ab1a59) (w 0x276c73e4def92c2 0x38244024df382fe 0x380604581829bef 0x1812701c2431879))) (q (q (w 0x60a039c24300e6 0xde43564e098e1e 0x386e11a826a9c2f 0x186e572861b0755) (w 0x1d9261bcc370f3d 0xce270ec5010a0a 0x6544094e1f860e 0x11840f68b3e9c43)) (q (w 0x1d344f58ac304ee 0x11d446f8ae10756 0x300c14682a90576 0x2e6c2d68619185e) (w 0xc1c1a9857f12de 0x2f7c1958b231266 0x1f3447e8957064e 0x15fc64f4ae18bae)))) (q (q (q (w 0x26a45708c970b5a 0x2baa570c5d712ae 0x188c6014aeb8936 0xcac33c8353093e) (w 0xc8457584ad17be 0x23f44ab89a915c2 0x274c64e4ae18f9a 0x360259fca2115d7)) (q (w 0xcb441e4c978202 0x23f46c0c813192e 0x25bc57089bb0f9a 0x20f2711c8870afe) (w 0x26c71181b30852 0xa64443857f12de 0x388e4c08ae11376 0x10a614c809b0851))) (q (q (w 0xa0c6ae82390b59 0x23f2715c2a719c2 0xd4a717c7cd0642 0x23f41008e2b0656) (w 0x38bc6c08e318f9a 0x26ec3e688fd1302 0x15fc4b7888715c2 0x24ca570ce23004a)) (q (w 0x23f45708d81864e 0x2b8603c85810f9a 0x23f402a82991265 0x388e570899d0f9a) (w 0xbc1a9825d0191 0x12f4270877e9c5f 0x1e41968da2897b 0x1dfe57087cd11fa))))) (q (q (q (q (w 0x102271ac09b08c1 0x15042c94e378932 0x1dfc4c04e3988ee 0xe240418e1a9c7b) (w 0x1f346c088fc8107 0x2ac7184d8180f2 0x386e3e688fd0642 0x2c5c70d8c691025)) (q (w 0xc841a989811b46 0x2b844ce832d0656 0x1f3447e83151b02 0xaa43118c2e98d3) (w 0x38c463489ba9c63 0x23f4195832106a6 0x184c4dd4c698f9a 0x204c14682a30506))) (q (q (w 0x221c0438e1b15ca 0xc6c07b89df162e 0x23f4195832106a6 0x5e24efcd810f9a) (w 0x8044ef4e3184d2 0x1f3447e8c6913bf 0xa04052881298d3 0x120468d828d0546)) (q (w 0x1d8c4dd876b12de 0xd7472e83151a9a 0x31a411a838b06b2 0xcac190835312ae) (w 0x2b844ce87cd11fa 0xe2c25442819b02 0xc841a9800712ae 0x31a63e688fd0656)))) (q (q (q (w 0xe8457080a10381 0x1f3447e832d1b02 0x26ec2e787c29a37 0xa3415482a70756) (w 0x23f4195832106a6 0x3604570899d0f9a 0xa1c0568d1a9a9b 0xcac1908353046e)) (q (w 0xa046a687cd11fa 0x35360578ada9a37 0xd4c14082371a36 0x1f3447e832b0642) (w 0x2b459088869a37 0x1d344e88adb010e 0xd841cd83a710c6 0x8dc63489191a36))) (q (q (w 0xcac19083530502 0xa066c087cd11fa 0xc841a9823715b5 0x31a63e688fd0656) (w 0x31a405080ad0381 0x1f3447e832d0742 0x1b3a634cd8115c2 0x4044c04d1b81f2)) (q (w 0xcb441e88870306 0x274404387cd11fa 0x368c4c04e3f8e9a 0x38fc2c385cf0b2a) (w 0x26743e688fd065a 0x386c3aa8a6315c2 0xd5e17083569c37 0xd5c3b180330505)))))) (q (q (q (q (q (w 0x218c48c8361046a 0x2e2464e83a7051a 0xc841a98e1b0756 0x36043e688fd0656) (w 0xd5e63482811386 0xd5c3e68adb11f9 0xd2416789de86af 0xda464e874d0e7e)) (q (w 0xd5c11282351232 0xd4c14089c318d2 0x1f3447e832b0642 0x56471642819b02) (w 0xa06140807886af 0x22402fc05f0305 0x23f4190807893bf 0x9641a98c698f9a))) (q (q (w 0x30bc4dd4e1b8436 0xc841958a0f1636 0x60c4e880790e9a 0x1f3447e89a9010e) (w 0x3dc14088df1b02 0x2c6c61780789c7f 0x11844b74e479352 0x191474a83e108ea)) (q (w 0x176c2d685f70b92 0x23f46348e471752 0x204c4dd8e1b0f9a 0x1ddc13a82971c46) (w 0x36040c1870b0e5a 0x89407b828111be 0x3c00c811c8c8b 0x1cb61408ae1000e)))) (q (q (q (w 0x11cc2e585fb0b59 0xc841958e2e8bf7 0x17ec01c81cf0226 0x1f3447e807912ae) (w 0x26ec7118bda8bf7 0x1cb42fd84750932 0x204c4b789810efe 0x38fc32280890136)) (q (w 0x3604570899d110e 0x62c70d828111be 0x17ee3e688fd0632 0x1312322c0070f79) (w 0x12044b78583032a 0x28742ca85911026 0x2b7a262cae1133a 0x1cb61b08d811a7a))) (q (q (w 0x360471188d90989 0x26046d1828111be 0x23f4443811515c2 0x16144c844c58f9a) (w 0x218c3968a6f0a8a 0x1d8c2fd8d81133a 0x26046d181190236 0x23f4443811515c2)) (q (w 0x161c2e745fb8f9a 0x6545ed8ae1133a 0x368c6c0899d0bf6 0x221c08a8ae11302) (w 0x172208ac7cd11fa 0x128424c83ef0632 0xa3414b86491026 0x13144dd85d7022a))))) (q (q (q (q (w 0x23f4443811b00f2 0xa0446f8d810f9a 0x25bc4f78594822b 0x26743248e8b08ea) (w 0x3dc14088df15c2 0xc841a944a1822a 0x175c25082bb0582 0x1dfc03c87cd11fa)) (q (w 0x23646c044a19302 0xa0446f8e23098b 0x12fc06b875a8bf7 0x1b1c0a2899081af) (w 0x25540f987670b06 0x1e0a0f9c96f1172 0x35c0f984ed13c6 0x5fc0c18095011e))) (q (q (w 0x360445c8955134e 0x237c07b86f91c46 0x121c24585910502 0x4543bf85fb0b2a) (w 0x36044f28ae1133a 0x35e14088df1c46 0x26ea0f9c47517b5 0x35e4c084a101ae)) (q (w 0x1d6a250c35d1231 0x204a25fc4cb019a 0x360408a80d71d36 0x35e14088df01ee) (w 0x165208ac3ab1b01 0x1316570899d098a 0x204c1468e3700f1 0x360414088df052e)))) (q (q (q (w 0x49c1fb804889db 0x1bc408883a705ea 0x1b0c00286dd1936 0x33c72c802900c6) (w 0x3a6471a845f0302 0xa4c276896f0136 0x1bdc56184c5052e 0x1e7c3c989e10e1e)) (q (w 0x22e44aa89a70b2a 0x3604570899d0f9a 0x17c2024c28111be 0x106c2b7853f18a6) (w 0x1b3c32887bb0eca 0x1eaa088c47708f6 0x444029824b0252 0x26d41128279004e))) (q (q (w 0x24644e180cb06ba 0x255c1b1837506e6 0x267445c8955134e 0x12423a863115c2) (w 0x3604147828d0136 0x3a6406787310266 0xd8414088df0e1e 0x1840e2827880a7)) (q (w 0x33c398809b0d9a 0x44638d870f1d32 0x9e411283470941 0x335c64d8111004e) (w 0x269c1d3836100a6 0x26c3e688b912aa 0x1cc40998d810526 0xa0446f870f1d32))))))) (q (q (q (q (q (q (w 0x1d74177405392de 0xf7c2ed84bb06a6 0x119432486230c42 0xdec4e181118c8e) (w 0x26a4029879f0b22 0x22e44aa89a712ae 0x11d414088df1b02 0x25bc23b847b0b9e)) (q (w 0xa34570899d0092 0x255c4d4811080a7 0x360445c8955134e 0x446146828111be) (w 0x1b443d486690ba5 0x4444e18ead175a 0x22e44aa89a71382 0xa4c3188ae1133a))) (q (q (w 0x360414088df051e 0x298c088c5910812 0x14c3a887550fae 0x11dc23d85cf08ea) (w 0x2b844ce804912de 0x1e4c0884053851a 0x60438489d10fae 0x173c23a828d00a6)) (q (w 0x11ec14088df0136 0x2674024896f08ee 0x14fc0a6405395c2 0x1b3c37d8765087e) (w 0x33c0138061000a 0x60413b82751452 0x1d344e889eb1d32 0x269c30a89b5022a)))) (q (q (q (w 0x2b844ce88b912aa 0x1614088df0136 0x33c01380610d9d 0x3a640c0827704ea) (w 0x9e04d89d113d6 0x144e18ead145e 0x360445c8955134e 0x11dc23d828111be)) (q (w 0x2b844ce804912de 0x300c618400580a6 0x1d9475684bb1386 0x1408a874d004e) (w 0x22e44aa89a70a7a 0x11ec14088df08ea 0x2674024896f08ee 0x1642002c05315c2))) (q (q (w 0x14c002802791b2 0x166c08ae1133a 0x1e7c4f084ed0755 0x3604570899d0b22) (w 0x2f5c1a94053800a 0x185431183210b5a 0x160c4c840619806 0x4564e185430223)) (q (w 0x1f3447e807900c2 0x12423a8ae1133a 0x38f44438053000a 0x12633c8bde800b) (w 0x1c8c2ca8a6b1025 0x1e4030804908ea 0x1f3447e89571352 0x237c6c08ae1133a))))) (q (q (q (q (w 0x300a029ce3d0502 0x2bec7104061827a 0x11d42ca879f13c2 0xd4c5dd886300c2) (w 0x2b844ce832b0642 0x1414088df1b02 0x270c71e87cd11fa 0x2bea029c07900a6)) (q (w 0x173c5ed413d986a 0xa5c71e8ae1133a 0x360414088df1026 0x162c38004829b) (w 0x5342d686df1ca5 0x23f44ab8005193e 0x1e42eb80530f9a 0x26ec71184c4800b))) (q (q (w 0x14e14088df000a 0x3ec08184cb0eb5 0xcb441e8125024e 0x9dc139805d1302) (w 0x25544d38213041a 0x388c3e688fd1172 0x14c243848b1382 0x298c2c887510dea)) (q (w 0x144dd8a0f0eaa 0x26746c0828111be 0x14fc08840fb95c2 0x40e2ea87a70e2a) (w 0x122c4aa89a701f6 0x14c240896f090e 0x283c3aa8a630b22 0xa0446f80051376)))) (q (q (q (w 0x3ee570899d1b02 0x181c35386bf1385 0x18da088c53d06c2 0x298c2c8811101f6) (w 0x388c6c08a0f0eaa 0x2b844ce828111be 0x360459580051376 0x26ec14088df1c46)) (q (w 0x388c6c0846f000a 0x144dd828111be 0x44659e863681f7 0x180429f842b1321) (w 0x26d44aa86a50882 0x10ac300414d8c0e 0x5344e18af31322 0x3604570899d0c0e))) (q (q (w 0x89400289bb1c46 0xa0446f822d136a 0xc846598352829b 0x2bcc66189c310c6) (w 0x16c410485831322 0x8b44da814d0c6e 0x36043e688fd1172 0x270414088df1c46)) (q (w 0x14c240896f0916 0x144dd8ae1133a 0x8c44f41c58a7a 0x27ec589805b01aa) (w 0x25540e2834d0692 0x267453787cd1172 0x1d3439f8e2315c2 0x3604749875315e2)))))) (q (q (q (q (q (w 0xa0446f80051376 0x3540118ca0838b 0x27ec5898eb100b6 0x18da011c34d0692) (w 0x75c011814d0206 0x22e44aa89a7038a 0x25bc243848b0f9a 0x267453780530902)) (q (w 0x1cfc4f58e2315c2 0x3a4c3a98af10e9a 0x237c00289bb1b02 0x89c011405b8502) (w 0x22e44aa805b03aa 0x1cfc4f58e230f9a 0x26ec6c08e930e9a 0x8e14088df000a))) (q (q (w 0x270c001838b0221 0x38a44c885430a7e 0x7b418d832b0b06 0x2b844ce89a913f6) (w 0x14f44e08e2301ae 0x3604749875315e2 0xa0446f80051376 0x337a001c7cd11fa)) (q (w 0x304c5bb88630266 0x260441e88871322 0x2b8400c85870b06 0xc11281150502) (w 0x1d344e880231232 0x25bc07d8e9314de 0x14c240848b090e 0x388c6c08ae1133a)))) (q (q (q (w 0xa0446f80051376 0x5fa001ce3d11aa 0x1607c8123019a 0x1b6a011c09b1175) (w 0x150c28f40538902 0x3360ff87b680b7 0x74206ac0a10f61 0x149a06bc76b015e)) (q (w 0xd845a540fb958e 0x35bc59a80108207 0x19945b741118482 0x120c3b4411589de) (w 0x71610085ca829b 0x162200fc01f1251 0x1ca0e8c15b02c2 0x15f42c08d8b0872))) (q (q (w 0x8145e740738afe 0x75e00c81c083ab 0x836043809b1b59 0x26da113c1ad0ff9) (w 0x329445342778836 0x1124218427980ca 0x440058d0885df 0xaa46858ce6868f)) (q (w 0xcdc198817686a7 0xdce2eb83a286c7 0x127a1bdc38d0465 0x2e6a1fbcc030b7a) (w 0x10fe2eb842b8746 0x16b2250c4af10a9 0x178c5668bd31972 0x52c4a58a20895f))))) (q (q (q (q (w 0x2f7c02483f68977 0x2bec5ad875487ef 0x200c4b282a9119e 0x17941fb8c2f08ea) (w 0x228c31180610e6e 0x175c1d180491246 0xfde5ef867b095e 0x2c310889d150d)) (q (w 0x300c71280150022 0x19ec1fb8ae700c2 0x175c1d184af0b7a 0x243200acbdf0092) (w 0x136a024c8ab1be6 0x2ea1fbc61513fe 0x3502223c5fd088e 0x90c6be44af8552))) (q (q (w 0x2e6c20185c2898b 0x13b60a88b0489b7 0x1b222e7c2a30c71 0x7e400845d38afe) (w 0x1bc7218b3305fa 0x16ac61e8cf300e6 0x1ce121857d0afe 0x37fc7618dd30b89)) (q (w 0xb5616a88ec8bab 0x37422f1c57f1d0d 0x15fc2e98961064e 0xd8411989728bf7) (w 0x20b2328c3a7193a 0x2f345bb88ed065a 0x25cc2b888528cd3 0xe9c64e865106ce)))) (q (q (q (w 0x15c633489d10e9a 0x248a328c2390ef9 0x174c4b085fb0ae2 0x160443c89090296) (w 0x178c2be857f12c6 0x17ee69a82888ae3 0x1c3c1d38a3b16ed 0x7c46b8466993c2)) (q (w 0x25cc51f87b50fd2 0x248c19388ec83e3 0x21e44b086690d22 0x16ac32b81f10b02) (w 0x2b3435186650b4e 0x15c42e985e30b3e 0xcb46e841f18afe 0x174c4b081f1105a))) (q (q (w 0x1a444b041f18afe 0x156443546798afe 0x29345bc8b0501ce 0x228c33c88ed05c6) (w 0x1a8c33881f1138e 0x15f42bf85e30b3e 0x32f20f8c5710ba6 0x2f2445185e38716)) (q (w 0x24ec2ee85df14fe 0x15c42e9857f12d2 0x16ac3cd467983e2 0x1a34348800311da) (w 0x1a7c2b8857f12c2 0x25ca33dc1f10ba6 0x15fc6ef46798cf2 0x35c41c48e268d4f))))))))) (q (q (q (q (q (q (q (q (w 0x1ed433c86a51a5a 0x169c25386690f1a 0xc3cd8ea305c6 0x228c491882d0d1a) (w 0x1a9c1908327065a 0x7c4110869f0cf6 0x258443c85d30ae2 0x16042be857f12c6)) (q (w 0x19a6274817e83e3 0x79c3138bc900f1 0x255a33cc38b0d7e 0x19e633c893f0d1a) (w 0x61233dc2391521 0x40470041858136 0x6dc0da87ef1032 0x1b1e4f189248d4f))) (q (q (w 0x11bc13a82250c01 0x18e43038ab311a2 0x121449286c70f8e 0x106c4be841700ca) (w 0x18642d684da88df 0x30bc03085d71042 0x1b1e4bf893f00f2 0x131657d84c50049)) (q (w 0x1922366c3891489 0x397452f46cf8bb6 0x1a4447c46dd8142 0xc4452546df92fa) (w 0x20146fb82970d82 0x179418188a70c16 0xc4643d897f06c2 0x182e20e80e703b9)))) (q (q (q (w 0x18244c2838b1b05 0x173475486c18c0e 0x1bc65b786a3114e 0xe9230dc09b0c35) (w 0x175c74583111466 0x9ba188c7cd0c62 0x9be02082c704b2 0x8f469b8dfd0dbd)) (q (w 0xe24333835d1b06 0x87c03f42c7944e 0x172423383ed1462 0x1fe16e88a70bbe) (w 0x34dc60481150579 0x1041b0838d0d9a 0x7b403f4115944e 0xd6c1128273058e))) (q (q (w 0x25fc137811506ba 0x21543d081cb0622 0x5fc6908133197e 0x27ac3f58a9d14c6) (w 0x1d54043809513a2 0x2b94402874d0e9e 0x4146978e9b0756 0x25dc00c8583105e)) (q (w 0x5ec30d89610afe 0x289c49e893f114a 0x10447787cd0d1e 0x34da03fc26d0742) (w 0x12045e087c30a86 0x21ec2c38961141e 0x2c6210fc97700fe 0x1d344f58275011a))))) (q (q (q (q (w 0x21ec2c389610756 0x1041ae822500fe 0x9ce4a4833884df 0x87c2c9897f08ea) (w 0x642c28d2f0a8a 0x9bc42a858112ee 0xd6c16e89e30f3e 0x10447787cd144e)) (q (w 0x1fc43d826d0742 0x11d41818272843f 0x15145e0859312fe 0x34bc4b0811510aa) (w 0x25dc00c85850b0e 0x21ec13683a1144e 0x298c3a78a9d00fe 0x16041b083a90eaa))) (q (q (w 0x21ea137c07f10f6 0x9ca15ec07f0b02 0x164c2538475083a 0x1d545388a630a46) (w 0x282c1d5897f0e9a 0x151400c858712c2 0x215469782bd12ee 0x87c099814f02be)) (q (w 0x9b403f887b04de 0x23bc3e68a270082 0x278c3c6407f8742 0x25f420b8e02843f) (w 0x229a137cdbb0a4a 0x16ac767855919ee 0x169c632879284e7 0x11d426d86070b26)))) (q (q (q (w 0x10746698409185e 0x24fc20d851f094e 0x25f215ec5d712c2 0xaf409982c784e6) (w 0x9be4b0821f04de 0x15144c2837b10a9 0x2f0215ec53d0a86 0x9bc4bf831191b2)) (q (w 0x161c6978961057a 0x1fc0128a270b0a 0x9be47787cd0082 0x27d412083ed039d) (w 0xdee6a3835d19b2 0x7e44fa84710b65 0x1fc0128a2712f6 0x13bc16543a58082))) (q (q (w 0x123c46b8d370b26 0xa9c13188051b06 0x397436f8c230d82 0xe9445383e3046a) (w 0x14942538417083a 0x941bd81330a46 0x289c47787cd00fe 0x87c020893f12f6)) (q (w 0x5fc08384bc843f 0x122c243813b0a46 0x298c08a859310aa 0x1d544e88a71153a) (w 0xea4537874d0e9e 0x146c2c4821f06c2 0x21ec477868f12f2 0x2582083c97704de)))))) (q (q (q (q (q (w 0x41c4ba85830622 0x334c204410792ee 0x164c27784751992 0x41c4bf88d90b22) (w 0x9447787cd144e 0x31fa083c97700fe 0x41440287b106c6 0x6040bf8c05010e)) (q (w 0x289c43d897b0082 0x2b3420c8948822b 0x351a10fc44b04f2 0x25ec66982af070a) (w 0x30bc3338d5484f3 0x9cc10f83e504f2 0x1d344e881150266 0x175c4f1879f0756))) (q (q (w 0x258429e826f0742 0x41c15e89750b06 0x1fc0128a2712ee 0x45647787cd0082) (w 0xf945a68159058d 0x18e43038b6b1a6e 0x160c4b084810a7a 0x10451382bd12ea)) (q (w 0x25fc59588ef0f9a 0x944bb8107022a 0x1ad4453410780fe 0x181c30486c1130a) (w 0x278c3e38637022b 0x1f342e685df15a6 0x34dc2a386a884df 0x1bc4566875d0cca)))) (q (q (q (w 0x72c67b8c930f42 0x17b423e84790b4e 0x24fc4bc81150c72 0x258420d868f127a) (w 0x9bc2be8d2f0afe 0x41c4bd80730dbe 0x289c03f80250f9a 0x1fa43da804111de)) (q (w 0x9e664a8ce884e7 0x10743388cc90606 0x24fc45f8d7519a6 0x83423142c792f6) (w 0x7840fc89f507c2 0x258420d877b04e6 0xb1c4bf8d2f0afe 0x25ec03986df04de))) (q (q (w 0x41c2be858110f6 0x23bc3e6807f004a 0x27845788041144e 0x34fa03fc3ab0ea6) (w 0x41e11a837f054a 0xa82137c03507dd 0x18e2139c93f020e 0x2492150c4810f82)) (q (w 0xb1e513807f0666 0x27e2150c1150541 0x11d461781051126 0x289c03082b90032) (w 0xb2e2c5817b0082 0x25dc16582a112fd 0x289c2c189610afa 0x249402088ef0f9a))))) (q (q (q (q (w 0x333a150c4ef00fe 0x25fc74c8d371b26 0x165c03081050466 0x11642c4859d0a1e) (w 0x5ec47787cd144e 0x235c72443119a5e 0x25fc446811510aa 0x25dc00c82cb020a)) (q (w 0x169c18889610afe 0xdfc0bd8025190e 0x229c1508d2f09de 0x24941978273058e) (w 0x289c47787cd00fe 0x4542f742a18082 0x30bc383897f1676 0x89412f8abb02fe))) (q (q (w 0x195c6ac83590266 0xcd40828c870b4e 0x229c1bf82a10d46 0x9cc4bd817b058e) (w 0x1f3403f8925065e 0xa860208a2711de 0x106c15e8a731d4d 0x161c697897712c2)) (q (w 0x9cc01285850b02 0x10451388ef0f9a 0x106c6bf8974857b 0xb1e13a845f044a) (w 0xa8415ec2bd10f5 0x1fc4928a27065e 0xb1e04682c68543 0xb1c01281891a8d)))) (q (q (q (w 0xdfc453431192f6 0xc44753436386fa 0xcbc139431186c6 0x1bb424282c6874b) (w 0x67c76642c7900a 0xc4443d42c7858e 0x9d42f8809b08b6 0xb1c099835d044a)) (q (w 0xd8c1d28025022a 0x34843088df6858f 0x6443d882f147a 0x15fc2c18d2f0b0e) (w 0xe9401282c712c2 0x1cc43878ac30fd6 0x45431b87c70f7e 0xa842e685df15a6))) (q (q (w 0x10447787cd144e 0xf7a150c07f124a 0x229c2ee823d0dd2 0x9cc4bd893f190e) (w 0x10403f892519ee 0x25f42d5802d0cde 0x289c47787cd0542 0xb1e00c85148543)) (q (w 0x1fc49283330541 0x16ac5e9407f944e 0xa8651388ef0f9a 0x2b344928c270da5) (w 0xc462ef828d0666 0xb1c20282170b91 0xa8418885df0b3e 0x23bc3e6807f004a))))))) (q (q (q (q (q (q (w 0x30dc10f42c7944e 0xa644bf8b010466 0x135c4bb8e51124a 0xc44163850909b2) (w 0xa3402088ef0f9a 0x289c2ef81df00fe 0x382210fc2a1004a 0x2a43da887b020a)) (q (w 0xa8c30488050bde 0xcdc69b8c2712fe 0x11c401a8b69159a 0x169c1128289010e) (w 0x375c4fa89250dbe 0x9cc7678c1b19f2 0x7840ef85df043e 0x10447787cd144e))) (q (q (w 0x1a8a10fc07f051a 0x2ab40ee42739c3e 0x19c416e8303192a 0x15343f389608543) (w 0x58436f8d2f0156 0xe7c50d8d370266 0xe2c52f8a3110aa 0x2841b0838904ce)) (q (w 0x229c11a87b10dba 0xa8c4028ce10542 0x249403f828d127e 0x23bc3e6821f074a) (w 0x12ba150c041144e 0x133c68a42c78bca 0xb1c453841d1992 0x24fc617840908a2)))) (q (q (q (w 0xa844bf431192f6 0x23bc3e6821f0622 0x1fc1468041144e 0xb9c11e8cfa8543) (w 0x3245dc870a85cf 0x4cc0358607178e 0x8ec0408b6304d6 0x67c43d822314be)) (q (w 0x2d9a040c5cd105e 0x25ec49f85830c1a 0x2a7417b8d3684d7 0x14145208633090e) (w 0x22341ae8c770e0e 0x59409d85451a42 0x204003826b1a5e 0x25e42ee869f05ce))) (q (q (w 0x1f34347868b127a 0x21ec10f836311de 0x41441781ab10aa 0x67c513828d066a) (w 0x201402081b712ee 0x1fc14c89250536 0x2582040c2a1004a 0x9ae37c888d18c2)) (q (w 0x1fa4099870f178d 0x199432b87471ab2 0x45456686a31a6e 0x20464385d10dbe) (w 0x9ac277882f043e 0xcd408281b712ee 0x21ec0d58855144e 0x201414c8925033e))))) (q (q (q (q (w 0xa84012807f0536 0x20602088ef0f9a 0x25dc19c82cb0579 0x2f7c277859d0a22) (w 0x189436f83590cae 0x10242f285d11636 0x2044bf8e6f185e 0x289c4bd893f114e)) (q (w 0xa3402088ef0f9a 0x1fe150821f00fe 0xb740f283030261 0xa8403f8cf70ba2) (w 0x23bc0208a270f9a 0x283c04d8c908083 0x14dc25b407f8532 0xd6c33188b301ce))) (q (q (w 0xf3a040c2dd05fa 0x4561338d6b04c6 0x87e0f885811d6d 0x1492135c5810031) (w 0x80c3b542a18a8a 0x25d45158976857b 0x161c2c2858112c2 0xb9e15187ec8597)) (q (w 0x29fc2b485d91ae9 0x171c201826e85fb 0x176c0fc86cf0512 0x2c1c30a87f484df) (w 0x1982188c0d11ac6 0x78416e8d471b2e 0x39c25b435b992a 0x1021b1c4d10a62)))) (q (q (q (w 0x1a4402043a58d1a 0x3104686834c8833 0x13d43b2445b86e2 0x504150447989e2) (w 0x94c17a8b108543 0x14091820f003a 0x94e0c181250756 0x33ca17ac10515c9)) (q (w 0x180c3d2447d8b56 0x9840b544af8c3a 0x12f618182831aca 0x1f8a287c2410402) (w 0x1c4a9828b00d6 0x143e10082410a1e 0xb8469c810705e1 0xbc64a989a505b2))) (q (q (w 0x14c61008b5f0dc5 0x2d7c2d68d1315b5 0x14c4195816b046a 0x143c170876f05b2) (w 0x274c60245478402 0x20444428133098a 0x1cd405884bd19c6 0x1dac4b685470f6e)) (q (w 0x14c4195816b046a 0xb643b782f11262 0x143c100895305c2 0xe9a178c2010636) (w 0x284166425384a6 0x13161208dc70516 0x2fc190832b02d5 0x8d425e83588a1f)))))) (q (q (q (q (q (w 0xbc418c83170a1e 0xc66346897e85e3 0x12f64c7814b122d 0x33e2287cc4b0ac1) (w 0xdfc7504531855e 0x18122a3c2a5046a 0x5e22acc42d048a 0x8543db456989aa)) (q (w 0xa7a2cbc243050e 0x3943ac429f822e 0x17461c68b8a8b8f 0x30ba2ecc2471a79) (w 0xaa43ee46039576 0x183616c8c3f0506 0x1846651844b0cf1 0x4bc54d8c3902c9))) (q (q (w 0x1a34001461b9946 0x18ce14c8b4c8c4b 0x18da31cc68d1249 0x18de442888b1286) (w 0x19e6064825d0495 0x18322b6c56d0bc5 0x2d6462b45e38482 0x266a306c9291336)) (q (w 0xa6449b468b948e 0x3a4439468f937e 0x113c442887910fe 0x2b3c74740e990fe) (w 0x34ac494444f9d32 0x1a04703899a8d53 0x1b066bc81bc8d6b 0x20e442082990529)))) (q (q (q (w 0x37dc67e42959076 0x1894541874912ea 0x27241d5874d13a2 0xcac36046d38b06) (w 0xb6400c8dd9064e 0x9046a646c18afe 0x17943ee46c18d82 0x1ac1ae82d90656)) (q (w 0x31462a406d80da 0x1b0405c806d1bea 0x3162dc85c480db 0xaec0dc46dd8b6e) (w 0x137c34f85c88dc7 0x15f42cc83ef0972 0x1c24d849f095a 0x3cc34181bd0026))) (q (q (w 0xc5419386dd1af2 0xcac19682e10d82 0x6e2079c2d905c6 0x191c11182690192) (w 0xcb419380070c92 0x1f746bc80f30dc6 0xc54193806d0dba 0x1b616c832b065a)) (q (w 0x3a7c62a859d0949 0x178a079c3d707b6 0x90461d80f3062a 0x1c62036c6c100da) (w 0xc5426240f38402 0x3cc28681e3064e 0x1f72079c3170482 0xb641958e53018a))))) (q (q (q (q (w 0xa6431b41b9862a 0x16b46ae4223910a 0x155455c43db800e 0x58c33387288937) (w 0x1a4c69144a58476 0x105c037846308ba 0x9961328d0315ee 0x2a0a256c20d1505)) (q (w 0xd7409984ad0302 0x79c16c82e304ca 0xbc1f084f70476 0x265c5e08ae8805f) (w 0x3a457a820d0302 0x25d410f8cfc81d3 0x173407487491506 0x18944b0802f0b92))) (q (q (w 0x27445618a63094a 0xf6c24d874d0eaa 0xc541968327004a 0x3cc0dc81e709ee) (w 0xb6417186c100da 0x1d2416586c6805f 0x15543aa8a630c4a 0x13dc2c085e50386)) (q (w 0x7c0ae823b06ba 0x340c388826b004a 0xb6411d84f706ba 0xb8c017858102ba) (w 0x3a616c8a1080db 0x1b2079c32d1bb1 0x3cc074823b16c6 0xbe017815d0b02)))) (q (q (q (w 0x39da036ca0b12fd 0xb8c0128055064e 0x90c2ff40558a8e 0xb8c19184c281d3) (w 0x156193805505b2 0x79c4d6879b00b1 0xc7419385b70b7a 0xeb41ac40598646)) (q (w 0xc742a38de902ee 0xc9c5d741b98646 0x15402c81b9004a 0x62c0c18aa280ab) (w 0x195c54c805981ee 0x1a6c04385cd0b8a 0x80438787d70bf6 0x19942c8879f0f2e))) (q (q (w 0x34433f8325154a 0x2a7c35d86bf0a7a 0x197429487ce8317 0x2ce40c541b99162) (w 0xf746cd88368317 0xacc158832502d6 0x16ec18e8d3b051a 0x8440c583230c0e)) (q (w 0x1f7c4c9418b8316 0x87e2c385831112 0x22242c484951855 0x17ea11dc983043e) (w 0x8ec0c682658402 0x26b42c8879f0e1e 0x14f441f80551236 0x1afc0f28aa50316)))))))) (q (q (q (q (q (q (w 0x8ee19283950422 0x8ec191831d1c19 0x27b4639418b8316 0x260c41f8143092a) (w 0x6c44c985851112 0x155c09c873b102a 0x160c4b885851112 0x4044f8423b9326)) (q (w 0x20fc0a184830116 0x21940d581a7102a 0x22244b889830476 0x8ee4c985850b06) (w 0x260c5528b73043d 0x22240a5873b12e2 0x69c0cb8815107e 0x246c11d85430356))) (q (q (w 0x65e0c589c500aa 0x8ec2a180851305 0x15448d818b138a 0x19941a589c0843f) (w 0x2cdc46d87930956 0x6744c18aa5072e 0x150c10f88890b0e 0x65c43283710476)) (q (w 0x62c4e280551236 0x130432782d6843f 0x150c59b8c5d01b2 0x6c435c8aa506e2) (w 0x2194185821f033e 0x62c4e2823b032e 0x1c0a06cc0551236 0x1f6443141978646)))) (q (q (q (w 0x65a0d8c2cf05b6 0x1a24485421f863a 0x8ee02a802501b2 0x9960f381e504c9) (w 0x84432342b1831a 0x27443c9859308ea 0xb2e1528db51442 0x108c41c82251bf9)) (q (w 0xc9414185a713b2 0x141c1008bf307c6 0x1e4c5f68591082e 0x1c1c4e88ac71676) (w 0xa0415283231442 0x99404382cb0d0e 0x21ec0c580d90562 0x16a415880d90d12))) (q (q (w 0x9410f823b0316 0x2fc287853a843f 0x196c2f98dfd082e 0xc6c2d38133176a) (w 0x25f402c8ec30302 0x2fc42c18aa3130a 0x8440f3817d031a 0x8041418239044a)) (q (w 0x1e7c3c9870f0fd6 0x9940a180870b22 0x1a1c3448281064a 0x1540c580d9054a) (w 0x8ee2c1817c80b3 0x3ac02286f7024d 0x16540bc8a170f3e 0x2e5424181330522))))) (q (q (q (q (w 0x20bc26485530a9e 0x2a344bc88a5127a 0x2dc00d8aa31542 0xf940d5823b12c2) (w 0xc940a1818d0d12 0x371c141825b04ba 0x79c0f282010bf6 0x87c02c853d054a)) (q (w 0x9b402a818b01b2 0x1a2c2408c7c808b 0x116193804480b3 0x24744338b211115) (w 0x11d43238cfe81b3 0xc9c022870c81d7 0x49e2a18bf4808b 0xc9c18e8045032d))) (q (q (w 0x1145d78024808b 0x24ba0a1c327008b 0x18d434782990c12 0x19a4616418b8c76) (w 0x65e53889d10276 0x1abc0cb83eb1285 0x18943a6874f153a 0x1a942aa421f8a9a)) (q (w 0xcac58d86028477 0x38cc03885510c16 0xd841b4884b0c96 0x8ec1d3837310ba) (w 0x192c181839e8477 0x2ddc024813305c6 0x40411d874d13a2 0x2064426884310ca)))) (q (q (q (w 0x1a2431286911092 0x1902024c6a50a36 0x21fc3038509093e 0x19dc3578bdf0bae) (w 0x385c1bc8665043e 0x2224439888110ee 0x1d343a78197153a 0x240a10fc54d0d12)) (q (w 0x89420b879b198e 0x8ee50d8a050b56 0x209c08080470249 0x24c45ef832d09de) (w 0x1c4c11d892f0c12 0x199433585b50f92 0x111426682f90c0e 0x5b435786ad04aa))) (q (q (w 0x226449a854d02de 0x11e09d892b123e 0x19944978c431261 0x2aec33085ab185e) (w 0x39c5ee832b1636 0x1c42a881650c16 0x240c1718e330c96 0x1f84023836106e2)) (q (w 0x21cc0cb86f30dfa 0x24d4473892d1242 0x5a42a6821f1712 0x1a2434686250d22) (w 0x49c49440478a36 0x2b9c24f87fd1246 0x49e490892d0e46 0x150c75180851205)))))) (q (q (q (w 0x19bc6058929099e 0x24c46018127117e 0x5e2093c6070c12 0x135425984d102ce) (w 0x59e2d58b810f9e 0x14840bc889d15f9 0x12dc25d80e701ba 0x21cc496851b094e)) (q (w 0x13a42934169882e 0x1b5c0b6c78b02fe 0x198c167834f0e8a 0x52c0b3866f02d2) (w 0x97412d80251206 0x2cb40b4c239047a 0x89420b8bd717b2 0x24bc50d8a050b56))) (w 0x146c3128607024e 0x11c4268689126a 0x21cc496869111ce 0x24f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(1,1982578),(2,10552798666438119464979),(5,1026919682631073927),(8,1026919682631073931),(10,9335174030109896605774),(12,15033811097),(15,1008911881928704047),(16,2535548817783202240660741470543901),(17,2914918868504595914778),(18,1425454),(19,436899747295928368),(22,9187577560622870315190),(23,9298280512273448853643),(32,1491030),(33,15975272224433916600345),(34,136354475810999),(35,7084261361771176714269),(36,3894613880107250239733672926634012),(37,1139543212648267957),(38,932345738448478343),(41,4169401058206027399182),(42,123158255853751),(43,76171477247701880575164530),(44,72543814246047864993816657),(45,12765709902292852555850),(47,1771099123350428106766),(48,136905372598445),(50,12886425686),(51,842273747780231325),(54,72539128259606500155596847),(56,1094478076094898315),(57,8966176091094700744879),(59,65893320177501174644793375),(60,2031858),(61,76472970675220451356410024),(62,1288055334031769617),(63,4169319980766203297823),(64,133605830910133),(65,71333523232276441975726225),(66,3579082731498989117471),(72,14955417426364607916704153666395979791),(73,864791745111187520),(76,864791745313177664),(78,102266795909178),(79,15168102569),(81,463043374289993495667569582094),(92,927837191354318991),(93,8707921672962785788108),(95,16644964464),(96,1139543208487010334),(97,626470506071744914045481230512),(98,15369781414),(101,1139543212648169648),(102,8670811988390866698375),(104,16980476085),(105,1139547611231649853),(106,842269349196734603),(107,512565815771121345115649622159),(108,86447494099215538185011214),(112,103366643605651),(116,1062978719843836079),(117,71334224208541891988955166),(119,9298276025712023183453),(120,9335151509912937783469),(121,136904567423159),(122,1103480874954039442),(125,1878051077896093722),(127,708174244735740890134583304239),(129,14020376745075893166172),(130,100066162573335),(131,873804443132747949),(133,8633724794875492786192),(136,68915671611061580860604555),(138,72544293992038858606633133),(144,703177750891737809656326856727),(147,58034269075639375516852288),(148,76473745654648178031829146),(149,76473745663674068514472104),(150,616566985609833868914660343952),(151,1139539910891774106),(152,8633923006042299809964),(154,1085497268139008167),(158,3579064711051689189393),(159,6973711533059362496566),(161,15033966775),(166,3579082724901046591502),(170,1022419930287661190),(171,707150362641645626),(179,40546383078871333891001733934432362636),(180,102444862819733609438169684320960113086281307090274684789175173151),(181,1080962878159519856),(182,129667846101154540663595034),(184,3579078225698459213853),(187,1026919682631098536),(190,16644784218),(194,10551893420373029634070),(195,282282671080404632232341659679),(197,7464550728467797665528642026471471),(205,129357461045743320324849679),(216,6369129756311500936870677155897403),(220,134156727894237),(226,124258102993071),(227,2170465435547780508135207559380998),(228,747786512751789650465547075598),(229,23757471843),(230,873790146729820294),(231,873792345753075846),(232,1008919578779279507),(233,124804368777350),(234,124257096319111),(235,1008911881325494416),(236,14905419600110310195234),(237,873793445264703622),(238,873797843311214726),(245,107214464712872),(247,76473598089726430331551910),(248,16107970638),(249,941305654340493360),(251,792729753027223687),(259,1017922379652120710),(261,8633913992795529773222),(262,68915671611056628024205327),(264,130304410247341),(273,7464550728467797512401304276033566),(275,1013415479811244048),(276,986403777450582091),(277,1139543211641249949),(280,1585320400987488281),(281,1139547611231649980),(292,837765199746654346),(293,1053937981860438154),(294,1053944578930204810),(297,3568508561317665567577734331330720396040388618),(299,1022417731935420554),(309,11678245017),(311,8892348570305299865769),(312,8412557571358731739286),(313,75264192533143952200892568),(315,9150638968849547518027),(316,73753441096016232439054523),(322,1032515441575152628214060523546),(330,7464550728467797485379706511810584),(334,1085496715094909101),(335,824242854582894678),(336,12765583798203610259485),(347,1139544312159592629),(350,113811198918791),(354,864788446912544912),(355,9187564022882731679917),(356,1080969475564880016),(360,72846377841457033391915177),(361,12987070839973862924305),(362,7600878276727670267955),(371,111225787599529899735916561),(372,837769598330101906),(373,76472638611309126447677608),(374,8929061901822569136274),(375,995415378242396298),(376,1080966727188471920),(378,55011954648175800377139214),(379,517249969341432039186687935647780430217282),(382,76473450448213248235290800),(383,12322934001327489499150),(388,8965959893569615552647),(390,1139547611096924190),(391,1094498968963309715),(392,9335137971623714734252),(393,12953501849),(396,16107069552),(413,136352328237229),(414,824254950418817166),(416,136351657074840),(419,68915929865478614002499726),(424,9335174031210750632114),(425,1085495065290580110),(427,68916852234211894783967389),(429,604188189827517859368984289455),(433,14832787611),(437,1094503915893080198),(438,1139547611231772854),(439,564566551271195428713596698780),(441,16712081603),(445,5050921699084768174258539610890394),(448,1139544311153000629),(455,132506990485670),(457,16644276252),(460,1288114711417839641),(463,76169411027718040785748122),(465,1900739),(466,1491059),(482,9298140900131283918875),(483,1585333595798167632),(484,32342160285471891861487630),(485,14794739153262386675778),(487,76171182131326297667141807),(494,810742502202146832),(497,133606435012781),(498,1134992874514653270),(500,4746623651983399795855580090941575),(503,113263121064070),(505,73450877464594764864536748),(507,76473450479740094089068732),(509,12885893184),(511,129206173704365),(512,16644571200),(516,136905372598448),(519,119310502117542),(520,309519165923789313520307920956),(521,138554573168781),(522,34156102444244244965580829),(524,1490999),(526,1121529911972421813),(527,109411771653779054783848495),(528,12175328513094859710491),(532,34155364493402207491973145),(533,127558517113032),(536,981897982156300426),(537,1053962173263995018),(540,846779546028187787),(542,85767947010076),(543,1121528813534691528),(544,307042076882487431396084695084),(545,5801279234161443803774831741747231),(547,8707921672962785812686),(549,1139543211641364653),(551,2914918868504595914774),(554,9335137989216303423643),(557,7708093146764150929878369727389722),(562,132504641470609),(567,3894502445856234809379096686108686),(572,123314123386405015691821122),(574,8966176085595867398282),(584,10671013966),(586,10551929455767118389273),(590,12322825909438941618190),(591,8892357587952331268290),(592,86443952171187560595578908),(593,136901479989334),(596,58639839069354977142349958),(599,626471110792823555704424341674),(603,119860996235410),(605,3357676757270472679438),(606,8855419042361449373723),(607,16617236399593237087901235419493253126),(611,1121529913046376658),(612,16644177936),(617,76473561164692741804105885),(620,133605831155925),(621,1044959372391334082),(630,73450582451797574131359899),(639,842259452384034902),(641,614084152805609036579018039327),(648,9187505488733100589209),(651,136354476007576),(652,819754099772031030),(654,124258706972807),(664,132502896591017),(665,66800641758581733673123996),(680,981871590655615111),(684,1058470171138973835),(688,8412710713539151020189),(692,66498779342142890883367052),(693,8412728729037172129949),(694,1139534414541709485),(695,13429788193594314203180),(696,15101018190),(698,139101979648157),(699,9298275991627162722397),(700,100065759387672),(701,1134990677303369817),(711,1562802403186245712),(715,1058448728514699406),(722,76472970648196653763477643),(726,16242262243),(727,981871590654828571),(728,36271648728982117673140258),(729,8412557569709665730702),(739,8043586647342552670351),(743,13577312604387119996945),(744,1139513522008613021),(745,16644841550),(746,9150666048729146319014),(748,1058449279075737739),(752,2535581007247792759327058047754287),(754,136905372442797),(755,1117024664621220008),(757,9298239962829606625341),(762,127556637876359),(774,7464550728467797809687260811755567),(775,13577366650333038387277),(776,9335142493366559137965),(777,1121528810178977963),(781,42041602297515933986425631546138574986),(783,72846451650951326635409584),(786,1982551),(788,1135039063399416012),(789,1080994218401956012),(790,1135037413930442924),(791,1135039063399170220),(793,111225787599529898595065903),(796,12885844032),(798,596758131924656327539518218446),(802,86871620378763),(805,1094478076094898330),(808,1058442131310518414),(809,111225344855148633803726895),(815,8855491099955487432747),(821,13724918087124272185396),(828,4746598883509989897574609851596936),(829,1058470169931014317),(830,76473598022154291630325941),(832,1080977169931051089),(834,1135043461982617780),(837,1080987066072694873),(839,9298239982621621100591),(843,1103507265045233832),(844,819738701575430231),(846,8117274542246028476477),(851,708169711669736661961190662172),(852,8265006121920630620221),(856,122406174417886809864421391),(857,9335110961021469434012),(858,1080987069696835665),(859,139102986346675),(865,14351864145614343323654),(866,1139541010403442861),(868,16644685902),(869,14315123789751604543522),(870,851283145185796182),(871,132505111232681),(872,15089887040847405711394),(873,4908937397871556651563063345422383),(874,1445717610041507888),(875,3514655),(876,3547451),(877,3579064711052628901902),(879,15704965226),(880,9298086840441269624910),(882,9003105606937009897652),(883,9187298302807128612918),(885,4612122917624860860447),(886,10552249258073597009946),(887,34155733468823776722804767),(890,3449113),(891,3547417),(892,34155733468823774910734358),(895,3416349),(896,3579082725450198671377),(897,136351522848936),(898,227051231690766),(902,16644833376),(903,3547423),(907,1801505829296980022),(910,4612208489316584456252),(911,1982646),(912,9298280539211013521520),(913,8892357580805304238225),(914,127557241856135),(915,1819520227806462006),(917,1121528812259319953),(919,1139544311153205436),(920,3547439),(921,14647165200672710262850),(922,8670811983992216232071),(923,9187564032778806075537),(924,9150639005139001606187),(926,9187573052623585460403),(927,3383611),(928,702630267856855070),(929,1121524412534620214),(933,80273610948675),(939,508963937866752048),(942,14942313105852063088706),(943,80273610948709),(944,1116994972370542650),(946,15052993570294320398402),(949,932341341542989959),(951,1080944184179867760),(952,1116972981198831736),(953,3023183),(955,3481935),(956,3514703),(960,1026919682631073959),(962,23287308348),(963,2842911),(965,3514715),(968,1053922586415644778),(973,1099011914909311159),(974,100949475383920686996774982),(977,9335151511563211866289),(982,2974017),(983,32644945066125572801159182),(984,842269349196734606),(987,1058448728514674830),(994,175930249584693),(999,1099011914909565140),(1000,71335294353922738880110792),(1001,2292152473388911681105456876044358),(1002,16242311280),(1005,10552519497145680912398),(1006,1026919683100868776),(1010,175926223003677),(1011,309519165923766794971609792538),(1013,3383659),(1019,8670987639222433071242),(1024,8633918497494601515146),(1030,10201489432),(1039,684627416971264024),(1051,810742502202212376),(1059,4169432588351825117201),(1078,123155503849561),(1094,3579078226246335963158),(1095,1012662457632960654842441908230),(1099,837768498281513018),(1101,864771402066083904),(1102,136904365957321),(1105,927840490828922958),(1107,98967590600790),(1110,1008905284121591904),(1111,1139543210835968173),(1112,133605831188693),(1113,133605831123122),(1115,34156102417216046910119953),(1117,2914918868503522131982),(1119,1121529914053107925),(1121,1135006073687965820),(1122,73449401725068867697614982),(1123,318541518243955762372604826296927750938671),(1126,596757225045801650684908077250),(1129,76473745654662473696542925),(1134,4169432588351825379376),(1136,12765561280206010277917),(1137,74962367014719950161510598),(1185,8855491084563197567006),(1188,136905372598441),(1189,1292583126337929242),(1191,8966176078997254119558),(1222,940906974040123966614305194044),(1251,1851561),(1253,12322934001327489499206),(1254,827018908498896205596313862214),(1255,1026942225639678146),(1256,3383583),(1257,2629919),(1258,176473696845846),(1259,1139544312226996437),(1261,1288079525166702614),(1262,86447346669393529881427990),(1263,1771099123350428106769),(1264,3547457),(1265,29058670640),(1266,19260776496),(1267,124257096310953),(1268,133606435258566),(1269,3383599),(1273,157786428866640),(1274,136902486646953),(1275,100617260703894),(1276,3579064711049407315990),(1277,2398346971951317467174),(1278,96218677100679),(1280,9150666049830000328902),(1281,1508768004556062768),(1282,133606502392010),(1283,96768768458887),(1284,13892272158),(1285,4169401060405050613807),(1286,103366643761179),(1287,175929444278319),(1289,8855301932278463569979),(1290,1771099123350428139534),(1292,9335174031210079535316),(1293,133606502391978),(1295,136352327458880),(1296,1288079525166702606),(1297,6040436766),(1298,16644489303),(1299,2031798),(1302,76169927396920719559073873),(1304,8965991420966902775942),(1306,138555110105300),(1307,10551929466763308425241),(1308,16644915306),(1311,8855491110951476633678),(1312,139104596893867),(1313,2398346977998698528794),(1315,1080947480969617497),(1316,9335061411529963667552),(1318,127558516924591),(1319,1121528813534503087),(1320,1139547611231568050),(1321,176473696813070),(1322,2398346971950243561486),(1323,8966144560396730990760),(1324,1589839395724034140),(1325,37783101309056311880015901),(1326,1121530463808848073),(1327,80273610948694),(1328,1139514620849135674),(1329,3514721),(1330,2892097),(1331,176478126571600),(1332,5756032712776511356943),(1334,563009333223759931),(1335,3579082729848245289008),(1336,3383643),(1337,3579082724901046837265),(1338,8707921672960839467182),(1339,3416379),(1340,508966138500620335),(1341,9335137975471669878941),(1342,1134987379708313724),(1344,10604142622),(1345,16241639454),(1346,100617126535338),(1348,1053965468308422745),(1349,16980418780),(1350,16913465468),(1351,106697038655912803757285450),(1353,12886392896),(1354,12215107614),(1355,74962367014719950161551558),(1356,100617260753046),(1357,9335079443522806939842),(1358,3416445),(1359,16980418748),(1360,16644522042),(1361,16644292638),(1362,136354475475033),(1363,9335151511563212128460),(1364,133606032556210),(1365,16309330098),(1366,103366643826827),(1367,837753100084912186),(1368,1017927327051800742),(1370,702645111263797276),(1371,5756068766866727477337),(1372,16241918016),(1373,1026919682966642856),(1374,123157516910679),(1375,15033876576),(1376,1139547611231699122),(1377,3383631),(1378,2892111),(1379,3416411),(1380,133606435078322),(1381,1135044010932404336),(1382,1139547611231748312),(1384,1058470171944280203),(1386,1139543210634641553),(1387,12322861933837510909966),(1388,127556637876399),(1389,100617059385486),(1390,1134992872366907451),(1391,8929061886975671803965),(1393,1597606),(1394,292760366138703886),(1395,8892357580805304344770),(1397,157788307726395),(1398,1094477525197996179),(1399,132505715417264),(1400,3481969),(1402,1135030266030686301),(1404,1008923428546789520),(1407,3023211),(1408,1135039612953428137),(1409,24361050172),(1410,1094498968896159890),(1411,12550840474),(1412,226503757881373),(1413,7158160953350030549130),(1414,55314813283370765346365466),(1415,1049464069583937707),(1418,96768768655375),(1419,6862977020473640075402),(1421,1067478468093370536),(1422,21476384833),(1423,9150422825756194070571),(1424,1288061931101593614),(1425,9298280542513911234761),(1426,129207784136843),(1427,72846488503903778604712080),(1428,129207784038539),(1430,73450656274819708553101480),(1431,708172432675303145588157923375),(1432,139104060407989),(1437,3416427),(1439,4612095881731566198798),(1440,16644243480),(1441,1139544860908855483),(1442,1053939631262097546),(1443,1080959577744744497),(1444,8966144539505473159327),(1446,13577366650333239574576),(1447,7084252354570109820987),(1448,8855301946026721869968),(1449,7084401006900703273116),(1450,13356465095208189386826),(1451,136352328163480),(1452,9298240005718076661856),(1454,9298280542513307254996),(1455,1094477526070509718),(1456,1094477526070542490),(1457,869297544030929050),(1458,7600896314764337471503),(1461,1139547611231781084),(1462,1139544862318100653),(1463,136905573990569),(1464,6715398548333900587023),(1466,133606434906293),(1467,1288077324264357913),(1468,1094498968359362743),(1469,71032435610616092207415434),(1470,37781330205426611837419534),(1471,14027399334),(1473,1292566082363932698),(1474,139104597278893),(1475,3579082731499056414794),(1476,175930249584669),(1477,846779546229530781),(1478,13356005721448725102666),(1479,1585320401323089943),(1480,264948790484262719457119920175),(1481,3579064711049407315982),(1482,3579064710499651502097),(1483,1288061931101593622),(1484,98967590600759),(1486,3579082731499056414746),(1487,16644923619),(1488,3579064711052628934726),(1489,139104932995265),(1490,13577312604388730871887),(1491,73450914385104509913620614),(1492,132506319249577),(1493,4612208495364301086808),(1496,1094503917638238408),(1497,190771777732688),(1499,65893393987040002270527634),(1501,563003285641371677),(1502,1012721393541574235948121702410),(1503,12765583798204147130397),(1504,1585329197751697487),(1505,16376553667),(1506,76171182140359338062487722),(1508,5132066196407620016681475903127746),(1509,1085496717980573866),(1510,1288077325875011610),(1512,8412733224389119934632),(1513,16711958697),(1514,1026933976819138728),(1515,136904365760681),(1516,1121529913046130869),(1518,133605830647955),(1519,136905574195416),(1520,1116976276310319127),(1521,1053925883809448025),(1522,626456299680560257235109888134),(1523,19260776508),(1524,1121529911972389045),(1525,7158178974346951868550),(1527,29058670652),(1528,138555110088899),(1529,9150666048727602815144),(1531,86447051377357769156001904),(1532,1008927827197239452),(1533,15385147566806989758493),(1534,1139544312227045589),(1535,1288077325875011598),(1536,8634058098081557733406),(1539,9298212923638247186507),(1540,1585335794821455960),(1541,1121529914053034197),(1542,292766963208503318),(1543,104576695564619044209549341),(1544,2951834876848101343249),(1545,10551947485558790660121),(1546,106397794988025603334725646),(1547,4612122915974116933661),(1548,3394610782210705539094),(1549,136904365695145),(1550,1058448728716075162),(1551,1139544860908806301),(1552,9298253519816232632522),(1553,7158129430352400441490),(1554,13577366650333239771216),(1556,856725237389638869256136818714),(1558,12765709898993713274909),(1559,136905372827824),(1561,1062978719844114637),(1564,9335079443521531822237),(1566,133606435012778),(1568,14020088505352482938909),(1570,132506319397062),(1571,8633918499143869104266),(1572,132506990485703),(1574,842270998598467723),(1575,1085495067505336465),(1576,76171477315286115313942738),(1580,1085496717980950733),(1581,1585329197751664719),(1583,4169401060405654593583),(1585,23689961532),(1587,114852565058373786924490781),(1589,3772978839979452278384916831936566),(1590,15168250022),(1591,29319845722916825340444701),(1592,37783101309046965024546833),(1593,1585335794821431325),(1594,75264524164657480039145531),(1595,3579082725447916797974),(1596,1139543212648243401),(1597,133603750527158),(1600,508963937866752047),(1601,1135039612953690313),(1602,136901345656862),(1603,1044959370579132584),(1604,1139544862318362829),(1605,153824247165813226898073070772647151149090),(1606,4464548965583463874585),(1607,76473450479738995181469900),(1609,1044959372928204994),(1610,1099011912359174291),(1611,34155364493402206418182161),(1612,123615100291544634567647238),(1614,175930249584699),(1615,9187564040476931244226),(1617,1139539913106481325),(1618,1139547609687875765),(1619,3394610782212584628246),(1620,76473487157030168680571050),(1621,896306371543924372040243961903),(1622,842273746773524627),(1623,842273747780214938),(1624,1139540462862180509),(1625,1139539913106366621),(1626,9297807599670978142223),(1627,136905372827817),(1629,37388310298387993573036880493321601055),(1631,122407096840658888262115334),(1632,626472924476854024459007885506),(1634,133606435135689),(1636,1121529914053034165),(1637,8966176069101918019757),(1638,175926223003701),(1639,109412398870107956041179215),(1640,824254949479268491),(1641,1085466478122491990),(1642,279803768724232382397687652426),(1643,122105197422654854925770786),(1645,1085463728604979342),(1646,1085468127255470222),(1648,96768768483463),(1650,133606435135701),(1652,119861331779730),(1653,1139543212648112304),(1654,8633913992245169733770),(1655,127558516859049),(1656,1094478076094881962),(1657,8670987648019868237962),(1658,4169401058206027431950),(1659,1121529913046163637),(1660,96768768688297),(1661,103366643761299),(1662,1288079523287638030),(1663,8855364983771751915550),(1664,8265082710607321956496),(1666,8966135548799832473746),(1667,6567734513308464062525),(1671,76473745618638075261067458),(1672,190769629978653),(1673,15167774855),(1675,824246153117778006),(1676,136905372745894),(1677,1012654900665982928595003195398),(1678,837769598330101899),(1679,129207784546474),(1682,927828394320977935),(1683,13577312602188029493265),(1684,4169256920474741555214),(1687,14631223386),(1688,7600896314770914394139),(1689,15033172023),(1691,16912924796),(1693,8412526042313250930856),(1696,7158183480145401471149),(1697,8634085116382599127127),(1698,810742502202261534),(1699,73450656103665879947215002),(1700,864790096045736000),(1701,58035339234529919429312576),(1703,824256600088977543),(1704,1135043461848514738),(1705,7084337941660231131200),(1706,9298244509318241452204),(1707,72844938756707060769087634),(1708,102816283992218),(1709,73449401725068868234485894),(1710,124258639724678),(1711,133606434980006),(1712,133606435258534),(1713,12550840490),(1714,11745444009),(1715,121510666330258),(1716,7342856270845887489854323978526750),(1718,1139539913509036205),(1721,8264857502583775559738),(1722,72846340947976033335263408),(1723,199568944275503),(1724,8412557569709195894923),(1725,12322906976431257542726),(1729,1139547611231781052),(1730,9335151511563211866284),(1731,626471413208682846405227020459),(1732,15167963241),(1734,1032515441575152628765896966170),(1735,1630427866926506026),(1736,1080994218401956011),(1738,623994626140594960057253593254),(1740,123709286932626),(1742,124256626532487),(1743,5132063721736688653471193010454680),(1744,96768768532615),(1746,824254950485975175),(1747,1085496717980590253),(1748,13355929156955451023402),(1749,130303873360038),(1751,70729023428980979902259366),(1752,128655344132265),(1753,792726998207307791),(1755,139104597278901),(1756,139104932823221),(1758,76473745663681218024734920),(1759,1139544860908757149),(1760,13355929156955920621615),(1761,1085492319867273425),(1762,8043735295270669844679),(1763,96768768655499),(1764,129203220398110),(1765,8043708269824413597895),(1766,616567590220394196610464448680),(1767,124258304319667),(1768,113261912186958),(1770,9298276039463032750258),(1771,8375632554165831827623),(1773,123159866613912),(1774,563013731270271005),(1775,13825917006),(1776,9187505475537081852076),(1777,9298086833846011830353),(1778,7600761199081552486428),(1779,8744810635517526139046),(1781,4929100957977402469016370397888576),(1782,981899631557959818),(1783,856730677555827116400691798094),(1784,129207985979598),(1786,16175112368),(1788,1094475325906346131),(1789,601696894284332867983982583872),(1790,13356005721448725102634),(1791,1117024664151195814),(1792,1288072926217814033),(1794,58639654547857848767987850),(1795,8265069165717538734161),(1796,238046347968526),(1797,9298240006267967209642),(1798,1116991675178483832),(1799,15033327712),(1800,12765628834200420999194),(1801,13355924648408021327914),(1802,8043492070650799120522),(1804,8892389116999019921579),(1806,123314123386405014953541657),(1810,124806650757288),(1812,8412557571359201657000),(1813,8929151969417539928209),(1814,68915671624569631903293594),(1816,71636972226331059042861204),(1817,1094478076094898346),(1820,1585320401255915597),(1821,842270998598623371),(1824,1657454962584387632),(1826,9298240006267967250602),(1829,66195846802871445708161179),(1830,86869069873182),(1831,1022419931495760042),(1833,136904432869548),(1836,1288077326948753422),(1838,846779546028318867),(1842,981870484633411611),(1844,8265123242997524987979),(1845,16644980918),(1852,100065758928919),(1853,711654509138894875),(1855,837756402310529047),(1857,32342123247851515010080785),(1863,12322780866295170981919),(1865,1441214007528095791),(1869,292759816382890001),(1871,16711983320),(1873,1099011913835569335),(1878,123315045737123898500644930),(1882,9150666048727065870478),(1886,50180385215554181418736295569766285346),(1889,124258639724687),(1890,212947450041573385342862573574),(1895,1121529913650045097),(1898,76171514199766513990631595),(1899,75264598474123358590607554),(1900,1085497267669303441),(1901,139104664576182),(1902,1139544311153000630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c439822502d1 0x2f5c4968b2d07c6 0x1a2449a85ab17b2 0x189428d869111ce) (w 0xf84011802482d3 0x22744f48a4d1246 0x19bc0a583df0bba 0x99c66581671206)) (q (w 0x5a42ff8d1f04d2 0x2f6459683e3082e 0x146c31285ab17ae 0x1a444738689126a) (w 0x8e4398921125a 0x1ed43d9870f02d9 0x40c041698be2 0x224113416d8296))) (q (q (w 0x226348868d02da 0x5a420d857f1245 0x239c4978adb044a 0x139c23141698d22) (w 0x15fc4918c290836 0x1c1c3858ac70eee 0x23240b480870302 0x52c37589290112)) (q (w 0x38ca044c92f0a36 0xc8452b8d4b0712 0x2c120b4c92d0656 0x38cc0a882251b1e) (w 0x5be31282e30c96 0x65e09883851a91 0xcb43878399104d 0xe24325816f0f6a)))) (q (q (q (w 0xb8c0b4832b032e 0x8c49780891206 0x21344738873024e 0x1a243128691126a) (w 0x2212011c0470a36 0x27843878a0f02fe 0x1a2c2ca8b588113 0x25b423981f108ea)) (q (w 0x17cc6fe8e13082e 0x38cc11286a502de 0x2d7c01c80310b4e 0xb8c58281d3040a) (w 0x1c432581510a36 0x275450741278c4a 0x1ed409389b31106 0x2d7c07b80890f3e))) (q (q (w 0x30bc0e98205065a 0x2c6c55d8b05004a 0x38cc0998151046a 0xe24665864b00e2) (w 0x79c0ef81e50a36 0x3852093c62505c6 0x1220b7ca991c76 0xe7c0b78025065a)) (q (w 0x11c352851b024e 0x189417181e50046 0xd0c08b8b5e8093 0x256c1c48d5b040a) (w 0x11c344804910ca 0x1260ef81e50c4a 0x1c3c6a3807d0049 0x123c63b879f0266))))) (q (q (q (q (w 0x9203ec54305a6 0x18416384750e02 0x79c0ef807d11f6 0xce203ec54311d6) (w 0x79439b8c0b0a16 0x1db4210412783be 0x1ccc28f85230c12 0x122c27884e105ee)) (q (w 0x164c2c88bc1090e 0x1a343c6879f0fd2 0x1a4447a88e90d12 0x283c012416f8a86) (w 0x5fc0998d47032f 0x23ec0b789e10e1e 0x189403e87f9024e 0x23fc43781e703be))) (q (q (w 0x21241c488eb0d12 0x1244798023008e 0xa4c4f1407d8d22 0x351c3e286cb004a) (w 0x18c09989e10d86 0x2e3c5c38b9d0f3e 0x424272810d09d2 0x8c479854300fa)) (q (w 0x93c0f381df0c4a 0x23d444888e910de 0x1a4402488490712 0x3b5c030407d808e) (w 0x1214230410d83ce 0x106c1f186de843f 0x39e2113c625082e 0x1a44437823b8352)))) (q (q (q (w 0x943d887f884ab 0x996043809b0116 0x996132857f11d9 0x344c47c822716a9) (w 0x15fc145847d11da 0x8d446284390406 0x1c1c59d8d29004a 0x23ec12a82650306)) (q (w 0x23ac1c4807d021a 0x12443788ff1092 0x11c28d86890d22 0x2cb2024c6250046) (w 0x118a03eccf71836 0x1ecc38787791cb2 0x23e420d8ccf0f6a 0x18942bf88ed00e6))) (q (q (w 0xdea113c69111ee 0x1e544768a9d0206 0x13945c7813300a6 0x1c3c0c181811cb2) (w 0x89c479854302de 0x23dc34488ff0c4a 0x3322081c69111d6 0x4fc338841d04f2)) (q (w 0x1d0c6aa82af0a32 0x16ac47c810311f6 0x146c312807d0b4e 0x23dc34488ff0d4a) (w 0xcc417a41038d22 0x89c10d8a56844f 0x146c2eb8d55051a 0x1a2447f886f0d4a)))))) (q (q (q (q (q (w 0x1a4431285ab11ee 0x23cc11d8d28844f 0x23ec14c89e302de 0x89e348886f044e) (w 0x89c67b8bd314ad 0x189428d8103004a 0x23dc34488ff10de 0x1cac47641038d22)) (q (w 0x89e0128b710136 0x89c0fc82af1b29 0xd8446242278bbe 0x23b44f083ed0752) (w 0x1fe46fe808b0f6a 0x23e414682ad044a 0x27d42d382890516 0x189403e81f90b2e))) (q (q (w 0x23ec04388eb11ee 0x1a9434488ff044e 0x4240bf407d8d22 0x3af40ec81c7197e) (w 0x1c3c1d4837506ee 0x23ca084c9e10e62 0x426084816f035a 0x23a43128d6111f2)) (q (w 0x23ec14c88f51122 0x23a4084416f8d22 0xa6434888f51122 0x104c229869c8213) (w 0x27ec0a880dd07be 0x73c33188b30fa2 0x2e9c44e8225048e 0x42436f85ab1c16)))) (q (q (q (w 0x23b40b781ed03fa 0x2dc404d80950532 0x89c47d807d004a 0x1a9428d82090bbe) (w 0x23dc34488ff0c4a 0xfca03ec69111d6 0x37f2084ccf70b56 0xa3447d83ab0f5a)) (q (w 0x33a41128a071992 0x4244628c9506b2 0x10742d385ab11f2 0x4fc33882dd19ee) (w 0x40c043807d0a32 0x21bc47f884911d6 0x189428d86890d22 0x4cc4e88b7680fb))) (q (q (w 0x2224583883f0e9a 0x16cc18f828d0756 0x16dc10082891ca6 0x28d41958dcc8207) (w 0xb8c3cd88b30b7a 0x40e34481028213 0x5da09fc5ab0c49 0x295a0a8c1fb0606)) (q (w 0x2d7c18186450652 0x4c44008b6102a2 0x22220a8c62505c6 0x394c07b83a713aa) (w 0xc0c52b416f96be 0x544099816f03f6 0x40c09f813106c2 0x18941718689010e))))) (q (q (q (q (w 0x8140aa41038b6e 0x4243448e5310ca 0x92a098c6250d4a 0x16ac0aa828d1b42) (w 0x219457280711c66 0x394c07b83611112 0x4cc0988b5f02de 0x1a9408481030d12)) (q (w 0x294c44441318c4a 0x2d7c72980f7074e 0x85c5838176827f 0x2d841b0813f02a3) (w 0x16dc08181310c96 0x1894024807d0212 0x11c352851b0d12 0x6b448740498046))) (q (q (w 0x94c02e85ee80fb 0x1c3c37b87eb0306 0x16443cf879313c2 0x241444a8543155e) (w 0x32ea02ec8251222 0x17448785710836 0x40e2eb89170c12 0x940d68e9b0ff5)) (q (w 0x1a8a084c6571532 0x17448781090b3e 0xcb473f81030c12 0x16ac48a869111ca) (w 0x1a2448d85a70c4a 0x124023884b10e2 0x1bdc12941038046 0x1e7c0a489e10e1e)))) (q (q (q (w 0x150c557859318ee 0x1840868475121e 0x24444828895120e 0x21c58b4109904a) (w 0x1c3c5078183004a 0x333c2b8413193c2 0x191448781310f6a 0x245c304810300ba)) (q (w 0x8c1968e7f0212 0x16ac48a85a710e2 0x2394344891b1ca6 0x40e31280490d22) (w 0x1fec304805d00f9 0x39fc0848e9b122e 0x169c4388023065a 0x246c72985ab122a))) (q (q (w 0x1894023884b0d12 0x23940818201004a 0x225a02ec0490d22 0x241c26d832100c2) (w 0x7ca03ecba90bae 0x302c2888aaf052e 0x2b9c249890f0ff6 0x225c030810d0932)) (q (w 0x2934012807d0642 0x244c48385d71752 0xa642a1802680fb 0x1f448b8a4d004a) (w 0x1a4447286891236 0x11642b840278c4a 0x9c1968aae8207 0x1a444728103121e))))))) (q (q (q (q (q (q (w 0x2092013c6891236 0x23944848429065a 0x94013891b10e2 0x246c03e8917149a) (w 0x189434888e50d12 0x40e53c8916804f 0x96c1ef866f02cd 0xf8c2ff842504ba)) (q (w 0x241c3038609122a 0x96414541099226 0x8042e58ab108e2 0x245c0848103004a) (w 0x225c2ee85cd00fa 0x246c5ec80270bbe 0x146c34888e50d12 0x344c58b41038c4a))) (q (q (w 0x4261008d5d000e 0x2454747841707c5 0x34a4304877b09d6 0xa645b28a7913c6) (w 0x40c4848109004a 0x9c2e685df112e 0x17403e891717b2 0x239442588711236)) (q (w 0x1a2431286910092 0x82a013c023008e 0x1e8a024cd3b03ea 0x16840a1405d8cda) (w 0x110c5fd870680fb 0x1f43238607036a 0x160443c89730a9a 0x25842be89631212)))) (q (q (q (w 0x50c2bf81af10a6 0x188c17e86be80fb 0x25a449d807d072a 0x228a03ec1430afe) (w 0x15fc18e807d0646 0x166c025407d8286 0x6c46c641038286 0x37bc1b8854d12de)) (q (w 0x29dc563810312e6 0x2c84741870712d6 0x228c69281af10a6 0xb0c15f80251006) (w 0x1f414682b30572 0x21e448489630296 0x50c2c0857f0afa 0x1f40f8814280fb))) (q (q (w 0x1f42e9805480fb 0xe45af4055864e 0xcc184407d8076 0x4c61338a1a8207) (w 0x96c0a88e251551 0xc0c10b82e316c2 0x74c1e08b78827f 0x38cc0708143839e)) (q (w 0xc6c09f864a8293 0x1d3458e413f85c6 0x59e0bf89d102a3 0x1c3c044817f10e5) (w 0x5be0f28ca88113 0x18aa0d8c2d11ae9 0x31b20b7cd9102de 0x16ec58d41c78406))))) (q (q (q (q (w 0x19cc258866083b3 0x7d66e089b283e7 0x520fec66d0cb9 0x8f45e540159746) (w 0x4361b9810c8413 0x3a20a4c0710291 0xdcc16340e9822a 0x89e1d18c92822b)) (q (w 0xd1a11dc3a309b5 0x79418841eb83d6 0x49e1b98126848f 0x18a212ac06b19a1) (w 0x574088416f82de 0x976157826e8223 0x186a132c8c7130d 0x824074426f83ce))) (q (q (w 0x9e61b98c9e81d3 0x442140c4970c79 0x150c2084111815a 0xac614b89de8523) (w 0x30bc20481270c59 0xe2c1c38e24824f 0xafe0b18c4c8573 0xf7c35e84531b05)) (q (w 0x19b42ef85dd0572 0xb2e15c86bc858f 0x112168c28d1629 0x68c55142d38afa) (w 0x1ebc43842d7808a 0x6bc353885485b3 0x2de455042f799fa 0x28e403c85ab08b6)))) (q (q (q (w 0x30b429284a7082e 0xe4c2a6813b181e 0x29dc5638a9d151a 0x132404582f70e0e) (w 0x6bc169805502fa 0xbe602282d7036e 0xbf62a585490eb9 0x9462f682510add)) (q (w 0xf24608847f05f9 0x1afa17ec13b0836 0xbe4022859b075e 0xb4c1918a568613) (w 0x1874022859b1516 0xc7403c82f90612 0x72c1288e128613 0x30443d087b91676))) (q (q (w 0x4ec20d82fd0e0e 0x25e442a897d05ee 0x1a2449e8975100a 0x6dc0d782d300aa) (w 0x11417c86a505ae 0x72e318864d0612 0x1c1c45d84e701f5 0x4ec67e841b01f7)) (q (w 0x21944c98983136e 0x1a2445b897c84a3 0x5f405f84c90726 0xbde0d78251036e) (w 0xbda17cc3910701 0xb5c18482510396 0x1541698045035e 0x22c26441cb80f2)))))) (q (q (q (q (q (w 0x6dc16b80550396 0x2a7c03d4045808a 0x37c400840558706 0x32d4445407b96f6) (w 0x9462408a5a8397 0x20c2022c3270089 0x164c27c857b0a86 0x195c18d42d38b2a)) (q (w 0x1f7216bc09f042e 0x176c67742f78d6e 0x375217ecda700f6 0x3a46b6847d1a3a) (w 0xbf403d8bf30472 0x18bc05d40e98b56 0x2ca472282868613 0x191c58786408623))) (q (q (w 0xc7668f8617088e 0xc8e6798b2506b9 0x26e44ca81871239 0x1712192c9731116) (w 0x33e209ac5db026a 0x1afa193ccef043a 0x24221a3c38b0d8a 0xd2e43c89630296)) (q (w 0x11454c80190685 0xdd60a58e10869f 0x17f21bbc23908f9 0x2f021bdc457089a) (w 0xc446794381958a 0x33b411b828a8623 0x26e420d84ba8723 0x25cc4458995123a)))) (q (q (q (w 0x2400780b6872f 0xeb660389948733 0x1f721d7c0450685 0x2b041198b6b04ce) (w 0xc7618e8c8e8783 0x2daa1edc47500c1 0x381a1f5c23304ce 0x384a17fc45f05fe)) (q (w 0xab40fb43f3845a 0x10460ef8e5283ef 0x104e07b8133027d 0x23c447c818711c9) (w 0x25ca0c3c8ed10de 0x375c6d744218a86 0x2022211c2ab03be 0x19d44e244299c02))) (q (q (w 0x32545db44398ce2 0x247216ec2dd06fa 0x110e56e884b06f2 0x258a222c6751b7d) (w 0x35c14544218842 0x17f40ec860481af 0x135c4e788cc888f 0x1940228040889b)) (q (w 0x115e14c802480cb 0x116e2d58bd3088d 0x11fe3388bd90059 0x123e07380e514a1) (w 0x16442ca847b1d59 0x1c41258e3288f7 0x125e3c38c128927 0x21243fc88b711f1))))) (q (q (q (q (w 0x19b4312449991f6 0x3860708bb68937 0x243409d8e7b1095 0x33f425044a59cca) (w 0x1a2439c44a18136 0x19b45b744ad942a 0x21943f2891a8967 0xd8456f82330d12)) (q (w 0x27443a6859b074e 0x15f4252806516ee 0x12e6032868d0b02 0x4aa260c68d00c9) (w 0x8cc1f584c38606 0x1a2454989350126 0x12e42608933098b 0x12e6032859b1516))) (q (q (w 0x8cc1f5832b0985 0x1a4441f8823099b 0x18940328a8b0d12 0x12e6032859b0972) (w 0x4c2268c62500c9 0x13445ba839d04b6 0x1a440b689b68263 0x1940be8aa10d12)) (q (w 0x289a26ac09b02db 0x135401282830402 0xe745a983eb04b6 0x15f40f8864d0b36) (w 0x4c6181813109a2 0xe4c55087e50989 0x15f43ed89d10e9a 0x4c411980651516)))) (q (q (q (w 0x256a26ac4d10b36 0x6cc26444db8d12 0x13540f8808b0466 0x12e4268859b0262) (w 0x12463d81b08263 0x13260ef81e1055e 0x6cc1468d250959 0x132401284db0362)) (q (w 0x8cc30a86210ce6 0x77c1ce86bf0d7a 0x166c545857f03c2 0x16042be84a500ca) (w 0x6c609884d10972 0x36da0b6cd2502d9 0x2a2c3118a570cea 0x4c4268857d0b36))) (q (q (w 0x80401241b18362 0xa045718c7b02da 0x3b64321849f1b86 0x2cc45fe8b530c8e) (w 0x4c40d886bf16d6 0x15f42bf84d10c9a 0x4c62c0859b1516 0x2a0c54a84cd1545)) (q (w 0x166c545813102db 0x2a2c0b641318b02 0x3b6a0b6c5810b36 0x61a0d8c131008a) (w 0x16ac21180250d22 0x16042be80650afe 0x295c02286e50c9a 0x2a2c2be81b1170a)))))))) (q (q (q (q (q (q (q (w 0x4c62cd813105f2 0x61e032857f1ba1 0x4c603281310c49 0x52c70081ad100d) (w 0x16042be857f0696 0x1940808b770262 0x2c7c6d4416d82da 0x181c6598211136e)) (q (w 0x1ce42d383268363 0x93420d85f10bda 0xb5c0f78645136e 0x256c0d88a5703f6) (w 0x181c51386c902fa 0x2a2c35f86bd0466 0x2c740328689088a 0x1c1c4e88b3b0e9a))) (q (q (w 0x13142c0857f02da 0x1942688131035e 0x5b62be859b1516 0x20fc19583eb0255) (w 0x2a2c344816d1046 0x13442cd844500ca 0x5b603286910262 0x1a4447284cd0c49)) (q (w 0x5b4032859b1516 0x4c40d4816d1542 0x5b6259812a8263 0xbdc0bb8a6106b1) (w 0x6c61a28a8b06de 0x2a2c0b6832b0e3d 0x166c0988ca50362 0x34ba0b6c5810afa)))) (q (q (q (w 0x6ce54a86910932 0x1e40b6c59f02d9 0xa0626d893e83df 0x303216bc4c51249) (w 0xb8c09d89f701ee 0x2a8c1c98a2702fa 0x7bc0b68a8b05ae 0xe1c0d8838d06c2)) (q (w 0x4c41c1857d0b36 0x8842e442d78b02 0x27da17cc1fb05ef 0x289c070c2e301c2) (w 0x289a193c5810afa 0x13b4325434b82da 0x17dc193834b05c6 0x1af433a81b102da))) (q (q (w 0x16042be813103de 0xc9e2cd82d70d7e 0xc8e1ac86570645 0x4c42be857f064e) (w 0x7bc2cd82d70d7a 0xdbe24285ce864f 0x3846ad821b1b41 0xd2c17189f70926)) (q (w 0x19d40d883270502 0x5b40f782d70d7a 0x4c42cd857d0b02 0xd1c171861081c3) (w 0x5b62cd813101c2 0x112c2b68edd02dd 0x166c1c586bf1946 0x373a0b7c13101c2))))) (q (q (q (q (w 0x5bc171816d0b5a 0x4c40708ca3068e 0x13f440d40e18b36 0xc1c6db41319112) (w 0xd9c09c8b0c82db 0x219448d8045126a 0x246c09c817f01ee 0x2f34032416f90ca)) (q (w 0x246c09c816f11fe 0x125441f416f90ca 0x25c42bf89830032 0x2c840b780250136) (w 0x2c8a0b7c8651236 0x114420441b18c9a 0x3a7c26141ef985e 0x2a62140c2330966))) (q (q (w 0x2f7216bc2e501be 0x1cfc58443278b56 0x37fa1a5c367069a 0x8846ff409f813e) (w 0xe762408ba0870f 0x12fa211c5730e5d 0x2ef423c445187fa 0xa061f5828088f3)) (q (w 0x126630a8c33191d 0xf7a1bec37d19e1 0x92256cce5198a 0xf4059857f003e) (w 0x12e61f68205008a 0x13e46d0828d108d 0x15fc00f8929004a 0x1c942eb89310b9a)))) (q (q (q (w 0x1a2449a832d104e 0xcb402884b9008a 0x24d439285df0bba 0x14602287fd0d12) (w 0x223467681691099 0x24a4493802509f2 0x4042bf8583003e 0x144053804d104e)) (q (w 0xfb46af858710e6 0x1a2455c8935040a 0x146022889b124a 0x12ea0b4c14b0a4d) (w 0x332255c9270956 0x161c0e040cd8166 0x1141718d4f0afe 0x220c5bb88388973))) (q (q (w 0x2d1433c44bf92fa 0x13162d6851c8987 0x1c1e9840d07d1 0x8145af84c487d3) (w 0xd645a28612881b 0x16cc6ac8e150712 0xdc18b83210016 0x161c003840d0062)) (q (w 0x15fc079832b0b06 0xa2411a82cc806f 0x11405981ff0ed6 0x114195803703ae) (w 0xeba01bc57f0b0e 0xfb417c8b57188e 0x15fc00c8007008a 0x16b201bc03703af)))))) (q (q (q (q (q (w 0xde01b851d0972 0xfb41d7cd5f00f1 0x1bb2206c037040a 0x38b44e881330c4a) (w 0x8f41d586d30e9a 0xcac2eb8e53168e 0x357c28e85b9081a 0x11410283ed0e4a)) (q (w 0x161c003800900a2 0xde01b80cd004a 0x8141f683af03ad 0x1c941f485e6819b) (w 0x7fc39a833d19b6 0xdc0538583019a 0x1360268036819b 0x18340c58a470b29))) (q (q (w 0x8f452084c308ea 0xe243cf87c706b2 0x35640998e150112 0xc6c07b811b0056) (w 0x2260128007008a 0x149470e8145111d 0x183c2a18c09082e 0x25dc417898508e6)) (q (w 0x25e449e88a512ea 0x11d45388af114c6 0x1d4c3aa8a830c4a 0xa6450787570e9a) (w 0xb8c2d6826f0faa 0x394c2bf80890b0e 0x17742e685d70d3e 0x8141f687250a3a)))) (q (q (q (w 0x24028801b001a 0xdc0538583000e 0x6e012804d019a 0x6c3d88e530a39) (w 0x6e01b80a7019a 0x6c58b80f30015 0x86c05981ff000e 0xc8405981ff0512)) (q (w 0x12f45bb883a806f 0x175c392404d910a 0x14f4069819a8113 0x13404286d70002) (w 0xdc196899b004a 0x1c00480510616 0x357c4d989170d1a 0x194312820507da))) (q (q (w 0x6c25e817b131e 0x266a000c57f0112 0x44df857f0dd6 0x263c00d891700ca) (w 0x161c44240018112 0x1d5a000c0890002 0x14414c87250b9a 0xdc01280070012)) (q (w 0x49401f803c819b 0x198408084f9062e 0x12dc14a860d0446 0x10cc22483d907d6) (w 0x1942e6804508e6 0xfb41028d5f0036 0x394c392869f0b0e 0x2bc43a886f50a3a))))) (q (q (q (q (w 0x33423a8a0f0ea6 0x94003800900a2 0x2242c1832d006e 0x2cbc1168e7e807b) (w 0x29c13a81c90306 0x27444f5803d010e 0xa642c38a0f0e9a 0x1c00480510036)) (q (w 0x941f682051abe 0x42c1832d006e 0x194312857f0b06 0x274c4ed40018036) (w 0xf145bb4037993a 0x220a01ec8411116 0xa6446e403f85b2 0x39c071813e80a3))) (q (q (w 0x2261718b79160a 0x2d42053c68d10a9 0x186430040cd83c2 0x3ce640802481a7) (w 0x51668982031d69 0x171204fc205013d 0x299462d418b870e 0x2f142ff419b941e)) (q (w 0x75e5328c9c8393 0x34620f0c30b0831 0x7d20ffc7811c4a 0xa8c40b41f58fd6) (w 0x88e64e83ab137e 0x1d2c3c885e11135 0x9be53e876f0ebe 0xa560e980b119d9)))) (q (q (q (w 0x2c1216cc4f9170d 0x1dcc693431785b6 0x7860f088fe867b 0x90c0e48e45079d) (w 0xebe2be8018870f 0x4f214dc29b13bd 0x33ac1fb413d8a0e 0x14c42ed8e18879f)) (q (w 0x175c11d425d84ba 0xabc12e43e980c2 0xfb617d8a9884bb 0x3b521fbcd1b1c39) (w 0x1374718440d8bae 0x10ce1008cac8833 0x2cfa065c3cf0195 0x98472743cf8116))) (q (q (w 0xaa46b18d488893 0x80414180450a62 0xa0c224835888e7 0x173450144498402) (w 0xd424285c908be 0xa9c25484170ffa 0x86c714826107fe 0xa343db8087125a)) (q (w 0x248406b89230506 0x11cc498820105c2 0x226a06bc0450486 0x112406f8da5164a) (w 0x90c06b8a99183a 0xc7c32240d7808a 0x2a6402283ff1a92 0x1bc6b282010506))))))) (q (q (q (q (q (q (w 0x2b6c6a9889b15b6 0x12ac001445f808a 0x105c05b8a1b0b06 0x21c1ff82a704c6) (w 0x2ae21ffc873001e 0xffc6a483070cc2 0x117c08c80e3124a 0x80456d82831aca)) (q (w 0x2a6402280d71206 0x38c5648ab881af 0x2a6406b82451136 0x357c55c40d7808a) (w 0x11454c80d70072 0x11455c40398402 0x36741108dea81af 0x38e10080450506))) (q (q (w 0x2aec6a482631435 0x16ac16d80e3043a 0x804022892d1ac2 0x11446480d70072) (w 0x76c0898b568073 0x87a071c045049a 0xc3c493421d867a 0x24dc6fe80230b4e)) (q (w 0x8940ec825b1b06 0x1146a48689126a 0x8c2c18926867b 0xa0c130805d126e) (w 0xcac1908d49067a 0x8043188689126a 0x2cec01c8925125e 0x2a6407b81830e0e)))) (q (q (q (w 0x2cc057889b05ca 0x232405a887301ae 0x11a456c4023808a 0x175c19581ff00c2) (w 0x8c4988a1f0642 0x114464892d124a 0x2d60228dfa8047 0x4b219ec0450801)) (q (w 0x184154810d16fe 0xcf4190832b03fe 0x35c4648201125a 0x3092096c0450046) (w 0x287a19ecdfd15fe 0x249419e89371b06 0x379c02485cd04b6 0xd408185a715b2))) (q (q (w 0x371c112889b1b3a 0x2324100892d0506 0x24c406b8039125e 0x3964492433d808a) (w 0x349c10e87c70e1e 0x1ff449888730b9a 0x24dc02e8400843b 0x87c56187bf169a)) (q (w 0x98410e8ad907c2 0x24bc146821b059a 0x80406b80b50072 0x4b449884851192) (w 0x1143fe80231246 0x794081824c843b 0xa0c6e3833d1136 0x2d41cc8039043a))))) (q (q (q (q (w 0x1214464820101ae 0x8c491812d1262 0xb32011c0450ffa 0xa2456d82590436) (w 0x11446482010046 0x4b41578098825b 0x8c1448adb04b2 0x8e02288c90402)) (q (w 0x3522096c04507f5 0x279a10ec0450642 0x4b449a821d0822 0x21c1448adb04b2) (w 0x11446482010046 0xa9c15680988047 0x26601180451192 0x1140718b070685))) (q (q (w 0x17bc70487b4825b 0x360c49889370c12 0x394c0ec825b185e 0x894497812d0642) (w 0xb5c05a8873010e 0x2a6408980f70072 0x226c1728d5d0b4e 0x24841418dc701ae)) (q (w 0x338410082890156 0x11446480230132 0x8e02289250126 0xe61408d0f1599) (w 0x147a049cd5f0005 0x2663ba8ac709c2 0x2a7c0838de1144d 0x23b205ac0450706)))) (q (q (q (w 0x25c206bc7f90116 0x2d0a10ec8150116 0x23aa126c3630cb2 0x11402080b50d22) (w 0xdf433a8d86816b 0xacc15582a500aa 0x1043128383016a 0x11438f4055808a)) (q (w 0x263c14d8806816b 0x19b41a0425b90fa 0x367a14dc0451482 0x2a7c2d18edb0072) (w 0x6bc0b28013008a 0xa6c5b1838319f6 0x8cc1a04039816a 0xe40b2c383008a))) (q (q (w 0x14cc2574039816a 0x5942ae81750072 0xe0c14d8b6306b2 0x2e8c1a04039816a) (w 0x68c02281b50072 0x59602283128073 0x2a520d1c18916c5 0x13c064847518ee)) (q (w 0xec45fc85510b8e 0x4146c182690a7a 0x8cc0d181750376 0x4cc0ef81e5067e) (w 0xa6c1ac803916c6 0x1141c180b502ca 0x3b410985b0809f 0x4945d288691086)))))) (q (q (q (q (q (w 0x2bc45bb80ff0246 0x1e7c3cc870f0dee 0x13bc2c885791bbe 0x160c16383f10d46) (w 0x2a7c027855f1536 0x181c29e8695049e 0x1540128bc31b06 0x19b40d18175020a)) (q (w 0x2e8c119824d03fa 0x4cc0ef81e5067e 0x59414d835916c6 0x1140208383016a) (w 0x1140208039157a 0x19b41b68d848073 0x2e8c01c8383008a 0x11451380b50073))) (q (q (w 0x1560228a26809f 0xa05ac5bd0d2d 0x10e400140c98cc6 0x17602e800281db) (w 0x289a07fca510005 0x59606f80e51532 0xaf43b88255144d 0x68e56d8a2682eb)) (q (w 0x2bb43b841fd815e 0x7f60fe8e6b057a 0x7f4109cb6100f1 0x7f40b2817483fb) (w 0x1ae03581a282cb 0x5d616b81030ee1 0x289c0358adb00f2 0x1ac1098a2680d7)))) (q (q (q (w 0x2a620d1c24300d7 0x2c43b882e10232 0x9c20f0c1e1015a 0x23fc41f82e11ab2) (w 0x26b407b810f0202 0x27440a8864a83fb 0x7f40c18625144a 0x15449a81611306)) (q (w 0x54604381e11112 0x28941208103039d 0x260c03c895b00d6 0x7f20a8c15103fb) (w 0x2f60f080bd0732 0x260a0fecaed0005 0x1de40c1846309d6 0x384c3da87b30e1e))) (q (q (w 0x89413f8d5d0b4e 0x2f440a80a500d6 0x25c40a889930836 0x22240d189b7010e) (w 0x44c096406b83c2 0x289c219817505f2 0x59403c81a312b6 0x1ac05780b30ee2)) (q (w 0x7fa035c06b08e2 0x24da059c0611992 0x15f40708927008e 0x7c01140bd924a) (w 0x2f4096ca93003f 0x11c4b040bd909a 0x5464b9896310a6 0x25fc0128cdd1009))))) (q (q (q (q (w 0x1f9c043809b0116 0x1534020897d0792 0x59609d804706f2 0x2b6c14483211575) (w 0x26c012832b0402 0x3ec67e4175810e 0x2a341d6898502ea 0x4ec0b289b11a6e)) (q (w 0x60a07dc0e10afa 0x27440c087db0826 0x26540ba8b890e9a 0x3ec4c58d2f02fa) (w 0x15f40708151017a 0x139c45d40fb8afe 0x21242d781750976 0x217c34880270836))) (q (q (w 0xe4c42a885710ce 0x15fc0a880fb10ba 0x222a07dc0e10afa 0x210c43d887d008e) (w 0x3842be80fb02cb 0x3842be816481f7 0x6040ba816e82cb 0x37c40a8868917ce)) (q (w 0x2f422180650afe 0x16ac04484a501c2 0x5460b2857d01f6 0x280405d863f050d) (w 0xf541ec82451652 0xc0416f87cf03ba 0x7e42d58df101d2 0xc420b2c36b0b82)))) (q (q (q (w 0x2a5c18441a38472 0x295a0eec5ab1be2 0x16ac04082090bb6 0x34bc02388488103) (w 0x54402086911a6e 0x89a023c57d01c2 0x2a2c14083c10bbe 0xce20a8c66d0372)) (q (w 0x1aec1318d410032 0xe41e18e250572 0x2ac2c4403981c2 0xdfc02340ab8032) (w 0x8f419185810712 0x24ba0f0c57d0afe 0x20e440789b3192e 0x15fc5ea42099106))) (q (q (w 0x30bc30c85ac8427 0xf3c4084227887e 0x1940448040849b 0x98e1b4834c84ab) (w 0x11fa134ca1b0005 0xb6c001427f8b56 0xa9616f80028537 0xa155c6710005)) (q (w 0x197400142b38cea 0xb363308002858f 0xa16bc5ab0005 0x19342d642db9462) (w 0xbe632d800285bf 0xa184c6550005 0x19cc00143118cda 0xc8e25880028627))))))))) (q (q (q (q (q (q (q (q (w 0xa19ec4b50005 0x19bc00142e385c6 0xb961728002867f 0xa1a0c64d16b9) (w 0x2dac001434d96f2 0xdfe5af800286fb 0xa1c1cbe90005 0x302c00143b198a2)) (q (w 0xf2645f80028783 0xa1e7c9e90005 0x22cc00143f19162 0xffe4eb800287f7) (w 0xa200ca050005 0x238c00144118f9e 0x10e626c80028827 0xa176c64d05d9))) (q (q (w 0x3084001402d805a 0x11a66a8800288bf 0xa238cbb10005 0x360c00144739c66) (w 0x12965f8800288ff 0xa255cea30005 0x3414001441d883a 0x12c66608002895f)) (q (w 0xa25acccb0005 0x8cc00144b997b2 0xade15b80028467 0xa25ecb050005) (w 0xdb400144c59b1a 0x132661e800286db 0xa266cecf0005 0x193403c435186a2)))) (q (q (q (w 0x1346372800280f3 0xa26ac94f0005 0x2d2400143e387c6 0xc3e187800289b3) (w 0xa26dcbdd0005 0x356c001407180e2 0x137e6a3800289bb 0xa276cc7b0005)) (q (w 0x2d8400144f78e7a 0x142e52b80028a13 0xa286ca190005 0x2b34001450f9786) (w 0x14866de80028a3b 0xa291c64d1c55 0x1cc001447d88fa 0x14c66b0800280e7))) (q (q (w 0xa1adc35b0005 0x49c00145338c96 0x6e60dc8002824f 0xa086c10d0005) (w 0x50c0014285850a 0x4fe09f80028287 0xa0a4c1490005 0x40c00141f383e6)) (q (w 0x151e55580028207 0xa03ec07d0005 0xfac00144c7898e 0x123e247800287d7) (w 0xa1bbc3770005 0x116c001412b8256 0x1116222800288b7 0xa074c0e90005))))) (q (q (q (q (w 0xb7400144938926 0x12ce259800285bb 0xa211c4230005 0xc9c0014317862e) (w 0x12b62568002864f 0xa140c2810005 0x37e400140898112 0xdae1b580028a93)) (q (w 0xa059c0b30005 0x59400140fb81f6 0x7760ee800282cb 0xa040c0810005) (w 0x5440014047808e 0xe601c800282a3 0x89a0f0c1e10005 0x95400142278c9a))) (q (q (w 0xe13f800284ab 0x3163ee8e250189 0x1afc35e86210cf9 0x122c645427f83d2) (w 0x23ec3ce88ec8a97 0x2a4144454f91f2 0x27ca2a8c1f9055a 0x157e51b855589f2)) (q (w 0x9ca2b6c4a7058d 0xf242eb8d750436 0xe1e1c38c8684e7 0x23ac47b859f04e5) (w 0xe9451381af0352 0xa8c0d482f484e7 0x21bc06b81af11ce 0x9cc47d857f0332)))) (q (q (q (w 0x30a0d7c1ad0ff2 0x79c1f5847f04c2 0x312462240c38c46 0xa8e2ee851c84e7) (w 0x32217ac405081d 0xa6436a40dd81ba 0x9cc1ef440f9d26 0xb5c62c861507fe)) (q (w 0xc4463c8a5c84e7 0x1022258c6150962 0x16e4215456f856a 0x1141d243d787ae) (w 0x26846f185928857 0x102416f823a8ae3 0xb7a065c5d70196 0xa241418ec30472))) (q (q (w 0x32c2f281fe8477 0x8ec69d40cb9bea 0x179c1d1423b8402 0x90c16f43a3879a) (w 0xf3610d89c719f2 0x2b6a0c4c189160d 0x6441d28a9906aa 0x6462c08019031e)) (q (w 0x80454282610189 0xf341af835d074a 0x6440c485810032 0x38941eb8176818b) (w 0xf340c480c5046a 0x3162c085870032 0x176411e8ded01a5 0x1841f485e505be)))))) (q (q (q (q (q (w 0x2032069c5870b0a 0x31608f84c1018a 0x2b413e81d31ab9 0xf5a056c5870162) (w 0x2c44fe411f8b6e 0xdcc0f783de8163 0x10ac0e141778a26 0xd020c4c581018a)) (q (w 0x10241908af90196 0x8ea065c32b0bae 0x2c2c18d4191823e 0x8045428dc705f6) (w 0x7be1e681908387 0x25fc3bd846f05fd 0x4f44c180cb13c6 0x7bc468808d052e))) (q (q (w 0x20144b080670906 0x25d44bb882f00ca 0x62406285870b0a 0x19e2c0842b003e) (w 0x8040c88ae30385 0x1a3403340cb8b0e 0x90c16f8ec280cf 0xe9209ec2830512)) (q (w 0x102435a406780ce 0x2be40bb418988ea 0x32a0bbcaef0812 0x11bc56b40cb8656) (w 0x25d44028961011a 0x2b0c346897f11a2 0x13bc2c285950f26 0x5dc0658b470312)))) (q (q (q (w 0x47c03380c50a2e 0x10ac1d2801f0b0e 0x19e2c08e0f0b02 0x19403c80d30589) (w 0x19c215826d0592 0x10cc056408d8d1a 0x80408885b31a2e 0x161c08f804100ca)) (q (w 0x10ac066808d004a 0x2c2a062c68d00ce 0x358c1818a99155a 0x1040328cd31c52) (w 0xabc154868d127e 0x47c0468025018a 0x267a033c0670b0e 0xc840ff408d81de))) (q (q (w 0x16623a805900c2 0x3162a28195014d 0x1b2065c4a30749 0x258406580d3018a) (w 0x1e44ba897700ca 0x10ac03383a5003e 0x1b62c285870b02 0xcac1908e5317a1)) (q (w 0x1a3403640c5823e 0x161c29180c480db 0x32e03383a50402 0xb7c1228e0507d9) (w 0xa2c0f580cb17e6 0x1544571852319b6 0x161c08f82010152 0x92033c3a500ce))))) (q (q (q (q (w 0x6c2033c06700da 0xd02036c43f04f2 0x24da054c3d50bba 0x229a065c443169e) (w 0x79c5cc40cd8d1a 0x332069c1e303d2 0x3360f381e903c6 0x16e42db83150b89)) (q (w 0x3342a380d311ee 0x276c0a5894a819b 0x3be0228a1e81a7 0x32e06584431205) (w 0x47e47880d311c9 0xf7a0c4c52f1acd 0x33454d4191819a 0x70e066849e8363))) (q (q (w 0x420f1c0cd0761 0x3340054011819a 0x79e0668bc88017 0x15820f4c0cd139d) (w 0x33428841eb819a 0x8ee066841283df 0x2b9a122c0cd1871 0x3346ba4279819a)) (q (w 0xa5e0668d3a84fb 0x15a162c0cd1c59 0x33426c4057819a 0xbfe06685a48593) (w 0x137a1a0c0cd0b65 0x3346bc4355819a 0xd7e066856a86bb 0x1c8a106c0cd0419)))) (q (q (q (w 0x33428543b1819a 0x446066811087af 0x1ca1abc0cd06ad 0x33455d4073819a) (w 0xd6e066835a87bf 0x1e02024c0cd0091 0x33413843ed819a 0x4ae066812a84e3)) (q (w 0xc72209c0cd0899 0x334256431d819a 0x7fe06681fe8867 0x84a040c0cd0101) (w 0x3340ba4213819a 0x2ce06680b282eb 0x12c2139c0cd04e5 0x3340bb443f819a))) (q (q (w 0x166066805882ef 0x266a041c2a70105 0x943118dc11aee 0x11456c8e531252) (w 0x169c202869111e6 0x135c4bb850d0322 0x266418889470d46 0x8cc23f84530c0e)) (q (w 0xd9c2078024819b 0x243c02289291bce 0x16fc55e88590c0e 0x9140c8897707e2) (w 0x175c2ee899b00ba 0x243c4a380cd0b9a 0x176119847f08a6 0x10ec09184510249))))))) (q (q (q (q (q (q (w 0x1016348893c819b 0x5a2207c4750165 0x16a0b4c3b9076e 0x1ffa02dc3b9076e) (w 0xe044e541a18342 0xed429e855d128a 0x6644274381876e 0xcac0ff41998282)) (q (w 0x117424281a08877 0x160c49c41a18eee 0x181c1c0837c8887 0xeec5c685ed12ba) (w 0x25144e587751676 0xdf61da83b70afa 0x31b40c88323098d 0x109c217874b040a))) (q (q (w 0xc3c19584b9088e 0x110c1be894d05ae 0xecc49e868912b2 0xc8e4a8840511d2) (w 0x113a0afc15f027d 0x232c1d788290202 0x160c49c83b7076a 0xdf416b8a4e86fb)) (q (w 0x21d4191840511d2 0x2a121c0c93d0b0a 0x31406182a9081a 0xecc2c1837d0702) (w 0x161443a8323127a 0x24f2061c40511d2 0x30c4ac43238d12 0x150c5d940c38646)))) (q (q (q (w 0x43423a894500b6 0xcac4ae81ff0166 0x23a42eb83210a3a 0xdf60618941080a) (w 0xdf41c0c32312b1 0xc84030843a86fb 0xe0420288e9075f 0x16c2a1858e885f)) (q (w 0x25141e481c28877 0x11d419189590876 0x25041d9895d085e 0x70e1be84ef0186) (w 0x14841f58e530871 0xecc0f4840b0702 0x70c1be840511d2 0x18410d812a83d3))) (q (q (w 0x7a41c083210812 0x70e20288e90386 0x23a427c832d1051 0x13e45d041e9880a) (w 0xedc1da89450902 0xc8e41481c312a2 0x25140ba858110e9 0x1ecc3bc89cb08c6)) (q (w 0xed416b894d171a 0x101447483bb076e 0xc8a1bec1c312a2 0xdf44ae80e1065a) (w 0x10144748089127a 0x14f4165437d8186 0xc440f48b870656 0x24f44a083b9076e))))) (q (q (q (q (w 0x101447480c30112 0x70c1be81f1128a 0x7a4013895c83d3 0x24f41be89390b0e) (w 0xd140618941008a 0x7a61c0840511d2 0x15641eb846d162d 0x13340e284b9088e)) (q (w 0x21d20e2c20105ae 0x33b42a480870976 0xee41db82cb8e96 0x7a448280c31282) (w 0xdf620288e90002 0x2bc56d82370021 0x80419584b906fa 0x394a008c40511d2))) (q (q (w 0x23a40578adb046e 0x71400882cb080a 0x25041dc83b70402 0x40f489050186) (w 0x21d2008c40511d2 0x1ecc3c581690b0e 0xeec1db822d0be6 0x30c4a081e9120a)) (q (w 0x64417283fa838b 0x111c21684250e96 0xb5c25c889d0656 0x4446581c5129a) (w 0x24f434489590002 0x24e420288e90766 0x257411282628023 0x11448f80e115b6)))) (q (q (q (w 0x25143c686d90296 0x232c0e189511396 0x5a43c487771d1e 0x7a448280c31282) (w 0x23a41db83b50022 0x64c19141c5880a 0x2b1c5df884f127a 0xed44a289cb0eea)) (q (w 0x7a448283b9076e 0x254400880c31282 0x8de0e288750386 0x241406181991281) (w 0x8dc0e2887503d2 0x149c0d0878884c7 0x71443a823704c6 0x25041dc83b7076a))) (q (q (w 0x70c4a880110186 0xee40cc85268343 0x1dd4563816910ea 0x440d0808708c6) (w 0x30c4a083b7076a 0x25620ccc1e9120a 0xe7427785070502 0x16c4ae81931052)) (q (w 0x21d44278199128a 0x149c0b4853d0282 0x118c3ba8ac70a3e 0x241400881a1010e) (w 0x25040e1895103d2 0xee41db83b50186 0x44346893c8023 0xeac16881828023)))))) (q (q (q (q (q (w 0xba202dc9e10e1e 0x30e18080b503c2 0x8ec21880810fed 0x30c20883d507b2) (w 0x86416b857f097a 0x24c1018205079e 0x12f20a0c0070012 0xb5c0a0802d0186)) (q (w 0x81400483cf0432 0x13dc0b240c38126 0x13b416b84af097a 0xfec30f81dc8283) (w 0x1ec13d82a50006 0x504007837719e6 0x15fc070807309da 0x86416b82070b42))) (q (q (w 0x1ce0618093079e 0xb9426d80dd02f1 0x17e40e7837b14ea 0x33cc1df843105de) (w 0x15a203dc0890fee 0x3d206ecd990312 0x1a1207ac1790352 0x3d41f8835f0bba)) (q (w 0x2f2c0e480dd058e 0x111c1f6806900ea 0x4c0078b25062e 0x15fc070804700f6) (w 0xf3c10c82d70b02 0x1cc10080450186 0xb940e640698126 0x642039c3d107f6)))) (q (q (q (w 0xb5c68f80759b9e 0x2f4c05983868187 0x30c25780e103c6 0x10c400784bd096e) (w 0x6441f38403080e 0xb5c68f84330992 0x372a061c069077a 0x1a468f84c90afe)) (q (w 0x30e16b80c307aa 0xef41f384250321 0x104434f847081bb 0x37140f140f585ae) (w 0x2ec1e980f581ea 0x38403482d701ba 0x15fc05d40dd8802 0x37616b80dd07b2))) (q (q (w 0x18fc04082890fed 0x11c40038d130076 0x15fc1ea806907de 0x17e407083d908be) (w 0xee16b80c301ba 0xec07080f500d1 0x22400782488103 0x9ec05a8c87097a)) (q (w 0x117c13e8411042a 0xb5c1e98c6d080e 0x17e40708069077a 0xec06180dd04be) (w 0xec2bf80808077 0x23cc5dd88488077 0x2e5a034c6911a6e 0x1a4472884909ca))))) (q (q (q (q (w 0x1d344e88691152a 0x19406580bd074e 0x120403088fa80d3 0x208c27c89f908ea) (w 0xcd409c8519020a 0x2124476832f0666 0x289454a88e511e6 0x161402280650d22)) (q (w 0x191a040c57d0b06 0x18c76240bd8762 0x2e4c067802907ea 0x26c37786f900a6) (w 0x2a014c0110902 0x5cc23940638656 0x33e4f281808187 0x1edc1418087051a))) (q (q (w 0x80413680230486 0x3d65c1817e81bb 0x14c20a0c32b1a5d 0x1a440d741658bbe) (w 0x1604023832b0082 0x318c09641698666 0x252423a8abf0b2a 0x135c11981e706c2)) (q (w 0x13bc19982f50a2a 0xc4428784b31bb6 0xcdc0b482170656 0x62621c850c82e7) (w 0x376c287843302e5 0x5a419b84b30622 0x5a46ed843282e7 0x666350850f066e)))) (q (q (q (w 0x18242c38a6d004d 0x23cc47d85430a9e 0x4b43488d370dbe 0x66458085c907c2) (w 0x1040b481411586 0x85c110833302e6 0x302447941998436 0x68602086911a6e)) (q (w 0x5cc27781990f26 0x666195814102d2 0x34da0e1c2d717a5 0x1b7a0e2c1730656) (w 0x1a4447d86090386 0x2dbc33284f91756 0x72602085790082 0x32dc169860714b1))) (q (q (w 0x150c0e4894908ea 0xcac0208b6f0cca 0x71419b81730332 0xcac0208abd0282) (w 0x7d43c9414182d2 0x14342c885a705ae 0x11fc211853d0c0e 0x26fc34680bf0466)) (q (w 0xe844bf83691426 0x9a0b9c3610a36 0x11fc2f589bf029e 0x11cc16b824b04be) (w 0x23ec03885330112 0xe843468691017e 0x245c1b0851b12fe 0x1a2c136817300e3)))))))) (q (q (q (q (q (q (w 0x384a0b9c58b1336 0x39c6b341998fd6 0xacc14d82cd02da 0x71624c804a81cf) (w 0x2402031c32100c5 0x26429e85430502 0x13bc34886df0836 0x103c6bd40998082)) (q (w 0x1a4436f84e30a9e 0x161c04c804109de 0xe9451385850282 0xbf40d182c88133) (w 0x161c1b682d70006 0x2640d1c5850282 0x2af204cc3a5144e 0x2af20e4c0410b02))) (q (q (w 0x26602085810132 0x26413586990391 0x161c6e840998082 0x34ba04cc0990082) (w 0x1a204cc0990b0a 0x19ec06d85ff1c62 0x2d416d81db0472 0xcfc0c880c9038e)) (q (w 0x109c29585350a72 0x116c0168ad1077e 0x1622016c36d05ae 0xe241eb40698326) (w 0x16205ac4dd070a 0x164416989430b0e 0x1d5454e8a630d5e 0x21463a8c9d0e9e)))) (q (q (q (w 0x150c28d814106d2 0x36e022858b025a 0x162c2c8805905a5 0x1141d3801e8327) (w 0x71e3cf89e10b16 0xf5c23a8061122d 0x139c1c18d7b073a 0x242420d851f094e)) (q (w 0x9c55085870282 0x71c1b48915155e 0x7c2a1851b00ca 0x29c4561858b008a) (w 0x283c03841c78f26 0x394c2068235004a 0x1c61d5828d068a 0x13742498103140d))) (q (q (w 0xa34038839316ae 0xd841bc84730756 0x2241e180450d4a 0x27840e383a70a36) (w 0x162c022801f0f3e 0x20bc28083ca80e3 0x162c43689790e2e 0x36c01341c78022)) (q (w 0xfe418586a5038e 0x1a2c24380590b0e 0x146c0a084750166 0x164c2c88aa509de) (w 0x150c2c5804500e2 0xd8409984c480e3 0x36e17184b51ab2 0x71e348832d11e5))))) (q (q (q (q (w 0x15f4386857d00ca 0x1e4c1e3816e839b 0x12743bd8ac30e1e 0x87409c8483172a) (w 0x246c4448865102a 0x7342c280650b06 0x160c36480650d12 0x2f3419688ec82df)) (q (w 0x5437041cf8e1e 0x7762ca859309de 0xbcc19682d50cd5 0x1f2c1b886ad0042) (w 0x163400a875d0ae2 0x259c34a84ef09e2 0x200c24684891142 0x234c0f741e18022))) (q (q (w 0x16444b9853d002a 0x77423a81e118e6 0xa020eec93b10a6 0x14f437081e18d1a) (w 0x1ad42ca859309de 0x73c3cf87e903ba 0x146c51189091a62 0x15f42c280650b06)) (q (w 0x1d020e7c16f039a 0x72e0e5855714d2 0x14f40f084e308c2 0x1ad42ca859309de) (w 0x1dec2be85850b06 0x78e3bd8c1483bb 0x7ba0f4c1cb145a 0xc44140850f1912)))) (q (q (q (w 0x160c29e81e90d1a 0x5bc0e781dd0b0a 0x22ba0f4c065039a 0xcdc19883dd0552) (w 0xbcc346866a83eb 0x15c41b880210d5a 0x202c3ae87cb03ea 0x11dc3fd87f10fe6)) (q (w 0x13c423a8de50906 0x7a42c8859309ea 0x1942c187e903ba 0x7342be80190b0a) (w 0x440e7816f0d2a 0x2f3419680d68043 0x1fc40eec1391642 0x7a66f284830ff6))) (q (q (w 0x6040a384790b29 0x154c42d884b108a 0x72c06c85570e82 0x1942c181e90b26) (w 0x73c0b781cd0b0a 0x8600880210e1e 0x164c277853d03c1 0x5bc0e680650b2a)) (q (w 0x120c0fa40d98042 0x8406c84750d02 0x7342be80190b06 0x1fba010c1cf02de) (w 0x3663fd87f103ba 0x2ffc590832d11c9 0xcb454a41818116 0x3640e781810b0a)))))) (q (q (q (q (w 0x5bc010879f0e1e 0x6062c1858500ca 0x22c5ff832d1091 0x1c3c06c8181087a) (w 0x5bc0e780210f3e 0x161403285830a36 0x16142be81bb0043 0xb046dc81fe81b3)) (q (w 0x14f40b7c0610812 0x32c1d489368303 0x2b2c2048c4f051a 0x1f9400f41818302) (w 0x60447d81bb808a 0x120423a80d90afa 0x1e4c63985910e9a 0x606032869113a2))) (q (q (w 0x160c67f830d1115 0x5bc48e41cb8b0a 0x31cc29e8181122e 0x3644e887930b22) (w 0x920b7c48108ea 0x1944388a370ade 0xb0c53788728303 0x310430380eb051a)) (q (w 0x31cc1b88795153a 0x60424a81cb0aae 0x16142c1816f17ee 0x120423a80d900ca) (w 0x217c21f80ca81d7 0x17c1168a550d1a 0xad442680250136 0x404204828d0586)))) (q (q (q (w 0x10f4425885110c2 0x364032851b01d6 0x20e2075c48108ea 0x8b4420853d0096) (w 0xd9c60b8c6f1486 0xaec4138025106e 0xa3416182b50582 0x206c41d81390812)) (q (w 0x120407588251032 0x12e06c858508ea 0x157c011814704a5 0x2114424810113f2) (w 0x146c21e885b1096 0x1bdc38789e100ca 0x36600885950f3e 0x3ae24a81bb1529))) (q (w 0x11400f813704a5 0x225473f88e513f2 0x364075891110e2 0x1a4437b89e10afa) (w 0x1e7c387858500ca 0x6cc0110b2a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136903090692231),(1,136904969724018),(2,10552798666438119464979),(5,98967590600839),(8,67),(10,1139547611097399374),(12,15033811097),(13,113812004331655),(15,123158188712000),(16,986390583445758096),(17,12281446446),(18,1425454),(19,7084261361771176714298),(20,2292172281940586827728500396671007),(22,338960288069432918503623596948209110597746),(23,9298280512273448853643),(27,4612095881731566198806),(28,5132066197616287397210596090118258),(29,129207717544050),(30,708177872841491411419981119575),(31,4746544408705659745456456798027790),(32,1491030),(33,15975272224433916600345),(34,1581239),(35,1013415479879106674),(36,70729023460508926341406892),(37,5050862265267279612955000971075663),(38,708174246064032567532456902743),(39,16980123835),(40,34155991763778153507987503),(41,4169401058206027399182),(42,2031809),(43,9298276004824792498290),(44,5050874650713297761098707363373137),(45,15975668589031088971798),(46,5132066194593862307324468281622624),(47,1771099123350428106766),(48,136905372598445),(49,136901479989383),(50,1523798),(51,1302643),(52,1008926177124130969),(53,1116995523670302840),(54,9298280541963148705907),(56,70728912640402654904459355),(57,68312167945452498931728498),(58,8338883196600926527667),(59,65893320177501174644793375),(60,2031731),(61,39050656740556452604493141366824550514),(62,896319142465953906),(63,4169319980766203297823),(64,120409476776092),(65,8707705472140105195665),(66,3579082731498989117471),(68,1017933375104016498),(70,9298276029017134923869),(72,14955417426364607916704153666395979791),(73,129205905178738),(76,12215115865),(78,102266795909178),(79,1117024664151318663),(81,463043374289993495667569582094),(83,10469924892),(84,1135044009792184435),(85,8265123216612333330575),(86,797233351983513743),(88,96218677239943),(89,9187564034978768814194),(90,539800496930583644039686439026),(92,927837191354318991),(93,8707921672962785788108),(94,8892393609601316421777),(95,16644964464),(96,1139543208487010334),(97,6899906535768206827634),(98,136903023583404),(100,124258908258418),(101,1135012671697158205),(102,3122240456195116118811389172273261614595129350),(103,292760366138736654),(104,16980476085),(105,3357676757270472679446),(106,842269349196734603),(107,7600878292668978028559),(108,4442308264048045196373203758997529),(109,8458346693065245050021560651055195),(110,8670811988390865788954),(112,2072801),(113,5030616996283765087465256223064198),(115,9335034386633261801586),(116,614089291921159232442374357106),(118,1103481422830567538),(119,136351723479104),(120,9335151509912937783469),(121,783688464549412929),(122,2213875024314985824278),(125,8634089641975949262962),(127,1139547609016713330),(129,842273745229897842),(130,100066162573335),(131,873804443132747949),(132,8338856165106819391661),(133,8633724794875492786192),(134,1121528813467312242),(136,842272098110136459),(138,1121528810917191853),(143,539798078894022058797917528086),(144,703177750891737809656326856727),(147,5111783787106199639010706759753842),(148,76473745654648178031829146),(149,9335173996571838972018),(150,15033958464),(151,1139539910891774106),(152,9150296712869919252510),(154,132506990690473),(158,7600900828267422204019),(159,842273745968218226),(160,136903828775026),(161,56524034345510701504708722),(162,1117024664151253127),(164,6936818045460558168178),(166,3579082724901046591502),(168,9335174021862888210546),(170,1022419930287661190),(171,707150362641645626),(175,8080516178031087370354),(178,1121525511174275186),(179,851216065781514262),(180,136904298537074),(181,1080962878159519856),(182,16980345013),(184,3579078225698459213853),(185,594257162170635459567154602031),(186,1121496917831049231),(187,75264524610579821497811088),(190,16644784218),(194,10551893420373029634070),(195,123707541864526),(196,9335174021863693820018),(197,136355549823142),(200,116561924391106),(201,479159448357408376839254253721737046491223),(203,175933538312257),(204,15237492543926395592746),(205,4169401058206027358255),(208,12987642858155138572376),(209,9187536994687092252786),(215,123707273224246),(216,1139532216458084546),(217,4868357726707958955210626092949583),(220,134155587002482),(221,1441275038342275101),(225,136904969625714),(226,76473450479738995181469877),(227,1121519462786007127),(228,12215115872),(232,1008919578779279507),(233,124804368777350),(234,124257096319111),(235,194072191443003),(236,130304208887976),(237,873793445264703622),(241,130576975463104840372707342),(243,626472924366164548418442690754),(245,995415927595483293),(247,1121515617918664857),(248,16107970638),(249,1139531116543623282),(251,96218610016391),(254,842266599142613106),(260,4868357718849055656971801014755407),(261,8633913992795529773222),(262,6899893022765065953295),(264,130304410247341),(265,123707139129512),(271,12322933991431280402446),(273,11807051246231269941307),(275,75264524529505680343015539),(276,986403777450582091),(277,1139543211641249949),(280,1585320400987488281),(290,1139532215182966941),(291,1139543209426722990),(293,1053937981860438154),(294,4868134869390779434767185068122143),(296,37783101309056311812907037),(297,3568508561317665567577734331330720396040388618),(298,124259444605014),(299,1022417731935420554),(301,594277111143971224361338486806),(302,1085496716638412969),(306,38884462676264131148999612585073926191),(308,129758144053362),(311,41875550224943698609341980537870835759),(312,842273747176202390),(313,9335137998014544101490),(315,9150638968849547518027),(316,1085484072456282306),(319,76473450412170705508991157),(320,1139547609688113266),(322,1032495794575179479080858001434),(328,37783101309056312618377276),(330,579424551788798115483334361226),(331,810744701695393960),(333,100617462112370),(334,1085496715094909101),(335,824242854582894678),(336,12765583798203610259485),(337,1139547609419554930),(341,136905640812658),(344,2398288421856552861713),(347,1139539910623404146),(348,1139535512979595432),(350,113811198918791),(351,986391134678147211),(354,6899906535768945041562),(355,134155586912370),(356,810742502202269810),(358,134154512908402),(363,15772442738),(364,29319845736439720394178585),(365,7158178972145177116786),(366,604180632749720056539406106738),(367,15705333875),(369,102816619585650),(370,100617327632498),(371,111225787599529899735916561),(373,76472638611309126447677608),(374,6863013045421294633075),(376,1080966727188471920),(378,14564270246),(379,13288939686),(380,124808731189362),(383,9334894775043940892811),(388,134705409843314),(391,1017933924591100018),(392,139104933027954),(393,139104664330354),(395,8338910206652945940594),(396,16107069552),(398,76473450479738995181469876),(402,41875428490876228158385511652596826159),(403,129203019341938),(413,136352328237229),(414,120410684416114),(415,136905641074802),(416,842272098110193806),(419,1139531664554606765),(421,292766414190911514),(422,1017928977057505394),(423,74961665781709730512961686),(424,9335174027361318748274),(425,1085495065290580110),(426,6936818041063652671602),(427,8080516178031825715357),(429,73752629304152505709879410),(430,842272097640358027),(433,14832787611),(437,1058459173270896754),(438,1139547610694467698),(439,13577312604387052888081),(441,16712081603),(442,104576031409769848825667615),(447,842273746773524594),(455,132506990485670),(456,8633913992245639692430),(459,5111746641952664570115418902642702),(460,927828394523099279),(462,4169401058206027432006),(463,76169411027718040785748122),(465,136355549569192),(466,1491059),(470,9298212975317508284491),(471,136905372598455),(480,1121528812863660146),(482,9298140900131283918875),(486,102816082632819),(491,981883686357368946),(493,136905372311633),(494,810742502202146832),(495,98967926169768),(497,129206173671538),(498,1134992874514653270),(500,1121528813534691501),(501,1139547609687761010),(502,98967590600871),(505,109411734719758510718410799),(507,136129065463146919049809389030130734678022),(511,1139540462795399282),(516,136905372598448),(518,9298280541963685331115),(520,1099002568523808882),(521,8892375600152152965314),(522,34156102444244244965580829),(524,606662256222175263997708968090),(526,1121511768487010418),(527,109411771653779054783848495),(528,9298140911124588765262),(532,86446460892362136071954454),(533,1581171),(542,85767947010076),(544,307042076882487431396084695084),(546,1139531664151781490),(547,1058470170803470504),(548,8375664083211715469482),(549,1139543211641364653),(554,9335137989216303423643),(555,95665095450673),(557,1121525513388982386),(562,132504641470609),(564,1135043460707270770),(568,1058473469606953074),(569,846779546565165170),(573,1010265462141132823407404638274),(574,8670951612623363326066),(575,1139547610761625714),(583,1139547605325471858),(584,10671013966),(585,70729097265501268822294642),(587,12802450262551355957273),(589,139104933027927),(592,86443952171194159812960287),(593,136901479989334),(594,138555109695602),(596,58639839069354977142349958),(597,1098993770350174322),(607,10552591539346288230426),(609,579418808948415062281202778248),(611,1121520566325100658),(614,1121525511576952946),(616,9003029023752843591794),(617,76473561164692741804105885),(618,8670897556783384019058),(622,58639839069354975934070898),(630,107214867447922),(639,842259452384034902),(641,614084152805609036579018039327),(644,842273747041992818),(647,16376160370),(652,819754099772031030),(654,1139547610493419634),(665,846779546565034098),(676,824250001945419890),(677,18777373921608059924054163248659177506),(679,6774919089568276229852973167591478),(682,1292586425208406041),(687,29319661219454987001913369),(694,134155586125907),(698,139101979648157),(699,9298275991627162722397),(700,100065759387672),(701,1134990677303369817),(744,1139513522008613021),(746,9150666048729146319014),(754,136905372442797),(762,127556637876359),(793,111225787599529898595065903),(796,12885844032),(808,1058442131310518414),(809,111225344855148633803726895),(815,8855491099955487432747),(829,1058470169931014317),(832,1080977169931051089),(834,1135043461982617780),(837,1080987066072694873),(839,9298239982621621100591),(852,8265006121920630620221),(856,122406174417886809864421391),(857,9335110961021469434012),(858,1080987069696835665),(866,1139541010403442861),(868,16644685902),(870,851283145185796182),(871,132505111232681),(872,15089887040847405711394),(877,3579064711052628901902),(879,15704965226),(883,9187298302807128612918),(885,4612122917624860860447),(890,3449113),(891,3547417),(892,34155733468823774910734358),(895,3416349),(897,136351522848936),(898,227051231690766),(902,16644833376),(903,3547423),(910,4612208489316584456252),(912,9298280539211013521520),(915,1819520227806462006),(921,14647165200672710262850),(924,9150639005139001606187),(927,3383611),(939,508963937866752048),(942,14942313105852063088706),(944,1116994972370542650),(946,15052993570294320398402),(952,1116972981198831736),(955,3481935),(962,23287308348),(977,9335151511563211866289),(984,842269349196734606),(1001,2292152473388911681105456876044358),(1010,175926223003677),(1011,309519165923766794971609792538),(1013,3383659),(1024,8633918497494601515146),(1030,10201489432),(1039,684627416971264024),(1051,810742502202212376),(1094,3579078226246335963158),(1102,136904365957321),(1107,98967590600790),(1110,1008905284121591904),(1117,2914918868503522131982),(1121,1135006073687965820),(1136,12765561280206010277917),(1185,8855491084563197567006),(1188,136905372598441),(1222,940906974040123966614305194044),(1254,827018908498896205596313862214),(1256,3383583),(1261,1288079525166702614),(1262,86447346669393529881427990),(1264,3547457),(1265,29058670640),(1269,3383599),(1275,100617260703894),(1276,3579064711049407315990),(1284,13892272158),(1285,4169401060405050613807),(1286,103366643761179),(1287,175929444278319),(1296,1288079525166702606),(1297,6040436766),(1298,16644489303),(1299,2031798),(1307,10551929466763308425241),(1311,8855491110951476633678),(1312,139104596893867),(1316,9335061411529963667552),(1322,2398346971950243561486),(1324,1589839395724034140),(1327,80273610948694),(1329,3514721),(1331,176478126571600),(1334,563009333223759931),(1336,3383643),(1337,3579082724901046837265),(1341,9335137975471669878941),(1342,1134987379708313724),(1344,10604142622),(1346,100617126535338),(1348,1053965468308422745),(1350,16913465468),(1351,106697038655912803757285450),(1353,12886392896),(1354,12215107614),(1356,100617260753046),(1358,3416445),(1360,16644522042),(1361,16644292638),(1362,136354475475033),(1363,9335151511563212128460),(1367,837753100084912186),(1370,702645111263797276),(1371,5756068766866727477337),(1374,123157516910679),(1377,3383631),(1379,3416411),(1386,1139543210634641553),(1388,127556637876399),(1389,100617059385486),(1393,1597606),(1394,292760366138703886),(1397,157788307726395),(1400,3481969),(1402,1135030266030686301),(1408,1135039612953428137),(1409,24361050172),(1411,12550840474),(1413,7158160953350030549130),(1419,6862977020473640075402),(1427,72846488503903778604712080),(1437,3416427),(1439,4612095881731566198798),(1440,16644243480),(1442,1053939631262097546),(1443,1080959577744744497),(1446,13577366650333239574576),(1449,7084401006900703273116),(1451,136352328163480),(1462,1139544862318100653),(1463,136905573990569),(1464,6715398548333900587023),(1467,1288077324264357913),(1470,37781330205426611837419534),(1474,139104597278893),(1475,3579082731499056414794),(1477,846779546229530781),(1480,264948790484262719457119920175),(1487,16644923619),(1488,3579064711052628934726),(1489,139104932995265),(1492,132506319249577),(1501,563003285641371677),(1502,1012721393541574235948121702410),(1519,136905574195416),(1520,1116976276310319127),(1521,1053925883809448025),(1522,626456299680560257235109888134),(1525,7158178974346951868550),(1527,29058670652),(1529,9150666048727602815144),(1532,1008927827197239452),(1536,8634058098081557733406),(1540,1585335794821455960),(1542,292766963208503318),(1543,104576695564619044209549341),(1548,3394610782210705539094),(1551,1139544860908806301),(1553,7158129430352400441490),(1559,136905372827824),(1581,1585329197751664719),(1583,4169401060405654593583),(1585,23689961532),(1587,114852565058373786924490781),(1589,3772978839979452278384916831936566),(1592,37783101309046965024546833),(1593,1585335794821431325),(1594,75264524164657480039145531),(1595,3579082725447916797974),(1600,508963937866752047),(1601,1135039612953690313),(1602,136901345656862),(1603,1044959370579132584),(1606,4464548965583463874585),(1611,34155364493402206418182161),(1612,123615100291544634567647238),(1614,175930249584699),(1618,1139547609687875765),(1619,3394610782212584628246),(1621,896306371543924372040243961903),(1623,842273747780214938),(1624,1139540462862180509),(1638,175926223003701),(1639,109412398870107956041179215),(1642,279803768724232382397687652426),(1643,122105197422654854925770786),(1645,1085463728604979342),(1648,96768768483463),(1652,119861331779730),(1654,8633913992245169733770),(1658,4169401058206027431950),(1663,8855364983771751915550),(1664,8265082710607321956496),(1667,6567734513308464062525),(1672,190769629978653),(1682,927828394320977935),(1687,14631223386),(1689,15033172023),(1691,16912924796),(1696,7158183480145401471149),(1697,8634085116382599127127),(1698,810742502202261534),(1703,824256600088977543),(1707,72844938756707060769087634),(1708,102816283992218),(1710,124258639724678),(1715,121510666330258),(1716,7342856270845887489854323978526750),(1718,1139539913509036205),(1721,8264857502583775559738),(1725,12322906976431257542726),(1732,15167963241),(1744,96768768532615),(1749,130303873360038),(1752,128655344132265),(1753,792726998207307791),(1756,139104932823221),(1763,96768768655499),(1764,129203220398110),(1768,113261912186958),(1773,123159866613912),(1774,563013731270271005),(1792,1288072926217814033),(1798,1116991675178483832),(1799,15033327712),(1801,13355924648408021327914),(1810,124806650757288),(1820,1585320401255915597),(1824,1657454962584387632),(1829,66195846802871445708161179),(1830,86869069873182),(1833,136904432869548),(1838,846779546028318867),(1844,8265123242997524987979),(1855,837756402310529047),(1869,292759816382890001),(1878,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083882 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209440c81bb1045 0x1e7c4f0869101b2 0x1942be804b0b2a 0x3660e2831c8097) (w 0x4cc193865f0695 0x24c40b08861122e 0x3ae18c802502a6 0x4de47d869112fd)) (q (w 0x2a6409b4139808a 0x39406f813901d6 0x2a1415380b681bf 0x89432f802515b6) (w 0x1ab2072c00f0012 0x1ed43f485f30452 0xcac0b580e517de 0x26cc4df83690b06))) (q (q (w 0xb5c33283110556 0x24c416680bf0b4e 0x37c02282e5061e 0xc6409b833d122e) (w 0xbc440040e582f6 0xcf406482d7026e 0x5c004831905b6 0x2212007c0df001e)) (q (w 0x3e00780e50b0a 0x327206fc2010a91 0x445de40e594ce 0x4de008873281d7) (w 0x1d9209cc0110eb9 0x4464c41538022 0x5be0088eac82d7 0x11020c0c0110d61)))) (q (q (q (w 0x4404841bb8022 0x71600882528123 0x11ea0e5c0110a95 0x441fb41cd8022) (w 0x4600880cc839f 0x1422066c3610a65 0x13fc03240c38186 0x786366806483bb)) (q (w 0x7a023c581008d 0x19c0d1401f808a 0x7a610282ec8347 0x1b7c69b8c6b11f5) (w 0x7d602086911526 0x12044df83af1519 0x7120ffc97308ea 0x51c4f0870f0dee))) (q (q (w 0x16540e2c9f90f3e 0x21042bd810103fe 0xd1403288c1135e 0x26fa0ffc045126e) (w 0x16c08a879f18b6 0x24dc4b98201018a 0x81e4c28101008a 0x11d44df80610189)) (q (w 0x81c012855f0df2 0x15ec0ff8101123a 0x261469b832d1082 0x160c4b985851116) (w 0x7fe546857d1342 0x81e1d683c51175 0x2a6210ac32b1185 0x86622482411616))))) (q (q (q (q (w 0x3e406781810e4d 0x210434789d116ee 0x1a541968c2f0e9a 0x230454683a7181a) (w 0x4cc02289370616 0xe241338261073e 0x9402282e303ca 0xc0c10a40f986c2)) (q (w 0x1c8207cc0f9151a 0x524000897300fe 0x8940128045126e 0xcac23981d907be) (w 0x60607c8a8d0642 0x42bf80b50379 0x28c04d89730b06 0xcac0c0837f03da))) (q (q (w 0x11cc1128a8d065a 0xb8c4af802501f2 0x28e0bd8045126e 0x4cc60680f71531) (w 0x8d41ac850906c2 0x2a34190832b1186 0x28c022893705c6 0x63c12b837e8147)) (q (w 0x22207cc15d02b6 0x4fc0ae815b04ae 0x606051888b06fe 0x29f41c4815d073d) (w 0x11408c811b0292 0x57c0c0411985c6 0xc8419588c30232 0x28e051888b151a)))) (q (q (q (w 0xc6c17d81a90685 0xc401982ed008e 0x4660ef80450012 0x245c442824d131d) (w 0x2784111411b937e 0x201a0a4ce130f6a 0x57e418887d192e 0x5260a480271239)) (q (w 0x27443fd8a210fe1 0xeac3ab874d090a 0x5241128283051a 0x9b4011811b02be) (w 0x7c40d680b90412 0x173408c85d7065a 0x15fc2c085a70b92 0x21c03280e10afa))) (q (q (w 0xcc1768047006a 0x172c02280090062 0x15f401d8033006a 0x24018803305da) (w 0x2e417b83d68173 0xc418d82ed05f6 0x15f40048033006a 0xce07780648063)) (q (w 0x1ce201ac5811545 0x2f8401d80f519da 0x15f400380790d12 0x52c102803100ca) (w 0x3be0d480468173 0xd405c811703d2 0x2a34004804506d2 0x5f455080e10066)))))) (q (q (q (q (q (w 0xce19680098afa 0xfa01ac3210011 0x107a01fcc011286 0x18240af8e7f0f6a) (w 0x82408d8ae513c6 0x26c0328045168e 0xc94692803f004a 0x4340f881ad168e)) (q (w 0x15fc070830b0076 0x11402380330b02 0x15f400480650d1a 0xc40038b17004a) (w 0xd601a82128063 0x1a340a082050062 0xc600480650afa 0xd6004832b0069))) (q (q (w 0x32ac346803b125d 0x24c40c287071676 0x40401a80610046 0x21cc49388270296) (w 0xc449b89031246 0x11403280090066 0x16842c0857d01c2 0x160401340098afe)) (q (w 0x38449b8009068a 0x1142be8927124a 0x4ec16280a68063 0x1fc06782250266) (w 0x18c030897f0532 0x25844ba809b0656 0x15f43468a8100f2 0x242bf85a10b02)))) (q (q (q (w 0x283406740338062 0x18c1ef820d04c2 0x1e44b083cd0642 0x4f4146868d1502) (w 0xcc0128035840a 0xc4004857f0b02 0x21e460085f28067 0x27443f5817f097e)) (q (w 0x32bc09983ab0e9a 0x16046d08341051a 0xec08180310afe 0x8141bf811701ee) (w 0x8942be80890b4e 0xcc02380090186 0x9c43d403f808a 0x34945a3825b15ca))) (q (q (w 0x2d142618b570812 0x89401f80250496 0x30c07b802b022e 0xdfc08180470076) (w 0x81401880330146 0x15f40708007008a 0xd142bf85a10b02 0x29466d40098012)) (q (w 0xc6332856c8057 0x11a2008c01d0021 0x2b94096403385ae 0x2a141c58b52807f) (w 0x11452084d30d76 0x73a05cc2011b56 0x164c292817f086a 0x27442a2813b0b22))))) (q (q (q (q (w 0x1d54531874d14e2 0x3d615a8814819f 0x194c28085050375 0x1e7c3e38c5b0b26) (w 0x40e240829913c6 0xa5a08bc40911f5 0xabc1ee41198d9e 0xb3208cc119056a)) (q (w 0x321a08dc30705f6 0x86c1ef413b85ae 0x118a09ec2890516 0x54a085c21f0216) (w 0x25c0b541498da2 0x54e02286de812f 0x57e15d82c107ad 0x2a920c0c3210081))) (q (q (w 0x20cc2bd882f0936 0x36e45c28836830b 0x3cc34541a996de 0x2f7c2ee80590172) (w 0x1a8c2e68b6f1056 0x20340dc8e530642 0x614419857b0352 0x11441384ef154a)) (q (w 0x20bc042881b0b0e 0x15ec0c281a90a7a 0x209455284ef1066 0x11ca079c82f0af2) (w 0x10720ddc32103b2 0x6ec01c8b0706c6 0x7660dc82b90d76 0x20340ec80f31061)))) (q (q (q (w 0x6142778b6f0352 0x3ce55288330af6 0x3cc0f4c5dd0361 0x15ec0c286a30352) (w 0x20cc4158aa509de 0xbe0178bea81e7 0x1bac0c2c045004d 0x20bc2bc882f1036)) (q (w 0x6a607988331062 0x116c34584170fa5 0x209c2718c7500e2 0x20bc55280450642) (w 0x3cc41988310a86 0x6a42c3882d101a 0x207a0f6c1a90132 0x63c0ae837f040a))) (q (q (w 0xb8c1eb8d5902b6 0x2a9440681410642 0x20cc0f68aaf0352 0x5fa0aec1a90132) (w 0x1d344e88183012e 0x164072816f074e 0x207441a84e50656 0x20b4417883309ea)) (q (w 0x5742c2881b0b06 0x1144138369154a 0x20bc2bc882501e6 0x56455b8c76812f) (w 0x16441b8d590266 0x20cc41784e50656 0x161440d858301e6 0xb8c552832102ba))))))) (q (q (q (q (q (q (w 0x2c1a04bc097101a 0x15e2072c41d0a6e 0x10204bc82f012e 0x3ce49f80650952) (w 0x19409781dd0d65 0x5761ae8be4825f 0x33c0bf80a70266 0x1d34047809513a2)) (q (w 0x229449f8a0f15ca 0xa64540897512f2 0x1941c580f3004a 0x6044538045124a) (w 0x10403385890002 0x8bc0478274812b 0x298c2c98487039e 0x283c3a6875513d6))) (q (q (w 0x25e4452809501fa 0x3cc01282991502 0x11449280650716 0x2a2422c80150d16) (w 0x16240208001025e 0x2a940c088a700ce 0x23e04b84f909de 0x14f435f862703cd)) (q (w 0x4bc16f889d011e 0x162422c8001002a 0xe2c49f804100ce 0x13e40c088a700ca) (w 0x23e2778aa5012e 0x19402081dd02b9 0x23c2bd4095927e 0x1bfc090817e811f)))) (q (q (q (w 0xe9c3a6874f13a2 0x4cc0ee8ab506f2 0x2a04000802f1ab2 0x19455280670b12) (w 0x1040228925127e 0x13e44ba85430d4a 0x604453808f012e 0x23e04b84f9154a)) (q (w 0xbfa067c4550251 0xb7c6c440fd82c6 0x9408185e91902 0x249402c8035040a) (w 0x160c4b0824f008a 0x24fc067868b0b0a 0xbac17080fd14be 0x23c0c088a70716))) (q (q (w 0x1942bd8aa50656 0x40e04b84f90082 0x35640b0816303b5 0xa341134121805e) (w 0x282c3cf868b13c6 0x9402c80a90b26 0x25840228925006a 0x1a9409085850b06)) (q (w 0xcac453808f0206 0x2a9449f84ef0302 0x25c27c804100ca 0x1fc206868a80b3) (w 0xd5c112823d04b2 0xd4012805907ca 0x160c4b08045124a 0x1a94090858510f6))))) (q (q (q (q (w 0xcac453808f0206 0x104032893f0302 0x383c552809709f2 0x1fe18881d880b3) (w 0xcac19088a707d6 0xe9a047c04100ca 0x2ad41bc82850e9e 0x24fc2c48001016a)) (q (w 0x35640998045124a 0xb8c1958321114e 0x23c2bd80650082 0x25c27c8975154a) (w 0x229c6ac808901f2 0x104171832b0642 0x2a9404b84f900ca 0xf943328ddc8153))) (q (q (w 0x14dc0ac84ab156a 0x3564047857b0152 0xb8c1958925114e 0x10403280450642) (w 0x16404b8aa509f2 0xa0464e89a0811f 0x274460c874d0a7a 0x4044ed814b09c2)) (q (w 0x2a6487898709de 0x350c05c8b910049 0x251c27082d70bba 0x1474190808f12ee) (w 0x6e42d3853d09de 0x16455283eb0622 0x161c4b2890f130e 0xc8445680a910fe)))) (q (q (q (w 0x25dc02289290282 0x23c552809700b2 0x2bd43c288e081f3 0x26841b4898710b2) (w 0x39a41f18a888207 0x65435a4129882e 0x4a422e84750166 0x40c64e874d1586)) (q (w 0x259448784e309c2 0x22b4054887f0b0e 0x24a40a084ef0642 0x25c02c8977008a) (w 0x23c07c89a1154a 0x2a60478977157a 0x3e652486c508fd 0x35cc0c7820506fd))) (q (q (w 0x261c4bb80270207 0x26846ac8045068a 0xb8c19088ad01f2 0x2a9402c81410152) (w 0x1fc14040a9811e 0x25dc0548abc80ff 0x7a428e40a9811e 0x8041c840f98502)) (q (w 0x21c01286510253 0x27440c18a370852 0x3e40ff8c9d0e9a 0x1141908929115a) (w 0x251c02c8aa509de 0x21fc080858312ca 0x25dc04b80a90b0a 0x23cc195808f121e)))))) (q (q (q (q (q (w 0x4be0478aa51a66 0x4cc0ac86a91819 0x11417189291ab2 0x2af40ff858510fe) (w 0x21fc080807f115a 0x23c4bb80970b0a 0x2a402c812f01ca 0x2af202cc4ef154a)) (q (w 0x25dc55280590656 0x1f942ad4059811e 0x1d3409b878f193a 0x276c65389d1086e) (w 0x92047c10101a6 0x1d3406e89d10942 0x25fc3f383a712fa 0xde42a6806500c2))) (q (q (w 0x774022892510aa 0x229c04bcd590266 0x21ec4c2832b005e 0x24fc0c0897512c2) (w 0x160407085a100ca 0x2403c857d0afe 0x2a61d2868d00b2 0x2e7c3a6819917c5)) (q (w 0x13741128361074e 0x169c02389250186 0x9544b080450012 0x1044c1806512ea) (w 0x2a4252857f0afa 0x34a06ec05901c2 0x1d84270803b04ee 0x25c42c081310152)))) (q (q (q (w 0x1642be89930afe 0x27142c0818481a7 0x15f427e899301c2 0x4040698a25068a) (w 0x160406e84fd0262 0x2d402340d380b2 0x24fc02280dd8012 0x4be2be804100ca)) (q (w 0x9c1ba810b1365 0x1c2c1038ac70eee 0x60c27184e10e0e 0x13bc0ba80b30076) (w 0x4bc2c080e10b42 0x6b4022857d02d2 0x2a402c8045008e 0x248c270808e8217))) (q (q (w 0x162c08589671212 0x40427984fb0afe 0x34c0b48045025e 0x60a047c0590152) (w 0x2434493817515d6 0x114047899512c6 0x4bc080857f01c2 0x2a42be80d302d2)) (q (w 0x106c08f408f80b2 0xec34884e10dbe 0x34bc2be8169025e 0x4bc080808f030e) (w 0x164054857d02d2 0xdbc3f8408f81a6 0x32743a98af1035a 0x2cc01d88851286))))) (q (q (q (q (w 0x11c2bf88790b42 0x1604445804510e6 0x21c42be816901c2 0x13bc0478a950b02) (w 0x16405480d30b02 0xf5c0aa8d58811f 0xc841718089008e 0x15f40b480450012)) (q (w 0xec0db81b2823f 0x9c47681af0166 0x3842d086911a6e 0x5a4097857f0b02) (w 0x2ce08f83450afa 0x23c08f857d1a5e 0x2a402c84ef01a6 0x208a069cb41011f))) (q (q (w 0x20bc34884e50216 0x160440d857d1062 0x1642bf808f105a 0x20c406980b301a6) (w 0x1642be84ef011e 0x10c01240598152 0x71411840438f3e 0x2a61c684dc811f)) (q (w 0x4fc4fb80e70685 0x2a442a888d01ee 0x6c5cf8071130a 0x11402c858910f6) (w 0xb8c4ba8255127e 0x2a3a059c07900ca 0x1514646859106c2 0x261420d85d110aa)))) (q (q (q (w 0x1645cf807112fa 0xb8c02289251306 0x25d4059849100ca 0x522059c07904aa) (w 0xeac1b283fd041e 0x1d346668c0d024a 0x27e42a0853f0dea 0x52c042870913a2)) (q (w 0x4b44d588bd13ba 0x164344817d1542 0x34e0598101008a 0x223405180a910c9) (w 0x114344817d004e 0x6c04483c3068a 0x1624551810101a6 0x2a6059807900b2))) (q (q (w 0xfb430e823f04d1 0x1c15b836b09aa 0x1dc4172834e800f 0x11f4585809f09aa) (w 0x2e7c00382b701b2 0x111204fc95b0b0e 0x36c4706811b1ace 0x34e02280df16ae)) (q (w 0x335c26583fd0271 0x49411885911c72 0x1e4c66683ab0246 0xd0a06cc74d0de6) (w 0x181c2d380d1026a 0x3643f5841f1c26 0x9439c819b137a 0x26ac022805901a6)))))))) (q (q (q (q (q (q (q (w 0xa82068c9b7117a 0x57c36740d99a22 0x111411588151c1a 0x26f429e84750906) (w 0x13ac0cd82d91742 0x34c068802509d2 0x26dc20d80d910ca 0x1b240be8689013e)) (q (w 0x1140968aa10b0e 0x16403c80b30152 0x27140eb8c08813f 0x5f4550812d013e) (w 0x2cc02280590d12 0x181c0af80bc813f 0x27342f680ed0626 0x139c56187eb0956))) (q (q (w 0x2e1c3c98815094e 0x21942a2859114e6 0x9420d80a30ba2 0x2e7c10c89b700e2) (w 0x164344817d0d92 0x169c1e182e30b0e 0x2cc054809f0112 0xc5c074409f80f2)) (q (w 0x97416b858701be 0x161c16b85d50b0e 0x51401240a98402 0xc3c4de87710df2) (w 0x256c16b800704e6 0x1614444858312e2 0x260c2c288890202 0x82c24180f4800f)))) (q (q (q (w 0x26ac1008b57011e 0x246c0228935117a 0x2ce4c180590202 0x1c0c0d8830304fd) (w 0x191c36784650c46 0x17c23a8815051a 0x1ce404d855f0562 0x24d44ad80b3004a)) (q (w 0x160c4b88007008a 0x1642c288890202 0x1204047405f9306 0x1e402c805f137a) (w 0x11449a88bd1356 0x2224080858312e2 0x246c4c1809f0b0a 0x15c14d803280bf))) (q (q (w 0xce16b8ba9053a 0x1e4c66686d10399 0x274414782930e9a 0x40404d8a3714aa) (w 0xcc2ea405786d2 0x316a019c20105ae 0xcc05989bd18c6 0x7fc1b48057004a)) (q (w 0x1e402c891b00be 0x11449a88bd1356 0x1614444858312e2 0xd6a019c983013e) (w 0xd04181816d060e 0x124a02fc06b0402 0x14f41d3834706c2 0x27443a687930b22))))) (q (q (q (q (w 0x1c02f8025146e 0x160c4b88045126a 0xb8c4c185851112 0x2c1c29b811a800f) (w 0x17e03582010682 0x15dc0ac80cd074d 0x27443a687930b22 0x1c02f8025146e)) (q (w 0x24d44b888890066 0x11403c80591306 0x1e04f85850b06 0x14f405f816d0231) (w 0x164462d84750906 0x2d5c02d879f0b2a 0x1641008a9901ee 0x11940c84033808a))) (q (q (w 0xfc402828d15aa 0xfe492893f1d36 0x3dc4fb8247069d 0x26c0cd80bf007e) (w 0x1640f98033004a 0x161443d8045124a 0x194171858312c2 0x1d3410687048067)) (q (w 0x3dc0f083a703f6 0x4fc2998d07195e 0x7fc5dd885502b2 0x161443d80590066) (w 0x249404f858312c2 0x1e403282e3008a 0x1e38680070d12 0xb5c23883d50821)))) (q (q (q (w 0xfca019c5850b0e 0x2b642e180250b4e 0x1e0038a26807f 0x1c2be80790075) (w 0xd845818e1280b7 0x30c26e85a7044a 0x2494343825501f6 0x25844be80450012)) (q (w 0x260c032893f12ea 0x15fc2c0857d0082 0x264c01b802680bf 0x40407089c50afa) (w 0x17c2c089351112 0x2892035c00700b6 0x16c02f806b008a 0x16c02f8689000e))) (q (q (w 0x29a003cb41000e 0x3145dd823d06ae 0x160c195806500b2 0x15f44bb8041000e) (w 0x2fe4209405b8d1a 0xc8445380950896 0x24fc03280150bae 0x56020832b01c2)) (q (w 0x317a02fc4a30081 0x25fc42a80250a8a 0x400a809501e6 0x1644ba858908b2) (w 0x10419581e502f6 0xe2c0708977000e 0xa4028401580ca 0x2fac2408035004a)))))) (q (q (q (q (q (w 0x33c175896112fe 0xe2c00a858301fa 0x164070832b12ee 0x24fc032804102f6) (w 0x1a3402f81e5114a 0xbc04b4029800e 0x16244b085a10012 0x194020817b000e)) (q (w 0x264ba8985127e 0x774035cbbb10a9 0x44bb802f1ab2 0x10400380590afe) (w 0xbe4c2893f00ca 0x66c16f806d12fd 0x25dc01a802500b6 0x2584004857d0242))) (q (q (w 0x17c0148985005e 0x18e40208065127e 0x5ec00380590d1a 0x32942968b068013) (w 0x2d442a4029800e 0x25dc2c4888d0002 0x1644ba832b025e 0x194020817b000e)) (q (w 0x18c08e4035927e 0x14dc19e80f1027e 0x1c18880ff06a2 0x16e020806505c6) (w 0x17e02084a3000d 0x17c6ac815900d5 0x15f44bb805b0146 0xb8c0bd8059006a)))) (q (q (q (w 0xba01ac04100ca 0x4bc0bd8589002a 0x10400384a30656 0x56403580a2802b) (w 0x4bc4bb801500b6 0xd407b813f0656 0x1640208065124a 0x56004817b000e)) (q (w 0x132017c321000d 0x21c5b68287032e 0xeac0c18361051a 0x5ec4f0870f074e) (w 0x52c0b340359482 0x261c48782d700ba 0x6e401a879f0b22 0x16418883eb0a7a))) (q (q (w 0x1cc0494035800e 0x1094216846b0322 0xb5c1f1889d077e 0x72c1d5404d8002) (w 0x14fc6668061137e 0x27e4042874d08ea 0xf41e2891d13a2 0x16403888c1135e)) (q (w 0xf6080817b000e 0x60c4c680110249 0x274454e86f500c2 0x1d3c3a8814708ea) (w 0x3274606808f0e9a 0x2624486899506d2 0x40402c803d1152 0x2682008c007009a))))) (q (q (q (q (w 0x444c3890f006e 0x162401783d7006a 0x54080817b025a 0x4600380090656) (w 0x81a01ac57f0189 0xde0bd839709ce 0xf60bd8b3f004d 0x1d3401e8c9d1219)) (q (w 0xf6080818313a2 0x8c4818cab1261 0xdc01e8927125e 0x5d40c187071676) (w 0xec01a810d03e2 0x1c00880e10afe 0x4600a81010012 0x1fc07f848f19d1))) (q (q (w 0x9c2c889868047 0x1e4c01180a315ea 0x35640998b7713a2 0xbc00083d7016a) (w 0x540bd80590b12 0xb8c1a280070656 0x2400880890786 0x4404483c301ba)) (q (w 0x600480070656 0x4600383210255 0x3e201ac32b000d 0x6c407f831505ea) (w 0xd400883eb0a52 0x4600383110a1e 0xde2c180c5000d 0x14d406484c700e9)))) (q (q (q (w 0xf616b83e3084e 0x245c45a89a300ad 0x242026c1010df2 0x60c0028909112a) (w 0x278438786f7193a 0x40411889f90f3e 0x2940e940059776 0x80408483910142)) (q (w 0x1342408025001e 0x492007c5830d02 0x1bd40b580eb003a 0x1d440b7814713a2) (w 0x122c5368c0d0e9a 0x25b451f8369193a 0x3c4b388a11212 0xf4002847500c2))) (q (q (w 0x404004800700b2 0x3e2c1851b002a 0x424223826f0049 0x5c1df890706e6) (w 0x3c1e1800d0026 0x7940ff8583000e 0x21c0948024801b 0x27440c18a37001f)) (q (w 0xf41b483a70e9a 0x344a38965121e 0x540808009000e 0xdc0ff857d0b06) (w 0x442be812d006a 0x17d2006c0010012 0x12ac0e9807d0d3e 0x58429b81630192))))))) (q (q (q (q (q (q (w 0x3417180371ab2 0x600480070002 0x14f40ec808511c9 0xaac0a088f1088a) (w 0x5ec3758026801b 0x34dc00683388027 0x23cc44688490026 0x50434888f100b2)) (q (w 0x6bc023400d800e 0x252423a808e802f 0x159c2228aa70a32 0x40402c88e50096) (w 0x160c47688f51122 0x76003836d0622 0xbd40d88c1f0379 0x740148519042e))) (q (q (w 0xc444798a9302f6 0x40400680f91bb6 0x400b88eb000e 0x7600480150d22) (w 0x740f281df0671 0x31c08b401d8002 0x5e423a84810382 0xc1400285370a52)) (q (w 0x164025811b0606 0x146c4798a9302f6 0x740ff858311da 0x4043488017001a) (w 0x40038009002a 0x5c006800701ca 0x5408080010d22 0x13346d840058012)))) (q (q (q (w 0x1644728057004a 0x1c34888f51122 0xf8402988fa8053 0x59410685c91602) (w 0x177c01482170436 0x1a44479800700b2 0x740ff80050672 0x5c006858311da)) (q (w 0x2434880011526 0xfaa000c0150202 0x1d401640058a7a 0x109c29a84c70192) (w 0x70c16b8447077e 0x19c54040098afa 0x3214003400d8002 0x169c0848024802b))) (q (q (w 0x1fac6b480179956 0xd141b483a70e9a 0x21cc43d8a95004e 0x434442888b10f2) (w 0x162407080151a8a 0x46e48e4d10fa 0x76003800d0282 0x356403880231309)) (q (w 0x25dc06282e305ae 0x104032897504aa 0x2e1a011c0070282 0x46c0b684a70a7a) (w 0x129c08d402980b2 0xa469b8543170e 0x1b7c47988ed0836 0x1c00180590d22))))) (q (q (q (q (w 0x160401780230007 0xbc697800d003a 0x9450781728053 0xd841468b6d150a) (w 0x1e7c4f083a70756 0xfac520853d0b22 0xb600380590622 0x1c7201ac19b137d)) (q (w 0xb1c1ce866502e6 0x150c5c384a709ce 0xfa420b8025006a 0xb5c1f180890212) (w 0x11e006800700b2 0x1e4c1f087eb007d 0x18423a82311742 0x13600380590bae))) (q (q (w 0x26fc01a800f19e9 0x26e41d6891d009a 0xb402380710146 0xa4164802300b2) (w 0x4b4003800d0282 0x92007c01d0b02 0xe6c1308265150a 0x76416b890f00ba)) (q (w 0xfac0a88a410a7a 0xd600381410622 0xc628f80310d59 0xf642e68e410175) (w 0xce16b84110066 0xd2403d82cf03a9 0x181c1348225047e 0x2bd401986650d56)))) (q (q (q (w 0x29c454e8af10062 0x1d343a787530e7e 0x266c1b48299074e 0xfa420b890f004a) (w 0xb5c1f180890212 0xfa019c5811342 0x2b0c3f5845d07c2 0xfe20d8c9d0e9a)) (q (w 0x6ec1ac8259185d 0x11d401f890f05c6 0x1c2eb80610bca 0x1fac00b8cce807f) (w 0x243c1b483a70e9a 0xb8c0818d58802f 0xfc4cd8017068a 0xd44d080331332))) (q (q (w 0x50401482c9001e 0x16040968007001a 0x65c4b6400f803a 0xd841468b6d150a) (w 0x1e7c4f083a70756 0xfac520853d0b22 0x259400380590622 0x24241b48030802f)) (q (w 0x36c5388a9d082e 0x1e4c3ca82d707c6 0x10844b9819300e2 0x8c0078965002e) (w 0x340a080290592 0x742c0812d000e 0x4ec2e68050801f 0x1c02c81a3004a)))))) (q (q (q (q (q (w 0xa40078338802f 0x3e003800d0282 0x2a144c7819b0049 0xeac1b0828d16da) (w 0x16443cf89e1074e 0xc441f58a410a7a 0xc64c3800700b2 0xa3448681bb185d)) (q (w 0x1e7c4f083ab193a 0x1842f284750462 0x261c01180070282 0x24341718b8a8047) (w 0xd841bc8369087a 0x316c3cf89e1074e 0xc44ca8023131e 0x16044c38a2300b2))) (q (q (w 0xb2400789271a5e 0x1c0a0801d0052 0xd5a007c00d0002 0x32741468871081a) (w 0x1e7c21e89e10756 0x18423a82311776 0x15f443f851b00b2 0x222c003832b10f6)) (q (w 0x844041401d8b0a 0x1fc4012843d10e2 0xb9c319837906d2 0x1e644f08af1074e) (w 0x33fc44282310f3e 0xdc008888b003a 0x39342be887f0a36 0x2a542c28dc910f6)))) (q (q (q (w 0x4007858510e6 0xb400f400f801a 0x2a1422b8884803b 0x27841d5828d0182) (w 0x290429e85910f3e 0x1c4445831107d6 0x372443f800700b2 0x50400a83d7152a)) (q (w 0x160c504857f000e 0x3c2c38873001a 0xcbc00340018002 0x17403b8a94801b) (w 0xdb41f583950a7a 0x3e0228041009e 0x2a54348888d1091 0x2dc40c140158082))) (q (q (w 0x1e7c47281070e1e 0x34dc0d086eb11d6 0x1140208a950d22 0x8c0d580148047) (w 0xf5c0078d2f008a 0x4143468141001a 0x1c00080450082 0x1140208abd00b2)) (q (w 0x10ac000400d8002 0x2a9c2b38080801f 0xdb428780f91bb6 0x1c5d18311009e) (w 0x31ca00ac001008a 0x12c42481070086 0x23ac020800700b2 0x160c000804511da))))) (q (q (q (q (w 0x120c2aa8e008047 0xb619980068053 0xb428c81ab0045 0x23b419780290ff2) (w 0x1040038a950d22 0x160c0008045020a 0x34007801503fe 0x40228041157a)) (q (w 0x106c6d9814c801b 0x54c3fc853d0f46 0x67c1f58a41072a 0x19c5d1831106da) (w 0x562c3804511da 0xfa420b8cd511f5 0x1c02c82d707c6 0x8e020869111da))) (q (q (w 0x139c2a783db1af5 0x8c0a9841b170e 0x6842a187931586 0x23b428c80151a6e) (w 0x34bc348800311e6 0x161c022804100b2 0x1c2c280670282 0x303a006c00d0002)) (q (w 0x6bc4768849092e 0x34bc3488d370dbe 0x38401d8041152a 0x402285810afe) (w 0x6006857d001e 0xc54166400d901a 0x172419f83c1099e 0x18419c846704f2)))) (q (q (q (w 0x175c000882b106e 0xbc2bc400f800e 0x20bc2c4800f002b 0x1c00681410002) (w 0x20bc0178002801f 0xe000800d1062 0x1c4011c01d1081 0xb241f482d70672)) (q (w 0x20cc00785870006 0x340a080011062 0x54417400f800e 0x21441240158002) (w 0xc441f5853d03b2 0x44188833105e 0xa6003800d0282 0x20bc01480131081))) (q (q (w 0x20dc00088311066 0x340a0881b002a 0x2092009c001000e 0xe9c044884106d2) (w 0x209c00b82d7003a 0xc16484811062 0x2784003800d0282 0x161c4168c5b0f3e)) (q (w 0x20cc007883b0026 0x8a00ac0590002 0x1a445c388230a86 0x20e420d8d7b09ce) (w 0xb243c98ac3002a 0x20b4001848118b6 0x3c41d80130b0e 0x20c4419882f00b2))))))))) (q (q (q (q (q (q (w 0x1c00681410002 0x20940ac85328007 0x1e7c40c89e1193a 0x179423a85951776) (w 0x209c419805900c2 0xc2c180c50002 0x2092007c007001a 0xda414680251a82)) (q (w 0xe9c5a6863306c2 0x1e7c3cc89e115e2 0x3c41d848118b6 0xf441c80111082) (w 0x20ac0038059018a 0x20b400688271066 0x15e400080030b06 0x15e2001c001105e))) (q (q (w 0x20bc001800d808a 0x5d459f40038002 0x1c34880271046 0x3844208831105e) (w 0x15fc41685811036 0x441380030afa 0x6000882f001a 0xe9403c8003865a)) (q (w 0x19414f8270800f 0x3572006c0410002 0x2005c00b07da 0x6d4000400f834e) (w 0x4e18f80008023 0x23cc47281711091 0x5603286911a5e 0x19434485030e19)))) (q (q (q (w 0x560008015065a 0x200bc3310001 0x844658401d8652 0x8c19487028047) (w 0x5f4042853d011a 0x6400986890e1a 0xcb455080650002 0x19200ac0150002)) (q (w 0xa600a8025944a 0x2402016c09d00c9 0x163758085000a 0x15d412281ef0545) (w 0xbe003800107d6 0x34bc00386910009 0x19400b83d7157a 0x54014802d0282))) (q (q (w 0x565518005800e 0x5400280031529 0x2b8c6ab83d6800b 0x804009801d01be) (w 0x640128015800e 0x92014c0050002 0x2b409e402d8026 0x37c0c582951b8e)) (q (w 0x9400380a90402 0x64002802d0052 0x1a400040298002 0x5c01440318b0e) (w 0x175c0c683528067 0xcc16480010032 0x1c0148141000a 0x212420a88fa806b))))) (q (q (q (q (w 0x34bc36f88ed11ca 0xbc5fc80b90d22 0x5441f5850f05ae 0x19400080190622) (w 0x1401982c90b0e 0xd400380290282 0x23b414888fa8067 0x1a4469786df1a6e)) (q (w 0xcb40d180650196 0xd401480010032 0xce01980050b0e 0xca01ac6b503e9) (w 0xcb455e80050062 0xa601480650002 0xa2018c2b50179 0x160008005033a))) (q (q (w 0x112408980af0285 0xb8c00d837f027a 0x410080130112 0x1624513801b800e) (w 0xa60008019000a 0x400c8015144d 0x4c51340158052 0x76c0ad81fc8027)) (q (w 0xe8c1eb82350162 0x2892019c111000e 0x77c006801d803a 0x5400981110066) (w 0xa400280010032 0x4e0008331001b 0x1fc18880390311 0x1ec200ac0070282)))) (q (q (q (w 0x4c1eb81bf0156 0x50400080050032 0x319a009c007001a 0x1e5442488fb153a) (w 0x1a4409686df1a6e 0x5408a8af50b22 0x2640d1801707ae 0x10400381410026)) (q (w 0x1400c800d065a 0x9c53e40138002 0xd142c482bd02ae 0xcb400a835d0082) (w 0xe2472e8355046a 0x5c1eb80010032 0x340a080050026 0xe241aa814f000e))) (q (q (w 0x504009801707ae 0x400c8007001a 0x6c55e400d800a 0x25dc00280010032) (w 0x1c32009c589001a 0xcb40e44015801a 0x340098001002a 0xb741558028801b)) (q (w 0x4e0068005000e 0x408383350949 0x289200ac04f000e 0x10400983d70282) (w 0x400c8015008a 0x3c002800d000e 0x4006819d001a 0x4198802c800b)))))) (q (q (q (q (q (w 0x2c084833a801b 0x160c00c800705ae 0x2a62007c0050002 0x4e0ed80e305ca) (w 0xac0248dc7150a 0x8045718007056a 0x2a146708012802b 0x2fcc71282a71b8e)) (q (w 0x1c1008ae3002a 0x188c1ff80308027 0x140008019000e 0x2e712800a802b) (w 0x6400780130049 0x3400280010042 0x1c00a8126801f 0x400c82a7065a))) (q (q (w 0xfac2b181ee802b 0x5e003800101f2 0x212447c825111f5 0x7fc34888ed11ca) (w 0xcb42768015002e 0x34005800f0012 0x8403285830032 0x142c280070002)) (q (w 0x7dc1b5820a802b 0x1c0ef81f9055a 0x142c180010032 0x4010800f002f) (w 0x5c00a81c7000a 0x19400280010042 0x14ac20c8684801f 0x19ec6b685ff0a72)))) (q (q (q (w 0x111c11c810909a2 0x400c800705ae 0x5600285830016 0x1a2448d8b7d1111) (w 0xb3c17c853b0266 0x34040ff80b71a9e 0xe3c53d8dc70aca 0x1c1548b270c8e)) (q (w 0x42400f80650b0a 0x2b8c10880050b06 0x641008391010e 0x159c01140178002) (w 0x6e00280010032 0x26f44db8c711029 0x6c0ff86891236 0x7c00980170d6a))) (q (q (w 0x2c03280010032 0x3400a80050b06 0x11d46414013801e 0x5629e81eb0b26) (w 0x52009c0130049 0x1bc29d853d14b2 0x80c3328309016e 0x181c6d58bdf1846)) (q (w 0x190c0bb840d0732 0xfa42eb82a906a6 0x16142c180010032 0xbc003800503fe) (w 0x400c8009006a 0xc276802f0b0a 0x34005800f000e 0x69400980050b06))))) (q (q (q (w 0xc55e800f0002 0x192001c0650026 0xc19b8003003a 0x1e4c0f140038002) (w 0x380404589d10e1e 0x14dc28440098906 0x1c0e98143069a 0x44c0e8813e8017)) (q (w 0xb8c15f8d4f0016 0x160c0008019000e 0xc513800b800a 0x1a4400487f8801b) (w 0x26001800b0082 0x29472582db1ab1 0x8d406a87b1054e 0x140008019000e))) (q (q (w 0x419886e6801f 0x1a44475800f801e 0xc004800b0082 0x13ac36d4009801a) (w 0x1fe406b848309ca 0x43c475800f021e 0x10400285830012 0x374400680030016)) (q (w 0x2c02080050b06 0x142c28a950006 0x10455e80030016 0x154001c0030016) (w 0xe0018001066a 0xc00380ef0001 0x400880028003 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h80 h92 h95 h107 h115 h119 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z961 115),(R u34 Z1814 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z276,Z3974,Z276,Z276⟩,(R Z1176 u95 95),Z2019,Z3015⟩,⟨⟨Z519,Z4049,Z519,Z519⟩,(R u82 Z1323 82),Z2236,Z3456⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4121 u107 107),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1529,(R u127 (R u111 Z2418 111) 127),Z3703⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3922,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 (R u82 Z1011 82) 92),Z1875,Z2793⟩,⟨⟨Z329,Z3993,Z329,Z329⟩,Z1200,Z2056,(R u92 Z3113 92)⟩,⟨⟨Z569,Z4066,Z569,Z569⟩,(R u92 Z1424 92),(R Z2298 u47 47),Z3506⟩,⟨⟨(R u80 Z812 80),Z4140,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1606,(R u111 (R u80 Z2470 80) 111),Z3773⟩⟩,⟨⟨⟨Z146,Z3939,Z146,Z146⟩,Z1063,(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z378 u16 16),Z4015,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1227,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨⟨Z628,Z4083,Z628,Z628⟩,(R u92 Z1445 92),Z2331,Z3591⟩,⟨⟨(R u80 Z828 80),Z4165,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u98 (R u65 Z1694 65) 98),(R u115 Z2630 115),Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3957,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R (R Z1983 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1273,(R u59 Z2173 59),Z3372⟩,⟨⟨Z663,(R Z4103 u107 107),Z663,Z663⟩,Z1500,Z2362,Z3637⟩,⟨(R u82 Z907 82),Z1746,Z2690,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u98 Z1829 98),Z2755⟩,⟨⟨Z308,Z3979,Z308,Z308⟩,(R (R Z1180 u95 95) u119 119),Z2026,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z525,Z4053,Z525,Z525⟩,(R u82 Z1332 82),Z2261,Z3463⟩,⟨⟨(R u111 (R u80 Z754 80) 111),Z4125,(R u111 (R u80 Z754 80) 111),(R u111 (R u80 Z754 80) 111)⟩,Z1534,(R u111 (R Z2430 u107 107) 111),Z3738⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1888,Z2800⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,Z1212,Z2065,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u80 Z596 80),Z4070,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u92 Z1428 92),(R u111 Z2303 111),Z3536⟩,⟨⟨(R u80 Z816 80),Z4148,(R u80 Z816 80),(R u80 Z816 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2512 u51 51),Z3799⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3944,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1070,(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z402,Z4019,Z402,Z402⟩,Z1232,(R u34 Z2132 34),Z3321⟩,⟨⟨Z633,Z4089,Z633,Z633⟩,(R (R Z1469 u31 31) u61 61),Z2336,Z3602⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1723 34),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3961,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),Z1991,Z2978⟩,⟨⟨(R u65 Z452 65),Z4036,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,(R u59 Z2186 59),Z3385⟩,⟨⟨Z671,Z4107,Z671,Z671⟩,Z1504,Z2367,Z3651⟩,⟨(R u82 Z914 82),Z1779,Z2700,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3914,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),(R u98 Z1840 98),Z2778⟩,⟨⟨Z315,Z3983,Z315,Z315⟩,Z1186,Z2034,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z536,Z4057,Z536,Z536⟩,(R u59 Z1361 59),Z2269,Z3488⟩,⟨⟨(R u111 Z765 111),Z4130,(R u111 Z765 111),(R u111 Z765 111)⟩,Z1539,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3930,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,Z1900,Z2859⟩,⟨⟨Z343,Z4004,Z343,Z343⟩,Z1216,Z2096,Z3220⟩,⟨⟨(R u92 (R u80 Z610 80) 92),Z4075,(R u92 (R u80 Z610 80) 92),(R u92 (R u80 Z610 80) 92)⟩,(R u92 Z1436 92),Z2309,Z3543⟩,⟨⟨(R u80 Z820 80),Z4152,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u92 (R u80 Z1649 80) 92),(R u34 (R u18 Z2557 18) 34),Z3806⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3948,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1083 18),(R u98 Z1943 98),(R u59 Z2927 59)⟩,⟨⟨(R u1 Z420 1),(R Z4023 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1236,(R u98 Z2148 98),Z3328⟩,⟨⟨Z650,Z4095,Z650,Z650⟩,Z1478,Z2342,Z3616⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1732 98),Z2665,Z3855⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3965,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1150 u31 31),(R u111 Z2002 111),Z2995⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,(R u18 Z1293 18),Z2224,Z3427⟩,⟨⟨(R Z697 u16 16),Z4112,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1510,Z2371,Z3670⟩,⟨Z934,Z1799,(R (R Z2724 u55 55) u61 61),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3918,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1000 82),Z1854,Z2783⟩,⟨⟨Z319,Z3987,Z319,Z319⟩,Z1191,Z2047,(R u59 Z3079 59)⟩,⟨⟨Z550,Z4062,Z550,Z550⟩,(R u92 Z1375 92),(R Z2274 u107 107),Z3496⟩,⟨⟨(R u80 Z807 80),Z4136,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1545,(R u111 Z2463 111),Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3935,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z350,Z4011,Z350,Z350⟩,Z1223,(R Z2116 u107 107),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z621,Z4079,Z621,Z621⟩,(R u92 Z1441 92),(R u111 Z2317 111),Z3572⟩,⟨⟨(R u80 Z824 80),Z4161,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3816⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3952,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1103 82),Z1958,Z2948⟩,⟨⟨(R u1 Z426 1),Z4027,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1262,(R u98 Z2157 98),Z3339⟩,⟨⟨Z654,Z4099,Z654,Z654⟩,(R (R Z1495 u95 95) u125 125),Z2354,Z3620⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R u115 Z2679 115),Z3861⟩⟩,⟨⟨⟨Z262,Z3969,Z262,Z262⟩,(R (R Z1155 u31 31) u55 55),Z2014,Z3003⟩,⟨⟨Z513,Z4045,Z513,Z513⟩,(R u18 Z1308 18),Z2230,Z3445⟩,⟨⟨Z722,(R Z4116 u107 107),Z722,Z722⟩,Z1516,Z2378,Z3686⟩,⟨(R u115 Z950 115),(R u34 Z1810 34),Z2736,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3906,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u115 Z962 115),(R u98 Z1826 98),(R Z2751 u125 125)⟩,⟨⟨Z287,Z3976,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2020,Z3016⟩,⟨⟨Z521,Z4050,Z521,Z521⟩,(R u92 (R u82 Z1325 82) 92),Z2240,Z3458⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z4122 u107 107),(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1530,(R u127 (R u111 Z2422 111) 127),Z3724⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),Z1877,Z2794⟩,⟨⟨Z330,Z3994,Z330,Z330⟩,Z1202,Z2057,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4067,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u92 Z1425 92),(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨⟨(R u80 Z813 80),Z4145,(R u80 Z813 80),(R u80 Z813 80)⟩,(R (R (R Z1627 u16 16) u28 28) u31 31),(R u80 Z2474 80),Z3774⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,Z1064,(R u34 Z1923 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u80 Z388 80),Z4016,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1228,(R u34 Z2126 34),Z3317⟩,⟨⟨Z630,Z4084,Z630,Z630⟩,(R u92 Z1446 92),Z2332,Z3594⟩,⟨⟨(R u80 Z829 80),Z4166,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u98 (R u65 Z1695 65) 98),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3958,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),(R (R Z1984 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1274,(R u59 Z2178 59),Z3375⟩,⟨⟨Z664,Z4104,Z664,Z664⟩,Z1501,Z2363,Z3639⟩,⟨(R u82 Z909 82),(R Z1769 u51 51),Z2691,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),(R u98 Z1836 98),Z2756⟩,⟨⟨Z309,Z3980,Z309,Z309⟩,(R (R Z1181 u95 95) u119 119),Z2028,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z529,(R Z4054 u107 107),Z529,Z529⟩,Z1341,Z2265,Z3464⟩,⟨⟨(R u111 (R u80 Z757 80) 111),Z4126,(R u111 (R u80 Z757 80) 111),(R u111 (R u80 Z757 80) 111)⟩,Z1535,Z2435,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3927,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z1892,Z2802⟩,⟨⟨Z336,Z3998,Z336,Z336⟩,Z1213,Z2076,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u92 (R u80 Z597 80) 92),Z4071,(R u92 (R u80 Z597 80) 92),(R u92 (R u80 Z597 80) 92)⟩,(R u92 Z1429 92),(R u111 Z2304 111),Z3538⟩,⟨⟨(R u80 Z817 80),Z4149,(R u80 Z817 80),(R u80 Z817 80)⟩,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R u115 Z2525 115),Z3800⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3945,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1072,(R u98 Z1937 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4020,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1233,(R u34 Z2135 34),Z3323⟩,⟨⟨Z634,Z4090,Z634,Z634⟩,(R (R Z1470 u31 31) u61 61),Z2338,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3962,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1126,(R u111 Z1995 111),Z2989⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1285,(R u59 Z2190 59),Z3395⟩,⟨⟨(R Z693 u16 16),Z4109,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1506,Z2368,Z3661⟩,⟨(R u82 (R Z916 u66 66) 82),(R u115 Z1782 115),Z2710,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3915,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z986 18),(R u98 Z1841 98),Z2779⟩,⟨⟨Z316,Z3984,Z316,Z316⟩,Z1187,Z2040,(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z541,Z4058,Z541,Z541⟩,(R (R Z1362 u28 28) u31 31),(R Z2270 u107 107),Z3489⟩,⟨⟨(R u80 Z804 80),Z4131,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1540,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,Z1903,Z2875⟩,⟨⟨Z345,Z4008,Z345,Z345⟩,Z1217,Z2100,Z3221⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,(R u92 Z1438 92),Z2311,Z3553⟩,⟨⟨(R u80 Z821 80),Z4158,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1659,(R u34 (R u18 Z2560 18) 34),Z3808⟩⟩,⟨⟨⟨Z194,Z3949,Z194,Z194⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R u59 Z2928 59)⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1247,(R u98 Z2151 98),Z3333⟩,⟨⟨Z651,Z4096,Z651,Z651⟩,Z1479,Z2343,Z3617⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),(R Z2670 u51 51),Z3856⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3966,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2007 u119 119),Z2997⟩,⟨⟨(R Z506 u66 66),Z4041,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u18 Z1297 18),Z2227,Z3432⟩,⟨⟨(R u80 Z700 80),Z4113,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1512,Z2374,Z3680⟩,⟨(R Z941 u51 51),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3898⟩⟩⟩,⟨⟨⟨⟨Z88,Z3919,Z88,Z88⟩,(R u92 (R u82 Z1007 82) 92),Z1866,Z2787⟩,⟨⟨Z320,Z3988,Z320,Z320⟩,Z1192,Z2051,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,(R (R Z1393 u95 95) u123 123),Z2276,Z3498⟩,⟨⟨(R u80 Z808 80),Z4137,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1546,(R u111 (R u80 Z2465 80) 111),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z351,Z4012,Z351,Z351⟩,Z1224,Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z622,Z4080,Z622,Z622⟩,(R u92 Z1442 92),(R Z2327 u125 125),Z3575⟩,⟨⟨(R u80 Z825 80),Z4162,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3817⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3953,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z1962,Z2958⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1265,(R u98 Z2160 98),Z3341⟩,⟨⟨Z656,Z4100,Z656,Z656⟩,(R (R Z1496 u95 95) u125 125),Z2355,Z3632⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),(R u115 Z2680 115),Z3864⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3970 u107 107),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1156,Z2016,Z3004⟩,⟨⟨Z516,Z4046,Z516,Z516⟩,(R u92 (R u82 Z1316 82) 92),Z2232,Z3446⟩,⟨⟨Z724,(R Z4117 u107 107),Z724,Z724⟩,Z1526,Z2379,Z3688⟩,⟨(R u115 Z952 115),(R u34 Z1811 34),Z2745,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3907 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z963 115),(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z296 u66 66),Z3977,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1178 u119 119),Z2021,Z3017⟩,⟨⟨Z522,Z4051,Z522,Z522⟩,(R u92 (R u82 Z1328 82) 92),Z2241,Z3460⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4123 u107 107),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1532,(R u127 (R u111 Z2424 111) 127),Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3924,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z1881,Z2795⟩,⟨⟨Z332,(R Z3995 u107 107),Z332,Z332⟩,Z1210,Z2059,Z3177⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4068 u107 107),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u92 Z1426 92),(R (R Z2300 u47 47) u61 61),Z3525⟩,⟨⟨(R u80 Z814 80),Z4146,(R u80 Z814 80),(R u80 Z814 80)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u80 Z2476 80),Z3793⟩⟩,⟨⟨⟨Z159,Z3941,Z159,Z159⟩,Z1065,(R u34 Z1924 34),(R Z2908 u119 119)⟩,⟨⟨Z389,Z4017,Z389,Z389⟩,Z1229,(R u34 Z2128 34),Z3318⟩,⟨⟨Z631,Z4085,Z631,Z631⟩,Z1447,Z2333,Z3595⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4167,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 Z1719 34),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3959,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),(R u111 Z1986 111),Z2965⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1277,(R u59 Z2180 59),Z3380⟩,⟨⟨Z666,Z4105,Z666,Z666⟩,Z1502,Z2364,Z3641⟩,⟨(R u82 Z910 82),(R Z1770 u51 51),Z2692,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3911,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z974 18),(R u98 Z1837 98),Z2762⟩,⟨⟨Z310,Z3981,Z310,Z310⟩,Z1182,Z2029,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z530,Z4055,Z530,Z530⟩,(R u59 Z1356 59),Z2266,Z3465⟩,⟨⟨(R u111 (R u80 Z759 80) 111),Z4128,(R u111 (R u80 Z759 80) 111),(R u111 (R u80 Z759 80) 111)⟩,Z1536,Z2446,Z3741⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3928,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,Z1894,Z2804⟩,⟨⟨Z340,Z4000,Z340,Z340⟩,Z1214,Z2077,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u92 (R u80 Z603 80) 92),Z4072,(R u92 (R u80 Z603 80) 92),(R u92 (R u80 Z603 80) 92)⟩,(R u92 Z1430 92),(R u111 Z2306 111),Z3540⟩,⟨⟨(R u80 Z818 80),Z4150,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u92 Z1643 92),Z2539,Z3801⟩⟩,⟨⟨⟨Z172,Z3946,Z172,Z172⟩,Z1074,(R u98 Z1938 98),Z2912⟩,⟨⟨(R u1 Z411 1),Z4021,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1234,(R u34 Z2137 34),Z3325⟩,⟨⟨Z643,Z4093,Z643,Z643⟩,(R (R Z1471 u31 31) u61 61),Z2339,Z3614⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1730 98),Z2647,Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3963,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,Z1997,Z2992⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,Z1286,(R Z2192 u47 47),Z3399⟩,⟨⟨(R Z694 u16 16),Z4110,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1507,Z2369,Z3665⟩,⟨Z917,(R u115 Z1791 115),(R (R Z2721 u55 55) u61 61),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),Z1850,Z2781⟩,⟨⟨Z317,Z3985,Z317,Z317⟩,Z1189,Z2043,Z3071⟩,⟨⟨Z544,Z4060,Z544,Z544⟩,(R u92 Z1369 92),(R Z2271 u107 107),Z3493⟩,⟨⟨(R u80 Z805 80),Z4132,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1541,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z346,Z4009,Z346,Z346⟩,Z1218,Z2109,Z3222⟩,⟨⟨Z619,Z4077,Z619,Z619⟩,(R u92 Z1439 92),(R u111 Z2313 111),Z3560⟩,⟨⟨(R u80 Z822 80),Z4159,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3809⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3950 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1095 18),(R u98 Z1949 98),Z2946⟩,⟨⟨(R u1 Z423 1),Z4025,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,(R u98 Z2152 98),Z3335⟩,⟨⟨Z652,Z4097,Z652,Z652⟩,Z1490,Z2344,Z3618⟩,⟨(R u18 Z890 18),(R u98 Z1736 98),(R Z2671 u51 51),Z3857⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3967,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),Z2011,Z2998⟩,⟨⟨(R Z509 u66 66),Z4042,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1305 18),Z2228,Z3434⟩,⟨⟨(R u80 Z701 80),(R Z4114 u107 107),(R u80 Z701 80),(R u80 Z701 80)⟩,Z1513,Z2375,Z3682⟩,⟨Z948,(R u34 Z1802 34),Z2732,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3920,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),Z1868,Z2788⟩,⟨⟨Z322,Z3991,Z322,Z322⟩,Z1197,Z2053,Z3111⟩,⟨⟨(R Z560 u107 107),Z4064,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u92 Z1421 92),Z2294,Z3500⟩,⟨⟨(R u80 Z809 80),Z4138,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1547,(R u111 Z2466 111),Z3763⟩⟩,⟨⟨⟨Z139,Z3937,Z139,Z139⟩,Z1058,(R u34 Z1917 34),Z2897⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,Z1225,(R u34 Z2119 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z624,(R Z4081 u107 107),Z624,Z624⟩,(R u92 Z1443 92),Z2329,Z3579⟩,⟨⟨(R u80 Z826 80),Z4163,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2587 82) 98),Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3954,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),(R (R Z1979 u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,(R u98 Z2163 98),Z3351⟩,⟨⟨Z658,Z4101,Z658,Z658⟩,(R (R Z1497 u95 95) u125 125),Z2358,Z3633⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),(R u115 Z2681 115),Z3866⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3971,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1161,Z2017,Z3010⟩,⟨⟨Z517,Z4047,Z517,Z517⟩,(R u82 Z1319 82),Z2233,Z3451⟩,⟨⟨Z735,(R Z4119 u107 107),Z735,Z735⟩,Z1527,(R u127 (R u111 Z2411 111) 127),Z3690⟩,⟨(R u115 Z953 115),(R u34 Z1812 34),(R (R Z2747 u119 119) u125 125),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3908,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,(R u98 Z1828 98),Z2753⟩,⟨⟨Z300,Z3978,Z300,Z300⟩,(R (R Z1179 u95 95) u119 119),Z2025,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z524,Z4052,Z524,Z524⟩,(R u92 (R u82 Z1329 82) 92),Z2242,Z3462⟩,⟨⟨(R u80 Z752 80),Z4124,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1533,(R u127 (R u111 Z2428 111) 127),Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3925,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,Z1886,Z2799⟩,⟨⟨Z333,(R Z3996 u107 107),Z333,Z333⟩,Z1211,Z2064,Z3197⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4069,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R u92 Z1427 92),(R (R Z2302 u47 47) u61 61),Z3527⟩,⟨⟨(R u80 Z815 80),Z4147,(R u80 Z815 80),(R u80 Z815 80)⟩,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2488,Z3794⟩⟩,⟨⟨⟨Z161,Z3943,Z161,Z161⟩,Z1069,(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u80 Z393 80),Z4018,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1230,(R u34 Z2131 34),Z3319⟩,⟨⟨Z632,Z4086,Z632,Z632⟩,Z1455,Z2335,Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1720 34),(R (R u115 Z2643 115) u119 119),Z3832⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3960,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),(R u111 Z1989 111),Z2972⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,(R u59 Z2184 59),Z3384⟩,⟨⟨Z670,Z4106,Z670,Z670⟩,Z1503,Z2365,Z3644⟩,⟨(R u82 Z912 82),(R u115 Z1778 115),Z2699,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3913,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z982 18),(R u98 Z1839 98),Z2767⟩,⟨⟨Z314,Z3982,Z314,Z314⟩,Z1184,Z2031,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,(R u59 Z1357 59),Z2268,Z3467⟩,⟨⟨(R u111 Z763 111),Z4129,(R u111 Z763 111),(R u111 Z763 111)⟩,Z1538,(R (R Z2456 u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3929 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z1898,Z2805⟩,⟨⟨Z342,Z4003,Z342,Z342⟩,Z1215,Z2088,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u92 (R u80 Z608 80) 92),Z4074,(R u92 (R u80 Z608 80) 92),(R u92 (R u80 Z608 80) 92)⟩,(R u92 Z1433 92),Z2307,Z3542⟩,⟨⟨(R u80 Z819 80),Z4151,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u92 (R u80 Z1644 80) 92),(R u34 (R u18 Z2551 18) 34),Z3803⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3947,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R u98 Z1942 98),Z2922⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R u98 Z2145 98),Z3327⟩,⟨⟨Z647,Z4094,Z647,Z647⟩,(R (R Z1473 u31 31) u61 61),Z2341,Z3615⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1731 98),Z2664,Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3964,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,(R u111 Z1999 111),Z2994⟩,⟨⟨(R Z484 u2 2),(R Z4039 u107 107),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,Z2223,Z3412⟩,⟨⟨(R Z695 u16 16),Z4111,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1509,Z2370,Z3668⟩,⟨Z922,(R Z1794 u107 107),(R (R Z2722 u55 55) u61 61),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3917,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u82 Z998 82) 92),Z1852,Z2782⟩,⟨⟨Z318,Z3986,Z318,Z318⟩,Z1190,Z2045,(R u59 Z3074 59)⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,(R u92 Z1370 92),(R Z2272 u107 107),Z3495⟩,⟨⟨(R u80 Z806 80),Z4134,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1542,(R u111 Z2462 111),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z348,Z4010,Z348,Z348⟩,Z1222,(R Z2112 u107 107),Z3223⟩,⟨⟨Z620,Z4078,Z620,Z620⟩,(R u92 Z1440 92),(R u111 Z2315 111),Z3561⟩,⟨⟨(R u80 Z823 80),Z4160,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3813⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3951,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1100,(R u98 Z1950 98),Z2947⟩,⟨⟨(R u1 Z424 1),Z4026,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,(R u98 Z2154 98),Z3337⟩,⟨⟨Z653,Z4098,Z653,Z653⟩,(R Z1494 u95 95),Z2345,Z3619⟩,⟨(R u18 Z891 18),(R u98 Z1737 98),(R u115 Z2678 115),Z3860⟩⟩,⟨⟨⟨Z247,Z3968,Z247,Z247⟩,(R (R Z1154 u31 31) u55 55),Z2013,Z3001⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,(R u18 Z1306 18),Z2229,Z3439⟩,⟨⟨(R u80 Z713 80),(R Z4115 u107 107),(R u80 Z713 80),(R u80 Z713 80)⟩,Z1515,Z2377,Z3684⟩,⟨Z949,(R u34 Z1803 34),Z2733,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3921,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 (R u82 Z1010 82) 92),Z1874,Z2789⟩,⟨⟨Z323,Z3992,Z323,Z323⟩,Z1199,Z2054,(R u92 Z3112 92)⟩,⟨⟨Z565,Z4065,Z565,Z565⟩,(R u92 Z1423 92),(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨⟨(R u80 Z811 80),Z4139,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1552,(R u111 (R u80 Z2468 80) 111),Z3764⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,Z1059,(R u34 Z1918 34),Z2898⟩,⟨⟨(R Z375 u16 16),Z4014,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1226,(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z626,(R Z4082 u107 107),Z626,Z626⟩,(R u92 Z1444 92),Z2330,Z3589⟩,⟨⟨(R u80 Z827 80),Z4164,(R u80 Z827 80),(R u80 Z827 80)⟩,(R u98 (R u65 Z1692 65) 98),(R u115 Z2624 115),Z3826⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3956,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R (R Z1982 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1271,Z2166,Z3359⟩,⟨⟨Z660,Z4102,Z660,Z660⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3635⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),(R u115 Z2682 115),Z3868⟩⟩,⟨⟨⟨Z275,Z3972,Z275,Z275⟩,Z1167,Z2018,Z3013⟩,⟨⟨Z518,Z4048,Z518,Z518⟩,(R u82 Z1322 82),Z2235,Z3452⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4120 u107 107),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1528,(R u127 (R u111 Z2416 111) 127),Z3697⟩,⟨Z960,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
