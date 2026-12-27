import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2571237 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 100065759117336) (lf 141838208024582) (lf 141838208024582)) (lf 132504104607913) (lf 123709085573321) (lf 16443662547)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 66526963769417) (lf 139104664527037)) (node (lf 12684861595) (lf 139101174472885) (lf 794719) (lf 3359031)) (node (lf 58827831894059) (lf 15638143177) (lf 1925227) (lf 3359083))) (node (node (node (lf 13355835527) (lf 113260167282716) (lf 13355835527) (lf 13355835527)) (lf 102816485367955) (lf 7718199315) (lf 13724918087124272185396)) (node (node (lf 954862087519248530) (lf 138553095848026) (lf 954862087519248530) (lf 954862087519248530)) (lf 136902151184565) (lf 51133398278219) (lf 8658067521)) (node (lf 15100780697) (lf 35738356260921) (lf 123709823844560) (lf 3506497)) (node (lf 1053944579064430763) (lf 129207314800843) (lf 1941613) (lf 3506545))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 12685058227) (lf 14564368595) (lf 2039991)) (node (node (lf 48932092846103) (lf 133057014022256) (lf 48932092846103) (lf 48932092846103)) (lf 103916399648923) (lf 1810525) (lf 3416479)) (node (lf 100617059377319) (lf 1745101) (lf 1612345298024710182) (lf 3293523)) (node (lf 15906349229) (lf 14027432139) (lf 1080994218401956012) (lf 3539321))) (node (node (node (lf 11745222795) (lf 113262180548666) (lf 11745222795) (lf 11745222795)) (lf 11437260579116744491030) (lf 1540282755513466950) (lf 16712114361)) (node (lf 14698127515) (lf 68723839311925) (lf 139103322218715) (lf 3309861)) (node (lf 7046897705) (lf 126457663250566) (lf 66528037642281) (lf 3408225)) (node (lf 96768768688270) (lf 113813078204559) (lf 132506789224625) (lf 1277980)))) (node (node (node (node (lf 9799024774) (lf 119856968712216) (lf 9799024774) (lf 9799024774)) (lf 1080969475564880040) (lf 132506252353737) (lf 16309313715)) (node (node (lf 12013723795) (lf 126457662455886) (lf 12013723795) (lf 12013723795)) (lf 66524816023605) (lf 123709622493337) (lf 139104597409980)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 778319) (lf 3506487)) (node (lf 10994736874783114616842) (lf 1663051) (lf 1630362445917470762) (lf 3506539))) (node (node (node (lf 7305658333200028598407) (lf 128653330300956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 133603213598867) (lf 133605361344659) (lf 139104664576213)) (node (node (lf 3691192343) (lf 133055940280416) (lf 3691192343) (lf 3691192343)) (lf 136901614182553) (lf 12765570287955624935450) (lf 8657969249)) (node (lf 1417385) (lf 11806492703664705601592) (lf 194621209395299) (lf 3227973)) (node (lf 3288703019) (lf 981897982156300426) (lf 68727060930605) (lf 3473779))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 12685058197) (lf 16443449557) (lf 136355684073654)) (node (node (lf 10268876937) (lf 138554706460786) (lf 10268876937) (lf 10268876937)) (lf 103366643826858) (lf 53332555816989) (lf 3547567)) (node (lf 127004935774343) (lf 6912811079) (lf 15504007367) (lf 3473751)) (node (lf 26941189316623) (lf 15906513101) (lf 70926084186217) (lf 3391869))) (node (node (node (lf 13892706439) (lf 128655343566906) (lf 13892706439) (lf 13892706439)) (lf 101717107859607) (lf 1777753) (lf 136905641238745)) (node (lf 12550627475) (lf 68723570810909) (lf 139103053766861) (lf 3244331)) (node (lf 12416589993) (lf 7047028807) (lf 136905372803303) (lf 3514795)) (node (lf 35737416622125) (lf 114363102445710) (lf 132506990543024) (lf 1572928)))) (node (node (node (node (lf 4764852231) (lf 131951596797976) (lf 4764852231) (lf 4764852231)) (lf 63225878454323) (lf 1080987069898670280) (lf 2007157)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 66524279021593) (lf 136904298930329) (lf 1139544861982818492)) (node (lf 10335993998) (lf 9298023808193998979228) (lf 12986944728738600517712) (lf 3473723)) (node (lf 129204361732267) (lf 50033081278475) (lf 130307900334251) (lf 3309933))) (node (node (node (lf 92369178402950) (lf 138548935098396) (lf 92369178402950) (lf 92369178402950)) (lf 1482805) (lf 133055538421906) (lf 136905641074869)) (node (node (lf 10268893331) (lf 131956831289446) (lf 10268893331) (lf 10268893331)) (lf 1531963) (lf 121510733373595) (lf 3187075)) (node (lf 1368103) (lf 106115557171377) (lf 16242262243) (lf 3490121)) (node (lf 7315267629) (lf 1679437) (lf 139104396091627) (lf 3309941))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 1499191) (lf 16443416725) (lf 66528305946681)) (node (lf 50029725442059) (lf 102816283967642) (lf 68725718605853) (lf 3162391)) (node (lf 819750800968704134) (lf 12027736546106405347334) (lf 1044962122311188646) (lf 3391835)) (node (lf 11142112670088899641358) (lf 43435743043599) (lf 13577380161132188991568) (lf 3359103))) (node (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 12282388631) (lf 6510288969) (lf 68727329366109)) (node (lf 14698373275) (lf 106115557187741) (lf 139103322218701) (lf 3440943)) (node (lf 15637881001) (lf 99135754527527676485877768) (lf 136905372803273) (lf 3359079)) (node (lf 62126769446953) (lf 62127843434573) (lf 64329148555347) (lf 1884262)))) (node (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (lf 63225610002451) (lf 7718215763) (lf 68727329415253)) (node (node (lf 99516339626131) (lf 128657491050586) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719513) (lf 1117015867454554264) (lf 210015311609918)) (node (lf 1581209) (lf 4228341815) (lf 12987084341976316444752) (lf 3375425)) (node (lf 129205167055019) (lf 12175328519691929477130) (lf 129758144512170) (lf 3408241))) (node (node (node (lf 1138699) (lf 113261375242286) (lf 1138699) (lf 1138699)) (lf 4094107701) (lf 7852433491) (lf 1135041812513849524)) (node (node (lf 12282159251) (lf 131957099724906) (lf 12282159251) (lf 12282159251)) (lf 11584834534455804051482) (lf 120960977617050) (lf 3285391)) (node (lf 56628540203047) (lf 106115490054320) (lf 57731273252903) (lf 3440975)) (node (lf 15906218155) (lf 6241787981) (lf 139104127639725) (lf 3408249))) (node (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 31339772698647) (lf 5973368855) (lf 13872528070710125068344)) (node (lf 10404224881745549475850) (lf 35738222026781) (lf 68725718556701) (lf 3178789)) (node (lf 3288670247) (lf 127007486173319) (lf 62129454243881) (lf 3539291)) (node (lf 97318524477583) (lf 12322848423038629232654) (lf 13577380161131920359472) (lf 3473791))) (node (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 35737953558581) (lf 5973286937) (lf 14020102025498824900668)) (node (lf 1286173) (lf 103916399599773) (lf 8265136760400524181660) (lf 3162419)) (node (lf 32438747504683) (lf 13490512009) (lf 1117024664621465768) (lf 3506535)) (node (lf 106114751783081) (lf 62128917192777) (lf 1666395641519816754) (lf 2031736))))) (node (node (node (node (node (lf 1138823) (lf 102264782405656) (lf 1138823) (lf 1138823)) (lf 864788446912544936) (lf 132505178595529) (lf 16443662515)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 66524279136297) (lf 53332287234073) (lf 139104664395965)) (node (lf 14832345243) (lf 106115557073053) (lf 6510338127) (lf 3408183)) (node (lf 58827026554891) (lf 14564270217) (lf 59930565173323) (lf 3391851))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 133603213615283) (lf 12470512453668838203410) (lf 13724936101522781667380)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 51133398278171) (lf 8658034801)) (node (lf 15101075609) (lf 35738222010417) (lf 1859683) (lf 3522881)) (node (lf 1053937981860438154) (lf 120410416439435) (lf 68727060930667) (lf 3359091))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 16443154611) (lf 14832804051) (lf 1990887)) (node (node (lf 48932092846101) (lf 136355548954736) (lf 48932092846101) (lf 48932092846101)) (lf 103916399583387) (lf 53332555817045) (lf 3449251)) (node (lf 96218610196615) (lf 14228750536) (lf 15638257891) (lf 3359063)) (node (lf 1433647) (lf 14832738507) (lf 1135037413930401964) (lf 3187075))) (node (node (node (lf 13892706443) (lf 119859250413626) (lf 13892706443) (lf 13892706443)) (lf 101717107957927) (lf 1540282755513466902) (lf 16712016089)) (node (lf 102814874558611) (lf 35738221912093) (lf 123709890977949) (lf 3326245)) (node (lf 11879653543) (lf 1646665) (lf 13282160193960348811304) (lf 3440993)) (node (lf 96768768655502) (lf 114363102478534) (lf 132506990739664) (lf 1425454)))) (node (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 1080969475564863656) (lf 1008921229322191048) (lf 16309182643)) (node (node (lf 14161207443) (lf 128656685744206) (lf 14161207443) (lf 14161207443)) (lf 66524279119897) (lf 136903762026649) (lf 139104597278908)) (node (lf 1269911) (lf 139100905906333) (lf 1843297) (lf 3522871)) (node (lf 10994736881380184383498) (lf 50033081294923) (lf 1630362445917274154) (lf 3539307))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (lf 1089971177462849682) (lf 133055538430163) (lf 139104664576181)) (node (node (lf 3691175955) (lf 136354475212896) (lf 3691175955) (lf 3691175955)) (lf 9150449853405433594024) (lf 12765570287405265141786) (lf 8657969217)) (node (lf 1482921) (lf 11806492703664705601584) (lf 133606435250403) (lf 3293509)) (node (lf 4094009387) (lf 1053955576194228362) (lf 13429734148749316948012) (lf 3506547))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 16443220149) (lf 14564368533) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 138555109113976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643826842) (lf 68725718605909) (lf 3383707)) (node (lf 100617059360903) (lf 6912860231) (lf 15504007335) (lf 3490135)) (node (lf 34637904994319) (lf 15906611405) (lf 62129722695729) (lf 3416479))) (node (node (node (lf 113811198697607) (lf 131953878499386) (lf 113811198697607) (lf 113811198697607)) (lf 12416639143) (lf 6510288981) (lf 136905641238713)) (node (lf 14698111123) (lf 68723570745373) (lf 121510733389981) (lf 3309867)) (node (lf 11879653513) (lf 5973352521) (lf 132506789404873) (lf 3539297)) (node (lf 35737416622121) (lf 113813011087502) (lf 132506722107568) (lf 1687630)))) (node (node (node (node (lf 2617434119) (lf 133051108442136) (lf 2617434119) (lf 2617434119)) (lf 63225475784723) (lf 1080987069898653896) (lf 68727597867123)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719541) (lf 136903761928345) (lf 1056863)) (node (lf 1286297) (lf 4362592315) (lf 12987084341976450695256) (lf 3506491)) (node (lf 102815948431499) (lf 58829174300683) (lf 130307900137643) (lf 3342701))) (node (node (node (lf 109961364447366) (lf 100067235512366) (lf 109961364447366) (lf 109961364447366)) (lf 3825639475) (lf 1744981) (lf 139104664330421)) (node (node (lf 10268893319) (lf 133056342933606) (lf 10268893319) (lf 10268893319)) (lf 33539064487979) (lf 120410684874907) (lf 3195139)) (node (lf 56628003282983) (lf 12953559225) (lf 1892455) (lf 3162443)) (node (lf 7315365933) (lf 5436448843) (lf 132507057873101) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 123157516910646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 34638441930803) (lf 9003002018649834406036) (lf 66527500640313)) (node (lf 50031738724379) (lf 1548349) (lf 68725987057749) (lf 3244315)) (node (lf 1035923583082487942) (lf 127007486189767) (lf 1908841) (lf 3440987)) (node (lf 11142112669538808283150) (lf 12322848423588720623686) (lf 13577380161132188991536) (lf 3383707))) (node (node (node (lf 5570207763) (lf 113262583201856) (lf 5570207763) (lf 5570207763)) (lf 12282290327) (lf 8120967257) (lf 68727329366077)) (node (lf 120409073868947) (lf 139101174472891) (lf 139103322218653) (lf 3457327)) (node (lf 15637749897) (lf 14027399367) (lf 136905372803241) (lf 3408231)) (node (lf 11216124826914795126824) (lf 53331750412361) (lf 64329148424243) (lf 1917034)))) (node (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 11289668611578937106450) (lf 63227623530515) (lf 68727329415221)) (node (node (lf 117110136283283) (lf 131956025983066) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184567) (lf 1117012018828214424) (lf 8658067577)) (node (lf 1843353) (lf 4228341807) (lf 15101305049) (lf 3408193)) (node (lf 129204361715851) (lf 120410416455883) (lf 1062978719843958954) (lf 3441009))) (node (node (node (lf 1812062219) (lf 119858445107246) (lf 1812062219) (lf 1812062219)) (lf 3825639445) (lf 7852466261) (lf 1135043461982617780)) (node (node (lf 12282159239) (lf 133056611369066) (lf 12282159239) (lf 12282159239)) (lf 11584834534455803985946) (lf 120960977551514) (lf 3293443)) (node (lf 56628003266567) (lf 178126521466952) (lf 1612345848116297798) (lf 3457359)) (node (lf 12685025453) (lf 7315529805) (lf 139104396091597) (lf 3424633))) (node (node (node (lf 43433863536651) (lf 136351656640566) (lf 43433863536651) (lf 43433863536651)) (lf 11437260579666835947558) (lf 6376071191) (lf 13872528070709319761976)) (node (lf 10537361555) (lf 68723839311931) (lf 105181121517887267174711324) (lf 3195173)) (node (lf 7046766631) (lf 126457663258823) (lf 66527500755017) (lf 3244381)) (node (lf 96218744414351) (lf 114912858300615) (lf 132507057856721) (lf 3506559))) (node (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 66524279136309) (lf 8120901657) (lf 14020102025498824769596)) (node (lf 51131384569883) (lf 139100906021037) (lf 9298154428528259072156) (lf 3277107)) (node (lf 58827026571307) (lf 14564335817) (lf 1080992019110232232) (lf 3211625)) (node (lf 132503030849705) (lf 12396644407632502292552) (lf 1666395641519685682) (lf 2064508))))) (node (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 1080961229026328744) (lf 132506252353743) (lf 134706483716275)) (node (node (lf 14161191059) (lf 119860592590926) (lf 14161191059) (lf 14161191059)) (lf 66524279136281) (lf 66526963769369) (lf 139104127525053)) (node (lf 12684861589) (lf 139101174472877) (lf 778331) (lf 3424567)) (node (lf 58827831861259) (lf 15638012041) (lf 59930564976683) (lf 3441003))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 102816619585683) (lf 133605361361107) (lf 13724936103172250435636)) (node (node (lf 1677910035) (lf 128657893703776) (lf 1677910035) (lf 1677910035)) (lf 106115288604825) (lf 12765570287955625001034) (lf 8658034785)) (node (lf 123158188490904) (lf 11806208975238779568176) (lf 63229100089443) (lf 3547567)) (node (lf 1053944578930204810) (lf 129206509461643) (lf 68726792478765) (lf 3391859))) (node (node (node (lf 11476770955) (lf 133052584837166) (lf 11476770955) (lf 11476770955)) (lf 12685090997) (lf 16443416787) (lf 1990839)) (node (node (lf 12416393367) (lf 138554572243056) (lf 12416393367) (lf 12416393367)) (lf 102816351084699) (lf 53332555817037) (lf 3482023)) (node (lf 127005338443943) (lf 1630279) (lf 15638257831) (lf 3408215)) (node (lf 26941189349415) (lf 15906480331) (lf 1135039063399170220) (lf 3219847))) (node (node (node (lf 113811198697611) (lf 123157785346106) (lf 113811198697611) (lf 113811198697611)) (lf 101717107957911) (lf 1540282755513368598) (lf 16712016057)) (node (lf 102814874558603) (lf 68723839311917) (lf 139103053766869) (lf 3162407)) (node (lf 12416524455) (lf 5436416071) (lf 13282196222757367775272) (lf 3473761)) (node (lf 96218677297294) (lf 936862535504150670) (lf 132506990739632) (lf 1490998)))) (node (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 1466419) (lf 1080978823360118984) (lf 133605898215603)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (lf 66524816023593) (lf 136904298930377) (lf 139104060407996)) (node (lf 1269903) (lf 7084401006900703232156) (lf 53332555800657) (lf 3359035)) (node (lf 102816082665643) (lf 58829174317131) (lf 1630361895557480490) (lf 3178861))) (node (node (node (lf 110511187370119) (lf 133051376877596) (lf 110511187370119) (lf 110511187370119)) (lf 1089973376486105234) (lf 119860996235410) (lf 139104933028053)) (node (node (lf 3691175943) (lf 138553498501216) (lf 3691175943) (lf 3691175943)) (lf 9150418326558640242840) (lf 121510733439179) (lf 8657838145)) (node (lf 1482925) (lf 11806492703664705568816) (lf 15705358563) (lf 3342661)) (node (lf 4094042157) (lf 1053962173263995018) (lf 13429788191944845393964) (lf 3178869))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 16443154581) (lf 16443482325) (lf 66528306077785)) (node (lf 1269787) (lf 103366643761306) (lf 51133398294557) (lf 3211535)) (node (lf 127005875364007) (lf 56630151012359) (lf 127008828350631) (lf 3539287)) (node (lf 11142112670088899674150) (lf 8707854109071898132620) (lf 62129722499121) (lf 3441021))) (node (node (node (lf 13892968591) (lf 133053390143546) (lf 13892968591) (lf 13892968591)) (lf 100617327796375) (lf 8120901717) (lf 1121530463204868280)) (node (lf 12550627467) (lf 106115557187765) (lf 139103053766813) (lf 3359023)) (node (lf 15637815465) (lf 7047094345) (lf 132506789404841) (lf 3162467)) (node (lf 62126769446959) (lf 1712209) (lf 1085497268139327664) (lf 1785946)))) (node (node (node (node (lf 4764917767) (lf 136349643374616) (lf 4764917767) (lf 4764917767)) (lf 32439284424723) (lf 1728595) (lf 66528306159701)) (node (node (lf 10182981059645284720658) (lf 123159932829786) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107974297) (lf 1117015867454554312) (lf 1056831)) (node (lf 1581213) (lf 4362592311) (lf 12987084341976450695248) (lf 3522875)) (node (lf 129205167038635) (lf 58829979607051) (lf 129207851638955) (lf 3285391))) (node (node (node (lf 109962438189190) (lf 102266258800686) (lf 109962438189190) (lf 109962438189190)) (lf 4094074931) (lf 5973385299) (lf 1135043461982863540)) (node (node (lf 12282175639) (lf 136354877866086) (lf 12282175639) (lf 12282175639)) (lf 32439015923739) (lf 120960977617098) (lf 3227907)) (node (lf 56628540153895) (lf 12953559217) (lf 57731273482311) (lf 3359055)) (node (lf 11879686315) (lf 6241755211) (lf 132507057873069) (lf 3252619))) (node (node (node (lf 94568470126730) (lf 126456051843126) (lf 94568470126730) (lf 94568470126730)) (lf 31339772796967) (lf 6376071251) (lf 13872528070710125199448)) (node (lf 50031738707987) (lf 35738222026805) (lf 68725987057741) (lf 3490077)) (node (lf 1035927981128999046) (lf 113812943986823) (lf 66528037642343) (lf 3473755)) (node (lf 97318524510375) (lf 12322848423588720623630) (lf 13577312604388730732592) (lf 3408255))) (node (node (node (lf 1812127763) (lf 119859653066816) (lf 1812127763) (lf 1812127763)) (lf 828762948696850582) (lf 6510288921) (lf 68727329235005)) (node (lf 120409073868939) (lf 103916399665309) (lf 139103053717661) (lf 3522863)) (node (lf 8560118009301034123400) (lf 14564270279) (lf 132506789159081) (lf 3424615)) (node (lf 106114751783085) (lf 62128917192783) (lf 63228563054643) (lf 1966192)))) (node (node (node (node (lf 10134610055) (lf 102265050841116) (lf 10134610055) (lf 10134610055)) (lf 11289920815357093109778) (lf 7718264915) (lf 68727597867093)) (node (node (lf 810733705035423890) (lf 133055537627226) (lf 810733705035423890) (lf 810733705035423890)) (lf 101717107875993) (lf 1117015867454455960) (lf 8658067569)) (node (lf 1843393) (lf 4228309039) (lf 15101305041) (lf 3440961)) (node (lf 129205167022219) (lf 129206509478091) (lf 129758144315562) (lf 3457393))) (node (node (node (lf 2885804043) (lf 123156980039726) (lf 2885804043) (lf 2885804043)) (lf 7852204085) (lf 5973385237) (lf 2040051)) (node (node (lf 819738705199775878) (lf 136355146301546) (lf 819738705199775878) (lf 819738705199775878)) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3326211)) (node (lf 56628540137479) (lf 1679561) (lf 1612345848116297766) (lf 3490127)) (node (lf 11879686285) (lf 5436448781) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 43433863536647) (lf 138550679928886) (lf 43433863536647) (lf 43433863536647)) (lf 11437260579666835947542) (lf 5973270551) (lf 16712114409)) (node (lf 10537361547) (lf 68723570860085) (lf 123709890978005) (lf 3227941)) (node (lf 3825606697) (lf 113263121064070) (lf 66527500754985) (lf 3318163)) (node (lf 792729753094504590) (lf 114912858300559) (lf 132507057856689) (lf 3539327))) (node (node (node (lf 5570453523) (lf 131954281152576) (lf 5570453523) (lf 5570453523)) (lf 35737953558569) (lf 66526963769429) (lf 14020102025498287898684)) (node (lf 10478164998020038606868) (lf 139100906021021) (lf 9298167940976408625308) (lf 3309875)) (node (lf 58827831877675) (lf 15638077641) (lf 1117020816129196200) (lf 3309929)) (node (lf 132504104607919) (lf 123709085573325) (lf 1666395090623021106) (lf 85772107743256))))) (node (node (node (node (node (lf 1204363) (lf 113259898847256) (lf 1204363) (lf 1204363)) (lf 1080969475564880044) (lf 132506252353741) (lf 16309313747)) (node (node (lf 10403111059) (lf 123159127523406) (lf 10403111059) (lf 10403111059)) (lf 35737953542169) (lf 136904298930389) (lf 139104597410012)) (node (lf 14832607389) (lf 139101174472861) (lf 6376087631) (lf 3473719)) (node (lf 10994520702001000833034) (lf 8560262142083443769480) (lf 1630362445917470794) (lf 3457387))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 133603213631667) (lf 120410819158163) (lf 139104933028083)) (node (node (lf 1677910023) (lf 131956428636256) (lf 1677910023) (lf 1677910023)) (lf 136902151184553) (lf 12765570287955625000986) (lf 8658034753)) (node (lf 160532187676712) (lf 96718788228421268288241712) (lf 194620672491619) (lf 3178821)) (node (lf 1417261) (lf 129207314768011) (lf 68727060930637) (lf 3424627))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 16443187381) (lf 14832836821) (lf 1892535)) (node (node (lf 14563877015) (lf 136355683172466) (lf 14563877015) (lf 14563877015)) (lf 846779546229620890) (lf 68725987057755) (lf 3514795)) (node (lf 100616656707719) (lf 5302198343) (lf 128108608413863) (lf 3424599)) (node (lf 26941189349391) (lf 14832771277) (lf 1974385) (lf 3375485))) (node (node (node (lf 11745222791) (lf 126456320278586) (lf 11745222791) (lf 11745222791)) (lf 12416639155) (lf 1540282755110715414) (lf 16711884985)) (node (lf 120409073885339) (lf 68723839311901) (lf 121510733455517) (lf 3162411)) (node (lf 15637749927) (lf 5973286983) (lf 13282196226605859799080) (lf 3490145)) (node (lf 1450033) (lf 114363102478478) (lf 1085497268139327664) (lf 1523770)))) (node (node (node (node (lf 2617368583) (lf 128653061865496) (lf 2617368583) (lf 2617368583)) (lf 63225610018867) (lf 1080987069898670284) (lf 1099011914909499570)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 66524816023577) (lf 123709622395033) (lf 1139544861982818492)) (node (lf 1237135) (lf 9298010295745849426076) (lf 106390194929471084095537232) (lf 3391803)) (node (lf 96218878664843) (lf 58829979639883) (lf 130307900334283) (lf 3244397))) (node (node (node (lf 110512261243017) (lf 136349911810076) (lf 110512261243017) (lf 110512261243017)) (lf 1089973376620322962) (lf 133055135768722) (lf 139104933028021)) (node (node (lf 10256632912558071889926) (lf 128658296356966) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 9150449853405299277976) (lf 121510733439131) (lf 3162371)) (node (lf 12081004712) (lf 11806492703664571351088) (lf 16242229475) (lf 3162439)) (node (lf 3288702989) (lf 1053962173398212746) (lf 13429788193594314162220) (lf 3277173))) (node (node (node (lf 13624369291) (lf 113261912113206) (lf 13624369291) (lf 13624369291)) (lf 9002857885867424759956) (lf 14832803989) (lf 66528306077753)) (node (lf 50029725442067) (lf 846779546229620890) (lf 68725718605901) (lf 3277077)) (node (lf 127005338427527) (lf 6912794631) (lf 15503777959) (lf 3359067)) (node (lf 11142112670088899674126) (lf 1695823) (lf 62129454063665) (lf 3539325))) (node (node (node (lf 927837190347636870) (lf 136351925076026) (lf 927837190347636870) (lf 927837190347636870)) (lf 12282388647) (lf 5973385241) (lf 2072701)) (node (lf 14698111115) (lf 106115557187757) (lf 139103322218709) (lf 3408175)) (node (lf 12416524425) (lf 7047159881) (lf 136904835915977) (lf 3342691)) (node (lf 62126769446957) (lf 53331750412365) (lf 1990771) (lf 1835104)))) (node (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 63225878470707) (lf 6107603027) (lf 66528306159669)) (node (node (lf 99516071190675) (lf 126458467762266) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719529) (lf 1008925627771322520) (lf 778303)) (node (lf 1843357) (lf 4362592303) (lf 12987084341976450662480) (lf 3350935)) (node (lf 102816082649227) (lf 12175328513094859710474) (lf 129758144512202) (lf 3375473))) (node (node (node (lf 109962438312073) (lf 105564793733166) (lf 109962438312073) (lf 109962438312073)) (lf 7852171315) (lf 6241820755) (lf 1117027414004367540)) (node (node (lf 100615582834823) (lf 138553901154406) (lf 100615582834823) (lf 100615582834823)) (lf 11584834534455804051498) (lf 990912328639266970) (lf 3260675)) (node (lf 30239724199943) (lf 12953526449) (lf 57731273482279) (lf 3408207)) (node (lf 12684992683) (lf 7315497035) (lf 139104127639757) (lf 3375481))) (node (node (node (lf 112161730035853) (lf 128655075131446) (lf 112161730035853) (lf 112161730035853)) (lf 31339772796951) (lf 5973368903) (lf 13872528070710125199416)) (node (lf 50031738707979) (lf 35738222026797) (lf 68725987057693) (lf 3522845)) (node (lf 1035927981531652230) (lf 127007083520135) (lf 62129454243913) (lf 3490139)) (node (lf 97318524510351) (lf 12322848423588720590862) (lf 13577380161132188794928) (lf 3441023))) (node (node (node (lf 3422740499) (lf 123158187999296) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 8120901705) (lf 14020102025498824900700)) (node (lf 8043618171440365453450) (lf 139100906021045) (lf 139103053652125) (lf 3211569)) (node (lf 1400875) (lf 15638012103) (lf 1117024664621465800) (lf 3457383)) (node (lf 132503030849709) (lf 62128917192781) (lf 1666395641519816786) (lf 1982578)))) (node (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (lf 102816619602099) (lf 6107586579) (lf 68727597867061)) (node (node (lf 954848893111279762) (lf 136354072559706) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115288703129) (lf 1794139) (lf 8658067553)) (node (lf 12953297049) (lf 1581121) (lf 15101272273) (lf 3473729)) (node (lf 837765199746654346) (lf 129207314784459) (lf 129207784521898) (lf 3482023))) (node (node (node (lf 5033287691) (lf 126455514972206) (lf 5033287691) (lf 5033287691)) (lf 12416622771) (lf 7852499029) (lf 2040039)) (node (node (lf 31337759301641) (lf 138554169589866) (lf 31337759301641) (lf 31337759301641)) (lf 103916399648939) (lf 120410617757850) (lf 3350935)) (node (lf 10847144907794660253702) (lf 1745097) (lf 1612345848116068390) (lf 3244369)) (node (lf 15906250925) (lf 7315628109) (lf 139104127393965) (lf 3506553))) (node (node (node (lf 1215997189164187654) (lf 105565599039546) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 11437260579666835849238) (lf 6376022039) (lf 16712114393)) (node (lf 12550643867) (lf 68723570860061) (lf 123709890977997) (lf 3260709)) (node (lf 7046832169) (lf 126457260597382) (lf 66528037642313) (lf 3375457)) (node (lf 96768768688294) (lf 114912858267791) (lf 132507057660081) (lf 1245208))) (node (node (node (lf 10134659219) (lf 133053792796736) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 53332287332377) (lf 139104664527069)) (node (lf 10478164998020038606860) (lf 106115557138589) (lf 6510338139) (lf 3326259)) (node (lf 32438747488267) (lf 14027399305) (lf 1117024664621220008) (lf 3342697)) (node (lf 132504104607917) (lf 132505178595533) (lf 16443662563) (lf 95667712540696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23363f181ed0fd1 0x233e1fa850307a5 0xf9a468c37b0685 0x1762469c3eb06e6) (w 0x1f4c3b848d5919a 0x235e3de86f08ee3 0x236645185551155 0x1c6246dc4851019)) (q (w 0x121440848dd8fa6 0x1c8a46fc8c3114e 0x12143ef47238d92 0x22d446d88a291c3) (w 0x238e3de87ba91b7 0x23843fc48e58e3a 0x1eec3de879a91c3 0x1bb2474c5d911cf))) (q (q (w 0xc5441948eb8fa6 0x1ef43b148ed862e 0x145c478c7bb11df 0x155432a48f38cb2) (w 0x23de00e800891eb 0x23e636587d10d31 0x1f4c3db48fb8f6e 0x1b0c3dd865891fb)) (q (w 0x1d7c3e987d08f77 0x240628b88ff8d32 0x1c32481c7710f6d 0x1b143bb470d8fa6) (w 0x23d2482c5410eef 0x2374376490791f6 0x23f647e87008ddb 0x15fa484c3a10969)))) (q (q (q (w 0xf04468457f86fa 0x1e5a486c3e91217 0x1e3a487c7d10fa6 0x16b436e89118f6a) (w 0x16b448887289227 0x6640f245ad8676 0x245609c81cc9223 0x23d248bc1770599)) (q (w 0x7b419648e991d2 0x226c264882a9233 0x23ee47d86589237 0x20aa48ec7db0d31) (w 0xd141f4491f85b2 0x7940b181549243 0xc6c41b492383c2 0xc4c18a884a924b))) (q (q (w 0x243648683ea924f 0x73a46ac55511a9 0xc4c41a49298302 0x11cc28b4835862e) (w 0x24b632985d89257 0x1be2497c2290011 0xa0412d46f98f86 0xddc2a3857c9263)) (q (w 0x24d616d83269267 0x24de0db81b90d11 0x220a386c70d0e31 0x24e643a887709c2) (w 0x20a249dc5b10bc5 0x24f641188210742 0x165a49fc7b50e51 0xbc443849418b62))))) (q (q (q (q (w 0xa7c09749439106 0xc1c17e885e928b 0x1f2c3b049439286 0x1b442749478f92) (w 0xc4c19549499066 0x25363b487669297 0x1e7c39d494f8e42 0x1246248866c8e77)) (q (w 0x4ba39ec7690e79 0x1b0c38249518602 0x1f243e5871a8d87 0x1d3a4aac32b12a7) (w 0x25663af89578fa6 0x1c3a389c6c70e25 0x1c4c3ab470f8f96 0x217c35688648e27))) (q (q (w 0x257635088ac92b7 0x257e44a86ad10e9 0x224b0c9570f8d 0x1e5436f40dd81ba) (w 0x25604a81270d9e 0x1b8c19d86bf0e59 0x258e20083428d9f 0x1f5c34c496589be)) (q (w 0x13c427783428faf 0xa96152894492cf 0x2516274839b0975 0x1bca4b4c4290011) (w 0x18c004496b8d8a 0x25be47587c692db 0x25c6443806d1079 0x224b9c3fd0685)))) (q (q (q (w 0x25de075897581de 0x19624bcc7d30e01 0x25e438c497b91ca 0x1c224bfc25f12fb) (w 0x1ef43a349818d8e 0x1d0e3e987429307 0xf2434349858f6e 0x1f624c3c3430c6e)) (q (w 0x1bce34c86f30f3e 0x1b2437a498983a2 0x262e4c187388deb 0x216a4c6c4e90685) (w 0x1d7a4c7c85308e6 0x1f2c3e449918e86 0x21dc14088aa9327 0x1d9c28a499590a6))) (q (q (w 0x7e409746c78d8e 0x4ba4ccc2ed132f 0x1b40f0499b83ea 0x87435c86fa933b) (w 0x1c9c19d421d8dbe 0x267e13981e48d73 0x1afe09386bf0dc5 0x1b8e19d823b0e5a)) (q (w 0x12e24d0c3a30975 0x7e44cd49a38116 0x269617982ca9337 0x4424d3c94f0655) (w 0x65c00449a981e2 0x26b607480089357 0x6640ef49af81da 0x26ce03081109363)))))) (q (q (q (q (q (w 0x25b443949b581da 0x20de18e8836936f 0x26e6439884d00da 0x26e418b83151291) (w 0x21dc18a88529293 0x26ee03681109373 0x49a4dec1fd0671 0x1c3c38149139226)) (q (w 0x224dfc2610572 0x3ac00449c18746 0x271628085149387 0x1d7c39ac7d30e69) (w 0x1d463e58750938f 0x272e25389c98e8a 0x259c1a184070a41 0x23124e6c62d0ae2))) (q (q (w 0x22024e7c893080a 0x22aa4e8c6a30d56 0x22aa4e9c69f0d36 0x22024eac6a30d52) (w 0x22aa4ebc8770d4a 0x275e4eb86ad0d4e 0x119429f87770e91 0x1c1646b870493b3)) (q (w 0x79246bc3a30969 0xd7c02889db829a 0x277603283e907ce 0x277e459841d112d) (w 0x278616d82d91061 0x1a6419588dd0fa1 0x209a4f1c2e70fa3 0x21b24f2c86705b2)))) (q (q (q (w 0x7924f3c82d05b2 0x107443f49e9832e 0xb9c42449eb90ea 0x155429f49ed9032) (w 0x27c629288a493df 0x1944f9c19703c1 0x17941be857c93eb 0x7e40f149f78bd2)) (q (w 0x1da43ed49f98282 0x229c35288c28fb7 0x87c16449d593aa 0xe042f549fb85da) (w 0x1b143ce49fd86f6 0x2806239884693ff 0x209445684d11129 0x100c2b583869407))) (q (q (w 0x6dc0e0859c940b 0x28261e485c4940f 0x282e19f83410825 0x196a3c0c7d30f01) (w 0x14043f74a0d91ce 0x28461ac83e8941f 0x284e094812d0559 0xb24166808d0455)) (q (w 0x285e3de87a6942b 0x28661f583c10759 0x1f4c3d14a1b87d2 0x28762d085e48fa7) (w 0x17ac2f283c90b85 0x17aa510c171143f 0xcf41e48a238afa 0x2884512c9f70b86))))) (q (q (q (q (w 0x12fc1e183aa944f 0x8941654a298972 0x28b60b482029457 0xca2517c0690011) (w 0x225a4a9c67b12a6 0x25b2518c8510272 0x1edc32d4a3380d2 0x28de19e85c2946b)) (q (w 0x28e611f82450595 0x4ba51dc9930f71 0x1c3415c4a3d836a 0x4ba520c329147f) (w 0x6dc0d14a4382d2 0x26bc522c2cb05a2 0x1aba523c06300d2 0x436c8a498f86))) (q (q (w 0x5ec0c18a4b824e 0x293e2428658949b 0x1eda528c7cb0f49 0x29562fc8a538fa6) (w 0x1c0c32c845b04b9 0x1e9436586c10f6e 0x1b0634b86930f46 0x115412e88fd0cb1)) (q (w 0x1a4c36085fb08be 0x1e8c2fc44558d2e 0x894523445f8d96 0x464142880a8d83) (w 0x1e943e587728f47 0x22ac3d189948ee7 0x19400447a384a2 0x73c376832a8f4b)))) (q (q (q (w 0x291e10682748ddb 0x1abe35886af0001 0x191c358c37306bd 0xe8c05e83eb07ce) (w 0x2252bc003000e 0x296e05d8a598172 0x1e623ddc7bb0f99 0x295c08847999326)) (q (w 0x297601283e894af 0x268e07589a30221 0x17ea52bc0ef14ad 0x23f432d4a5f8c26) (w 0x1ac41f348fd84be 0x6d40d246b187d6 0x298e3e586ee94c3 0x29860f28a6103c5))) (q (q (w 0x4ba532c44309f9 0xa0440a4a6785ea 0x1c3415d4a6984fe 0x80418783388e1b) (w 0x211a535c1290256 0x12e2536c86f0302 0x9041154a6f81e2 0x245e169891694e3)) (q (w 0x1c52539c4030685 0x184c33d46c98d92 0x293e1428a4e8e2b 0x150253ac0a30221) (w 0x13c2cf4a778272 0x4644054a79809a 0x29f61d083ea94f7 0x17942f4837d0815))))))) (q (q (q (q (q (q (w 0x124025859e94ff 0x2a0e30984549503 0x196a542c2810659 0x16c42cc4a878aaa) (w 0x1b16362871e9513 0x78a545c6110d0d 0xb645204a8d804e 0x782520c6970d26)) (q (w 0xbdc0974a8f8332 0x1b16362879c9523 0x1e7630882d30d15 0x1a1a506ca0d0bb1) (w 0x85c5204a938b62 0x214c32088aa9483 0x2a5e0b18152952b 0x14ba54cc0670011))) (q (q (w 0x14ba54dc63f0c7a 0x2a7e3228a9d8c8e 0x12d44c6c4e51319 0x2a8e22486369543) (w 0x2a96194897d04b9 0x2a2a553c2430d15 0x1a2a545c5f70b42 0x12e2554c4c10c22)) (q (w 0x1e7c3c34aab81e6 0x1a1a388c711155b 0x782557c68d0496 0x782558c1b9037e) (w 0x782559c1b70376 0x90c31b4ab582c6 0x298402681e4956f 0x1a1c12586369573)))) (q (q (q (w 0x85c15c4abb8d1a 0x162c38882ba957b 0x1f2c3c147118302 0x1a22560c703157f) (w 0x11142174ac38c22 0x2b1e14b8338958b 0x8aa564c40307d1 0x177c2e04acb8486)) (q (w 0x2cc0588008959b 0x2b46292858c959f 0x161c3d387bd0f09 0x1b2415b47a78bee) (w 0x1e0e531878295a7 0x1a32531c5a10b0d 0x1b43f14ad5889a 0x1cce3e1873295af))) (q (q (w 0x224a56cc11b0fbd 0x13744b24adb8c26 0x2b76202852092cb 0x2b7e2f585530cb5) (w 0x1a2a570c5050fd9 0xddc0ba4ae385e6 0x11ec32d437986f2 0x2b9e0f687f495cb)) (q (w 0x2a1a574c8cd0fe9 0x168c33e4aeb8d26 0x2bbe0bb82d095db 0x1a1c346824b025d) (w 0x2bce142888095e3 0x2bd603480230221 0x175a57bc4b30221 0x1ef43ba4af98b46))))) (q (q (q (q (w 0x1ef626f83428eeb 0xd0a57dc2df103d 0x1b41f34afd888e 0x21cc03489b695ff) (w 0x2c06096820a936f 0x178c2f4816d0af9 0x2c160dd830c9607 0xd0a583c48d0685)) (q (w 0x294c32c4b0986ea 0x2c2e0c0885e94a7 0x19623dec4dd0f79 0x4a41034b0d88f6) (w 0x149443d42078412 0x2a2c2c3420990f2 0x2c3e0cd81e49517 0x1702588caad0b15))) (q (q (w 0x1a1c589c68b0382 0x2c5e2008972962b 0x168c0e7896f0cf9 0x25be34b86930302) (w 0x1c9a58cc06d07d5 0x1c9e19d80011492 0x18ee341824b0c75 0xb42524c4090685)) (q (w 0x14243f54b1b844e 0x1b3e3678126963b 0x211258fc4490d0d 0x97c10b88b30272) (w 0x1c64365870104ba 0x1b2e34b8693065a 0x20321bcc37906bd 0x1ab444147018272)))) (q (q (q (w 0x269c2894b218d3e 0x2c8e3b487a0934f 0x2c96274839f0975 0x2c9e023801f0011) (w 0xf8a51fca3f1295 0x13843454b298742 0x9744be832c9657 0x87610e812692fb)) (q (w 0x2cb625f83c30971 0x266a2a6c54d0a5d 0x184c47d4b2f8526 0x2cce47f85129663) (w 0x129459ac7510fa9 0x1a7c2638b378d32 0xe443934b3989fe 0x704343438b8716))) (q (q (w 0x12d402783aa9677 0xb9c1944b3d8972 0x25ec1944b3f8d42 0x1034290497b8d4e) (w 0x2d0e1e585c29683 0x212c5a2c0f10595 0xad42fe4b478636 0x184432a42b58b1a)) (q (w 0x8042f24b498aa6 0x2d362d185869697 0x145a5a7c5690bd5 0x1cfa5a8c4651322) (w 0xfee1fd833b127e 0x105e20f84170e4d 0x107e24784890685 0x79c247c5530bd5)))))) (q (q (q (q (q (w 0xa3c196865b0e7f 0x2c1e2438b06927f 0x2d0a524c4071491 0x2d0e2f585e3037e) (w 0x12943c3879f0ea9 0xf242cd47878b1a 0x1e7e1bd890b0686 0x2d4e121824b0591)) (q (w 0x7925aac4c70951 0x11c1f34ab5956a 0x25642894b57809e 0x16dc2cb4b59894e) (w 0x1d9a5aec39d16b7 0xfe42e847679646 0x26043a54b238aae 0xa9c097498184ba))) (q (q (w 0x1d1c477851296bf 0x23be1fa85d08e8f 0x145a5b0c4c91665 0x12142894b6387e6) (w 0x1a643ed874a96cb 0x2d9e3ea86988fb7 0x2cca5b4c1b9033d 0xbf440c4b6b89ae)) (q (w 0x2db626384c91092 0x1f525b7c4c71665 0x1f2634c87c90f96 0x1cb419d47cb8cee) (w 0x1f563e386788e5b 0x167a5b8c06307d5 0x1d2a5b9c5c50372 0x1b243ee474b8ed2)))) (q (q (q (w 0xaf634c82bd16eb 0x1f74385c7250e15 0xa145bbc69904ba 0x841f14b798152) (w 0xb7c15c4b7b87ce 0x2dfe2028b7a96fb 0x2e061f18b7b06bd 0x1a625c1c9590a29)) (q (w 0x155429d490f921e 0x1d8c4c18462970b 0x2e2611f812e970f 0xfa2394c7290675) (w 0x189c3434b8b803e 0x2e3e1ce8b80971b 0xe625c8c343162e 0x26442874399807e))) (q (q (w 0x1cac19d4b9388ca 0x16b60d885ac8677 0x14ec2a0815b0acd 0x1cae3b4875682b7) (w 0x1a623abc0f5097d 0x23743a74b7596ea 0x23761a0840c8e9f 0xea25cac4e50d0d)) (q (w 0x2e5e2cc859700a2 0x1a1a5bacb750571 0x2e6e3148b9989de 0x2cd634c8b35094d) (w 0x1a1a5cec4dd1211 0xd2c1e94b9f92ce 0x233e1a588ce9743 0x2e8e15f81b7033d))))) (q (q (q (q (w 0x178a5d2c0890011 0x110c5a04ba78ad2 0x2ea6147897a9683 0x2ba25d5c27f0659) (w 0x113431d4ae9863e 0x23d635188f48c77 0x293a502c3531409 0x1845874a4f8d4a)) (q (w 0x2d5627f8b54975b 0x24c249ac3131269 0x18c52b4931862a 0x24ae280892a94af) (w 0x2d424dfc319137d 0x1ab44d34b518a02 0x2dbe27f8b6e934f 0x2d625c9c5011725))) (q (q (w 0x1a844f14b5989fe 0x1aee35d800093c7 0x235ec6bd0001 0x1ad400046b38d66) (w 0x635b80008d6b 0x49a35bc6d9024d 0x1b7409346d98db6 0x1b7636f81268db7)) (q (w 0xdc2093c6e1024d 0x1f7434c43718e62 0x1a663ec86988dbf 0xdc236ac7690da9) (w 0x1c9436b43718ed2 0x1b863e1876c8daf 0x1b42392c7c30e5d 0x1f0c37246d18f86)))) (q (q (q (w 0x1b9e3e186e68dcb 0x1b62359c7c50d65 0x1ed435a46d98f8a 0x1b6e3da86da8d6b) (w 0x2394c7b50e51 0x1e5436e40018f2a 0x1cbe3ae87408dbb 0xcea35dc75d0d75)) (q (w 0x1c5c37f433b8eba 0x1af638b86bc8dff 0x2b3238bc1671265 0x1a8449a47318792) (w 0x1d7618e8b468e83 0x23523b4c6a51255 0xc4ee476d8d46 0x1ed634f8b6e8f2b))) (q (q (w 0xcea360c06d0d81 0x4ba3e1c47708da 0x28cc1f347c5849e 0x1db61f6876c8fb3) (w 0x223eec34507c5 0xe3c5d048d5804e 0x24d63a887369267 0x170c0df81291445)) (q (w 0x2df2511cb0313bb 0xb641944acd81a6 0x2dbe1e585e8968f 0x1b3a5bec36b0d9d) (w 0x68a5d0c55b0aba 0x23c5224baf809a 0x23e438c4bb1800e 0x2ed6100812e9767)))))))) (q (q (q (q (q (q (q (w 0x118a37ec6bb0df9 0x2e025dbc659130a 0x262c1ec4bb98736 0x2ef62dd8b029777) (w 0xeb25dfc9c90955 0x2f061f483e30096 0x178c2f581bf0b85 0x2c4e5898b989787)) (q (w 0x1afa5e2c0df0595 0x3b40044bc785ca 0x19f44b084a89793 0x2f2e16f84d101a6) (w 0x68a5e6c75116cd 0x2ecc1964bcf8092 0xb345ab892e97a3 0xcb4472865a97a7))) (q (q (w 0x17a42f181e70aa6 0x2f5e00280f697ab 0x80a5ecc2f30d19 0x17a4346856d0376) (w 0x28ca5edc5bb0bc6 0x24d42524bdd8852 0x2f7e4b084a6926b 0x1de25dbc0a9176d)) (q (w 0xd2c29d84a50e56 0xa845af4be1871e 0x34c5ef867a96bf 0x160c33b4bdf85be) (w 0x160e4c984a50bee 0x12c001835f07d1 0x2e045f2c3ad17c7 0x2b342f984a697cf)))) (q (q (q (w 0x2e45194acd8cf6 0x2fae2d0859697d3 0x1a2a5f6c4450d15 0x6e42e24bef85fa) (w 0x2fce5b9859697e3 0x2eda5fac0a908c5 0xcec3be4bb7850a 0x2fe635e877e97ef)) (q (w 0x2e5a5fdc98b08c1 0xcec3c84bfd8b62 0x2ffe0d985ab0f23 0x1dee36c877b0ac5) (w 0x11842c38aad0e91 0x10741c7834b0a4a 0x300e05b80089803 0x12cc5ab8b7b0011))) (q (q (w 0x301e01a80ca980b 0x7ce36c86f703e5 0x4ba36cc4d117bd 0x169c36742ff85fe) (w 0x168c2e845a78b52 0x1bde122812e8b53 0x1a1a5efc62d1629 0xe845f94c098c5a)) (q (w 0x13440698acc97e7 0xcb436285d8959b 0x302e125868c8d8b 0x2cda606c3c30b2d) (w 0x5842b14b37871e 0x30461e3840a981f 0x13d627a84f70685 0x1e4a27bc1bb0d19))))) (q (q (q (q (w 0x111c58f4c138d7e 0x2c0a60acabb163f 0x168c33b4c1787da 0x16ae3c785aa9833) (w 0x306e1bb83730bc5 0x30762f4837d0bc9 0x188a60fc52b0b2d 0x308632a865b047a)) (q (w 0x308e1dc83b507a5 0xf4c01f800d0d79 0x1e4211400d87ae 0xeaa211c46108ca) (w 0x111455d4c25878a 0x303c32c4c278d0e 0x22c0044c0f8caa 0x1ca43ad84da9853))) (q (q (w 0x16cc1cf859689b7 0xf5c1cc83d28eb7 0x17641df85ac8733 0x161a2d6c5550ba2) (w 0x1dfa615c3bf076a 0x251c2894c2d8d7e 0x3062618c67b185f 0xe9c25d4c198c26)) (q (w 0x44261ac0f51867 0xbec0d14c3780de 0xbcc1664c3985a2 0x2e1e5c385129877) (w 0xb3261ec3ed0bc5 0x31061688c3f94e2 0x310e1bd83811275 0xb32622c7190659)))) (q (q (q (w 0x23c2174c4781ca 0x2ecc4a54c498976 0xd2c2304bb385b6 0x1946328867a9897) (w 0xb325d8c0911761 0x2f0a626c2ef032a 0x12ea627c33d0ad6 0x1c0478c518756)) (q (w 0x14ba629cb3d085e 0x16c449d8b970ad6 0x315e17d812e98ab 0x316647d879d0651) (w 0xd0a62dc2f718ad 0x2fc2275c4eb09ce 0x2fc62cb859f0796 0x6a436d86e90311))) (q (q (w 0xe6439986b88313 0x1b1e363891c8733 0x19f2374c29b0671 0xb7c28a8c5d928e) (w 0x16ec3434c5f89ae 0x10541c48a8a98c3 0x165a545c4b90976 0x122c1a14c638b66)) (q (w 0xf1c4684c658926 0x16cc2f148d1888e 0x312662484b498cf 0x31a62dc8a070d19) (w 0xca2635c2a9025d 0xb6c4a54c6d85b6 0x2d6e1cf8b5a98df 0x31c62dc82fb0d19)))))) (q (q (q (q (q (w 0x31ce31782f70d15 0x17da63ac0f30011 0x2263bc7d7142e 0x92c31c4c799456) (w 0x31ee185868c8497 0x80a63ec62f025d 0x292449d4c7f836a 0x320e3c08b4c9903)) (q (w 0x4ba642c2250011 0x10746254c87843e 0x319e5248c669897 0x12d23edc7db1895) (w 0xbfa644c3cb078a 0xf1c1a142ff8606 0x322e11382ca8607 0x1a222d4c3f50b51))) (q (q (w 0x16ec5c64c8d8b7a 0x2e36212898d0686 0x1f72647c2ef0671 0xb7c56647dd8712) (w 0x11843ee84a4959b 0x31223eec74312ae 0x32465f98bf10682 0x324e48484411891)) (q (w 0x32561f183751701 0x312264bc4411211 0xe741a14c998736 0x1ae439983969937) (w 0x17f411b8624872f 0x18b41a147338bee 0x327e2dc8688993b 0x328622684451211)))) (q (q (q (w 0xd0a5fac47517e9 0xd0464c4bdf97be 0x263460483429947 0xe5e02183969813) (w 0x19b2648c3a11921 0x6c0654ca58c22 0xd42653c35f004a 0xd462318461002a)) (q (w 0x1252654c04907cd 0x32ae2d88c43163e 0xf8a64bc447192d 0xe746314cad86a6) (w 0x12ec0478c0498c7 0x1182484c3a11212 0x23c42894c058e86 0x2546182895091e3))) (q (q (w 0x1afa657c33f09f1 0x14f2658c1ef03e2 0x9722aec55d026a 0x10743ee4cb38be6) (w 0x2bf61e18afc8fbb 0xf9a65ac37707c5 0x3cc25f4cb7874a 0xf142f14cb98852)) (q (w 0x29ce1ff8a729977 0xd0c20185711785 0x2e3e19e8b8e997b 0x16c46218b1f0685) (w 0xcf41a08494997f 0x179e2d085e6892b 0x2f0a4eec3c513b9 0x27745814cc19976))))) (q (q (q (q (w 0x330e2b68b4a93bb 0x86a662c22905a1 0x5dc2c64cc78df6 0x332e19d87b09993) (w 0x12e2666ca0b1891 0x85c5524ccf884e 0x6160c2858c99a3 0x1eaa669c0db0125)) (q (w 0x16ec55d4cd58e96 0x58c0a84cd78682 0x33661e4834282a3 0xcb266dc3410b81) (w 0x1c6428b865b0b9e 0x1f5c47c894d11c6 0xd541f445cf923a 0x337e20e846299bb))) (q (q (w 0x1762670c41d08c1 0x184c4bd4ce38aaa 0x339e49782ca99cb 0x33a625289c908cd) (w 0x2f02675c7130575 0x33b619e83751886 0x1bfe10d86ff0e59 0x1cf43c44cef846e)) (q (w 0x33ce36482ba99e3 0x33d61a183cb0bc5 0x10ba67bc5bd16bd 0x1aec3d84cf98122) (w 0x33f62708adc99f7 0x16ec34386690bc5 0x317662e85128cd3 0xbb40974cff89ae)))) (q (q (q (w 0x340e26b8c309a03 0x3416095812d0409 0x86a474c55511d1 0x17dc2fc841b04a6) (w 0x1adc3b786f90a4e 0x19ea129c5a70d7e 0x157c12946f98f76 0xbac17482df0ac2)) (q (w 0x19dc32c865511ea 0x1a54309867b1832 0x1d844c9875f0fa6 0x129a129c76311c6) (w 0x8c61442e981a6 0x1adc373818a8f77 0x30a60cb82cc9833 0x10f411d80730129))) (q (q (w 0x129c0ae81af0186 0xca44a580ff01fa 0x1d7c39186d712ae 0x1b8a039c2d90ed6) (w 0x5740d783bd087a 0x73a04ac0ff01fa 0x135c4d340c382ee 0xa3c42d40fd85ce)) (q (w 0x6be0cc82d081ff 0x169a11dc2df0cf9 0xb421dec55f0ac2 0x11d4400443d833a) (w 0xbe4533455f8162 0xa2417083288ac3 0x7a40f586b68daf 0xb6c3868c6e8dc7))))))) (q (q (q (q (q (q (w 0x341e1dd85ae94cf 0xa1e16a82870651 0x34260f481eb024d 0xb42685c0f1097d) (w 0x1a32686c2cd0482 0x7640a84d0f89de 0x13245ac4151803e 0x34462a281de83b3)) (q (w 0x78a689c1990599 0x7dc0f04d158bc2 0x3ac05881109a2f 0x15162a28d149a33) (w 0x78a68ac4410859 0x9043454d1b8a9e 0x338420e89ca9a3b 0x347e0a2812e9397))) (q (q (w 0x324a690c02703c9 0x23c25a4c938742 0x6940ef4d238976 0x349e47186549a4b) (w 0x34a622384410971 0x1922695c06d07d1 0x34aa696c52d0c1e 0x25642524a199432)) (q (w 0x34c62648d2f8a26 0x2eee1a58bbb1895 0x2efe20e8bbf1895 0x272625589c908c1) (w 0xea2699c2230591 0x34d62cf8599078a 0x127269bc9c707a9 0x308224cc499067e)))) (q (q (q (w 0x8a4165449d9996 0xfa41e18b089843 0x153c0aa4b0987ce 0x196c481853e9a73) (w 0x6ec0df868c9207 0x34f601280bc9a77 0x2dca69fc16702a9 0x77a295cc1f0a56)) (q (w 0xbbc6804b73828a 0xb3404682c8983f 0x34060dd85e8811b 0x350630084450c6d) (w 0xfc41e983b70ba1 0x1dc43cb87790e7a 0x5be0b7803687e3 0x1526a1c98d0971))) (q (q (w 0x100c1f14055837a 0x1dce3b985f6837b 0x351609481f713ed 0x252a6a3cb4d1159) (w 0x9fc552470d8e1a 0xc42552c6970d26 0x352e0dd8d498482 0xb426a6c2d91549)) (q (w 0x9fc4be4d4f84da 0x35464bf832c92fb 0x12fc25d84430605 0x55409481a48607) (w 0x4ba6a9ca611246 0x25fc1944d558372 0x355e0d58a4a92ff 0x25f26acc1971881))))) (q (q (q (q (w 0x25fa4bec6970d26 0x25fe34b869314d2 0x165a6adc1fd0249 0x162a5b4c59f16d2) (w 0xdcc1814d5d8f06 0x195a181c3eb07ce 0x4cc5254d5f91b2 0x1d9c28c41338276)) (q (w 0x2554576413b95f2 0xf2c27c451985ce 0x17ea4aac68b0d12 0x1b9c35b4d61842e) (w 0x358e1e384128dcf 0x7326b2ca510bf5 0x85c12d4d678dea 0x2eae0f68baa9ad3))) (q (q (w 0x1632647c1ff191d 0x1a0c1254d6b8712 0x35be0e085c49adb 0x195a6b8c16b0195) (w 0x27843f34d738c26 0x35de0e887e29aeb 0x4426bcc42f097d 0x12ea6bdc0eb0116)) (q (w 0xb2a6bec0e109da 0x30c1684c399872 0x25f438c820d11d6 0x7b434b86931756) (w 0x10bc22184ba8187 0x1c05e4bab8eae 0x296c0884d7f8006 0x2a0e10b8a829b03)))) (q (q (q (w 0xce434481bf0b81 0x28ee51d86789b07 0x228a6c2c443085d 0x2cc0044d878272) (w 0x2b261aa8ac89b13 0x362e1a184251a85 0x100c5e1837707d1 0x13945f68d429787)) (q (w 0x16844fb44e5867e 0x3636201835e97db 0x1be630984850df1 0x2842247c3ed091d) (w 0x16fc3464d8f80d2 0x36461a989668b7f 0xeb26a6c2171a99 0x149444c4d938786))) (q (q (w 0x2b963498ae49b2b 0x19e26cbc37706bd 0xdd41af4d998b46 0xcb44728aea9b37) (w 0x1a5c349828f08f6 0x367629285f895d7 0x167a6cfc5710bc5 0xf5a6d0c599078a)) (q (w 0xfd43f54da38696 0x369e1ad80289b4b 0x2132379c6f303a5 0x21d241bc8ed106e) (w 0x361c42948ed8f6a 0x36a618e87e49b0f 0x1aa41fa8d370a2d 0x36ae17388249a6f)))))) (q (q (q (q (q (w 0x36b61cf84df0975 0x144a6d7c31d0fc5 0x16d42cc4db189ae 0x148408184fa9b67) (w 0x36de1fa83d49b6b 0xb32477c6a911dd 0x35be6d085991ade 0xb6c569cad30dbd)) (q (w 0x2e0e5c184a89b73 0x36ee34b86950992 0x61e0c386bb0dd5 0x2d62375c0f105a1) (w 0x2c9c0ef4dbd88e6 0x10745ac4b2783c2 0x37060308a989b7f 0x4ba6d4cda90fc5))) (q (q (w 0x26ac1664dc3831a 0x371e07682cc9b8b 0x3726166808d164d 0x370c1664dcb831a) (w 0x1a2422686369b9b 0x295652a86569b9f 0x4426e8c1190fd1 0x1b626e9c0b101d2)) (q (w 0x19626eac41d0c26 0x1b40a948f191e2 0x24425f4dd7803e 0x2496492885e9bb3) (w 0x34d26edc34b10f1 0x107436c4ddd953e 0x378612282c89bbf 0x378e0b4816503bd)))) (q (q (q (w 0xbec2dc8dcf18e1 0x1a5420e8dbc9b9f 0x379617d8a149b7b 0x18da6f3c4430859) (w 0xc4c3f34ad595aa 0x29826f5cdd11bd3 0x37aa6f6c1e50322 0x2fec1eb4deb844a)) (q (w 0x1f9c6e182d097f7 0x28ac0db82d09bdf 0x37ac6f78835025e 0xa7414a8dd10626) (w 0x37be18b87e29bd7 0xd2c6024df19ba2 0x37ce2de8d44980b 0x37d60c885b90b31))) (q (q (w 0x37de0c68ab30599 0x37040884df9825e 0x1f926f5cdf11bd6 0x37f66e88dfb862a) (w 0x37826f5c0c51bd6 0x5940ee4de1847e 0x2b5431a4dff82d2 0x131c26488308c6b)) (q (w 0x37f40a581e495ab 0x380e07687e69c03 0x24702c0e90fcd 0x26bc4324e039c06) (w 0x38261898e049c0f 0x38047048bc91bd1 0x37aa5e4cdeb1ba2 0x246e883131c0a))))) (q (q (q (q (w 0x37c45e4806700c2 0x37a60c687e29793 0xa745e4812f062e 0x1f9c6e88dfd052a) (w 0x4ba5e4cdd10626 0x369428b4dd18526 0x7626d2c6970d2a 0x12143fe41d98d2a)) (q (w 0x12144044deb905e 0xc6c3f14df1913e 0x20d641a89249bfb 0x2132492ca490bd5) (w 0x249e493885f0632 0x2072700c3190fc9 0x1792702c8650992 0xe3c1e94e098b62))) (q (q (w 0x37ee6fd87e89c17 0x2082706c0670221 0x383e443888503b2 0x1fa2708cdef0fd1) (w 0x3c41664e13862e 0x385e51c812e9c2b 0x30da70cc22b0595 0x24d41ec4e1b974a)) (q (w 0xe3c3f949358d2e 0x386651c8e189c3b 0x387e41d831d10a1 0x214a710c2971ba1) (w 0x2282711c83d063a 0x2b5656a882309ae 0x22da56dcadb111d 0x389630986171742)))) (q (q (q (w 0x1fda713c6131175 0x23c2714c7fb0c26 0xb42715c6970d2a 0x189c3444e2d8456) (w 0x1d1e3a38cde9c5f 0x2e1a718c52510a9 0x1702719c6970d2a 0x1a240cc8e358796)) (q (w 0x5940f14e378d16 0x38ee0cc8d349c73 0x34b271ec1990b3d 0x15443244e3f8c86) (w 0x2a45a84e418a62 0x214418a88749c87 0x220c18a885c9c8b 0x392618a87e89c8f))) (q (q (w 0x13ee19e833f09f5 0x196a501cad51405 0x264c471867d077a 0x1a2471a868a877b) (w 0x77c0cc8a1e9c6b 0x183c2578de69c97 0x379e0a781e2895f 0x393600e802303c5)) (q (w 0x7ec727c1f7025d 0x259c4c684f89ca3 0x394e22684f5078e 0x39560e081bf1b95) (w 0x2df272bc1911b65 0x6b40ae82390772 0x174c33c86770ba2 0xcf42084b7d8d3a))))))))) (q (q (q (q (q (q (q (q (w 0xd04205440f881e 0x39660b485e48823 0x69228ac3f50a29 0x378c72dc1e30092) (w 0x378e0b481650252 0x7b472ec5550ba5 0x11844c583d29cbf 0x398617983389317)) (q (w 0x398e19f8a49189d 0x302e2d88c0b1525 0x1a32732c5710bd9 0x1792729c6891ca6) (w 0x1cf41ea4e678ad2 0x39a6283838f123a 0x39ae31782f70d11 0x1482736c2a71cc1))) (q (q (w 0x16c43444e6f9492 0x39ce2ed86869ce3 0x12e273ac38f0951 0x1dcc29d4e7781ce) (w 0x39e60c085888ee7 0x225dbc47b176d 0x15bc1a14e7b829e 0x39f61d083e68adf)) (q (w 0x232a73fcd230011 0x3a064e988ad0d4a 0x2576590895d10ed 0x241629289050d31) (w 0x20f2590c41d19d1 0x11ec4014a019402 0x11ec4234e8390de 0x20ce41987ff0c82)))) (q (q (q (w 0x3a1642d847b1001 0x11ec455811d1101 0x202a743c31308ea 0x201440a8473023a) (w 0xba2743c3131d0e 0x4744294e89883a 0x1904426880108ea 0x3a1e18c83131d0e)) (q (w 0x27da206c06d0819 0x52c0144e8b8382 0x202a746c0670176 0x22aa747c47308f6) (w 0x3a46747881508ea 0x2372749c3130fd1 0x11d440348dd867e 0x229423a880e9d2b))) (q (q (w 0x7d418283389d2f 0x3a6e02481de9d33 0x3a7632084731101 0xac408c892710ee) (w 0x3a1c08d8e870626 0x3a6e74d81e29d0f 0x107466f8cd50bf9 0x5b40b381e299ab)) (q (w 0x2f0e19e8bc29d3f 0x3a8619e83ad11a5 0xfa41c483ed1705 0x2e0e282806d1632) (w 0xb42751c573143d 0x8940888ea583b6 0x1844f94ea78172 0x3aa61a58b5093e7))))) (q (q (q (q (w 0x2e92755c9af0221 0x3ab616582cd032e 0x125a757c6330685 0x35fc1d6833d0682) (w 0x1cc60df87309d63 0x34e26b6c44d1ad9 0x18a45ca4d39804e 0x31be3508c6e972b)) (q (w 0x157a57cc69d15f1 0x100c6cf455f8172 0x1c5634d87149d67 0x337a576c69d15d9) (w 0x141c4994cdf8a0a 0x312e2838c4a9267 0x1b5a676c37b19d9 0xc4c14346d78d36))) (q (q (w 0x14563548514850f 0x397a6e7c12d1b9d 0x1aa42d44e5f8d46 0x1f6e28387da8b53) (w 0x2c22533c31314cd 0x4a47514b09888e 0x241e35189069d47 0x2ee2598c69b1661)) (q (w 0x1a844a94bb9867a 0x2efe2838bbe92a7 0x33a24e4c5051391 0xc5c3764ce98a0a) (w 0x2ece1898bb28ddb 0x4ea6dcc3131b71 0x14244c5413b8d3a 0x185630a8e249317)))) (q (q (q (w 0x2f525f0c50917c1 0x1a9c49f4bd58d4e 0x1ce7438072927f 0x2fd2591c6a91645) (w 0x14146704bf58a02 0x36de2818db699c3 0x299a28ac5030a29 0x140c69b4a678d42)) (q (w 0x2c264688b089a6f 0x2cda6acc0071ab1 0x1a7c62f4b378a0e 0x315619e8c5498bf) (w 0x2eea4e5c5051395 0x1b450c4bbb8a12 0x2ece3508bb29433 0x1be26dcc6a11b71))) (q (q (w 0x141459046f98d36 0x30062848c009643 0x16b2712c5050fb9 0x34c03945ad8d46) (w 0x3ad616c87d080e7 0x1bf275bc1b90b81 0x29c11b821b0086 0x17dc25384a500ea)) (q (w 0x149420e8cdf0bfa 0x182429740438d2e 0x180c55b46fd8a96 0x13c25883ac956f) (w 0x76620e81d89d73 0x12e253ac05914e9 0x261c1874ebb8982 0x17a40958341078e)))))) (q (q (q (q (q (w 0x27dc6a28a7f183a 0x3af674f812e930f 0x3a1c34a80d31b7d 0x3b06292853c9d7f) (w 0xc0a5ebc00317ad 0x284c19c4ec38742 0x9c2a38d3e9d8b 0x1a5c34a8cfe8a8f)) (q (w 0x5040308d2499ff 0xc0419c4d2593f2 0x34940978ec78526 0x33fa692c5bd0b62) (w 0x3a1c3fd87e105be 0x3b2e0dc81a49d93 0x784766c59300a2 0x15f2767c06d15fe))) (q (q (w 0x28ec32a4ed18c82 0x19144548a950c26 0x380418c8e870d2a 0xb7c45685a10aa6) (w 0x349476488ad104a 0x17ac2f485a11bfa 0x3804158811d022a 0x3a6c7654ec987da)) (q (w 0xa4c19c4ecb83be 0x28da76ac12f1da7 0x190419c857d0382 0x3b247494a3784d6) (w 0x3b5e1a5853e9d93 0x14fc02c813103c5 0x1edc39a877107ae 0x21fc1a586130caa)))) (q (q (q (w 0x2204323864510f2 0x16c443988830c82 0x17ac2f485531d9e 0xc4c74386970d2a) (w 0xac441a8ec91c02 0x15043b785289db3 0x1d0c3b8800d1896 0x143c5c9875f0e6a)) (q (w 0x334a287c6970d2a 0x249409240998132 0x26404980970136 0x377c43a409b8172) (w 0x26440f809b01d6 0x176c2d888830c26 0x50413789f7025e 0x3b6405c86970d2a))) (q (q (w 0x20d454f8e570c8e 0x2204322887f0562 0x2661898e010c82 0x12e42c9851d14fd) (w 0x21d43ad80eb097e 0xf5c39c89831896 0x16403688730696 0x1a5c04c81e303be)) (q (w 0xac441a8ec91d0e 0x191c43c8a9f1db2 0xc4c700864510fe 0x21cc1a58bfa8133) (w 0x23c088805900da 0x21e404c809b882a 0xc4c74386970c8e 0x2e415888351d92))))) (q (q (q (q (w 0x1a5c04d40999c02 0x2e415888351d0e 0xc4c700864710f2 0x14a61c78bba8137) (w 0x1b44398a2910ea 0x1dbe43d811100b2 0x164036852910e5 0x6940dc89f697f7)) (q (w 0x2fec0f181e10282 0x26c3b780eb10ea 0x1914320887910fe 0x20d47648e870c8e) (w 0x380405c80070562 0x266189809910f6 0x2c6204dc9770221 0x4423b7caff1b1a))) (q (q (w 0x52c004804d04e6 0x2646e081e303c2 0x26670082b1106a 0x444700827303c5) (w 0x2acc37489f697f7 0x5344fc81e10372 0x2fec6fe46e983c6 0x221420e8e0e97f7)) (q (w 0x36c075811d111e 0x33474380090c8a 0x38040f1814b0132 0x334e5fd81e1009a) (w 0x10741a5850f1151 0x260c625450f93be 0x2d643a988a31152 0x1a5c34a850f094e)))) (q (q (q (w 0x225462f88a08a1f 0x280c038850f1046 0x3a1c158869701ee 0xc042d08977019a) (w 0x4c4764812f13ee 0x1904322814b029a 0x264700826b0672 0xac402681a50b02)) (q (w 0x1ba46698115023a 0x38040f181e113f2 0x143e6fe8bfb0132 0x1c5e38b85db1a55) (w 0x1dbc38b8593143d 0x27e40f0864113ee 0x78c0a5814d0dd2 0x388409783390602))) (q (q (w 0x143c6fe89f90dd2 0x224a287c0991c02 0x1cd41ea882118be 0x1a5c34a85170ebe) (w 0xd2c4c546e99d0e 0x105437489711146 0x167c1c480090126 0x1b402c8e870636)) (q (w 0x2a7c323806100ce 0x28dc50f46e99c02 0x76c4fb85a10dd2 0x92413a86470c82) (w 0x43408783010482 0xa4c19c811d022a 0x143c7648e01025a 0x53476846e98132))))))) (q (q (q (q (q (q (w 0x7040ef85e5183a 0x1ba40978e01036e 0x262e3238d448e2f 0x28de449834b116d) (w 0x262c2da826b1d95 0x4bc38b83390536 0x26470082b10dd2 0x1914320898684d7)) (q (w 0x4541878d250c8e 0x4a414b8339023a 0xac4036826b0256 0x37f404c850f1c02) (w 0x4ac32381528133 0x5340a089f684d7 0x1a5c34a8d028a1f 0x1c5e750835e8dd3))) (q (q (w 0x14435849879432 0x2fee3208e009317 0x1fd262fc4c91d7d 0xe244e44cd39b4a) (w 0x2762681c3e7068a 0x191c70049d98d2e 0x11842f8853a9a4b 0xd2c1fa83d69a8b)) (q (w 0x334c3af87350fd6 0x26474386970fde 0x12fc44b4d8d80b2 0x209c69b8c5f0712) (w 0x363445988891146 0x2443fa80591d0e 0x43413a8241045a 0x1b4087811d022a)))) (q (q (q (w 0x19140f18d250132 0xac474983391c02 0x238c54387f89a6f 0x4743f78cd30ec6) (w 0x2fec04c8e870d2a 0x1b43fa87f11d26 0x2640f18d3704ee 0x2643fa4cd39a4a)) (q (w 0x34de34a8ea89a4b 0x363645b85551195 0x369634b8da31119 0x1fba481c6951205) (w 0x383e7498ddf823a 0x3ac754c4c90fd9 0x2e44a689bb0a26 0x14429f80090ef2))) (q (q (w 0x34ac57f81e1068a 0x1fac3f0855500da 0x383c3f883f50ff2 0x2fec74386970d2a) (w 0x334c0a6814b0262 0xfb474981151c02 0x227a75fc0990fea 0x36ec450889d04a6)) (q (w 0x3b2634b86950a2e 0x3b2e44a89cb1151 0x1d7c41187dd1059 0x280c76585171d92) (w 0xcfc27c86451576 0xf6c1af8ecf067a 0xac434b8695068a 0x45408e8bfb1d0e))))) (q (q (q (q (w 0x3346928ebf1d26 0x444358838901d6 0x7844c580090172 0x334c0a5814d00da) (w 0x2e0c4114ecb9c02 0x1c525c1c695104a 0x22a445684a912c2 0x2e0c76488ab112a)) (q (w 0x2aec19c8a0305a6 0x164c27c8e210c8a 0x28641e08a0b0322 0x1ac41c48ecb1a56) (w 0x2e408880cd01d6 0x1b40f0898b0012 0x2fec04c8e870d2e 0x3804669814d0296))) (q (q (w 0x3afc7498115023a 0x106439640999a4a 0xdc4454800d08c2 0x2fc322873d0e96) (w 0x14fc4ec877907e2 0x202c443834b1206 0x1a5445588d91146 0x1c47008e870d2e)) (q (w 0x1dc44f787f0817f 0x1a5c34a85170ebe 0x1fc41a587ea86e3 0x2fc3fc8e8706e2) (w 0x47408c8d250132 0x4c4700814d1d26 0x2fe75f8bfb19a6 0x227a1b8c5550fe1)))) (q (q (q (w 0x34dc62f80a30136 0x224445588c700c2 0x52c74388b50012 0x118a04dce01029a) (w 0x17c401c86bb014a 0x201c4478009024e 0xd3c0d8815d047a 0x17642e8865b0696)) (q (w 0x15544f788f50a7a 0x1dc43a186970d2a 0x238c3b289ff0ebe 0x1a5428b87f10ec6) (w 0x52c0988e870d2e 0x26c3f78e01029a 0x3afc669811917f6 0x3a4c08e80991a4a))) (q (q (w 0x26e7008645017e 0x1d7c3b8834b13dd 0x209c41088250a2e 0x349404c809b105e) (w 0x1a5408e81151d7e 0x3a4c5fd8e870d2e 0x3804669814d0262 0xcfc1a08b408133)) (q (w 0xc6c04c87e28137 0x2fe1f689088133 0x16642cb8051033d 0xcc619886888637) (w 0x2b221f8cc2d0ac9 0x52c004456580d2 0x12c41d089a31572 0x1444cf89ba9207)))))) (q (q (q (q (q (w 0x276657f806d16ae 0x1f8462f89030fd9 0x276452d89bb022a 0x380415886450fee) (w 0x1fac6fe8aff00da 0x240e1f683f51d26 0x383a4ecc3a114c1 0x10744e449039206)) (q (w 0x2d060358a5c93df 0x234a5c1c2df0e29 0x1cc45fdc4130742 0x1a2c34483c709f2) (w 0x1e6a669ca0b081e 0x22b42ec86131a4e 0x1a5446c8a951152 0x2640f383191d0e))) (q (q (w 0x190432286471206 0x191c1b84d259c02 0x324444f43719c02 0x231c41788bd18be) (w 0x175c6c685a306e2 0x145c3b289ff0bb2 0x103c0368cd31a4a 0x79c74386970d2a)) (q (w 0x240c2e38dfd0132 0x19043228a9f0c8e 0x1864374440f9c02 0x15642ab82df0b4e) (w 0xdc445a88c7105e 0x175c2d086891b1a 0x145c3b289ff0bb2 0x79c74386970d2a)))) (q (q (q (w 0x191432389030132 0x22521b8ce010c82 0x155e57f83a10fba 0x155c443834b1a89) (w 0x1dc44718d830caa 0x1e6c26083cb0e86 0x176434586890f2e 0x2a5445188a91a4a)) (q (w 0xcd4207837111b2 0xc6474386970d2a 0x191c48185c703ce 0x26470086410c8a) (w 0x36842e243199bfa 0x8c418c43718b32 0x15544634319822a 0x47418c440f9166))) (q (q (w 0x264095812d0416 0x3a2449c43198b8e 0xc3434545578982 0x207c2ab8d3b0b4f) (w 0x21dc30981171106 0x2534471851711ea 0x1e5c3d0879b12ae 0x21fc44085550bb2)) (q (w 0xac434b869510f2 0x2640f383131d0e 0x190432286471206 0x37f404c899b1c02) (w 0x1a5447443198632 0x240c04c81e71d0e 0x52c05d82748aaf 0x18442ab87f08b8b))))) (q (q (q (q (w 0x1fe470086470632 0x283218cce010c82 0x2640f38e870d2a 0x2cbc43c45579206) (w 0x9dc2aa85568c33 0x37f432383190c32 0x155e1898e010132 0x155c44081f51ba1)) (q (w 0xc4c320831902d2 0xc4e6fe80991c02 0xc6600183a50d61 0x22522abc0b90221) (w 0x1dc6454861999be 0x16323cdc38f0955 0x177c2cb47a1871e 0x3a4c0fe87f48fbb))) (q (q (w 0x2661898dfd0132 0x77a189c1991b91 0x38c00441918322 0x240e04c87e691d3) (w 0x28362f483dd0b2d 0xb2a54ac0870595 0xbb409689fb175e 0x317e0a98274965f)) (q (w 0x2b1a669c5b117b1 0x16f43464ac78402 0x16f431a8c8c9a4b 0x121426b8e2a9a4f) (w 0x360e4fd812e9a8b 0x374646286131181 0x37f641784d1113d 0xbb44fd81d50671)))) (q (q (q (w 0x383e2a9866c9c03 0x2a360358a8d07d5 0xce2710c61310b5 0x32d2153c2a703f2) (w 0x32522bdc57b06fa 0x155432b4cb58a3e 0x3cc6ec82ca9d0f 0x3a260a382749bb3)) (q (w 0x2be23abc3a70ead 0x321a3cccaed0f32 0x3a4e16882cd05f2 0x3afe17a821f058d) (w 0x1cb2113c2270591 0x39340044ec99962 0x3b3e31a86889d97 0x2d9252ac69514a9))) (q (q (w 0x373a5b2c6970d2a 0x3b661778195044e 0x18da76dc47b19bd 0x336e71a8ecf19b6) (w 0x39475f4edd848e 0x3afe11282c881cb 0x3b7e66d81bf1d9d 0x3b861b881bf0b31)) (q (w 0x3aea5f0c41d17c1 0x1f2438a4ee3882a 0x251c38a47c98d36 0x7e45b949478a26) (w 0x3b9e0798b269dcb 0x3b92774c3a11701 0x146c3364eeb8332 0x2a447e451b9ada)))))))) (q (q (q (q (q (q (q (w 0x97247ec28508f6 0xbdc1654d6d842e 0x1a5c3498d509ddb 0x2cee59d868a9aa3) (w 0x102a777c18d0119 0x3bc62f285eb0b76 0x3bce4448139109d 0x17a277ac2010671)) (q (w 0x4e43f84ef79ca6 0x14945f04ef98fca 0x8bc04f87c497c3 0x6046ae8928845f) (w 0x161c3c181d08f8b 0x219c29287838272 0x1643e2886d1096 0x12fc08887f30712))) (q (q (w 0x1d74127808500fe 0xc743c1475d81d6 0x21b442588670a4a 0x1f1604c87c48f07) (w 0x1fcc02c83890f06 0x2240488111097e 0x8bc09780eb0eba 0x35e2117c4470fc6)) (q (w 0x3c40d1800700a2 0x111c27c822f1c2a 0x3194583868b022a 0x19b431f863d0c82) (w 0x16842d885bb0bba 0x79c77a89bd0d12 0x3bd463e833903fe 0x2544117c33903fe)))) (q (q (q (w 0x55c0368d528ebb 0x3824778803302ea 0x147c6328007000a 0x1a042dd866d13fa) (w 0x190431f85e50bd6 0x804117857305e6 0x14a443140338eba 0x55e434886d10ce)) (q (w 0x2d2a294c1810fe5 0x319433647838d02 0x44469e83ea9697 0x31f600480f700d2) (w 0x31f400180630d61 0xf74758811098fb 0x31f663e83ad009e 0x26fa388c0990e21))) (q (q (w 0x203c10b81390152 0x1c4445d88af10ae 0x354e5fb8566937f 0x2c9c3f189bf0fcd) (w 0x12e41c481a5019a 0x110463e84b511ae 0x18fc3368641092e 0x17942d086810d0a)) (q (w 0xb4c2f583ff0806 0x3824183830505e6 0x15cc08c863d0066 0xce3ae8201045e) (w 0xc1e33689fd1de1 0x225224bc525112d 0x212a46bc887071e 0xc1a4dfc099063a))))) (q (q (q (q (w 0x80411780330f06 0x19b2019c75d0ae6 0x17942f586810a3e 0x1d7410085730066) (w 0x8be67b8033845e 0x198411783310bc9 0x96a019c0330cca 0x149409c8e791582)) (q (w 0xb22117c217063a 0x10e45fb430785e6 0xda40af8567076e 0x15042c685fd0bf2) (w 0x60411781cd0a7a 0x2ab43bb896b0a4a 0x96c3818a510e0e 0x8be18e8139042e))) (q (q (w 0x77a198c2f30d11 0x1442381c13102ee 0x2a423a8cdf1322 0x212c0c088568e0f) (w 0x1e0e35286c68ebb 0x200c35284851665 0x2402560ca0f10ca 0x2646b44bf78d4a)) (q (w 0x4e40e6870518fb 0x219445288a30302 0x1c164df88a910a6 0x26fe2d083890b15) (w 0x22d267bcd670dbd 0x355a6aec85b0272 0x355e0e881cd007a 0xcaa5bac09916e9)))) (q (q (q (w 0x8541304d6783da 0x257431789d6842b 0x35a63a5877092bb 0x22ba6b0c41d1ac1) (w 0xf5c1ea834b071e 0x2b9c466887c9af3 0x215c09c88ae9d63 0x230a778c1d11252)) (q (w 0x2f4277ac6ab0d4e 0xa8c6354bd18502 0x33ae67584a898d7 0x19e277dc14303c5) (w 0x134c19d4efd8362 0x2f1e1708bc69dff 0x1eca780c1c11b91 0xf40c54f039962))) (q (q (w 0x1354269872c8317 0x8f478186209e0b 0x3c0e1d3859e8c43 0x62e0e6818b03a1) (w 0x3bfa5b1c48116c5 0x5841f84eff89aa 0x4fe009813e87e3 0x9ee141827b0d7d)) (q (w 0xd0a071c0e30595 0x5dc6b54f07884a 0x3c2655685889ad7 0x348a785c06503c1) (w 0x52c0f14f0d8742 0x19445994f0f80d6 0x1afc78288f90f8e 0x1d7c36b832916c6)))))) (q (q (q (q (q (w 0x194647c871911f2 0x12ea788c3a116f5 0xf9a6b5c2d11ad6 0x5dc7844f138746) (w 0x183c2ca84be9e2b 0xe845bf4f178852 0x16ae36d85aa9e33 0x1b6e73381b9143d)) (q (w 0x32f2679ccf30dbd 0x154c50e4f1b9772 0x2c0c1bb85e2943b 0x3c7e06681109e3b) (w 0x161633e85850951 0x49a790c3fd1771 0x137c64c4f239dfe 0x4c44984c998682))) (q (q (w 0x3c9e1c280349e4b 0x3822794c1e71295 0xdfc2f54f2b8ada 0x30744c6437f870a) (w 0x34fe00f8d3e870b 0x1482796c09911f1 0x13241744f2f962e 0x3cce21c86249e63)) (q (w 0x19b2372c6e50d6d 0x249279ac2a90ae6 0x26455e4f378ae2 0x3ce6313868a957b) (w 0x358e4698d6307cd 0x3cee04c84c90d8d 0x14f42a083690acd 0x3cf6263867a8a7b)))) (q (q (q (w 0x2b4e04c818115a5 0x17f279fc62d14e5 0x149c799c5f91e66 0x1adc35f86e10f66) (w 0x1b860bc81cc8a4f 0x12ba7a0c5b10bd1 0xc0a257c60f011e 0x3d0e2cf8a81009a)) (q (w 0x16727a2ceff1a11 0x1a227a3c1b5037e 0x4bc7a4c247048a 0x3d3629285fc9e97) (w 0x3d3e2f48c1d1ca5 0x81a7a8c4c11665 0x10ec3114f538386 0x16ba21dc6570cb6))) (q (q (w 0x304e14686239826 0xf927aac3b70b5d 0x1ecc7994f578712 0x2d9c55f858c9eb3) (w 0x1dfc29e4f5b8a4a 0x7b45d94f5d8d7e 0x3d862ba83429ebf 0x3d8e41686131061)) (q (w 0x206a476c8ed1105 0x107452f4f658502 0x3da60c68a1e9ecf 0x1fb2623c197188d) (w 0x6dc1884f6b8f6a 0x22f27b6c2cb05a2 0x78a7b7c34b120a 0x6643f14f7180d6))))) (q (q (q (q (w 0x3dd60f187e29ee7 0x79c02c81310392 0x3dde2e987f48393 0x1fb26f3c06b1bcd) (w 0x77c3f14f79898e 0x3df623480ca9ef7 0x29da7bfc2e71041 0x37dc3f14f818696)) (q (w 0x7040dd8e669f07 0x3e1617387e09ccf 0x1fe27c3c06b03c9 0x3e2e2898f8988e6) (w 0x3e363f084d70ff5 0xfd43fa4f8f9f16 0x266c3f14f918fd6 0x3e5611187f69f27))) (q (q (w 0x229a7cbc9ab0fc5 0x11d44024f998d3a 0x1f9413f87de9f37 0x29a407f88009f3b) (w 0x29a4579880481ff 0x3e7e05487de95e7 0x1ffa7d0c4750fbd 0x1f427d1c805062e)) (q (w 0x326c2cb4fa583da 0x243e48785d89937 0x3e9e3f786ad0fd1 0x1fe24c4c1391311) (w 0xd2c4824fa98502 0x3e444804fab8272 0x349617d8d249f5b 0x23fc7c584c90fc1)))) (q (q (q (w 0xa043f248ff8fda 0x3ebe1948f8b8ff2 0x30927d8c5750bd5 0x1672612c0510b26) (w 0x3dbc45a4fb3874e 0x312c41f4f6f918e 0x20e641d8839108a 0x1d9e28a876711dd)) (q (w 0x20ee04084510141 0x2312477cf790ff5 0x34227bcc82b05ce 0x86a7dac2890676) (w 0x1ab43f7421b80fa 0x3ee616d87fa9f6f 0x1f827ddc8ef0a25 0xd942114fbd85b2))) (q (q (w 0x20ac7a088288847 0x19ec1dd8bfe9f7f 0xecc2544bff8cee 0x13145b386c70ea2) (w 0xca448c8f789f83 0x29b653688bc9f87 0x2f421cbc3b3072d 0x38a7e2c6a703da)) (q (w 0x3e92071c009044a 0x5e40e74fa58d56 0x3f1e10b8b7482f3 0x362359c6b30d99) (w 0x1fc206cc6b50da6 0x4e476b46b59266 0xa04239865a8d9b 0xd2c2a046d38d5a))))))) (q (q (q (q (q (q (w 0x3f2611182ca9daf 0x3f2e44585a31119 0x22427b2cf65105d 0x1a327e6c84f0502) (w 0x6043d04fcf89da 0x3f4e20e85fc9fa3 0x1fda7eac6ad1d69 0xfb456f4fd78c7a)) (q (w 0x17940e08a1e95bf 0x22fc26388989fb3 0x35406b86ba9fb7 0xd0c2db8c9a9fbb) (w 0x326e20a84bc8b6f 0x3f7e30882d30d11 0x207a7f0c4190e4d 0x16ec5d34fe38992))) (q (q (w 0x3f9e0b68a3c9fcb 0x3b027b7cf6f1121 0x2ed466d4fe98272 0xc146934bb585e6) (w 0x3fb605686ba9fd7 0x22f27f7c47311f5 0x3fc645788b91d0e 0x219c4358e8710dd)) (q (w 0x21bc0c088bc9fe7 0x14a629487e69feb 0x38d27fbc6a50ff1 0x1f827fcc12d0602) (w 0x23127fdc7fb16d6 0x22e27fec6a90d3e 0x39e27ffc86b0302 0x400e41390018a4a)))) (q (q (q (w 0x330a802c1ff0671 0x12144374cc38b62 0x40264708512a00f 0x3eea754cea90fc1) (w 0x1214465500b893e 0x401c401500d902e 0x403e26b882ea00f 0x232a808c475102d)) (q (w 0x3dac3fd500fa01e 0x404e23a880c9ed7 0x227280ac0df0599 0x208c450889b04a6) (w 0x38a47154253913e 0x224c7e5867ca02f 0x1ad635a87f29f97 0x127280cc3a116d1))) (q (q (w 0xfe41dc88e3087e 0x2ccc3eb8555120e 0x4b47f5449d97ee 0x406e2d8831a9fd7) (w 0x40763238feb0a5e 0x33e280fca810631 0x13b473b82cb09ca 0xfd44804cf981ce)) (q (w 0x408e4779008a043 0x40964628b311181 0x409e4388181117d 0x2cba814c6130cf1) (w 0x40944614b2f843e 0x1fd471488f4a04b 0x1edc815c7f90fe2 0x321a817c8f9205b))))) (q (q (q (q (w 0x40c619c82cb0402 0x167a819c0e5025d 0xc148025035833a 0x28d647c8a34a00b) (w 0x327a553c301154d 0x155451a4c9f860a 0x40e6121822ca06f 0x327a81dcaa70459)) (q (w 0x327e18285b90c6a 0x4ba702ce0510c5 0x15b450f503d993e 0x41060948201207f) (w 0x251a821c1bf0409 0x9c0a95045898e 0x23e43af8f8ea08f 0x243e2aa890ea093))) (q (q (w 0x3662713c5a31c4d 0x22dc45988af0c26 0x14945454d999162 0x192c239902e9517) (w 0x12ec53284bea097 0xe842cf82c314cb 0xe7c5f88c48a09b 0x1904767504f8682)) (q (w 0x7fc2d0831aa0a3 0xb4c4c983390cee 0x184c5b286e90ec2 0x2074436886f09ae) (w 0x412404c880310e2 0x70c3208e91022a 0x1914323852f0a16 0x403426b8dea8637)))) (q (q (q (w 0x1d7c7fd900920a7 0x1bec10d505591f2 0x1f4c36e85f90bee 0x1d7c148828b05d6) (w 0x184c5b28e2b0dd2 0x21b4437852509ae 0x21c44348867103a 0x45482a80991006)) (q (w 0x191c18d86411d22 0x86e28582510c8a 0x3e42145c4751021 0x200a148c3ed07d2) (w 0x11d43fe42eb88ea 0x1bee470902e8637 0x191410d86470c82 0x184c483421b9206))) (q (q (w 0x86e08c821a91c3 0x144c3af890311f1 0x1edc56f900ea0af 0x2b7e47c8b331202) (w 0x21bc40e86131a89 0x264401887110da 0x45413b90551a8b 0x86c14c829b0c8a)) (q (w 0x415603181108437 0x221282cc34b0fe1 0x222c44788070086 0x38cc23289df0696) (w 0x1d7c3e989570e86 0xf0c75c505b8a26 0x936126883a9d73 0xae241dc1c31d61)))))) (q (q (q (q (q (w 0x26415d42b98132 0xade04c82b68577 0x368a494c0991251 0x141c7054da38a12) (w 0x3ac627f8f309c17 0x327a798c0331fd5 0x22454a4c9f825a 0x24663558918952b)) (q (w 0x3972281c50316c5 0x13bc5894b638d46 0x349e0968d269627 0x3a9a04dc4410135) (w 0x2646754e5d81d2 0x3a9e19f8f3699d7 0x3f124c4c31d1311 0x26415e4f37863a))) (q (q (w 0x23ce35288f2857b 0x35e2778c0991de1 0x14043834d798a0a 0x2f4618a8bd08e0f) (w 0x1d1a679c09919e5 0x14247d544ff89fe 0x33e617e8cf88e8f 0x380a566c0991599)) (q (w 0x26475a4e038132 0x14062808f8e9d6b 0x35b2021c0990085 0xc5c48c4d6d8132) (w 0x140e35285029233 0x39d279ec69f1e79 0x18a458945078a0e 0x38061498e009627)))) (q (q (q (w 0x2f42282c50519a9 0xc743a34bd18d4e 0x33563ad904e8e8f 0x3fec5d58a0320b5) (w 0x240ce805107d6 0xcd4176812f06f2 0x9cc13882d10596 0x45432382b104a2)) (q (w 0x142c32286411d22 0x42c08780a30232 0x86c64780b90176 0xccc13282ca9ceb) (w 0x99610d810b1cea 0x1fea73acc8f2061 0x38a432a4f8f8cfa 0x5d42a987f91f57))) (q (q (w 0x1bc00b801f025e 0x39d419a82ed209a 0x14bc66a8c8f1502 0x144c3b188e30c8e) (w 0x3c413281111f1a 0x19143208e91022a 0x46428581c30436 0x3fae7c685129f8b)) (q (w 0x29fa818c04b1755 0x28a421783410b86 0x894818800900d2 0x2f3c16682d1066a) (w 0x191407881111f8a 0x323c13281c30a16 0x7c13a4fc58436 0x413669a806f1746))))) (q (q (q (q (w 0x59c2f285a11f1d 0x24097822504ea 0x70c540904d00d2 0x144c3b089930a5e) (w 0xb4c088850b1406 0x227435a888ea09b 0x17b433d861307da 0x3eac2d087fb0aa6)) (q (w 0x1d7c39a87f91f1e 0x1d844c9876311c6 0x28cc2858a030a26 0x41345e782d1044a) (w 0x39d4169833505da 0x323c13286470222 0x190474881151f8a 0x142c0e1821b0c8a))) (q (q (w 0x36f43f642658232 0x2ccc35ac7f90fee 0x3f14066850b1406 0x19143208e91022a) (w 0x99613281190a16 0x1962208c33f0821 0x1d8c47187f91c52 0x190474881151fd6)) (q (w 0x9dc08c850b0c8a 0x22132c2651467 0x1fca6dec9c11756 0x72c3fd87f50276) (w 0xb341698fcb07aa 0x245d5838900a2 0x19148248f911f1a 0x1d7c39a821b04ca)))) (q (q (q (w 0x3a447f587611326 0x45428581190c82 0x23d209dc0b90176 0x72e446888915b6) (w 0x36962eb8da51161 0xf541c485970b42 0x1fe40f381cf0396 0x1cd44ff88e30672)) (q (w 0x1d943b18ba30dea 0x3fac13a876b0ebe 0x454034801f1f22 0x5dc08c86411d22) (w 0x67452d811100b2 0x1914323852f1ade 0x86c13281c30a16 0xf7471287f68397))) (q (q (w 0x264c33e85a10b2e 0x144c129875f0ec2 0xb2c50182d31ff6 0x2403782251922) (w 0x67452d81110396 0x191429781151ade 0x191c3fd81c30436 0x142c08c8e9104ca)) (q (w 0x238c81541cb8c82 0x39d67dd8e258ec6 0x72c73a8dbd0275 0x190408c8e910c8e) (w 0x86c132850b0c8a 0x314209dc0b90176 0x28a421784430682 0x40c4004806918a3)))))))))) (q (q (q (q (q (q (w 0x1c360806e9b7b 0x4ec0888dbd000a 0x99432281cb1cea 0x190474881c30436) (w 0x4ee323850b0232 0x19047488e250a25 0x3c450186450232 0x142c08a821b0276)) (q (w 0x4ee519864704ca 0x2c320e5ce2911e5 0x86e40888c31ba2 0x1cd44ff8da5039d) (w 0x1dac3af87650dea 0x240348f910a2e 0x1684138811100b2 0x3b3c323819d0402))) (q (q (w 0x87c1128bb5190e 0x30ec1658177036a 0x3a440f3813b05e6 0x2ed2132c50b0232) (w 0xbcc5978ecf037e 0x225c5b1889a91e7 0x27bc3f64a338ff2 0x2cbe7548b3293df)) (q (w 0x167c1a2838913dd 0x1fdc00482c50052 0x8140b1816b04ea 0x14bc066850b1d22) (w 0xf0c31984f8840b 0x334c09785970d12 0x14bc10282010b62 0x4344798ed90c8e)))) (q (q (q (w 0x42c07880ed01d2 0xbcc28581c304ca 0x4ec7308119022a 0x132435a42058c82) (w 0x33459787ed0fc2 0x3a446aa8e15059a 0xa5c149829b1d9e 0x142c08a8119040a)) (q (w 0x3b7a102c13b05e6 0xf1c58142659a0a 0x1a2422684f9067a 0x400c414429b8d1a) (w 0x400444c46b5905a 0x1ad42648897113a 0x2645b38abf0d6b 0xa6c2d090571c0a))) (q (q (w 0x70c13286470a16 0x1a3426090568537 0x159405c8c5e91e7 0x12e45538c53085e) (w 0x16ec1a190570982 0xa6c272812f11e6 0x99480286470402 0x46474881150386)) (q (w 0x81409d83390a16 0x130431b868a84cb 0x2645978b3309ca 0x407468288f38fce) (w 0x4ec0e1833904ca 0x4647488115040a 0x240c59742658a16 0x25142e08c2693df))))) (q (q (q (q (w 0x1f9c04c89011f22 0x27bc82b84c10972 0x255c3e98042928b 0x38145b2875f0e86) (w 0x21b4437880310c6 0x3a4404c886910ce 0x168435a40438a16 0x381455f83ed0bd2)) (q (w 0x10c5998b671202 0x191c2858e9104a2 0x2a9e05184628d6b 0xd0c213822d04ea) (w 0x10542f581670aea 0x260c1f68cd70972 0x2ccc3eb89010982 0xcd435a87e70132))) (q (q (w 0x9941808305128a 0x45428581191d22 0xc04097813b040a 0x99609d8265060a) (w 0x3eb22bac0991665 0x15d426084bb0742 0x40743f38099165e 0x4ba2bac13b0386)) (q (w 0xccc47949459a4e 0x4ec2ba82650526 0x4647488115040a 0x3a2400442658a16) (w 0x15d607780eb045a 0xa42479c12b13de 0x191c13a8153004e 0x240407584c12076)))) (q (q (q (w 0x23cc4818b2f1666 0x454102813b0386 0x42c28581191d22 0x231a148c265021a) (w 0x3fbc7f88e790a4a 0x1f9c3f886110b42 0x2afc323868b0d1a 0x1f5c5b384c111c6)) (q (w 0x81409d89031666 0x9dc28581191d22 0xa4c81e82910666 0xa4609d8291052e) (w 0x4ac10085750d69 0x9940858119022a 0x81409d8291203a 0xa6c76945758386))) (q (q (w 0x3a4408a812f0602 0x70c80e850b0232 0x4ec1489005040a 0x335c757429b8aea) (w 0x314a35ac98d0d16 0x2435a86330aca 0x2ccc260868b19ae 0x4bc18087e70132)) (q (w 0x3a4414d80ef01d6 0x4074132850b0232 0xa4480282050386 0x2512102c5750276) (w 0x81414b82930666 0x9d209dc13b0522 0x190409d42058262 0x168c452413b8c8a)))))) (q (q (q (q (q (w 0x225446b8bba84cb 0x1c8184291910e 0x1d4452885828537 0x160e14b8e608aeb) (w 0x1f7a09dc13b1bbd 0x1632319c7f908f6 0x2ed42c148f38bea 0x3b3c61d8d550372)) (q (w 0x328446e458385e6 0x2cac55186370a42 0x99c16448dd89c2 0x27be04c8bcc928b) (w 0x2d9643184d11039 0x21bc20e89ef05d1 0x9d24f7c89f1bfa 0x232a135c24104d6))) (q (q (w 0x36324f7c82f13de 0x1f225daca351662 0x22ac45488ad1406 0x337c1a58896984f) (w 0x168c5b14c5f88ca 0x3a3c46c8a349b1b 0x36f60e083709b4b 0x225a6fec47b101d)) (q (w 0x1f8a702c82701a6 0x239c47a4e2583f2 0x43c13a48e796c6 0x77c0d28e29857e) (w 0x1f8c0a089f91d36 0x4ec71283390252 0x28ec47a4e75852e 0x20fc41986130b46)))) (q (q (q (w 0x210c42388411092 0x4ec7124833908a 0x66408a830e9477 0x4ac3f1814103be) (w 0xc3e14b83390252 0xc3a744c1411361 0xc3e51d8e750276 0x44251dc26d058d)) (q (w 0x75c52d8275058a 0x28ea73ac1d5032e 0x7940a58eab0216 0xcdc73a8ebf1b82) (w 0x10e02188649477 0x45412880991476 0x464748902f0232 0x19c64282c69477))) (q (q (w 0x6340f08061021a 0x40bc04c80429ceb 0x28ec769812f1cea 0x4ec3f1830f04a2) (w 0x10e08c8e91022a 0x239e2d1861311cd 0x22a445388a51146 0x296c4d44a3b915a)) (q (w 0x1f9c70a819703ae 0x79c51d904b0132 0x3cc6014a3b9d22 0x27ec1658275032e) (w 0x7d40978c871c02 0x27ee3f187e70672 0x229445187971b19 0x412c47c88ad114e))))) (q (q (q (w 0xc3c51d89fb0132 0x1f8c19c81e70086 0x4ba4fdc7f90276 0x9dc8258d451cea) (w 0x1f9c0738dcc9477 0x3a4451d902f0132 0x28ee14c83370526 0x2194106818d0591)) (q (w 0x2364292809914aa 0x229445186131662 0x4bc45688a9114e 0x3a4414982771476) (w 0x63470a4a3b8532 0x21bc796902c94ab 0x3a4451d812f14aa 0x10c4fd82930532))) (q (w 0x191c09d87e3061e 0x27ee0cc8d828087 0x22a445388e11145 0x3a44481904b115a) (w 0x295623988649477 0x22544328dd51049 0x300e82588ad1152 0x28ee4818a3b023e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1012735900909727103666564030482),(25,139104932995265),(33,343045836833112709596128305536200495595614),(42,97317249196170),(57,7160007531152248088733600763568157),(70,103366643761299),(74,47189460052425859839010432891090083866),(76,516155),(77,1080987619922960590),(95,1058466873409658961),(97,31073828172354534151408020882800689166),(108,2139948428184489377798),(110,86322065850502),(113,6936818045460960854150),(114,6899906541816393212043),(126,309514329740854961845161033757),(127,1116992773347090489),(147,222104838832168),(153,31131758528153741401669642),(157,869295341987151919),(159,10847144907794660253719),(168,100067437764751),(171,4908922549543368046539117016072206),(173,891425031574052344718489616454),(183,109963579162761),(188,91276187042908412123127822),(194,13355924648406880313355),(195,17531121683048928624328710),(196,32038452901873012317683722),(197,6126025544605040431963892701560870),(200,1058442681200779430),(215,1058448728716075162),(222,1085481323207401670),(228,3288653839),(229,623994924276467310298747502648),(236,34760196392146837256249370),(249,4132304886632685076520),(258,828762948696719399),(259,131954281685166),(260,8634112159971199967296),(266,93694038682141518159069203),(269,7626810007715158032248881940398136),(270,34456525915544702910005266),(275,1094478076094898346),(279,2434173912501107104681488659439663),(285,114852675792881974466011165),(293,1135041812513849533),(294,134700644655253),(297,480520577804869152488502464714038332555327),(306,8634085101539662078048),(309,57128534202868602909147270),(317,1842038771873669164),(323,11806492703664504217625),(325,1080947480969617497),(328,4543799555339025543996187421114382),(333,8929210522808490254475),(338,106115288629401),(339,1121502422705234089),(346,7505387856700126030729720984199195),(347,1414163272303001642),(348,1414163272303001626),(349,1414163272302936090),(350,4722789853673566847002),(372,104575551798932480008347677),(373,837753100084912186),(383,106115557032093),(385,986402131404865678),(387,1139516821147631786),(391,9298028308494352908382),(393,1058449279075877039),(396,1058472370161959051),(397,702645111263797276),(408,1139544861982597307),(413,222656742391880),(424,846849518089057878094476066888),(440,9298240006267967209642),(444,69520577260741613749321862),(447,132504641470601),(450,9335137998564434337968),(453,27506161805062804009533446),(459,32039633637626512138633243),(460,55497418992198156086805039802011418694),(478,4694874476548903830025081086564994970336821300),(504,36271648864101102483046444),(509,3542153209056389070920),(518,8855378519866314449039),(519,9150675058121249792105),(520,123159598211278),(523,3357681261970483920902),(527,123709622419609),(529,6937420966373282454330931235397705),(541,7627107077052457967525339045756980),(542,1058448728715903115),(554,36574286205933820859310130),(559,1860050425496748082),(583,132502963167313),(584,9187577554574884929689),(586,136354476007629),(587,8486484121854260568154),(588,136354476007576),(590,21270163250965454835942610633312895038),(599,9003105606939358675099),(621,37480131907821365445066780),(626,1139531116543705242),(629,121510733349021),(634,139103053611165),(635,1139540462862213293),(637,1135028616763613340),(639,38689869415704834284912662),(640,12987642871347533578337),(641,1585333595798102089),(642,4243192539750364233750),(643,12765628834750780792858),(647,74962293209700666021634215),(650,1585329197751697487),(652,2596457948433337581045924982292509),(653,75264561540101164989128888),(659,61479310120983581885907971940762877992),(660,128655343083563),(661,76171292834334579537576138),(670,891425031574052344718489354278),(674,8892380109248801398926),(675,128106460790951),(678,133056142303399),(683,100615649910926),(686,13208413748962376736809),(687,680124364347875382),(688,103916399558813),(690,132505044328583),(695,1121524415823773900),(698,69288605738238080202272175032671887442),(701,8855486620551492485288),(703,1117024664621293736),(705,5132063721132004198084110382956698),(706,517286689427102108695301729244003095109658),(723,626471412470831097305934168220),(724,111225787599529900205940815),(725,33853944816841031007174696),(726,61147003124512628533347499552801423432),(731,9335110971468507898056),(735,1139531665762648237),(738,828762948696924295),(743,2596448044912654372142095438168120),(755,1085495067505197165),(778,623991297499098549949783703596),(780,103371422700243763445039126),(784,297140974715081595626671513649),(785,37480832969660159670714408),(793,16644243545),(794,9150688575525389566132),(797,136355885326525),(808,174245343505366383425907045336826421542952),(820,76473745654662473696542925),(844,233105055793214),(855,213856219643910),(856,1035941727305842822),(857,148985033605126),(858,626472622208528145703354466485),(859,213308745809960),(860,213310893555784),(861,222652312666118),(862,224851335921670),(863,224853617901608),(864,8634008574435555172495),(865,3449143),(866,316946806048744554688426737712),(867,4722803383716721328190),(868,3547451),(869,40213812257534393097408327299344236566),(870,13208337187767436369967),(871,3099395317540793450536),(872,3186967),(873,13872496536165609381943),(874,3514653),(875,11806479223652350410805),(876,316950433268988321034756644893),(877,623997044324487282614945054891),(878,220455571390504),(879,237503102304318),(880,91276187042908412123127846),(881,1747432393037717551),(882,162181455118376),(883,164380478373928),(884,37783211944479808920453149),(885,120409074057386),(886,38688024574640084908064782),(889,38689094494803009225408526),(890,3547439),(891,103916265373864),(892,309521584070576447955929595929),(893,41875712504042078660222883543816847422),(894,15235178663),(895,207996898847108949220239237138),(896,8486186851289478258712),(897,96768767647783),(898,40213893525861084426401216250113294383),(899,34760196396652087292125209),(901,3547447),(902,316932297389292601654705995802),(903,3416379),(904,32644945066126123295170586),(905,2842939),(906,14020088512500852293692),(907,579425459663898580501503492230),(913,3547457),(914,3187015),(915,3099395317538511470598),(916,218258695880776),(917,3514715),(918,224306009833544),(919,3318099),(920,130307833077937),(921,921139219441970303187357958226),(922,3383631),(925,3481935),(926,3514703),(927,132505110650929),(928,11806479192865622130736),(929,3383639),(931,38689869460746877066993711),(933,3514711),(935,2842945),(936,3416411),(939,1058466323049701515),(941,1085496717980950733),(942,8633913996085943459883),(947,4169450606599229636687),(948,193522167455824),(950,111228887008355488753393767),(951,8892366585255309992070),(952,103372086810108639601950742),(953,35063091988392191936053318),(954,3449191),(955,3481959),(957,33853797224871843798024232),(960,3383659),(961,4464548966684787605566),(963,264948790558054204299589271594),(968,200666509836360),(970,7674777889749484298379),(972,37783101309053563100954672),(973,104576031423285595711594522),(974,139102985822269),(975,8670987647470515396778),(976,13355924648408021327914),(977,1117015859333111863),(978,932341339932188806),(979,35063092006408789468790858),(986,563003285842886718),(989,116009685147786),(990,123709890977992),(993,222659225526348),(994,32644945066125572801159182),(996,37783396492988639789695036),(997,38690238436163497690366014),(1000,4722789856972907184176),(1001,3383667),(1002,15200693646216236204092),(1003,230906032537662),(1004,114363102478482),(1005,38689869442725882091921470),(1006,8892389113699277291697),(1049,2810231495336859317013295766543541774999535662),(1050,105565599940671),(1051,105565331505215),(1052,846824135369770964982606528558),(1053,131954280636463),(1126,105564794134577),(1127,12322934004627232383050),(1128,14832836817),(1129,113813011112078),(1130,109412615340170),(1131,8265123242997524987979),(1132,9150621011627119288416),(1133,9150621011629736509529),(1134,5132063721132225748185072384049332),(1135,9150666047626010296409),(1136,309521584070648511599563440190),(1137,3449209),(1138,3088705),(1139,309521584070648513799190675504),(1140,842259452384067718),(1141,3383599),(1142,76170370280882236046180414),(1143,138553095626845),(1144,316949224343182218854402818104),(1145,109412029908191688335450154),(1146,13872496542763753201752),(1147,83022926962826),(1148,227057741840446),(1149,38690090862203211029659704),(1150,38690090808142421100380185),(1151,74961444299155063320592446),(1152,4722803383716452892734),(1153,1523775),(1154,316947410622438425180156444710),(1155,36574286196931022201487422),(1156,1058466873409667279),(1157,119311240405195),(1158,977397681265098894),(1159,316949224232528776009104212016),(1160,1058448728514674830),(1161,37480722275684918531293224),(1162,91277699689437103546294314),(1163,102814672461867),(1164,1441214007528063023),(1165,8855419025868775497821),(1166,235304079048766),(1167,8855139778499468304443),(1168,114363101986887),(1169,8486322025257252274310),(1170,1085495068646342832),(1171,105565600006207),(1172,11142315338119512449038),(1173,1585337445699559504),(1174,911162559004888571988586995760),(1175,1094477525801844870),(1176,11437526296992653131814),(1177,12322906983029065515087),(1178,227808473316528056540720521230),(1179,139104596893867),(1180,8154325639884241059904),(1181,1139543212648366288),(1182,7490080713748104462364),(1183,7626978365443625745080110658600985),(1184,1139543212648317130),(1185,851266649557827642),(1186,846779546699489450),(1187,2596457950851484390714305753579580),(1188,864791193610469439),(1189,11806492703664571375664),(1190,3514721),(1191,2892097),(1192,139101174472872),(1193,37783211921949166332772408),(1194,76473561110659443088392348),(1195,3383643),(1196,2892123),(1197,1008911882130563130),(1198,1103505066894467201),(1199,1008926176184377434),(1200,3121499),(1201,1013426478418354380),(1202,1013431426891784399),(1203,139103322218696),(1204,1094495120135372934),(1205,3481903),(1206,113809252540550),(1207,20771479611372406942638275606601916430),(1208,1008884938055467054),(1209,1013426478418354376),(1210,120406926311558),(1211,14698111110),(1212,3383607),(1213,36574286084320138648584248),(1214,28714386540302495658483734),(1215,614064202171868113228238471190),(1216,12654745688531666354198),(1217,3449175),(1218,3088727),(1219,579425459663898567307363958918),(1220,38689426680315922522431502),(1221,8486434613047034208390),(1222,139103053766856),(1223,1117015865104736310),(1224,2892119),(1225,3416445),(1226,9150593972441799458873),(1227,869293696008708268),(1228,7121294495597676847276),(1229,106114953126063),(1230,113811266068650),(1231,824254950485975182),(1232,990912328437547147),(1233,120960977100942),(1234,1139516821147631770),(1235,240188780772721979184090939440),(1236,120409073827982),(1237,842269349062525062),(1238,102814740201606),(1239,12550627462),(1240,1058448728581857446),(1241,96217603424395),(1242,102816082477195),(1243,864771402401169472),(1244,1008911881861857343),(1245,113811198787734),(1246,1085473625686343855),(1247,1630433370859986986),(1248,986402131471908998),(1249,120406926246022),(1250,1585337444088905808),(1251,2892111),(1252,3357703783267290365978),(1253,4243165518152600174618),(1254,76473745672688418151997656),(1255,9298172437973059895374),(1256,136352327802993),(1257,136354475286653),(1258,136355549806721),(1259,136354475802753),(1260,542280306608377477140784988298),(1261,1040432130981970062),(1262,623996742093032377856596467912),(1263,1089997568291422291),(1264,1134992872366907451),(1265,4612109392530649776157),(1266,8486340029205837258813),(1267,8929061886975671803965),(1268,842269348726947979),(1269,1089990969476669504),(1270,9297942725251046023214),(1271,5111781304273026555875685932359774),(1272,8634085096041432768608),(1273,102816149790859),(1274,932347939015483531),(1275,9150670557827942449320),(1276,869295345141883022),(1277,71031513187845663278596264),(1278,132505715417264),(1279,3481969),(1280,1117015864567865390),(1281,1135030266030686301),(1282,8892371093803075444872),(1283,129206173802669),(1284,1135039063399211180),(1285,131956429463761),(1286,72846488553454369823391887),(1287,1835103),(1288,1040445877024571527),(1289,1116994424628682904),(1290,8929070911221921120426),(1291,3449203),(1292,8634058125027579388042),(1293,8634058125027579117706),(1294,132502963200105),(1295,9298244509318241452204),(1296,76171219020309195453202601),(1297,623996742093032377856596476104),(1298,623996742093032377854448730280),(1299,623996742093032377855052742828),(1300,8634062630277010899082),(1301,846779546565034131),(1302,864792845160399020),(1303,113809252540554),(1304,8486484158686758821927),(1305,911198831170329092483483123760),(1306,38690090808160015501213752),(1307,1135033563760001095),(1308,102816753819802),(1309,2810231495336859307107963687029235593608372318),(1310,98967926169768),(1311,316932297389292601654840262682),(1312,284754923422195783419971215386),(1313,101716906614956),(1314,8633918497494601515146),(1315,828762947891413043),(1316,132506252378321),(1317,1918659564040838266886),(1318,32340684347767820887670790),(1319,13872496542762679066649),(1320,3416435),(1321,13688060629973029552184),(1322,1008908579233275962),(1323,120410416021643),(1324,100615448510598),(1325,12282159242),(1326,936862532081139847),(1327,13651153631026661179442),(1328,8633913992245169733770),(1329,1630433364417462346),(1330,76170591763467142023053466),(1331,4611978784841981575194),(1332,1116976274834137143),(1333,76171218835662161023672476),(1334,9150639005139001606187),(1335,120960977617083),(1336,1089975025887764626),(1337,132505379938511),(1338,10334953487),(1339,13208332681418425950255),(1340,129207784136843),(1341,123158255108120),(1342,1058466322848465038),(1343,8892393616199191724208),(1344,129207784038539),(1345,37783396492989187330867255),(1346,96718788480624496822640688),(1347,113643749955255696299327544),(1348,1139543212648317098),(1349,7505387898412236316570225952514151),(1350,932356185352691847),(1351,1058448728581857422),(1352,1139514622124327080),(1353,1139544862318485724),(1354,103366643605651),(1355,1035925232752582790),(1356,96217066496138),(1357,2040035),(1358,16242204855),(1359,1859767),(1360,1139531116342493384),(1361,1117027414004408500),(1362,28714386562823242708623382),(1363,1540314091997560914),(1364,139100838338653),(1365,990912328639144083),(1366,3481963),(1367,139104060407989),(1368,130303873360014),(1369,103915594293390),(1370,96218677321870),(1371,136355885252787),(1372,8633913992245169840270),(1373,9335169527061367455956),(1374,11585073225236054728730),(1375,3416427),(1376,67706708771828323725066298),(1377,139104060145781),(1378,134706416476306),(1379,1085473625686335657),(1380,1085481323139809415),(1381,1103514961828012178),(1382,63145348290971402350547985950191345693),(1383,10268893322),(1384,13355960682153647882282),(1385,38689574254271261716135983),(1386,1135026963334570077),(1387,13892706350),(1388,1843224),(1389,9298248997517256466510),(1390,1085491220020134095),(1391,343045836812671820089852416692397365772344),(1392,1785951),(1393,1139544860908855483),(1394,13872496536165475090457),(1395,131945757810735),(1396,131953072807985),(1397,36574175471426183677476889),(1398,14020088508102268911676),(1399,102816283836459),(1400,1139540462862172328),(1401,1116998270905163831),(1402,113810661916807),(1403,986404330495197326),(1404,13577366650333239574576),(1405,7084252354570109820987),(1406,121510599155912),(1407,114363102478511),(1408,1080969475833340072),(1409,9150670557827942711496),(1410,7084401006900703273116),(1411,136904298930380),(1412,121510599188622),(1413,7084387452663326171179),(1414,13872528070710124806169),(1415,1058442130840731787),(1416,1914089222441615402),(1417,76473524289237686672859340),(1418,9335151511563212128460),(1419,123709286916303),(1420,113813011087535),(1421,1094477526070542490),(1422,1687647),(1423,139104060383445),(1424,4243165518151660650518),(1425,13577312604388663763017),(1426,1139539913039519898),(1427,792729753094414482),(1428,1058466322915647686),(1429,1139544861244612796),(1430,120410617782426),(1431,65892213129662372327915582),(1432,37783396492988639521259576),(1433,4722803383716721393726),(1434,38689094629935189986885658),(1435,38689574245281106435366974),(1436,4612122917624525439038),(1437,139104597278893),(1438,8634067138824709456076),(1439,11806479192865823457309),(1440,936862533691826311),(1441,9298244509318241820880),(1442,120409141239986),(1443,96718788228421268221132829),(1444,13873055053439984148568),(1445,9187577554573475643545),(1446,13356005721448725102666),(1447,1121528813870252208),(1448,4722803380417381056534),(1449,134702725243050),(1450,12765709902292852490266),(1451,114363102093451),(1452,38689205310399632647012378),(1453,1139539913509396685),(1454,1139539913509298381),(1455,136902151184556),(1456,38689205319406831901589533),(1457,13577348635934797389872),(1458,8043618171438351753274),(1459,228707009282110),(1460,8670987639222433071242),(1461,38690238350587407786033181),(1462,57128644842754463595454510),(1463,1085489020191482032),(1464,113813011087499),(1465,1040428282691272873),(1466,4722789854223926706202),(1467,38689094494807957900247062),(1468,38690090763106424826773529),(1469,114363102478471),(1470,63145794036037720617211347521329856569),(1471,1085491219147604103),(1472,1035942277397692616),(1473,114852565094406981989916701),(1474,13208413754460270772294),(1475,38689205319407381657567254),(1476,101716839465128),(1477,936862535235461255),(1478,76473745663681217957617864),(1479,1058472370229600461),(1480,8671005666267071373512),(1481,38689205310397982842601494),(1482,1139544312226996437),(1483,8707921672962785788108),(1484,1139544861982859477),(1485,1139544312227045589),(1486,8670983144970466771151),(1487,1139544861982859464),(1488,36573880323514957748928556),(1489,851278747542053002),(1490,98416425255046),(1491,1121528814205984976),(1492,36574286084320138648584217),(1493,73148092670419289255329931),(1494,129204361674891),(1495,1053937981860438171),(1496,1053958323832209555),(1497,563001634830377008),(1498,343045836589446461627332180606259596607544),(1499,38690090862203210626949145),(1500,1035948324778795213),(1501,34760417753075722844979214),(1502,76473708761179823231574216),(1503,34760417753075722844979226),(1504,8634058125577939419334),(1505,9298244509316563935374),(1506,103366643826845),(1507,1842040971433844776),(1508,12416393279),(1509,316950432973840415854866948125),(1510,190773858123838),(1511,1053937981860438159),(1512,544987236320862256),(1513,601701730873113600380110192774),(1514,596758433233301074223645048888),(1515,981886983818403975),(1516,1139540462862344379),(1517,626470506182420868841535439022),(1518,1094495120135938191),(1519,76473745650166570851860680),(1520,34760565385583354886971471),(1521,8486439136441965019275),(1522,579425459663903088503338655944),(1523,70730646931628794983317704),(1524,113811735634063),(1525,129207784521837),(1526,9150670554525783621741),(1527,1139544860908806301),(1528,9298240006267967611082),(1529,76171182131347190535807180),(1530,1540284404378034201),(1531,4464548966684519170110),(1532,198463056855046),(1533,594282251514012639668725186702),(1534,76473450479738995181469900),(1535,63140926257732844179407098236942032968),(1536,34760602292582301121052751),(1537,2810223328227543366685480040196194961105600574),(1538,15237474527328661553231),(1539,534850550051423518200377278598),(1540,9335174027361318961352),(1541,1139543212648267957),(1542,1062978719844114637),(1543,7627077366491404415415201427030088),(1544,1008927826593300680),(1545,2515318406196258876322979955245100),(1546,9335169527061367455961),(1547,9150670557827942645841),(1548,32038674276311596202786826),(1549,132506990485703),(1550,132506990485680),(1551,106115557187752),(1552,1094478076094660755),(1553,12322848430735546228806),(1554,130305953980587),(1555,41875712504037242514240564064210632764),(1556,846779546028163211),(1557,1630361895557636173),(1558,198465338834984),(1559,14056995498251604688984),(1560,316950433269001833483577524284),(1561,1058466873409224843),(1562,1058466873409495179),(1563,7600842269375960531078),(1564,76473192009122789901680778),(1565,1139516821147566234),(1566,132506990739537),(1567,73146911988722182323912850),(1568,8929066404872709161106),(1569,1139543212648243401),(1570,15200693613227263066160),(1571,846779546028187787),(1572,1089992070801293514),(1573,12618090917005437370447),(1574,1058452027854921882),(1575,9298244509318174605513),(1576,73148646149313139567640714),(1577,73148646153823889913397452),(1578,626470808782878213465190285513),(1579,1139514622124392616),(1580,53174251825758666165099982740552925240),(1581,139100906021032),(1582,316950432973853928304224698428),(1583,846820508149126330986011418646),(1584,1139544862318362829),(1585,1085496717980852429),(1586,136903761952921),(1587,8892389116998885998797),(1588,1139539913106604205),(1589,136901614207129),(1590,96718788498638895332155448),(1591,1441220604597854256),(1592,1139539913106481325),(1593,1139547609687875765),(1594,986391133134340230),(1595,38689906390261073732845630),(1596,6936818045460759527558),(1597,1139540462862180509),(1598,11437499272096421175334),(1599,864788446912536744),(1600,9335137998015416770772),(1601,15237573616967099367498),(1602,842273747645841542),(1603,842273747646120104),(1604,130306826453197),(1605,1094478076094898330),(1606,1139544862318100653),(1607,1085473625619234989),(1608,76171255940846431783051471),(1609,8929282598548832723151),(1610,1035947225267167434),(1611,1058466323519676623),(1612,1089994819580321997),(1613,990912328102002771),(1614,1139547611365736648),(1615,9335169527061300125869),(1616,1103511116020621519),(1617,1089992070801252557),(1618,1121523865061097589),(1619,69521204522110359302250644),(1620,936862535503929483),(1621,9335169526511544565977),(1622,1040445877025063113),(1623,8265136760399987286172),(1624,1842034374364004401),(1625,767558189680284468151704805398),(1626,1035951623917658314),(1627,1058460275534053515),(1628,1094495119531794579),(1629,1085495067505434827),(1630,76171514199766512648708300),(1631,1139543212648243404),(1632,9298244509318241714379),(1633,9335137998015349399721),(1634,1094477525197996179),(1635,14757656497436332810258),(1636,1630397080533745738),(1637,205064556347464),(1638,73148867532767723163099338),(1639,990912328840200339),(1640,2596433175123781686979756030353430),(1641,9335137998014611202235),(1642,9298249013467222335693),(1643,9335169527061703000269),(1644,130306356682952),(1645,626472622208523650349258932396),(1646,936862535436583047),(1647,1540294300586934294),(1648,1540294300586934342),(1649,111225898316026437949849648),(1650,309521584070535900716010537016),(1651,8965964399367460831366),(1652,3394610782213591580694),(1653,232760536037143348928926007322),(1654,9335137988668561154249),(1655,289703359439220281805547921426),(1656,2974031),(1657,4722789854223926640666),(1658,8892375600151817486536),(1659,38689094494803559316799526),(1660,1139543761330069661),(1661,205060126621702),(1662,9335137992516986142927),(1663,37782916796574629567627293),(1664,1085497266528559277),(1665,515045625596326953935000191002),(1666,131953543487662),(1667,13429788193594314203180),(1668,1819489987075645487),(1669,120410617757883),(1670,102816485294234),(1671,1139540463198052540),(1672,1049465718582927530),(1673,1058449279075868826),(1674,119861331779730),(1675,1085463729074946190),(1676,120406792102030),(1677,1040440927142142094),(1678,1139544860908757171),(1679,1040430481714544807),(1680,896312544523829383),(1681,120960977551507),(1682,1139543211641364653),(1683,9335169527061702738093),(1684,120411087610010),(1685,114363102445743),(1686,74962403881183749829214386),(1687,316941969976585272188461531210),(1688,316941969976580766939164000285),(1689,1094478076094881962),(1690,8670987648019868237962),(1691,31133418919787753877528598),(1692,109413622153383),(1693,139102986313901),(1694,896316391606640786),(1695,1049465169229701263),(1696,136355885244596),(1697,1139531116342476954),(1698,5111781311526581473576653576200248),(1699,896344759033901351275193958474),(1700,9298023808193931870364),(1701,9298023808193931911324),(1702,284754923422195782868470538262),(1703,6899906535768877908119),(1704,28714386544808844065030166),(1705,36271907132035531643879464),(1706,130304208887976),(1707,50179614501320403205255507223513284614),(1708,8929066404873044705419),(1709,8892339547163059257496),(1710,9150620988537844391975),(1711,62478746408992874280828898642691358776),(1712,13651113095329869160503),(1713,8855446083207043825806),(1714,1878064824006098994),(1715,96718788444595699803717679),(1716,129666223386726824151810070),(1717,896335087443210298913547182178),(1718,11437499272096421175318),(1719,76171182131347188388020378),(1720,65288783458239153595138196),(1721,113643749973274493660758072),(1722,1135009371148263485),(1723,11142617080943813640206),(1724,100953940049925979601756174),(1725,120410684416142),(1726,139102919409821),(1727,100065759912075),(1728,100615649869962),(1730,133055739748498),(1731,8486511180284925698087),(1732,84122774159498),(1733,9335146996416699236506),(1735,127007553347719),(1736,9335092956520846581959),(1737,1053963823470960778),(1738,8634058074443668545626),(1739,128108541304966),(1740,63143441566239147381290725659529494588),(1741,126458401448070),(1742,13651113095330943262770),(1743,1121528814205796553),(1744,129207784546474),(1745,1504258905759932430),(1746,337598327834085895767021374286562809331768),(1747,569514685130430389350961315975),(1748,12215238719),(1749,8264843975289668640829),(1750,1058469622188712090),(1751,11677458487),(1752,106390195055573523063570461),(1753,1085496717980573866),(1754,623989789920938291659305222299),(1755,12322934001327489499150),(1756,4612109392530448465962),(1757,29319808793404828972982298),(1758,76171182140359338062487722),(1759,38689869415704834284912666),(1760,11745247375),(1761,842272098110234792),(1762,6936818041062713081990),(1763,103366643761291),(1764,846779546095444138),(1765,846779546095444141),(1767,9335169527061300076717),(1768,9298249016208954138736),(1769,102814606057614),(1771,1035941725024346255),(1772,986399381686542483),(1773,1035933472713662528),(1774,8670951612624236003466),(1775,1581152),(1776,102816753819818),(1777,1053944579802652841),(1778,76473487157030168680571050),(1779,1040445325188653191),(1780,102815948431406),(1781,9150287705671201398812),(1782,6862977020473640075402),(1783,11677474879),(1784,9150566928848098377817),(1785,9335169526511208620205),(1786,1139539913509036205),(1787,842269349196808334),(1788,6899893027718841974926),(1789,12886392895),(1790,1053925883809448025),(1791,833262149740863630),(1792,7121285486199667286183),(1793,10402971711),(1794,8486484144393913065499),(1795,1008891537675518010),(1796,1139543212648366256),(1797,12322906976431257542726),(1798,96217603424391),(1799,1121530462130864233),(1800,12886327359),(1801,12885418031),(1802,120409141239978),(1803,842274846687953050),(1804,73146948904731627220058258),(1805,7600864798369482096774),(1806,128648968003659),(1807,981884786002575423),(1808,9150404784419448447030),(1809,1008906383766847551),(1810,106114751733806),(1811,73148645725928042867335277),(1812,57128644887837744104259727),(1813,36574286124867380446748728),(1814,73146911988722732079726738),(1815,1139547611231781052),(1816,8486321992267675230262),(1817,3579082729849386164246),(1818,9335151511563211866284),(1819,626471413208682846405227020459),(1820,833262699832221838),(1821,71032730812578761746538634),(1822,1058470170803527855),(1823,74962403921718345498804402),(1824,74962330094208553697329318),(1825,38689205292379185615396889),(1826,981890284097585215),(1827,1135012671428460607),(1828,12885418039),(1829,623994626140594960057253593254),(1830,96768768532615),(1831,1085466478122492072),(1832,132503232192687),(1833,1139540462124204220),(1834,130304678682797),(1835,1085496717980590253),(1836,1085497268139139241),(1837,70729023428980979902275750),(1838,842273747377643667),(1839,111225640025577860217970735),(1840,1139516821147680944),(1841,9298244509318174744777),(1842,9187564045973885362352),(1843,1121528813870096557),(1844,38689574240771459292577806),(1845,1139547610761617589),(1846,9335174003719671251113),(1847,1085491220020134100),(1848,1139544862318485692),(1849,9335151512112900833489),(1851,990912328639144093),(1852,13355929156955920621615),(1853,1040427732398391434),(1854,1058466322915647630),(1855,990912328101871750),(1856,138555109933185),(1857,1116994972370542650),(1858,1116992773347287094),(1859,113643749955257346237980728),(1860,8670811988390934077609),(1861,74962293182682366792278184),(1862,891813343278465159),(1863,123155503849561),(1864,136354475475033),(1865,6899906535768945041562),(1866,927825092632322126),(1867,1053965468308422745),(1868,1139516820946280621),(1869,96768768655499),(1870,864791740279365696),(1871,128104850071694),(1872,8634058125027780444298),(1873,9298280541963685331113),(1874,6899884020519520125071),(1875,1121528813467541680),(1876,119857237205085),(1877,102814404690054),(1878,6936818041062713122950),(1879,1139545409590984885),(1880,12765583798204147130397),(1881,1121528814205788361),(1882,4722789856972705759261),(1883,1080994218401956011),(1884,128657693171867),(1885,120410617364573),(1886,1049437680969285774),(1888,13208386729564038815782),(1889,1058466322848104590),(1890,74960522106096258035064984),(1891,1139516820879220912),(1892,34155253799430815851380785),(1893,792729751819272330),(1894,130305752514731),(1895,9335169527061367193780),(1896,1049465170437791912),(1897,869298094457921712),(1898,7121289989798959087784),(1899,1612345298024783910),(1901,12618117945200270843926),(1902,5132063722038993922395282962063532),(1903,626472622208523650349258932401),(1904,9298240006267967250602),(1905,120406858768467),(1906,1040437628540108969),(1907,8080516174183870578843),(1908,8671005662968268054728),(1909,8671010152272834715817),(1910,1139513522210095258),(1911,846779546028318867),(1912,747786514375139103323181146126),(1913,8486430115490425069607),(1914,136355549028417),(1915,9335137998563024797872),(1916,126456051392551),(1917,792729753027199111),(1918,114852675792886370364956717),(1919,1824026575072108616),(1920,8744598960837414461610),(1921,1058470171944239243),(1922,1837537373954220104),(1923,1094495120135913672),(1924,1914089222441812010),(1925,932341891634380939),(1926,1058466873409659027),(1927,932345739992227975),(1928,1058466322915647623),(1929,986402681496125579),(1930,1914123857125269602),(1931,604188190085763263703031169171),(1932,8892389113150192607367),(1933,5111783787106199810167835981381839),(1934,9150670557827942711495),(1935,10067492891),(1936,1035951624051876045),(1937,37782510950181812616658984),(1938,11437733493362508881970),(1939,128104380047494),(1940,11806713414681264357435),(1941,9335137998015349260457),(1942,227057741840443),(1943,1013430876934668495),(1944,1139543762806513837),(1945,921139219441970303187357696050),(1946,9187577559522083152025),(1947,4464621024277013389359),(1948,1139547611231649980),(1949,38689205319406831364694045),(1950,14020088509750865256508),(1951,9335174032310597722319),(1952,1139543212648169648),(1953,8670987648569691422859),(1954,309514329703889416103032922159),(1955,129206173704365),(1956,139104060121269),(1957,1139540460513362088),(1958,13651108587333000773682),(1959,1139543212715114672),(1960,8154037394664548139070),(1961,131954281685039),(1962,13429788193594314154028),(1963,936862535235256395),(1964,1010270902270517682980094640178),(1965,316947410622438425180424880170),(1966,7261399777570449922909246547361830),(1967,4612194976866689835055),(1968,1085495617529675945),(1969,9298248970029465772060),(1970,9150404801458388541468),(1971,13651153631026661253170),(1972,623994626214584604382704558251),(1973,1135026959375073342),(1974,76169411027718040785748122),(1975,41210976791881934985081509031482736678),(1976,932341891634348167),(1977,129205167022126),(1978,96768164479022),(1979,13577884572536791695408),(1980,9298239962829606625341),(1981,96768433111086),(1982,6789090952341407989849),(1983,7600761188634916823101),(1984,13208332681419029930031),(1985,842268248410013742),(1986,85770296107069),(1987,932341341542989959),(1988,16643792985),(1989,136351656190009),(1990,138548934877277),(1992,131955220553809),(1993,106114953125934),(1994,102816485367922),(1995,842267148361449518),(1996,1080987064529297504),(1997,864774697849135168),(1998,100065759207481),(1999,10200997911),(2000,10201342041),(2001,864786796167815192),(2002,4169387534761620635695),(2003,15033958529),(2004,136343804387383),(2006,72543149811950203743961150),(2007,96723215973956399202287676),(2008,1085481872895901865),(2009,1062978719373934731),(2010,299606879753503327853232922671),(2011,15033442369),(2012,138542827675707),(2014,85766269542459),(2015,76472232728879262314872860),(2016,38689205319406831163392026),(2017,6490995067489639504846908025143343),(2019,38689869402176441069002778),(2020,1094478076094881946),(2022,9150512902143969075257),(2023,1139540462795194525),(2024,109411734719758510718410799),(2025,1666395090623094834),(2026,29319919406308679481688093),(2027,2039922),(2028,9298244509318241558704),(2029,9298212975316300472413),(2030,1824007880823758854),(2031,139104059564093),(2032,34759679815749979865169926),(2033,7084252339178893434944),(2034,9335174030110903369933),(2035,128105185681579),(2036,108203104088588605979025455),(2038,1823988087198466058),(2041,7626800101776549144912080545464376),(2042,9150639005135377129515),(2043,16644055137),(2044,9335151511563211907253),(2045,76168082596386720312918078),(2046,138554572284001),(2047,8855491099955487432747),(2048,109412029912708484048576559),(2050,1139543209829400749),(2051,9150422813660022513722),(2052,106394622395765445926568028),(2053,106394769861614601914507352),(2054,9298275989428407902297),(2055,9298275991627162722397),(2056,1134990677303369817),(2057,1035911484024823897),(2058,103366643761309),(2059,623994924276467309199235735608),(2060,71032730817082911062605962),(2061,76473450479738993033724076),(2063,1058472371437559947),(2064,38689795628729638756933694),(2065,871585959134110364017168752734),(2066,5111781311528573523746344162279480),(2067,9298212957725321977899),(2068,114852675792889122835497020),(2071,5111781311528574055189792292536382),(2072,73148092602847152366018699),(2073,56524034350027497285066891),(2074,1058470170803527819),(2075,316949224232528776009641082936),(2076,1103514962096447634),(2078,76473708765686170631176360),(2079,76171219020334484220641449),(2080,9298244509318174482601),(2081,1080994214576505000),(2082,2596457950851484390714305686470716),(2083,1035937327380496551),(2084,76171476923414115068395582),(2085,5111766455643270326566694643548222),(2088,9335142502161846821044),(2089,76171476923427309207920729),(2090,113809789468811),(2092,15435685959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571237,get4 s2571237 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571237 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4124480811f1d1d 0x360e64887ef1f22 0x1fe429789031476 0x28ee19c81f513f6) (w 0xcdc04c83130fcd 0x22b459888a89b1b 0x9dc6c6904b1b9b 0xc3c51d82991d22)) (q (w 0x1fe409d87e30086 0x466340438c8e 0x28d45da840e8003 0x2ed623d880c9477) (w 0x21ac433847b11cd 0x21a4401887110da 0x10e08e804291cf 0x207423985a319fd))) (q (q (w 0x21a4438886b10ca 0x2df432b4cc78132 0x184c2d184d9120e 0x209445288d90f92) (w 0x412c45688a9114e 0x1e5c3db87c71b32 0x307c17f8cc711f2 0x1ba226cc7f905a6)) (q (w 0x219440e84730c26 0x26460f887110da 0x6641b84b7d85a6 0x360c6014cc785de) (w 0x2df617f852f16fa 0x27bc28a8c911121 0x1d7c46188c7201e 0xbfc437809911f2)))) (q (q (q (w 0x13646638b7d1156 0x4ec3f186470a5e 0x10e08e8043061e 0x784131810d058d) (w 0x27dc09781b903be 0x2b1c4de81fd0526 0xbfe021813b0fc6 0xc3e14c89bd0fc5)) (q (w 0x136604c8d4510c9 0x13647b78adf1b99 0x4c474881151bae 0x6e42da81df03c2) (w 0x9dc14989f7025e 0xbfc3f189bd03fa 0x4ec021830f158e 0x38a40ef42ff8c8e))) (q (q (w 0xccc60f814113f2 0xbfc09d87e3066a 0x219467f881c861f 0x22a226cc09910e2) (w 0x3fec3e388ad2052 0x31724f7c5a111f2 0x27bc45588cb201e 0x27dc2d084d90b42)) (q (w 0x29ac748833505a6 0x10c17f8333061e 0xd2021c647022a 0x46402142ff86fe) (w 0x4ec3f14043823a 0xc3e03283188277 0x10a1bfca3b2049 0x11cc45640438c8a))))) (q (q (q (q (w 0x27be7458a2489b3 0x28ee0f081770575 0x167456fc1d707cd 0x300e29287f296fb) (w 0x7825c1c4d11705 0x3b3c2c18d55021a 0xbcc7308ed3052e 0x380408582748b07)) (q (w 0x7e476f8c871dda 0xbcc2c1833703ea 0x3a2219bc0430276 0xcdc64f89fb03f2) (w 0x3b5219bc0430276 0x160e56381fd1be6 0x4ec2c18645066d 0x3b0219bc04305e6))) (q (q (w 0x22a445188a511b2 0x52c4bb4583914e 0x298452d811112ef 0x24047c88a5700da) (w 0x25c40f149fb965e 0x2e1471a834b066a 0x241c29281310c22 0x228c45588a50b06)) (q (w 0x1dd44fd88a71152 0x46474889030fae 0x4ec74c81c3023a 0x160e19b8043022a) (w 0xe8473e8d631999 0x4545978fad00da 0x4644818e910b06 0x1fbc19b813b023a)))) (q (q (q (w 0x22aa2c1c645023a 0x9dc4fd88a71b4a 0xa644818e91022a 0xcdc09d811d0b06) (w 0xa5c1498043207a 0x77a149c6450b06 0xa660a082979cb6 0x1384786458383f2)) (q (w 0x27ee52a886e92e3 0x141a52ac4c9113d 0x34c264851512b2 0x2b1e02881e492b3) (w 0x30741e0811d0815 0x16c47a08a0d0b2e 0x4bc29789f90b06 0x7f46f98ec70c8a))) (q (q (w 0x10c19b82930276 0x238443640438c8e 0x4ee438886b10ce 0x35ca149c1411d35) (w 0x237c3db88130aaa 0x23e424288db201a 0x238443f433786fe 0x384437d45839106)) (q (w 0x10c70846fb8086 0x21e42c1887c91c3 0x9b417c82c68b07 0x27cc55a81e50416) (w 0x4940768061032e 0x2403080ed0222 0x27e637d850b0086 0xc8440b87151025)))))) (q (q (q (q (q (w 0x337c2074a0d851e 0x2e472e8274881f 0x3e440e54b2f844a 0x2e407482771376) (w 0x142c74889f9165e 0x184c47a41cb8df6 0x204440b880d1026 0x72c48146fb8f6e)) (q (w 0x23e414786fa8397 0x160c2858e91066e 0x10c2858e910396 0x6fc50441cb8c8a) (w 0x1940f0859d07ce 0x2219bc19b074a 0x2d437dcb2f136a 0x72c70888f59792))) (q (q (w 0xc5c50041cb8086 0x40ba4fcc50b1d3a 0x34243e841cb8396 0x2ccc7828eff178e) (w 0x25e04b80ca9413 0x72e32284730395 0x19e262ec55b1411 0xb6c5d986130b9a)) (q (w 0x1f4264fc8b71166 0x1cb40938cb105ae 0x327c483843f0676 0xa3414483f707f2) (w 0xdfc5fb8b330f8e 0x240c2c1813b11f2 0x1f4264fc0430396 0x195433c8ba10362)))) (q (q (q (w 0x1f1c14484d509a6 0x23e41bf87c90f6e 0xb6c4608dd11162 0xdfe0218583118a) (w 0x160e2638c2f1e79 0x240c09d8c9f06fd 0x4ee32284730396 0x13fa0e5c0430fd1)) (q (w 0x311c071437f8992 0xbf409240e385fa 0x26d40768ead185f 0x30bc1654c9f8a16) (w 0x327c004822501d2 0x3a42617c8f50a16 0x238247ac50b11ea 0x240c09d8043185e))) (q (q (w 0x238614787de8277 0x12ec20a84c1170d 0x132428a4b87897e 0x1f440d98b62985f) (w 0x10fc3968cb10d7e 0x40dc483828d0512 0x3c0a483c8f90f2e 0xfe44834c9f8336)) (q (w 0x11cc5fb8b3307ee 0x4ec02187e90fe2 0x66411282d08277 0x331e7f18874920f) (w 0x21ca666c2fd18f1 0x1e6e43d88750f36 0x1fd251dc6c91475 0x3b2209dc7f90276))))) (q (q (q (q (w 0x2dd41fc84350466 0x3ac41948b331f82 0x13247ea80d31e76 0x1cac47c871905b2) (w 0x26ea119c099123a 0xe8435843f98172 0x2dd605a8124886b 0x10c0318d458222)) (q (w 0x264441c4d738a16 0x20e62858a010a26 0xc5c500c4731665 0x26d241ccd731072) (w 0x18c4904b7596ea 0x1d2c1f6882119c2 0x11cc48e8bf70fb6 0x2064413882d062e))) (q (q (w 0x191441c87ed0992 0x20e6021850b16ea 0x18dc02284510211 0x1a2c16682cb0486) (w 0x2ccc80584c105fa 0x1166f788f90ebe 0x27cc0728ab51c9d 0x3a44022819700c2)) (q (w 0x19143f488390226 0x116285813b0086 0x1fb2072c34b111d 0x11cc5b04045808a) (w 0x1446544109903e 0x144c2ba876088a3 0x220c239841d0c26 0x9aa2bac87f10f6)))) (q (q (q (w 0x107469846379472 0x34ba41cc87f103e 0xc5c4228b6d083a 0x16c42cb83891072) (w 0x41144a149218622 0x21224a1c2d310fe 0xa3c4228b6d0df2 0x44c7d18943062e)) (q (w 0x68c31b8921199a 0x31e416882d3036e 0x2411280b913f2 0x14bc158813b0086) (w 0x30e45018a008df3 0x24862858009044a 0x250e4418e9d0f69 0x17f41b286170dfd))) (q (q (w 0x1074230807118ee 0x232445b80090a4a 0x1ed426184c51fb6 0x24743a58b3317ee) (w 0x1bfe23987d7142e 0x10747a649f984a2 0x248466689f89403 0x248602286f90562)) (q (w 0xd943e88fb50651 0x31e420e846105a6 0x1ed426184c51192 0x24743a58b3317ee) (w 0x250c23988f90e32 0x79c7df49438fc6 0x20e426483ed0fa2 0xb4c2398b3317ee))))))) (q (q (q (q (q (q (w 0x165c1c48ccd18f2 0x24842c089430b62 0x1be4297813b0b8e 0x2237cc043008a) (w 0x20e60928bc9165e 0x15d2490c50b0086 0x405a2bac883098e 0x144c3b08993141a)) (q (w 0x15d4490811311de 0x20e22bac8f50086 0x15d40218ccd0a16 0x222bac6f9008a) (w 0x38c08448f5920e 0x2f0413b837881c7 0x208419481fb0282 0xb4c097872307da))) (q (q (w 0x3bb436f8bf70fb6 0x894416882718f2 0x130400484c919ae 0x1bfc0718df31666) (w 0x23d42ba82510562 0x10c37c80450276 0x23d42ba86ff199a 0x1be412882b1008a)) (q (w 0x6b4194404588e6 0x13144648615065a 0x1ed451a88fb0e32 0x112071c8f91666) (w 0xa3462e40458c8a 0x184c59886d70caa 0x23e438c87d711c6 0x11602287ec8213)))) (q (q (q (w 0xd141c489b707d5 0x33840c08f5b10e6 0x217c43f887b1896 0x11cc3a5800710f2) (w 0x28dc1c48b70835b 0x22dc6708f5b068a 0x1d2c81388c91fb6 0x3944594379923a)) (q (w 0x201a072ccdf08ca 0x15d662588210226 0x15d441381131019 0x33841a28cd71782) (w 0x185608988128aeb 0x1c6449f8575105a 0x1324260874b11f2 0x24740d68bf707da))) (q (q (w 0x2ccc3eb88e306f2 0x1f8c02184730f6a 0x6b609d80451206 0x118c1a78365082d) (w 0x2a04088437988ca 0xde445944178a5e 0x28c20b437999be 0x2fdc3a584c506f2)) (q (w 0x11cc01c891d1666 0x6b60228903035a 0x13141bc80a31365 0x24745998bf70e96) (w 0x11448184730072 0x1ed43fd41ad835a 0x6b632281ac86f3 0x3c7220bcbbd0685))))) (q (q (q (q (w 0x2d2449d45758b62 0x238c26083ed1526 0x1be63eb8b3317ee 0x33ba149c1fb0525) (w 0x33842fe8c7706ca 0x285c48e874b083a 0x145c26184c50fae 0x23e43af82510a26)) (q (w 0x14940388043106a 0x142c4fd886710d2 0x3d6a37fc86d0012 0x21ec3578181072a) (w 0x1ae436880af127e 0x337c670801506ca 0x24fc30a492187da 0x2230ac87f105a))) (q (q (w 0x94430a892100e2 0x6b437f871907da 0x1324261813b0f6e 0x1d7c28b8513098a) (w 0x1f8c48e874b11f2 0x18560218045106a 0xd4406b83930955 0xd9435c87250d5e)) (q (w 0x1c466f8ce1002a 0x2445989df115e 0x2474395874b0c2a 0x130c28b81ad0dfe) (w 0x23e43af8513098a 0x11cc0228043106a 0x1640bc46158c8a 0x1cb419d8d090d7e)))) (q (q (q (w 0x28dc144828d07d2 0x3384071834506ca 0xfb446488711106 0x1d2c37a84c3098a) (w 0x1b7c59989010f6a 0x349a071c473123a 0x5e680d8a89036e 0x20d43f1852f01c6)) (q (w 0x4ec30a8043008a 0xc8471540e38c8a 0x184c26385830643 0x26442f886d10e2) (w 0x218402c81568b07 0x241fc80b90222 0x24fc43941578132 0x1c412883f9015e))) (q (q (w 0xcf41e28b028c2b 0x185237fcbc107c6 0x337c67080150fb6 0x21e449f80ae8c2b) (w 0xd9435c86d10c2a 0x94466f8ce1002a 0x243fb807107da 0x1edc3a584c3098a)) (q (w 0x247459989010e32 0x11cc0ab813b11f2 0x10c02281ad01c6 0x218402c8bba815f) (w 0xe241fc80b90222 0x2443685b10b2e 0x14bc04c858310ce 0x11cc1bc415788e6)))))) (q (q (q (q (q (w 0x6b407180af02ae 0x1be4021813b008a 0x10c23980af02ae 0x4ec07181ad008a) (w 0xd041ff8416808b 0x1163228044815f 0x38e0fd814103bd 0x108a022c0450fd9)) (q (w 0x7ac6848a090e5e 0x2ccc5d984d30dae 0x23e438c84731202 0x55e04c891d0e96) (w 0x31620d6c3650a7d 0x406a1bcc8f90e32 0x2eaa211ca89036e 0x385463c8051000e))) (q (q (w 0x160e6148c7889a7 0x241d0806f1af5 0xe9c5d546158976 0x294a368c90711ea) (w 0x3e8c2fb872f851e 0x130473b8113082a 0x184c3748c311032 0x2104424883f0a4a)) (q (w 0x792374c317108a 0x12c02889b51a9e 0x277240cc0071756 0x12ec1d5833d0782) (w 0x20fe40c8a5b1376 0x206441f81071071 0x10c26982d30dd2 0x72c022813b0a16)))) (q (q (q (w 0x19463288ada8dd3 0x194432a836d1411 0x7ac0f487b71202 0x1c6419482890fa2) (w 0x28dc230481991f2 0xb3416988191073 0x24743a583a300a2 0x12ec20a8bb10012)) (q (w 0x1f8c59984c10972 0x37dc64382d09033 0x2eac02580510526 0x154c2f3483f800e) (w 0x2bba2f3c6550cf2 0x22ec004858b044a 0x79c2f386130ce2 0xfb43db87c7157e))) (q (q (w 0x240447c8b670fa2 0x72c25d83891666 0x1142c182d30276 0x2afc6b548419ea2) (w 0x2d9c11285250982 0x22dc46488bf1666 0x206441f88410012 0x72c022813b0dd2)) (q (w 0x30d430a84b88dd3 0x184c1698c310982 0xc5c422884909a6 0x179c1d086508c2b) (w 0x79c0f481eb0976 0x13041f687b70f8e 0x2ccc48088f90fa2 0xe8441c46518fc6))))) (q (q (q (q (w 0x1d2c25c84bb082a 0x2066599891d0982 0x185426982d30ca2 0x11409d86e90da2) (w 0x35120e5c4730396 0x33e428580072062 0x18546428c388c2b 0xe8403789a88c2b)) (q (w 0x2a242cb819d14b6 0x185629786150b62 0x2afc328ca8b10f5 0x2d9c37c84c1142e) (w 0x21e443f8b330fae 0x11430a81ca8dd3 0xe1230ac0430276 0x29cc7d843858d0a))) (q (q (w 0x335c21383ab0686 0x241c284b90976 0x1b4409781fb0526 0x18546f9858305ee) (w 0x72e09d80450396 0x105463b853508c1 0x2ccc32a84c10972 0x217c79687b70c26)) (q (w 0x3a7429ac91d0e96 0x20d443c887f1106 0x1b4619f89dc8c2b 0x4248138f5b117d) (w 0x31bc36b8f449073 0x232241fc867116e 0x20fc41c886d02ae 0x2404599846106ca)))) (q (q (q (w 0x23e448e874b0e32 0x12e425d84150712 0x1f8c24f8b330982 0x10c0e58615106a) (w 0x4244474157808a 0x28dc1b2883f0696 0x12ec20a83a108c2 0x1c643a584c10972)) (q (w 0x23e448e8b331202 0x18540ab88350fc6 0x42602180450396 0x23248138ad1117d) (w 0x11cc0844157916e 0x26429a88788213 0x21fc74e888310be 0x184c19089468a6b))) (q (q (w 0x17dc39788028643 0x12e440e84150226 0x149419084c109ae 0x21b443888690c26) (w 0x1f42190c09910ce 0x3c145e386bf1dfa 0xa24146865506da 0x240459887b70f8e)) (q (w 0x185630988f91666 0x6b477f472f8642 0x5f40ef81270262 0x193c1c4858b02ee) (w 0x179c25d828d0ce2 0x13041f686d70652 0x1edc3e38775157e 0x2ccc48081e70e32)))))))) (q (q (q (q (q (q (q (w 0x2ecc47c87d716ce 0x21b445988bb05b6 0xca20d6c3210e5e 0x185c159817d1826) (w 0x31dc2fe858d0b0e 0x12e425d84150712 0x285c55f84c10772 0x2ccc48085250e32)) (q (w 0x22fc47c87d716ce 0x6b445b88c910e2 0x1fda0d6c5c70642 0x206429a89030c2a) (w 0x42429a81ad1206 0x10c09d80450396 0x3e4186410988e6 0x10cc2de826b09b6))) (q (q (w 0x2b1421786870d16 0x3ec20d6c4c10cde 0x9d420b8153152e 0xd940d68091084e) (w 0xee41f6849f08c2 0x90c68e41ad882a 0x9dc55381ac84d7 0x130425c8379082a)) (q (w 0x1143748b331202 0x4ec084891d0e96 0x11cc02181cb106a 0x2c347ef832e835b) (w 0x238c3b58723051e 0x26ec1d543218ec6 0x200c05a84db9366 0x168460e81e70642)))) (q (q (q (w 0xe2443485250b0e 0x442190c75f0f02 0xe9c60e8a5b03ae 0x144c19085b11512) (w 0x2cb425f8d430982 0x2b1a190c4730972 0x22c13980090096 0x14d625d8cd709b6)) (q (w 0x1dbc3af8c0510c1 0x219c26084ad0a26 0x302c6a045e7882a 0xc842f385351526) (w 0x26442f886710da 0x6b408484730a5e 0x72c02180450276 0x21e4328887e8397))) (q (q (w 0x118c05184da8643 0x12e425d8cd7082a 0x1be4599874b0982 0x42423981cb123a) (w 0x116022813b035a 0x112084cddb10e5 0x29cc1f140458c8a 0x3b44d68044835b)) (q (w 0x135c40f41cb808a 0x380c47f44db9106 0x37602280dd008a 0x21b443181d91039) (w 0x33406d88ff0132 0x72c02280dd08e6 0x3744ba804481bb 0x11606e804501d6))))) (q (q (q (q (w 0x37602780470d61 0x21e442f900110fd 0x191402241cb90f6 0x8120ecc7f9008b) (w 0x10847f0420584ee 0x1a5c3498a3e8843 0x179e1cd8b068a6b 0x22bc4078aeb1171)) (q (w 0x2bac4014615917a 0x193e437886b10ce 0x1f7a328c1690415 0x1fc43fa87f915d6) (w 0x91413a467195d2 0x2cac0e0830d0482 0x126c22486d1163e 0x3ae41f48521004e))) (q (q (w 0x19c42b28b7f080a 0x46c32080032032 0x44407887e9022e 0x2a7c05d8069023a) (w 0x19c658e8a0f0c8e 0x82c095830d11b9 0x29841d08b7f1922 0x19c40a581e31bda)) (q (w 0x45c0788a9f0c8a 0x2c74034811d0222 0x19040018a0f0176 0x2da41ac852e8ce3) (w 0x1b4600183a114fa 0x167c5f982c31655 0x1ac53046e98742 0x27b467246f98296)))) (q (q (q (w 0x14d2397c8451092 0x19c4570453593c2 0x20660cb82d08ce3 0x1f9a41ac9670a41) (w 0x30e241cc3291f7a 0x3d45d5483f844a 0x13742174841800e 0x211650784bf0976)) (q (w 0x1f9a46ec031070d 0x2a8c59548ff85b6 0x138460a812d0382 0x248464985c09243) (w 0x283c64c84e1182a 0x250e0758cce927f 0x224bac0ef1341 0x148458b89a19286))) (q (q (w 0x25d43228671127e 0x2c743208a0f09c2 0x26de0c086ec927f 0x239c30a89e11066) (w 0x1fa43fa88cd0ff2 0x46c08b80590d82 0x3ac4d183f9023a 0x94450786930012)) (q (w 0x14bc49f8c910ce2 0x26da419c9750c8a 0xa3c473872f13c2 0x239e34b869308f6) (w 0x20bc43782e712dd 0x185447388cb108e 0x1f7c57486c10fea 0x47408d80590fd2)))))) (q (q (q (q (q (w 0x2e407583f90222 0x1914297893f1922 0x283c41984e30982 0x3bc1d1884487f3) (w 0x191433883f90012 0xfe65708641163a 0x185634b86931071 0x27f454b8a2d04e9)) (q (w 0x34a421780910936 0x34ac086810f0972 0x366c490811d07d2 0x13843208add083e) (w 0x191479084050ce2 0x3302419c3f9141e 0x32541d089dd0702 0xca447f81569073))) (q (q (w 0x1f043db87230f02 0xa3c23d8ae50e5e 0x1b043fc86970d26 0x6f469583890012) (w 0x288c2a98d971786 0x191479086711686 0x46c3ef8a57022e 0x20e408e87e915ba)) (q (w 0x283c20288330c82 0x18dc188415787f2 0x43c5b4819509a6 0x10d43b7859f021a) (w 0x295c0ab852f0742 0x19c408d811d022e 0x20cc1fc8a0f0c8a 0xfe60cc820282af)))) (q (q (q (w 0x55e58e815715c1 0x12da21ac27105a1 0x12ea25bc3a316ae 0x39fc338c3a316ae) (w 0x1f060318cb68e5f 0x33420abc64702ad 0x2102419c6970d26 0xa043f448458746)) (q (w 0x248613b8e0e91cf 0x10141fe8b13162d 0x25be0ab87e4927f 0x1a5c6e88f7912f5) (w 0x283c08e87e9022e 0x20bc520886e936f 0x4e449849e1918e 0x27e608e8a0e93db))) (q (q (w 0x201a504c7bd0a41 0x1ef45704a0d88f6 0x442511ca0f0a42 0xf845ab8a3f9afe) (w 0x193a520cbc1075a 0x83455c8ae90a6a 0x34b41af80271072 0x3c408683e90c86)) (q (w 0x45c0ab84b9019a 0x2b8464b811d0fd2 0x126c2248441163a 0x14d65118a0f0236) (w 0x110425b8d8f1341 0x1ef4511811b0936 0x19245078ae1163a 0x2b843de853502ae))))) (q (q (q (q (w 0xd6469644b7941e 0xc341f482410012 0x1a2c2de80f1021a 0x11244a18b151a86) (w 0xd0464b8b1f0882 0x45c08d811d0936 0x283c25b84e112ea 0x2b845118b1d02ae)) (q (w 0x19dc1738f62896f 0x30ca29ac6930cfa 0x5ac018464f81de 0x208241cc5eb070e) (w 0xef438e49a18a12 0x2cfc30e861f0e36 0x1a5c349847b12f6 0x1876284888e877b))) (q (q (w 0x2b9230fcf171989 0x1a4c194871d11c6 0x4743f480ff0d2e 0x283c08d87df02ae) (w 0x45c5a185531f0a 0x283c270811d0fd2 0x25a425f4a2395c2 0x39f43e08969821a)) (q (w 0x2c742b28ae10742 0x288c3fd4a53896e 0x2b8450784e114a6 0x34b404489ba9447) (w 0xe8c25684b10012 0x55c6958aff06aa 0x294e58e8ae1096e 0x8344bec0a912f9)))) (q (q (q (w 0x2a2e507811d0fd2 0x183c21484ad0fb1 0x18445298ae91516 0x1fa407f869712a6) (w 0x1f7c2608157023a 0x2c74321852d1446 0x12b6507811b15c2 0x12b440d83bd10b1)) (q (w 0x4743f480ff022e 0x46c3ef84c102ae 0x3e121deca23141e 0x283c08e87e9022e) (w 0x1f045bd8968895b 0x2b8458e83a11cfa 0x1f6425683bc8fb3 0x2b8450784e10ff6))) (q (q (w 0x1b473e8a52877b 0x254c09c8611108e 0x22d405482e712fe 0xef442d88cb105e) (w 0x1a5c26084e10fbe 0x1fa407f8117163a 0x55c507811b023a 0x12e21dec64315c2)) (q (w 0xdd4486810d17ba 0x12dc19f83bd0a42 0xef65078b1d15c2 0x389c2d18dfd0cb1) (w 0x21c2256c6930a6a 0x21240548d4d0186 0x55c42e88311192 0x283c08e87e9022e))))))) (q (q (q (q (q (q (w 0x14d61738aec8187 0x30c256882f117a 0x1c744c988e30436 0x164574832d0e36) (w 0xf8c1f48e630962 0x1a4c1a98b291a56 0x45c58e84b70d2e 0x55c08e87e901fe)) (q (w 0x1f7c57084e10982 0x55c3248a0f0236 0x3e7c6a8421b877a 0x5444fe8ae912de) (w 0x1fa407f85510262 0x55c507811b023a 0xdd448685310702 0x2ca46958649067e))) (q (q (w 0xef410d852106ea 0x283c58e8ae1096e 0x320c38c421b82ae 0x142442743538a4a) (w 0x142440343bd82ae 0x12de31e821a895b 0x14240548d4d10c1 0x6d41fc43bd877a)) (q (w 0x17a42cc85e302da 0x6940948d3887f3 0x91428d450994c2 0x14241658df70622) (w 0x248c00489bb0112 0x2bfc1aa83770962 0x45c0ab806d1a56 0x295c27084b7023a)))) (q (q (q (w 0x18fc507811b15c2 0x21a2284cb1d0436 0x2a4365881d0a6a 0x4343fa896f0186) (w 0x1c6c4c9811700b2 0x1a5c3498ae9065a 0x30e507811d0fd2 0x21a4435853510e1)) (q (w 0x1b2c3f247d9903a 0x12c408880a30fb2 0x45c0ab80c307ce 0x46c3ef84c1096e) (w 0xcb438d89930c7e 0x137c26e8cbd15d2 0x86c58e8ae109c2 0x4743f486970d26))) (q (q (w 0x25f43f440c3941e 0x2162365ca0f023a 0x217442b881b0a6a 0x3c4522820d0d96) (w 0xcb438d89930186 0x45c0ab86970d26 0x46c52b87df0982 0x137c26e8cbd15d2)) (q (w 0x86c58e8ae109c2 0x30e507811d0fd2 0x215c40d851910b1 0x2ba4061827f10ba) (w 0x45c0ab86970d26 0x1f7c260811d0fd2 0x137c26e8cbd0236 0x283c58e8ae109c2))))) (q (q (q (q (w 0x944dd40c38436 0x2bfc284835f0962 0x2b8458e80c31a56 0x3762061c21b0c7e) (w 0x6e40048a2d0a36 0x165c5b483771d4e 0x3ba457f8b7f0b3e 0x30c1d08b2917e6)) (q (w 0x137c52b8a9b0c7e 0x46c10d8ae109c2 0x2c7425b8a0f023a 0x2b842f38c488187) (w 0x14842438b1d096e 0x30e10d8a0f0186 0x30a10dc11b141d 0x1fa225bca0f127e))) (q (q (w 0x65c49144df823a 0x146631e8a148a13 0x19e2365ca7105a1 0x19643dc899311fe) (w 0x1fe42d186930c26 0xeaa3dcc15701fe 0xb6c41947d98782 0x20ce3ef87e704fe)) (q (w 0x2b8426e89631639 0x211e06183c7141e 0x38fa424c04b0221 0x25ec10684250c22) (w 0x11ec1738aa5136e 0x204457987e90152 0x45c08d811d1056 0x21644618ae10d2e)))) (q (q (q (w 0x1004202834302ae 0x30c50789cf07fa 0x204247fcb1d079e 0xa0414287e90246) (w 0x30c507840510b2 0x3c4435493f82ae 0x111422a8d43042e 0x2c5449f88c10c22)) (q (w 0x21641a188ff096e 0x211c57081571186 0x2c74200840507fa 0x21a222ac0c3141e) (w 0x11543fb87b91506 0x190c3f848ff8502 0x1a4c2d185d10aaa 0x27fc3f980c307da))) (q (q (w 0x283c08b86150e3e 0x1fa43f2828108aa 0x1c7e3fc815713f2 0x3fc7418a830fed) (w 0x215a47fc15711fe 0x23fc3fb8e850f72 0x11540ab89f90fd2 0x1fec3fc821b0e3e)) (q (w 0x5b477d8ae88437 0x1a4c2a9857f0d8a 0x1b1606183ed0d2e 0x3fc3628f071c81) (w 0x1fa408d80bd0f76 0xf6c08e81111af6 0x3c425c84bb07ba 0x2b840ab89750436)))))) (q (q (q (q (q (w 0x100420283fd108e 0x11540618a0f163a 0x200c22d8d6c8437 0x2c3432c88011026) (w 0x216a22ac1570d26 0x25e4471845513c2 0x3fc30a87190e3a 0x45c08d80cd01e2)) (q (w 0x11144fc8d430fd2 0x2c5458b84b70c22 0xff420284010436 0x55c5078847163a) (w 0x20ca10dcae10186 0x1fdc3f287df0152 0x2a46a6445582ae 0x205c43888c91062))) (q (q (w 0x55c08b845510ba 0x116e31e821a88ab 0x115622d8455141d 0x30c507896515c1) (w 0x283c22a84de88b7 0xeac6bf884888ab 0x283c28e84bb0782 0x2b8407880c302ae)) (q (w 0xb443c08cc8896f 0x1494194820d0e32 0x3de4458827f154a 0x216445c88111182) (w 0x10140ab86970d26 0x4743f481170712 0x18f408880a3141e 0x116c25d83dd0c7e)))) (q (q (q (w 0x12dc57080f10186 0x2cfa26fc21b08aa 0x1a5c3f087f106a6 0x1f7c13f87f70fe6) (w 0x4743f481170712 0x86c31e863f141e 0x3c425b845b0976 0x1f9426f8ae108aa)) (q (w 0x18720abc7fb02ae 0x26843f483bd0c7a 0x283c10d8117023a 0x10045ef4353895a) (w 0x86c06183fd080a 0x86e5708a0f09c2 0x55c10d84b706a5 0x2e720abca0f0236))) (q (q (w 0xe842958b91084a 0x10141fe815715c2 0x30c5078b1d0802 0xd4e03481108437) (w 0x24034835914f9 0x14bc3de89751a46 0x86c57083a117e6 0x100420283fd02ae)) (q (w 0x86e0618a0f163a 0x283a1dec3c90b2d 0x78c3684455822e 0x4ac00480270416) (w 0x2cac086830d14fa 0x2c5c650842513f2 0x12d4634897501e2 0x138422a8d230976))))) (q (q (q (q (w 0x2c742028ae10742 0x283c06181570436 0x21320abc8f90187 0x141c450421b95e6) (w 0x31b222ac8bf1126 0x30c5d9445b8132 0x12de0618bcc895b 0x1bca26fc1f70fc5)) (q (w 0x2dba295c0c30272 0x1a7c3f74615878e 0xf0c7a386148c3b 0x1a4e0618f2c8c2b) (w 0x4ba132c265114d 0xfd444d42a7854e 0xe3c5a64697910a 0x21cc35388908d8b))) (q (q (w 0x227c35388748da3 0x274477a887c8de7 0x22546f88b328e3f 0x16c460e47b98186) (w 0x20c619e8cae9027 0x1f8a419c12b0619 0x1ab443e48478336 0x247c43e48498d52)) (q (w 0x23e674687e29193 0x1f4247fc0ff0659 0x3dfc44947d18186 0x24fe18b8d66923f) (w 0x254e3f486a10ff5 0x40fa4b4c2231b85 0x311c673496f8252 0xb344b482ca92f7)))) (q (q (q (w 0x25f64978a4492d3 0x25ea4bfc1fb1df5 0x22b2474cc4711d2 0x47c156497b84ca) (w 0x79c1698dc8823f 0x4e442c49a18652 0x3e6445649b79162 0x154c3b349cf9ffa)) (q (w 0x1f5e06187d68ecf 0x27463f486a70ff1 0x1d7a4d0c9a10659 0x30c59a49e182ae) (w 0x16c47298b0293f3 0x322c0268226941f 0x23c606188f0844f 0x145a230c0c308c1))) (q (q (w 0x30c28945178186 0x12a606184a88a27 0x1292253c0c3094d 0x30c28844a58186) (w 0x119606184648a23 0x118a233c0c308cd 0x30c25544638186 0xf5606183d48957)) (q (w 0xf4a1ebc0c307ad 0x30c1ec43d38186 0x278e06189e287b3 0x269a511c0c31665) (w 0x30c59849a78186 0x295e0618b7694a7 0x1b62541c0c316f1 0x30c47d46d98186))))))))) (q (q (q (q (q (q (q (q (w 0x1b7e06186de91f7 0x2472545c0c316cd 0x30c34c491d8186 0x2a5e0618bb68d33) (w 0xaf2006c0c30019 0x30c56642bd8186 0x2a9e0618bca954b 0xe6255cc0c31845)) (q (w 0x30c03943998186 0x1e1e061878680e7 0x24021a8c0c306a1 0x30c6dc49018186) (w 0x3f606180fc958f 0x2412174c0c305d1 0x30c63b49058186 0x2b6e0618eb4959b))) (q (q (w 0x1f2a363c0c30d8d 0x30c3e447cb8186 0x2b860618cea8f93 0x2fda572c0c317a1) (w 0x30c3c14aeb8186 0x161606185848f07 0x3d7a569c0c315a5 0x30c7ad4aef8186)) (q (w 0x2c760618cf695e7 0x33ca4c4c0c31311 0x30c8044b318186 0x2cd60618fd49667) (w 0x3e925a4c0c31e6d 0x30c7e34b618186 0x1276061849c96cf 0x309a5b6c0c3206d)))) (q (q (q (w 0x30c62f4b6f8186 0x2dd60618db096e3 0x28d25bbc0c32045 0x30c5b54a358186) (w 0x10e061804296d7 0x1124a3c0c3128d 0x30c3cd40458186 0x39606180e48f37)) (q (w 0x408209dc0c30275 0x30c2e74b798186 0x243e061890e8b9f 0x8ca5c3c0c3170d) (w 0x30c1bc42338186 0x2e760618d2e86f3 0x2f92061c0c303b1 0x10142f48b81078a))) (q (q (w 0x2c1c3318cba83b3 0x2e9c5c04bab880a 0x2ede3a584649767 0x179e20285e71929) (w 0x260634a898108c5 0x368a5e5c117103d 0x34c5704bcd8392 0xd861b088dc97a3)) (q (w 0x5e0108017070d 0x237641382df10cd 0x5524c0c0a91301 0x19942f24bdd803e) (w 0xaec38982e897ef 0x30162c98b808e27 0x304e0ef8d3f03c1 0x2852611cda3112d))))) (q (q (q (q (w 0x309e73082f30542 0x309c0c68b5f1cc1 0x11fc241872c984f 0x120e2038fe488ff) (w 0x1e5c4e283bf0bad 0x27121fbc3f70ebe 0x3a4a614c3ef098a 0x16f46804c3181ce)) (q (w 0x30d61a284649867 0x10f2623c0611a2d 0x264c545443d81da 0x2d8618b8b6098b3) (w 0xf5a62ec1810579 0x317e1fa8517138e 0x10f2634c2e7127d 0x2a7c71d89b504e2))) (q (q (w 0x31b607884ba84e3 0x21d263bc14b1221 0x3e1c3d24c8399be 0x3cc0458a288f4b) (w 0x324602288809917 0x772133c26705a1 0x13445e54c939a96 0x4ba64bc4c710ee)) (q (w 0x32660cb8df7156a 0x11d45ba899108c9 0x53c7554b758d2a 0xd644888a189953) (w 0x32be4da806d1952 0x2c3265bc14b1d55 0x14741f44cbb8c26 0x16642da8d6e997b)))) (q (q (q (w 0x333620e89f89993 0x101c633856d082d 0x320220bc33d0682 0xfb41e94c679ec2) (w 0x333e20e84aa9903 0x33465578c33025d 0x1f8a672c2450d15 0x35ec2174ce783f6)) (q (w 0x167c0eb8c7e99d7 0xea2677c3a11cfa 0x34e41c34cf38786 0x209200cc1550032) (w 0x1aac43b438785b2 0x213267bc849114e 0x21e443d887f045e 0x1a22117c7e31f6e))) (q (q (w 0x315e4a98e6b18ae 0x340643786a710bd 0x345e43f86a7118d 0x11441d68adf0345) (w 0x13c44b18adf836a 0x3d2a4b1c95309de 0x29cc316866d02d2 0x34760da85e10bbe)) (q (w 0xcf42dd83c31765 0x258c67b8d1d15be 0x1974630496392a6 0x2b7c67b85bb0bc6) (w 0x254a5d9c9530a42 0x32743364d299a3a 0xff40eb8e9f02d2 0x33dc103820b0802)))))) (q (q (q (q (q (w 0x6d44b18bb31a52 0x2f7a4b1c9d112a6 0x10041fe834309de 0x1c4a5d9c95319ee) (w 0x209420e82d901a6 0x256c3f486ad1152 0x16f40db8c571c5e 0x254c31681770252)) (q (w 0x1944c547138982 0x32760d081a50006 0x34b62f2857318ad 0x78a697c0cd094d) (w 0xc4c54d3180da 0x34c24c5c1a3179e 0xeb454686b103b6 0x1c4c64e898b13ea))) (q (q (w 0x257c1ff840309ea 0x258c2028a730c7e 0x1c4e4e88bb312a6 0x2f3e45186ad10f1) (w 0x1a462de81b70d21 0xeb4698ca8d0edd 0x1a4464e898b13ea 0x29cc316863f0e26)) (q (w 0x27444a98bb307fe 0xeb45c0469192c6 0x17ac22885bb0ae2 0x21fa389cb4f0bd2) (w 0x262a5d9c8c10d56 0x34fe4a9893715fe 0x226a6a2c41d1271 0x19bc6a286ab083a)))) (q (q (q (w 0x2fe26a2c84912a6 0x15040ad84670026 0x1eac1ca87770e96 0x14942fb87870f52) (w 0x4e44d88b91162 0x1dcc3d485c91e11 0x21ec43c85250bee 0x18446a280130d56)) (q (w 0x1c431e8bb31a7e 0x2dec5c0800906c6 0x11445e083ad068a 0x13c426081770c96) (w 0x1a443898cf70a42 0x4e4a989d112c6 0x13c40098d911781 0x1a443898cf70a42))) (q (q (w 0x4e4e8895312c6 0x20ac43582d915c1 0x33a21cac6ab1136 0x24e4402884d0152) (w 0x172626089530cde 0x226c41580d310d5 0xe242e486ab072a 0x46c6958aff068a)) (q (w 0x33dc27984c11092 0xe560bb819912a6 0x20142e4c0a908cd 0xe241f1811b068a) (w 0x1bc43a88983094a 0x213409c81cd0dde 0x19bc34a88791272 0x254c67b84c11092))))) (q (q (q (q (w 0xd142e488108d23 0x12941c483e30236 0x1bbc37887511306 0x22c442c8139039a) (w 0x20ec34886ab1136 0x2ecc6a283950fc6 0x130431f86410c7a 0x5dc4e886950a42)) (q (w 0x20421caccf70026 0xc9413f85c98236 0x4e40e688eb0e32 0x1aac34a87e315d2) (w 0x9142bd866c8d23 0x1a440cc830d0256 0x190431f88591162 0x24dc67b817713a2))) (q (q (w 0x45c35582d312a6 0x13bc34586870b26 0xd0c4a9862d0026 0xe5467b840107fa) (w 0x24842ea457b93a2 0x23ac361879704be 0x233409c81cd0de2 0x2a322eac6950fc6)) (q (w 0x1ac4348c12b0416 0x17540cc840d061a 0x45c08d88050152 0x15ec43e8879109a) (w 0x16842c986410c7e 0x13bc49b868b0d0e 0x10041fe83430c5a 0x274467b839507da)))) (q (q (q (w 0xe564a9801302ee 0x15cc62b8bd112b5 0x2fd44028c6b0cda 0x107425287531306) (w 0x21342cb887f0712 0x21dc3208a9b0c7a 0x13d44b382d3103e 0x24dc54986890982)) (q (w 0x10364a985b102ee 0x29cc1a18ba7171d 0x21d4206862d0af7 0x10364a985b11d66) (w 0x34b22bdceb30af5 0x2f444ad83f91a52 0x257c54d85970712 0x13d44b382d3104a))) (q (q (w 0x18b454986890982 0x1ab475981770af6 0xe542d889d1081a 0x21ea009c01312a6) (w 0x1c1a1cac8a50d5a 0x207c42688050992 0x103617e8fb710ee 0x3eda2eacde11429)) (q (w 0x176c72946f1880a 0x1bc43f447138cda 0x15cc0b485ea8de3 0x16ec2b88be68ee7) (w 0x3d042f48b4f0bd6 0x254c61986f68f0f 0x177433586888def 0x1b40f2466b8f0e))))))) (q (q (q (q (q (q (w 0x80c5e086411a72 0x24ec2f185bd0b76 0x1e1c00986f70cd6 0x2744378877312a6) (w 0x149435688a88cd7 0x6045e785890396 0x21323d4c95b072a 0x73409c88530d5a)) (q (w 0x6043d4878b0dea 0xe545e781fb0fc6 0x2854290895b025e 0x18fc317867f0d02) (w 0x16c42ee866d0c82 0x79c34a85a10b7a 0x1a32424c9530c7a 0xeb41e1895319a2))) (q (q (w 0x14bc2b98be31512 0x3acc5d385e31702 0x1e1c335863d1092 0x4c4e889530de2) (w 0x79c4ce8ae88027 0x1bc610b886a8cd7 0x1fd2424c389199d 0x1fa400988eb8d56)) (q (w 0x67c348830c8027 0x167c37481010012 0x16e434584bb1a46 0x3024316901f0742) (w 0x3c84200834317be 0x254c67b84e10a42 0x27440098a9b0c7e 0x256c6f1822e833f)))) (q (q (q (w 0x274229422f84ee 0x12ce07984b30803 0x350c522842714e1 0x31b41ee81e30966) (w 0x5941178cf9108a 0x19b4122812f0552 0x190432585db0bbe 0x1a2c31f85c70c7a)) (q (w 0xd0419f8c091676 0x33f44e8862d1526 0x8be4a98013033e 0x12ce2b987730cd9) (w 0x4c0cf8cfd0249 0x1a41f4469192a6 0x109c0048691194e 0x4bc124830908a6))) (q (q (w 0x8bc33884b30dee 0xcfc316868b1676 0x4c0cf89d10c7e 0xa8c336422f92a6) (w 0x1dcc6b8467192ba 0x19c62f58671025e 0x19c441c83e119d5 0x10bc04280050116)) (q (w 0x16f42b88a730972 0x31241cd83431d66 0x4c67e822f0c7a 0x19c60cf895313a2) (w 0x1a4645486ad10fd 0x2400bc0171591 0xd0c2b8867101d6 0x3124539839b0746))))) (q (q (q (q (w 0x67c4e8863d045e 0x194029422f8026 0x14e1d18b5708a2 0x12cc2f58aff0405) (w 0x15c475985bd0cfe 0x8bc4c6840313a2 0x19c60cf89530026 0x12c41f08a3914c1)) (q (w 0xa8c41c80530ce2 0x19b409780190406 0x17ac00b80570966 0x15c42de867f0b62) (w 0x13a42768eb30806 0x18fc0cf822f131a 0x254c4e880130c82 0x1c7c2468cf68027))) (q (q (w 0x35045d885a6802f 0x12e4101812b0012 0x27f42b2810d00da 0x178c2de833f121a) (w 0xdd459480170702 0x254c270837b091a 0x1a9c43d40538026 0x45c0294057917a)) (q (w 0x1f1467340538746 0xc2417e895b025e 0x1a2a0cfc1e712a6 0x27f4276819f0cbe) (w 0x16f41c480590b42 0x254c1bd83810bc6 0xe5409289d7002e 0xdd419f890d1652)))) (q (q (q (w 0xdec02989d70926 0x5c0d68ced0026 0x4c4a9833f06ea 0xfa44a18a2e802f) (w 0xd0c4a9898d0746 0x1f8a029c39b002e 0x3274388819f964e 0xe244a18a6f12b6)) (q (w 0x177c1d08395019a 0x2c7c2de85a100a6 0x121c6a1868b05a6 0x254c4c684410c7e) (w 0x5c1cd83430892 0x4341f440538026 0x350c02989d7080a 0x4c1cd83430882))) (q (q (w 0x2982029c953002e 0x1c4400487e3004e 0x15c4a18a6f1a02 0xb4c58f85a10882) (w 0x3344a984490d16 0xdee0f287e2845f 0x29bc4ad81a50e22 0x18fc6cd8027072a)) (q (w 0x14c1f0822f090e 0x16f46a182d3019a 0x2c7c220868b0b42 0x4c4c683430892) (w 0xe6c1c48953002e 0x33da029c3a10746 0xe6c029871f160e 0x18f462440538026)))))) (q (q (q (q (q (w 0x1c7c67b84e1090e 0x8be02989530026 0x348c2208b8d085d 0x5c009898d1542) (w 0x169e117805312a6 0x10142708b7f0e5d 0x14c11785a713ae 0x10744c0405392a6)) (q (w 0x231c42d80ff045f 0x24c3218647041a 0x122440a810d021e 0x1a9c23484410896) (w 0x48402a85e88b4f 0xd0c24d85bb079a 0x86c117405592ce 0x191c106887f109a))) (q (q (w 0x43408780930c86 0x112c24485a7100a 0x18c00480550882 0x14c379801308d2) (w 0x254c1f38b8116fe 0x1564eb8405002e 0x121c5c084830685 0x18fc5c04121880a)) (q (w 0x33ea117c01700aa 0x35406b83cd802a 0xaec66f8ce10e66 0x1e143648983142e) (w 0x256c3d481810f16 0x149420e89530cde 0x10345e783950d22 0xfb4009846912a6)))) (q (q (q (w 0xb4c029895f0d22 0x35469887e281ab 0x1a2c58f85a10bbe 0x32fc468864b0c82) (w 0x112421983ff18ca 0x484117863f14e6 0x254c009801700aa 0x33da02ac0550c7a)) (q (w 0x5c2438c9512e6 0x15438f801319ee 0x15602a871f0c7e 0xd0c38f848719ed) (w 0x4c4a9839d197e 0x2f9206ac055002e 0x1c7c20280d5015e 0x14c00b895313ae))) (q (q (w 0x2eac009412180aa 0x1aac3fa80550242 0x2941e6422f8fd2 0x285c66f8ce10e66) (w 0x2c7a1cac41d1306 0xe543c285870b42 0xe431e86910a4a 0x10cc24583ad1016)) (q (w 0x254c337890b07fe 0x484353838908d2 0x2f3c029895f19ee 0x354452801300aa) (w 0xe611787e90d5a 0xe45f186690759 0x8bc67b8afd01aa 0x5c00989530242))))) (q (q (q (q (w 0x275a01cc05500a6 0x207a090c0390c7e 0x34c08b882f0d4e 0x1a2c32386ca845f) (w 0x8bc4e4439592a6 0x17bc1ca8d01083a 0xf343218d16879b 0x13c20283e9068a)) (q (w 0x1bcc00380510096 0x121c06a83ad0e3e 0x11a41a08449088e 0x1541c480530026) (w 0x254a029c1210072 0x2bc206ac71f17b6 0x178c2b680d503ee 0x107c57e83c50bd2))) (q (q (w 0x254c38f849b080a 0xe402a80170026 0xe431f80530242 0x5e1bb8bc08027) (w 0x1e9a01cc72b0a0d 0x285c2518733087e 0x2102029c5870f0a 0x15a02ac1a300a2)) (q (w 0x1b4206acfa7160e 0x4867d38013160e 0x21e43538b071169 0x147c7d343cd9f4e) (w 0x183c54f8e3e881b 0x2014054884c8867 0x2054054885a8897 0x972241c44b0d4e)))) (q (q (q (w 0x1a54440885b01fe 0x213410d825c8917 0x1d34385848b0d4e 0xf341a5848308ca) (w 0x10cc10686430c8a 0x110422484690d2a 0xd0465f81210912 0x122e7d3848712a6)) (q (w 0xe542a8800506b9 0x5dc2b685eb02c6 0x30042c5812f079a 0x1a2c2d085bd05ee) (w 0x3341178d01182a 0x1d1455687510956 0x112419f84690e92 0x354090838f081a))) (q (q (w 0x122c3fb841d0a62 0x110465f8b3d0de6 0x254c00984470682 0x120a06acfa7090e) (w 0xf342448cdf0c8e 0x11a409080d51896 0x2cf4379848b0fee 0x4c2238441197e)) (q (w 0xd047d3848712a6 0x48607f821a81ab 0x129210dc4e118a5 0x16843a88c150982) (w 0x312c600841d0e8a 0xf3410d86f3071e 0x1b447d3846912a6 0x335a02bc0570026)))))))) (q (q (q (q (q (q (w 0x1a9c426422f89e2 0x1d34385825f10b6 0x4c4090848319be 0x86c2a886f30c8e) (w 0x107c298838106ea 0x8bc65f80570686 0x11a400989530d2a 0x15e7d387f701aa)) (q (w 0x19a206acfa7160e 0x254c06a84f1081a 0x274202bcfa700ae 0x15c2f780d59fae) (w 0x86e47587e880af 0x16478f405780ae 0x1f8a1cacbbb177e 0x19fc2f143cd9222))) (q (q (w 0x18b432e8a491cde 0x19b40b48b88881b 0x1a142b88ea70596 0x35220fc5bd12ce) (w 0x150c4fb40d5883a 0x4a469d8a891c12 0x302c687830d036e 0x14841e08b3d0b62)) (q (w 0x138425a8a6f1cde 0x254c4eb86f3022e 0x368a224c0570026 0x5dc02c858919e2) (w 0x1fc29282d10222 0x226444b80e90106 0x92459e830d013a 0x1a2c54985a10b7a)))) (q (q (q (w 0x292428e84530d0e 0x45c00983ed080e 0x1124206863f1fae 0x86c08d841501aa) (w 0x30b204ec95300ae 0x97c0ad82e3026a 0x1c8c3858775064a 0x5dc2c4878b0f0a)) (q (w 0xc0338a610592 0xd8400c8231047e 0x2a45168169025e 0x79c292834b04fe) (w 0x19b42d085bd0d0a 0x225c404882310a2 0x31546cf8ea71132 0x138449c83630ae2))) (q (q (w 0x46c04e852112ce 0x4c3378695081a 0x45c285864b0b8e 0x3f5c2f7895300ae) (w 0x354224863f0c82 0x2cf204ec21b082a 0x3e9a06ac5bb0b62 0x144716409d813a)) (q (w 0x39443f142e3800e 0x11260dd85e4880f 0x120e2b885db1069 0xf541a6803b0d5d) (w 0x1eb429083ed1c16 0x129403d80530982 0x1cf439585fd0956 0x161c3c28789142e))))) (q (q (q (q (w 0xee1c7864b0a4a 0x19bc01d863f0fe1 0x2747d38fd70b42 0x79201dc95300ae) (w 0x119c03387491e2a 0x2a41a5801906c2 0x249442881690406 0x292433f866d0c82)) (q (w 0x16840098e6f0686 0x27424185bb0b7a 0x3f5c31f88970a4a 0x15c10d811b1012) (w 0x14e01d8fa712a6 0x1cec1928bcd04bd 0x1d343a487230e16 0xb4c054834b08ce))) (q (q (w 0xfb4345885100f7 0x19b4290864104ee 0x2024029862d09de 0xec43a88970236) (w 0x3e9c31f84830d2a 0x254c02b821b013a 0x1a2c03d88568077 0x1484320827707da)) (q (w 0x14e31684ef0cda 0x29843a88d2f083d 0x119c00180670e8a 0x2a41a5801906c2) (w 0x249442b81690406 0x130433f866d0c82 0x14c73783431492 0x2264457811b101e)))) (q (q (q (w 0x4c34a803b10f6 0x120c2d885bb0b7a 0x86c04e8fa70c7e 0x314200cc95300ae) (w 0xc340788c6d05c6 0x250c595866d048a 0x138473786410c5a 0x16f42d884830032)) (q (w 0x254c02b81170026 0x86c7d38fd70bde 0xee3168b988033 0x3e9c02b840d0435) (w 0x1124521405392a6 0x19b47a486890bca 0x86c02b895300a6 0x15c45cf40538032))) (q (q (w 0x3e9c00c8053139a 0x27444a980570436 0x259c28e8c548033 0x38e4097405389c2) (w 0x1ee2b885ea80af 0x31ea02ac0550341 0x39cc336409d8b7a 0x6400987ea8343)) (q (w 0x660ab8c448027 0x3bc443389891095 0xb8e20e84a68437 0x26ea192c98d0d15) (w 0xfa46cb802517ae 0x4bc735842303ae 0x13d461983ad1512 0x1a1c3448be30786)))))) (w 0x15cc32e85dd1702 0xd363c38a9b0ae2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,123624987840968476690931730),(9,1572993),(11,70730757612093237240627401),(12,576496490592534576),(25,139104932995265),(28,15827788350986566361114),(29,1139547610761928917),(33,136352395354240),(34,74961887142613322904313953),(41,76473487400253688637006030),(42,8929278094396429271211),(43,6826106051974229491854),(57,874024356756316928273650507805),(61,1121528812326690992),(70,103366643761299),(74,47189460052425859839010432891090083866),(75,65288783476244755810246792),(76,516155),(77,1080987619922960590),(78,1139543211641249949),(87,76473708761179823164465352),(95,1058466873409658961),(97,9150620989088540393569),(106,76473450488742895968469198),(108,2139948428184489377798),(110,1035941724151701638),(113,1085468127255675049),(114,103372086837123639960862742),(126,37782510927659966860230685),(127,1116992773347090489),(132,1035941176878358592),(143,74960522092585459421347997),(144,1116998272919207993),(147,222104838832168),(153,31131758528153741401669642),(157,74962256289190918019350625),(159,10847144907794660253719),(168,100067437764751),(171,27717009470),(173,891425031574052344718489616454),(183,109963579162761),(188,626472622208528154501192302766),(194,13355924648406880313355),(195,17531121683048928624328710),(196,32038452901873012317683722),(197,6126025544605040431963892701560870),(200,1058442681200779430),(207,792727003308638254),(208,626472924513770026206316077240),(214,1085484072322023622),(215,1058448728716075162),(222,1085481323207401670),(228,3288653839),(229,7342831510231565632045059540516911),(236,596757829582516451991310893232),(249,4132304886632685076520),(258,824256598410469415),(259,131954281685166),(260,8634112159971199967296),(266,93694038682141518159069203),(269,6125867125761287662362824324538382),(270,34456525915544702910005266),(275,1094478076094898315),(279,9335169527061703041229),(281,38689795628727987945824285),(285,114852675792881974466011165),(293,1135041812513849533),(294,134700644655253),(297,480520577804869152488502464714038332555327),(306,8855491120847081283680),(307,842274847426166938),(309,139102986346675),(312,8670951612624504545455),(317,1842038771873669164),(323,11806492703664504217625),(325,1080947480969617497),(328,4543799555339025543996187421114382),(329,1085468127255666827),(331,8633913992795529773222),(332,70729023460506727251017897),(333,8929210522808490254475),(338,106115288629401),(339,9187347846801613250732),(346,7505387856700126030729720984199195),(347,1414163272303001642),(348,1414163272303001626),(349,1414163272302936090),(350,576493191252230170),(369,1558308699163549722),(372,12765561280206010277917),(373,837753100084912186),(383,1085464278494945414),(385,986402131404865678),(387,1139516821147631786),(391,1058472370162229387),(393,1058449279075877039),(396,1058472370161959051),(397,702645111263797276),(400,503678055741847056802576998222240935002176),(402,1139544860841803964),(408,1139544861982597307),(411,9298240006266692165771),(413,222656742391880),(422,626472924403053538464732152015),(424,103375185313602399072010312),(425,113809789468807),(440,9298240006267967209642),(444,626464155521392690510996947000),(445,93469629595694),(447,38689869415704284327288854),(450,9335137990317962666160),(451,8264843959344669630523),(453,27506161805062804009533446),(458,45338961450606342552805450),(459,32039633637626512138633243),(460,6774587278111916776881606179225670),(478,1058470171273437386),(486,1058448727910498350),(489,1504246261309063238),(490,1504246261309063182),(491,1504246261309030414),(492,1504245711217672206),(504,36271648864101102483046444),(507,15200693639617891115056),(508,72846488553454369890631867),(509,3542153209056389070920),(512,4949452702198146668784348896100498),(515,132503232192558),(519,6937198175856854931529769729851414),(520,123159598211278),(523,76473708761182573151494313),(528,4243124977508542398470),(529,76473450479738993235148974),(537,9150684072475383972018),(538,842273747041992855),(541,7627107077052457967525339045756980),(542,129205167079563),(549,864791194214334487),(552,114363102224523),(554,856730678146176996341057290266),(557,11806492736650255753272),(559,1860050425496748082),(560,188022394601542),(561,188022394601494),(562,188022394503190),(563,188021991850006),(575,1837521980254421017),(583,132502963167313),(584,9187577554574884929689),(586,136354476007629),(587,8486484121854260568154),(588,136354476007576),(590,2596455474971368998528150712025150),(594,1558296054712647754),(595,1558296054712647706),(596,1558296054712582170),(597,1558295504352788506),(598,68723839295536),(599,9003105606939358675099),(601,9187577559522083471529),(603,23287824446),(617,73148092607368896418365574),(620,1135030259722166361),(621,9298023790046486437952),(623,132503030833198),(626,1139531116543705242),(629,121510733349021),(634,139103053611165),(635,1139540462862213293),(637,1135028616763613340),(639,38689869415704834284912662),(640,12987642871347533578337),(641,1585333595798102089),(642,4243192539750364233750),(643,12765628834750780792858),(644,69520134529876093897367686),(647,74962293209700666021634215),(648,1585320401323098192),(649,1585337444088905816),(650,1585329197751697487),(651,1585337444088873040),(652,9187325328253854843050),(653,75264561540101164989128888),(659,61479310120983581885907971940762877992),(660,128655343083563),(661,38689426536200734379425806),(666,114852565058373786924490781),(670,891425031574052344718489354278),(674,8892380109248801398926),(675,128106460790951),(678,133056142303399),(683,100615649910926),(686,13208413748962376736809),(687,680124364347875382),(688,103916399558813),(690,132505044328583),(695,1121524415823773900),(698,76473708761182573487063239),(701,9187564045975697391823),(703,1117024664621293736),(705,6936818045462168944774),(706,63145347830456800377835441619514777626),(724,111225787599529900205940815),(725,33853944816841031007174696),(726,61147003124512628533347499552801423432),(731,9335110971468507898056),(735,1139531665762648237),(738,828762948696924295),(740,131956495745048),(743,316949224232501751111798472760),(746,8929070911222122463402),(755,75264524637605818181296335),(778,1085496717645291693),(780,103371422700243763445039126),(782,15033442429),(783,604188190085763268651303256211),(784,297140974715081595626671513649),(785,37480832969660159670714408),(793,16644243545),(794,9150688575525389566132),(795,467997858884264306003884032134),(797,136355885326525),(807,129207382007947),(808,1080969476101775532),(821,1080977721431433265),(841,27717009467),(843,8855419053355559501905),(844,28455206974),(855,213856219643910),(856,1035941727305842822),(857,148985033605126),(858,626472622208528145703354466485),(859,213308745809960),(860,213310893555784),(861,222652312666118),(862,224851335921670),(863,224853617901608),(864,8634008574435555172495),(865,3449143),(866,109412398870107956041179215),(867,576514084792041534),(868,3547451),(870,13208337187767436369967),(871,3099395317540793450536),(873,13872496536165609381943),(874,3514653),(875,11806479223652350410805),(876,38690238436154151035953181),(877,623997044324487282614945054891),(878,220455571390504),(879,28992077886),(880,91276187042908412123127846),(881,1747432393037717551),(882,162181455118376),(883,164380478373928),(885,120409074057386),(886,38688024574640084908064782),(888,8855274888140710928435),(890,3547439),(892,70729798237272470224715911),(893,6899911046515867697286),(894,15235178663),(895,614091105900292572028834799814),(896,8486186851289478258712),(897,96768767647783),(898,40213893525861084426401216250113294383),(899,34760196396652087292125209),(901,3547447),(902,316932297389292601654705995802),(903,3416379),(905,5132066197616804036663893900624056),(906,14020088512500852293692),(907,579425459663898580501503492230),(913,3547457),(914,3187015),(915,3099395317538511470598),(916,218258695880776),(917,3514715),(918,224306009833544),(920,130307833077937),(922,3383631),(925,3481935),(926,3514703),(927,132505110650929),(928,11806479192865622130736),(929,3383639),(931,38689869460746877066993711),(933,3514711),(935,2842945),(936,3416411),(939,1058466323049701515),(941,1085496717980950733),(942,8633913996085943459883),(947,8596691704486682132559),(948,193522167455824),(950,111228887008355488753393767),(951,8892366585255309992070),(952,103372086810108639601950742),(954,3449191),(955,3481959),(957,33853797224871843798024232),(960,3383659),(961,544988887400448062),(963,76473745654661373580927152),(968,200666509836360),(970,7674777889749484298379),(972,37783101309053563100954672),(973,856725237389638869256136818714),(974,139102985822269),(975,8670987647470515396778),(976,13355924648408021327914),(977,1117015859333111863),(978,7637740269920173834383),(986,563003285842886718),(988,614085967374912069239392911422),(989,116009685147786),(990,123709890977992),(992,129206576603275),(993,222659225526348),(996,4612231017210392854588),(997,4722929496601989447742),(1000,576496490592567344),(1001,3383667),(1002,15200693646216236204092),(1003,28186771518),(1004,1053957225595887754),(1005,38689869442725882091921470),(1006,8892389113699277291697),(1033,1139543212648112304),(1036,842270998598467723),(1048,1008927827197239452),(1049,7084401006900166336668),(1051,105565331505215),(1053,131954280636463),(1055,626468388938756412872705859722),(1058,1089991520239968395),(1059,129204093018158),(1060,1558357079218675738),(1124,8855301932278463569979),(1126,105564794134577),(1127,12322934004627232383050),(1128,14832836817),(1129,113813011112078),(1130,109412615340170),(1131,8265123242997524987979),(1132,9150621011627119288416),(1133,9150621011629736509529),(1134,8486340029207381065789),(1135,9150666047626010296409),(1136,83571004416057),(1137,3449209),(1138,3088705),(1139,105561236906039),(1140,8965964399368870273158),(1142,76170370280882236046180414),(1143,138553095626845),(1144,38690090862204860565749816),(1145,109412029908191688335450154),(1146,71031291808897980798419078),(1147,83022926962826),(1148,891813340661211182),(1149,4722911482202137542712),(1150,38690090808142421100380185),(1151,792356585258758943291015151664),(1152,576514084523606078),(1153,1523775),(1154,38689869460746876463071270),(1155,8670811988390866796691),(1156,1058466873409667279),(1159,38690090848697359413002288),(1160,1058448728514674830),(1161,37480722275684918531293224),(1162,91277699689437103546294314),(1163,102814672461867),(1164,1441214007528063023),(1165,8855419025868775497821),(1166,28723642430),(1167,9298086840439994327101),(1169,8486322025257252274310),(1170,1085495068646342832),(1171,105565600006207),(1172,11142315338119512449038),(1173,1585337445699559504),(1174,911162559004888571988586995760),(1175,1094477525801844870),(1176,11437526296992653131814),(1177,12322906983029065515087),(1178,227808473316528056540720521230),(1179,139104596893867),(1180,8154325639884241059904),(1181,1139543212648366288),(1182,7490080713748104462364),(1183,11806492730053185994799),(1184,1139543212648317130),(1185,120960977641619),(1186,846779546699489450),(1187,316950433453550340663233151036),(1188,864791193610469439),(1189,11806492703664571375664),(1190,3514721),(1191,2892097),(1192,139101174472872),(1194,76473561110659443088392348),(1195,3383643),(1196,34156102444244244965580829),(1200,3121499),(1202,1013431426891784399),(1203,139103322218696),(1204,8965964399368870363290),(1205,3481903),(1206,113809252540550),(1207,9298244509318174343337),(1208,9335110970919221846163),(1210,120960977592459),(1211,986388935453499547),(1212,3383607),(1213,9298240005718076661856),(1214,73450877460084016599351430),(1215,1085463728806281351),(1217,3449175),(1218,3088727),(1219,579425459663898567307363958918),(1220,4722830383871055749134),(1221,8634112168221497196715),(1222,139103053766856),(1223,1117015865104736310),(1224,2892119),(1225,3416445),(1226,9150593972441799458873),(1227,869293696008708268),(1228,7121294495597676847276),(1229,106114953126063),(1230,113811266068650),(1231,824254950485975182),(1232,792338148881836467957459828792),(1233,120960977100942),(1234,1139516821147631770),(1235,29319845722916825541869616),(1236,120409073827982),(1237,842269349062525062),(1238,102814740201606),(1239,12550627462),(1240,1058448728581857446),(1241,96217603424395),(1242,102816082477195),(1243,8855473083357954695207),(1244,1008911881861857343),(1245,113811198787734),(1246,1085473625686343855),(1247,1630433370859986986),(1248,986402131471908998),(1249,120406926246022),(1250,1585337444088905808),(1251,2892111),(1252,3357703783267290365978),(1253,4243165518152600174618),(1255,138554573062273),(1257,136354475286653),(1258,136355549806721),(1260,542280306608377477140784988298),(1261,1040432130981970062),(1262,623996742093032377856596467912),(1263,1089997568291422291),(1264,23690477630),(1265,562985691710357533),(1266,8486340029205837258813),(1267,8929061886975671803965),(1268,842269348726947979),(1269,1089990969476669504),(1270,93696215596106098189680687),(1271,623996742093032377855321178280),(1272,8634085096041432768608),(1273,102816149790859),(1274,932347939015483531),(1275,9150670557827942449320),(1276,4722780864068645797914),(1277,1117015865373171770),(1279,3481969),(1280,13651108587333000847410),(1281,1135030266030686301),(1282,8892371093803075444872),(1283,129206173802669),(1284,1013430327178821832),(1285,131956429463761),(1286,927825094242934862),(1287,76473708761182573486997692),(1288,1040445877024571527),(1289,1116994424628682904),(1290,8929070911221921120426),(1291,3449203),(1292,8634058125027579388042),(1293,8634058125027579117706),(1294,132502963200105),(1295,9298244509318241452204),(1296,76171219020309195453202601),(1297,576514084792107070),(1298,623996742093032377854448730280),(1299,623996742093032377855052742828),(1300,8634062630277010899082),(1301,846779546565034131),(1302,864792845160399020),(1303,113809252540554),(1304,8486484158686758821927),(1305,911198831170329092483483123760),(1306,4722911475605067776056),(1307,1135033563760001095),(1308,102816753819802),(1309,130872714015405558066536474),(1310,98967926169768),(1311,819739804778479755),(1312,579421832517504857892661411992),(1313,101716906614956),(1314,8633918497494601515146),(1315,828762947891413043),(1316,132506252378321),(1317,1918659564040838266886),(1318,32340684347767820887670790),(1319,13872496542762679066649),(1320,3416435),(1321,4612231017210124419128),(1322,9150566911255912357917),(1323,4722645736836559159318),(1324,100615448510598),(1325,12282159242),(1326,936862532081139847),(1327,13651153631026661179442),(1328,8633913992245169733770),(1329,1630433364417462346),(1330,76170591763467142023053466),(1331,4611978784841981575194),(1332,1116976274834137143),(1333,76171218835662161023672476),(1334,9150639005139001606187),(1335,120960977617083),(1337,132505379938511),(1338,10334953487),(1339,13208332681418425950255),(1340,129207784136843),(1341,123158255108120),(1342,1058466322848465038),(1343,8892393616199191724208),(1344,129207784038539),(1345,4722911452513108901913),(1346,96718788480624496822640688),(1347,113643749955255696299327544),(1348,1139543212648317098),(1349,27918336062),(1350,932356185352691847),(1351,1058448728581857422),(1352,1139514622124327080),(1353,1139544862318485724),(1354,103366643605651),(1355,4722911482201734832153),(1356,96217066496138),(1357,2040035),(1358,16242204855),(1359,1859767),(1360,1139531116342493384),(1361,1117027414004408500),(1362,7708172398800220013494626989596701),(1363,38690238400125353480118301),(1364,139100838338653),(1365,990912328639144083),(1366,3481963),(1367,139104060407989),(1368,130303873360014),(1369,103915594293390),(1370,96218677321870),(1371,136355885252787),(1372,1504253408134668358),(1373,9335169527061367455956),(1374,11585073225236054728730),(1375,3416427),(1376,67706708771828323725066298),(1377,139104060145781),(1378,134706416476306),(1379,562985691509047338),(1380,1085481323139809415),(1381,1103514961828012178),(1382,4722888963654916128830),(1383,10268893322),(1384,13355960682153647882282),(1385,4722848401019082522671),(1386,1135026963334570077),(1387,13892706350),(1388,1843224),(1389,576496490391142429),(1390,1085491220020134095),(1391,70730204164734479723012267),(1393,1139544860908855483),(1394,66524816007216),(1395,131945757810735),(1396,131953072807985),(1397,544988887132012606),(1398,14020088508102268911676),(1399,563012080190840879),(1401,38689869460746876731506730),(1402,113810661916807),(1403,986404330495197326),(1404,13577366650333239574576),(1405,7084252354570109820987),(1406,121510599155912),(1407,114363102478511),(1408,1080969475833340072),(1409,9150670557827942711496),(1410,7084401006900703273116),(1411,136904298930380),(1412,121510599188622),(1413,7084387452663326171179),(1414,13872528070710124806169),(1415,1058442130840731787),(1416,1914089222441615402),(1417,76473524289237686672859340),(1418,9335151511563212128460),(1419,123709286916303),(1420,113813011087535),(1421,1094477526070542490),(1422,4722645732437975711782),(1424,4243165518151660650518),(1425,13577312604388663763017),(1426,1139539913039519898),(1427,792729753094414482),(1428,1058466322915647686),(1429,1139544861244612796),(1430,120410617782426),(1431,842274297670394003),(1432,576493741612023834),(1433,12987624804170586660956),(1434,3578961118364252373021),(1435,38689574245281106435366974),(1436,4612122917624525439038),(1437,139104597278893),(1438,8634067138824709456076),(1439,11806479192865823457309),(1440,936862533691826311),(1441,9298244509318241820880),(1442,120409141239986),(1443,96718788228421268221132829),(1444,544997681681326127),(1445,9187577554573475643545),(1446,13356005721448725102666),(1448,4722803380417381056534),(1449,134702725243050),(1450,12765709902292852490266),(1451,114363102093451),(1452,38689205310399632647012378),(1453,1139539913509396685),(1454,1139539913509298381),(1455,136902151184556),(1456,62126769537071),(1457,13577348635934797389872),(1458,8043618171438351753274),(1459,4722884429816101527578),(1460,8670987639222433071242),(1461,4722929486155286560797),(1462,38690090848697359949873208),(1463,5111781311527983705351631355232316),(1464,103371644061172647422713878),(1465,1040428282691272873),(1466,37782510846594071841153046),(1467,106394770402113081545064545),(1468,4722875442959758254142),(1469,114363102478471),(1470,71335294263840300300902575),(1471,1085491219147604103),(1472,1035942277397692616),(1473,114852565094406981922807837),(1474,13208413754460270772294),(1475,66196141802131443843530774),(1477,936862535235461255),(1480,8671005666267071373512),(1481,38689205310397982842601494),(1482,1139544312226996437),(1483,8707921672962785788108),(1485,1139544312227045589),(1486,38689205310399632647012426),(1488,36573880323514957748928556),(1489,851278747542053002),(1490,98416425255046),(1492,36574286084320138648584217),(1494,129204361674891),(1495,1053937981860438171),(1496,1053958323832209555),(1498,1035911485299933273),(1499,235851150311446),(1500,1035948324778795213),(1502,76473708761179823231574216),(1503,34760417753075722844979226),(1504,8634058125577939419334),(1505,9298244509316563935374),(1506,103366643826845),(1507,1842040971433844776),(1508,12416393279),(1509,123707943551004),(1513,601701730873113600380110192774),(1514,596758433233301074223645048888),(1515,981886983818403975),(1516,1139540462862344379),(1518,1035927981128999055),(1519,76473745650166570851860680),(1520,34760565385583354886971471),(1521,8486439136441965019275),(1522,579425459663903088503338655944),(1524,113811735634063),(1525,129207784521837),(1526,9150670554525783621741),(1527,1139544860908806301),(1528,9298240006267967611082),(1529,76171182131347190535807180),(1530,1540284404378034201),(1531,1121528814205608112),(1533,594282251514012639668725186702),(1534,76473450479738995181469900),(1535,63140926257732844179407098236942032968),(1537,128650578813027),(1538,71637525817823699488276651),(1539,534850550051423518200377278598),(1540,9335174027361318961352),(1541,1139543212648267957),(1542,1062978719844114637),(1543,7627077366491404415415201427030088),(1544,1008927826593300680),(1545,8597218666330316988586),(1546,9335169527061367455961),(1547,9150670557827942645841),(1548,32038674276311596202786826),(1549,132506990485703),(1550,132506990485680),(1551,106115557187752),(1552,1094478076094660755),(1553,100953792421929644641083406),(1554,130305953980587),(1555,626472924439766858985140256943),(1556,12987084341976249262157),(1557,1630361895557636173),(1558,198465338834984),(1559,12987016787981838704669),(1560,8080516178031825715357),(1561,1139543210836074669),(1562,188029843734550),(1563,7600842269375960531078),(1564,76473192009122789901680778),(1565,1139516821147566234),(1566,132506990739537),(1567,73146911988722182323912850),(1568,8929066404872709161106),(1569,1139543212648243401),(1571,1085463729074946187),(1572,1089992070801293514),(1574,1058452027854921882),(1575,9298244509318174605513),(1576,73148646149313139567640714),(1577,73148646153823889913397452),(1580,25569525822),(1581,139100906021032),(1582,4722848400468722704410),(1583,38689795628726339617996814),(1584,1139544862318362829),(1585,1085496717980852429),(1586,136903761952921),(1587,76473450479738445022986409),(1588,96718788498665283812450333),(1589,136901614207129),(1591,1441220604597854256),(1592,1139539913106481325),(1593,1139547609687875765),(1594,986391133134340230),(1595,8670811988390866698375),(1596,6936818045460759527558),(1598,11437499272096421175334),(1599,864788446912536744),(1600,1504317179809054790),(1601,103371201222221288081719318),(1602,842273747645841542),(1603,842273747646120104),(1604,130306826453197),(1605,70730241049204429214081162),(1606,1139544862318100653),(1607,1085473625619234989),(1608,614087779804550414239657631808),(1609,5111642646223656232253289531670670),(1611,864759854173741120),(1612,6899893027717902352523),(1613,990912328102002771),(1614,8634112168222302503083),(1615,1058470171944280203),(1616,1103511116020621519),(1617,1089992070801252557),(1618,1121523865061097589),(1620,8523238031402606968974),(1621,9335169526511544565977),(1622,1040445877025063113),(1623,69823509795508911151956103),(1624,1842034374364004401),(1625,767558189680284468151704805398),(1626,1035951623917658314),(1627,6899906538517656944782),(1628,1094495119531794579),(1629,113643749973274493660364825),(1630,1013431426086387854),(1631,1139543212648243404),(1632,9298244509318241714379),(1633,9335137998015349399721),(1634,1094477525197996179),(1635,8043645193034236928064),(1636,76170997623352613229904026),(1637,205064556347464),(1638,4722884447410435112986),(1639,1558308699096301594),(1641,9335137998014611202235),(1642,9298249013467222335693),(1643,9335169527061703000269),(1644,130306356682952),(1645,626472622208523650349258932396),(1646,936862535436583047),(1647,1540294300586934294),(1648,1540294300586934342),(1649,111225898316026437949849648),(1650,1139544860908789941),(1651,132503030800430),(1652,3394610782213591580694),(1653,1089991520575709326),(1654,9335137988668561154249),(1655,581900130853547722570575782056),(1656,2974031),(1657,995415378242396298),(1658,8892375600151817486536),(1660,1139543761330069661),(1661,205060126621702),(1662,9335137992516986142927),(1663,37782916796574629567627293),(1665,515045625596326953935000191002),(1666,131953543487662),(1667,13429788193594314203180),(1668,1819489987075645487),(1669,120410617757883),(1670,102816485294234),(1672,1049465718582927530),(1673,1058449279075868826),(1674,119861331779730),(1676,120406792102030),(1677,1040440927142142094),(1678,626472924402976965725456310443),(1679,1040430481714544807),(1680,896312544523829383),(1681,120960977551507),(1682,1139543211641364653),(1683,9335169527061702738093),(1685,114363102445743),(1689,1094478076094881962),(1690,8670987648019868237962),(1691,31133418919787753877528598),(1692,109413622153383),(1693,139102986313901),(1694,896316391606640786),(1697,1139531116342476954),(1699,896344759033901351275193958474),(1700,9298023808193931870364),(1701,9298023808193931911324),(1705,36271907132035531643879464),(1706,130304208887976),(1707,50179614501320403205255507223513284614),(1708,8929066404873044705419),(1709,8892339547163059257496),(1710,9150620988537844391975),(1711,62478746408992874280828898642691358776),(1712,13651113095329869160503),(1713,8855446083207043825806),(1714,1878064824006098994),(1716,129666223386726824151810070),(1718,11437499272096421175318),(1722,1135009371148263485),(1723,11142617080943813640206),(1724,100953940049925979601756174),(1725,120410684416142),(1726,139102919409821),(1727,100065759912075),(1728,100615649869962),(1730,133055739748498),(1731,8486511180284925698087),(1732,84122774159498),(1733,9335146996416699236506),(1735,127007553347719),(1737,1053963823470960778),(1738,8634058074443668545626),(1739,128108541304966),(1741,126458401448070),(1742,13651113095330943262770),(1743,1121528814205796553),(1744,129207784546474),(1747,569514685130430389350961315975),(1748,12215238719),(1749,8264843975289668640829),(1750,1058469622188712090),(1751,11677458487),(1753,1085496717980573866),(1754,623989789920938291659305222299),(1755,12322934001327489499150),(1757,29319808793404828972982298),(1758,76171182140359338062487722),(1759,38689869415704834284912666),(1760,11745247375),(1762,6936818041062713081990),(1763,103366643761291),(1764,846779546095444138),(1765,846779546095444141),(1767,9335169527061300076717),(1769,102814606057614),(1772,986399381686542483),(1774,8670951612624236003466),(1775,1581152),(1776,102816753819818),(1778,76473487157030168680571050),(1779,1040445325188653191),(1780,102815948431406),(1781,9150287705671201398812),(1782,6862977020473640075402),(1784,9150566928848098377817),(1785,9335169526511208620205),(1786,1139539913509036205),(1788,6899893027718841974926),(1789,12886392895),(1790,1053925883809448025),(1791,833262149740863630),(1793,10402971711),(1794,8486484144393913065499),(1795,1008891537675518010),(1796,1139543212648366256),(1797,12322906976431257542726),(1798,96217603424391),(1800,12886327359),(1801,12885418031),(1802,120409141239978),(1803,842274846687953050),(1804,73146948904731627220058258),(1805,7600864798369482096774),(1806,128648968003659),(1807,981884786002575423),(1808,9150404784419448447030),(1809,1008906383766847551),(1810,106114751733806),(1815,1139547611231781052),(1816,8486321992267675230262),(1817,3579082729849386164246),(1818,9335151511563211866284),(1819,626471413208682846405227020459),(1821,71032730812578761746538634),(1822,1058470170803527855),(1823,74962403921718345498804402),(1825,38689205292379185615396889),(1826,981890284097585215),(1827,1135012671428460607),(1828,12885418039),(1829,623994626140594960057253593254),(1830,96768768532615),(1831,1085466478122492072),(1833,1139540462124204220),(1834,130304678682797),(1835,1085496717980590253),(1836,1085497268139139241),(1839,111225640025577860217970735),(1840,1139516821147680944),(1842,9187564045973885362352),(1843,1121528813870096557),(1844,38689574240771459292577806),(1845,1139547610761617589),(1846,9335174003719671251113),(1847,1085491220020134100),(1848,1139544862318485692),(1851,990912328639144093),(1852,13355929156955920621615),(1853,1040427732398391434),(1854,1058466322915647630),(1856,138555109933185),(1857,1116994972370542650),(1858,1116992773347287094),(1859,113643749955257346237980728),(1862,891813343278465159),(1863,123155503849561),(1864,136354475475033),(1866,927825092632322126),(1867,1053965468308422745),(1871,128104850071694),(1872,8634058125027780444298),(1873,9298280541963685331113),(1874,6899884020519520125071),(1875,1121528813467541680),(1876,119857237205085),(1877,102814404690054),(1878,6936818041062713122950),(1879,1139545409590984885),(1881,1121528814205788361),(1883,1080994218401956011),(1884,128657693171867),(1885,120410617364573),(1886,1049437680969285774),(1888,13208386729564038815782),(1889,1058466322848104590),(1890,74960522106096258035064984),(1893,792729751819272330),(1894,130305752514731),(1895,9335169527061367193780),(1896,1049465170437791912),(1899,1612345298024783910),(1901,12618117945200270843926),(1902,5132063722038993922395282962063532),(1903,626472622208523650349258932401),(1904,9298240006267967250602),(1905,120406858768467),(1906,1040437628540108969),(1907,8080516174183870578843),(1909,8671010152272834715817),(1910,1139513522210095258),(1911,846779546028318867),(1913,8486430115490425069607),(1915,9335137998563024797872),(1916,126456051392551),(1917,792729753027199111),(1919,1824026575072108616),(1920,8744598960837414461610),(1922,1837537373954220104),(1924,1914089222441812010),(1925,932341891634380939),(1926,1058466873409659027),(1927,932345739992227975),(1928,1058466322915647623),(1929,986402681496125579),(1932,8892389113150192607367),(1933,5111783787106199810167835981381839),(1934,9150670557827942711495),(1936,1035951624051876045),(1937,37782510950181812616658984),(1938,11437733493362508881970),(1939,128104380047494),(1940,11806713414681264357435),(1941,9335137998015349260457),(1943,1013430876934668495),(1944,1139543762806513837),(1945,921139219441970303187357696050),(1946,9187577559522083152025),(1948,1139547611231649980),(1951,9335174032310597722319),(1952,1139543212648169648),(1953,8670987648569691422859),(1954,309514329703889416103032922159),(1955,129206173704365),(1959,1139543212715114672),(1961,131954281685039),(1962,13429788193594314154028),(1963,936862535235256395),(1964,1010270902270517682980094640178),(1966,7261399777570449922909246547361830),(1968,1085495617529675945),(1970,9150404801458388541468),(1971,13651153631026661253170),(1972,623994626214584604382704558251),(1973,1135026959375073342),(1974,76169411027718040785748122),(1976,932341891634348167),(1977,129205167022126),(1978,96768164479022),(1979,13577884572536791695408),(1981,96768433111086),(1982,6789090952341407989849),(1984,13208332681419029930031),(1985,842268248410013742),(1986,85770296107069),(1987,932341341542989959),(1988,16643792985),(1989,136351656190009),(1990,138548934877277),(1992,131955220553809),(1993,106114953125934),(1994,102816485367922),(1995,842267148361449518),(1997,864774697849135168),(1998,100065759207481),(1999,10200997911),(2000,10201342041),(2004,136343804387383),(2007,96723215973956399202287676),(2009,1062978719373934731),(2012,138542827675707),(2014,85766269542459),(2017,6490995067489639504846908025143343),(2020,1094478076094881946),(2022,9150512902143969075257),(2023,1139540462795194525),(2024,109411734719758510718410799),(2025,1666395090623094834),(2027,2039922),(2028,9298244509318241558704),(2030,1824007880823758854),(2035,128105185681579),(2036,108203104088588605979025455),(2038,1823988087198466058),(2041,7626800101776549144912080545464376),(2042,9150639005135377129515),(2043,16644055137),(2044,9335151511563211907253),(2047,8855491099955487432747),(2050,1139543209829400749),(2051,9150422813660022513722),(2054,9298275989428407902297),(2056,1134990677303369817),(2057,1035911484024823897),(2058,103366643761309),(2060,71032730817082911062605962),(2061,76473450479738993033724076),(2073,56524034350027497285066891),(2074,1058470170803527819),(2076,1103514962096447634),(2080,9298244509318174482601),(2081,1080994214576505000),(2083,1035937327380496551),(2088,9335142502161846821044),(2089,76171476923427309207920729),(2090,113809789468811),(2092,15435685959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571237 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c75c8a3f0759 0xd84036820286c3 0x19b412282a30d16 0x1e1c320812b0c5e) (w 0x178c2dd85bd1276 0x25ac10d4361869a 0x2434c8681011a 0x1a43f18a2d0cda)) (q (w 0x1644a4806d00c6 0xf9a10dc1e70026 0x103656f821b1482 0x103220fc41d08cd) (w 0x16ec3c385bd0c82 0x18fc1a6893b0bc6 0x218c59a8822881b 0x1f444f3841d112a))) (q (q (w 0x260c55f84670396 0x28c08987d71516 0xb4408888370fc6 0x1c5ab89230456) (w 0x46c1f383ad0006 0xd141b0840d0436 0x16f42dd8adf1782 0xd3449d85e30b42)) (q (w 0x18f4009878703ce 0x12ca1a6c63f0c82 0xd8609789a30cfe 0x4bc1a1862d0965) (w 0xe8c1b080091592 0x17aa1b0cbb907ce 0x262c09785730436 0x18fc320836100da)))) (q (q (q (w 0x250a1b0c5b1069a 0x288a206c343131a 0x1f8c38280191f36 0x694260821b1246) (w 0xa8c51c868b124e 0x19b40f38277048a 0x3ac20685710bd6 0x190431e80130012)) (q (w 0x18fc1a68bb919fa 0x86e1b0862f0b62 0x114a224c0631e25 0xfa4124802515ee) (w 0x1a41a1898d064a 0x18bc10d856516f6 0xd342248bb906c2 0x3acc604421b8c7e))) (q (q (w 0x9242de821a8493 0x86e31f834d1772 0x1c844a689c50fdd 0x92600987e90652) (w 0x21dc4328b471049 0x1b1c3f743258026 0x10141b0c3ed069b 0x55c38c44838026)) (q (w 0x396433644898652 0x249c241448b8ae6 0x122c320812f05ee 0xd32241c6850d06) (w 0x4c24182fb124e 0xd361f684050c82 0x35fa1b0c01306c1 0xc06e9055018a))))) (q (q (q (q (w 0x101441b8360818b 0x177c72943618c82 0xd341b08403133a 0x120e2d88e5286c3) (w 0x3140b28d391435 0x263468e871303c6 0x120c320806d1e7e 0x32344c5448b8806)) (q (w 0xd84241848b1e7e 0x1a2a1a6c403069a 0x20dc12443619e7e 0xfb420282770386) (w 0x3cfc1b081a105a6 0x682124c34d0c82 0x3163208f3f018a 0x1a1c2de85df00ad))) (q (q (w 0x3cfc0d082450cc2 0x9243f1405780da 0x9261a6836100ae 0x24358840d0759) (w 0x72c0788320869b 0x1c6450b8abf0652 0x4c0ab87d71516 0x114c08281248643)) (q (w 0xd3400283210862 0x168413b82d30552 0xbf40e541058d0e 0x2afc1948877198e) (w 0x10340ab8a8b0e32 0x18f40978105145e 0x9142d085bd14e6 0x2a4c0d0868704ee)))) (q (q (q (w 0x15c41b87e31e7e 0x13041b080c505a6 0x101400986410492 0x18fc10d83ff0806) (w 0x165c1e08b9680af 0x4160fb8dca818b 0x2a2430a81b70d19 0x15c3f541a18b7a)) (q (w 0x72e147880680af 0x15e210dc9ff0d31 0x3f34439424982da 0x644ff892c8643) (w 0x1d2c233434d8d32 0x103626084a686c3 0x2a2a245c1ed0031 0xe8425f44a39aca))) (q (q (w 0x169e58886988967 0x17aa2edc4c70a25 0x7d46e446158ada 0xd7232ec18d05de) (w 0x2ab434c40218042 0x1a740ab87d486bb 0x2f740ef46698b46 0x244115467183c2)) (q (w 0x17540dc8ece8d03 0x1a4603b821c8d07 0x268210ec2350439 0xfd428b42358332) (w 0x1a2c3168b168d3b 0x53c7c346cb8a42 0x90c1538cda8da3 0x38d2153c18d1c6a)))))) (q (q (q (q (q (w 0x2c02374c12d0c5e 0xf7c2a846f38256 0x7921efc1e30bd6 0x2d4c34446f78f4a) (w 0x15ac492470585ee 0x1dea388c96709de 0xdcc010471382be 0x51430a81e30aa2)) (q (w 0x3c0450f40218ada 0x95429e43738bca 0x1c7e39e891c8a7b 0x39ac1e585dd1695) (w 0xfa21e5cc730c5e 0x169a0a8c55102a2 0x2ebc16445a7871e 0x3da41b945dd8596))) (q (q (w 0x1cbe0748b2686e7 0x1e6a14fc29f1379 0xe3c255473393d6 0x213c42b8749883a) (w 0x316433e477390a2 0x1e165e982c88ef7 0x2f9200bc33d002d 0x74a3c3cb810786)) (q (w 0x2e1443c45298a52 0x2c0c2c78b808f13 0x1cb23c5ca9b0a5a 0x21523cdc46b08e2) (w 0x1e9642d86a3150e 0x2e923d3c71f1265 0x1ea648881af0046 0x1eb632185310aa1)))) (q (q (q (w 0x11d428b899119bd 0x178474f857e8f8b 0x27623eac63f0aa2 0x1b1a41ac06d01e2) (w 0x79241bc69f09ae 0x153e03689230a9e 0x247236cc6130db1 0x21061a58839976e)) (q (w 0x1dea475c4291451 0x184c3e5477b85b6 0x242e13782d08f97 0x9d21cac38f0729) (w 0x1344414490d928a 0xd742c64921917e 0x21bc140885e86bb 0x16ae1df85aa924f))) (q (q (w 0x24b621e819d187d 0x16841328c1d09d5 0x5dc305858b0972 0x79c16982cd0596) (w 0x214c4558ae50652 0x1c8c4ca887701ce 0x26e434c8aad0dbe 0x18f44e988a50c8a)) (q (w 0x24c2073c389022a 0xb4c10683270392 0x1441ec82cd05a2 0xe2444383af0696) (w 0x8344f6883c9267 0x14402582d11246 0x228c31e88ab0006 0x20f632288530c86))))) (q (q (q (q (w 0x1744236847707f5 0x229c13288d916da 0xcf41d883c113ba 0x24cc1e7883d075a) (w 0x21dc42988ab0cde 0x1c8c48e873d132a 0x55c3cb86df0e16 0x18f44e986451372)) (q (w 0x37c1d8c6431146 0x2672073c11501ce 0x162c71181e702ee 0x27fc5568a8b16c6) (w 0x280c25487550ea2 0x3a04453826501ce 0xf145ec8b03115a 0xeb41d7833d0782))) (q (q (w 0xe24066804f1d72 0x228c31e88ab0c8a 0xfee45288950c86 0x34ac0888025130d) (w 0x19143218e2300da 0x19f448b858a88db 0x55c34c87c7155a 0x9940738a0308da)) (q (w 0x2f6458188ad1d02 0xcf41e183c1078a 0x18f41c483ad075e 0x39e1fd88a50c86) (w 0x27ca132ca8314f5 0x8341328e23066a 0xb3461d82d11d02 0x22ac1fd80e700a2)))) (q (q (q (w 0x39e32288530c7a 0x1a1c45386111abd 0xcf41e183c5015e 0x24cc456883d075a) (w 0x21dc42988ab0762 0x247439e863d132a 0x1edc36f870b0e46 0x4c32289b902ae)) (q (w 0x99632188a301ce 0x184452b820d1c7d 0x23645b6865708b2 0xf041e28b03114e) (w 0x12ac1d68415067a 0x1edc13280cd009e 0x265448e81570e56 0x225407380131372))) (q (q (w 0x214c31e88ab0712 0x39e32188a30c8a 0x1804165863b0971 0x17e2132c63d0c06) (w 0x16f44fb43af8c26 0x19c43f143b18252 0xaf610b82bc87f7 0x15420e6c1ed0399)) (q (w 0xa143fc435786ae 0x19043f2446d8fbe 0x11de147827f0ff2 0x14b41988591060d) (w 0xc1e32185ff0c12 0x15ea2c8ccbf00ad 0x66c2cf457b8b66 0x328454945d1874a))))))) (q (q (q (q (q (q (w 0x18262018a73131a 0x28a231dc3a11e85 0x20f600380f31762 0x24ea016c02d0195) (w 0x32a48bcf4102da 0xaa4217808b010a 0xcfc19e802f18ca 0x7840b18910805f)) (q (w 0xbf480a42a98332 0x250e54d85989267 0x371a4a2c2fd1789 0x111c4aa4949833a) (w 0xfb41a28b5092a7 0x25767c887ee92b7 0x87c0718e4f03bd 0x222c500888892bf))) (q (q (w 0x228a447c885111e 0x141444a496393e2 0x3b8c23145059152 0x25ce3eb89831446) (w 0x107a4c0c1ed15f1 0xbec2df441f8696 0x86c2ec45bf89e2 0x22746ce88988437)) (q (w 0x27366ce88289373 0x141645489630a09 0x24724e8c06313d1 0x229a4e9c0131c26) (w 0x10744dc49d78516 0x2dc444249b98bf6 0x279e6d5887693b3 0x16624f4cf850ff5)))) (q (q (q (w 0x1a9447849eb8332 0x27c627f889a91e3 0x385a4fec36d07e1 0x2a45ba4a3f82ca) (w 0x78c0fe8d629483 0x3ac3de8009004e 0x2c6425f84b501de 0x390a538c06d11a6)) (q (w 0x464432880305d6 0x1fa434a8099023a 0x26ea53dc345062a 0x29ec07881191a7a) (w 0x2c641288a711af6 0xc543f48aff07da 0x2a42324a7180da 0x3a42543c47514f7))) (q (q (w 0x941af8b510c7e 0x4741a286950146 0x2b7e18a87e90232 0x203c4088af9102d) (w 0x1d943a189ff150e 0x1a3450189c50ebe 0x79c0fe87311ac6 0x7940f189110586)) (q (w 0x26d40748009004e 0x234c34a8adf0222 0xfb458c834500da 0x47408a8a7115fe) (w 0x29c618a87e90232 0x9475683351a35 0x6345af833895bf 0x1fba570c1e1183e))))) (q (q (q (q (w 0x1fa4481811d14e2 0x3a7c1b94a71862a 0x13f47568a0b183e 0x34ac50d83c114de) (w 0x29ba1b9c06d0f52 0x25a467582a709fa 0x7f40fc8a0b0596 0x1ea40f28a1b0782)) (q (w 0x2bd40128b411c9a 0x4540368ead0006 0x3b2a153c10b023a 0xcd415349f593ea) (w 0x290445042a793ea 0x261a520c8231012 0x42c3d48a1915be 0x5141af47a980da))) (q (q (w 0x13f419f8c1f06e6 0x78c3d4839b1556 0x22c54a833505e6 0x42c1538005000e) (w 0x1fa408e811500da 0x2a1c3ef42a7862a 0x290425487531306 0x2a459088a886e7)) (q (w 0xdcc405889501ce 0xeb41e28bd91406 0xd1401389111d72 0x3341c483150fd2) (w 0x266c1358ee081cf 0x7f40cc82c90dfa 0x7f419a84131062 0xf040cc8911133a)))) (q (q (q (w 0x240738d2b1436 0x4444da80f101d2 0x45408e8119054e 0x240c03683150fd2) (w 0x32a448840e794e2 0x1faa153c10d0216 0x15243c540e781ce 0x318c1ce83ff035a)) (q (w 0x36ba0d6c33d0682 0x33745c840e781ce 0x9c50d4373962e 0x1e2e32080428a93) (w 0x1f8c3f28e130d2a 0x39c3f247a981ce 0xb1c559820a81cf 0x13ec1ba85209483))) (q (q (w 0x34ac52d879514e3 0x198c24d4adf893e 0x14d43fa8add0bc6 0x255c1a083c50f8e) (w 0x3ae42548ea1075a 0x26ec08d80cd16ae 0x19bc036849f15be 0x2bfc1c487e901f2)) (q (w 0x2c0c10545358b02 0xb142e281690c82 0x3e1c1e281e3031a 0x3a841d6814b195e) (w 0x2bfc03680f1135e 0x218a56fc9bb16ae 0x2d5c56f8a6112ee 0x25de03680991376)))))) (q (q (q (q (q (w 0x296c3ca844914e1 0x19bc2c0853512ee 0x296a29acd2b01f2 0x1e564bb88990892) (w 0x26ec488814b135d 0x1f0473e8a5b10c6 0x1e5603680990f2a 0x296c538ccb71221)) (q (w 0x14d43f987e70f82 0x276a29ac06d0132 0x1b452d830f0336 0x19ec4b084aa861f) (w 0x1ac4308841d0712 0x2f5c047808108a6 0x14bc5f9886301ee 0x2c5c43683370c8e))) (q (q (w 0x33428f851d0c8a 0x26418789bb14e2 0xff4337806d0d2a 0x3ac4c347c1880a) (w 0x1b452d89bb0012 0x82c0b485c492c3 0x78c530818d058a 0x296c4dd814b1f0e)) (q (w 0x191c4b04adf80da 0x9b4520496195be 0x3b40cb89d1156a 0x1f9c4e8c9b513ea) (w 0x10143e08961000e 0x1b407380990a6a 0x1fa417380f90f52 0x1c03689d08a6b)))) (q (q (q (w 0x26420287e70f83 0x1f024e8c0e70f52 0x276c4318d9b15ba 0x274469584510892) (w 0x1b407380990006 0x25da224c4c10f52 0x112452d8961080a 0x2fca224c7a901ce)) (q (w 0xff42028b65153e 0x1604187879514e2 0x26429a84d10892 0x19bc3d4806d01ce) (w 0x2f0c5f1444981f2 0x1f044ed84050ede 0xc3c08b881d032e 0x1b404c80bb14b6))) (q (q (w 0x39c08e84490cde 0x19044ee45358f52 0x3a84657840516fe 0x3c4074800912c2) (w 0x45c40e89b514e2 0x19bc22485351376 0x39c08e806d0132 0x190424d44498f52)) (q (w 0xeb475c834115ba 0x2584750800916fe 0x26ec53880f101d2 0x2caa24dc06d0236) (w 0x3c64562820b1066 0x37b441a84e1096a 0x52c5eb81e314c2 0x1b408b89bb000a))))) (q (q (q (q (w 0x184422945358c8a 0x101458b851f1fe6 0x1d4c6958cbd11c6 0xa3c4e484ab068a) (w 0x21bc741841d0712 0x20443186410d62 0x14d400489c3011e 0x21c4322886d0c8e)) (q (w 0x1a5404c849b1006 0x334036811b0fd2 0x276c1af408f9376 0x13c0268b1911a6) (w 0x1b44dd808f0006 0x23e028899e809b 0x296c05d86470d62 0x474224804d00da))) (q (q (w 0x492026c7a901ce 0x1f040fb8ab52066 0x2d402689f3032e 0x1ea403680e714b6) (w 0x1b40478a5a8893 0x2c644ad8afe811f 0x2194175808f0d2a 0x26405180b50892)) (q (w 0x23e02687a901ce 0x171206ec00301b9 0x52c7c38bc9058a 0x3a406f8009024a) (w 0x23c4dd8903136a 0x1e2c02687a901ce 0x1363f580e70d2a 0xf9c047c7311ca5)))) (q (q (q (w 0xf1475b40e791a6 0xb2c0738eb917b2 0x38d40f1899b0486 0x39e179865d0332) (w 0xfa214cc299025d 0x1fea224c3eb0782 0x411c5c5449b8c3a 0x1a943f7415382a6)) (q (w 0x21d2021c0430ff2 0x21ec43c887f1402 0x14d62748ca28a3f 0x249230ec12d1bc9) (w 0x32c092478b9ec2 0x1ea623985128f2b 0x36223e0c5730bd5 0x2ec08848339ba6))) (q (q (w 0x21b6078883580ce 0x44243fc14b0fc5 0x7b47ff495b952a 0x25de260851292c3) (w 0x4a02bc03300ad 0x6546d9499f823a 0x27261a08b129387 0x116a4e8c4e919ad)) (q (w 0x1aac49f445b8d42 0x276e0c78c46927f 0x176a48ac31d1229 0xdf400b45db8d3e) (w 0x1a76354869c802f 0x11249ac9350099 0x1aac63440458d4a 0x27d634d8cba8d57)))))))) (q (q (q (q (q (q (q (w 0x322a1fbc6a907ed 0x1c41f4a41800e 0x2b7e04c8b46907f 0x23aa0e6c3170399) (w 0x39544f548eb800e 0x1b6634d86d895e3 0x2e0228cc6410a31 0x34dc0264af797c6)) (q (w 0x2c4604c8b349603 0x3242589cb5b19a9 0x2643bd4b1f8026 0x164601985908ef7) (w 0x2daa4c3c06d130d 0x1a6c4a34b278d3e 0x1a8e351890e928f 0x3262269c0ed09a5))) (q (q (w 0xc5c7d7490f81da 0x860fd80209657 0x3f0a496c0071259 0x1ab42e74317862e) (w 0x1a0e17d86828b9f 0xcaa1bcc6a706f1 0x366a195c31f0026 0x192c02246a7804a)) (q (w 0x14ae18e852a808b 0x1f2a59ac6a918bd 0x1a843bd469b8d36 0xa6e07a829a8d43) (w 0x243a3bdc6a916f1 0x66466447cb80c2 0x1a0e0968682921f 0x8ca151c2a30795)))) (q (q (q (w 0x1d7c4bb42338d5a 0x170e0e085c28797 0x3bea356c2650c1d 0x2cc706497780d6) (w 0x2d2e7c487ee968f 0x50e033814303b9 0x12ba0eec55511f9 0xbcc1658ae3060e)) (q (w 0x2d3e23988f0860f 0x2b8a40cc0f51031 0xf143464b658c22 0x23c614288f096d7) (w 0x234e4698cd907cd 0x20925b6c3891901 0x17d43d04b7581a6 0x4740214b798956))) (q (q (w 0x2e2632287f68087 0x308a5c5ce1d0955 0x19040214b8d9af2 0x5060a087e28087) (w 0x240480888370635 0x2e5e4808864971f 0x1fba5cccf8d1445 0x26e44ef4b9f9202)) (q (w 0x20225d3c4a314a2 0x271423a9011098e 0x2a041544bab8a2e 0x2ebe135812e9503) (w 0x782540ca811c75 0x3f9c2f14bb39dc2 0x36842d980c50bd2 0x205c527885c976f))))) (q (q (q (q (w 0x21ba527c8ad1196 0x23ea5dcc803051e 0xbf44744bbb850a 0x36dc4e3851491d3) (w 0x22944bd85a6938f 0x273e4e78895110e 0x230a493c9271095 0x2f1642c887d0502)) (q (w 0x116a5e6cbb717f9 0x33c41ec4bcf8502 0x4c4f04bd18f42 0x3cc114861e93c3) (w 0x187e1a584608453 0x12fe25d8d85097d 0x2f4e2cb8d550b3d 0x2a725edc40508a1))) (q (q (w 0x3a446a4a9d8bde 0x3b342f248d59222 0x2f760368a8f133a 0x1f562ca81d50fa9) (w 0x1f540f2854b0b31 0x151458c8bdd0bbe 0x1f722a2c06d1a56 0x234467a43db87b6)) (q (w 0x2a440647d5888e 0x1f7630f846310aa 0x2f7643e83f510e5 0x1f025f1c3f510d5) (w 0xed41cc47c183f6 0x1a744c8861e8733 0x2f9e57487d097cb 0x144c28b83f31e09)))) (q (q (q (w 0xadc020818897f3 0xdac04a41898572 0x2b40558a4a812b 0x179c5044c018506) (w 0x308e20e8a969413 0x107467080c108cd 0x1d3e3a784a88183 0x286a3d2ce850f49)) (q (w 0x2a1445e4c3b8006 0x2202542c87b10ae 0x6443e88791d0e 0x30fe00981570f6e) (w 0x21f443c8ce31101 0x13bc2b74c458026 0x2b32278cd3b09e2 0x267c026841d1586))) (q (q (w 0x1fc22b7c1bb037e 0x15be2b78ac38a4a 0x154c2b78be10fe1 0x1fcc69d84c109e2) (w 0x13c669d84e10fda 0x6fc2b7ce2f0fed 0x250c2788be18376 0x1f92278c1bf036a)) (q (w 0xba43a98a171ac2 0x1a22174c7ed083a 0x311e0dd81bf0cc2 0x19b430882e90fc1) (w 0x13cc2608043188e 0x34ec2708be109e2 0x79c16c87d085d3 0x13c600987e90132)))))) (q (q (q (q (q (w 0x206c20e82170945 0x138427984f11046 0x6fc34486111a76 0x190400980990376) (w 0x1872174cbe105d2 0x6ec0df8e2f036a 0xba617486410fce 0xf52278c4b70a0d)) (q (w 0x14945c24be1871e 0x12c6794c478696 0x208416c88729897 0x4c25b873298ab) (w 0x1cce0c08b30896f 0x358230ac2010c29 0x29443878abd0f3a 0x315e02187e48f3b))) (q (q (w 0x2e6e2d88b9b18cd 0x3166404827f10e9 0x2f1262fcfd30fd9 0x2f160098329127e) (w 0x3852633c2a90fc5 0x31a617d868d0372 0x226c45c8a011161 0x175a63dc8c118db)) (q (w 0x27fc63d8c8183da 0x384c3eb8699142e 0x372c32387e30fd2 0x6fc2d080430026) (w 0x31c40dc82c9041a 0xfb417d868d0b7a 0x2cec3208aa30a42 0x373a634cc69025a)))) (q (q (q (w 0x4b48284c7b8c82 0x11dc3ef4c8b85f6 0x1c8c50b851f1232 0x4c36f87d70fc6) (w 0x11de08d80431c22 0x226c4218e131999 0x9bc0ef84771182 0x83426080430026)) (q (w 0x11de16680cd0592 0x227c44c8c47112d 0x6fc0dc84769087 0x31a427082fb1916) (w 0x399223bc64718f6 0xba427789671492 0x11dc69385bd160e 0x191417d85bf18d2))) (q (q (w 0x206c021881e85d3 0x339223bc285051e 0x3aa45114247848e 0x11de23b87fc9183) (w 0x61a634c3670e59 0x34406781a9038e 0x141c2c58af90022 0x255c3c089ff1c16)) (q (w 0x14543af87650e6a 0xf3c3fa895d0b46 0x61e1c787ef09ae 0x135c34f84751445) (w 0x2f820d4c7df0fde 0x25643af81870e6a 0xf3c3fa895d0a2a 0x6a20c3c7ef09ae))))) (q (q (q (q (w 0x1acc02f41a98232 0x1cd41ea8e0b0022 0x271406880cf0ebe 0x370202fc38f1b76) (w 0xb4c0f087f71842 0x19f406681770be2 0x141c2c3858b0cee 0x255c3c08993094a)) (q (w 0x33e1c7875f0ec2 0x168406784750a25 0x1f7c02f83ed0bd2 0x36a43f381fd0232) (w 0x1f940d48099063a 0x1fbc26b869f0086 0x1ada02fc11d030e 0x9e413e86e30dc2))) (q (q (w 0x5fc02d852a819f 0x61e055821481a3 0x121c246863f1721 0x25e465984628353) (w 0xeec2c342158e86 0xd042bd43b38766 0xd0c539807a890f 0x12363ad8bb680f7)) (q (w 0x15ee434852510cd 0x24022c5ce3110ad 0x9c61d467788e6 0x1ace03681e51246) (w 0x1f8a370c1811229 0x2d5c82a46e383ae 0x1d9639e83d88ec3 0x1e067a089170405)))) (q (q (q (w 0x6ba4ffc06b0fc5 0x30345fe4b57925e 0x101441d4b918b62 0x2f861768fc8976f) (w 0x3c9a61dc2ed1a65 0x143c0f14c7b82e6 0x323602187e89917 0x2be643e883b15f1)) (q (w 0x31da648c0bb06a5 0x3c46484c7780d6 0x22944b18d46992b 0x164c6f04c99914e) (w 0xeb44e183f9025e 0xcf41aa8403037a 0x79c00c41bd8006 0x10c0de8ed087f3))) (q (q (w 0x5c4322852f192a 0x19042bc41bd8c8e 0x6f63238171037a 0x5dc2cc85a11eed) (w 0x16437a8797039e 0xfa45e086df02ae 0xd541be87e315d2 0x15dc1248977067a)) (q (w 0x4c02686410af2 0xf3c322852f0086 0x1dc00042498aa6 0x17f203bc2370003) (w 0x8de29d88b313be 0x225c45a847319c1 0x22f4239846086fb 0xdf44dc85250be2))))))) (q (q (q (q (q (q (w 0x13243d4437d92c6 0x227446388a9105a 0xd14106823706fa 0x3244014827501be) (w 0x25343bb8a510176 0x247434c8a8b0e96 0x5b40b3817303b2 0x4c0268ea10afa)) (q (w 0x154c1e786450086 0x323432382490c82 0x1a464a81bd0006 0x1fe47b387fa83b3) (w 0xdf63fb82378fda 0xa22bbca8b14a2 0x15942be816702e6 0x92432080690176))) (q (q (w 0x5ce64a8c8d0c8e 0x333c45089e31045 0xf3c02685768af3 0x2a245d18a0e8be3) (w 0x9d410685f10006 0x5cc1aa8027004a 0x92432081d918ee 0x325464680430026)) (q (w 0x6f432286470a5e 0x13441d801882e7 0xf3c64680430026 0x63432841bd84ee) (w 0x1ac0a58f8703c6 0x6f602181bd0fc6 0x15da0eccba71515 0x3b7c124c0430026)))) (q (q (q (w 0x4ac13a820d057e 0x63450d820b004a 0x3e1c63b81e30c82 0x10c026806b0296) (w 0x32541e786450006 0x28043f94355837a 0x29442bbc7ed0fe2 0x10c009804d1516)) (q (w 0x1fdc1e78c950c8e 0x9450d45f18c8a 0x1522328c003003a 0x8343288275003e) (w 0x6f464a80030be2 0x168464087f48be3 0x2c741f681770b32 0x9d4098814702a6))) (q (q (w 0x2ba43f186450a5e 0x10c00981570f2e 0x32420a3c3cf009a 0x33466741538582) (w 0xb062cf82cd0712 0x2f4c1f5801b02e9 0x164c767837c8ca3 0x5dc0e780590ca2)) (q (w 0x2a2c52886df0dea 0x1fda1bec3cf009a 0x16642d08a330582 0x1f8c0de817306fa) (w 0x2474395820715d2 0x4c02681570f2e 0x87c10686410086 0xd542f8815304de))))) (q (q (q (q (w 0xf3c32286470a5e 0x1fb20a9cc8d192a 0x1fd410d8633081e 0x2dc01283e907da) (w 0x54c0a380a3003a 0x24743a585f10c82 0x1340de835515d2 0x325464680430026)) (q (w 0x51e1e786450c8e 0x3a4448e89011ad1 0xfa41f684050c82 0x28c00e80b7004a) (w 0x32540218013009a 0x54e0a383cf0c8a 0x6f645a892b1145 0x51c20283ed173d))) (q (q (w 0xf3c0218013009a 0x19040a384051696 0x19140268248840f 0x58c48b8275041a) (w 0x28b410183ad0c82 0x17ac2f181bf078a 0xf3c0a9820716f6 0x5cc64a80030086)) (q (w 0x321c13a4153828e 0x10c009801904ee 0x6341e78c8d009a 0x78c0fd81e71f0e) (w 0xc50d80250296 0x54c63b806b192a 0x2ba400c4147828e 0x321c14a827482a7)))) (q (q (q (w 0x1d2c2314173947a 0x92600e8a5c840f 0x8b613a86450459 0x1f8a137c0030df1) (w 0x3a3c5d442959e1e 0x22c04384b28583 0xc0328508810f 0x6340fb81de80cb)) (q (w 0x173435043558296 0x344a1bec4ad0d8e 0x1f8a207c1af1a92 0xd3457545099c9a) (w 0xc7e0f6831f1c26 0xd3616982271ae9 0xdc22e6cdbd0b31 0x34c66745f195e2))) (q (q (w 0x2be443d4633871e 0x404c45146519106 0x22763238dfa8df3 0x241c5d68a991221) (w 0x29c1c880d8918f 0x13fc5ce8b59014a 0x30c28240a7883a 0x9b432088c71d22)) (q (w 0x26cc16880a3041a 0x65c08b8b1b0226 0x36606f86950006 0x1f7c053c475014d) (w 0x13434a80990fee 0x191408980f9098e 0xa443208e908a0b 0x38ec28288a51152)))))) (q (q (q (q (q (w 0x4442978059022e 0x36402683cf0c8a 0x37c089849f113a 0x240c06c8a5b1206) (w 0x22ca06cc49f113a 0x228c26380a70c8a 0x227402686950132 0x364089880d022e)) (q (w 0x29e44e80f91bf6 0x36649a8a7519d1 0x2afc3ba86c502b5 0xcec39b87390efa) (w 0x16423c847b07b2 0x133c2928111072a 0xd2c20e80d90996 0x324a07cc04d071e))) (q (q (w 0x3b42c182d104da 0x296c05d8061032e 0x4420adc0a70cde 0x3db451c827503b6) (w 0x29c4d68c8505a2 0x22ea148c15b0cde 0x255c28384a7083a 0x78c0f3832f0e32)) (q (w 0x13434a827504ee 0x29c40a586450fd2 0x7921cac0cd00ce 0xb9c2688395058a) (w 0xa44033814b0fd2 0xa44033811102b6 0x46c3fe429182b6 0x36407c8a03072b)))) (q (q (q (w 0x10741a5866f093e 0x38ec414804d071e 0x127c322852f105a 0x13441389b5079e) (w 0xf430d800081b3 0x1e8423385f70bfa 0x2ab44c18a1707b2 0x12ac3aa87530e76)) (q (w 0x20a420e838f0a4a 0x19c3228a71105a 0x36406689af0016 0x26d414888270696) (w 0xc54026809902b6 0x37ec053889d0fd2 0x36a2000ce111206 0x36600080a78086))) (q (q (w 0x3e623a80a91c65 0x3bac60f82a70599 0x36400089030332 0x31ec336415b8fe2) (w 0x2ecc61d852e8523 0x66454781fd1336 0x14bc0868b56854f 0xa9c03080671c76)) (q (w 0x127c0ad85331206 0x402683cf0cde 0x17c3f940d981b2 0x1f8400080d9009a) (w 0x4ba000c001022a 0x22aa02fcc1f053e 0x366429880b11fa 0x56e45284f1110d))))) (q (q (q (q (w 0xa7e34f84c70d8d 0x406218ac1990be1 0xfcc39644a78c76 0x11fc51189010986) (w 0x11fe48e894d1852 0x16c47a084f70f01 0x1e046198d268957 0x133e1c48b548997)) (q (w 0x20dc24486d50129 0x25626b891d164e 0x5841b786531aa5 0xeee1dd891289e3) (w 0xf7a27bcd5b03c5 0xf7e2b6814503f6 0x76011801d1221 0x116a282c28504bd))) (q (q (w 0x152c72b45f1851e 0x191623d8a7a8c77 0x2a4a34fc19916a5 0x204c24146c5870a) (w 0x634174861c8dab 0x114e31884528e5b 0x11740068ab90f35 0x18c62608a22801b)) (q (w 0x1dec1fa845d07ad 0xfac0288a1a8e6f 0x1ac40288ea08e73 0x15a436d478186be) (w 0x8b413582748ad3 0x2de00280b70296 0x11236dc36d0e25 0xfa2416c14b029a)))) (q (q (q (w 0x3d022a3c1e30a8e 0x15342cf46d58daa 0x151c2f5454d9632 0x227616986d48a8f) (w 0x22a6147847b06f1 0x207a459c33d1779 0x106c2fe48bb81a6 0x1e3c35787290426)) (q (w 0x172c2d786230f1a 0xfc00881b102be 0x3b040e98b1d06d2 0x1a643bb86df0dea) (w 0xd741db8a8b14a2 0x440442138a4a 0x1c8c794441b902e 0x12a42d087590bd2))) (q (q (w 0xb6c2688aa701a6 0x16be53087e28953 0x287a394c6130cd1 0x10c0fe8fd91d8a) (w 0x1c7e38f8e0a8eb3 0x201400981210911 0x7600e87e28f1b 0x1b2463e8703056d)) (q (w 0x1fda381c2170e16 0x131435c478f8c86 0x71415b44c58986 0x204235cc21718fa) (w 0x1a9435488150066 0x336c1ef8020918f 0xf7e2988683055a 0x2692341cedd1c69))))))))) (q (q (q (q (q (q (q (q (w 0x23f60868067125e 0xb14097862b060d 0x78a483ca3f02ca 0x37240cb890711fa) (w 0x23f617983390cba 0x4bc61d862b1c6d 0x23f40fe81f903ea 0x23541f448fd85e6)) (q (w 0x33cc08689551416 0x29e408e8e3d0962 0x2b8c1798d130206 0x11c37e8b0e920f) (w 0xbcc0cc82c91a26 0x53c0868910808f 0x241c29780470012 0x38d46898199011a))) (q (q (w 0x11e0fe88fd05e6 0xd145a889cb1129 0x1f9400480290152 0x1f7c7488831006e) (w 0x464078810b01d2 0x23f43fb84c10206 0x1fba483c0cd0086 0x1f941a280a916a2)) (q (w 0x3a4401b80090052 0x46408580e90fbe 0x170419e89d50086 0x25744ea890717b2) (w 0x7540eb81970c5e 0xbcc12182cb16a6 0x4bc023869f03fa 0x11ec3fc45c183f2)))) (q (q (q (w 0x39c08e85c08d3f 0x11c5a981d703aa 0x11e0fe81f9025e 0x4340748e7b03c5) (w 0xa940cb83df1472 0x10c61385d50332 0xbcc47e80470672 0x10c0238c270c92)) (q (w 0x63430e404791fa 0x11e02188fd008e 0x6e47678661126d 0x18740da8339025a) (w 0x3b12073c2f30086 0x10c49b81b50c4e 0x410c76241d585e6 0xbcc0218bd91e72))) (q (q (w 0x2a0c40542a58252 0x22aa1efca2310a6 0x27546d483df1446 0xa9471784c11d22) (w 0x10c7309005037e 0xb24106811d008e 0xbcc073811903aa 0x4b431e82ac837f)) (q (w 0x39c08c81bf0252 0x410c73040e78086 0x27a0dfc12b047e 0x93a040c44f0102) (w 0x111c336409f8542 0x2554736816902da 0x20404f811d025e 0xbcc08a82cb168a))))) (q (q (q (q (w 0x19b468589528103 0x5a40b68593023a 0x4bc50a86811cda 0x38d419881150086) (w 0x2040df803305e6 0x386a040c0330662 0x303427c409f8966 0x1400381a3013e)) (q (w 0x11345658681058a 0x16dc6d38008813f 0x43408588310c7e 0x17745a2843d01d2) (w 0x5ac08e809f0596 0x4bc50a8e6d02c6 0x204317867f089a 0xbcc0218a9b022a))) (q (q (w 0x20631e80e7008e 0x128c58e841d1461 0x226c3548894813f 0x1aa477c8b1c82c7) (w 0x234c4ae8706837f 0x6fc42c889b1236 0x36a43f787f70fbe 0x2d14086863f0fc6)) (q (w 0x18b40198115023a 0x39b40f3817715c6 0x17742c982cb025e 0x28545ec804701ce) (w 0x18f4021808118e6 0x10746b241bf85e6 0x27c0e781630dde 0x1641e7804d0fc6)))) (q (q (q (w 0x27e10681111c36 0x58e3ef80a90fc9 0x18fc08e809f0fed 0x2a540d18593097a) (w 0x1a041628005000e 0x5dc0f381bf1596 0x18440978a151cda 0x2045718bd918e6)) (q (w 0xbcc02180330c7a 0x3982040c0e7008e 0x10c50a85d51a0a 0x3bcc0ee409f85e6) (w 0x213c4448891100e 0x88c18341bf911a 0x155406c41d58c56 0x22ac6c388a3114e))) (q (q (w 0x180c32440d993aa 0x164c4188bd883bb 0xfa41f584490826 0xb2c2ee82c9021a) (w 0x2b8a111c2f3022a 0x88c318804303ba 0x3644ea8e9101ce 0x20408e80470fc6)) (q (w 0x11b412f41dd8086 0x1c2c02187e50272 0xd1423287f10e9a 0x11c3f18e9103ba) (w 0x68a0eec081023a 0x38545c383a10746 0x39c17981dd01e2 0x1f8c06c89d51d22)))))) (q (q (q (q (q (w 0x10c040811d008e 0x2044054885883bb 0x10c0b181dc8447 0x58c82c8b5083bb) (w 0x3640ee81bf12ba 0x275474880430fc6 0x36a4023811d0102 0x58a06cc0470086)) (q (w 0x75432441638086 0x9dc7308201025e 0x14420dfc0e70086 0x180c1f68ae30982) (w 0x1b540b885dd0bd6 0x75409782010672 0x11c17980430c92 0x13045b241dd81ce))) (q (q (w 0x1c244a681dc847f 0x1f8c09c81bf04be 0x20474880d9014e 0x377c0b18047023a) (w 0x36602187e50fe2 0x177466d82431c69 0x3c46ec84be82c7 0x7761a287ac837f)) (q (w 0x974384874b08ca 0x93e79585dd041a 0x1a94611823f09fd 0x2b8a11fc82f1046) (w 0x2eec30882150796 0x387c1bf889f050a 0x10c11f8ff706fe 0xdfc404423f822a)))) (q (q (q (w 0x45411f88c70ffa 0x3342068cd2847f 0x97410682cb0bba 0x1d1420e870b0ea2) (w 0x1e8c3b888950e9a 0x11c179823f1c46 0x3a4462b804301ce 0x8fe0ea87f70102)) (q (w 0x90c02a85930661 0x8fc5a28e15037e 0x39c02382f303aa 0x388c0ee8b50847f) (w 0x9dc0b2824f0d2a 0x15b4795833907da 0x8fc09782010c2a 0x10c073804705e6))) (q (q (w 0x20474880d918ae 0x18541f6890082cb 0x18c45d741dd918e 0x36fc40442018bba) (w 0x90c1658b45019a 0x8046698e710982 0x77409781d50fee 0x202c3ff88c7063a)) (q (w 0xbcc74881650152 0x36404080e7008e 0x11ec44f416598ae 0x1194233841d1012) (w 0x59608e816483ab 0x1dc20eecea90a25 0x774100c80b0152 0x247211fc74b129a))))) (q (q (q (q (w 0x27c2121c7e3063a 0x93e45382231236 0x11c08a823f0485 0x4744ea8e9118ae) (w 0x1a2211fc1650102 0x6fc2728593156e 0x27c11f80f1168a 0x39c02382f302c6)) (q (w 0x36432181650102 0xcc3fa40478232 0x1fbc35286a90ff2 0x4b417785188103) (w 0x8641078a4c813f 0x39e4cf849a81b3 0x4c08e80810025 0x2061a28f568027))) (q (q (w 0x12e2009c01301cd 0x10141f340e789c2 0x4a408f900482c7 0x47e0198043025a) (w 0x15f41bb84030dfd 0x8fe2fa8fd682cb 0x2282121c4c10f39 0x1fda150c8ad0e0e)) (q (w 0xaa46fc42a58bfe 0x1baa179c1991a1a 0x3142183ca290122 0x33143fb43318536) (w 0x21ec394887c86ff 0x6bc3f143cb9106 0x10363e087e287bf 0x21f210dc0130435)))) (q (q (q (w 0x9e40c444138f12 0x6420c4c15d042e 0x28c52b419183ee 0x2aa451144478026) (w 0x113e00984851776 0x1fda24dc62b0fed 0x17bc31c44bd8c1e 0x16de49787f68a23)) (q (w 0x1fda298c5ef0a61 0x18343fb45c18c0a 0x17fe30387f68beb 0xcba196c0130659) (w 0x4c193432f8026 0x8ae2f7822a864f 0x144a28bc0130a2d 0x18a43fb45138026))) (q (q (w 0x181e00986588c0b 0x1952306c0130cb5 0x4c32b460f8026 0x109621287f68c4f) (w 0x10ba215c5ef0855 0x17bc218442f8bde 0x10a621487f68863 0x175a305c60b0fed)) (q (w 0x4c33e45d78026 0x174e00985d28c53 0x2712315c0130cf1 0x4c33d46318026) (w 0x18f62f786488c73 0x1fda300c6010fed 0x4c19446038c06 0x176600985d88653))))))) (q (q (q (q (q (q (w 0x2b12321c0131295 0x17bc29746498bde 0x19562f78aa28a5f 0x295a32bc0131445) (w 0x4c54146598026 0x19860098b928cb7 0x2aea33cc9c90fed 0x4c0ab467b8bde)) (q (w 0x19f600988fa82af 0x1b7a34ac013181d 0x4c3eb46a58026 0x1b7e0098a8a8d53) (w 0x1a62377c0131239 0x4c59b46998026 0x1dc60098a968e13 0x2a923c4cb950fed))) (q (q (w 0x17bc629479d8026 0x1ffe2f78c488faf 0x1f6a463ccb90fed 0x17bc60a47db8026) (w 0x1ce009807291a7 0xa1a349c0130d25 0x4c37642878026 0x23ee00989008ddb)) (q (w 0x356247ecd8b0fed 0x17bc12549018bde 0x18d62f786348497 0x39a2257c4af0fed) (w 0x4c48249078026 0x244e61087f6920b 0x2b3248bc5ef1c31 0x4c56d491d8026)))) (q (q (q (w 0x1b1e00986c69257 0x3b3a497c5ef1a4d 0x17bc28d49358bde 0x252e0098b0c8a37) (w 0x2b4a2c2c0130b09 0x4c3e849538026 0x10ee009843a8fa3 0x2c724aac01315e5)) (q (w 0x4c4c4499f8026 0x26960098bfe9313 0x13fa4d6c0131661 0x4c28044ff8026) (w 0x1d1e00987468a03 0x94a4d9c0131665 0x4c5b342538bde 0x1276009849c9373))) (q (q (w 0x1ad24e1c5ef16dd 0x17bc79846b58bde 0x27260098b76938b 0x8ea4eac0131469) (w 0x17bc589423b8026 0xa6e2f7829a93bf 0x3924f8c5ef19f1 0x4c09d40e58bde)) (q (w 0x5e62f781788277 0x2e724e8c5ef13a1 0x4c0614a0b8026 0x134e2f784d28187) (w 0x14aa422c5ef1089 0x4c3dc452b8026 0x23fe00988fe8f73 0x2682113c2270fed))))) (q (q (q (q (w 0x25a43fb49a18026 0x27e600989f892d3 0x8ba4bec97d0fed 0x4c614422f8bde) (w 0x28ce0098ccc9447 0x15251acb1b0fed 0x17bc62840558bde 0x17562f785d4947f)) (q (w 0x6250ac5ef1429 0x10cc3fb40198026 0x14e2f780528867 0xaf252bc5ef1595) (w 0x4c56f42bd8026 0x29c60098b2a94bb 0x1fda3e2c0130f89 0x23ac3fb426584ca))) (q (q (w 0x2106009884091d7 0x1fda1aec01306b9 0x4c2d347858f0a 0x8d600982348b4f) (w 0xba496c5ef1259 0x4c3d3402f8bde 0x1ea600987a88f4f 0x20e24b9c01312e5)) (q (w 0x4c5d548398026 0x147e2f7851e94eb 0x2e3a447c5ef111d 0x17bc29a4a7b8026) (w 0x2a0e2f78c408a6b 0x2e5a545c0131731 0x4c2514a978026 0x1ab635687f68947)))) (q (q (q (w 0x187218bc013062d 0x17bc25f461d8bde 0x230600988c0897f 0x1fda25bc5ef096d) (w 0x2e6c3fb48e991d2 0x2a8e0098be69533 0x3172244c0130911 0x4c5dd4aa58026)) (q (w 0x2aa60098bf8954f 0x2a12114c2290fed 0x4c0684a858026 0xfe600983f881a3) (w 0x1fda1a6c34d0fed 0x30ec3fb4ab797c2 0x1cce00987329573 0x6f20adc01302b5))) (q (q (w 0x4c24541bd8026 0x54e00981528917 0x132a1bec01306f9 0x4c18f44cb8bde) (w 0x17bc00981d8863f 0x11fe009847e83b3 0x40e23fbcb570fed 0x17bc3404abb8bde)) (q (w 0x25600980948d03 0x1cb2386c0130e19 0x17bc2a6472d8bde 0x19de00986768a9b) (w 0x12a2109c0130425 0x4c38f44a98026 0x1a0e2f786828e3f 0x7720dfc5ef037d)))))) (q (q (q (q (q (w 0x17bc10041dd8026 0x4e009824e8403 0x35da127c5ef0661 0x3e2c3f44331919a) (w 0x2326464886a8bdf 0xb2c62d829d0249 0x10c11280e9128a 0xa7603380610012)) (q (w 0x391a466c6c30d51 0x56a562ce450002 0x22b20adc7b90d8e 0x22aa3dcc8950002) (w 0x14943d04a5594aa 0x21e443a88731597 0x2b4e1c78b78959b 0x94a56dccc70a0d))) (q (q (w 0x255c22a80011be2 0x56c3dc89c90ebe 0x1fda0adc95d1406 0x4bc3e58eeb0a5e) (w 0x6644d78d0d0cba 0x270e3dc89c292af 0x102a510c1291441 0x244c6e24adf80da)) (q (w 0x2144000885c9227 0x2ba646b8c9895c7 0x1bba578c1570f8d 0xe600084d10072) (w 0x1fa2579c27f0911 0xaea57cc1e70fa2 0x34c26882df0b0a 0x1840cd892285bf)))) (q (q (q (w 0x28ec3b545858006 0x1dae4d3851303ce 0x3aba07fc0ff0031 0x16ee346868b0b76) (w 0x269e34c85251e11 0x28ee02688891116 0x2ab42d384970b11 0x11cc44f44978d32)) (q (w 0x272430c4b0d912a 0x2c3e748874b129a 0x1892589c5551d81 0x27f42e9462599f6) (w 0x32c47ac45d38bae 0x219c7f4884a93fb 0x3fa44264b1b90d2 0x2cae3d78f32963b))) (q (q (w 0x2c7643c8b1d10f5 0x21ac432877b10c1 0x2cce10b8aa49663 0x1ffa59bc0d31465) (w 0x13a61a0839f09d2 0x1ffe25a84410ffd 0x245a5c0670fc5 0x47408d812096a3)) (q (w 0x2d664c186a896af 0x3e2432b4b6599be 0x1fbc4738b4e96cf 0x6ec34486110ff2) (w 0x13042de8c1d03fe 0xec2473c98d09c2 0x1a340dd8b4f8f1e 0x239e7eb85bd11ce))))) (q (q (q (q (w 0x2dbe36383ed1b3d 0x1fba5bbc5bd1b3d 0x1304270898d16de 0x239c4e28e490b7a) (w 0x122412a85f896df 0x217c434857b1d82 0x1aa450b877510ce 0x33464d42559c92)) (q (w 0x95410b89b90bf6 0x285c3088c330782 0x154c4e28e490d52 0x14bc54485711812) (w 0x1a341698e67036e 0x2cec4738d250b7a 0x1a340dd85e516de 0x122212ac5bd16de))) (q (q (w 0x22ba1e0c85f124e 0x254c536887b13da 0x1b241e08217056e 0x5e43f186a50e16) (w 0x3924128852f1be6 0x24bc17d82d3138a 0xc9a2fdc8e704aa 0x1f8c53682810d72)) (q (w 0xadc38587231c92 0x1c0a4f6c2170d92 0x95449782d30376 0x239c4e28e490d4a) (w 0x392435289ed1f52 0x24bc17d82d3138a 0x1f8a381c8e704aa 0x1c0c43d89531a22)))) (q (q (q (w 0x6dc16989c5042e 0x6ec2de85fb0bca 0xf044738255125e 0xb4c4e28e4904a2) (w 0x239c12a892f05f6 0xf042a185988783 0x6ec0db85fb0bca 0x16f44738255125e)) (q (w 0x4b417d893484ab 0x16f4279868c8783 0x2ddc27a45fb8616 0x1b1c3f74703813a) (w 0x392438183ed0982 0x17ee04e85fb0066 0x21da381cae50fd1 0x13cc0ab875f0f52))) (q (q (w 0xc2c2de868d0982 0x18c43f748e79c92 0x154c2f689c587da 0x239c140862707f2) (w 0x1aa40ab88e30ebe 0x184434684f30982 0x39242de830b0d12 0x47e08f85fb0ff2)) (q (w 0xab409188311ded 0x4a4096868d200a 0xc140ff80330b7a 0x48e08f825504a2) (w 0x392400c8b6710ed 0xc1612885ee83ff 0x19dc185ca55105d 0xb6424445fb8d8e)))))))) (q (q (q (q (q (q (q (w 0x239e439882110c2 0x26e20c7c18f1e15 0x14f479949ed85b2 0x1b7435f87af0efe) (w 0x3d3a29ec27904fa 0x14f41fc848905a6 0x16f40d3866f0b8e 0x39243548a170eea)) (q (w 0x7ac7ae47af8246 0x4a40c6867094ab 0x2ff41e785908ce3 0x300c3d741a18342) (w 0x95429781a10c96 0x1e840bb8a148f5f 0x23442f14a6d90f6 0x2c742a98a6d00ae))) (q (q (w 0x1a3429281050fc6 0x21d442f887b05f6 0x4b412881a10f5e 0x1aa43ba852f0b7a) (w 0x48c7248699155a 0x122442f410584aa 0x24bc1e0892705a6 0x4143f847af8b7a)) (q (w 0x48c72482510f5e 0x209c4f68878820b 0x365429e47af9c0a 0xa0406981771512) (w 0xb6452e8abd056e 0x14bc0d3866f0b8e 0x1a943648723042e 0x39243548a170eea)))) (q (q (q (w 0x47c09181050f5e 0x34e09187e904aa 0x2732468c5251051 0x1a2449786110342) (w 0x234429e41a18b7a 0x6dc2448a890502 0x34c40f81a105a6 0x1aa43ba8a170f5e)) (q (w 0x171c2978105042e 0x392408f81a70cde 0x24ba069c2550246 0x265419241058c7e) (w 0x1c8c4b383248343 0x259c4ca47af8d4a 0x94426086c70f5e 0x22ec43a47af9c92))) (q (q (w 0x184431382811177 0x154c3fc87af1676 0x2af42f28c1d07da 0xb4c73381bb1866) (w 0x47c2de82b1020a 0x238c35286c901a6 0x48c72482550d52 0x1c443188864820b)) (q (w 0x189c30886870982 0x1c7439088e3129a 0x21bc493885f0652 0x2252388c5e50aa6) (w 0x41438847af96ea 0xb4c0dd8c3307da 0x34c31f892f0782 0x48c72485bd04a2))))) (q (q (q (q (w 0x416140848881a7 0x34c7eb80d3169d 0x1f4438188808783 0xf040f381bb0ade) (w 0x34c0918e490b7a 0x392408287e88783 0x17b41fc87e88e23 0x238c3fc86270aa6)) (q (w 0x29243088e490d52 0x15bc3468689089a 0x34c2de83c105a6 0x48c12885ef0246) (w 0xf0416980d30ade 0x48c18243f98b7a 0x16f41e082d30ade 0x17a40f381ff01a6))) (q (q (w 0x11341fc84f9078e 0x1a34344856f0982 0x48c06983c105a6 0x34e2de8255023e) (w 0x96a08fc1fd0da9 0x2aaa091c25d027e 0x271c49c413f8d0a 0x1df434a41ff8982)) (q (w 0x106421f891c84ab 0xdb41a4853a860b 0xd4620e83508693 0x216c77f8e2104a9) (w 0xf0606b82bc84ab 0x214a1e3c7b9139d 0x1aa446089830402 0x2534280820087f3)))) (q (q (q (w 0x257436342018e96 0xc745714419878e 0x13e63098770863b 0x228444f828514a5) (w 0x128a2b7c0a916ca 0x2d943098a5304ae 0x202440b8815083a 0x15bc3f242579002)) (q (w 0x132459b425784ae 0x1ff440588091006 0x21940548d6c8adf 0x3b448045bd90a6) (w 0x19c0a781e48bdb 0x21941758b308ee3 0x1df674a888685d7 0x1062468cfa10fdd))) (q (q (w 0x2fd443b44199406 0x271e62c827f083a 0x256a4e6c7710011 0x273e074808d03b6) (w 0x27b62f680091522 0x27b2524cd0d025d 0x27b63238145029e 0x29b6540813f13d5)) (q (w 0xc9c38c87d318bd 0x392468587e90502 0x312c1a0867a8fa7 0xf54443467b8752) (w 0x1c8439a894d0a26 0x7fc43e47358e32 0x11a439a832b10e6 0x1304092895d0196)))))) (q (q (q (q (q (w 0x19ec24f8aab01ce 0x148c3e983890b1e 0x5a40fd816b14da 0x2e94041809118b6) (w 0x2340d782d3041a 0x39242f6866f01d2 0x1640cc893303ce 0x1dc400487f900da)) (q (w 0x17b44d881991222 0x27b432387e50c7e 0x5ae0f3870282d3 0x17a4469852112b9) (w 0x1c242d083ed0982 0x1fac20e85a7120e 0x77c0bb87ed0fe6 0x1b43fc805902d6))) (q (q (w 0xca20b5c0471c92 0xb4c38841fb8502 0x28a412780910596 0x1b43fc89af02d6) (w 0x11c32385ed00ce 0x191c38187e482d7 0x5ac4f681e303ce 0x27b431f87e502d2)) (q (w 0x227a0ffc0470c8e 0x2d1c06680f10e92 0x3fc3a88dd30012 0x224444088bd0dbe) (w 0x79c72485ed03fe 0x1f940b4816b03c6 0x11c32389ed0c7e 0x22c073812483ff)))) (q (q (q (w 0x15fa127c1111ba6 0xd642a885e102da 0xbf4127416d9b1e 0x752127c0e912b6) (w 0x93c50c834516b2 0x374c07481110146 0x78c0ff816d1356 0x5a4298816b03ca)) (q (w 0x18fc3f28e4913da 0x11c3f186470bda 0x220c20e84f882d3 0x1c8c0fd8875100a) (w 0x28641a281d50e9a 0x252a0b5c3cf009a 0x1c5440b847b042a 0x1c6c38e899311c6))) (q (q (w 0x268c26083290e32 0xb4c051816b0fd2 0x374c4ad81110242 0xf3c026806d01d2) (w 0x5b20b5c5ed0fca 0x5ac0048de7029e 0x191c2f6863f0a62 0x152c2a2831482d7)) (q (w 0x66448887710a9e 0x1fe20b6c64700da 0x5ae0b6816b0c7e 0x35fa0b6c3610ddd) (w 0x15fa0ffc9b50232 0x7f40cc87ad0c7e 0x1b441ac814f03f2 0x78a0fccde71b1e))))) (q (q (q (q (w 0x256c17683351a3e 0x7e400480e900da 0x5ae323816b03fe 0x24440fcc9cf1399) (w 0x3c40ad42158332 0x1eac11b415b819a 0x28fc1658201041a 0x18fc3f28e9102b6)) (q (w 0x1402181ff042a 0x4444ad80bc8403 0x854100863f02b6 0x266408e81150232) (w 0x7fc0b4816b03fa 0x11d4129415b8086 0x2b8c20d8ae10e0e 0x45453a8ad514f6))) (q (q (w 0x2f44ae8a41078e 0x53c7558145023a 0x7840bb804303c6 0x8060b58119151e) (w 0x1ee430684ff113d 0x280c1fc82770f7e 0x154c52089bd161e 0x3a4450f80bd183e)) (q (w 0x15a402f811d022a 0x53c75580a30402 0x78c54781e1028a 0x10c0b4816b02b6) (w 0x344c4b78e1680bf 0x56e0fe89bd021a 0x56c60f8eeb2081 0x251c150841a82b7)))) (q (q (q (w 0x8061e384191406 0x1d0c10acbf50fbd 0x202a127c5010ebe 0x105412788ad09f2) (w 0x257474882011452 0xb0c3f28119023a 0x3bac5b987f902ee 0xb4c02181ff0c7e)) (q (w 0x56c0b5812f05e2 0x806176899705da 0xb32127c16900be 0x255c29842a1821a) (w 0x1341a28b3485db 0x10641e380130f5a 0x2441568a2902e2 0x3a3c1658a39122e))) (q (q (w 0x45408e8119021a 0x5dc0ed81d70672 0xc5431f82a10ff2 0x19c0ad824f05da) (w 0x10c0ff805f00b2 0x8da009c16902d6 0x1a0451486a9142e 0x19c72489af0256)) (q (w 0x4bc106864700c2 0x26bc16580090442 0x664323863f0fca 0x4c0b4816b03be) (w 0xb3202fc06100ce 0x17c0eb8067135e 0x1fbc4f089c880bf 0x45c08981070972))))))) (q (q (q (q (w 0x343416883110d02 0x18fc3f28e49135e 0x19c00981690c8e 0x46c43b415b80be) (w 0x189c26d812103bf 0x25bc47185530ac2 0x1aa43e486131c96 0x41416988830796)) (q (w 0x18fc3f287f91c92 0x56c0cc81d70c8e 0x4c0b4805f05a6 0x19c4d78a4880bf) (w 0x1f22082c1db028a 0x220c43a881f09a2 0x17e082805e82b7 0x4160908dd30011))) (q (q (w 0x2b14169848902b5 0x93c2448880849f 0x1eec5148ac5020a 0x7840a78eab0586) (w 0xb4c0f189f3151e 0x35ec51f41e185ea 0x3c440c8a6f035e 0x1f2426084d110ea)) (q (w 0x1f444418881103e 0xbd412081e103ce 0x6be0b58dfb05a6 0x4bc0a28af903c5) (w 0x6be6fd82d3035e 0xc9a0f0c3cb1101 0x1a9439181e11f52 0x78c01081e70fca)))) (q (q (q (w 0x5ac15481450a62 0x1222010c12f1bf6 0x78c4f9814f020a 0x2012082c7d103ce) (w 0x294c4fa847303be 0xf4c01f8c00828b 0xd1c1b6883907ae 0x1dfc3e186950c1e)) (q (w 0x514141827b024e 0x1cec35488e30b8e 0x16941e586130d32 0x184c3e4862b077e) (w 0x2134441888110f6 0x1b7c4c9810510e6 0xfe1188dfb0a66 0x664488894903f1))) (q (w 0x5ac01f8020820b 0x22010c1af020a 0x214a01fc14f139e 0x1b0c3af82610a02) (w 0x46c10686a902ae 0x35fc16380a30226 0xfc0cb89b501da 0x1fcdfb0262)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(6,826973266125254940452681080850),(9,69822587368226635855585326),(11,1053970420540760265),(12,35738289111088),(14,1058448726903808046),(16,343045836609887347505760546318713873129532),(22,65289410679054060817121415),(23,9187428918740993122419),(25,139104932995265),(28,4612167953620597448730),(29,1139547610761928917),(31,5111781308202256974699743094890663),(33,1581239),(34,1035928528602734689),(35,16980123835),(38,639039),(41,76473450479738445626982515),(42,8634062610483520036979),(43,1139547611097399374),(47,69822365953252904598921262),(50,8486434621845811880075),(57,106691098191777085946028061),(59,35363220289262872636243974),(61,9187564032779678744752),(64,936862531476611143),(67,1058466322848080019),(70,103366643761299),(71,9335106458522226229425),(74,309514328670826709230043766810),(75,65288783476244755810246792),(76,516155),(77,1080987619922960590),(78,1139543211641249949),(79,1121502422638108842),(83,12953436223),(87,76473708761179823164465352),(91,626464157661498782072014315655),(95,1058466873409658961),(96,12618090910406958063641),(97,1117019163707097185),(98,8707921672962785812686),(103,7870322661647908724924154431004710),(104,3800385095994014294027),(105,139104395567159),(106,76473450488742895968469198),(108,284758549830683712087677796358),(110,126457729998987),(113,1085468127255675049),(114,103371644007129452095668246),(115,1139534415481421978),(124,3579082726549576146969),(126,37782510927659966860230685),(127,9150404799259365326896),(130,8671010149524055646350),(132,1035941176878358592),(143,9335137998012799221935),(144,1116998272919207993),(145,6288274916705013683695291581448232),(147,222104838832168),(153,31131758528153741401669642),(157,9150666050926625734753),(159,76473302833720013427794067),(160,100616656707630),(161,792729753094529159),(163,113812004331655),(168,574474002033364376239985836209),(169,1080959572443119672),(171,3383358),(173,5111707020011544643286542234140732),(177,1085491219147604110),(178,614091105900306089425457766568),(180,9335092935626836566062),(181,76170849963831630767685747),(182,45084674867222),(183,109963579162761),(185,3793263735438554786575352534868118),(188,626472622171607639805522198643),(194,13355924648406880313355),(195,11437260581316103290899),(196,52174531574125303540517569615538561070),(197,6126025544605040431963892701560870),(199,932341891634405515),(200,1085496714558021798),(207,792727003308638254),(208,6490985159134950370192605347315774),(212,1121525514932789455),(214,132506923425997),(215,343045836609887348110407955093614228521075),(222,12987624847057982636112),(223,986399381686542451),(228,3288653839),(229,7600743172037384085561),(230,11142342363015744405542),(234,103372308143979643743551510),(236,70730646931578211273261106),(238,1585386926071619672),(240,5111781310923889613309658511425596),(249,4132304886632685076520),(253,11806461178467314008119),(255,869297544634949771),(256,5111739206756015300456779739160691),(258,824256598410469415),(259,235851150409750),(260,8634112159971199967296),(265,20605366681673887102344423472401563686),(266,1540314641954652215),(269,508963937866727472),(270,34456636623030742931537938),(273,1080963976328511511),(275,846779546564911218),(276,9003069574291767058546),(277,819754100241612915),(278,56221839838157080735432850),(279,9335169526510873321587),(281,4169401059854355226653),(282,96722736381154319414050872),(283,13651725658005238079538),(285,14020088505352482938909),(287,136895842115635),(289,1032518461565267796311451033626),(291,139102986379445),(292,114363102060679),(293,1135041810500395123),(294,134700644655253),(297,480520577804864194076965734399753568583743),(298,4192877687674215211631825992392432482469347382),(299,623996741244247920398138277950),(306,1103502317779632242),(307,842274847426166938),(309,139102986346675),(311,8634008573885799587975),(312,8670951612624504545455),(323,1441187618846318617),(325,1080947480969617497),(328,9187577545776040059014),(329,1085468127255666827),(330,932345739991900206),(331,8633913992795529773222),(332,70729023460508926341406892),(333,986391132329042035),(334,76472823074245164605497487),(335,563003285842821182),(337,76473745654644329338511513),(338,16443531378),(339,76170997641370311213834382),(346,7505387856700126030729720984199195),(347,1414163272303001642),(348,1414163272303001626),(349,1414163272302936090),(350,517946396431958042),(352,554643081245630238196222099481),(367,940939013525403961419945697309),(369,1558308699163549722),(372,1139534413333717165),(373,72543814246066560382255162),(377,1058448728514576526),(383,1085464278494945414),(385,986402131404865678),(386,517967839459188798),(387,579422134675082694567583178890),(389,9150593986733705986141),(391,1058459724167897239),(393,1058449279075877039),(394,9298240006267967332527),(395,96723363809133160428929071),(396,1058472370161959051),(397,702645111263797276),(398,1135026965079121967),(399,4464621025927287545903),(400,9150512907648506642489),(402,792349332072929274772731707448),(404,1441187619047702584),(405,1441187619047702576),(406,1441187619047669808),(407,1441187618913452080),(408,91280983714317268888633358),(411,9298240006266692165771),(413,222656742391880),(420,1612345298024800329),(422,76169078846690581281251389),(424,846849518568709254457613467720),(425,113809789468807),(426,8892172917275381571719),(427,8560329705973458714759),(430,481939041164967978),(440,9298240006267967209642),(441,71032878418059848691335303),(444,76472675203001665288912952),(445,93469629595694),(446,37783101264017565820633147),(447,842266599142613106),(450,9335137990317962666160),(451,8264843959344669630523),(453,27506161805062804009533446),(458,123705527336984),(459,32039633637626512138633243),(460,55497418989722276008234279252146061382),(471,13651153631026661310514),(472,9335169526511208628397),(473,1630361895557537869),(477,37480722275687667310362664),(478,1058470171273437386),(480,4243160996958571937803),(486,1058448727910498350),(489,1504246261309063238),(490,1504246261309063182),(492,1504245711217672206),(493,72846451619424479909306545),(495,1058448728715903022),(504,36271648864101102483046444),(507,1855545175393804336),(509,8486322025807008301102),(512,4949452702198146668784348896100498),(515,132503232192558),(518,1121528812326428718),(519,623992811276126011666770133146),(520,123159598211278),(521,886437612163876186140134916160),(523,76473708761182573151494313),(525,1135026963065856024),(527,12618090917005437296662),(528,4243124977508542398470),(529,76473450479738993235148974),(530,120410819158130),(532,120410684416114),(533,119860996235379),(535,116562393710707),(536,119860928594035),(537,9150684067525970772082),(538,842273747041992855),(541,931043344219167655751412285492),(542,129205167079563),(547,680077632351952946),(548,113813212414094),(549,864791194214334487),(551,76471494611385895478550553),(552,114363102224523),(553,75263749811297729922900116),(554,856730678146176996341057290266),(557,1441220604597854264),(559,1860050425496748082),(560,188022394601542),(561,188022394601494),(562,188022394503190),(563,188021991850006),(566,136349642858551),(571,702645112874147868),(575,15052980063343930228761),(577,9335137998013873062076),(579,1121528814138679501),(580,35738289143864),(581,508942496181977135),(582,8892389113699075989684),(583,132502963167313),(584,9187577554574884929689),(586,136354476007629),(587,569518308771681508285745709098),(588,136354476007576),(589,139104664068210),(590,307045703955184262902547415102),(593,522480784197009458),(594,1558296054712647754),(595,8670987648569691291822),(596,596749967690269139898234003485),(597,76473450479735695975383214),(598,68723839295536),(599,9003029042994028437618),(601,1058466323049865370),(603,579421832443650278665816096794),(606,1099002567986659442),(607,986399379404505203),(610,1747449987975569480),(613,626472622171607629910320201843),(615,12766061198457352970266),(617,66195625441946407068024947),(620,1135030259722166361),(623,132503030833198),(626,1139531116543705242),(628,1139539913039519859),(629,121510733349021),(632,4132543599405718667321),(634,139103053611165),(635,72846045561347634380341390),(637,1135028616763613340),(640,1585405623943790689),(641,1585333595798102089),(642,93696215411453014768295958),(643,12765628834750780792858),(644,96767157788718),(647,74962293209700666021634215),(648,1135041810500321395),(649,193520556802136),(650,1585329197751697487),(651,193520556769360),(652,1121499673859096746),(653,75264192573692292235722867),(655,916146359718113023418067058738),(659,61479310120983581885907971940762877992),(660,91282533294834617466273806),(661,463901001343385614),(663,15436898419),(664,15705333875),(666,1139531116141191283),(670,4126125166683064173642484422395012804478689324),(675,72845455409661261185933454),(676,70730204160208885702017159),(678,71032029764229323174502515),(683,100615649910926),(686,13208413748962376736809),(687,680124364347875382),(690,132505044328583),(692,76171514199766513923522731),(695,554663030919910800977253875736),(698,76473708761182573487063239),(699,13651644583316340760626),(700,57494222524706741202511699522192015386),(701,8634112156672665083962),(705,6936818045462168944774),(706,1058472368484507787),(709,8634112154473641828406),(712,9335174030111171772494),(724,111225787599529900205940815),(725,33853944816850376856010792),(726,61147003124512628533347499552801423432),(727,8633913987295756763182),(731,842271545871089778),(733,9335137989766931775669),(734,767590531065842703451736703001),(735,1139534414541709485),(736,134705409581170),(737,1135037413930401981),(738,828762948696924295),(740,131956495745048),(742,9298240006267967348906),(743,36574175444400737622671416),(744,1058470171138973835),(745,7464223873909382567510261274902572),(746,6936818046562150465651),(747,1657386792527724592),(748,1657386792259289136),(749,1585335794821455960),(750,8633923006042299809964),(755,75264524637605818181296335),(758,842273197621600371),(759,136352328237113),(760,11806479223652350386201),(762,124808731189362),(765,74961665939322517894856766),(767,15235440754),(768,16443400306),(769,16443138162),(770,139104664330354),(771,1693419988130136120),(772,9335137998014544224463),(773,14161436786),(774,1693419987324829752),(775,1693419988130267224),(778,1085494517749522601),(780,103371422700243763445039126),(782,9334894774494520754291),(783,1540287703315791951),(784,297140974715081595626671513649),(785,37480832969660159670714408),(786,307045401834279191255468556294),(787,1693419988130267192),(788,1711436585126035516),(789,1711436585663037500),(792,193520556802128),(793,104576326629737570018746397),(794,9150688572223633391731),(795,467997858884264306003884032134),(796,1711436585662906428),(797,8892389116445774422183),(798,136354878374003),(801,1441187618913476656),(802,1540297597712261145),(804,134704335569011),(807,129207382007947),(808,911200040096166707215636889647),(810,1117027412326383731),(811,53332488683582),(812,279253966913945622),(813,544969643463688217),(814,106115422871725),(816,3579082729849252003862),(820,4612208498113751007292),(821,1080977721431433265),(824,8486344547104082747565),(827,66526963695678),(828,9335133493865563725938),(830,544999332492329016),(832,950359589014364275),(833,626472622134709627167687671923),(840,34456525915544702910005271),(841,3383355),(843,8855419053355559501905),(844,3473470),(845,4612231017211466842174),(846,1585329197751664719),(847,16643727385),(848,563009333223759931),(849,4464621029225822404656),(850,3539006),(851,126458401448087),(852,3440702),(853,11806479219254303776797),(854,68312389427989571186147442),(855,213856219643910),(856,1035941727305842822),(857,70730646931628243549544618),(858,626472622171535567917967384691),(859,213308745809960),(860,6369444173129812637842476311650351),(861,222652312666118),(862,224851335921670),(863,224853617901608),(864,8634008574435555172495),(865,3449143),(866,76473561187229983072297136),(867,53332488618046),(868,3547451),(869,76473745582604879591497916),(870,13208337187767436369967),(871,3099395317540793450536),(873,13872496536165609381943),(874,1139543212648005808),(875,11806479223652350410805),(876,37783396492986989851140125),(877,33853797224876791600390188),(878,220455571390504),(879,3407934),(880,91277847448039477437923375),(881,97318255845422),(882,162181455118376),(883,164380478373928),(884,9335174029561348718773),(885,120409074057386),(886,2398346971951317467150),(887,3506238),(888,8855274888140710928435),(889,131954281717937),(890,3547439),(891,932341341542989970),(892,1035951069798907993),(893,6899911046515867697286),(894,15235178663),(895,614091105900292572028834799814),(896,8486186851289478258712),(898,1139540460647653546),(900,3948017612972844769342),(901,3547447),(902,19647332235251280530194458),(903,3416379),(905,33853797224871843798065196),(906,14020088512500852293692),(907,579425459663898580501503492230),(911,3948013103325702045758),(913,3547457),(914,3187015),(915,3099395317538511470598),(916,37783396492999086156791868),(917,3514715),(918,9335065914029274144883),(919,842269899086971035),(920,130307833077937),(921,481918149437284378),(923,100949475338874793171804174),(924,8634058125027579355278),(925,3481935),(926,3514703),(927,132505110650929),(928,11806479192865622130736),(929,3383639),(931,4243233078743476396079),(933,3514711),(935,1445706064028319770),(936,3416411),(939,1058466323049701515),(940,623996742093032378955101233304),(941,1085496717980950733),(942,8633913996085943459883),(944,114363102052491),(946,1932087675817869326),(947,8596691704486682132559),(948,193522167455824),(949,29079742750146929419105614792311136282),(950,111228887008355488753393767),(951,8892366585255309992070),(952,127005338452103),(953,856725237389638863760793190426),(954,3449191),(955,3481959),(957,508960090113040446),(958,1008919576429928526),(960,579425459663898580503449682054),(961,544988887400448062),(962,62871780418786778531545202),(963,70730646945145091490701512),(964,1139540462795399282),(965,8892344070006086434985),(966,74960485185570012525985816),(967,1892466),(968,200666509836360),(970,554662426678488025538120286344),(972,37783101309053563100954672),(973,224306882355276),(974,940939013525403965817992208413),(975,8670987647470515396778),(976,13355924648408021327914),(977,1117015859333111863),(978,931005871429744086342015844406),(979,3948067152568611627070),(980,193522167455836),(983,8265123215508995792923),(986,563003285842886718),(988,1135030266030194751),(990,123709890977992),(992,1121528812326477993),(994,4243188036150199787542),(996,4612231017210392854588),(997,102816418226315),(1000,35738289143856),(1002,1085495068377948360),(1003,70730278001253119375802483),(1004,1053957225595887754),(1005,4243215057748501323838),(1006,103371643899063401802514511),(1019,71031291772857637833588850),(1023,990912329109028979),(1033,1139543212648112304),(1046,824254950284402785),(1048,1008927827197239452),(1049,842257253092409482),(1050,100617059254407),(1051,563003285104476189),(1052,48383209750550),(1053,131954280636463),(1054,8634062628076712738963),(1055,76473192009125538680750227),(1056,463919145432891414),(1057,7261716727097430491967127309467727),(1058,986402130398109811),(1059,129204093018158),(1060,1558357079218675738),(1078,986391135013691527),(1087,100616522227758),(1095,916146359718113031114648567858),(1102,1139543212647907389),(1108,9335043359739870691353),(1113,9335169526511208890573),(1117,8043645193032022056987),(1120,981870487184015422),(1123,986399381619105906),(1124,8855301948774091194429),(1126,2547774),(1127,12322934004627232383050),(1128,15033630809),(1129,9335169523761758806131),(1130,71031734548770148404281482),(1131,8265123242997524987979),(1132,9150621011627119288416),(1133,9150621011629736509529),(1134,8486340029207381065789),(1135,9150666047626010296409),(1136,83571004416057),(1137,3449209),(1138,3088705),(1139,62266764097633004798066744),(1140,9334894770645156020338),(1141,8634062628074497925234),(1142,76170370280882236046180414),(1143,138553095626845),(1144,36574286124867380446683161),(1145,109412029908191688335450154),(1146,71031291808897980798419078),(1147,83022926962826),(1148,891813340661211182),(1149,53332220182590),(1150,9335038901779036323954),(1151,96723215973969593341820976),(1152,6899902034917157068915),(1153,1523775),(1154,4243233078742872473638),(1156,1058466873409667279),(1157,842273747042099354),(1158,56826413428427738337034390),(1159,76170997623352613364146330),(1160,1058448728514674830),(1161,6936818041062712983666),(1162,11142297321521979711530),(1164,1441214007528063023),(1165,8855419025868775497821),(1166,522480785270915134),(1167,9298086840439994327101),(1168,9298212941231439978587),(1169,8486322025257252274310),(1170,1085495068646342832),(1171,9150449853955188408377),(1172,11142315338119512449038),(1173,35738087718941),(1174,8670811987839701573747),(1175,9335169526508390031475),(1176,11437526296992653131814),(1178,9335169523759611019379),(1179,139104596893867),(1180,8154325639884241059904),(1181,1139543212648366288),(1182,7490080713748104462364),(1183,1441214007528095791),(1184,1139543212648317130),(1185,136905037275306),(1186,139100771729565),(1187,37783396492990289057349692),(1188,129205234262155),(1190,3514721),(1191,2892097),(1192,139101174472872),(1193,481918149437308975),(1194,4243233078743140909098),(1195,8670992137874325233798),(1196,34156102444244244965580829),(1197,846779544618819726),(1198,131956429406289),(1199,72844680538322124993282214),(1200,72544183090809514660061227),(1201,8634112177563386011744),(1202,1013431426891784399),(1203,139103322218696),(1204,6936818041063652671602),(1205,3481903),(1206,113809252540550),(1207,9298244509318174343337),(1208,9335110970919221846163),(1209,8080367511959618699286),(1210,120960977592459),(1211,932341891634372743),(1212,3383607),(1213,9298240005718076661856),(1214,70729060313450380912541810),(1215,1085463728806281351),(1216,111225787599529898595065903),(1217,3449175),(1218,3088727),(1219,70730646931628243079479430),(1220,463901001410535438),(1221,8634112168221497196715),(1222,139103053766856),(1223,1117015865104736310),(1224,2892119),(1226,9150593972441799458873),(1229,106114953126063),(1230,113811266068650),(1231,279249568330498086),(1232,96720965439677298989580344),(1234,7707625169460437423097580949741640),(1235,4243237584543737692202),(1236,120409073827982),(1237,842269349062525062),(1238,32989308600346),(1239,12550627462),(1241,1585403418477600860),(1242,102816082477195),(1243,8855473083357954695207),(1244,517946946456313882),(1245,113811198787734),(1246,1085473625686343855),(1247,1630433370859986986),(1248,986402131471908998),(1249,623996741465770981068261556284),(1250,193529080586332),(1251,6937138747480012538685078341345305),(1252,12987642871351694524513),(1253,4243165518152600174618),(1256,9335169526510470668403),(1257,28724166703),(1258,544992735422562360),(1259,1080987066072694873),(1260,846820508149536170097108516886),(1261,132502896615563),(1262,623996742093032377856596467912),(1263,1058470171944525939),(1265,562985691710357533),(1266,8486340029205837258813),(1267,8265006121920630620221),(1268,138548934615101),(1269,1062978719843836079),(1271,623996742093032377855321178280),(1272,1139531114798620787),(1273,102816149790859),(1275,9150670557827942449320),(1276,414381199000584218),(1277,1117015865373171770),(1278,61479310120983582144144381721146966065),(1279,113809051148334),(1280,13651108587333000847410),(1281,1135030266030686301),(1282,8892371093803075444872),(1283,129206173802669),(1284,616566985831266862540575596744),(1285,3579082731499056414794),(1286,927825094242934862),(1287,76473708761182573486997692),(1288,1040445877024571527),(1289,1116994424628682904),(1290,6936818044912748806259),(1291,3449203),(1292,8634058125027579388042),(1293,8634058125027579117706),(1294,132502963200105),(1295,9298244509318241452204),(1296,9298244509315087335593),(1297,1585320401255915597),(1298,623996742093032377854448730280),(1299,623996742093032377855052742828),(1300,8634062630277010899082),(1301,846779546565034131),(1302,864792845160399020),(1303,113809252540554),(1304,8486484158686758821927),(1305,517964540789899290),(1306,842273747041992818),(1307,1135033563760001095),(1308,102816753819802),(1309,70730646877534465519370282),(1310,98967926169768),(1311,70730241049186286936604787),(1312,8634062628076712550547),(1313,101716906614956),(1314,8633918497494601515146),(1315,828762947891413043),(1317,1918659564040838266886),(1318,32340684347767820887670790),(1319,931007081019835655304376189044),(1320,3416435),(1321,4612231017210124419128),(1322,487304290122605574295806762269036482232358),(1323,1103481976277581939),(1324,100615448510598),(1325,12282159242),(1326,1441187618846343197),(1327,13651153631026661179442),(1328,8633913992245169733770),(1329,1630433364417462346),(1330,76170591763467142023053466),(1331,4611978784841981575194),(1332,1116976274834137143),(1333,76171218835662161023672476),(1335,120960977617083),(1336,11807033199941621612591),(1337,132505379938511),(1338,12987642854854590472272),(1339,13208332681418425950255),(1340,129207784136843),(1341,9297861658260877738046),(1342,1058466322848465038),(1343,8892393616199191724208),(1345,6899902032168378056819),(1346,792356587177400500631468752944),(1347,1540284403572727833),(1348,1139543212648317098),(1349,1134992874514612286),(1350,932356185352691847),(1351,1058448728581857422),(1353,1139544862318485724),(1354,103366643605651),(1355,8264979062936450875450),(1356,76473450479738444485828722),(1357,2040035),(1358,15235211379),(1359,1859767),(1360,1139531116342493384),(1361,1080959572443119676),(1362,481917599077490714),(1363,4464634531777159290905),(1364,15054128499941815550031),(1366,3481963),(1367,139104060407989),(1368,130303873360014),(1369,103915594293390),(1370,96218677321870),(1371,869297544567668850),(1372,869297544567799922),(1373,1103484175300837491),(1375,3416427),(1376,67706708771828323725066298),(1377,126451555590243),(1379,562985691509047338),(1380,1085481323139809415),(1381,109412029908202684592807978),(1382,7342801794834034060705374474338346),(1383,10268893322),(1384,13355960682153647882282),(1385,7343088965789655503642497999257626),(1386,1135026963334570077),(1387,13892706350),(1388,1843224),(1389,57493532858407334707833202927762669594),(1390,1085491220020134095),(1391,8265082709507608797327),(1393,1135026965079121974),(1394,66524816007216),(1395,131945757810735),(1396,492770742851743850281249112283767907377248),(1397,544988887132012606),(1398,14020088508102268911676),(1399,563012080190840879),(1400,3121214),(1401,292768064666525721),(1402,113810661916807),(1403,1035942277397676171),(1405,7084252354570109820987),(1406,121510599155912),(1407,114363102478511),(1408,3800466176731903418390),(1409,9150670557827942711496),(1410,7084401006900703273116),(1411,136904298930380),(1412,121510599188622),(1413,7084387452663326171179),(1414,1117015867520663641),(1416,436884901942657053),(1417,108203325485551235583762470),(1418,9335151511563212128460),(1419,123709286916303),(1420,113813011087535),(1421,7261682063565781206096727329161263),(1422,7261682063566002567025611843829807),(1423,74961887183172657987985472),(1424,4243165518151660650518),(1425,13577312604388663763017),(1426,1139539913039519898),(1427,563003285641347101),(1428,1058466322915647686),(1429,990463861641951598581708652594),(1430,120410617782426),(1431,842274297670394003),(1432,72543814246066556087287866),(1433,4243233054552609906714),(1436,4612122917624525439038),(1438,8634067138824709456076),(1439,11806479192865823457309),(1440,936862533691826311),(1441,9298244509318241820880),(1442,120409141239986),(1443,96217603448967),(1444,544997681681326127),(1445,9597673518),(1446,13356005721448725102666),(1448,80273946525742),(1449,134702725243050),(1450,12765709902292852490266),(1451,136354542829625),(1453,1139539913509396685),(1454,1139539913509298381),(1455,136902151184556),(1456,62126769537071),(1457,13577348635934797389872),(1458,517963990832758806),(1460,8670987639222433071242),(1461,1139531665762771132),(1462,1504317188130594886),(1464,103371644061172647422713878),(1469,114363102478471),(1470,71335294263840300300902575),(1471,1085491219147604103),(1472,1035942277397692616),(1473,114852565094406981922807837),(1474,13208413754460270772294),(1476,1499250),(1477,12766200791353097052186),(1478,100953940049995798590119950),(1480,76473450479738995382894798),(1488,36573880323514957748928556),(1490,98416425255046),(1494,129204361674891),(1496,1053958323832209555),(1498,1035911485299933273),(1499,8301976199303757439023),(1500,9150422813657874776121),(1503,34760417753075722844979226),(1505,9298244509316563935374),(1506,6490985163970653630572395797905455),(1507,1842040971433844776),(1508,12416393279),(1509,123707943551004),(1510,76473450479738995181469876),(1511,11806479223652350386231),(1512,264948790447315183715521740814),(1514,596758433233301074223645048888),(1515,981886983818403975),(1517,1085491219147350155),(1518,8855365002463449587776),(1519,76473745650166570851860680),(1521,8855274878243026100282),(1522,4169428084752198025295),(1524,113811735634063),(1525,129207784521837),(1526,9150670554525783621741),(1527,1139544860908806301),(1528,9298240006267967611082),(1529,76171182131347190535807180),(1530,1540284404378034201),(1531,1121528814205608112),(1533,594282251514012639668725186702),(1537,128650578813027),(1538,71637525817823699488276651),(1539,534850550051423518200377278598),(1540,9335174027361318961352),(1541,1139543212648267957),(1544,1008927826593300680),(1545,8597218666330316988586),(1547,9150670557827942645841),(1548,32038674276311596202786826),(1549,132506990485703),(1551,106115557187752),(1554,130305953980587),(1557,1630361895557636173),(1558,198465338834984),(1559,12987016787981838704669),(1560,8080516178031825715357),(1562,188029843734550),(1563,7600842269375960531078),(1564,76473192009122789901680778),(1566,132506990739537),(1567,614090803521092522911132483632),(1569,1139543212648243401),(1570,911198831170329078187952701488),(1571,108203325485551235583762511),(1574,1058452027854921882),(1575,9298244509318174605513),(1578,7600923335263932358715),(1579,1581110),(1580,8043645190834743615543),(1581,139100906021032),(1584,1139544862318362829),(1585,1085496717980852429),(1586,136903761952921),(1587,1058448728111824942),(1588,1837517581872365639),(1589,136901614207129),(1590,916148173254470455440685531186),(1591,1441220604597854256),(1592,1139539913106481325),(1593,1139547609687875765),(1594,986391133134340230),(1596,6936818045460759527558),(1597,15637487750),(1598,11437499272096421175334),(1599,864788446912536744),(1601,103371201222221288081719318),(1602,842273747645841542),(1603,842273747646120104),(1604,130306826453197),(1605,74962293209700666021634190),(1606,1499200),(1607,1085473625619234989),(1608,113811735658631),(1611,864759854173741120),(1612,7342856270845887814182767992504394),(1613,990912328102002771),(1614,8634112168222302503083),(1615,1058470171944280203),(1618,1121523865061097589),(1621,9335169526511544565977),(1622,1040445877025063113),(1624,1842034374364004401),(1626,1035951623917658314),(1627,6899906538517656944782),(1630,1013431426086387854),(1632,9298244509318241714379),(1633,9335137998015349399721),(1635,8043645193034236928064),(1637,205064556347464),(1639,1558308699096301594),(1646,936862535436583047),(1647,1540294300586934294),(1648,1540294300586934342),(1651,132503030800430),(1654,9335137988668561154249),(1655,581900130853547722570575782056),(1657,995415378242396298),(1662,9335137992516986142927),(1663,37782916796574629567627293),(1665,515045625596326953935000191002),(1667,13429788193594314203180),(1668,1819489987075645487),(1669,120410617757883),(1670,102816485294234),(1673,1058449279075868826),(1674,119861331779730),(1676,120406792102030),(1680,896312544523829383),(1681,120960977551507),(1685,114363102445743),(1690,8670987648019868237962),(1697,1139531116342476954),(1700,9298023808193931870364),(1701,9298023808193931911324),(1707,50179614501320403205255507223513284614),(1710,9150620988537844391975),(1712,13651113095329869160503),(1718,11437499272096421175318),(1722,1135009371148263485),(1725,120410684416142),(1726,139102919409821),(1727,100065759912075),(1728,100615649869962),(1731,8486511180284925698087),(1735,127007553347719),(1737,1053963823470960778),(1739,128108541304966),(1741,126458401448070),(1747,569514685130430389350961315975),(1748,12215238719),(1750,1058469622188712090),(1754,623989789920938291659305222299),(1769,102814606057614),(1772,986399381686542483),(1774,8670951612624236003466),(1776,102816753819818),(1780,102815948431406),(1781,9150287705671201398812),(1782,6862977020473640075402),(1785,9335169526511208620205),(1786,1139539913509036205),(1789,12886392895),(1790,1053925883809448025),(1791,833262149740863630),(1793,10402971711),(1795,1008891537675518010),(1796,1139543212648366256),(1800,12886327359),(1801,12885418031),(1802,120409141239978),(1808,9150404784419448447030),(1810,106114751733806),(1818,9335151511563211866284),(1821,71032730812578761746538634),(1822,1058470170803527855),(1828,12885418039),(1829,623994626140594960057253593254),(1833,1139540462124204220),(1835,1085496717980590253),(1839,111225640025577860217970735),(1845,1139547610761617589),(1847,1085491220020134100),(1848,1139544862318485692),(1851,990912328639144093),(1852,13355929156955920621615),(1854,1058466322915647630),(1858,1116992773347287094),(1862,891813343278465159),(1864,136354475475033),(1866,927825092632322126),(1867,1053965468308422745),(1872,8634058125027780444298),(1873,9298280541963685331113),(1874,6899884020519520125071),(1875,1121528813467541680),(1876,119857237205085),(1877,102814404690054),(1878,6936818041062713122950),(1884,128657693171867),(1885,120410617364573),(1886,1049437680969285774),(1888,13208386729564038815782),(1889,1058466322848104590),(1899,1612345298024783910),(1901,12618117945200270843926),(1906,1040437628540108969),(1907,8080516174183870578843),(1910,1139513522210095258),(1911,846779546028318867),(1916,126456051392551),(1926,1058466873409659027),(1928,1058466322915647623),(1932,8892389113150192607367),(1933,5111783787106199810167835981381839),(1934,9150670557827942711495),(1936,1035951624051876045),(1937,37782510950181812616658984),(1938,11437733493362508881970),(1941,9335137998015349260457),(1943,1013430876934668495),(1945,921139219441970303187357696050),(1946,9187577559522083152025),(1952,1139543212648169648),(1954,309514329703889416103032922159),(1955,129206173704365),(1961,131954281685039),(1962,13429788193594314154028),(1966,7261399777570449922909246547361830),(1970,9150404801458388541468),(1973,1135026959375073342),(1974,76169411027718040785748122),(1976,932341891634348167),(1977,129205167022126),(1978,96768164479022),(1981,96768433111086),(1982,6789090952341407989849),(1984,13208332681419029930031),(1985,842268248410013742),(1988,16643792985),(1989,136351656190009),(1993,106114953125934),(1994,102816485367922),(1995,842267148361449518),(1998,100065759207481),(1999,10200997911),(2004,136343804387383),(2009,1062978719373934731),(2012,138542827675707),(2014,85766269542459),(2023,1139540462795194525),(2024,109411734719758510718410799),(2027,2039922),(2030,1824007880823758854),(2036,108203104088588605979025455),(2038,1823988087198466058),(2042,9150639005135377129515),(2044,9335151511563211907253),(2051,9150422813660022513722),(2054,9298275989428407902297),(2056,1134990677303369817),(2061,76473450479738993033724076),(2074,1058470170803527819),(2089,76171476923427309207920729),(2090,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571237 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196444f820d1689 0x15442a987e513aa 0x5165b28839068a 0x37ec41981211d22) (w 0x7940cb81050a62 0x83408582ca829f 0x4840a28e850cb2 0x14c46fd814f0236)) (q (w 0xe3c44f4145820a 0x2a145728579123e 0x3c406f84b70ee6 0x1b7c3a88111019a) (w 0x5120a7c6a50e46 0x4146fd814f0146 0x8401f81e303ce 0x4c02f816b035e))) (q (q (w 0x191c31f801382d2 0x2bec44140218fc6 0x1344171403f9aea 0x5165788aec820b) (w 0x39da0a7c5a3134d 0x11cc2e7416989c6 0x18c47b416b8502 0x2e244228430835f)) (q (w 0x118c4c2860c83bf 0x8c6754863083f3 0x906435848b10bd 0x10541e7804d02d9) (w 0x8aa127c0a3068a 0x2a0c52281a3025a 0xa0e26c88ca84f7 0xfe01f8d7510bd)))) (q (q (q (w 0xa863f788ef0c61 0x792154c3ad07d5 0x8ac7b642c78e72 0x298439886f30d0e) (w 0x35fc76180231ee2 0x47408b810b017a 0x110c22284050236 0x22c218806d162e)) (q (w 0x643cb8c4485db 0x1e3c7eb8b5702ae 0x8c7b881e705e3 0xbb408d811d017a) (w 0xfb404583cf009a 0x2edc1784023880a 0x8c3f1840507da 0xbb608e83cf009a))) (q (q (w 0x9ea178c08b0179 0x9ee04582f10006 0x9ec178cec30861 0x22c08d810f0216) (w 0xbc213dc2ed0046 0x42c08782ed0116 0xfc551865085db 0xbb40ab8797162a)) (q (w 0xff420283ed022e 0x2c5c221811d088a 0xf3c02680230fc6 0x46c05e402384f6) (w 0x8e01182490116 0x1484221842f1711 0xf9213dc0230116 0x1e3c35389c117d2))))) (q (q (q (q (w 0x9ec68a8441085e 0x9ee01180bb0116 0x10c433c834d1545 0x240ef803e85db) (w 0x13455182d309ca 0x2217ac043079e 0xf3c02682f505da 0xbc45c442ed822e)) (q (w 0x220c64b879885e3 0x10c443a8679007e 0x25d443e887b022e 0x2edc176800903be) (w 0x10141f680430fc6 0x3272176cb170886 0x19ac0f1818f029a 0xfc3e8414d83ce))) (q (q (w 0x1ac41d184310cf2 0x45c02183cf009a 0x191c00481df05e2 0x240ef8c8d029a) (w 0x43c08582f105da 0x2ec13d8b17080a 0xc0a011c08b0046 0x248c3f1410b8746)) (q (w 0xd041cd842c821f 0x1d2c4688462829b 0x28c1e7804d0dde 0x27020c7c023082a) (w 0xe9456741df8116 0x17ec3f7427b831e 0x1e3c7eb8af707da 0x10c401183cf009a)))) (q (q (q (w 0x5341d6842d067e 0x63c089827b0116 0x8e0c780b303be 0x93c04581af07d5) (w 0x3f5c74840238046 0x63e77c899e829b 0x95a0d7cc630919 0x2a428241df863a)) (q (w 0x3a8c2b48154849f 0x2bfa0aac0430066 0x10fc31042578712 0x19a40a284890fa2) (w 0x9ee12c8018828b 0xcb40fd81e71139 0x182c25c42ed8502 0x6ac60c42f189c2))) (q (q (w 0x13846218e6e85eb 0x31d447a431d867e 0x10ba193c14b193e 0x11c43b409b8136) (w 0x19fc2904347915a 0x181c30b8712869b 0xef478843618c1a 0x2aba1cdcbf30742)) (q (w 0x9ac11543bd8962 0xefe2db82d084d7 0x188a14bc2970fc5 0xf1e0d881ed03d6) (w 0x36c0038005186d 0x1c645e243cb8172 0x1aba1ebce1302ae 0x2b921fcc05d00b6)))))) (q (q (q (q (q (w 0xd9c30743fd95ce 0xefa1b3c55b0a76 0x66460f81430e5e 0x19b21dfc9f30626) (w 0x104454d879f0a22 0x15cc3e083bf0332 0x7f402683cf1d46 0x4ac481811d008e)) (q (w 0x10c010863c8833 0x12f2216c1290386 0x183c3ee8611082a 0xafc3fc874311c6) (w 0x304c296875f0ec6 0x1d644b785010aa6 0x3a4421683bf0fde 0x7f402689bd0832))) (q (q (w 0x45408e80470232 0x288215fc0431206 0x7f415f83330626 0x1e3a15fc903008e) (w 0x70c5098a270026 0x63404f43138626 0x307c4de831316be 0x4644818047057e)) (q (w 0x10c6d4804303fa 0xafe0238902813f 0x13474b8be5115d 0x33fc5f288268627) (w 0x135c3b343bf809a 0xefc234831b0cda 0xc4e02683130b46 0xc4c45b901117c9)))) (q (q (q (w 0xccc125863d0fea 0x63402f8b4505a6 0x109c1838d7b0122 0x1fbc5148a3f082a) (w 0xafc04f804d079e 0x3c408a811d0232 0x10c48181ff0386 0xbcc100852e8497)) (q (w 0x92c18a8d13189a 0x240c07882bf013e 0x225a100c0431b52 0x29d41298b010c7e) (w 0x2b5405484750f8a 0x804571841b0f72 0x46408e811512ba 0x10c02683cf057e))) (q (q (w 0x11d43304201813e 0x2b8c20d8ad50152 0x94e100878e8497 0x105407881ff1451) (w 0x426b80f9112e 0x28dc42a8827101a 0x46402683cf0696 0x94c0218047022a)) (q (w 0x145c4c887dc8003 0x28a420a814d009a 0x412580f103fe 0x11c08a81190402) (w 0x1341e7811d12ba 0x61298043013e 0xc54153806712ad 0x43f740f9808e))))) (q (q (q (q (w 0x27c08e825301f2 0x302a000c903014e 0x4708409f9722 0x5360ce8a88814f) (w 0x29c03386fb1205 0x794162827483ff 0x7fc08880a71206 0x29c48181ff196e)) (q (w 0x2cbc4d5843483ff 0x7fc05d8903014e 0x240c0ff80bb135e 0x17dc01e807683ff) (w 0x14943d08a0107b2 0x47248099071e 0x1de20e804d0696 0x2f246fe86411179))) (q (q (w 0x285c03b409983fe 0x1d543a9873b155a 0x1de026838f199e 0xd8c1ad816f1d19) (w 0x272c5df84cd0716 0x203c4148099014a 0xd2c06f80cd00ee 0x14bc71d8e030016)) (q (w 0x240c07880ed0a66 0x7fc5e4804d079e 0x1d143a88b8a80ef 0x33420e8077083e) (w 0x3b4299852f1c76 0x1341e7890301e2 0x2e2448180f10fda 0x1de0008e130fc6)))) (q (q (q (w 0x1de03b86470fe1 0xe3c5e84099906a 0xd2c3f98525009a 0xa72052c7ed009a) (w 0x7fc4818e4b124a 0x1de43a5861e82df 0x1fcc3ef8c4708f6 0x1054213816f0fea)) (q (w 0x1341e780a51452 0x19043fc80591792 0x240c51c812f02e2 0x243f881ff00ee) (w 0x470981d700be 0x65c0c6809902ee 0x1365c489030332 0x13403b8a590221))) (q (q (w 0x29c4818099032e 0x1dc0ff890304ce 0x2647528eaa809b 0x7fc026826904c6) (w 0x13605380771206 0x602680011bf5 0x2332026c1130a01 0x2344545405f8002)) (q (w 0x19dc44840778002 0x437740998002 0x29e00086a4814b 0x23ea0b7c4750a2d) (w 0x11ac1c541718002 0x66604f8bcc831b 0x443e88c90911 0x7fe3bf856283af))))))) (q (q (q (q (q (q (w 0x22e2100c00115e5 0x11ac278424b8a4a 0x275c48d851284a7 0x4e41274263914e) (w 0x40e842678002 0x73e00081ce83a3 0xcb20e9c00103a5 0x419542698002)) (q (w 0x976000825c853b 0xca212fc00104bd 0x412d42bf8002 0x986000826084b7) (w 0x195a183c00113c5 0x459c43138002 0xcae0008b3e8653 0x1ed2196c00114a5))) (q (q (w 0x432c43338002 0xe2e000865a86c7 0x19f20abc00102ad 0x435443bf8002) (w 0x106600086de87b3 0x1c2220dc0010d31 0x45ea442d8002 0x110600087da885f)) (q (w 0x3f2221c0010dad 0x448240fd8002 0x12f6000891c891b 0x62a266c0010d8d) (w 0x46ab418b8002 0x13660008ac089a3 0x2baa26dc0010f91 0x43c144e58002)))) (q (q (q (w 0x13e600087d089e3 0x267a27fc00112a9 0x424e45058002 0x144600089d4893b) (w 0x1dea289c001164d 0x435145178002 0xde600083788a8b 0x23fa2a7c00111d9)) (q (w 0x44d0455b8002 0x158e00089f88ac3 0x622b4c0011465 0x419240198002) (w 0x14a60008528864b 0x21022bcc0010d35 0x41ae457f8002 0x8d6000823486bb))) (q (q (w 0x1e9a2c7c001106d 0x44b945a78002 0x182e0008a7a8b9f 0x2a5a306c0011515) (w 0x425146218002 0x188e00088c08947 0x30fa244c0010911 0x455346518002)) (q (w 0x61e00081868caf 0x122a067c001019d 0x40a9448b8002 0xdf6000837c82a7) (w 0x11fa0ecc00103b1 0x410d447f8002 0xb0600082c08437 0x22a204ac0010129))))) (q (q (q (q (w 0x438646598002 0x84e00082128cb7 0x111a330c0010f19 0x438f44478002) (w 0xcc600083308cd3 0x19da335c0010e6d 0x439446778002 0x113e000844e8cf3)) (q (w 0x17ea0adc00102b5 0x407f45fb8002 0x63e000818e81ff 0xbaa33dc00111cd) (w 0x40b542eb8002 0x7ee00081fa82d7 0x5b20a7c001029d 0x45b2416d8002))) (q (q (w 0x19fe0008b308cfb 0x15ba14fc001053d 0x44d3456f8002 0x125e00084968d2b) (w 0x78234cc0010ed5 0x409141e18002 0xc1600083048247 0x93a120c0010481)) (q (w 0x40a2424f8002 0x9ee000827a828b 0x12da176c00105d9 0x40d044b78002) (w 0x60008f6a8343 0x26dc053870b04bd 0x89a34dc8590fc6 0x37d4487422789a6)))) (q (q (q (w 0x1a8e46a82f289a7 0x9a20c8c63b0321 0x2d843fa463b84ee 0x1fa2353c7e90d4b) (w 0x1b1e0f386a989f2 0x29c3918f8b057d 0x21a45e788bc8da3 0x1b5e45f885710f6)) (q (w 0x133236fcc030fe1 0x18c08546ef87da 0x1bee5108a6a8217 0x22085c0ef0215) (w 0x106a381c10b1e1a 0x1222383cec10eee 0x2ac006470985a6 0x2942f98206801b))) (q (q (w 0xa14054865706c6 0x181c2f9825c8157 0x79c00c45f38502 0xae413b8a468caf) (w 0x290c116470d857e 0x10c379422d83c6 0xc6f6822d03c6 0x140a580671222)) (q (w 0x10142ef80c48e23 0xe0c1ba8028818b 0xdd46da811086eb 0x14bc062833d067e) (w 0x1c445c481e30c8e 0x369a1bac14b00ce 0x8b40958375006e 0x1432380031bda)))))) (q (q (q (q (q (w 0xdd60a580671222 0x58c56485931605 0xe0c08d83748707 0x19040f1852f018a) (w 0x7943888b890c8e 0xe0c04f80670296 0x8b40f181e5018a 0x191c29780031bda)) (q (w 0x143888b890c82 0x27e0a580671222 0x178a062c4e11815 0x1ffc2c98b030702) (w 0x46c01b43758a42 0xdd4204835b0052 0x1904323812b03ca 0x37b4116809f1e32))) (q (q (w 0x19c48880050006 0xa63888b890296 0x33427c89ad10bd 0xa4271803f0222) (w 0x8b4388809f018a 0x24446f680050086 0x79c0f281770006 0x2ec0a5806703c6)) (q (w 0x19e1c981848053 0x10615b80410571 0xb5c3bb8a170a79 0x106c1ec80190a4a) (w 0x22e457284ad09f2 0x52e585887a813f 0x1a520c2c06d0fd5 0x25427c41e38426)))) (q (q (q (w 0x168434a409585ce 0xd2c3b280a483cb 0x66e0cd8fb28573 0xfc21adc6f110b1) (w 0x1a7411c837586de 0x1c643af829d04d2 0xe0e29b85f88703 0x200a1c9c2d30cb5)) (q (w 0xfc6437900711e2 0x13042638c0b10e1 0xc2427a85ba8813 0xde626083788613) (w 0xfbc1ea83b50999 0xe02271c0a50e7a 0x13d62ec85d70366 0x15e229bc15b1101))) (q (q (w 0x5640f94579898e 0x2b9449882d505ae 0x131c26d45d783f6 0x11b424285108cb7) (w 0x1c2c13044858ff2 0x982378cd87014e 0xfc4dc47118262 0x79c2f4883a8e27)) (q (w 0x18ac16d88768e37 0x32922bcc6130af2 0x26f238ec4a30aa6 0x6940db81b917ee) (w 0x5c42478510836f 0xe5e1cb83288373 0x3e00780110919 0x21d445080fd1129))))) (q (q (q (q (w 0x19743f140119046 0xd561aa87e281fb 0x8da247c34b0df1 0xb6c1004237841a) (w 0x3e0411f82608cbb 0x337c44f423f8272 0x214422088548e3f 0xde41894729909e)) (q (w 0x1cbe1f6842e86f3 0xc4a321c2d70c85 0x13b441247318992 0x15862b087e28e6b) (w 0x118a179c2f30fc5 0x238c36189830be6 0x8d611a87e288c7 0xd941a887250989))) (q (q (w 0xc4c0b8874b19c2 0x19f44ec4351814a 0xf64054898306cb 0x38f43f144c58e52) (w 0x62619181888be7 0x118e4c184630e3d 0xe6238fc6770ff1 0x14541fa846b08e2)) (q (w 0x19fc1ccc8cf0696 0x1c96435886710c2 0x218c4fd833310e1 0x1cde0f381b88e53) (w 0x19c239dc4410fd9 0x145c45841f783ee 0xd6c63646719112 0x1faa3a1c41914a2)))) (q (q (q (w 0x116a39dc7f10e76 0x55c38c84ad0312 0x1b62387c4190e1e 0xfb42fd46d9883a) (w 0x1d2623983128e8b 0x29ca3a6c4730939 0xb6c0a246058c0a 0x22f41fa85a6828b)) (q (w 0x224444f88c3116a 0x1d4e0f384f88b4f 0x48a3aac3ed0e3d 0x25840e841238dca) (w 0xb6c39946e583a6 0x1d8e1478a5c8e67 0x39c431a812b0405 0x18d62d8892f0daa))) (q (q (w 0x48a2ebc2170bad 0xcb4438476582b2 0xfa23b3c86f124e 0x3aa43f7476b9a06) (w 0x21944fd85da8ef3 0x31bc472860e8ef7 0x17a42f181e70aa6 0x1cfc30745e38c26)) (q (w 0x1f3439188e318de 0x178c2d0862b0f9e 0xd822f1c61305b6 0x2c34369876906da) (w 0xd8644f8281112a 0xe061fa83810bb1 0x18c2369c6451009 0x350a1f7c3ef09aa)))))))) (q (q (q (q (q (q (q (w 0x204c1a186c5088a 0x136a26ac9d10daa 0x21c440e803f09ae 0x136c2d5862a8e7f) (w 0x1dfe2f780188c57 0x1e0e2568ae510b9 0x48a1c0c7970701 0x48e16b82d503e2)) (q (w 0xe0638c86430701 0x190e304898d1211 0x32b23c6c2810911 0x21923ccc7bd12ca) (w 0x2aa23cfc86f0f52 0x175c42e47a18f36 0x48e09181fa8baf 0x183a3d3c17d056d))) (q (q (w 0x17aa12ac25506da 0x2a920a8c56b02a2 0x2a84066838911e6 0xdb620a81811a86) (w 0x333a2b5cc8b0fc5 0x28ea307c89511ae 0x183c4524497892e 0xa6416987528f57)) (q (w 0xcfc22283090d16 0x13b459e809d0fae 0x10742048a0a813b 0x1ac4bf89fb025e) (w 0xe240bc8e57008a 0x14bc4a083a110c6 0x19da035c86510de 0x2bc1d683e707da)))) (q (q (q (w 0x16b214cc0031592 0x145c28a850308fa 0x2d24091430987ea 0x215410b8ae50502) (w 0x1b0c0ab87191162 0x4c476b412387b2 0x12044d2440984ea 0x131c14f833308fa)) (q (w 0x162223ec1570f8e 0x7ca240c17d0b4a 0x3d541ae41f384f2 0x1ecc79982b30b12) (w 0xb5416b86bf0f26 0x16221aec3d9142e 0x1c1a0bec17d0362 0x641ae815f02b2))) (q (q (w 0xeea0acc5250912 0xc8c5b185d90366 0x6c62aa8289051a 0x6ce1478811101a) (w 0x283c58283b10619 0x2a62062c31d018a 0x6c4245430d882e 0x138439a41b196c2)) (q (w 0x2c9440988fc8763 0x1afc3d9843a8777 0x1da45648c16882f 0xa64022443b808a) (w 0x9be13787e28533 0x1ea43b484c1017d 0x2f0c4ee8162817f 0xa3c2444589880a))))) (q (q (q (q (w 0x184421945a58fbe 0x107c44f4433882a 0x2db425a45ad916a 0x1c1e1048412896b) (w 0x21c2134c1f104d1 0x218239ac863053e 0x9f4134475397c6 0x406c0da86d484d3)) (q (w 0x29fa0dac4231512 0x14f2211c5b116b6 0x1e4e292815902fa 0x1494240815d03e5) (w 0x1c3c45f415d88b6 0x1eb656388b683e7 0x55c3cb84f509f1 0x1e4e3c9809e89eb))) (q (q (w 0x105458a8c890d0d 0x1ece2fc85fd0c22 0x22423dac0bf0ff1 0x348449147b9941a) (w 0xe2427f47bb87d6 0x84416e89528f7f 0xb7646e88b68423 0x2d52109c21314ed)) (q (w 0x1cd443883ed04ae 0x184c23e425790c6 0xd1466083e288fb 0x2c6c4338a770aa6) (w 0x3e2400043e38af6 0x218c3bd88708f83 0x16c460d8b288ef7 0x1332304c6090c86)))) (q (q (q (w 0xe9c25f464392ba 0x39e2077c00701de 0x257404c42138426 0x23144ae829e8133) (w 0xe6428b47c39136 0x1cf41a58a871022 0x1f16052894d0e96 0x20aa3e4c1e7031d)) (q (w 0x1d4c34b88c505be 0x1cac56a84cd0a2a 0x29c36480a5129a 0x2c0a16fc1570f8e) (w 0x35606a8b3d067a 0x1a5e0368bfb15fd 0xe8454d84e9094e 0x1a4c3af87b509d3))) (q (q (w 0x144c3fd47b58fce 0xf2457f47cd9d22 0xe84253859717e6 0x18fc3e687e08793) (w 0x4643da83c90a5e 0xe8434b47b5822a 0x77423a856e8d2f 0x464052894d0adf)) (q (w 0x22aa3dac7b5022a 0x85c27487cd8716 0x3a4419644e990ca 0x18fc45587a30f9f) (w 0x13a445683c90a5e 0x1f321e4c1191016 0x167a274c865042e 0x5dc2748a9b1092)))))) (q (q (q (q (q (w 0x219405282bd0e56 0x1ebc44a81191016 0x1ed443281150792 0x13a626b823a8793) (w 0x26723d7c9370349 0x172c37047b59336 0x1ed43f18e791fd2 0x17e43088ff90f5e)) (q (w 0x1dd405386f50a4a 0x106455f83d9142e 0x223d7c2170216 0x1fc4075810d1422) (w 0x17e420a85250972 0x130458a86110946 0x3a440b8831307da 0x1fcc3f382170a6a))) (q (q (w 0xf241ec8a170232 0x130458a44a38216 0x17e414586110626 0x18fc3f885250f5e) (w 0x128c3f382170a6a 0xf6450b81190fe6 0x2bfc3f144a38792 0x2534251856e8a6b)) (q (w 0x128e08a8119014a 0x13a63fd85a309d1 0x13a4462828b0a25 0x128c3e387e70fc2) (w 0x4641e487f302ae 0x5c21e4c7ef022a 0x1fc2251c95d1d22 0x127c74a828b0732)))) (q (q (q (w 0x128c31f894d0b02 0x25740b880a50e7a 0x133475483c90232 0x1fbc1e4895d022a) (w 0x5c408c8e908517 0x1df2251c3c912ba 0xf244ae81710232 0x1ecc29286f889d3)) (q (w 0x85c26083d9142e 0x25640b788088adf 0x2534175856f0636 0x18fc0b884cd014a) (w 0xa2c3f981150232 0x13a425183c912ba 0x246c31f856e82df 0x464251816f10d6))) (q (q (w 0x13340b887f3022a 0x182c1e4895d0516 0xf244ae81150232 0x1c2c127416f8fde) (w 0x1f7c2aa8484849f 0x144a145c7f10ff2 0xa2c41588c511be 0x1fc424e87f88517)) (q (w 0x5bc33781191d22 0x46408a828b0fea 0xa2c0b7878e8517 0x5be3f7816f1fae) (w 0x382475e81af15bd 0x7f41808f411026 0x1d1208fc1b5023e 0x39c419a8f410d8a))))) (q (q (q (q (w 0xcc08f852f054a 0x6be08a816f01a6 0xa2e30690531365 0x464175c0a5129a) (w 0x1e744044301822a 0x1b427b431b8ffa 0x45408c80768793 0x85c22f41af835e)) (q (w 0x18444d983f10ebe 0x148c6058e710982 0x330c08f812f12a2 0x1e3c08c80d30066) (w 0x18fc180816f035e 0xcd4227411f835e 0x21bc80382850372 0x6be0b780331006))) (q (q (w 0x151a0dcc1fd1339 0xa1602181fd00da 0x245423687370ff1 0xc0605386f50302) (w 0x6e43f181af0fe2 0x34c0198c9d1d22 0x4640b7811f0fe6 0xf8c14287e2866b)) (q (w 0x21c440e858f07da 0xf8e1ec87750086 0x1d6437d8bc30af9 0x4032036c1fd00da) (w 0xc0434a85f90ce6 0x6041ec8a170a4a 0x254c16e821712a6 0xf8c10b806d0fc6)))) (q (q (q (w 0x55400181b687e3 0x4640fe83c90372 0x79c50e4155822a 0x6043708fe90d2a) (w 0x5543f1895305ba 0x1fcc1f1821707e2 0x1bd408a811902de 0xcd41ec8775014e)) (q (w 0x401c2894155823e 0x8ea0dbc871103a 0x37ac37d84d717da 0x1b8418081e7201a) (w 0x55c3e380a70dea 0x144c45b41b7836e 0x1f8c0db882711b6 0x4640b787f300da))) (q (q (w 0x3f5c08f8335022a 0x1f74403406d82aa 0x105406a415597ea 0x5c431183ed02aa) (w 0x25344d984c11d22 0x1b402180a50e96 0xcc08a8119023e 0x46408a807702de)) (q (w 0x4bc35a882280db 0xb4c07d8351140a 0x1f8c59989530932 0x363c30a82850062) (w 0x3a44189817107da 0x34c29987f3079e 0xcc0d78217023e 0x1b43c78119022a))))))) (q (q (q (q (q (q (w 0x105410a403182de 0x3a4431189d1167a 0x253401889b30982 0xcc08f80a50e96) (w 0x1b43c781150232 0x18fc175403182de 0x45408c806d0062 0x31f41c186268063)) (q (w 0x1fba019c2170c26 0x11ec05540318062 0x2ae121856880db 0x282429085711685) (w 0x1ba06ac4050bce 0x70c0d1406f8386 0x47e0e1820281f7 0x1f8a0aac1970fc5))) (q (q (w 0x76c3f1406180c2 0x65e0fa87e282df 0x1f8a0d1c1c31459 0x2c643f141af9562) (w 0x6e655987e2836f 0x1f8a0edcbad0fc5 0x70c3b641f5956a 0x80e0e18bb083fb)) (q (w 0x1f8a10ac1c316d1 0x24043f1423b9432 0xa160e18c388487 0x1f8a16ecdf30fc5) (w 0x38ec3f142eb9bda 0xcd66ff87e28603 0x1f8a1c1cead0fc5 0x143c3f143c99376)))) (q (q (q (w 0xfc62e287e287c7 0x1f8a227ca8d0fc5 0x2d043f1445f9a56 0x12163b787e288db) (w 0x1f8a24cc9870fc5 0x3b9c3f1449d9dde 0x13a65be87e28947 0x129a0bcc1c302f1)) (q (w 0x38c3f144a78386 0xcde19b87e281c7 0x6d227bc5830fc5 0x70c31b41b58386) (w 0xa4e14987e28a1f 0x1f8a289cc9f0fc5 0x2cbc3f14547936a 0x15c64b487e28adf))) (q (q (w 0x25f22bec1c31489 0x70c63f45838386 0x171660987e28b1f 0x262a138c2710fc5) (w 0x70c02a460b8386 0x185668987e280ab 0x1f8a269c4d30fc5 0x276c3f146378f96)) (q (w 0x1ad60e1883e8ce7 0x1f8a2eec1c30bb9 0x37d43f146c593d6 0x17462e887e28df7) (w 0x1f8a39bc1c31079 0x50c3f1474592fe 0x1d6643687e28287 0x1f8a3b6ca8f0fc5))))) (q (q (q (q (w 0x2d1c3f1476f92be 0xc3e18787e28f5f 0x1f8a3dac9770fc5 0x1a8c3f146f78dee) (w 0x12ae0e184aa8d47 0x54a0c8c1910fc5 0x70c26541538386 0x1ace35987e28997)) (q (w 0x1f8a3e5c7f70fc5 0xc543f1406580ca 0xa9e15387e2862b 0x1f8a207c40f0fc5) (w 0x1cb43f147cd9ee2 0x2de05b87e28e5b 0x1f8a2a6c54d0fc5 0x70c19847d191d2))) (q (q (w 0x1f4e41687e28663 0x1f8a34cc6990fc5 0x244c3f141f783ee 0x16162c287e28fb7) (w 0x1f8a3b8c7710fc5 0x17b43f140138026 0xc9e19387e28bdb 0x1f8a1e5c1c30795)) (q (w 0x70c34d40f981f2 0x8b611687e28d37 0x1f8a3fbcee50fc5 0xa43f1419b8336) (w 0x6160c287e28053 0x1f8a0e1c1c30c69 0x2743f142c7858e 0x18d63dd87e2813b)))) (q (q (q (w 0x1f8a34bc6970fc5 0x18c18c425784ae 0x10c01887e48633 0x1eee18d88168063) (w 0x22018c11d0061 0x1cac05247e38ee2 0x206601887e88fff 0x3dd240ecad71ee9)) (q (w 0x31f400c813103ce 0x1fd2413c0a70e16 0x105a416c81902d6 0x1edc0f881ef05aa) (w 0xa040ab8ae50912 0x1fe441687ee83e3 0x20b62ba845e882f 0x1cbe239872f0ed1))) (q (q (w 0xbb4390894d0fde 0x105c2d888190502 0xb4c27c47698ff2 0x13041f684f09067) (w 0x18442a98a931276 0x13c623983bf0a22 0x1b4241ac2db0911 0x38476146d184a2)) (q (w 0x20d43f3483795ae 0x206414087690ff6 0x1c6412885d68ed3 0x175e053870b02ae) (w 0x20b23b4c7690ff1 0x45c3f04835880a 0x1fa4140883994ba 0x1c643f387690062)))))) (q (q (q (q (q (w 0x424369476982ae 0x1da63b487f88da7 0x107a41ec9ff0011 0xb5c367483f801a) (w 0x11c40c484f907ee 0x44c34b81dd08d6 0x2d7405386c90ebe 0x55c38c82691536)) (q (w 0x2b5c3f3882704f2 0x16043b48fd71032 0x3f74056867c9083 0x49c62c879b0156) (w 0x1ff416b88370d7e 0x62458884f907ee 0x209c13f82791082 0x106401882690fce))) (q (q (w 0x29c36481570e32 0x16043b48fd71032 0x44c415484195ae 0x9fc0c488111622) (w 0x1b24420886b104e 0x1da47eb8819014e 0xe1a420cad70b02 0x62440584f90226)) (q (w 0x2194413838784fe 0x29c3648ad71082 0x16043b48fd71032 0x1d4c41f85149083) (w 0x21ac430867f0e4a 0x1cf40ab875f10ce 0x61233fc0a50e96 0x31f441381c90cd6)))) (q (q (q (w 0x29c38580191ada 0x14fa0c2c0a50e7a 0x11a422e84590e3a 0x1dd412c895d02e2) (w 0x13e20e4c27707b2 0x29c3648c550312 0x72420f839884b3 0x1d2c39e81570ebe)) (q (w 0xe020e4c517014a 0x44c12c81c90312 0x1b240ab864b0b02 0x3f5c0c28217014e) (w 0x34250816c8393 0x14541a588cf0f8a 0x203440383f50a2e 0x16040c2827f0392))) (q (q (w 0x1cf40ab875f1fae 0xc433f87f5014a 0x6163b48fd70b02 0x16f419281131015) (w 0x61443283870062 0x1c2c36488191082 0x16040ab80a70e32 0x61612887691fae)) (q (w 0x9840c380ad09a1 0x96615981c98272 0x10fc11e80ad0c49 0x9840c380d7094a) (w 0x2ac20e8d6104b6 0x21e443a82170272 0x1064337803110be 0x29439580a70e16))))) (q (q (q (q (w 0xbd2055c3d9142e 0x219c4c48915007a 0xb5c0e48526807b 0x122c11c803d042e) (w 0x1c640f68b6104d2 0x29c38586f502ae 0x1fd406bc3d9142e 0xc6410a83890156)) (q (w 0x192c2c0852f094e 0x6147eb87690cde 0x3413040ab8ed2 0x85c09c85170a2a) (w 0x21dc43e887317ba 0x1d7c018885f10f2 0x1cf4053870b02ae 0x192c06b400d814a))) (q (q (w 0x1aba0e4c00d0cde 0xbd60c382b3815a 0x31f413080cf01a2 0x21ac4db888d06b6) (w 0x94400681c91162 0x3f5c053870b0dea 0x1da40c285810156 0x2ae7eb8768801b)) (q (w 0x31f40f381311039 0x616053870b0032 0xb6436584f30729 0x9fc0c484f905a6) (w 0x2c1c05386c9030a 0x16045ae88190fce 0x616297800d0ed2 0x35b40e4c11b0895)))) (q (q (q (w 0x12d4290435b84a2 0x21d449c8469082a 0x112c060857f02da 0x4241ad811b100a) (w 0xc442f887910e6 0x34285866f04a2 0x1d2c39e80a70e16 0x1f82060c185014a)) (q (w 0x2a43ef81858226 0x55c38c8d6d14ba 0x6121adc0a70e16 0xd6c0c484f905b2) (w 0x6162c080a70d92 0xb640c281170ff9 0xd6c13f818909f2 0x1f9c05386c90b02))) (q (q (w 0x1da47eb800d0182 0x192c2c080d6801b 0x1fa43fa87690cde 0xf2006c00d0062) (w 0x7b45b0826904f2 0xc442f886b0482 0x29c37a81570e32 0x1da40068fd6807b)) (q (w 0xe6c5f88702801b 0x44c01f40c18742 0x62413f881709f2 0x1fea0c2c8270e1e) (w 0x2bbc06b41898e1e 0xb6c352435b8c96 0xc43f4835b118a 0xf62c0803d001a))))))))) (q (q (q (q (q (q (q (q (w 0x342c081890fcd 0x8043ef400d9032 0x1da401e800c870f 0x79c0138f74801b) (w 0xfc07584f90012 0x20dc3f48ec314fa 0xf62c2803115ae 0x220c5ee829f10e9)) (q (w 0x3600680aa853f 0xe561e78b5d0b21 0xd141c480a31641 0x33422f85350792) (w 0x1cd412b84c707da 0x294395803d10c6 0xf6297839510e2 0x10742b4846b072d))) (q (q (w 0x1cd4263833306d6 0x21c401e84a710c6 0xf3c2c0825110ca 0x1da4006852f072a) (w 0xc456b8184807b 0xf020c2c0a70d92 0x61c05686af02fe 0x4e463e8261019e)) (q (w 0x1c2c37a88b71142 0xaca12bc217014e 0x71435b826100ea 0x7ac13c89b90082) (w 0x116c16d8ac703d2 0x6142538257095a 0x20641ca803d042e 0x1c6400685810a5e)))) (q (q (q (w 0x29c364870b02ae 0x96201ec0ab0ed2 0x6448a823904fa 0x29c38586f509f2) (w 0xe7427485e8830b 0x113a12cc5b307fe 0x39f424285970bbe 0x220a159cad70742)) (q (w 0x33bc753425784ae 0xe5e202840d1412 0xd7c1248bd706a5 0xe5c08b845f09f6) (w 0x164420280310a5e 0xf3c12c8b0715ba 0x3f5c006803d0ed2 0x197418d42598ed2))) (q (q (w 0x1f1c364872b1176 0x55c05380a51372 0xfc3f382570236 0x14bc1ca84a7022e) (w 0x3401e82590062 0xf63b48fd70ed2 0x28f4169862f1ce1 0x5dc40982b719ce)) (q (w 0x1d6c2d88a891812 0x6260c487e884b3 0x160405386c904b2 0xc43f382170a5e) (w 0x1afa12cc00d0ed2 0xa1c63e82d7026a 0x1c6423f827f0402 0x4d6053870b02ae))))) (q (q (q (q (w 0x9640cc81890fcd 0x14bc01e85810062 0x2ae0558189801a 0x96606782f504c1) (w 0x61c05686bd0f41 0x4e4068826107de 0x21dc4398883042e 0x1d7c018885f10f2)) (q (w 0xf4053870b02ae 0x2ac006852f036a 0x187c129801881a3 0xfcc2f5842103ce) (w 0x17402d855307da 0xae436683ef07a6 0x219c43088710696 0x1cf40ab875f0b8e))) (q (q (w 0xf643ba80a50e96 0x61c1fc80ce80b7 0x22dc09c82b918fa 0x3fb4130405d9126) (w 0x5fc0e28d09030e 0x116c56384ad04f2 0x55c38c821700ba 0x176053870b0dea)) (q (w 0xe2402e805b10c9 0x6d401e80ef042a 0x344055800d0a5e 0x98403a8fec80b7) (w 0x5fc0e289b91a12 0x2b1c16d84ad04f2 0x1f9c10b825708b6 0x1c2c0ab87190062)))) (q (q (q (w 0x6d4068805b014e 0x3f5c055800d0a5e 0xfc100405b8ed2 0xc408d8117102e) (w 0x4e40e4826080eb 0x16c128803110f2 0x16e10b80a70e16 0x1741c480ef0429)) (q (w 0x16c297800d036a 0xf601e81890fce 0x116c02081c504b1 0x95c16d84ad158e) (w 0x1f9c10b805b007a 0x1c6437a870b0d92 0x6240da8157014e 0x3f5c00680310a5e))) (q (q (w 0x11cc1a8400d8ed2 0x220443b8875007b 0x25743bc84cc80b7 0xb5c16a876480bb) (w 0x1c2c244801918fa 0x2052055c217014e 0x15340ed40d18152 0x1cba027c04f108e)) (q (w 0x12fa0c4c2ed129e 0x1ae43a041c58742 0xb6c391870b0d92 0x76e20284ca8393) (w 0x21da075c0eb0791 0x18fc3b44215853e 0x2c8c791400d801a 0x3847de89b884a7)))))) (q (q (q (q (q (w 0x28c1e48257819a 0x42c2d7813104c2 0x29c38580310fd2 0x96656b8217001a) (w 0x3341e480250f01 0x1acc0bb8739057a 0x94456b8259050f 0x13043d94259801a)) (q (w 0x21dc5ee8209099a 0x22ba14fc3d9142e 0x22e445e888b0612 0x55c3cb875f114a) (w 0x105412b84b8857b 0x85c1ec8a170bfa 0xbd609188b484af 0x130427686430341))) (q (q (w 0xaf417a852504ae 0x19bc0ab871904a2 0x1f9c10b8259053e 0x35b20d0c031001a) (w 0x1ec47998459047a 0xc4c1d9836b0676 0x95c21c84c1099a 0x29c38585fd0bf2)) (q (w 0x285c10b8419157e 0x2b0c325866f07b2 0x24ac13c89fc847b 0x95c27683b1064a) (w 0x1fcc11e88a712c6 0xc414f81a10c96 0x285c10b81570e32 0x964337800d07b2)))) (q (q (q (w 0xb5452541a18fce 0x122409e807903de 0x1c2c63e8d6d0032 0x55c38c8269014e) (w 0x4f60b585a680f3 0x185c281817d0d9d 0x230c04f888d0aba 0x1d7c3218c2b027a)) (q (w 0x106455f877502ae 0x14942fc85fd0872 0xf6450b825105ea 0x19c03c413d842e) (w 0x4f44ca88a7110e 0xaf417a85250bfa 0x2afc1ec8a1704a2 0x20a209ec2170832))) (q (q (w 0x4d4119880f0226 0x22e444588af1132 0x285c447416b914a 0x11c4665417d87b2) (w 0x30ac03c82791e66 0x5f434e851500ce 0x14942fe85f90872 0x106455f81570ebe)) (q (w 0x192c1ec8a17042e 0x19a42618c6882fb 0xfd428a8cb11446 0x22241c0889704f2) (w 0x1d7c0be80ab0ce2 0x5f60b5864b02ae 0x2afc3ba87931161 0x8ce1ec8a170832))))) (q (q (q (q (w 0x5f44518a011129 0x4f4325816b0466 0x19bc12c81a10fd2 0x341ec8a170062) (w 0x1c4a09ec7e7042e 0x5ae01880cd01c2 0xf242d780a30e21 0x5f60068ad70216)) (q (w 0x17f41c484c11935 0x8245a685150343 0x220c43e887310f6 0x285c0ab875f10ee) (w 0x8ce20c8abf07b2 0x1fec17a80330ff1 0x55c3db82511f52 0xf6450b80a70e16))) (q (q (w 0x1d7c75d85148067 0x14942fe841502ae 0x8f610b83d9142e 0x168c1be861b04a5) (w 0x17e411e88930902 0x106455f87970a4a 0x9a41ec8a17042e 0xdd211ec1570e32)) (q (w 0xe0413c85a903de 0x2ac3388889116e 0x7cc0ab8797047a 0x57404f41ef8c96) (w 0xcc0f788b1118a 0x106455f81570e32 0x1c2c0be823303e6 0xc410b816b014e)))) (q (q (q (w 0xce3f3800d027a 0x258c64c81a10d41 0x8cc019897b115a 0x1c2c018816b02fa) (w 0x2afc1ec8a17014e 0x1f9c10b800d0832 0x2b5c1434033827a 0xcc3f3800d04a2)) (q (w 0x4d40898816813f 0x22dc44988a105be 0xdf209ac00d03e6 0x27c10a813511de) (w 0x1f9c09e80310066 0x4f4019809f0f86 0x27c10a81f315d2 0xc43f3813d0066))) (q (q (w 0xce0068419157e 0x22c204fc00d0dbd 0x9fc40641358496 0x138404f87b2827b) (w 0xcc00683d9142e 0x1f7a04fc7e7042e 0x5ac0be415d8cba 0x1f9c10b80a70e16)) (q (w 0x9fc03c416b813e 0x2afc449881700ce 0x285c29285fd0832 0x46c0ae821707b2) (w 0xcc3f481f30fe2 0x3404f803102d6 0x19742e4415d8fce 0x27c3f4815d118a))))))) (q (q (q (q (q (q (w 0x27e01980310fce 0x1fca0aec2590fcd 0x7ec3fc416b801a 0x2804421888e82fb) (w 0x285c3ba825105ea 0x68610b800d07b2 0x9dc62c85530921 0x19c1a580790a76)) (q (w 0x17e4308888f1402 0x285c3ba85250bfa 0x85c20c8abf07b2 0x1e608d880c80cf) (w 0x68403380ab04fe 0x1f9c0ae87e902d6 0xc40068033013e 0x34128809f0e86))) (q (q (w 0x1b7410c8b2a8067 0x6ac0078067949a 0x24fc13c86e5039a 0x90409c85550ab2) (w 0x2c6c434885f10d6 0x94401888670af6 0x29c37a81570e32 0x341ec8a170eea)) (q (w 0x172c73c409f8066 0x21ec1048b1d0dc2 0x576128887910fa 0x27c0ae80d71171) (w 0x1dd420c8abf0066 0x3405386f507b2 0x2d2445e864b0062 0xcc04f815d1172)))) (q (q (q (w 0xf643ba8419157e 0xc400680a70dea 0x1b841918c7c81af 0x68610b89530272) (w 0x16847ee8fcf1461 0x7342e98127026e 0x27940f6848b04d2 0xb5c0d088b10246)) (q (w 0x2ccc4a982d305aa 0x85c0ae80d70302 0x1c641288031013e 0x1c2c37a81570f2e) (w 0x2afc1ec8775014e 0x19bc019800d0832 0xc40ae885e813f 0xf643ba80a70dea))) (q (q (w 0xcc0068419157e 0x1641f2886081af 0xd141c483d107da 0x29dc5a689810dca) (w 0x21a443588710272 0x55c3cb88670af6 0xf643ba80a70dea 0xcc0068419157e)) (q (w 0x1b5a091c09f01ae 0x94401888b906b6 0xcc00681570e32 0x49e091809f01ae) (w 0x85c0c081a10f59 0x27c0918127026f 0x1bd4385803301ae 0x44c4174033814e))))) (q (q (q (q (w 0xa043688a6905b2 0x1f9c31f85330156 0x249a04fc0331032 0x1c6443589190c7e) (w 0x944018885f02ae 0x3d9206bc09f0066 0x7b448c855b0226 0xf5c16c81570e32)) (q (w 0xff4461412384a2 0xc4019863f0246 0xce04f80d71032 0x15540f8409f9fae) (w 0x21dc3a6888081af 0x48e337803110f2 0x48c3fc80d70fe1 0x1fd401987e70cde))) (q (q (w 0xee421f8ba08247 0xcc3c78122824f 0x1fca091c7fb013e 0x105c3fa864b028a) (w 0x1f9c40c81230066 0x51608d8123801a 0x45c0eb80d713c9 0x51409084890ff2)) (q (w 0x20643f380310f1e 0x48c12880330cde 0x35e10380a48067 0xfa019c09f0065) (w 0x48c2448145822e 0x206401980311f52 0x79c14b4033813e 0x3be463e409f8262)))) (q (q (q (w 0x57623983788247 0x1fbc40c81a18502 0x94409141d78ff2 0x1f9a091c0a70e16) (w 0x75c0ab87191072 0x75e3fc88190502 0x24520f7cc2d0acd 0x14f20f8c17b03d2)) (q (w 0x27c00c42078f4e 0x1c2c069800d18fa 0x81a04fc033014e 0x29c364852506ba) (w 0x85c20c8abf0eea 0x81e13e83d9142e 0x192c33785c70fe2 0x5ac04f803303ae))) (q (q (w 0x75c7eb87e71032 0x84a04fc1d70c7e 0x21e410481810272 0x106455f877510f6) (w 0x48c04f416b87b2 0xc8c02041238fce 0x2b40c381850d5e 0x1bd409c8261019e)) (q (w 0x85c05386c90e16 0x254c08989e48083 0x9fc02088af101a 0xc410b816b0246) (w 0x27c3f3866f001a 0x75c31f81d71fae 0xcf43ea8c60813f 0x401c089873e819f)))))) (q (q (q (q (q (w 0xc4437876710ca 0x232a091c09f04a2 0x1fa436882db0bae 0xc401985c70246) (w 0x4dc3f44123813e 0xc436b81230fce 0x1bd40ab871904a2 0x3404f80a70e16)) (q (w 0x5ae10388b68247 0x1c6422d81590155 0x2ae20c8abf02ae 0x79c0bb8ea307f5) (w 0x2ac0b584ad158e 0x85c40c81f30157 0xcc2e382510fce 0x48c325800d013e))) (q (q (w 0x641708a5482b3 0x1dd40ab8719057e 0x9f47ae416b87b2 0x4e40f8816b04f2) (w 0x217c2bd886710e2 0xcc2e3803110d2 0xf643ba80a70dea 0x7220b5c00d013e)) (q (w 0x4dc45f88af0082 0x5640b580418fd2 0x1bd438581230c96 0x3404f8031014e) (w 0x21bc0a281fa8247 0x1d209bc09f0062 0x1d604f86d105b6 0x7cc03a864b0155)))) (q (q (q (w 0x171c12887e7042e 0xcc091800d013e 0x1043f340759032 0x29c38586f50062) (w 0x3603a800d013e 0x401c26c8675077d 0x249c0fd803f0226 0x55c38c825110de)) (q (w 0x27c438803110be 0x7ac348404190ca 0x6412d825f05c2 0x1c2c0ab8719057e) (w 0x347eb4075814e 0x139409383128157 0x44c8068a4f0a22 0x7ec16b803f05aa))) (q (q (w 0x22b445b88cb0502 0x1edc38c82510062 0x20643f3809f02ae 0x49e5e787f88247) (w 0x1f9c0ab87190246 0x27c3fd41239032 0x2ae0558122828b 0x3f5c091c11b1029)) (q (w 0x20640a28bcf0cba 0x55c38c800d0156 0x29cc78d400d8fce 0x2f3c32e81228157) (w 0x1c6409b80408247 0x1442020c81902ae 0x44c80684e50db6 0x1e0c16b803f05aa))))) (q (q (q (q (w 0x22b4465828103f6 0x14cc2e382510062 0xcc0ab8719001a 0x49c0208819013e) (w 0x206402081570e32 0x55c38c81228067 0x51401980411032 0x1065e381fe8067)) (q (w 0x36019863f0019 0x21fc1f882470459 0x36c34580091576 0xf2456b81010206) (w 0xe243ff8cce8067 0x2f5c09d86b1112a 0x2d7437d80330d2e 0x33456b852f0ba2))) (q (q (w 0x343f2830f0792 0x2144263837c8067 0x212c42c885310ba 0x27e0068031109a) (w 0xa5417586f30459 0xc406d800910fe 0x270a080c3c915ae 0x40401f8bd70276)) (q (w 0xcdc04f830f0792 0x14bc01880330182 0x27e00687e48067 0x16bc0db83a3058d) (w 0x2c4c29d8131068a 0x22ac4b188a511b2 0x9bc09d88a71146 0xf643ba8ad7013e)))) (q (q (q (w 0x2e243f240338066 0x27a019c033001a 0xce01980c18c8e 0xcc080c641013d) (w 0x1cac15a8cce8067 0x2afc1ec8a17014a 0x22081c41d0832 0x3ae0858a5b01d6)) (q (w 0x227c40487631045 0x20643588389199e 0x29c05287230e56 0x33408b802901d6) (w 0xc3c08d87e70792 0x190404f8ad70066 0xce04f8b89013e 0xf24091c27306f5))) (q (q (w 0x1ac424c80dd00a2 0x27c56b826f01d6 0x1c5c50d40338066 0xce060803281bb) (w 0xe242c385a11e39 0x49e202816307d2 0x79c50783931031 0x1ac2018177019a)) (q (w 0x20b454483c90ad6 0x27c18785b1106a 0x1ae0198ad70a5e 0x258c44a81031149) (w 0x1ac41c480c310ca 0x3ac56b810384de 0x48c3b0413784de 0x58c45983ad17b6)))))))) (q (q (q (q (q (q (w 0x9bc0758137080a 0x2b5c04f803300d6 0x48e159803280d7 0x20ba09bc72910c9) (w 0x1a64318889f00e6 0x1b644124073808a 0x51645588ad112a 0x227c41783ed0951)) (q (w 0x51402280731196 0xe2401f8a031032 0xc400486b101b6 0x13c0668ad70066) (w 0x48c09b830f0792 0x13e04f806b0a5e 0x22841ed841d0ed5 0x3a4401b8a6711f2))) (q (q (w 0xdec0f3811302ee 0x15943a28bd7191a 0x4dc027887f052a 0x48c0668ad70066) (w 0xc3c1e4852f00d6 0xcfc6da4037813e 0x117c1ce8d9b06be 0xdc202802902c6)) (q (w 0xcc18783c90246 0x1ac56b852f013e 0x16240758102806f 0xcc035803704de) (w 0x27c3208ad7013e 0x27c323809f1712 0xde57781b08067 0x1e5c43288a71146)))) (q (q (q (w 0x19bc0d9404f82ae 0x44c3e081530d4a 0xc05d835301ee 0x2064027813b000a) (w 0x14bc25381570f2e 0x1fe404f80330b02 0x11dc35581b2809f 0x45c08d8b610916)) (q (w 0x55c3cb87190fea 0x3342ab406b8066 0x1ac44f8009199e 0x129c18c86b10712) (w 0x13c052872b0a5e 0xcc2c0809f1032 0xd4c08b80f680d7 0x1ac00180050176))) (q (q (w 0xcc29784a7013e 0x397c03c406b809e 0xa3c2cc85a10fea 0x1bd40e781770a5e) (w 0x1e6038813280e7 0x21bc45a800902fe 0x73c11c81ab00e6 0x20ec0a986a503a2)) (q (w 0x1ac02c806900c6 0x1e5c37a804f1032 0xcc0188157014e 0x1a940d987f8809f) (w 0x13c5c4406b82a6 0xfb4040404f813e 0x15145c2818109fe 0x228c4b188a503da))))) (q (q (q (q (w 0x21dc43288a71156 0xf643ba804f0062 0x7f41f240738066 0x13fc2098389068a) (w 0x21e444082090302 0xc442f887d10f6 0x1dd40ab8797009e 0x22ba040c03307b2)) (q (w 0x1e5c43488b9006e 0x24ac23b403782ae 0x46c3f3883b02a6 0x20406dc031022e) (w 0xcc04f813b00e6 0x24ac08b882e81ef 0x3dc43788c303da 0x4ec01980730102))) (q (q (w 0xc40a54081813e 0x219c03c800881ef 0x8e40d589290306 0x3dc0a986a5006e) (w 0x14a441d81cf1fea 0xc4040805900c6 0xcc05386f5009e 0x122c10281cc80f3)) (q (w 0xd243c88d068103 0x22c409a8695060a 0xb6c16b820d0102 0x1f9c0c082bb154a) (w 0x1cc3d486770772 0x2534027803701b6 0x29c36486f5014a 0x1a401983d90eea)))) (q (q (q (w 0x27c05d8353019a 0x20201bc0791032 0x3fd445e8aa5041a 0x206401b886f1186) (w 0x1e405d8353019a 0x13c01980a70dea 0xde04f8b89013e 0x13e5bd89bf1605)) (q (w 0x129c43a879d1795 0x2e240ed852f1106 0x2c7c43b803710be 0x55c3e380a50e56) (w 0xc401980a70d92 0x8245c44073813e 0x21ec20c8abf024e 0x1c6c0f28b8880f3))) (q (q (w 0x3dc03c80591252 0x101437a807310f6 0x21e458f8877014e 0xdc019803110be) (w 0x7a42d54073813e 0x110c2bc84db051a 0x22b416d845b18de 0x171c018852f02f2)) (q (w 0x1fba03cc8ab0b02 0x15ec5c440db8186 0xdc434809f024e 0x1c643b187e081ef) (w 0x1fe408b8ad902ae 0x27c3f380c30fde 0x12ac3bd407380e6 0x1e7c05f83ed0982)))))) (q (q (q (q (q (w 0xc443289fb0c42 0x2944a6886f006e 0x3c645eb40bf8066 0x3ee43864103822e) (w 0x1a41f48575004e 0x40c05f8c8d019a 0xdc03980bb06a6 0x29c36481570e32)) (q (w 0x1d543f740bf813e 0x2ec1a98103017e 0x2fe01b8073013e 0x2e2421d857b14c5) (w 0xe2443480a5129a 0x21bc33b83ed16f6 0x2afc03480f710ca 0x1cc05f809f0832))) (q (q (w 0xdb449e40f7806e 0xa645c4849f01c2 0x106455f8565079e 0x9c38682d916f6) (w 0xd4c06680a70d92 0x11cc23081570e32 0x3dc3aa83e9068a 0x1a401b80bb191a)) (q (w 0x27c052874b00e6 0x15944ee8033017e 0xdc05f875516f6 0x13c45e410380e6) (w 0x15943aa81031fea 0x106455f8073006e 0x1fba027c033017e 0x40e0278037080a)))) (q (q (q (w 0x16ec41286550699 0x1c3416982d90d16 0x3ae41d6802701c2 0x40c5bd83e91606) (w 0x3342b28b89015e 0x1a464680bb06a6 0x1c640398003006e 0x2fc05386c902ae)) (q (w 0x2be02780f7013e 0x162445687331149 0x33407b804f015e 0xcc05f80bb06a6) (w 0x27c01b8069191a 0xce04f864700e6 0x1d841f480a31869 0x404019403780c6))) (q (q (w 0x13e16986ec8067 0x1ce1e784870b21 0x262057ccc107cd 0xfd438f40998066) (w 0x27c32087f50132 0xc7c27a40998fde 0x201a05fc3f503da 0x1f7a07bc8910cb2)) (q (w 0x26408d87e10ec6 0x45c3fc86930e32 0x26640c87e70132 0x39644287b901c9) (w 0xd2c2d68bb516e1 0x22072c1d501ca 0x40404c40298052 0x40e0378d808133))))) (q (q (q (q (w 0x1c52091c8e10ff1 0x12b422182db1e8a 0x4bc1de8110824f 0x108c3718a5b19ce) (w 0x6644a08a890336 0x26401982dd0b62 0x1d7c28087ee8267 0x30a09ac11302ae)) (q (w 0x173c05181111696 0x184c160413781c2 0x22ac456880b05b6 0x516018886510ee) (w 0x3a440a2813700ed 0x202a0a2c135013e 0x21dc45588ad0be2 0x1c643af89c910ca))) (q (q (w 0x4d40a281570062 0x4ce04f852f0266 0x11413b84c1016d 0x55c3af815d0f52) (w 0x27c3f788190ff2 0x5161068408816f 0x4de01881370249 0x202c04e87631049)) (q (w 0x4dc43288771156 0x26401889d11d22 0xcc0ab8719013e 0xdea04ec133016e) (w 0xc43f8b4b034a 0x3dec2d083e2826f 0x640bb858703ce 0x22941478acb071e)))) (q (q (w 0x228c4b1880b112a 0x30c43b88871156 0xb7405b809d026e 0x2ab404f80990062) (w 0x27609980330836 0xfb43fd85e30ff1 0x3a443f381710fd2 0x26401885010226)) (w 0x5bc1570ebe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,138553095626840),(6,1523767),(7,517972787932028935),(8,623989487689375270816709279792),(9,74961924054142260064706606),(11,1053970420540760265),(12,4362534960),(14,1058448726903808046),(16,1040434329803448366),(17,14161666199),(20,8670983125174760587310),(22,65289410679054060817121415),(23,9187428918740993122419),(24,1581242),(25,1695930),(27,1540345435662671960),(28,4612167953620597448730),(29,1139547610761928917),(30,4464630035876462420046),(31,1135012671697158205),(32,309518863618569940569451634728),(33,1581239),(34,1035928528602734689),(35,16980123835),(38,1585405623943766113),(39,6973162020229423120398),(41,76473450479738445626982515),(42,8634062609383940841519),(43,1139547611097399374),(45,614085967375092206078333141056),(46,8855446081557708898401),(47,311),(48,9597706286),(50,8486434621845811585070),(51,33798608172834084827045338062267115496124772057094),(53,7464540824947335628395915510292527),(54,66528171450393),(55,927820147581829167),(57,1139547611097555151),(58,2535583470432600512978176665026598),(59,1135030261869903969),(60,284378991357467565694319934023242653287428630038143023),(61,9187564032779678744752),(64,747771098652333547635289219114),(67,1058466322848080019),(70,103366643761299),(71,9335106458522226229425),(74,563003284097572890),(75,65288783476244755810246792),(76,1966266),(77,8855450581309045489779),(78,76473708711636927318482990),(79,1523894),(82,428),(83,432),(85,623997044324487281514628415695),(87,76171219020335036124225678),(91,9298276029014987399265),(95,4169423581151966535727),(96,1892538),(97,1117019163707097185),(98,42041866001037801908819393397038465180),(103,9335151512112833700045),(104,1116976278525108247),(105,139104395567159),(106,623997044324487281515031126223),(107,5906251798),(108,284758549830683712087677796358),(109,1117019166458962054),(110,70730646931628240864886918),(113,1085468126920122414),(114,846825948758500386924892413974),(115,1139534415481421978),(117,986402130129633326),(119,129207314243699),(123,76473708666591033158123585),(124,8855495627749807579182),(125,1053936882281431087),(126,106115422855214),(127,1116992773347090480),(128,2039994),(129,7600882801771801526319),(130,12765709912188456771610),(132,1035941176878358592),(133,14698537099),(135,8486322022506594091054),(143,864788446778294319),(144,1116998272919207993),(145,136349642924089),(147,63144820480378256568042935444876779567),(153,74962071821772724401758254),(154,138555109933209),(157,9150666050926625734753),(158,8486186877129209618487),(159,76473302833720013427794067),(160,100616656707630),(161,792727004248072238),(162,886420685468218477323037040691),(163,113812004331655),(166,9335137998015013806219),(167,4612203994514123972650),(168,596756922740501221188371529910),(169,131945757868079),(170,102815813951534),(171,413),(173,623987673341253008213689237564),(174,1139477232688308280),(177,1085491219147604110),(178,614091105900306089425457766568),(180,1013430326775996573),(182,5503500310),(183,94019452526638),(184,6510280784),(185,3793263735438554786575352534868118),(188,626472622171607639805521715247),(190,1441288224562970679),(196,5132046388158102042517806338474039),(197,747805852612901954708832616486),(198,240187873967636276871535149062),(199,1035927973074952234),(200,1085496718316118062),(203,106114751766574),(204,9335137998015014060238),(207,792727003308638254),(208,1139477232688308279),(209,864792845160382511),(212,1121525514932789455),(214,132506923425997),(215,130303738888238),(216,911161350079068966706804695087),(218,9335137998015013797935),(220,103915459821614),(222,12987624847057982636112),(223,986399381686542451),(225,626472622171607621113958260783),(226,8670956116771672834163),(229,7600743172037384085561),(230,11142342363015744405542),(231,1360113478899417102),(232,1360113478899384334),(233,1360112928808026126),(234,103372308143979643743551510),(236,8634112174264918368306),(237,5132063720829809780794784303964207),(238,1585386926071619672),(239,623996741244247920398138277935),(240,623996742056138868812214173756),(241,307043890308155370335036063782),(247,36271907132028932963270696),(250,93469830922286),(251,8892366574258851520558),(252,4464580488582973030422),(253,1441218405574606903),(256,35738154885145),(257,1053958323831988271),(264,4612203991212367454255),(266,76171182081803195715682368),(269,62129386946608),(270,34456636623030742931537938),(273,1080963976328511511),(275,8080520683831348519046),(276,9003069574291767058546),(277,819754100241612915),(279,9335169526510873321587),(280,1585386926071619664),(282,11806974655895244832814),(283,13651725658005238603891),(285,8634058125027579084846),(287,7261870236191087621675607182925846),(289,6899902023371278147630),(292,114363102060679),(294,134700644655253),(295,1950125162796204057),(298,281379258510763385941133587263205122780148179197894710),(301,1396146674501828646),(302,1396146674501828630),(303,1396146674501730326),(304,1396146124410372118),(305,106394327572168921727565936),(306,1103502317779632242),(307,11437526317883374034969),(308,1441214007528054825),(309,9335043393282626437235),(312,8670951612624504545326),(317,292764215570391063),(321,1135043460572610649),(322,76473192009122788559372335),(325,12987642871347533774945),(328,9187577545776040059014),(329,1085468126852767790),(333,986391132329042035),(334,175926223011888),(336,1585405622333685840),(337,76473745654644329338511513),(338,16443531378),(339,76170997641370311213563950),(340,70730204160229230425260170),(347,1414163272303001642),(348,56630151036942),(351,175926223011896),(366,9335169526511208603694),(369,1558308699163549722),(372,1139534413333717165),(374,96723400707168341942870071),(376,9335065931621728469106),(377,1058448727105191982),(383,1085464278494945414),(384,71032730812578761746235438),(385,986402131404865678),(386,63228496027733),(387,68723839205405),(389,9150593986733705986141),(390,76473708761182573151199346),(393,6510313560),(394,9298240006267967332398),(395,96723363809133160428929071),(396,129208052998283),(398,9335137998014946959561),(400,9150512907648506642489),(402,96722330575308749361905720),(403,71032730817071915744944174),(404,563003285842837578),(405,1441220604597829661),(406,563016481593032760),(407,1441187618913452080),(408,11142698173774585708558),(409,68725987041368),(410,833259400894464046),(413,222656742391880),(419,1008909129190473792),(425,113809789468807),(426,8892172917275247042606),(427,8560329705973458714759),(432,34349213746028490758762490914143834487626884587564),(433,30790016974870),(434,103371644061222677013790742),(435,113652235457531251960594505),(440,9298240006267967209642),(441,71032878418059848691335303),(445,93469629595694),(447,842266599142613106),(449,6936818029517639565358),(450,9335137990317962666160),(451,83567246278711),(453,66524144877593),(471,13651153631026661310514),(477,76473450479735144071774322),(483,37480722140570882396266543),(484,113809789468718),(485,927842139089559599),(486,1058448727910498350),(490,1504246261309063182),(492,420),(495,1058448728715903022),(504,828762948696596526),(507,1855545175393804336),(512,4949452702198146668784348896100498),(515,132503232192558),(518,1121528812326428718),(519,623992811276126010016428933166),(520,123159598211278),(524,416),(525,424),(527,12618090917005437296662),(530,120410819158130),(532,120410684416114),(533,119860996235379),(534,481935743771099215),(535,72846488431799447537066040),(536,119860928594035),(537,9150639000737129840723),(538,842273747041992855),(542,129205167079563),(544,517970588104065103),(545,1441220608355999797),(547,83016886444082),(548,113813212414094),(549,864791194214334487),(552,114363102224523),(553,75263749811297729922900116),(554,856730678146176996341057290266),(559,114363102445614),(561,1042420474522404676951280640022),(562,188022394503190),(563,188021991850006),(566,936862532081082414),(571,702645112874147868),(574,37783396492998536334155867),(576,13356005718149585920045),(577,9335137998013873062076),(579,1121528814138679501),(580,4362567736),(581,62126769504303),(582,517972787932479526),(583,8486511163791781781575),(586,136354476007629),(587,579425459663894030720105799722),(588,70730646931628240596418606),(589,139104664068210),(590,846779545893888046),(593,8080516174183534911534),(594,1558296054712647754),(597,76473450479735695975383087),(598,68723839295536),(599,9003029042994028437618),(601,1058466323049865370),(603,70730204155719028157448218),(606,63779392733266),(607,986399379404505203),(610,69521278336098901424799769),(613,626472622171607629910319718447),(614,6510313552),(615,12766061198457352970266),(617,8670987630975223283758),(618,626472622171607635956560248947),(623,132503030833198),(625,53331616178190),(629,121510733349021),(632,9335137998007966638136),(635,6936818045460759494702),(636,4362567728),(639,517972787932512298),(640,1585405623943790689),(641,1585333595798102089),(642,26391433527334),(643,12765628834750780792858),(644,96767157788718),(647,467997858884264295008499187759),(649,1058470171943985198),(650,1585329197751697487),(652,1121499673859096746),(653,75264192573692292235722867),(655,916146359718113023418067058738),(661,463901001343385614),(663,15436898419),(664,15705333875),(666,114363102478382),(667,623996741244292958593435041852),(675,102814404665390),(676,70730204160208885702017159),(679,9298140903428007329856),(683,100615649910926),(685,11807033199947460124720),(687,680124364347875382),(688,11806758473767282212910),(689,50583642456090),(690,132505044328583),(692,63228093358106),(695,842274297670164526),(696,6936818037214422122542),(699,13651644583316340760626),(702,8633918497493259206703),(705,70729060223369592003510319),(706,1058472368484212782),(708,623996742093032377857737351310),(709,8634112154473641828406),(711,864788446711185455),(712,9335174030111171772494),(722,83571004416060),(731,842271545871089778),(735,1139534414541709485),(736,134705409581170),(737,1135037413930401981),(738,8597218666330316947502),(742,9298240006267967348906),(743,986372987299758102),(746,6936818046562150465651),(748,1657386792259289136),(749,1585335794821455960),(750,8633923006042299793455),(755,75264524637605818181296335),(758,842273195205484590),(759,136352328237113),(761,1058470170803527726),(762,124808731189362),(765,9150593986733705797712),(767,15235440754),(768,16443400306),(769,16443138162),(770,9335156015710917484658),(771,1693419988130136120),(772,1139543212648259791),(773,8634112168221362970671),(774,138548934877272),(775,856722215075089790353680367642),(778,1058449279075696686),(780,103371422700243763445039126),(782,9334894774494520754291),(783,1540287703315791951),(785,119857237205080),(787,1693419988130267192),(788,1711436585126035516),(789,517249969361719402666559716810647616716840),(793,104576326629737570018746397),(794,69520872489714884996612142),(795,102816417931310),(796,1711436585662906428),(797,175934276116528),(798,136354878374003),(802,1540297597712261145),(804,134704335569011),(807,129207382007947),(808,74962256289195864613126192),(811,11878801464),(812,1139531660124495897),(813,4612231017210728636476),(816,9150449851754151903256),(825,132502762119214),(827,8120967248),(828,4612231017211802509372),(829,7600923351761841406008),(830,63228026224662),(832,950359589014364275),(833,626472622134709627167687671923),(841,3383355),(845,72544035498868365467181078),(847,16643727385),(849,8670866033783203774510),(850,131945757900847),(851,131954280726575),(852,12885393456),(853,11806479219254303776797),(854,68312389427989571186147442),(856,1035941727305842822),(857,70730646931628243549503534),(858,76473192009125537338515503),(861,222652312666118),(863,224853617901608),(864,8634008574435555172495),(865,3449143),(866,1062978719843835950),(867,12886351932),(868,3547451),(870,13208337187767436369967),(873,846820507706751282276341383223),(874,1139543212648005808),(881,97318255845422),(883,164380478373928),(884,9335174029561348718773),(885,120409074057386),(887,14026547292),(888,569520124632220564321810636822),(890,3547439),(891,932338592495321134),(892,1035951069798907993),(894,15235178663),(895,614091105900292572028834799814),(896,8486186851289478258712),(898,1139540460647653546),(899,7261696920056801808792437280784448),(900,12684107832),(901,3547447),(906,14020088512500852293692),(909,1062963874154029103),(913,3547457),(915,3099395317538511470598),(917,3514715),(918,9335065914029139451950),(920,53332421574685),(923,8634062628076712517679),(925,1035947774888009816),(926,3514703),(930,1085460428459401262),(931,4243233078743476396079),(932,8120967260),(933,3514711),(935,1445706064028319770),(936,3416411),(938,16644710497),(939,1058466323049701515),(940,986391135013363758),(941,1085496717980950733),(942,8633913996085943459883),(945,11806461178467112427545),(950,1058448728581586990),(951,72844680538322124657705006),(952,127005002620974),(953,856725237389638863760793190426),(954,3449191),(955,3481959),(958,1008919576429928526),(959,1116998272918495280),(962,62871780418786778531545202),(963,70730646945145091490701512),(964,1139540462795399282),(965,8892344070006086434985),(966,66524816048183),(967,1892466),(970,554662426678488025538120286344),(972,8523409193480704614602),(973,224306882355276),(977,1117015859333111863),(978,931005871429744086342015844406),(980,193522167455836),(981,856725237611053849034976133146),(983,84672664100910),(986,932341891231440942),(989,63145348291008882482235116636753846296),(990,123709890977992),(991,914293953456300074),(996,1035927981731995690),(997,71031291678273249297186862),(998,932341891030114350),(999,74961665642067901669072952),(1000,9334894760748007702574),(1001,824250549150687278),(1002,1085495068377948360),(1003,70730278001253119375802483),(1004,1053957225595887754),(1005,6936818029516498550830),(1006,103371643899063401802514511),(1009,1040424982209970222),(1019,1040437628204556334),(1036,1523776),(1048,1008927827197239452),(1049,12684107824),(1053,131954280636463),(1054,932325396812218414),(1087,100616522227758),(1095,916146359718113031114648567858),(1117,8043645193032022056987),(1123,986399381619105906),(1129,9335169523761758806131),(1141,8634062628074497925234),(1150,9335038901779036323954),(1157,842273747042099354),(1158,56826413428427738337034390),(1164,1441214007528063023),(1165,8855419025868775497821),(1167,9298086840439994327101),(1168,9298212941231439978587),(1173,35738087718941),(1174,8670811987839701573747),(1175,9335169526508390031475),(1176,11437526296992653131814),(1178,9335169523759611019379),(1184,1139543212648317130),(1185,136905037275306),(1186,139100771729565),(1187,37783396492990289057349692),(1188,129205234262155),(1190,3514721),(1197,846779544618819726),(1198,131956429406289),(1201,8634112177563386011744),(1202,1013431426891784399),(1203,139103322218696),(1205,3481903),(1206,113809252540550),(1208,9335110970919221846163),(1212,3383607),(1220,463901001410535438),(1222,139103053766856),(1223,1117015865104736310),(1226,9150593972441799458873),(1236,120409073827982),(1239,12550627462),(1241,1585403418477600860),(1243,8855473083357954695207),(1249,623996741465770981068261556284),(1250,193529080586332),(1251,6937138747480012538685078341345305),(1252,12987642871351694524513),(1256,9335169526510470668403),(1257,28724166703),(1263,1058470171944525939),(1266,8486340029205837258813),(1267,8265006121920630620221),(1268,138548934615101),(1271,623996742093032377855321178280),(1272,1139531114798620787),(1275,9150670557827942449320),(1279,113809051148334),(1281,1135030266030686301),(1283,129206173802669),(1287,76473708761182573486997692),(1288,1040445877024571527),(1290,6936818044912748806259),(1291,3449203),(1295,9298244509318241452204),(1298,623996742093032377854448730280),(1299,623996742093032377855052742828),(1300,8634062630277010899082),(1301,846779546565034131),(1303,113809252540554),(1304,8486484158686758821927),(1306,842273747041992818),(1308,102816753819802),(1311,70730241049186286936604787),(1312,8634062628076712550547),(1323,1103481976277581939),(1325,12282159242),(1326,1441187618846343197),(1327,13651153631026661179442),(1330,76170591763467142023053466),(1335,120960977617083),(1336,11807033199941621612591),(1337,132505379938511),(1338,12987642854854590472272),(1340,129207784136843),(1343,8892393616199191724208),(1345,6899902032168378056819),(1348,1139543212648317098),(1353,1139544862318485724),(1354,103366643605651),(1357,2040035),(1358,15235211379),(1359,1859767),(1366,3481963),(1367,139104060407989),(1371,869297544567668850),(1372,869297544567799922),(1375,3416427),(1381,109412029908202684592807978),(1382,7342801794834034060705374474338346),(1384,13355960682153647882282),(1385,7343088965789655503642497999257626),(1387,13892706350),(1389,57493532858407334707833202927762669594),(1390,1085491220020134095),(1394,66524816007216),(1402,113810661916807),(1406,121510599155912),(1409,9150670557827942711496),(1411,136904298930380),(1412,121510599188622),(1414,1117015867520663641),(1416,436884901942657053),(1419,123709286916303),(1422,7261682063566002567025611843829807),(1423,74961887183172657987985472),(1426,1139539913039519898),(1428,1058466322915647686),(1430,120410617782426),(1438,8634067138824709456076),(1441,9298244509318241820880),(1442,120409141239986),(1445,9597673518),(1448,80273946525742),(1449,134702725243050),(1451,136354542829625),(1456,62126769537071),(1461,1139531665762771132),(1469,114363102478471),(1471,1085491219147604103),(1472,1035942277397692616),(1473,114852565094406981922807837),(1476,1499250),(1478,100953940049995798590119950),(1488,36573880323514957748928556),(1490,98416425255046),(1499,8301976199303757439023),(1500,9150422813657874776121),(1505,9298244509316563935374),(1518,8855365002463449587776),(1519,76473745650166570851860680),(1525,129207784521837),(1527,1139544860908806301),(1530,1540284404378034201),(1538,71637525817823699488276651),(1539,534850550051423518200377278598),(1540,9335174027361318961352),(1544,1008927826593300680),(1549,132506990485703),(1554,130305953980587),(1557,1630361895557636173),(1559,12987016787981838704669),(1560,8080516178031825715357),(1566,132506990739537),(1575,9298244509318174605513),(1579,1581110),(1580,8043645190834743615543),(1581,139100906021032),(1586,136903761952921),(1587,1058448728111824942),(1589,136901614207129),(1592,1139539913106481325),(1593,1139547609687875765),(1596,6936818045460759527558),(1597,15637487750),(1601,103371201222221288081719318),(1602,842273747645841542),(1603,842273747646120104),(1606,1499200),(1607,1085473625619234989),(1608,113811735658631),(1621,9335169526511544565977),(1626,1035951623917658314),(1630,1013431426086387854),(1632,9298244509318241714379),(1635,8043645193034236928064),(1639,1558308699096301594),(1646,936862535436583047),(1647,1540294300586934294),(1651,132503030800430),(1654,9335137988668561154249),(1657,995415378242396298),(1662,9335137992516986142927),(1668,1819489987075645487),(1669,120410617757883),(1670,102816485294234),(1676,120406792102030),(1681,120960977551507),(1690,8670987648019868237962),(1697,1139531116342476954),(1700,9298023808193931870364),(1701,9298023808193931911324),(1710,9150620988537844391975),(1725,120410684416142),(1726,139102919409821),(1727,100065759912075),(1735,127007553347719),(1737,1053963823470960778),(1739,128108541304966),(1750,1058469622188712090),(1769,102814606057614),(1772,986399381686542483),(1774,8670951612624236003466),(1776,102816753819818),(1780,102815948431406),(1795,1008891537675518010),(1802,120409141239978),(1808,9150404784419448447030),(1810,106114751733806),(1818,9335151511563211866284),(1833,1139540462124204220),(1845,1139547610761617589),(1847,1085491220020134100),(1852,13355929156955920621615),(1864,136354475475033),(1866,927825092632322126),(1867,1053965468308422745),(1872,8634058125027780444298),(1875,1121528813467541680),(1889,1058466322848104590),(1901,12618117945200270843926),(1910,1139513522210095258),(1916,126456051392551),(1926,1058466873409659027),(1936,1035951624051876045),(1938,11437733493362508881970),(1941,9335137998015349260457),(1943,1013430876934668495),(1946,9187577559522083152025),(1955,129206173704365),(1961,131954281685039),(1970,9150404801458388541468),(1974,76169411027718040785748122),(1977,129205167022126),(1978,96768164479022),(1981,96768433111086),(1982,6789090952341407989849),(1985,842268248410013742),(1988,16643792985),(1993,106114953125934),(1994,102816485367922),(1995,842267148361449518),(1998,100065759207481),(1999,10200997911),(2024,109411734719758510718410799),(2027,2039922),(2036,108203104088588605979025455),(2074,1058470170803527819),(2090,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2571237 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ac1828ba10a75 0x110c1a587150902 0x22b44b188a505b6 0x21dc44388ab1146) (w 0x1c6401880b710ca 0x2ab43bb81570f8e 0x4cc04e80330836 0x2de14483c6813b)) (q (w 0x35f440d8a5d1622 0x2b2c1db838910a2 0x215c3ae8e790b1a 0x49c42e81790b16) (w 0x1d7c3e38aad0a06 0x216c349841b0e32 0x212c429884f10aa 0x2640068031109a))) (q (q (w 0x18aa006c0330a5e 0x184c22181eb03d2 0x22ac45684ad05b6 0x171c018886510ee) (w 0x55c3e387190132 0x2640da8134824f 0x1f3a099c09d0a5e 0x44400f827504ee)) (q (w 0x11452f80bb041a 0x12e420a87fb0ff2 0xa2c4d980e10982 0x253450b81270266) (w 0x16040da89d307b2 0x3429780990062 0x1d8c4074127813a 0x24aa099c8691052)))) (q (q (q (w 0x35f44128325016e 0xc443b88650cde 0x342421b833a816f 0xb6c31c85f706ce) (w 0x22b41088613095a 0x16341c4838d016e 0x258c4528e790302 0x21dc44388ab1146)) (q (w 0x1edc38c803110ca 0x2ab43bb81570f8e 0xcc1ec8a170836 0xadc13b8144816f) (w 0x1f8429282d914ba 0x1fcc0c087eb0fe2 0x29c36481570e32 0x4d6019841b0eee))) (q (q (w 0x1f9c09a80e1147d 0xc00280bb1032 0x49c05b87f9008a 0x3604e800d0066) (w 0x1e44b18fd11149 0x219443b8887112a 0x1f1c38c80990062 0xcc20d8aad02ae)) (q (w 0x1fe4239873a808b 0xcc04e800d008a 0x274459e400d8182 0x2640198031018a) (w 0x2974329853a808b 0x1ff41a585250c3e 0x196407b8803101a 0x3140228133082a))))) (q (q (q (q (w 0xcc01884e10c8e 0x46c04f81171032 0x55c38c800d0132 0x2943a5841b0eee) (w 0x11401f85a4808b 0x46c08b88190062 0x32022c7f9001a 0x66425b4079822e)) (q (w 0x207c45d8b831106 0xcc018885f10ea 0x2ee204ec52f0132 0x1224147811b0f76) (w 0xcc0188199007e 0x27429780a70d92 0x1f1c052872b00f2 0x264006804502ae))) (q (q (w 0xc40e5867a807f 0x11ec22040318066 0x29744f287fd1046 0xc40ab87190912) (w 0x11dc31988088067 0x4cc3f38033051e 0x46c0188719007e 0x1f1c052872b013a)) (q (w 0x114006807902ae 0x363fc809f0c8e 0xc643a8edb1009 0x201c404841f1019) (w 0x2943a583648067 0x2e24080800c807f 0x3e24311400d813e 0x19cc149812e808b)))) (q (q (q (w 0x266158800c80f3 0x20f204ec4b104d5 0x1941d08635118e 0x14bc5c4800d1ee6) (w 0x27e00683a10be6 0x276006809d1505 0x2740468091027d 0x295c71a409d801a)) (q (w 0x90c3408a28816f 0x3060068d0d05a2 0x32062c21f0019 0x3e5400640e18442) (w 0x40617b800c81ef 0x32093c1950019 0x3dcc0064133833a 0x4de2db800c826b))) (q (q (w 0x3207ac0f50019 0x3c400640f381e6 0x3b6076800c81e3 0x3209fc2c50019) (w 0x3a400640df81be 0x516164800c81d3 0x320a5c2cd0019 0xb2c0064159859e)) (q (w 0x5e617e800c82d7 0x320bfc2d10019 0x55400641819bd2 0x616177800c82ab) (w 0x320c3c2250019 0xbec00641938326 0x66e17c800c832b 0x320cec2c30019)))))) (q (q (q (q (q (w 0x1b0400641a5935e 0x6d651c800c8367 0x320dbcb530019 0x231c00641c98406) (w 0x75e638800c8397 0x320f2cc730019 0xdfc00641f19352 0x236046800c83e7)) (q (w 0x320fec2430019 0x385400641ff850a 0x816515800c8407 0x32103c0991c0d) (w 0xc0400642099ba6 0x84e1e6800c8423 0x3210bcf830019 0x3784006421f9cd6))) (q (q (w 0x8961c1800c8443 0x32116cc870019 0x376400642338eae 0x62e04c818a847b) (w 0x32120ceed0019 0x128c0064243893a 0x92e62d800c848f 0x32128cc8f0019)) (q (w 0x27c400642538536 0x96627b800c84af 0x32137c50f0019 0x31e400642738a8e) (w 0xa1e2b7800c850b 0x32144c5610019 0x3db4006428b8ae2 0xa4e2be800c851b)))) (q (q (q (w 0x3214ac5830019 0x40d4006427184e2 0xa6651a800c852f 0x3214dc5d50019) (w 0x1854006429f942a 0xace21e800c8563 0x3215ac3df0019 0x134c00642b794de)) (q (w 0xaf631b800c8577 0x32160ca410019 0x30c400642c3886a 0xb1e35a800c858b) (w 0x32164c7050019 0x243400642cb8bba 0x996132800c859b 0x32167c6c50019))) (q (q (w 0x319c00642d18f0a 0xb5e39b800c85ab 0x3216cca950019 0x3f40064235846a) (w 0xb6e485800c81fb 0x3216fc92d0019 0xa8c00642e18a32 0xbae2df800c8547)) (q (w 0x32177c9490019 0x1d6400642f59a16 0xbe63b6800c85ef 0x3217dc76f0019) (w 0x2a0c00642fd92b6 0xc164a2800c8603 0x32184cb450019 0x1874006430f8d5a))))) (q (q (q (q (w 0xba6174800c8637 0x32114c2290019 0x2fbc006431f8d46 0xcde55b800c864b) (w 0x321a4cab90019 0x194006434d8f96 0xc5618a800c80cb 0x32153c2a70019)) (q (w 0x103c006417382e6 0x51e0a3800c86a3 0x321aac3550019 0x11c006401d803a) (w 0xd6e396800c808f 0x321aecd0d0019 0x1bac00641bf837e 0x89e113800c86cb))) (q (q (w 0x321b3c7d10019 0x7dc006436b9f2e 0xdb63ed800c83ef 0x320b4c1690019) (w 0x17b400640138026 0x86010800c86eb 0x32193c3270019 0xd1c0064379990a)) (q (w 0xbce179800c868f 0x3207cc0f90019 0x26410e400d829a 0x1d604c8074829b) (w 0x26610b81f5025d 0x229c46280951055 0x10a4187421d90fa 0x1ed41bec36b026e)))) (q (q (q (w 0x60419b812f1c4a 0x25440d437f82aa 0x9d21c0c85d109a 0xe1425d43838d06) (w 0x274409783ab19ce 0xe360aa81350202 0x1aa21c9c2d30d8d 0x279c456439585a6)) (q (w 0x348c1e287d6872f 0x339c2b983850bca 0x5ac7eb8241025e 0xbec2978326870b) (w 0xa6609a82b50532 0x2400e887f04e9 0x51412583110442 0x3cc12384df045a))) (q (q (w 0x38c162829901ea 0x28fa00ec043026a 0x5541c683ab047a 0xb6c7bd40f393a2) (w 0x190416e80f301eb 0x50413a40f3803a 0x61c1608a25144e 0x740c08155147e)) (q (w 0x22b20a0c0f30c82 0x1f4c1068963075e 0x5043fc817f1ef6 0x19041ec8a1701e6) (w 0xe4c0b5401d803a 0x7426f8ce7045a 0x1f3200ecb890086 0x262079c9ff0a92))))))) (q (q (q (q (q (q (w 0x7cc1ae800913fe 0x2144565884e8133 0x29e4108414190aa 0x23405b8144830f) (w 0x61c0fe8210816f 0x1c8c11a42218a5e 0x220c11ac0a70502 0x21d2123c85d1196)) (q (w 0x21d211ac89f046a 0x1cc20d0c89f0342 0xa6640d8851131e 0x83437b89791e49) (w 0xa240a2808d0e32 0x171450f408d8502 0x6dc17042db83ee 0x51c06141b78cda))) (q (q (w 0x4bc0ca824285bb 0x90e2648568832b 0x280c170c5690fd9 0xe3608c89c8864f) (w 0x16141a68b4b05e5 0x79c09080188727 0xc3c09b85090f5e 0xf241bf80230fd2)) (q (w 0xe4c296810b0132 0x57209bc63d01e2 0xc8644888730642 0x28c0f8827316a1) (w 0x23ac7c485cf06ff 0x3c41c9813701e2 0x117a09bc7ef0c7a 0x161456b831f0eaa)))) (q (q (q (w 0x92c04683468733 0x1d3c197408d8cde 0x280c15389e710ee 0x22543d1808d115a) (w 0x18d40fa83890732 0x1f9409b8ad70ff2 0x67c0f380df019a 0x4d431e839301d2)) (q (w 0x3d1c679868e811b 0x3dc2e0812f0b72 0x22d2125c24b028a 0x11cc22b87770a82) (w 0x91c19985630836 0x265400c4235846a 0x280c153823510ee 0x84c16a81310496))) (q (q (w 0x61c29180091696 0x3a40cf81e7011a 0x16141c980cd01be 0x4dc31e87e5026a) (w 0x1e1c5b583ac811b 0x23c56b8ea10a6a 0x2b5c06e80f31d42 0xa0c2678534811f)) (q (w 0xc4c1f6872b161a 0x33450185fb014a 0xf240ce808f01be 0x8ec56b80dd004a) (w 0x4dc04680650d66 0x1c240b542358fde 0x111c232820d0212 0x44474881210146))))) (q (q (q (q (w 0x2943a58b4b0f5e 0x1ea40fd8cc6848f 0xdb41b387f905a6 0x11c09b863d048e) (w 0x1f940ab875f0e32 0x11cc311424b846a 0xcbe2648506854f 0x227c45e8891105e)) (q (w 0x92c06680df054e 0x8d409b80a50e56 0x153a046c7ef011a 0xdaa125c47303f6) (w 0x92c3fc42a78162 0x18f4123836d05a6 0x55c3af838d0e32 0x4de09b8235011a))) (q (q (w 0x1f9409b80df0a01 0x1fbc04681570ebe 0x7409d87ee811b 0x23417b80f101d6) (w 0x2d4748867c803b 0x225410383c90146 0x3ae0a38b8905ba 0x4de05d8b4b0221)) (q (w 0x90c41042078186 0x339c0b94235910a 0xd541bd8f75024a 0x17ec11a83f50fea) (w 0x2ec5a5887f1712 0x37c07680e90012 0x3ac0218207019a 0x2d2c030837882e7)))) (q (q (q (w 0x12f2103c2f3056a 0x1074220853b0c9a 0x106c5c485250eee 0x228c1a58895114a) (w 0x22ac44382710487 0x23400e80eb02e6 0x3a5c56886f8803b 0xc3c20d85cf155a)) (q (w 0x245d281771a32 0x27c296810b021e 0x2b5c18183890146 0x23607883c90046) (w 0x130404686ef08d9 0x3c41e480230972 0xdc4208840c811b 0x4bc342810709fa))) (q (q (w 0x1a0415d82cf0972 0xac41ae852f13be 0x7409a8393056a 0x13fc44440eb81e2) (w 0x2634691838907aa 0x6544ae802f0fe6 0x109c00e8101070a 0x164048830901e2)) (q (w 0xeac532402f9af6 0x11a40658035067a 0xbc146860d0256 0x1f7c08c811318d6) (w 0x24404287e517ea 0xdac51482c1082a 0x3041ba81770302 0x1d2c39e80f1003a)))))) (q (q (q (q (q (w 0x3f5c04680eb014a 0x123c74a402f803a 0x28c01ac16d0b9e 0x1ebc51481f1082a) (w 0x3ac01780031696 0x202a017c0f1011a 0xbc3f7408d8402 0x8ec01280dc805f)) (q (w 0x2b5c03283c905e6 0x3ac110839281d7 0x32e14880ca821f 0x5ce042842b088a) (w 0x5d42b9895d0461 0x90409780930192 0x2572049cc6b0226 0x4bc5c686111e6a))) (q (q (w 0x384064c88f03b2 0x31ac0b98093041a 0x6041b5816f0dc6 0x24e0888059003a) (w 0xd7418d820d0191 0x188c234809302fe 0x55c3af801d0226 0xf6450b80a50e7a)) (q (w 0x16401780eb021e 0x11d426240938222 0x32404987de8193 0x5fa049c02f01d6) (w 0x28c5d28033054e 0x2943a583750126 0x24e01780eb0192 0x31ac09782ff012d)))) (q (q (q (w 0x1fa204bc36b0dc6 0x25c16d81e7060e 0x25743f081f7081a 0x280c23484cd07da) (w 0x1f7c08c81130c1a 0x32400e81110ff6 0x24c01780eb021e 0x2c41b583008127)) (q (w 0x32404980a30066 0xbc07580a50e96 0xca049c01d1fae 0x28c7eb80338192) (w 0x1d2c5a587af0222 0x7407580a50126 0x3e41054093805e 0x14bc2cc81af0bbe))) (q (q (w 0x3f5c17c82d5026a 0x25e56b831f08be 0x14d207cc0ed011d 0xfb444b88990f7e) (w 0x1acc0bb84cd0ad2 0x67407c8a031fae 0xbc00e80970d66 0x24c07680df019a)) (q (w 0x741108fd6812f 0x188a07cc097005e 0xae635802b1efa 0x98c3fe8c2f1011) (w 0x38d4097824d0056 0x55c3af80df0dd2 0x125c44c402b833a 0x87c26085a10ad2))))) (q (q (q (q (w 0x2cc019416f83ca 0x1d1409741738146 0x5dc0c0816f0056 0x32406f80cd046a) (w 0x1d2c0d281731696 0xa8c097402b814a 0x1740cf81f5024a 0x74023802b0636)) (q (w 0x6945a580df01d2 0xbc049809701f2 0x37c066802f064e 0x1fbc00e8fd70126) (w 0xd0a00ec01d0c82 0x12e2015cb1719ba 0xaa017c4dd084a 0x14b41be8f2113fe))) (q (q (w 0xbc085809f0132 0x17fc289402b803a 0x17d40b4402f8466 0x6ec2038351062a) (w 0xd3400f8f7b1f26 0xac41ae82f1005e 0x7409a82f3056a 0x12ec3ec8520803f)) (q (w 0x24e566887a805f 0x225c450814f1131 0x28940b38f74812f 0x25c44d4099943e) (w 0x27e07b8240812f 0x215a07cc55b0fd1 0x19e442c41418282 0x59e42d885710ba)))) (q (q (q (w 0x33f20b4c1090e0d 0x33a06ac0d50bce 0x6be58386630cbe 0x5e3c380171685) (w 0x2b7465a86631981 0x1fa200bc405002e 0x52a0f8c7df0402 0xc444041f582ee)) (q (w 0x87e084816c8063 0x1edc1118f9f0f49 0xafc10f422182ae 0xc2418782d3082a) (w 0x2d5c1bf825d041a 0x29c391870b023a 0xac00e87e511d6 0x3c431e801f0a5a))) (q (q (w 0xc5437e8144803f 0x101410581d70372 0xb5417c845f197a 0x2b5c09a831f0426) (w 0x10cc0b6402b823a 0x23c2c48f9f0ca2 0xd1409f819d03ce 0xac11d86b301e6)) (q (w 0x46c5ab80e90012 0x19407587e5023a 0x7c31e801d15ae 0x1984127888080cb) (w 0x51416984f9014e 0x47408d81310dfa 0x67c5a581e70426 0xe4c10880e90012)))))))) (q (q (q (q (q (q (q (w 0x7409a85850fca 0x7e032801f0c7a 0x19120cfc7a510b1 0xafc33088810212) (w 0x8340b582d30213 0x484110819f04ba 0x1c8c38587b70236 0x29405381570e96)) (q (w 0x75e032801d023a 0x1c8c052874b0211 0x1d12084c121014e 0x82e1b6828b1696) (w 0x1f94032811b0211 0x7410582d3023a 0x720ebc63d03ae 0x79c07c420b8236))) (q (q (w 0x3e7c12f81311eea 0x67c053870b0e46 0x2d2c0ab87b70242 0x74105811d0012) (w 0x3e60eb80e901da 0x1a2a098c6d31101 0x79c04c849b095e 0x4bc07b81310032)) (q (w 0xb4c0048b4b0e8a 0x14b405281090e96 0x1f940fb80e901da 0x3e408e820b0242) (w 0x18f4032801f03ae 0x4746a4401f803a 0xad41588117013a 0x250c7eb810f0576)))) (q (q (q (w 0x7c00e8a9b0b3e 0xac0c34065826a 0x161454d806501e2 0x146a015c01d003e) (w 0xddc1128311036a 0x25943de845f08da 0x8c10b82b701ce 0x3ac1e48fd7023a)) (q (w 0x7c00e811715ae 0x5ac16981f08047 0x28a451f87e50122 0x7c7eb811d03fa) (w 0xac011820b003a 0xb4c1c3814080cb 0x2ab40bf816b02ee 0x8342bb40998836))) (q (q (w 0x4743f48099013b 0x19408d83d9142e 0x3f5c00e80230056 0x8044034023803e) (w 0x47400e4065923e 0x9ec246880c8133 0x5b4490844b0152 0x5c04b841d0ad2)) (q (w 0x5dc0ce81e7011e 0x46c3f2834501e6 0x8ec24c86b31fae 0x3b406f80cd003a) (w 0x26400f802b01e2 0x130417040178046 0x149420e84bc811f 0x25e44488851116))))) (q (q (q (q (w 0x203c23c846f0e4d 0x2b4c3ee83b50722 0x1fb420e8569199e 0x18440ec8219012e) (w 0x6741b58e350016 0x2ab43a580e902ee 0x29439587730836 0x5c08d80f1019a)) (q (w 0x741ad80230056 0x240f381428017 0xb4c080829d025e 0x2c0538723016e) (w 0x12dc07480ed06b6 0x5c0788099019a 0x2e00e80230056 0x15a4667838f1241))) (q (q (w 0x208c62c832a812f 0x19404b80b79142 0x29c39180a50e56 0x15a462c828880cb) (w 0x7940b784c102ee 0x4340048745025e 0x46c032835b0016 0x33400e8773096e)) (q (w 0x26407480ed01be 0x29c39180a50e56 0xac01180f1002e 0xe4441400b803e) (w 0x21ec4398875103e 0x7c0058fd6802f 0x7e16981f48017 0x6542138ce70f15)))) (q (q (q (w 0x17a2011c0e70202 0x8c2c485c30dc6 0xde40bf8f2106d6 0x2c0a3810b04b2) (w 0x17aa011c01d080a 0x55406e8d970dc6 0x101437f800b028e 0x8b40bf402b803a)) (q (w 0x5942f584df0073 0x2c011802b01c6 0x1802011c01d080a 0xbc612868711a6) (w 0x28a400e84e10976 0x21fc004402b82aa 0xe61748038805f 0x52c0bf8d4b01e9))) (q (q (w 0x27ba032c043058a 0x26616984f903ce 0x29439584c105c5 0x3ae0b4888081bb) (w 0x3dd413a81e70c75 0x9dc384820481e7 0xf245c4828701d6 0x10c0aa8a5b06d6)) (q (w 0x81c20d8777026e 0x3d60bf80eb8016 0x9cc030826d06f5 0x4dc07580f506f2) (w 0x195c00b40618016 0x51c13b83831eea 0xdac1f88b891696 0x60409f819d14b6)))))) (q (q (q (q (q (w 0x3c40668043026a 0x3b4074802f01be 0xa2075c00b00c2 0x1262014c0e901da) (w 0x3d607680f1028e 0x46c19a8245055d 0x2ec5a583f1059a 0x2d2c1bd40f78086)) (q (w 0x3a401780eb034a 0x186005806101da 0xb4c01584890125 0x1b8c13b8205144e) (w 0x296c1b58111050e 0x10c0bb818102aa 0x106c55681371712 0x2c10380610046))) (q (q (w 0x45c04c815a8047 0x2e24021815905a6 0xe403287f9040e 0x18401180e3003a) (w 0x1e41bc40238016 0x2c09b8023018a 0x2d2c079402380c2 0xbc09f8a5b06d6)) (q (w 0x33425b80ed01d2 0x3d405387230086 0x2e2401180f10052 0x692014c00b003a) (w 0xbc01482fb01ee 0x18401180ed01d2 0x2c320800b003a 0x59c0be81e08017)))) (q (q (q (w 0x8e07e812e803b 0x760a582d30039 0x263c42984d7128d 0xa642d885d1036) (w 0x21d2008cb0d0021 0x1e3444188770cb6 0x220c08288748057 0x16c4164812e805f)) (q (w 0x4450182e28073 0x1fdc1a480228023 0x18fc00540238016 0x196009878e80c3) (w 0xab203cc00b0302 0x61419c80938232 0x1fdc0118021032e 0xcda011c00b00f2))) (q (q (w 0x2c011812d0026 0x2b5c0dc814a8027 0x6ec2a58f7a8047 0x8418d8315053e) (w 0x22b44f389c28133 0x2c03c8098818b 0x55c38c801c8133 0x8418d80130132)) (q (w 0x22009c00b00f2 0x1dc400981f3057a 0x192009c00b00f2 0x4e0058013025a) (w 0x3b400581810fc5 0x4c032801d81d2 0x1dc3f740138016 0x2134225826080cb))))) (q (q (q (q (w 0x2c31f801280f3 0x4a404982508027 0x24e009812d00c2 0xa204cc1910041) (w 0x52c169819b0056 0x12240ad40298636 0x4840a582d30336 0x30418d80290236)) (q (w 0x6043fc80230132 0x7403080930042 0x1e3c009800b0042 0x2e00586470016) (w 0x96a009cef903a5 0x3194065401d9df2 0x8e41d818e8043 0xa60d586e70315))) (q (q (w 0xae107827904b5 0x186106817702fd 0x1564130834f01b1 0x2c7409c814f091a) (w 0x24e43c888310f6 0x10204cc1e30919 0x7ec313860706de 0x10614087190f6e)) (q (w 0x7ba060c20d0525 0x2624295815f02f6 0x9f401481cc8197 0xa60f68b611232) (w 0x73a06cc1390a09 0x21f2071c41b12d6 0x173414f40938126 0x106309804081d7)))) (q (q (q (w 0x38a079c23f08cd 0x306c1f480f580b2 0x11340f3834314e6 0x1b5425883c319e6) (w 0x5dc0ce868d0d12 0x2a242d8800d1282 0x19a006c52f0016 0x71c572801902c2)) (q (w 0x1dd47f48a17001e 0xac04c817b07b2 0x3e053870b0272 0x97c10c80150d75) (w 0x342406582811262 0xac00781d103da 0x60c053870b0dea 0x1dd47f483690132))) (q (q (w 0x3e09c848d07b2 0x337a00ac0410ff1 0x205a015c8a10506 0x10645088cb1db6) (w 0x263c33b82550f51 0x19e710885b10a6 0x28fa04cc1010dd1 0xde414940cb8006)) (q (w 0xa5a07bc00b0216 0x6c445540f9874a 0x55c3cb88a3114e 0x2416c808081fb) (w 0x2d84169814502ee 0x232a040c3790016 0x406455889f0bb6 0x10e0218b1f10ed))))))) (q (q (q (q (q (q (w 0x1a9a082c1790385 0x426115816b05a6 0x2c0378ba50221 0x1c0ff8005021f) (w 0x13a084c00b0212 0x13e1b2816b02ee 0x52c17e817701e9 0xc14104812481eb)) (q (w 0x2c087806f0012 0xc040bb818e8253 0xb7c09480050263 0x26408441298016) (w 0x2c41d863f0252 0x3c406f805c8213 0x17632087ef0212 0xc04115812d01f5))) (q (q (w 0x43c14941098526 0x1d1c45241298016 0x5fc003810e825b 0x18fc0c781770602) (w 0x4c209ac00b1076 0x18fc09a80051076 0x14541cb41318016 0x8744a68b61123e)) (q (w 0x4d65018215014a 0x4c406680f101be 0x176320805d0016 0x1ff2027c059009d) (w 0x9fc40b88110d56 0x64c3054131862e 0x2c004830105be 0x271a09bc63f00ba)))) (q (q (q (w 0x201412f84750b9e 0x1c2c052874b0896 0x4fe4268877014e 0x4fc10480590661) (w 0x1bd443c884d0272 0xb4c07a4143814e 0x1fd40a18b6103da 0x4de31f800b026e)) (q (w 0x21e44268139027d 0x54c06c813c827f 0x5dc09f87e51076 0x141a980b30602) (w 0x174005863f026e 0x21d4663856880bb 0x3be4014413790ee 0xa605386f50e46))) (q (q (w 0x1afc1fb879b03b9 0x8ac16581a70fde 0x9a401485810132 0xb4c053872302ae) (w 0x18fc0a986a50472 0xa6052894d0fca 0x229c48d85691135 0x7b40748028827b)) (q (w 0x3c406f8137027a 0xa6005805d019a 0x15a445086ab1045 0x4dc09e80291406) (w 0x3c406f80a70e46 0x1904005805d019a 0x17616f80088053 0x82209ec1770601))))) (q (q (q (q (w 0x1dfa0a1c00700de 0x53e00587e91076 0x56664681558052 0x1bd416982270101) (w 0x56400580a716c2 0x2212040c7f502aa 0x14cc05f8891007a 0xa400587ef0276)) (q (w 0x1fd4040815902aa 0x3b0c0f6804e8103 0x42c07b87f506f2 0xb4c142404f8016) (w 0xda05fc00b16c2 0x3a4430c817107da 0x2fc82a80a3016a 0x13c01480a50e96))) (q (q (w 0xde0aa81590102 0x226c09d85330079 0x13c01b88a71186 0xa40ac8081079e) (w 0x7c071403782aa 0x1fa441d80590d4a 0x2c01b80bb0222 0x331c266401f82aa)) (q (w 0x17ea01bc87717ba 0x183c07e403d92ba 0x1cac3378647007a 0x33400580a5026a) (w 0x3c406f803702aa 0x240a38029003e 0x55400f80ed01d2 0x2402884be803f)))) (q (q (q (w 0x1d1c3f940298602 0xde0a087eb0fe2 0x2416f863f027a 0x2c0148419157e) (w 0x13e0378110807b 0x1df437c80f30abd 0x28c01a85cf08ae 0x29c38580a50e96)) (q (w 0x2a01ac3d90eea 0x214a040c007009e 0xb6401a82d3011a 0x50c31f813f0102) (w 0x129201ac00b007a 0x110420e84c7031a 0x202440b80ad07e6 0x29d44008807101a))) (q (q (w 0x1cac3a580c90066 0x107a019c0a5129a 0x225440588a30152 0x664019888710a6) (w 0x2943a5863f1536 0x20343a3880e8103 0x2a4378408d9002 0x223c04680c910a6)) (q (w 0x228a046c3d9142e 0xcc4438853025a 0x18fc046820d03fe 0x1c40a180350102) (w 0x7c005803d000e 0x2f408980448067 0xc0400480490222 0xa63f780330052)))))) (q (q (q (q (q (w 0xadc16980910611 0x1c8c260844b057e 0x48405383130b9e 0xa40a180331d22) (w 0x41418540358016 0xd40ef831309e2 0xcc00f8e910242 0x4a400580290286)) (q (w 0x202a01ac029000e 0xd4455885300da 0x2c01980290286 0x2c3e48a7e8053) (w 0x2a6c3ad863f02ee 0xc0400f84bf0b26 0x4a019c029000a 0x1bd40b9811100b2))) (q (q (w 0xcc05280a70e96 0xc040bb800b0c7e 0xd5a009c029000a 0x47c2f0840b0292) (w 0x2c26a863d0996 0x16541cf8127003e 0xce0028301097e 0x3a442e7832d01a1)) (q (w 0x140403381130242 0x2940ab894d0f6e 0x14cc31e40358ff6 0xa42e38033006a) (w 0x17ea019c013003e 0x16c40828543187a 0xd600f800b0332 0xf60268e9103bd)))) (q (q (q (w 0xf40cc80350a5d 0x4c01980a5129a 0x2c084801f0016 0x1fbc01480050006) (w 0xf2c0a181248027 0x1faa014c00b0012 0x16432387f10572 0x2ec25f81110712)) (q (w 0x4c0778029000a 0xce02689c88053 0xcc01eca9f0331 0x190401480a5129a) (w 0xa63f78013003e 0x202c244828f1155 0x190474880430b9e 0x94c08880a3016a))) (q (q (w 0xb5c004822705a6 0x4c06586470016 0xce005802905ae 0x30c44382431155) (w 0x15da021c6470c82 0xa4c10683d9142e 0x191c0218003008b 0x4c01480330016)) (q (w 0x4ac0da8c068027 0xc4419e8487092a 0x41c092860909fa 0x8f42138085140e) (w 0x12cc04383a11e1a 0xb6409087088053 0xb4c24140338162 0x16c2658a710806))))) (q (q (q (q (w 0x1644391863d0a66 0xf3c00581ad014e 0x7c009805d0052 0xc8c106801c8087) (w 0x29c416980f502d6 0x76053870b0e46 0x1fba026c83301e9 0xfb45c083890652)) (q (w 0x1fb4150833f083a 0x1340f3807b0ff6 0x2c31f84870fd2 0xa4052894d0086) (w 0x1c600f801300ba 0x1fbc3fd847d0fd9 0xa402180710ff2 0x4c00f85c700ba))) (q (q (w 0x5e424140298b02 0x494052894d0542 0x3b0c059824907da 0xa42b2806906a6) (w 0x1f92014c01f0026 0x2e940ff401d803a 0x17ec3f740438016 0x44c228805707da)) (q (w 0x42c6bf8301018e 0x4c1e78043000e 0x15a021c029003e 0x54431e40718926) (w 0x49420183e100e2 0xf3c12b8d4305ea 0x31940924071803e 0x33b43ea80cf064a)))) (q (q (q (w 0xf3c02b86630cbe 0x24bc07d814a80f7 0x14cc02d8a7105a6 0x724038807b0c7a) (w 0x10c82a81110012 0x7c00983cf0016 0xa405387230a62 0x42c5d282928087)) (q (w 0x27141f440718016 0x2f0c089835f1406 0x2f44b680a5129a 0x1c044829280f7) (w 0x10c005863f00f6 0x4c0148071003e 0x280c37788248103 0x18c1a2811307d2))) (q (q (w 0xb9c20e800908ce 0x16c2318a71161a 0xf3c2e3800b00ce 0x1edc0538723129a) (w 0xac1ec801f02ae 0x1c4052874b0102 0x28c02180130052 0x14cc03d405b817a)) (q (w 0x1c400f804300b6 0x40202dc0130052 0x2c47488121065a 0x1c4040802b00b6) (w 0x25343a580130146 0xae0218029014a 0x139c33280210249 0x18fc0558cc1089a))))))))) (q (q (q (q (q (q (q (w 0x13ac15587948043 0x313c2b68c7b15fa 0x743f4405b9982 0x2cb41ee802100b6) (w 0x38404182f5056e 0x2c08482930392 0x41540218029003e 0x76009802b0222)) (q (w 0x2c010c63f0089 0xa40159055003a 0x8dc14940458026 0x11482a83d9142e) (w 0x2c021802b003a 0x42200ec0290026 0xa400e8003000a 0x191c06d401d8016))) (q (q (w 0x14416140298c82 0xae03186470d62 0x7464880290039 0xbb445540138026) (w 0x33409b803510a6 0x3c4053872301be 0x7600f863f0026 0x442b481e906c1)) (q (w 0x7450180c50702 0x171c00585330c7e 0x37c0668137003e 0x1edc052894d0e56) (w 0x4600980f102ae 0x228400ec0951045 0xa65018569112a 0x7c09b8011001a)))) (q (q (q (w 0x4c07880df019a 0xb2c047826a8023 0x1c8c0698a7105a6 0x1cac3b984b7014e) (w 0x14040624035814a 0x18fc052894d006a 0x3a406f80cd0016 0x4400f801301e2)) (q (w 0x21d456d887a8087 0x3a022c87710e6 0x3e407880d0a4a 0x206c428832f10ad) (w 0xcea028c853109e 0x9e468481c709c6 0x29c3918489053a 0x1b342b4889680b7))) (q (q (w 0x6dc13585530982 0x16c16982cb0536 0x188c234847108d6 0xf643ba8235006e) (w 0xd40698419157e 0x1eac01b817700a2 0x1cac0228419157e 0x25c00e4035814a)) (q (w 0x8d401a8a0308aa 0x29439580450f56 0x7c00580110086 0x3c407480df019a) (w 0x253428040118026 0xf432080c5014a 0x4c07880df003e 0x1434311401d8022))))) (q (q (q (q (w 0x1eac32080358bf6 0x74052872b05c2 0x3c406f80cd0022 0xb4c53840118026) (w 0x16c40398a111ca6 0x1a42b2800b001a 0xd641ff82a8801b 0x804007401d9422)) (q (w 0x33c3458c6505a6 0x198c3f2865f1612 0x3400e863d00ae 0xf3c076800b0cde) (w 0x1a407880a70e46 0x7c09b81a50052 0x4c07880df019a 0x51c0d2400d8022))) (q (q (w 0x360098011001a 0x4616b8253147d 0x192009c0490601 0x3408c8047022a) (w 0x4e0098108801b 0x1fa200ec06f1af5 0x14742c9871b009a 0xbd415b810f02fe)) (q (w 0x34005805d003a 0x2c077810301de 0x7e0198536803b 0xcc330869f1905) (w 0xa6052874b0146 0x14bc0c781991075 0xcc31f80288067 0x114c73740298016)))) (q (q (q (w 0x33cc5f58628806f 0x11a441d80370982 0x18fc297803f031e 0x340ab801f0f8e) (w 0x1fec03f808b0146 0x5dc014828d0016 0x44417e817f05a6 0x17416f806f021e)) (q (w 0xbba00fc01d0016 0xf441d8009072a 0xb0c08840298016 0x7042ce804b006f) (w 0x4cc15982ef1a92 0x13a014c0290012 0xa401fc0070172 0x76005801d003e))) (q (q (w 0x7200fc06d1101 0x352200ec00d022e 0xa7c2cc80eb0b6a 0xc2014c35d02fe) (w 0x1fd424580318896 0x25c4005812103b6 0x18403c4043801a 0x213443c813901b2)) (q (w 0x18fc039883b009a 0x29c3a5870b0086 0x146a021c00b014a 0x18f459481b51b2e) (w 0x6fc3cc8965051a 0x12cc1d08f0d0122 0x1fea022c05d001a 0x122c0f587e5002a)))))) (q (q (q (q (q (w 0x18fc0908031009a 0x2943a581570a66 0x13406c8878802b 0x3a9c60240318fca) (w 0x2edc41d81e70e36 0xc431e804b8016 0x54297802902ee 0x340058043008a)) (q (w 0x3408b801d00ba 0xa654e80f8802b 0xa340ed883b01c5 0x2e40bb805904de) (w 0x240bf8557022e 0x19040148379050a 0x34005801d002a 0x7607f87e8802b))) (q (q (w 0x1222014cef904bd 0x4c43f2403193d2 0x1167ce80308087 0x4c088404d8fd2) (w 0x4e0058015017a 0x5400980070251 0x4402a8036809f 0x2740bf403785d2)) (q (w 0x39405181110092 0x1d2c50b8647006e 0x2c32080a507b2 0x48c0184037801a) (w 0x19043f481170093 0x540278009006e 0x2c027803f001a 0x285c31f851e806f)))) (q (q (q (w 0x1c010403f87b2 0x1fe2010c1c901ce 0x843f287df0716 0x2c00381ff041a) (w 0x860098015001a 0x2c31f80d50125 0xf643ba80a70e16 0xfa027c84d001a)) (q (w 0x2c225804f0182 0xdc08b8045000e 0x540108013001a 0x213400f8804800f) (w 0x4c08b80308027 0x8400680070242 0x240159054800f 0xdc003800b058e))) (q (q (w 0xc1c020401f802a 0x1d2c41d87e1191a 0x10141f44021814a 0x45c0ea8021068a) (w 0x2482a80630146 0x7c052874b01ee 0x3401b80070c82 0x155a00fc00b002a)) (q (w 0xdc003801f0366 0x36b46044007802a 0x1340cc831d0b62 0x14bc00581170046) (w 0xc040bb800d0c7e 0x21e200ac007000a 0x119c01d85390086 0x26dc51885d9083a))))) (q (q (q (q (w 0x14143a587230f2e 0x164c05280a702ae 0x9241f583ed080a 0x71402580a3004a) (w 0x1a41a9811706e6 0x18fc1808177002a 0x3400380050016 0x14001800b0212)) (q (w 0x20ec00e4015800e 0x3cac0f3801c803f 0x14c31e8aaf025e 0x49c00a801f0b62) (w 0x3400380050602 0xc400940218016 0x3408b80210242 0x11ec0fc4013802a))) (q (q (w 0x226c4618811083a 0x18f42a885530436 0xfb42028bb70b2a 0x28c012824907d6) (w 0x1a457a8353038a 0x3400583010026 0x540908007000a 0x14001800b0212)) (q (w 0x2a4c04d4013800e 0x5607384e10c92 0x20ec07181771bb9 0x44402c8015007a) (w 0x8602487e8802b 0xd4c0028003002a 0x4c32080bb022e 0x16005800d000e)))) (q (q (q (w 0x7fc10686470aed 0x4401083d9142e 0x44408b8641000a 0xc00980bb06a6) (w 0x16006800b000e 0x16002811b0019 0x16002811d0019 0x11443a4007834a)) (q (w 0x34d2008c4c10ad2 0x18fc297803302ee 0x190402640138c82 0x3c4076800b0026) (w 0x1672009c00501be 0xea45578935033a 0x7c11785b100a6 0x1407880ed0016))) (q (q (w 0x1fa200ac00d0026 0xf40ab879700d6 0x2c33780150c8e 0x4c002858101e2) (w 0x86017881e802b 0x544e9872b0092 0x37c066800b0026 0xa2009c00501e2)) (q (w 0x1dcc007827f0152 0x29c385866f0c7e 0x4c4e9872b0fd2 0x2c00280cd01e2) (w 0x1406f87e9008a 0x37432c400f8c82 0x3343ef87f90fda 0x3c3f4800501e2))))))) (q (q (q (q (q (q (w 0x37c0248016802b 0x3c00a80cd01e2 0x3408d80050026 0x1002007c00d023a) (w 0xdcc277862d03ca 0x6a40868431034a 0x3c407480df0c7e 0x4e007800d000a)) (q (w 0x5641d81470039 0x2c00981db034a 0x474007800d000a 0x198c0ba4013801a) (w 0x4bc00d80270cce 0xd0417584491e5e 0x3d4c750896717be 0x69408680ed0132))) (q (q (w 0x3c4009800d001e 0x15a00bc00b000a 0x3c1e7800d035e 0x7c0054017802e) (w 0xeb40b1401b802e 0x3b4006822f021a 0x76007800501e2 0x7400d8147000d)) (q (w 0x474009800f002e 0x10c0104013801a 0x274c053872b0e46 0x190406f80f1019a) (w 0x5e00280130016 0x19040d4801115b9 0x340788013019a 0x3c00b800501be)))) (q (q (q (w 0x1f9466780b68023 0x1cac3918775163a 0x274c05383d90aa6 0x1a45bf80af0712) (w 0x33400581a50c7e 0x1406f80f10026 0x3c0068017080a 0x3408e86410022)) (q (w 0x2c00a80088023 0x3c00280e901da 0x51c31e40058022 0x101400880071b1e) (w 0x474007800d000a 0x16006811b001a 0x143c740079fae 0x640f48074801b))) (q (q (w 0xb9409c8074801f 0x462448817101a 0x4e24582230d35 0x34c01c858f13ed) (w 0x1400585b1061a 0x5e003814e802b 0xd8c12d80a90e01 0x2c06982cb041a)) (q (w 0x4a00dc0a70e16 0x2c3f480070242 0x4e00680051712 0xe8476181cb145d) (w 0x6f200ec00501e2 0xfb44bc894d04ce 0xbb421787190e42 0x202a00fc5b10ff2))))) (q (q (q (q (w 0x3a4400f88150312 0x48400580150b62 0x145c4800d000e 0x48400581530fd2) (w 0x1fa40028b89000e 0x560028b890fca 0x4c24482d30035 0x145c480070242)) (q (w 0x1f9400680150fd2 0x232a009c0051712 0x140058d5d001e 0x5602f8266801f) (w 0xe2c06b807d0299 0x4400280a908f6 0x122400c81e903d6 0x2e240038121001e))) (q (q (w 0x2c00987e9000a 0x145c487e5001a 0x228c00a88aa801f 0x45403b40119016) (w 0x34008800f008e 0x3c08e800b000e 0x221a007c00f18ae 0x153c43b40118642)) (q (w 0x4e43b888108e6 0x4e46ae828110f1 0xf64361836304c2 0xa540598352802b) (w 0x1400580f10216 0x1a142cd4019801e 0xe9c32781330bea 0x6e15982ef0466)))) (q (q (q (w 0xb200fc113001d 0x6ec0d180090166 0x23f434482290142 0x9943c483bb013e) (w 0x2c0788b250036 0x16c400f800f000a 0x20c46088b028013 0x240cc82a51526)) (q (w 0x3f5c00f85b11956 0x17bc0184009800a 0x8608987e90037 0x240104023801e) (w 0x5c00780051fae 0x5743fc4009801a 0x29c40c783230fde 0x8600580a70e46))) (q (q (w 0x68401a84590859 0x543f787f30c46 0x514066820d00a2 0x840bb82030296) (w 0x1d443918a7105a6 0x1fa40088419014e 0x1c004800b003e 0x1e0038023001a)) (q (w 0x2c54986050955 0x25344e24009800a 0x2c3f48a710e42 0x2c0c50782d30982) (w 0x182400f80091062 0x16c400380051fae 0x1d22004c00d002e 0x4643b8881198e)))))) (q (q (q (w 0xc5bd8d930d15 0x182c16582d10c06 0xa642fd80d307da 0x1fbc00580051fae) (w 0x29c3918a7105a6 0x3f5c00480190022 0x34002800b003e 0xa0a001c017000e)) (q (w 0x26547b2800105ce 0x1c8c538801f0062 0x147eb800b014e 0xc18c801d0fd2) (w 0x4a000c007001a 0x3f5c00080190006 0x6a000c005000e 0xc7eb8001003e))) (q (w 0x2e24007811b000a 0x4640074001800a 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h79 h80 h95 h107 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2571237 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3923,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1226,Z2042,(R u123 Z2941 123)⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1401,Z2240,Z3221⟩,⟨(R u80 Z700 80),Z1539,(R u63 (R u43 Z2388 43) 63),Z3572⟩,⟨Z1038,(R u98 Z1839 98),Z2700,Z3801⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3949,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1267,(R u43 Z2080 43),(R Z2989 u50 50)⟩,⟨⟨(R Z510 u66 66),Z4132,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1433,Z2281,(R u63 Z3268 63)⟩,⟨(R u80 Z816 80),Z1607,(R (R Z2482 u111 111) u128 128),Z3618⟩,⟨(R Z1071 u81 81),Z1892,Z2753,Z3831⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1319 82),(R u98 Z2145 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z575,Z4162,Z575,Z575⟩,Z1479,Z2329,Z3331⟩,⟨Z948,(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3704⟩,⟨(R u82 Z1120 82),(R u98 Z1932 98),(R Z2802 u114 114),Z3864⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4053,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1367 u59 59),(R (R u43 Z2191 43) u59 59),(R u123 Z3101 123)⟩,⟨(R u79 Z648 79),Z1513,Z2358,Z3495⟩,⟨(R u18 Z985 18),(R (R Z1798 u97 97) u107 107),Z2665,Z3759⟩,⟨(R (R Z1179 u95 95) u119 119),Z1997,Z2904,(R (R Z3896 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3930,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1233 u72 72),Z2054,(R u123 Z2953 123)⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1407,Z2262,(R (R Z3225 u125 125) u128 128)⟩,⟨Z722,Z1545,(R u63 (R u43 Z2399 43) 63),Z3578⟩,⟨(R Z1046 u17 17),Z1852,(R (R Z2722 u55 55) u61 61),Z3808⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,Z1280,Z2109,Z2997⟩,⟨⟨(R u43 Z522 43),Z4138,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1440,(R Z2300 u61 61),(R u63 Z3272 63)⟩,⟨(R u82 Z906 82),(R Z1629 u16 16),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3635⟩,⟨(R u18 Z1077 18),(R Z1900 u97 97),Z2768,Z3839⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1331 82),(R u98 Z2157 98),(R u123 (R Z3068 u107 107) 123)⟩,⟨⟨(R u80 Z602 80),Z4166,(R u80 Z602 80),(R u80 Z602 80)⟩,(R (R Z1495 u95 95) u125 125),Z2333,Z3339⟩,⟨Z953,(R u43 Z1754 43),(R u123 Z2634 123),Z3721⟩,⟨Z1135,(R u98 Z1943 98),Z2870,Z3874⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4060,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1375,Z2223,Z3111⟩,⟨(R u79 Z656 79),Z1519,Z2363,Z3521⟩,⟨(R u82 Z1007 82),(R u34 Z1802 34),Z2678,Z3763⟩,⟨Z1184,(R (R Z2009 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),(R (R Z3903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3936,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1242,(R Z2062 u72 72),Z2965⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1414,Z2268,(R Z3229 u128 128)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1552,(R Z2457 u16 16),Z3594⟩,⟨Z1053,Z1867,Z2733,Z3816⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3960,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,Z1288,(R (R Z2116 u97 97) u107 107),Z3007⟩,⟨⟨(R u79 Z539 79),Z4154,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1447,Z2311,Z3318⟩,⟨Z917,Z1643,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3658⟩,⟨(R u18 Z1089 18),Z1905,Z2781,Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1341,(R u98 Z2163 98),Z3087⟩,⟨Z627,(R (R Z1499 u95 95) u125 125),Z2339,Z3422⟩,⟨(R Z964 u81 81),(R Z1769 u33 33),(R Z2643 u119 119),Z3735⟩,⟨(R Z1154 u55 55),Z1971,(R Z2880 u55 55),Z3880⟩⟩,⟨⟨⟨Z406,Z4064,Z406,Z406⟩,(R u123 Z1383 123),(R u43 Z2228 43),Z3194⟩,⟨(R u79 Z660 79),Z1529,Z2369,Z3539⟩,⟨(R u82 Z1011 82),Z1824,Z2690,Z3784⟩,⟨Z1200,Z2014,Z2920,(R (R Z3912 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1251,(R u43 Z2067 43),Z2971⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,Z1426,(R Z2272 u107 107),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u63 Z1566 63),(R Z2461 u16 16),Z3614⟩,⟨Z1064,(R Z1877 u33 33),(R (R Z2748 u119 119) u125 125),Z3827⟩⟩,⟨⟨⟨Z194,Z4022,Z194,Z194⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R Z3016 u114 114)⟩,⟨⟨(R u79 Z550 79),Z4158,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1470 u61 61),(R (R Z2325 u111 111) u125 125),Z3324⟩,⟨Z935,(R (R Z1654 u95 95) u128 128),Z2604,Z3683⟩,⟨(R u82 Z1109 82),(R u34 Z1916 34),Z2788,Z3859⟩⟩,⟨⟨⟨Z300,Z4046,Z300,Z300⟩,Z1349,(R u43 Z2174 43),(R Z3094 u59 59)⟩,⟨(R Z639 u15 15),Z1503,Z2348,Z3488⟩,⟨(R u18 Z971 18),Z1791,Z2654,Z3741⟩,⟨Z1161,(R Z1984 u55 55),(R Z2884 u55 55),Z3884⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4073,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1395,(R u43 Z2232 43),(R Z3199 u61 61)⟩,⟨Z671,Z1534,Z2377,Z3553⟩,⟨Z1025,(R u98 Z1829 98),(R Z2695 u114 114),Z3791⟩,⟨Z1213,Z2028,(R (R Z2934 u59 59) u61 61),(R (R Z3916 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3924,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1229 u72 72),Z2043,(R u123 Z2942 123)⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1403,Z2241,Z3222⟩,⟨(R u80 Z701 80),Z1540,(R u63 Z2390 63),Z3574⟩,⟨Z1039,(R u98 Z1840 98),Z2706,Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1268,(R Z2089 u33 33),(R Z2990 u50 50)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,Z1436,Z2283,(R u63 Z3269 63)⟩,⟨(R u80 Z822 80),Z1617,Z2488,Z3619⟩,⟨(R Z1072 u81 81),Z1893,Z2755,Z3833⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1323 82),(R u98 Z2148 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z581,Z4163,Z581,Z581⟩,Z1481,Z2330,Z3333⟩,⟨Z949,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u123 Z2622 123),Z3716⟩,⟨Z1129,(R u98 Z1936 98),(R Z2804 u114 114),Z3866⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4055,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1369,(R (R u43 Z2193 43) u59 59),(R u123 Z3105 123)⟩,⟨Z650,Z1514,Z2359,Z3496⟩,⟨(R u82 Z997 82),Z1799,(R Z2670 u50 50),Z3760⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),(R (R Z2906 u119 119) u128 128),(R (R Z3900 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3931,Z88,Z88⟩,(R Z1234 u72 72),(R Z2059 u72 72),(R u123 Z2954 123)⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1410,Z2265,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u80 (R u79 Z751 79) 80),Z1546,Z2435,Z3579⟩,⟨(R Z1048 u17 17),Z1854,(R (R Z2724 u55 55) u61 61),Z3809⟩⟩,⟨⟨⟨Z175,Z3957,Z175,Z175⟩,(R Z1285 u81 81),(R (R Z2111 u97 97) u107 107),Z2998⟩,⟨⟨(R u43 Z528 43),Z4139,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1442,(R Z2302 u61 61),(R u63 Z3273 63)⟩,⟨(R u82 Z907 82),(R Z1630 u16 16),Z2525,Z3639⟩,⟨(R u18 Z1081 18),(R Z1901 u97 97),(R Z2776 u50 50),Z3840⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1332 82),(R u98 Z2158 98),Z3071⟩,⟨⟨Z615,Z4167,Z615,Z615⟩,(R (R Z1496 u95 95) u125 125),Z2335,Z3341⟩,⟨Z960,(R u43 Z1763 43),(R u123 Z2635 123),Z3722⟩,⟨Z1137,(R u98 Z1948 98),Z2872,Z3875⟩⟩,⟨⟨⟨Z345,Z4061,Z345,Z345⟩,(R u123 Z1376 123),(R u43 Z2224 43),Z3112⟩,⟨(R u79 Z657 79),Z1520,Z2364,Z3524⟩,⟨(R u82 Z1008 82),(R u34 Z1810 34),Z2679,Z3764⟩,⟨Z1187,(R (R Z2010 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z3906 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3937,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1245,(R Z2063 u72 72),Z2966⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,Z1421,Z2269,(R u63 Z3235 63)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u63 Z1557 63),(R Z2458 u16 16),Z3595⟩,⟨Z1057,Z1868,Z2736,Z3817⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4017,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R u18 Z1290 18),Z2117,Z3010⟩,⟨⟨(R u79 Z543 79),Z4155,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1452,Z2320,Z3319⟩,⟨Z924,(R u80 Z1644 80),Z2594,Z3661⟩,⟨(R u18 Z1094 18),(R u34 Z1906 34),Z2782,Z3849⟩⟩,⟨⟨⟨Z244,Z4041,Z244,Z244⟩,Z1342,Z2166,Z3091⟩,⟨Z628,Z1500,Z2341,Z3445⟩,⟨(R Z966 u81 81),Z1778,Z2647,Z3737⟩,⟨(R Z1155 u55 55),(R Z1979 u55 55),(R Z2881 u55 55),Z3881⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4067,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u123 Z1387 123),(R u43 Z2229 43),Z3195⟩,⟨Z663,Z1530,Z2371,Z3540⟩,⟨(R u82 Z1012 82),(R u98 Z1826 98),Z2691,Z3786⟩,⟨(R Z1205 u8 8),Z2016,Z2922,(R (R Z3913 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1256 u17 17),Z2074,Z2972⟩,⟨⟨Z495,Z4129,Z495,Z495⟩,Z1427,(R Z2273 u107 107),(R u63 Z3265 63)⟩,⟨(R u80 (R u79 Z810 79) 80),(R u63 Z1568 63),(R u80 Z2474 80),Z3615⟩,⟨Z1065,Z1880,(R Z2749 u119 119),Z3828⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4024,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1302 18),(R u34 Z2131 34),(R Z3017 u114 114)⟩,⟨⟨(R u79 Z555 79),Z4159,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1471 u61 61),(R (R Z2326 u111 111) u125 125),Z3325⟩,⟨Z936,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2615 u55 55) u59 59),Z3684⟩,⟨(R u82 Z1113 82),(R u34 Z1917 34),Z2793,Z3860⟩⟩,⟨⟨⟨Z316,Z4048,Z316,Z316⟩,(R Z1363 u59 59),(R u43 Z2177 43),(R Z3096 u59 59)⟩,⟨(R u79 Z645 79),Z1504,Z2354,Z3489⟩,⟨(R u18 Z974 18),(R (R Z1793 u97 97) u107 107),Z2655,Z3745⟩,⟨Z1167,Z1985,Z2897,Z3885⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1398,(R u43 Z2233 43),(R Z3200 u61 61)⟩,⟨Z681,Z1535,Z2380,Z3559⟩,⟨Z1027,(R u98 Z1836 98),(R Z2696 u114 114),Z3794⟩,⟨Z1215,(R Z2033 u8 8),(R (R Z2935 u59 59) u61 61),(R (R Z3917 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1231 u72 72),Z2045,Z2947⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1404,Z2242,Z3223⟩,⟨(R u80 Z709 80),Z1541,(R u63 (R u43 Z2394 43) 63),Z3575⟩,⟨Z1043,(R u98 Z1841 98),Z2710,Z3805⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1273,Z2096,(R Z2991 u50 50)⟩,⟨⟨(R u43 Z516 43),Z4136,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1437,(R Z2297 u61 61),(R u63 Z3270 63)⟩,⟨(R u80 (R Z829 u72 72) 80),(R Z1627 u16 16),Z2499,Z3620⟩,⟨(R Z1074 u81 81),Z1894,Z2762,Z3835⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4031,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1325 82),(R u98 Z2151 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u80 Z597 80),Z4164,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1490,Z2331,Z3335⟩,⟨Z950,Z1746,(R u123 Z2629 123),Z3718⟩,⟨Z1130,(R u98 Z1937 98),(R Z2805 u114 114),Z3868⟩⟩,⟨⟨⟨Z342,Z4056,Z342,Z342⟩,Z1370,(R (R u43 Z2195 43) u59 59),(R u123 Z3106 123)⟩,⟨Z652,Z1515,Z2361,Z3498⟩,⟨(R u82 Z998 82),(R u34 Z1800 34),(R Z2671 u50 50),Z3761⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2006 u111 111),(R (R Z2907 u119 119) u128 128),(R (R Z3901 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1235,(R Z2060 u72 72),Z2958⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1412,Z2266,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1547,Z2446,Z3589⟩,⟨Z1051,Z1855,(R (R Z2726 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨Z176,Z3958,Z176,Z176⟩,(R Z1286 u81 81),(R (R Z2112 u97 97) u107 107),Z3003⟩,⟨⟨(R u43 Z532 43),Z4140,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1444,Z2307,(R u63 Z3274 63)⟩,⟨(R u82 Z910 82),(R Z1631 u16 16),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3641⟩,⟨(R u18 Z1087 18),(R Z1903 u97 97),(R Z2778 u50 50),Z3842⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1334 82),(R u98 Z2160 98),Z3085⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2336,Z3384⟩,⟨Z961,Z1765,Z2636,Z3724⟩,⟨(R Z1151 u55 55),Z1955,Z2875,Z3876⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4062,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1381,(R u43 Z2226 43),(R Z3123 u128 128)⟩,⟨(R u79 Z658 79),Z1527,Z2365,Z3536⟩,⟨(R u82 Z1009 82),(R u34 Z1811 34),Z2680,Z3765⟩,⟨Z1191,Z2011,(R Z2911 u128 128),(R (R Z3908 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1247,Z2064,Z2968⟩,⟨⟨(R Z483 u2 2),Z4124,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1423,(R Z2270 u107 107),(R u63 Z3236 63)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u63 Z1560 63),(R Z2459 u16 16),Z3596⟩,⟨Z1058,Z1872,Z2745,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4018,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u18 Z1293 18),(R u34 Z2119 34),(R Z3013 u114 114)⟩,⟨⟨(R u79 Z544 79),Z4156,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1464,(R (R Z2323 u111 111) u125 125),Z3321⟩,⟨Z926,(R u80 Z1646 80),Z2597,Z3680⟩,⟨(R u82 Z1103 82),(R u34 Z1910 34),Z2783,Z3854⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4044,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,Z1343,(R u43 Z2171 43),(R Z3092 u59 59)⟩,⟨Z637,Z1501,Z2343,Z3456⟩,⟨(R Z967 u81 81),Z1779,Z2652,Z3738⟩,⟨Z1156,(R Z1982 u55 55),(R Z2882 u55 55),Z3882⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1388 u95 95),(R u43 Z2230 43),Z3196⟩,⟨Z664,Z1532,Z2374,Z3543⟩,⟨Z1021,(R u98 Z1827 98),Z2692,Z3787⟩,⟨Z1210,Z2019,Z2932,(R (R Z3914 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1260 u17 17),(R u43 Z2076 43),Z2977⟩,⟨⟨(R Z506 u66 66),Z4130,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1428,(R Z2274 u107 107),(R u63 Z3266 63)⟩,⟨(R u80 (R u79 Z813 79) 80),(R u63 Z1571 63),(R u80 Z2476 80),Z3616⟩,⟨Z1069,Z1881,(R (R Z2750 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4025,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1303 18),(R u34 Z2132 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z562 u107 107),Z4160,(R Z562 u107 107),(R Z562 u107 107)⟩,(R Z1473 u61 61),(R Z2327 u125 125),Z3327⟩,⟨Z937,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3686⟩,⟨(R u82 Z1114 82),(R u34 Z1918 34),Z2794,Z3861⟩⟩,⟨⟨⟨Z319,Z4049,Z319,Z319⟩,(R Z1364 u59 59),(R u43 Z2179 43),(R u123 Z3099 123)⟩,⟨(R u79 Z646 79),Z1507,Z2356,Z3491⟩,⟨(R u18 Z981 18),(R (R Z1794 u97 97) u107 107),Z2656,Z3756⟩,⟨(R Z1176 u95 95),Z1988,Z2898,Z3886⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4075,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1399,Z2235,(R Z3201 u61 61)⟩,⟨(R Z694 u16 16),Z1536,Z2381,Z3560⟩,⟨Z1032,(R u98 Z1837 98),(R Z2697 u114 114),Z3799⟩,⟨Z1217,Z2039,(R (R Z2938 u59 59) u61 61),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3928,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1232 u72 72),Z2051,(R u123 Z2952 123)⟩,⟨⟨(R u65 Z443 65),Z4105,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1406,Z2261,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u80 Z713 80),Z1542,(R u63 Z2396 63),Z3577⟩,⟨(R Z1044 u17 17),Z1850,(R (R Z2721 u55 55) u61 61),Z3806⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1274,Z2097,Z2992⟩,⟨⟨(R u43 Z521 43),Z4137,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1438,(R Z2299 u61 61),(R u63 Z3271 63)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1628,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3632⟩,⟨Z1076,Z1898,Z2767,Z3837⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1329 82),(R u98 Z2154 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u80 Z598 80),Z4165,(R u80 Z598 80),(R u80 Z598 80)⟩,(R Z1494 u95 95),Z2332,Z3337⟩,⟨Z951,(R u43 Z1751 43),Z2630,Z3719⟩,⟨Z1132,(R u98 Z1942 98),Z2859,Z3873⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4059,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u123 Z1371 123),(R (R u43 Z2196 43) u59 59),(R u123 Z3107 123)⟩,⟨Z654,Z1516,Z2362,Z3517⟩,⟨(R u82 Z1000 82),(R u34 Z1801 34),(R Z2673 u50 50),Z3762⟩,⟨Z1182,(R (R Z2008 u111 111) u119 119),(R Z2908 u119 119),(R (R Z3902 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3935,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1239,(R Z2061 u72 72),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1413,Z2267,(R Z3228 u125 125)⟩,⟨(R u80 (R u79 Z755 79) 80),Z1551,Z2456,Z3591⟩,⟨Z1052,Z1866,Z2732,Z3813⟩⟩,⟨⟨⟨Z187,Z3959,Z187,Z187⟩,(R Z1287 u81 81),(R (R Z2114 u97 97) u107 107),Z3004⟩,⟨⟨(R Z533 u15 15),Z4153,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1446,Z2309,Z3317⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1632 u16 16),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3642⟩,⟨(R u18 Z1088 18),(R Z1904 u97 97),(R Z2779 u50 50),Z3847⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4038,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1337,(R u98 Z2161 98),Z3086⟩,⟨Z625,(R Z1498 u125 125),Z2337,Z3417⟩,⟨Z962,(R u43 Z1766 43),(R u123 Z2640 123),Z3733⟩,⟨(R Z1153 u55 55),Z1958,Z2878,Z3879⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4063,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u123 Z1382 123),(R u43 Z2227 43),Z3177⟩,⟨(R u79 Z659 79),Z1528,Z2367,Z3538⟩,⟨(R u82 Z1010 82),(R u34 Z1813 34),Z2681,Z3774⟩,⟨Z1197,Z2013,Z2912,(R (R Z3909 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1248,(R u43 Z2065 43),Z2969⟩,⟨⟨Z488,Z4127,Z488,Z488⟩,Z1425,(R Z2271 u107 107),(R u63 Z3246 63)⟩,⟨(R u80 (R u79 Z807 79) 80),(R u63 Z1562 63),(R Z2460 u16 16),Z3613⟩,⟨Z1063,(R Z1875 u33 33),(R (R Z2747 u119 119) u125 125),Z3826⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4019,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,(R u18 Z1297 18),(R u34 Z2122 34),(R Z3015 u114 114)⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,(R Z1469 u61 61),(R Z2324 u111 111),Z3323⟩,⟨Z934,(R u80 Z1649 80),Z2598,Z3682⟩,⟨(R u82 Z1107 82),(R u34 Z1911 34),Z2787,Z3858⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4045,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,Z1344,(R u43 Z2172 43),(R Z3093 u59 59)⟩,⟨Z638,Z1502,Z2345,Z3458⟩,⟨(R Z969 u81 81),Z1782,Z2653,Z3739⟩,⟨Z1158,(R Z1983 u55 55),(R Z2883 u55 55),Z3883⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4070,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1394,(R u43 Z2231 43),(R Z3198 u61 61)⟩,⟨Z669,Z1533,Z2375,Z3546⟩,⟨Z1023,(R u98 Z1828 98),(R Z2694 u114 114),Z3789⟩,⟨Z1212,Z2025,(R (R Z2933 u59 59) u61 61),(R (R Z3915 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1262,(R u43 Z2077 43),Z2978⟩,⟨⟨(R Z507 u66 66),Z4131,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1432,Z2276,(R u63 Z3267 63)⟩,⟨(R u80 Z815 80),Z1606,(R u80 Z2479 80),Z3617⟩,⟨(R Z1070 u81 81),Z1886,(R (R Z2752 u119 119) u125 125),Z3830⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4028,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1316 82),(R u34 Z2134 34),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z573,Z4161,Z573,Z573⟩,Z1478,(R (R Z2328 u111 111) u125 125),Z3328⟩,⟨(R Z940 u17 17),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3691⟩,⟨(R u82 Z1115 82),(R u34 Z1922 34),Z2799,Z3863⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u15 15),Z4050,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,(R Z1366 u59 59),(R u43 Z2183 43),(R u123 Z3100 123)⟩,⟨(R u79 Z647 79),Z1510,Z2357,Z3493⟩,⟨(R u18 Z983 18),(R (R Z1796 u97 97) u107 107),Z2664,Z3758⟩,⟨(R (R Z1177 u95 95) u119 119),Z1991,Z2901,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1400,Z2236,Z3220⟩,⟨(R Z695 u16 16),Z1538,(R u63 Z2385 63),Z3561⟩,⟨Z1037,(R u98 Z1838 98),(R Z2699 u114 114),Z3800⟩,⟨Z1223,Z2040,(R u123 Z2940 123),Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
