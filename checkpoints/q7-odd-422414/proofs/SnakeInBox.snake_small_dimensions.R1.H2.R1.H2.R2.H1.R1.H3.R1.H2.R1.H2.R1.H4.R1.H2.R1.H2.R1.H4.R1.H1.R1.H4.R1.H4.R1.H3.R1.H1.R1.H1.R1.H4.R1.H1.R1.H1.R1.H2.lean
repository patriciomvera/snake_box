import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2571455 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 101167352037526) (lf 127558852821158) (lf 133055537627226)) (node (lf 14429905047) (lf 614467) (lf 68727262249052) (lf 14429905047)) (node (lf 53328528777241) (lf 113813011087502) (lf 126454038577176) (lf 53328528777241)) (node (lf 12685025453) (lf 123709622509769) (lf 15369420854) (lf 12685025453))) (node (node (lf 13490135177) (lf 136901614297257) (lf 129207784521898) (lf 16644874360)) (node (lf 7969822190145161576584) (lf 14430052551) (lf 3309861) (lf 7969822190145161576584)) (node (lf 1008911880453030032) (lf 1008921229322191048) (lf 126454307012636) (lf 1008911880453030032)) (node (lf 96768768655502) (lf 50033282596890) (lf 128655343566906) (lf 96768768655502))) (node (node (lf 13892722831) (lf 103366643826842) (lf 7584194641) (lf 16644014200)) (node (lf 14631256219) (lf 8560262142083443769480) (lf 3211631) (lf 14631256219)) (node (lf 12282306727) (lf 16443416787) (lf 15704342558) (lf 12282306727)) (node (lf 106114751733905) (lf 123709890978005) (lf 13825065027) (lf 106114751733905))) (node (node (lf 10182981059645553156114) (lf 103916399599773) (lf 68727597867093) (lf 10182981059645553156114)) (node (lf 17594266632214) (lf 15906513101) (lf 9664593936) (lf 17594266632214)) (node (lf 8560118009301034123400) (lf 118761685926086) (lf 123156980039726) (lf 8560118009301034123400)) (node (lf 16443154611) (lf 15101272273) (lf 133054732320846) (lf 16443154611)))) (node (node (node (lf 1630345) (lf 35737953558569) (lf 66528037642343) (lf 126458870415456)) (node (lf 84122774184073) (lf 1679561) (lf 2040001) (lf 84122774184073)) (node (lf 35736342700049) (lf 62128917192783) (lf 136349643374616) (lf 35736342700049)) (node (lf 15906349229) (lf 119311441666201) (lf 133053121708086) (lf 15906349229))) (node (node (lf 95118293082253) (lf 136902151184537) (lf 130307430383788) (lf 133056342933606)) (node (lf 50029859676187) (lf 15503843527) (lf 3211569) (lf 50029859676187)) (node (lf 1417385) (lf 1728595) (lf 136349911810076) (lf 1417385)) (node (lf 62126769446959) (lf 120960977617098) (lf 12483264570) (lf 62126769446959))) (node (node (lf 114908697059465) (lf 35738222026805) (lf 63779392733266) (lf 114908697059465)) (node (lf 103914386186381) (lf 129206509478091) (lf 83572547584016) (lf 103914386186381)) (node (lf 15503581351) (lf 14564368533) (lf 1015838) (lf 15503581351)) (node (lf 1466419) (lf 121510733389981) (lf 15435874371) (lf 1466419))) (node (node (lf 116560313385109) (lf 851282596235411612) (lf 1117027413064843444) (lf 116560313385109)) (node (lf 1318945) (lf 15906480269) (lf 85772107743256) (lf 1318945)) (node (lf 102816082665643) (lf 1777753) (lf 128654538260526) (lf 102816082665643)) (node (lf 12685058197) (lf 106993846205060452603936802) (lf 123159664394326) (lf 12685058197)))) (node (node (node (lf 1368215) (lf 66524816023577) (lf 1049465172316979368) (lf 136354475212896)) (node (lf 101715094446217) (lf 1876173) (lf 3187075) (lf 101715094446217)) (node (lf 88521223381137) (lf 62128917192721) (lf 100066027552796) (lf 88521223381137)) (node (lf 3288719399) (lf 123709622395033) (lf 12482797626) (lf 3288719399))) (node (node (lf 112161730035853) (lf 1531963) (lf 925743) (lf 133056611369066)) (node (lf 32437673615371) (lf 14027399367) (lf 3342661) (lf 32437673615371)) (node (lf 1876141) (lf 133605361361107) (lf 12482723870) (lf 1876141)) (node (lf 62126769446929) (lf 1810525) (lf 123158187999296) (lf 62126769446929))) (node (node (lf 114910844559497) (lf 68723570860061) (lf 133605898215603) (lf 114910844559497)) (node (lf 121506572181645) (lf 128657491853515) (lf 100065222246416) (lf 121506572181645)) (node (lf 12416524455) (lf 1761367) (lf 917539) (lf 12416524455)) (node (lf 133603213615283) (lf 995415378645057692) (lf 1015875) (lf 133603213615283))) (node (node (lf 47830836387863) (lf 35738154827808) (lf 66528238829624) (lf 47830836387863)) (node (lf 53328528793629) (lf 5436465223) (lf 102264782405656) (lf 53328528793629)) (node (lf 102266259734699) (lf 53332287348761) (lf 11677958190) (lf 102266259734699)) (node (lf 30790016974870) (lf 133056612303075) (lf 133055269191766) (lf 30790016974870)))) (node (node (node (lf 10268844169) (lf 106115288719529) (lf 129207851638955) (lf 15705350250)) (node (lf 6789122479188201341064) (lf 118211393167559) (lf 3350935) (lf 6789122479188201341064)) (node (lf 123705863938193) (lf 114912858284177) (lf 117658213859356) (lf 123705863938193)) (node (lf 97318524510351) (lf 1794139) (lf 123157785346106) (lf 97318524510351))) (node (node (lf 43432789811215) (lf 32438948806682) (lf 843855) (lf 16643981424)) (node (lf 50031738707979) (lf 15638077641) (lf 3244363) (lf 50031738707979)) (node (lf 10847144907794660253730) (lf 133055538430163) (lf 14630469662) (lf 10847144907794660253730)) (node (lf 106114751783081) (lf 68725718605853) (lf 12885819456) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 106115557187765) (lf 133605831098546) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 119856431841296) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 47834259308566) (lf 11677491246) (lf 15637815465)) (node (lf 133053390684339) (lf 53332488618016) (lf 13825253454) (lf 133053390684339))) (node (node (lf 47832447049751) (lf 12953526449) (lf 16712016089) (lf 47832447049751)) (node (lf 35736342749201) (lf 114363102478534) (lf 117657945423896) (lf 35736342749201)) (node (lf 11879686315) (lf 66526963769369) (lf 113261912113206) (lf 11879686315)) (node (lf 100617327796375) (lf 1941733) (lf 15369715802) (lf 100617327796375))))) (node (node (node (node (lf 1171593) (lf 100617260679318) (lf 127558852591782) (lf 136354072559706)) (node (lf 117659959230615) (lf 680003) (lf 68727262117948) (lf 117659959230615)) (node (lf 35736342732817) (lf 1712209) (lf 128653061865496) (lf 35736342732817)) (node (lf 11879686285) (lf 136904298930391) (lf 126456051843126) (lf 11879686285))) (node (node (lf 92919001391241) (lf 136901614297241) (lf 130307900154029) (lf 1876092)) (node (lf 7969822190145161560200) (lf 15503794375) (lf 3326245) (lf 7969822190145161560200)) (node (lf 319523) (lf 1008921229322190992) (lf 128653330300956) (lf 319523)) (node (lf 96218677297294) (lf 121510733439179) (lf 12483166266) (lf 96218677297294))) (node (node (lf 113811198713999) (lf 103366643761306) (lf 7584194609) (lf 113811198713999)) (node (lf 103914654638235) (lf 1663051) (lf 3252619) (lf 103914654638235)) (node (lf 127005875314855) (lf 14295916693) (lf 917534) (lf 127005875314855)) (node (lf 864788446912544936) (lf 123709890977997) (lf 14362001475) (lf 864788446912544936))) (node (node (lf 99516339658901) (lf 106115557138589) (lf 68727597867061) (lf 99516339658901)) (node (lf 17594266632206) (lf 14027432077) (lf 133050571571216) (lf 17594266632206)) (node (lf 1400875) (lf 118761685926038) (lf 11677769774) (lf 1400875)) (node (lf 12685090997) (lf 15101206689) (lf 136353267253326) (lf 12685090997)))) (node (node (node (lf 1237135) (lf 35737953558553) (lf 136904835915977) (lf 128657893703776)) (node (lf 101715094462613) (lf 1745097) (lf 1843393) (lf 101715094462613)) (node (lf 53328528744465) (lf 53331750412305) (lf 10201563160) (lf 53328528744465)) (node (lf 15906218125) (lf 136903762043033) (lf 136351656640566) (lf 15906218125))) (node (node (lf 112710479126669) (lf 136901614182553) (lf 925803) (lf 136354877866086)) (node (lf 50031738724379) (lf 15503909063) (lf 3350935) (lf 50031738724379)) (node (lf 1482921) (lf 63228026216531) (lf 10469998620) (lf 1482921)) (node (lf 62125695688721) (lf 120960977617050) (lf 113262583201856) (lf 62125695688721))) (node (node (lf 97316510998665) (lf 35738222026797) (lf 63779392733234) (lf 97316510998665)) (node (lf 121508719730843) (lf 129207314784459) (lf 85771570872336) (lf 121508719730843)) (node (lf 15503646887) (lf 16443482325) (lf 13825064995) (lf 15503646887)) (node (lf 63225878470707) (lf 123709890928797) (lf 15704342595) (lf 63225878470707))) (node (node (lf 116560313417877) (lf 1581121) (lf 2039929) (lf 116560313417877)) (node (lf 18144022470681) (lf 8707854109071898132620) (lf 10200793112) (lf 18144022470681)) (node (lf 129204361732267) (lf 53332287348821) (lf 11677859886) (lf 129204361732267)) (node (lf 16443154581) (lf 133606435250403) (lf 126458199326806) (lf 16443154581)))) (node (node (node (lf 1630359) (lf 106115288719541) (lf 1117020815994978472) (lf 15033401440)) (node (lf 119307280490633) (lf 125358554317000) (lf 3195139) (lf 119307280490633)) (node (lf 106113677893785) (lf 123709085573325) (lf 102265050841116) (lf 106113677893785)) (node (lf 3288719375) (lf 136903761928345) (lf 113262180548666) (lf 3288719375))) (node (node (lf 1171471) (lf 32989308665898) (lf 876647) (lf 136355146301546)) (node (lf 50029859659787) (lf 14564270279) (lf 3211591) (lf 50029859659787)) (node (lf 125356406571176) (lf 133605361377491) (lf 12885426206) (lf 125356406571176)) (node (lf 91882494582086001678942224) (lf 53332555817037) (lf 15369502784) (lf 91882494582086001678942224))) (node (node (lf 114910844690577) (lf 68723839311925) (lf 134156727894226) (lf 114910844690577)) (node (lf 121508719730837) (lf 128657491869899) (lf 102264245534736) (lf 121508719730837)) (node (lf 15637749927) (lf 48384350765126) (lf 100067235512366) (lf 15637749927)) (node (lf 133603213631667) (lf 1843297) (lf 117661569302606) (lf 133603213631667))) (node (node (lf 47832447000599) (lf 35737886392352) (lf 66527433523256) (lf 47832447000599)) (node (lf 18144022437905) (lf 5436465167) (lf 105563317338136) (lf 18144022437905)) (node (lf 128654538801323) (lf 66526426882073) (lf 102266795671606) (lf 128654538801323)) (node (lf 30790016876566) (lf 827491) (lf 136353804124246) (lf 30790016876566)))) (node (node (node (lf 11342585993) (lf 106115288719513) (lf 129758144512202) (lf 917605)) (node (lf 7969714099905612644488) (lf 127007486189767) (lf 3178773) (lf 7969714099905612644488)) (node (lf 123708011454621) (lf 123709085573265) (lf 119857237147676) (lf 123708011454621)) (node (lf 97318524477583) (lf 50583642456138) (lf 12483076154) (lf 97318524477583))) (node (node (lf 25840603750411) (lf 103916399648923) (lf 843823) (lf 1015920)) (node (lf 120409073885339) (lf 15638143177) (lf 3342667) (lf 120409073885339)) (node (lf 100617059377319) (lf 133055538446547) (lf 15033171998) (lf 100617059377319)) (node (lf 97318524493969) (lf 68725987057749) (lf 133053792796736) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 106115557187757) (lf 2007157) (lf 7674638256168252850316)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 123154966773776) (lf 8117414157133615939732)) (node (lf 12416524425) (lf 119311441748119) (lf 113261375242286) (lf 12416524425)) (node (lf 12416622771) (lf 53332220182560) (lf 126457662455886) (lf 12416622771))) (node (node (lf 12282175639) (lf 12953526433) (lf 16712016057) (lf 12282175639)) (node (lf 53328528793617) (lf 936862535504150670) (lf 119856968712216) (lf 53328528793617)) (node (lf 12684992683) (lf 123709622509781) (lf 117659958689846) (lf 12684992683)) (node (lf 101167352135846) (lf 2007269) (lf 126458467762266) (lf 101167352135846))))) (node (node (node (node (lf 1237129) (lf 1515577) (lf 127008761233574) (lf 14630748250)) (node (lf 1253401) (lf 811075) (lf 68726725247036) (lf 1253401)) (node (lf 53328528777233) (lf 53331750412365) (lf 10201464856) (lf 53328528777233)) (node (lf 15906250925) (lf 123709622509721) (lf 128655075131446) (lf 15906250925))) (node (node (lf 110511187435657) (lf 106115288703129) (lf 130307833233612) (lf 128658296356966)) (node (lf 1269787) (lf 127008023109831) (lf 3211559) (lf 1269787)) (node (lf 811043) (lf 1008921229322158224) (lf 10469900316) (lf 811043)) (node (lf 1450033) (lf 121510733439131) (lf 133053390143546) (lf 1450033))) (node (node (lf 13892968591) (lf 102816283967642) (lf 7583965233) (lf 13892968591)) (node (lf 86322065875085) (lf 99740291179273090748661770) (lf 3187075) (lf 86322065875085)) (node (lf 12282355879) (lf 14832836821) (lf 16241279006) (lf 12282355879)) (node (lf 797232803100295312) (lf 123709890977949) (lf 14630469699) (lf 797232803100295312))) (node (node (lf 117108525703317) (lf 106115557073053) (lf 136905641320661) (lf 117108525703317)) (node (lf 17594266599438) (lf 15906611405) (lf 136349106503696) (lf 17594266599438)) (node (lf 32438747504683) (lf 118761685827734) (lf 15369355310) (lf 32438747504683)) (node (lf 12416622741) (lf 1013430876934635680) (lf 13825441870) (lf 12416622741)))) (node (node (node (lf 1368207) (lf 66524816023607) (lf 136904835915945) (lf 15033303136)) (node (lf 119307280507017) (lf 1876169) (lf 16644833472) (lf 119307280507017)) (node (lf 53330676293657) (lf 62128917192781) (lf 10469228572) (lf 53330676293657)) (node (lf 1433647) (lf 123709622493337) (lf 12214829110) (lf 1433647))) (node (node (lf 112711552966797) (lf 9150449853405433594024) (lf 925799) (lf 15436054630)) (node (lf 32437673615379) (lf 1646665) (lf 3178821) (lf 32437673615379)) (node (lf 1876137) (lf 120410953392339) (lf 11677319198) (lf 1876137)) (node (lf 62126769446957) (lf 120960977551514) (lf 117660629778496) (lf 62126769446957))) (node (node (lf 114908697043081) (lf 35738222026781) (lf 63779392602162) (lf 114908697043081)) (node (lf 103914654638221) (lf 129207314800843) (lf 9663922192) (lf 103914654638221)) (node (lf 3825541159) (lf 14832803989) (lf 14630469667) (lf 3825541159)) (node (lf 102816619602099) (lf 123709890863261) (lf 917571) (lf 102816619602099))) (node (node (lf 1237015) (lf 35738154893360) (lf 66528238960728) (lf 1237015)) (node (lf 18144022470673) (lf 1695823) (lf 95667712540696) (lf 18144022470673)) (node (lf 129205167038635) (lf 53332287348809) (lf 133052584837166) (lf 129205167038635)) (node (lf 1499191) (lf 128658297356515) (lf 128657222615126) (lf 1499191)))) (node (node (node (lf 1630375) (lf 101717107974297) (lf 1925227) (lf 15436914790)) (node (lf 119309428007061) (lf 1630279) (lf 3293443) (lf 119309428007061)) (node (lf 123705863938201) (lf 114912858316945) (lf 105563585773596) (lf 123705863938201)) (node (lf 3154436111) (lf 9150593986187843240136) (lf 117660227125306) (lf 3154436111))) (node (node (lf 17043571204107) (lf 32989308665882) (lf 876623) (lf 15704490090)) (node (lf 50031738740763) (lf 15638012103) (lf 3162443) (lf 50031738740763)) (node (lf 1368103) (lf 119861130461395) (lf 13825064990) (lf 1368103)) (node (lf 106114751783085) (lf 68725987057755) (lf 126456722931776) (lf 106114751783085))) (node (node (lf 6493974569610265067656) (lf 68723839311917) (lf 134156727894194) (lf 6493974569610265067656)) (node (lf 121508719730829) (lf 5436448843) (lf 105562780467216) (lf 121508719730829)) (node (lf 12416589993) (lf 48384350765078) (lf 102266258800686) (lf 12416589993)) (node (lf 102266796671155) (lf 53332488683600) (lf 119860592590926) (lf 102266796671155))) (node (node (lf 30238650327059) (lf 12953559225) (lf 16712114361) (lf 30238650327059)) (node (lf 35736342749209) (lf 5302181903) (lf 10201096216) (lf 35736342749209)) (node (lf 128655344107691) (lf 66526963769429) (lf 105565330604086) (lf 128655344107691)) (node (lf 30239925518358) (lf 1876195) (lf 123159932829786) (lf 30239925518358)))) (node (node (node (lf 13490069641) (lf 136902151184567) (lf 129758144512170) (lf 1876080)) (node (lf 7969822190145161576596) (lf 13893181639) (lf 3178789) (lf 7969822190145161576596)) (node (lf 106113677861009) (lf 123709085556881) (lf 123155772080156) (lf 106113677861009)) (node (lf 96768768688294) (lf 50583642456090) (lf 15369453626) (lf 96768768688294))) (node (node (lf 43433863667727) (lf 102816351084699) (lf 647215) (lf 136355683172466)) (node (lf 12483526811) (lf 14564270217) (lf 3318163) (lf 12483526811)) (node (lf 11745435815) (lf 14564368595) (lf 1875998) (lf 11745435815)) (node (lf 106114751783057) (lf 68725987057741) (lf 136352327729216) (lf 106114751783057))) (node (node (lf 7674638256168252850312) (lf 106115557187741) (lf 68727597867123) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 13758980237) (lf 126453501706256) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 119311441649815) (lf 117659421818926) (lf 15637881001)) (node (lf 12685058227) (lf 15101305049) (lf 128656685744206) (lf 12685058227))) (node (node (lf 14429659287) (lf 869298094524989600) (lf 136904835801273) (lf 14429659287)) (node (lf 53330676293663) (lf 114363102478478) (lf 123155503644696) (lf 53330676293663)) (node (lf 11611234445) (lf 136903762043093) (lf 119858981978166) (lf 11611234445)) (node (lf 101167352135830) (lf 1892455) (lf 128657491050586) (lf 101167352135830))))) (node (node (node (node (lf 1368201) (lf 35737953558581) (lf 1908841) (lf 15369764960)) (node (lf 3246879176145877778452) (lf 11953940565911115726914) (lf 2040033) (lf 3246879176145877778452)) (node (lf 53330676293661) (lf 53331750412361) (lf 133051108442136) (lf 53330676293661)) (node (lf 12684992653) (lf 136903762043081) (lf 12214730806) (lf 12684992653))) (node (node (lf 5033385995) (lf 106115288604825) (lf 130307833233580) (lf 15435956326)) (node (lf 32437673631771) (lf 14430101703) (lf 3309863) (lf 32437673631771)) (node (lf 10773348927599370633250) (lf 1008921229187940496) (lf 133051376877596) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 120410684874907) (lf 136351925076026) (lf 35737416622097))) (node (node (lf 97316511015049) (lf 1548349) (lf 1990771) (lf 97316511015049)) (node (lf 103914386186389) (lf 120410416455883) (lf 3219847) (lf 103914386186389)) (node (lf 127005875364007) (lf 16443449557) (lf 16643981342) (lf 127005875364007)) (node (lf 864788446778294416) (lf 121510733455517) (lf 15033172035) (lf 864788446778294416))) (node (node (lf 117110136316053) (lf 864795044787683500) (lf 136905641320629) (lf 117110136316053)) (node (lf 17044175241230) (lf 14832738445) (lf 9664692240) (lf 17044175241230)) (node (lf 58827831894059) (lf 118211594469526) (lf 126455514972206) (lf 58827831894059)) (node (lf 16443187381) (lf 1859683) (lf 119861129461846) (lf 16443187381)))) (node (node (node (lf 1630351) (lf 66524279136281) (lf 1117020816129425608) (lf 133055940280416)) (node (lf 119309428007063) (lf 1745101) (lf 3162371) (lf 119309428007063)) (node (lf 53330676293649) (lf 62128917192777) (lf 95667980976156) (lf 53330676293649)) (node (lf 3288719403) (lf 136903762026649) (lf 105565599039546) (lf 3288719403))) (node (node (lf 112161729937549) (lf 9150449853405299277976) (lf 925775) (lf 15704391786)) (node (lf 50029859659795) (lf 5436416071) (lf 3227973) (lf 50029859659795)) (node (lf 1482925) (lf 133605092925651) (lf 12214255646) (lf 1482925)) (node (lf 62126769446953) (lf 120410617757850) (lf 119859653066816) (lf 62126769446953))) (node (node (lf 114910844559501) (lf 68723839311931) (lf 63228495937586) (lf 114910844559501)) (node (lf 103914386137229) (lf 119860593524939) (lf 95667175669776) (lf 103914386137229)) (node (lf 11879653543) (lf 9003002018649834406036) (lf 15704342563) (lf 11879653543)) (node (lf 133602945179827) (lf 1008927827197329612) (lf 16643981379) (lf 133602945179827))) (node (node (lf 30238650343447) (lf 35738154893344) (lf 66528238960696) (lf 30238650343447)) (node (lf 35736342749213) (lf 5436465227) (lf 100065759117336) (lf 35736342749213)) (node (lf 129205167055019) (lf 66526963769431) (lf 136351119769646) (lf 129205167055019)) (node (lf 30790016974886) (lf 133056343867619) (lf 14362214486) (lf 30790016974886)))) (node (node (node (lf 891803995751956616) (lf 136901614297269) (lf 130307900137643) (lf 15704342629)) (node (lf 119309428007049) (lf 12027736546106405347394) (lf 3326211) (lf 119309428007049)) (node (lf 106113677893777) (lf 123709085573321) (lf 113260167282716) (lf 106113677893777)) (node (lf 97318524510375) (lf 9150593986187708924056) (lf 119859250413626) (lf 97318524510375))) (node (node (lf 25840603766799) (lf 32989308600346) (lf 876591) (lf 16241279088)) (node (lf 50031738707987) (lf 14564335817) (lf 3195211) (lf 50031738707987)) (node (lf 56628540203047) (lf 133055269994707) (lf 14362001438) (lf 56628540203047)) (node (lf 97318524526737) (lf 53332555816989) (lf 128655746220096) (lf 97318524526737))) (node (node (lf 7674566190327676371080) (lf 68723839311901) (lf 134156727763122) (lf 7674566190327676371080)) (node (lf 6936696433977169445004) (lf 14027432139) (lf 113259361976336) (lf 6936696433977169445004)) (node (lf 11879653513) (lf 48384350666774) (lf 105564793733166) (lf 11879653513)) (node (lf 133053122248883) (lf 53332488683552) (lf 123159127523406) (lf 133053122248883))) (node (node (lf 47830836371475) (lf 12953559217) (lf 136905641238745) (lf 47830836371475)) (node (lf 53328528793625) (lf 114912858300615) (lf 113259898847256) (lf 53328528793625)) (node (lf 1417261) (lf 66526963769417) (lf 12214362166) (lf 1417261)) (node (lf 101717107957911) (lf 1908965) (lf 14630559834) (lf 101717107957911)))) (node (node (node (lf 11342651529) (lf 101717107875993) (lf 129758144315562) (lf 16242221170)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 3195173) (lf 7969822186296669536392)) (node (lf 123705863905425) (lf 123709085524113) (lf 15369207836) (lf 123705863905425)) (node (lf 96768768688270) (lf 50583642390554) (lf 126456320278586) (lf 96768768688270))) (node (node (lf 11745239183) (lf 103366643826858) (lf 13503521123394619293742) (lf 16241361010)) (node (lf 14631010459) (lf 15638012041) (lf 3228003) (lf 14631010459)) (node (lf 127005338443943) (lf 14832804051) (lf 15435874334) (lf 127005338443943)) (node (lf 106114751766673) (lf 68725987057693) (lf 12885917760) (lf 106114751766673))) (node (node (lf 7674638256168252833928) (lf 103916399665309) (lf 68727329415253) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 128652524994576) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 118211661586583) (lf 119858445107246) (lf 15637749897)) (node (lf 12148170901) (lf 15101305041) (lf 13825343566) (lf 12148170901))) (node (node (lf 118209782161559) (lf 581699) (lf 1121530463204868280) (lf 118209782161559)) (node (lf 35736342732825) (lf 114363102445710) (lf 15369175064) (lf 35736342732825)) (node (lf 15906218155) (lf 119311441764505) (lf 123157516910646) (lf 15906218155)) (node (lf 828762948696850582) (lf 127558852821190) (lf 14630649946) (lf 828762948696850582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x155a321c33306c1 0x13520d5c1ab0362 0x6ae0d584cf0352 0x1916216842f0bb5) (w 0x10c42b3804309b9 0xadc1494647885a 0x192e03e83648c93 0x193631384310acd)) (q (w 0x1934216843b0ad5 0x193e0d382728c9b 0x1412328c0b501c1 0x194e31c860d06f2) (w 0x10c32ac31505f9 0x196615b83968caf 0xd9232dc3eb07fd 0x197e17f865d8016))) (q (q (w 0x11b2330c3890525 0x84413946638812 0x199e00682fe8ccb 0xea2334c00b0601) (w 0x54c209466b859a 0x19be19983a88cdb 0xbfc338c2d70c91 0xc5418c82928ce7)) (q (w 0x19de14a83528ceb 0x51433cc16f0345 0x19f618183da8cf7 0x194233fc1a904e5) (w 0x1a0e07e868180f2 0x14c2342c24d0a49 0xbfa343c52d02de 0x101c23646898632)))) (q (q (q (w 0x10ac219862688db 0x1a3605a80e28d17 0x7ea339c6730601 0x1a3e0a1840302ba) (w 0x1a4607e80f909b5 0xbfa349c1490805 0x79c23446958636 0x1a6603780e48d2f)) (q (w 0x76c0ea469b81ee 0x1a7e127826e8d3b 0xcf433846a181fa 0x1a8e0a384008ce3) (w 0x262352c2250265 0xc5c14946a7843e 0x1aae15282f88d53 0x1a92354c3c30d51))) (q (q (w 0xdfc33046a5844e 0x1ab618982928cc3 0x80a357c1c90469 0xdbc2c546b1828e) (w 0x1842359c57f0af6 0x1ad62bf85b1041a 0xa1a35bc1b50265 0x188c09944ad895a)) (q (w 0x150c21785348c47 0x1aee21785aa8d73 0x126425146bd8b72 0xfec22a4499824e) (w 0x1afe0b7841e8947 0x1aa360c3eb0839 0x34e0f4834d01a6 0x1b0e2a1842b0a81))))) (q (q (q (q (w 0x68a362c1470805 0x10e429a46c7828e 0x10d42a046c98a7e 0x93429546cb8a6a) (w 0x95c2b8424d849e 0xf2406c46cd8a1e 0xfd41fd84528d9f 0x10cc216862e8da3)) (q (w 0x9640e6823e8da7 0xadc16b83268dab 0x15aa36bc2ff0602 0x15a236cc62f086e) (w 0x1b6636c84310856 0x1b6e2ae836f0add 0x1b762b084370c15 0x147430983b90be9))) (q (q (w 0xfe417084288dbf 0xa2c14783268dc3 0x1b9622e84708dc7 0x9ba373c2a905fd) (w 0x72c11a46e984ae 0x4a4097822c8dd7 0x1bbe1bc84708ddb 0x902378c15d0581)) (q (w 0x151a379c1db03c6 0x120a37ac54908ba 0x123c00046f784a2 0x83c377448f8922) (w 0x1bbe00982fe8923 0x7ca37cc45d0899 0x5e40ba46fb841e 0x1bfe09a81f28dfb)))) (q (q (q (w 0x1c06105820d0a11 0x1c0e2a9820d0aad 0xfba382c20f08e1 0xb3418043ef87ea) (w 0x1c2600a81a08e0f 0x7ba385c16f033d 0x834299470d8396 0x1c460e5844e8e1f)) (q (w 0x83c389c06f03e1 0x5ec0c0819e8e2b 0x1c660a7819e8e2f 0x15238dc329089d) (w 0x131425a471d8382 0x131622e85e4896b 0x1382354c3c10d51 0x11ca38fc56b034e))) (q (q (w 0x6a438f472186e6 0x6ac38f4723831a 0x1c961f182fe8e3f 0xc02393c20f0b79) (w 0xf0c1494729854a 0x1cb61e183a88e57 0xa4a397c01506cd 0x4bc0e34731868a)) (q (w 0x1cd61bd83648e67 0xa4a338c67106c9 0xd9a39bc37b0702 0x11742244739854e) (w 0x1cf616c83aa8e77 0xbf239fc33f0525 0xf043954741801e 0x1d160e5844c8e87)))))) (q (q (q (q (q (w 0x1ab23a3c4870b61 0x74c1014317862e 0x1d260e982448d5b 0xf6a1f6c3f507d9) (w 0xccc1b1474b8622 0x1d3e330864a8e9b 0xeac3a8c34b08a5 0xb3417c47538662)) (q (w 0x1cf639e83ae8eab 0xe723abc07101c1 0xac420147598656 0x29c3ab475b8572) (w 0x1d7e05a839e8ebb 0x1d861c8838d0525 0x3823b1c03901c5 0xcb41674765814e))) (q (q (w 0xc02d47678526 0xa941b3476980be 0x1c6638c81a28ed7 0xe823a0c74105f1) (w 0x1dbe17e876d8586 0x10c430684e10636 0xcc01b80a50656 0x26a3b8c0a501c6)) (q (w 0xf841f180650012 0xbf4180850f062e 0xe841ce82c30772 0x38401984ed00da) (w 0x15842b880e30eae 0x29419587710aca 0x125c25584ba8ee3 0x115225dc001058a)))) (q (q (q (w 0x1194209477383a6 0x1dde03983568eeb 0xd5a3bcc03901c9 0x1e4070477b80f2) (w 0x1dfe18383da8efb 0xf5a3c0c3b507ad 0x87c1004783877e 0x19c04f47858282)) (q (w 0x12c6258828680cf 0x2623c3c09d09d9 0x5420047898032 0x1dd43c6c3ff0f17) (w 0xfac22984290252 0x198c2b54775851e 0x1fe03f84ec8f1f 0xf523c8c30307b1))) (q (q (w 0x3ec1eb4793876a 0x1e5e24385608f2b 0x159a3ccc48b0aad 0x3dc296478f8f1e) (w 0x4c1b1479b87ae 0xc0c1ea479d86c2 0x1ce415386688f3f 0x1e8e11e81708f43)) (q (w 0x1dd62b287750c99 0x543d2c0130401 0x7ec00881fc8f4f 0x1eae206878c8f53) (w 0x11640f0813308d2 0x108c32683eb08a6 0x1dd62b287750526 0xe723d6c24f0465))))) (q (q (q (q (w 0x3f429647af816a 0x1ece07d852c8f63 0x47c27647b5899e 0x1ee6161839a8f6f) (w 0x10823ddc1550401 0x10a41cd817f0586 0x4c10147bd851e 0xa4c21181328f7f)) (q (w 0x10023e0c34108ce 0x1eac3e047c38286 0x19341f587750aca 0x1aac217855a8f57) (w 0xa4c19a82db05c2 0x1ef43ba864d0aca 0xca42b28399076a 0x15ac32683eb0eea))) (q (q (w 0x10843d183ac8f7b 0xa4c16d82e50846 0x157c3d1c3eb0662 0xfac3d587bd08aa) (w 0x15943ba85710c9a 0x12bc14347978f2e 0x4a4209878c850f 0x1eae1548404895f)) (q (w 0x19b61ff866d0809 0xe661cc83350ee9 0xe623dec0b5046d 0x15941f5866d0556) (w 0x10a21ccc7970c9a 0xfac1cc828f095e 0xe663cb864d0aca 0x11a409584130f15)))) (q (q (q (w 0x157c19887a308aa 0x15943cb866d0732 0xe6632683eb0eea 0x382333c6670809) (w 0x6402b477580de 0xc5c16487408f17 0xb2c39647978526 0x11640f084688e5b)) (q (w 0x3fc13747a388a6 0xed41ec47c18422 0xd3e032834e8f8b 0x1fa3e3c2cf0835) (w 0x1fe2ab87030422 0x15aa3e4c3470f39 0x1f362ad87cb885e 0x1e823e7c0f701c1))) (q (q (w 0xd143ce47a1859a 0x1f4e12e82408fa3 0xeac11e84af02e1 0x119433682a9059e) (w 0x1164229828f0696 0x121c3d1434b8aca 0xfac20d85650696 0xd2e1cc864d0d82)) (q (w 0x15bc3c686db08d9 0x11941a3845b0f3a 0xd82236c56108a6 0xfac23644af854a) (w 0x1f321a5c34b0c9a 0x15941a582930592 0xe6432683eb0836 0x11b610582728697))))))) (q (q (q (q (q (q (w 0x11a234bc3fb0d2d 0x191c32243fb87f6 0x103e1fb840e88d3 0x104a208c3f70821) (w 0xfe4214441387ee 0x10961fc84248853 0x1c7a213c3f9084d 0xa04162464784d6)) (q (w 0x4e60918138858b 0xfa214bc27f052d 0x1ec3c24125824a 0x12ee14084ba87d3) (w 0x238fc3710eed 0x125c0004495892a 0x62498000892f 0x49a249c49d024d))) (q (q (w 0x1284093449d893e 0x10fe260843e824f 0x224fc4c7096d 0x131c24e4001898e) (w 0x128626184be893b 0x1252143c4c3050d 0x12ac24b4495897a 0xfcc1428124892f)) (q (w 0xfc61fa83f0824b 0xbe21f9c0fb0ec5 0x121c33644ab852a 0xa4c19882cf0552) (w 0x12f60a581d4896f 0x19b425fc2ab0669 0x12dc14782cb090e 0xfac20d834b0aca)))) (q (q (q (w 0x9c225bc64d0732 0xcfc3a844c1849e 0x11541a084588987 0x1d4603c81f0898f) (w 0x15aa3bbc2d105f1 0x12623c2c5690856 0xaa4180425584aa 0x6ac36682708fab)) (q (w 0x12de25b86d88faf 0x199627681ab0cc9 0x8023ecc1150232 0x57420947db8296) (w 0x1f7e19484568fbb 0x1d5a3f0c21108e1 0x1e4072475781ea 0x93c05d85548fc7))) (q (q (w 0x1556374826f0a1e 0x8442aa80f50a59 0x1ba615583668aab 0x122c2ab86cd0905) (w 0x11741e585710762 0x159414985710ada 0x83c23747e5896e 0x121c3f2856e88df)) (q (w 0x2ae055839c8fcb 0x14b41b9807106a9 0x1d623f3c11509da 0x120a3acc52d0152) (w 0x11742ab83b904ae 0x9ca3f5c56f0fd3 0x36a381c5570e06 0x84412384ed00ca))))) (q (q (q (q (w 0x3e43b8827304e2 0x133c2ab83d30a5a 0x143c24583e50636 0x1f3418d81ab0fd6) (w 0x1f942b2829307ca 0x15b42b8848b0ad6 0x1d623b8c56f096e 0x1dc43f3850f0772)) (q (w 0x15b42b7832b0ae2 0x19942ab4759896e 0x10a208dc11b022a 0x1dc6210866582fe) (w 0xbdc1f787e78836 0x1e1a17bc361095e 0x155c102807f0422 0x9cc07c852c80ff))) (q (q (w 0x6ac17b834300fe 0xf943e6831b099e 0x15ac3f285650526 0x122c2ab87590aba) (w 0x143a03fc56f096e 0x1fc07487e90fb2 0x15bc24585570ae2 0x1b642b584b70ada)) (q (w 0xbde10886e480ff 0xbdc2b847598aae 0xda42b7848b0aae 0xa4c03f838d09da) (w 0x1fe25b856d0aca 0x27217bc66b0f09 0x814139478580f6 0x155c38187850f0f)))) (q (q (q (w 0x155c29680f90e07 0xf9418d81ab099e 0xa4c1a1848b0fca 0x1e161b984ed0aca) (w 0x1d6407c870309d9 0xbdc1a187850a5a 0x1f3418d84cf0356 0x155c2b585650526)) (q (w 0x12dc2b685710916 0x157c3f283e50ade 0xcb43ce42f780fe 0x1d6633586d88e07) (w 0x1b621d3c3a70e81 0x1d641d383ad059a 0xf8c3e5855b0eb3 0xa4c381855d05ee))) (q (q (w 0x1fc2af87e50aca 0x1e642aa857085ef 0xcf41c684ed0756 0xa4c03f855f05ee) (w 0x1fe2b787e50aca 0x9ca17bc3b90ded 0x3921c6c2110212 0xb343f3455580e2)) (q (w 0x1c0e052877c8def 0x46a03fc48700fd 0x37a08dc11901d2 0x3c1b3478580d2) (w 0x1f363dc841a8f33 0xe6a3ecc3e7089d 0xca43e647e58652 0xd823e6c34b07d6)))))) (q (q (q (q (q (w 0x1ec41eb43618672 0xaac32547e78aae 0x1fa61f587a28c97 0x100a3f5c3eb0835) (w 0xcc41a547ed853e 0x15a3f7c5650526 0x20437447f185ba 0xccc3ce46e98666)) (q (w 0x1fa4145834a8fe7 0xa24214434b8aca 0x1fac210839902fe 0xa8c20247f587d6) (w 0x1fde18483da8547 0x1f1a3fcc20504dd 0x1fee1f587eb05b2 0x75a3fec2ab06c9))) (q (q (w 0x1ffe122824303ba 0xd2c3f2c2c30fc9 0x1f5c2ab434b8fea 0x143c36687c08faf) (w 0x155c08187d68f83 0x1eda3ebc4cf0a1e 0x46c2ab87d70f82 0x1fd41d187e88f6f)) (q (w 0x5b412143a38aca 0x1edc1f247d784b6 0xf241e382928f6f 0x108417286649003) (w 0x76c0ec46658836 0xa4a401c2030402 0x5c21bec38706fa 0xe1e20d84210846)))) (q (q (q (w 0xa4a402c40b07fd 0x19221c9c393071e 0xea2324c34505be 0x75c11f43a9866e) (w 0x202601180a0900f 0x202e145828f00fd 0x1f32406c3eb0f19 0x3821ccc40b0732)) (q (w 0x1ec3ed47cd80da 0x203e16f82928fb7 0x115a408c1d30481 0x152409c46703a2) (w 0x74c3d448158052 0xe6c16184aa902f 0xa3c1d444ab86a6 0xffa40cc6f70cca))) (q (q (w 0xcf4335481b854a 0x1e6e3cd84ec903b 0xda43f3c4890fcd 0x5fc0b8481f8ac2) (w 0x6cc24e84a89043 0x1276153865e8367 0x12a625684b50589 0x1122256c3ef0835)) (q (w 0x494187828708be 0x12e424f84a1087e 0xe7416a8027058a 0x9e2ac85630736) (w 0x1272092c04105f9 0x156c3d885610f22 0x155c40f85610f96 0x9c1ec42878912))))) (q (q (q (q (w 0x105419587cb0f62 0xff424485570ae2 0xa1c2ae864d0db2 0x9e2b685610abe) (w 0x133a143c2cd1031 0xf64092c311024a 0x1f2c2ad82cd0f62 0x1e4424485570ad6)) (q (w 0x155c01386d90f62 0xeb2013c5610912 0x19843cd42c59002 0x156c2b286ab0592) (w 0x12aa16ac3690f96 0xa641b0430f8656 0xd1440e42998516 0x117e14d82f8887f))) (q (q (w 0x1f2c2ad82d50939 0xd9403e84ec85ab 0xc0c1ea836906f2 0x1f2c2ad82a505aa) (w 0x1934013856f0ac2 0x127e166874085ab 0xc3e3e5830f0ab5 0x1f2c2ad812507a9)) (q (w 0x19ac1d383ac824b 0x4942b543a7859a 0x15b4187855f059a 0x1e7c2ae87cb0ab6) (w 0x9c2b082d50db6 0x49622e8482804f 0x19b216ac2a50ccd 0x1b6216ac2d50572)))) (q (q (q (w 0x6bc24c4027804e 0x110424041ad835a 0xbfa0d7c45d07aa 0xf56154830f8082) (w 0xd92220c7e70ac1 0x11042b74481854e 0x126616c87308883 0x1fd2250c34b0db1)) (q (w 0x12d636c84ab859a 0x1f2c2ad84a10abe 0x1106013844108d6 0x1932250c3330f41) (w 0xb5432d44418882 0xb56152856507d6 0x157c15483990cb5 0x1f2c2ad86d90956))) (q (q (w 0x119422943998ade 0x12e614e82fe8957 0x1fba2b1c0410632 0x1042b182fd062a) (w 0xe64326465f859a 0xb5436c4399804e 0x1f2c2ad846b0db6 0x158401384410c9a)) (q (w 0xb2432a40278732 0x158c020829305ab 0xb2417c43998aca 0x11ae21985688883) (w 0x1cfa2b1c1dd03a9 0xd2c326456985b2 0x19560e4844e8697 0x157c1d8867d074d)))))))) (q (q (q (q (q (q (q (w 0x156c2b08027076a 0x1bda333c6d90f96 0x2c3fe83ef070e 0xeb405d82a70602) (w 0xda436c86db859a 0xefc28783b10cce 0x9c2b883b50abe 0x199e3e5855b0ac2)) (q (w 0xfbc37180410fa9 0xe9c16682870752 0x156c33386d90dc7 0xed42af83b10f96) (w 0x199e2b88561004e 0x100a39fc14b0f55 0x156a3cdc14b0552 0xed42af87cb096a))) (q (q (w 0x193401385610ae2 0xcf419c46678cce 0xffc15d866c8f43 0x1f9e14d88048f63) (w 0x1b6e371843f0db5 0x158436d83990f69 0xec43e5855b0db2 0x143c1da855f0cce)) (q (w 0x15840138571077e 0xed42af84b50733 0x156c2b080270ae2 0x197c23544b58f96) (w 0xe6433387b3099e 0x9c2b883b50abe 0x159c3e5855b0ac2 0xcac1aa4027896a)))) (q (q (q (w 0x11ae19586768733 0x1b621a5c34b0eed 0xacc03f84b58592 0x202c18b869505fa) (w 0x9c2b287cb0ab6 0x202c18b83e50082 0x1f2c2ad81190aca 0xa6c3264561804e)) (q (w 0x1f2c2ad86950acf 0x1f2c2ad8041004e 0x9c2b083cd00fe 0x197e3dc82f88ac3) (w 0x1aaa333c0710731 0x202c18b8737096a 0x9c2b287cb0ab6 0xbe416483f0896b))) (q (q (w 0x111c23582890cda 0x1d843f084ec88d7 0x1e3c25a855d08d6 0x156c405831706d2) (w 0x122c2ab85650f96 0x9c243856f08ba 0x202c18b865e88d7 0x15943e5855b004e)) (q (w 0xcac326829b0abe 0xf3403f82990aba 0x111c23583e50762 0x1f2c2ad880b062e) (w 0xa662af80270aca 0x15bc1c8838d09d9 0xd2a1c6c027096e 0xe341f283b10512))))) (q (q (q (q (w 0x122c2ab86470abe 0xa642b684b7099e 0x202c18b85610ae2 0x121c3e5855b0aca) (w 0x15b425b8567004e 0x9c3e5855b0532 0x15bc2b5811b0ae2 0x1d6208dc027090e)) (q (w 0x202c18b811b078a 0x15943e5855b004e 0x157c1dc84828237 0x122c2ab86cd0a1e) (w 0x121c2b7845d0236 0xfba14cc571004e 0xbe4332807f0536 0x1b641d382cd0786))) (q (q (w 0x202c18b84470532 0x15943e5855b004e 0xa661d1864c80ff 0x46c1c887c109d9) (w 0x155c03f856d096e 0x9c243856f0916 0xc5c1e887b68697 0x15943e5855b1016)) (q (w 0x1fc2b684b70512 0x122c243856f0ad6 0x46e1a5811b004e 0x202c18b8299074d) (w 0x9c08d84870aca 0x1f2c2ad807f0ada 0x72c0fa40278db2 0xaec0ac841280ff)))) (q (q (q (w 0xa6616e802e8237 0x14ba1a5c3eb0cd9 0xe141b2438d81fa 0xe9e3a5857e8747) (w 0xf6a1dcc2110b15 0x12d61b1846b86d2 0x68225bc16f0489 0xfac21044cf8022)) (q (w 0x156e0de81a089db 0x157e180831505a1 0xa9c1b2833d0ce5 0x6c413845618e72) (w 0x159e245857e8acb 0x15ae084810b0aea 0x9c22b7c37107b5 0x2c424b45718352))) (q (q (w 0x10640d14497815a 0xa4a323c149080a 0x195a32fc3cd0796 0x77412246578592) (w 0x10bc2c346778486 0x160c34985528d9b 0xacc15d8439087a 0x10dc02285528db7)) (q (w 0xbe416685850dc7 0x16041da857d0ce6 0x15e415b82b30516 0x100a3acc58d0db6) (w 0xadc17f8583001a 0xacc15d86db0af2 0x14bc3ca84d08eef 0xda42c086730086)))))) (q (q (q (q (q (w 0x1b6c2bc82b30516 0x1ddc21d85530eb2 0x196c33385888eb3 0x161c21685830a5e) (w 0x15e417c82cd0afa 0x161421585868eef 0x13bc2bd87770f1f 0x1d642bf83910702)) (q (w 0xaec15982b70db6 0x1b8c17f439186d2 0x1b6e2c284350af2 0x1b8e1a3833d08a5) (w 0xfac37184410525 0x15ec33384ee8eb3 0xda42c087370ec2 0x160c3ac8589074e))) (q (q (w 0xe441b48581085a 0x1b6c3aa857d0a5e 0x1d842bf43a78b0e 0xe9c2b580fb09de) (w 0x161a1d3c52f0b02 0x199e2a9856b8862 0xbfc1d384d10086 0x1d663668578874f)) (q (w 0x6821d3c28f074e 0x11043ac4777807e 0x160436d83a70526 0xda43c943918722) (w 0x1b6e0b78242874f 0x1b8a3cac3e10721 0xe9c2c647b387d6 0xe4418187950afe)))) (q (q (q (w 0x11421885528723 0x160421f86730b0e 0x15f21d3c6cd0af2 0xe463c783a70722) (w 0x68a1d3c33d0669 0xaa42c146cd802a 0xe461c88587085a 0x68a395c3450e55)) (q (w 0x1d6237ec1a10dfa 0xb5c16843918722 0x1ed60e8823e8f2b 0x1ede20e82db059d) (w 0x160409947b98842 0x1f2e00480568f83 0x1f8613282630f81 0x1dc63f583eb0ee1))) (q (q (w 0x1ecc3c682bb0525 0x119c22a47b387d6 0x4fc0ce446783a2 0x67c006819c8fdf) (w 0x36c0c3802e8feb 0x89c3e0418781b2 0xa6c1494805844a 0x416082850c9017)) (q (w 0x2066153804105f5 0xd92187c2a7061d 0x1bfc202481d8022 0x207e02283008dff) (w 0x203a3d0c7a106c9 0x203e1d783ad067e 0x7840ea48238562 0xbfa412c45908a6))))) (q (q (q (q (w 0x19c417f47958f2a 0x114c0f084588ce3 0x75422c41e18666 0x13020f0c33303c2) (w 0x51c10048278362 0x20ae08684fa9053 0xa9c39c833d06c9 0x1084410841a905b)) (q (w 0x20be15284049043 0x208e180882305f9 0x11b2418c29f0525 0x206c30a446d8352) (w 0x1daa419c3f507ee 0x19c615287290ce2 0xd9241ac2a50805 0x8ca41bc2bb056a))) (q (q (w 0x624214416782ce 0x3400784049073 0x103e41b840e9077 0xcda41ec75b064d) (w 0x1cc37d4337867e 0x20fe11e82028df7 0x210620e82db0841 0x1bc421c03d01c9)) (q (w 0x211e015805e908b 0x16c429980fb09a9 0x14d405385169093 0x29c292484b8b26) (w 0x90a426c5a30a86 0x20e6420841d1072 0x213e2d5803d0a65 0x214627181bd0b75)))) (q (q (q (w 0x1ada429c61f0265 0x167409946b78372 0xbde22e82f68b3b 0x14f409981690fe9) (w 0x1136195844c90ab 0xe961d2833f0671 0x4ca42bc53d0265 0x16cc099485982d2)) (q (w 0x1154263869690b7 0x217e154801690bb 0x1002430c3eb0809 0x78c11f486387d6) (w 0x5540a8819c90cb 0x21a619f833490cf 0x1bf2010c0210135 0x90a435c1a302d6))) (q (q (w 0x2192436c1690e2e 0xc442ef486583b6 0xedc295486f8616 0x5140d14871876a) (w 0x180c1bc84fa90e7 0x21de0ed820290eb 0x80a43cc48b0b31 0x1e843cc487b828a)) (q (w 0xefc30247a1801e 0x1782438c8710a36 0xc443e244c5898a 0x1ee60b787b88f8b) (w 0x1b7a3efc45b0fbd 0x5240d046df90e2 0x1dda43ec83b10e3 0x21fe0b48857027a))))))) (q (q (q (q (q (q (w 0x21fe43f803f033d 0x220618e831f0525 0x2152267c00b099d 0x220e0c28129025e) (w 0xc8e19182890649 0x104a192c0bb0755 0x11f40ae88858576 0x221e1da853888fb)) (q (w 0x222615d82b30cb5 0x1ae2445c85d03f9 0x11ec100488d8552 0x104c1448770911f) (w 0x224e0a481709123 0x744449489588ce 0x2254448489388aa 0x54c0bf841710ae))) (q (q (w 0x223432d83eb080a 0x52c237852e82ff 0x27c275446f8a8e 0x101c00387b108de) (w 0x440f5845b0cb6 0x225444981e70a7a 0xfac4468405025e 0x20741a08334813f)) (q (w 0x102c23b82930596 0x12f422a84c707f6 0x5b40bf87eb0a7a 0x10140a9809f10ae) (w 0x5fe446865b07d6 0x11620f3c4bd0809 0x215c0b681e702fe 0xfac2028153013e)))) (q (q (q (w 0x75204fc88d0cb6 0x5fe09781471106 0x5fe0bf84310a59 0x104c14583fb08aa) (w 0x223432d840502a6 0x2104214812f0a86 0x79e1f5809f083a 0x102c149817f098d)) (q (w 0x14f42a1842903ce 0x107444684050cb6 0x27e1f5809f1082 0x5fe18d804305f9) (w 0x13f20f3c2b90825 0x18420f5c36f06e6 0x7ae0f5850906e2 0x17cc2f4837909f1))) (q (q (w 0xedc05541eb83d6 0x7660ec81fa8157 0xd06132826310ad 0x15121dbc07d0141) (w 0x54c0d0445b813e 0x3ac3ba446f82b2 0xfb409f813288ef 0x43c29d44bd87ea)) (q (w 0x372348c691099a 0x7043e047eb85ba 0x29c11a4883837e 0xe04395488d84a2) (w 0x1cae10d88048703 0x21ea348c6911091 0x1b443d148058102 0xa0614084a88f47))))) (q (q (q (q (w 0x1e62254c1070f05 0x3c429547838016 0xfec22a48498c26 0x514401487b898e) (w 0x208e16688229123 0x224e2f2830b09cd 0x68244ac2510249 0xfe43e34897828a)) (q (w 0x1004151841287f3 0x226e00582009133 0xe8244ec1710839 0x114377489f8656) (w 0x107442084289143 0x18a4204863c9147 0x229631081328813 0x183c2fa83990bd1))) (q (q (w 0x4bc0b986d4914f 0x21760e9885c8dab 0x4ca454c3cd0e6d 0x73409948ab87ea) (w 0x18ec22e8636915b 0x22c602281a0915f 0x1fd23eac0450fa9 0x5241f748b382de)) (q (w 0x22de1998452916b 0x22b245cc0bb0759 0x22ee122824304c2 0x8fa45ec03f0345) (w 0x22b43d448bf83a6 0x230e02281a29183 0xd8c1b382b30e61 0x231e1b98398918b)))) (q (q (q (w 0x226a464c2ab0805 0xa7417d489b801a 0x23360c0819c9197 0x107645181850839) (w 0x1b92467c14503f5 0x51c0fd46e586e6 0x8040a188ac91a3 0x1f7c24148d383fa)) (q (w 0x2041004483873a 0x14fc3f7852c8fbf 0x122409285468a5b 0x10c4343852c91ab) (w 0x9dc2a186c3085a 0x14b60dc87ee84ef 0x9da46bc42d0a7d 0x96c12c88570462))) (q (q (w 0x151404f854084ef 0x236e0b7852c91b3 0x237643288671155 0x237e10b82211155) (w 0x4ca27fc4ff0265 0x22ac43d46198c32 0x1892470c21d0432 0x13e2471c43b086e)) (q (w 0x7c227cc07900de 0xbc06f48e58396 0x23a6054851291cf 0x13e427780710af5) (w 0x3cc07b84da89f3 0x23ae30381328af7 0xccc39e88c50755 0xad415d86428e7b)))))) (q (q (q (q (q (w 0x7ce03c81f2856b 0xaee42e84750ee5 0x84c470816d117d 0x4dc37d447584ea) (w 0x1dce46688dc8df7 0x231610580f504dd 0x175a466c2e90851 0xac1e748e1807a)) (q (w 0x392476c0db01ae 0xcac3a248ef806e 0x1c8c0d585b88e8b 0x10f421b85dc8357) (w 0x23c60aa81c28e47 0x16c02b81570385 0x140407a853e82af 0x126c030808691e7))) (q (q (w 0x62c0c2805a80c3 0x126e0f583da810f 0x95247ac0330d19 0x10743fa425384a6) (w 0xeec258425582de 0x10c42ae48f7877a 0xdde1bb877e8abb 0x1eaa3bfc07b0401)) (q (w 0x133c41447ab8292 0x22640ac815d11f3 0x2262351c6a3028e 0x1012200c40108de) (w 0x10ac2f647a58f4a 0x17ae21685ea91f7 0x1bf247ec2050fb5 0x1dda47fc1470086)))) (q (q (q (w 0x191c18047778292 0x10bc2e980450552 0x1d022f5c5eb11f6 0xb3437b841b05c2) (w 0x15762f5855c91f7 0x225a2f5c0450df9 0x15742f748979136 0x1ef612787bc8abb)) (q (w 0xcd2480c0b1091d 0x1a7a22cc459098e 0x29c23b44c7841a 0x24160d484c09207) (w 0x24020c8c1910e19 0x29c375470d815a 0x1d603a848e9203 0x120a247c4f90a6d))) (q (q (w 0x9c229bc3b5016a 0x63e12787bd031e 0x14de05a86af0a6d 0x1abe0bc8185083d) (w 0x1f0a3dec06d0ca1 0x78c0fd47c382ba 0xf4346490783ba 0x15a2e9c5d31213)) (q (w 0x1b4c312408d811a 0x9ba345c68b1217 0x10d42f0490d841a 0x1e042be490f8c62) (w 0x244e36f83d69223 0x245613f828306b1 0x21c20d3c1a704e1 0x27c46b4917808a))))) (q (q (q (q (w 0x18ea48cc6c30a86 0x108c20f491b8622 0x1b2c04f86c88847 0x1b260b788bc813f) (w 0x14cc013884f01c9 0x213e21585fe8d97 0x22f621a842b0bbd 0x21bc26b830909c1)) (q (w 0x10f421d85da90df 0x247e2068402923b 0x17523a5c74b0bfd 0xf5c1ed83b50616) (w 0x248e0db819e9243 0xee4277492582d2 0x1c9c27943b98e02 0x1cc27547018e02))) (q (q (w 0x1632039c35109f2 0x1e0427d47279222 0x249e03888429223 0x4ee0dd813b0341) (w 0x161a494c20d0cfd 0x21bc1ed492b8fc6 0x10f421885de925b 0x139410684d0925f)) (q (w 0x139c1da84d89263 0x221e44385489267 0x24d629280a90bfd 0x2436297890d0a8d) (w 0x14ca49bc6810be9 0x14fa49cc5af0d02 0x50c0ec493b91b2 0x24f607e877c83b3)))) (q (q (q (w 0x24fe2f380790af9 0x9ca4a0c0fd04e5 0x52c42f49438326 0x217e00c807b0082) (w 0x1524a2c02901b9 0x94c47b49478046 0x19341f586d884a7 0x252e05a85729293)) (q (w 0x2624a6c02b01b1 0x87c404494f80c6 0x254617380569013 0x215a4a9c1d10481) (w 0x28a4aac26104be 0x724225495780ca 0x2724acc3e70dea 0x113a4adc38f00ca))) (q (q (w 0x257e0e5895d8656 0x258631a83b50bf9 0x2de05b80b90929 0x4ca05cc0f10a29) (w 0x3ec265496382f2 0x21242a4496581e2 0x259408284cc9093 0x25960788764820b)) (q (w 0x14ea4b3c0ed0a39 0x3dc27949698efa 0x434275496b81fa 0x3c4274410d81fa) (w 0x404286496d81ee 0x4ca080c96d09d6 0xde42f1496d8c3a 0x17e4099496f89ee))))))))) (q (q (q (q (q (q (q (q (w 0x13941bc84c88bf3 0xf5c1ec896f0616 0x142c1bc86408617 0xf5c1da889292e3) (w 0xb44465489387b6 0xc2c1da89709197 0xc2432948939126 0xf4c1eb83d912de)) (q (w 0x3ec08584ea92e3 0x133407b84c88217 0xd3403449738216 0x9f24bac0d701ba) (w 0x214a08bc117037e 0xb34410497784c6 0xc0c24f86d892f3 0x25ee1ed892f031a))) (q (q (w 0x3dc4bec4310a85 0x10c431d497b92f6 0x99413185f892ff 0x164c32885d49303) (w 0xed43a589329307 0x260e42189828e97 0x10c42ff86510b45 0x1c41b880f712f6)) (q (w 0x74c23a881692f7 0x261600586ac88eb 0x9044c3c0a501c1 0x1b5443d88ab04b6) (w 0x74c03880f708ea 0x26260c6897b0912 0x1f5a460c3f51181 0x230646087d7930e)))) (q (q (q (w 0x230410987d71155 0x63449786d9050e 0x25ec038835101ee 0xe6431b47d79312) (w 0x1f5c460c4310bfe 0x1f5e03883711312 0x19340a183eb0f49 0x1f5c10c818d0db2)) (q (w 0xaa444d87068287 0xd4436c828707de 0x50c49788c10432 0x1f5c0388371031a) (w 0x20439782008287 0xa1e0a1855d0666 0xfb445b87c90f45 0x1f2434b46e98dd2))) (q (q (w 0xa443784b48d2f 0xe5c400834901be 0x1cf41b380bd0542 0x115c45581f70e9a) (w 0x1b441e9869708a6 0x157413d82750666 0x2141438213043a 0xa1a05ec14301ee)) (q (w 0x1ba205ec0bd0432 0x157419984a10912 0x165205ec143017a 0x25c2143c5e70ba6) (w 0x24821a4c3d30dbe 0x224c499860510ea 0xed43d7430b8616 0x114e2fc86230b3a))))) (q (q (q (q (w 0xc2c08bc265022d 0x4cc250c4890692 0x2142508452896b 0x1b4425a44a181ee) (w 0x1ea40e784a10652 0x128607b80bd010a 0xc2e07b80850615 0xc2c25ac0c111d9)) (q (w 0xf4c197834900d2 0x50c05e8287010a 0x9ec109848901ee 0x17213ac4a104ea) (w 0xe5c496828f0642 0xd8c00482a106d2 0x115c0fb879906ce 0x9ec13c82750d2e))) (q (q (w 0x2141e984890942 0x3dc0a180bd050e 0xa1e036898284eb 0xa1c185c1410401) (w 0x2f407b82750432 0x24cc3a5891a84eb 0x1812143c3db07ae 0x18ca190c5a9016a)) (q (w 0xde432983498856 0x3dc04283d3050e 0x1286040855c850f 0x1ec41b245d38286) (w 0x207432c82fe8bcf 0x1224153889b105a 0xf4c2ae85d30402 0x1a5e13a8143010a)))) (q (q (q (w 0x1b42143c0bd050d 0x114e09984530652 0x222c1fa800d0ac1 0x61c48946d18406) (w 0x20841b482c9079e 0x20b4228836500d2 0x1b4439c82a70182 0xa1c07b808507a6)) (q (w 0x20413d821d0426 0x9d434b81430aba 0x158210ec18d017a 0x114c098827b8082) (w 0x84c2ae8081043a 0x9d405e81430d2e 0x4c61478396817b 0x2f410c85d30615))) (q (q (w 0x2040a586ac817b 0x122443d83ed043b 0x74c23a86d50aba 0x2f60a1818d017a) (w 0x9d615288330bcd 0x2262143c1e705fd 0x1d5419c430b8022 0x9d21cbc33d0cb2)) (q (w 0x634326427587fa 0x76609581d888a7 0xffa23ac7810bf1 0xe5c1f845d387ee) (w 0xa9413a876b06ca 0x122449784a10aba 0x2f40a1808507a6 0xd9205ec18d0c9a)))))) (q (q (q (q (q (w 0xa943394143854a 0x2f605e897c872f 0x2232250c43b0a7d 0x10dc28145e78392) (w 0x1a5e21885048cb3 0x1b4622980bd0fb6 0x2f4368821b0d2d 0x1d94328851a817b)) (q (w 0x1b4628f81328d2f 0x1b5612e811304f9 0x1ba628283710bdd 0x1cbe18182ff10dd) (w 0x1d2e27883710b29 0x146627483710a31 0x109c21282e1010d 0xb861998782810f))) (q (q (w 0x6aa0c5c18b1199 0x7b403941ab831a 0x109630a86b680e7 0x23ba0d3c0f9034d) (w 0x10c4306442781f2 0x2f624580bd0f33 0x16623d2c0bb0fa5 0x214a3d4c5f50ca2)) (q (w 0x23aa3e4c25b04b2 0x98c13e47d384c6 0x21d648a85c28faf 0x2262445c72f07b5) (w 0xdbc2cc488d828e 0x10e42ef45958b2a 0xe62322c6450c4e 0x10cc314489386de)))) (q (q (q (w 0x259c29d48b78c62 0x1472082c10509b6 0x1f1426948c181d6 0x233621686088f8b) (w 0xccc39687370f39 0x23b61da81ae8e5b 0xc2a477c7810bfd 0x206c417827502a6)) (q (w 0x9d622e844a82a7 0x14fa185c4350bb5 0x10d62a185470cc6 0x176e2d1842d0b3d) (w 0x672331c8cd0c19 0xdbc306417582ea 0x169a40dc6390bde 0x2f401345958b2a))) (q (q (w 0x244e0e0827c817b 0x151437a836f0869 0x42c26444358a8e 0x7ac39783db01ee) (w 0x66421a807b0026 0x6f4245868b083a 0x42e2ae83ef017a 0x8040cb88a30d15)) (q (w 0x42c1f780bd036a 0x10740cb87de8217 0x2f408583ef0d16 0x1094216896c8217) (w 0x233c0dc81b5039e 0x18aa085c0bd0216 0x225a0cbc639085a 0x122c33180bd0216))))) (q (q (q (q (w 0x25cc0f5888a8217 0x1f6c44d80810026 0x23e441481bd0916 0x183a212c10b017a) (w 0x1094309861104ea 0xf9c1fa86b7039e 0x7ec35188f90392 0x2f4245810b028e)) (q (w 0x9d64b9849a8217 0x122c13a846b06c9 0x21bc4b9800f099e 0x5140d0803f008a) (w 0x42c10d80bd04f2 0x1096245866304eb 0x5ac21ac42b0c15 0x23ac2128147033a))) (q (q (w 0x9e410c82750c1a 0x122c05e810b0426 0x25ac0868532817b 0x17406680588217) (w 0x2e605c853280b3 0x35a066c1c90471 0x1114139410d8222 0x3f4286421387b6)) (q (w 0x14d205cc0b9020e 0x14fa083c5ab01fa 0x16da10cc5b501fa 0x27211cc5b50866) (w 0xc2c31242758222 0x10cc21c85dc84f3 0x10cc2a0427984f2 0x130c1e7430b8a7e)))) (q (q (q (w 0x14f407e85b2884b 0xb344078754888b 0x208415483ee88d7 0x1a3a24dc2cd0e0e) (w 0x5142f5462583a6 0x1cbe07a84f68deb 0x6840d1815510b1 0xe1e16583868fbf)) (q (w 0x21be41683390e71 0x1144201847d03fd 0xd0c04d41ff905e 0xa3c16d83a888fb) (w 0x174e2e987b085b7 0x7623d8c32d062d 0x207415141d98f86 0x1cda445c29f0f87))) (q (q (w 0x1bc4724897858e 0x1ce039848e919f 0x130c3d185690cc9 0x15a64188642891f) (w 0x1c1a321c2d10601 0x79403548318552 0x15d248ac09b0142 0x10bc31747018e02)) (q (w 0x3c32e491b917a 0x3e407784ca8cbb 0x1ebe19487ae9243 0x14ea496c4c10a65) (w 0x15ee4b984fd0af6 0x16da083c1070bad 0x16ba499c60b01fa 0x43c2d7496781fa))))))) (q (q (q (q (q (q (w 0x259c29c410f89b2 0x24ce499854092cf 0x25c629c80ef0a35 0x145427980eb0a65) (w 0x13a607a84e881d7 0x1bfa415c82b0b5d 0x130c1e846ff841e 0xf463fd83eb05ca)) (q (w 0x17d21fcc3f507f1 0xb94212497392ce 0x16d2212c7fb07d6 0x1e723fdc5ab0872) (w 0x27e1d8809f0f5e 0x17723d7c1c90e25 0x22f645e897b9236 0x130c3d187e50cc9))) (q (q (w 0x22f41d8864507d6 0x17fc21785d48987 0x121c261c4c30fcb 0x1e2e32e878a9313) (w 0xf64074810f1056 0xcfc1e782df05ce 0x17d418483b10f3a 0x27c2ff85d51312)) (q (w 0x179204fc4c30912 0x13a2087c63b085e 0xf7404f42e781de 0x22f42128644813f) (w 0x3e426b409f813e 0x1d3a184c5ab0a6a 0xfdc3c643dd8542 0x3bc29d43f587ea)))) (q (q (q (w 0x2e605c85b10a3a 0x222a261c7f91051 0x1a142dc44e987d6 0x13ac07f850c8d0b) (w 0x1912075c0eb05ce 0x216207fc8bd07a2 0x133c3fe43d183a2 0x1fe607e85308f1b)) (q (w 0xf4612183d10481 0x1fe62c787f90b31 0x247a415c2ab0d25 0x21142824859827e) (w 0x38a422c5870a86 0x89c36a488b814a 0x164c21785a2923f 0x1fd204fc09f1313))) (q (q (w 0x11443dc498b834a 0x26360b7823f0f3a 0x20e412284510f39 0xfe439b898d0196) (w 0x22f40b780ff079a 0xb9416c86be8197 0xf3c19f87d087f3 0x27c45e80cb07f2)) (q (w 0x123c45484e8813f 0x22f432283eb07ea 0x247401340cb81fe 0x32c04fc425013e) (w 0x3e43b140cb917a 0x32e24380ca81ff 0x27e065809f1179 0x32e28681030999))))) (q (q (q (q (w 0x9ca081c67f0bbd 0xe342bf43cf9316 0x32e49080ca871b 0xf621fcc4c50bc5) (w 0x68a177c39f05de 0x21ca1cfc1f90016 0x2941d044258016 0x13e4039852e8743)) (q (w 0x123e0d0802680e7 0x1316070865111d1 0x1e82274c2c70d55 0x207441744f98016) (w 0x1f46243860e8f43 0x39241cc69f0b49 0x11da439c03901e6 0x23e401340a98152))) (q (q (w 0x15c41378205034a 0xcc072457184e2 0x23e61c287fc91d3 0x22ea240c0810901) (w 0x3f42a248bb8176 0x262e21886369243 0x98c064871d10a5 0x10c42b6471d84ca)) (q (w 0x214a4c7c19f131b 0x18c02a81170382 0x214a044c0890116 0x7040518991844a) (w 0x15406f8649037e 0x264e30f808900ae 0xbfc4cac42f0bc1 0x26424cbc04f0c6e)))) (q (q (q (w 0x265c13e8991844e 0x4c38e89930052 0x141c2dd800b000a 0x180238ec52709c6) (w 0xe5419e83ab0f26 0x28c1b48393056e 0x1403e805d0606 0x35431f83d30c3e)) (q (w 0x2644015827d019e 0x262c2b649938052 0x149c4c981bd0adb 0x214c0e089469317) (w 0x22406b826504c6 0x1c7400585271316 0x3ec078850709c6 0x16ec074854501ee))) (q (q (w 0xc644ca40899242 0x17c16f82930c6e 0x37406b834d0122 0x6fc0148265022e) (w 0xc544ca471d8c3e 0x17c15b82930c6e 0x214c0e080230142 0x264430f806500c6)) (q (w 0x8c4bb49478e3a 0x26444a3809901ae 0x244c42949478e3a 0x264403180cf1227) (w 0x12c3eb885292ef 0x251c4bb80990046 0x138c293871d1322 0x3a42a280fb01e2)))))) (q (q (q (q (q (w 0x1c7604489210b76 0x31413e804b0131 0xbf44ca404b8192 0x37c02380510932) (w 0x94429826304fa 0x187c04c809d0046 0x244a023c9910c6e 0x12c02380c700c6)) (q (w 0x102423940479322 0x342f8840306de 0x17c0f3865d001e 0x814048809500aa) (w 0x17a025c63d0c6e 0x18c2204c09b0c92 0x10c4215802702d6 0x1260df8049131e))) (q (q (w 0x12402d803301cd 0x25c1b185f100f2 0x12c06f83a50812 0x122410d86370b12) (w 0x6fc0148265022e 0x29430f80470252 0x3ec07884e30a4e 0x22449085bb01d2)) (q (w 0x1512023c5450e3a 0x11e023850701ee 0x183a024c04f01bd 0x226023804b8916) (w 0x151210dc0b50c01 0x16ec1d2c4e301f2 0x12e432f44738112 0x1266023860f0c3e)))) (q (q (q (w 0xf7c24c80431319 0x16ec2a280ef0a4e 0x11c30784730112 0x18a21efc637132a) (w 0x10b4006800f0806 0x149c06f809300ae 0x18dc136824704ae 0x23f42c444738c7e)) (q (w 0x183c243863d041a 0x126604485bb008e 0x18a238ec42d0c6d 0x16ec239871d0932) (w 0xf94243811b0112 0x11c30783df01d2 0x149c077854488e7 0x16ec23984998056))) (q (q (w 0xf7c1f287610112 0x11c307861f01d2 0x22424c85ba88e7 0x11c307861f0ec2) (w 0x3a41f284730ed2 0xf7e023860f07be 0x37a239c9950c6d 0x626214818b0312)) (q (w 0x183c1ef831b08e5 0x1ddc3144047808e 0x6a401381a5085a 0x2242dd80470c6e) (w 0x364049805e808f 0x16ec02383a487bf 0x3d42a240478112 0x2242dd80470a0e))))) (q (q (q (q (w 0x22610a8852808f 0xace15b82b30ea9 0xdcc1b887470b79 0xe963ca830086e7) (w 0xb3a24cc32b0735 0x72c3a8474785b2 0x1f5e0d180268ea3 0x38a380c3b90e01)) (q (w 0x238c01348fd806e 0x1a5c26285969227 0x106c16b87c6898b 0x251e0b783ce9243) (w 0x25de45e83eb0c89 0x22d2491c16b1245 0x253245ac6c903a2 0xec41eb494d879a))) (q (q (w 0x7c03d86a69317 0x263601980e28d4f 0x174062800b0135 0x70a062c01900be) (w 0x1fd24c7c12b025e 0x202a4c8c169036a 0x19d417e82ff058e 0x38c019867885fb)) (q (w 0x264e0a488c29017 0x26561b5836d0961 0x150a11bc24f046d 0x122405e499781c6) (w 0x25c64b885ae817b 0x163a4ccc76107c9 0x1f2a4cdc5a7041a 0x1f2c17f499d8056)))) (q (q (q (w 0x1d8416e80410636 0x60c32f80308f97 0x6417f8057053a 0xf9416c831b0082) (w 0x1d023e5c31b0f96 0x14a23e5c7cb0636 0x1f8a4cfc5bd01de 0x26862c48545008e)) (q (w 0x268e2ff80b50b45 0xc9a4b5c96b0b61 0xb2c16249a5856e 0x26a633885f0934f) (w 0x9a4d5c06d0066 0x1e44d449ad8862 0xd624d4c61f00da 0xb5c3f849af80f2))) (q (q (w 0x67c0a786788fe3 0x82c0f749b182de 0x1c4e105871283df 0x26404e82bd0e61) (w 0x1260298048813b 0xaf60d281a9091d 0x1402247c11d00bd 0x1cc629f860901ee)) (q (w 0x13f429d80f512d5 0x1c1c36c496b8216 0x4c0fb889b125e 0x101434549b3831a) (w 0x26cc013867907e2 0x7dc44d81f903a6 0xe9445e49b38026 0xc0c2b749b58cf2)))))))) (q (q (q (q (q (q (q (w 0x10c449786e70a0a 0x9c3cc810b0c9a 0x226c0fc855d136a 0x4c040807b03ee) (w 0x42e24380bd1366 0x1832018c2dd0061 0x221c29d41f78dd2 0xb76222860683f3)) (q (w 0x137217dc2e305f5 0x69e2da853f034e 0x168c2d487c50b2d 0x14743ae853a888b) (w 0x17a62cc84fd0bd2 0x181e0a886f30265 0x1e5a374c6df07b1 0x1db225cc3170972))) (q (q (w 0xb5c17f46f38656 0x42c100475d8602 0x5400986ac8217 0x15741b783da8edb) (w 0x1d6c23d84128f2f 0xaea347c68f0806 0x12323e2c81707da 0x91405f826111be)) (q (w 0x1c1c22c8419117e 0xbfc180868f0f8a 0x74c00880810016 0x2fa4d9c76d102e) (w 0x21944dac8ab04c2 0x205c20c88bf048a 0x80c00687070282 0x1f1415d876d03a6)))) (q (q (q (w 0x80c006814b0602 0x1db440b81d31366 0x80c0a089b49367 0x6ac13649b583a6) (w 0x10c42dc41ab804e 0x109401381ab04db 0x9144328247136a 0x74c3838419117e)) (q (w 0x6ae40b82050eda 0x6ac3e2814b0d1d 0x74c17f83010d2a 0x205c4d982bb0eda) (w 0xaee00689848357 0x22f433c867f004d 0x1ec27b853501ea 0xaec40b82050d5a))) (q (q (w 0x109605e85ab0bbe 0x6ac212814b0c89 0x14d20d5c0bd0576 0x22ac25144258e5e) (w 0x74c3a4817b0c0e 0x80c40881e302a2 0x12a20bdc1d303fa 0x132427384cb06e2)) (q (w 0xa8a0e9c4db09aa 0x42c0fd41fd8292 0x8860a082210217 0x128e0e0822704f9) (w 0x145429980ed09a9 0xbb448d40ed8196 0x128e08e84a28c0f 0xb6a347c1191299))))) (q (q (q (q (w 0xa241ee42db85ca 0x1ab608f87ca87bb 0x31234cc0f50d31 0x8f41cf40c58222) (w 0x7fe0ff876a847b 0x7fa146c28d07b9 0xe143f941ff854a 0xf763be858a873f)) (q (w 0x245c0ac8045050d 0x14ba143c2a90d26 0x1fdc2bf470f8e1e 0x19d4187472f8b0e) (w 0xa941cb881c8edb 0x13f21cbc82f1076 0x67a3e2c1011182 0x8442d347cb883a))) (q (q (w 0x24b42a4481189e2 0x2d42c948c18a62 0x1fd248dc5350baa 0x53c3dd492d82d6) (w 0x1c3e38785468f77 0x18e24a6c99b0ae5 0x26162c385b9041a 0x178c30887f70c71)) (q (w 0xd1e1a383fa9337 0x13321fdc24f1189 0x230429985430362 0x14cc38782729183) (w 0x2386470853a918b 0x3942ba806f09e5 0xed42f249b38a66 0x150c01e85de936b)))) (q (q (q (w 0x144c12b85a8936f 0x30406d424d849a 0x17564da85d484af 0xcde1d68337075d) (w 0xebe2dc842d0b69 0x18b24dac0150cf1 0x26ee31d89b9885a 0x23da493c0f7124d)) (q (w 0xc1e1eb83db060e 0x26f627582110a8d 0x26fe0db81bb10ad 0x9dc251487f90fe) (w 0x25ac12e810084ef 0x97c43f49c18a76 0x27064e0848b01d6 0x1b24297813503dd))) (q (q (w 0x8fc29981c9039a 0x1a1c45981bd137e 0x13ac118818d0d86 0x89442a41ef9382) (w 0x96c42b485584fa 0x6f413b885504b2 0x215645986c284ef 0x1ae243fc12b10fd)) (q (w 0x2e442a853d0d5a 0x7be07481ef04ee 0x26fc11f88b50839 0x8c40c686871166) (w 0x7bc43f89550d86 0x9de00c881483df 0x168220ec22504f9 0x26a42ac5a30856)))))) (q (q (q (q (q (w 0x13420f2c0a103ca 0x136243fc57501f2 0x15f245ac5af01f2 0x235c2a1494b9296) (w 0x150c077852491af 0x109621285aa92ab 0xd8a4dfc2230fb5 0x1f0a4e0c32f06fe)) (q (w 0xa7e1f5829f1112 0xe923e1c9690afd 0xacc1494889802a 0x111c27c443f887e) (w 0x25a61b7835489f3 0x254a4e1c045004d 0x9643da495384b2 0x138407c85428f6b))) (q (q (w 0x1dfa4e3c5b9138b 0x21fc297477f8446 0x272641185ae90ff 0x174a22ec45d0e89) (w 0x3721ffc3ff08f2 0x25ac2b741e983d2 0x2f42d8807b09e6 0x52c36488028ba7)) (q (w 0x10ac1d780270b6e 0xc6c2dc85d30862 0x2f402082ff0606 0x174c15483ae8ba7) (w 0x25aa2e9c0bd0b5a 0x10dc2db49cb817a 0x10de21b8026939b 0xc6c4e7c6e7075d)))) (q (q (q (w 0x274605e80410b62 0x16f4111846508fd 0x11fe05e836906de 0xeba4e9c42b0b71) (w 0xf4c05e896b10be 0xfa4208847e93ab 0x2f41b984f310be 0xdcc4ea83da86e7)) (q (w 0x16cc18183190cea 0x16b44e889cf017a 0xdce2e980bd0082 0x9a208c0bd1399) (w 0x1046208847f8dea 0x174e05e80b50a65 0x230c0b180cd0b1d 0x71a066c0bd028a))) (q (q (w 0x23441d749cf817a 0x68406689cf02aa 0x514461816b008a 0x2722066c411017a) (w 0x2f42d980a50ba6 0x2f42c78045019a 0x2f413640cd8822 0x3360668411804e)) (q (w 0x10442e9c0450cf5 0x8e2208c373019a 0x10440d583f10e7e 0x2f41768373019a) (w 0x8e639f868a819b 0x6ac2e9837387e2 0x1cfc471467b85da 0x19ec01381ab07e2))))) (q (q (q (q (w 0x223c3ee48e385da 0x1d6c383800b1136 0x1d040a582a90f36 0x23f426e47dd859a) (w 0x32c05280270876 0x128416683370176 0x19ec01388e30fba 0x128617681ab019a)) (q (w 0x54009883f0841 0x1f74383833707de 0x10417681ab059a 0x56c0e6822e866f) (w 0x5c10182010032 0xcf404d422f817a 0x6ac19b83728843 0x42a19bc4a105da))) (q (q (w 0x1b4463437388f6 0x141431b85ff0c72 0x5741f4843111a6 0xdcc1fb81e70252) (w 0x271432743e98296 0x226c102843109c2 0x9c2ae83e90dce 0x1e6c39f83f10ba6)) (q (w 0xcdc17681ab019a 0xa2415c88ca87d3 0x193e1b783528943 0x1d7416885d30c99) (w 0x226c3d38301066e 0x7343df467b87d2 0x5142e987df074a 0x2f434841cd808a)))) (q (q (q (w 0x1efe45a85388ba7 0x6840b4812d038d 0x1140a288c3039a 0xcdc33d864d017a) (w 0xdc2a1412d87d2 0x574456403789c2 0x7361fb82010406 0x151a101c0e10a89)) (q (w 0x17ba1f4c50901ea 0x10c445385050ade 0x79c4e581eb0c4a 0x9c19b83030636) (w 0x8bc036885f0f36 0x193415480410296 0x10432686e7025a 0x1284209422f825a))) (q (q (w 0xfdc3cd868a87ef 0x8bc0a286c90276 0x8be0968041066e 0x19340a583730f35) (w 0x237c11c4337845e 0x51436489250216 0x4b4020822f066e 0x1bdc23a8622825b)) (q (w 0x13fc455829106e2 0x21ac2ae813311d6 0x1140a2812d0dfa 0xf5c2f4422f9396) (w 0x62c20d42398dbe 0x15940fb418b8532 0x15740e9824d0472 0xa6417d802e83a7))))))) (q (q (q (q (q (q (w 0x99c06081d312ea 0x4ec3d381210e0e 0x33405e822f02aa 0x68409686fd10d6) (w 0x4864e58045028a 0x2284029804f01ad 0x1140d080bd038e 0x77c10089070256)) (q (w 0x21ac0a2821703f6 0x1bf43d387070182 0x48410b8045028a 0x1d942754053825a) (w 0x17a428c83710e96 0x272c2ae80530472 0x1e9c383820100da 0x4b437e8121042e))) (q (q (w 0x5143bf8045028a 0x35e16c874080a7 0x35a090c2c91041 0x52c32640d785be) (w 0x14120e9c77f00a6 0x8be2a189a30eae 0x724013824f02cd 0x11ec0fd85eb0c76)) (q (w 0x218431785a30f36 0x33421882a90296 0x223c2f58081004e 0x52c17681ab10c2) (w 0xfc20b3c79b0552 0x59e39f81670fba 0x2043fe81ff10dd 0x14c4d641ff8296)))) (q (q (q (w 0x74c117816703fe 0x7fc096855d019a 0x1bba0b3c48702ce 0x10ec31641d38016) (w 0x14fc0c785fa83ff 0x5c02882fe845f 0x120404082a70dae 0x1140a281a100a6)) (q (w 0x14e0b3864d090e 0x1d3c33a87f11031 0xb7400c8041054e 0x1ec41680e9017a) (w 0x85610a894e82cf 0x19404d83450091 0xa40c080570cea 0xa741ca4239902a))) (q (q (w 0x1a9c404801700ca 0x85411c81330282 0x640b380b905ba 0x2f407485d30082) (w 0x10820a0c07b00a6 0x5044e541678686 0x14f4077851e8283 0x1ab402e42158b66)) (q (w 0x8e618d80410032 0x32c074851f0a2e 0x143413580b905ce 0x1454260852a8197) (w 0x10b429042918912 0x9c2658777053b 0xa440d281a90362 0x6a624485150a4a))))) (q (q (q (q (w 0x6a2148c2950e3d 0x6a624484870172 0x264a16cc42b0a45 0x145c29182dd82de) (w 0x10c4217842b004e 0xa740d485130a4a 0x4ac39941a98a4a 0x20ec0a48400853b)) (q (w 0xafc0af841285cf 0x145c143850e82bf 0x10b421784310a42 0x22420d4c1a90a4a) (w 0x110c24242bf80f6 0x137c0d885b685f7 0xd160088560866f 0xa4a1cac82f001a))) (q (q (w 0xfde15288330eba 0x1adc3e587b507dd 0x18ca200c16f0e16 0x83c3d744218912) (w 0x138c07f85448887 0x264c0a486c90bc2 0x90c05283ef02de 0x11c3b140ff82de)) (q (w 0x2944c985e10a8a 0x1f24459824310a2 0xfbc0b7826b11b6 0x46c201447584aa) (w 0x26405180130022 0x344051447b8032 0xf7e08883de890b 0x18da250c8e91361)))) (q (q (q (w 0x19e2265c6310856 0x132c271c0110016 0xaa425644ff8ada 0x1140608707059a) (w 0xcc0718544895b 0x8de11b85ba8a1f 0x1b8425645138916 0x180416683ad093e)) (q (w 0x12b62b683b1076a 0x145628789a901c1 0x10ac31884ad07b1 0x6d442886370622) (w 0x144c30782310ada 0x11cc48b826b08e6 0x1c7431444ad8ada 0x18fc11b84ad0a27))) (q (q (w 0x20a410f8088846f 0x1c403c85070b12 0x1692044c56d00da 0x5ac363421f846e) (w 0x1e404480330b12 0x8de2b6820301c6 0x20e2256c1db0d61 0x834023856d128e)) (q (w 0x1466459856c8a2f 0x207a28fc9170ad9 0x22da295c2cd054e 0x14f62b6890f122e) (w 0x2d4300882308e5 0x2684019870b0b4a 0x11c2b6861f0efa 0x15962c4853d0a8a)))))) (q (q (q (q (q (w 0x67c3858163043d 0x17c43c6856c843f 0x146429e456f8aca 0x149c4d386008a33) (w 0x14642d280a7016a 0x1a6c28386610712 0x1514023861f01c6 0x15942f885890a7a)) (q (w 0xbcc1ed45078ade 0x86c28a4519808e 0x86e023861f1046 0x169410d85190bc1) (w 0xda428380330e16 0x14f42a2856d0ade 0x1b4401421b8b12 0x674019816f01ca))) (q (q (w 0x15b410d81470342 0x144c29e8545008e 0x11c10f856c8437 0x11c45b850f043f) (w 0x141e28f821b014a 0x141c487898d043d 0x1514023821b014a 0x80c11b89aa8437)) (q (w 0x1514023861f01c6 0x10b4314842f0bc2 0xb3435742038c6e 0x1b6c2d280b50c02) (w 0x86c2a2856d0302 0x46a10fc203014a 0xa940cd840308f2 0x2242f886710286)))) (q (q (q (w 0x15b430f842d0c52 0x1b410f821b0a8a 0x128442940898c6e 0x5bc36d824503ba) (w 0x2942a280470ada 0x226044821f0406 0x6641e48429083d 0x18041668823075a)) (q (w 0x169405380b50a4e 0x15b430f821f0112 0x80c052821b0a8a 0x100a044c4cb08e6) (w 0x11020a7c159029e 0x52436441998626 0x12e044804a8337 0x15c20eec0890fa1))) (q (q (w 0x145c2c44047808e 0x12c2dd824f008e 0x77431e85a50c7e 0x145c31e40478c6e) (w 0x2243078589090e 0x15b423a85bb0c7e 0x60446e404b808e 0x51c3b988288113)) (q (w 0x9540b784ff0096 0x16ec07f856d008e 0x15b4023847504aa 0x8fa023c5130996) (w 0x51c0ce88d10112 0x51c46186ba8097 0x22605e816f0b72 0x101c46f87210b79))))) (q (q (q (q (w 0x100c20284f30b5a 0x2c03d880510d6 0x1ac446882050026 0x3fe0448147017a) (w 0x77605e84110d79 0x258c42d81850d81 0xfac0e7887d02b2 0x51c05e85b310c6)) (q (w 0x20440140ff81fe 0x77407f8089028e 0x16da044c0bd0aae 0x2f404480ff93a6) (w 0x61621883af02b3 0x77627b842f0a09 0x1404013828709ed 0x121c2168431085e))) (q (q (w 0xce43ce42038a0a 0x87e43080468437 0x8de18a899d0eb9 0x15e2189c537008d) (w 0x14d201cc4d10072 0x3ec308440781c6 0x80a208c54709ca 0xad43a1447380de)) (q (w 0x1df42ae42b5813e 0x10ce219863288eb 0x230a250c62b02de 0x11431084a1068a) (w 0x11438380c0868b 0x10cc31544a1854e 0x18421a2c3450942 0x14a44cf80f10916)))) (q (q (q (w 0xd4409683dc8867 0x264c1a285f3014a 0xd460228718868b 0x90c45280450e2d) (w 0xd121eec3510cee 0x604452825f0866 0x1392250c7f506a2 0xfa407985bd037a)) (q (w 0x4400380990a12 0x76c0ef834501d2 0x230c3fa8351114a 0x76e1ee84a1047e) (w 0x16f427280f90689 0x1fd40ed8991036e 0x18e20edc54707ba 0xc21a2c5e3085e))) (q (q (w 0x1ab402d819f02fa 0x3b4021817f0636 0x9c2d580e9042a 0x2e40758431085e) (w 0x57405140318b72 0xc210ac15f0826 0xc648c81a901de 0xd4626e80f90b69)) (q (w 0x17fc2c380a90a49 0x1e121eec5430a0a 0x13220c1c1830302 0x13aa1f4c4cd01ea) (w 0x4261f4810901f2 0x1fea1f4c24f0dd5 0xbd41ab44a182b2 0x1c6038837101ca)))))))))) (q (q (q (q (q (w 0x11a17ac6c1008d 0x73c02343338666 0x7460e88046839f 0x11a22ac455008d) (w 0xfac023445788ae 0xfc622383f087d7 0x75a228c451008d 0x111c19c41d7888e)) (q (w 0xcbe19780468673 0xcea198c331008d 0x1194023433b888e 0xfbe22383ee88cb) (w 0x11a264c753008d 0x1fa402344cb8f46 0xd862238360899b 0xea2272c65b008d))) (q (q (w 0xd2c02343a9888e 0x13fe37180468697 0x200a0f0c1e1008d 0x1dc40234501888e) (w 0x119e23380468a0f 0x11a284c7b3008d 0x21ec023450f90ba 0x145640680468a27)) (q (w 0x22ba28bc7f3008d 0x205c0234519888e 0x149e45f80468a3f 0x11a294c813008d) (w 0x1d340234535904a 0x14f639e80468a6f 0x11a22cc459008d 0x13b402344838906)))) (q (q (q (w 0x151648c804689db 0x11a2abc949008d 0x111c16d45658e5a 0x15b6223886e85b7) (w 0x76224dc4470935 0x27c02341d9888e 0x87610e8046813f 0x11a2b7c66f008d)) (q (w 0x15a402343d187a2 0xfe622383f88ad3 0x201a2c4c749008d 0x218c02345a5888e) (w 0x6ae0d580468b5b 0x1ffa0bdc17b008d 0xaec02345b3888e 0x12ae25580468577))) (q (q (w 0x11a14fc29f008d 0x1ed402345bb92a6 0xe7e1cf80468ba7 0x11a15fc447057d) (w 0xb8402345e19382 0x86e223821a85c3 0x11a15ac2b5008d 0x25dc02340318062)) (q (w 0x111e49884d4808f 0x17f22f4c6850b45 0x30406e45eb909e 0x148c07885408be3) (w 0x18061b4898a8be7 0x4c2307c48b0ae9 0xefc44a41318512 0x188607b852e8c3f))))) (q (q (q (w 0x18962bf80fb0a5d 0x122c2bf80f10a5d 0xd3404e46298a22 0x3bc297409d851e) (w 0xd3628886290aea 0x12163b0848507c9 0xe342ba81bd0ccd 0x18c61c685748c53)) (q (w 0x18a231bc0631106 0x15c02e802b090a 0x12161a680e90b02 0x3a4067827d0c61) (w 0xe440514629869a 0x13e02780e90c52 0x13c3b089571101 0xd34074858105c6))) (q (q (w 0x22041f08956809f 0x18c413188828c53 0x160405186490092 0x18a431b834d01d2) (w 0x1604242804f00aa 0x282024c34d01d2 0x124074800b0722 0x1f8420480de8093)) (q (w 0x160411282271106 0x254047834d01d2 0x5540f187c0809f 0xf34376805f01be) (w 0x3a42c084871102 0x2541c6828f069a 0x47c5750092 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170378),(16,7969898751338826875028),(19,1425454),(24,105563586183201),(27,79172353777679),(28,7600878292668978028559),(35,15235399794),(36,55617303006246239021219873),(37,69823841746828046554751146),(39,36059224348812174130647541145760350241),(41,16711803063),(44,62871116281940435107168392),(48,64469342855604394662855955021918552082),(51,65289853400927223210492040),(56,3579060206900091281433),(57,117659959230487),(58,117570471175457090184601610),(63,517946396431925270),(67,1067481765285863566),(68,1058472918306521134),(70,537328847096122237376208683148),(71,36059467755058578500687952361363521569),(78,68916926138282329018409110),(79,995415378846400626),(84,409857804741091353),(85,436899197137412125),(91,14942272563558670942235),(92,123158188490785),(94,1581239),(98,65289668897444495090720913),(101,702604427185627164),(102,117661637206080),(105,14832607381),(107,14832754893),(117,105563586494497),(118,105563586428961),(127,15705047104),(128,85772108308513),(129,7600409874877156548640),(130,123155772473377),(131,1008919579114192929),(132,83572547919905),(133,1121499123901980838),(134,56825306493165181198278796),(135,1687676),(139,869295894763380881),(141,136355079987377),(144,8670987641972487307438),(146,563016481593065532),(147,14905419600110310195234),(150,117661637238967),(152,1117015867454496920),(156,1324114368627277863),(157,824254950418817166),(160,123159195344929),(161,1040450275608486038),(167,127006882013353),(169,1117019716349255887),(171,515041091202301341315915432076),(172,127005874454574),(175,16644907145),(179,7859263322892843270280),(186,8633913992795529773222),(189,842273745968218226),(191,1013423729169260689),(193,544757696995631995089851752600),(194,105565398114368),(195,66498447071048940483936400),(196,8744747595017273712788),(197,1058470168789909645),(199,37782289463144991374442527),(200,4243016880121228697647),(203,16644882552),(204,1058469621383405766),(205,1058472918575866001),(211,8486367044206531674159),(212,1277980),(213,102816619053134),(214,123616834470152191827386402),(215,37783396492999085485949016),(217,2271877479334687806636249575604240),(230,8597025012095827361942),(231,100617462112370),(232,102816485367922),(233,13960339607),(235,100067639189619),(236,8523413677836462268531),(237,9150517408498885935224),(238,13825671192),(240,8338914727845095194738),(242,7969808679346279465096),(243,136355079921832),(244,66497598520821549844570252),(245,1117015867252736089),(247,842269347316768798),(249,391843957598109727),(251,1008923974476628057),(252,123159932805150),(254,127008761258159),(255,15436054575),(257,15100739608),(265,4169401058205087760416),(266,74961997971732838896312468),(268,1035933474257379361),(269,981903480452710515),(270,1040449723973427314),(271,1058472919313989746),(272,136901748514985),(279,569518309140589345071086034976),(283,7637875372410832822414),(284,8412728721337906045073),(286,6899906540717217112215),(294,102265050898493),(297,20771215915288153484462613428554760226),(298,129207784399023),(299,66498963705999737239085204),(310,12885426223),(314,65288783368158364753363089),(315,53199119357155449502834830),(316,15705358542),(317,1026938926433222801),(320,262473514573395310948597170186),(323,136354945687727),(326,14430052505),(328,896269657999597593),(331,1468229558850879559),(332,111611974123661),(334,105565264421008),(335,1058472920455127154),(337,127008761258150),(345,1058466323519627465),(346,70428341721281187605495922),(349,102816619290738),(350,747675611052908593),(351,837770147750158451),(354,8412701696994047139994),(362,1058459725644046478),(364,128653330358300),(365,1067473522573025395),(366,1058472919918141615),(368,120410952818802),(371,136354945843375),(375,3579082731498452025370),(378,1062978720179241074),(379,4612231017210325721117),(381,563012082002788401),(382,69823878784447326914224270),(387,1010196854678518973768973959200),(388,927847086018904097),(389,15705358366),(391,118211460325521),(393,37783138157505163148353567),(395,1026944424327389391),(400,981886981669904411),(401,123159329751184),(402,990912328639144093),(407,118211795902578),(408,120410819158130),(409,120410953375858),(411,8633940996796946661425),(412,119860996235379),(413,119861130453107),(416,869298643206905886),(418,16644685944),(419,136355885293748),(420,136355146301553),(421,74962071826278523992588402),(422,100066027552801),(423,73752592536779443454320793),(424,8486367044206531452959),(432,8043753311868605218931),(441,1121524412870746278),(443,544988886527975456),(446,1121521666105204940),(448,8412728729038447386839),(451,8670987648569557074094),(454,1008906376451637281),(456,14564114486),(457,1121521666105114777),(458,1040456873416515791),(459,8523422707028097401039),(460,517963990832963606),(463,1013430327111262322),(464,85218258731082),(465,1013428126947156118),(466,1053962173465280654),(467,119861331804371),(468,8117553798412569755763),(471,15436611648),(475,7969961814928219381896),(476,1116992773347090489),(487,788223397640732704),(488,68915708536074926610923634),(490,127007553347729),(494,981884784795123824),(495,4462667441651053929332178511077516),(500,4612203968122623287322),(501,129208120270962),(502,15705358563),(503,15436898419),(504,15705333875),(505,436892596644823057),(506,1892581),(507,69823399137573463825432678),(508,1117005965138223182),(509,4611978784842451247129),(511,127008761389254),(512,71032878431560200871075982),(515,927784406339502094),(519,1117020816129319062),(520,1117015862554853409),(521,136355079848104),(526,7121289988699447361689),(528,128655813443690),(529,1058458625931321514),(530,927847086555775009),(531,292759816382890001),(532,15906472108),(537,1116978477548183583),(538,128657893761120),(539,1425515),(543,8670996655769617293516),(544,1058460275534569670),(545,806210857444040729),(546,8043618164839402651680),(547,9150449851753615007760),(550,522480784801194034),(552,124808731189362),(553,1884207),(554,134155586650226),(555,134154512908402),(556,1017933376915914866),(557,129208119345182),(558,37783396492986990186684471),(559,1040445877025063113),(562,136905641074802),(563,1121520564580032626),(564,126453434687504),(565,71032804604059206840533146),(566,4169256924873861890073),(567,128104850071694),(569,1013393482733314071),(570,963800558974787610),(571,247715023881977881),(573,614088081740830405415163560081),(574,65289853522512868277403784),(575,1053956124741918766),(576,118761685901495),(577,53801811172330366824841242),(583,62871263855890825760309384),(584,544999333096251417),(585,14315123789751604543522),(586,1823994135250616330),(587,15089733922307694649371),(588,517964540790104138),(589,71032472508611137922777203),(590,118761685909711),(591,129207314809039),(592,927847088636035118),(593,869298093518168209),(596,563003285641371677),(597,1121520566325100658),(598,8523229028602338467990),(599,1040450275608510671),(600,15052993570294320398402),(602,4543799557155107853868603515502737),(603,1058448728716075162),(604,8670996659067816632462),(605,32039412254177977467813898),(606,8634098642579275219111),(607,1040451374918820039),(608,562985691509030944),(609,69822218379288215059660832),(610,8043618171432110120982),(611,4612230989720387510304),(612,1017933926604423282),(613,1117016966630621298),(614,74962071826278524797993074),(615,11812593815),(625,129205167054999),(626,1058473471284658290),(628,8523382168583667310797),(630,1058472919582457970),(636,119861197004915),(639,124259378307186),(640,837770147146154099),(643,1058472919716937842),(644,8671010171516301705330),(647,9150602976892477169778),(649,1117016964482875506),(650,129208187412594),(651,120411020517490),(652,66528306159728),(655,102816686727282),(659,846779546565165170),(660,1121511768487010418),(661,1058466323385409711),(662,1040437628540108969),(666,1017928976990388338),(667,986407080079573106),(670,8412701704137785655410),(674,933918),(682,391830761847857166),(683,15235137650),(685,869290946491195534),(686,1753174),(687,70730204169238078947467406),(688,1026938926433222798),(689,103916332564659),(690,8670996659068286460018),(691,106115086680118),(692,571997215002210520882378014834),(693,12214255663),(694,981902930159517811),(695,990912328974811250),(696,8523219982912391184416),(701,123155504037921),(708,842273747041992818),(714,9150593984536695742522),(718,837768498281513018),(722,6936818044912748806259),(726,1058473471284396146),(729,842273197286178931),(733,869297544567668850),(745,869297544567799922),(746,981897974974750798),(749,15436562490),(752,968391028141899890),(755,806213056735731741),(756,864793393506418749),(757,15705260122),(760,66498963705999737239085196),(761,1053928081825996833),(764,981883686357368922),(768,121510598287392),(771,1917007),(775,123707272462390),(780,1053941280395296874),(783,4612231017210728374301),(784,819708462119526425),(785,98967590600828),(786,1008906375713267729),(801,8634058125027982229646),(802,1884366),(803,8671010157771131052174),(804,125359158403281),(805,127008090284185),(806,1884334),(807,544988887064920134),(808,409860003831472150),(809,1117015863091658841),(810,98414009008210),(811,1058459725644292241),(812,128653061382168),(814,14497276047),(815,1026944424931295389),(816,1026940026482163865),(817,15436873824),(818,129207784677578),(820,113813011087511),(821,1058466873409683663),(822,9150625517433353994438),(824,8523422700980246069390),(825,8412692695292820635790),(826,1026937277300465809),(827,102816485294234),(828,1058448728514674830),(830,114905475383328),(831,508942495779250208),(832,3357699267022003896351),(833,29319808824925078294028319),(835,1058439924568932382),(836,932355637073027214),(837,1917158),(838,409860003831472142),(839,8301958157414907936913),(840,123158188392481),(841,127558852591791),(842,1013423728900579470),(843,8043483010116975058966),(844,292764214429425678),(845,436879402505281550),(846,102266998014131),(847,562985691509096480),(848,4612122903329330626591),(849,1117019716348993711),(850,1026926830329102489),(852,8412728729038447321295),(853,1040449725382910154),(854,8412728721339046895761),(855,129206173704365),(857,9150593984536427307062),(858,9150593972441799458873),(859,1026926829993599151),(860,1687582),(861,113262583488576),(862,13825998912),(863,1062978718233223343),(865,1916958),(866,1044962120432017583),(867,1040432130981970062),(869,7600923345158597246998),(870,109413152407694),(871,66196252509633430609363084),(872,810742502202245148),(873,1917031),(874,7121285486749087408281),(875,8265118739953760731278),(876,1917102),(878,128657894260832),(880,15906513068),(882,4612231017210057261081),(883,127007553347726),(884,8265123215509063073824),(885,517946946456313882),(886,1116998273120780461),(888,65289669010057027776749704),(889,914293952382427162),(890,1053956124741918895),(892,563016481592983602),(893,4464575984431777832985),(894,1053944579131490446),(895,69823804902845401920643094),(896,1116998272919207993),(897,698105774689484831),(898,544999332492271641),(899,1058466322848465038),(900,109413219557518),(902,14351864159359312584731),(903,1116998272918429726),(904,517967838720778295),(905,292764215704543257),(906,544965794837291033),(907,103915594293390),(908,96218677321870),(909,116006195052594),(913,15705161775),(914,1013423728900710542),(915,8043600124601765904416),(916,1040449725315760270),(917,869296444452053046),(919,8264961048537874219040),(920,1035951069798907937),(922,1013428127954157718),(923,1026944424662982860),(924,118211594543254),(925,563016481593114706),(927,127008761307319),(929,1026944424931451080),(930,4280162589091381600311),(931,121510666289355),(936,4243142982560129671199),(938,1058466322915647686),(940,13825916982),(941,127007620407462),(942,113813212414094),(943,414381198463688735),(944,1026944424662892697),(947,68916704768358342830153928),(948,936845490254913676),(949,1040449725517127830),(950,1026938926769234065),(951,7674777857857472315418),(954,247715573772009497),(955,127005405601937),(956,355801964828868625),(957,396364600662482975),(958,391843406298734618),(960,563003285842886688),(961,14430126223),(962,544757697290793403921059741836),(963,101709188038688),(964,6789122479188201341073),(965,65289927295978364233457804),(967,15704965174),(968,114905475416096),(969,563003285842886736),(970,8634058125027915120782),(971,963836847220981792),(972,15033172015),(973,127558852665527),(974,14497276114),(975,114905475416152),(976,8523413694331284480198),(978,986394433817034909),(980,67707889516557680544833558),(981,127008761307311),(982,562985691509047338),(984,68917073739273562312286415),(987,8670987648019868508330),(988,8670987648019868377263),(989,100617193595030),(990,680093575471693855),(991,981890281547448353),(992,819754099772031030),(993,8264961052936457420826),(994,1008892088638775327),(995,8707921672962785788108),(998,83015275634714),(999,436866208030203926),(1001,67706967192906584519057504),(1002,127007486197935),(1003,93469629595694),(1004,124802287943730),(1005,127005942538393),(1009,391843406298734606),(1010,14631419994),(1011,1121523315976560841),(1013,66498484158208914712928410),(1014,1044962121573015718),(1015,1040428282691272873),(1016,7564079388915934544008),(1018,11812593834),(1019,508960090113040416),(1020,1008911882129981473),(1022,127008090284182),(1024,1026942225773822109),(1026,118209782366383),(1029,71031291772864227788972058),(1031,8412701700842472407194),(1032,9150422813657874776121),(1034,53199119357155448965939336),(1037,1117015867252408409),(1038,118761685827751),(1040,1058470170803519662),(1041,8670996655768945770638),(1043,4612194960923368357905),(1044,1040432681274695830),(1045,127558852731055),(1047,1040455773166624934),(1048,1058472920723611790),(1050,1044962121573064870),(1051,128107534688406),(1053,15503999119),(1054,8523404683283000508560),(1056,129207784546474),(1057,355810211233259542),(1058,6715299451551590244384),(1059,62871706577752443885592712),(1060,123155772309537),(1061,927843788289327131),(1062,102265051283483),(1066,15704997946),(1067,98967590600734),(1068,1121523314097250473),(1071,1040445325658235025),(1074,102816753819818),(1075,101716571013289),(1076,121510666354899),(1077,837765749569536142),(1078,842269349196808334),(1080,127005405601934),(1081,355801414670401553),(1082,14361845782),(1083,833266548525547670),(1084,106115355115578),(1086,127008761053359),(1087,864791193677381665),(1088,1026944424327389329),(1089,7121262966551994310710),(1090,136355079987368),(1091,119853277749278),(1092,1053962173465026702),(1093,85214298890254),(1094,9150625516330956480680),(1097,4464630033127280664598),(1099,68917073739274662092333259),(1100,1117019716348870822),(1101,12349530255),(1102,8707921672960638042284),(1103,517963990765748250),(1105,129207784276138),(1106,1116991675178483832),(1108,8412728729038313152669),(1109,124806650757288),(1110,8412557571359201657000),(1112,113811266068646),(1113,129205167063215),(1116,990912328102273181),(1117,68916852234211894783967389),(1118,1917134),(1120,864793392700456990),(1121,113811198918822),(1122,9150449851747172352030),(1124,127558852731046),(1126,126458870505568),(1127,4243016880121228550169),(1130,7121006225633401339934),(1131,1884190),(1132,127001244287006),(1133,8671010152272834715817),(1134,8375664084311025746090),(1136,1008919572671488015),(1138,517946396499173398),(1139,544755279439118145865691332752),(1140,78617229123606),(1141,1008905284121591904),(1142,37783396492999085485940824),(1143,8043343427669947252768),(1144,864792845160399020),(1145,1035911484024561697),(1146,644064778452729887),(1147,123315045737123898500644930),(1148,1040455223410368662),(1149,129207784661199),(1151,70730683775565250262589585),(1152,4243021385370123362333),(1153,265742616665235481),(1154,4612194960923368480800),(1156,3357663238224448061471),(1157,15705358442),(1158,9150404751430273728542),(1160,65892065542198983366279192),(1161,15705358510),(1162,65289816399338940839149704),(1165,981897980947316763),(1166,15436726319),(1167,7121285482350571135129),(1168,8707921672962785812686),(1169,1058442131310518414),(1170,842269349196734606),(1171,3579060206901097914393),(1172,4464621008333423632416),(1173,6715119293819445829646),(1174,129204428857517),(1175,1687599),(1177,1053965470992777249),(1178,981870488190181403),(1179,554663027599186068203928551455),(1180,65893541110569950402502688),(1181,62679277158430),(1182,3579060199205053390874),(1183,8043744286519219970071),(1184,436884901741330463),(1185,292764765259038735),(1186,66497856833787026402918545),(1189,8043618185727237677083),(1190,9150449853955188408377),(1192,66800826302568819349110920),(1194,85769423691809),(1196,1117017514171064350),(1197,75263491412736369298186390),(1198,517967839324987442),(1199,4243192539750297198647),(1200,1053962166686457949),(1201,1026919682966642856),(1202,436881601528569878),(1203,981890278393331745),(1204,544988887064920086),(1205,123158188458017),(1206,98967590600816),(1207,9150512885652569923662),(1208,981890282352754721),(1209,1008926176184057889),(1210,56826155070416369027842188),(1212,8670987648569691291822),(1213,15705161834),(1214,385054),(1215,1015855),(1216,8043649714780571410522),(1217,65894058065251029718654998),(1218,1116998272918880313),(1219,85214298890262),(1220,13825949754),(1221,121502545149984),(1222,78617229123610),(1223,105565264421038),(1224,106115422871725),(1225,127007485976746),(1226,123314123386405015691821122),(1227,61574798852110),(1228,68917073743773313178796185),(1229,9150593980134220038176),(1233,981886980864598043),(1234,1008925627570028688),(1238,1425521),(1239,391858252256043039),(1240,1058448728514699406),(1241,7084369463003828191246),(1242,1058455326389821582),(1243,113257214238735),(1244,15436054641),(1245,1884284),(1246,1116976274834137118),(1247,136904701304985),(1249,13892706350),(1251,105562780860449),(1254,128655745876015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571455,get4 s2571455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c1e6c7610719 0xf32047c5750b02 0x16042ba808f0056 0xa4027408f869a) (w 0x1241a6808f0e56 0x8e42178578809f 0xe342c3858101d2 0xd34014872b0aea)) (q (w 0x2c02a408f8092 0x78c3e08155079b 0x121c1e586ed01be 0x9ac1c6834d01d2) (w 0x22e024808b011e 0x3a411288830799 0x15c440838c879b 0xf342ba808b0016))) (q (q (w 0x23c02480e90b02 0x8b40aa805e8117 0x9ac1c684871102 0x79404780490b02) (w 0x3a4045809b00ca 0x1d62024c34d009e 0x15d4441805f0cea 0x160404781e50092)) (q (w 0x3a4045809b00ca 0x12600c834d009e 0x2662027c1e30459 0x9432f802b009a) (w 0x13442458624804b 0x126024887f0092 0x13bc29780f50c1d 0x18842bf404d8092)))) (q (q (q (w 0x12602484ef009a 0x1362c1842d0b0d 0x1d640268487050d 0x22e2c384310aa6) (w 0x160a047c2cb1171 0x10b42a9825507d6 0x78e2c384310f1e 0x1baa1a6c3eb04a9)) (q (w 0x1f8c2ae438d814a 0x102610688e4879b 0x1a94242c0190145 0x154e080853a89df) (w 0x146e28d80f10be9 0x10b42eb86ab0c11 0xe0c2654581885e 0x15e2265c4ff0666))) (q (q (w 0x11bc099460f8e5e 0x36c0ef81d68c43 0x12430741d78482 0x7c04c42418d66) (w 0x183e217860c803f 0x10b430e46258bae 0x18741fa86148c3b 0x185605a86ea87eb)) (q (w 0x84a192c3c50649 0x15b230ec20d06de 0xd6c240456d8102 0x3a406c80ec8903) (w 0x1c1c37a89128c53 0x18c6240812d0016 0x10ec2cf822f03fd 0x7ac1aa41ff804e))))) (q (q (q (q (w 0x93413841eb8aba 0xbc0f5872501b2 0x73c3c381fa81b3 0x69406c813b0266) (w 0x3040ff81a110d6 0x1b4029812d0016 0x21a406680110652 0xcec19a8343051e)) (q (w 0x1ec1fa84810c62 0xa3c10f864281b3 0xa4a09dc3350676 0x1d741f8875b0662) (w 0x2c202870703a6 0x2c09d81cf87ea 0x366008848101b2 0x25ac084800b0d29))) (q (q (w 0x2f406680d900f6 0x47c1f240d98902 0x4c06c411f8636 0x4c383868a81b3) (w 0x4c00881cf0016 0xa3c19f81868277 0x4de09b81f2830f 0x18a405181150989)) (q (w 0x71c060802f02aa 0x133c46184e302f2 0xd0c002801100da 0x87c326848b0a8a) (w 0xe9c434830105a2 0xcd4147800b0106 0x4c09d833b0022 0x10b42fd411581b2)))) (q (q (q (w 0x73e32881798bfe 0xa2c08a832703a5 0x45609d8335051e 0x18aa0f5c79103a5) (w 0x1574036842d12d2 0x7ec40d835483f7 0x7ee2ae806d0cc6 0x16e41da80fd03d5)) (q (w 0x167a0ffc5ff0c76 0x1934216875f09c6 0x444374422f876a 0xaf44a082050146) (w 0x4411785bf01fa 0x8be244800b000a 0x824138825307b1 0xd5415e836d04e6))) (q (q (w 0x15f430289670b5e 0x8bc2e2854d0bee 0xc0c008806d03fe 0x4c18082c303a6) (w 0x7ec33184890016 0xc04168821f0a8a 0x4c008855d0652 0xd0c147833b0016)) (q (w 0xe9c434811f066a 0x364041813b022a 0x20c197876c8107 0x1f4041411587ea) (w 0x4ee1da81ea823f 0xd7c008821f0c99 0x73c2ed41d38106 0x87c0e984e30a8a)))))) (q (q (q (q (q (w 0x45408f857b0022 0x456041835f00da 0x73e29d888703d5 0x176c21686510bfd) (w 0x138c32641d380da 0x4ec30441d383a6 0x73c0e985fb0c5a 0x7ae27189ac83a7)) (q (w 0x194409d863b0b52 0x7ac3d4413b80da 0x4ee036813b0c1a 0x4ec2ff84310fad) (w 0x73c0e9882f0832 0xd7c00583010022 0x191c013413b8106 0x14c407b84f0839f))) (q (q (w 0x10c40e7873083a7 0x73e30a8543085a 0x7ee29c80f709f5 0x8c40e7824704ad) (w 0x73e0fd810101d2 0x74c12e83a101b5 0xd0c08081fb039e 0xc04161896b01d2)) (q (w 0x12419f811f0016 0xd7c1b0813b01b2 0xca4041811506b6 0x166412386148203) (w 0x18343e281eb04ae 0x47c080853b0bea 0x36409d80e90092 0x4541b0833f0686)))) (q (q (q (w 0x406041835b06be 0xd7c080800b0e0d 0x20bc34541018106 0x40419983f10022) (w 0x40418541158106 0x19743ad83f6823f 0xd6c24e83fd0022 0x4ee041811f065e)) (q (w 0x47c09d83f10f41 0x404041835f06b6 0xa3c1688668823f 0x20c1ad835f06c2) (w 0x15ea09dc1150202 0xcc1d241cf80fa 0xd7c03681cf01ca 0x20c08f8101022a))) (q (q (w 0x20c09d832f0eda 0x1ec417f410187ea 0x20c1af800b074a 0x160a08ac3f50202) (w 0x10b42ed853f1206 0xf8c0c383dd0352 0x80c18b83430636 0x30432383f50cf2)) (q (w 0xbfc18087070cf2 0x138421385b8823f 0x122c18d84310a86 0xbfc03e811f004e) (w 0x1b400881150016 0x404041835f01b2 0xa3c16383348107 0xd7c1ac855c81b3))))) (q (q (q (q (w 0x406194806d052a 0x19ca08ac90d0a65 0x47e1fa835d06fe 0x15fa09dc339013d) (w 0x25841eb41878e4e 0x74e1fa8292839f 0xc5a0f5c3f50cc1 0xfd439b41ff87ea)) (q (w 0x8be1fa87668407 0x19ca126c3f50cd9 0xfd43b0425387ea 0xaf61fa84cc8527) (w 0xdf2099c3f50265 0xfd432442d187ea 0xc5e1fa88008617 0xd2a193c3f50725))) (q (q (w 0xfd42b0433b87ea 0xd561fa86708697 0x1ada1adc3f5101d 0xfd4284435d87ea) (w 0xd861fa888086bf 0x22b21bec3f50d51 0xfd429e439387ea 0xe9e1fa85648743)) (q (w 0x11aa162c3f50589 0xfd444b43dd87ea 0xf461fa83d087ef 0x1d0a213c3f50ad1) (w 0xfd4454446b87ea 0x13161fa865e8903 0x1ab2266c3f51175 0xfd44b144cf87ea)))) (q (q (q (w 0x14f61fa86748a13 0xe5a13dc3f504f5 0xfd425c439787ea 0x15861fa86a48973) (w 0x208a17ec3f505f9 0xfd41ca456587ea 0x8e61fa8238872b 0x10fa200c3f50801)) (q (w 0xfd415a443f87ea 0x2761fa809c856b 0x13ba012c3f50049 0xfd41c044ef87ea) (w 0xfd61fa86208703 0x18322b4c9010b31 0x24ea2c1c60b0856 0x167e01384370876))) (q (q (w 0x9542e98959047d 0x63421585410d0e 0x215c29882590a86 0x171624481b9036a) (w 0x174e14182850e75 0x12be25780830285 0xcc34c45fb85a2 0xa0c14287108c43)) (q (w 0xa0c13f864e8c53 0x18c621885cc8c57 0x18de2e684310ab1 0x12ba31ec3eb12f1) (w 0x13fc1cb463f8706 0x17221cbc3eb095e 0x94a27fc5cd085a 0xd2a2e4c045054e))))))) (q (q (q (q (q (q (w 0x191e2718643808a 0x18dc324c3eb0f55 0x172c27f842f0b82 0x18a4327c5cd0856) (w 0x18a416e85908c53 0x10ac21785cb0b82 0xb7631b84ff0b9a 0x143a0ccc1990405)) (q (w 0x20a431b459191ba 0xdc42e784f50446 0x21d41a9862b00da 0x15dc141827f0b86) (w 0x8bc1d5422385ba 0xa1432a422f8596 0x88a13fc64f0506 0x15dc2e3827f100a))) (q (q (w 0x13fc318855905ba 0x12bc1bd82528447 0x174c2e8427f854a 0x88c32784870b9e) (w 0x88611081328447 0x207414583350579 0xfac24383ff0676 0x5444c4283843e)) (q (w 0xa161f584290252 0xfac141884105ea 0x12fc15e428b890e 0x1f1a15ec283090e) (w 0xfac15e828f0552 0xa3c28342838506 0xaf41458283082e 0xfd412f83d08507)))) (q (q (q (w 0x6040e1428b88de 0x11c28942bd8ed2 0x2ec11d84f90082 0x4ac094826702ae) (w 0xe0c015818d057a 0x263c3b441578232 0x63408c81570f0a 0x69a08cc02b051e)) (q (w 0x9c1f580550876 0x1644287815502b6 0xaec28f82210266 0x55e2938247017a) (w 0x9c1f6879b0e45 0x55c2c8850f02ba 0x98428f82210266 0x149c06180c904be))) (q (q (w 0x55e0a3880a8187 0xf920adc3c507c9 0x19dc099415d86c2 0x69e0b789b110da) (w 0x13cc26a80f30a65 0x1dec2ae40f38212 0xcea084c295054a 0xaac14f84e508f2)) (q (w 0x131c2d142218ffa 0x18ec2dc85870c72 0x110433e860c8477 0xa941b4838503d6) (w 0x1e4282855d0286 0x3942c3806d00de 0x26140c686d91286 0xe620a1c45304d6))))) (q (q (q (q (w 0x1b942d3429f80f2 0xb761f582e6857b 0x1df401980a5034d 0x20dc3f642f58fc6) (w 0x44155821e86a7 0x1e5439443718442 0x183424585b88707 0x211434d80f507a3)) (q (w 0x150c2828587136e 0x3d407043f58bbe 0x156c14585b9014a 0x100c1fa8027124a) (w 0x21cc05484e10a4a 0x141410e85870556 0x441c185df0a86 0x17fc036800b00fa))) (q (q (w 0x181a054c3710556 0x11421b421d86e2 0x2a410e85df06aa 0x20aa054c3710c5e) (w 0x24bc01388db110a 0xe2c17686070c8a 0xa9427c8252843b 0x172436c864d072e)) (q (w 0x8761bf821d0bbe 0x2ec18b87eb0589 0xe2412e8113043a 0xd2c322421d83d6) (w 0x87403e865d0ffa 0x12bc1c58152843b 0x9840b685a48517 0x193432386448707)))) (q (q (q (w 0x255407883d0872f 0x18321e8c5250a86 0x150c1e880f7078a 0x17bc038850487eb) (w 0x1412038c60d01fa 0x26dc49543ff81ea 0x10ee28c8638882f 0x233a220c84d132d)) (q (w 0xbcc34d44bf8416 0x16e405e858707b6 0x141403881f701ee 0x1c630685430bbe) (w 0x1e41ed82f106ad 0x89c112896c83ef 0x1b64141864c85e3 0x135619487d885e7))) (q (q (w 0x133c02e802500b5 0xfec2d140258636 0xfee369813880b7 0x150c013803701c5) (w 0x13d647285a2899f 0x13fe2c3893d0b71 0x12c224ac2230929 0x88c00044b18446)) (q (w 0x125e11184968003 0x1d2283c22311ed 0x88c38640758446 0x2de11180b68a1f) (w 0xc1a28fc2231329 0x30c2c442238446 0x15bc16f89508187 0xfcc270811d0fe2)))))) (q (q (q (q (q (w 0xb841cf81eb0c1a 0x2439c85df0a2e 0x141208ec33306ce 0x2f42c3811d08ee) (w 0x149405f83d10f9a 0x1f3c282411d814a 0x183410e850500de 0x2f42c3811d0916)) (q (w 0x1a2a08ec543014a 0x16ec326835d1166 0xf5a170c0a9023a 0xe04282860d07ea) (w 0xeac1b4807d0762 0xb8419985170742 0x262c1d5411d823a 0x3f428b83690666))) (q (q (w 0x1494254863a85c3 0x4742dc82e10176 0x150c28b83690c1a 0xeac1c0851685c3) (w 0x3bc4c3833305c2 0xc94292811d0b72 0x150c036833305c2 0xaac1d383ec823b)) (q (w 0x47429b83670996 0xe5a08ec33305c2 0x2a434542e18442 0x150a170c2e1023a) (w 0x1834183c5b901fa 0x193427183a4864b 0x474009800b0152 0xd3445e40a985c2)))) (q (q (q (w 0xb86054811d8c8a 0xb841cfc43d004d 0x612054c0a90bbe 0x1f142a94185817a) (w 0xe8607d877885c3 0x60a09dc13b10d1 0x4bc1c14183825e 0xe960a585008707)) (q (w 0xeaa03fc07900fd 0x10bc31d43a78666 0xfb60d2827287a3 0x1abc2098289059d) (w 0x100c3dd81cd090e 0x5bc15d819d07de 0x2c00781450f72 0xe9414141cd808a))) (q (q (w 0x11400581cd0c8a 0xa2610f8644839b 0x1404022800f028a 0x1ae2167c00b028a) (w 0x90c1f780a502ae 0x13340c080ed04aa 0xaec02288670266 0xfc05e81cd053a)) (q (w 0x514167816f033a 0x55409941579136 0x21ac43b81a10402 0x55c33c8201028a) (w 0x204415e41cd828a 0x157427885a9090e 0x55c1f681a08577 0x84432042bd828a))))) (q (q (q (q (w 0xaf424384c10a16 0x734040807b0576 0x55c33c81a1034a 0x3342504211828a) (w 0x63405e8211019b 0x332108c1cd0102 0x10bc1ff40cd817a 0x2f421280cd0d72)) (q (w 0x2f410880f30d2a 0x20403d8013031a 0x25d2066c157039a 0x30414e802f04ce) (w 0x1c1c34a875d0e4a 0x21ac0d080bd0c8a 0x87c0ab867900f6 0x7340a28013019a))) (q (q (w 0x5140098288805f 0x176a108c0cd039a 0x84438385450d2e 0x33410f802f0062) (w 0x19e40e6806d0026 0xbe05e814502ae 0x282066c0810695 0x13d20a2c1110032)) (q (w 0x15720abc20b00de 0x13d43be806d06aa 0x1bac2d141cd9346 0x51427042119346) (w 0x1b403a838b006a 0x38c3be80e10aba 0x8244c284930aa2 0x7b42a8861b040a)))) (q (q (q (w 0x9240ab85051346 0x84413585e90496 0x83c27b40358b46 0xfc2bd40758bc6) (w 0x5242168730828b 0x51628281450342 0x6f40d080430d71 0x1cc4216854282af)) (q (w 0x25ac2bd81570292 0x21607b808507a6 0x3dc042897d004d 0x138421784d6810b) (w 0x150a0abc6b901f6 0xa1a124c4e101f6 0x3ec26e824b8912 0x10c4013842d02ae))) (q (q (w 0x92c29f42678492 0x10c4216802704ce 0xfaa0abc1570492 0x1a42124c3e712be) (w 0x14d2125c3d302ae 0xc9c051426787d6 0x1e4449422b8456 0xa260de877684d7)) (q (w 0xaee2578131087d 0xaf61fc842f0875 0x16aa167c829004d 0xc9e12780b505de) (w 0x1f941da83d10ba9 0xe9625688288697 0x9a1f6c1cb0e29 0x2d42c743f58d8a)))))))) (q (q (q (q (q (q (q (w 0x6d434843ff8b5e 0x640f2443b836e 0x1940e9443f80fa 0x124e0de89ac88ef) (w 0x10c401381bd0289 0x141404283d30af6 0xa1c0134145810a 0x12a627c83708943)) (q (w 0x67a17bc2f70351 0x17ec39481530832 0x175c3048043046e 0x6f4306842f085a) (w 0x122c2bd82e10b06 0x9a11bc14501d2 0x51411b82e18f32 0x9f408b87d2828b))) (q (q (w 0x5162458144846f 0x17c16b835b09f1 0xe240f5802b00aa 0x11c22a42d78046) (w 0x7ac18a82d7068e 0x34c06783df0716 0x1f404c80c70142 0x8c113891f03aa)) (q (w 0x51409581c10946 0x188a069c0e9017a 0x9f406e82250052 0x98c132862285af) (w 0xc5406082d6862b 0xb5e074814501a6 0x17e41efc0290be1 0x11564c0827d044a)))) (q (q (q (w 0x894475826507bd 0xb5c22a83b5046e 0x34c07481450916 0x25432e42378762) (w 0x158416bc02901be 0x15840a243df84fa 0x9f41d883df04ee 0x229213bc14501d2)) (q (w 0xca424481cb0df2 0xf7c1c683aa87bf 0xc54455859d03c2 0x9dc123826304ca) (w 0x2f402483b1046e 0x494452423781a6 0xc5445581e10912 0x2f4123826304ca))) (q (q (w 0x4ca092c23701a6 0x49413e822501a6 0xb5a13bc14501d2 0x641468815062e) (w 0x9f40a28277071b 0x12d2092c0e9024a 0x9de12b8363067e 0x7ac04b830b108d)) (q (w 0x17a12bc25704ee 0x9de068813b0a7a 0x144c06089451155 0x2441b1833904ee) (w 0x8a412b8065012a 0x2f413e82250d3a 0x3a40a2848b00fa 0x120a12bc12501a6))))) (q (q (q (q (w 0xc542ce80b50c2a 0x9941a089810ac6 0x49412b824704c6 0x34c05e8049046e) (w 0x6427c8814824b 0x205404f82d6846f 0x8dc03e801904f6 0x4cc1c6825d0daa)) (q (w 0x49436a825d044a 0x27e06980e9028a 0x18c092c07d0f11 0x34c0748133044a) (w 0x27e0a2809f037e 0x1b4442b80f111d5 0x245423e836281a7 0x9ec21785d6846f))) (q (q (w 0x3c40a2860d00fa 0x9de021892284af 0x6a212bc48b04ad 0x9a12bc257013e) (w 0x1b0c218827784ee 0x34c12b85430d72 0x122c04f81450946 0xefc46a854484af)) (q (w 0x14ec12b82471092 0x9ee04f850d0916 0xedc1bf806b0249 0x51411380e90046) (w 0x496245809f01a6 0x6a216bc5690a39 0x9ec04f831581e2 0x124092825b05ae)))) (q (q (q (w 0x91c04f848b017a 0x9a2092c27b04ae 0x26b40de8583125a 0x1834245809f04ae) (w 0x9ec04f83150916 0x1784035809884d3 0x514113802300fa 0x9a412d80d301d2)) (q (w 0x49412b848b013e 0x150c078852480d7 0x187c2a340d38c1a 0x6a429d85310a8a) (w 0x27c24588490912 0x1f411088cc824b 0x3c406981450b06 0x27c24581a9024a))) (q (q (w 0x166405382510dd6 0x6a4424812501e2 0x122c04f80bd0092 0x9f424980d2814f) (w 0x1ac11280a704b2 0x122c0a280e9013e 0x4bc09581c480d7 0x3a4112826304fa)) (q (w 0x514245806b020a 0xd5408f84ae813f 0x4ec0048366814f 0x190c04c809d062e) (w 0x137a04ec07d051a 0x1714215858301f6 0x9f4118821d0d7e 0x239c06f82e90532)))))) (q (q (q (q (q (w 0x18c112809f013a 0x98c074812f028a 0x3c6245806b020a 0x1bf42b783ef0315) (w 0x20ac14c80f10182 0x36c06f80070006 0xa3404e80990826 0x98c04f848900fa)) (q (w 0x4ac097822500c6 0x1ac082814501d2 0x7c099409d8916 0xd9200fc07d0ac2) (w 0x7ac04d809f8012 0x37c03e801f005a 0x1ac082814501d2 0x7a016c09d0916))) (q (q (w 0x514074802d04ca 0x274245806b020a 0xe2403e8020803f 0x51407483170043) (w 0x7c245806b020a 0xc8c3a38580805b 0x7ac1b240f18c1a 0x35e03e82a701ae)) (q (w 0xb406b815701e1 0x122c0358145003e 0x139c07d8548803f 0x1f40a2402d8c26) (w 0x3a404f80a081af 0x1e6204fc0d7028a 0x10ec01380f182ae 0x4cc13280e904fa)))) (q (q (q (w 0x122c0358105013a 0x122c03580f0813b 0x12a420c82c481e3 0x6740d0840f1076) (w 0x160c09e810502c2 0x24c1c480d70912 0x3a413e80c7013e 0x3c401381b9003e)) (q (w 0x1ac0828145013a 0x1ac0ab40938916 0x175a049c09300d7 0x10b42178609095e) (w 0x24c04a806b0c1a 0x7e00f848b028a 0x1ae02e82e300a9 0x25ac05c828d062d))) (q (q (w 0x1f41d14093803e 0xf1423580eb0542 0x1b3a049c01f0126 0x263c01380690232) (w 0xdec02b805f007e 0x3ac07982030056 0x3a404983e5070a 0x7a43474095803e)) (q (w 0x100c322409d8056 0x254003815f0012 0xf941c280f3061e 0x24c00f80e9090e) (w 0x9c21e81068127 0xac02b803f0082 0x6405c80e903d6 0x24c4b580958d22))))) (q (q (q (q (w 0xa84378409f803e 0xac01481d30266 0x3c632e805681af 0x26c050806501ae) (w 0x1f400c809f087e 0x24c4b580b90d22 0x1e2a049c01f01d2 0xa34262409f81d2)) (q (w 0x3a404f869107ca 0x74078409f803e 0x25ac07983e5098a 0x27e00f80e9013e) (w 0xb0424e821b0569 0xf2c26282a1003a 0x3a44b580f307ca 0x8200ec093003e))) (q (q (w 0x861f284c501a2 0x28404d806501ad 0x843488019087e 0x3a404f801d00fa) (w 0x6411b401d803e 0x7407580ed00fa 0x182200ec01f01d2 0x7c04a40218432)) (q (w 0x1a3a04ac01d070a 0x9c4c7811900d2 0xdec02b805f007e 0x80c079802b0902) (w 0x3ac074896b003a 0xbaa02bc01f012a 0x30433c82d3010e 0x60c0e18133013a)))) (q (q (q (w 0x6c00380030ed2 0x1204015830f00ae 0x3ac079837b0406 0x24c00e809512d6) (w 0x1a4200dc01f01d2 0x2400f80f30746 0x1cd41b0401d800a 0x1400e801912d6)) (q (w 0x1600d801f0012 0xe7a004c7fd0c89 0xfbc20181e708de 0x4c00888bd1242) (w 0xcbc1a181890012 0x10943ce865d065a 0xc7418d84c506f6 0x3cc243831f06c2))) (q (q (w 0x6c00f80e901d6 0x68c0aa85088013 0x7fc32240138342 0x1f404d80650ffa) (w 0x6c00280e9070a 0x1f41c282370012 0x2600280e90012 0x6e499842b0649)) (q (w 0x55447885090846 0x1fc400a806b0026 0xa3432e836503a6 0x10fc050809b00ca) (w 0x1a4405c800501d2 0x7c004896b00fa 0x141c5848c800b 0x1600f800912d6))))))) (q (q (q (q (q (q (w 0x137a004c369095d 0x9a00ec8d901f2 0x3e4387401f8086 0xf4c4994057888e) (w 0xf54154855e80d3 0x21e29e897a80d7 0x17c005809900ca 0x89c0e0802300aa)) (q (w 0x1a413282630c32 0xe642fe405581d2 0x74c19e83ab08ae 0x158c0058059056e) (w 0x97405e80050aba 0x99413186190382 0xd1c036836900d2 0xac05180990456))) (q (q (w 0x15406a80cf0192 0x99430c82270046 0x8e03480e904c6 0x89413e81bd0db1) (w 0x128c07480290c32 0x232014c0690046 0x13ba005c7890016 0xc2c005402b822e)) (q (w 0x186403180df0056 0x8c25180e9022e 0x123a005c02900d2 0x312015c30b012e) (w 0x37c1d8802b0f3e 0xdbc01480e9021a 0x142ae82290c66 0x2c1128619037e)))) (q (q (q (w 0xae03480230946 0x194048808700bd 0x89430c81bf0056 0x8c25180e90016) (w 0x140a005c02900d2 0x17cc125800b010a 0x8e1b784208017 0x12bc45e40298bda)) (q (w 0x1fdc2ee402b8d16 0x2c317828b00ab 0x242c015836907e2 0x16647a80a68057) (w 0x14dc3b5836900a9 0x18bc005833300fa 0x73a015c90b0056 0xac45e84af06d2))) (q (q (w 0x18d2015c00b1216 0x17f402ac00b0f02 0x17e01585ed0046 0xac2f6800b0ef9) (w 0x1a605e85850a82 0x2f42c287510b41 0x21e01585ed0a82 0x65400084a507f5)) (q (w 0x2b405881f5029a 0x17b403c800b0efa 0x72c2a785410056 0x21c05e85850b42) (w 0xd5c15783da810f 0x2361de85070a3e 0x17b400580870fc5 0x150405e85850056))))) (q (q (q (q (w 0xf5c0158028810f 0x2c1eb40298016 0x44c12e81d68123 0xa41d883bf0a46) (w 0x21c31a8069014a 0x6e448f4029817a 0x3740be861902e6 0x97405d81d10486)) (q (w 0x9f2034c1130f4a 0x1fd2043c2270372 0x21c30c81b502fa 0x125c3be40878226) (w 0x3640e982ad0a0e 0xeac1d685dd0127 0x19404380271086 0x153c06d80dd00c6))) (q (q (w 0x17b403c800b0c2e 0x150405e85850056 0x148c03485a10226 0x17c01483b1077e) (w 0x17741988092810f 0x9c42183ab075a 0x1e400586170a9e 0x144a049c3b10bda)) (q (w 0x12240ba84bd0ac6 0x98c30c80930372 0x2f42c2808704ca 0x1a42d0802b0a82) (w 0xa41d883bf0a46 0x1e4005898700be 0x2f42c2802b0bda 0x8c04886350a82)))) (q (q (q (w 0x152011c02b0bda 0x140c244863306f2 0x124431940298046 0x140c05e85850912) (w 0x143c030402b8046 0xde4107800b0a9e 0x161403784890c66 0x2b40118503017a)) (q (w 0x18d4015846308c2 0x150424486330eea 0x8c28180bd0b0a 0x110c3d2402b8016) (w 0x16142a0802b0b42 0x140c2448633017a 0xa42fe85230046 0xa41df86348053))) (q (q (w 0x1224319837907ae 0x8e00580230a06 0x9a014c84309ed 0x5a4013402b9322) (w 0x17e436802680ab 0x9a030c6510c05 0xbd4013406990b2 0x21e173802680df)) (q (w 0x2461f582910dfd 0x9a049c3cf004d 0xd340134095834e 0x82c4a180e4812f) (w 0x276105869e8137 0x129a04fc24f0ae1 0x222a051c139092a 0x6b426040c18066)))))) (q (q (q (q (q (w 0x206c1b78348818b 0x33e0ec888c8193 0x93c068c2fb04e1 0x7d206ac58d076a) (w 0x1a042f540d7826a 0x16dc34185a081b3 0x169a06dc5fd0b0a 0x1492030c07900c2)) (q (w 0x4c41440dd85b2 0x18ec215863481bf 0x3c60cf802681d7 0x37e0a383a501bd) (w 0x16f42c583e90c81 0x41603684c281f7 0x1942086c3b505dd 0x3ea082c24f020a))) (q (q (w 0x4342c640fb816a 0x8842ae410d8afe 0x384089c06d00f2 0x157208cc0b5022f) (w 0x131c2f240098012 0x16ac2c985e30af2 0x4963de80de823f 0x9a095c36f0f85)) (q (w 0x157209cc18f020a 0x4e42f2413b8d02 0x5561f5873e828b 0xf4206fc08101bd) (w 0x4164848027020a 0x57e2bc83e90bc9 0x4164c481050289 0x2d42c383e90c75)))) (q (q (q (w 0x57c21781051312 0x1f940828989016a 0xda42578594820b 0x8143ed8810828b) (w 0x168c2cc81450426 0xfc420c86c682bf 0x5860bf80cf0086 0x21540b4c02f004d)) (q (w 0x4142d1815f0862 0x206040835482bf 0x133a0b9c4310941 0x4920bac0b5050e) (w 0x12ec44f41258086 0xe6401d83b300ee 0x157440d868d07ae 0x9c21b88f50102))) (q (q (w 0x18342a88175024a 0x157203bc0b505da 0x84c1b4836f095e 0x4140b980768103) (w 0x5cc2ff407782be 0xf5203bc10500ee 0xfc2092c1750636 0x10c401380cf005e)) (q (w 0x1dc0af812502e7 0x209c3024125820a 0x10c4013816109b2 0x57c03b81250bfe) (w 0x23d40e64077820a 0x4142c385a3130a 0x84c2cc412580ee 0x3ec0afc145129a))))) (q (q (q (q (w 0x5860828077024a 0xe4418884af0f2d 0x5d610686b5088e 0x1874004c0090425) (w 0x9ca0bec4d109b6 0x5d40be817f8362 0x1444032827482eb 0x1dbc055806d0a7a)) (q (w 0x1574359832b0732 0xee435a8391014e 0x19605a8205041a 0xd541c8806d11c9) (w 0x84c2bf40ab895e 0x2ac2ae812b053e 0x5840ba804300ca 0x10c4013815f016a))) (q (q (w 0x19603b8105024a 0x15f430e820d0011 0x19430185ff0bea 0x7c2004c077020a) (w 0x3ec2d3406588e6 0x12bc15281988157 0x157419589ae81f7 0x10c17f827f052a)) (q (w 0x9c0bf84d30636 0x2ac2b9894d1252 0x41403b8009024a 0x2ac106808a824b) (w 0xe140e580648157 0x22a032c4af0722 0x2ac032855d0efa 0x1dc0828125016a)))) (q (q (q (w 0x5fc2ff40658012 0x9fc49f88e48157 0x9c05584d90086 0x17fc2be820d1252) (w 0x2403285970c06 0x9a004c10500ee 0x1d14024892f057e 0x17fc31c85050a32)) (q (w 0x1407a855d0b46 0x10bc2c940658012 0xf9c1fc844880ef 0x10c42178027019e) (w 0x24002855d0656 0x1d12055c7e500ca 0x157403b842f07f2 0x2ac02487e5000a))) (q (q (w 0x25aa032c00900ca 0x1d4203bc69110be 0x1fe403b80490d6a 0x2400280fd0aba) (w 0x217c282407780ca 0x3d40b980ab938e 0x33e004807700ca 0x4164e382390a09)) (q (w 0x10c4d6412581d2 0x134c278812b804a 0x12402b88e482c3 0xc6c021876e80af) (w 0x2d4218802700ae 0x1e409280cb02c2 0x3a419580cf0092 0x3d407780f90aba))))))))) (q (q (q (q (q (q (q (q (w 0x1941768009000a 0x4ac27d405780ee 0x15c2ff89710f7e 0x3a407a806500ee) (w 0x263405340098012 0x13cc135855d00af 0x16c40c2857507da 0x1aec2c783ff0b5e)) (q (w 0x16dc07d813a80cb 0x1940c285750856 0x1962c785af0d76 0x1de00481850b71) (w 0x1dc024845d0b7d 0x16e403280050aba 0x242d7858f0b7a 0x9c02386a28013))) (q (q (w 0x22f203bc43d00cb 0x177c03b85870232 0x1de00485ff0b46 0x192065c3eb0d45) (w 0x10bc03b40658862 0x15e408b88bc819f 0x1dc03280cf1236 0x23d413f40658012)) (q (w 0x18bc37a843680ef 0x32c4d640cf82aa 0x45c37a89ac822f 0x33e0328009019e) (w 0x168a035c04300d5 0xa0c067806502be 0x4642c341178012 0x45e08b8009019e)))) (q (q (q (w 0x241f587ab00c9 0x15fc35982128257 0x45c09589ac82ab 0x1b5a095c855022f) (w 0xa94035c06b008a 0x57e0a18027095e 0x18340af84ff0ab9 0x2d408b80cf00ca)) (q (w 0x1641dc415f8256 0x164109843480b3 0x1e3a02cc4af06d2 0x187421a4161841a) (w 0x1642ae816102aa 0x33c032815f0692 0x1e3a02cc12b022e 0x16403b855d0d02))) (q (q (w 0x33c03281170256 0x54c30e855c80b3 0x17fc14183eb0bea 0x1642be85eb0c06) (w 0x1660048065019e 0x163c2d780090231 0x19602c80cf0aea 0x19403bc42b0b6d)) (q (w 0x41a02cc0590b72 0x22f407e82830c1e 0x852032c0590012 0xfac2d682a308ee) (w 0x32c17040cf86be 0x16407e80090506 0x18342158932822f 0x45c02c811981fa))))) (q (q (q (q (w 0x3e421584de8257 0x55447f82f282ab 0x2408b812b0156 0x2ae032805901ea) (w 0x195c067813503e5 0x183435a8431004e 0x3a4141896b0d22 0x19407e80090062)) (q (w 0x142ae80ab0092 0x10c17940ab80b2 0x3a44e38505004a 0x92067c0f50062) (w 0xbcc00e85030086 0x2ac08c80cf0856 0xc407480f500ca 0x1af400ec00900b2))) (q (q (w 0x2ae141814080cb 0x42401986890499 0x2ac024807901ce 0xfac34885b106de) (w 0x16f41ff80090506 0x164002855d003a 0x742dc807700ca 0xc141de83d88013)) (q (w 0x16611782c4803b 0x1961b7867d093d 0x1f5203bc4310b45 0x1f5401340ab859a) (w 0x39e3d58978819f 0x29402b410987d6 0x12bc152838907ba 0x1234017839e822f)))) (q (q (q (w 0x177c01789ac8233 0x11ca08cc48d0232 0x834472806d11f2 0xd144c4848d0116) (w 0x1e4204412b8232 0x4ac2ae89890116 0x4662468119068a 0x226414281291139)) (q (w 0x2084165814b043e 0x24065c0cb07d6 0xcc413341298232 0x4a4217823a8257) (w 0x117a08fc129023e 0xc02094c46b06fa 0xeb415480a5131a 0x123408f82cd0252))) (q (q (w 0x4a635e811f8012 0xb343ea89ad0b71 0x47e004811f0252 0x47c08380fd0c1d) (w 0xa6c18c82f8820f 0x20c00c81668253 0x4a418b866b0752 0x3a40048107059a)) (q (w 0x1a4405c896b000a 0x39c0834019823e 0x66004801907d6 0x39e184842f138d) (w 0xb343ea89ad0249 0x47c00c80f50232 0x39c08f41078012 0xd7c173838681cf)))))) (q (q (q (q (q (w 0x4ac073836107ca 0x6a41e280e90196 0x2408f80ef0032 0x7fa065c10707d6) (w 0x32c335849f0662 0x640d483c5020e 0x6608f800901de 0x1f544d640cb8d7a)) (q (w 0x242dc80cb059a 0xdd411140098032 0x6600e83770962 0x76319842b0c71) (w 0x1b43008987074d 0x32e25783330ed6 0x18e2073c07912c9 0xe0421341078862))) (q (q (w 0x22f208cc3c10786 0x10c17e411f8012 0x4641fb856e82ab 0x131c0754119895e) (w 0xa1c36c401d803a 0x26ec08fc009023e 0x586321802682bf 0x159201fc03f004d)) (q (w 0x47c2ed4045808a 0x384036864282cf 0x131c02641738c8a 0x1a2c0cb848d005e) (w 0x47c0b3815f0c9a 0x189a017c11f075e 0x1484479802508d2 0x3bc07c80e906a2)))) (q (q (q (w 0x10b408240258c8a 0x198a012c645004a 0x9401780fd023e 0xbc07a80e9023e) (w 0x2322012c11f075e 0xc5c220402f8296 0x1104445805881f3 0x9a07cc40b01f2)) (q (w 0x3e4019803d01be 0x3e633283ac81bf 0x16605280591095 0x28e0a681230145) (w 0x7d2082c2dd0b05 0x72c47280ad0146 0x19405e878e8147 0x2b605e858b0aba))) (q (q (w 0x4d403f411f879a 0x1fe01184370dfa 0xcc03f89870ac9 0x15740568079023e) (w 0x2b605e856680ff 0x1fc08fc48b0b05 0xcc38185648247 0x1fc05681230fc6)) (q (w 0xa1c21b407f8aba 0x8c245860a8247 0x8e03f81090246 0x48c2d0806510f1) (w 0x8e2ae80230b4e 0x19601183f10729 0x1d5403fc0c106b5 0x19416682b30e0e))))) (q (q (q (q (w 0x19601184af054a 0x4641f580cb0b05 0x2f4011806503c2 0x1f8c0ca81f48047) (w 0x10f42bc80790396 0x2f41204065817a 0x2c405140c187a6 0x1e41fe877d0147)) (q (w 0x8c060802300ca 0x16540fb40658aba 0xf4c03285930ae6 0x1962ae8023017a) (w 0x28a058c0bd0eb1 0x24bc051c77d00f2 0x19443c855d0162 0x21a032c02307fa))) (q (q (w 0x2c64978087808e 0x16424b82ad0961 0x1a4a060c54b0bb2 0x21c415587fd0236) (w 0xeec06084070066 0x17940d783b1077a 0x24bc01388bd0bbe 0xf4c4cd80b100ca)) (q (w 0x1382060c02300da 0x6424b83f30512 0x10bc2a8861b0c76 0x266c49780270182) (w 0x162060c02307a6 0x7c42038075051a 0x6e42094059917a 0x21c4155828d0d26)))) (q (q (q (w 0x164019847100ea 0x177c2f281af0762 0x1944978027057a 0x2c405e87590396) (w 0x30401183d31336 0x6424b80e080b3 0x10bc2a8861b0c76 0xf4c4cd80c100b2)) (q (w 0x192c4b740198046 0x192c329405986d2 0x641b48059085e 0x8c058806507a6) (w 0x189200cc0231312 0x8c00c80598916 0x2f435987268033 0x18e2032c3d30047))) (q (q (w 0x28a03ac5ff04d6 0x157403280750862 0xfb402b850480cb 0x1daa02bc9a30c72) (w 0x10c4d240758e36 0x28e25787290d56 0x14b444280d71069 0x1f409880a30832)) (q (w 0x10c4013807500da 0xf9c1f881cb00ae 0x19425781530722 0xf4c00c83fd017a) (w 0x19647685a880af 0x169c2cb81450b46 0x15e1e9801900ae 0x8e1e980190045))))))) (q (q (q (q (q (q (w 0x9c21889a30ef9 0x192406c40758aba 0x642ae802300ea 0x1ac2ab402380ae) (w 0x12bc152815307d6 0x15c1e980190046 0x1ae3d580268047 0x21542d183eb0862)) (q (w 0x432011c0570046 0x2f42bc857d1296 0x6bc2f2405787a6 0x266c1a582ef0bbe) (w 0x8c3f280b507a6 0xdbc03040758032 0xe74194879c80c3 0xda4030855d0696))) (q (q (w 0x1f9402b80b500ea 0x8c4c480190046 0x15e4089898280af 0x15c043843d0e46) (w 0x8e00c80bd0046 0x9c21882f30c19 0x21540a9813a80af 0x17d2030c5eb07e2)) (q (w 0x1daa03ac6810916 0xfb419484fd00fa 0xf9c07d8611089e 0x72c03a855d02a6) (w 0x6401180ad00c2 0x1e3a030c02310f2 0x157203ac57f0506 0x8c0308075126e)))) (q (q (q (w 0x36203ec0bd0032 0x1d42ae807d0506 0x18405e80190046 0x54c1f5811e80eb) (w 0x1d6030802300ea 0x1d442a82830b31 0x6603080230032 0x6600c802300b1)) (q (w 0x127c006875b00fd 0x8e36c82cd0936 0x126a00cc4890031 0x10c430681570082) (w 0x1b6401380190916 0x122c40d83988083 0x1e402084310bfe 0x142ae80bd0092))) (q (q (w 0x282020c0270032 0x1c006895b04a6 0x102006c4050022 0x2ac1f840118912) (w 0xe62020c0110f56 0x1e42f585830192 0x2f402480050aba 0x4cc4c0841c80b3)) (q (w 0x10c49181a1027e 0x17d40ab81fb037a 0x1bcc20d406181d2 0x10c32b89230852) (w 0xb203ac0050aba 0x2d403a841108ba 0x124002855d00b2 0xb602c8061017a))))) (q (q (q (q (w 0x146c21982f71091 0x1942cc402d805a 0x169c2cb81450b46 0x2574030851a80cb) (w 0x72c02c802d07ce 0x124002855d00ca 0x10400880bd0032 0x24bc008c48b0912)) (q (w 0x1061448156805b 0x9c00880190c4a 0x1b72008c48b005a 0x1b62016c4370016) (w 0x4ac0aa40598c7a 0x16408281570016 0x6405e84890246 0x77c242400b8022))) (q (q (w 0xd7c22c81d50d3a 0x3dc0ab85050242 0x155c36c80570862 0x1407480bd004e) (w 0x160a02cc0110032 0x2c02c86490082 0x21f2005c0110032 0x24bc0ab8027037a)) (q (w 0x6400580470c4a 0x1a2c005c48b0022 0x6636683008023 0x2d4322804502f1) (w 0x106008800b014a 0x104026817308e9 0x2c326800b017a 0x10c38487068083)))) (q (q (q (w 0x2c0ab8645037a 0x2c32680410022 0x26ea008c00b0cc6 0x1c02e83030f26) (w 0x684244819706de 0x19340bc81bd0086 0x2c07481570c8a 0x4402080050aba)) (q (w 0x176a008c00b0cc6 0x2e24580110016 0x13a416382df0add 0x10c4250853e8023) (w 0x2c2448543085a 0x10400586b88083 0x10632480268017 0x9a021c1bd004d))) (q (q (w 0x5bc013404582d6 0x1660a48026808f 0x9a02ec13d004d 0x67401340618d26) (w 0x1d60c6817080cb 0x9a03ec147004d 0x6dc013407f8376 0x28e0c686d8810f)) (q (w 0x9a055c717004d 0x195c01340ad8e32 0x3061ae80268163 0x9a064c7ef004d) (w 0x1ee401340cb8fea 0x3de33c802681af 0x9a082c8dd004d 0x63444e41098d46)))))) (q (q (q (q (q (w 0x4664618026821b 0x25e208dc18d0d95 0x12dc013411f831a 0x48e45980268243) (w 0x9a098c23d004d 0x7f401341359326 0x4f60f780268277 0x9a09fc9b5004d)) (q (w 0x1004013414584aa 0x5264588026828f 0x9a0a5c4e3004d 0x12c013414d8336) (w 0x54e0ed80268097 0x167a0abc52b004d 0x634179415f831a 0x47608e802682cf))) (q (q (w 0x9a009c013004d 0x10ec013416b8a5a 0xb60c6802c82df 0x8a02bc18d00ad) (w 0x640134023831a 0x9e0aa80268033 0x19aa0aac0050ab9 0xc5a0b8c11f09aa)) (q (w 0x4a60b882cd0252 0x150a05bc0b7024d 0x14fc216800b004a 0xeba093c00b004a) (w 0x1a7c31641718016 0x18ea0b9c00b075e 0x176c0b9842d0d42 0x235c00583af0cc6)))) (q (q (q (w 0x5e41da80d082e7 0x26e400583af049e 0x235c0b988fb006a 0x2c33183af0c8a) (w 0x152201ac5db07de 0x235a0b9c543120a 0x2c33183af01fa 0x49c243803502eb)) (q (w 0x1594381855c806b 0x151432289c302ae 0xc4c0bc4157806a 0x15144dd824f02ae) (w 0xd42ed81710cc6 0x63c2ff403588a6 0x121c0934157920a 0x49c2438175006a))) (q (q (w 0x5d616680ce806b 0x1ae20bcc4a10069 0x5e400580350012 0x163c49485a282f3) (w 0x5f600581790b4e 0x5fe005826d02f1 0x5e4106819104e5 0x5e4083817f02fa)) (q (w 0x5fe03b817882fb 0x112c2ff83e7023d 0x10c44978519089a 0x5540bc817f0396) (w 0x41e0bc810702fa 0x13b208fc00b0ff1 0x59405b41798f6e 0x8241038233046a))))) (q (q (q (q (w 0x54409940b78d3e 0x54605081e50dda 0x2c004810708b5 0x12bc3124009806a) (w 0x13f400480350716 0x72c00585b10e26 0x2c13641078b32 0x12fc32581dc82cb)) (q (w 0x2c4c486b90d7a 0xd400482d10bf6 0xb3403a841e82fb 0x5fe0ba803480eb) (w 0x9c40d288e901e1 0x3f403c823302c6 0x1af435c824f0396 0x5fc312810f1312))) (q (q (w 0x24ba0c1c55d0016 0x60e0c1807580ea 0x33a0bec42902fa 0x61601a817d0596) (w 0x12fc0ee838b0c95 0x6264c486bd0d72 0x60c01a80090016 0xfa435e4183830a)) (q (w 0xeb4052810f1312 0xb6c37082e509d2 0xb2c01a800b0306 0x1d603a818382fa) (w 0xb6c37084e9125d 0x5f401a818300ea 0x165c1da849880eb 0x227a0bec5990b52)))) (q (q (q (w 0x1eb42a486050642 0x5f40e5800b1272 0x1d445181630aba 0x60e4ae860482c7) (w 0x236062808d01a1 0x153449f826f040e 0x15742ff85f70a72 0x924062c24f03da)) (q (w 0x24dc29d41858aba 0x157449c8183030a 0x2c0b183e70396 0x1574161817d006a) (w 0x7e41cd416380ea 0x25cc195889f016a 0x2c161817d02c6 0xf6205ac55d00ea))) (q (q (w 0x3840598281061a 0x33a059c2ed00f2 0xd400485fb016a 0xc9c0688210816b) (w 0x43c35e86b90696 0x262400587e50c4a 0x58e05a807501a3 0x1af40c1c0fd0d71)) (q (w 0x2c05a81630c4a 0x58e2228598816b 0x19f20c2c00b1181 0x12bc355810706d2) (w 0x3142fa4107806a 0x24e4062c6810c0a 0x2c0c281070aba 0x2d405881630592)))))))) (q (q (q (q (q (q (q (w 0x2c058869100ea 0x2c35e40b5816a 0x60e0c186248317 0x2d4068c0d10316) (w 0x72c05b40b580ea 0x16e431d85ff049e 0x1dc21885510c36 0x10c419240b78016)) (q (w 0x2de05b800b031b 0x61203ac075016a 0x17ec05882c9020e 0x157205ac009006a) (w 0x2c2c780b51272 0xdac059410782fe 0x15741eb817d06da 0xed405885fb0a62))) (q (q (w 0x16642d4859702c6 0xd420a859b0b46 0x1572058c17f0012 0x9dc46040b3818a) (w 0x2c408380750166 0x2c6005817f016a 0xd40588023016d 0x2c403b816502e6)) (q (w 0xd400481890047 0x152c04640778016 0x81c03c842f0bb2 0x6ca046c24f04de) (w 0x186c2ef84c10742 0x81c104808d0aa2 0x1ae4127807904de 0x43c03b855d02ee)))) (q (q (q (w 0x8c4c486bd0c4a 0x8c497800b00ea 0x1a4409480b88047 0x5d408f81cb0016) (w 0x62c03bc0350046 0x1de03b80230306 0x1a440b7801f01e1 0x8c03a800b008a)) (q (w 0x342011c077016e 0x24243802300ee 0x10c401a80410047 0x59402040458b46) (w 0x25fa03ac0350046 0x114020807502ae 0x105446c83eb11f6 0x3e2022c0350046))) (q (q (w 0x74a03ac2cb130e 0xfac09580750276 0x8c20a88d90226 0x1f9203ac1ed006a) (w 0x262408980750ca2 0x8c20a88d9008a 0x116022892f006a 0x4bc14784290219)) (q (w 0x99c22c81d5066a 0x1061f588fb0082 0x7b402280050d7a 0x1d601180350016) (w 0x236403a80fd0c49 0x8c0028041082a 0x121c02281ed006a 0x2634580058012))))) (q (q (q (q (w 0x1445e83f100d5 0x121c01240238012 0x2c00d86c3006b 0x1405180228083) (w 0x11600288548047 0x1d6152875d0bf5 0x1403bc4a11179 0x2c61c584ae811b)) (q (w 0x14051808d0011 0x2c00280fe811b 0xe3c198834e8167 0x9e0138465078e) (w 0x140a05ac00501d5 0x22f4058809d813a 0x6a42f38456816f 0xbf401384650662))) (q (q (w 0xcdc260401f803e 0x10ac45e800b003e 0x2340598009016a 0x7e0028023008a) (w 0x140f6800b01b5 0x7c04e40b98856 0x10ac05b855d0172 0x2340598009016a)) (q (w 0x10ac46c8005008a 0x20f200fc0090046 0x1643738027058e 0x39c4e180dd019e) (w 0x36445e80b10aba 0x23401180b10aba 0x1445e80450012 0x2402d85048013)))) (q (q (q (w 0x150c00f80b50166 0x28c0028583003e 0x18843ae4009800a 0x17ec152850b0a92) (w 0x2c00d401f8162 0x112004c009000a 0x121c00280b3003a 0x1600280410012)) (q (w 0x1ec1674009809a 0x14ec0408205137a 0x14bc2a185470a66 0x49c0058025000a) (w 0x260048053003b 0x15f2011c1750f1d 0x161c2bf802301aa 0x1400585750ae6))) (q (q (w 0x2600e80530012 0x1400481410091 0x2400580348013 0x5a400ec0050a5e) (w 0x11fc00e40098012 0x150c21880098012 0x163200ec00b004a 0x161c0248573120a)) (q (w 0x24002800b0aea 0x1ae2004c01d00a6 0x76004800b004a 0x8e00480050eb1) (w 0x96011808902e1 0x24322809f1311 0x177c06f802e804f 0x26fc038402f8012)))))) (q (q (q (q (q (w 0x4e43f28027005e 0x43c4c486b90c8a 0x2400e8023004a 0x2445e8009125e) (w 0x8c243801c8047 0x2600486448047 0x9618384870c19 0x2c00489bf12d5)) (q (w 0x7400280230092 0x62002c01d090e 0x1402382cd1386 0x16cc00240098c8a) (w 0x760e880048017 0x12011c2590009 0x5b4002402784be 0xd60238004805f))) (q (q (w 0x12020c0bb0009 0x8fc002404584ba 0x16e1218004808f 0x12038c2450009) (w 0x984002405580aa 0x206233800480f7 0x12044c0d70009 0x17c002408d81ee)) (q (w 0x276432800480bf 0x1204fc3930009 0x41400240b38a52 0x2de45c8004816b) (w 0x1205cc5890009 0x48400240bb8b4a 0x33e0918004818b 0x12015c02b0009)))) (q (q (q (w 0x6ac00240d18262 0x35e085800481ab 0x1206cc17b0009 0x4fc00240db827a) (w 0x37e0a2800481bb 0x12073c1470009 0x4b400240eb86e6 0x3de0a5800481e3)) (q (w 0x1207cc14d0009 0x19dc002404b8096 0x3fe0a9800481fb 0x12082c1e30009) (w 0x25c002408f811e 0x30e0618004812f 0x1204ac0950009 0xe0c002406f80de))) (q (q (w 0x42e1cb8004820f 0x12054c0a90009 0x2b40994005823a 0x1a2a02fc0fd00be) (w 0x270c06640098012 0x37c34540cd81e2 0x43601a868a81fb 0x134037810b0ab9)) (q (w 0x270c444404d91ae 0x134345410b8232 0x3f61f780fc809b 0x39c010842d060d) (w 0x2408540219386 0x1914086804d0042 0x136037855c8043 0x262010c0210cc5))))) (q (q (q (q (w 0x27601a80f7013a 0x37632e80dd06c9 0x39405280330129 0x83404940e581c2) (w 0x33606680208127 0x42e00483ef0112 0x42c05c80c3017d 0x260108009006a)) (q (w 0x2600480cd04f1 0x861e083310755 0x1e0c2ae806f0229 0x37c228848b0116) (w 0x91c0388009012a 0x1a2c07e810d00b6 0xb24149806680df 0x1c25c8133009e))) (q (q (w 0x23407380ab00e6 0xcc0b080ad0032 0x29400480e501c6 0x6603780f7006a) (w 0x13cc1f083e30141 0x30411682ff0126 0x174003808b0e2a 0x7408c89c3002a)) (q (w 0x6406780470392 0xd407f80fd0012 0x6634588d701ee 0xe6071877d0071) (w 0xe14462847301c9 0x69407b80dd0116 0x13e004848b019e 0x231202ec48b0011)))) (q (q (q (w 0x33c0d2808b009a 0x136004804f00ba 0xe00180070119 0x1e00c804d04f1) (w 0x1a541f0815101e5 0x464001801505fe 0x2407b848b1386 0x1e01a800701d2)) (q (w 0x22ac04c807f01e5 0x9c063807b016a 0x1c322401581d2 0x1e00484870d16) (w 0x1e00381690011 0x2603f8087013d 0x1284003c0070d15 0x314013c8bd0033))) (q (q (w 0xfc40358006809b 0x13e01a88bd006a 0x176003803500ed 0x164032400b8016) (w 0x1c02e805b0302 0x324007814e80cf 0x74033813300be 0x174003800b009a)) (q (w 0x7600c80048017 0x104a026c135000d 0x1641a98061029e 0xe42ae406781ee) (w 0x1f5c00780670d72 0x1c06580f900b2 0x6402e800b014a 0xac01188aa80cf))))))) (q (q (w 0x19e03380268047 0x122c2bd80030139 0x9f4023804303be 0x37c45580b50046) (w 0x3a4003816b0056 0xa7400a80ba8047 0x32c07c80f70006 0x8c00380410112)) (q (w 0x6a407786bc8007 0x8c00180ed01b6 0x64033805d0016 0x226a001c01d004e) (w 0x19402d8181016a 0x4241f8808d006a 0x2e003800300fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216056316706826),(1,16644489262),(2,13825359918),(3,1884206),(4,824257149978943534),(5,136349777551406),(6,5050891987919362433336825118695577),(8,8523382168583600185458),(9,833264898251276334),(13,128657894408225),(15,75264155635160447598469175),(16,1013430326977052786),(18,136902083477537),(20,62265287732038586954088470),(22,128657893220385),(23,15772000427),(24,105563586183201),(26,15771983918),(27,79172353777679),(28,62266394973562410019053594),(31,9731956782),(32,14698127515),(34,12953559197),(36,12214255649),(37,8523418179786486661166),(38,13892927534),(39,11476557870),(41,16711803063),(42,11611234350),(43,119854418624559),(44,15503515694),(45,12617859226),(47,93468824289326),(48,127558852591662),(50,96768433111086),(52,1121523314097201198),(57,117659959230487),(58,1121523315238363278),(62,127005875298350),(64,136904365744242),(65,14161666199),(66,6509830169),(71,1058466873409642653),(72,4766938221730504733202942062174230),(75,129208119345198),(77,19647073922272608892690454),(81,1916975),(83,1040449725315358862),(84,14429339760),(88,1121523315238363289),(89,136903292002418),(91,120960977551517),(93,846776797584769139),(94,1581239),(104,824257148502597678),(105,123155772211233),(106,12281856078),(107,136901547188390),(108,100615649935474),(117,136904835522726),(120,14362992823),(121,105563317993505),(125,1058472921126330575),(128,14161600663),(129,7600409874877156548640),(130,12214747190),(131,1058445979601313907),(132,1117019716348993582),(139,581901642010853766051817324575),(141,7600923284684316868630),(146,8301967183852796649496),(153,12081004712),(155,3800421123141765816351),(161,614080828111832955135581224991),(164,113811265994798),(170,704545),(172,127005874454574),(173,8302021240248908120221),(174,8302025743848803926161),(175,7650795550),(179,123709688791087),(180,129207717257262),(188,71032915316054894205812850),(195,8265123229802110042144),(198,123158187597857),(233,14228750536),(293,9664471073),(310,12885426223),(321,1058472921126355058),(329,123709622419609),(331,1468229558850879559),(334,105565264421008),(349,614089292400855664595276783768),(362,1058459725644046478),(376,869296444452053104),(388,927847086018904097),(413,9150643533479386071154),(424,8486367044206531452959),(431,1058472920589369458),(432,123709286916241),(440,129208120172658),(458,127008761372879),(486,963800558974787598),(501,129208120270962),(504,15705333875),(506,1044962120432017454),(523,62266394829447222949838879),(553,1884207),(557,129208119345182),(566,4169256924873861890073),(573,614088081740830405415163560081),(593,869298093518168209),(597,1121520566325100658),(599,127008090284239),(612,1017933926604423282),(626,1058473471284658290),(650,129208187412594),(652,66528306159728),(682,391830761847857166),(686,1753174),(693,12214255663),(694,981902930159788147),(765,1121523315238363340),(771,1917007),(799,1121523315909517519),(802,1884366),(812,128653061382168),(814,14497276047),(831,508942495779250208),(840,123158188392481),(844,292764214429425678),(860,1687582),(865,1916958),(883,127007553347726),(893,4464575984431777832985),(896,1116998272919207993),(898,544999332492271641),(913,15705161775),(958,391843406298734618),(960,563003285842886688),(1003,93469629595694),(1009,391843406298734606),(1011,1121523315976560841),(1037,1117015867252408409),(1048,1058472920723611790),(1053,15503999119),(1057,355810211233259542),(1109,124806650757288),(1136,1008919572671488015),(1143,8043343427669947252768),(1145,1035911484024561697),(1149,129207784661199),(1160,65892065542198983366279192),(1166,15436726319),(1171,3579060206901097914393),(1175,1687599),(1178,981870488190181403),(1184,436884901741330463),(1197,75263491412736369298186390),(1205,123158188458017),(1206,98967590600816),(1214,385054),(1215,1015855),(1218,1116998272918880313),(1241,7084369463003828191246),(1249,13892706350),(1254,128655745876015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x5a4102869104e5 0x2400580d10402 0xd4032804b034a 0x1f40ac80bd07e2) (w 0x2600380030212 0x241f5860701a9 0xe00380030212 0x71c14e81810175)) (q (w 0xfc00780690912 0x13c02c87d700ca 0x12004c0070006 0x15409980690552) (w 0x2e00380090006 0x19403481811155 0x17c02c800f1076 0x1c001800b00b6))) (q (q (w 0x66005804c802b 0x19742ae80390d85 0x3c01f806108f2 0x2c00c80590fae) (w 0x25c0018015014a 0x121c00d80070012 0x2404b80030912 0x14414e400b800e)) (q (w 0x5243738083002e 0x1402c82a91386 0x2c05980070912 0xfd2002c0090006) (w 0x85c009800f01d6 0x1403e800301ae 0x162298003800e 0xaea003c0a30005)))) (q (q (q (w 0x210c0014009822e 0x3e49780028017 0x1412009c97f0005 0xf342dc80b10d32) (w 0xc21885b90286 0xfc41ca83cc802b 0xdb414b8358802f 0x183425983b507ae)) (q (w 0xec05784870002 0xcac03c85510006 0x1e441880e10bfe 0x16e40a180750aba) (w 0xbb41fe80030862 0x3c00a80330026 0x600180a3000a 0x18341b4800911dd))) (q (q (w 0x10c41e680fb095e 0x5c00980030912 0xda43828504802b 0x1e0200bc4af014e) (w 0x146430680171036 0x18e441885ff0916 0x4c00184890862 0x3c00080150066)) (q (w 0x600180a3000a 0x4009c97d0005 0x42b580028003 0x4029800e8003) (w 0x3ec004856c802b 0x40518015001e 0x3c078800308a6 0x6001897d0002))))) (q (q (q (q (w 0x26000818d0005 0x11ea00ac43101a5 0xbc44b6827d00c6 0x21412585050946) (w 0x10c4016860d020e 0x2f42448015008a 0x407480030012 0x16e407a81248013)) (q (w 0x400780030862 0x114c004848b0012 0x105a000c0130006 0x29406c40098cfe) (w 0xc42180e300da 0xc01e800101aa 0x13ca00ac00101aa 0x5e2d885ab124e))) (q (q (w 0x15e2004c0090ab9 0x2400584f70416 0x157422d8003002e 0x25ac000837100e6) (w 0x5e08d80028013 0xc00b800b0205 0x572005c00108b6 0xf1404784c906be)) (q (w 0x3a401880f30082 0x5e000828307d6 0x2424387010016 0x1914000837100e6) (w 0xc21e80d48013 0xc39180010012 0x6600083708013 0xbc099840d0a29)))) (q (q (q (w 0xfac0bc83eb0102 0x7613680028037 0x15d42da86fb0b79 0x244427e402389e6) (w 0x4431f801f0d32 0x1d401980010bf6 0x3540c384af06d2 0x17ec008863f05da)) (q (w 0x4625783690002 0x44275846d0a5d 0x1d405480331366 0x2417680d50006) (w 0xfac47d40118002 0x10c404d8504803f 0xc22d801d0ad6 0xbb406a801100e6))) (q (q (w 0xc05180010012 0x10c40a14011800a 0xbb406a80110006 0x4c000801d0012) (w 0xc00b89cc8023 0xc011801112d6 0x2417680d502aa 0x444b584870002)) (q (w 0xc00b86588027 0x4400980f512d6 0x5c09b88f2802f 0x1c0402481550006) (w 0x354008896b090e 0x4c000800905da 0x26000800302be 0x1552008c8430bc5)))))) (q (q (q (q (w 0x116c001809111c2 0x210c2bc40138002 0x1cc00880290026 0x116c1b8848b0aba) (w 0x2f400080030912 0x1c8c001891d0012 0xae417f40118006 0xaa441d84e50676)) (q (w 0x4e000848907d6 0x2400180178146 0x114a008c0050022 0x3c00480030026) (w 0x122c0088003005a 0xf2404740098012 0x400f80048023 0x4042554013801e))) (q (q (w 0x8140e9800d12b6 0x24d44a082d50222 0x1df40198193006e 0x2400184310fc6) (w 0x6c3f3855d08b6 0x41400083eb0032 0xc13680570002 0xc22980130002)) (q (w 0xc21880a8801b 0x10c400140138002 0x1e40a1800a8033 0x157400c8587130a) (w 0x34001801d0026 0x16002800108b6 0x35417680150d71 0x92002c001000a)))) (q (q (w 0x123400280030862 0xc2421c83508017 0xae4158836109ca 0xa4c16681d302b6) (w 0x10400880b70042 0x2400580e9078a 0x59c00080050062 0x57c000800b0006)) (q (w 0x600380010006 0x40018017001d 0x308a6 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h59 h67 h79 h95 h120 h126 h128 h136
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2571455 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1392 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4130⟩,⟨(R u67 Z558 67),(R u34 (R u1 Z1666 1) 34),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u67 Z558 67)⟩,⟨Z790,(R (R Z2010 u111 111) u119 119),Z3934,Z790⟩,⟨(R u82 Z1113 82),Z2254,Z4043,(R u82 Z1113 82)⟩⟩,⟨⟨(R u67 Z176 67),Z1429,(R (R Z2752 u119 119) u125 125),Z4150⟩,⟨Z616,(R u67 Z1781 67),Z3495,Z616⟩,⟨(R Z828 u79 79),(R Z2058 u120 120),Z3955,(R Z828 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4060,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1496 u95 95) u125 125),(R u55 Z2862 55),(R Z4167 u126 126)⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1850,Z3820,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u67 Z951 67),(R u98 Z2151 98),(R Z3976 u79 79),(R u67 Z951 67)⟩,⟨Z1225,Z2356,Z4079,Z1225⟩⟩,⟨⟨(R Z484 u2 2),Z1534,Z2977,(R Z484 u2 2)⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1943 98),(R Z3914 u120 120),(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨Z1021,(R (R Z2217 u111 111) u123 123),Z4025,Z1021⟩,⟨(R u82 Z1323 82),(R u128 Z2478 128),Z4111,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1399,Z2652,Z4135⟩,⟨Z593,(R u98 Z1735 98),(R u128 (R u127 Z3297 127) 128),Z593⟩,⟨Z794,Z2019,Z3938,Z794⟩,⟨(R u82 Z1120 82),Z2258,Z4047,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1439,(R (R Z2805 u120 120) u126 126),Z4155⟩,⟨Z622,(R u67 Z1791 67),Z3546,Z622⟩,⟨(R u82 Z906 82),Z2064,Z3959,(R u82 Z906 82)⟩,⟨Z1191,(R (R Z2323 u111 111) u125 125),(R Z4064 u126 126),Z1191⟩⟩,⟨⟨Z386,Z1501,(R (R (R Z2933 u59 59) u61 61) u185 185),Z386⟩,⟨Z705,Z1881,Z3895,Z705⟩,⟨(R u67 Z962 67),(R u98 Z2158 98),(R (R Z3980 u79 79) u126 126),(R u67 Z962 67)⟩,⟨Z1235,Z2364,Z4091,Z1235⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1551 u126 126),(R Z3017 u126 126),(R (R Z509 u66 66) u73 73)⟩,⟨Z777,(R u98 Z1950 98),Z3918,Z777⟩,⟨Z1051,Z2223,Z4029,Z1051⟩,⟨(R u82 Z1331 82),Z2511,Z4115,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1413,(R Z2696 u120 120),Z4139⟩,⟨Z605,(R u98 Z1740 98),Z3318,Z605⟩,⟨Z814,Z2031,Z3944,Z814⟩,⟨(R u55 Z1136 55),Z2267,Z4051,(R u55 Z1136 55)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1447,(R u63 (R u55 Z2815 55) 63),Z4159⟩,⟨Z632,(R u98 Z1826 98),Z3641,Z632⟩,⟨(R u82 Z912 82),Z2096,(R Z3965 u79 79),(R u82 Z912 82)⟩,⟨Z1202,Z2329,Z4070,Z1202⟩⟩,⟨⟨Z398,Z1510,Z2958,Z398⟩,⟨Z715,(R (R Z1903 u69 69) u97 97),Z3901,Z715⟩,⟨(R u82 Z998 82),Z2170,(R Z4009 u120 120),(R u82 Z998 82)⟩,⟨Z1268,(R Z2380 u126 126),(R Z4101 u126 126),Z1268⟩⟩,⟨⟨Z519,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z3094 u59 59) u64 64) u188 188),Z519⟩,⟨Z781,(R u55 Z1964 55),Z3924,Z781⟩,⟨(R (R Z1070 u69 69) u81 81),Z2230,(R Z4033 u126 126),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2539 u81 81) u97 97),Z4121,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1425,Z2745,Z4144⟩,⟨Z612,Z1777,Z3328,Z612⟩,⟨Z818,Z2044,Z3950,Z818⟩,⟨Z1158,Z2276,Z4056,Z1158⟩⟩,⟨⟨Z309,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u63 (R u55 Z2823 55) 63),(R Z4163 u120 120)⟩,⟨Z638,(R u98 Z1837 98),Z3665,Z638⟩,⟨(R Z940 u3 3),(R (R Z2115 u73 73) u97 97),(R Z3971 u79 79),(R Z940 u3 3)⟩,⟨Z1213,Z2339,(R Z4075 u120 120),Z1213⟩⟩,⟨⟨Z402,Z1527,(R (R Z2964 u123 123) u125 125),Z402⟩,⟨Z719,(R u98 Z1936 98),Z3908,Z719⟩,⟨(R u82 Z1009 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4020,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4106,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z531,(R u128 Z1650 128),(R u128 Z3114 128),Z531⟩,⟨Z785,(R (R Z2005 u111 111) u119 119),Z3929,Z785⟩,⟨(R u82 Z1103 82),Z2242,Z4038,(R u82 Z1103 82)⟩,⟨Z1381,(R u98 (R u82 Z2586 82) 98),Z4126,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z4131⟩,⟨(R (R Z561 u73 73) u79 79),(R u34 (R u1 Z1668 1) 34),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z561 u73 73) u79 79)⟩,⟨Z791,Z2011,Z3935,Z791⟩,⟨(R u82 Z1114 82),Z2255,Z4044,(R u82 Z1114 82)⟩⟩,⟨⟨Z184,Z1430,Z2789,(R Z4152 u126 126)⟩,⟨Z617,(R u67 Z1782 67),Z3496,Z617⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2061 u120 120),Z3956,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2307,(R Z4061 u120 120),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R (R Z1497 u95 95) u125 125),(R u55 Z2863 55),Z336⟩,⟨Z700,Z1852,Z3854,Z700⟩,⟨Z952,(R u98 Z2152 98),(R (R Z3977 u79 79) u120 120),Z952⟩,⟨(R Z1230 u120 120),Z2357,Z4081,(R Z1230 u120 120)⟩⟩,⟨⟨Z497,Z1538,Z2978,Z497⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u98 Z1944 98),Z3915,(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1023,(R (R Z2219 u111 111) u123 123),Z4026,Z1023⟩,⟨(R u82 Z1325 82),(R u128 Z2481 128),Z4112,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1400,Z2681,Z4136⟩,⟨Z594,(R u98 Z1736 98),(R u128 (R u127 Z3300 127) 128),Z594⟩,⟨Z795,Z2020,(R Z3939 u126 126),Z795⟩,⟨(R u82 Z1121 82),Z2259,Z4048,(R u82 Z1121 82)⟩⟩,⟨⟨Z288,Z1440,(R u63 (R u55 Z2808 55) 63),Z4156⟩,⟨Z628,(R u67 Z1792 67),Z3613,Z628⟩,⟨(R u82 Z907 82),Z2076,(R Z3960 u126 126),(R u82 Z907 82)⟩,⟨Z1192,(R (R Z2325 u111 111) u125 125),Z4067,Z1192⟩⟩,⟨⟨Z391,Z1502,(R (R (R Z2934 u59 59) u61 61) u185 185),Z391⟩,⟨Z707,Z1886,Z3896,Z707⟩,⟨(R u67 Z963 67),(R u98 Z2160 98),Z3993,(R u67 Z963 67)⟩,⟨Z1248,Z2368,Z4093,Z1248⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1606,Z3071,(R (R Z510 u66 66) u73 73)⟩,⟨Z778,Z1955,(R Z3919 u79 79),Z778⟩,⟨Z1053,Z2224,(R Z4030 u120 120),Z1053⟩,⟨(R u82 Z1334 82),Z2525,Z4118,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1421,(R Z2699 u120 120),(R Z4140 u126 126)⟩,⟨Z606,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3319,Z606⟩,⟨Z815,Z2039,Z3945,Z815⟩,⟨(R u55 Z1139 55),Z2269,Z4053,(R u55 Z1139 55)⟩⟩,⟨⟨Z300,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u63 (R u55 Z2817 55) 63),Z4160⟩,⟨Z633,(R u98 Z1827 98),Z3644,Z633⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2102,(R Z3966 u79 79),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1205,Z2331,Z4072,Z1205⟩⟩,⟨⟨Z399,Z1513,(R (R Z2959 u123 123) u125 125),Z399⟩,⟨Z716,(R (R Z1904 u69 69) u97 97),Z3902,Z716⟩,⟨(R u82 Z1000 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z4017,(R u82 Z1000 82)⟩,⟨Z1274,Z2435,Z4103,Z1274⟩⟩,⟨⟨Z522,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z3096 u59 59) u64 64) u188 188),Z522⟩,⟨Z782,(R u55 Z1968 55),Z3925,Z782⟩,⟨(R (R Z1072 u69 69) u81 81),Z2233,Z4034,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R u34 (R u18 Z2551 18) 34),Z4122,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1426,(R (R Z2747 u119 119) u125 125),(R Z4145 u120 120)⟩,⟨Z613,Z1778,Z3412,Z613⟩,⟨Z819,Z2046,Z3951,Z819⟩,⟨Z1161,(R (R (R Z2297 u47 47) u61 61) u173 173),Z4057,Z1161⟩⟩,⟨⟨Z314,Z1479,(R u63 (R u55 Z2824 55) 63),(R (R Z4164 u120 120) u126 126)⟩,⟨Z654,(R u98 Z1839 98),Z3670,Z654⟩,⟨Z948,(R (R Z2116 u73 73) u97 97),(R Z3972 u79 79),Z948⟩,⟨Z1214,Z2341,Z4076,Z1214⟩⟩,⟨⟨Z403,Z1528,Z2965,Z403⟩,⟨Z720,(R u98 Z1937 98),Z3909,Z720⟩,⟨(R u82 Z1010 82),Z2200,Z4022,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4108,(R u82 Z1316 82)⟩⟩,⟨⟨(R u67 Z546 67),(R u128 Z1651 128),(R u128 Z3115 128),(R u67 Z546 67)⟩,⟨Z786,(R Z2006 u111 111),Z3930,Z786⟩,⟨(R u82 Z1107 82),Z2250,Z4039,(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z4127,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1394,(R (R Z2646 u119 119) u123 123),(R Z4132 u126 126)⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R (R (R Z3201 u61 61) u64 64) u190 190),Z565⟩,⟨Z792,Z2013,(R Z3936 u120 120),Z792⟩,⟨(R u82 Z1115 82),Z2256,Z4045,(R u82 Z1115 82)⟩⟩,⟨⟨Z185,Z1432,(R (R Z2800 u120 120) u126 126),Z4153⟩,⟨Z618,Z1789,Z3500,Z618⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2062 u120 120),(R Z3957 u120 120),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2309,Z4062,Z1182⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1499 u95 95) u125 125),(R u55 Z2869 55),(R u67 Z345 67)⟩,⟨Z702,Z1875,Z3866,Z702⟩,⟨(R u67 Z960 67),(R u98 Z2154 98),(R Z3978 u79 79),(R u67 Z960 67)⟩,⟨(R Z1231 u120 120),Z2359,Z4083,(R Z1231 u120 120)⟩⟩,⟨⟨Z498,Z1540,Z2994,Z498⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 Z1948 98),Z3916,(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨Z1025,(R (R Z2221 u111 111) u123 123),Z4027,Z1025⟩,⟨(R u82 Z1328 82),(R Z2483 u111 111),(R Z4113 u126 126),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1401,Z2682,(R Z4137 u120 120)⟩,⟨Z600,(R u98 Z1737 98),(R u128 (R (R Z3316 u120 120) u126 126) 128),Z600⟩,⟨Z796,Z2025,(R Z3940 u79 79),Z796⟩,⟨Z1129,Z2262,(R Z4049 u126 126),Z1129⟩⟩,⟨⟨Z293,Z1442,(R u63 (R u55 Z2811 55) 63),(R Z4157 u126 126)⟩,⟨Z630,Z1799,Z3632,Z630⟩,⟨(R u82 Z909 82),Z2091,(R Z3963 u79 79),(R u82 Z909 82)⟩,⟨Z1197,(R (R Z2326 u111 111) u125 125),Z4068,Z1197⟩⟩,⟨⟨Z392,Z1503,(R (R (R Z2935 u59 59) u61 61) u185 185),Z392⟩,⟨Z711,Z1892,(R Z3897 u79 79),Z711⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z3997,(R u18 Z972 18)⟩,⟨Z1262,Z2370,(R Z4095 u120 120),Z1262⟩⟩,⟨⟨Z512,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z3092 u59 59) u64 64) u188 188),Z512⟩,⟨Z779,Z1958,Z3922,Z779⟩,⟨Z1058,Z2228,Z4031,Z1058⟩,⟨Z1341,(R (R Z2537 u81 81) u97 97),Z4119,Z1341⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1423,Z2700,Z4142⟩,⟨Z607,Z1746,Z3325,Z607⟩,⟨Z816,Z2041,Z3946,Z816⟩,⟨(R u55 Z1148 55),Z2270,Z4054,(R u55 Z1148 55)⟩⟩,⟨⟨Z302,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u63 (R u55 Z2820 55) 63),(R Z4161 u126 126)⟩,⟨Z634,(R u98 Z1828 98),Z3661,Z634⟩,⟨Z917,(R (R Z2112 u73 73) u97 97),(R Z3969 u79 79),Z917⟩,⟨Z1210,Z2332,Z4073,Z1210⟩⟩,⟨⟨Z400,Z1515,(R (R Z2960 u123 123) u125 125),Z400⟩,⟨Z717,(R u34 Z1906 34),Z3903,Z717⟩,⟨(R u82 Z1007 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z4018,(R u82 Z1007 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4104,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z524,(R u128 Z1645 128),(R u128 Z3110 128),Z524⟩,⟨Z783,(R u55 Z1977 55),Z3926,Z783⟩,⟨(R (R Z1074 u69 69) u81 81),Z2235,Z4035,(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R u98 (R u82 Z2577 82) 98),Z4124,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1427,(R (R Z2748 u119 119) u125 125),(R Z4146 u120 120)⟩,⟨Z614,(R u67 Z1779 67),Z3488,Z614⟩,⟨Z820,Z2052,Z3952,Z820⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4058,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z320,Z1490,(R u63 (R u55 Z2826 55) 63),Z4165⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u98 Z1840 98),Z3756,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u67 Z949 67),(R u98 Z2145 98),(R Z3974 u79 79),(R u67 Z949 67)⟩,⟨Z1216,Z2343,Z4077,Z1216⟩⟩,⟨⟨Z404,Z1529,Z2966,Z404⟩,⟨Z721,(R u98 Z1938 98),Z3912,Z721⟩,⟨(R u82 Z1011 82),Z2205,Z4023,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R u128 Z2473 128),Z4109,(R u82 Z1319 82)⟩⟩,⟨⟨(R u67 Z547 67),(R Z1653 u95 95),Z3117,(R u67 Z547 67)⟩,⟨Z787,(R (R Z2008 u111 111) u119 119),Z3931,Z787⟩,⟨(R u82 Z1108 82),Z2252,Z4040,(R u82 Z1108 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2594,Z4128,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1395,Z2647,Z4134⟩,⟨(R Z588 u140 140),(R u34 (R Z1729 u2 2) 34),(R u128 (R u127 Z3296 127) 128),(R Z588 u140 140)⟩,⟨Z793,Z2016,Z3937,Z793⟩,⟨(R u82 Z1119 82),Z2257,(R Z4046 u120 120),(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1437,(R (R Z2801 u120 120) u126 126),(R Z4154 u120 120)⟩,⟨Z621,(R u67 Z1790 67),Z3505,Z621⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2063 u120 120),Z3958,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,Z2320,Z4063,Z1190⟩⟩,⟨⟨Z385,Z1500,Z2912,Z385⟩,⟨Z703,Z1880,Z3868,Z703⟩,⟨Z961,(R u98 Z2157 98),(R Z3979 u79 79),Z961⟩,⟨(R Z1234 u120 120),Z2362,Z4085,(R Z1234 u120 120)⟩⟩,⟨⟨Z501,(R Z1548 u126 126),Z2995,Z501⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z1949 98),(R Z3917 u126 126),(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1038,(R (R Z2222 u111 111) u123 123),Z4028,Z1038⟩,⟨(R u82 Z1329 82),Z2488,Z4114,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1404,(R Z2694 u120 120),Z4138⟩,⟨Z601,(R u98 Z1739 98),Z3317,Z601⟩,⟨Z797,Z2028,Z3943,Z797⟩,⟨(R u55 Z1133 55),Z2265,Z4050,(R u55 Z1133 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1446,(R u63 (R u55 Z2814 55) 63),(R Z4158 u120 120)⟩,⟨Z631,(R u34 Z1800 34),Z3635,Z631⟩,⟨(R u82 Z910 82),Z2093,(R Z3964 u79 79),(R u82 Z910 82)⟩,⟨Z1200,(R (R Z2328 u111 111) u125 125),Z4069,Z1200⟩⟩,⟨⟨Z395,Z1504,(R (R (R Z2938 u59 59) u61 61) u185 185),Z395⟩,⟨Z714,(R (R Z1900 u69 69) u97 97),Z3900,Z714⟩,⟨(R u82 Z997 82),Z2166,Z4007,(R u82 Z997 82)⟩,⟨Z1265,(R Z2376 u126 126),Z4099,Z1265⟩⟩,⟨⟨Z518,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z3093 u59 59) u64 64) u188 188),Z518⟩,⟨Z780,(R u55 Z1961 55),Z3923,Z780⟩,⟨Z1064,Z2229,Z4032,Z1064⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2538 u81 81) u97 97),(R Z4120 u120 120),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1424,Z2736,Z4143⟩,⟨Z611,(R Z1769 u3 3),Z3327,Z611⟩,⟨Z817,Z2042,Z3949,Z817⟩,⟨Z1156,Z2275,Z4055,Z1156⟩⟩,⟨⟨Z308,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u63 (R u55 Z2821 55) 63),(R Z4162 u120 120)⟩,⟨Z637,(R u98 Z1836 98),Z3663,Z637⟩,⟨Z935,(R (R Z2114 u73 73) u97 97),(R Z3970 u79 79),Z935⟩,⟨Z1211,Z2333,Z4074,Z1211⟩⟩,⟨⟨Z401,Z1516,(R (R Z2961 u123 123) u125 125),Z401⟩,⟨Z718,(R u98 Z1932 98),Z3906,Z718⟩,⟨(R u82 Z1008 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z4019,(R u82 Z1008 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4105,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z525,(R u128 Z1647 128),Z3111,Z525⟩,⟨Z784,Z1985,Z3928,Z784⟩,⟨Z1076,Z2240,Z4036,Z1076⟩,⟨Z1370,(R u98 (R u82 Z2583 82) 98),Z4125,Z1370⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1428,(R (R Z2750 u119 119) u125 125),Z4148⟩,⟨Z615,Z1780,Z3489,Z615⟩,⟨Z821,Z2055,Z3954,Z821⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4059,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1495 u95 95) u125 125),(R u55 Z2829 55),(R Z4166 u126 126)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u98 Z1841 98),Z3769,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨Z950,(R u98 Z2148 98),(R Z3975 u79 79),Z950⟩,⟨Z1222,Z2345,(R Z4078 u126 126),Z1222⟩⟩,⟨⟨Z405,Z1532,Z2971,Z405⟩,⟨Z723,(R u98 Z1942 98),Z3913,Z723⟩,⟨(R u82 Z1012 82),Z2211,Z4024,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R u128 Z2475 128),(R Z4110 u120 120),(R u82 Z1322 82)⟩⟩,⟨⟨Z548,(R u34 (R u1 Z1663 1) 34),(R Z3121 u123 123),Z548⟩,⟨Z789,(R (R Z2009 u111 111) u119 119),Z3933,Z789⟩,⟨(R u82 Z1109 82),Z2253,Z4041,(R u82 Z1109 82)⟩,⟨(R Z1391 u123 123),(R (R Z2641 u119 119) u123 123),(R Z4129 u120 120),(R Z1391 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
