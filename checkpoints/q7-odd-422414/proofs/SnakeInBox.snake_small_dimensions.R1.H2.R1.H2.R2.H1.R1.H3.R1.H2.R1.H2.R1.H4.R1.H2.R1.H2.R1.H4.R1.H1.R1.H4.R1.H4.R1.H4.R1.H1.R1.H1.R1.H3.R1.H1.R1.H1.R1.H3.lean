import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (lf 155655) (lf 12685025453) (lf 14564368533) (lf 3195173)) (node (lf 95667176464522) (lf 6863008549520194945170) (lf 139103053766813) (lf 3187075)) (node (lf 972865490711134356) (lf 106115557138589) (lf 1071986469458493610) (lf 12215148598)) (node (lf 12953329817) (lf 129207314784459) (lf 9298276040563618513076) (lf 138551351017536))) (node (node (lf 13355786375) (lf 1071953480082866318) (lf 999917878962077846) (lf 3391803)) (node (lf 3422724115) (lf 3825655831) (lf 14832836817) (lf 13087408144)) (node (lf 120409073868939) (lf 106115557105825) (lf 139104396091565) (lf 105564793733166)) (node (lf 1876149) (lf 15906513101) (lf 8121131065) (lf 119861129461846))) (node (node (lf 900812294115631238) (lf 106114751783085) (lf 16711885001) (lf 3342667)) (node (lf 15944596496403) (lf 1414163272303001642) (lf 1876195) (lf 102264782405656)) (node (lf 121508719763613) (lf 1679555) (lf 132507057856689) (lf 117659958689846)) (node (lf 11879653513) (lf 132505178579089) (lf 139104664395965) (lf 1876070))) (node (node (lf 9887797121270329483274) (lf 8855301943827497320616) (lf 999920078253801626) (lf 3514795)) (node (lf 118207768879251) (lf 33539064504349) (lf 1080992018976014504) (lf 100066027552796)) (node (lf 2214830105) (lf 5436416071) (lf 134156727894194) (lf 12483084346)) (node (lf 129205167055019) (lf 133605092909203) (lf 3244301) (lf 138554169589866)))) (node (node (node (lf 1204359) (lf 8707709976289488486540) (lf 1761367) (lf 3211559)) (node (lf 82209907429036952849072140) (lf 4094074931) (lf 14832738461) (lf 3416479)) (node (lf 3959660571) (lf 139101174472861) (lf 68727060930667) (lf 14362001443)) (node (lf 352291) (lf 981896882577490058) (lf 991347) (lf 14631329882))) (node (node (lf 11208417415) (lf 35737416622125) (lf 14564384981) (lf 3350935)) (node (lf 5570453523) (lf 12282380438) (lf 122060556402896) (lf 15369109520)) (node (lf 981886983818403978) (lf 12953452704) (lf 9298240007367613317292) (lf 119858445107246)) (node (lf 56628003266567) (lf 15906480269) (lf 136905574121688) (lf 128657222615126))) (node (node (lf 2885902347) (lf 97318524493969) (lf 9150562459341049888920) (lf 3490127)) (node (lf 117108525703317) (lf 103916399648939) (lf 7047274595) (lf 117657945423896)) (node (lf 6936696433977169445004) (lf 1876169) (lf 1085497268139327664) (lf 12214648886)) (node (lf 1400875) (lf 16174948497) (lf 139104060407996) (lf 16242221170))) (node (node (lf 112710479126669) (lf 1466419) (lf 51133398294557) (lf 3506539)) (node (lf 118209782145171) (lf 35738221977629) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 4362346521) (lf 14564270279) (lf 2007157) (lf 136351925076026)) (node (lf 8633859947400709554314) (lf 8929188018558074372242) (lf 3522841) (lf 136355683172466)))) (node (node (node (lf 1335435) (lf 1360113478899417102) (lf 5839052823) (lf 3457327)) (node (lf 97316510998665) (lf 12685058227) (lf 1827035) (lf 83572547584016)) (node (lf 6107127819) (lf 9298023808194401697964) (lf 110016824868412175078228012) (lf 1335398)) (node (lf 1466531) (lf 6241787981) (lf 942183) (lf 15704342595))) (node (node (lf 1122313) (lf 35737416622097) (lf 16711885015) (lf 3506497)) (node (lf 14161191059) (lf 66524816023607) (lf 120960776274080) (lf 133050571571216)) (node (lf 85837127537679366701088780) (lf 680003) (lf 131957436268718) (lf 131953073193006)) (node (lf 100617059360903) (lf 183623811121166) (lf 136905574121688) (lf 138552827412566))) (node (node (lf 10403045515) (lf 132503030849681) (lf 1558296054712582170) (lf 3424599)) (node (lf 1677910035) (lf 103366643826858) (lf 6913024039) (lf 10201382936)) (node (lf 8117414155484147122316) (lf 1630279) (lf 64329148424243) (lf 136351656640566)) (node (lf 90068884478223274941366282) (lf 50033618214931) (lf 3162371) (lf 15704342630))) (node (node (lf 139279) (lf 100617462112403) (lf 12839352759550854397980) (lf 3375473)) (node (lf 963870386017198226) (lf 106115557187757) (lf 131407546245323) (lf 10469818396)) (node (lf 35736342732817) (lf 14027399305) (lf 112434528969722038816768052) (lf 117660629778496)) (node (lf 7315234859) (lf 7852499029) (lf 3522845) (lf 7315234859)))) (node (node (node (lf 873787397950750854) (lf 131403519221927) (lf 122610110881943) (lf 3195187)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 14967087313) (lf 100065222246416)) (node (lf 102814874558603) (lf 1441187618913452080) (lf 132507057873069) (lf 16643981347)) (node (lf 1417385) (lf 14832738507) (lf 843831) (lf 16241942642))) (node (node (lf 110510650499207) (lf 62125695672337) (lf 136903762043033) (lf 3227973)) (node (lf 12013756563) (lf 66524816023593) (lf 1089996469384528034) (lf 10200834072)) (node (lf 86322065875085) (lf 1728707) (lf 1657386792527921200) (lf 102266795671606)) (node (lf 3825606697) (lf 7583965201) (lf 1711436585662906428) (lf 131956025983066))) (node (node (lf 13624369291) (lf 106114751733905) (lf 122610245066955) (lf 3490139)) (node (lf 5838659603) (lf 1548349) (lf 62129454243881) (lf 136349643374616)) (node (lf 157232310468622) (lf 118210990497927) (lf 134706483716275) (lf 13087752250)) (node (lf 102815948431499) (lf 118211795902611) (lf 3482023) (lf 16912449638))) (node (node (lf 385039) (lf 102816619585683) (lf 14832853149) (lf 3539313)) (node (lf 119307280507029) (lf 139100906021045) (lf 131407411962027) (lf 136349911810076)) (node (lf 106113677893777) (lf 1663051) (lf 139104664576213) (lf 128655746220096)) (node (lf 11879686315) (lf 16443416787) (lf 3473695) (lf 11879686315))))) (node (node (node (node (lf 155659) (lf 15906250925) (lf 16443482325) (lf 3227941)) (node (lf 95667176464518) (lf 8929061900174174208146) (lf 16980353237) (lf 3219847)) (node (lf 972865490711134344) (lf 139101174472885) (lf 1062978719843958954) (lf 12483584058)) (node (lf 12953329809) (lf 120410282221707) (lf 9150688575524852891828) (lf 14362001475))) (node (node (lf 10134610055) (lf 1071953480082833550) (lf 999917328870719638) (lf 3473723)) (node (lf 5570207763) (lf 3691307031) (lf 14832836769) (lf 117657408552976)) (node (lf 837755303000948874) (lf 12953551024) (lf 139104127393965) (lf 11677491246)) (node (lf 1026919682631073954) (lf 14027432077) (lf 8121032793) (lf 14362124374))) (node (node (lf 900812294652502150) (lf 97318524526737) (lf 14564270233) (lf 3359055)) (node (lf 46731190542357) (lf 1414163272303001626) (lf 1908965) (lf 105563317338136)) (node (lf 121506572181645) (lf 1745091) (lf 1085498367919587536) (lf 119858981978166)) (node (lf 15637815465) (lf 16174948553) (lf 139104597410012) (lf 15705350250))) (node (node (lf 86321394720907) (lf 8855234388183685070992) (lf 999919527894007962) (lf 3359083)) (node (lf 100615582834823) (lf 68723570860085) (lf 1117020815994978472) (lf 102265050841116)) (node (lf 2214830097) (lf 7047094345) (lf 134156727763122) (lf 128655343566906)) (node (lf 129204361715851) (lf 133605361344659) (lf 3293453) (lf 133057014022256)))) (node (node (node (lf 1335431) (lf 1433647) (lf 5973401623) (lf 3244331)) (node (lf 82209907429036952849072136) (lf 7852171315) (lf 16980353181) (lf 3473789)) (node (lf 6107144219) (lf 139100905971869) (lf 62129722712141) (lf 14362632278)) (node (lf 417827) (lf 1053954476615417994) (lf 991335) (lf 1876163))) (node (node (lf 13355901063) (lf 26941189365777) (lf 136903762043093) (lf 3375425)) (node (lf 10134659219) (lf 12282282134) (lf 122060556402848) (lf 9664512016)) (node (lf 981886983751221386) (lf 1597507) (lf 16175194347) (lf 15369355310)) (node (lf 88859811120682653817520134) (lf 8707854109071898132620) (lf 16712106216) (lf 131955757547606))) (node (node (lf 5033517067) (lf 132503030849705) (lf 1794139) (lf 3539279)) (node (lf 954862087250813074) (lf 103916399648923) (lf 7047274567) (lf 119856968712216)) (node (lf 8117288054694580748428) (lf 1745101) (lf 1990771) (lf 128655075131446)) (node (lf 58827831877675) (lf 1080978823225868432) (lf 1139544861982818492) (lf 16643981413))) (node (node (lf 918828892453732493) (lf 32439150206995) (lf 68725718605901) (lf 3539307)) (node (lf 118209782145159) (lf 68723839311925) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 4362346513) (lf 15638012103) (lf 68727597867123) (lf 138550948364346)) (node (lf 8633913990596238000266) (lf 8929206032956583854226) (lf 3375389) (lf 138554706460786)))) (node (node (node (lf 1597579) (lf 1360113478899384334) (lf 12617969311018801217558) (lf 3506479)) (node (lf 114908697043081) (lf 12148170901) (lf 1827031) (lf 85771570872336)) (node (lf 6107389979) (lf 9298010295745849426076) (lf 110016824881924623227781164) (lf 15704809578)) (node (lf 1859747) (lf 7315529805) (lf 942167) (lf 15705071722))) (node (node (lf 13745036271623) (lf 62126769446959) (lf 14564384921) (lf 3522881)) (node (lf 10403111059) (lf 35737953542169) (lf 1859683) (lf 136349106503696)) (node (lf 85837127663781805736280084) (lf 811075) (lf 1974385) (lf 133052584837166)) (node (lf 783718705347707014) (lf 183623408467982) (lf 2072701) (lf 15369715802))) (node (node (lf 11476787339) (lf 106114751766673) (lf 1558295504352788506) (lf 3359067)) (node (lf 1677910023) (lf 103366643826842) (lf 6912794663) (lf 128653061865496)) (node (lf 8117414157133615890572) (lf 5839069255) (lf 7718330419) (lf 138550679928886)) (node (lf 102816082665643) (lf 102158438002440724053245970) (lf 3227907) (lf 16107044966))) (node (node (lf 3154255887) (lf 133602945179827) (lf 14832853205) (lf 3408241)) (node (lf 31337759301653) (lf 106115557187741) (lf 131407546245291) (lf 128653330300956)) (node (lf 88521223381137) (lf 15638143177) (lf 139104933028083) (lf 119859653066816)) (node (lf 4094042157) (lf 7852433429) (lf 3359007) (lf 4094042157)))) (node (node (node (lf 2617434119) (lf 131403384971431) (lf 122609976631447) (lf 3326259)) (node (lf 7674638256168252850316) (lf 1098981675319574676) (lf 14967054545) (lf 102264245534736)) (node (lf 120407060603019) (lf 1441187618913452064) (lf 139104127639757) (lf 16644333688)) (node (lf 1482921) (lf 15906480331) (lf 712759) (lf 16643981379))) (node (node (lf 110511187370119) (lf 62126769446953) (lf 16711885013) (lf 3293509)) (node (lf 14161240211) (lf 66524816023577) (lf 827491) (lf 10939990040)) (node (lf 121506572230797) (lf 1859779) (lf 1657386792527724592) (lf 105565330604086)) (node (lf 11879653543) (lf 62127843418129) (lf 1711436585126035516) (lf 136354072559706))) (node (node (lf 13624500363) (lf 132504104607913) (lf 999920078253867210) (lf 3539291)) (node (lf 5838659591) (lf 35738222026805) (lf 136905372803273) (lf 138548666662936)) (node (lf 157232310435854) (lf 117661167575234) (lf 134706483585203) (lf 117660227125306)) (node (lf 129205167038635) (lf 133605361361107) (lf 3514795) (lf 131957099724906))) (node (node (lf 96216999387275) (lf 133603213631667) (lf 139103053766869) (lf 3342709)) (node (lf 119307280507017) (lf 103916399599773) (lf 131407411765419) (lf 138548935098396)) (node (lf 10805813393) (lf 6107537483) (lf 139104933028053) (lf 131954281152576)) (node (lf 12684992683) (lf 14295916693) (lf 3490079) (lf 12684992683))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906349229) (lf 14832803989) (lf 3309861)) (node (lf 95667109314694) (lf 1482805) (lf 14832803997) (lf 3375485)) (node (lf 972865490711117960) (lf 106115557073053) (lf 1071985919098699946) (lf 12886237248)) (node (lf 864779649611399312) (lf 129206375243915) (lf 9298262528114529304756) (lf 14362894422))) (node (node (lf 11208351879) (lf 1071952929991475342) (lf 1777753) (lf 3506491)) (node (lf 1812127763) (lf 100617327796375) (lf 14832771233) (lf 119856431841296)) (node (lf 981870491076804746) (lf 12953551008) (lf 8855504637150434525356) (lf 13087653934)) (node (lf 1368103) (lf 15906611405) (lf 8121032761) (lf 15369683030))) (node (node (lf 1138699) (lf 132503030849709) (lf 16711884953) (lf 3408207)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 1941733) (lf 10201096216)) (node (lf 121508719730837) (lf 1679561) (lf 1085498367919390896) (lf 12214640694)) (node (lf 15637749897) (lf 14027399313) (lf 139104597409980) (lf 16107044965))) (node (node (lf 112710479093899) (lf 8855301943827497320592) (lf 1810525) (lf 3391851)) (node (lf 118207768879239) (lf 68723570860077) (lf 1925227) (lf 105563585773596)) (node (lf 4362346525) (lf 99135754527527676485877768) (lf 1099011914909499570) (lf 131953878499386)) (node (lf 129205167022219) (lf 8929206034056162730178) (lf 3457297) (lf 136355548954736)))) (node (node (node (lf 1597575) (lf 26941189349391) (lf 5839151175) (lf 3359023)) (node (lf 79724190736521) (lf 4094107701) (lf 139103053717661) (lf 3539325)) (node (lf 50029725442067) (lf 139100905906333) (lf 68727060930637) (lf 14631067738)) (node (lf 1368227) (lf 1679437) (lf 991319) (lf 835651))) (node (node (lf 13356032135) (lf 35737416622121) (lf 119311441764505) (lf 3408193)) (node (lf 10403094675) (lf 100617260679318) (lf 122060556337312) (lf 128652524994576)) (node (lf 33537050976269) (lf 581699) (lf 16175194287) (lf 11677777966)) (node (lf 100617059377319) (lf 183623811153990) (lf 16712106200) (lf 133055269191766))) (node (node (lf 10403029131) (lf 106114751783057) (lf 1558296054712647754) (lf 3162451)) (node (lf 954862087519248530) (lf 103916399583387) (lf 7047274535) (lf 10201374744)) (node (lf 8117414157133615939732) (lf 1876173) (lf 7852679251) (lf 131953610063926)) (node (lf 32438747488267) (lf 1728595) (lf 1958111) (lf 16644874360))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 51133398229021) (lf 3244397)) (node (lf 819738705199775878) (lf 68723839311901) (lf 1630361895557480490) (lf 10469810204)) (node (lf 18143888220177) (lf 14564335817) (lf 68727597867093) (lf 12885450816)) (node (lf 3288703019) (lf 6241820755) (lf 3391773) (lf 138555109113976)))) (node (node (node (lf 1335443) (lf 1360112928808026126) (lf 122610110882003) (lf 3522863)) (node (lf 114910844559497) (lf 16443154611) (lf 14967070935) (lf 10939924496)) (node (lf 102814874558611) (lf 9298023808193998979228) (lf 139104396091627) (lf 16107462768)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 942135) (lf 16107044931))) (node (node (lf 40133852274697) (lf 62125695688721) (lf 136903762043081) (lf 3547567)) (node (lf 12013723795) (lf 66524816023605) (lf 63229100089443) (lf 138548129792016)) (node (lf 85837127663781805736280076) (lf 1630403) (lf 62129722499121) (lf 136351119769646)) (node (lf 3288670247) (lf 1712209) (lf 1711436585663037532) (lf 14630568026))) (node (node (lf 13624270987) (lf 132504104607917) (lf 121510733439131) (lf 3391835)) (node (lf 3691192343) (lf 103366643761306) (lf 1908841) (lf 131951596797976)) (node (lf 1288047087359016974) (lf 6912925767) (lf 7718199347) (lf 105565599039546)) (node (lf 96218878664843) (lf 120410953392339) (lf 3326211) (lf 16241279078))) (node (node (lf 122891) (lf 102816485367955) (lf 14832853197) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 130307900137643) (lf 131951865233436)) (node (lf 106113677893785) (lf 15638012041) (lf 136905641320661) (lf 15369502784)) (node (lf 7315365933) (lf 14564368595) (lf 3408159) (lf 7315365933)))) (node (node (node (lf 10134560903) (lf 792729753094504590) (lf 999917878962176198) (lf 3211577)) (node (lf 7674638256168252850312) (lf 1499191) (lf 14967054497) (lf 105562780467216)) (node (lf 120409073885339) (lf 1441187618913386528) (lf 139104127639725) (lf 100067235512366)) (node (lf 1482925) (lf 13758980237) (lf 2039929) (lf 16644595832))) (node (node (lf 92919001391241) (lf 62125695639569) (lf 14564368537) (lf 3342661)) (node (lf 14161436819) (lf 94300641405253634983526424) (lf 893029) (lf 95667712540696)) (node (lf 121508719730843) (lf 11953940565911115726914) (lf 1657386792259289136) (lf 12214362166)) (node (lf 11342766217) (lf 16174948557) (lf 139104664527069) (lf 138553095848026))) (node (node (lf 7453250302387237781643) (lf 132503030800529) (lf 8191345281055680184474) (lf 3244381)) (node (lf 5838921751) (lf 35738222026781) (lf 136905372803241) (lf 10940022812)) (node (lf 157231907782670) (lf 109964519030918) (lf 133605898215603) (lf 119859250413626)) (node (lf 129204227498123) (lf 133605361377491) (lf 3547567) (lf 133056611369066))) (node (node (lf 96216999387271) (lf 133602945163411) (lf 121510733455517) (lf 3252619)) (node (lf 720660063086346376) (lf 139100906021037) (lf 1071986469458690250) (lf 11678277678)) (node (lf 12953329821) (lf 7181393995) (lf 139104933028021) (lf 133053792796736)) (node (lf 11611234445) (lf 14832836821) (lf 3522847) (lf 11611234445))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 16443416725) (lf 3326245)) (node (lf 1187857) (lf 3825639475) (lf 16980353229) (lf 3391869)) (node (lf 1269787) (lf 139101174472877) (lf 1941613) (lf 1597603)) (node (lf 319523) (lf 129207314768011) (lf 9298276040562678857908) (lf 14630469699))) (node (node (lf 13355835527) (lf 1450033) (lf 48934106505241) (lf 3522875)) (node (lf 3422740499) (lf 12282380454) (lf 14564335777) (lf 9664503824)) (node (lf 981886983818403986) (lf 106115489988768) (lf 9298226494919463764140) (lf 117659421818926)) (node (lf 56628540203047) (lf 14832738445) (lf 136905641238745) (lf 14362132566))) (node (node (lf 5033287691) (lf 106114751783081) (lf 136903761928345) (lf 3457359)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 2007269) (lf 13087473688)) (node (lf 121508719730829) (lf 1745097) (lf 1085498367650955440) (lf 15369420854)) (node (lf 1044931881915957384) (lf 132505178546321) (lf 139104597278908) (lf 16108003440))) (node (node (lf 95118293082253) (lf 8855301943827497287824) (lf 68725718605909) (lf 3457387)) (node (lf 118209782161559) (lf 68723570860061) (lf 1630362445917470794) (lf 13087506460)) (node (lf 2214797329) (lf 14027399367) (lf 133605831098546) (lf 133053390143546)) (node (lf 6862972516324592599178) (lf 8043744303020015894674) (lf 3424537) (lf 138554572243056)))) (node (node (node (lf 1204363) (lf 1360113478899417126) (lf 5839151127) (lf 3408175)) (node (lf 97316511015053) (lf 7852204085) (lf 9298154428528259072156) (lf 3383707)) (node (lf 50031738724379) (lf 7084401006900703232156) (lf 68727060930605) (lf 835619)) (node (lf 1400995) (lf 5436448843) (lf 991287) (lf 1597542))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 14564384969) (lf 3473729)) (node (lf 12013707411) (lf 35737953558553) (lf 122060287901856) (lf 131951059927056)) (node (lf 85835946946058649289785356) (lf 614467) (lf 16040943791) (lf 128654538260526)) (node (lf 100616656707719) (lf 183623811153934) (lf 16712007896) (lf 136353804124246))) (node (node (lf 11476770955) (lf 132504104607919) (lf 1558296054712647706) (lf 3342675)) (node (lf 1237015) (lf 102816351084699) (lf 6913024071) (lf 15369175064)) (node (lf 8117414157133615939724) (lf 1026937276964864194) (lf 7852679219) (lf 133053121708086)) (node (lf 58827831894059) (lf 50033618231379) (lf 1949918) (lf 16913309820))) (node (node (lf 3154255887) (lf 102816619602099) (lf 68725718605853) (lf 3342701)) (node (lf 963853893275631750) (lf 106115557187765) (lf 131407546245347) (lf 15369207836)) (node (lf 35736342732825) (lf 15638077641) (lf 68727597867061) (lf 13087801408)) (node (lf 4094009387) (lf 5704933397) (lf 3490077) (lf 4094009387)))) (node (node (node (lf 1597587) (lf 97318524510375) (lf 119311441748119) (lf 3162419)) (node (lf 7674566190327676371080) (lf 16443220149) (lf 14967087321) (lf 95667175669776)) (node (lf 120407060603027) (lf 35738222010417) (lf 132507057873101) (lf 16241680498)) (node (lf 1417379) (lf 14027432139) (lf 843863) (lf 16107724912))) (node (node (lf 84122371432583) (lf 62126769446957) (lf 119311441666201) (lf 3178821)) (node (lf 14161207443) (lf 35737953443865) (lf 1053967672365564066) (lf 85772107743256)) (node (lf 121506840682651) (lf 1663171) (lf 1657386792527921232) (lf 138550143057966)) (node (lf 3825541159) (lf 7583965261) (lf 1711436585663037500) (lf 128657491050586))) (node (node (lf 11476885643) (lf 132503030833297) (lf 121510733373595) (lf 3473755)) (node (lf 5838675991) (lf 102816283967642) (lf 66528037642343) (lf 133051108442136)) (node (lf 157232310468630) (lf 6912794631) (lf 134706483716307) (lf 12482797626)) (node (lf 129204361732267) (lf 133605092925651) (lf 3350935) (lf 16643981414))) (node (node (lf 122887) (lf 133603213615283) (lf 16980353243) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 131407411962059) (lf 133051376877596)) (node (lf 10805813401) (lf 8560262142083443769480) (lf 136905641320629) (lf 12885737536)) (node (lf 7315234829) (lf 14832804051) (lf 3440927) (lf 7315234829)))) (node (node (node (lf 11208302727) (lf 1071953480082866342) (lf 999917878962176150) (lf 3359035)) (node (lf 7674638256168252833928) (lf 3825655847) (lf 14966988961) (lf 9664225296)) (node (lf 120409073868947) (lf 1441187618644951072) (lf 139104396091597) (lf 102266258800686)) (node (lf 1876141) (lf 14832771277) (lf 8121131113) (lf 16912449603))) (node (node (lf 110511187435657) (lf 62126769446929) (lf 136903762026649) (lf 3408201)) (node (lf 1220629) (lf 1531963) (lf 958565) (lf 100065759117336)) (node (lf 121506840682637) (lf 1646787) (lf 132507192074449) (lf 13087719478)) (node (lf 15637749927) (lf 14027432081) (lf 139104664527037) (lf 835685))) (node (node (lf 1155085) (lf 132504104607889) (lf 999920078253867162) (lf 3318163)) (node (lf 100615582834835) (lf 68723839311931) (lf 136904835670185) (lf 95667980976156)) (node (lf 1318945) (lf 1646665) (lf 134156727894226) (lf 15369453626)) (node (lf 102816082649227) (lf 120410953375891) (lf 3383707) (lf 136355146301546))) (node (node (lf 79174434898054) (lf 133603213598867) (lf 139103053766861) (lf 3449251)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 1071986469458690218) (lf 12214255651)) (node (lf 10805780625) (lf 99740291233316286277107722) (lf 136905641074869) (lf 136352327729216)) (node (lf 15906218155) (lf 16443449557) (lf 3178789) (lf 15906218155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c823f7c3dd0839 0x1a72390c235047e 0x1c8639086970466 0x17ca3f8c36d069d) (w 0x1fce31585f38d1e 0x1a3c31547f582ae 0x1fe63f9831c8fef 0x18ca3fdc11302ad)) (q (w 0x176c31846338bba 0xd3a3fec5fb063e 0x1a3c30647ff886e 0x1ed408987609003) (w 0x187e347861e9007 0x116a306c7f70c19 0xe5c3f847f787ba 0x201634786708fe3))) (q (q (w 0x19b22fec5dd0bf9 0x144628886030cfa 0xaaa336c1e10449 0x202607188078362) (w 0xc7a405c8010ce1 0x19dc2fc480d8466 0xb7437a480f8c22 0x204e06782a89023)) (q (w 0x1e9a40ac0e50841 0x1eba40bc58b0b1a 0x206640b87d70b2e 0x1d4240dc11302b1) (w 0x1d0240ec58d0b36 0x207640e87af0b1e 0x207e2c5858f0e91 0x207c3a885990fad)))) (q (q (q (w 0x20860e78210903f 0x208e0c8827f0031 0x185a412c58b0f69 0x9b42ff86178d02) (w 0xdb42104827832a 0xd9c1ae482986ce 0x88402a85009057 0x20b60eb82450a32)) (q (w 0x18aa417c80f02b1 0x14542a148318c3e 0x12b41fa87f09067 0x1244230845f0956) (w 0x197433e8638906b 0x56a238c471067a 0x41231cc31d0fe6 0x1c2c00c465d888a))) (q (q (w 0x19dc32348378f0a 0x1f3422285b08c8f 0xca22d8c4c3098e 0xf0c257483984b6) (w 0x192633086489077 0x184e10983b10c26 0x20f634386890c59 0x189241fc68f0ca5)) (q (w 0x1a2431048418bb6 0x1962422c5f51087 0x1c3400c48419082 0x20fc342470d8f12) (w 0x1dbc3828018908f 0x1d6438180188e0b 0xca410083128e07 0x175c31e4849864a))))) (q (q (q (q (w 0xd3a425c607067a 0x1ffa426c4870906 0x1764308442d885a 0x1ffe31782130c23) (w 0x1314263830f0b89 0x49a427c19f0342 0x48a093c129001e 0x116a094c013002e)) (q (w 0xb0a428c3370672 0x131c2e1485384d2 0x19fc3284855898a 0x14f42ee86788ca3) (w 0x1cfc380801890af 0x21662ee86148e03 0xc9a42dc1d50441 0x1d4a42ec3070482))) (q (q (w 0x11fc1a7485f8b36 0x1a1e344868690c3 0x68a2edc5db0bf5 0x1a0c30045fb837e) (w 0x68a431c1950c3a 0x1712385c7a50e16 0x2072432c4c5098e 0x181a433c433088a)) (q (w 0x16b22ebc1950bae 0x15dc2fd46078ae6 0x6342d685af098e 0x21a61ef841e8bf7) (w 0x21ae19a83390845 0xc8a436c1e10a01 0x14440ca486f849e 0x21c62b985608a23)))) (q (q (q (w 0x190a3ffc7ff0639 0x1a2432a48738d1e 0xd3c1de84a890eb 0x16bc2bd84db109a) (w 0x191c2fc48778b5a 0x68a43dc3b110f3 0x16b42d782970386 0x954193487d8402)) (q (w 0xa9a440c30710ff 0x16c443e818d0322 0xc94194859d088a 0xa4415345b18302) (w 0xb7c16e86fa90fb 0x1d8416e86f09107 0x1ff63fe815a910b 0x1f2c431c8630579))) (q (q (w 0x1bf43928018910f 0xa4e14980cc9113 0x222e26084c70abd 0x2236109880f02b5) (w 0x6ca1ecc3d9083d 0x91c11141b3831a 0x16443d6488f835a 0x42437848918b2e)) (q (w 0x9bc16848938ec2 0x131c2d5489585de 0xdcc2a348978986 0x176433a489986da) (w 0x7ec10285009137 0x198e3478662913b 0x1a3e17381cf0589 0xc6a44fc80b0a71)))))) (q (q (q (q (q (w 0x1314293483d907a 0x174634085d09143 0x228e0ca80050bfe 0x1836108860d0639) (w 0x16da339c6870ce5 0x1a2430748a58ad2 0xac436c46218c42 0x20c416242b1855e)) (q (w 0x229e18983229063 0x22a63b481cf0e69 0x12e22eec5dd0c4d 0x1a1225cc1930982) (w 0x15428246278c3e 0x145427f48ab80a6 0x190e4028642915b 0x176633a85d90c5d))) (q (q (w 0x218233ac5150b85 0x227c108447b88f6 0x21861ff8582900b 0x188c333c6770ccd) (w 0x22be0e784ea913f 0x227e275889f0589 0x842332c6890cc9 0x100c2e4480b9016)) (q (w 0xcdc19c84629163 0x18dc340864c9167 0x1cc411886ae8c9b 0x16ea340c20b0466) (w 0xf7423148b58a12 0x22e6284853a916f 0x1b9245dc475069d 0xff41a748bd85ce)))) (q (q (q (w 0x15140e184e2917f 0xffc1a748c18a86 0x10a4217834e9187 0x231e220834e918b) (w 0xc3a464c3f7069d 0x11cc45d430f8522 0x99c0cc82649197 0x99e26a81c684cb)) (q (w 0x16ba466c4d50b5d 0x199c27548cf8386 0x215c30a48d18d16 0x1b1c35d80188c2b) (w 0x67413183288d77 0x1a142dd48578336 0x174431b45df8bbe 0xd4019833d000a))) (q (q (w 0x3d407b80c30182 0x14bc25b403382da 0x170414b8586806b 0xf0e1e1834e81ef) (w 0x12aa2e8c27b0559 0xb5a31bc4af073e 0x212c0ca48d384f6 0xca410083249097)) (q (w 0x12b41b684aa91ab 0x236626f85a891af 0x107a25bc4c1096d 0x10b440a48db87ba) (w 0x2056201855e885b 0x171a46ec3db08be 0xda420f48df88ee 0xe9c04c48e18846))))) (q (q (q (q (w 0x3ac00c4099873e 0xe6422f43a781d2 0xb2c09148e388c6 0x35c0ab48e58172) (w 0x23a613d856691cf 0x562475c6890be9 0xefc25648ed908a 0x211416248ef8306)) (q (w 0x23ce08488e711e3 0x170a47ac431083d 0x1641c548f7840a 0xc6a47cc45f08b6) (w 0x156c2c148fb85da 0x5ec1e548fd852a 0xd2c1a384a90956 0x149e1d2852691ff))) (q (q (w 0x177e22685df0ca5 0xc92329c50909cd 0x23ac32a417582ea 0x44c22887fb0cab) (w 0x110c21e834e91d7 0x231e21d88c69203 0x11421e1c3bd0785 0x149a481c37d0216)) (q (w 0x149e2a385430406 0x241614a829705a1 0x1ada483c10902ad 0x1582484c69102c6) (w 0x10ac2d6490b84f6 0x794469490d8aea 0x24462c5872c921f 0x96419449138e6a)))) (q (q (q (w 0x245e0dd81b2922b 0x1c9a48cc3090649 0x162c39a491b8b2e 0x1cb4486891a923b) (w 0xbce1798174923f 0x247231ec63d0679 0x107248fc72d123e 0xb9c36f492186ba)) (q (w 0x1074015841e9247 0x249617382c28057 0x249e39385970e59 0x1c7a494c1810649) (w 0x24ae16c82e705a2 0x2482496c25b0645 0x10c42d649218056 0x24c621884a8925f))) (q (q (w 0x1cac14a85871236 0x24d627785ce9267 0xe8439689330abe 0x1c941a7851b074a) (w 0x6ca48fc91f0e56 0xa9c15489338052 0x247c49a8566926f 0xaa40cd8932923f)) (q (w 0x124c48d4933854e 0x247e396891f126b 0x246a49cc3d71235 0xe84254493b87ba) (w 0x24fe1a7893d874a 0x247c48d83d70862 0x2474396872b0e4a 0x14ac2e749418e5a))))))) (q (q (q (q (q (q (w 0x16b42ad82a89287 0x1cd438e841b082a 0x165c2c585990e4e 0x106e4a0872d123e) (w 0x158248fc0b70551 0x16d24a0c57704e6 0xb4a4a2c5370ce6 0xfe42d44947852e)) (q (w 0x252e2b985c29293 0x1c944a6c4311241 0x254608982c6929f 0xaa24a9c27b0551) (w 0x17ec153495584d2 0x253e249894e92af 0x25661c0847508b5 0x253e396894f1235))) (q (q (w 0x16e24adc1bf09c1 0x9cc2b1495d8ad2 0x44c228495f8aee 0x18ee31d833c92c3) (w 0x157c2b382950b0d 0x1cb44a7891c92c7 0xcf6326833c929f 0x1962326c43f0b59)) (q (w 0x48423146598cc2 0x259e29588c092cb 0x170a4b4c4291241 0x25b62bc896b8906) (w 0x25be25683fd095d 0x16e24b8c84d0b85 0x24bc48d49738c4e 0x155c488c9110e6a)))) (q (q (q (w 0x24724bac72d129e 0x140c1cc83971262 0x25d42e6872d0836 0x253c49383d7069e) (w 0x24724bac72b0e4a 0x25de396855b125e 0x255a4bcc07102b1 0x1c7415483a703ba)) (q (w 0x1bf42c585990e6a 0xc7a0eec72d0e4a 0x10c448e43a7855e 0x249c4ba897703ba) (w 0xa9a37ec72d129e 0x56239ac2a90052 0x12e243dc07110f6 0x2bc14944b98676))) (q (q (w 0xa4e0c984b6815f 0xf9a141c1910505 0x131c2c143e78672 0x160e2638584896f) (w 0xfaa1adc33506b5 0x63c0f343eb8672 0x7ae0c781ea83cf 0xe220f4c18f03d1)) (q (w 0xce41f24389866e 0xfa619c83e887cb 0x16021aec33506b9 0x6441404581898e) (w 0x161626385868503 0xe2a292c4c50a49 0xcdc3f8438b866e 0x138626184e08b0f))))) (q (q (q (q (w 0x138a294c4c50a51 0x125445b44e38986 0x218626388608fe3 0x23f201ac1930069) (w 0x100c07b48b7898e 0x23f6249893081ef 0xdfa0e8c18903a1 0x12fc2b8437f865e)) (q (w 0x9b60c5826c897f 0xf4a289c4bd0a25 0x61c0d543d38662 0x15c60c0865c8357) (w 0x20aa32ec52d1059 0x62c413482b866a 0x20b638c8886904f 0x21da443c48511fd))) (q (q (w 0x17540024877912e 0x162e980048bab 0x6522e9c5ff0329 0x180c0ca45ff8c02) (w 0x65630281948c03 0x17b21b2c63f06c9 0x19fc2f345ed8d12 0x179633b85e48bcf)) (q (w 0x17a22f7c6610bdd 0x18d42f845e98c6a 0x180e34186188be3 0x122ffc6830bfd) (w 0x19f430040058cfa 0x178e32f85e28c03 0x186a302c65f0c75 0x18a42ea46198c52)))) (q (q (q (w 0x6360c680188bab 0x620c9c1930031 0x64400c418f831e 0x65e0cb80188323) (w 0x6230dc7110031 0x1c5400c46298e2e 0x18ee36e80188c6b 0x6231fc71b0031)) (q (w 0x1a5400c465f8e26 0x2e00581a28033 0x68a008c0110345 0x1c1c0d14015802a) (w 0xa4e19d82928347 0x22da01ac4c10069 0x131c07b466187f2 0x64e19d819281ef))) (q (q (w 0x186a0d1c78b0345 0x1e64314461b8f1e 0x18d63cb86348c53 0x18fa31dc6e70c75) (w 0x1e4c32f463f8f3a 0x6635080188cbf 0x173a33bc16111e5 0x19f639689350dfa)) (q (w 0x2492322c8750c89 0x25a4493467f821e 0x24e4392872b069e 0x1c94395834f0e5a) (w 0x7e00f81b28d07 0x1a26008800b0321 0xc6a34ac37d08a5 0x43c36f46a185ba)))))) (q (q (q (q (q (w 0x1b762328489089e 0x1cb237ec4311235 0xef429847079222 0x1cb4490891a877b) (w 0x244c39686fd0e4a 0x122449185b88e23 0x15c0f4471388ca 0x1c5e08586de8e2b)) (q (w 0x24ac16980570249 0x20fc34285b905b2 0x7a238bc717089e 0x2ec16b82d303f6) (w 0xf343948717001e 0x122436f84650e6e 0x1a1441f86dc8dbf 0x1ca436f871f0e26))) (q (q (w 0x14ea36ec737079a 0x173a36fc31d0bb2 0x15cc36e84a9077a 0x15a433e86831226) (w 0xef638387110ab6 0x1cb41de86fd1225 0x19f632a8158877b 0x247436ec8fd1235)) (q (w 0x11d4396845b072e 0x1cb41de86831276 0x1a0e1fb8814877b 0x1bf62b083f90acd) (w 0xecc388c87902b1 0x1cb449a83bc8e27 0x1c5e32a8452877b 0x1c6e2e382050a49)))) (q (q (q (w 0x211c228471f92d6 0xb9c237810f0b76 0xb7c2ec831c8e4b 0x1e4e23789028f17) (w 0xf9a40ac0b707cd 0x5ec25648b7817a 0x16da479c489077e 0x89c18e48ff8ce6)) (q (w 0x23b647682c49223 0x4400a800b1111 0x24761e685629113 0x17f40ad492384d2) (w 0x249e1dc853a924b 0x1c4388c711075d 0x1c41dc87109257 0x1c9249ac1671263))) (q (q (w 0xa9a49cc50906fa 0xe5c22d493b8376 0x11d424888fd07ba 0x255e34385b8929f) (w 0x25d634285070b69 0x17d24bbc847089d 0xdf42ef497b92ae 0x124c4a645df8a12)) (q (w 0x25f632a844e929b 0x25fe39985910e59 0x25dc2dc4981877a 0x260e1738977821e) (w 0x16e433f8551089d 0x26163f9831a8aa3 0xbfc2e3498782ae 0x262e06784209313))))) (q (q (q (q (w 0x204a4c6c0250319 0x4244bc498f84d2 0x260e23789829323 0x212e287850d1095) (w 0xca4192820104c5 0x252629f89489327 0x15542a689730cfd 0x1c6c2e1454d88de)) (q (w 0x16b238dc57b0aab 0x43c2a849738ad2 0x11bc227455188de 0x2f448f49958216) (w 0x265e14b85c8923f 0x22224ccc39909f9 0xcf41e9472b8e56 0x19be2eb866e867b))) (q (q (w 0x108420e80b707d5 0xdac1b385429113 0x15e41eb855e9337 0x267e0738420933b) (w 0x268628b838109f9 0x20ca12fc25f0651 0x14404b48338a56 0x269608d87f09347)) (q (w 0x269e090838708c1 0x1b44d4c379075d 0x33c2fe81569357 0x26be17a82d4935b) (w 0x1612499c9330b09 0x266c20e49b1852e 0xdb41b988329337 0x266e29585151336)))) (q (q (q (w 0x7944d9c11905a9 0x118405d83e8936b 0x26e61e184ac936f 0x212c15c823b0631) (w 0x16ec2dc856f0ada 0xedc28685368633 0x26e421484aa8a1b 0xd9c444456d8926)) (q (w 0x21d44ca456f868e 0xe2c230484b8bea 0xfa400780bb1377 0x9ec15349bd91f2) (w 0x41405580cc937f 0x25f40ab49c18206 0x270e2eb867a92fb 0x1806300860b03a1))) (q (q (w 0x14ea4e2c3590841 0x170a29dc3af0c86 0x136c1a749c78a3e 0x10d4215834e9393) (w 0x111c21f834e8857 0xdfe320837e887f 0x150a223c4db0b5d 0x26dc22d46418a2e)) (q (w 0x272e16f831a936f 0xc7208bc11708bd 0x15f42d549cd85be 0x147417e85c8939f) (w 0x274e14b858293a3 0x26024eac4dd0b5d 0xe6447e4981868e 0x210422749d7872e)))))))) (q (q (q (q (q (q (q (w 0x1e2e3c5853c93b3 0x276e270819b0b05 0x1722419c3c31065 0x124c44449dd8a46) (w 0x19061e1864093bf 0x16e24f0c5770b59 0x76c168483d907a 0xf8c2b349e384f6)) (q (w 0x279e29885ce93cb 0x27a61d2839b08b5 0x10aa23fc47f1295 0x27ae1ee849513d2) (w 0xd3a4f6c36b1241 0x9ec16949ef873e 0x10ac4f5847e93e3 0x27ae29085c488ff))) (q (q (w 0x22de2af88b70ac1 0x1ca424887ef1235 0x12bc0bd848e8e53 0x8224f9c49311fa) (w 0x50409f826503ba 0x12bc247855b02fa 0x124c47e841d13e6 0x1cac1b58533068a)) (q (w 0x112c26f87070aee 0x26041de844106de 0x1cbc48d897f1226 0x1cdc4a285070a12) (w 0x1c1c2b4872d09aa 0x1a5c4f9891a827f 0x2604225813f0772 0x1cb41b78441068a)))) (q (q (q (w 0x1ca4489897f077a 0xef4396836b0882 0xc8a09fc91312fe 0x9ec49b41dd85e2) (w 0x110409f85ae84cb 0x4fe489897f077a 0x110409f84470e61 0x4fe489897f077a)) (q (w 0xef41b786dd0e59 0x11042d7891312fe 0x25fc1de84651226 0xef42208607027e) (w 0x3b209fc91312fe 0xb9c2a84697800e 0x1b760e184e08aa3 0x16b2383c1ff03cd))) (q (q (w 0x13740d947298af6 0x1cb628e85c48e57 0x57238dc71b069d 0x15ac2dc472f8226) (w 0x8dc11d85d68ad7 0x1cde14388268e63 0x12fa489c399117d 0x3a420f491b9386)) (q (w 0x9fc16b494587c2 0x260632a815c92ff 0x1582464c3991191 0xf8c08b49c384d2) (w 0xf8e1a58524822f 0xb4a4f9c4d70a79 0x210416249f59046 0x27de06b815a9083))))) (q (q (q (q (w 0x16b24fcc269054d 0x146c2e149fb8afa 0x1926324866893fb 0x16ac334c3ff0b05) (w 0x2806087844e93ff 0x280e01480b70319 0x16e2502c1df05a9 0x10cc2104a0788ca)) (q (w 0x282e15d87509413 0xec2506c1e105ad 0x15c0c74a0f90e6 0x284e17385ba9423) (w 0x114250ac1c90441 0x165c3a44a1786fa 0x17662ec88b89433 0xbac18d828f0b71))) (q (q (w 0xb7c41889cc85d7 0x1224242834e9437 0xb6c159831a943b 0x8a4116819485b7) (w 0x5400887008453 0xbdc16a422d8e8e 0x8b6005822c943f 0x28861ff83f50abd)) (q (w 0x209a511c2450441 0xff445d4a258152 0x10ec32088c69177 0x118c0f0838a8c83) (w 0x289e05b82d711c6 0x13b21fac3f51029 0xe6c1c4481586fa 0x8b2514c50509fe)))) (q (q (q (w 0x9fc169422d8e8e 0x28b618083249457 0x28be10082030b91 0x2792518c373069d) (w 0x28ce39f87011046 0x28d613b85770ac1 0x28de16a80b905a1 0x117a51cc10b02b1)) (q (w 0x141c1d54a3b88f6 0x276c2d643ab80be 0x185410949db8b5e 0x22e40e7880a8c2b) (w 0x28f615282d69017 0x27ba51fc0b50321 0x27be231846107ee 0x107c520c36906b9))) (q (q (w 0x29161ef8a438846 0x159a523c3dd0acd 0x29261ee855f052a 0x159a0f7c1ef1145) (w 0x228e1ee8a490502 0x176611f85d91399 0x8960c7818d0449 0x292e16e81710639)) (q (w 0x13f2526c3a50a51 0x14e2383c5050e0e 0x16b426a856911fe 0x225c3e648ff8b5e) (w 0xe9e11983a6949f 0x1082528c25503b9 0x274a529c37306d6 0xe942814a558b82)))))) (q (q (q (q (q (w 0x273252bc38108c2 0x6944fc4a598462 0x177410782c113f3 0xfdc1f4420f90b2) (w 0x15cc4b588b694b7 0x297628485b692d7 0x30608680c10265 0x16aa086c5731215)) (q (w 0x28c614081a11462 0xe6e27f839b0a09 0xe042e78415116d 0x13ee510855f09f6) (w 0x1dda402c2331009 0x29863b88a5f8b2e 0x165c3e94805900a 0x1e44024a638f56))) (q (q (w 0x1054283841b14c6 0x157c26a85cf09fa 0x166439d480586e6 0xd541d84a658eee) (w 0x22dc23a846094cf 0x28841b9834f0862 0x29a6261855f0672 0x10c4078835b005d)) (q (w 0xee429e402f888a 0x1d342cc87d281e3 0x20142e68a6886b7 0xb3c164832309f6) (w 0x28841a781c903c2 0xa040e184c30672 0x2f41b984e10336 0x22da27dc5610abe)))) (q (q (q (w 0x173452b88058862 0x28841b9834f0736 0x295e261855f0672 0x2012534c2330ff9) (w 0xe9c3644a6b9442 0x17cc315859b0ee2 0x28643a043a782b2 0x1b41ad83a714db)) (q (w 0x64420d8445005e 0xf7422a89a70a06 0xa0419c8a6b0702 0x15842af80bd0336) (w 0x41c1cd852f0b9a 0xe9e22a84ac805f 0xa041658323005d 0x295c2b080bd0336))) (q (q (w 0x256c0e281c309f6 0xce4510834f09c2 0xbe1b984c30abe 0xbc0af83a714d5) (w 0x13ec1cd8a570b9a 0xce45108373069e 0x1f02017c4c30abe 0x1d021d3c7470b32)) (q (w 0x1d2220dc5970b32 0x13ee20d87a70b36 0x1bd2017c02f0b55 0x79a52bc7650212) (w 0x15c1678281033a 0x161c1d084610a06 0xce425083a7118e 0x28842b0855f017a))))) (q (q (q (q (w 0xbc24d85cf0a5e 0x16aa017ca21100a 0x1314344834f09be 0x13f42828a3503b6) (w 0x22dc4d084591462 0xbc4a1852b082a 0x157c05e83391442 0x166c3d0402f8ac2)) (q (w 0x16643a943a78e86 0x4dc24744158fb2 0x16b222cc4a9095e 0x2c314402f805e) (w 0x2a282c7c90022 0x14122c3c2470482 0x1c0a402c2470482 0x1c0e3af80110016))) (q (q (w 0x2632322c645075d 0x2636110821f00a2 0x2632381c0150e05 0x74c4d0c2d5146e) (w 0x11541fb83ea9463 0x22e432183ae88ab 0x38c156464386fa 0x14b410f4a6b8362)) (q (w 0xb5c0fd82d294df 0x29ce1fb83e694e3 0xe2e23188e30715 0x3fa458c8b1096d) (w 0x147427f403b8076 0x160253ac52f03ae 0xd42b045819162 0x29de1e185469163)))) (q (q (q (w 0xa4a53cc1b10559 0x18dc2474a7b8a56 0x15cc2e24a7d8956 0x2a06177832494ff) (w 0x19b2541c3a50a49 0x15a448e466d8a5e 0xd141a3848e923b 0x171454185c6950b)) (q (w 0x107c01580ec9507 0xefc1e2834e950f 0x8c01482229513 0xaac1538a3f0b9a) (w 0x16b41b9895a9517 0x256c2d74a8d8b56 0x2a342c183ff068e 0x2a3e26b853887ff))) (q (q (w 0xc8a548c5590971 0x124c5044a9385ea 0x14544cb86749413 0x2a5626d8548932f) (w 0x276254bc84d0b91 0x1b411049d9821e 0x2a6e02c81229533 0x2a762be82f90b89)) (q (w 0xd3a54fc3c30951 0x47422f43c7878e 0x2224004835c9543 0x73c2744aa387d6) (w 0x2a96123832889d3 0xa542ad80bd0505 0xd1c1a583ca817b 0x2aa61be87e0954f))))))) (q (q (q (q (q (q (w 0xaa2555c295054d 0x27b420e4aad817a 0x904183832293db 0x2ac6029821e955f) (w 0xaac15380b50505 0x120c29285ca9567 0x14bc2e745cb8696 0x2ade1b88040956b)) (q (w 0x20ea558cab10445 0x16ba55cc3451202 0x28fa55dc41d06d6 0x2af616982d503be) (w 0x2afe12d82550459 0x12ba560c4791069 0x31c0824ac3918a 0x2b1e03c815a958b))) (q (q (w 0xa6a564c07902b1 0x16e405f82690ad2 0x210c34381330586 0x22ea05fc2e70bda) (w 0xcec01a429b885e 0x22ee19c8a02806b 0x29521fac41707e9 0x2ec22a4a038806)) (q (w 0x256e261895a88ab 0x21b23f7c4950fdd 0xcdc489486d8a5e 0x232619c88c89227) (w 0x29e2344c0150d11 0xdb42b74a5581d6 0x29e621a8aba8adf 0x23e2216c00d0859)))) (q (q (q (w 0x222c4b148f990a2 0xcf6198833c92c7 0x27ba320c52b0c81 0x225c54649ef9166) (w 0x26f642889bc951b 0x20604080070105 0x13f427f805b0711 0x256624889588107)) (q (w 0x1532344c1a30d11 0x7fc292454d85ce 0x1c0e3af87029577 0x161637e85850ac1) (w 0x48a565c5db02b1 0x1d82091c0070012 0x2b3e3ad8acd8b2e 0x1da2568c2ed1079))) (q (q (w 0xda43b0858b0b5e 0xc0c1914ad386d6 0x2b5e46385ac95ab 0x6ca56cc3970711) (w 0xaaa56dc2830012 0x2a341554add8046 0x13f402d81e695bf 0x11401941e789fe)) (q (w 0x2b8614b85aa8067 0x15aa571c48b0b8d 0x2a34153456b85ce 0x14a2572c2730aee) (w 0x892294c4ff0736 0x5430d4225802a 0x91c12085870022 0x4400a863e8b0f))))) (q (q (q (q (w 0x492573c7cd0016 0x2cc0764ae98166 0x2bb642385b895d7 0xdd40214aef932a) (w 0xdd624884608087 0xb4a578c0b305a5 0x67444a87158e2a 0x39c1544af385de)) (q (w 0x2bde24985ce95eb 0x1e4a57cc4a70a91 0x161257dc685107e 0x12542e74afd8526) (w 0x14842c089ea95ff 0x2c0623b85c893d7 0x26fa581c4891189 0x64a582c2650376))) (q (q (w 0x13040058011002a 0x2c261378688960f 0x160a585c24103b9 0xee43584b0d87f2) (w 0x1be423787ba961f 0x2c4e12383229623 0x28dc16a80590249 0x2c5e20189da962b)) (q (w 0x157a58cc55b150d 0xf740154b1b87ba 0x34e06985d4963b 0x259258fc11d08c1) (w 0x25742d64b21870e 0x22d433988b892bb 0x2c8e25c85028ce7 0xaa2592c27b05a1)))) (q (q (q (w 0x2c9e13d89bf0052 0x6bc594cb090551 0x16042e24b2b8052 0x21ac1b488be8b03) (w 0x12da1b4c41f0846 0xf8e541858107c6 0x2b7245fc4571629 0xdb42d74add804a)) (q (w 0x11140774b1586de 0x160a597c431165b 0xaa2598c27b04de 0x80c27f4b338166) (w 0x3a415445298a52 0x113c48e85b8966b 0x27fe4ff85ae923b 0x47c4c64b3789ba))) (q (q (w 0x2ce60c08328931b 0x19a42c183f90055 0x2cf617c82d29677 0x1fc24a3c9471215) (w 0x1aea02dc05700b6 0x2c3678011002a 0x23dc2e34b3f8d9e 0x44005865e91ef)) (q (w 0x3c232fc7c3002a 0x17e443d889b0996 0x1c41dc881b0226 0x2d0e0e98a369683) (w 0x2d1600a800b031d 0x15062e285410b55 0x18a45a3c5910c35 0x2d262c887488c53)))))) (q (q (q (q (q (w 0x4243754b4b8e9e 0x2d3e0ac881b169b 0x2afa2a0c5410645 0x68c0c68595054e) (w 0x44005850504aa 0x15cc2be8689002a 0x9544968541098e 0x165428245418646)) (q (w 0x54583868910e2 0xc0c183859d149e 0xa9c1164abf8a82 0x54005818d157e) (w 0x167452780110d12 0x150418183070346 0x1eb42c887a6957f 0x73c08486f296a3))) (q (q (w 0x17d442182c10586 0x15cc2d54b53969e 0x227e0e7889e96ab 0x1f425abc4d30761) (w 0x2d323eec7dd0b22 0x16fc57c4b4d8226 0x137419485ab0b5e 0x15062a08abf04b6)) (q (w 0x2afe2d484a10b85 0x2afc263857b0785 0xbd41684abf8a92 0x22b629588ac95f3) (w 0x1f525acc52d027d 0x1f525adc5930b2e 0x2d2c5aec5950b32 0x37406a86c89697)))) (q (q (q (w 0x2d862cc87a696bf 0x1ed25b1c5990da1 0x35c3ad4b658b32 0x35c3a04b678d82) (w 0x240a5b4cb5f0d7e 0x203c40d4b6b90ea 0x2c30d4b6d8422 0x2dbe3e08011002a)) (q (w 0x14125b8c3030649 0xde42754505802a 0x238c1b4845e89d7 0x1fba1b4c49507ba) (w 0x1fba5b9c36b06e6 0x27b21b6c36706da 0x22cc3f88b731226 0x244e1ee849508be))) (q (q (w 0xd545bac0790765 0x2de6119831c96ef 0x2dee15781690635 0x1ff25bec0791119) (w 0x19ea5bfc23100de 0xa2c13684bf0c32 0x131c26185a88c33 0xd541be87d09703)) (q (w 0x1dea5c1c3b1075e 0x13a2340c6810e42 0x1e1448047218a12 0x10cc3d286e90912) (w 0x25c0e08260970b 0x5a436842618136 0x2e261268326970f 0xcec19c834312c5))))) (q (q (q (q (w 0xbb42378aee9717 0x2e3605a841e95df 0x7a601a84f903d1 0x1142129c253064d) (w 0x2b8c37448419082 0x2b8e16f82dd0f62 0x81e10382030135 0x2e3e089806f02b1)) (q (w 0x1c2a5c8c7310cf5 0x12fa5c9c2430492 0x270a147c28f1722 0x9d416949c38ad2) (w 0x2e460d6870a84eb 0x8825cac115106d 0x44c3d041e383c6 0x1d065b08740972f))) (q (q (w 0x16b25b0c5170a89 0x4243744b99888a 0x145c1c085009737 0x12ac2428a88973b) (w 0x2e7e4798901095e 0x12fa5d0c6a30dd2 0x5945d044bf8cf6 0x1e143d2815f02d6)) (q (w 0x3c233dc1690d92 0x15a452e4ba1847e 0x159c37e83e69747 0x1a1c43a891c87cf) (w 0x2e96182870a923b 0x22c43d58ba30f51 0x2e8e3c2852d0a5e 0x564162806d1429)))) (q (q (q (w 0x2e9e29685ce942b 0x2ea62fe85dd1429 0x12ba5d2c3011749 0xa444374bab9512) (w 0xc2c186870a975b 0x17cc30f8a148617 0x28561f7833c861b 0x1382481c6551205)) (q (w 0x25e25d7c5ad06e6 0x8fc18e862b0be6 0x17cc3158b7a9763 0x2ed608482c29767) (w 0x29da187c205061d 0x2a242584bb789b6 0x12aa5dcc4450af6 0x22c42e74bbb90ce))) (q (q (w 0x10ec2554bbd8ae6 0x10040a94bbf9372 0x12b421e8a888803 0xc3c4a54bc18956) (w 0x15cc2e3430f977a 0x2f0e2fe8978977b 0x18325e2c3070e15 0xdf444f4bc780f2)) (q (w 0x229628388a4913f 0x20ea5e4c475118d 0x12244634bcb918e 0x2d525e6c4ad095e) (w 0xc0c5e24bcf89aa 0xd2c341871a978b 0x15e42e34bd1868e 0x1454295854497a7))))))))) (q (q (q (q (q (q (q (q (w 0x8c43d586a30792 0x26e25eac2270466 0x8c43d586a302f6 0x2f5e3c287a50466) (w 0xb745de848b0dd1 0x203c1084bd985b2 0x2f761be884097b7 0x2f7e3d685890f5d)) (q (w 0x88428083b51355 0x91428c81d70a8a 0x16bc26e870a9357 0x80c2804be193c2) (w 0xf041e34be383f2 0x16ac45285488783 0x22961398936878f 0x151c28c84dd0e16))) (q (q (w 0x95c3854be58a8a 0xa541ff4be784ba 0x263c1614be9951a 0x17cc30f87fb131f) (w 0x2fae089831d0c56 0x6b4545cab11515 0x2e445594bed8e16 0x2d541b986dc9723)) (q (w 0x2a3454546dd8c0e 0x273c2be8bae96ab 0x15cc5aa85ce939f 0x144e337851296ab) (w 0x2e5a337c66509d9 0xb7c5f54b978922 0x2d825d7c7410eb6 0x26ac5f088c70936)))) (q (q (q (w 0x2ebc1138ba90c96 0x1ec416f87850f4a 0x20643ad8b970ee2 0x26ae2e784910f42) (w 0x14d403689a90a01 0x75c2db82210a0e 0x6b4546870b0ad2 0x192c3468ae51516)) (q (w 0xb7c3c282271752 0x1eac3a085cf0eb6 0x2e5c3d089ab175e 0x1d6c3d885cf0922) (w 0x14d65a888190ee2 0x17f44d4c0791035 0x1a8c1e48be49357 0x18ac4e68a59044e))) (q (q (w 0x224403c881b0be6 0x1e9c2e784910f42 0x1dc43ad87b10e82 0x2d8629a87271032) (w 0x17cc2e78b971591 0x1eac11989cd0c56 0x1ec43b8875b16c2 0x2faa29ac5350e4e)) (q (w 0xb7c315830d044e 0xc363ad81130e82 0x72c512c2871449 0x26a2564c2c50586) (w 0x44c16286250bb6 0x2f5c037882096c3 0x117c0bd83db0d46 0x4243748479106a))))) (q (q (q (q (w 0x200430f82c5020e 0xf6e0e787850f4a 0x20dc40d81d51531 0x159c312827d0bb6) (w 0x1c2c22983cd1592 0x250432d81b1035a 0x6e41498ba91516 0xc344e6831b044e)) (q (w 0xa743c287a30a96 0x1ea43ad82df0e82 0x1e447641d596a2 0xdf40ea8727039e) (w 0x173c2488b970f42 0x1dc43ad87b105be 0x75629a87a91032 0x26da186c5f31351))) (q (q (w 0x17242bd850709d6 0x21da275c47711be 0x1e143d2851f118e 0x23b6149896a8a6b) (w 0x25063d7858b0f4d 0x20ca457c37d115d 0x25c44b688ed09b6 0x20ce3c287a50ae6)) (q (w 0x12440ea88ed96a2 0x2d524b5c8190b9e 0x1d045a887850dba 0x25ae40c81d512d6) (w 0x16b42d7857b1391 0x1e143d2851f118e 0x89c2be8bec92db 0x146c4638beb0b5a)))) (q (q (q (w 0x1d043c287a50a3a 0x12443d081d50ee2 0x25ac40c875b0b9e 0x1e945e888b69393) (w 0x224454cc5730f0a 0x25b44e487a70526 0x173c24881d512d6 0x6b4559496b9032)) (q (w 0x2b265c887409393 0x1d6c4b58bd916a1 0x25ae40c81d50ee2 0x2aca476c49111d9) (w 0x2f6457181a50afa 0x8cc18e821305b2 0x1dc43a088ed0f56 0x17cc31585f90c22))) (q (q (w 0x1d6c5cb807902b2 0x25ac39381d51032 0x231c46648ed8b9e 0x1ea4119851b0a72) (w 0x141c4b688af0f56 0x17e4332889b11da 0x1c9c03c81590bea 0x2e5c3d0881912d6)) (q (w 0x1e143d285cf0922 0x7560ea87710eb6 0x1c9c3d481cf16c1 0x23b616f852d0a56) (w 0x194c264c4c90a71 0x18ac31786631136 0x2a224b5c509139a 0x23cc5e688c7110e)))))) (q (q (q (q (q (w 0x25ac11f86a302f6 0xdf428487250dd2 0x1e9429787a70f52 0x23b43d585cd0f0a) (w 0x25b646384aa92d7 0x2734186c30d0c55 0x1eac4b587270466 0x1ec40ea87a111da)) (q (w 0x23b640c87710eb6 0x22424b5c2df178d 0xf6e16f85cd07b6 0x56c0d280cf0555) (w 0x189430885db042a 0x24dc13482c10c46 0xf6c34283c709ba 0x8c435180790792))) (q (q (w 0x1ea40e7896b044e 0x14b429587270f4e 0x23b440c82df0e82 0x1d6c3b881d50f62) (w 0x14341bf83b2878f 0x6a426684d30baa 0x18e40ac8213014a 0x84a0d4c23300f2)) (q (w 0x2f24257437f899a 0x11cc25543db895a 0xf6c1df8a89118e 0x21cc44d81a887b7) (w 0x18bc0e685f31002 0x8cc4e6896b0c56 0x139429787270f4e 0x112c16f87090f06)))) (q (q (q (w 0x29c2a786188353 0x11c408489070586 0x14e41f8839106c6 0x226c45a85b71172) (w 0x18bc2f9861f0d0e 0x1e0c4e6862b0c5a 0xb7c3a0829d0f46 0x1ea4284844b0b3a)) (q (w 0x75440c88ed0352 0x1eac3d8875b0ee2 0x5ec37441cd878e 0xb0c0838109106a) (w 0x2e8c45a826908ca 0x18b430f88910d0e 0x1e9c3c287a50c56 0x29c30b826c86c7))) (q (q (w 0x42448385d30586 0x5ec36486e905b6 0xa7438487a302fe 0x1dc43ad82df0e82) (w 0x12fa1c8c61f0be6 0x22d42db873107e2 0x16441c8868505b6 0xb7c38487a306c6)) (q (w 0x6a43d485090b3a 0x8dc11d87b10eb6 0x1b2411987270f4e 0x206447683db02fe) (w 0x1e943c281d50b9a 0x1dc40e6823f0d46 0x2d420d4c3c70f56 0x14b401a852f1532))))) (q (q (q (q (w 0xc36186831c839b 0x1e9c1868bd91121 0x1d6c40c81cd0e4e 0x1e840d481d50ee2) (w 0x17d425a866e861b 0x20cc1be89a90f5a 0x1ea429a81cf0f4e 0x1c9c1198bd50f56)) (q (w 0x1e841868819039a 0x7542e687710eb6 0x5fc5e041cd8352 0x83c33584ec861b) (w 0x15ec25a89b706f2 0x170c0e782d90f5a 0x1e9c3d485c91296 0x14b429585350e4e))) (q (q (w 0x11dc2e687410eb6 0x141c5e7853886c7 0x2244317894b1136 0x148c5644391863a) (w 0x17242bd857d137a 0xe4416c8bd911be 0x1dc43ad852f0f4e 0xd8c3d584770b9a)) (q (w 0x7540d481cd1032 0x15ec27889b6878f 0xb645ec88df0b92 0x1e9c1c884770b9a) (w 0x1eac23b87710eb6 0x6a40e6881906c6 0x1994275436383aa 0x183430782d917b2)))) (q (q (q (w 0x1ea40e780791042 0x1d6c1e3872706c6 0x6a40ea85cd0ee2 0x12a21b1c819039a) (w 0x2afc2e1853f0b4e 0xe462e687850a6a 0x1e9c448830f1779 0x1a8c39383db02f6)) (q (w 0xe443d5823f0466 0x11dc40c8363044e 0x1dc43c287a5039a 0x6a60d481d50b9a) (w 0x73624283c31799 0x151c04f81c509c5 0x145c46041d584a2 0x1884162430f8f4a))) (q (q (w 0x1ea41b1c1cf1042 0x7543938079061e 0x1114480844300d2 0xb7c0af87850f4a) (w 0x1ba43ad8b970f62 0xf240b486c902ca 0x6a43b8816b0d46 0xe465db8818861f)) (q (w 0xd3c01f8ac517ce 0xc3c25884850912 0x1ba435186c90792 0x173c0b2816b02d2) (w 0x6a40af87850f4a 0x124433d430f8ee2 0x1ea444f8726878f 0x2404034851703aa))))))) (q (q (q (q (q (q (w 0x1e143d284451132 0xf1c3d0815f0eb6 0x151428387710352 0xe441a741d58792) (w 0x75425884850912 0x1ba435186c90792 0x2e5c0b2816b02d2 0xb7c18782270cf6)) (q (w 0x1d6c3c287a50f62 0x7563b881a902be 0x17242a281c30615 0x12c4480851f0a86) (w 0x1a8c364848b0792 0x5940b581690dd2 0x1dc43c287a503aa 0x2aca0eac1a902be))) (q (q (w 0x2a242ba857f12b6 0x12c45cc85af078a 0x1e143d28819088a 0x1a8c0ea815f0e82) (w 0x6a40b486c902d6 0x1545f1430b8ee2 0x1ea441b809f012e 0x3140a180e30e16)) (q (w 0x41408184df0a12 0xb7c40c85af11fe 0x7543d5875b0f62 0xd3c01f8ac50932) (w 0x1e143d28489090a 0xc2c24b816b0d46 0x59437481690d92 0x6a40af87710b9e)))) (q (q (q (w 0x50c08241d58e82 0xfc0ea8227013e 0x12642428489069e 0x1a8c364830b092e) (w 0x5940b581690dd2 0x1dc43c287a50b9e 0x1ba20eac1a902be 0xc2c245830f82ca)) (q (w 0x7560d4877103aa 0x6a40ea85cd0cf5 0x9645d241a98ee2 0x7560d483250652) (w 0x2f12185c24f126d 0x6a4192832904b2 0x16342c987e88723 0xf6e0ef89b2878f))) (q (q (w 0xb4c16b81fb0629 0x56c407821487e3 0x8140ff82d488e3 0x12d648e85f488e7) (w 0x56225fc5910fad 0x1e431c44e38fe6 0x1436037863889d7 0x147e2cd85930e9d)) (q (w 0xba291c56912ad 0x286229ac55b0aba 0x8c4286455d8b36 0x15fe2018b308a1b) (w 0x16b22d3c95b0555 0x1e410a45c39406 0x183e03c8a688ba7 0xac61588a0b0d7d))))) (q (q (q (q (w 0x88a30bc0d7158d 0x2d12111c249035a 0x22da310c1a30022 0x4409246238ae6) (w 0x5c314466f802a 0xb42384c00d0026 0x1f2428247158e2a 0x8c4039860c8a0b)) (q (w 0x1c9e2c987e28c1b 0x44398c18d054d 0x101c06647a38016 0x101c05740ad815a) (w 0x101e4bd8a38819b 0x18ac40082a30425 0x1a642cc86aa901f 0x20be41782109067))) (q (q (w 0xb5a41ac8cd0a79 0x1be244cc6210cde 0x162c3bb489f8b1e 0x17f451c48ed8efe) (w 0x25ae2cb86aa91ff 0x218a4d9c5970fb1 0x297c0d44863850e 0x282e2cc8760936f)) (q (w 0x189418e820d0589 0x1664378420d8c62 0x227c37046318dc2 0x2c9c0c983e6913f) (w 0x76416a4a1984f6 0x2a66584893694d3 0x49255fc1191729 0x2cf2564c0070012)))) (q (q (q (w 0x2262571c0111612 0x7f40a448998d12 0x29a20fec2fb05aa 0x13743e94a6985f6) (w 0x71e0d281a7038e 0x4125a2c1c313fd 0x44c39c40cd819a 0x2d86034814a96ab)) (q (w 0x4125c8c02301f9 0xfc04f40418082 0x1e8e34487a2972b 0x4c00b85970c35) (w 0x6443984b97801a 0x2e960de82aa9747 0x2df25d4c8a90fbd 0x1ff214fc29f0542))) (q (q (w 0xa7c18f82a1901e 0x2d965b28742901f 0x278a25fc4bf0fd1 0x162c3ea49e385fa) (w 0x61c10a4baf8b12 0x9cc57a41878312 0x2f162c587609783 0x2f1e196832f0e25)) (q (w 0x2f2615480df07cd 0x27e616189f90425 0x1ec25e7cb310b59 0x1734514485f90be) (w 0x22445ad87a69453 0xf1e1e38bde9123 0xb4a28fc51f16a1 0x5431d4b5184ee)))))) (q (q (q (q (q (w 0x22425e8c0110016 0x5431a4bd584f6 0x7a5ebc0110016 0x7ec0f3401f837a) (w 0x22420dec5cd09fe 0x15cc54644ff94fe 0x2e965d2810297b3 0x25425efc5770b55)) (q (w 0x16343b84951839e 0x19243294be18efe 0x2f8e42385b48c93 0x70c5f2c1f90c41) (w 0x2d262ca8b4897db 0x196a5f7c10902b1 0x42c49848ff91fe 0x1a241f34bf186fa))) (q (q (w 0x2fd614b856097e7 0x1fb437c81090d1d 0x23fc3c94bf78ed2 0x23fe03c82108f27) (w 0x1e8e0d180150f45 0x99a5fcc541103d 0x84c29e8031034a 0x37c0c642678116)) (q (w 0x2fee15482a70e6a 0x1a8a5cdcb9b0eb5 0xbc41294bfd92d6 0x2841f7861897ff) (w 0x19fc4ca85510b72 0x210c43a86870266 0x58c51c85f50bda 0x1afa050c2e700de)))) (q (q (q (w 0x2c1c5f943ef96c6 0x2c3864551802a 0x2f5a386c0150022 0x16343f24b078f8e) (w 0x94e0bc825296c7 0x2be2386c7b30e19 0x20943dd4bd78c42 0x70c4df89fe97e7)) (q (w 0x28e2600c19b0376 0x1ed2601c6fb00f2 0x1ec2602c7a10b2e 0x1cc3524c079366) (w 0x302411a82129813 0x1eaa604c7b90d4a 0x195450b4b6396c6 0x293c3444c0b82b2))) (q (q (w 0x14ac28a81e6981b 0x303e01185d083cf 0xaac211802d1485 0x304e27b845a9823) (w 0x1f020bcc17903a9 0xc1412941d58b16 0x1dac08987bc84a7 0x1d842c58768982b)) (q (w 0x2bf60cd8afc982f 0x1f825fbcbf70fbd 0x174a60cc76b039e 0x2ebc25f45d3839e) (w 0x2a665288a98897f 0x9bc5794baf912e 0x306e2c887d295e7 0x7543444c1d8fc6))))) (q (q (q (q (w 0x1be408482c4983f 0x1cb2610c7691752 0x6ec191472d860e 0xa0a611c2a7126e) (w 0x2c9c0c74c25852a 0x13e44748339123e 0x9ec16980570a62 0xec2613c2f5164a)) (q (w 0x1bc1b14c298996 0x5600a873086c7 0x30ae371810b0eb9 0x1be43dd81090141) (w 0x2863f687690d66 0x107c08083fb015d 0x84a057c0e715ea 0x19c442c887316ae))) (q (q (w 0x8d407883fb8cf2 0x6640e188a6985b 0x225c1ff8ab2914f 0x1b642c586d0985f) (w 0x30ce338853c9863 0x235412c88a50625 0x2aca452c3250652 0x1b6256dc93715b6)) (q (w 0x307c6064c358b16 0x2f760898bdc983f 0x30de36b85910da1 0x30e648387fb0dd5) (w 0x235418181bb1819 0x2f4261dc3250652 0x219454c4bd18dde 0x1e44174a9985ea)))) (q (q (q (w 0x30fe11a882e987b 0x31063e885970f51 0x310e37885970dd1 0x1f62622c58b0fa1) (w 0x31263f68c478b16 0x1f94625c58b0fa5 0xc16182887e989b 0x2b2021c1c50085)) (q (w 0x125458e40ad8532 0x1a06105868090ff 0x29a2489c4c31225 0x5e40d44a698232) (w 0x161e3e0858682f3 0x2ae2578c0b515e1 0x9bc4a34ab9867e 0xc2e26e830a928f))) (q (q (w 0x1c7a545c5cd1515 0x6744f5471f8906 0x2c761a38bb693d7 0x14325cfc173173d) (w 0x5ac5bf450d82d6 0x2ede0b18bf096ff 0xb52289c4bd0a25 0x225c1ff48bf917e)) (q (w 0x2fa644b8be887ff 0x1c7a55cc3491571 0xcfc58e471f8af2 0x1c9e39387aa963b) (w 0xfa41fb834b1375 0x1a245eb43e98716 0x2f5e10585309377 0x2a6a5f8c35106ed)))))))) (q (q (q (q (q (q (q (w 0x159c22f845b04fa 0x314606b8906989f 0x1122629c3390abd 0x2c8a4b7c4af12de) (w 0x43c37d4c558712 0x121420084aa98af 0x31660b386928803 0x1bc62dc1631471)) (q (w 0x317635a87bd0df6 0x241a62fc1610de9 0xc045734c6182c2 0x319648084ae98c7) (w 0x2426484816118b1 0x10f6255843d1371 0x303400580110029 0x16741778c010346))) (q (q (w 0x2d1200ac201112e 0xc2c2d549b98336 0x1ed2185c291052e 0x1424547435586aa) (w 0x299e1dc8a66968b 0x161a405c3b91015 0x162c5b74b45968a 0x12bc55b81049803)) (q (w 0x1b4462886f0956f 0x197a628c7a70ec2 0x91c1208301168a 0x197e1948325044e) (w 0xc94123824118c5 0x2bf449b4b458652 0x250c2e7827b0a5a 0x316662f86d495fb)))) (q (q (q (w 0x1aca62fc3f71241 0x2bcc2c24c6382ce 0x1aaa579c27b0526 0x2472633c7d3046a) (w 0x319c2c587ed1622 0x17d42fc86111812 0x60c03c888d02aa 0x41c090813f02be)) (q (w 0x33c487811905b2 0x6340d283290646 0x26fc5828b350552 0x9ec5c58af3164e) (w 0x262a0aac819097e 0x22542c2498b86a2 0x173c13d89bf0436 0x55455a8293097e))) (q (q (w 0x225641f899482ab 0x2bce6308109131d 0xc94634c17d0de1 0x167c2db82d905ce) (w 0x15a458d459f8b16 0x11bc2db87b51637 0x83a635c2e71426 0x31b609f820f839e)) (q (w 0xc9416c83010b0e 0x19e463586f102fa 0x162c3b0859f0a72 0xca2cfc2270a12) (w 0x1b441dd861b019e 0x1aac52a82a9166a 0x161c12682731782 0x1c3c173820f027e))))) (q (q (q (q (w 0x17a411387bf0f1a 0x197c16c8c6c8067 0xcc378817d064a 0x14e445c85a30b4a) (w 0x167c346868b1136 0x14243b08293044e 0x31a2019c58b0fa2 0x31821ddc50918d6)) (q (w 0x6043688893131e 0x17740be86f10ec2 0xb641dd868d0bfa 0x1f4401983290646) (w 0x20642c587d90ec2 0x312c25f81550526 0x16dc58d8b108067 0xeee37c82e71426))) (q (q (w 0x1be41738af30db1 0x167e0c087690fda 0x1eec36c816d0181 0x72c35988271622) (w 0x13641428a491782 0xc4c16282c3049a 0x8040848c210a72 0x167c1928329044e)) (q (w 0xb9c3e5854b053a 0x17742f885fd0df2 0xeec345889b0d1a 0x1da43f287df0a12) (w 0x1aca0b6c8190fda 0x1c82142c1831322 0x83c33586790992 0x2d1416c8227027e)))) (q (q (q (w 0x1da40be83250652 0x5b43f687e50a12 0x12fc01987d70fbe 0xc4a019c1550526) (w 0xc9445288d510ae 0x18444fc416d956a 0x319c2fa85f91086 0xb9c03c818302b2)) (q (w 0x57c2c586f11126 0x2ad409f816d178a 0x311c0198155097e 0xb0c4918a00841f) (w 0x24821ddc61f107e 0x13261ee8959118a 0x19e226cc19b1391 0x33c0788167124a))) (q (q (w 0x6ec12c82ab0d36 0x1b04381807909ae 0x1722cfc2270ec2 0x724083805f06f2) (w 0xb041618089075e 0x17e442185e50c8e 0xee40b3815b0bea 0x9a406780eb147e)) (q (w 0xa9c15586ab0102 0x2dbc03c81bb04b2 0x4fc2cf858b0da2 0x89c192830105b2) (w 0xb4504405f8652 0xaac0dd802d8366 0x17c62542c181ce 0x5f419488d50582)))))) (q (q (q (q (q (w 0x2ad440c8b8b041e 0x17e0aa8033097e 0x84a107c15f0509 0xee4308887b09a6) (w 0x1acc2fc8109046a 0x57c0c1820f00f2 0x1f9437c816d041f 0x2ad409f87690fae)) (q (w 0x17c0aa8033097e 0x22342668c2c82ab 0x1acc06783b902ce 0x6ec12c86d90556) (w 0x89c03c8ae70582 0xc9419488d50602 0x4fc0aa817d0fae 0xcc02f87e5156a))) (q (q (w 0x8d440540339032 0x5561738bb480bf 0x2daa0b6c433015d 0x15aa142c5f508de) (w 0x1bc51c430188de 0x134e3ae86e30d36 0x1ed43478845171d 0x1d8437888930d56)) (q (w 0x15ae2c587d90fa2 0x258a2f4c18302be 0x197e1ee8c4f0d06 0x20644a182930bd2) (w 0x12fc0198afd027e 0x1bc56545e982fa 0x2fdc35981090c4a 0x1da40be81830df2)))) (q (q (q (w 0x4fc4a1815f0bd2 0x17a625f803315fa 0x5b412f89090ad5 0xa4c2f4865f027e) (w 0x12fc0198afd1286 0x97c050416d9032 0x197c0b687ed1622 0x20644a18293053a)) (q (w 0x17a425f8afd027e 0x300457340a18066 0x2841828a2d02db 0x28601985e91072) (w 0x209c30480010355 0x13a2000c18b0bfe 0x6d400084bb097a 0xb1410a81f30512))) (q (q (w 0x62e0e7882112a2 0x17e442186650c22 0x2820d5c1130bea 0x173a019c033174e) (w 0x28601984bf184e 0x28417a892d1531 0x86c15340a18066 0x12fc2e7827b164a)) (q (w 0x28601982f50142 0x24da0f9c477189d 0x1bc41742899276 0x2ea437c86b30212) (w 0xf740f94305827e 0x1acc11a830483e7 0x2e8a25dc13f0fca 0xaac02e833901d6))))) (q (q (q (q (w 0x13c40dd806b0abe 0x49c24384f309de 0x237c2e385c504c6 0x1be202ec3230e5a) (w 0x5f42c587e5041e 0x169409680f480d7 0xee407880890b46 0x1f4c36886f10d56)) (q (w 0x1794161806b0fae 0x17e442185e71136 0x2b1c5a685f50bee 0x7cc60880cf182e) (w 0x1e402e85590ab6 0x5f40c081830102 0x89c144826904fa 0x57c01985cf0646))) (q (q (w 0x28409f881913ce 0x319c1b1405d897e 0x2d342c587d10d56 0x60c0f98c170976) (w 0x4fc40c815f0526 0x11dc60981f28103 0x1844133408987ba 0x17e41dc889b0bca)) (q (w 0x1f4c3558c6716de 0x22460b806b169e 0xc84040818300f2 0xb641848303060e) (w 0x4fc40c815f00ba 0xcc25f85cf0142 0x6ec6008c3a80bb 0x167c3b2406b91aa)))) (q (q (q (w 0x5845e840818ed2 0x4b64848259167e 0x33c31285db1871 0x1ac5a682ab0586) (w 0x9a40448081025a 0xb6418482890582 0x173c192832911aa 0x279c019805d16e2)) (q (w 0x12fc050813f1032 0x2174552816c80bb 0x2edc3da406b96e2 0x2063e886f10d56) (w 0x1be43598bb70f75 0x7cc040858b0fbe 0x2ad414980a1097e 0x5f4019805d1032))) (q (q (w 0xcc02e806b0306 0x241c378405d989a 0x1f440c587b480d7 0xb841ca85128103) (w 0x22bc50b822b045e 0x1acc3dd83051842 0x162c38c87df0df2 0x21d433286110102)) (q (w 0x2d342fa85f91086 0x7cc03c8c17169e 0x5f40c184bf0a96 0x14cc2d9829d02be) (w 0xcc40c89430526 0x206050813f00ba 0x20e45b8888102d9 0x2e9c02e80330102))))))) (q (q (q (q (q (q (w 0x6ac4d4405d80ba 0x9e459a408180f2 0xa9c10b82d08113 0x1ec0f140a19612) (w 0x5b60748868825b 0x16144df821b1209 0x2e2c13d80351162 0xa4c4a385848317)) (q (w 0x2e8a0f1c27b121e 0xbf457141f39716 0x6b44df420f85aa 0xbf4090866f042f) (w 0x77c59282d705f2 0x764571422b84f6 0x9e40c7420f841e 0x3f2117c2d505a6))) (q (q (w 0x14f207ec0c502e6 0x158a0b9c31f0b4a 0x120422f425987ae 0x132c266861284c7) (w 0x2792160cc2d04cf 0x14bc09642e184fa 0xbe648f8a42825b 0x87a182c3990711)) (q (w 0x87e296824b035a 0x79e45681fb03cd 0x7ca117ca05045d 0xe6404141e383c6) (w 0x2e405d85668497 0x2ee07483688173 0xc2631289550585 0x25c21b1c4d51741)))) (q (q (q (w 0xb5a1cac3450a36 0x2a144ad44bb83be 0x13360be85af054e 0x159a12cc57904b1) (w 0x2912274c27d07c2 0xe0c22d44ef81d2 0xce419a841c89e3 0x144e58a83ca866b)) (q (w 0x130e26184c50a85 0xe0e1c1812108c1 0x1b7a262c4f111f1 0x1e741a744f18a0e) (w 0x14ce218842f0f9a 0x16b22b5c4310669 0x1cc02f459f962e 0x168e11f867280bf))) (q (q (w 0x22d22d2c23f124d 0x2e843a645c585da 0x17143b545e98d32 0x17fe37187630eca) (w 0x1072304c3d71299 0xbb42d1461386ce 0xbe2ad802e8b47 0x1ef232fc5150105)) (q (w 0x282c39c466b98ae 0x9c01184208cdf 0x17cc4d487b6804f 0xc7450d862b039e) (w 0x1a2e5db86b48ce7 0x1b7e0b581650d25 0x316436989390d95 0x163c3ef470382c2))))) (q (q (q (q (w 0x1c86089844e8e33 0x2fcc396c7fb0caa 0x136c20e80cf079a 0x149c50e836b14a6) (w 0x11940af84a50986 0x1c43228a168a4f 0x1f0c354811306fa 0xed41e183c90f66)) (q (w 0x191429384ae8c8b 0x1d2a293c48508ca 0x16643e846a98e32 0x29c41347198e96) (w 0x1b940b086c28f87 0x20be0b486b69017 0xb9c42047038e06 0x1743544841821e))) (q (q (w 0x1b8c57d85fe8d53 0x1dba42bc76b0ec6 0x163c380485d82d2 0x220662287de90d3) (w 0x223625783c90d49 0x1832452cb590b9d 0x1dcc35281cf05be 0x15a41dd460d8f6e)) (q (w 0xb9c4e5883d0c56 0x20f60e78bdc8777 0x2d4c4d482690969 0x20f4379807902ca) (w 0x229425ac2df0226 0x2292457c4650926 0x1b9417388b1907a 0x119424988af0ef2)))) (q (q (q (w 0x1a3c4228b4e915f 0x2294347cb4d00f2 0x1edc3b986eb02ca 0x2452c493115e) (w 0x85426781b50546 0x1e4410815d0766 0x199c376895109da 0x21642fe85dd0c8e)) (q (w 0x195c42082e305ca 0x285c0e7883d0cb6 0x1aa4000c11306fa 0x26ac32d41b58a96) (w 0x57c49083cd089e 0x44c0da860914fa 0x2e9c09f8465150a 0x22320dac493114a))) (q (q (w 0x1bac347815f02c6 0x2e9c09f81b50f6e 0x220c45841b58926 0xa8e23287e10926) (w 0xb641138183064d 0x20f403c882118ba 0xa8c3c08ba7027e 0x285c32d88590bfa)) (q (w 0x6d43f087bd0cd6 0x124c4a1849308ca 0x206c32a8960836b 0x8c433942a386fa) (w 0x1de4356811305be 0xa8e30680790546 0x306435a823116d9 0x1e415187bd0f02)))))) (q (q (q (q (q (w 0x4fc0af817d02f6 0x149c322852d095e 0x121424982bf08ca 0x2dec06a87f48547) (w 0xb96429891c85c7 0x6d424989430545 0x17f4106881a836b 0x44c390865b0cb2)) (q (w 0x18b430f82e4841b 0x100c2d642a38c56 0x97412b870c85cb 0xc9e03c813e84bb) (w 0x1d0a267c05d103d 0x270c2dc44ed8b32 0xb7c47645278586 0x20fc2ee86850a4e))) (q (q (w 0xf3408987210cb6 0x1194149868312c6 0x183615d89ca8a4f 0x133a293c52717e5) (w 0x149e29386458926 0x272a32ac3c5095d 0x18cc0b28aef0b42 0x1ddc1e68a010cb6)) (q (w 0x119454289210de2 0x1fea2d0c58b0926 0x107c06780e7170e 0x17f441f844f079a) (w 0x1efc18c868d0d0a 0x1ddc089870f0f1a 0x28741af81130546 0x124c232881f0f82)))) (q (q (q (w 0x6d42c585a10fa6 0x168416f87768b43 0x3cc41645a18b16 0x2734175850f0372) (w 0x284c61c89cb0266 0x17f42f8868502ca 0xa8c500865b107e 0x207c08783cd053a)) (q (w 0x119454286f91242 0xb7c0da87e50926 0x1fea333c5a10efe 0xb0c0b486250bb6) (w 0x33c07382690db2 0x19ce089841f0ac6 0x27343fd81b90f85 0x2bd436c468f9396))) (q (q (w 0x9a4145868f02d2 0x196c2fe85dd0586 0x15a433983cd0e42 0x124c14e87cb0a96) (w 0x119416f81130546 0x158c29789328517 0x9a41bc83cd0a02 0xb0c228844f0392)) (q (w 0x1a142ee883f058a 0x143c14585b90d1a 0x121416f84650a0e 0x5a436c428b8226) (w 0x107c06780e70ff6 0x17f441f844f079a 0xa2c2dd868d0d0a 0xb7c333881f0226))))) (q (q (q (q (w 0x124c2d087e50efe 0xa2e29381b508ca 0x143e0d084c10b09 0xa2e5f986450515) (w 0x1c62293c15f1799 0x1a1441f844d06fa 0x2c5425745858b72 0x15a457687208b43)) (q (w 0x2a144a685ad079a 0x124c53c464588ca 0xd9c29387fa8ccf 0xf3420f841d019e) (w 0x1a142fe883f0e42 0x149e2b485b90d1a 0x19ce5e6815f0e59 0x27b41b780cf079a))) (q (q (w 0x1a3e5c0849314a6 0x287434785270b51 0x2e0424984650c8a 0x2f8c50b45278516) (w 0xd9c33946a98a12 0x124c20f841d019e 0x20a425746739702 0x26a40ae815f019e)) (q (w 0x20c297813f00f2 0x196c2fe86730aae 0x19ce0898493089e 0x113c339883f12e9) (w 0x1aa43bc8667079a 0x287434785a90ad2 0x1dec37281130912 0x2e0429382df05ce)))) (q (q (q (w 0x149e14581b508ca 0x19ce45a8847142d 0x2872347c2e514f9 0x1b82354c17d0b42) (w 0x1adc26686ed81aa 0x6041e680bd0e5a 0x1a3c49082e702be 0xafc2328a850c8a)) (q (w 0xa2c293892f0926 0x2e0424986a9036a 0xca2293c28b0a4e 0x13842d74645919e) (w 0x1d0c4ad82a68e1b 0x253405e85990b5e 0x6d415f8a850b5a 0x1f0e14585270f6a))) (q (q (w 0x1e2c31584cb141d 0x1c411f83b9139a 0x16840af817b0d4a 0xa2c24987c3143a) (w 0x1dcc0da87b90f66 0x2f0a265c5270f6a 0x16e4352868d169a 0x1a3c173815f0306)) (q (w 0x168624984650dd6 0x1682347c52f027d 0x124c49785690d52 0xa2c26585270f66) (w 0x1b6c0b4872c8517 0x4fa265c0cf01ce 0xd74106852794aa 0x132c53e842102be)))))))))) (q (q (q (q (w 0xb0c2cc82690ea6 0xfdc500865b0bba 0x19ac4418921079a 0x1ef42328a850df6) (w 0x83614587d90f02 0x5ec35a823f1681 0x5ac5a044cb82be 0x12bc54486b5047e)) (q (w 0x1f3c10684850996 0x6d43f387810f7a 0x6d6249828b0fb2 0x60c2fe89790d69) (w 0x280453e865b02be 0x19ac49083cd07ee 0x1ef42328a850df6 0x1c44c08720841b))) (q (q (w 0x107406783cd0226 0x2a241b388290d6a 0x12140be8a1d095e 0x1ef43e78465041a) (w 0x6d624981b50516 0x4fc25a80010ef1 0x152c4b388c10a5a 0xeea000c42f0862)) (q (w 0x1bd415d816f021e 0x5be3bd87e50daa 0x1c0c3ef860d0da5 0xa2e0b2882e841b) (w 0x8cc1ddcab5027d 0xa8c106828b139a 0x23b416f81130ce6 0x10c4219800102de)))) (q (q (q (w 0x123c1a683a517e6 0x10c425083fd08ca 0x7543e64001836a 0x10c40008b0302df) (w 0x1741404001836a 0x133c00041d587c2 0xeea000c1b50862 0xdf4329420d9352)) (q (w 0x6d424b80008503 0x6d42188c488003 0x162c37c40018002 0xc240dac88505ba) (w 0x1964067881f057e 0x12ba151c44f0e5a 0x207a25ac3c502fe 0xd6421644cb81ce))) (q (q (w 0x3041bd8a14885b 0x17b422784510266 0xc6c315862d107e 0x1bc444286d10576) (w 0x168615f858b0f7e 0x17b409980c11429 0x30e447585f506f6 0xa8c1e6841f019e)) (w 0x1f2c36c86f905ba 0xdee2a584090b42 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76171292748756839694876731),(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,76171513983568989845381297),(12,657604719695413264),(15,11678310537),(19,999917878961627271),(21,999917878962176135),(22,7932883670400454828182),(23,75264598447100660375011507),(25,1135043460438958263),(26,16040878255),(29,65289410570967669760229511),(32,534850549461091679044518412422),(33,128103306305670),(45,1094495120404078731),(46,136354341593271),(47,4612194984013112664081),(53,10552240227782786023446),(64,282282671486287045049480241184),(65,8781713157805590659276),(68,118210050842771),(76,8154384215269987958920),(80,564557484327561832542917460136),(86,134700644655253),(87,67103352950426297659785369),(92,133605830647955),(93,73450656243292862095245459),(94,134704335896755),(95,8458230324886023307713366859161626),(96,703177750965524787600633831443),(102,74054676251068184176828552),(105,123615100178949695544115210),(120,1657386792259026961),(123,136355885326525),(126,5792966772361025167496),(134,9335174031210079281335),(139,8966117539901095518355),(145,102265051635847),(147,119859250954395),(148,107214867234971),(150,1058442681200550027),(159,1425454),(170,1414199006430904349),(182,8191340775807120760979),(183,2031845),(185,911220587444230069240163860512),(186,106115489833113),(188,963872585375948886),(195,166029410197518),(197,76171477315288311585497263),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873793445264703622),(209,107214464712872),(212,117660630597718),(213,5821333838919515698717910599327758),(217,95668787273862),(218,9150422815856898056251),(222,71335294344913888814252206),(227,616547338535794468622944296999),(230,616566985757466376545426997405),(232,10994736874783114616842),(234,5030639287668022998881770327670963),(238,106115422879917),(241,623996742166607659126800662662),(243,76473450479738993235148974),(244,1076485117055426698),(245,1053944578930204810),(247,16616688737389691836617105506075492358),(249,76171477315257522508087430),(254,6899861494274374975636),(259,8744693534779314937998),(262,10552596078126193664032),(263,76472970648196653763477643),(267,1094477526070583465),(271,1085468127255675049),(273,8781474434036165386382),(274,39549157744366023161490262293113553030),(276,122105197422654854925770786),(277,626471110534501579180253347979),(278,819754099772031030),(279,58639839069354977142194310),(293,71939794188743398882230475),(297,106114483200145),(300,1139544310817661106),(302,8892312527214696603738),(303,132504104468625),(304,4868293345967603203088656224075916),(305,9335052420824926757018),(306,1094477526070575272),(307,3874280170224311721998),(310,11289920813158069854226),(314,846779546430816403),(320,13356005721448725102683),(321,1089973376486105234),(322,1292601819713462301),(324,100617260769454),(325,85772108046369),(327,19940793260981850140194676532354359330),(329,1917155),(333,8412710713540292042946),(335,256735418551492640),(336,794777152332065934835735330830),(337,5030423846806522831673480534294554),(344,1116992773347090489),(352,34155954793706819976044558),(365,11806208973589042167833),(368,1094498968963309715),(369,2398346975798601400345),(370,136904030486741),(373,114859759342597481028821024),(377,106115422724249),(380,8191322743262307049606),(384,114852565094406981922807837),(386,121510666264714),(388,15791237168294584082458),(389,75264524470952838343073969),(390,8412715217688131215505),(391,963856087936147489),(396,4237577169922119083631047376055497164277121058),(403,1425423),(410,122060287959235),(414,282280555275775397087943393298),(426,119852807938119),(429,16107618416),(430,13423403142),(433,1657452763560812561),(434,125732122559049518329413640),(436,8966144560948835467414),(438,1094495120404390089),(442,120960977551514),(445,1520417431007438202341560495093620183142883518770334400538),(447,11142306355109513519118),(449,8191345281055344517259),(452,119860459298954),(453,8634076146023963771018),(456,9335016373882610393174),(458,9335151508814030282946),(461,1071985919098724522),(467,119861130215514),(469,8117504253868194504717),(477,15772401710),(478,133604085973038),(480,8892357580805304238225),(481,1085492868750647490),(483,16644980950),(489,12470512451469814947858),(492,8191327264458348347539),(493,846779546028187787),(497,626472622208523650349258932396),(498,1089990970954121427),(499,8966135553199758000274),(500,599233709365912283561411625098),(501,1089990970819895442),(503,12215058456),(504,76169411027718040785748122),(506,119861331779735),(509,13614161041142954975246),(511,9298280542513843830951),(512,8191313738812502548620),(515,309520072064724663086992302094),(522,16912924796),(525,14362787943),(533,9187505488733838868674),(534,68916963040788673559994503),(542,72846193346999095907319961),(543,9187505488733100589209),(547,136905372664009),(554,133055739748507),(556,623988883226573580687424192667),(568,1734183115005916004366),(569,130304678666394),(573,9335079443522806939842),(575,626472924476817990714052501698),(602,999917878022185105),(603,1117027414004367540),(604,1982691),(605,842270998598467723),(607,2031858),(609,132507124932816),(610,8634076146574324023435),(612,601709891897312390204773433538),(613,136353871503511),(614,41875732781494179314675025249914208417),(615,16644817089),(617,708167595791297950662873440288),(620,1089973376687399081),(624,131957033337000),(625,176473763954702),(628,1094498968694874259),(629,2398346971951317385238),(630,119858982084698),(631,8191340775255217168518),(632,71633024136651145304473632),(637,1753270),(639,1139547610761838780),(642,1089970077414260850),(646,292766964282212369),(647,1135043461848539314),(648,2515288693821595256373964144181282),(649,1121528262638010512),(655,16242098358),(657,1878135743177261116),(658,1080994218401956012),(659,968374537145081902),(660,76171182144862937689759914),(665,977399330868134008),(666,9187573052623585460403),(669,4169450593403546238990),(672,139104932995265),(678,4612203982417885093917),(680,73450656238788712510881960),(682,9335151511563212128460),(686,1491031),(693,136904097587395),(694,8892357585203753402528),(695,8929224050653896777929),(696,1121502420356202632),(703,9298262516566905512115),(704,9335169527061367193780),(705,1135041812513849524),(706,579410949122558920848044605500),(707,869293696008708198),(719,76171514204273411415015624),(721,309519165923766788923356061713),(722,1657386792527601681),(723,1080992017096827030),(728,136902151168153),(737,1121529362955043005),(738,114852565058373786924490781),(741,76473561182725833286451372),(744,1094477526070509718),(745,1360145915297783846),(746,15089733908562725388294),(747,15089887040847405711394),(748,309519165923712737481087778833),(749,3514655),(751,37783101309053563839332412),(753,3318029),(754,3481873),(755,3449113),(756,111230030661435568656228406),(758,3416349),(759,3514653),(760,3547421),(761,3383583),(765,1121529912374952103),(766,3547423),(767,7707939643711617683618049972248634),(768,2150183021712667094620374800023562),(769,3219763),(770,14942313105852063088706),(771,139104933011672),(772,9187573041628603547842),(775,4169256925423617703958),(776,3481903),(777,8191327264458147504329),(778,34155991687194967395319822),(779,1288077325338148889),(780,36272091640008663909163026),(781,80273610948710),(783,3383611),(784,1026919682631098536),(785,76473745663672971553325268),(787,3121467),(788,133050705985670),(792,12215091228),(793,3547457),(794,1080944184179867760),(795,122060287877280),(796,2398346971950310670350),(797,702641815480746012),(798,15052993570294320398402),(799,1116972981198831736),(800,75264524660127665212825794),(801,37783101309053013345042446),(802,1121515067424448672),(803,3481935),(804,12359881541468409315402),(806,136905573965977),(808,3449175),(810,999917878022242449),(812,3514715),(814,1085496714558021771),(815,76473450493254742402875596),(816,136355885244595),(817,3383659),(818,3416427),(819,136903627784393),(820,1135041812513890484),(822,1058448728514674830),(823,12483739706),(826,1139544862318485724),(827,3210003717241516040217),(829,999916770792316961),(830,190767415115790),(831,11585118278274758623261),(832,1080969473349263407),(833,133605831188693),(835,3416445),(836,1026919683100868776),(837,76167639856523349739659293),(839,16040943662),(842,1558304301049856026),(843,819738705199775883),(848,11806208973589243494429),(861,684627416971264024),(878,1139547611231813809),(879,85771571175457),(886,819740895967649815),(894,133605831123122),(896,819735405792378934),(898,864771402066083904),(899,71939757254709658328088714),(900,1982659),(901,963869287847886934),(902,1121528263107739816),(904,360328654267564046),(905,333304857480085518),(906,8633923006042299809964),(907,1292583126337929242),(908,15704965226),(909,5132066196407620016681475903127746),(911,9335147007963584700620),(912,1558296054712647739),(914,4612172457219889520669),(915,133057014841456),(916,139104932790485),(917,9187564044322335940742),(919,1288079525166628878),(920,7158160957197448724614),(922,12282380423),(923,282280554205729115229634494482),(928,14362787926),(969,4612167953617443332110),(977,1026921332435419304),(1006,16242262122),(1015,1094495120471548102),(1016,1094495120404332698),(1017,2629919),(1019,8966117539901095993546),(1020,1292568831210160160),(1021,1288079525166710806),(1022,2398328957551801188366),(1023,19647258394225192422604814),(1024,3383599),(1025,119859250511899),(1026,73147133340642768407642226),(1027,100617059221639),(1028,100617059246215),(1029,864776900563173409),(1030,11806425149669892284448),(1031,2398324453953180532750),(1032,8855139778499468304443),(1033,12282380311),(1034,1630361895557619754),(1035,1753209),(1036,2031830),(1037,1288079525166710798),(1038,16644751542),(1039,2031798),(1041,8965991420966902775942),(1042,14630723674),(1043,282280554095039643588122443794),(1044,999917328803635350),(1045,14027382918),(1048,1445688469694529562),(1049,12214992912),(1050,13577925153312284999728),(1051,963850593868234838),(1052,132504104542368),(1053,1085489570484134048),(1055,3383643),(1057,3416379),(1058,2580767),(1060,9298028310144358809756),(1061,1292601818639646749),(1062,1139536064882999490),(1063,1139536612692541596),(1064,122060556427459),(1065,1414228693312036890),(1066,16980418780),(1067,5111761502068101268230011089330234),(1068,3547439),(1069,8781442908839042203787),(1070,107215268880409),(1071,138552827887740),(1072,1117027414004408500),(1073,2434136757675242934504849286643736),(1074,16980418748),(1075,14564114585),(1076,819735405792379001),(1077,122060220686486),(1078,1062978718233223343),(1079,132504104698031),(1080,1139547611231699122),(1081,3383631),(1082,3416411),(1083,9335174030110299455682),(1084,2744607),(1085,360326455244308497),(1086,103916131229862),(1087,1094495120471548039),(1088,16644915306),(1089,1134992872366907451),(1090,837755299443515453),(1091,1080985970856861853),(1092,73148203422957272563351750),(1093,16309330130),(1095,8781519474430888452238),(1096,1982678),(1097,102265051201563),(1098,1860055371688329245),(1099,2040037),(1100,68916815340722098231640220),(1101,3481969),(1102,1071985917487980717),(1103,136351656935452),(1104,1135037413930401964),(1105,73450582456316567458594962),(1107,76170923687756981402411164),(1108,9150422825756194070571),(1109,1071985919098216587),(1110,1139543212648317098),(1113,122060489121946),(1114,14020088508102268911676),(1115,9003105606939157643476),(1117,116009685147786),(1118,7084252354570109820987),(1119,8154375214670621786268),(1120,74962293218737005824442568),(1121,9039931536143424225474),(1122,1026940026482163906),(1123,1121521666105114818),(1124,1026942225236975816),(1125,1026942225773822146),(1126,16711876713),(1128,1715930838837313578),(1129,1094477526070542490),(1131,122060556279968),(1132,1121530462131003561),(1133,8966117539351138853014),(1134,8966135555399117086874),(1136,999917328870744214),(1137,999919527894032538),(1138,851278746333962378),(1139,1288077324331466777),(1140,1094498968359362743),(1142,16644571200),(1143,999920077314203793),(1144,1292566082363932698),(1145,122059549286545),(1146,1121518367436062870),(1147,139104597278893),(1149,11806479192865420607517),(1150,136903963369680),(1151,166029477404714),(1152,1026940025743884441),(1153,1292591923102179357),(1154,134702725243050),(1155,1288061931168702486),(1156,85772108693537),(1157,1099011914909311159),(1158,136905506873557),(1159,8966176068551893532811),(1160,1441249191900184608),(1161,1094502817254269082),(1162,106114214789265),(1163,97318457368710),(1164,139101174235293),(1165,2434178864865468816020628893401122),(1166,1032515441575152628765896966170),(1167,14161469587),(1168,8191327264458147430594),(1172,12953551001),(1173,360328654267564049),(1175,16712106199),(1176,508947441970790417),(1177,76171477324280667164786862),(1178,508947441568129041),(1179,100617260744872),(1182,130307027828941),(1183,71637267527382268917645506),(1184,16644751446),(1185,16175161566),(1186,8966117537701804040339),(1188,75264524678133266622603473),(1189,1139547611231781084),(1190,1121514518809739458),(1191,1121529912576630989),(1193,133603213631638),(1195,1878069771875614780),(1196,129207314825421),(1197,131957033336999),(1198,14020647011082119643196),(1199,1121529911972389045),(1201,9298276039463033012434),(1202,8191340772507713495179),(1203,74962293209729256813887688),(1204,8191322759759008432322),(1205,9664389136),(1206,75264044986228354928099488),(1207,74961592134360418762358936),(1209,16711876725),(1211,309520072064724675183499501597),(1212,157232310468625),(1213,1292601820317450300),(1214,3394610782210772647958),(1215,1094477525197996179),(1217,4612208486017445355549),(1218,1292568831210225696),(1219,2398346976348357214230),(1220,1139544860908806301),(1221,999917878961037335),(1222,589325654546643882297691291803),(1225,8855306445777454497936),(1226,1558314196654506013),(1227,1139543212648267957),(1228,8781713157805590683853),(1229,76473450479736795956920521),(1230,1139544311555875029),(1231,8191327264457341984921),(1232,71938244450550581296488618),(1233,62870046276201970373058696),(1234,8966104026352293486731),(1235,8670969634721742938251),(1236,1288079525166833696),(1238,238054401114138),(1239,1139516821147566234),(1240,1135043461982617789),(1241,16912449623),(1242,1058449279075721355),(1243,117660630597696),(1244,1135044011536818345),(1245,76472970675220451356410024),(1246,599233709365916789913845137612),(1247,133603213631654),(1248,65289816489413132611166344),(1250,8191327264457543041159),(1251,1139544862318362829),(1253,11806479192865622130720),(1254,11806479192865622065184),(1255,1139547611030003880),(1256,1139539913106481325),(1257,1135041812513849533),(1258,136905372663977),(1259,136903627743435),(1260,11621863147636018077725),(1261,76171514204273411079438536),(1262,1139531665762648237),(1263,8929206035155875692742),(1264,136905506881717),(1265,9335147005211651268781),(1267,131957100626094),(1268,1067475172176052429),(1269,9335169527061702738093),(1270,8597182656227613229250),(1271,68916963058805820916039834),(1272,1094478076094898330),(1273,13577348635934461657136),(1274,73449401725068866288173190),(1275,1288077324331458574),(1277,139104932790453),(1278,1139544861915709645),(1279,1135044011537268916),(1281,134706416558269),(1283,1711489362825216060),(1286,1058448728716075162),(1287,227054520418318),(1288,873792346357121158),(1289,14020088505352482938909),(1292,73450287285877996604506250),(1294,1026942224498704541),(1295,842272647530389658),(1296,133605831155925),(1297,8892402596458196713614),(1298,282280555164973319511150526504),(1299,4503237206271727726765457439613066),(1300,8670987650769452613770),(1301,1094478076094660755),(1302,106115020095645),(1303,139102986313901),(1304,71938244450550581296488621),(1305,601707171482019217629267410998),(1306,1121529913046163637),(1307,103366643761299),(1308,1288079523354746894),(1309,626466576841461225469494444186),(1310,6899906535768877908119),(1311,873796744135131270),(1312,14564253830),(1313,999917328870326406),(1315,1094498968963571890),(1317,11806208973588706598929),(1318,1135039063399309484),(1319,1876088),(1320,132504104689837),(1321,1049460773398061206),(1322,968374537145409671),(1323,1080966175620202523),(1324,96718677547955175890878481),(1325,1089992620221554834),(1326,14020088509751939129404),(1327,12885614656),(1328,14362869824),(1329,16107880560),(1330,12886392896),(1331,12322934004626560786446),(1332,102815948316811),(1333,824256600088977543),(1334,14362787894),(1335,1085464278964977830),(1336,102816283992218),(1337,995415378779332754),(1338,1139539913509036205),(1339,72846562326920965626806448),(1340,1121518367436062921),(1341,16175194339),(1342,76170517971993845298364572),(1343,1139547611231781052),(1344,106115422920864),(1345,9335151511563211866284),(1346,1135028616763613340),(1347,67103352950441142543122578),(1348,1026937277300359313),(1349,8228121655819296432294),(1350,136905574187175),(1351,13577348635934797389872),(1352,16443531443),(1353,139101174456496),(1354,9187564045973885362352),(1355,9335115476166841483452),(1357,914332989407846546),(1358,1139547610761617589),(1359,72846193346999097384140994),(1360,8191345281055680061597),(1361,599230082440865976838977642696),(1362,106114617516192),(1363,131955691233424),(1364,1135035757280059467),(1365,134702456807590),(1366,1103497919666249878),(1367,139101174358189),(1368,1071953480082833547),(1369,1089973376687440038),(1370,15772401839),(1371,549710665635794700860006727814),(1372,1085489569477165209),(1373,1080994218401956011),(1374,58639839069350577686372486),(1375,7896048723000072126550),(1376,8412701692593316274330),(1377,68916963040790872784912544),(1378,7969808679346547925128),(1379,157233317150742),(1380,119857237680263),(1382,12482961466),(1383,14362820666),(1384,37783211921949165929889821),(1385,110514274779194),(1386,139101174407344),(1387,1121530462936334530),(1388,119860794843274),(1389,8929061901823508857000),(1390,12282093703),(1391,1121530463741468822),(1392,136904768463029),(1394,1121529913985654965),(1396,981870491076845706),(1397,819740354534367366),(1399,4612208486017445404701),(1400,103366643605651),(1402,118209782366361),(1403,1949911),(1404,1139516821147631786),(1407,15973703895),(1408,139104060399804),(1409,8412710712440646025373),(1410,1094477526070599854),(1411,1080962878159519856),(1412,8412557571359201657000),(1413,106115422871725),(1414,1135041812513841332),(1415,1089950282312196177),(1417,106115489980585),(1418,16711819465),(1420,4969792058857104899106426718453906),(1422,9187564047074739167408),(1423,8191345281055143190685),(1424,8670969634171383144587),(1425,1090000867967975594),(1426,1094478076094898346),(1427,133603213631623),(1428,8412557571358731862166),(1429,8412557571358731853959),(1430,9187455947484374909062),(1431,1121515614361501830),(1432,9298262511619103187123),(1433,100617260589203),(1434,118209782366355),(1435,9298280542513910939817),(1436,12953452697),(1437,76171366630310925731004551),(1438,1139513522210095258),(1440,34155954843252463258304529),(1441,846779546028318867),(1443,80273610948723),(1444,1491059),(1445,1982646),(1446,119857236893723),(1448,1094478076094881946),(1450,837769592356388891),(1451,1504258905759604750),(1453,1982551),(1454,1982519),(1455,117657945169943),(1456,66498483964537087903039633),(1457,136355549724784),(1458,14631223386),(1459,963872585039691799),(1460,117659959230487),(1463,98967590600806),(1464,139101174407328),(1465,1094502817254269129),(1466,183623408468015),(1467,1504258906229653551),(1468,11806425149670160719904),(1470,216198623187435542),(1471,292764765258956817),(1472,16711983320),(1473,12323478933584403365902),(1474,995414824928854044),(1475,83569729347617),(1476,869298093920878737),(1477,138555110088899),(1478,8191327264458147258515),(1480,5903647235703502340231),(1481,7896017208799139078230),(1482,62871559003799853940744332),(1483,1597527),(1484,16712106137),(1485,963872585308356635),(1486,8892402629446632841386),(1487,8412715203391997026449),(1488,1657386792259166225),(1489,873798942822842502),(1490,7969817691493806317718),(1491,16175055023),(1492,9150639005139001606187),(1493,68916963045296670764171409),(1494,1085473625216540847),(1495,75264524470951738831388840),(1496,4169256927621634277393),(1497,1292568831210217497),(1498,1414163272303001629),(1500,5132066197918555894227784233590929),(1501,999920075770429593),(1502,1139547611231649980),(1503,75264524628596969726034080),(1507,36835787227150),(1508,73450582451812417874051225),(1509,616566985757466367200048201888),(1510,75264044986221757186965661),(1511,76171514087164425658622131),(1513,1139544311153205436),(1514,117660295028915),(1515,131957436268591),(1516,1139547611231813799),(1517,1292559484488859662),(1519,136905507012789),(1520,136353804714048),(1522,1026919682966642856),(1523,8892294512816187121750),(1524,9298280542513843822759),(1525,55311713847557664968933408),(1526,1049464069583937707),(1527,1288061931168702478),(1528,8560262142083443261511),(1529,16644784218),(1530,1094498966950027442),(1532,139104395731126),(1533,873798944970449034),(1534,14362476560),(1535,869297544030847121),(1537,86447493964088853303517216),(1538,14631485530),(1539,16913186940),(1540,91282754799923772919242790),(1541,3948017612969488891918),(1542,810746350761476216),(1543,8965959893569615552647),(1544,999917328870596758),(1546,1135026965348057115),(1547,16644522042),(1549,16107069552),(1550,16242311280),(1551,98968060395688),(1553,869298094457897134),(1554,1103514962096447634),(1555,626471110977457629628269519022),(1556,1504260006815072270),(1557,981886983817609243),(1558,34155991790795351010713614),(1559,76171514204273409065935028),(1560,16644243480),(1561,1855545175863590960),(1562,136349643235352),(1563,16241590296),(1566,216198623455871002),(1567,34153888587224981163876366),(1568,15705227370),(1569,14362574876),(1571,16912449657),(1572,16913465468),(1574,16644964464),(1576,86446092146664836478844960),(1577,134156727894211),(1578,73148720008353628869181578),(1581,1288079523153321998),(1583,67103537422388230125846722),(1584,1288061930967343126),(1585,1116971880478416921),(1586,68916963009263475698696345),(1587,1080943082251624495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdea0dac2bf0369 0x107c49080e706be 0x207c47682a3079a 0x2151c4650226) (w 0x2fcc24982a30916 0xdee07589c48547 0x168615f884f1099 0x2a2441484cb1211)) (q (w 0x16841a38349095e 0x122c151815f0002 0x430384930002 0x222c0ea85608547) (w 0x75642681a10982 0xa8a265c0d508e1 0x58c00c42a3899e 0x754263834e899f))) (q (q (w 0x19520eac483090e 0x124c15145a18306 0x2132151c0010c0e 0xafc42785dd885e) (w 0x424580010546 0x194e408877a8c1b 0x75232ac2b1063d 0xa8c15f8493085e)) (q (w 0xa8c21880010c1a 0x210c16e82c28003 0x318419285f50ede 0x10cc25180cf0d8e) (w 0x1704249833510d6 0xd041a1848f0c76 0x9a400b800d0026 0x15aa0eac7890226)))) (q (q (q (w 0xd0e5c582a38926 0x159c2af81d50916 0x6000833b0672 0x24ca0eac6ed0d6d) (w 0x207c2b5c90b04f6 0xa4c460852d0c1b 0xe941cf834d0cd7 0x4542848f182e)) (q (w 0x19ce2498a8518be 0xd341d2866b182d 0x19cc1fe84a1091e 0xa02250ca850002) (w 0xf3433189630966 0xbb42ff85df0d0a 0x1dac37187550eca 0x240c60142818ec6))) (q (q (w 0x202a259c6fb0fc2 0x62c2b5428b8516 0x124c149881f0b9e 0x119400084a10502) (w 0xa061fb89688317 0x62e2498a850316 0x305a250c4930501 0x26b432d45df8002)) (q (w 0x234c083844f12a6 0x207c2e7856b09f2 0xe64436849308ca 0xf340af848f074a) (w 0x177c24984a31242 0x17fe542818b0942 0x12842ff849314f9 0xfd415445ff950a))))) (q (q (q (q (w 0x9ec499856307eb 0x177c43685ff103e 0x128424783a50732 0x62e5f98a850316) (w 0x124c0c58033103d 0xee411a8c328317 0x1ee460486a51002 0x20fc342895c8bff)) (q (w 0x1d541be82ed089a 0x1d743b1876b0dc6 0x2b1c4c583b28cc7 0x196c32b85fd0c8e) (w 0x1c6403c837d089a 0x10c43048a7d02be 0x2e9c1de894d079a 0x25f21d9cb650926))) (q (q (w 0x10c2a4466b820e 0x144335825d0132 0x33c0758185024a 0x9ec57a83f112a6) (w 0x28d424783a50766 0x25341e683e10cc6 0x57c5c083c30526 0x4218860914fa)) (q (w 0x2a14249818b08ca 0x1b8c42584d28087 0x2eba04cc75d0ed6 0x1bca12ec5af09ba) (w 0xece226837d132a 0x17f451c81d502b5 0x2d9425983b30cb6 0xef403c809904ba)))) (q (q (q (w 0x10c5d381830302 0x29f40af894d079a 0x2a1400084650c12 0x10e0c584310926) (w 0x168a0eac8570ea9 0x148c316425d8772 0xd6c28487188967 0x66438644d38b6a)) (q (w 0x49402b82d1062a 0x15dc21881d507e2 0xf8421885ad0ab6 0x3cc56841d5929a) (w 0x1a940bf86cb02ae 0xfc4083813304ba 0xbb434685fd0be2 0x1dcc3db87b90b8a))) (q (q (w 0x7543de875d0dd6 0x25342b485770ab6 0x4232815f0b5a 0x10c0c58431150a) (w 0x20fc34284d281e7 0x1f9a12ec3b303ab 0x97437d87e10d16 0x156c1e684cd16ca)) (q (w 0x60c2d6894d0ad2 0x10c4868a7d01e6 0x10c42498a8508ca 0x124c4a180438316) (w 0x79409283f081e7 0x1d54577876a84bb 0x412e875d0dc6 0x1d340e384ca84bb)))))) (q (q (q (q (q (w 0x101c31841c78daa 0x1d0c0d385fe8767 0xece03c83b30f6a 0x1bec35a810b187d) (w 0x7140e383b30f7a 0xb6419085af09aa 0x76c092862105a6 0x133403c809903ca)) (q (w 0xef412e81830302 0x13f4281852f0392 0x15a42bb855b0aae 0xe940af80f30b5a) (w 0xf84464848f14fa 0x10c4a684a1079a 0x124c0c584311702 0x10e0008465150a))) (q (q (w 0x27d204ccb8d150d 0x124c5d340f387b6 0x15c08a818e8317 0x305a0e3cb2513e2) (w 0x1a0c000818b0c1a 0x111c50e418b8526 0x10c000875f0862 0x2c64169425d8316)) (q (w 0x5040bb89f11456 0x136c41d84590b52 0x10c45c08a1d0786 0x62c12e84930912) (w 0x62e14986830086 0xb4212ec1150325 0x3cc4118115031e 0x46412e40f387b6)))) (q (q (q (w 0xece06a8ac684bb 0x305c0798b27103d 0x207a1dec0010086 0x101e14980f71216) (w 0x305c20383bd0c19 0xef600082930d06 0x20fc34289730b69 0x287433383cd089a)) (q (w 0xdf428484650862 0x1d7c3b1876b0eca 0x41c0ea844e880f 0x16b42b4855b05a6) (w 0x3ce079802b079a 0x10742b483cd0b09 0x2f341b783670b52 0x119407982d90282))) (q (q (w 0x124c2188b81143a 0x101c24989e7082a 0x10c0c583bd0002 0x7560ef818e81e7) (w 0x71c298813d11a6 0xa4c1bd84e90b9e 0x10c45c08a1d01e6 0x41de84070926)) (q (w 0xb5a079c0430316 0x29540e3813d03aa 0x10c27684e904f6 0x4079875d0f6a) (w 0x14c457b40f38526 0x2bda079c18b01e6 0xd9e079818b8a5e 0x25141bd825d03c5))))) (q (q (q (q (w 0x143c2b58b03143a 0x124c242881f04f6 0x78e1b385df0086 0x2a1a1b3c0010cdd) (w 0x28ac16984f9005e 0x50409b817705aa 0xbe24985cf0862 0x124c0178b151799)) (q (w 0xd9c2188b81143a 0xbe02180f303c6 0x5ec34d83b90581 0x1d9458a8bcd0466) (w 0x28743b08755088e 0x3cc55a813f00f2 0x78c21880431702 0x2f3209bc0010926))) (q (q (w 0x5060be85af06de 0x4f4469890f031d 0xdec0a08137038e 0x2e0450e802f128a) (w 0x3cc02184930862 0x10c4303402f83c6 0x3ce017881f0087 0x284209bc3fd05c9)) (q (w 0x17744f88b2506f6 0x242c26380f7109a 0x15c592413d89d2 0x27c4092814193e2) (w 0xa4c274890b01ee 0x71a07bc0f30bbe 0x3dc0f1c2ff164e 0x3de079802f0bbe)))) (q (q (q (w 0x1b5456382bb1309 0x17cc56342c18fca 0xb04172cb790c56 0x39c09f828b11da) (w 0x2c944a982d9019e 0x4f457b8ab509f2 0x177c07b802f1286 0xb6431c413d81e6)) (q (w 0x177c0f1813c8583 0x4f6249802f01e6 0x7842e78943184d 0x3dc249827b15f2) (w 0x3cc017813d0bbe 0x21a2017c02f0086 0x34009801711d2 0x15cc3ce833b0672))) (q (q (w 0xce43ac83430abe 0x6000802f0676 0x449082811545 0xc04313867e805f) (w 0x2954074818e8087 0x232c01740f3855a 0x10c447e8447005f 0x1e643e487ad0926)) (q (w 0x4f619d8c5281ef 0x15920f1c2731819 0x13041e1428187ea 0x21e45bb42ad8676) (w 0xd0e2ba85ac8603 0x130442688c7088d 0x120c2438477116e 0x21321b3c573027a))))))) (q (q (q (q (q (q (w 0x10c45c085a909b6 0xd9e2b9813d06ce 0xef637882e70ec1 0x16b21fac1291165) (w 0x2e0c3d443fd893a 0x170c254440786fa 0x19fc4228a38889b 0x1ec43d086e90eb6)) (q (w 0x128655685ac88b3 0x1d9a260c07102b5 0xa8440644c7957a 0x1e4119829f0466) (w 0xa8617685b8853f 0xec2265c5fd0981 0x8fc31c44cd9316 0x1fcc4e544d380e2))) (q (q (w 0x14fc57b44e99036 0xf0c4a683f90b52 0x111c3cc87c909db 0x165c07b88910862) (w 0x21342cf40f78faa 0xeaa27cc7990f92 0x114409a85bb06f2 0x21d42f6810b08de)) (q (w 0x33c26043ab8d0e 0x148e55585ac8a1f 0xc9419482010a09 0xaaa282c183122a) (w 0x19e40d285fd0a1e 0x143e03c80f10c2a 0x2c5417a84d909c1 0x16b42d7844d13a6)))) (q (q (q (w 0x148c10c85ce8acb 0x3dc2b28323100a 0x16b41fc891f0926 0x2d743a788910862) (w 0x1ac4587850e8433 0xc8c0af8183044e 0x135407b87e3064a 0x16bc4f682190e66)) (q (w 0x1e642498b5d0e9e 0x1ac2287c8910862 0x113428283b5185a 0x1ccc03c850f052e) (w 0x16b426a89ed0432 0x3dc3f187990b5e 0x224421884930faa 0x30b454486b08433))) (q (q (w 0x13544f683b507f2 0x1f242d685af089a 0x1f5407b87e30f32 0x1e444884310926) (w 0xbfc1c188e48a0b 0x136415389d713de 0x13844ad834f07d6 0xdbc48f83f9161a)) (q (w 0x113414b8a0313da 0x141409f85ad0b5e 0x2d743a787990f92 0x2244218849301ee) (w 0xd3c1d08a968a0b 0x1e643e48b1513b6 0x3184263813e8a1f 0x1a3431985fd16f2))))) (q (q (q (q (w 0x1fac37b82ed0b72 0x222436b847708f2 0x294c1b580cf01ce 0x13e422a815f06f6) (w 0x143c47e84af08ca 0x16bc2b489ed07f2 0x2d743a787990b5a 0x10c424980f70fc6)) (q (w 0x141410c877d1122 0x86652985ae81ef 0x12fa1e7c3cf0c31 0x176c18440f781ee) (w 0x4242718a4a88ab 0x9c61388b34898f 0x201a1ecc0e907b1 0x1e41d844e381d6))) (q (q (w 0x14162be8a8289f3 0x77c0908a3d0439 0x159652984e08a1f 0x288a277c49509dd) (w 0x2f6c0ad456b8a5a 0x1c00780ee8b0b 0x6c0db81ee8b3f 0x84c10880a50092)) (q (w 0x17f442c815b02b2 0x12e4456401b851a 0x29600482f88093 0x18cc18f801b0639) (w 0x16bc1b585a68037 0x7be2d7805c836f 0x3e407d89a30295 0x5fc48084b081f3)))) (q (q (q (w 0x8461768b7881f7 0x2c8a019c5b10065 0x21e4533428d917e 0x9e405982d685f3) (w 0x47c05b838a863f 0x6c413c818c8b47 0x289a0c6c2ab0552 0xd4427c45a7801e)) (q (w 0x16d603886ae89f3 0x896008800b0449 0xbc54f89490951 0x9a416345c39242) (w 0x7c416242c7839e 0x11dc4de41f183ea 0x17760b486168b8b 0x177e245817b0955))) (q (q (w 0x1e12265c4cb0c95 0x27b42d445f1866a 0xf9655183e48bff 0x28ec1bc81070e21) (w 0x1c5c40d460988b6 0xed41d7460d8226 0x17e423286470952 0x18561be81591816)) (q (w 0x20e27e83970105 0xe5e29682451461 0x2a2a171c16905c5 0xfc4e04617835a) (w 0x27f44634619909a 0x2862313c5ad092e 0x55a316c27b1666 0x2e41f34631881e)))))) (q (q (q (q (q (w 0x124413d8a710526 0x124c44846638926 0xeba331c6630cd7 0x2841914407880e) (w 0x1fa050cb0b1626 0x19ce44781ad1562 0x2860d082ef0141 0x3ba341c17d1459)) (q (w 0x124c2d8895f123e 0x250413982a90e6a 0x12744fd83c68d17 0x2fc3ad468d96e2) (w 0x2ba40ab82d30bea 0x24a4192859f02be 0xaa406786830dd2 0xca41858a8c817f))) (q (q (w 0xa5c2c487af07fa 0x1eba05fc2a7017e 0x1d6c192804307fa 0x9a41378291052a) (w 0x11bc05f86830dd2 0x1a2c3d6868d0f62 0x112c34186e90216 0x1f401b809c8087)) (q (w 0x20dc55f827480fb 0x2fe12883db00fa 0x20dc310803d01f9 0x268405f8397157a) (w 0x14b43d2878507b6 0x57c128807d157e 0x57c5c48771061e 0xea40f088a080fb)))) (q (q (q (w 0xf40df809f14de 0x1ba417b82ff0e16 0x814194877102ca 0x151c2a2815f00fa) (w 0x6a203ec52d04a2 0xf2403e40bf8652 0x1f6128815f017e 0x57c0b483290ee1)) (q (w 0x1f603e86c904a2 0x2fe0af825f0351 0x1dc207ec15f04bd 0x1dc2128c0fd02d2) (w 0xc3e07e827582ca 0xf40298a1f0e15 0xf6e031809f0136 0xea401f8a1d01f5))) (q (q (w 0xf6a04dc09b013a 0x26c55f808508e6 0x240204ec7850f4a 0x8c04f81030752) (w 0x151404d809d006e 0x1ba433d85cd0792 0x1e1412886c9061e 0x2fc03e815f0f4a)) (q (w 0x3fa03ec0fd0ee2 0x23c0118153092e 0x2404562408f806e 0x23c04b809b80d2) (w 0x23e06382f7006e 0x2afc0a480910135 0x5a436480c7011e 0x1dc40af87a50f0a))))) (q (q (q (q (w 0x1f45f382f701fa 0x1dc433d83c9017e 0xc3c374407d81fa 0x10c3d0407d80fa) (w 0x1b2401984911092 0x1ba43a0815f02c2 0xce0af81790722 0x2ffc48a8a810e15)) (q (w 0x9d4019c15f0066 0x52404680fe8087 0xf4082408d957a 0x1e1404682f70e16) (w 0x1ba401981a902be 0x2d84480403d8086 0xf4042408d892e 0x1b2441b80c503fa))) (q (q (w 0x10c374815f02d2 0xf601981a90ee2 0x2e52042c48916c1 0xbdc50e84991726) (w 0x1e943c281490296 0xfc55e80fe811f 0x412048ca1d028e 0x244049c0fb0126)) (q (w 0x1e9404681a9011e 0x314042867b0f0a 0x1dc40b486c9106e 0x57c02186e90066) (w 0x1e943c28092811f 0x3fa042c0c5010a 0x28740a3803f15e2 0x31404681a9010a)))) (q (q (q (w 0x1ba40b486c9106e 0x1e143d2815f0086 0x21601987710cf6 0x2140a5849904c1) (w 0x7f4046803d011e 0x1e943c28837018a 0x10c37481a902be 0x5a4364867b00fa)) (q (w 0x41201ec0330ee2 0x2340a58a1d007e 0x1b240af87a50f0a 0x10c374806302d2) (w 0xfe01987710cf6 0x3e422282ab1039 0x14c16a81450962 0xf6c0dd81c1012e))) (q (q (w 0x3240638a890e16 0xf40318a69007e 0x6a40af87a50f0a 0x5a436480430dd2) (w 0x1d0201ec0330ee2 0xdc01fc09715ba 0x5a436480c91512 0x10c37480330ee2)) (q (w 0xf40af87a50f0a 0x1a40a180fa80a7 0x1e140648a8900a6 0x1b2402186e90f4a) (w 0x14e019877102d2 0xdc029808d0209 0x19ec0b486c9007a 0x1dc40af87a50f0a)))))))) (q (q (q (q (q (q (q (w 0xf602186e90066 0x19ec0af849b0209 0x1dc40b486c9006e 0x10c374803d157e) (w 0x25a029c0330352 0x14c07d80691722 0xdc0af87a50f0a 0x2afc3b881690d92)) (q (w 0x6a402186e9007a 0x8c04b40538066 0x2e1424c813b01fe 0xdc33d815f00a6) (w 0x2afc3b881690d92 0x6a402186e9007a 0x2a2401f40538066 0xdc02980c90272))) (q (q (w 0xf455f81690d92 0x6a40af87a50f0a 0x10c37480330ee2 0x1d042d889408067) (w 0xcc35181670d92 0x2ae450e843c807b 0xf40b58770807f 0x12d201ec0330d46)) (q (w 0xc3442680438886 0x15ec30c8bb880a7 0x1a60bf89fb0b5a 0xfa03ec19d0a09) (w 0x2fd438a403f82ee 0x9dc0ce852b14f6 0x2362f4873a810b 0x117a047c8cb0955)))) (q (q (q (w 0x4c2048c45b1536 0xba049c0c307da 0x26e24988fd0862 0x307204ec1650d41) (w 0x1f1c59440bf964a 0xb2c15440c7835a 0x3e64698c1c8193 0x31e06381fb0192)) (q (w 0x32606389f11839 0x1e5c0c68057017d 0x307202bc0c9018e 0x261202bc0570ba2) (w 0xa4c47440c785b2 0x77c0f089bf1176 0x32418f86348193 0x18d207ec057164e))) (q (q (w 0x1eaa07fc0e901d6 0x1f8c02b80ff0b26 0x26fc60e40fd81fa 0x77c02880f881ff) (w 0xa143f340f981fa 0x2c1c0b282fd02ae 0x4643dc82970dea 0x143c54687db020e)) (q (w 0x33c110852f05ae 0xa9407e81df189a 0x1dec07f81ad00ae 0xa5c546405781f2) (w 0x15c1008b0701f3 0x2fc07f81ad189a 0x2c1a02bc0fd03be 0x15c5858a8d120a))))) (q (q (q (q (w 0x3f40ef80ff035a 0x44c3b24057989a 0xf745a540bf8f72 0xc9400a832881fb) (w 0x3fe4228154802b 0x12b2098c59101ed 0x134a09cc48b02ee 0x2e64077413b82d6)) (q (w 0x19a401181478862 0x9e44ff81bf0556 0x11320a4c27b04de 0x52411789db154e) (w 0x27fc0e184df0c2e 0x4c011826f04f6 0x77c10f807b00a2 0xd1c1b98bce8047))) (q (q (w 0x9bc13d89ff09c2 0x29bc122868880a3 0x225c028826f043e 0x8e01182a503be) (w 0x18a20a4c4191659 0x2f520a5c27904f6 0x23fa0a5c14b01d6 0xee461641798d02)) (q (w 0x7062f98156831b 0x25b20fec9b900a1 0x87e50e88f302f6 0x94624382fd13b9) (w 0x1ed40b2806f1815 0x1f7437887770d56 0x4fc10482570262 0x484026811908ca)))) (q (q (q (w 0x83c2e48397020e 0x66429082fd03b2 0x95e2a088970026 0x2754130c4311121) (w 0x9bc13d82570d12 0x12212bc8970296 0x52c13d825703ca 0x10ac21f80ee8093)) (q (w 0x9d6334814684af 0x12413c814b000e 0x224213bc26f04f6 0x16b458684db129a) (w 0x1244ff801304ee 0x1260a5827b04de 0x11ec2e0841711b1 0x8c2308965041e))) (q (q (w 0x4c117849500aa 0x8e0a58121000e 0x16ac12b8a030705 0x80434481c30b5e) (w 0x125411780230a1e 0x9bc13c827b0242 0x225c0a58013000e 0x8be1fc83ea8047)) (q (w 0x124c2d685af13da 0x4c13d80230862 0x9e40a5800701de 0x39c5ea4023827e) (w 0x19ac55b40238046 0xa2c03485ad015a 0x83c128811904ae 0x9bc13c827b0d12)))))) (q (q (q (q (q (w 0x225c0a58013000e 0x2702056c15f064a 0x11142bd85af038a 0x9de0af828b1732) (w 0x53c16a83a91575 0x26d424581190b92 0x52c13780ad04ee 0x2b60af83250092)) (q (w 0x18c12b85130961 0x46450e814f00ca 0x332031c013000e 0x18c1458b99088a) (w 0x57c44b84df038a 0x9ec05689ff00a2 0x1240a5826f04f2 0xca028c15f064a))) (q (q (w 0x794146403396b6 0x1960ec820880c7 0x23f420e83b509f1 0x17e432388910926) (w 0x16b458680cf158e 0x8c056c00704ea 0x9d42d6857f00a2 0x9e4137814b000e)) (q (w 0x5dc06540cd84f6 0xb540278151029e 0x23f4448404f8232 0x9ec0f28abb0742) (w 0x52c06685c90092 0x19c429c872683b3 0x16bc34084d50382 0x39c22280690b62)))) (q (q (q (w 0x24fa034c897019e 0x3bc218849314f2 0x41c090822f00d2 0x141c02781d905aa) (w 0x9ec2e385c90af6 0x4c003826f04f2 0x12401188970296 0x173a027c0cd00a2)) (q (w 0x18c29886890cc6 0x16b42d785bd09be 0x13c245884d0882 0x4c137827b019a) (w 0x82c44b80490296 0x2c8c4f3404f8046 0x95c1cc83a50292 0x4c0038a030b5a))) (q (q (w 0xe145914051912e 0x144c249803280d3 0x1440af84b10956 0x8c105804f0592) (w 0x16b4598834b0092 0x9bc0a5800704ea 0x9bc056827b04f2 0x8c10582c900a2)) (q (w 0x9ec13c814b0092 0x10ec3944033809e 0x2b60a385ac80a3 0x1a4298866b0b9d) (w 0x2cbc2d784df069e 0x83c02880ad0b7e 0x13c16482cb0066 0x9ec44b80230416))))) (q (q (q (q (w 0x52c009800704f2 0x21e45ba40238092 0x14343554033958e 0x8c15540498eee) (w 0x2cdc5f482aa809f 0x8c137827b0d12 0x2840d687a280a3 0x2861be871080d3)) (q (w 0x2aca066c8970f45 0x2eaa0a3c1bb0dba 0x18c44ca41499702 0x52e41f85f30216) (w 0xfcc48d41c18c56 0xa8417585bb03ee 0x17ac34281350266 0x1c3c3df810b0296))) (q (q (w 0xbb447d831d0372 0x11bc2c685970b26 0x4d62cb81c10eee 0x1a620a5c3b90761) (w 0x247c1f341c180e2 0x9720ecc27b11d2 0x19b45068c430362 0x2d6c13d84090526)) (q (w 0x310a036c06d064e 0x2d6c2048b2704ba 0x7de2048b5b03b2 0x3240678471027d) (w 0x7244df81a50552 0x76403681f711a6 0x2d6c204855d04f6 0x2782036c1350896)))) (q (q (q (w 0x32613985770502 0x1d820fbc4450b5d 0xca2036c59700da 0x2f7a104c183049a) (w 0x2a94127858709c2 0x129c1d5420f8652 0x128c0be8c43077a 0x2d6c22088c7041e)) (q (w 0x20642cb87c10f1e 0x11bc621420f8812 0xca416c817d0b72 0x16b42c385690646) (w 0x165c5ad820f13c2 0x83e34384091032 0x5544ca83cf0b71 0x310c1de846f0182))) (q (q (w 0x164c2cd8409057e 0x210c2f6858d0b2e 0x239c2fa868710ea 0x214c14440c18226) (w 0x5f4192832905b2 0x17d4421820f0182 0xafc2d886d111ce 0x20642cb811309f6)) (q (w 0xd4c20941558812 0x119c235863d084e 0x175c41383d10e42 0x273416d81b903da) (w 0x21d4328862b1396 0x239c2fa85f70be6 0x44c2c9859b01ae 0x7c40dc8862841f))))))) (q (q (q (q (q (q (w 0x18ac2db89cb139a 0x166c2fa85f30d0e 0x165c3df870f0b1a 0x204c3fd41f185be) (w 0x1b445cc856903e2 0x13ec40c82c5041e 0x1efc3c6870f0812 0x5543bb82df0226)) (q (w 0x18720f8c2690b2e 0xa1c15e826d0c06 0x272c4e680d90372 0x176c31587fb11ce) (w 0x166c0f886250c3e 0x1ddc089858d0b26 0x18f20f8c59702aa 0x175401883b506ca))) (q (q (w 0x11c26a81030962 0x1114232846708d6 0x1b44390845303ee 0x36420580db081e) (w 0x1fec47380cf0822 0x210c2ed86591036 0x1c3c0f882c30c4a 0x206408987bf0f1a)) (q (w 0x5543bb82df0812 0x83c16140478b2e 0x239c2fa8843058a 0x310c02381770da2) (w 0x5543bb813505be 0x1e3438784090226 0x52023c5970f7e 0x2c2200ac32505ea)))) (q (q (q (w 0xaac1548b0b035a 0x1ec452e87a881b3 0x301402387d881b7 0x3fc48341558b2e) (w 0x10c4250841e81ff 0x1bc4fb41f180ba 0x83e34986b70dd2 0x264a126c17d1231)) (q (w 0xc4a136c3290376 0x6ec136832302fa 0x9b60cc819b035a 0xaac13480cf01fd) (w 0x21f41924275854e 0x83e5f7820e84ef 0x7f20adc15b16ce 0x7f61918c23160a))) (q (q (w 0x3640118069054d 0xa9a034c8971616 0x94607404f809e 0xc7c0fd8af0804b) (w 0x64c19c88e881b3 0x2c945788281831e 0x3640f488e8850b 0x254c007831f016e)) (q (w 0x3662e685c4816f 0x13a0f4c4df126d 0x1c435941af835e 0x1b940b1869c851b) (w 0x10a429942a18dbe 0x5b624a816c857b 0x157a16dc4950fed 0x14b404242eb8ae6))))) (q (q (q (q (w 0xc3e1a5871e810b 0x13ba18fc3491639 0x14ac5ce43278012 0xa160a0828486a7) (w 0x10b21a6c34d0729 0x3c2d14365868a 0xe0e26188c086e7 0x27b21c2c3351241)) (q (w 0x68c1124391866a 0x8960c486008347 0x131a1cac4931585 0xcd4017439782ca) (w 0xe662e685c2805f 0x1322031c9b500c5 0x10d410c43a58926 0x636039818c8433))) (q (q (w 0xd321d5c47b0c11 0xd241b2434d8682 0xd96295865e8693 0xba052c0e90149) (w 0x91c339402f8926 0x8662e68218848f 0x1bc11887f902b1 0xf4621c887e879f)) (q (w 0x12ea1edc4771591 0x5f425543e78242 0x103e24988188817 0x11a4302405d80ba) (w 0xd543d0441388da 0x26ea1aac4070762 0x1e9a1d8c2f510ca 0x1d6c01e82351682)))) (q (q (q (w 0x101e3d086a30f56 0x51e0cd814700b9 0x14c2066c0cd00b9 0x173c1a681eb043a) (w 0xff456b800715ba 0x2d42b9813d015a 0x293c15382ab1566 0xc8c1838ad50b3a)) (q (w 0x3e413b400780ba 0xc941948201019a 0x59c02340f980ba 0x231c3e889590f6a) (w 0x1aac3c786d100be 0x167452785970fb2 0x101a13bc05d0b62 0x17c46387a912b2))) (q (q (w 0x9dc3d886a30f0a 0x4fc48a859d149e 0x16ac53180bd154a 0xca40dd82a70386) (w 0x5407c86450862 0x19142188acf00ba 0x5602e801501f2 0x165c37882750fb1)) (q (w 0x16ac05e809108b2 0xc8c13480b50386 0x9b418982a70556 0x60c0af819b0332) (w 0x128c02e843102fa 0x1f6202fc015093a 0x165c07cc6f101fe 0x30bc13e809108b2)))))) (q (q (q (q (q (w 0x16ac13480bd052a 0x1e402f84e1126e 0x11040be815f0416 0x1274251805d0862) (w 0x3fc3d8405f802a 0x2f607c85970dd2 0x17d43438ab501b5 0x1b243d882e718c2)) (q (w 0x11743da40db8dd2 0x1b4449a80c106f2 0x165c3ec86ab1126 0x2a342b480da8183) (w 0x2cbc45d80b30182 0xaa415380290b3e 0x17c09f80bd04d2 0x5f40c1815f0b62))) (q (q (w 0x1274251805d0862 0x1c422c405f802a 0x165c36840bd8d46 0x156c04880bd01ae) (w 0x9a45f48a8d04fa 0x17c06782a90556 0x16c421884a3093a 0x5f40c1815f00ba)) (q (w 0x2b94453405f802a 0x2a9c1b789db09c2 0x3e2048c05d0b5e 0x314205ec6d101ae) (w 0xb642cb87d912f6 0x5f40af805d0b62 0xc0405e40c18812 0xde403c8409041e)))) (q (q (q (w 0x7a41348a910a06 0x80c120813f0a62 0x173c060832303f2 0x2b9445384e1019a) (w 0x16b42b4815f0b62 0x12a4232805d0b5e 0x540c1817d0122 0x11c3da40c180be)) (q (w 0x30424885970fb2 0x11e00a815f16b6 0xef44bc846512f5 0x1f64355889311fa) (w 0x9ac00240c18f4e 0x12c0e882250c16 0xb6416282c30312 0x8e425e85090646))) (q (q (w 0x3c429b8227047a 0x17e41ab88431136 0x24c45e3887b0bea 0x63403883b912f2) (w 0x2d3448981308097 0x36e0be81071736 0x1ec43f7800111f9 0x21ec025813106a2)) (q (w 0x13540af83b901b6 0x4c2025c05d0b5e 0x256c06dca8516e6 0x1ad4351827511fa) (w 0x3042d7804b0d26 0x16b42b48091008e 0x57c0c1817d00be 0x26a023c05d002a))))) (q (q (q (q (w 0x7bc04888fd01b6 0x167452784930862 0x540be818300ba 0x1d6c17c84c08097) (w 0x1d84038804b16ce 0x16c402387590d36 0x540c1815f00ba 0x1f4c0258a62808f)) (q (w 0x332023c0470f2e 0x12e0ee832305de 0x11c02e806903f9 0x2cbc05b85ce80bf) (w 0x6fc2d782a9093a 0x12c595805107fe 0x17c19082f105de 0x293c00a8047009e))) (q (q (w 0x16ba00ac05d0b3a 0x3345ec81bf04c2 0x2b545498307000e 0x17400a83230652) (w 0x3345578ada800f 0x17436e8147139e 0x245c1ed85c8808f 0x2f945578203135e)) (q (w 0x2a340dd857d019a 0x1c023804f05ea 0x54126859d149e 0x1a402e400780ba) (w 0x95412d81e2802b 0x11e003805d0b3a 0x151425383430785 0x2eb414180cd040a)))) (q (q (q (w 0x21bc296859d149e 0x1c1278329002a 0x13b404d401580ba 0x541548b2f01de) (w 0x91c03f8013001e 0x14b41278209063e 0x16c4003859d149e 0x97a00ac05d15ba)) (q (w 0xc2c066405f8306 0xc9441c83290402 0xa22034c00700ba 0x148a03fc007049e) (w 0x33402e82a504c2 0x11c003825b04aa 0x7c4448409180fe 0xa541fe809100a2))) (q (q (w 0x96c066807f008e 0x15042ce8a4f04aa 0x11e003806900ba 0x7ec00380150ad5) (w 0xb0a03fc0470646 0x1d82048c75b1736 0x210c0488597017a 0x4fc03c815b0bea)) (q (w 0x16c42a0831300fe 0x1a40be815f00be 0xa4413482d9000e 0x17e02e80470646) (w 0x16745278a5100a1 0x14602e80070a82 0x2462e6849f0a89 0x26e218802f11f9))))))))) (q (q (q (q (q (q (q (q (w 0x293c2a484db00be 0x14418982050b3a 0xc8c2a0829102fa 0x1740038069008e) (w 0x16bc29f85ce80bf 0x814048805f094e 0xa440be80510626 0x11c02e83230a82)) (q (w 0x151a028c00700d2 0x129c5978313016e 0x15042d78ae113fe 0xc8c034817d000e) (w 0xaa41538029008e 0x7aa02fc05d00a2 0xff4056800f1286 0x14b400a82970442))) (q (q (w 0x1374395804b019a 0xc8c034800700be 0xaa41538029008e 0x24da003c05d00a2) (w 0x144003819900fe 0x3e0aa8acc800f 0x165c36880d70091 0x151456c8500802b)) (q (w 0x14640eb865d048a 0x11e33e844e8053 0x12e45585290441 0x20c2a28bed0a85) (w 0x54a028c39b0a2e 0x1760958127009a 0x17e36c858f0d7d 0x13f2034c1130d29)))) (q (q (q (w 0x1fe2e683a9073a 0x12e2e6804b1451 0x2461f0827f0acd 0x1c02056caa90f79) (w 0x81434440bd8b32 0x3064388bbd1296 0x4b2028c05106c9 0xf344ca40cd8486)) (q (w 0x1b8c176876a81b7 0x1740a640f19106 0x118452d846280bb 0x12c412584fc81f3) (w 0x12a207fc4af0b9a 0x65a093c383085e 0x1c3a0412b86f6 0xe1c4d2412d8352))) (q (q (w 0x53646385ae828f 0x28fc05981930acd 0xac1c3841f08be 0x54e24982db07ba) (w 0xe41380030449 0x56e17a82ff0515 0x87a08ec11d1581 0x221a0c4cbcd078a)) (q (w 0xe544628a890792 0x235c46141a991e6 0x18ea0ddc48b0bbe 0x340098017099e) (w 0x1ddc2cb803c837f 0x1ddc4f9877e83a3 0x124c2f841dd8ef6 0x277c27f41e38f0a))))) (q (q (q (q (w 0x67c384884d06d6 0x8041018a7f0906 0x7a62d78a2f08ee 0x1dec34e83b903b9) (w 0x13540188bf083bb 0x191c5d0808b0296 0x8fc1dc889b0bca 0x22e249881c8063)) (q (w 0x103a0f5cb4d1855 0x7be24b866b0c0e 0xa4a0f8c5970259 0x4f609e88b70c4e) (w 0x1a620fcc16b1761 0x1d0a0fdc73b02d6 0x181c33541fd96aa 0x124c2b9813c8407))) (q (q (w 0x19ac0f788550922 0x155209ec2030876 0x7be1a28347096e 0x4f6249813d1031) (w 0x23dc11788f51121 0x7fc1688023146e 0x80e09e82fd0b92 0x36438d88c70255)) (q (w 0x173c10188510242 0x9440cf813d0af6 0x28dc29089d111ee 0xbf42e481ff05aa) (w 0x7bc1c283c701b3 0x4f406c866110c2 0x14844e888f7033a 0xbf42e481ff05a2)))) (q (q (q (w 0x340d9804e81b3 0x4ae0cf8199118e 0x14740ed806318a9 0x36423b82fd04a2) (w 0x231c0f4806480c7 0x9440cf8013009a 0x74c16a812505fa 0x16042e785311686)) (q (w 0x122c17e819d027a 0x13603180d908ee 0x12fc168802315bd 0x36402685bd03fe) (w 0xf0c54a404d85fa 0x2242031c483109a 0x4ac0f48063066a 0x1344f58521174e))) (q (q (w 0x9440cf813d01b2 0x2c9c140404d85fa 0x173c5928141016e 0x13609e82fd009a) (w 0x139a031c7f10001 0x272032c38f0726 0xb8a04ec2dd1062 0x12345e940d98226)) (q (w 0x4ae4118a0c824b 0xd920a0c0431195 0x67e29585151332 0x2a4a0f4c2ef16a1) (w 0x4dc54441ef8dba 0x1f043c781710d56 0x33c10c8afe826f 0x1b442ee8ac70f4e)))))) (q (q (q (q (q (w 0x17cc01886ab02fe 0x57c108862b0c5e 0x1bc43ec8491095e 0x1f043c788c700f2) (w 0x84425985a882e3 0x11940b8813706de 0x1bc423b87d905da 0x232c23a88c708f2)) (q (w 0x1f4a09bc7c10f1e 0x232c4638137088e 0x4de3e0878f08ea 0x6a0b8c11308a5) (w 0x1bc20ffc23100de 0x4b2101c7d905da 0x1fcc3fd400f801e 0x57c05742099396))) (q (q (w 0x1c249828b0866 0x1dd40b286ee815f 0x1c140b2863a841f 0x1244021808e8423) (w 0x14e09e80528087 0x12ba047c3b511f9 0x95419442198862 0x8863098384843f)) (q (w 0x253c4868a79069d 0x166c3a0849307ba 0xa7440f859501ee 0x8962cc878f0f82) (w 0x1bc41de846f12ed 0xb7c06c422f857e 0x102c0bb877707de 0xf344978569045e)))) (q (q (q (w 0x124c47e84ab0442 0x430387d916ca 0x3dc2cd8741044a 0x166414e881f0b2a) (w 0x207c2cd87410862 0x176434840d9853a 0x8be17f8b24844b 0x1eea0d4c17b0351)) (q (w 0x291c054823980d2 0x9a414381b9104e 0xb0c18e831b0396 0x210c43a862b058a) (w 0x1fa43e585f50be6 0x1c149877f053a 0xf7411c40a98fbe 0xc245218659079a))) (q (q (w 0x124c03c813f09c6 0x5640ab80cf0fbe 0x2a625f854b0152 0xb7437c81a90519) (w 0x1c3bf87cd0f3a 0x98c4b142398926 0x1be43dd83dd11ba 0x124c08381090226)) (q (w 0x1acc28385a4847b 0x226c24581a90b92 0x56429685f90fca 0x1f343ce823915ee) (w 0xb7437c82d90926 0x1c3bf82df0fda 0x2a6149823d0152 0x6ec20080670b95))))) (q (q (q (q (w 0x4f425688f31512 0x232c21e40678916 0x232a0ddc4911572 0x12445df84751796) (w 0x8f61c985108473 0x3192120c07109d1 0x11e425542458302 0x92e0b384c0848f)) (q (w 0x1c120d5c1ab0e5d 0x93600380eb01d2 0x196c2a286331221 0x1c9408784510a0e) (w 0x1722087c2df08de 0x10c4618424f8596 0x9561eb822084a3 0x97e24984a9153e))) (q (q (w 0x94436386cf0262 0x111c01741318da2 0x30c412886cf0262 0x41b688ca8263) (w 0x1b3c36381a884c3 0xa2c249816b0d22 0x33c46d426b8d86 0x9b64d48ac70d96)) (q (w 0xbc0008b730b5d 0xed4544822484eb 0x181c25482258db6 0x4fc55a86d304ea) (w 0x162c36c890d04da 0x1b0c36386cf0be6 0x4c436a826b0d82 0x30dc368849304a2)))) (q (q (q (w 0x181c11288fc84db 0x94436386cf121a 0x1b0436181310daa 0x1b4461a826b186e) (w 0xb7c0fc8690844b 0x181c47e86db1512 0x1b2c0898c31121a 0x1b3c11286d302a6)) (q (w 0x4c436a82510d8e 0x89661b86c10d86 0x4cc18c83f3051d 0x27344e585b90212) (w 0x11e436d86b701e2 0xbc000835f08ee 0x17ac342822508ca 0x152c135826d0c56))) (q (q (w 0x1b1435c86c1186e 0x1b5412886cf0d9a 0x4aa099c6c30262 0x784590852f131a) (w 0xc74369813f044e 0x1a1c31588b516f2 0xa2c0ab85f50be6 0xf7446d8479019e)) (q (w 0x94424986c710fe 0x4cc36181310daa 0x89636d800108ca 0x30da135cb5d0d7d) (w 0x11e40004225844a 0x9ec1f386ba84db 0x169a13ac87f128a 0x4fc13a8a870132))))))) (q (q (q (q (q (q (w 0xd4406783790066 0x1fbc1ee88db0fe2 0x1adc145810b0d96 0x124c12881070266) (w 0x8961128c3704da 0x894176826d0d6d 0x2a1a112c6db0d86 0x89461b426d87d6)) (q (w 0x11dc0008c36844b 0x181c02f4225844a 0x13cc55d405f84a2 0xbfc11785c9127a) (w 0x9ec12c8a89030a 0x1b1c367805f0b9e 0x12ac25481330262 0x17e249822504a2))) (q (q (w 0x26d41bd80890d75 0x172449e85250796 0x1b3c544818505fe 0x12ac25481310d8e) (w 0x134249822504a2 0x1ca425f40898266 0x9ac02f82510112 0x954544405f80be)) (q (w 0x94425486c70d9e 0x30a2044c493044a 0x1b440ff818d0c96 0x1ae40388ab50d7a) (w 0x22434886cd0d8a 0xed409886d50d86 0x89425484ab02be 0x1b2a0ffc2510926)))) (q (q (q (w 0x14ec1bc837d163e 0x1a440c2823f00e2 0x7fc36985090112 0x4cc36181310daa) (w 0x12a41da84ab0db6 0x944112805f0926 0x1334260405f986e 0x1c1f7408980e2)) (q (w 0xd0c1a7413180be 0x291c07b41338856 0x89600384fa83ff 0x7ba117c0070a3d) (w 0x1c40e822f0a82 0x35606a813083df 0x159c07b422f96d2 0x1f6181807c84a3))) (q (q (w 0x95624984310709 0x9660008b731195 0x2d7a135c25b1671 0x10ac4fd40d581aa) (w 0x9de4bf80f684eb 0x10cc02180010619 0x1b9c62180438926 0xa84107815f02ca)) (q (w 0x17c402142838516 0x10c0e842898926 0x83c0af82830ede 0xa220e8c28b0542) (w 0xa4c0ec420f8812 0x301c09a812d0e82 0x301409e84910926 0x310c0e884930922))))) (q (q (q (q (w 0x66c13241358926 0x234c13d81e107e2 0xa0e24984fa83c3 0x2cbc02c889d0bf5) (w 0xaa431680b3050a 0x124424985cd137e 0x3c0f08ac904f6 0x124c0e882831032)) (q (w 0x4d609a813d0922 0x2e62025c1d70095 0x1dda0ebc66b0aea 0x78a0f0c6ab02d6) (w 0xa261e181e3972e 0x1382146c49b1702 0xa340fb81c306de 0x17f40ae428f83ae))) (q (q (w 0x20c1aa81070c96 0xc442ac8079029e 0x26fc153813f019e 0x256c0cc8617174a) (w 0x17342c1813509c2 0xed409e84930922 0xca40eb849b0932 0xd045cc849f051e)) (q (w 0xdbc1e583a30742 0x1cd4020408383ee 0x1060cd82950532 0xdbc02082890105) (w 0x2e0424f81f71732 0x10614181d70936 0x2e642ba81e31511 0x126c33580411702)))) (q (q (q (w 0x20e2cb8b868083 0x124c14685751121 0x1720a7c49b0b5a 0x15d413e83110196) (w 0x191415389bf026a 0x224427d819b0332 0x4f424884e112b6 0x10424f84990926)) (q (w 0x2c5424d85ad0b5e 0x1760458041829e 0x32e0b581690d21 0x10624980411031) (w 0x53e08982df0585 0x9d20aec16b0d55 0x1f454e81ef0a36 0xf7407b407d8342))) (q (q (w 0x75e13980f68343 0x3da0f1c56101ed 0x156407b42738ac6 0xa262ab80f684eb) (w 0x3da146c54b07d5 0x15e407b428f8ae6 0xa561eb80f68523 0x3da14bc3e101ed)) (q (w 0x9ec07b42998ab6 0xa962ba80f684f7 0x3da13fc27f01ed 0x1fc407b427d84fa) (w 0xbc62a584b885c7 0x3da17cc8e901ed 0x258c07b42fd91ba 0xc064a580f685ff)))))) (q (q (q (q (q (w 0x3da181c5d101ed 0x253c07b4307861e 0xc3e2a588888617 0x3da188c99d01ed) (w 0x1fbc07b43138dfa 0xc7e23f80f68633 0x3da190c54b0add 0x99407b432593c2)) (q (w 0xca651080f684cb 0x3da08bc11701ed 0x43407b43439146 0xd3651a80f6821b) (w 0x3da1aaca3301ed 0x21fc07b435790e2 0xdb659380f686cb 0x3da1b7cb2501ed))) (q (q (w 0x2e2c07b4385937e 0xe4e2a58b3a871f 0x3da1cdc54b07c5 0x244c07b405b80b6) (w 0xda61b480f6873b 0x3da1d1c54b1645 0x181c07b43a9977a 0xf1648e80f6877b)) (q (w 0x22421e3c54b17d1 0x2f2407b43d78a96 0xf762a584be87b7 0x3da1d2c3a501ed) (w 0x152c26c43e197b2 0xfae4a980f687c7 0x3da1f9c90d01ed 0x7cc07b42e185c2)))) (q (q (q (w 0x8ae11580f683e7 0x3da05dc0bb01ed 0x407b40b98172 0xb6e16d80f68003) (w 0x3da0e3c1c701ed 0x14d407b43fd93c6 0x100646980f687ff 0x3da1f4c54b07d1)) (q (w 0x152c1f244078aa2 0x106631180f687cb 0x3da175c2eb01ed 0x27c407b436786ce) (w 0x21604280f6884f 0x3da140c28101ed 0xf4407b4285850a 0x2de05b80f687a3))) (q (q (w 0x3da012c02501ed 0x152c07c40c98192 0x54e0a980f681f3 0x3da031c06301ed) (w 0x51c07b40c18182 0x24604880f6828f 0x3da10bc21701ed 0x7a407b4125824a)) (q (w 0x2a605480f683d3 0x3da095c12b01ed 0x152c612442d91b6 0x7660ec80f6885f) (w 0x9b212fc25f01ed 0x98407b426d8a96 0x4ce09980f684c3 0x3da12cc25901ed))))) (q (q (q (q (w 0x74407b40438086 0x83e10780f683a3 0xc3207bc13501ed 0x17425841358282) (w 0x194c3b2405d8956 0x10ee2c88b6e8283 0x421c5c1a10715 0x19fa008c2490486)) (q (w 0x60406a424393b2 0x10f60cd89ce8493 0x1d2221fc0071691 0x12c2220c7510b16) (w 0x1afc34c83bf10ce 0x1b840af816102c6 0x3ec020830c8887 0x5840b186bf0d32))) (q (q (w 0x1b8439f87470886 0x2ce404a810481f7 0x124c2578a89080a 0x57c39f87470866) (w 0x58c34c80fb09f6 0x25637081610d7e 0x1b8404a81650e75 0x25439f8b9e812b)) (q (w 0x57c5dd40fb8e8e 0x59607d81fa82c7 0xf2c1b885710881 0x58c1cf80fb02ca) (w 0x1d1c39f8095007e 0xe7c2448244873f 0x1cfc3a3816302ca 0x5140ba4163812a)))) (q (q (q (w 0x7ec0b1815f00ba 0x3ee43380fb012a 0x3ee07d849314d9 0x20720a2c4450649) (w 0x10c453641638312 0x20720bac81f02cb 0x12ac23c85890002 0x22c3a8809502be)) (q (w 0x1914116408b82ea 0x59c39d869904a6 0x57c0ba808b02d2 0x22e07d86bf012a) (w 0x22c0b48a2d0e75 0x57c04a80fb0d7e 0x6a40bd81628117 0x2563a3873f0506))) (q (q (w 0x3ee40f843109f5 0x2262f988730111 0x23f416c8b690275 0x4f424583a90272) (w 0x11e41bc837482c7 0x44c4398743075e 0x27340fc862b020e 0x8fc1dc808b05be)) (q (w 0x58c1d088c682eb 0x1d4c24583bd0602 0x2d2439f874702ea 0x1720b1c0950d32) (w 0x58c39d817d02ca 0x21ea0b1c0950382 0x44c3a08047081a 0x119423c87430002)))))))) (q (q (q (q (q (q (w 0x1d340e083b902c6 0x1a6439c8b490116 0x4f40074047812a 0x124c0e6856c82c7) (w 0x5d623c800082cb 0x1d1c27d843104be 0x11c5a481fb8e7e 0x8b621984aa808f)) (q (w 0x172023c047103d 0x1b43a0424590ce 0x2d2404582f302ea 0x122c3a98047057e) (w 0x1cfc08e8743048a 0x29b208ec0470e8e 0x1d22122cb4902ea 0x1c42fc864714ce))) (q (q (w 0x10c43a08b690982 0x1d3440f824500ba 0x47404a86990116 0x1cfc0b284fa80bb) (w 0x17640f805d0e8e 0x4765a481fb103d 0x6841d78b690995 0x124458f8aa106f2)) (q (w 0x2624147881e82cb 0x2320fdcb49008e 0x10c40448671119a 0x5f40458493103e) (w 0x4743a683b900ba 0x1d4a046c0950d32 0x5943a181fb00da 0x11c15f8b490116)))) (q (q (q (w 0x1d341dc81c102fa 0x1d0404a8699023a 0x11e02e8177011a 0x287425184a50061) (w 0x2da426080470bf2 0x4743a681c1011a 0x1740be81770e76 0x1cfc3a380950d32)) (q (w 0x166c01e40318116 0x1760588250808f 0x7fc05c80b506d1 0x10ac40f408d8686) (w 0x11dc0a682fe812b 0xe7417e845f11c6 0xa4c0d084930e7e 0x93c47140b18e8e))) (q (q (w 0x231417f847513d2 0x7fc0d084930862 0x2c8405840b58652 0x238c21583650e02) (w 0x9fc0d084930e7e 0x2c63a3808d03fe 0x4841aa80b506c9 0x2363a3808d0e7e)) (q (w 0x23604680b10881 0x1cfc14983810129 0xd9416d808d0e8e 0x108c520842c812b) (w 0x16404a87010166 0x68424982db08be 0x1cfc3a3829a80b3 0x11dc3a9409580b2))))) (q (q (q (q (w 0x141c2fa86871426 0x1ce43708501120e 0x1c04590814700b6 0x119404584570166) (w 0x10b4067836500b2 0x16e0d08493012a 0x1ce448382e712f5 0x1d4c019871d0256)) (q (w 0x15a401884770dc2 0xde41c38a3f04e6 0x1cfc045805b05c6 0xd9402c84650342) (w 0x10b4067831906a2 0x2341498493012a 0x4d40a5869880b7 0x1e448385f90c8e))) (q (q (w 0x51c39c86e1150e 0x18c05987011642 0x1d3438e829309ee 0x33c02d8a7b006a) (w 0xd9418c842d06a2 0x6840468059012a 0x1d1c39f808b0926 0x16e3a4841b00b3)) (q (w 0x23607888bd0f01 0x214204ac89702dd 0x91a058c12908f2 0x44c38b40b382f6) (w 0x3c43aa40b58ff6 0x364337408d811a 0x3f607e84fa81e3 0x208ec21d027d)))) (q (q (q (w 0x2540d44129851a 0x51e04a834e8257 0xf0a0a5c0951189 0x2544634165812a) (w 0x2e04a800a82df 0x15b20bec0950855 0x25418f41a9812a 0x87604a864083f7)) (q (w 0x2a7a122c0951511 0x25453b4247812a 0x94e04a8b08849f 0xda213fc0951655) (w 0x2541864283812a 0xbce04a8bcc851b 0xe9217ec0950c41 0x25405d430d812a))) (q (q (w 0xc7e04a8a1c8177 0xf021a1c09512cd 0x2540d1434f812a 0xd5604a84068347) (w 0xeaa1b4c0951131 0x2540174375812a 0xe0604a8398805f 0xe5201fc095007d)) (q (w 0x2540294395812a 0x95e04a825680a7 0x30204dc0950135 0x2540a640c1812a) (w 0x62604a8188829b 0x6ea028c09500a1 0x25403341bb812a 0x8e604a823880cf)))))) (q (q (q (q (q (w 0x4d21ccc095177d 0x25412f4135812a 0x96604a825884bf 0x4ca021c0950085) (w 0x2541074133812a 0x98604a8260841f 0x732115c0950455 0x25400841cd812a)) (q (w 0x25604a829a8023 0x67413fc27f009d 0xcc41978170833b 0xa6e2cc878c82e3) (w 0x7440b581890d3d 0xcc60af876d0656 0x1e6a078c29d01e1 0x162c3c6439d8b16))) (q (q (w 0xc2c53c8132873f 0xcac0d0858b0f36 0x1e0a099c78d0922 0x4ce3c681330b2e) (w 0xe863c185970f19 0x5f21cfc39f0f35 0x414783bd138e 0x10c4000825e874b)) (q (w 0xe84099832b0757 0xeb2195c78d073a 0xef41da879f0c92 0xcbc196843111fa) (w 0x419587950666 0x762199c7910266 0x1cf409983330526 0xcc45be43338536)))) (q (q (q (w 0xaa415380cf034a 0x1c8c11985cd04f6 0x1c3b683330a5e 0xcac3ca829b0e7a) (w 0xa6e1cf83a115ee 0x1e6c3c1800111f9 0xed43c6858b0b2e 0x5c432b8647075a)) (q (w 0x4cc3c3832f065a 0x2ed2099c29b0eae 0x16443c6417185ba 0x6bc17e41338266) (w 0x1740a8429b833a 0x1fc0de827d0172 0xe2418284f5031e 0x7643838a29066e))) (q (q (w 0x4440ac405d8926 0x344069407f80ea 0x91447e40d38266 0x4ae249812a8223) (w 0x6bc00541518682 0x94419c87308017 0x9ec08c811504ba 0x2ecc1d9411586da)) (q (w 0x23c40ab411982d2 0x6f62498c04835f 0x87626e821d13a9 0x16bc25884df063d) (w 0x22a182c0f7088a 0xf4195c0070b36 0x59c34e432d8926 0x1b1a065c0cb0d86))))) (q (q (q (q (w 0x20c530416790ba 0xcb4041c493007a 0x27c0b58018865b 0x50c00680130ede) (w 0x2ac02084b1060a 0x70c08289c10206 0x19142d782a5038a 0xcb40af819b0b5a)) (q (w 0x13ea04fc32d088a 0x27c149800f03b2 0x26ca055c493027a 0x27c09e815500da) (w 0x18e2082c493037a 0x1e406782d90466 0x4fc15482850f56 0x85c13d800b043a))) (q (q (w 0x4b43a087850ee2 0x27c0cc819b020a 0x124c11284930156 0x27e19484188017) (w 0x52a055c8ef0295 0x4160d0815312b2 0xd520cfc19f132d 0x124c0e382f705f6)) (q (w 0x1460cf8050837b 0x31421981770201 0x4062488134818b 0x12aa09ac4950715) (w 0x2dc2e7419f84c2 0xa9412283ca816f 0x2e642578637162a 0x34a0e1c181088a)))) (q (q (w 0x107a03fc15700fe 0x4cc00240d381c2 0x716099863c800b 0x104a00dc1330035) (w 0x45420041338266 0x11c418a81c9022b 0x66c0cc80cf050a 0xfac3f281a507c2)) (q (w 0xaec1b6838504ca 0x1dec0b48057027e 0x31c56341c7800e 0xaa406780eb050a) (w 0x4fc0b48079038e 0x1c02b827b0ef6 0x5786b6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510666362994),(1,18943649122957368540276134029824450600),(2,1787947744971800582),(3,1581239),(5,1121518917392867442),(7,1135026967227613216),(8,810745251450986635),(10,7084234350618504298543),(12,657604719695413264),(13,1072086299564922611997169942542),(15,11678310537),(17,1121499123834839191),(18,842273745229897842),(19,999917878961627271),(20,8892402629446565486765),(21,999917878962176135),(22,7932883670400454828182),(23,121510532145352),(24,12215099446),(25,333304858486767638),(26,16040878255),(29,65289410570967669760229511),(30,14362001441),(31,1085489569007378585),(32,1827025),(33,7932973737994016137330),(35,14361747489),(36,7084198298729929105430),(37,623994324019996187069093634221),(38,139100771770541),(39,136901748514982),(40,9335137999664885547226),(41,139101241286801),(43,8855405532112457957401),(44,986406528108871734),(45,120408737988662),(46,323987863965486356696907432063046677217394),(47,118210386133016),(49,995413728706117746),(50,1630361895557537869),(51,626470204061529325038050975889),(52,1558304301049856059),(53,10552240227782786023446),(54,7084112724291507142688),(62,76473745650144578807226549),(63,123623217003052254913314841),(64,282282671486287045049480241184),(65,122608432644129),(66,1085498914386649202),(68,124829782202474911710314513),(69,12214255649),(70,1135012671697158205),(71,136903963369553),(72,1017931725836279922),(73,703175635050066454381190127628),(74,995415928736506050),(76,67103352950441142543343768),(77,136903627768008),(78,2398342472749400956954),(79,76473745587107379774406770),(80,3948013103322547568654),(82,122060220588179),(84,5030617002630514923920780083814432),(85,67103500533403681058988177),(86,1135035763588563019),(87,118209782186017),(88,999919526887243931),(89,999919528296292497),(90,3357676757270472687638),(91,999901933895573618),(92,124255217016946),(93,8080642278820318175346),(94,819735405792378983),(95,1080983769819512859),(96,76473745587108476802629746),(98,968360241816322195),(100,9187496482082192269426),(101,105563317993505),(102,1058442131310518411),(105,8191327264458147045523),(106,10200997911),(108,483383),(109,1558361477936275485),(120,1523767),(121,532372856547274895651708911754),(123,122608432676978),(124,67103463626397585247453299),(125,1777846),(126,14698569910),(127,71335294344911141847302304),(128,120409543614609),(130,8670960626972464005234),(134,9335174021861613166706),(135,40047821101527098401009962182148096029),(136,9187469458837106868369),(138,842273747042017394),(139,8191345281052122964082),(140,292766964819288089),(142,792727004046802990),(145,102265051635847),(146,1139527816330846322),(147,614091106047893548416104063184),(148,8154442783510117376146),(149,118210520391825),(150,14362820694),(152,14429650968),(153,14942313110800872046621),(154,8634062633022300176498),(155,9187473964628374462511),(156,1139532765475348633),(157,508942496047480849),(158,2072799),(159,1425454),(160,8855301948774091194429),(162,136901345615986),(163,116561924391106),(164,75263823598273473931378833),(165,119311441690818),(166,136904768585922),(167,11585118278275161350194),(168,118211258589329),(169,71032509456158976296632434),(170,9298140915521963909152),(173,1139514622124163105),(174,79171682836513),(177,1004422578033868832),(178,132505379938498),(179,107215269855265),(182,986407080079843475),(183,136903761952962),(184,1414166021082071069),(185,911220587444230069240163860512),(186,121510464561266),(188,11142914389993918423082),(190,1121515618656944322),(195,166029410197518),(196,9187478454487999553681),(197,15772344495),(198,508963939410108433),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873793445264703622),(206,1121499123834855559),(207,67103352950440593592680562),(208,120410953375858),(209,8781460923237484789902),(212,1085488470905340064),(213,2312459644815663473045342135697422),(215,2213875024315052933142),(217,95668787273862),(218,1116978473857425467),(219,9187559531378537586838),(221,1085487919739961497),(222,4523517142111253088184276723220594),(223,107212853870625),(224,100065222246415),(225,75264487708071829567643762),(226,1837523629186318408),(230,75264524601574820460888221),(232,105563586183201),(234,7158178969948368552070),(235,100617462112370),(236,8338910223695779127410),(238,111230326070575917359956016),(240,105562780778529),(241,134155586650226),(243,76473450479738993235148974),(244,869297544567668850),(245,119859250954267),(247,139102583791803),(248,14362820711),(249,76171477045021203363840114),(251,16712007833),(252,508942496047513617),(253,76473745555581632492617842),(254,981886985562406939),(255,1017933926738837618),(257,1134992874849968189),(259,8744693534779314937998),(260,37782289463144991978422294),(262,10552596078126193664032),(263,7969961801733610020978),(264,7084252366119948566561),(268,1121518367436046496),(271,132504104575136),(272,999917878962176209),(273,8781474434036165386382),(274,1753281),(276,122105197422654854925770786),(277,76471457997163812218822770),(278,999920077985022105),(279,100065759125527),(284,1121528813064831136),(286,2515288693821595278891962281033762),(288,37782289463144991978422289),(289,37782326473739374294351901),(290,116562259886225),(291,8892330563606056435906),(292,106113677058071),(293,157231840673809),(294,968374535333167168),(295,8892402627796895547568),(296,124258908258418),(297,842273747646120104),(298,136903627784392),(299,75263639076779642816970886),(300,1049460223642189938),(302,1022419930287661190),(303,8892321554207711182962),(304,995413729176207474),(305,9335052420824926757018),(306,842273747310542962),(307,3874280170224311721998),(309,132504104542361),(310,4503234739157726573921003107401843),(312,118209782390931),(313,134154512908402),(314,134705409581170),(315,842266599142613106),(317,102816619585650),(318,100617327632498),(319,1121499123834781831),(320,56524034345510701504708722),(321,986406526230118514),(322,6936818045460558168178),(324,134705409843314),(325,105563586494497),(326,999920076575678609),(327,139104933027954),(328,139104664330354),(329,1917155),(330,118211795902578),(331,118211661160562),(332,134704335839346),(333,9187320822454533054599),(335,508942495712141344),(336,105563586428961),(337,16711868611),(338,136905641074802),(342,132506386596049),(344,1116992773347090489),(350,119311441690744),(352,6973162020228416323598),(355,11585361481450729627674),(365,990912328974811250),(368,1017933924591100018),(369,986406529451376754),(370,4169256927622640959510),(373,1139547610090717298),(376,1859699),(377,9187478462186862674077),(380,1017928977057505394),(382,98967590625448),(383,9298276030116244635762),(384,1139547610761887858),(385,842273746773524594),(387,1139542662825287794),(388,15791237168294584082458),(389,1121516718168580210),(390,8670956121172806746226),(391,67103426741923787801411699),(392,1139534964968824946),(393,124259109585010),(396,986407080079966322),(399,121509458231453),(400,8191336271657335070835),(402,136903694655602),(403,120410953146515),(405,12952723489),(410,122060287959235),(414,282280555275775397087943393298),(417,9150670557828278255816),(420,999917328266371207),(422,1121520564580032626),(423,1085484072456175761),(425,1085496717511073962),(426,8043744285425212391538),(427,1139547610090455154),(429,16107618416),(430,13423403142),(433,1657452763560812561),(434,986407080079450226),(435,1139547611097440370),(436,8043622688235273388188),(438,102816619225202),(439,846779546565165170),(441,8634076146022420242579),(442,5131999341297752483339198584324110),(445,8191327264457543311495),(447,11142306355109513519118),(448,75264524678133266756731074),(449,9150670558927856992456),(450,102816619479154),(455,138555109695602),(456,1049460773465284818),(457,76171366540235082543718515),(458,968388282785743008),(459,2398342468350481932302),(460,9187564038278109216928),(461,626472622134709627167352127603),(465,1062978718233084019),(466,76473745654661374050582642),(467,119861130215514),(468,1139547609687883890),(469,9187564036078750417010),(472,9334921798841533825192),(477,15772401710),(478,139104932790386),(482,1032495794575179479632694444058),(483,9298280541410238455923),(487,2398346971400554889233),(488,9187464955233519591538),(489,12470512451469814947858),(491,1753203),(492,8191327264458348617875),(493,68312352552513623253262450),(494,2031731),(497,837770147750289523),(498,67103426741922138466877555),(499,986391134678147211),(500,579423041849184339849221587059),(501,102816619348082),(503,12215058456),(504,76169411027718040785748122),(505,136903627808882),(506,999919526887243932),(509,13614161041142954975246),(510,9335110950026084720754),(511,9187537010630480781426),(512,842273747041992818),(517,999920078052401309),(519,2031839),(522,16912924796),(524,76473745587107379573063794),(531,846779546565034098),(534,8191340775807120490610),(535,1103484175300837491),(541,98967590600819),(542,139104932987061),(543,1581171),(547,136905372664009),(554,10589255339508490526746),(568,1734183115005916004366),(610,8634076146574324023435),(624,131957033337000),(625,118209782341767),(629,2398346971951317385238),(632,71633024136651145304473632),(637,1753270),(658,1080994218401956012),(659,968374537145081902),(678,4612203982417885093917),(686,1491031),(690,8855486616153982566550),(706,1771099123350495215630),(720,999917878022512785),(730,131951059927055),(745,1360145915297783846),(747,15089887040847405711394),(748,309519165923712737481087778833),(749,3514655),(750,1288077326546231321),(753,3318029),(755,3449113),(758,3416349),(759,3514653),(760,122060287795286),(761,3383583),(767,75264635282036515348824258),(774,3357676757270472687630),(775,4169256925423617703958),(776,3481903),(778,67103352463986951777894414),(781,80273610948710),(795,122060287877280),(796,2398346971950310670350),(799,1116972981198831736),(801,37783101309053013345042446),(806,136905573965977),(810,96723215973969593341706272),(812,3514715),(818,3416427),(819,136903627784393),(823,12483739706),(826,1139544862318485724),(827,3210003717241516040217),(832,1080969473349263407),(835,3416445),(839,16040943662),(843,819738705199775883),(898,864771402066083904),(904,360328654267564046),(905,333304857480085518),(908,15704965226),(914,4612172457219889520669),(916,139104932790485),(917,9187564044322335940742),(920,7158160957197448724614),(922,12282380423),(923,282280554205729115229634494482),(928,14362787926),(969,4612167953617443332110),(1017,2629919),(1021,1288079525166710806),(1022,2398328957551801188366),(1023,19647258394225192422604814),(1024,3383599),(1025,119859250511899),(1028,100617059246215),(1030,11806425149669892284448),(1031,2398324453953180532750),(1034,1630361895557619754),(1035,1753209),(1036,2031830),(1038,16644751542),(1039,2031798),(1042,14630723674),(1044,999917328803635350),(1045,14027382918),(1049,12214992912),(1050,13577925153312284999728),(1051,963850593868234838),(1057,3416379),(1064,122060556427459),(1068,3547439),(1069,8781442908839042203787),(1071,138552827887740),(1075,14564114585),(1077,122060220686486),(1082,3416411),(1083,9335174030110299455682),(1088,16644915306),(1090,837755299443515453),(1097,102265051201563),(1098,1860055371688329245),(1101,3481969),(1103,136351656935452),(1108,9150422825756194070571),(1109,1071985919098216587),(1113,122060489121946),(1128,1715930838837313578),(1131,122060556279968),(1136,999917328870744214),(1137,999919527894032538),(1139,1288077324331466777),(1142,16644571200),(1145,122059549286545),(1146,1121518367436062870),(1149,11806479192865420607517),(1150,136903963369680),(1156,85772108693537),(1172,12953551001),(1173,360328654267564049),(1175,16712106199),(1176,508947441970790417),(1178,508947441568129041),(1179,100617260744872),(1182,130307027828941),(1185,16175161566),(1195,1878069771875614780),(1197,131957033336999),(1205,9664389136),(1207,74961592134360418762358936),(1217,4612208486017445355549),(1219,2398346976348357214230),(1229,76473450479736795956920521),(1231,8191327264457341984921),(1235,8670969634721742938251),(1236,1288079525166833696),(1239,1139516821147566234),(1240,1135043461982617789),(1243,117660630597696),(1253,11806479192865622130720),(1254,11806479192865622065184),(1258,136905372663977),(1283,1711489362825216060),(1287,227054520418318),(1298,282280555164973319511150526504),(1308,1288079523354746894),(1313,999917328870326406),(1318,1135039063399309484),(1320,132504104689837),(1322,968374537145409671),(1323,1080966175620202523),(1324,96718677547955175890878481),(1327,12885614656),(1328,14362869824),(1329,16107880560),(1330,12886392896),(1333,824256600088977543),(1336,102816283992218),(1337,995415378779332754),(1338,1139539913509036205),(1341,16175194339),(1342,76170517971993845298364572),(1347,67103352950441142543122578),(1351,13577348635934797389872),(1363,131955691233424),(1370,15772401839),(1379,157233317150742),(1380,119857237680263),(1382,12482961466),(1385,110514274779194),(1397,819740354534367366),(1399,4612208486017445404701),(1402,118209782366361),(1403,1949911),(1407,15973703895),(1408,139104060399804),(1417,106115489980585),(1418,16711819465),(1424,8670969634171383144587),(1438,1139513522210095258),(1440,34155954843252463258304529),(1443,80273610948723),(1444,1491059),(1451,1504258905759604750),(1457,136355549724784),(1458,14631223386),(1460,117659959230487),(1468,11806425149670160719904),(1471,292764765258956817),(1475,83569729347617),(1483,1597527),(1484,16712106137),(1489,873798942822842502),(1491,16175055023),(1492,9150639005139001606187),(1515,131957436268591),(1520,136353804714048),(1525,55311713847557664968933408),(1527,1288061931168702478),(1529,16644784218),(1532,139104395731126),(1533,873798944970449034),(1534,14362476560),(1538,14631485530),(1539,16913186940),(1541,3948017612969488891918),(1544,999917328870596758),(1546,1135026965348057115),(1547,16644522042),(1549,16107069552),(1551,98968060395688),(1566,216198623455871002),(1568,15705227370),(1569,14362574876),(1571,16912449657),(1572,16913465468),(1574,16644964464),(1576,86446092146664836478844960),(1581,1288079523153321998),(1585,1116971880478416921),(1587,1080943082251624495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x31e219819f095d 0x1b541ad827b15e9 0x124c47a405780ae 0x71e15f812c833f) (w 0x235a09cc13d0271 0x12542164217827a 0x4a60948a72843b 0x21da0e6c1cd0731)) (q (w 0x124c1ed42f7827a 0x5560aa81c685f7 0xa2093c493024d 0xf3c4b540298a5a) (w 0x310c566810905ba 0x4b40e88a5f025a 0xc160d0845e838f 0x99e1fd82670a79))) (q (q (w 0x9ec1b682850551 0x6e40f68736850b 0x3dc0bb81028373 0xaac404842f003e) (w 0x2e6407184450e6a 0x7e2078009000e 0x4b42cb8b87001d 0x7c2498491027a)) (q (w 0x7c24989b6803f 0xf5c0ec401f800e 0x9fc40c413d8526 0xf5c07b811503b6) (w 0x124c2488007027a 0x10cc076401f803e 0x2f209ec86b066a 0x186c2c8861b0502)))) (q (q (q (w 0x76e12a879c817b 0xcfc2cb858b025a 0x2f430d818f0672 0x4f6249813c817b) (w 0x165c2c581db106d 0x63e30d8339067e 0x2c624880b11165 0x76e428848107e9)) (q (w 0x3cc52a80170179 0x3ce06782c0817b 0x1d52025ca750095 0x22a0f6c7730226) (w 0xca600382c18b2a 0xde07280370205 0x5d20d3c1a718cd 0x1684017432d8b2a))) (q (q (w 0x5c076886a805f 0x1c249812b001a 0xbe01784aa865f 0xcc60038161113d) (w 0x4c2017c493005d 0x12aa198c32f0662 0x982055c4930156 0x124c21884af0b2a)) (q (w 0x22c19886e70156 0xcbc0af8161000e 0xcb404540ab8262 0x5860558909000e) (w 0x12ac218858f18c5 0x124c09880ab02c2 0x2ae003808b02be 0x58618f832102e9))))) (q (q (q (q (w 0x10cc2558479095e 0x124c21983350926 0x31e24980c684c3 0x2ac13081bf0652) (w 0x165410741bf82be 0x57c0558433037e 0xea055c0070116 0xbfa01dc43701ca)) (q (w 0x25425741bf8526 0x256006815f0926 0x32c00681510295 0x12c4219828b02a3) (w 0x256055815f012a 0xc7a013c027012d 0x57c24984b10692 0xe40134097801a))) (q (q (w 0x25c06584b1063e 0x34055815f0926 0xddc1368258804f 0xc7c1bd83590072) (w 0x124c06584b1090a 0x3400480ab02be 0x50c01d4009812a 0x2400684b1063e)) (q (w 0xa82004c15f004e 0x57c004828b006e 0x9e21980098156 0x9c14581510011) (w 0xc7c25540098156 0x124c06582a10866 0xdc400680ab02be 0x10a421040278012)))) (q (q (q (w 0x8400e8027048a 0x76004800d0926 0x10a401583dd0529 0xa2c0658189048a) (w 0x34055815f0926 0x10cc08140098012 0x740af800901ca 0x17c21980b28013)) (q (w 0x1c140b581690032 0x7600480ab0926 0x124c23c815f0459 0x8409580ca8043) (w 0x76055801d0026 0xa2c15080130201 0x2ac00e82110156 0x10cc069401d8012))) (q (q (w 0xf7c05584930516 0x12ac21980ca8043 0x5c01084790256 0x2ac0af8493003a) (w 0x21ac4708146803b 0x58425540218926 0xae249814b004f 0x4aa01bc12b0515)) (q (w 0x2bc16040398026 0x2ac01c803b83a2 0xee055803a8073 0x9140a583d91745) (w 0x2561df80090926 0x2540b384330669 0x4f204ac0ab0926 0x254004812b002e)))))) (q (q (q (q (q (w 0x31201cc0390076 0x5ac382403b81c2 0x57c01340198032 0x640098433003a) (w 0x32c15080090076 0x2605580390926 0x32a00cc493133d 0x9e0558167006e)) (q (w 0xf7400084330961 0x2400e815f004e 0x242498218803b 0x62004c01d02be) (w 0xe5200cc0e7036e 0x146c180401d8056 0xae0678308804f 0xf5a01bc1d3027d))) (q (q (w 0x6f407b40398926 0x1e14003803b803e 0x12442498741025a 0x25e2498162812b) (w 0x97453840ab8922 0x9ec0ec80f706aa 0x124c003801f064a 0x252057c4910016)) (q (w 0x2bc248800b0aba 0x76419d803a812b 0x103c249800b012e 0x3da01dc4910072) (w 0xec27d40978062 0x894041803b8926 0x37402d40838926 0x65c13e8bfa815f)))) (q (q (q (w 0x20c4048039019a 0x88c42d81a2818b 0x462e6807b0022 0x1dca03dc59b012d) (w 0x440c840979352 0x7c01c81d704fa 0xa4c0f28bfa8023 0x76413d81150676)) (q (w 0x124401c80830926 0x20744338094819b 0x2ac01c80830926 0x78201dc03b000e) (w 0x12c19d80c50b2e 0xec01e84910052 0x165c0ae40298926 0x3fc455820714c2))) (q (q (w 0xa449b827500ba 0xf40af80410b9a 0xd5422280f70076 0xe40a284930016) (w 0x20c5cc801f0922 0xc7c009818e8053 0x10422284b109b6 0x7dc00f803b02be)) (q (w 0x5ac5fe40418106 0x138419f801114c2 0x124c00580f70082 0xbec13e81f70076) (w 0x20c24880290526 0x1d82008c039081e 0x30142cb8c410356 0xec01e84910072))))) (q (q (q (q (w 0x1e415580cf0926 0xa4008813f0366 0xa7424880390016 0x124c27d840f003e) (w 0x2c066807a8017 0xec01e803901ee 0xec01e832b0926 0xd44389400b8926)) (q (w 0x7e0058ba68023 0x250a014c00b1569 0x2c2e740398016 0xa6014813e8077) (w 0x1f7a020c2df079d 0x64c0ff404b8ba6 0x45c262805d8322 0x1ee00581a10902))) (q (q (w 0x20e00581db071d 0x142025c04b0ed1 0x7d411e40958a56 0xae418b8a8f0a7a) (w 0x1ae436884d7056a 0x2ae15d86d50d9a 0x1e3c355817b00cd 0x194285853680cf)) (q (w 0x91410b896e80cb 0x122c029812b02f6 0x44c5f940c58016 0x206206ecc17019b) (w 0x1fb437c8481060a 0x3860058109020e 0x6843ec82631125 0x2c08388170b16)))) (q (q (q (w 0xf7406e8c1701c2 0x172414481e681bb 0x1aca070c5150cea 0xb641a183cf069e) (w 0x19d42e4899b0522 0x4fc3ce851501c2 0x134440a40e58016 0x3944408ba90096)) (q (w 0x17d42fc86650c22 0x1eec3eb80011352 0x20640058ba7027e 0x8cc03c82668097) (w 0x3de271813e81cb 0x18ac09581b516f1 0x26a45a085f30d66 0x1f943eb879d0466))) (q (q (w 0x4fc55a80a881ff 0x12c3dd800b01fe 0xf743f6881f1032 0xe0a025cc1701ba) (w 0x19d44cd8291055a 0x14ac28a809501c2 0x2560058001174e 0x162c44080810f69)) (q (w 0x38404a881881c3 0x2c5d3813f053a 0x1b4402986aa812b 0xf7404a881e81c3) (w 0x2ac1da8138812b 0x2de44068173036a 0x4fa055cc4d0466 0x18ac05580ff8316))))))) (q (q (q (q (q (q (w 0x13942fc85f31136 0x56403c80fe8157 0xaec07a40ab8156 0x38406784250146) (w 0x179c211841d067a 0xfb41a88361076e 0x1c4c38885f7079a 0x10240ac8c0b0c1a)) (q (w 0xdf4498878f0f7e 0x4ac37840a38016 0x944134817101eb 0x210c43a8069079a) (w 0xf4a07fc78f0bea 0x196403080690126 0xe342f081cb0bde 0x193c002809d0612))) (q (q (w 0x34437881b50296 0x91425482bb00fe 0x55c06780e1018a 0x28c03a807701fe) (w 0x1ed41be89310d56 0x3134440870f0f1e 0xc4400084090b16 0xf7404a800b0526)) (q (w 0x305c02580950156 0x311c40f881901ba 0x266c1a140058096 0xdd2025c00b0a2a) (w 0x2c4cd804b076a 0x220416381fe8097 0x17d4421804b0526 0x20640d0807902b2)))) (q (q (q (w 0x2c5d3813f0106 0x206423b81048097 0x2ea41198c3c80eb 0x108a03bc0a9027e) (w 0xb6c07583790022 0x5c4378848100f6 0x6840ac85f51086 0x2c14981ff04d2)) (q (w 0x1bc416c80668023 0x7fc13481710586 0x23cc09140678526 0x33c1418a430042) (w 0x19c31285db02ae 0x162c00880710d56 0x1d4149831100ee 0x6840258c4d0106))) (q (q (w 0x305c624800b1032 0x207c00280dd07ba 0x4628b8126800b 0x6a412f84a7057a) (w 0x86000852b0f3a 0xa1c11b823b0005 0x18ac0a789cd16f2 0x6bc2fa85f31086)) (q (w 0x44c16f82090ff6 0x33c22a820c8007 0xa7401087e50006 0x1416f87cb09ca) (w 0xf743b487bb0226 0x29c0dc40038016 0x53c16289cb139a 0x17d42f988430c56))))) (q (q (q (q (w 0x207a010c11305be 0x16cc3b481550006 0x44c4124003800a 0x440a5404b982e) (w 0x14ac0d4825f094e 0x462d98001071e 0x564033c7f316f1 0x441dd8079189a)) (q (w 0xc0258c1705be 0x206400583dd000a 0x6bc01089a88007 0x1eec05488a9027e) (w 0x220416f829d0f96 0x4ac12086aa8023 0x43c09886f10576 0x6a42968433094e))) (q (q (w 0x1aaa010c78f04be 0x14240fc872501ea 0x409f8021189a 0xb7c14e837d0102) (w 0x442c587b50f1e 0x1460b80cd1102 0x207c40c83dd0006 0x11f41c381be8007)) (q (w 0x224a008c6f90c7e 0x3ac008858b02ea 0x2ec14182e3060a 0x206400581070342) (w 0xc1ee85b30212 0x412008c005182e 0x9cc1498569140e 0x1a1c161826903fe)))) (q (q (q (w 0x3042010c1a11086 0x17d40ab80cf0016 0x68416f80830042 0xf7460b80111032) (w 0xe40f8003000a 0x2c0d088e10619 0x117c23c86e4800b 0x4600581070212)) (q (w 0x2062001c00311d9 0xe001804b8012 0x6e42c81870035 0x6c3ff864b16ad) (w 0x3943b2407580f2 0x9c0be83bc80ef 0x6b420b82aa804f 0x1ee1de80c105d6))) (q (q (w 0x289203fc09f0779 0x210c5f5814f0476 0x6bc05a85f50396 0xb7c14e87fb0412) (w 0x20e28a83008103 0x17fa049c435088d 0x2c0d0828f03f6 0xcc1a88318812b)) (q (w 0xde406780eb04ae 0x684231828311c6 0xe442d440338016 0x741fb848e813b) (w 0x92420f84ab0c6e 0x2c20485f1019e 0x11bc2a78242803b 0xa5c076409f9306)))))) (q (q (q (q (q (w 0x28e0058421083a 0x6ea053c2a50c99 0x10cc06a40a98302 0x24023401d803a) (w 0x1c33740478116 0x21d406d84148117 0x3ec2fa83bd033e 0x1409640ab903e)) (q (w 0x1606780b1015e 0x2ad409f80ab1351 0x1b8427d800b000e 0x1407880310e86) (w 0x22c00380cf087e 0x10fc078805a800b 0xffc1e240ab800e 0x8842fa82e708de))) (q (q (w 0x12a43fd84150dc2 0xef401881fd0002 0x36427d80fb16ca 0x14055843f103e) (w 0x11c005808b000e 0x3c40184005800e 0x3ec017408b800e 0x1852017c00709f6)) (q (w 0x1d2c3a181c101f6 0x1c01780af81e2 0x14055808b03d6 0xbe00380470016) (w 0xbc0af8183015d 0x1c055808b03d6 0x1172002c00b000a 0x4243c486e708f2)))) (q (q (q (w 0xcdc19c81070226 0xf7c069402f8016 0x2c04e408b8016 0x8d4039837e813b) (w 0x2c2544073831a 0x2be00584aa8157 0x18da05ac00b1051 0x2c18740bb8016)) (q (w 0x33600589a68183 0x24f2068c00b0641 0x2c54340d38016 0x36e005839081b3) (w 0x29f206ec00b048d 0x2c59040eb8016 0x3d6005839281db 0xbca07fc00b0519))) (q (q (w 0x2c04c41038016 0x41600583e88133 0x292087c00b0ac9 0x2c30a40a58016) (w 0x48e00583e4822f 0xfa093c00b06e5 0x2c0a4403f8016 0x4e6005840a8263)) (q (w 0x62207cc00b01f1 0x2c110413d8016 0x51600581cc8287 0x2ca044c00b0111) (w 0x2c05b40b38016 0x2e00581c2816f 0x4fa0a4c1ad027d 0x77c09f414b8362))))) (q (q (q (q (w 0x54610d813e829f 0x99201ac035027d 0x29ac09f41578416 0x586589813e82bb) (w 0x4fa0b1c20b0e55 0x2f409f401f803e 0x59e1f3813e817b 0x4fa016c20b0059)) (q (w 0x75409f41698456 0x5ce1f1813e82d7 0xf203dc07b027d 0x153404f403d8012) (w 0x4fe1e486aa813f 0x9e01380950001 0x20a0bac17b0279 0x10e4045408386ce))) (q (q (w 0x1ad4056892a8117 0x2541d240ad982a 0x60e002800282fb 0x140f680a10ee5) (w 0x61e5eb803a8143 0x43e218810f0b5d 0x1aaa0c4c68f15fd 0x30c097418b8256)) (q (w 0x1941af81c500c2 0x178c26a84e10aa6 0x6542eb85af0586 0x17b442186651136) (w 0x17e40e582b3056e 0x1ac0d789870bea 0x4ac44988850de2 0x1ddc1518431010e)))) (q (q (q (w 0x1efc3878761000a 0x226c1b185ae80c3 0x184355824b0bf2 0x1ddc30d87d1008a) (w 0x43c06781890b22 0x140b6801900be 0x2d2407b843102e6 0x7e40c5401987ba)) (q (w 0x19604f82df0de2 0xdf403089350d55 0x17c02280290fa2 0x33c07480e70c36) (w 0x16443da8803021e 0x5cc00280f70032 0x1b1a00cc3dd1692 0x4f4222802f11ce))) (q (q (w 0x3142017c17b0166 0x1e3c096802f0202 0x641eb402f8ec2 0x36c0a640199836) (w 0x11621881a10616 0x7c2030c4450779 0x640588183008a 0x3bc0a582a680d7)) (q (w 0x210c0b8830904d2 0x176c4498c43110a 0xbc0ba81010bea 0x3c43a487610eee) (w 0x13c2017c0050006 0x11e41d4830105b2 0xe5c2ec86f10fb2 0x1aac11f80710772)))))))) (q (q (q (q (q (q (q (w 0xd43e882e1005e 0xc01d80450052 0x1ac3a487770ec2 0x6405880f1000a) (w 0xc0228a62805f 0x6400280b1005e 0xfcc0008110805f 0x1ae34c84fb008b)) (q (w 0x7f437082dd03f2 0x1cfc3a680310006 0x3c4002873b0e72 0x28204fc02f0032) (w 0x1434e877900e2 0x8fc03886428143 0x1c63ae869b0ec6 0xdf432c802b0101))) (q (q (w 0x1a9c356811300d2 0x18aa015c2df0d4a 0xac11f89cd0112 0x50c1e680a100e2) (w 0x1ec47e808f015a 0x10c400082a3008a 0x6401482930192 0x1062015c09f005e)) (q (w 0xac0f84069860e 0x16d408b40718306 0x1ee43cb8431008a 0x1c43ed80bf14c6) (w 0xbc00c81830052 0xa4c034815480e3 0x1d84001802b0052 0x1401780710fa6)))) (q (q (q (w 0x2d41ae40038032 0x4c00b818e8033 0x164402d400d801a 0x1aa009c0f10e92) (w 0x1644009881f00e6 0xb745bc862b1002 0x1d3401887490dc2 0x1439d87390e7e)) (q (w 0x20d2009c00301e2 0x8cc1da801b0cf2 0x4dc21888fd00f2 0x306c1eb87770f7e) (w 0xc00283dd0b22 0x17d40468956802f 0x23f40ac811b08ca 0x443c0824d0ad2))) (q (q (w 0x874019809d0286 0x10c40d08327012a 0x1e43bb8597025a 0x460c180050eaa) (w 0x1d8434d83b900ed 0x5200dc0030eca 0xea45cc812d05b2 0x11e4002828f012a)) (q (w 0x23f200ac18302ea 0x10c40d0802b8286 0x18ac2088a0e805f 0x165c16f89cd0092) (w 0xcc00a87d88067 0x298c2cb86ab0772 0x1e400d802f025a 0x1423c81750d02))))) (q (q (q (q (w 0x4c00b80110306 0x2b4c18c402f8006 0xed4096809b0862 0x1d943b080e50b2e) (w 0x4c00b80110306 0x33c17240338006 0x10c404a821d011a 0x19c6284049800a)) (q (w 0x4b4621859705ba 0x1f9a02dc1830092 0x2fbc04a85f50042 0x50437a8a6314ae) (w 0x5c001800500f2 0x86019802f0306 0x12402d8101038d 0x440c180050042))) (q (q (w 0xbc0018013002e 0x25c3aa40118066 0x1cc34e4013800a 0x17e40968611008a) (w 0x1ddc00985910b2e 0x4400180050ef6 0xdac09140138306 0x1ca42d780c101b6)) (q (w 0x200c21880650fb2 0x306c1eb87610f6a 0x11409640178b22 0x443b0801b0b2e) (w 0x13aa00dc0130306 0x8cc07082dd01ae 0x298c0aa8c430b2e 0x21c0228175025a)))) (q (q (q (w 0x4c00b801b0006 0x1f62010c0110306 0x99c40186ab0082 0x10c4000808f077a) (w 0x60c00980170036 0x1e400286810022 0xf3a017c0030042 0x122c35585c705b2)) (q (w 0x5542cb8113051e 0xce0c1812d180a 0x1f4c3f382df00e9 0x23c01783bd0f8a) (w 0x5c00d84310002 0x1a0400881830026 0xbe00280030042 0x840178033038d))) (q (q (w 0xc00280170036 0x3400981830022 0xb641d4808c8007 0x12c0014011800a) (w 0x5e2c9803c8027 0x2e6407f84030261 0x1409e828b088a 0x6e001801302be)) (q (w 0x2a9c58a80bb028d 0xa840658103088a 0xc009815f000a 0x2e5c01e40138036) (w 0x7c001c0130006 0x39c01682aa8027 0x275452f812d0037 0xc07880050e76)))))) (q (q (q (q (q (w 0x13ec0bf80428043 0x4241e786990b22 0x1ce43a486e105ba 0xb6001803f01e2) (w 0x165c09b80a701b9 0x6c096800f07ae 0x8401689d505ee 0xc0c18013088a)) (q (w 0x594223809a8037 0x86218800307aa 0x10c401081370055 0x4fa010c0050eee) (w 0x24c3ec809b14b2 0x1f44315852b00a2 0x200c4d481170be6 0x1ddc3b080210f6a))) (q (q (w 0x14178859100f2 0x16ba010c4310006 0x10c4010825f04b2 0x8600980030306) (w 0x2964603402b87ae 0x60c0ba80150d56 0x17cc31587610056 0x165c3bb86d10bba)) (q (w 0x84096801b0026 0xd4c0b74015800a 0x7240e780ab0fa2 0x440c286770792) (w 0x8e409b80151886 0x1ddc01580030306 0x165c3688761000a 0x6c010812d0026)))) (q (q (q (w 0x20c149807e8023 0x840158011001e 0x5c007c1830006 0x440a281d08023) (w 0x140c1800f02be 0xafc001c00d0006 0xbd40b083b0800b 0xa007c00300fa)) (q (w 0xbbc001401184de 0x560f280028027 0xa00bc1210005 0xb3c001401b823e) (w 0xae16580028043 0xa016c2d10005 0xb4c001402f85aa 0xf616b80028067))) (q (q (w 0xa020c27b0005 0x53c0014037806e 0x14613c80028093 0xa02dc2c90005) (w 0xbe40014065859a 0x1a6181800280cf 0xa035c0cd0005 0x9dc001407182ae)) (q (w 0x1d6086800280e7 0xa03bc34d0005 0x94c001407b935e 0x1fe076800280fb) (w 0xa040c36f0005 0x2cf40014083870a 0x2265288002810f 0xa046c3eb0005))))) (q (q (q (q (w 0xfc4001408f86da 0x25e2008002812b 0xa04ec3690005 0x109c001409f824e) (w 0x21604280028143 0xa002c00500d9 0x13c001406d82ce 0x8e0118002809f)) (q (w 0xa053c2810005 0x1340014025804a 0x2b60ad8002809b 0xa048c0910005) (w 0x76400140b183d2 0x2d60f780028167 0xa05dc3fd0005 0x5ac00140bf82d2))) (q (q (w 0x3260ce80028187 0xa066c29b0005 0x45400140d784fe 0x2de05b800281bb) (w 0xa02bc0570005 0x5240274003850a 0x39613883d681c3 0x8040a580250239)) (q (w 0xdc0074025832e 0x334061400f80f6 0x16c1cd407b806e 0x4e0098928819b) (w 0x1b843a982ed0639 0x78a074c73b0062 0x3c602d80ed9362 0x16da016c0ed0059)))) (q (q (q (w 0x2d94284837d11a2 0x3f41ad8719082a 0x16c12881e30ad2 0xdc17e816105b2) (w 0xa400f80b10392 0x95202dc03b006a 0x362058c1a10cce 0x13ec07d85ad0532)) (q (w 0x2c02d8073007a 0x207c5a4801f001e 0x2da4218821c801f 0x3f406c405b819e) (w 0x7c00584fb01f6 0x207c01d80350172 0x28a039cb49001e 0x4e45648aeb0032))) (q (q (w 0x13ec07d800111fa 0x2d2400f800b00e6 0x50a007c81f001e 0x24ba00cc0d10246) (w 0x10c40a1801907f2 0x16bc1b580c08033 0x10c400c809b068e 0x1ce05884fa8033)) (q (w 0x1dda04dc81f1692 0x3542cc88330276 0x25416c803102ee 0x50c49782990066) (w 0x15c02280af11fa 0xa942d640338002 0x3c01984fa812b 0xec01a8077003e))))))) (q (q (q (q (q (q (w 0x207c5a4809b077a 0xdf44988832801f 0x13ec38c8b65008a 0x3ec007810706b6) (w 0x7c01d868f0136 0x32a007c81f1692 0x3a019c28b02ea 0x334020400f808e)) (q (w 0x2f440c40118022 0x4404382fd0292 0x12401b8029001e 0x28418980f08023) (w 0xa4c00783dd0082 0x25a008c0110052 0x46007801107ba 0x1ec17e80e5016d))) (q (q (w 0xd600780e1006e 0x41402a83c70239 0x134100810f01f2 0xf4028802300fa) (w 0x8e04b80e1005e 0xf5a028c3c7009d 0xd404b80230032 0x7c014800f0022)) (q (w 0x34c0ae84488023 0x149429383450696 0x3c00d8b010186 0x19401080370052) (w 0x54405e40238022 0x8c1ee80b30076 0x1240148293001e 0x7ca010c0110042)))) (q (q (q (w 0x841ee808f0172 0x1240148293001e 0x1cc2010c01f0022 0x2e405f88190a4e) (w 0xa4c1ee804101ba 0xa400780210022 0x104189802c8047 0xa4c007802307ba)) (q (w 0xd4010c0210052 0x13421e843a8047 0x6c00b861a805b 0xf5c2c885270032) (w 0x6e0108011001e 0x3aa012c0250101 0x10c457a8045030a 0xc54012806d0166))) (q (q (w 0xd5c18980dd0172 0x1c00d808100ee 0x8400880290526 0x142008c023001e) (w 0x104070807d009a 0x7c008800f0042 0x1d0c3c986e0801f 0x217c00283a68023)) (q (w 0x541d140058e82 0x814526401b870e 0x5c00a801b005e 0x137c4ad401780d6) (w 0x10c401685af009e 0x32407a892e8037 0x6c00c8017168e 0x5e5a483dd014a))))) (q (q (q (q (w 0x6615a82e90635 0x3c0c3801707ad 0x6e0c3800e802f 0x24c21883810075) (w 0x5e1ee801707ae 0x7e00b802709f5 0x9c06b80ef0119 0x7c00b80bb016e)) (q (w 0x28a010c81f003f 0x312011c0ab1056 0x74406580ad024a 0x1e40794025802e) (w 0xa6119808d0006 0x232016c017001e 0x5c0078ac7019e 0xa400f88ec805f))) (q (q (w 0xe4012800f00ae 0x206400f8021002e 0x23ec370401f803e 0x93a010c7530062) (w 0x89c295825f04b2 0x3c30787fd06b6 0x22543154025802e 0x845b283cd0dc2)) (q (w 0x8bc02d819f0062 0x3ec1f98025019e 0x1e440f841509f6 0x299400f8017001e) (w 0x1b841e68aee8043 0x2d94018856901b6 0x2c415785ad0b5e 0x105427d83ef01f6)))) (q (q (q (w 0x841588017003e 0x372010c04714ca 0x69418a82150392 0x20c001819b0332) (w 0xe007801700e2 0x1e401785f90c22 0x8400f8025801e 0x32c09e8818803f)) (q (w 0x7c0af800903a2 0x27c34b4009802e 0x207a00fc283026a 0x3c14f805702fa) (w 0x641144021802e 0x18ac09987510caa 0x302c2f983610862 0x28e43888713022e))) (q (q (w 0x1d0c370837d0216 0x1d143a580590062 0x5c03c80210dfe 0x660048a65001e) (w 0x2dfc419812b0405 0x8bc15785990232 0xc40084021801e 0x843a5875300b2)) (q (w 0x299400b800f00f2 0x13ec004805f0032 0x105c0464011808e 0x7fc189812904be) (w 0xec05b8a7b00ce 0x61c00cc0170082 0x860048011001e 0x6c53d80750005)))))) (q (q (q (q (q (w 0xcc01785f90c22 0x3c03c80090076 0x8440c80170022 0x2600b80728007) (w 0x207a008c0170755 0x5c05a8007004e 0x2fe45eb401b8006 0xc01d8007001e)) (q (w 0x13dc048401b8036 0x54c06c8aeb00c6 0xc003821d06ca 0x262010c0170342) (w 0x69c238402787fe 0x1a6200ec01d0b0a 0x135400e8749031a 0x2b2401e81c90b5e))) (q (q (w 0x11409c802300f2 0x10c401080270002 0x2bdc007801b000e 0x5c001803900ae) (w 0x13ec0018007103e 0x307a000c003000e 0xac044832304b6 0x214003801f03fe)) (q (w 0xec5eb80110076 0xa4c00780170006 0x4001800709f6 0x11c0018007103e) (w 0xef2000c003000e 0x1fc02e4003802e 0x41e881a10116 0x15a00dc4fb002e)))) (q (q (q (w 0x440078017053e 0x42228003000a 0x3aa008ca650036 0xf3c34c817f012a) (w 0xc4370810b05da 0x299400887430ea6 0x3c222801b0006 0xe40f8001002e)) (q (w 0xb64067863903b9 0x6940408069009e 0x18440bc82130392 0x1e401785f91136) (w 0x460078681002e 0x6e000801700c1 0xe400080530021 0xe00180250006))) (q (q (w 0x38c0534011808e 0xaa4000801701be 0x5c02080dd002a 0x5c00181d10022) (w 0x4600d881e8007 0x5c0bf80430009 0x408080010022 0x18ac2f98c5a800b)) (q (w 0x203c01880e90dc2 0x20cc5b2806f0462 0x440028a650012 0x16023881f001e) (w 0xec071816317ad 0x3c154804f03ee 0x2600b80410002 0x245f0802d16c5))))) (q (q (w 0x232007c0050006 0x14000800f01ce 0x6440c400f802e 0xc0028009001e) (w 0xc00280090096 0x16063881c8007 0x1c00b80a90016 0x2600080030302)) (q (w 0xfc135821f0139 0x400180130302 0x60400240098012 0x4004800b000e) (w 0x680170006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h39 h59 h79 h92 h95 h112 h115 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1113 82),(R u98 Z2158 98),Z3489⟩,⟨(R (R Z350 u79 79) u103 103),Z1282,Z2365,Z3866⟩,⟨(R Z614 u92 92),Z1538,(R Z2750 u125 125),Z3984⟩,⟨(R u112 Z822 112),Z1886,Z3013,Z4078⟩⟩,⟨⟨(R u65 Z118 65),(R Z1179 u95 95),(R Z2221 u123 123),Z3591⟩,⟨(R u1 Z414 1),(R u59 Z1351 59),(R u112 Z2472 112),Z3905⟩,⟨Z664,Z1646,Z2794,Z4019⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R u59 Z3075 59),Z4114⟩⟩,⟨⟨(R Z190 u66 66),Z1210,(R u112 Z2266 112),Z3670⟩,⟨Z460,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z713,(R u98 Z1731 98),Z2898,Z4039⟩,⟨(R u82 Z1008 82),Z2053,Z3222,(R Z4142 u115 115)⟩⟩,⟨⟨(R Z270 u2 2),Z1230,(R Z2326 u125 125),Z3763⟩,⟨Z542,Z1506,(R Z2696 u115 115),Z3944⟩,⟨(R u15 Z778 15),(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),(R Z4059 u115 115)⟩,⟨Z1064,Z2106,Z3375,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1126,Z2170,Z3500⟩,⟨Z377,(R u18 Z1293 18),(R u112 Z2370 112),Z3875⟩,⟨(R u15 Z621 15),Z1542,Z2755,Z3995⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u103 103),(R u63 (R u59 Z3019 59) 63),Z4084⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R u112 Z2250 112),Z3613⟩,⟨(R u1 Z426 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R u112 Z2482 112) u128 128),Z3911⟩,⟨(R Z668 u79 79),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2805,Z4024⟩,⟨Z936,(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),Z4119⟩⟩,⟨⟨(R u1 Z211 1),Z1214,Z2273,Z3686⟩,⟨Z498,Z1478,(R u59 Z2596 59),Z3929⟩,⟨Z718,(R u98 Z1737 98),(R Z2911 u128 128),(R Z4044 u115 115)⟩,⟨Z1023,(R u112 Z2057 112),(R (R Z3227 u125 125) u128 128),Z4148⟩⟩,⟨⟨Z288,Z1235,Z2336,Z3808⟩,⟨Z554,Z1512,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R u15 Z783 15),(R u98 Z1827 98),Z2965,Z4063⟩,⟨Z1072,Z2114,Z3439,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1153 u31 31) u55 55),(R u59 Z2190 59),Z3540⟩,⟨Z391,(R u82 Z1319 82),(R u127 (R u112 Z2411 112) 127),Z3895⟩,⟨(R u15 Z633 15),Z1548,Z2778,(R Z4006 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),(R u63 (R u59 Z3029 59) 63),Z4093⟩⟩,⟨⟨Z141,Z1190,(R u112 Z2255 112),Z3618⟩,⟨(R u65 Z441 65),Z1401,(R (R u112 Z2487 112) u128 128),Z3915⟩,⟨Z693,(R u34 (R u1 Z1668 1) 34),(R (R Z2855 u103 103) u115 115),Z4030⟩,⟨Z960,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3123 u92 92) u128 128),Z4123⟩⟩,⟨⟨(R u65 Z231 65),Z1218,(R (R Z2300 u47 47) u61 61),Z3719⟩,⟨(R u15 Z513 15),(R (R Z1495 u95 95) u125 125),(R u59 Z2609 59),(R Z3934 u115 115)⟩,⟨Z722,Z1746,Z2922,Z4048⟩,⟨Z1046,Z2077,Z3317,(R Z4153 u115 115)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1264,(R Z2351 u48 48),Z3826⟩,⟨(R Z561 u79 79),Z1528,Z2729,(R Z3955 u115 115)⟩,⟨Z791,(R u98 Z1838 98),Z2989,Z4068⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3458,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1162,Z2203,Z3555⟩,⟨Z402,(R u82 Z1334 82),(R u112 Z2463 112),Z3901⟩,⟨Z652,(R (R Z1628 u31 31) u64 64),Z2783,Z4013⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u63 (R u59 Z3036 59) 63),Z4098⟩⟩,⟨⟨Z174,Z1198,Z2259,Z3635⟩,⟨(R u65 Z449 65),Z1412,(R Z2538 u115 115),Z3920⟩,⟨Z702,(R u98 (R u65 Z1694 65) 98),(R (R Z2881 u55 55) u64 64),Z4034⟩,⟨(R u18 Z981 18),(R u39 Z2021 39),(R (R Z3200 u61 61) u64 64),Z4129⟩⟩,⟨⟨(R u65 Z238 65),Z1225,Z2313,Z3739⟩,⟨(R u15 Z525 15),Z1500,Z2654,Z3938⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1781,Z2947,Z4052⟩,⟨Z1057,Z2094,Z3335,(R Z4157 u115 115)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1273,(R u112 Z2359 112),Z3832⟩,⟨Z595,Z1533,Z2739,Z3959⟩,⟨Z817,Z1852,Z2997,Z4074⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3464,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1115 82),(R u98 Z2160 98),Z3491⟩,⟨(R (R Z351 u79 79) u103 103),Z1286,(R u112 Z2367 112),Z3868⟩,⟨(R Z616 u92 92),Z1539,(R Z2751 u125 125),Z3986⟩,⟨(R u112 Z823 112),Z1887,Z3015,Z4081⟩⟩,⟨⟨(R u65 Z125 65),(R Z1180 u95 95),(R Z2222 u123 123),Z3594⟩,⟨(R u1 Z415 1),(R u59 Z1361 59),(R u112 Z2474 112),Z3907⟩,⟨(R Z665 u79 79),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2799,Z4020⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1944 98),(R u59 Z3079 59),Z4116⟩⟩,⟨⟨(R Z191 u66 66),Z1211,(R u112 Z2267 112),Z3680⟩,⟨Z472,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3925⟩,⟨Z715,(R u98 Z1732 98),(R Z2906 u128 128),Z4040⟩,⟨(R u82 Z1009 82),(R u112 Z2054 112),(R (R Z3224 u125 125) u128 128),Z4144⟩⟩,⟨⟨Z275,Z1231,(R Z2328 u125 125),Z3801⟩,⟨Z546,Z1507,(R Z2697 u115 115),Z3945⟩,⟨(R u15 Z779 15),(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨Z1065,Z2109,Z3378,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1129,(R u59 Z2180 59),Z3521⟩,⟨Z378,(R u18 Z1297 18),(R u112 Z2371 112),Z3877⟩,⟨(R u15 Z622 15),Z1545,Z2756,Z3996⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1901 u103 103),(R u63 (R u59 Z3023 59) 63),Z4090⟩⟩,⟨⟨(R u65 Z129 65),Z1185,Z2252,Z3614⟩,⟨(R u65 Z434 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R u112 Z2484 112) u128 128),(R Z3912 u115 115)⟩,⟨(R Z670 u79 79),Z1659,(R u127 Z2834 127),Z4027⟩,⟨Z941,Z1955,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4120⟩⟩,⟨⟨(R u1 Z213 1),Z1215,Z2276,Z3688⟩,⟨(R Z509 u66 66),Z1479,(R u59 Z2602 59),Z3930⟩,⟨Z719,(R u98 Z1739 98),Z2912,Z4045⟩,⟨Z1032,(R Z2060 u103 103),(R Z3229 u128 128),Z4149⟩⟩,⟨⟨(R Z299 u66 66),Z1241,Z2337,Z3809⟩,⟨Z558,Z1513,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R u15 Z785 15),(R u98 Z1828 98),Z2966,Z4064⟩,⟨Z1074,Z2115,Z3451,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1154 u31 31) u55 55),(R Z2192 u47 47),Z3542⟩,⟨Z392,(R u82 Z1322 82),(R u127 (R u112 Z2414 112) 127),Z3896⟩,⟨(R u15 Z634 15),Z1551,Z2779,Z4008⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),(R u63 (R u59 Z3030 59) 63),Z4094⟩⟩,⟨⟨Z146,Z1191,(R u112 Z2256 112),Z3619⟩,⟨(R u65 Z443 65),Z1406,Z2488,Z3916⟩,⟨Z694,(R u34 (R u1 Z1669 1) 34),Z2859,Z4031⟩,⟨(R Z966 u115 115),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3177,Z4126⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨(R u15 Z517 15),(R (R Z1496 u95 95) u125 125),(R u59 Z2614 59),Z3935⟩,⟨Z723,(R u39 Z1751 39),(R u59 Z2927 59),Z4049⟩,⟨Z1051,Z2088,Z3321,(R Z4154 u115 115)⟩⟩,⟨⟨(R u39 Z310 39),Z1265,(R u112 Z2356 112),Z3827⟩,⟨Z568,Z1529,Z2730,Z3956⟩,⟨Z814,(R u98 Z1839 98),Z2992,Z4069⟩,⟨(R u18 Z1087 18),(R u34 Z2137 34),Z3460,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1168,Z2209,Z3561⟩,⟨Z403,(R Z1337 u92 92),(R u112 Z2466 112),Z3902⟩,⟨Z653,(R (R Z1629 u31 31) u64 64),Z2787,Z4014⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u63 (R u59 Z3037 59) 63),Z4099⟩⟩,⟨⟨Z176,Z1200,(R u112 Z2261 112),Z3639⟩,⟨(R u65 Z450 65),Z1413,(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z706,(R u98 (R u65 Z1695 65) 98),(R (R Z2883 u55 55) u64 64),Z4035⟩,⟨(R u82 Z997 82),Z2027,(R (R Z3201 u61 61) u64 64),Z4131⟩⟩,⟨⟨(R u65 Z239 65),Z1226,(R Z2323 u125 125),Z3741⟩,⟨(R u15 Z530 15),Z1501,Z2690,Z3939⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z1793 u103 103) u115 115),Z2948,Z4054⟩,⟨Z1058,Z2096,Z3337,Z4158⟩⟩,⟨⟨Z329,Z1274,Z2361,Z3849⟩,⟨Z600,Z1534,Z2742,Z3960⟩,⟨(R u112 Z818 112),(R u39 Z1854 39),Z3003,Z4075⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3465,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1120 82),(R u98 Z2161 98),Z3495⟩,⟨(R (R Z352 u79 79) u103 103),Z1288,(R u112 Z2368 112),Z3873⟩,⟨(R Z617 u92 92),Z1540,(R Z2752 u125 125),Z3988⟩,⟨(R Z824 u79 79),Z1888,Z3016,Z4082⟩⟩,⟨⟨(R u65 Z126 65),(R Z1181 u95 95),Z2223,Z3595⟩,⟨(R u1 Z417 1),Z1381,(R u112 Z2476 112),Z3908⟩,⟨(R Z666 u79 79),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2802,Z4021⟩,⟨Z917,(R u98 Z1948 98),(R u59 Z3080 59),Z4117⟩⟩,⟨⟨Z194,Z1212,(R u112 Z2268 112),Z3682⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3926⟩,⟨Z716,(R u98 Z1735 98),(R Z2909 u128 128),Z4042⟩,⟨(R u82 Z1012 82),(R u112 Z2055 112),(R (R Z3225 u125 125) u128 128),Z4145⟩⟩,⟨⟨Z282,Z1232,Z2329,Z3803⟩,⟨Z547,Z1509,Z2700,Z3946⟩,⟨(R u15 Z780 15),Z1824,(R Z2962 u123 123),Z4061⟩,⟨Z1069,Z2111,Z3395,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1132,(R u59 Z2184 59),Z3536⟩,⟨Z380,(R u18 Z1299 18),Z2374,Z3879⟩,⟨Z625,Z1546,Z2767,Z3998⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,(R u63 (R u59 Z3024 59) 63),(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1187,Z2253,Z3615⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),(R (R u112 Z2485 112) u128 128),Z3913⟩,⟨Z688,(R u34 (R u1 Z1663 1) 34),(R u127 Z2841 127),(R Z4028 u115 115)⟩,⟨Z948,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4121⟩⟩,⟨⟨(R u65 Z225 65),Z1216,(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨(R Z510 u66 66),Z1481,(R u59 Z2603 59),Z3932⟩,⟨Z720,(R u98 Z1740 98),(R u59 Z2915 59),Z4046⟩,⟨Z1037,Z2064,(R u127 Z3260 127),Z4150⟩⟩,⟨⟨Z300,Z1259,Z2338,Z3813⟩,⟨(R Z559 u79 79),Z1516,(R (R Z2726 u55 55) u61 61),Z3953⟩,⟨Z788,(R u98 Z1836 98),Z2977,Z4065⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3452,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1155 u31 31) u55 55),Z2197,Z3543⟩,⟨Z398,(R u82 Z1323 82),(R u127 Z2420 127),Z3899⟩,⟨Z650,Z1552,Z2781,Z4010⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u63 (R u59 Z3031 59) 63),Z4095⟩⟩,⟨⟨Z159,Z1192,Z2257,Z3620⟩,⟨(R u65 Z446 65),Z1407,Z2499,Z3917⟩,⟨Z695,(R u98 (R u65 Z1689 65) 98),Z2875,Z4032⟩,⟨(R u18 Z971 18),Z2011,(R (R Z3198 u61 61) u64 64),(R Z4127 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),Z1223,Z2309,Z3735⟩,⟨(R u15 Z518 15),(R (R Z1497 u95 95) u125 125),Z2647,Z3936⟩,⟨(R (R u15 Z745 15) u31 31),(R u39 Z1763 39),(R u59 Z2928 59),Z4050⟩,⟨Z1052,Z2091,Z3327,(R Z4155 u115 115)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1267,(R u112 Z2357 112),Z3829⟩,⟨Z588,Z1530,Z2736,Z3957⟩,⟨Z815,(R u98 Z1841 98),Z2994,Z4072⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3462,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1176 u95 95),(R Z2217 u123 123),Z3582⟩,⟨Z404,Z1341,(R u112 Z2468 112),Z3903⟩,⟨Z654,(R (R Z1630 u31 31) u64 64),Z2788,Z4017⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z3071,Z4100⟩⟩,⟨⟨Z184,Z1201,(R u112 Z2262 112),Z3641⟩,⟨(R u65 Z452 65),Z1418,(R u34 (R u18 Z2560 18) 34),Z3922⟩,⟨Z707,(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u55 55) u64 64),Z4036⟩,⟨(R u82 Z999 82),(R u112 Z2051 112),Z3220,Z4132⟩⟩,⟨⟨Z244,Z1227,Z2324,Z3745⟩,⟨(R u15 Z531 15),Z1503,Z2691,Z3942⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1795 u103 103) u115 115),Z2958,Z4055⟩,⟨Z1059,Z2102,Z3339,Z4159⟩⟩,⟨⟨Z332,Z1277,Z2362,Z3854⟩,⟨(R Z612 u92 92),Z1535,(R Z2747 u125 125),Z3982⟩,⟨(R u112 Z819 112),(R u39 Z1866 39),Z3004,Z4076⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),Z3467,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),(R u98 Z2163 98),Z3496⟩,⟨Z353,(R u18 Z1290 18),(R u112 Z2369 112),Z3874⟩,⟨Z618,Z1541,Z2753,Z3992⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,Z3017,Z4083⟩⟩,⟨⟨(R u65 Z127 65),Z1182,Z2232,Z3596⟩,⟨(R u1 Z420 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u112 Z2479 112),Z3910⟩,⟨(R Z667 u79 79),(R (R Z1656 u95 95) u128 128),Z2804,Z4023⟩,⟨Z935,(R u98 Z1949 98),Z3111,(R Z4118 u115 115)⟩⟩,⟨⟨(R u1 Z207 1),Z1213,Z2269,Z3684⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3927⟩,⟨Z717,(R u98 Z1736 98),(R Z2910 u128 128),Z4043⟩,⟨(R Z1021 u92 92),Z2056,(R (R Z3226 u125 125) u128 128),Z4146⟩⟩,⟨⟨Z287,Z1233,Z2335,Z3806⟩,⟨Z548,Z1510,(R (R Z2721 u55 55) u61 61),Z3948⟩,⟨(R u15 Z782 15),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z4062⟩,⟨Z1070,Z2112,Z3434,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1151 u31 31) u55 55),(R u59 Z2186 59),Z3538⟩,⟨Z382,(R u18 Z1303 18),Z2380,Z3881⟩,⟨Z628,Z1547,Z2768,(R Z4005 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),(R u63 (R u59 Z3025 59) 63),(R Z4092 u115 115)⟩⟩,⟨⟨Z139,Z1188,(R u112 Z2254 112),Z3617⟩,⟨(R u65 Z440 65),Z1400,(R (R u112 Z2486 112) u128 128),Z3914⟩,⟨Z692,(R u34 (R u1 Z1666 1) 34),(R u127 Z2847 127),Z4029⟩,⟨Z951,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z226 65),Z1217,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨Z512,Z1490,(R u59 Z2608 59),Z3933⟩,⟨Z721,(R u98 (R Z1745 u66 66) 98),(R u59 Z2916 59),Z4047⟩,⟨Z1038,Z2065,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4152⟩⟩,⟨⟨(R u15 Z308 15),Z1262,Z2339,Z3817⟩,⟨(R Z560 u79 79),Z1527,Z2727,Z3954⟩,⟨Z789,(R u98 Z1837 98),Z2978,Z4066⟩,⟨(R u18 Z1081 18),(R u34 Z2126 34),Z3456,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1156,Z2200,Z3553⟩,⟨Z401,(R u82 Z1332 82),(R u112 Z2462 112),Z3900⟩,⟨Z651,Z1617,Z2782,Z4012⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R u63 (R u59 Z3035 59) 63),Z4096⟩⟩,⟨⟨Z172,Z1197,Z2258,Z3632⟩,⟨(R u65 Z447 65),Z1411,(R Z2537 u115 115),Z3918⟩,⟨Z701,(R u98 (R u65 Z1692 65) 98),(R (R Z2880 u55 55) u64 64),Z4033⟩,⟨(R u18 Z972 18),(R u39 Z2014 39),(R (R Z3199 u61 61) u64 64),Z4128⟩⟩,⟨⟨(R u65 Z237 65),Z1224,Z2311,Z3738⟩,⟨(R u15 Z519 15),(R (R Z1499 u95 95) u125 125),Z2652,Z3937⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u39 Z1765 39),Z2946,Z4051⟩,⟨Z1053,Z2093,Z3328,(R Z4156 u115 115)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1268,(R u112 Z2358 112),Z3830⟩,⟨Z590,Z1532,Z2738,Z3958⟩,⟨(R u112 Z816 112),Z1850,Z2995,(R Z4073 u115 115)⟩,⟨(R u18 Z1095 18),(R u98 Z2148 98),Z3463,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1177 u95 95),(R Z2219 u123 123),Z3589⟩,⟨Z405,(R u59 Z1350 59),(R u112 Z2470 112),Z3904⟩,⟨Z663,(R (R Z1631 u31 31) u64 64),Z2793,Z4018⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),(R u59 Z3073 59),Z4101⟩⟩,⟨⟨Z185,Z1202,Z2265,Z3653⟩,⟨Z459,Z1447,(R u34 (R u18 Z2561 18) 34),Z3923⟩,⟨Z712,(R u98 Z1730 98),Z2891,Z4037⟩,⟨(R u82 Z1000 82),(R u112 Z2052 112),Z3221,(R Z4141 u115 115)⟩⟩,⟨⟨Z247,Z1228,(R Z2325 u125 125),Z3756⟩,⟨Z541,Z1504,Z2693,Z3943⟩,⟨Z777,Z1799,(R (R Z2959 u123 123) u125 125),Z4058⟩,⟨Z1063,Z2103,Z3341,Z4160⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1280,Z2363,Z3861⟩,⟨Z613,Z1536,(R Z2748 u125 125),Z3983⟩,⟨(R u112 Z821 112),Z1877,Z3007,Z4077⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3488,(R u82 Z1109 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
