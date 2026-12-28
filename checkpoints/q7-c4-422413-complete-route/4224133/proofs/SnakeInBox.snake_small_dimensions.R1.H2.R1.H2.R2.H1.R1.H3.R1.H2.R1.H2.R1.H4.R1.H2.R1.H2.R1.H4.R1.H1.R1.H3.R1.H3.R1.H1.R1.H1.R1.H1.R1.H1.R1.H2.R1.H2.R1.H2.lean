import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524526737) (lf 52233044189259) (lf 3162467)) (node (lf 1187857) (lf 102816283967642) (lf 106993846205060452603936802) (lf 10200989720)) (node (lf 14698111115) (lf 15638143177) (lf 62129722695729) (lf 128655343566906)) (node (lf 11879653543) (lf 114912858316945) (lf 3449251) (lf 11879653543))) (node (node (lf 13355835527) (lf 63225878454323) (lf 990912328639266970) (lf 3285391)) (node (lf 10134659219) (lf 2072765) (lf 1612345848116068390) (lf 1335350)) (node (lf 120956615032972) (lf 129207314800843) (lf 1666395090623021106) (lf 13825359950)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 3227941) (lf 90067113590792198824411146))) (node (node (lf 80396297311661228071944203) (lf 12685058227) (lf 139103322218715) (lf 3473785)) (node (lf 1237015) (lf 811075) (lf 1630362445917470762) (lf 11677384750)) (node (lf 417827) (lf 15906480331) (lf 1693423835615526968) (lf 835685)) (node (lf 7315234859) (lf 14832836821) (lf 3440955) (lf 7315234859))) (node (node (lf 43433863553039) (lf 11511025036863824265240) (lf 53332690051161) (lf 10939924496)) (node (lf 119309428007063) (lf 13490512007) (lf 68727060930605) (lf 14630469686)) (node (lf 1026919682631073954) (lf 114363102478534) (lf 210015311609918) (lf 138554572243056)) (node (lf 11142112670088899674126) (lf 6510288981) (lf 3244363) (lf 11142112670088899674126)))) (node (node (node (lf 1204363) (lf 16174686383) (lf 51133398212635) (lf 3408231)) (node (lf 97316511015053) (lf 1423171021246464044) (lf 860261) (lf 119856968712216)) (node (lf 12550627467) (lf 50033081294923) (lf 13577380161131920359472) (lf 13825065027)) (node (lf 11879653513) (lf 132506252353743) (lf 3326217) (lf 11879653513))) (node (node (lf 13745036271623) (lf 63225610002451) (lf 1810525) (lf 3457393)) (node (lf 12013723795) (lf 4228341807) (lf 62129454243913) (lf 14631067738)) (node (lf 10403111055) (lf 1053955576194228362) (lf 7852679221) (lf 14630568026)) (node (lf 129205167038635) (lf 14698586323) (lf 3359023) (lf 129205167038635))) (node (node (lf 11476787339) (lf 16443187381) (lf 16980353243) (lf 3375485)) (node (lf 10268893331) (lf 1876169) (lf 129758144512170) (lf 119858445107246)) (node (lf 1466531) (lf 15906611405) (lf 14020102025498824900700) (lf 16108003440)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 3547567) (lf 7315365933))) (node (node (lf 9731956871) (lf 1531963) (lf 53332287299617) (lf 113259361976336)) (node (lf 972878684850667668) (lf 5436416071) (lf 139104396091627) (lf 835638)) (node (lf 56628540153895) (lf 1712209) (lf 1056881) (lf 56628540153895)) (node (lf 96768768688294) (lf 53332287234073) (lf 3162451) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 11879653521) (lf 12765570287955625000986) (lf 3359083)) (node (lf 792713258540826760) (lf 16980091067) (lf 1908965) (lf 10201382936)) (node (lf 12684845205) (lf 50033081278475) (lf 132506990739632) (lf 933955)) (node (lf 15637749897) (lf 123709085556881) (lf 3375377) (lf 15637749897))) (node (node (lf 110511187435657) (lf 98968060313746) (lf 68725718605909) (lf 3391859)) (node (lf 7748434236364146507923) (lf 12617973936) (lf 7584161833) (lf 1876131)) (node (lf 1261710) (lf 6241755211) (lf 138554908639412) (lf 138553095848026)) (node (lf 129205167022219) (lf 1744981) (lf 3522863) (lf 129205167022219))) (node (node (lf 13624500363) (lf 11437260579666835947542) (lf 15101305037) (lf 3359103)) (node (lf 10268893319) (lf 125358554317000) (lf 129207784521898) (lf 11677777966)) (node (lf 1417379) (lf 44535523106831) (lf 139104127525053) (lf 15704342630)) (node (lf 12685025453) (lf 14564253847) (lf 3260741) (lf 12685025453))) (node (node (lf 113811198713999) (lf 11584834534455803985946) (lf 106390194929471083827036192) (lf 9664512016)) (node (lf 50031738707987) (lf 7047159881) (lf 139104127639725) (lf 16912449590)) (node (lf 92370185240710) (lf 53331750412305) (lf 3187075) (lf 92370185240710)) (node (lf 1450033) (lf 14564368537) (lf 3490139) (lf 1450033)))) (node (node (node (lf 4765048839) (lf 8855234388183685070992) (lf 121510733439131) (lf 3178861)) (node (lf 936845489248239752) (lf 1548469) (lf 57731273482279) (lf 138548666662936)) (node (lf 12684796045) (lf 99740291233316286277107722) (lf 64329148555347) (lf 15369617486)) (node (lf 32438747488267) (lf 8265082710607389065360) (lf 3375385) (lf 32438747488267))) (node (node (lf 2885804043) (lf 4094107701) (lf 12839366271999406669900) (lf 3375481)) (node (lf 14295408787) (lf 12617973936) (lf 128108407095464) (lf 16107462768)) (node (lf 158336117121040) (lf 7315529805) (lf 7852466233) (lf 128657893703776)) (node (lf 8633913991695749628042) (lf 7852499029) (lf 3473719) (lf 8633913991695749628042))) (node (node (lf 918828891648401546) (lf 31339772813337) (lf 6510338139) (lf 3473791)) (node (lf 84628054252200188107210772) (lf 12027628456416746422278) (lf 68726792478797) (lf 138550143057966)) (node (lf 1876137) (lf 12322848423038629232654) (lf 139104060407996) (lf 131957099724906)) (node (lf 15906349229) (lf 1728663) (lf 3211591) (lf 15906349229))) (node (node (lf 13892706439) (lf 846779546229620890) (lf 15101296848) (lf 138548129792016)) (node (lf 1532059) (lf 15638012103) (lf 9298226494919463764140) (lf 123157785346106)) (node (lf 3825606697) (lf 62127843385361) (lf 3293443) (lf 3825606697)) (node (lf 62125695688721) (lf 123709622493337) (lf 3408225) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 11879702697) (lf 52233044189211) (lf 3309923)) (node (lf 82209907429028706310520840) (lf 1548349) (lf 106994141352965631956762658) (lf 102264782405656)) (node (lf 14698373275) (lf 14564270217) (lf 13577380161132188991568) (lf 131953878499386)) (node (lf 12416524455) (lf 123709085573321) (lf 3482023) (lf 12416524455))) (node (node (lf 11208417415) (lf 63225475784723) (lf 120960977617050) (lf 3375473)) (node (lf 10403094675) (lf 16980091061) (lf 1612345298024710182) (lf 12482723875)) (node (lf 120958896783508) (lf 129206509461643) (lf 2007157) (lf 138552290541646)) (node (lf 102816082665643) (lf 63227623530515) (lf 3309861) (lf 102816082665643))) (node (node (lf 9597722763) (lf 16443154611) (lf 15101305051) (lf 3539321)) (node (lf 30238247673875) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 102266258800686)) (node (lf 811043) (lf 14832771277) (lf 2072701) (lf 1876070)) (node (lf 4094042157) (lf 16443449557) (lf 3522875) (lf 4094042157))) (node (node (lf 9961593089371192508422) (lf 12416622745) (lf 53332555800657) (lf 95667175669776)) (node (lf 119309428007061) (lf 13893165191) (lf 110016382146554406048989228) (lf 15033172022)) (node (lf 1368103) (lf 114363102478478) (lf 1056893) (lf 16912449650)) (node (lf 11142112670088899641358) (lf 53332287332377) (lf 3359055) (lf 11142112670088899641358)))) (node (node (node (lf 1335435) (lf 11879686289) (lf 52232909905995) (lf 3424615)) (node (lf 97316511015049) (lf 12685107381) (lf 893029) (lf 123155503644696)) (node (lf 14698111115) (lf 58829174317131) (lf 132507057856689) (lf 835651)) (node (lf 15637815465) (lf 123709085573265) (lf 3490059) (lf 15637815465))) (node (node (lf 9740205152083657170950) (lf 63225878437907) (lf 53332555817045) (lf 3482023)) (node (lf 14161207443) (lf 4228309039) (lf 7047274569) (lf 15033172003)) (node (lf 10335993998) (lf 1053962173263995018) (lf 8389566549) (lf 128657491050586)) (node (lf 102816082649227) (lf 14295916691) (lf 3408175) (lf 102816082649227))) (node (node (lf 13624270987) (lf 12685058197) (lf 139103322218709) (lf 3391869)) (node (lf 10268893331) (lf 1745101) (lf 1062978719843958954) (lf 123156980039726)) (node (lf 1859747) (lf 14832738445) (lf 14020102025498824900668) (lf 933989)) (node (lf 11879686315) (lf 1777875) (lf 3178821) (lf 11879686315))) (node (node (lf 113809185431687) (lf 32439015923739) (lf 106390194929471084095537232) (lf 119856431841296)) (node (lf 972878684850667656) (lf 5973286983) (lf 132507057873101) (lf 15704342582)) (node (lf 30239724199943) (lf 53331750412365) (lf 1056865) (lf 30239724199943)) (node (lf 96768768688270) (lf 6510288921) (lf 3277139) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 16174686377) (lf 12765570287955624935450) (lf 3391851)) (node (lf 936828446616682632) (lf 139100906021045) (lf 1941733) (lf 128653061865496)) (node (lf 14832328853) (lf 58829174300683) (lf 132506990543024) (lf 119860592590926)) (node (lf 1400875) (lf 132506252353737) (lf 3522833) (lf 1400875))) (node (node (lf 900812294115631238) (lf 1482805) (lf 68725718605901) (lf 3424627)) (node (lf 1243039680132456466) (lf 1540280) (lf 108807456308923179341512744) (lf 1335398)) (node (lf 1228942) (lf 7315497035) (lf 134705476960436) (lf 15033213024)) (node (lf 6862972516324592599178) (lf 6241820755) (lf 3359031) (lf 6862972516324592599178))) (node (node (lf 1207006484530069517) (lf 11437260579666835849238) (lf 16980386013) (lf 3383707)) (node (lf 1237139) (lf 1630279) (lf 1941613) (lf 128654538260526)) (node (lf 1482915) (lf 12322848423588720623686) (lf 139104597410012) (lf 16107044966)) (node (lf 11879686285) (lf 1777815) (lf 3293509) (lf 11879686285))) (node (node (lf 11745222795) (lf 11584834533905444192282) (lf 123709890961617) (lf 128652524994576)) (node (lf 50031738707979) (lf 7047028745) (lf 139104396091597) (lf 12482797626)) (node (lf 1384489) (lf 62127843434513) (lf 3195139) (lf 1384489)) (node (lf 26941189365777) (lf 15101272265) (lf 3244381) (lf 26941189365777)))) (node (node (node (lf 9597689991) (lf 1466419) (lf 121510733373595) (lf 3244397)) (node (lf 1204243) (lf 16980091061) (lf 57731273252903) (lf 11677319203)) (node (lf 14832607381) (lf 120410416455883) (lf 1666395641519816786) (lf 13825261646)) (node (lf 58827831894059) (lf 8855378520966094717072) (lf 3244321) (lf 58827831894059))) (node (node (lf 5033287691) (lf 7852204085) (lf 12839492372788973043788) (lf 3408249)) (node (lf 12147957909) (lf 581699) (lf 1925227) (lf 933923)) (node (lf 1335331) (lf 7315628109) (lf 1693423836420964440) (lf 131956428636256)) (node (lf 1417261) (lf 14564368595) (lf 3522871) (lf 1417261))) (node (node (lf 1171471) (lf 3825655861) (lf 6510338127) (lf 3506559)) (node (lf 84628054252200188107210760) (lf 12027736542807803314182) (lf 68726792478765) (lf 12482723894)) (node (lf 1482925) (lf 114912858300615) (lf 1056863) (lf 15704408170)) (node (lf 8707709976289488486540) (lf 1630359) (lf 3260743) (lf 8707709976289488486540))) (node (node (lf 113811198697607) (lf 103366643826858) (lf 15101264080) (lf 10200834072)) (node (lf 1794203) (lf 14564335817) (lf 9298240007367613317292) (lf 12483076154)) (node (lf 7046832169) (lf 62128917192721) (lf 3326211) (lf 7046832169)) (node (lf 62125695672337) (lf 123709622395033) (lf 3440993) (lf 62125695672337))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 51133398278219) (lf 3342691)) (node (lf 82209907429036952849072136) (lf 68723570860085) (lf 15302680738) (lf 10201096216)) (node (lf 12550627475) (lf 15638012041) (lf 13577380161132188991536) (lf 12483182650)) (node (lf 15637749927) (lf 132505178595529) (lf 3547567) (lf 15637749927))) (node (node (lf 13355901063) (lf 32439284424723) (lf 120960977551514) (lf 3408241)) (node (lf 12013707411) (lf 16980091053) (lf 1908841) (lf 12483584058)) (node (lf 120958896783500) (lf 129207314768011) (lf 8389566579) (lf 123159932829786)) (node (lf 96218878664843) (lf 63228026183699) (lf 3326245) (lf 96218878664843))) (node (node (lf 10403029131) (lf 12685090997) (lf 139103053766869) (lf 3187075)) (node (lf 30238247673863) (lf 1679561) (lf 1630361895557480490) (lf 11677491246)) (node (lf 1368227) (lf 15906513101) (lf 68727329366109) (lf 15704342629)) (node (lf 7315267629) (lf 16443482325) (lf 3244349) (lf 7315267629))) (node (node (lf 9731956875) (lf 12416524441) (lf 53332555800609) (lf 9664118800)) (node (lf 828746454143238280) (lf 113263121064070) (lf 110016824868412175078228012) (lf 827446)) (node (lf 30239724216359) (lf 114363102445710) (lf 8658067569) (lf 30239724216359)) (node (lf 11142112669538808283150) (lf 5973385241) (lf 3457359) (lf 11142112669538808283150)))) (node (node (node (lf 1335443) (lf 16174686381) (lf 50033349713947) (lf 3457383)) (node (lf 114908697059465) (lf 12685107373) (lf 958565) (lf 10201374744)) (node (lf 14698373275) (lf 58829040082955) (lf 132507057660081) (lf 15704342595)) (node (lf 12416524425) (lf 132505178595473) (lf 3326221) (lf 12416524425))) (node (node (lf 84122371432583) (lf 837768498751226002) (lf 53332555817037) (lf 3539313)) (node (lf 12013756563) (lf 12685090993) (lf 7047274537) (lf 15033720928)) (node (lf 10335993998) (lf 1679437) (lf 8389566517) (lf 131956025983066)) (node (lf 129205167055019) (lf 14698569875) (lf 3440943) (lf 129205167055019))) (node (node (lf 11476885643) (lf 16443220149) (lf 15101305045) (lf 3416479)) (node (lf 10268893319) (lf 1876173) (lf 129758144315562) (lf 11677769774)) (node (lf 10773348927599370633250) (lf 1695823) (lf 14020102025498824769596) (lf 1876082)) (node (lf 12684992683) (lf 14564352151) (lf 3195205) (lf 12684992683))) (node (node (lf 11745239183) (lf 11584834534455804051498) (lf 106390194929471084095537184) (lf 123154966773776)) (node (lf 972878684850651272) (lf 7047028807) (lf 132507057873069) (lf 16107044918)) (node (lf 56628540203047) (lf 53331750412361) (lf 8657969249) (lf 56628540203047)) (node (lf 96768768655502) (lf 5973286937) (lf 3391835) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 132503030800529) (lf 12765570287405265141786) (lf 3441003)) (node (lf 936845489248256140) (lf 139100906021037) (lf 2007269) (lf 131951596797976)) (node (lf 14832328845) (lf 58829979607051) (lf 132506722107568) (lf 123159127523406)) (node (lf 32438747504683) (lf 123709085524113) (lf 3277077) (lf 32438747504683))) (node (node (lf 900812294652502150) (lf 3825639475) (lf 68725987057749) (lf 3309941)) (node (lf 10268876947) (lf 1540272) (lf 132506789159081) (lf 15704342563)) (node (lf 10335993998) (lf 5167996941) (lf 7852597337) (lf 15369764960)) (node (lf 8633859947400709554314) (lf 7852433491) (lf 3408183) (lf 8633859947400709554314))) (node (node (lf 9731940491) (lf 11437260579116744491030) (lf 16980353237) (lf 3408255)) (node (lf 1237127) (lf 56630151028807) (lf 68727060930667) (lf 131953073193006)) (node (lf 1417385) (lf 12322848423588720623630) (lf 139104597409980) (lf 933990)) (node (lf 15906250925) (lf 1728711) (lf 3342661) (lf 15906250925))) (node (node (lf 13892706443) (lf 103916399648939) (lf 123709823844560) (lf 131951059927056)) (node (lf 1269907) (lf 14027399367) (lf 139104396091565) (lf 113262180548666)) (node (lf 3288670247) (lf 62128917192781) (lf 3219847) (lf 3288670247)) (node (lf 62125695688749) (lf 15101272217) (lf 3318163) (lf 62125695688749)))) (node (node (node (lf 10134610055) (lf 32439284441139) (lf 120410684874907) (lf 3309933)) (node (lf 3422773267) (lf 1548461) (lf 1612345848116297798) (lf 11678277678)) (node (lf 14832607373) (lf 129206509478091) (lf 1666395641519816754) (lf 128656685744206)) (node (lf 58827026554891) (lf 8855446076609772716176) (lf 3178789) (lf 58827026554891))) (node (node (lf 5033385995) (lf 7852236853) (lf 123709890978005) (lf 3424633)) (node (lf 14295441557) (lf 614467) (lf 59930565173291) (lf 1335410)) (node (lf 319523) (lf 14027432139) (lf 1693423836420964408) (lf 15033319520)) (node (lf 3288703019) (lf 14832804051) (lf 3211577) (lf 3288703019))) (node (node (lf 25839664226315) (lf 3825655849) (lf 6376087631) (lf 3539327)) (node (lf 84122774184073) (lf 13893181639) (lf 59930564993069) (lf 548918)) (node (lf 1876141) (lf 114912858300559) (lf 1056831) (lf 138554169589866)) (node (lf 1433647) (lf 118761350283414) (lf 3342663) (lf 1433647))) (node (node (lf 13892968591) (lf 103366643826842) (lf 1859683) (lf 10939990040)) (node (lf 12550627475) (lf 15638077641) (lf 1974385) (lf 15369453626)) (node (lf 7046897705) (lf 123709085573325) (lf 3350935) (lf 7046897705)) (node (lf 62125695639569) (lf 1794139) (lf 3490145) (lf 62125695639569))))) (node (node (node (node (lf 1335431) (lf 11879702673) (lf 51133398278171) (lf 3359079)) (node (lf 79724190736521) (lf 68723570860077) (lf 827491) (lf 113259898847256)) (node (lf 14698111123) (lf 1663051) (lf 13577380161132188794928) (lf 138550948364346)) (node (lf 12416589993) (lf 114912858284177) (lf 3383707) (lf 12416589993))) (node (node (lf 13356032135) (lf 63225878470707) (lf 120410617757850) (lf 3441009)) (node (lf 10403111059) (lf 4228341815) (lf 7584161895) (lf 13825761358)) (node (lf 120958896734348) (lf 981897982156300426) (lf 7852679253) (lf 15369715802)) (node (lf 129204361732267) (lf 12470404363979179180050) (lf 3260715) (lf 129204361732267))) (node (node (lf 10403045515) (lf 12416622741) (lf 139103053766861) (lf 3219847)) (node (lf 1252013892092182534) (lf 1745097) (lf 129758144512202) (lf 113261375242286)) (node (lf 1400995) (lf 14027432077) (lf 68727329235005) (lf 15705350250)) (node (lf 4094009357) (lf 14832803989) (lf 3350935) (lf 4094009357))) (node (node (lf 113809185431691) (lf 101716906541208) (lf 53332555735073) (lf 102264245534736)) (node (lf 972861642219094152) (lf 1646665) (lf 110016824881924623227781164) (lf 1876022)) (node (lf 56628003282983) (lf 113813011087502) (lf 8658067553) (lf 56628003282983)) (node (lf 97318524510351) (lf 6510288969) (lf 3490127) (lf 97318524510351)))) (node (node (node (lf 89070240874630) (lf 132503030833297) (lf 12765570287955625001034) (lf 3211625)) (node (lf 114910844559501) (lf 1548475) (lf 1876195) (lf 15369175064)) (node (lf 120409073868947) (lf 58829979639883) (lf 132506990739664) (lf 16107044931)) (node (lf 15637881001) (lf 132506252353741) (lf 3211535) (lf 15637881001))) (node (node (lf 92919001391241) (lf 102266662445218) (lf 68725987057755) (lf 3359091)) (node (lf 14161240211) (lf 12617973936) (lf 7584161865) (lf 1335397)) (node (lf 1261718) (lf 5436448843) (lf 112434676543674628493180980) (lf 14630666330)) (node (lf 129204361715851) (lf 119860996235410) (lf 3457327) (lf 129204361715851))) (node (node (lf 13624369291) (lf 11437260579666835947558) (lf 139103322218701) (lf 3441021)) (node (lf 1253527) (lf 1876181) (lf 1062978719843958954) (lf 15369355310)) (node (lf 1384611) (lf 44535523139655) (lf 14020102025498287898684) (lf 16913309820)) (node (lf 15906218155) (lf 1777863) (lf 3227973) (lf 15906218155))) (node (node (lf 13892722831) (lf 11584834534455804051482) (lf 106390194929471084095471648) (lf 15369109520)) (node (lf 1269787) (lf 5436416009) (lf 139104127639757) (lf 933942)) (node (lf 56628003266567) (lf 62128917192783) (lf 3162371) (lf 56628003266567)) (node (lf 96218677297294) (lf 15101272277) (lf 3473755) (lf 96218677297294)))) (node (node (node (lf 4764917767) (lf 16174686353) (lf 121510733439179) (lf 3457387)) (node (lf 936845489248256136) (lf 16980091067) (lf 57731273482311) (lf 10201481240)) (node (lf 14832607387) (lf 99739700883462732043010058) (lf 1085497268139327664) (lf 13825253454)) (node (lf 58827831877675) (lf 132506252353681) (lf 3277079) (lf 58827831877675))) (node (node (lf 1138699) (lf 4094074931) (lf 68725987057741) (lf 3252619)) (node (lf 12147925139) (lf 1507504) (lf 131957033566376) (lf 15704809578)) (node (lf 53328528744465) (lf 6241787981) (lf 7852597305) (lf 15033221216)) (node (lf 8633913990596238000266) (lf 6241853525) (lf 3424567) (lf 8633913990596238000266))) (node (node (lf 13758734477) (lf 1515577) (lf 16980353229) (lf 3441023)) (node (lf 31338296188951) (lf 56630151012359) (lf 62129722712109) (lf 11677876270)) (node (lf 1482921) (lf 12322848423588720590862) (lf 139104597278908) (lf 16912449638)) (node (lf 12684992653) (lf 14161600663) (lf 3162439) (lf 12684992653))) (node (node (lf 11745222791) (lf 103916399583387) (lf 15101296856) (lf 9664610320)) (node (lf 1269899) (lf 14564270279) (lf 8855504637150434525356) (lf 119859250413626)) (node (lf 3825541159) (lf 62128917192777) (lf 3285391) (lf 3825541159)) (node (lf 26941189333009) (lf 14564270233) (lf 3375457) (lf 26941189333009)))) (node (node (node (lf 11208351879) (lf 63225610018867) (lf 120960977617098) (lf 3342701)) (node (lf 5570453523) (lf 16980091053) (lf 1612345848116297766) (lf 442403)) (node (lf 103364428988556) (lf 129207314784459) (lf 1666395641519685682) (lf 131955220676686)) (node (lf 58827831861259) (lf 1728595) (lf 3195173) (lf 58827831861259))) (node (node (lf 5033517067) (lf 12416622771) (lf 123709890977997) (lf 3449251)) (node (lf 954862087250813074) (lf 680003) (lf 1630362445917470794) (lf 16912769148)) (node (lf 352291) (lf 14832738507) (lf 1693423836420833336) (lf 138553498501216)) (node (lf 4094009387) (lf 16443416787) (lf 3391803) (lf 4094009387))) (node (node (lf 25839664226311) (lf 3825655833) (lf 1843297) (lf 83572547584016)) (node (lf 119307280507029) (lf 113812943986823) (lf 68727060930637) (lf 13825065014)) (node (lf 1876149) (lf 113813078204559) (lf 778303) (lf 16107061360)) (node (lf 11142112670088899674150) (lf 1777753) (lf 3162443) (lf 11142112670088899674150))) (node (node (lf 7600842263877932630150) (lf 103366643761306) (lf 63229100089443) (lf 95667712540696)) (node (lf 12550627467) (lf 14027399305) (lf 62129722695761) (lf 12483084346)) (node (lf 7046766601) (lf 132505178595533) (lf 3416479) (lf 7046766601)) (node (lf 11879702701) (lf 52233044189267) (lf 3514795) (lf 11879702701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9633681f90d95 0x1d9e1b7845b06a5 0x181a3b4c2fb05a1 0x18fc2d6476b8ca6) (w 0x1dbe25387368edb 0x1a523b8c3eb0d21 0xd8a3b9c73b07d6 0x1dc439b43818702)) (q (w 0x1dd631f863c8ee3 0x189e31e863f0c4d 0x16a23bbc3f705a1 0x18fc2fd47798ca6) (w 0x1dee238863d8c7a 0x15823bec4a70a75 0x17da3bfc5870ca2 0x194c32847818ca6))) (q (q (w 0x1e162b085f70f07 0x160c306478788e2 0x1e0e3c186388f13 0xc8420f478b8ac2) (w 0x74025800e8f1b 0x1e4619e87688f1f 0x19443c9c6530c45 0x173c31b861a8f2b)) (q (w 0x7ba272c2c309ca 0x5b40ef4797835a 0x1de63bc86228f33 0x4c232dc65b0ac1) (w 0x334099479b814e 0x1e7e0cd81e08f3b 0x152a3d0c2f90971 0x1e8e2b1852d050a)))) (q (q (q (w 0x8b2303c7930c0d 0x73c2aa47a5847e 0x13a428747a7839a 0x1eae15081248f53) (w 0x11dc23c83bb0f21 0x173a1ddc4250846 0x10e416185f30c6e 0x1eb627484c68873)) (q (w 0x11ea3d7c26302c1 0xe2423d47b187f6 0x1ed6067812e8f67 0x4c23dbc0cf0265) (w 0x33c07347b980fa 0x1cc00747bb87ea 0x17f23dec6c10d42 0x18ac2f245fd8bfe))) (q (q (w 0x1efe1c9847a8bcb 0x16da2f3c5ff0bcd 0x40400747c18b02 0x3f407f800e8f87) (w 0x1f1e32685be8f8b 0x3fc3e4c6a9001d 0x3a07ec10301fa 0x1ab400740ff8d7e)) (q (w 0x1f36352800e8f97 0x15f42ea47cf81ee 0xb423e8c5a50586 0x113c22587d38706) (w 0x1f4a3eac47708f6 0xeb400747d3887e 0x195e32b85608faf 0xb44227837d08f1))))) (q (q (q (q (w 0x1f663ea83fb07f2 0x1f6e227844b05a1 0x15643eec1d50569 0x9943d747df853e) (w 0xfc61f887768f5f 0x1dde364807d0e25 0x1f863e480750e25 0x1c523f1c5830b5d)) (q (w 0x1b2a3f2c7cb00ea 0x109a3f3c71500fa 0xdf416847d78fae 0x1ac6358800e8fd3) (w 0x116439347eb85a2 0x116439847ed8e6a 0x12542a947ef8e7e 0xd142a947f18926))) (q (q (w 0x3a3f9c2d10a66 0x18ac32c47f58d42 0x16be2b085af0fef 0x16142d847f983c6) (w 0x6960d281ea8b63 0xa7c3fdc1ff0569 0x1ffe22382d08ffb 0x4c2400c64d0c95)) (q (w 0x1afc3d7480380ea 0x201614682910e9e 0x1ebc15581ff0d85 0x201e35286fd0db6) (w 0x9ea404c5cb0585 0x1552405c1470292 0x1ebc406c493092a 0x1afc0b0480b9016)))) (q (q (q (w 0x994405880f8e9e 0x15f42d2480b84c6 0x1cc098457d829a 0x2046064812e8b4b) (w 0xac4409c1cb04f5 0xa4413e4815851a 0x1d403986c6902f 0x206e0d681e89033)) (q (w 0x4ba40ec1ad0999 0x194c2f1481f820e 0x17b632685ec8bc7 0x1b8a410c2dd06c9) (w 0x1db42db48238ad6 0x209610682b48edb 0x1422250c4a70941 0x1a7400746078c0e))) (q (q (w 0x20a6353800e904f 0x1cda415c47f0e71 0xbf425c482d8ad6 0x1cea417c5130a22) (w 0x1452418c5690ad6 0x18a2419c2fb0602 0x76426646298b06 0xd1427d4835839a)) (q (w 0x61c15a48378926 0x150241cc24904ce 0x99a41dc5030c4e 0x4c241ec15502b6) (w 0xe7c213483f81f6 0x18fc3194841860e 0xd140e784f89087 0x1b2c28a851103d2)))))) (q (q (q (q (q (w 0x1dbc0b1816d0e76 0x16d429e824f094a 0x18c42c3857f0c72 0x157c2ad851d0c5e) (w 0x1ce439b847f0e6a 0xcaa422c73f0a4a 0xd941b38847867a 0x1cec10486ca9093)) (q (w 0x14f4127876f02da 0x161c2bf86390b6a 0x1474422862f0c62 0x1cdc23f855f0ab6) (w 0x212e39f85250e72 0x130428287930c21 0x82439d84d50ede 0x9ec0c9804d036a))) (q (q (w 0x156c0f882ad04fa 0x1cea3c9c7390d5a 0x213626984d50a22 0x1454288834309f1) (w 0x1dbc392873b083e 0x14f4183840b073e 0x18bc31d84bf0a36 0x192c2c3857f0c22)) (q (w 0x63c426854b0c92 0xad4141824504ce 0x1cd42ad883d0f26 0x149439c873708fe) (w 0x89c37c821b0e7e 0x1b8c39e82571096 0xa3440982b48817 0x89c37c840b0f5e)))) (q (q (q (w 0x1ab412b884b0436 0x102e39e86e30e6a 0x1442308c6530c5d 0x12942a4865389a6) (w 0x156c29f853d08c2 0x13e2230c6490c72 0x63c28a8511068a 0xb8c1b2476f82b2)) (q (w 0x204e19f83288f27 0x1f4425c423084e 0x3a426c1dd0eee 0x5b4394484f80f2) (w 0xfc41ee48518dc2 0x18c432685b490a7 0x215e171836690ab 0x99c42cc0fb0f69))) (q (q (w 0x1f84007814f02a6 0x1d4205845b08b2 0x3d4097485b80f2 0x216c42fc0d310bb) (w 0x218631c854090b7 0x109c21180491025 0xe7c37a810d0502 0x147428d821b044e)) (q (w 0x1ebc10684609027 0xfac25386870e3e 0x161c31c853f0a7a 0x149423f88130c5e) (w 0x1c7436f871b0e42 0x216c35387130e32 0x116c22c82570ab6 0x34c00744618816))))) (q (q (q (q (w 0x1d7a42dc0d50f5f 0x124c27c48638a26 0x1354253883a90cb 0x118441f483b8ab6) (w 0x29c06a87c290cf 0x9f23e1c1330262 0x18ea434c23f048a 0x14f42a4863b9002)) (q (w 0x4c406a80fc90d7 0x147411386f70266 0x14fc31c85870c5e 0x1edc344886d87d6) (w 0x1ca4397847f0a4a 0x1184433872b0dc2 0x102c22c82570ab6 0x1afe35f87c288c3))) (q (q (w 0x3fc40fc0d3103d 0x1afc433c07500f2 0x116c23087ef0e46 0x207c007440b8816) (w 0x1afe03a807908c3 0x66c0f2876d049d 0x6d2437c55f044e 0x9f41408871839a)) (q (w 0x21ce03a80790f8a 0x9f4140804910e1 0x1c5422e872490e3 0x21c4439810d10eb) (w 0x19142b748778d5a 0x534000859d10f3 0x21bc43b86f890f7 0x86c0ee805b0e7a)))) (q (q (q (w 0x21f6293853e90ef 0x131418682c307c6 0x165c00080c7033a 0x15d42bb85cb0ae6) (w 0x175c2ec85db0ae2 0xaec176801705b2 0x94c24f84a30912 0x18e430985b70c16)) (q (w 0x16b42c3857f0b02 0x157c2ad85a90b56 0x1afa00bc47f08b6 0x116437a86f70d4a) (w 0x7c415b40c788b6 0x157c114801703c6 0x5e0a0805b0816 0x1af439086bf0e5d))) (q (q (w 0x21dc22c845b002e 0x1c744398700802f 0x1adc3ad845b044e 0x86c0ee80170e72) (w 0x6761f5853e802f 0x78c0f888450e79 0x93c2db85810b5a 0xc362af805b002e)) (q (w 0x4ba2bac35d0a29 0x52412082310152 0x3f42bbc28104fe 0x11fc409459780f2) (w 0x1c8c39087130a4a 0x16d42bf86310b2e 0xc3422d84590326 0x16dc2c085ad03ca))))))) (q (q (q (q (q (q (w 0x16c2af8017049e 0x1c7435f872a8b2f 0x176e22d84590d6e 0x176c0cd8597018d) (w 0x16dc2c085ad03ca 0x16c2af8017049e 0x19343184017861a 0xc361d6884a818f)) (q (w 0x1dc39287cb020e 0x1b2c1a6845d00e6 0xeb442645978fce 0x1b1c03b8829020e) (w 0x4ba3f3c8190eee 0x1a74230481381a6 0x20643f3807d00f2 0x165c22c845b0eee))) (q (q (w 0x94200bc01708c3 0x1f9e2af851d10aa 0x5e00b816d08c1 0x1afc39448198e6e) (w 0x116c22c871b0d66 0x2136060812e908b 0x211440c485584a2 0x1afc36f4017802e)) (q (w 0x5c40cc6a10dc2 0x792422c45b08b2 0x211437148738336 0x97c3454017802e) (w 0xffc39248458f6a 0x18c42a680fb0a36 0x16ac2c3857f0c92 0xa0c0f881e30b52)))) (q (q (q (w 0x5b415982b7025e 0x157c2ad8597019e 0x11fc29286e300b6 0xffe39c873d0e6e) (w 0x1a2a2cbc5ab03c9 0x1cfc371825f07fe 0x3921ffc0170816 0xc0c01948778116)) (q (w 0x39407481890607 0x1bc00782b70146 0x1aa4344812900f2 0x102c02380fb0e26) (w 0x97c1ff845b08b2 0x1ed433e487f802e 0x1a1a35fc8290d7e 0x1f8435f80750f6a))) (q (q (w 0x7409746bf9026 0x116443f86bf1103 0x5c12f83ff08b6 0x1fbc4338722802f) (w 0x5c40c48678a4a 0x5e1ff845908b6 0xffe2b8856f0001 0x94a2b7c7c70c11)) (q (w 0x2004312457184be 0x189610485148c13 0x1f2a3e3c02506c9 0x5c41f4819820e) (w 0x220e0e581b690ff 0x16fc442c64d0b55 0x7bc44181ec910f 0x5140a381ee9113))))) (q (q (q (q (w 0x1c82444c8891117 0x1b7a446c73d08b6 0x109a447c6e308b6 0x116c389489180a2) (w 0x21b243ac87508b2 0x156c3db868904be 0x116439785250dc2 0x1cac394872f08fe)) (q (w 0xa0c159486d88b2 0x1534201826e9127 0x160432485c11126 0x147431786330b0e) (w 0x100e2af855b044e 0xa0406982410461 0x3e40c9813504fe 0x1be43568401098a))) (q (q (w 0x1ce423f85250806 0x1b8c39e87250e6e 0x21fc3f7886d0816 0x21143f34401802e) (w 0x1cf437181350182 0xd941bf832a8fcf 0x1f1408482e306ce 0x152426a873b0fce)) (q (w 0x160432486150802 0x147431786330b0e 0x100c37c86ad0ab6 0x1cdc39c847f0a4a) (w 0x102c371873d0e4a 0x21fc3f7887510da 0xb8c4244401802e 0x1f2a317c7c50212)))) (q (q (q (w 0x354069836700a2 0x18bc09a828107b6 0x100c37c84010436 0x1cf4392847f0a4a) (w 0x1ab439c86e30e6e 0x21fc3f7887510da 0xb4200bc0170816 0xd8427d8401870a)) (q (w 0x10941ea83a90692 0x89c1394403884e 0x5b40f2440b8abe 0x16162c285c28c5f) (w 0x4ca2e1c5250a99 0x3d43e487e781aa 0x4c402680fb08b2 0x1ddc3178728908b))) (q (q (w 0x1afa424c05b0abe 0xc84363825f00ee 0x219c28f839f084e 0x1afe22d8459002e) (w 0x1f5e19080790fad 0x89c2af86bf10a9 0x17042c086330b6a 0x15fc2d588451092)) (q (w 0x116422d81930b7e 0x1dc03c86c68b83 0x51c2e08107001e 0x16ac42288490092) (w 0x116c0c985bf0afe 0xc8426345c188b2 0x1d0c38d81cf090a 0x7740f2816d0366)))))) (q (q (q (q (q (w 0x5c2af88490b82 0x64c0a3845b08b2 0x16fc2bf85ab04d2 0x1706422804900b6) (w 0x20a20cec25f0339 0x1f5c097801d01a6 0x51c22d80170092 0xf64448800e8d7f)) (q (w 0x4d406a80d30faf 0x1eba35fc1470d7e 0x4c4097804900f2 0x3bc0a386bf10ea) (w 0x17060c985c10816 0x204c09780d50fad 0x1e442b46bf828e 0x1bd400787af8642))) (q (q (w 0x1afc086804d020e 0x51c2e0845b002e 0x94c06081348d7f 0x161c2d485b31092) (w 0x1a2412f819d0c72 0x1b240b680f90f6a 0x1ca437b8525035a 0x156c2e086bf0fde)) (q (w 0x116c22c80170abe 0x1f442b45a98326 0x13408381b3001e 0x131c0e78403021a) (w 0x1b7c201c4850642 0x16a437081470dce 0x16a622d8459002e 0x5c390874d0805)))) (q (q (q (w 0x1cbc2d4814708b6 0x128a201c4590b52 0x123c24245a982da 0x1e3c09745c18296) (w 0xc8422d86a71026 0x5c20185c109a2 0xc84353885b026a 0x1704268832508b6)) (q (w 0x1afe07d80170806 0x1f243c7c0790265 0x1164354885b01ea 0x1344191885b025e) (w 0x1fb443a86a9090a 0x5c22c84030d7e 0x1f9419183668807 0xf6c06a80d310b6))) (q (q (w 0x134235fc34d0d5a 0x1f2a3ebc04d009e 0x134c26447ef81ea 0x5c35f8132908b) (w 0x1fbc03c88750806 0x170435f812f0fae 0x1fbe201801710ea 0x1fba424c4d30a95)) (q (w 0x216c097485581f6 0x2154433c6ad10af 0x12c268486d8806 0x1704436887f8092) (w 0xf6409a486d802e 0x1fbc42a842710da 0x22561ec84269123 0x4d4448832510b5))))) (q (q (q (q (w 0x1ab43f7885510da 0x218200bc0170806 0x129c2a04403894e 0x116c35388568fdf) (w 0x132242ac321064a 0x64c39d886189d2 0x16b40f181e50eca 0x5b412785b70b02)) (q (w 0x21b600b855f0d96 0x2156192885510cd 0x215443a86bf025d 0x7c428a872c90cf) (w 0x15040f184a5094e 0x161c2c086390b5a 0x215a448c5b30b6e 0xc8c43384590d52))) (q (q (w 0x154a42ac85510ea 0x3ec42a48578a46 0x1f1411386f890cf 0x1f4037807910da) (w 0x1b8c2e0813300b6 0x1ab442d873d0e6e 0x219c43a8855009e 0xfc40c480ea90db)) (q (w 0xa6c345829f02c2 0x95c12f82b70566 0x219c43a831d10da 0x1ab439a86e310b6) (w 0x219e42a804f002e 0x97c05788530d11 0xd7c3f686e10f92 0x13c190831d00f2)))) (q (q (q (w 0x214e433845910aa 0x1a1c00d83f101d5 0xc7c083825f001e 0x214c43a888f0e32) (w 0x2154027885b0266 0x214e12b886708b6 0x1a9e35383210d51 0xf7412783df1121)) (q (w 0x5b437b80af044e 0x1ca43bb80fd0f92 0xd741af86e10e5e 0x157c2ad832100f2) (w 0x216c099805b10a6 0x219c22c845b0d4e 0x21d21afc855009e 0xd7e42a835f01f6))) (q (q (w 0x3a353c4e90aa5 0x43408381b300ee 0x1f0c024885b025e 0x1344263814709e2) (w 0x89c29048538b82 0x134024813090ab 0x12160a5848490cf 0x1e403e80fd0365)) (q (w 0x51c026885b0266 0x4bc03a885a81fb 0x3f60a380fd0262 0x1e403e87c50365) (w 0x51c0978133009a 0xd8c16e839c8f8b 0x1afc3e2439d86ce 0x131c27884d110ea)))))))) (q (q (q (q (q (q (q (w 0x5c1af87ed090a 0x1afc22c80fc8d7f 0x121426884c709e2 0xd7c00b87ed10ea) (w 0x1afe22287fe81fb 0x157c31747ff883e 0xd7c42980168c5f 0x14cc3d340fd81fa)) (q (w 0xf0c299435f82b6 0xfc406583dc90a7 0x21b60b6886e87e3 0x215a318c8850c61) (w 0x6d242bc51b09a6 0xa4c118486f86be 0x155a149c87104fe 0x18ac30b48918a46))) (q (q (w 0x156412685528c2f 0x7340e881ea8c57 0x22660c081ea912f 0x7bc0c0802302e1) (w 0x1164354418183d6 0x1340f746a98d5a 0xf6c09946ad9112 0x154c12685329137)) (q (w 0xcfc1a0889d8ab2 0x5c3f6832b0596 0x1fb602780fb01fa 0x1b8244fc19b0985) (w 0x1fb409848a188b2 0x228e32686128fdb 0x225409a45b58b6a 0x1f2c22d8828826b)))) (q (q (q (w 0x225400387c2912b 0x21d409a810b020e 0x4d644d87ed06ce 0x108a3e1c0230265) (w 0xe141b247ed81f6 0x226e28684f6912b 0x1856319863f0c29 0x782319c58504d9)) (q (w 0x221430947798ef2 0x221614b827e8c27 0x1a844478075109d 0x1bd422d86f88d43) (w 0x3c02380750526 0x213e09a80fd002e 0x1aa4352810d0501 0x11643f046a58292))) (q (q (w 0x21d41a680790fca 0x116c03c86f48d53 0x1a9409a86f9109e 0x1f8408682928fc3) (w 0x4d407e80170d52 0x77440982938d4a 0x1bdc22c86f88d4b 0x1a963528107020a)) (q (w 0x64c0ee819b0526 0x1f842ed87388fc3 0x143a2edc13501fa 0x116439447e189a6) (w 0x2284371484f8e6e 0x1cf422c872e90eb 0x16ac2bf85bf0816 0x41c42788750c5e))))) (q (q (q (q (w 0x4d402d881301de 0x1562352c6a50bb6 0x73c1af884f878a 0x6d40ae81cd0f4e) (w 0x5c004800d0d4a 0x8c200bc1dd01fa 0x6d4086887102b6 0x6e60a380490372)) (q (w 0x18bc39b845b0e35 0x102c2df857f0b56 0x3bc097435f911a 0x35403c835f0d4b) (w 0xa4c350805b001e 0x3f409a86a90372 0xf64097435f83ba 0x4d4023804b084e))) (q (q (w 0x1ed4077840a87b3 0x97c2bf867d0b7e 0x1af4317886d0b56 0xf641af86b70d66) (w 0x1a8435481b90526 0x3f40ee85db002e 0x17a200bc13500b6 0x5c23041b98c8a)) (q (w 0x177a00bc13501fa 0xb0c18b85cb0c8a 0x4d6292872281fb 0x209a149c43d0fa5) (w 0x20a21afc07900fa 0x41c1af86c700ee 0x4cc09780470eee 0x118603c879c87b3)))) (q (q (q (w 0x153a2bfc2910aad 0x135428345bf89aa 0x177e31f860a8bb7 0xd822f4c43f05a1) (w 0x12f4282460b85ba 0x12e225ec1df093e 0x18be28785130316 0xb4231fc3c305a1)) (q (w 0xf74350c3ef07e6 0x10f621e85e88d53 0x12f23bbc857097d 0x160c31185ad0c1a) (w 0x16dc2dc85870b02 0x97c25382530b66 0x7e40b6855f0ab6 0x16060d781ee897b))) (q (q (w 0x1fa22c1c6170985 0x3ec09745878706 0x20dc0ec87dc8b5b 0x16de03e83668b67) (w 0x1c9a2dcc67d001d 0xad233ec71908ba 0x1f4e15b879d848a 0xb0c00088790b95)) (q (w 0x874112887a8b97 0x5b4303849e8fbb 0x4c2303c55b094e 0x53c00747e981ee) (w 0x1f2422e8828829f 0xacc0c38266906f 0xe4c1684857856a 0x21c6032813090db)))))) (q (q (q (q (q (w 0x21d6370845d0dbd 0x21e6343845d0d11 0x223623d834308ed 0x4ca447c44d0b0d) (w 0x1f440a648a1814e 0xadc0e882b28fa3 0x229e22183ba914b 0x22a623c82fb08ed)) (q (w 0xeea455c3c30aa5 0xdec23843bb81f6 0x22be2ab86d8915b 0x14fa458c39108f1) (w 0x14943c1c5610f06 0x22d63c2846c9167 0x103c45bc5ed0ca9 0xc442e5440f8ac2))) (q (q (w 0x13c19443098612 0x13e2194c423083e 0x9ac29044f98692 0xf441e445cb898a) (w 0x84c28843d787ae 0x22ee26a84be9173 0x22f61fd83f905a1 0x13e2436c38f10d9)) (q (w 0x22fe28a850f03aa 0x1e4416883450995 0x1dec2a044cb85f6 0xd23bdc4a707d6) (w 0xd604c80950036 0x104a04ac21f0fa1 0x22640f7421f885e 0x13c02383629133)))) (q (q (q (w 0x230e27784c69183 0x140a462c06f0265 0x4aa254c4a906ee 0xdbc28148c780ca) (w 0x232e1b684709193 0x1582466c2a10565 0xa5c36c48cf8caa 0x10bc45788d1885e)) (q (w 0x234e21788b4915f 0xaca457c429115d 0x193432a48d5851e 0x1524325c5610c96) (w 0x17562ea82c28c9b 0x183232ac6490a95 0x129c24e85610fee 0x1e04235460d8daa))) (q (q (w 0x1f5c09846518ca2 0x1fde2c2865c8f03 0x11da46bc56104e6 0x189c28148d9889a) (w 0x1b5425386278efa 0x95c15b48db8da2 0x237e14886c291bb 0x19742ddc5c90b75)) (q (w 0x11da470c56104a2 0x841b048e38fb6 0xa0c15a48e586c6 0x14540c782b691cf) (w 0x3e413f48e98426 0x15fe3ed857e91d7 0x1df2476c3df08ed 0x1e542b048ef8f16))))) (q (q (q (q (w 0x174c2fa86348f2b 0x1272478c2c30a5e 0x173c16148f3894e 0x140c30485488b9f) (w 0x1a7634e885a8c13 0x11ea42dc0c10265 0x3e409848f587be 0x174e2e982c291ef)) (q (w 0x158247cc1c509c9 0x85c33146518ca2 0x23f6150855891f7 0x15822f8c5ff0be1) (w 0xa7415a47f78fee 0x240647786d491ff 0x1b42306c60d0da1 0xa9c36149019202))) (q (q (w 0x131c02883269207 0x2b409749058992 0x1fde3fb826e920f 0x1582484c5530db1) (w 0x22dc20846598cb2 0xa3c15a48b78ac2 0x2436147827c9217 0x11c099490f81f2)) (q (w 0xa442ac4911825e 0x14ce24a85329227 0x6ca118c1490461 0x51c0db41b3828e) (w 0x6d60a381b4836f 0x1e820b8c14502e1 0x125429847a18922 0x8be0a4822e8a63)))) (q (q (q (w 0x13da116c1490459 0x124425b44f78926 0x13ee24984fa896f 0x1e9225cc4910971) (w 0x1d41af47a58292 0x214e24a885286bf 0x1df2441c1471105 0x1224259477d8ad2)) (q (w 0x14be246852e8967 0xc6216dc2bb05b5 0xaf418b4319857a 0x139e24584e6862f) (w 0xe9a271c48b09c5 0x4fc0d043a7857e 0x68615d82d8827f 0x120216cc1430905))) (q (q (w 0x15ac0ce44818286 0x120e249889a833b 0x87a2c0c0730b01 0x2014405421f88b2) (w 0x6064458180900b 0xc22405c56d1159 0x11644694309857a 0x21be0a3886e9117)) (q (w 0x1fca3bdc56b0ef5 0x15e400047f38fe2 0x15ee2bd80008af3 0x102000c5730001) (w 0x16740a640418b16 0x162e2cf814c8ae7 0x5322cec5a10299 0x1734161414d8b46))))))) (q (q (q (q (q (q (w 0xb0e2e882c28b3f 0x1022b0c65d0ac1 0x17242c940418bfe 0x168632286008b27) (w 0x22d1c6450bad 0x191c2c540018c8e 0x167e323859e8b17 0x173a2cec6370b39)) (q (w 0x18842d345c98c6e 0xb0e31082c28b4f 0x174a2bcc5f50af1 0x171c2c445cd8bea) (w 0x16362e3858c8b13 0x3a2bdc5c70af5 0x54c0074145828a 0x52e0a5800e82a7))) (q (q (w 0x3a09dc13b001d 0x5240074147828e 0x5460a8800e8293 0x3a2e3c6af001d) (w 0x1af400745cf8d66 0x174e35c800e8ba3 0x3a2ebc6b7001d 0x1c0b0400f8cc2)) (q (w 0x2e0058160800f 0xb62006c00d02c1 0xb0424041618582 0x586243816085b3) (w 0x1e8216cc48705b1 0xd142414481830a 0x17d62b3888a8907 0x5542ffc4b90a29)))) (q (q (q (w 0x1806317886503aa 0x188600580070291 0x18de25584ad0fa1 0x141a0dac04d0369) (w 0x15a436a46458f2a 0x197622682d08c8f 0xa842ab46618d9e 0x1ace279862e8d5f)) (q (w 0xcaa35bc0ef0261 0x1ae61b283610096 0x143c28a81d510c9 0x22ec30b86588d7b) (w 0x13da3d0c6d30daa 0x482445c55703b2 0x226e07b81310086 0x494050824b017d))) (q (q (w 0x22c2456c12f0242 0x1c41348d388a2 0x83448ac00b001a 0xacc15a826504c6) (w 0x97c3c149178d9e 0x191626a86449233 0x246e077839f0845 0x239a48ec33d083d)) (q (w 0xb5c1ab48e783e2 0x24861d28308923f 0x248e22e84110826 0xaca492c4d31209) (w 0x198423b492784ae 0x241426986088cc3 0xff436885c1094e 0x13ea494c6d70a4a))))) (q (q (q (q (w 0x95c158492b839e 0x12c40e187d0925b 0x141c2a587a3095e 0x24be31186490a06) (w 0x236e29284d511b5 0x1982498c01f0289 0x198636782d107de 0x72427185cd0c39)) (q (w 0x162c30784b289c7 0x236e46d86d49267 0x1b0249ac0690265 0x24de08186c3044e) (w 0x209a49cc4c70da5 0x107620e88c111ca 0x209a472c9190d81 0x11da1f8c3f101a2))) (q (q (w 0x137c3e8491987de 0x7c4284493b89c2 0x74410c493d856e 0xad249fc2b70566) (w 0x140a4a0c20d051a 0x135428149438f2a 0x222e4458552928b 0x24224a3c2770365)) (q (w 0x1982484c5230a4a 0x9342ac4949911a 0x1fce31587f29297 0x2fa4a6c24d0a65) (w 0x253e09381250146 0x254636182a70d81 0x24e24a9c4510cc1 0xd141c7848511b6)))) (q (q (q (w 0x254c23c8369067a 0xf7c33086d70d9e 0x11e41a287f2871f 0xb2c1c786d9089e) (w 0x103a1c7c9490cc2 0x239433f47f3861e 0x236e29283df07ea 0x23962a9894d0ab1)) (q (w 0x139a49cc42911f9 0x252626284bf0382 0x156248ac6cf1229 0xb6a468c42911a2) (w 0xd543b382db802a 0x6f4138476786de 0x155c0a686c30506 0x1b342918529115e))) (q (q (w 0x146a4a6c4290d36 0x102416c894d080a 0x17643018767061e 0x12c4257859f0b9a) (w 0x1b342818507094e 0xdbc215842d0d8a 0x195c42185610b0a 0x1dfc311865b0bce)) (q (w 0x102426988fc8813 0xdbc32847678852 0x14ec0be84b28ca3 0x11fc28c84b38f06) (w 0x186c4a486570eea 0xe842cf85c90c1e 0x233c451830f0fe6 0x23f610b85128a33)))))) (q (q (q (q (q (w 0xda41b888fb0a25 0xc3c23f84be91f7 0x253626984e90da6 0x1d9c36a89390da2) (w 0x1b1c36588cf1146 0x1b4c27488fc8ecf 0xdac1b885190cc6 0x17f4235836906da)) (q (w 0x1b6436286cd0cb6 0x1b5c3b386510daa 0x1b6436486c70d96 0xd4c23f82da8ecf) (w 0x1b4c18784bf06aa 0x134c20486d509d2 0x196c45185e71272 0x118c2cf85d9119e))) (q (q (w 0xf9c36286cd085a 0x115c16842db87c2 0x23ec237440988aa 0xadc132891491fb) (w 0x7c415a829f0536 0xdbc25389398a12 0x16c48f892292a7 0x11a43da87b701de)) (q (w 0x254c36a894d11fa 0x179c2fe86230da2 0x196c3bf85ed1146 0x1b1c34d86cd119e) (w 0xfac33f83e107ce 0x1b5c36486c705b6 0xb6e36587670db2 0x1b0a3b3c57d0c3d)))) (q (q (q (w 0x16c09948fd90aa 0x17f447d846a923f 0xf0445548fb8cb6 0x85410789149157) (w 0x85645588e4841f 0x146220ac5cb0829 0x1466235836d06d6 0x12c428481790a79)) (q (w 0x14f425382d882f3 0x53411b82390a3a 0x137c2e6860302f2 0xf842a4854d09c2) (w 0x1dd4400862907ce 0x233c32c86511086 0x8de1b785250cae 0x8dc26fc4d50a91))) (q (q (w 0x233c400842f0a4a 0x117c1a682da8b97 0x1a6c2e588ab87fa 0xb6a2e5c6cd0d8a) (w 0xa0c48b42db88be 0xb6c29289238a9a 0xfac33f88cf1002 0x172c1fe86d5069a)) (q (w 0x1b6427488fa85b7 0x152425287e091f7 0x23ec29287e18a76 0x233c40086570eea) (w 0x196c2fe846b06d2 0x5f426d814c91f7 0x14ec2a4854d0472 0xe8429288b30b9a))))) (q (q (q (q (w 0x23ec36987f30a32 0xb6c235836d06d6 0x233c2fe87751002 0x1b14366865b0cae) (w 0xb6e2e586d50d36 0xa8428cc2170569 0x22aa2e5c1370cc6 0x1b4216dc2db085e)) (q (w 0xb6c36b47f392a6 0xbe417a850e85b7 0x144c17e85109157 0x23ee10b851485fb) (w 0x14ec2a0823b0a5d 0x253629186ae8a5f 0xca24a9c2a10571 0x95c449495589e6))) (q (q (w 0x144410783989127 0x239416382cb0a1e 0x148c126853b094a 0x10ea107c5590aa6) (w 0x12ca126c5c90be6 0x167c30786570eea 0x40419284248733 0x12ce14c89148877)) (q (w 0x138428381c30a95 0xb6428e8235029a 0x14ec25785cd0c06 0x210c29288b302f2) (w 0x233c40086570eea 0xa2211ac6590c52 0x152c49782390386 0x24520e1c5251166)))) (q (q (q (w 0x254a144c29b0422 0xcec16cc50703e2 0x95c4664553849a 0x146c04f83a68be7) (w 0x404413409f8a3a 0x40620f8425075a 0x198c1d3c217056d 0xc62307c25706e2)) (q (w 0xc661ab83530076 0x183c04f849708fe 0x172440485e10372 0x22cc292853b0956) (w 0x1dd442186c50d9a 0x10dc32d85e70cae 0xe6436a84ab886a 0x1b14366836d06de))) (q (q (w 0xe662928435086e 0xb6c36b84ab0da1 0x17140e185068957 0x12bc11a85c909aa) (w 0xe6425586d50efa 0x10d436b85250a76 0x1a6c36286cd086e 0x195c3ba877f05b6)) (q (w 0x196431488cf1002 0x149c185824c8387 0x1b4423f851b097e 0xe7c1d482d105ce) (w 0x13a427986d30652 0x1b34367820f09a6 0x10a422f834d0d8a 0x228c32b87751086))))))))) (q (q (q (q (q (q (q (q (w 0x1b240e186d9119e 0x12bc2a9423585b6 0x1b343c1853b04ae 0x18a432b87750d8a) (w 0x10a44a686d90cb2 0xb621ccc36f0db2 0x21f4472825709a6 0x1b541b783990762)) (q (w 0x195c3ba8429046a 0x70c36c86590c52 0x245a0e1c6d705b6 0xadc109820d0966) (w 0x125c29e823584ae 0x118c368847f0632 0x1b1436685c90bc2 0xfac33f83e707c2))) (q (q (w 0x1b0216cc525086e 0x14f4270814d04b6 0x5e436884a70a06 0x18a404f82d90daa) (w 0x196442187750bce 0x20240dc86570cb6 0x1b3421b85250b9a 0xf841f3869b0d8a)) (q (w 0xcec47c417988c6 0xb6625385030a12 0x73419289470845 0x156426384c9077e) (w 0x1b5427486a711ca 0x1b1436684bb05b2 0xc662e086d90852 0x13040a6819711bd)))) (q (q (q (w 0x155c24f84d302d2 0x148c29485351212 0x173440481b9013e 0x11fc34d86c50d9a) (w 0xcec19884be8733 0x177c1cc86c0892f 0x233c45186571086 0x1b4c23f84970da6)) (q (w 0x228c31486d10632 0x5e436c88cf0cb2 0xf9c16d86c90852 0x1b5c0e1846307c2) (w 0xa0c10b82b882f3 0x20043c1854d04ae 0x149436b41c3919e 0x255410741c38386))) (q (q (w 0x146c1cf84490573 0x12943d486d308fe 0x1dd4421845f0a76 0x1a9a18cc6d10cae) (w 0x24dc21243998892 0xe7c25f8521060e 0x117c10782b909a6 0x1b4c23f84490da6)) (q (w 0x1b4418c85230732 0x228c32b87751086 0x70c36c86d7119e 0x11ac1b483710cc6) (w 0x194436a865b0bfa 0xb6c3648179069a 0xfac48b867e8387 0x2004292854d0506))))) (q (q (q (q (w 0x70c0bc86d7119e 0x9dc0e681b2841f 0xf7215cc4230ab2 0xae435f88ab07e2) (w 0x105c47242b98d9e 0xc7c19282b90752 0x13a42e084c70992 0xc2c26e84be8573)) (q (w 0xe409f43198ae6 0xd5425f84c509ba 0x169c161836b0616 0x147404f82270bd6) (w 0x202201cc6c50d9a 0xdc1ff413f8632 0x34447088270452 0x1a6c36280c10196))) (q (q (w 0x134c20c88e48617 0xc4c43784bf0502 0x89c1ff86c3006e 0xea4290821b0452) (w 0x4fc18583dd073e 0x127c16982d702d2 0x14d429c8529093a 0x1b4423f86c10072)) (q (w 0x177c42188a30bce 0x1b4c32b88cf0cb6 0x1b3436786d70572 0xf9c1ef869b0d8a) (w 0x70c1f5867f07c2 0x83c36c82db0d92 0x4fe3f986d88073 0x1b1436684bb046e)))) (q (q (q (w 0x70c1f5867f0d36 0x1b540bc86590c52 0x137a107c6d70072 0x1b4c09f82298a4a) (w 0xfac33f86d7041e 0x18a446788010386 0xe436a81790cb2 0x4fe12082308073)) (q (w 0x1ea20bcc28104fe 0x209a0e1c2fb0602 0x1b2a065c0d10196 0x11e2068c0390886) (w 0x134c28b420f90da 0xacc08d80ec846f 0xa340d4827e8237 0xb5e48c820e8353))) (q (q (w 0xb6e1c783f30f7d 0xc2e40087750fc1 0xb6e01c82db0d95 0xe436588db08ed) (w 0x1b2a189c6d90dae 0xc4a18cc039071e 0xda449440d181a2 0x1b4c06886c908f6)) (q (w 0xfcc18984290452 0x233c4008319058a 0xd3436b82db0daa 0x34601c86cb0db2) (w 0x19841a282cb11c9 0x34422988a908f2 0x194a01cc0390d96 0xd2449540d183e2)))))) (q (q (q (q (q (w 0x11ba16dc4c709a2 0x4dc33143138f0a 0x4c434e867f00ca 0x6ca18cc12f0f6a) (w 0x16c098438f852e 0xe7c18387768733 0x1da21f8c423084a 0x143a20bc3c10686)) (q (w 0x20d42ac44ab89d6 0xc7c46144b389e2 0x9fc0568230863f 0x210c28d44df84f6) (w 0xa942ac45398cae 0xb2c330455389e2 0xa9448a45a7858e 0xe8449042a38546))) (q (q (w 0x171621485528743 0x12aa2f5c3690a29 0xa942aa44ab90da 0x183e48a82a589e2) (w 0xb420e9c1d3024d 0xdbc4a246518686 0x1afe14b85548ca7 0x15ca3b4c4f50aa9)) (q (w 0x1bc09845738b42 0x4ca3bbc0ef0b43 0x198c07b806f0d3a 0x168218cc1370632) (w 0xfc07e469d81f6 0x3f60e781b2807f 0x19e0358067104d 0x1ae1e283bf0f19)))) (q (q (q (w 0x1df616884ef11c9 0xc2e2fc830b0bf5 0x17e63c683ad06bd 0x11b220ec0af0839) (w 0xdd42cf463d8c7a 0x6f426047858bb2 0x5dc0a684d70a0a 0x14a42a0849f0b9a)) (q (w 0x129c1bb83750a4e 0x1b1436686d51202 0x18e4311847f0d36 0x228c32b85df0efe) (w 0x17623f0c6d1119e 0x1e140d047f38b3e 0x82c144478588de 0x198c144c2b70566))) (q (q (w 0x11ac2a0837b04ae 0x14942fb86390db2 0x1b5425389010efe 0x8d433f48358da2) (w 0x1b042a0825f10df 0x1b64292830a90fb 0x1dd443e84a50f52 0x8d429f430b8bf6)) (q (w 0x14942a6864f0eea 0x23a414182a30db2 0x11b418c867f122e 0xe3a11ac6cb0616) (w 0x131c2aa87a70646 0x149436c84e90992 0x21bc29f430b8a46 0x17ec3ba830b033a))))) (q (q (q (q (w 0x1b0411a836908d6 0x121436586d7106a 0x8d601c86c70d9e 0x14f411c825d1275) (w 0xc2e292854d0a92 0xa24331837b1279 0x183a1c7c62304ae 0x198c144826504c6)) (q (w 0x24e2144c46f06f6 0x148c144460f88d2 0x1b64307838f0a7a 0x188c31c86490616) (w 0x1b14366877f0bee 0xf841f386c10d36 0x1b5425383eb0cfe 0x192449142898da2))) (q (q (w 0xc2e36c85250efe 0xd6e16e835b0c5d 0xd6c1ee839f081d 0x1b2418383230196) (w 0xc2c27482b9098e 0xa241f5867f07be 0x121436586d7046a 0x32e01c86c70d9e)) (q (w 0xa8c14185c30db1 0xda433f88e9122e 0x20d445a846b0632 0x19242fb80390d8e) (w 0x183c3c242358efe 0x8a424f86d90032 0x1b3436a860d094e 0x17dc23f80390d8a)))) (q (q (q (w 0x177c3bf86490c46 0x19fc1f083e70cae 0xa26368823507d6 0x5a62568169093d) (w 0x147426d84d90129 0x9ea04ac5250a92 0xa4448b42a38522 0x19fc28e82270d86)) (q (w 0x25436c828907d6 0xf9c1f085df02d2 0x192432b8843046a 0x1b04368847f0efe) (w 0x25636686c50d36 0xe3402d80830cc5 0xcd40de836106ce 0x12fc2608307065e))) (q (q (w 0x162c2c484dd0056 0x6842ec85dd0b3e 0x127424f82d30032 0x5a404a85290a6a) (w 0xf9c1f083eb0512 0x16442ef88a3046a 0x11fc3bf8657119e 0x1b0436880cb0da6)) (q (w 0x1b1c34d86c50d9a 0xae36b86cb0072 0x2012041c10f06bd 0xa4415982b50416) (w 0x209c1918362812b 0xd9416f80cb80ce 0xe020b4c067070e 0x5a403382d1063a))))))) (q (q (q (q (q (q (w 0x640d041698d9e 0xd0428741bd893e 0xa2618e8360846b 0x182a15cc37f0801) (w 0x13c098430b870a 0x904116431986ce 0xcbe0ec82b4845b 0x245a11ac2350d79)) (q (w 0xcd62e5867f0542 0xfa1adc5cd0c69 0x228c31484c10952 0x11fc46786590f42) (w 0x135401c86c50d9a 0xca01fc6d30daa 0x17e41b343818116 0x10a4190810105c6))) (q (q (w 0x1b2c015842f0d92 0x1b42080c0390d8e 0x10dc21a8101007e 0x1b5c365802b085e) (w 0xe14410403f8db2 0xea41d682d106be 0xc6c21186cf007e 0x1b1c21480fb084a)) (q (w 0x1b6421786c90072 0x1e4a01fc6cb0056 0xf22033c0cb00ce 0x2e44808523079e) (w 0xc7416e82d10756 0x19c037836306ca 0x1b1c01584290d9e 0x198c23883690072)))) (q (q (q (w 0x1b543bf85f71016 0x1f8436540678d96 0x32c03386d28197 0x1b2c3bf85f708e2) (w 0x132419181b280cf 0x13a42e288d1098e 0xe9400c857a8197 0x67c24f849d0c3e)) (q (w 0x1b0c25284e7082a 0x1314468850f0382 0x1ae418384f3097e 0x150c34d86c506c2) (w 0x11fc27e86c9085a 0x3d405841018da6 0x2e4291821b07ae 0xd7c28d85210756))) (q (q (w 0xb44183840506c6 0x143c26984f3097e 0xb4c16e849d094a 0x177c23883690202) (w 0x17dc2f888a3018e 0x1dfc32d88cf0cae 0x19c06586d308fe 0x1b5c36786d10b82)) (q (w 0x10a401f86cb0d92 0x19e01c86c70056 0x188c23183e705b1 0x170406586d50efe) (w 0x1b1436684bb0da2 0x1b2c364842b0a86 0x2c601c86c70056 0x2e6368847f0c19))))) (q (q (q (q (w 0x68400c84a7093d 0x2e417588090b46 0x10b436286cd0daa 0xe4365802b0856) (w 0x1b4432b85df08fe 0x22bc47e86c08173 0x33c1ee839f077e 0xe1416883eb0cfe)) (q (w 0x1b24367810106fe 0x32e369847f07be 0x14d428d84051291 0x127417885cd0c3a) (w 0x2e427e80cb05a6 0x17c445180c70bbe 0x11fc32d88cf0cae 0x19c05886d30da2))) (q (q (w 0xe436386c50d9a 0x10ac216803f0a86 0x1b2c01586c90dae 0xb2c27988e480cf) (w 0x2e6083835e8163 0x129427f850f0da9 0xd9426982d3093a 0x11c405c84bf06d2)) (q (w 0x195c2fb88a30bbe 0x1b4c23f877f119e 0x107c211878d060e 0x1b1c01584290d96) (w 0x1b5c36880670072 0xfc41b4841c8173 0x17dc45180c708e2 0x1b4c23f877f119e)))) (q (q (q (w 0x6cc04183668197 0x109426887d707aa 0xac21483210966 0xfc03380390d8e) (w 0x2e406580b90b82 0xfc01584290d96 0x1b4401c86c700ce 0x17e41ce40838dae)) (q (w 0x9dc2ab806b02d2 0x1f5c05784e90366 0x12cc21284d1098e 0x10a43c68321063e) (w 0xfc03380390d8e 0x1272035c02b0b82 0x6e404f8535037a 0x1b341f388090b46))) (q (q (w 0x31c2ef84970d8a 0x11fc46786571146 0xff4365806b0da6 0x1b5c36880670072) (w 0x19e0158083076e 0x13da035c6b305a1 0x129c28440838596 0x188c15082b503e2)) (q (w 0x19c23386d10efe 0x1b54365802b007e 0x2e63c585408057 0x1b2c03383350055) (w 0x161c23c402b807e 0xe4363802b0b4e 0x1dfc201403f8d9e 0x32e14c811e80cf)))))) (q (q (q (q (q (w 0x1144080c6a108f5 0xac2d38587007e 0xae36780390d8e 0x1ae201cc7db0ef9) (w 0xfe16282f70386 0x1b2a0b4c44108f1 0x158c015419f8ad6 0x114c23b41bd8db2)) (q (w 0x9de323802a8387 0xac0cf845308f1 0xf0c35742eb837a 0x11dc367886d0896) (w 0x9dc175886d0896 0xac0cf86cf037a 0x67e2c282708057 0x14420dec2490565))) (q (q (w 0x24ea13bc20d065e 0x1fd2175c52d0a56 0xc6e02382f181ea 0x243a18fc0f9025d) (w 0xcbe082812f0152 0x39219ac0cf0d01 0x6b414043858222 0xcd61f58334870f)) (q (w 0xe3625784b11275 0x1972178c0f705e1 0x904140438f88a2 0x3400587f4873b) (w 0x82441943a58dce 0xe9600383a48757 0xeb644c817103dd 0x107a1dfc3c10bd1)))) (q (q (q (w 0x14421e1c425015e 0x1f41b243c98412 0x13241a0832687ab 0xd6c29743d789a2) (w 0xe9637383a486b7 0xada1f8c38b08f1 0x98c159440184ca 0x23fa202c2990807)) (q (w 0x943fa440f8416 0x4cc1b288c1014e 0xaca20ac06f0262 0xa641d2441d8532) (w 0xc1401a441f853a 0x5c201ac0990322 0x14d42a44191830a 0x9fc056827a860b))) (q (q (w 0x48c0eb80588847 0x9941d244638242 0x740a4446784c6 0x66c3bc44858152) (w 0x64c20544a98bb6 0x12b606a87ca8817 0x1942259c0a90291 0x10962138425077a)) (q (w 0x6da26ec10b0261 0x22241d6817102aa 0xd9228dc3ad009a 0x152a294c5b7108e) (w 0x7ec0a6452f89b6 0x51c0a281ee83f7 0xc6603a83188b13 0x131a2c8c10b1031))))) (q (q (q (q (w 0x16e207ec4d101fa 0xbd4212459f81a6 0x21ea1b3c36706c6 0x199a212c16f02ce) (w 0x134c26645a383f2 0xaec3f981a08b4f 0x147e063851e8343 0x77a2e2c1f90c0d)) (q (w 0x89c12745cb8b62 0x131442085208bb3 0x1f922eec8a3018e 0x1d7a2f4c37b06e6) (w 0x5b439b45f986f6 0xb7e16f88948c0f 0x182e39785250e61 0x1472306c0750fd1))) (q (q (w 0xd04268460f88fe 0xdcc284461d8992 0x181e30386e28c3f 0x140a276c4ed0991) (w 0xdbc1aa46358aca 0x193e2b688c88c8f 0x19da319c6330ac1 0x1c2e84651840e)) (q (w 0x1a32ec74d0016 0x1f32331c20303fe 0x1a6e37e800b000e 0x4ca357c2a70f99) (w 0x1b3606686b380ee 0x1b82357c6af0fe9 0x2042368c6f7054e 0xaac48146d3820e)))) (q (q (q (w 0x51c0a281e88dab 0x24c20a2c00b000e 0x1b660f581e9008e 0x1de615a8265083d) (w 0x23fc3c2c00d0d35 0x242c3bc82a70dfa 0x1b023bcc26504c6 0xa9c154846703fe)) (q (w 0x4ac0f384228f17 0x9e2095c0c9020a 0x4c40f380730292 0xab407c812b0d9a) (w 0x4ae3bc878b100e 0x24540a4c1cb11d5 0xaac0a484668f1b 0x1e2c403812b0f1a))) (q (q (w 0x9941318779055a 0x526064885c8257 0x512211c4230db1 0x108c13f4145801a) (w 0x10641de83ae8847 0x15541e285328833 0xd1443243c58ab2 0x51a36cc5110a2a)) (q (w 0x18f429f477980ee 0x1e2e122827a8c7b 0x1e360c3818303d1 0x14ca3c9c29509bd) (w 0x225c13f47a1909e 0x8fc3c547a78346 0x14c63d085308f17 0x1e861b8837b0e3d)))))))) (q (q (q (q (q (q (q (w 0x14523d4c3eb0d11 0xdec3bd47e190da 0x1dc03986ae8fcb 0x1a6c15383a48fe7) (w 0x20160e682b48d37 0x341d282a70df9 0xc6e18d812e900f 0x4cc09880d505e1)) (q (w 0x1aa2408c2a71017 0xc1c16984c709de 0x13be2af835506ae 0xc6a354c4e90a21) (w 0x204403b87bd01a6 0xa9e15382a90d82 0x7a403b818302e1 0x1aa438342a983d6))) (q (q (w 0x6742a08525094a 0xdc423885fb0eea 0x1f403986f5036e 0xfac36a855f0aba) (w 0x60c3ce82668637 0x1c0c154831b03da 0x157c38286ff0fca 0x1b6c36a883d04ae)) (q (w 0xc6e09582a70d06 0x82438187e50dfd 0x1b5412b855f0636 0x4ac15386830db6) (w 0x7ee2e681fa8637 0x17ee2be860502c1 0x95c29f85250e09 0x1f82302c55d054e)))) (q (q (q (w 0x112e10482d70896 0x1b0637f84a70e06 0x150425286050e0e 0x1b5437e82570aba) (w 0x1bfa302c2a70db6 0x1294360479d894e 0x1ab409846c18dfa 0x1f9618783548f7b)) (q (w 0x16c03e86f506e6 0x11fc24f81630f7a 0x1dac2f1855f0e02 0x4bc05784ee8ed7) (w 0x1fcc37a80d306e6 0x1b5437e805b00fa 0x1340c044ef8db6 0x34c06a86af0f7b))) (q (q (w 0x1b42408c1330262 0x1fcc277881f0ed6 0x1bfc38285c11022 0x1b6c36a844b0e06) (w 0x12da225c5e30dfa 0x99c12282b50412 0x4ac360844b031e 0x112e15386db0daa)) (q (w 0x7c4277c79d0a11 0x1b062ae8245056a 0x7b43f981171025 0x99c1018183056a) (w 0x11dc23d83690d82 0xa9c36d86d50256 0x7b442f87f2822f 0x4ac13382030306))))) (q (q (q (q (w 0x1b0615386db0daa 0x12c4270802910f5 0x142428380850622 0x207c1b983550da2) (w 0x1f43f986f50136 0x1bcc2af855d00b6 0x1b6c36a86a30df6 0x34c06a87ce8ed7)) (q (w 0x1dac3cec1330262 0x190c2c9812b0d06 0x1c1c32086290bc6 0x91415a81f10466) (w 0x181431c844b0d82 0x112e153831b0df2 0xad422582090e05 0x1b6c36a86c1048a))) (q (q (w 0xc24368444b854e 0x26c40f802906aa 0x1f43f980850dea 0x164c2f1879d00b6) (w 0x1c0c08b862d0c46 0x91415a81f10412 0x1a8c37d855f0d82 0xfb41f286db0daa)) (q (w 0x11ec1b4812b0d06 0xc6c37c844b07be 0xd1c0934029854e 0x47a042c45108f2) (w 0x1cc3f9805901ea 0x91c12280850f3a 0xa409b86f90d82 0x1b540958683107a)))) (q (q (q (w 0xa604082a70db6 0x3543e6804d03d5 0x1b4099813101a6 0x1b540148667040e) (w 0x3a014c2a70db6 0x26e03b806d00e6 0x23dc0d5832f0ef1 0x23dc01441178052)) (q (w 0xc6e07c80288613 0x4bc1f6c4b30501 0xc2403b80730636 0x1fd208bc029022e) (w 0x1b8a184c8270556 0x1c8218dc6cb0556 0x149433b444b826a 0x12413f45938cf2))) (q (q (w 0xc7a2f1c1090262 0x18b6014860581aa 0x18b4184828f0bc5 0xa6014832f022e) (w 0x9f208bc23f04f1 0x1ba213cc131090a 0x178c13c430988fe 0x121601488d484f3)) (q (w 0x6b427bc34909ed 0x9243c585570aaa 0x18b60c480e48bc7 0x47c091834b00b1) (w 0xa2c3c582b28697 0x1b060d684d08c83 0x512368c0230f2d 0x1b56146828b0f1a)))))) (q (q (q (q (q (w 0xad2186c0090619 0x1dae148888503ce 0x13de2aa84f70aad 0x178c15947798492) (w 0xe54168428b8516 0x8c0f643918722 0xdbc23745e3803a 0x7b402481b68f2f)) (q (w 0x60c0aa878d0f3b 0x129c28247cf830e 0x206601880e69023 0x1a9a410c2910561) (w 0x1562353c4e91296 0x179c1aa48278812 0x20d622e830f0cb6 0x1552420c8430a41))) (q (q (w 0x13544a1484789d2 0x66c260484f8aca 0x158c2b5873e90bb 0x5740ec882e90df) (w 0xb1c165839a90f7 0x7fc14f82b090fb 0x225602481e8910b 0x7b2455c2ff0065)) (q (w 0x22f43df4895912a 0x6140f648af858a 0x6ac25941858316 0xe920c5c27d04fe) (w 0x1b7a460c213041a 0xe92461c6ed06de 0x161a464c20b0422 0x862468c47907de)))) (q (q (q (w 0xefa46dc86d0722 0x1b9c1a6887507e6 0x3343fa48df802e 0x75424148e58192) (w 0x2be05784188907 0x176a20cc49309f1 0x3431044f98aca 0x170e2b185c28bb7)) (q (w 0x24d22dfc5650b7d 0x201c34d4621819a 0xfe17d803e8d37 0x194a17dc56d0f2d) (w 0x56c14546538ada 0xc36083830c8517 0x22ca3cbc56911dd 0x159430448078ac6))) (q (q (w 0x22ce245893a8c13 0xbaa1c6c4890719 0x4f421242eb8916 0x18de2448636884b) (w 0xbea323c45b0c8d 0x15a411442fb88b6 0x12a62b284a88453 0xcaa16cc56905b1)) (q (w 0x1e12195c04f0836 0x3d41a547858dfa 0x2de0048299016e 0x19e21a5c47f093d) (w 0x2192477c72306e2 0x124c2884865858a 0x219425c48f98922 0x162c2de826090cb))))) (q (q (q (q (w 0x162e253875684c3 0x4ca2dec0730fd1 0x1440d948fd80da 0xb7a480c4c9098e) (w 0xdcc38a42df80f2 0x1ec3e349038cda 0x132430e84fa80f7 0x1876253875489f7)) (q (w 0x16223e3c4a70ea1 0x198c0058909801a 0x1372331c1ff0406 0xbac2a7490b80e6) (w 0xc3c26249158a9a 0x7b42408364922f 0x6d60da827c9233 0x1da213ec5c11209))) (q (q (w 0x1a823b4c4f50a62 0x14943a7492188a2 0x149432e49238e9a 0x1c005800d01fe) (w 0x340a549299246 0x24ae24780070016 0x24be33b83730e41 0x24c63b085250ebd)) (q (w 0x1de249bc4a70a79 0x14b43e8477982b6 0xf1404185328fa3 0x7541e2408389ee) (w 0x75426440838106 0x219436c44f789f6 0x158c32585c290cb 0x11dc0c4811a8b87)))) (q (q (q (w 0x89c128464b856e 0xa9c242868284a3 0x24ee34789209273 0x11ea49ec443002d) (w 0x1a3c44780171276 0x110c43c488f802e 0x167a447c017111e 0x1f448c459f81aa)) (q (w 0x2c00385d69233 0x51a49dc747001a 0x1b7a4a1c00d000e 0xaa4a2c71b02da) (w 0x185428e494792a2 0x1856113847f10ba 0x18c628e863103bd 0x252638a830f0e49))) (q (q (w 0x252e15382ab0db5 0x5b442e85b5049d 0x93e11382ab08fe 0x20922dac19303d1) (w 0x1843904825853e 0x1b6c0cd86ea929b 0x254e2b5831292a3 0x2c00680070f95)) (q (w 0x48c022805892ab 0x15ac3c34045824e 0x176615385d88247 0x1f9637587e50dbd) (w 0x25524abc00b001d 0x1c2e749558e6a 0x25663a1800b001a 0x5b40ef876d0bb1))))))) (q (q (q (q (q (q (w 0x1be439c87370336 0x77e4a5873d0dc6 0x158232ec00d0cb9 0x159432c45cb8b96) (w 0xa9c3fb476d854e 0xbfc04680328fef 0x2360b687508067 0xbfe0f1879f0dd6)) (q (w 0xad24adc4d510b9 0x121437a495d840e 0x82c15a495f854e 0x15941b9864492c3) (w 0x259621a85cc92c7 0x108a13cc279025d 0x10d42ea496783b2 0xc942684969886e))) (q (q (w 0x232e1f388ca864b 0x17ea21bc43712c9 0x11aa4b2c5250a5a 0x96c2be4305860a) (w 0x14dc2a5425b84ba 0x15408f45378a0a 0x25b6036813092d7 0x130219dc33b09c9)) (q (w 0x10bc23744e58c2e 0x25c607b887092df 0x9e204fc1b9013d 0x25ce14781b981f2) (w 0x25d626a84e50ed9 0x15824bbc3970a25 0x11341c8419f833e 0x91c022497988ee)))) (q (q (q (w 0x15941bd896e92f7 0x25f600f819092df 0xe424bfc05b03d5 0x260623b847907f2) (w 0x1f3a4c1c4530aad 0x24da354c18f0d52 0x21fc1b349378ad2 0xd9e19080fd0216)) (q (w 0x144c419834905a1 0x26160b0885c9067 0x6640b581650fb9 0xf9c2354987832a) (w 0xa9c0cd86329313 0x262e1cb84788c67 0x9b2419c3c11065 0x814354498d8336))) (q (q (w 0x1aa63b384e6840b 0xb423b3c2a70efd 0xc3c44f44b5896a 0x1e7c4438270913f) (w 0x68c36c48878336 0x2646217854c931f 0x1e84334836f0ce9 0x10bc1b887128ceb)) (q (w 0x7aa3d0c46d08e2 0x2c4a142018402 0x1e563ca85089287 0x9ea3fcc16d0ff1) (w 0x1d3432e41b5836a 0x17ae25285ea8cbb 0x19e633c842f0cd5 0x264e24684890a75))))) (q (q (q (q (w 0x15242a6833909c5 0x1c00689568673 0x90e12185da89c7 0x1fda2a4c38d0a11) (w 0xdb44c4454d844e 0x104c1d0841092af 0x104607b88c68743 0x2c003800d0ba5)) (q (w 0x24ce0b28932918f 0x262628881d90db1 0x26563ae842f0e55 0x3c607880f30af1) (w 0x250a304c4d50c11 0x5b41a549978396 0x23fe10688fe9333 0x266e381819b0eb1))) (q (q (w 0x862201c29b0805 0x1c0a4cec15702b6 0x252c4a345a38b46 0x1c3e4494b890a) (w 0x231a4cfc00d0016 0xfac34348c78e92 0x1c9e393899e9343 0x26841b883eb0cbd)) (q (w 0xa8a4cfc46d08de 0x19bc27149a39286 0x258614f896089c7 0x1a0a4d2c3eb0d31) (w 0x10bc47749a787d6 0x2692477c47108da 0x231a4d2c99f085e 0x23ba4d4c20b042e)))) (q (q (q (w 0xdbc3b948ef934a 0x117c236846f1342 0x1a2421786988ee7 0x2fa4d2c679026e) (w 0x2fe08f8125078e 0x24021adc3b906b5 0xdbc3c349ab89d2 0x1cc43d487a0935b)) (q (w 0x1e864cf88ef0cf2 0x1ea639083710ced 0x23be3b088070ebd 0x267e383819b0eb9) (w 0xa7c27885310549 0xdd41bb835a89e3 0x48c45a87970c72 0x24ea1adc4a70efe))) (q (q (w 0x8621bac405053a 0x152428349af83aa 0xdec0fc85088a93 0x129c3ca49b1894e) (w 0x1d64498860e8f2b 0x219c0d949318ebe 0x137603284dc8367 0x74e14e81d30569)) (q (w 0xcaa433c94d0ced 0x6c019432b867e 0xcfe067859e8067 0x9ba2cfc2111351) (w 0xa9c138426f854e 0x9ce153827284e3 0x1e7a136c2a704d9 0x9143bc479f854e)))))) (q (q (q (q (q (w 0x13c60ad84f08ef3 0x2da255c2cd0955 0x99432540b782b6 0x232e22d88ca8c97) (w 0x25ba408c5691021 0xa9c443445988b2 0x25362b58956910f 0x20ba4abc5691361)) (q (w 0x56c3b4482f91f2 0x12a615384a88ed3 0xcea0a1c14312c9 0x5044c3433b8916) (w 0x1fe615587f892cb 0x235a354c48b0d51 0xa9c17f48d7854e 0x1f760a087dc85ff))) (q (q (w 0xc120cfc2a7033d 0x158c2a443058ad6 0x252e2af894a8a93 0x942457c2c9115d) (w 0x15ac4654251854e 0x116e22d894c9197 0x26324a6c5671321 0x12340a1496f854e)) (q (w 0x12362b286448287 0xe82322c8f91065 0xdc41aa43a188ba 0x24c649887529067) (w 0x1a0a4c3c5db1345 0x1e7a4c6c667026e 0x1cb21ccc0ef0732 0x2646394866b12ae)))) (q (q (q (w 0x19ca4d1c4d50e71 0x266e0cd899b03f2 0x10824d4c9710f95 0x201c2c544218096) (w 0x22f423d458b8172 0x11dc1fc820e9363 0x11dc42985569367 0x26d626a881090a7)) (q (w 0x1872254c3730951 0x20ba2c5c0b90b16 0x22ac076486590ca 0x162c47748ab88f6) (w 0x1fee14e87fa8b17 0x201644a8805036d 0x6823b2c7650e75 0x19c200cc49f0032))) (q (q (w 0x25620d0c75303f2 0x231c494853d094e 0x12a60fc84a8912b 0xada3cec79d03d1) (w 0xa8442948ef8406 0x120c2ac49b788a6 0x114c1508479056a 0x26ee0a384fa9373)) (q (w 0xc92459c2391165 0xc0c0724325835e 0x7343b4430381d2 0x18ba3b4c9ab10c2) (w 0xd8416282cd0682 0xdfc03543418d72 0x7344d5406b8596 0x117438d437f90c2))))) (q (q (q (q (w 0x117438f46b98e52 0x117433549bd8e5a 0x112c22e860a8cd7 0x182e08588028897) (w 0x2a4dfc07d0b11 0x189a0d2c663034a 0x1d1c3a7892309aa 0x1802313c4a70ab6)) (q (w 0x143a300c6bd0922 0x5a248c4910926 0x117437b49c188f2 0x117439149c38dea) (w 0x117436449c58e62 0x19ac33446c78d8e 0x1a841a282148cd3 0x2474194421588ee))) (q (q (w 0x30412b82508653 0x1d0c31387488cd7 0x225431d82288c4f 0x1d243a7874d0e8e) (w 0x18ee0af815902ba 0x1d0c3a384a70c11 0x18263a4874f1246 0x12a2364c55b10d5)) (q (w 0x43413c44a980c2 0x1d3e06a893484f3 0x1b7a435c0f51159 0x18ec1df489591be) (w 0x1104214855b0c02 0x17fa1dfc017087e 0x3f426888e903ce 0x42c20d83bf05b6)))) (q (w 0xf4c099812f021a 0x223c220825f0b82 0x1caa1dfc01707ea 0x24821e9c71d08ba) (w 0x270444a83bf0cfa 0x3bf802e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,1835103),(12,59485062437019639940388342522091995207),(20,1515583),(21,95663820357678),(25,114910240563337),(26,8597119583838369095820),(28,9335110972568891982024),(31,9335137988668561154249),(32,129660024460957366941220875),(34,8117486230121823240336),(51,38689795655751236521017400),(53,9335137994165448188104),(61,936862533691826311),(65,9335133493863080427697),(66,123708816982164),(70,1053900590612340775),(74,1139513520330776700),(77,96217066496016),(79,117581687070618017579352148),(87,14832787611),(88,139104395952333),(91,12147908752),(92,4722834908913844338744),(95,6936786504320315179148),(99,3416435),(101,99516138291340),(104,132506721296433),(120,122407096840672632358789126),(126,8670987639222433071242),(127,1134987379708313724),(128,125359426765004),(139,6936818046562083356826),(141,995414277253963912),(145,3579091737048506679328),(149,12416393279),(154,1135020363647705166),(157,80273610948643),(159,12685041810),(161,4612212995665527406632),(162,8412526042313250930856),(163,94018043199622),(164,1253523),(165,124804368777350),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,99515601338502),(176,194621209362531),(180,139103322202320),(184,11275657350),(188,102815746965650),(192,96218677174414),(194,128104850071694),(197,6936818041062713122950),(200,15637733510),(206,1693417238075727897),(207,4722789854223926640666),(208,1080943082251624495),(210,8412526041763025109131),(212,129205167038618),(217,102266259734699),(218,8633923006042299809964),(219,1053944578930204810),(220,1540283),(222,16443211957),(225,16980386008),(233,14765367444),(239,70730425426523139606970415),(253,153824246902122092289668271055942659096593),(256,788225053955334286),(258,9335137971074227364009),(263,1085492869623152852),(266,1139536065151598801),(271,12765709902292852490266),(276,14020088509202183315548),(278,103916332540050),(279,12483723443),(280,12081062034),(282,9298244509318241714379),(283,1085495067505197165),(289,1103507265045233832),(294,307039356319764441765379637314),(295,284758853980834193189330411567),(296,11437499272096421175318),(301,15089887043596923011106),(304,247605237042488134778759692312),(310,1414163272303001642),(311,1414163272303001626),(312,1414163272302936090),(313,1414162721943142426),(315,16175136941),(316,14698381499),(318,1062978719307120844),(324,1058460275534569670),(325,1139542659670909103),(329,8412728729038447321295),(337,139100771729578),(338,139104597401773),(339,516155),(340,101716638163114),(348,1085492868750647503),(353,14794739153262386675778),(363,132506453811420),(364,500916249433730844048614312445708524388418),(365,9298240006267967611082),(367,132505044328583),(373,309520375071023889232731373602),(376,10402971702),(381,12987016787981905813536),(382,132506990485680),(383,11142887295272188502030),(385,55616786497414924738887814),(386,7708187196958208501421860941693008),(388,63229100056630),(389,132505044336841),(390,128657558978707),(393,38689205319407381120532512),(395,12175256455500821782538),(396,13893157003),(397,123156980039743),(399,1532054),(402,1058470171944280203),(404,8634067138824709480654),(405,128657693171867),(407,1532051),(410,83019638186038),(412,4237315833064222388369022851401518292576829506),(413,307042076882487431396084695084),(415,10134568984),(416,8892384605701536342214),(421,13208386729564038815782),(429,1427416491703743773802302448262377347960258592),(431,113809252540462),(435,71032804635591001771557038),(442,1053946227929063530),(447,76473450479738993235148974),(448,7379494858986439647366),(450,6973698007416066719880),(451,1058448728716075162),(454,309519165997612314212440637474),(455,125359426871496),(456,1026944424327389329),(460,11142315338119512449051),(462,851283146058317978),(464,57491443542417847953778846112267059206),(466,98967590600758),(467,16174743697),(469,132505715417263),(470,96218677100678),(477,125359426863323),(479,977395482174750815),(481,120960977551507),(482,139104060145844),(484,132506990739631),(489,1053962173397418079),(490,114363102445743),(491,8670987648019868237962),(492,82469412519982),(502,6899847980176555196550),(504,123709823770769),(511,14351864145614343323654),(512,11812544665),(513,16980025497),(514,1482905),(516,139103523545288),(517,94906986144187786790887450),(519,1417361),(520,10067517579),(522,114363102011446),(523,125359158403281),(524,1135037413930541228),(526,1507509),(527,12684951606),(528,8117553796209653702795),(529,846779546095444138),(530,2089335797133173826439968242941962),(539,122408351372412926619615298),(540,247617025508246573941046968386),(541,129207382007947),(542,1026944424931451080),(549,1135026966690177119),(556,106390084321065885076029457),(557,1585320401323024457),(560,13892788359),(561,8117486211428514922634),(563,101716369547318),(576,15637995687),(577,130307833077937),(578,1531967),(582,37783101309054662612598832),(584,16175112400),(587,1630361895557636173),(592,1612350795918393382),(596,37783101309046414865981457),(597,8892389116998885998797),(598,1008889339457912928),(601,98416425255046),(602,8892380107599735521449),(603,16108036264),(604,15638003880),(606,2292177235514390813459393577926673),(613,71032804635589902595661994),(622,14698029195),(623,103366643843242),(625,810742502202146832),(626,1914089222441812010),(627,13429788193594314162220),(630,1085496717980573866),(631,111228038169864184105746480),(632,16980467885),(635,9298240006267967250602),(636,13577366650333239574576),(637,9298240006267967209642),(652,16174776465),(653,8633913992244431536262),(655,1878064824006098994),(660,70730204160225930346872970),(663,114852675792886373519163437),(664,134706013634740),(665,16443408564),(667,7708226811946787223634977770381360),(668,38689906390261073732845630),(676,7464236253308889878523228207841314),(678,38689869402176441069002778),(681,139103993299117),(688,237503102304318),(695,2941243),(696,11437260579115939078166),(697,13097638680886774136866),(698,8892375592454631850127),(699,12550750362),(700,14942159955973048975366),(701,15089733908562725388294),(702,15089887040847405711394),(703,9335151504965538218171),(704,129204361674891),(705,1914089222441615402),(706,3547451),(707,1026944424327389391),(708,788210208669253766),(709,76171181649389453847281720),(710,3350797),(712,1008926723457204320),(713,138548129734672),(715,15347970318344586051598),(718,14647165183078376472610),(719,98967925956720),(720,13892796561),(721,8855274904080005603375),(722,11745312907),(723,129206173646957),(724,13208332681418425950255),(726,1794198),(727,166584602312766),(728,3547439),(729,138554573168849),(730,96768768655403),(731,113813011087535),(732,684627416971264024),(733,3547447),(734,1433739),(735,14020088508102268911676),(736,227),(737,4612203984067756539964),(738,279805582334340743224279556113),(739,80273610948709),(740,14647165200672710262850),(741,38689094494803559316799526),(742,14942313105852063088706),(743,80273610948710),(744,80273610948722),(745,1080944184179867760),(746,15052993570294320398402),(747,1053922586415644778),(748,11437499272096421175334),(749,1026919683100868776),(750,1032508187134746197703323435050),(751,3449191),(753,96768768532615),(754,3481935),(755,3514703),(756,67705232991777178549624849),(757,132502963167313),(758,3416411),(760,3514715),(761,2072633),(762,4612122917624927993888),(764,1080926589241925649),(765,282281160255261575416230772770),(766,3514721),(770,1532039),(771,123151745146919),(772,9298240005718412066896),(773,14698537099),(774,1695883),(775,13651113095330943262770),(776,3383667),(777,2973999),(778,287236849716500806075570118703),(779,3481963),(782,7651336297),(783,111225898279992691517685777),(784,10268844167),(786,132506722107567),(787,76171182126845231853404240),(788,3481969),(789,139104060407989),(790,6789199049178161004692),(791,1085497267870892232),(792,2353044269853599608671035514503206),(793,38689574254271261716135983),(794,13577366650333306880080),(795,259998541189180248672323338274),(798,316947712484917913868309037088),(799,1103507267595632840),(800,12550840490),(802,1085489020795486384),(803,12322934001327489499150),(805,123709555024025),(806,38690238436163497690366014),(807,13577312604388730871887),(808,97318524043280),(809,111225787599529900205940815),(810,15200693646216236204092),(811,230906032537662),(812,233105055793214),(813,235304079048766),(814,98967590600818),(816,1013422079767593006),(817,1026919682966675598),(820,981897978128883728),(821,11437814574651831443511),(826,1080977169931051089),(828,9298140877039728304144),(830,125908712800351),(845,837768498281513023),(846,14698537105),(848,125359426838732),(850,1228827),(851,1139543212648267957),(852,307042983687456028022492430370),(854,8633913992245169840270),(855,837749804301860927),(856,125903880405126),(857,11745280135),(859,1163291),(860,119860592689247),(862,9298244509318241714380),(863,139104597409979),(864,1058470170803527855),(867,981897980142149678),(868,37783211994028203062296632),(870,11745304711),(872,8670811983991209574535),(873,14698094739),(874,68915745429568572125208746),(876,9298244509318241452204),(915,981883686357368922),(935,1187975),(946,8855446057364291846193),(947,227057741840443),(948,9335137998015013798062),(949,1139513521807245455),(950,1909594969065898043),(951,76171219020309195453202601),(952,123155503693913),(953,7140002453969533068627279159722016),(954,3449209),(955,13892722715),(956,1139542662825058485),(957,279805582297442751477300068377),(958,9335110972568556437704),(959,227057741840446),(960,129207784030347),(961,4722888952109372784696),(962,837768498281513018),(963,38689205319405182097276960),(964,3481959),(965,102816753819818),(966,101716571013289),(967,13892763783),(968,1026940026280878283),(969,1139513522142945450),(970,38689795655751235984146480),(971,4280153588489666625598),(972,91277699689437103546294314),(973,10134642830),(974,8633913992795529773222),(975,11142315338119512449038),(976,58491143521560541045309085747474317344),(977,1711436585125765173),(978,102266997989522),(979,842269349196808334),(980,927820695726727249),(981,139102986125452),(982,1139543212648317130),(983,129207314800775),(984,123709018415257),(985,132506252411087),(986,1261721),(987,1253518),(988,13892968602),(989,123705326993544),(990,788215157075591307),(991,132506252411081),(992,3449143),(993,11208343687),(994,113810997600406),(995,128650444619881),(996,981864992377716826),(997,1008886590141939808),(998,837749804301860922),(999,1053944579802652841),(1000,20771560723676335863078944001633878050),(1001,1482928),(1002,1139536065151566031),(1003,129207784136843),(1004,1139536065151492249),(1005,1139536065151606984),(1006,2028404386284037923462673126735878),(1007,16980345005),(1008,8892375604000980631728),(1009,3481903),(1010,827014676003563426205791600654),(1011,1163399),(1012,1163403),(1013,7822338331537795268742),(1014,14765744338),(1015,13872528066311206142008),(1016,16980418780),(1017,837765747757408319),(1018,80273610948662),(1019,4722789854223926706202),(1020,38689426680315922522431502),(1021,1433773),(1022,16979976365),(1023,9335079442422691348680),(1024,3416445),(1025,13892796555),(1026,8633913992795529765030),(1027,4612203984067488104504),(1028,14315123807345938333762),(1029,1163318),(1030,16980418748),(1031,1135006073687965820),(1032,1657386792527913008),(1033,1261715),(1034,102816686686381),(1035,139100771729562),(1036,7969898747490334834833),(1037,1058448728581857446),(1038,1062978718233223343),(1039,1794195),(1040,139100771778736),(1041,15033442358),(1042,16980517037),(1043,1139540463399272636),(1044,927821796849270862),(1045,8634085096041432768608),(1046,15033442406),(1047,132506990280872),(1048,16107962497),(1049,100948885029553636389298190),(1050,38689574240771459292577806),(1051,8043708237934213775455),(1052,134702792384664),(1053,309519165923816336767138267192),(1054,12416557208),(1055,1794190),(1056,1896078671618916402),(1057,3449203),(1058,129207784259693),(1059,1139544862318485692),(1060,14020592919508079771708),(1061,8634062630277010899082),(1062,1261591),(1063,37783101309060161110409278),(1064,119852807610407),(1065,1139534415548350644),(1066,13651108582383788974135),(1067,12617941144),(1068,1794201),(1069,1163287),(1070,13355929156955920621615),(1071,147),(1072,1139543212648317098),(1073,1062963873080819824),(1074,9298244509314483323048),(1075,927820695726317583),(1076,102816753819802),(1077,990908476455805068),(1078,1085492869623087313),(1079,16913268865),(1080,10335953035),(1081,91277847263391892178780174),(1082,119860592631862),(1083,55617118538808251510825103),(1084,981897978665754648),(1085,1085471425857691816),(1086,1080981022584717456),(1087,129207784038539),(1088,10335936647),(1089,1053944579265749130),(1090,139100570378413),(1091,32340979549718945017839630),(1092,8633913992245169733770),(1093,9335151511563212128460),(1094,15101264077),(1096,139102986403957),(1097,499769),(1099,103915594293390),(1100,96218677321870),(1101,14765162635),(1102,1139540463399436500),(1103,109411771653779054783848495),(1104,10403078286),(1105,3416427),(1106,1507501),(1107,125359426855066),(1108,15101296841),(1109,557138306461838821665126088838),(1110,990908476590063756),(1111,132506252288153),(1112,123709823754385),(1113,20771479616320841815933116225465679906),(1114,38689205319407381657403424),(1115,38689094629935189986885658),(1116,132506990739625),(1117,13356005721448725102666),(1118,1026944424662892697),(1119,76171219020335037466517712),(1120,132503232192566),(1121,1080977166776803382),(1122,13892763793),(1123,1080962878159519856),(1124,98967925956662),(1125,1585320400450560032),(1126,2072760),(1127,228707009282110),(1128,1026944424864325839),(1129,15101173905),(1130,1532088),(1131,4722789853673566847002),(1132,15101264085),(1133,564568667813847565138505597096),(1134,1441849),(1136,38689094494807957900247062),(1137,1139536065151566024),(1138,84122774093878),(1139,499761),(1140,16174940329),(1141,12617998506),(1142,15101296729),(1143,12349464745),(1144,2515308503280075497729613917339700),(1145,1612350795918622790),(1146,15101198425),(1147,1532046),(1148,16175112368),(1149,132506722107537),(1150,11745280145),(1151,1974445),(1152,8707921672960638042284),(1153,8265069165717538734161),(1154,8707921672962785788108),(1155,12013715603),(1156,564555066033151200969620537478),(1157,14698274955),(1158,12550815898),(1159,1532082),(1160,1228939),(1161,139104060407995),(1162,63140926257731936747019487634086232098),(1163,13355924648408021327914),(1164,1049453076279591087),(1165,120960976576539),(1167,1228815),(1168,125359426871513),(1170,8670987648019868516461),(1171,1540153),(1172,1135006073687965813),(1173,124806650757288),(1174,12617908281),(1175,927820695726858321),(1176,13651725653608265285682),(1177,152463948567078497995445275019153089290274),(1179,1693417239149862968),(1180,10201063448),(1181,1053941280395296874),(1182,14832853087),(1183,1080965077316993168),(1184,16174768301),(1185,1026919682631098536),(1186,113254932537383),(1187,102266259095598),(1188,8265123242997524987979),(1189,1425471),(1190,14020088509750865256508),(1191,8117522258919379107980),(1192,1053944571010342955),(1193,3579091739247529934880),(1194,1008905284121591904),(1195,13577312601639481630737),(1196,98967590600806),(1197,109412398870107956040917039),(1198,12617900177),(1199,13825065023),(1200,16979959953),(1201,309519165923775795572653817873),(1202,247607957310063223079140941863),(1203,8744598960837414461610),(1204,123315045737123898500644930),(1205,846761402274291851),(1206,11745312913),(1207,11585037196439035723823),(1208,1187979),(1209,187),(1210,37783101309056862575353898),(1211,1085497267669303441),(1212,1026944424595824785),(1213,66498447197165125025235088),(1214,15637733519),(1215,96768768688143),(1216,1026944424863801489),(1217,139104597319868),(1218,896375582583995310105178890287),(1219,9335079424828491792552),(1220,9298244509318241558704),(1221,132506252443793),(1222,6862873421734660751393),(1223,623994626214584604382704558251),(1224,111230030823565154772009007),(1225,206716776783960),(1226,9298212975316300472413),(1227,1026919682966642856),(1228,108203104088588605979025455),(1229,594281947880267333963476230187),(1230,1080963428250927248),(1231,9298212957725321977899),(1232,927825092632322126),(1233,8634085101539662078048),(1234,76170370100764090078830625),(1235,837753100084912186),(1236,1008886590611701856),(1237,76473450479738993033724076),(1238,316946805790553200696800821280),(1239,8855504605810728960144),(1240,1026944424058912921),(1241,1085492869623152793),(1242,13577366650333239762992),(1243,16980385972),(1244,16980459745),(1245,623994324019996159026714984582),(1246,1080983771161690207),(1247,932341339932147846),(1249,981897980947456058),(1250,1135026966690234463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f221fc47b002d 0x2bc09745ff819e 0xefe1df843e8c03 0x5c31dc38f08f1) (w 0x225606a83dc911f 0xf4446242e385c6 0x4ca037c06f06ca 0x24fc03e83d507a2)) (q (w 0x564248826700de 0x10fc1fa888f02be 0x26ea037c3bf002e 0xb8444a415182a2) (w 0xfcc16383af106e 0x117439742e1802e 0xfcc21f43bf8e42 0x542037c06f002e))) (q (q (w 0x19f41c741518296 0x63401943d1802e 0x33c3db87bb01d2 0xf56037801708e6) (w 0x5c239860107b9 0x1ef42d2443f80de 0x12f443c445d80e6 0xb8422e80cf0d8e)) (q (w 0x19a421f80c101a6 0xe4c1ca82f5137a 0x21d41e986b907a2 0x5a170c06f002e) (w 0xfd423b43d188ee 0x26f41ef883a88bb 0x5c12f82d708ee 0x21d433e806f06d2)))) (q (q (q (w 0x117400b44bd938a 0x34c06a883688bb 0x21e410a84bc8c03 0x1bc00b86b908ba) (w 0xb86170867d07a6 0x1a821e9c453002d 0xdf41b483df0c4e 0x12f603780170712)) (q (w 0x1a84313c38f08ed 0x1bc00b838306fa 0x1bc1c487490f77 0x146c09847bd802e) (w 0xda42e2483780fa 0x18243dd45c580de 0xda425e83d10852 0x1bc00b82e10712))) (q (q (w 0x182635087d4897b 0x1eee03e87e7106d 0x11fc3dd85c50cc1 0x1d0c337874d0d7e) (w 0x125424986e70e8e 0xdf43de84bd0c12 0x5c17083830716 0xf2c19442e180de)) (q (w 0x12f649e82e08653 0x1bc25e832907a1 0xa4c00b432985c2 0x1a841e8429380de) (w 0xa4c037801706fa 0x146a149c2e10652 0x4c4099810d01aa 0x11fc2e286cf00fa))))) (q (q (q (q (w 0x1d24337865d0e86 0x5640ae86e70e8e 0xe241c5829302be 0xb8403780170652) (w 0xe4c2d9827c8527 0x5c149867d071e 0x5c221806f0686 0x132c077840a85c3)) (q (w 0x1474060847d025e 0x16ec2c2861104a2 0xfbc29f86430c72 0x112c11383d107be) (w 0x5c2ad825f077e 0x21e4170829300de 0x9464e188750cfa 0x9441e883cb0fd9))) (q (q (w 0x21fc098425185c2 0xe3a194c7d705c3 0x1b2425389bd0726 0x170435c890509a6) (w 0x1bc00b84290686 0x21d412f867d0526 0x784300891e8717 0x64c0d885b103f2)) (q (w 0x190c4de86690d8e 0xe441a2881d099a 0x1a843c8853f10da 0x157c2ad83df07de) (w 0x19f4149806f002e 0x112c1c583d10896 0x271443c887504be 0x6c40a3438b84a2)))) (q (q (q (w 0x34c149813f0502 0x9e40978131003a 0x436128838b021a 0xc8c09980d302a1) (w 0xef416d82e306ba 0xe2414984770b0e 0xdf4350806f002e 0x1faa09fc01700de)) (q (w 0x1f1419180d301aa 0xb3c24984fb098e 0xa4c2e0813f02ba 0x4341c1838906fa) (w 0x1e3a086c06f002e 0x1174086413f81aa 0x4bc08983d48363 0x43608681b1019e))) (q (q (w 0x1ba073c11301cd 0x6c60868017042a 0xbd421f83290c01 0x5c0d887db0b82) (w 0x19f4149810d00de 0x11043f883ba8363 0x6c60d88017021a 0x182210ac3d30219)) (q (w 0x8543f8806f06fa 0x5e00b81b1021a 0x1be2b485630ec1 0x43627c88e70b7d) (w 0x7920d8c7bf071d 0x85600b816d0b5e 0x9461a183490c5d 0x175a13cc2170fa5)))))) (q (q (q (q (q (w 0x2a43d2428192e2 0xa4e0e681b28153 0x1cea171c0170ecd 0xdbc39643439346) (w 0x994477435d8e26 0xe2e1ca847a86fb 0x1d621cac4e905f9 0x15ac38a43bb8ad2)) (q (w 0xefe2b58954877b 0x66c1e5c56b0e71 0xf4600b8269128e 0x1f6a1e9c56b0e49) (w 0xa8440643d587e6 0x19c40b686648817 0x112e07c87b4887f 0x1d6222ec2090569))) (q (q (w 0xd641ab830f06de 0xd0c39f447d802e 0x1d4c0b686ec8687 0x132e00b88b6897b) (w 0x11c227cc0170c79 0x5c2364471802e 0x104e00b841288db 0x11aa237c01708dd)) (q (w 0x5c1aa446b802e 0xd5e00b835686ab 0xd621a9c01706a5 0x5c45a4359802e) (w 0x146e00b880689f7 0x238229fc0170ef5 0x5c3bf455b802e 0x16be00b87828abf)))) (q (q (q (w 0x195a2b0c0170ac1 0x5c46745b3802e 0x180600b865a8b8b 0x235a304c0170cb1) (w 0x5c0154611802e 0x18f600b87868057 0x14e2321c017109d 0x5c1894539802e)) (q (w 0x195e00b87968627 0x193232cc0170fc9 0x5c2e1464d802e 0x196e00b87f68b87) (w 0x48a330c01712c5 0x5c4a94123802e 0x19c600b876c8cd3 0x18ca33ec01712e9))) (q (q (w 0x5c2464633802e 0xc1600b8304891b 0x1fe22e5c0170b95 0x5c0cf46b9802e) (w 0x1afe00b8772833f 0xd6a2a6c0170a99 0x5c2c5435b802e 0x19e00b80668b17)) (q (w 0x1e82363c0171065 0x5c05c46c9802e 0x1b3e00b89ac8173 0xe3a00bc0170f29) (w 0x145a392c4790e9a 0x1cb60aa81870832 0x7aa3a1c01f02e1 0x17523a9c1e912fa))))) (q (q (q (q (w 0x17421f1c3e307d2 0x1fa409980d501a6 0xdac216846e87d3 0x4bc07a85d08ec3) (w 0x17423b3c4110c42 0x17da3b6c06900ca 0x1dee23587738abe 0x1a5a3bfc2490aad)) (q (w 0x25c433b8137019e 0x33406485d08f07 0xa843bf88568193 0xfa23cac8cd0f0f) (w 0x1a5c09b86770eda 0x1e0e06987830192 0x19723cbc2110cb9 0x4ba3d0c26504c6))) (q (q (w 0x10bc3bd47bd8f06 0x3ac3b183df0ace 0x169c3ad40eb919a 0x1e7c28383070326) (w 0x16c431186c703c2 0x15842af81f90bce 0x23fc2b5875f0c02 0x1c843d480eb0f42)) (q (w 0x1e400d82a70dae 0x1c14397867700ee 0x3e407d87670ba2 0x4cc023805b01ea) (w 0x4ca075c7830f7a 0x169e09780f50eda 0x3ac34b81370cee 0x1e5c15b40eb8f06)))) (q (q (q (w 0x47a363c40f083a 0x782044c089055a 0x94c2ce896503ea 0x156c3f185bb043a) (w 0xaac2b286710ac2 0x262c08e809883eb 0x7d4382411d872e 0x63408e828f0ebe)) (q (w 0xa8432e876302e6 0x1bbc04482b50fa6 0x1b43b686d70142 0x1c443a5805b0252) (w 0x95c060840f0d76 0x166c2d383e90d8e 0x204075873d0272 0x28608a80928113))) (q (q (w 0x11e208ac08f024d 0x3ac39e874d1242 0xd1c43585d0823b 0x1a841f7807300ee) (w 0x105c075873d07d2 0x1d5208ec74d023a 0x16c2b486ef0d72 0x47436b81f907d2)) (q (w 0x1d6a08ec0890cee 0x1d3416b4127899a 0x3ac39e811d0ebe 0x4e610986448253) (w 0x78c2a781bf1265 0x2e42d8864903c2 0x219c35c85610abe 0xaac2b186bb0e96))))))) (q (q (q (q (q (q (w 0xb7c18c85d0831b 0x1b5c28784d3031a 0x2dc3e981f10412 0x97c09c865d0466) (w 0xb9c17b83010dde 0x11cc229838f0ec6 0x1d7c47f81290852 0x1cf43a683df023a)) (q (w 0x47634b808901d6 0x1d8c2b2861d0c3d 0xa0c48a412988a6 0x4a40f881fd056a) (w 0x1c442af86230c92 0xb9c21486770d76 0x1d8c2b2874d071e 0x1c84075873d08a6))) (q (q (w 0xa9c24287048253 0xe0c3af81290273 0x11dc23d838f0362 0x1cf43a68089023a) (w 0x22bc392408981d6 0x47604480eb0e7a 0x4a607480cd1155 0x47443683f90c4d)) (q (w 0x3ac39e874d115e 0x39c23b411d8112 0x1d8c246812681cf 0x105c3c888530ebe) (w 0xda401980e707f2 0x4ac0aa815b0e9a 0x72c0ea81f1025e 0x3ac39e81330112)))) (q (q (q (w 0x12bc3e840e7823a 0x2e42d783b50962 0xcb439784cb0ec6 0x22f421e84290fb6) (w 0x11ec3d8847907be 0x3bc14e82b501ce 0x1c443a5874d025e 0x6ec075873d0d76)) (q (w 0x2242b4812b04ae 0xad2073c11d0ebe 0x56c14f84f10106 0x1c1408481a88107) (w 0x1b5c0b581650fba 0x1d8c086875b0b02 0x192412981630106 0x15842af85bb0c46))) (q (q (w 0x11ec21483690ab6 0x324070803708ee 0x1bbc2b480e70182 0x1c443a582570256) (w 0x1d7c04480eb0e7a 0xde45281bb023a 0x22f406f84511135 0x21c42d282190c96)) (q (w 0x1e8415b874d01ee 0x474075873d006e 0x46a041c0890192 0x11dc23d864b0066) (w 0x39400d83808067 0xe1200dc65d0496 0xcc1fd801b0312 0xacc0418133025e))))) (q (q (q (q (w 0x1cf401b87a1056e 0x6e200dc08901d6 0x5ac3ee4033852e 0x20e0cd8610806f) (w 0x212a044c2e507b9 0x2a06fc10f0156 0x3860d587a71132 0x262073c2450aad)) (q (w 0x242204cc1d103ae 0x18c2005c00b000e 0x3ae2ae816d044e 0x43e0e481c104e1) (w 0x238a08dc39108f1 0x1ae436d411d8f7e 0x209a093c2ff0dfe 0x18a4304412b89d2))) (q (q (w 0x69e0d38200831b 0xada0d4c51f0b89 0x6b410484230daa 0x6ee19084268373) (w 0x26ca0e0c5830c11 0x11b20fac8af071e 0x185c30441fd885e 0x15942af86548403)) (q (w 0x1d0c0f4427189aa 0xdec23742ad83d6 0x1f6c1fd838a85bf 0x259c36c42e59302) (w 0x1e3415b42f78a22 0x702156c209055a 0x40c48641c1861e 0xbde4c782f68207)))) (q (q (q (w 0xc6615384850db5 0x78c0f2899b0b45 0x15a43f786e88703 0xacc0c38996870b) (w 0xd1c09043b5856a 0x1fd2090c46308f2 0x1694097807701a6 0x1dc3f343f98262)) (q (w 0xfe61fc82f107f7 0x20fa211c8e5025d 0x1494326442780b6 0x11be1c9843c88c7) (w 0x1062100c2010989 0x952239c1d90aa2 0xac0f48163109a 0x153431985bb01de))) (q (q (w 0x132e11382a70ac2 0x133643788251061 0x147228fc47f0e6d 0x171439f80c70a4a) (w 0x9ec10d84cd078a 0x8341a1427b82b6 0x17142aa88a310ba 0x1be40ad84cd0a62)) (q (w 0x7440ea81cb04f6 0x1cf20e5c73d0e72 0x1b2c18d81cb0a3e 0xad40e5c1ff0e72) (w 0x1ce426586e283ab 0x73414181cb099a 0xa3426f41d583aa 0x9ee0ea86f902b6)))))) (q (q (q (q (q (w 0x20bc23f83430981 0xc6c2e288a30e6e 0x7340e781a3078a 0x1be4266827b0326) (w 0x1ce40aa815b03aa 0x18420e5c73d0396 0x92432e41cd844e 0x75615a82b3030e)) (q (w 0x9fc46688690769 0xed213dc0f9052e 0x14fa13fc2b3047e 0x105c322428d86de) (w 0xc6e4158736852f 0xf1633a89030e75 0x1be2265c1ad0991 0xf461e884cd8ad6))) (q (q (w 0x140a26fc207056d 0x1622174c2e905da 0x4cc05380250fd2 0x962db807d0f72) (w 0x147e3e680230f1d 0x4cc02780230f99 0x8e03e82a70f72 0xc7420e829912f5)) (q (w 0x8c0f780511106 0x1f437e866303fe 0x1ee2011c2a7040e 0x8a18ec07d1142) (w 0x1f437e8663016e 0x198a011c2a7040e 0x81c03e86fd016e 0xda427740b7854e)))) (q (q (q (w 0x17bc099862900f6 0x13c37b87cd0826 0x2dc3dc80ef0836 0x82438180230852) (w 0xc1c03e855d03e2 0xa9c28f4023854e 0x8c0f5805103da 0x94242831d00fa)) (q (w 0x1214361402392be 0xc6415382ab0046 0x962b488c68047 0x1d8a027c563101d) (w 0x15ac33640518ac6 0x11e401f87da816f 0xe2424887d502d2 0x5a61c48490807f))) (q (q (w 0x1f82277c15b0f25 0xb2c25544b5896a 0x111e22380b08957 0xb7a28fc2ab0f31) (w 0x159c0fe42df8ada 0x37e00480de83fb 0x22fa14bc8f9052d 0x124431745318922)) (q (w 0x14fe40688268923 0x94227cc56b09f1 0x63c3964251858a 0x5e2b480168aa3) (w 0x382044c0cf0111 0x1bc2c540e18212 0x16060d681ea8acb 0x852033c56900cd))))) (q (q (q (q (w 0xb3412842158556 0x118e2b1846284a3 0x3822b6c56d0d9d 0x98c00340e180e6) (w 0x20f440a400784ca 0xa1e143852e8b07 0x1cc20e7c1cf105d 0x225c15a452f8ac6)) (q (w 0x158c383458b83fe 0xa4440689868b37 0x2fe02180be8b4f 0x16ba2f7c5690e05) (w 0x1dcc35f462f84be 0xd5432389028c63 0x191e21787228c8b 0x1c4a146c25f0519))) (q (q (w 0x22cc4a646478c8e 0x11d2326c3e107ce 0x1c0a23ac49107e6 0x1a844bc465586de) (w 0x14a233ac8d30202 0x14cc2aa45298006 0x1b0e18783548d7f 0x67a31ac4d50c69)) (q (w 0xa8442b46c78336 0xb1c299888a8d97 0x6424e4533858a 0x39e12480e68033) (w 0xa2635083cf0511 0x5de0be8177093d 0x5f6380847f0dfd 0x14a2184c3090dd5)))) (q (q (q (w 0x1f40f783ad004e 0x7be0cd851e804f 0x67a1e7c5c109a1 0x4b224fc65b12ca) (w 0x18f2294c069019a 0x20fa32dc371026e 0x1422367c0fb1102 0xc043d9418d831a)) (q (w 0x1d6a25bc4b70972 0x1b563aa8763136a 0x49236cc2b90681 0x15e02b81db0692) (w 0x2ae05580a70375 0x17dc23584ff08c5 0x6ac1ce41258abe 0x3a070c18b01c2))) (q (q (w 0x34c06a833f026e 0x169403b87cc8317 0x35435741ab8262 0x6ac3f980f70266) (w 0x252c153848510be 0x76e20e87848377 0x1f4c4a0818f0289 0xbde17b88f9056e)) (q (w 0x4020e7c1cf0ea5 0x1c121a4c2d708de 0x197444f829911d6 0x1944108820b0dae) (w 0x7c42838661125e 0xd3430486170c52 0x4e426a81c10326 0x10a44768564873b)))))))) (q (q (q (q (q (q (q (w 0xad412b82830b7e 0x1714400839d056e 0x1443b1875f0272 0x123425781fa873b) (w 0xda41ef85410a5a 0xfc423c84770cee 0x10a4219843102e6 0xa742df82710cba)) (q (w 0xadc15a82570506 0x1d2c38886bb0fa6 0x16cc3ba85c51002 0x7ee3b180510272) (w 0x1c840fd81f10da9 0x182431484bb073a 0x7ee3af80510272 0x125c26181970285))) (q (q (w 0x129c25784390662 0xa3c13887050772 0x7c40bd82b50506 0xda42468643021a) (w 0x7ec397844308f2 0x171431486171002 0x1d2c38881390c12 0x1d7c26a805108be)) (q (w 0x217c2e8410d8ec6 0x24bc0a1c74f12e2 0x1cc2e841fb869a 0x4142bb427180ee) (w 0x8fc20e439d8462 0x9d413f439d873a 0x9d6487874d073a 0x12d213fc247023d)))) (q (q (q (w 0x4e42b0439d8426 0x7560ea855687e3 0x14415088ff08a6 0x1d7a218c56b0e7a) (w 0x10c621884338ad2 0x15e408786031309 0x3bc30882250fba 0x59402d805d0262)) (q (w 0x172c0f781e102d6 0x1bbc3a587110d76 0xfc42c285b10336 0x17609c86090c2e) (w 0x1f740b5805f03c9 0xa0c31986c701e6 0x7c40fb81f3056a 0x4e43a5871100ba))) (q (q (w 0xfc42d8819b0dde 0xe5c2a8898a80bf 0xa84207810d0cba 0x12ec15a87d3056e) (w 0x1d5202fc05f0cee 0x1bbc02f81f103de 0xfc42d887050e5e 0x127c449855a80bf)) (q (w 0x16c40f081e312ca 0x127c129410d8ac2 0xad415b828304ae 0x15842dd810d03e2) (w 0x8540c983d6821b 0x17443c787550b82 0x30409780f501ee 0x1bbc3a58711021a))))) (q (q (q (q (w 0x16c1f440f58272 0x1c1402f875b01ea 0x3c412c814c80bf 0x9ac0b581650ab6) (w 0x16c40f081e3032a 0xdc12940f58ac2 0x7cc15b82570ab6 0x1a5c07a81f103ee)) (q (w 0x4bc02d80c1019e 0x17c07780f30d6e 0x1c4435d85610b76 0x1cbc37781390e96) (w 0x9d438284310cee 0x174201bc1430dae 0x118403a805f8292 0x752079c7210f6e))) (q (q (w 0x1d8c21487df0542 0x4e41f585f509f6 0x1cbc07986970036 0x3ce01b873d0862) (w 0x1d8c150855303a9 0x1b0c214842f0eb6 0x50c3d488670626 0x4e430085e7069a)) (q (w 0xdc39e80f30036 0xde36b872f0862 0xfac34b40f390b2 0x6c31e80f301eb) (w 0x145a079c1390ad6 0xd60ec81d7006a 0x85c15b818f11f5 0xb436985d08287)))) (q (q (q (w 0x50c32e8099006a 0x137410b85190fa6 0xda41b787a90ebe 0xd61a6803701e6) (w 0x1d3404cc0fb114d 0xd601b80350e7a 0x2ae08380ab025d 0x9d43a685c106cd)) (q (w 0x3ce01b80350e42 0x1c140fc856900b9 0x109c10a41438eb6 0x1bbc39e856b0eaa) (w 0x5ae382875b0336 0xa5c02881f100b9 0xe2423d803f08f2 0x1c140a1875f02d6))) (q (q (w 0x9d436b80f30eb6 0xfe01a8721006e 0xd4390869d006d 0x156201ac03f0cee) (w 0x175201bc29509ea 0x13ec31e842b06da 0x18042fe876107c6 0x1b342de805e807f)) (q (w 0x4141c3405d806a 0x17e01a85d10966 0x17c079c0770da1 0x169401a405f806a) (w 0x1d3407041058212 0x38602f803501e6 0x17c07085c10fad 0x174405383ec80bf)))))) (q (q (q (q (q (w 0x24bc43140e1820a 0x179c26986c306d2 0x1d6c09c86010382 0x1dac02840f38e42) (w 0x64c053896d01e6 0x174402f80df0e5e 0xd40f3805b020a 0x4142e8879b01c2)) (q (w 0xd403e879a80bf 0x17e02f81050ba2 0x7602f801d11ed 0x19c4314861d0c69) (w 0x1c840fd805f8eb6 0x29e00e87050ec6 0x141440884b10bf5 0x64c0cb81eb03e2))) (q (q (w 0xd8c18384c31176 0x185c314874b0d76 0x192426a87a30ce2 0xd43b181390abe) (w 0x38603e803481bf 0x38406f836900bd 0x1c143b1875b014e 0x2374129405f803a)) (q (w 0x7b40b186ef014f 0x30409c850703e2 0x15c437740df806a 0x6bc0b180c90d2e) (w 0x30409c81eb03da 0x10d418940c9806a 0xe341d885870e7a 0x1aec1b480df0a12)))) (q (q (q (w 0x15842dd874d0e22 0x174206fc0e10272 0x1ec1b183230f36 0x7c4331823301be) (w 0x6c3a680e10192 0x16ec3b186710c52 0x4e400e87050ac2 0x18ba02fc03500be)) (q (w 0x17434b407b87ca 0x12bc1c682eb00f6 0x187c11985070962 0x1aec328866306e6) (w 0x1d8c01a874d0e22 0x29a03dc6ef0272 0x1bbc03d81ed02c6 0x1d8c33886290182))) (q (q (w 0x7438285610b76 0x29a00ec0350272 0x58c37780c10272 0x16ec00e81f103da) (w 0x7601a81390ac2 0x1c8400e80d304e1 0x4aa00ec03500be 0x8242fc405f872a)) (q (w 0x3d203dc0350ca2 0x6c09c863d00ba 0x76432e401b8ad6 0x144c3d487d30a32) (w 0x1ec390836f0ebe 0x61202ec01b06d2 0x1d7c28a805d00da 0xd439087a906de))))) (q (q (q (q (w 0x17600d807b06d2 0x14543af84a10ea9 0xd940b182d30902 0x177c01a807103da) (w 0xda409c856b0b66 0x29e02e801b00f6 0xdec3af89190a29 0x1ec02e80a70cee)) (q (w 0x6e01a801b06d2 0x1b0400f81910ae9 0x6c200fc81b0b02 0xa6c29f405d852e) (w 0x1d7c32e848d0ec6 0x120c104820303fe 0x1d6c01a813903e2 0x19c3af407b86d2))) (q (q (w 0x197423b820507be 0x1d343fe87db0522 0x1f4c15a87550272 0x6c39e82b704ae) (w 0x12944c440a7806a 0x4e41ef80b90aca 0x14415b8257056a 0x1cf43a680a70c4e)) (q (w 0x1cf2028c07b0036 0x146028801b0e4a 0x1af425a81cf10c9 0xb1c162886d0412) (w 0x97c47a806680f7 0x1d5400d873d0272 0x1a5c01a807b0ebe 0x1cf402882c51362)))) (q (q (q (w 0x190a053c74d0036 0x1d7c05383690c3a 0xd43a6876300f6 0x1443ad801b0e7a) (w 0x6c39e89b90272 0x1cf41c9843280a3 0x106c097407b8036 0x1cf422082db003a)) (q (w 0x29e3af85c10036 0x157c31189250a05 0x1d5409c84a7014e 0x1d7c1b482c50b82) (w 0x22a403d83830726 0x146028801b0e7a 0x6c39e83ab0f7d 0x97c033407b806a))) (q (q (w 0x26c423d869707be 0xb14028807b0ebe 0x6c39e81390e9a 0x1d3431340518eaa) (w 0xf7c028801b0e7a 0x1ee3aa813900ce 0x1443a6838f05ad 0x1ec3af801b0e7a)) (q (w 0x741fa80e880a3 0x1d7c14d824b0ad2 0xacc10481ff0cba 0x97c34b82b706fa) (w 0x6c39e803504ae 0x142c3a9401b80a2 0x6e00d86ee803b 0x148201ac0bf0261))))))) (q (q (q (q (q (q (w 0xffc2e482230746 0x139c35486190c36 0x540e2817b0a02 0x7942e582ed0076) (w 0x1e242b085b10696 0xccc2e280c70c12 0xa2200ac47f0402 0x2272028c6870d1e)) (q (w 0x23cc3ed82e909a6 0x188c3c486990032 0x157c30485250a4e 0x1a342b484a70cae) (w 0x1a8419683f307be 0x6c1f7868f0046 0x8e40df863680f7 0x185c29d854b0982))) (q (q (w 0x18241d986390c92 0x146c23185390abe 0x1a6426985250ac6 0x1a1433d806b0922) (w 0x1a4423f832d0d1e 0x1ac03d869480d7 0xf7c348801b08fe 0x161c01186a107e6)) (q (w 0x1a4c1f7868f0d0e 0x1a3c343858700a2 0x6ec32b405187de 0x6c01c86990a4a) (w 0xfbc1f983df0d1e 0x13ac23a40398d22 0xe434a886d04a2 0xe61f7868f0d42)))) (q (q (q (w 0x148c292857f0d31 0xfcc1ef89390cae 0x1a4400d86950d1e 0x135c0cb84c080d7) (w 0x23cc16a85d50afa 0x8ec0bb85270c2e 0x2e432b86090bbe 0x1ac34182a70b66)) (q (w 0x15a4253801b08fe 0x1a34342867b0d2a 0x1a3c350832d07be 0x1a4402880390d26) (w 0x1ee3ed80b080d7 0x1474113822104c1 0x177c421828702ee 0x14942af85b30c92))) (q (q (w 0x1ec34c85630a36 0x1a3433d801b08fe 0x1a0c15386910d1e 0x1a8401c869300d6) (w 0xe61ef83f30d1e 0xfcc3ed84f31225 0xe4347806b0d42 0x19fc03086b880f7)) (q (w 0x29e34081f10412 0xac428b82831091 0xe9c252865f014e 0x18e432482570a76) (w 0xf7c242855f0b5e 0x1ac436869100a2 0x158c01c868f07de 0x6a01cc07b0d32))))) (q (q (q (q (w 0x1a6401c80518a4a 0x1a3c0d8403980f6 0x1ae01c84770072 0xaa03dc03911b1) (w 0x7e413681830b6a 0x1f4c32f828304ce 0x1ec1c882b5056e 0x15842c282270d1e)) (q (w 0x14240f886811272 0x1a0c00d82e30c46 0x1a441b484a712e6 0x11ec03586950ad2) (w 0x101c0d440398072 0x149411385c30a9a 0x1d3c42f85b880d7 0x11243d5407b92e2))) (q (q (w 0x73448d81a8814f 0xe3418240b1844e 0x14f4234846507c2 0x18e42fb85250a36) (w 0x2fe2b3855f0c92 0x16ec12a816d0d21 0x159c3418561044e 0x29c34c801b02f2)) (q (w 0x169402180c10cfe 0x3ec2dc8049025e 0x1a2c367881f107e 0x169a053c9390d02) (w 0xad410482030516 0x68c27740c78522 0x15ac34540c7818e 0xad44ce88568193)))) (q (q (q (w 0x3862b5847081bf 0x3a608e83d505ad 0x267c2b587390e8e 0x1d72079c7590ac6) (w 0x3cc01980f58ac6 0x3cc27e83ba81e7 0x4160ee83d081e7 0x66c2f786fd01d1)) (q (w 0x13a074c03301e6 0x1dba084c15f02b2 0x1bc4a0804f0426 0x23540c980e90c82) (w 0x4ae2b18722823b 0x66c074811d0b35 0x61c2d340e981e6 0xa4415982b50f16))) (q (q (w 0x414418894110de 0x90a074c19301d2 0x20342ed40f3892a 0x84c10682b3047e) (w 0x84c11f804e820b 0x158c378411d841a 0x41408e82b28273 0x2a448387a4820b)) (q (w 0x416082806e8153 0x41415980330151 0x1bc15080a9856a 0x90414e804e820b) (w 0xe5c090411d8152 0x2940ac88e900ba 0xa3c1168009015a 0x296082811d0152)))))) (q (q (q (q (q (w 0x2940e88213009d 0xa8408280a90482 0xa4411740a58152 0x2a4052886f0482) (w 0x1f4c43d804e814b 0x20f43b740a98802 0xadc054824504ce 0x2b62b187568153)) (q (w 0x11e2054c0a90569 0x4161c484b70a62 0x47648b847f0035 0x106423d83010a1d) (w 0x14bc16b846f087a 0x228c082812b023a 0x84c056851f0b56 0x4e4074886f03e2))) (q (q (w 0x3d4054820d0212 0x9b2056c9b90153 0x3d6113834b0ade 0x181c26682830036) (w 0x63c41082b1105a 0x4161098823094a 0x476266824f0035 0x2a441183cb0522)) (q (w 0x472090c4d3015a 0x7744168121036a 0x32412f8155014a 0x144426988230802) (w 0x2a41e5856b020a 0x41610980ad01d2 0x20b201bc0370369 0x134c00d85230c2a)))) (q (q (q (w 0xefc14d862b0aae 0x2a441183cb0396 0x4762b58105015a 0x12e416382f90db1) (w 0x209413183be8243 0xa6c1df412b8566 0x4ae09588250273 0x133209cc29f0271)) (q (w 0x41409c8037023a 0x2a405680a503ba 0x93c09080d0806f 0x15ac12f873503be) (w 0x3241de88230796 0x2b441682690256 0x16c2cb40c98152 0x11fc19583650bba))) (q (q (w 0x20b418582dd02da 0x111c40682b905a2 0x3a42ae80c9088a 0xef409c80370796) (w 0x2a40568823044e 0x13342c181b48193 0x774095801b0192 0x2a40568139014a)) (q (w 0xa0c07a84cc8193 0x20b429f882102da 0x22e417e84a5031e 0x20b2068c2131046) (w 0x6d412b84cd049e 0x34426984730562 0x84c0aa88230796 0x2b401b80c90036))))) (q (q (q (q (w 0x77407480a50152 0x79430984c0806f 0x2b62ae816d08fe 0x6a064c2490561) (w 0xf2c074882d015a 0x85c05b40ad9046 0x133205bc061056a 0x155429181b501d6)) (q (w 0x2940ee882d08fe 0x3a40f888230796 0x2b4269820d0036 0x41409c8037016e) (w 0x3241df40a58152 0x29409c88250aaa 0x4e405b80ad09a6 0x26e401b80a9020a))) (q (q (w 0x26e441840378152 0x2a60de8024814b 0x57c0ac815d0049 0x29601b80a4815b) (w 0x9614f829b0049 0xde052803700dd 0x2292052c4530fe1 0x9f205bc04f04ce)) (q (w 0xd2408083890a1a 0xdc03782d704a2 0xad2064c7d302be 0x114c35340d18536) (w 0x322074c0c9006e 0x22c435040eb88a6 0x26740af80eb08ee 0x32406881dd01d2)))) (q (q (q (w 0x34610b89768193 0x96064802510ad 0x77449585a71355 0xa7c02f40e9806e) (w 0x94074815d041a 0xac2012c0c9006e 0x324027820d04ce 0x13c14e802500de)) (q (w 0xb5a012c0c9004a 0x1bc109815900ba 0x55c365802500bb 0x21f43be4025804a) (w 0x1f6422984791152 0x94056806f05ca 0x57408440ad806e 0x14343e9804e8193))) (q (q (w 0x32445e89b10c96 0x3d6109840081d7 0xf1c02782630251 0x26cc45e82d101a2) (w 0x22bc07a80c901d6 0x13c20180e8809f 0x22bc25c84ab04ee 0x9405680f5006e)) (q (w 0x106c20983d2804b 0x16ac40b85ed01de 0x84c28f80f31202 0x211c21481f1041a) (w 0x774406855900be 0x64c41684e91046 0x20c43d6830710c2 0x13e01b802510de))))))))) (q (q (q (q (q (q (q (q (w 0x774027829106fd 0x944378831006e 0x117441840258b82 0xde2ae80250056) (w 0x8240ff82030151 0x1574012802b056a 0xde15080371306 0x13e01b805d10dd)) (q (w 0x1bc10487d3016d 0x1574012802b006e 0x1bc06481f5009e 0x634012c03710de) (w 0x13e3e38758806f 0x150202ec02508d9 0x9429d405f804a 0x2a6012853c80df))) (q (q (w 0x140a056c0250a0d 0x942a740b7804a 0x34601285048193 0x13ea074c0250a11) (w 0x942ad40eb804a 0x416012855e81e7 0x1582084c0250b5d 0x942d9411d804a)) (q (w 0x4a601285c48243 0x1822095c0250c01 0x9441a4139804a 0x5ae01286328287) (w 0x264a0bbc0250b95 0x9435c4179804a 0x616012833882f7 0x15320c6c025033d)))) (q (q (q (w 0x941ad418f804a 0x67e01286c88323 0x85205cc0250171 0x9409341a3804a) (w 0x6c60128200824f 0x18c20d4c0250351 0x9404141b5804a 0x6f6012862e8107)) (q (w 0x127a0e0c0250d8d 0x9409241cb804a 0xfe012803e824b 0x196a086c0250219) (w 0x9400a41cd804a 0x73e0128536802b 0x2c2035c02500d5 0x11fc48b4025804a))) (q (q (w 0x74610482f68163 0xeb20eac1550edd 0xe0018073035e 0x6be09c847f09c9) (w 0x8844b7823d0351 0xd2a0d4c11d0b0a 0x266436d41d7894e 0x26a20ecc7010dfe)) (q (w 0x15b437a41df8e9e 0x3ca0f2c7030df2 0x89c04141f3844e 0x7de05783dc83eb) (w 0xf74099802105e1 0xbc43a786648043 0x1a043718319039a 0x7ee1ef83f307ee))))) (q (q (q (q (w 0x1bc428d88930b85 0x10a418c844f0403 0x116c1d0420587be 0x4409585f10bfa) (w 0x1b8410286e305e2 0x1a7c37282d101f6 0x10a436f80ef0632 0x2bc01083c10dce)) (q (w 0x2bc36f802103f6 0x7ee2b686ec8043 0x81616883471159 0x221c37585c1098d) (w 0x16c03b802b03f2 0xb441a287910266 0x1bb408d86651152 0x3bc23c83ef041e))) (q (q (w 0xbc406a80f90db6 0x107208dc3190dce 0xa0c042894f048e 0xb441a383f50236) (w 0x11e445486e707de 0x22a423c83ef040a 0x80208dc3f50dce 0xf7c08d842908a6)) (q (w 0x494037411b8632 0x95c448810880df 0x4961ef82a10566 0x1d3c42f89710fe9) (w 0xfac03386e883f3 0xa8428c82570dda 0xc6409b8665119a 0x80422986e28403)))) (q (q (q (w 0x5c37442018d02 0x7c4376837b0427 0xa8423382b5104a 0x1b8c1008319119a) (w 0x2d43fa421588a6 0x2392111c4111032 0x1b9c204822312e2 0x33408988188447)) (q (w 0x1b9c20482230a52 0x14a403480a08447 0x24c02a88e48143 0x194211422d825a) (w 0x105c05082f1045a 0x1b9c20480310446 0x28610082150cca 0x233415a877f1191))) (q (q (w 0x1b2a100c0a10542 0x155c042824901c6 0x119a10ac2a108ee 0x1b8a111c6810fbe) (w 0x2841118137042a 0x85646682010cca 0x22a423b863f0aad 0x4dc111422d8542)) (q (w 0x233410a822d0dc6 0x80433280a10dce 0x39647280e48143 0x394100c0bb1191) (w 0x24e049809700aa 0x1540728119055d 0xa644644055811e 0x1b9c0768417022a)))))) (q (q (q (q (q (w 0x24c02a80910402 0x19403487f480ab 0x1940724069816a 0x15602a806900aa) (w 0x119a032c1870749 0x15a02ac055081e 0x2d416887f50092 0x107c373811f017a)) (q (w 0xe9405d80ca80af 0xb401882f100ae 0x154043808b005e 0x154017841e8063) (w 0x3744b588e4805f 0x15401682f1025a 0x392016c02f0062 0x107c200889b0312))) (q (q (w 0x74c233402f8566 0x200c3fa402f805e 0x524018c46105e2 0x15e07b87b480ab) (w 0x239409780210035 0x86017805500ae 0x11dc37683c50425 0xad407181f11182)) (q (w 0x2ec01683190566 0x4bc01081130222 0x2d4018805711ca 0x1b9c33a40218042) (w 0xbac32480c8805b 0xe7437681050212 0xe3c22883c105ce 0x1b9c36e869f0852)))) (q (q (q (w 0xf7c05086f10632 0x18e41c2402f82e6 0x95c01782d68063 0xad4141841f056e) (w 0xf7c018402f8dce 0x95c01786ed020a 0x342017c319056e 0x4141bc862305d6)) (q (w 0x1ba432b8017094e 0x1a7c42b841f02e6 0x1bc41ef83190dba 0x230437681f10142) (w 0x840168665005e 0xa0c2e1801a802f 0xc6423b842910ae 0x5c01080a10de2))) (q (q (w 0x4dc0fc8664802f 0x1a0400b86e3005b 0xb434040178042 0x402010c6e30042) (w 0x11422683f911b6 0x1074123808503f2 0x56c0ab86e70532 0x5c3e98021002e)) (q (w 0x864688476802f 0xe3c22883830201 0x46c00d40218042 0xbe2f28138805b) (w 0xb6a018c05b1015 0x19641aa83070b82 0xda418c812b0bce 0x21b40e184430dc2))))) (q (q (q (q (w 0xe3c1c186df089a 0xc423d86e708ee 0x10bc334402d805a 0x1162a286688063) (w 0x63a02ac06102f5 0x16c0bd405781de 0x1a60fa874680c3 0x173a042c98d0df1)) (q (w 0x4742dd85d902da 0xac358827b0f9a 0xa844ae89710e9e 0x2334014825710be) (w 0x5ec3b48750810f 0x22e01580df03ea 0x1f40f383d70ef1 0x7c402d808b0412))) (q (q (w 0x62c3e5408b90ae 0x47a047c7e70266 0x22c123805901de 0xa842e08857107a) (w 0x114c13d8085011e 0x217c15082b508ae 0x21c46680290892 0x4dc33740298142)) (q (w 0xd202cc7350d1e 0x3dc3f4804304fe 0x233404380590052 0x284150845310be) (w 0x16606984ac8053 0x2552042c5430129 0x49437840878536 0xc642fa80eb0852)))) (q (q (q (w 0xf7c370811b0dc6 0x10843fa408b802e 0x20fc09786cf079a 0x3ac21480fb10be) (w 0x46c371801707be 0x1b8a045c3190116 0x24600b86df03f6 0xaa049c8430241)) (q (w 0x42c3e640959296 0x20040944097820e 0x121434d40a18b7e 0x2d60ae815902be) (w 0xaa05dc927126d 0x19bc38c820900aa 0x23e41cb816903e2 0x1dd405d87490922))) (q (q (w 0x24a42e181210506 0xb2400d86e712b2 0x5740ac880f0926 0x195a02ac42902be) (w 0x57c494895911da 0x2ee02a815d02b2 0x9405ec9730df9 0x123c26489050326)) (q (w 0x1b9c00d8493059a 0x147411380bc804b 0x210c012874708fe 0x1b9c4ac89290242) (w 0x2ec3a481690036 0x5740ac815f00aa 0xaa012c0a5016a 0x1bf4077890500d2))))))) (q (q (q (q (q (q (w 0x1ed423086cf0d9a 0x124c166848f0896 0x4843ba819d0d1e 0x24a401287350dce) (w 0x5740af840b0036 0x11c3f5405582b2 0x217c3db87b500aa 0x1a3c16782cd0592)) (q (w 0x1b9c0908775033a 0x102c49480250e6a 0x2d40ac815d02be 0x15602d87b6804b) (w 0x11fc09082271081 0x1a62eb85cf0f9a 0xac09385b10239 0x2d60128674814b))) (q (q (w 0x2ee01287fb0289 0x1a8205ec02505a1 0x9443640c9804a 0x36012800c8197) (w 0x83a06ec02505ad 0x943ff40e3804a 0x3b6012894281cb 0x2482084c0250349)) (q (w 0x941c74113804a 0x2e012800a822b 0x6e2080c0250201 0x941da4119804a) (w 0x1e01280068237 0xd9a08fc0250c75 0x941024125804a 0x2660128098825b)))) (q (q (q (w 0x38a010c0250041 0x9616582c5022a 0xac0cd860702ed 0xa9c39c81f10412) (w 0x3bc0e0402b8df2 0x7544aa40e38506 0x23fc3e982b70542 0x2522015c02b056a)) (q (w 0x19143e58145861a 0x16c039807700da 0xa9c39c812b0bce 0x6da0abc7150df2) (w 0x94a0acc1eb0b16 0x1f04356816310b6 0x1b8c37c82a70242 0x1cec03e815682bb))) (q (q (w 0x57607c802b02ba 0x1ee401581570e75 0x514322415782ba 0x744095873b0bce) (w 0x1f2c0ab8485018e 0x16c039807700da 0x5743dc87150e72 0x21a039c15d0262)) (q (w 0x221415b82b30406 0x31e0398257010f 0xacc0f88283039d 0x188c3248257056e) (w 0x1cfc39d8343020a 0xaa039c073018e 0x1be2063c0c703a2 0x1ca0a2c2a7090a))))) (q (q (q (q (w 0x742039c145018e 0x31e10482b50522 0x179c0c9897f06b1 0xaf415d812b0362) (w 0x101405d41458582 0x215205dc20906fa 0x24e04982bf0582 0x6a017c02f06a5)) (q (w 0x7431241578126 0x55c37981ad0996 0xbc384401d8b82 0xaec265850d003e) (w 0x7e1b485c1057a 0x7400f80930de5 0x1e2409c401d8036 0xbe0b684a3003f))) (q (q (w 0xb0415d801d0d8a 0x464362401d8e16 0x7415382ab0de6 0x512049c0c7003b) (w 0x82404986f3054e 0xf22049c01d0e1a 0x127425f84a509a6 0x48409c85df0c2e)) (q (w 0xaf415d80930046 0x1c2c00e870d0582 0x1b14155802e803b 0xb0415d870b003a) (w 0xaec479870a803b 0x1c3c153801f0582 0x1b744b986f3003a 0xb4c1cf83dc803b)))) (q (q (q (w 0x3fa00fc49d0a42 0x392011c0d501a6 0x1592017c0bd0752 0x24e00b83eb04be) (w 0x2fc12e864d00dd 0x170c2318285002e 0x1a6433d86950a4a 0x192404986830d12)) (q (w 0x1be00e81050c72 0x74216842b11e1 0x2f645880c88127 0x2fe1328263118d) (w 0x782063c1bb03c5 0x6ec12940d38376 0x4660dd825481cb 0x146a075c1bb01d5))) (q (q (w 0x6ec2fa41458376 0x3ce0dd80f282af 0x472082c1bb0209 0x6ec090411d8376) (w 0x4a60dd81288243 0x4e2095c1bb0255 0x742bd41398376 0x57e00e82d882bb)) (q (w 0xb0a0b4c01d0499 0x742e64189803a 0x6b600e8808834b 0x48a000c01d0001) (w 0x7421241238376 0x50e0dd8142836f 0x10da0dcc1bb0cd1 0x6ec2e141cf803a)))))) (q (q (q (q (q (w 0x74e00e896883a3 0x1f720eac1bb0cc1 0x7419d41e1803a 0x5de0dd817683c7) (w 0x3c20c2c01d0309 0x6ec0c840f1803a 0x6ec0334191803a 0x79e00e854880cf)) (q (w 0x15b205cc1bb0171 0x6ec1c041eb8376 0x7ee0dd846283f3 0x6d20d8c1bb0361) (w 0x6ec0de41b58376 0x72e00e81ca837b 0xfe00e81bb007d 0x43201bc1bb006d))) (q (q (w 0x732086c01d0376 0x6ec03541cd8376 0x740dd801480d7 0x760dd80a4802b) (w 0x7ca034c1bb00d1 0x6ec0f240a58376 0xc60dd803083cb 0x6ba050c1bb0141)) (q (w 0x6ec43941af8376 0x6a60dd81a883e7 0x112048c1bb0121 0x6ec03740458376) (w 0x6ee1a6864480df 0x20a004c0090069 0xb7c33240358456 0x342100c6ed0dc6)))) (q (q (q (w 0x4140bb86230932 0x7a627b81e881a3 0x6e2101c7c3137d 0x179c1b583550662) (w 0x78c05642058256 0x11f41ae835683c7 0x7ee21781fa841f 0x1d3c07f842f0f91)) (q (w 0x84e42f867912e2 0x6f2014c0290f29 0x6f210ac59307d6 0x25c407f83eb0a4a) (w 0x217c01482150e9e 0x4de00d8137002e 0x85612f80a50035 0x89c2ec80d70231))) (q (q (w 0x88e26f809481af 0x89c0c7889301e5 0x4cc3f4818a8457 0x8b62dd81188317) (w 0x1be27e897300dd 0xf9c063817b1265 0x8cc0a280a9012a 0x215c12b81f10412)) (q (w 0x1bc34a82b3056a 0x7440fd82830392 0xa434c89a50a4a 0x18e4344867b0d1a) (w 0x5c08e85b1020a 0x62c02d845f014e 0xa600d813700f6 0x77a01cc0390d15))))) (q (q (q (q (w 0x1e3c3e5406f90be 0x29e42f860d00b2 0x164021827f0011 0xa84466812f0262) (w 0xac254873a826f 0x6a0c5c6f90e72 0x181c08e85bb01ae 0x1f2c0478077012a)) (q (w 0x5c07c80f70df2 0xa4037885f0072 0x19b41e7818a811f 0x12409b873f00de) (w 0x16f404a81310096 0x1c54047812f00b2 0x1242bb8029014e 0x23c097813100b2))) (q (q (w 0x23e05a80598052 0x35e1f781131159 0x740fc816d0341 0x11ec22680cb079e) (w 0x4742d880d708ee 0x16404781dd002e 0x12c021804900b6 0x79a00ec0f70262)) (q (w 0x10e381852d0a56 0x31c09e81cb0e0e 0x7c40a787e700b6 0x188c0ee82b7127e) (w 0x12e08e85b1020a 0x6340ca819903c1 0x35e08e858504de 0x1c1c35185a30085)))) (q (q (q (w 0x5cc0a7801101ae 0x5e40de804b04ce 0x188c0ee80df0506 0xa8414c81050c72) (w 0xda409680df01de 0x324089811f004a 0x7741ef83ef07e6 0x744011401190be)) (q (w 0xbd406f83dd0506 0x6c22180cb075e 0x70c214844d022a 0x217c008847708f6) (w 0xa401c8017003a 0x4604781dd00b2 0x1fc02481170011 0xa3c30280210566))) (q (q (w 0x77402c88f701f2 0x752004c011011e 0x203c49d82b703e2 0x3c26786cb04ce) (w 0x51c4148153029e 0xcf41fd85d30296 0x32408f8025068a 0x16f4010885f07e6)) (q (w 0x8a42eb400f8ff6 0x41416d80ff0c92 0x32c2e083fb0ba6 0x6c2268443064e) (w 0x223423d81c30852 0x842de800f08ee 0x25402c800f90be 0x2602c80b50012)))))))) (q (q (q (q (q (q (w 0x46303822d0239 0x11da00ec3f30715 0x17044d54023817a 0xa60e7814c804b) (w 0x63a021c0071199 0x173c3e6817b11ce 0x2540a382310546 0x1004132862c8093)) (q (w 0x122006c0a3001a 0x1edc023805b08c2 0x1fa024c7b501de 0x33c00680490086) (w 0x10e3da87b7008e 0x26bc35f40498fbe 0xa7c4128455056a 0x5c024804302aa))) (q (q (w 0x12e00d80090806 0x6ec2eb830709a1 0x26dc2f485e70286 0x2ec39380bf0256) (w 0x24ac02d85ad119a 0x1ff41be84e301da 0x3403e88290806 0x33c02587fd0d9a)) (q (w 0x100c3da87b7008e 0x5ec2e7404b8012 0x63c14182b503e2 0x25400687cd0036) (w 0x23f43a7808512c2 0x33c00b84030096 0x3bc3db804700b6 0xc0a006c0090f6a)))) (q (q (q (w 0x22025c2b30222 0x5240a74059880a 0x1fe3da87b7008e 0x1fc025811110ed) (w 0x33c15982b70f6e 0x11dc3e5407f8f6a 0x514214846507be 0x21612b828303a2)) (q (w 0x20a405f81d51275 0x7fc104809b03d2 0x7c40bd809506be 0x3fc2e78085056a) (w 0x5c400b805b028e 0x11c2e0814904ca 0x16403f87b50f6e 0x36004800d0036))) (q (q (w 0x1a00bc2930235 0x7c415b82b5053a 0x112c00b83d7024e 0x1e3c3da804700b6) (w 0x1edc03b8095019e 0x1f8c09c40078b82 0x1640068859000e 0x7c409340078012)) (q (w 0x3642f85d28013 0x3544b881470aed 0x11e18f832f01f2 0x3043e682150fe9) (w 0x25c43a7885f067e 0x6340e3805280b3 0x5740cc83110082 0xfc06280c30b1a))))) (q (q (q (q (w 0x78a01fc12b040a 0x72c0df83e10062 0x34c0f5836f05f6 0x7c42cf80c70f3e) (w 0x4742d881050c46 0x10609585fd1196 0xad4141818f0035 0xfc03d84050082)) (q (w 0x1fd40408007021a 0x217c4b8813b0b8e 0x20a43e480950e9e 0x3bc07d805b00da) (w 0x1640978133118a 0x1d3c42f89710f9a 0x24ea01fc04700de 0x14b40144041880a))) (q (q (w 0x18840a482808053 0x100c412893a808f 0x182c2eb405381ea 0x118402989950da6) (w 0xdc41bd871d0eb2 0x19cc003812301d6 0xdd415a4053808e 0x834020405981ea)) (q (w 0x2a2020c0f500b2 0x1140e984e104b6 0x13c1f3815f016e 0x1d4400387450d6a) (w 0xdec16f83b70eb2 0x188c31c80410eb2 0x1c08280530bee 0x10602386730dd6)))) (q (q (q (w 0x11602083eb0d25 0x1d64339837b0245 0x11e0038209040e 0x1d6409185eb0171) (w 0x1c3a8804700ce 0x1bac020869304be 0x1440ce4045808a 0x1b2c3ae81050c72)) (q (w 0x11e02086930dd6 0x2cc079809d0319 0xa42a38595032a 0xee40bf81690312) (w 0x67402f82ef066e 0x36406d80e100ba 0x97c2cc85f70c72 0x1ad41fe810507d6))) (q (q (w 0x11404a80070e8a 0x8cc37580410d26 0x2940494029808e 0x1740ce805f05e6) (w 0x17dc31c80db03fa 0xa439581050b32 0x1bac12f80070e8a 0x8cc020869307d6)) (q (w 0x149427c4029808e 0xcc3ae89950036 0xfac375825f000e 0xce38080410d26) (w 0xcc081821b01e5 0x1a4c12f80290e02 0x1c72014c6eb0082 0x3dc2eb813f039a)))))) (q (q (q (q (q (w 0x217c01f812f0ce6 0xfac22f80290182 0x15a014c0410d26 0xddc09140338506) (w 0x1ba437281908083 0x1224245864e808b 0x13e1358118808f 0x57a017c30b005d)) (q (w 0x14631183e107ce 0xbec46583e102bd 0x11e023836f03d6 0x55c1f083e70309) (w 0x414324842f0062 0x65c26d84c080a7 0x65c0e284c080af 0x7ac02881b880b3))) (q (q (w 0xc43834051820a 0x195437a405d8dee 0xa6014873880bf 0x5b40f8892d01c9) (w 0xf9c020406783de 0x1be21482008083 0x13e0b6804f0345 0x1de110828502d5)) (q (w 0x603180010b1d 0x18e038820702b1 0x2a03dc4290371 0x69c11187d30306) (w 0x774038820703da 0x84410581da8017 0x5b40728257056e 0x2314060807f8dfe)))) (q (q (q (w 0x4742dd800b012a 0x2c115801a8017 0x2e46280c10eee 0x25743e782450211) (w 0x254111807100c6 0x4742dd807e80c7 0x1c646280c100c6 0x121c0b0810f0ae5)) (q (w 0x59401d81b10986 0x1e7c0bb80130002 0xa0c15a806703e2 0x7040a0821d044a) (w 0x1c40fa819b0106 0xd3403188c50182 0x4742c285bb0b62 0x1ddc04081291146))) (q (q (w 0x16da000c00b0052 0xd3404a83d907b6 0x2ac3d7814a8017 0xc8400581dd024a) (w 0x1ab2005c60b07fa 0x1ee403e831d0406 0x18e09f80968027 0x4c403c881f0f99)) (q (w 0xaca031c60b00c6 0x3bc141812f0cd6 0x19e11381f512de 0x4742c285bb00c6) (w 0x2c00980950052 0x16a2031c01b0c16 0x4fc0a34015802a 0x1eec03e81810006))))) (q (q (q (q (w 0x1c603e831d0266 0xdec0c988450159 0x1da42d187030a3e 0x199c04a85c10dfe) (w 0x414311811d0b62 0x5b42f985d880f3 0x1fc42f85ce80ff 0x6cc09f83cf0646)) (q (w 0x4742dd809509e2 0x4ca03cc07100f2 0x1da4060876500c2 0x2542e087370022) (w 0x1c403c86f9044e 0x14e29280528023 0x199c02e870706f6 0x18625d86fb0dee))) (q (q (w 0x4bc3c780f50095 0x67412b80c10d12 0x264429285d90232 0x12e113873110a2) (w 0x10fc25e84590ead 0xcc097407982da 0x46412b80c10566 0x14a019c2270bb2)) (q (w 0x17f4025807909fa 0x41431c86230256 0xcc0b687410eae 0x254030811d0b76) (w 0x18c00880710976 0x10a008c0a70002 0xda409189a70806 0x75c38188250682)))) (q (q (w 0x16a424d82d30dfe 0x177c0be81d90dfe 0x161404a80670242 0x19c37c811d0b76) (w 0x161403880950052 0xd82021c11d0b76 0x16a425282d3046a 0x1c0c0be81d90dfe)) (q (w 0x10c02e836906f6 0xa403386f90cce 0x16ec03880950022 0x4842ef811d0b0a) (w 0x600d80630002 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1008920128467165216),(1,15772016779),(3,33),(4,11142887365099833909262),(5,129207314800826),(6,131950657454192),(7,123706803421328),(9,1053956124741853322),(10,32702481938029263378989359484063194180006952878114),(11,102266662404267),(12,7261360160768999016160686343028808),(13,114),(14,15101141137),(15,7505377983706775189520537713655858),(16,1843407),(17,15101296785),(18,9335137998012329345196),(19,1053962173465092266),(20,15705309290),(21,1085496168090648672),(22,1843254),(23,9335137989217645854922),(24,563003285842821152),(25,1396179110363324454),(26,4243233054552072863763),(27,62129386946608),(28,10201333784),(31,1835153),(32,62128917127200),(34,37480906774662400306495520),(35,7464798281412341473378472091574304),(36,626464157440092800696470888503),(39,767553956373754371656273543182),(40,2515298597342020327991738079240224),(41,309519770571207098367086387232),(42,1253391),(43,13356005718149585920045),(44,13355924648405873598509),(46,76170370253860637745037344),(47,8855364999164914704442),(50,833264898989719606),(51,94912114339046875116003375),(52,579412158823240888856177426487),(53,4612203982416341590071),(55,106394327572170570188898336),(57,128657894269024),(59,4612203991212367454255),(61,121502545084448),(67,1139533863376511072),(68,7969939309027394789510),(69,14563565622),(70,1053900590612340775),(72,1080987069696376886),(74,1425454),(75,986390583378493498),(76,1843419),(79,117581687070618017579352148),(80,563012083009683516),(87,14832787611),(88,109412029908202684592807978),(90,1843345),(104,34156139364758386114945066),(110,16175079644),(111,1080967276340117648),(113,851265548905308207),(114,1396146674501730326),(115,139102986379445),(116,1657386792259289136),(120,14942272559708702466054),(121,30790016974870),(126,8670987639222433071242),(127,1134987379708313724),(128,15101198540),(130,413),(135,1414190210337841178),(138,15101305032),(142,432),(144,420),(145,53332220182560),(148,416),(149,428),(154,1135020363647705166),(159,1695879),(162,68727194976312),(163,94018043199622),(164,1253523),(166,14905419600110310195234),(168,9298240006262598221958),(169,99515601338502),(171,563003285842886688),(187,26391433527334),(190,1053944575104409658),(207,871585958027251676400140951584),(210,1824012830304206920),(212,4243233067197262110767),(213,837765748294303802),(214,1747451636638908488),(215,517973337956999210),(216,58830449360938),(217,102266259734699),(218,8855364980473217122336),(219,255045873156951779398740230154),(220,53332488618016),(224,481918149437284378),(230,436897547668365329),(235,13208386732862775025702),(236,108207494769468566795665455),(242,72543814246066556087255072),(245,508960090113040416),(249,11142315338119445266446),(250,4243233054552609906714),(251,995414278193504406),(256,106394327572128235501568032),(263,6774919089568719059797132448415758),(265,1135026959375114256),(271,12765709902292852490266),(277,517946396431826966),(283,1085495067505197165),(296,16175046861),(313,1414162721943142426),(316,16174719121),(326,34155954870285056608567321),(338,139104597401773),(340,101716638163114),(342,16174669994),(368,129207784128651),(376,10402971702),(381,12987016787981905813536),(383,11142887295272188502030),(388,128650578780214),(390,128657558978707),(395,12175256455500821782538),(397,1053965465825337440),(398,13892968595),(402,1058470171944280203),(404,15772434571),(410,83019638186038),(415,10134568984),(426,1504246261309063182),(460,11142315338119512449051),(466,98967590600758),(467,16174743697),(481,120960977551507),(482,1080987069696835665),(491,8670987648019868237962),(492,82469412519982),(508,1433654),(509,1433735),(513,16980025497),(514,1482905),(522,114363102011446),(531,1794063),(541,129207382007947),(547,139104395944141),(563,101716369547318),(587,1630361895557636173),(606,131948911910951),(622,14698029195),(630,1085496717980573866),(652,16174776465),(665,9335133493865228083380),(706,3547451),(708,788210208669253766),(712,1008926723457204320),(718,14647165183078376472610),(720,13892796561),(722,11745312907),(724,13208332681418425950255),(728,3547439),(732,684627416971264024),(733,3547447),(736,227),(743,80273610948710),(745,1080944184179867760),(751,3449191),(753,96768768532615),(755,3514703),(760,3514715),(766,3514721),(767,11745304721),(771,123151745146919),(773,14698537099),(775,13651113095330943262770),(803,9298140911124588765262),(809,111225787599529900205940815),(830,4612194984015730008106),(850,1228827),(857,11745280135),(865,12322906976431257542670),(871,1794183),(935,1187975),(948,9335137998015013798062),(952,123155503693913),(960,129207784030347),(963,139102986379416),(974,8633913992795529773222),(986,1261721),(988,13892968602),(996,981864992377716826),(998,837749804301860922),(1003,129207784136843),(1007,16980345005),(1018,80273610948662),(1022,16979976365),(1026,8633913992795529765030),(1033,1261715),(1039,1794195),(1042,16980517037),(1044,927821796849270862),(1052,134702792384664),(1057,3449203),(1064,119852807610407),(1070,13355929156955920621615),(1071,147),(1080,10335953035),(1092,8633913992245169733770),(1094,15101264077),(1105,3416427),(1121,1080977166776803382),(1122,13892763793),(1125,1585320400450560032),(1126,2072760),(1139,499761),(1140,16174940329),(1157,14698274955),(1160,1228939),(1176,13651725653608265285682),(1186,113254932537383),(1192,1053944571010342955),(1195,13577312601639481630737),(1197,109412398870107956040917039),(1209,187),(1232,927825092632322126),(1235,837753100084912186),(1243,16980385972),(1247,932341339932147846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1ee4013804d0025 0x4c407182b48023 0x7cc0bb805b03e2 0x9e0cd811d0b62) (w 0x10e18e8003137d 0x10c10485e30265 0x1684037404380fa 0x1fd2025c1070786)) (q (w 0x12e305804b027e 0xc1c0d883090035 0xa409585fd0096 0x182c009809512a2) (w 0xc1c017404b8016 0x6c1848447098a 0x182c009809512a2 0xbe00581291146))) (q (q (w 0xec0e088e705fd 0x13642f08317007a 0x6bc02b84c50b3a 0x1a7c372830900ee) (w 0x4a4451811d0b62 0xbc37886ef0dd2 0xff41a686e902ce 0x4c04a802712a2)) (q (w 0x12c00586db0c16 0x2e000800b0052 0x16840c382a50431 0xbc40a482b51072) (w 0xfe43fa88cd0542 0xbe03a87808027 0x1704017813f0025 0x8041b484148027)))) (q (q (q (w 0x4c378842f0062 0x4ac2fe86e10dc6 0x6a420682728027 0xbe08e85850442) (w 0x5340db80f10069 0x135c18a802f006b 0x1b9418481af098a 0x59c09488a30d3e)) (q (w 0x199201dc6e902de 0x11419a8957118a 0xf637486ed0a86 0x19f405088e701a1) (w 0xf4378842f09aa 0x2544a880270076 0x188c00980290022 0x1b8c36d86e9020a))) (q (q (w 0x1bc2009c6ed0dc2 0x1b942e0876900a6 0x6c25d84fd0dc2 0x4e00986e30086) (w 0xd402c8399021d 0x16144518315005e 0x6c40b3816f0b62 0x6bc013811d0252)) (q (w 0x1ba434f86e50612 0x4404a89510036 0x1b6c37080130052 0x142000c0010016) (w 0x1bd437f870300be 0xf12005c5430df6 0x460da81b90bfe 0x20a41ec80cd1341))))) (q (q (q (q (w 0x173c02385d28027 0x4c1f5833f0d66 0x414311812b0bfa 0x1d3c2c4401383ba) (w 0x4c09183c500da 0x12ec19283fd103e 0x4e00085430b82 0x10ec40f86cf0b9d)) (q (w 0x12f40b682fb0852 0xcc0098095128a 0x4742fe85bb0016 0x2e00084bb0256) (w 0x30409786b30b21 0x254043825701e6 0x4742dd80330c0e 0x2e00586f9044e))) (q (q (w 0xc9440f83fb02a1 0x9e00585c10027 0x173c3e6816d0065 0xf1403d402f8d9e) (w 0xba01ac4dd0876 0xd408e85bb103e 0x9e01380950002 0xcc30380130129)) (q (w 0x1be408e85bb0b82 0x51a005c00b004e 0x82415b82a90d9e 0xbc04a4013864a) (w 0x4742dd881f0026 0x42c17040138b82 0x2c2e08013004f 0xf5c42f81468017)))) (q (q (q (w 0xe2e0800307f6 0x6ca009c5c107ad 0x79200bc01702b6 0xca4009402f934e) (w 0xe2e08003002e 0xdc407f80310f91 0xee323821310be 0xa009c0170025)) (q (w 0x172001c0010016 0x2144019400b80be 0xf608e85bb0dee 0x10e09786b3012d) (w 0xfe067803f033d 0x33c0b680430129 0x1bfc381802f03ae 0x16e41ef80888087))) (q (q (w 0xe7c14681eb0a66 0x173c2e981531052 0x4421483fb00d2 0x10c03380951216) (w 0x177c08e85850b76 0x400180290242 0x1160008003061a 0x17c01780550d85)) (q (w 0x62017c6f70dea 0x129c216842b0082 0x1c5c389871f08fe 0x6609085df0e36) (w 0x83c074849b0e51 0x1e7402d81f10d86 0x179c1b781631112 0x3408286230256)))))) (q (q (q (q (q (w 0x3bc115400d87f6 0x3448885a50182 0x2543fe80110032 0x179c01780670066) (w 0x4742c285bb0256 0xc00080450052 0x1c6c09a860e801b 0x173c25386528023)) (q (w 0x25200cc3fb01fe 0x16142dd801900ce 0x440828623023a 0x660908843044e) (w 0x16c3b8804f03e9 0x4c43da80c1012a 0x6408589111216 0x89c498801103d6))) (q (q (w 0x4742dd881f0086 0xa409088430bbe 0xec0028018805f 0x24c4008891105f6) (w 0xbc0058227007e 0x4ac2fe8029001a 0xc00081211086 0x256c00a885c800b)) (q (w 0xc6c04a86070336 0x1aac39d80730e6e 0x177c01487330df2 0x1409488a30242) (w 0xfec04b40058006 0x6b2005c81f0356 0xedc29a8497013e 0x48442181230372)))) (q (q (q (w 0x8da006c1291146 0xd3c33384bf042e 0x1294006836906e2 0x2c04a81d90b52) (w 0x228c09085df07fa 0x5f437f86fb0252 0x2e09585fd1196 0xa8428c84050091)) (q (w 0x6e402e89a70852 0x145a006c02b0246 0x341b483510012 0x2540ec85a9094a) (w 0x12fc0c984d3055a 0x2c37b830f0162 0x177c08e85b10052 0xac09488a30242))) (q (q (w 0x260be86ff0dea 0x58c10488050559 0x240338033012a 0x4742c285bb0052) (w 0x6c00280030002 0x39c03282b48007 0x10a43ef88cd0542 0x437188c30372)) (q (w 0x204c3fa40058006 0x1b8c01a86cf01f6 0x2401886e08013 0x1b8c46180050de2) (w 0x92002c0010006 0xd52004c82507f2 0x2e09585e7084e 0x23a433282790749))))) (q (q (q (q (w 0xc1c005836906e2 0x5c01380fd09da 0x2e37185c107f2 0x13f425d86e500a5) (w 0x1b7c371800b0dc2 0x1400486f10036 0x532002c0030002 0x694110817500b2)) (q (w 0x1040eb801f006e 0x1a7c3728335094e 0x210c2ef86ed0116 0x125c04883b70242) (w 0x230c0dc81291146 0xa437483090dc6 0xfac0e640098db6 0x119c28c86810cca))) (q (q (w 0x2441288cd0542 0xc00286df0dc6 0xcd409740098002 0x24401886e101f6) (w 0x1bc400086e31186 0x1992005c0030012 0x48c12b8371074e 0x3ec0978335028a)) (q (w 0x87c19a86a4801b 0x34370830f02ae 0x1bc4005812b0be2 0xa436f86e30012) (w 0x6c0008003000a 0xe20189b68003 0xc46684530f0d 0x23401940038002)))) (q (q (q (w 0x4742c285bb00ce 0x1bfc25381d8800b 0x4842ef80050e06 0x2604c8000800b) (w 0xe6a005c0210001 0x223423d81f705ea 0x33c1fa87b508ee 0x4605a800f001b)) (q (w 0x39200ac7d710e1 0x1ac3ab401784be 0xa0c00b816d0dfe 0x33c01c801501be) (w 0x4c01e89110182 0x16ec22f8011012a 0x2c00d85c1023a 0xe00180090002))) (q (q (w 0x743a780af0111 0x341fa87b50046 0x2d400740098042 0x6c0048005012a) (w 0x452001c0010006 0x37412881010726 0x2001c0030002 0x1c0014001800e)) (w 0x4b98001005a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h61 h78 h79 h91 h96 h97 h107 h111 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1211,Z2278,Z3765⟩,⟨Z353,(R (R Z1499 u95 95) u125 125),Z2511,(R Z3923 u91 91)⟩,⟨(R u78 Z653 78),(R u98 Z1839 98),Z2872,Z4060⟩,⟨(R u82 Z997 82),Z2041,Z3333,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1242,(R Z2324 u111 111),Z3823⟩,⟨(R u65 Z434 65),(R u96 (R u78 Z1542 78) 96),(R (R Z2619 u55 55) u59 59),(R Z3984 u91 91)⟩,⟨(R (R u78 Z719 78) u80 80),Z1892,(R (R Z2938 u59 59) u61 61),(R Z4111 u121 121)⟩,⟨Z1044,Z2070,Z3491,Z1044⟩⟩,⟨⟨Z218,(R u82 Z1319 82),Z2358,Z3862⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),(R Z4017 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R u60 (R Z3096 u59 59) 60),(R Z4141 u115 115)⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3593,(R u18 Z1083 18)⟩⟩,⟨⟨Z310,(R Z1415 u32 32),Z2436,Z3899⟩,⟨Z601,(R u107 Z1781 107),Z2768,(R Z4040 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2005 u111 111) u119 119),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4164⟩,⟨(R Z1153 u55 55),(R u60 Z2235 60),Z3665,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1217 96),Z2285,Z3786⟩,⟨Z382,(R (R Z1521 u14 14) u32 32),(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨(R u79 Z658 79),Z1854,(R Z2884 u55 55),Z4079⟩,⟨(R u82 Z1008 82),Z2045,Z3359,(R u82 Z1008 82)⟩⟩,⟨⟨Z146,Z1251,Z2329,Z3829⟩,⟨(R u65 Z446 65),(R u63 Z1568 63),Z2653,Z3998⟩,⟨(R u79 Z761 79),(R Z1901 u97 97),(R u60 Z2969 60),(R Z4127 u115 115)⟩,⟨Z1058,(R u107 Z2091 107),Z3536,Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R u78 Z2365 78),Z3873⟩,⟨(R u79 Z539 79),(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z4024⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R Z3198 u61 61),Z4146⟩,⟨(R u18 Z1094 18),Z2166,Z3620,(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z331 79),Z1447,Z2453,Z3906⟩,⟨(R Z614 u80 80),(R u34 Z1800 34),Z2781,(R (R Z4044 u91 91) u115 115)⟩,⟨Z926,Z2011,(R u63 (R u60 Z3269 60) 63),Z926⟩,⟨(R (R Z1177 u95 95) u119 119),Z2241,Z3697,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1225 96),(R Z2299 u61 61),Z3801⟩,⟨(R Z400 u80 80),(R u96 Z1530 96),(R u98 (R u82 Z2583 82) 98),(R Z3934 u115 115)⟩,⟨(R u78 Z703 78),Z1867,(R (R Z2907 u119 119) u128 128),(R Z4097 u121 121)⟩,⟨(R u82 Z1012 82),Z2052,Z3392,(R u82 Z1012 82)⟩⟩,⟨⟨Z185,(R (R Z1285 u91 91) u121 121),Z2335,Z3835⟩,⟨Z455,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u60 Z2665 60),Z4004⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1910 34),(R (R Z3013 u121 121) u124 124),Z4132⟩,⟨Z1069,Z2117,Z3543,Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R Z1364 u59 59),(R u78 Z2370 78),Z3880⟩,⟨(R u107 Z547 107),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),(R Z4028 u115 115)⟩,⟨(R u82 Z902 82),Z1965,Z3223,(R Z4153 u115 115)⟩,⟨(R u82 Z1113 82),(R u107 Z2205 107),Z3637,(R u82 Z1113 82)⟩⟩,⟨⟨Z336,(R Z1471 u61 61),Z2460,(R Z3912 u115 115)⟩,⟨Z637,(R u34 Z1813 34),Z2788,(R Z4049 u91 91)⟩,⟨(R (R Z967 u91 91) u115 115),Z2020,Z3318,(R (R Z967 u91 91) u115 115)⟩,⟨Z1182,(R u107 Z2253 107),Z3739,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1231,Z2309,Z3810⟩,⟨(R Z405 u80 80),(R u96 (R u78 Z1538 78) 96),Z2598,Z3939⟩,⟨(R u78 Z714 78),Z1877,Z2920,Z4107⟩,⟨Z1037,Z2059,Z3432,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),(R Z2351 u14 14),Z3858⟩,⟨(R u78 Z492 78),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2697 u115 115) u124 124),Z4010⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u34 Z1917 34),(R u60 Z3087 60),Z4136⟩,⟨Z1075,(R u34 Z2134 34),Z3577,Z1075⟩⟩,⟨⟨(R Z296 u66 66),Z1397,(R u63 Z2385 63),Z3884⟩,⟨Z588,(R Z1768 u43 43),Z2761,Z4033⟩,⟨(R u82 Z909 82),(R Z1984 u55 55),(R (R Z3227 u125 125) u128 128),Z4158⟩,⟨(R u82 Z1120 82),(R u123 (R u107 Z2212 107) 123),Z3644,(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1494 u95 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3917⟩,⟨(R u79 (R u78 Z647 78) 79),(R u98 Z1828 98),Z2804,Z4056⟩,⟨(R u18 Z981 18),Z2030,Z3325,(R u18 Z981 18)⟩,⟨Z1192,Z2262,Z3759,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1213 96),Z2280,Z3773⟩,⟨Z376,Z1500,Z2512,Z3924⟩,⟨(R u78 Z654 78),(R u98 Z1840 98),(R Z2880 u55 55),Z4061⟩,⟨(R u82 Z998 82),Z2042,Z3335,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1245,(R (R Z2325 u111 111) u125 125),Z3826⟩,⟨(R u65 Z437 65),(R u78 Z1545 78),(R (R Z2620 u55 55) u59 59),Z3985⟩,⟨(R (R u78 Z720 78) u80 80),Z1894,Z2965,Z4113⟩,⟨Z1051,Z2074,Z3495,Z1051⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1323 82),(R u78 Z2359 78),Z3864⟩,⟨Z515,(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z4018⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z3177,(R Z4142 u115 115)⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3596,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z322 u15 15),(R u96 Z1432 96),Z2446,Z3900⟩,⟨Z607,(R u107 Z1790 107),Z2776,(R Z4041 u91 91)⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),(R u63 (R u60 Z3265 60) 63),(R Z4166 u121 121)⟩,⟨(R Z1154 u55 55),Z2236,Z3680,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1222 96),Z2287,Z3787⟩,⟨Z385,(R u96 Z1527 96),(R u34 (R u18 Z2560 18) 34),Z3931⟩,⟨(R u79 Z659 79),Z1855,Z2898,(R Z4091 u115 115)⟩,⟨(R u82 Z1009 82),Z2046,Z3368,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1254,Z2330,Z3830⟩,⟨(R u65 Z447 65),(R u63 Z1571 63),(R u60 Z2655 60),Z3999⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1903 u97 97),(R u60 Z2977 60),Z4128⟩,⟨Z1063,(R u107 Z2094 107),Z3538,Z1063⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),Z2367,Z3874⟩,⟨(R u107 Z542 107),(R u98 Z1739 98),(R Z2749 u119 119),Z4025⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),(R Z3199 u61 61),(R Z4147 u121 121)⟩,⟨(R u82 Z1103 82),(R u123 (R u107 Z2199 107) 123),Z3632,(R u82 Z1103 82)⟩⟩,⟨⟨Z333,Z1464,Z2456,Z3908⟩,⟨(R Z616 u80 80),(R u34 Z1801 34),Z2782,(R Z4045 u91 91)⟩,⟨Z934,Z2013,(R u63 (R u60 Z3270 60) 63),Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 Z2242 60),Z3703,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1226 96),(R Z2300 u61 61),Z3803⟩,⟨(R Z401 u80 80),Z1533,(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨(R u78 Z704 78),Z1868,(R (R Z2909 u119 119) u128 128),Z4104⟩,⟨Z1023,Z2054,Z3399,Z1023⟩⟩,⟨⟨(R Z190 u66 66),Z1288,Z2337,Z3837⟩,⟨(R (R Z484 u2 2) u14 14),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2670,(R Z4006 u115 115)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1911 34),(R (R Z3015 u121 121) u124 124),Z4133⟩,⟨Z1070,(R u34 Z2122 34),Z3572,Z1070⟩⟩,⟨⟨(R (R Z273 u2 2) u14 14),(R Z1366 u59 59),(R u78 Z2371 78),Z3881⟩,⟨(R u107 (R u79 Z551 79) 107),Z1746,Z2753,Z4029⟩,⟨(R u82 Z903 82),(R Z1979 u55 55),(R (R Z3224 u125 125) u128 128),(R Z4154 u115 115)⟩,⟨(R u82 Z1114 82),(R u123 (R u107 Z2206 107) 123),Z3639,(R u82 Z1114 82)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1473 u61 61),Z2472,Z3913⟩,⟨Z638,(R u34 Z1815 34),Z2793,Z4051⟩,⟨Z970,Z2021,Z3319,Z970⟩,⟨Z1185,(R u107 Z2254 107),Z3745,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1235,Z2311,Z3813⟩,⟨Z406,(R u96 Z1539 96),Z2604,Z3981⟩,⟨(R u78 Z716 78),Z1880,(R (R Z2933 u59 59) u61 61),(R Z4108 u115 115)⟩,⟨Z1038,Z2060,Z3471,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),(R Z2354 u14 14),Z3859⟩,⟨(R u78 Z497 78),(R u34 (R u1 Z1663 1) 34),Z2700,(R Z4011 u121 121)⟩,⟨Z830,(R u34 Z1922 34),(R u60 (R Z3092 u59 59) 60),Z4137⟩,⟨Z1076,(R u98 Z2145 98),Z3579,Z1076⟩⟩,⟨⟨Z300,(R u60 Z1398 60),(R u63 Z2390 63),Z3885⟩,⟨Z590,(R Z1770 u43 43),Z2762,(R Z4034 u91 91)⟩,⟨(R u82 Z910 82),Z1985,(R u63 Z3235 63),(R Z4159 u121 121)⟩,⟨Z1126,(R u123 (R u107 Z2216 107) 123),Z3647,Z1126⟩⟩,⟨⟨Z345,(R (R Z1495 u95 95) u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3920⟩,⟨(R u79 (R u78 Z648 78) 79),(R u98 Z1836 98),Z2805,Z4057⟩,⟨(R u18 Z983 18),Z2031,Z3327,(R u18 Z983 18)⟩,⟨Z1198,Z2267,Z3760,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,Z2281,Z3774⟩,⟨Z378,Z1507,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3926⟩,⟨(R u79 Z656 79),(R u98 Z1841 98),(R Z2881 u55 55),(R Z4062 u121 121)⟩,⟨(R u82 Z1000 82),Z2043,Z3339,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1247,(R (R Z2326 u111 111) u125 125),Z3827⟩,⟨(R u65 Z440 65),(R u78 Z1546 78),Z2647,Z3986⟩,⟨(R (R u78 Z721 78) u80 80),Z1898,(R u60 Z2966 60),Z4124⟩,⟨Z1052,Z2083,Z3496,Z1052⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1325 82),Z2361,Z3866⟩,⟨Z520,(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z4020⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),Z3194,Z4143⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3601,(R u18 Z1089 18)⟩⟩,⟨⟨(R u79 Z328 79),(R u96 Z1437 96),Z2448,(R Z3901 u91 91)⟩,⟨(R Z612 u80 80),(R (R Z1795 u97 97) u115 115),Z2778,(R Z4042 u91 91)⟩,⟨Z922,(R (R Z2009 u111 111) u119 119),(R u63 Z3266 63),Z922⟩,⟨(R Z1155 u55 55),(R u60 Z2239 60),Z3684,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1223 96),Z2294,Z3789⟩,⟨Z386,(R u96 Z1528 96),(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨(R u79 Z660 79),Z1862,Z2901,Z4093⟩,⟨(R u82 Z1010 82),Z2047,Z3380,(R u82 Z1010 82)⟩⟩,⟨⟨Z172,(R Z1282 u91 91),Z2331,Z3832⟩,⟨(R u65 Z449 65),(R u96 Z1643 96),(R u60 Z2656 60),Z4000⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1905,(R u60 Z2978 60),Z4129⟩,⟨Z1064,(R u107 Z2103 107),Z3539,Z1064⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),(R u78 Z2368 78),Z3875⟩,⟨(R u79 Z543 79),(R u98 Z1740 98),(R (R Z2750 u119 119) u125 125),Z4026⟩,⟨(R u18 (R Z900 u2 2) 18),Z1958,(R Z3200 u61 61),(R Z4148 u121 121)⟩,⟨(R u82 Z1107 82),(R u107 Z2200 107),Z3633,(R u82 Z1107 82)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1469 u61 61),Z2458,Z3909⟩,⟨(R Z617 u80 80),(R u34 Z1802 34),Z2783,(R Z4046 u91 91)⟩,⟨Z935,Z2016,(R u63 Z3272 63),Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R u60 Z2243 60),Z3735,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1227,(R Z2302 u61 61),Z3805⟩,⟨(R Z403 u80 80),Z1535,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨(R u78 Z706 78),Z1872,(R (R Z2910 u119 119) u128 128),Z4105⟩,⟨Z1025,Z2055,Z3417,Z1025⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1290 18),Z2341,Z3848⟩,⟨(R u78 Z486 78),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2692,Z4007⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1912 34),(R u60 Z3085 60),Z4134⟩,⟨Z1072,(R u34 Z2125 34),Z3574,Z1072⟩⟩,⟨⟨(R u78 Z275 78),(R Z1367 u59 59),(R u78 Z2374 78),Z3882⟩,⟨(R u107 (R u79 Z556 79) 107),Z1752,Z2755,Z4030⟩,⟨(R u82 Z906 82),(R Z1982 u55 55),(R (R Z3225 u125 125) u128 128),(R (R Z4155 u115 115) u121 121)⟩,⟨(R u82 Z1115 82),(R u123 (R u107 Z2210 107) 123),Z3641,(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z341 79),Z1478,(R (R Z2482 u111 111) u128 128),Z3914⟩,⟨(R u79 (R u78 Z645 78) 79),(R u98 Z1826 98),Z2794,Z4053⟩,⟨(R u18 Z971 18),Z2025,Z3320,(R u18 Z971 18)⟩,⟨Z1186,(R u107 Z2256 107),Z3756,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1236,Z2320,Z3816⟩,⟨(R u1 Z423 1),(R u96 (R u78 Z1540 78) 96),(R (R Z2615 u55 55) u59 59),Z3982⟩,⟨(R u78 Z717 78),Z1881,(R (R Z2934 u59 59) u61 61),Z4109⟩,⟨Z1039,Z2063,Z3488,Z1039⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),Z2356,Z3860⟩,⟨(R u78 Z498 78),(R u34 (R u1 Z1666 1) 34),Z2707,(R Z4012 u121 121)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R u60 (R Z3093 u59 59) 60),(R Z4138 u121 121)⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3582,(R u18 Z1077 18)⟩⟩,⟨⟨Z303,(R u60 Z1403 60),(R u63 Z2396 63),Z3886⟩,⟨Z593,(R u107 Z1777 107),Z2763,(R Z4036 u91 91)⟩,⟨(R u82 Z912 82),Z1988,(R u63 Z3236 63),Z4161⟩,⟨Z1129,(R (R u107 Z2218 107) u111 111),Z3651,Z1129⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1496 u95 95) u125 125),Z2488,Z3921⟩,⟨(R u78 Z650 78),(R u98 Z1837 98),Z2859,Z4058⟩,⟨(R u18 Z985 18),Z2039,Z3328,(R u18 Z985 18)⟩,⟨Z1201,Z2276,Z3762,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1216 96),Z2283,Z3784⟩,⟨Z380,Z1509,(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨(R u79 Z657 79),Z1852,(R Z2883 u55 55),Z4064⟩,⟨(R u82 Z1007 82),Z2044,Z3341,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1248,(R (R Z2328 u111 111) u125 125),Z3828⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),(R u60 Z2652 60),Z3994⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1900 u97 97),(R u60 Z2968 60),Z4126⟩,⟨Z1053,(R Z2086 u43 43),Z3522,Z1053⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),Z2363,Z3868⟩,⟨(R (R Z534 u15 15) u43 43),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z4022⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),Z3196,Z4144⟩,⟨(R u18 Z1093 18),(R u98 Z2161 98),Z3613,(R u18 Z1093 18)⟩⟩,⟨⟨Z330,(R (R Z1444 u91 91) u124 124),Z2450,Z3902⟩,⟨(R Z613 u80 80),Z1799,Z2779,(R Z4043 u91 91)⟩,⟨Z924,(R (R Z2010 u111 111) u119 119),(R u63 Z3267 63),Z924⟩,⟨Z1158,(R u60 Z2240 60),Z3686,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1224,(R Z2297 u61 61),Z3794⟩,⟨Z395,(R u96 (R u78 Z1529 78) 96),(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨Z663,Z1866,(R (R Z2906 u119 119) u128 128),Z4095⟩,⟨(R u82 Z1011 82),Z2051,Z3384,(R u82 Z1011 82)⟩⟩,⟨⟨Z184,(R (R Z1283 u91 91) u121 121),Z2332,Z3833⟩,⟨(R u65 Z450 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u60 Z2664 60),Z4003⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1906 34),Z2990,(R Z4130 u121 121)⟩,⟨Z1065,(R (R Z2115 u97 97) u121 121),Z3540,Z1065⟩⟩,⟨⟨(R u65 Z238 65),(R Z1363 u59 59),Z2369,Z3876⟩,⟨(R u107 (R u79 Z545 79) 107),(R u98 Z1742 98),(R Z2751 u125 125),Z4027⟩,⟨(R u82 Z901 82),Z1959,(R Z3201 u61 61),Z4152⟩,⟨(R u82 Z1109 82),(R u123 (R u107 Z2204 107) 123),Z3635,(R u82 Z1109 82)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1470 u61 61),Z2459,Z3911⟩,⟨Z618,(R u34 Z1812 34),Z2787,(R (R Z4047 u91 91) u121 121)⟩,⟨Z936,Z2019,Z3317,Z936⟩,⟨(R (R Z1181 u95 95) u119 119),(R u107 Z2250 107),Z3738,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1228 96),Z2307,Z3806⟩,⟨(R Z404 u80 80),(R u78 Z1536 78),Z2597,(R Z3937 u121 121)⟩,⟨(R u78 Z707 78),Z1874,(R Z2911 u128 128),Z4106⟩,⟨Z1032,Z2057,Z3427,Z1032⟩⟩,⟨⟨Z194,(R u18 Z1293 18),Z2343,Z3854⟩,⟨(R u78 Z491 78),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2695 u115 115) u124 124),Z4008⟩,⟨Z795,(R u34 Z1916 34),(R u60 Z3086 60),(R Z4135 u115 115)⟩,⟨Z1074,(R u34 Z2128 34),Z3575,Z1074⟩⟩,⟨⟨(R u78 Z293 78),Z1394,(R u78 Z2375 78),Z3883⟩,⟨Z571,Z1765,Z2757,(R Z4031 u121 121)⟩,⟨(R u82 Z907 82),(R Z1983 u55 55),(R (R Z3226 u125 125) u128 128),(R Z4157 u115 115)⟩,⟨(R u82 Z1119 82),(R u107 Z2211 107),Z3642,(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z343 79),Z1481,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3915 u121 121)⟩,⟨(R u79 (R u78 Z646 78) 79),(R u98 Z1827 98),Z2802,Z4055⟩,⟨(R u18 Z972 18),Z2028,Z3324,(R u18 Z972 18)⟩,⟨Z1188,(R u107 Z2258 107),Z3758,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1239,(R (R Z2323 u111 111) u125 125),Z3817⟩,⟨(R u1 Z426 1),(R u96 Z1541 96),(R (R Z2616 u55 55) u59 59),(R Z3983 u91 91)⟩,⟨(R (R u78 Z718 78) u80 80),Z1886,(R (R Z2935 u59 59) u61 61),Z4110⟩,⟨Z1043,Z2064,Z3489,Z1043⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1316 82),Z2357,Z3861⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z4016⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R u60 (R Z3094 u59 59) 60),Z4140⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3591,(R u18 Z1081 18)⟩⟩,⟨⟨Z306,(R u60 Z1404 60),Z2435,Z3895⟩,⟨Z595,Z1779,Z2767,(R Z4038 u91 91)⟩,⟨(R u82 Z914 82),Z1997,(R u63 Z3246 63),(R Z4162 u121 121)⟩,⟨(R Z1151 u55 55),Z2223,Z3661,(R Z1151 u55 55)⟩⟩,⟨⟨Z349,(R (R Z1497 u95 95) u125 125),Z2499,Z3922⟩,⟨(R u78 Z652 78),(R u98 Z1838 98),Z2871,(R Z4059 u115 115)⟩,⟨(R u18 Z986 18),Z2040,Z3331,(R u18 Z986 18)⟩,⟨(R u96 Z1210 96),Z2277,Z3763,(R u96 Z1210 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
