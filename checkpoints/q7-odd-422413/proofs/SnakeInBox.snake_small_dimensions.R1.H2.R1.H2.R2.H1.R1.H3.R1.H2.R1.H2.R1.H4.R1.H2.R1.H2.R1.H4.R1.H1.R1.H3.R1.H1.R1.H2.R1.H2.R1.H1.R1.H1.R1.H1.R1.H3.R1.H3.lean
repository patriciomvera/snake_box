import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577002 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14630559834) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106114751783085) (lf 1558296054712647706) (lf 3408193)) (node (lf 86321931657363) (lf 101717107974297) (lf 2007269) (lf 3383707)) (node (lf 8043618171440365453450) (lf 175926223011896) (lf 925801) (lf 12482723875)) (node (lf 56628540153895) (lf 1728595) (lf 1711436585663037532) (lf 12483076154))) (node (node (node (lf 10134610055) (lf 15435874405) (lf 10134610055) (lf 10134610055)) (lf 102816619602099) (lf 53332555816989) (lf 3408215)) (node (lf 100615985504407) (lf 1414163272302936090) (lf 13282160193960349040680) (lf 15369175064)) (node (lf 157232243359766) (lf 1728707) (lf 134706483716275) (lf 15704809578)) (node (lf 7046766631) (lf 7852433491) (lf 3260675) (lf 128655746220096))) (node (node (node (lf 13624270987) (lf 133056611369066) (lf 13624270987) (lf 13624270987)) (lf 12685058227) (lf 139103322218709) (lf 3514795)) (node (lf 972878685320454292) (lf 33539064504349) (lf 130307900334251) (lf 117658213859356)) (node (lf 106113677910169) (lf 1035945575462789314) (lf 139104664576213) (lf 123156980039726)) (node (lf 102816082649227) (lf 48934106587159) (lf 3391773) (lf 15704342595))) (node (node (lf 5570453523) (lf 12416639143) (lf 15101264032) (lf 3539315)) (node (lf 102815008792731) (lf 106115557073053) (lf 139104127393965) (lf 10603749406)) (node (lf 1400995) (lf 761933) (lf 1892535) (lf 123157516910646)) (node (lf 15906250925) (lf 136904298930391) (lf 3309867) (lf 15704342606)))) (node (node (node (node (lf 1597575) (lf 131956025983066) (lf 1597575) (lf 1597575)) (lf 132504104607919) (lf 121510733439131) (lf 3547567)) (node (lf 47830836387863) (lf 136902151184565) (lf 7047274535) (lf 10939990040)) (node (lf 1279072875734867994) (lf 106115288670369) (lf 16175169712) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 63227757748243) (lf 139104664527069) (lf 131953878499386))) (node (node (node (lf 13355901063) (lf 16241279077) (lf 13355901063) (lf 13355901063)) (lf 133603213631667) (lf 68725987057741) (lf 3293529)) (node (lf 100615985488007) (lf 103916399583387) (lf 136905372803273) (lf 133051108442136)) (node (lf 157232243359766) (lf 1679555) (lf 16309182643) (lf 16643981347)) (node (lf 15637749927) (lf 6241820693) (lf 3449251) (lf 138551351017536))) (node (node (node (lf 112161729912970) (lf 136355548954736) (lf 112161729912970) (lf 112161729912970)) (lf 12416622741) (lf 139103322218653) (lf 3342691)) (node (lf 50029859676187) (lf 68723839311901) (lf 129758144315562) (lf 126454307012636)) (node (lf 123705863938201) (lf 127557845983430) (lf 139104664330421) (lf 128654538260526)) (node (lf 6862972516324592599178) (lf 1540278906820018198) (lf 3440927) (lf 16241279043))) (node (node (lf 10403111059) (lf 828762948696850582) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 102814874558603) (lf 139100905906333) (lf 925803) (lf 119857371365406)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 66528305946681) (lf 128655075131446)) (node (lf 3154468903) (lf 123709622493337) (lf 3359031) (lf 16912449614)))) (node (node (node (node (lf 1335443) (lf 15033213024) (lf 1335443) (lf 1335443)) (lf 1080961229026328744) (lf 120960977617050) (lf 3293509)) (node (lf 30238650327047) (lf 9150449853405433594024) (lf 15638257891) (lf 105563317338136)) (node (lf 121508719763613) (lf 106115221553312) (lf 64329148424243) (lf 14362632278)) (node (lf 100617059360903) (lf 102158438020455122562727954) (lf 139104597410012) (lf 12885450816))) (node (node (node (lf 335897) (lf 16912449637) (lf 335897) (lf 335897)) (lf 8929061900174174208146) (lf 105180088500219139439820828) (lf 3490139)) (node (lf 7896026202252887867526) (lf 103366643826842) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 720663361889681550) (lf 1745101) (lf 68727597867123) (lf 100067235512366)) (node (lf 1400875) (lf 16443416787) (lf 3391755) (lf 14362894422))) (node (node (node (lf 95667109314694) (lf 138555109113976) (lf 95667109314694) (lf 95667109314694)) (lf 9002857885867424759956) (lf 9298154428528259072156) (lf 3178861)) (node (lf 50029725442059) (lf 139101174472891) (lf 110016382146554406048989228) (lf 136349911810076)) (node (lf 1008894837821505688) (lf 50033081278475) (lf 2040051) (lf 138550143057966)) (node (lf 8633913991695749628042) (lf 53332287348761) (lf 3195173) (lf 16912449603))) (node (node (lf 14161240211) (lf 66524279136309) (lf 8929278099347788546210) (lf 3539321)) (node (lf 120407194820755) (lf 9298023808194401632412) (lf 876647) (lf 128653464518686)) (node (lf 1417385) (lf 647239) (lf 13872496542763149099064) (lf 138550679928886)) (node (lf 97318524477583) (lf 136904298930329) (lf 3522871) (lf 15369683030)))) (node (node (node (node (lf 581639) (lf 131956428636256) (lf 581639) (lf 581639)) (lf 32439284424723) (lf 1810525) (lf 3162443)) (node (lf 84022336846697872777953286) (lf 1531963) (lf 15504007335) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 680003) (lf 1666395090623021106) (lf 15033720928)) (node (lf 8486322024707362447522) (lf 8043744303020015894674) (lf 1139544861982818492) (lf 119859653066816))) (node (node (node (lf 5033517067) (lf 133056342933606) (lf 5033517067) (lf 5033517067)) (lf 4094107701) (lf 123709890977949) (lf 3375457)) (node (lf 828750302635278484) (lf 35738222026805) (lf 7315742763) (lf 105563585773596)) (node (lf 87421510402190) (lf 56630687948871) (lf 68727597867093) (lf 13087653934)) (node (lf 102816082665643) (lf 16443482325) (lf 3277079) (lf 15033983072))) (node (node (lf 1812127763) (lf 1396146674501730326) (lf 15101296856) (lf 3359091)) (node (lf 50029859659787) (lf 139100906021037) (lf 139104127639757) (lf 95668115193886)) (node (lf 352291) (lf 981896882577490058) (lf 1990887) (lf 13087719478)) (node (lf 11879686315) (lf 12691900403601495457816) (lf 3162407) (lf 15033172046))) (node (node (lf 29139004497941) (lf 66524279136297) (lf 958565) (lf 3391869)) (node (lf 120409073868947) (lf 175926223011896) (lf 843823) (lf 138549069316126)) (node (lf 1876141) (lf 7584096335) (lf 16712016057) (lf 12482887738)) (node (lf 792729753094504590) (lf 1794139) (lf 3506491) (lf 133055269191766))))) (node (node (node (node (node (lf 1138823) (lf 15369715802) (lf 1138823) (lf 1138823)) (lf 132503030849709) (lf 1558296054712582170) (lf 3440961)) (node (lf 954862087519248530) (lf 106115288719529) (lf 1892455) (lf 85772107743256)) (node (lf 1286173) (lf 106115557171377) (lf 132507057856689) (lf 12483584058)) (node (lf 30239724199943) (lf 63227757764691) (lf 1711436585663037500) (lf 15369453626))) (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 102816485367955) (lf 68725718605909) (lf 3424599)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 136905372803303) (lf 126454038577176)) (node (lf 157232243359766) (lf 1859779) (lf 134706483585203) (lf 16107044899)) (node (lf 7046897705) (lf 5704933397) (lf 3293443) (lf 131954281152576))) (node (node (node (lf 11476885643) (lf 136355146301546) (lf 11476885643) (lf 11476885643)) (lf 12148170901) (lf 123709890928797) (lf 3539297)) (node (lf 1269787) (lf 33539064438813) (lf 130307900137643) (lf 119857237147676)) (node (lf 123705863954585) (lf 963880284776317062) (lf 139104664576181) (lf 11677769774)) (node (lf 129205167055019) (lf 1540279456911474758) (lf 3490077) (lf 15705071722))) (node (node (lf 10134659219) (lf 12282388647) (lf 123709823844512) (lf 3342709)) (node (lf 120407194837147) (lf 139101174472877) (lf 8855504637150434525356) (lf 13087522846)) (node (lf 1466531) (lf 893005) (lf 1761463) (lf 12214640694)) (node (lf 12684992653) (lf 123709622509721) (lf 3359023) (lf 16107044942)))) (node (node (node (node (lf 1204363) (lf 133055537627226) (lf 1204363) (lf 1204363)) (lf 132504104607917) (lf 121510733373595) (lf 3178821)) (node (lf 47832447000599) (lf 106115288604825) (lf 57731273252903) (lf 95667712540696)) (node (lf 103914654638235) (lf 106115490054320) (lf 16175136944) (lf 639011)) (node (lf 100617059377319) (lf 63228026183699) (lf 139104664527037) (lf 133053390143546))) (node (node (node (lf 13356032135) (lf 16242221170) (lf 13356032135) (lf 13356032135)) (lf 133603213598867) (lf 68725987057693) (lf 3359067)) (node (lf 118208171532423) (lf 102816351084699) (lf 136905372803241) (lf 136349643374616)) (node (lf 88521357615255) (lf 1745091) (lf 133605898215603) (lf 16644333688)) (node (lf 12416589993) (lf 7852433429) (lf 3514795) (lf 639043))) (node (node (node (lf 96217938911371) (lf 138554572243056) (lf 96217938911371) (lf 96217938911371)) (lf 16443187381) (lf 139103053717661) (lf 3178857)) (node (lf 32437539397651) (lf 106115557187765) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 123708011454621) (lf 1663051) (lf 9298276040563618513108) (lf 131953073193006)) (node (lf 8633913991695816810658) (lf 972895731106496662) (lf 3490079) (lf 16241942642))) (node (node (lf 12013723795) (lf 1515577) (lf 133606435250403) (lf 3424633)) (node (lf 120407060603019) (lf 7084401006900703232156) (lf 925799) (lf 123155906297886)) (node (lf 1384611) (lf 15906611405) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 166029410254886) (lf 136903762026649) (lf 3408183) (lf 119861129461846)))) (node (node (node (node (lf 1597587) (lf 15369764960) (lf 1597587) (lf 1597587)) (lf 1080969475564863656) (lf 120960977551514) (lf 3342661)) (node (lf 47830836371463) (lf 9150449853405433594008) (lf 128108608643239) (lf 10201096216)) (node (lf 121508719730837) (lf 1597507) (lf 1666395641519816786) (lf 14630469667)) (node (lf 127005875364007) (lf 120410819158163) (lf 139104597409980) (lf 13087801408))) (node (node (node (lf 1138699) (lf 16913309820) (lf 1138699) (lf 1138699)) (lf 1482805) (lf 123709890978005) (lf 3539291)) (node (lf 7896026205551422750854) (lf 103366643761306) (lf 9150666052578913616040) (lf 95667980976156)) (node (lf 87971601793174) (lf 1876173) (lf 66528306159701) (lf 102266258800686)) (node (lf 25841543503883) (lf 14295916693) (lf 3178773) (lf 14630469699))) (node (node (lf 1543675923) (lf 1499191) (lf 1843297) (lf 3309933)) (node (lf 50031738724379) (lf 103916399665309) (lf 139104396091627) (lf 138548935098396)) (node (lf 1008911880453079196) (lf 99740291179273090748661770) (lf 2040039) (lf 102266795671606)) (node (lf 4094009387) (lf 66526426882073) (lf 3227941) (lf 16913031292))) (node (node (lf 14161436819) (lf 35737953558569) (lf 827491) (lf 3187075)) (node (lf 102815008776331) (lf 9298010295745849426076) (lf 876623) (lf 131951999451166)) (node (lf 1482921) (lf 5302214727) (lf 1693419987324829752) (lf 105565599039546)) (node (lf 96218744414351) (lf 136903761928345) (lf 3359035) (lf 126458199326806)))) (node (node (node (node (lf 2617434119) (lf 133055940280416) (lf 2617434119) (lf 2617434119)) (lf 63225878470707) (lf 53332555817045) (lf 3162451)) (node (lf 87421443301523) (lf 32439015923739) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 8117414155484147122316) (lf 811075) (lf 16443662563) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 8929188018558074372242) (lf 3162371) (lf 123158187999296))) (node (node (node (lf 1197998185629564939) (lf 136354877866086) (lf 1197998185629564939) (lf 1197998185629564939)) (lf 7852204085) (lf 139103053766869) (lf 3408225)) (node (lf 972865490711134356) (lf 35738222026797) (lf 59930565173323) (lf 10469531676)) (node (lf 88521357631641) (lf 47834057990151) (lf 68727597867061) (lf 11677581358)) (node (lf 96218878664843) (lf 14832803989) (lf 3375385) (lf 1876163))) (node (node (lf 3422740499) (lf 1396146124410372118) (lf 123709823844512) (lf 3391859)) (node (lf 50031738740763) (lf 139100906021021) (lf 139104127639725) (lf 100066161770526)) (node (lf 417827) (lf 1053954476615417994) (lf 1990871) (lf 12214452278)) (node (lf 12684992683) (lf 123709622509781) (lf 3211559) (lf 827470))) (node (node (lf 46731190542357) (lf 66524279136281) (lf 1876195) (lf 3416479)) (node (lf 120409073868939) (lf 175926223011896) (lf 647215) (lf 11678277678)) (node (lf 1876149) (lf 794703) (lf 136905641238745) (lf 117660227125306)) (node (lf 96768768688270) (lf 51133398278171) (lf 3522875) (lf 136353804124246))))) (node (node (node (node (node (lf 1204359) (lf 126458467762266) (lf 1204359) (lf 1204359)) (lf 106114751783081) (lf 1558295504352788506) (lf 3506497)) (node (lf 1237015) (lf 106115288719513) (lf 57731273482279) (lf 86871619387416)) (node (lf 1279072873654468628) (lf 106115557171361) (lf 16175169768) (lf 12885426211)) (node (lf 56628540203047) (lf 63228026200147) (lf 1711436585662906428) (lf 126456320278586))) (node (node (node (lf 13355835527) (lf 15705350250) (lf 13355835527) (lf 13355835527)) (lf 133603213615283) (lf 68725718605853) (lf 3490135)) (node (lf 100615985488019) (lf 103916399648939) (lf 132506789404873) (lf 128653061865496)) (node (lf 19193389082) (lf 1459221260487196738) (lf 16309313747) (lf 16107462768)) (node (lf 11879653543) (lf 6241853525) (lf 3326211) (lf 133053792796736))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 16443154611) (lf 139103322218701) (lf 3162467)) (node (lf 17044376608779) (lf 68723570860077) (lf 129758144512202) (lf 123155772080156)) (node (lf 123708011454623) (lf 14564270279) (lf 139104933028053) (lf 15369355310)) (node (lf 129204361715851) (lf 1540279456911474710) (lf 3359007) (lf 16107044931))) (node (node (lf 10403094675) (lf 12282388631) (lf 1859683) (lf 3252619)) (node (lf 102814874558611) (lf 139101174472861) (lf 9298226494919463764140) (lf 10603839518)) (node (lf 1859747) (lf 7315628109) (lf 1117025763931635894) (lf 15369420854)) (node (lf 15906349229) (lf 136903762043081) (lf 3162419) (lf 16241279054)))) (node (node (node (node (lf 1335435) (lf 136354072559706) (lf 1335435) (lf 1335435)) (lf 132504104607913) (lf 120960977617098) (lf 3227973)) (node (lf 30238650327059) (lf 136902151184553) (lf 6913024071) (lf 100065759117336)) (node (lf 121506840682651) (lf 106115490054304) (lf 132506990739632) (lf 1335374)) (node (lf 96218610196615) (lf 102157552558725185994768402) (lf 139104664395965) (lf 136351925076026))) (node (node (node (lf 891803995751956615) (lf 16643981413) (lf 891803995751956615) (lf 891803995751956615)) (lf 8929061901273753084066) (lf 68725718556701) (lf 3391835)) (node (lf 118209782210711) (lf 846779546229620890) (lf 132506789159081) (lf 138548666662936)) (node (lf 88521357615247) (lf 1679561) (lf 1099011914909499570) (lf 16912449571)) (node (lf 15637815465) (lf 14564368595) (lf 3547567) (lf 1597518))) (node (node (node (lf 96217938911367) (lf 136355683172466) (lf 96217938911367) (lf 96217938911367)) (lf 12685058197) (lf 139103053652125) (lf 3211625)) (node (lf 50029725442067) (lf 106115557187757) (lf 129207784521898) (lf 131951865233436)) (node (lf 123708011454617) (lf 50033081294923) (lf 9298276040563618513076) (lf 133052584837166)) (node (lf 8633859947400709554314) (lf 1777753) (lf 3522847) (lf 16643981379))) (node (node (lf 14161207443) (lf 35737953558581) (lf 8634112179769926238370) (lf 3449251)) (node (lf 120409073885339) (lf 9298023808194401697964) (lf 925775) (lf 15369224222)) (node (lf 1417379) (lf 5302214727) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 97318524510375) (lf 136904298930377) (lf 3424567) (lf 123159664394326)))) (node (node (node (node (lf 873787397950750854) (lf 126458870415456) (lf 873787397950750854) (lf 873787397950750854)) (lf 1466419) (lf 990912328639266970) (lf 3162439)) (node (lf 47832447049751) (lf 9150418326558640242840) (lf 15638257863) (lf 13087473688)) (node (lf 6936696433977169445004) (lf 581699) (lf 1666395641519816754) (lf 14631067738)) (node (lf 127005338427527) (lf 133605361377491) (lf 139104597278908) (lf 12885540928))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 3557187605) (lf 123709890977997) (lf 3244381)) (node (lf 1253401) (lf 102816283967642) (lf 1925227) (lf 100066027552796)) (node (lf 87971601793166) (lf 1026937276964864194) (lf 68727329415253) (lf 105564793733166)) (node (lf 58827831894059) (lf 14832836821) (lf 3195157) (lf 14631329882))) (node (node (lf 1812111379) (lf 1396146674501828646) (lf 193520556802136) (lf 3285391)) (node (lf 32437673615379) (lf 139100906021045) (lf 132507057873101) (lf 10603487262)) (node (lf 1008911880453062808) (lf 129207314784459) (lf 2040023) (lf 105565330604086)) (node (lf 7315234859) (lf 66526963769429) (lf 3309861) (lf 14362001486))) (node (node (lf 7748434236364146507923) (lf 35737953558553) (lf 860261) (lf 3219847)) (node (lf 120407194820747) (lf 9298023808193998979228) (lf 876591) (lf 133051511095326)) (node (lf 1876137) (lf 6510207053) (lf 16712114361) (lf 12482797626)) (node (lf 792729753094504590) (lf 9150593986187843240136) (lf 3391803) (lf 128657222615126)))) (node (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 63225610002451) (lf 53332555817037) (lf 3293523)) (node (lf 100615582834835) (lf 1414163272303001642) (lf 1908841) (lf 123155503644696)) (node (lf 1302559) (lf 1630403) (lf 16443662547) (lf 15436374118)) (node (lf 8486322021408760414342) (lf 8929206032956583854226) (lf 3187075) (lf 15369502784))) (node (node (node (lf 10403045515) (lf 138553901154406) (lf 10403045515) (lf 10403045515)) (lf 93091568025198314593337364) (lf 139103053766861) (lf 3440993)) (node (lf 972878684850667668) (lf 35738222026781) (lf 7181262891) (lf 13087506460)) (node (lf 106113677910173) (lf 12027736546106338197510) (lf 112434676557187076642734132) (lf 117659421818926)) (node (lf 129204361732267) (lf 16443416725) (lf 3424537) (lf 15435874371))) (node (node (lf 5570224147) (lf 101717107957927) (lf 123709823844512) (lf 3424627)) (node (lf 87421711769747) (lf 106115557138589) (lf 139104396091597) (lf 102265185058846)) (node (lf 811043) (lf 1679437) (lf 1990839) (lf 117659958689846)) (node (lf 15906218155) (lf 136903762043093) (lf 3309863) (lf 1876046))) (node (node (lf 10182981059645284720658) (lf 66524816023577) (lf 1908965) (lf 3441021)) (node (lf 6862900449933387776138) (lf 21475369020) (lf 13503521123394619293742) (lf 12214255651)) (node (lf 1026919682631073954) (lf 925775) (lf 1121530463204868280) (lf 119859250413626)) (node (lf 96768768655502) (lf 51133398212635) (lf 3350935) (lf 138552827412566))))) (node (node (node (node (node (lf 1335431) (lf 128657491050586) (lf 1335431) (lf 1335431)) (lf 132503030849705) (lf 121510733439179) (lf 3522881)) (node (lf 30238650343447) (lf 106115288703129) (lf 7047274567) (lf 10200834072)) (node (lf 10478164998020038606868) (lf 106115557105825) (lf 132506990739632) (lf 12886237248)) (node (lf 56628540137479) (lf 63228026216531) (lf 1711436585126035516) (lf 128655343566906))) (node (node (node (lf 11208417415) (lf 16108003440) (lf 11208417415) (lf 11208417415)) (lf 102816619585683) (lf 68725987057749) (lf 3539287)) (node (lf 118208171532435) (lf 103916399648923) (lf 132506789404841) (lf 131951596797976)) (node (lf 19193389078) (lf 1646787) (lf 16309313715) (lf 16241680498)) (node (lf 12416524455) (lf 7852466261) (lf 3350935) (lf 136352327729216))) (node (node (node (lf 13624500363) (lf 133057014022256) (lf 13624500363) (lf 13624500363)) (lf 12685090997) (lf 123709890863261) (lf 3309923)) (node (lf 32437673631771) (lf 68723570860061) (lf 129758144512170) (lf 15369207836)) (node (lf 106113677893785) (lf 15638143177) (lf 139104933028021) (lf 126455514972206)) (node (lf 129205167022219) (lf 1540279456911376406) (lf 3408159) (lf 16107724912))) (node (node (lf 12013707411) (lf 12282290327) (lf 63229100089443) (lf 3375481)) (node (lf 120407060603027) (lf 139100905971869) (lf 9298240007367613317292) (lf 117658348077086)) (node (lf 368681) (lf 14832738507) (lf 2039929) (lf 126456051843126)) (node (lf 1433647) (lf 136904298930389) (lf 3391797) (lf 16643981390)))) (node (node (node (node (lf 1597579) (lf 138553095848026) (lf 1597579) (lf 1597579)) (lf 864788446912544936) (lf 990912328639266970) (lf 3260741)) (node (lf 47832446984211) (lf 136902151184537) (lf 6912794663) (lf 102264782405656)) (node (lf 121506572230805) (lf 106115489988768) (lf 1990771) (lf 14362001443)) (node (lf 127005338443943) (lf 102158438002440724053245970) (lf 139104127525053) (lf 138550948364346))) (node (node (node (lf 204807) (lf 16644874360) (lf 204807) (lf 204807)) (lf 8929043885775664726162) (lf 68725718491165) (lf 3440987)) (node (lf 118209782145159) (lf 103366643826858) (lf 136904835670185) (lf 86871887822876)) (node (lf 88521357582479) (lf 1745097) (lf 2007157) (lf 16912769148)) (node (lf 15637881001) (lf 14832804051) (lf 3383707) (lf 14362001475))) (node (node (node (lf 86871016292486) (lf 138554706460786) (lf 86871016292486) (lf 86871016292486)) (lf 16443220149) (lf 8265136760400524181660) (lf 3309929)) (node (lf 32437539397643) (lf 106115557187741) (lf 1941613) (lf 133051376877596)) (node (lf 864779649745649816) (lf 58829979639883) (lf 9150688575524852891828) (lf 136351119769646)) (node (lf 8633913990596238000266) (lf 66526963769431) (lf 3178789) (lf 16644595832))) (node (node (lf 12013756563) (lf 31339772813337) (lf 8929260084949279064226) (lf 3506553)) (node (lf 102815008776339) (lf 9298023808194401697948) (lf 925743) (lf 126454441230366)) (node (lf 1482915) (lf 647243) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 97318524510351) (lf 123709622395033) (lf 3506487) (lf 14362124374)))) (node (node (node (node (lf 319495) (lf 128657893703776) (lf 319495) (lf 319495)) (lf 32439284441139) (lf 120410617757850) (lf 3342663)) (node (lf 47832446984199) (lf 9150449853405433495704) (lf 15638257831) (lf 10201186328)) (node (lf 8117288054694580748428) (lf 614467) (lf 1666395641519685682) (lf 15033172003)) (node (lf 6715398561535624495238) (lf 120410953375891) (lf 139104060407996) (lf 117660629778496))) (node (node (node (lf 5033385995) (lf 131956831289446) (lf 5033385995) (lf 5033385995)) (lf 7852171315) (lf 139103322218715) (lf 3318163)) (node (lf 10330573028832560988180) (lf 1548349) (lf 7315742819) (lf 102265050841116)) (node (lf 87971601760398) (lf 1630279) (lf 68727329415221) (lf 11677491246)) (node (lf 90068884478223274941366282) (lf 16443449557) (lf 3277077) (lf 15033172035))) (node (node (lf 3422724115) (lf 1396146674501828630) (lf 123709890961569) (lf 3309935)) (node (lf 32437673615371) (lf 103916399599773) (lf 132507057873069) (lf 10940039198)) (node (lf 319523) (lf 129207314768011) (lf 2039991) (lf 12214362166)) (node (lf 7315365933) (lf 66526963769369) (lf 3326245) (lf 14630469710))) (node (node (lf 1220629) (lf 66524816023607) (lf 893029) (lf 3375485)) (node (lf 120409073901723) (lf 175926223011896) (lf 843855) (lf 136350046027806)) (node (lf 1482925) (lf 647245) (lf 16712016089) (lf 13087752250)) (node (lf 96768768688294) (lf 9150562459341049888920) (lf 3440955) (lf 131955757547606)))) (node (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3359063)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 66528037642343) (lf 10201374744)) (node (lf 157232243359766) (lf 1663171) (lf 16443662515) (lf 15704342563)) (node (lf 3825541159) (lf 6241820755) (lf 3195139) (lf 126456722931776))) (node (node (node (lf 11476787339) (lf 131957099724906) (lf 11476787339) (lf 11476787339)) (lf 12416622771) (lf 139103053766813) (lf 3490145)) (node (lf 972878685320454294) (lf 68723839311931) (lf 130307900334283) (lf 10469621788)) (node (lf 123705863954589) (lf 127007083520135) (lf 139104933028083) (lf 119858445107246)) (node (lf 129205167038635) (lf 1761367) (lf 3522841) (lf 15436636262))) (node (node (lf 5570256915) (lf 12416639155) (lf 15101296800) (lf 3506547)) (node (lf 87421711769739) (lf 139101174472885) (lf 139104396091565) (lf 105563719991326)) (node (lf 1368227) (lf 630859) (lf 1892567) (lf 119858981978166)) (node (lf 12685025453) (lf 123709622509769) (lf 3244331) (lf 15435874382))) (node (node (lf 10182981059645553156114) (lf 106115288719541) (lf 1941733) (lf 3539325)) (node (lf 8043492070650799079562) (lf 21475369016) (lf 1974385) (lf 12215148598)) (node (lf 1368103) (lf 925793) (lf 2072701) (lf 123157785346106)) (node (lf 96218677297294) (lf 1558296054712647754) (lf 3375425) (lf 123159932829786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214e27584ed0fbd 0x215641b84ef0e8d 0x215427584f90e95 0x171634085c490ab) (w 0x216609188578bfe 0x17fa42dc3d70d45 0x215c17e485d8d02 0x218606d812290bf)) (q (w 0xbfc303c5ad0c0d 0x20ec42d881490c7 0xbfc2d5860490b7 0x19b433548658b96) (w 0x15b4434c60310cf 0x1a042f1486b85fe 0x21b6336863c8bc7 0x171431c486f8cd6))) (q (q (w 0x21ce340866690e3 0x20da2f9c6810be5 0xdfc379487586fe 0x16a430182fe90ef) (w 0x180a43cc56f0cd6 0x21cc2f4487b8cda 0xc7c19184c490e7 0x21fe2d5866e90fb)) (q (w 0x7fa2e6c5ad0b99 0x108436648818386 0x25443048839012 0x221e15e86cc910b) (w 0x222636c81c30db9 0x222e27484f1106d 0x52446c0db0249 0x1792447c1630456)))) (q (q (q (w 0x2b409c45e58ce6 0x224613b8254815b 0x49a449c2bf05f1 0x7742c94895810e) (w 0x17cc2ff489783b6 0x4da44dc29d1133 0x1724093489d828a 0x1e6c21b87a8913f)) (q (w 0x134c28248a18f32 0x10dc0a6845e9147 0x18d4332860c914b 0x1312218c431064a) (w 0x215c093460d89a6 0xa1c0be463585fa 0x22a61f78460914f 0x22ae2db86550c1d))) (q (q (w 0x22b633c867b0c75 0x22be3d887110029 0x12c00a48b18096 0x22ce39787d30ea2) (w 0x18fa45ac5af0ced 0x22de302863f8c82 0x17b245cc20d0621 0x19ec30045a98b52)) (q (w 0x22f617e88bb8cf2 0x22fe07380eb0029 0x18e4315c6810c55 0x230e2d585f89183) (w 0x171c2fac67b0be9 0x230e4618630918b 0x1ddc38188bf0ef9 0x1ed438a8014917f))))) (q (q (q (q (w 0x3b407280e90e2b 0x18ac33b48bf917e 0x1cbc3e98014918f 0x1e4c38380149193) (w 0x1c643dc80148e0f 0x1ddc38180148e33 0xc94455807c8e07 0x1114220833480fb)) (q (w 0x165c0f0830e9157 0xa2c45348cb85c6 0x233621b845e914f 0x3f6007801301f9) (w 0x233e18f83210819 0x15ba468c6810bd1 0x21a42b7487f90fe 0x235646885fe91a7))) (q (q (w 0x16ac2f748d784b2 0x236e2e5825911b3 0x237623f84810b21 0x172446fc66d0c45) (w 0x187a471c3c711c3 0x239e33388e58d02 0x2ca474c5a90b91 0x1bfc00a48eb80d2)) (q (w 0x21fc31246ff8eb2 0x23b6100830e90ff 0x9dc3fd48ef85c6 0xcd2478c7970eba) (w 0xf3c3b748f3887a 0x18e247ac7610eba 0x19ec33c48f791ca 0x16ae2d585ca91f3)))) (q (q (q (w 0x20722e5c85d0c3d 0x187e3b0879b04ee 0x1cf4165820502f9 0x77c3bd87f10e22) (w 0x20cc39788a690bb 0x48247dc2cd05a2 0x1c440be48fd91c6 0x182c19247118fe2)) (q (w 0x5840b182ae91ff 0x11fc24085929203 0x229e48088a71207 0x229c419872f02f9) (w 0x1b92397c2870516 0x1e52480c6f309da 0x175a482c7a309da 0x10422d3c1690b4e))) (q (q (w 0x12c09a45d780da 0x242604d8132920f 0x764157490b81de 0xac2486c2cd0616) (w 0x22dc17e490f85a2 0x1d040e087189223 0x3cc07787149227 0x70c0fb491581ee)) (q (w 0x24660258138922f 0x70c264491b81e6 0x247e104830a923b 0x96c14f85f50bd5) (w 0x248e23584c69243 0x18b2492c0f10265 0x24a631089278cf6 0x23a408f492b8802)))))) (q (q (q (q (q (w 0x16d633a85b4925b 0x1fca497c5cd023d 0x227a498c7f70946 0xc3a2f6c5ed0cda) (w 0x24ce171889f8416 0x9341dd81130105 0x238e47181268227 0x24d63df84eb0f8d)) (q (w 0x1bc249bc0630225 0x1b9249cc6f309d2 0x1bc249dc6ef09ee 0x1b4a49ec6e509e6) (w 0x1b2249fc2bf057a 0x1e2a4a0c785057a 0x1d424a1c6cf057a 0x21124a2c6b30592))) (q (q (w 0x1e524a3c6cb0592 0x7740fb494989f6 0x2194093494b8a12 0x1bec39c801490cb) (w 0xeec08780828df7 0x13dc3f9406580ca 0x1c3400a410f8faa 0x119c37843bb8f5a)) (q (w 0x3243ff44678dea 0x7040fd470d8d8a 0x66e0af819a929b 0x253e27884eb107d) (w 0x25460c5820503f9 0x1e1437780c70d91 0xb2c11082ae92a7 0x255e1a3850a92ab)))) (q (q (q (w 0x256641f84f50e95 0x256427784e90e91 0x1cf41e7874e92b3 0x1d0427a881692b7) (w 0x207c21287fe92bb 0x794264495f8d8a 0x1274285496183b6 0xa5c0b9829292c7)) (q (w 0x5c40bb82948527 0x25962ff82fe852f 0x19b432e49678b5e 0x1a0634086588cbb) (w 0x142a4b4c4cf0a11 0x4ec099496b835e 0x25be45d82fa92db 0x19ec2f549718b0a))) (q (q (w 0x22d645a865892e7 0x1fda4bac24705e5 0x11fc272497786fe 0x157c2ad883889cb) (w 0x1fcc2ac87f892f3 0x91c158497992f2 0x23e4334497b847e 0x25fe44c829e92fb)) (q (w 0xac415a81db0399 0x260e339859a9303 0x15ba4c2c49d0ad9 0xf5c2b745338a66) (w 0x262629886f6930f 0x199a32dc67b0cb5 0x196428a498b8d02 0x17fc10a85af8b5e))))) (q (q (q (q (w 0x263626785048cb3 0x1fea08fc5ab023d 0x1fca4c7c83b0abe 0x263e4c785530aaa) (w 0x1e824c8c5ff05f9 0x1be24c9c84304ee 0x15543fc49899312 0x156c3fd49958aa2)) (q (w 0x9a24cac995109a 0x166c0004997842a 0x86c4ca459b8b3a 0x167612c825b04f6) (w 0x142a4ccc20912ed 0x175c09c499b8412 0x14c428b499d81e2 0x9644398572933f))) (q (q (w 0x268e44c82fc9343 0xbf24d2c1d9039d 0x22f42c249a7857e 0x7fc4d281fc917b) (w 0x17a64b385e8934b 0x259e0af816103fd 0x9dc35549a5934a 0x226415049a984ea)) (q (w 0x6660af81989357 0x5cc10682f30615 0x6d43a749ad82e2 0x9dc39a41b58f1a) (w 0x16b42fd49af8e62 0x17ee26785868b5b 0x1f9a4d8c5310b09 0x261a4d9c7d50aaa)))) (q (q (q (w 0x11ec237498784f6 0x17cc33b49b582ca 0x10c02284cc936f 0x26ee26784c69373) (w 0x187c13d81410d39 0x20624dec81d04a6 0x10426649bf86fa 0x9dc17f49c1807e)) (q (w 0x27161bf87e29387 0x131a4e3c86f0ae5 0x70c0fd49c989a6 0x14bc15b85949397) (w 0x273e2698590939b 0x1f3a4e8c2770dbd 0x14624e9c79304ee 0x154423749d58436))) (q (q (w 0x158423749d78aa6 0x10ec47949d98aba 0x23ce4e287d88877 0x276e0bb854f112d) (w 0x95a4eec3b70a9d 0x9ec043892d925a 0x2786122859493bf 0x10424edc9db0399)) (q (w 0x93c2c849e381f2 0x7840fd49e58b2e 0x77c0fd49e783ba 0x279c2cb89e983b6) (w 0x27ae0d281fa93cf 0x7fc0d280270339 0x86c14f49ed83f6 0x9ec0a0869893df))))))) (q (q (q (q (q (q (w 0xe6a4f8c25311e2 0xa0c18549f38762 0x27de252850493eb 0xad243dc87b05f5) (w 0xee42cb49f981ee 0xc7c190841693f7 0x186e339861a93fb 0xe36192838d0c16)) (q (w 0x4ca30cc6730c31 0x14c43f449ff828a 0x280e24e849a9403 0x260615a81611301) (w 0x1162502c2d10b29 0x9ec3d34a07875a 0xeb41d784589413 0x28361be87a29417))) (q (q (w 0x1ae2507c4350669 0x10d42064a11858e 0x28560bb82129427 0x141428481ad0961) (w 0xf6c1ef8334942f 0x286e0ef82ea9433 0xcd250ec13f08bd 0x25cc3164a1f87da)) (q (w 0x28861b3841092e7 0x15ba507c433141d 0x28962988a2387a6 0x7fa513ca1908b1) (w 0x1a2400a4a29838a 0x91c18746898d2a 0x5dc1088a2b8622 0x260c3054a2d82e6)))) (q (q (q (w 0x52305c3250002 0x6ac14a416b82d6 0x117a4c1c30f061a 0xfdc2304a2f828a) (w 0x2272518c32d0662 0xad2519c13500d2 0xb3415942298452 0x28de1be87f6946b)) (q (w 0x103251cc3b70b21 0x34c3604a3b875a 0x11ec2364a3d8fd6 0x2446488845488db) (w 0x1cec51fc37d0e95 0x25fe4bf82fc9483 0x1652521c1431215 0x288420b4a45886e))) (q (q (w 0x291e04481229443 0x492524c67b0b8d 0x293614f8a4b918a 0x11be2ad855f08dd) (w 0x86c200897304ad 0xd443054973870e 0x2314150434d869a 0x29460638a47149f)) (q (w 0x1044206804506b5 0x17b62f6825694a7 0x153a52ac2c905f5 0xbea291c2450a46) (w 0x3dc1584a5791a6 0x296e106850694b3 0xc3252ec4a30a15 0x29243164a5f828e))))) (q (q (q (q (w 0x36c20188611493 0xfbc1f4833494c3 0x299613e82fe94c7 0x100a50fc3e7143d) (w 0xaba533c34f0192 0x48a534c245049e 0x107c2014a6b818e 0x27ae4f581fe94db)) (q (w 0x230620088c108a9 0x4d2537c4d90989 0xde43a04a7181c6 0x236646c862494e7) (w 0x1d1a474c8e904ad 0x21b422a4a7589ee 0x29d439d46238c46 0xf14470812690db))) (q (q (w 0x29e604a88fc94ef 0x66a309c6130649 0xb941864a7b834a 0x19ec31d845494fb) (w 0x29fe2c086798cf2 0x1152540c2cf14bd 0x122412c4a838832 0x22ec2c34a858ada)) (q (w 0x18963208624950f 0x4d409c81430161 0x190c3038a549513 0x17c630485f09517) (w 0xa7a539ca730e75 0x6bc1884a8d858e 0xc32547c20d0a16 0x27c05d4a91829a)))) (q (q (q (w 0x19ae43d866a9527 0xc2a43dc3cd08b1 0x15644364a95841a 0x29ce539874a952f) (w 0xf1254cc0950245 0x2a7631e8a9b91be 0x9ec54fc14d0d15 0x284a4d7c731135e)) (q (w 0x18441924a1386aa 0x2a8613e82fa8c23 0x18c2551c49d0a09 0x3ec20b46318c82) (w 0x2a9e04a8256954b 0xd62545ca8b08a9 0x2aa626384c5008e 0x2aae2a084410b21))) (q (q (w 0x1182556c2b70615 0xed42304aaf879a 0xb3c1584ab188be 0x12742834ab381c2) (w 0x2ade4558590956b 0x4da55cc4a30a09 0x295a55dc133007a 0x26bc17d4abd84fa)) (q (w 0x19ec2e38124957f 0x324092462d8c5a 0x2b0e13a82fe9583 0x11b24dac3231369) (w 0x58c118446d82ca 0x65e0af81968463 0xe622a5c4810a95 0x12042a743998642)))))) (q (q (q (q (q (w 0x11c60b284708a9f 0xd0a1a0c31d0681 0x58c1174343863a 0xe76190839c845f) (w 0x72a0e4c1610391 0x5840e741cb82c2 0x7360b081cc839f 0xe6a1acc31f06b1)) (q (w 0x57c0ce439b8642 0x1536240854c833b 0x742116c1630459 0x11fc27141d182c2) (w 0xd6e18f835a89c7 0x139a259c47d0965 0x11f425844e788fe 0x27ce19089f28963))) (q (q (w 0x275a4eec48113b9 0x5944ec49d782ca 0x148e240852293b3 0x6da237c16508dd) (w 0x11d425041b782b2 0xd4e18b83528943 0x87a29ec4790a79 0x11dc268415b82b6)) (q (w 0xe4618c8390843f 0x6221c7c319071d 0xc5419e418982ae 0x5760ae8468867b) (w 0x1cba234c04b1451 0x27c43fd44d191f6 0x23ee4b389ec8e5f 0x276a1a6c3170699)))) (q (q (q (w 0x168c000496782c2 0x16962d280008b47 0x22cfc59f0001 0x16c401d40018b42) (w 0x16862e781688077 0x5a22d8c5d102d1 0x17540b445cf8ba6 0x8f62f3823c82d3)) (q (w 0x13f2192c60f0649 0x19ec2e044fd8cae 0xee33d803a8b83 0x16f211ec67b0479) (w 0x19042e145bd8cda 0x16fe30485be8b87 0x18522e8c6730c89 0x19cc2ec45d38ce6))) (q (q (w 0x167e33a859e8bab 0x173a2d8c6750b61 0x195400045cf8cca 0xc9632a83248003) (w 0x18a22ecc6370c39 0x18dc2d145e78c6e 0x182631b86108b47 0x522d2c5fd0b49)) (q (w 0x5bc00a415f82be 0x5960b2801482df 0x520b0c1610029 0x5b400a416382c6) (w 0x17f636b801482db 0x52307c71d0029 0x1c9400a46118e4e 0x187635880148c2b))))) (q (q (q (q (w 0x52314c72b0029 0x1c0be40158e42 0x36006817c800f 0x5f2008c01102f9) (w 0xc6c0ae417d8e12 0xc8c236415d88e6 0x11c623d84708c6f 0x2762320c32313ad)) (q (w 0xec429146458646 0x11be191846e8a47 0x5f20b2c32302c9 0x1b8c2fe417d8f76) (w 0x183e3df860e8bfb 0x1852308c7cb0c21 0x1af430e46158f8e 0x18a63e786288c3b))) (q (q (w 0x229a00ac7c30029 0x17d414f465585a2 0x19960698a8c8caf 0x19b6006800702c5) (w 0x117a339c0db148d 0xaf417d46758832 0x1ac61b585088cf7 0x17b236bc4dd156d)) (q (w 0x111422c4709810e 0x1c8602181cc8e3b 0x1c96158804301fd 0x1c9e2b788e70789) (w 0x1cae39889af012a 0x171a3ddc089024d 0x137450b46578cae 0x229e04a85ec8f8f)))) (q (q (q (w 0x13924ebc4f30e91 0x2766282850b03c2 0x276e2ca81e509c5 0x27b62c388c70805) (w 0x19224f8c42514cd 0x17140924a678b4a 0x15ca55bc5ff151b 0x1274562c2ff10d2)) (q (w 0x1c37d4ac78a0a 0x40237dc00d0022 0x3245234ac9800a 0x5340a5868b0d66) (w 0x18b631684029597 0x2a6e2e483d31535 0x2ab2566c2d10b2d 0x2544324aad84d6))) (q (q (w 0xafc0768732959f 0x9f452a82fb0d66 0x2b4630382fa8e67 0xf12569c8c70801) (w 0xf4c04484011252 0x21c5424ad5870e 0x1cf42b18731135e 0x1b6434580c915aa)) (q (w 0xf0a542c145029a 0x1cec345833907a6 0x100406486d90286 0x2a5c3a6873d070e) (w 0x158c55f4ad58e8e 0x2a1439a894515aa 0x17c4472862b10ce 0x19fc33b867d0c0e)))))))) (q (q (q (q (q (q (q (w 0x118450b84cf0b02 0x110c35983b50832 0x1d3429884330e7e 0xcd42208751152e) (w 0x21543a387390e8a 0xf4c3954a858e9e 0x5140a686d90d16 0x295445d85848e57)) (q (w 0xe1c3958735128a 0x1584558873d135e 0x110c35984190abe 0x1d4429884330e7e) (w 0x22c39344338882 0x1cae135830c8e4f 0xcd43a784331509 0x2a5c3a687390e8a))) (q (q (w 0x10cc2a9886c8867 0xa2414686fa8867 0x25a42c3486d8e8a 0x34c56985849177) (w 0x12ec2c04945858e 0x12ee47c83ff0a26 0x161433285110801 0x2a1626b850892d3)) (q (w 0xbfa55fc43308b1 0x2241e285cb8b96 0x1a2c36c83d304fa 0x52c0a4813f0e6a) (w 0x2b5626784c495a7 0x22f256bc21b1259 0x22f629884250592 0x2a6a56cc1dd09cd)))) (q (q (q (w 0xe1c5658a9b8112 0x53434581450db2 0x2b6e04583c49597 0x1c9a56ec02302bd) (w 0x22453b472784f6 0x134c4eb4adf87a6 0x1d1a570c7510b22 0x1c9c27b87310ac2)) (q (w 0xf12572c53115c7 0x27342b74ae78112 0x2394303866705f6 0x182432949cd8c4e) (w 0x157c3a34ae9843e 0x299c0ae4aeb89ee 0x2b865728ae094cf 0x1cf434583870e76))) (q (q (w 0xf341ed83e9076e 0x1d1419a8a41157e 0x1d343a784330e72 0xce447e4aed952e) (w 0x95c288856e95df 0x158439889af15e3 0x17243a385a910ce 0x2245238aef15be)) (q (w 0x51434586d907a6 0x15843984af3829a 0x30c579845e95eb 0x9f4469873295e7) (w 0x1d442988af30e6a 0x1ce439d8a53139e 0x1a2c52087338822 0xeb41f483b70e7a))))) (q (q (q (q (w 0x1cfc55f83cd07b6 0x1ce43a2833515da 0x2a5c3a6874f0866 0x234e06381248867) (w 0xc3a4a2c4251289 0x2afa520c20b059a 0x1d1419a843307ce 0x185c19e43e78e72)) (q (w 0x276c2c844338b4a 0x15162a285908c2f 0x25a24edc4d70a0d 0x10024b4c42501a6) (w 0x165a55fc0c9084a 0x93c2a74aed849e 0x1c7638e8750849f 0x22f439e8acb0e69))) (q (q (w 0x111c50b86b30abe 0x13b43a5845906d6 0xf9c3a784610e8a 0xf9c38e8a970e9a) (w 0x15aa38ec73f0e76 0x1d2e31788671546 0xffc32384230c11 0xf0c289837302ba)) (q (w 0x15ac33388e50d02 0x141450b849d0906 0xd7425a84d50e96 0x25621aec3870a62) (w 0x165a211c4d909ba 0x1312127c591049e 0x1d1437d474b86ce 0x237c1b883c28df7)))) (q (q (q (w 0xdbc1ff4aa38c5e 0x68c2504aa39546 0x2a8e1c38aa28347 0x112e225844d0669) (w 0x2b2e28481df0b2d 0x93c51cc3b51471 0x16140eb821e95e7 0x157c50b421f8b02)) (q (w 0x160424e898c95ef 0x57428a498d8ad6 0xf1c02e839095f3 0x68c2b7405d8786) (w 0xd5426241a38ad6 0x19e42c2439189aa 0x1824329821e95f7 0x2bf62ee81888ca7))) (q (q (w 0xaca57fc40b0561 0x2540934b0185a2 0x2a7654e84549607 0x2442582c51b098d) (w 0x10ac22a4b07857a 0x285c25685049613 0xacc120822e9617 0x228a587c2b5161b)) (q (w 0x3a41594b11868e 0x104c038839a9627 0x10d41aa8a13162b 0x1ccc3454b178662) (w 0x1cce22c83cd07de 0xf341f78ae50d15 0x1d0439e874f08b2 0xd72572c38106f6)))))) (q (q (q (q (q (w 0x1d0c3a2871d079a 0xf9c39f874f0e6e 0x29d21aec37b0e82 0x2c5c1ae471d8ab2) (w 0x1d041f3874d0e7a 0x1cca1aec9d706f6 0xdec3a0874f15ca 0x1cce196874d0e7a)) (q (w 0x15bc345827b15e9 0x2a7a39bc3cd07de 0x29542b7873507a6 0x1cdc2308561135e) (w 0x19fc33e860710ce 0x129428284cf0b02 0x106421c86b314ea 0xdec3a0873d0e66))) (q (q (w 0x152c3a7874d0a62 0x1ace3a8835d065e 0xf341f78ae10d15 0xdec3a0874f08b2) (w 0x2b8c3454733870e 0x2b4c23083cd07de 0x1cfc1c3873308a2 0x1d34298873d0d66)) (q (w 0xdec3a0832d0e9e 0x1d441ae832f0a96 0x1ace19c83c286bb 0xd7651f871d06b9) (w 0x133426281bf09cd 0x2fc49b80c08e3b 0x6fc15940bf861a 0xf8c22d40c1859a)))) (q (q (q (w 0xcb425289d888b7 0x23e4433898c8e67 0xd76575835c8e6f 0x93a3a1cb1108c1) (w 0x108e198835d0846 0xf9a3a7c4dd049d 0xf9e1bd87410846 0x1c4211c35b0825)) (q (w 0x1d46529839b0016 0xd7422c8b1113ad 0xf9c51f837b0e82 0x2aa425289b487cf) (w 0x28fc49bc4d31146 0x111421b84f30e92 0x1d1439c83e71156 0x2a5c1bd874106ba))) (q (q (w 0x13341b58ad886bb 0x177c0db43e7898a 0x134c55c45cf8b9e 0x1d1645685868bbf) (w 0xf761f283dd0669 0xf961f983eb0669 0x14121f5c28f0621 0x2c5420643f389aa)) (q (w 0x26361aa8a6e8e93 0xabc159806f045d 0x136c1748596935f 0x276624e88a293af) (w 0xd761ae855314e9 0x1aca51fc2bf1221 0x21c09146b3870e 0xdac1b4840c94ab))))) (q (q (q (q (w 0x29d607b82b294df 0xc2a54bc4df0b25 0xb1c4b44a9f859a 0xdc02c843292d3) (w 0xf0c1ff8401003a 0x7740e44037878a 0x2aa62e288948867 0xd4e47f861906a5)) (q (w 0x2b6a30cc4db0b25 0x151419a4ad387a2 0x14bc2be45458876 0xcd426c824e95b3) (w 0xde1c3803695b7 0x115431d87370c79 0x2c4451c83f48e6f 0x21bc22a4ae189a6))) (q (q (w 0x2b8e197844e90df 0x95a572c2d1055d 0x12444514aeb8a22 0x2c5621f859495eb) (w 0x134c5888a390669 0xcb419883f49633 0x14240f2830e9637 0x4f41874b1d8416)) (q (w 0x2c862538a5a963f 0xda094ca490251 0x115431c88e50c56 0x1d3e198874e806f) (w 0x65a591c2bd05f9 0xcc42714b25834a 0x2ca61c383c4964f 0x295a595c3870785)))) (q (q (q (w 0xe1c53b4b2d8a62 0x4ca598c089165f 0x9f443c4b33814a 0x2cde46182a0966b) (w 0x1cea56dc8ab15b5 0x151c2ca435d86ba 0x2cee2a185949673 0x2cf619a836b0a09)) (q (w 0xc324b9c08b12e5 0x7842c94b3f8496 0x1d163a284549683 0x8425a1c42b15f5) (w 0x10025a2c17302ee 0x14842654b4781a6 0x2d261bd875a8997 0x13cc3ad4b4b8ec2))) (q (q (w 0x2d3e1ab8b4d8ed2 0x2c1a51fc41f147d 0x7041594b518842 0x2d561be876a96a7) (w 0x1d825abc37d0eb5 0x10ac5454b5986f6 0xb2421589109517 0x2d7613e876e96b7)) (q (w 0x161a5afc1c30569 0x2a1c4d34b61858e 0x2d8e0e382b4950f 0x16925b2c85f0249) (w 0x269a5b3c0d501ae 0xcd25b4c2bf1356 0x105a221c4470886 0x90415a4b6b81ee))))))) (q (q (q (q (q (q (w 0x1bfa5b7c2b316db 0x2dc63b28011001a 0xaca5b9c5310a25 0xfb45ac4b7581da) (w 0xfbc59a868c96ef 0x8243aa837b0ec2 0x14c427d8731079a 0x228c3b88b770ede)) (q (w 0x15643b684ed0ed6 0x13dc3b384f30ed2 0x13b43b5850b068e 0x7c45924b77868e) (w 0x2ddc3ad4b258046 0x2de610481f696ef 0x1cde298841f0e6d 0x2dc25bdc4211181))) (q (q (w 0x1d2c4e74b71800e 0x2c64251857b136a 0x14125bec8a309a6 0x2a8c3ad45778aee) (w 0x1d843ae8b7f883e 0x15dc26a8a1f07ba 0x1d943ac8b7d0ee2 0xf763b68b4d079a)) (q (w 0x1d6a2bbc3cd0e6d 0x18ac59583ff06e6 0xe1c2c0867711ca 0x4fc59886da8e6f) (w 0x1d7439b84250d6a 0x298c50c845f0d1a 0xed429885770ec2 0x135426983350ee2)))) (q (q (q (w 0xf343b28759099e 0x15de3b68b4d16ee 0x1d8435a8a1d0db5 0x106420f842501b2) (w 0xd2c2d183ff080a 0x57402d84c50c8e 0x144c28b801d08ca 0x1d5c1c38b2b078a)) (q (w 0x1d5202dc4b50dfa 0xf8c0a5868d14ca 0x10943b086b508be 0x194a39bc419083e) (w 0x17440ae8513070a 0x16041b1821f0ca2 0x23e402d875d0e6e 0x181c472862b0d02))) (q (q (w 0x15ac33886670cd2 0xf343b187570a62 0x1db427f8b4d096a 0x285c2418505093a) (w 0x1d941ee876f0aee 0x2bdc570405b96ee 0x1dc458c874f1156 0xf743b7857700b6)) (q (w 0x2d345bb87650eb2 0x87e27b875a80b7 0xafc20880c30541 0xcd43a983b5075a) (w 0x131c1c881b10386 0x142410487550922 0x1d9c5bb87650eb2 0xf7627d873109ee))))) (q (q (q (q (w 0x130c2bbc49703ed 0xcd420c83ad081a 0x133c26a85030b02 0x19a42d688f907ba) (w 0x1d64298856b0ce2 0x1d9c5bb83cd0eca 0x127427d873109ee 0x2c6421d874e87bb)) (q (w 0x2ac4531814e8ba3 0x1bfc5a5899d01ce 0x12fc24d8b25032a 0xeb42068411169e) (w 0x82426a8335076a 0x1cc41ee850b0a0a 0x1db427b84fb0ece 0x1d7c2b385d10ee2))) (q (q (w 0x1d945bb8b4d00b6 0x1d9c2a9876f0eb2 0x1d9a02dc75b09ee 0x6a40fb421f843e) (w 0xf762ac821e875b 0x2d5c3b5405b80b6 0xda02dc05b0ba3 0x70c1594651883e)) (q (w 0x1cde0a980b88ca7 0x4e2532c20303f5 0x7fa570c0f10136 0x115257bc9eb033a) (w 0x12e42c14b4f883e 0x104c038840c8973 0x238e04488e296fb 0x128c5ac83f3143d)))) (q (q (q (w 0x13cc3b487650eb2 0x13b43b584f70ece 0x12542824b818eb6 0x13dc3b384ed0ed6) (w 0x1d5224ac05b0eb6 0x14c40fe8209166a 0x1a343b680250056 0x298c3b885590686)) (q (w 0x125426a84d31432 0x2e043b78b490ec2 0x1da43b3876b0e62 0x13cc27b84ed09f6) (w 0x1d645bb805b0eb6 0x4d2015c3cd0eca 0x159202dc0e1027e 0xaba1a1c46d0a5a))) (q (q (w 0x3bc37f4495844a 0xda41ac4b3581e6 0x2dc25bbc4cd098e 0xa2c1884b718eca) (w 0xb74143830c9703 0x2e1611582b09707 0x7da5c3c1a90339 0x1bc1574b89831e)) (q (w 0x78c0244b8b8566 0x153a08bc1170232 0x14220f1c51d0762 0x47c2fc451d8412) (w 0x2e36122822e823f 0x144a5c7c2030a11 0x26ac17e498b9316 0x2e4e12082f49723)))))) (q (q (q (q (q (w 0x235c17f4b9583be 0x2e5e035816291af 0x249246bc27511ad 0xdf43ec4925814e) (w 0x7045874b999032 0x5840af81fe9737 0x133421984c4973b 0x2e7e05381328867)) (q (w 0x145a5d0c43f0d81 0x86c12a4ba38436 0x2a7e1058a9e974b 0x139a5d3c505104d) (w 0x14c42b64ba983ca 0xdfe1bf86149757 0x2eb6078806d0271 0x2a941cd83af0825))) (q (q (w 0xc00580b0975f 0x25f64be85829763 0x165a5d9c3af0735 0x14c440744e189c2) (w 0x2ede1208230976b 0x13325dcc4a90a09 0x1de21b4c4c706d2 0xdec40c4bbb86fa)) (q (w 0xb25dfc7e3177b 0x25431a43418682 0x2f0e04a83c49783 0x1afa5e2c0e10265) (w 0x2f1e3bc86e5018e 0x1e2437980c70d99 0x2f2e26b84c69793 0x1baa43ac8751029)))) (q (q (q (w 0x2ea41594bcd914e 0x18425d4c369098e 0x2f3e415800d000e 0x2f461028201000d) (w 0x1e0c00680070e05 0x2f56026813697a7 0x3c44844bd7813e 0x5840af81f697b3)) (q (w 0x2f6e0be800d000e 0x2b725eec3cf1181 0x2b760fd81f7007a 0x1de25efc3871181) (w 0x445e94be186f6 0x2f8e07982b297a7 0x2f6a5f2cb8b15b9 0x2f941594bdb8022))) (q (q (w 0xe725f3c1b917cb 0x17f21cec409075e 0x443768007001a 0xee42a74be98dda) (w 0x15b25f5c5970b26 0x44383497d92fa 0x2fb63ce8007001a 0x2fbe04d80ef0271)) (q (w 0x5824a2c5311289 0x7dc0fe81bb009a 0xdec3ca4bf18406 0x21bc2b74bf38f36) (w 0x3bc079870690df 0x2fde039841697eb 0x97c26381e5055d 0x1e5a5fcc1bf0c8a))))) (q (q (q (q (w 0x2dda5fdc79f0672 0x91c1574bfd8c8a 0x6ac0d381f697ff 0x2f761c38bdc9803) (w 0xe62601c2d9135d 0x27ec2a74399875e 0x301644b81dd13f7 0x26925f0cbe10efd)) (q (w 0x1fa2603c1ff037a 0xdec3f24c0986f6 0x30361be88489817 0x137c5c74c0f8fce) (w 0x304e26d84c69823 0x27a41594c15837a 0x8fc5ff4c178372 0x15364fd854c97ff))) (q (q (w 0x1b4a4e2c37b1389 0x1c624fdc41f0842 0x30663bf80f301de 0x185260dc143026d) (w 0x2eec3c44c1d86fa 0x307e1048b549777 0x672610c4d30a0d 0x7ec0fb804d034e)) (q (w 0x309606e8b9e9847 0xd6a5cfc0ef173d 0x4e2613c4171442 0x30ae0558c29809a) (w 0x205a616cc0b1035 0x207a617c7e106f6 0xdec3dc4c319812 0x26fa3dcc7ad028a)))) (q (q (q (w 0x2302479c8f3138a 0x8bc15849bf883e 0xdec3f34c3392f6 0x1b0c215880e986b) (w 0x28043f249fb93f6 0x30de298880a9403 0x3cc09a803f0565 0x30ee29f85929873)) (q (w 0x2ca261ec3390eb5 0x175432546238c46 0x17ee47c85fa8c97 0x1a5a61fc2cb0619) (w 0xdac2714c4186fa 0x16542c981c309c7 0x31161258bff1887 0x311e077809b0261))) (q (q (w 0x1332624c1c316ed 0x15641a14c4b8386 0x313603b82508687 0x1f5a627c37d0d99) (w 0x1142628c80906fa 0x257a629c32d065e 0xdec3f0495f93f6 0x314e629845e98ab)) (q (w 0x11b262bc28d0621 0x2e2c29681c30ab2 0x11b60098b8500e2 0x138e2c984e30b29) (w 0x31141864b858496 0x10241cc4c458596 0x1026296855b0733 0x7f262cc19503f9))))))))) (q (q (q (q (q (q (q (q (w 0x2fa262dc021004e 0x1b6262ec2070406 0x64c3774c5f89f2 0x64e27a84f106ba) (w 0x141a630c1bd1795 0xfc0e74c638356 0x5c46008c6583fa 0x2dd2633c1ab034e)) (q (w 0xb441854b7585b6 0x134c57689ce98d3 0x31ae251850695db 0x31b62a382d50b25) (w 0x1bc42a984f10ddd 0x31b4638c4d318df 0x31ce1bd86e498db 0x31a263ac4f10de1))) (q (q (w 0x12ac2854c77851a 0x31e462e8c5e98f3 0x31d262fc5530dde 0x81c2854c7b939e) (w 0x31b462f8be898fb 0x11c62e81c898bf 0x134c26384c51842 0x19042a986ef18ea)) (q (w 0x317c25581730dda 0x91c638859298db 0x422638c5470afa 0x31fe3008c758b82) (w 0x119c640c4d30b25 0x197414f8519056e 0x2d1c319862f0b5a 0x1ba4357838701a6)))) (q (q (q (w 0x1b8c20c843b0896 0x86c63d86f50dda 0x154436d86e70dea 0x31c425485570aaa) (w 0x2fa42a385530dde 0x119e62f86dd18da 0x1bb437186d7143d 0x1bbc2bd8c7a8daf)) (q (w 0x2d4436f4c6d8946 0xcd426e859305be 0x112c1da86e90d5e 0x1b5c3758c6d0876) (w 0x12ac254857b17d2 0x317c36e86ed0dc6 0x31ba233c467079a 0x1042233c4671146))) (q (q (w 0x107c374457b81da 0x1bb627d86e48daf 0x1c9a5a8c4d31201 0x5dc178472787a6) (w 0x256c3a042ef85de 0x1e341e9868e85e3 0x1dbc1e9868c8e83 0x1a241e9862892b7)) (q (w 0x31b60f2850898bf 0x31be1e783d30d39 0x31bc35583d11039 0x1fb41eb869898e3) (w 0x3c407a815e98f7 0x31c463d87fa9907 0x321e61a881c990b 0x322634b83d10fa9))))) (q (q (q (q (w 0x2efe6448379177d 0x7da645c9c50fd9 0x1182646c1fd007e 0x82c5f44c8f94c6) (w 0x156437a4c91841a 0x6b40d481fc9927 0x325e1478a90992b 0x89c09c81f30569)) (q (w 0x12c4a64c99814a 0xacc0e08b96929b 0x70c5344c9b8562 0x327e21c845e993b) (w 0x1dc10a852f04a1 0x9462a4833480ef 0x328604d809f0dfd 0x1902238c32308e1))) (q (q (w 0x11ec322464188f6 0x11be23d846e8c8b 0x2e0a1cec0710739 0x31bc63d4b83828e) (w 0x31ee0508ca098df 0x2fe2336c0110cd9 0x233c5294bf982f2 0xd4e18b835294a7)) (q (w 0x24da622c1771889 0x233c3a84937864e 0x131c02383588ea3 0x5f43364ca1898a) (w 0x11b6115846c8cdb 0x24da5cdc00b1735 0x149c4da4937865a 0x1e0c5e94ca38932)))) (q (q (q (w 0x2f4e20c84108f07 0xc2a564c0031591 0x5145ac4ca5852e 0x9fc16f830a96b3) (w 0x32a61bd86be994f 0x11c655c1dd039d 0x32346554cad8986 0x9fc1854cab83ee)) (q (w 0x1392658cbdb195f 0x11fc65044e5865a 0x32d623d8cb38666 0x32de23e847f0a0d) (w 0x32e63f483391079 0x2eda65dccab0a11 0x1401082690aba 0x12c627284b0976f))) (q (q (w 0x2b72272c0dd1665 0x14c45a14cbd8086 0x4ca660c2c7197f 0x11c0e44cc38142) (w 0x29f20e4c4c7098a 0xc0c2c94a7d827a 0x331616389b08607 0x331e263836909cd)) (q (w 0x34664c0111739 0x804102817d17a2 0x3400886289997 0x1fb2666c82f000e) (w 0x333e40d87ff1652 0x33463fc85310ff9 0xa52669c2a504d1 0x137c2844cd592d6)))))) (q (q (q (q (q (w 0x33660de81f699af 0x161266dc2b7123d 0x13a463cabf118e 0xb2c5ed4cdd807a) (w 0x1a41584cdf859a 0x338e39082b099c3 0x2b32672cc730dd5 0x8344fa4ce789a6)) (q (w 0x33a6269850893eb 0x142a675c4df0b2d 0x153454b4ced895a 0x111c50c4cef89be) (w 0x20ac298883299e3 0x14c45e74833905e 0x3400886291192 0xaba419c833000e))) (q (q (w 0x1f920fac1f504ba 0x33d64238cf386fa 0x1c006801102c9 0x8843364cf788f6) (w 0x33ee008815e99f3 0x33f64258531108d 0x33fe36784251015 0xb2c4aa81ed0615)) (q (w 0x307e60f875a9a03 0x340e14682050615 0x2e2c159804501fd 0x341e4ad875c9a0b) (w 0xac2684c49f0ad9 0x2f925fbc0f917ee 0xca438e4d0b8386 0x2a9238ec323063e)))) (q (q (q (w 0xb5c67c4aa586ae 0xab2686c2b50566 0xab2687c2d30442 0x2e12688c2cf01ca) (w 0xf4c5944b8582ee 0x2fac593854e9a27 0xcdc5014b2789c6 0x34162058d049407)) (q (w 0x343a62ecc5d03ed 0x7845f54d0f81d2 0x7842634d15964e 0x12c42854d17998e) (w 0x34664728d128963 0x26c245ac8b51361 0x2e22456c455115a 0x222436c8d1b840a))) (q (q (w 0x2226379893909de 0x1bcc44484eb0ddd 0x1bc40e18c5c9113 0x1bbc27c84f10db2) (w 0x83428581a9094e 0xb2c5f482991112 0x3e456e46d9859a 0x24e619c86e49113)) (q (w 0x2fe0a680bf08b9 0xc4262ec1c31a35 0x34761458d1b829a 0x9ec1e9808b1341) (w 0x347e10d82569343 0x34865ff8c0119ed 0x1182691c2d50561 0x443444d25827e))))) (q (q (q (q (w 0x1a8400386a1001a 0x3400380149a4f 0x582412c8250022 0xeea694c011000e) (w 0x1f74008800d000e 0x8340c681f69a57 0x134c27a87c29a5b 0x20d239cc5930e72)) (q (w 0x1b0a697c4f909ea 0x4944468d31818e 0x34d627a88249a67 0x287c1ae84f5185d) (w 0x134c26e85030afa 0x247c39c859308fe 0x272469a47398616 0x3400386fb02c2))) (q (q (w 0x151c67b817d0022 0x2a5448f87390902 0x209239cc30b0416 0x58430789c909e2) (w 0xb7c171817d19ee 0x11f423f8504952b 0xb8c16f80071a6b 0x34d40064d378e72)) (q (w 0xb7c2a98a951a73 0x2a5669b873905c6 0xb8c54a8d350021 0x31e239cc73905be) (w 0x34c239cc739041a 0x13d44364a9581b6 0x5f40af816116f2 0x340088007104a)))) (q (q (q (w 0xa2423f84d309be 0x141a436c739051a 0x15e42ba886d0606 0x13e430743038e72) (w 0x15e616885928aeb 0x82439cccb717b5 0x6c40fb486d8df6 0x1c243ae4d3182fe)) (q (w 0x21c34c4d378d32 0x1c38c4d3b812a 0x1aba69ec00d0022 0x1dea69fc0d301b6) (w 0x350634786dd0112 0x34ec34680890eb9 0x204e4098d3c9a87 0x20ea5e7c011179d))) (q (q (w 0x96269ec76f030a 0x31c52a4d45812a 0x304e0df8c129a8f 0x235a6a4c0210265) (w 0xd40db48d78116 0x5a20dbc29d053e 0x8ee23c819f0476 0x20521dbc3b70a95)) (q (w 0xe1c5d1454b89f2 0x145c1fd85849747 0x17d432d88f9053e 0x1fac58a86c087f7) (w 0xfc42304b158ffa 0x13d43f04d4b8286 0x10944634d4d89f6 0x50c45448c78592))))))) (q (q (q (q (q (q (w 0x2cde59b84029a9f 0x35463ae8d4315ad 0x354e3fa84e90fed 0x165c6aac9d709be) (w 0x35660a281349aaf 0x18226adc5cd1119 0x37c4574d5d884e 0x17fc4d34d5f826a)) (q (w 0x10a421386129ac3 0x35961ab84cc9ac7 0xbfa6aec4291ab9 0x59c0c44d6791e2) (w 0x86c5d2801b036e 0x35a62f988d11a3e 0x169a6b5c01b0311 0x22ba138c27904e2))) (q (q (w 0x25bc2c1427981ca 0x25be09286e68b4f 0x6c2d085d50311 0x35b60de89228b43) (w 0x43a6b7c46b021d 0x13cc3ea4d718ab2 0x23c42a9810e9ae7 0x35de27887f29aeb)) (q (w 0x35e610382030e21 0x1f526bdc4d7171d 0x17cc6b04d7d946e 0x35fe2f88ba49ac3) (w 0x168c2ee85e11ad1 0xd542644d69806a 0x13b43ea4d8189aa 0x17e42d5888c9b07)))) (q (q (q (w 0x36c6c3c29f1b0b 0x16400d8d689b13 0x347c5d2829f053a 0xbec2ff88d10be6) (w 0x154c4784d698436 0x1d7438787af1ad2 0x362e2418797057e 0x192e0c4864b0941)) (q (w 0x35c43fc8d8b021d 0x4c26c5cd7303ce 0x1fb2098c09b01ba 0x1dea6c6c7d506f6) (w 0x13dc6b44d8b9b16 0x17ec2e34d6989e6 0xb8438845fb8a12 0xb8414587109b1f))) (q (q (w 0x51c5c1830f0622 0x10e40a5845e9b23 0x365606386c11b27 0x4926cbc17f03ed) (w 0x315c6c74d998b9a 0x363e0a5830f1456 0xdbc1af838506a5 0x29b42008039097a)) (q (w 0x171c2fa89270546 0x86c3f7841f111a 0x25d201cc0db0eba 0xc3c6c8831113d2) (w 0x1d7410d8d8686bf 0x354225ec77b01b6 0x80413587111706 0x52c187830d040a))))) (q (q (q (q (w 0x12f415b82c70d82 0x1dec06d80390fda 0x12f61048d7c8073 0x16a414e8d310b39) (w 0x22542e385c90bea 0x1f24f4c6991a86 0x14d429b836300a6 0x16142c381070246)) (q (w 0x17e433f85c30b56 0x31c215829f1b32 0x1ebc05a8d910d82 0x1d7410d89e90fde) (w 0x1fb46ca8a4c80a7 0x1d7410d84bd00a6 0x1fe401c87eb0ef6 0x1f64cc87ec80a7))) (q (q (w 0xc2c6c8826b1a6d 0x1dec3ae87f90436 0x2e0c3958d50820f 0x1f43888d950296) (w 0x1b0408382050402 0x1fac02982b7058e 0x1b9c3fc877b0072 0x9540ed8d968073)) (q (w 0xc3c188826b12ea 0x362c6b8803880a7 0x1f608f82a08073 0x2482083c4bd1b15) (w 0x1faa1b1c17f010a 0x13c44984535884a 0x247c3fa8507052a 0x1c440ed81bd03ba)))) (q (q (q (w 0x31ac61145378fee 0x1c4429b829503ca 0x5146c645378fee 0xfec5ec87ea8b87) (w 0x12c2f58cd1115e 0xd7c02987fb009a 0x86c2bf8d9107d6 0xc3c15b877b0ff2)) (q (w 0x1fdc4b5853680a7 0x14c1afc7d509da 0x170c18783111456 0xe46c5875d1ae2) (w 0x12942854039820e 0x41e063897e80a7 0x247a1f5c0910b35 0x25e21fdc241047e))) (q (q (w 0x81c29bc7f709d6 0xba438845c38a1e 0xbf43cb472b85ce 0x24c62538c209243) (w 0x134c4bfcd730fe9 0x1ff24f4c5931333 0x35b24ccc0391332 0x13ac3fa87f309b6)) (q (w 0x293666b87f709d2 0x32ac278818f0fe5 0x1424536c4d30fea 0x25e26b6cd7d1a6f) (w 0x164c26987f509e2 0x143c10187110a86 0x361e6be85c30e56 0x150c2c989990a6d)))))) (q (q (q (q (q (w 0x35b43958a4d0e22 0xe43fe850f1b0e 0x26662c785088a6f 0x2d926c3cb870a15) (w 0x31c3cb8d8b857a 0x4226c8c6e70d82 0x365630085c1018e 0x14de3bd85371b21)) (q (w 0x14226c5c0c71b15 0x8c5c34d918b16 0xbde42c82f6970f 0x1fdc61084f10fe9) (w 0x63c0d487f309d6 0x365e676833490b3 0x52422f4d9b89ba 0x2cec3884d9d8892))) (q (q (w 0x31d42e34b3b8e56 0xe861d0853c9b3f 0x347c24481a10b41 0x1fec478856d1122) (w 0x1fe410d870f0fde 0x1e5c15c82bb0eba 0x80c4eb8d528a7b 0x81c57687108b43)) (q (w 0x13b427987f70fea 0x275e3fe87d50b42 0x2c5466b85470e21 0x2e9439587f711e2) (w 0x7dc0bf88591b06 0x2a3414e80db0362 0x86c3fe88d10be6 0x2a36081875d0ff2)))) (q (q (q (w 0x151c66b8d370e21 0x1dec5468990962b 0x35f24c8c7970072 0x1654297853d162a) (w 0x17fc30188d110ce 0x1dec01c87fd03ce 0x14c3f9453d856e 0x1fd42a484f1066a)) (q (w 0x29b426e84d30e22 0x1e5a546c7b10fe2 0x13ac3f985531ace 0x1ff46aa8a8d0fee) (w 0x14f42ca85970072 0x264415b80390ffa 0x14dc373803913ae 0x264626f87108a7b))) (q (q (w 0x1fe410d81070dcd 0x1b043cb82bd0eba 0x41e3bd85370a7a 0x14f62d085c31675) (w 0x27822d0cd310539 0x35b459d45c38482 0x14dc3fc49e1949a 0x14de3ae877b0436)) (q (w 0x1b9c21f8d890fd5 0x1b046ca8920949b 0x248620c86e7149a 0xf62526c0db156d) (w 0x18e42008455070a 0x22342e385c5124e 0x5a42f385510ff2 0x1fbc478827704e6))))) (q (q (q (q (w 0x36c05a875d0e1e 0x1fb452682ff0f2e 0x1b0421f84490fd6 0x248415d82bd0572) (w 0xae620c86e70f2e 0x10fc3f58a4d05fd 0x195c6a342bb84ea 0xaec36082bd018e)) (q (w 0x14dc08382b90d32 0xe43fe875d0ef6 0x1fda083c6e70f2e 0x165c2768d57151a) (w 0xe44f087fc8573 0x86c6b887f88577 0x1f521ecc77b0eba 0x79c38787af1ad2))) (q (q (w 0x1cac04081188a6f 0x1340258859115e 0x30c0d881fb03ee 0x268c09d829f053a) (w 0x41c1ec89d70ffa 0xf663bd80390f2e 0x4cc09a809b1161 0x1cae29b87f88bcf)) (q (w 0x9d401c87fd0a7a 0x1e5c3ae83d90d32 0xaec395453d8ef6 0xf6434c82750a7a) (w 0xaee3cb875d0ef6 0x4c60988bd71abd 0x179c02580dd115d 0x4c609d8bd70262)))) (q (q (q (w 0x165415c803913ad 0xadc01c87fd0faa 0x35d429b42b98576 0x1e5c15c86c1057a) (w 0x35c43bd87f90eba 0xaee2d08ba48573 0x35da1ecc53f0b29 0x12a445187f50aa6)) (q (w 0x18fc22a8c8512ee 0x112c20c82ff0c0a 0x11243f687f10f62 0x35fc4bc45378262) (w 0x14f622a84f10c86 0x4c434c82750a6d 0x1e5c08382b90eba 0x2c8a083c0390ffa))) (q (q (w 0x363421b8a3d18fe 0xae420c80390ffa 0x1dec08386c1057a 0x17cc4f741078f2e) (w 0x53434c41318bfe 0xae6135827b061a 0x41a29bc2871521 0x92c2ca44bd897a)) (q (w 0x6bc6108c668b43 0xb7c2d0830a8bcf 0x364453685908b43 0x168464582e30e22) (w 0xe43fe8107097a 0x322c2f389908e57 0xe43fe85a10b2e 0x12f439581070616)))))))) (q (q (q (q (q (q (q (w 0x21660a08b808e57 0x32346c889cf039d 0x21ec2b941cf83ee 0x5fc0e787f7093e) (w 0x219c2d487f304b2 0x29543fc85c90ab2 0x350c3bd80c71aa2 0x1a6413d82e50d82)) (q (w 0xb7c17187111a3a 0x1cac25e80390ffa 0x1b9c3ae87fb020e 0x1fdc2978d08839f) (w 0x179c43385950fe6 0x1fe414a85c90ab2 0x1ff46a885a114aa 0x1fec15c830b0072))) (q (q (w 0x31c0a686990eba 0x73c187814b0d82 0x1b9c3958107097a 0x41c3958a2f0ef6) (w 0x163c2848c8a839f 0x73c25e80390ffa 0x351c5d087ea893f 0x115432185cd10c2)) (q (w 0x1d7434c8d43190a 0x25da2d0c7ed0832 0xa1c145871119ae 0x1dec24f830b0b42) (w 0x12f408380390ffa 0x25da24fc7ed039e 0x219c2b9849d14b6 0x321413d84550c7a)))) (q (q (q (w 0x163c38888590d32 0x1fb420c82df05c6 0x5fc29e45a18ff6 0x308428387f51956) (w 0x15cc24e8c8b0ef6 0x321422a863d10ce 0x168418781410e5e 0x1d743f6849f0dce)) (q (w 0x1fec08380390ffa 0x127e0e78419097a 0x1d743738d9f14a9 0xc4229ec6990832) (w 0x347429e814506be 0xadc16f82e30e22 0x28f436084bd020e 0x127c224877b086e))) (q (q (w 0xd7e0e780390ffa 0x4142ec807b071d 0x1fcc10c818102d2 0x15645a3825704b2) (w 0x1fe42e089270b52 0xb0416185c70b92 0x1a6452a8d431aa2 0x5140a686e70a7a)) (q (w 0x28f41af830f0572 0x112421b86c10fd6 0x12f40e78419093e 0x1d743bd870f0fde) (w 0x1fec08380390ffa 0x1c4416f8b3880f7 0x25da082c2050402 0x1ec0c0c7ed0606))))) (q (q (q (q (w 0x73e01c87fd020e 0x1dec4f785510ff1 0x47c15b807b0eba 0x350c6c786c1018e) (w 0x1c4437381cf1a3a 0x1ec08282df05c6 0x41c3bd80390ffa 0x9ac6a887f8823f)) (q (w 0x47c18583d9192e 0x363c36086e7018e 0x1ff403d8105039e 0x47e083877b0072) (w 0xc3c62b82e30e21 0x73c08f81451456 0x41c01c87fd020a 0x12bc2be410580f6))) (q (q (w 0xb8c2c68711051a 0x1ec445583ed05be 0xd343ea411f8fe2 0x16741c2838b030e) (w 0x1fbc2a887f9131e 0x10dc3f585670e1e 0x2d1c08f8c970d32 0x171c2e489270b52)) (q (w 0x1a646a18d4714c2 0x1b043f5811f192e 0x1b9c0e78449086e 0xe43fe875d0ef6) (w 0x41420c807b020e 0x8041448710830f 0x514681830f061a 0x4140c38181023e)))) (q (q (q (w 0xe43fe810700f6 0x1cf427d87d48073 0xcd201cc03900f7 0x416284895706d6) (w 0xfaa083c8671309 0x21cc68f408d811a 0x60613d8987023f 0x11820c3c4f90fe5)) (q (w 0x117c21a81cf943e 0x117c22381ce8433 0xae60108050839f 0x57428a83a10a31) (w 0x13d43fa42c38cc6 0xb0e32482c2869b 0x4121afcd430dcd 0x1c42044105876a))) (q (q (w 0x6c45b440718a5a 0x7640f084c8870b 0xe3e12385928717 0xe3a1d0c2070bcd) (w 0xe442a2438f8496 0xfb60d688a287d7 0xe2204c4df1571 0x1b0221ac10f0ac2)) (q (w 0x181c4d3449f917a 0x42225ec67f095f 0x12b419a453d884a 0x151649b88aa895b) (w 0x163652289dd08b1 0x167636785310da5 0x168642184f30fcd 0x1766445894f1069)))))) (q (q (q (q (q (w 0x1f922f3c27705f5 0x1e82331c84109e6 0x1ad234cc79509e6 0xf3c61a470f84ee) (w 0x1cbe27d87e88e57 0x2c0a3f6c4fb0fcd 0x107c40648598b56 0x9dc567488b90a2)) (q (w 0x24861c385169163 0x24de30784f10029 0x11524abc1c11625 0x76c17a472b8e56) (w 0xaca4bbc2b1056a 0x13c4421499183ba 0x17fc2e28b0293af 0x278655b82fe93bb))) (q (q (w 0x287e18a83190791 0x2a62517c4f506b9 0x1612474c09511d2 0x13e441e4a3d883e) (w 0x295616486be949b 0x70c1598b930569 0x7940ef8c6a94b7 0x29b611082f494c3)) (q (w 0x1152546ca2f0f41 0x17345604a91879e 0x13cc27487e2956f 0x32a42158c089627) (w 0x1f7a395c72b162b 0x13e43ef4b3986f6 0x2e861ae8b3b89f6 0xd7261ac6071385)))) (q (q (q (w 0x13bc3f14c579a9a 0x2d743464c7f89f6 0x28243484b5d9352 0x22c3424a099352) (w 0x1a92645c3bf1a86 0x1a5a64bc69709e6 0x346944cab89f6 0x196c4904d0382fa)) (q (w 0xcd426e85969a13 0x108401b4d1d8896 0x210436587c10e3e 0x1d8430f8ace8e3f) (w 0x23845814d298f36 0x2c0e68b8a9a6f 0x338c1574d47845e 0x2f3e4158bce99c7))) (q (q (w 0x33aa4c8c2d91321 0x130c0e64d5185b2 0x148c4c88415008e 0x3b42ca82b10b2e) (w 0x10565ba843f05b6 0x20ea291c3570991 0x1acc3a3499193ae 0x1ace39f873b0e9a)) (q (w 0x3fa36bc6d70df1 0x3244044747807a 0xafc5e049d78d9a 0x96c0f482a296eb) (w 0x34a669486ea9aa7 0x33aa6aacbb90895 0x34c35f4ceb85d2 0x11d42b54d578fae))))) (q (q (q (q (w 0x2543af4d5f88f2 0x3a413c4d678fd6 0xc00280fe84f3 0x201c1e7871e9ad3) (w 0x914336471f9086 0x35c606d87529adb 0x358a0dac1b51085 0x129c2854d6396ce)) (q (w 0x35fe27d875a9afb 0x362613b83cf0ae5 0x1c426c6c4f90ddd 0x1c3c3684d8f85a6) (w 0x1d6c13b87e68e1f 0x1c008861c9b23 0x4430a4d95801a 0x14626d0c00d000e))) (q (q (w 0x335a6d1c21b070e 0x369e1758da583be 0x182a6d4c4f90f3d 0x10741a94dab8706) (w 0xe1c20084050836 0x1cd627c873486a7 0x6b46d6c1d91a05 0x2c9c106866c9b5f)) (q (w 0x33ba6d8c2d11206 0x2adc3194db385c6 0xb8c16f8cf68c67 0x82c636830a956f) (w 0x18ce31989f09b6b 0x27c63f4837d1095 0x33dc5bb8cb31a05 0x49c06386569967)))) (q (q (q (w 0xd5c0b54657858e 0x31c03e4db7863e 0x17d42d48d529b73 0x18526a9c5c70b92) (w 0x1c7c3fa4dbb89de 0x36f6105830a8e3f 0x4400680070e29 0x37062698b209b7f)) (q (w 0x3682541c6391505 0x82c66b4da1904e 0x1a5c1eb87e69b87 0x1e326e3c37b1b8b) (w 0x36fa6e4c80d01b6 0xf5c3c648039006 0x371e6e384549b7f 0x1fa26e5cd0315c9))) (q (q (w 0xf5c4284dcd883e 0x36fc3474dcf8d5a 0x1a5c5e38a469b7f 0x1eee3dd86829ba3) (w 0x1fa26e9c42b0da1 0x30226eac6bf0856 0x373a604c455083e 0x21426e7cdc7083e)) (q (w 0x373c6044dd39ba6 0x1c7e27a871e9b9f 0x22e26ebc4fb0fad 0xf443514dd98506) (w 0x1fec66885849bb7 0xb744014ddd8ffa 0x5dc6d94ddf85c2 0x72626981c89b67))))))) (q (q (q (q (q (q (w 0x378659488e110c1 0x2cea6f1c56110a9 0x194441c4de58ac2 0x201441e871b0f7a) (w 0x379e27c883a8ca3 0x36f26f4c1c70999 0x1c67d4dbd85c6 0x138a67dc00d02fa)) (q (w 0xb8c30c4b419682 0xb8c26d854d0c33 0x15361068d7c85c7 0x2f26f5c1e10421) (w 0x13e43514ded8486 0x37c627a86a49bdf 0x2d0a363c6c71b29 0x1fcc6cac531079e))) (q (q (w 0x37ce41e88390d92 0xcc41aa83e70e91 0x13e427d865087cf 0x1a9c1e887f69beb) (w 0x227e170889e9bef 0x8ea38fc4fb0e3d 0x94c645423b82ae 0x2e161238b849917)) (q (w 0xb8a6d9c3031b65 0x8c5db42e382ee 0x33860358ce0976f 0x33ba05fc28b017d) (w 0x3bc64c4cef82ee 0x2ba623b8ae89933 0x28ca682cd050565 0x9fc6804a33828a)))) (q (q (q (w 0x41665b81049a03 0x23221f3c39107cd 0x184430e8629197e 0x37ee18385089bf3) (w 0x19b258acb1508a9 0x255426382af08fe 0x2a405281609bfb 0xebc19884229bff)) (q (w 0x1eba1d7cc270736 0x108e18a87c91656 0x21243fb8cfd1445 0x7746814e018d4e) (w 0x97e12f82ae9c07 0x372a702cbeb1c06 0x34c5bd4dcb8cda 0x113c1968a1696f7))) (q (q (w 0x5ec2cb85930772 0x1c7e27c871e9c0f 0x10ec2ca874f04a1 0x7640e64e0982f6) (w 0x383627a88069c17 0xa72707c4eb1029 0x196c25d4e1183aa 0xa0c63444bb924e)) (q (w 0x1ab465c88e29c27 0x24e43774cb98df2 0x7746d88e129273 0x240c58082b11c06) (w 0x16326d8c2d117d6 0x9fc61f458d886e 0x118455883f6987f 0x1dea709cc531563))))) (q (q (q (q (w 0x109435b4e158e82 0x89c6884e178efa 0x1e3c339880e9a23 0x2f3a339c6f90d5a) (w 0x331a70cc2cd0596 0x34c4024e1b83ca 0x8141ae4e1d8d92 0x18a41e78df89c3f)) (q (w 0x37e604e8719115e 0x387a710c5610bb1 0x13ac41d4e1f9bca 0x4f40274e239092) (w 0x32340e182f3176e 0x29cc0c581fd03ee 0xa0c185817102e6 0x38960c5891694e7))) (q (q (w 0x29cc0a582f306ba 0x38840b881731bca 0x29ce1418e1f0616 0x37f270fc22702c5) (w 0x383c40c4dfd8386 0x1dec1e7877e9c1f 0x20dc27b87e28ef7 0x1c745f24e2190a6)) (q (w 0x2714707471d8386 0x3fc03482689c1f 0xabc15881ed0382 0x1fdc1e986a69c4f) (w 0x1fcc1e986a29c53 0x37f4100871c9c57 0x2bbc3f14e2d86ba 0x1a9c5e486f30112)))) (q (q (q (w 0x20de42988370fee 0x20dc71584eb1c51 0x176471684eb9c46 0x52c5398de5136a) (w 0x15844798145029a 0xb340e18cc6906f 0x13ac16582cd0df6 0x5142b089b50bb2)) (q (w 0x20dc479814b029a 0xab2275cde514e6 0x7dc0fd825d025a 0x142465b8bdb03ba) (w 0x27d448f820904fe 0x37940a886fb86ba 0x247c1ae483789d6 0x1b8a142c28510a7))) (q (q (w 0x9e43e586951662 0x34441568add117e 0x7dc41b819104ba 0x142465b8bdb03ba) (w 0xd7448f820904fe 0x32144fa82990df6 0x9766f284eb050a 0x2c5436282c70efd)) (q (w 0x19bc47c863f0b06 0xab6298856f0cd2 0x1bee42284f11079 0x4f44c88663055a) (w 0x64c37842ad990a 0x1a1c3498d628327 0x224049869d0d3e 0x49c09285811a82)))))) (q (q (q (q (q (w 0x19c433485cd11f2 0x13c441c40938ade 0x14c404946879082 0x1a7e6bb87f48127) (w 0x64c34386fb0126 0x135c0fb82ad1322 0x32dc5ed84cf03ba 0x824135827f0a12)) (q (w 0x27d412e835d123e 0x37942758285190a 0x4bc66940938ac2 0x337c0c5895103ee) (w 0x5441838305196e 0xb3c2758de506ba 0x316c6fc412f8126 0x7dc64682a504d2))) (q (q (w 0xd7465b8cdf0316 0xb3c1838305056e 0x24c2758de5025e 0x64e2588508825f) (w 0x1afc6ea88f916c1 0x2c5427b863b0ef2 0x13dc3ec425d9be6 0x13dc3f4427f902a)) (q (w 0x9fc6f9825d050b 0x374c3a2425d899e 0x133c12e881d10a2 0x1734093893a84bb) (w 0x10ac2ce42ad8cfe 0x1422258c5870b06 0xc1c12ec2b704ba 0x13ac049812f190a)))) (q (q (q (w 0x32345db804e8de3 0x2f6c0c589510e8b 0x1bc409e82dd05c2 0xd742b08307196e) (w 0x24c1828de5025e 0x158412e46f189d6 0x1c0c6dc861c84bb 0x2edc042809d0bfa)) (q (w 0x7f464682690362 0x2f204ec2b703ee 0x9741e6809d04ce 0x79417983fb049a) (w 0x1bc40a081470a12 0xc14183812f06ba 0x24e2758de50126 0x32bc5ed81b904bd))) (q (q (w 0x82465b89f5123e 0x9a462d804e813b 0x25440fb8c8d054a 0x2741828cdf0316) (w 0x2761048cb7028a 0x32bc5ed82611295 0x82465b89f5123e 0x4be2758de506ba)) (q (w 0x167212ec74503f9 0x97e2c38583084a 0xab42e68d331a81 0x97c61b42618cfe) (w 0x97e49d82610b06 0x97c130c2851079 0x14c45be861084bf 0x99e2c385830832))))) (q (q (q (q (w 0x374427b89530249 0x19fc2e6810f1276 0x1ff212fc25f04ce 0x29443c642679972) (w 0x1fec36886ab0dee 0x1ab41e98266850b 0x130c142825f0ffa 0x37941ae81b1038a)) (q (w 0x2704027425f899e 0x9740c8825f03f6 0x26d428481e50326 0xadc1828561135a) (w 0xd74104809d025e 0x24c0a5814d028a 0xd72049cde509d6 0x1584710409d9bca))) (q (q (w 0x8245158738825f 0x4bc58e8dd906ba 0x1ff2049cde50126 0x24a12ec81f079e) (w 0xb8447640938aba 0x1e1c278878484bf 0x1b2427886ca84cf 0x20142788806850b)) (q (w 0x24e2b18092855b 0x21d2170c41f1009 0x31c14f43058296 0xeea378c2c709d7) (w 0x34bc1ae4739983a 0x20de2128cc48e8b 0x7d2420c4f30fbd 0x2fac6d88e03025a)))) (q (q (q (w 0x240c6348caf0506 0x4ac13441f585a2 0x345467c8d231a02 0x7d41848201040a) (w 0xc120fac2d11206 0x244a182c151129e 0x79c18280a306fe 0x1a44aa81c103ea)) (q (w 0x348c1848d0104d2 0x8141008cf91a2a 0x24c1688903013a 0x1d445378596860b) (w 0xc140a58e27086e 0x1524134806913e6 0x2d0467c8d231a02 0xc2410082051a2a))) (q (q (w 0x2740fa82d11206 0xa0c70241f58126 0x240c0fa8c69195e 0x38920fac09305a2) (w 0xb441718dfd040a 0xc3c61f8d148507 0xa0c168856303ea 0x7d6049809d136a)) (q (w 0x27d41048c111961 0xa0c2ae81f48507 0x24c1688903013a 0xadc0d8829c83eb) (w 0xc1663281f68507 0x2062184c2050316 0xdfe42487f7079e 0xc423bdc77b0f19)))))))))) (q (q (q (q (q (q (w 0x33a41844875840a 0x304465b8ca717b6 0x7d4710809d0412 0x340a049c5610126) (w 0x62c646409d8372 0xc260b08cc683eb 0x89c0528c9904d1 0x107c33c8a3c917f)) (q (w 0x23b62b184348cf3 0x10843114913879e 0x44e08980bc9297 0xacc158822702c1) (w 0x3bc070861c929f 0xe0420c8a9c92a3 0x35924aac4170826 0x89c15a49f5838a))) (q (q (w 0x14045624a3d8386 0x294621f84108a03 0x2b2537c2db129d 0x106448840ad8096) (w 0x3bc079862894e7 0x2b160508154953b 0x1cf422a88f70d65 0xbc638f845305e2)) (q (w 0x1ace48d8ac5120d 0x1cfa38fc4210509 0x1574178871f1c1a 0xbc604984530d66) (w 0xad41598bcb1725 0x24c17881c71392 0x330a178c55d136a 0x80c69c46b38276)))) (q (q (q (w 0x12c4a68d0f13d6 0x388417887450382 0x23de19c87e485e3 0x270415a82650271) (w 0x15744da82f1038e 0x253627c873e85e3 0xbc62b182f11275 0xad41598bcb14d9)) (q (w 0x1e82536c1c71392 0x1a7a562c79f09e2 0xa1421080c917ba 0x26d40498a6d0d0e) (w 0x13c43ef4a6d8aba 0x2cac1ff83730fc2 0x115431c88e50c56 0xb6c4ab4b41870e))) (q (q (w 0xf3c5a0841f0df6 0x15743a286870d3e 0x2e8410381fa92af 0x2f2c687847f001a) (w 0x255c0e384c71382 0x26d41788e2114da 0x13dc3eb42f18aba 0x158c1788957900a)) (q (w 0x29bc21086c885e3 0x4c1e78651006e 0x1ef430787f31072 0x158c27c84fb0e36) (w 0x64a536c2f106ba 0xc7c0b1419383da 0x28f40e182b5099a 0x144c246883496fb))))) (q (q (q (q (w 0x239434084bb1656 0xe1c22a86390c76 0x1bec343841f0a62 0xf3c34f448d8d3e) (w 0x2246c48d1797 0x9ac2dc88bf0daa 0xadc55082fb0132 0x7449b8013129e)) (q (w 0x2cac06880c9019a 0x181c47288c10846 0x190c31c8623070e 0x115434f8687050a) (w 0x2df4562871f04a6 0x24c53682f1136a 0x29bc00989368003 0x26d45be848d0002))) (q (q (w 0x2df45e58a6d05e2 0x158c17889b514da 0x253440240018aba 0x2df4156401d8002) (w 0x417889b5003a 0x23dc41c40018aba 0x1f8200ecb29078e 0x20d204cc4f109ee)) (q (w 0xd4a04cc0991082 0x13dc3bc87e501b6 0x3341bd8650819b 0x7404289191276) (w 0x239431588671abe 0xf3c60486390c7a 0x7625a8033086a 0xce42d84f71b89)))) (q (q (q (w 0x7144e485630039 0x38844da8ba10132 0x1f1c19a401d8002 0x762ae801c819b) (w 0x13dc3cf8a3f1079 0x7d610381f481a3 0x33ba178c3cf1be9 0xd4e0e489c903b6)) (q (w 0x14c4211c2bf0cf1 0xbc447645b9907a 0x41ae89b506a6 0xbc62ae8e210e8a) (w 0x2cac328c4870ad5 0x18e431e88e510ce 0x1e3c298841f08aa 0x19e61e787850f16))) (q (q (w 0x1fa450084230f29 0x19e41e784f70847 0x1c7e0008093086a 0xf3c38f85b90f3d) (w 0x404984350cf2 0x20e427b87e48003 0x1422000c0010b73 0x2374008871f840e)) (q (w 0xd623e3c4d315da 0x5843e3884186ce 0x134c4e484c5063e 0x7404c80011822) (w 0x158c4da8e2105e2 0x7613e8a228003 0x7da000c55d0001 0x255a178c2070316)))))) (q (q (q (w 0x2c5d740018002 0x2d4c4a7485b808e 0x23de0498ac4917f 0x2df44a6c357175d) (w 0x158c39a8a3d947a 0x1e7c4da800111ee 0x98c0ff47358126 0x2ebc0208047056a)) (q (w 0x62c0c942638016 0xad413581b904d2 0x1a1c113806d165a 0x388439a8411126e) (w 0x44fe88bf056e 0x2bec29886868317 0x22fc15b818b0832 0x98c37d800113fa))) (q (w 0xaca0c5c0010e8a 0x64e4fe894f10b6 0x141a42dc00b1299 0x9a40cd81a914f6) (w 0x1044209806d0986 0x2cb457d826b0832 0x66e11382b50a62 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,614087780763781117068073443425),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(14,13872496542762008059929),(21,14564114486),(25,9150621011629736468569),(27,19109721485375914416294164928947306530),(28,117660227911766),(29,1878041729362509835),(41,132506654941360),(45,1013412731167154318),(46,846853145309220565352855535686),(50,121508115734677),(56,9003105606939358675099),(59,6936804533559882047509),(61,14362722390),(62,2213875024314985824278),(70,117570471175457090184601610),(73,16644579511),(76,1917158),(78,8412557569709665771688),(86,7932924206644854997131),(95,1013428676367556761),(96,1058452027854921882),(102,626472622171585122908642017474),(104,623991300118446123228712263739),(126,878304192523108507),(130,1085489020795371696),(131,1896143544348737592),(135,15436791894),(137,66801121378429599340478610),(139,66498447071048940483936394),(143,13909362977973501091862),(148,190767348006934),(151,1966263),(152,11843327642267988451354),(173,11289920815357093109778),(174,194620672491619),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(190,107214464712872),(192,299616552599018869327990562838),(195,126458199195695),(196,10847144907794660253702),(197,23021416409798554522806831666908931515306757333080),(201,599229175598801197092744413318),(203,819750800968704134),(204,1035927981531660455),(205,99153451939924980935222435057999012350344021020484151900004425788),(206,1035927981128999046),(209,113652309244507547402813528),(218,9150639005139001606187),(219,777516413555760094553181634604),(228,76473450479738993033724076),(229,1053944579064430763),(230,1053937981860438154),(231,9187505493130475733149),(232,1053944579064422538),(241,136355885244596),(250,1085468127255666827),(268,9187505493132153733280),(271,15436529718),(276,1094477526070542490),(278,1089973376620331187),(279,1089971177462849682),(280,1089973376486105234),(285,1819518574713471015),(286,126034796609696959604080660),(295,9335169527061367455956),(296,76473598022154291630325941),(302,9298167937122211668057),(303,869290946961080477),(304,16913318012),(305,599229175598796691293556916363),(307,128658297012282),(312,123617129618052973334986786),(316,7896048723000072126550),(319,15436873824),(321,1414234198319259698),(322,128658296766492),(329,1116998273120780440),(331,1116994424628682904),(342,128658297274458),(348,95667646226570),(349,52178486817342868605389232924977979442),(353,8276139231400080858977336694308914),(368,8486484127351483146333),(369,9335169527061300125869),(375,1135012671898730652),(376,1085468127255675049),(379,2398346976348290105366),(385,139104932995265),(386,8633913992795529773222),(388,5111761502371808633840335143911558),(402,1805998431794724930),(414,1468229558850871302),(416,69521130735115920240394375),(417,5030641769895663112414069523923122),(422,128657222451247),(425,626472622208528154501192302766),(428,119860459298954),(429,128656552321162),(430,1425454),(431,7896026205551489368087),(433,50478224155869445255217178),(436,129207784546474),(447,9150666047630171045977),(450,770184260119650330),(453,129206173704365),(454,247615211861235712817831100434),(455,139104060121269),(456,1085496717980950733),(460,995413179554291858),(461,1089988771796639890),(462,133055739748507),(464,9335137971074227364009),(470,1049435481946013865),(471,73148646149317537614151818),(475,1135043461982863577),(477,80273610948686),(492,1139547611231649980),(494,16308944950),(498,9187505488733100589209),(499,76171255918323485374070989),(501,42041886283447707976425676387663806658),(502,1139543212647915689),(505,132506923630797),(509,1085473625216540847),(516,1139547611097522349),(522,9335169514413695025309),(529,5111766441132138961354994137808955),(536,247617025508246573941046919196),(537,8670987639222433071242),(538,14362820694),(541,9335079443522806939842),(545,8412728729037172129949),(549,9335079443521531822237),(557,1013430876867133593),(563,9335174030106943537182),(564,1058442130840871051),(566,9003105586046356021395),(567,1859799),(568,16242262243),(582,623994928446030515680458842203),(586,1094478076094881962),(591,529885489533338745404964651073),(592,1621357445551800360),(598,72846377841457033391915177),(599,238052656554043),(600,7707939644313202626611048220467260),(601,1117024664621220008),(604,14020088509751536091179),(605,1032479775976032704315389599826),(606,209465354231867),(613,74055672631994578025996458),(616,7121285487298574753916),(624,1139531665762648237),(625,9335151511563211866284),(626,824246703410618515),(627,1135039063399170220),(629,11584825526706189361181),(638,14905473672996545216558),(640,544997683224911928),(654,132506990420143),(657,1062978719373934731),(665,13872496542212319518776),(666,8043744255183340355613),(667,1013416031648391321),(670,10478313633852252463130),(674,5132048865549338369752181948235970),(677,126458870366255),(678,132506654875817),(679,1117027414004367540),(698,1035908187906162735),(699,1049465718582927530),(700,1139544861982597307),(701,990912328639144093),(710,76473708765680674817933492),(717,14351864145614343323654),(718,9298248970029465772060),(719,14499438098204019736582),(720,16644915320),(721,14942159955973048975366),(722,15089733908562725388294),(723,4612208495362153349176),(724,3449143),(725,3514655),(726,3547451),(727,1860050425496748082),(728,14499591230488700059682),(730,3219733),(732,16242229362),(734,3449113),(735,3547417),(736,3416349),(737,139102986346675),(738,3383583),(741,23018872888),(742,3547423),(743,2150183021712667094620374800023562),(744,16107618358),(745,3187015),(746,3186983),(747,990912324880752787),(748,16108044518),(751,1139547611097555175),(753,3383599),(754,3186995),(755,1441218405574606903),(756,20871389240),(758,252231819058208790),(760,3547447),(761,3383611),(762,3416379),(765,10589516562584891523132),(766,711649014735487006),(771,3547457),(772,1824012830304206914),(773,247613398103490317664657686534),(774,1139543212648317130),(775,1035908187906162790),(776,1089951383434608754),(777,1837523629186318402),(778,1080944184179867760),(779,9335151511563212128460),(780,1139544861915488429),(781,3187027),(782,702641815480746012),(783,9150593972441799458873),(785,34760196396652087829258262),(786,3514711),(788,1116972981198831736),(789,3383643),(790,414381198463459354),(792,3514715),(793,4612167953620597465117),(794,35738154688534),(795,15705358563),(799,3514721),(800,2040035),(802,1859767),(805,33853797224857549341515782),(808,13872496542763081990215),(809,1058449279075868826),(810,9334921798841869369497),(811,4611951758295274070038),(812,1445753894462185570),(813,3416435),(814,3449203),(817,16242262130),(818,11585118278274758623261),(821,207262304403512),(822,1026919683100868776),(825,708177872841491411419981119575),(826,15100805213),(828,5111766452619332432513243332403258),(829,1441187618846343197),(832,3383667),(835,133056612319346),(836,684627416971264024),(844,15705047104),(847,128658297241686),(856,132505983885488),(857,824246153520562329),(867,810742502202245148),(875,9298140884736309698590),(876,869298644481982494),(886,10603585566),(888,11585118260681968443421),(893,138554170458236),(895,819735405792378934),(897,837749804301860922),(899,864771402066083904),(900,252231819058208793),(902,8265123215508995563547),(903,9150404801458388541468),(904,963869287847886934),(906,981864992377716826),(908,1008886590141939808),(910,76171182131326297667141807),(911,132506990272681),(912,1053937981860438171),(914,539798683541831705747122258066),(915,4464634531228745654297),(917,12987642871347533324375),(919,16912449583),(921,1135039612953878729),(922,41210976781965417869804483466727530560),(923,554655172828305338993608933524),(924,131951194357894),(928,9150422813659485626426),(929,9335137998014946812064),(930,15705358510),(931,8043492070650799079567),(932,8929215044004330766538),(933,1062978719844114637),(935,9335169527061703000269),(936,73148646153823890047664332),(957,9150593984536695742522),(961,837768498281513018),(988,107215337037983),(989,10552240255272455757852),(995,76473450479735693760626835),(1014,16643981359),(1025,981883686357368922),(1033,1008905284121591904),(1042,1053941280395296874),(1049,76171477310752275358351477),(1051,114852565094406981922807837),(1056,121510666264714),(1065,1085473625686343726),(1066,16108011694),(1067,2629919),(1068,235851083079711),(1069,73148683042805687247913099),(1070,64684652643872754857623598),(1071,19260776508),(1072,1288079525166702614),(1073,29058670648),(1074,35737886253078),(1075,3449209),(1076,3088705),(1077,544999333566095416),(1078,8892199937223676985390),(1079,4464634536726975152184),(1080,2892063),(1081,3088695),(1082,869295894897696928),(1083,131951999328286),(1084,544999332492353592),(1085,15101296729),(1086,15839617219),(1087,1544801200426909752),(1088,1058448728514674830),(1089,8855419025868775497821),(1090,10551947485560669921311),(1091,8855139778499468304443),(1092,66195846802871445708161179),(1093,9298276025712023183453),(1094,157236270161951),(1095,8965991420966902775942),(1096,11437526296992653131814),(1097,1441220604597854264),(1098,157233854013465),(1099,139104596893867),(1100,2629947),(1101,1445688469694595114),(1102,1013416029701980302),(1103,1085473624679514269),(1104,8154325639884241059904),(1105,139104396075240),(1106,1139534415481282713),(1107,391843957598208031),(1108,123708548317337),(1109,9335079445721964413122),(1110,37783396492990289057349692),(1111,963850593868234838),(1112,544983388030165023),(1113,76168193357941247314985006),(1114,13688047119174080364604),(1115,2892097),(1116,1085473625417785504),(1117,14020610960294868123708),(1118,4612231017210325770269),(1119,58639839069354977142194310),(1120,3579082731499056414746),(1121,2842939),(1122,2580767),(1123,37783211917454912755327005),(1124,1134987379708313724),(1125,1139531664957218976),(1126,139103322202272),(1127,14765744323),(1128,3383607),(1129,157234122448925),(1130,2629943),(1131,391848905400434713),(1132,2810167),(1133,1292563883072208918),(1134,16980418780),(1135,3449175),(1136,2810143),(1137,396364600662286361),(1138,3383639),(1139,3088727),(1140,3209985700644520189978),(1141,7896026205551691227270),(1142,12483747926),(1143,1139516820342284448),(1144,9150548936445525671993),(1145,1966304),(1146,9150593984536427307062),(1148,3416445),(1149,8486322025257252348046),(1150,3247018808625449877526),(1151,1747451636638908482),(1152,16107421726),(1153,16980418748),(1154,16107700288),(1155,788217906391629963),(1156,720663361889706131),(1157,842261101920067731),(1158,869297544769192109),(1159,1139516821147631770),(1160,436899747295928380),(1161,837770144125821017),(1162,842260551895662682),(1163,1058448728581857446),(1164,788217356300238987),(1165,842269348257251467),(1166,1062978718233223343),(1167,1085473625686343855),(1168,13651113095329869389874),(1169,1094504467595583658),(1170,986406526632845459),(1171,3416411),(1172,2842967),(1173,1544785255830536218),(1174,2066283061724846440470),(1175,238046348001302),(1176,9335137998015349260457),(1177,1139543209829310624),(1178,16108011715),(1179,1053968766440915078),(1180,1035914781552861214),(1181,15436333086),(1182,15704768542),(1183,1134992872366907451),(1184,8486340029205837258813),(1185,8929061886975671803965),(1186,37783396492986989851140125),(1187,9298212941231439749181),(1188,12885426223),(1189,34760196392146838866862102),(1192,6899798441129537486876),(1193,8486340030308973068315),(1194,66196141802114400809312278),(1195,15436824666),(1196,16108044462),(1197,9150404799260976144438),(1198,128657894260832),(1199,1135030266030686301),(1200,129206173802669),(1201,16174678121),(1202,27649384504),(1203,5132063721132004355723840632217738),(1204,940939013525403965817992208413),(1205,132503567728809),(1206,716158662750707862),(1207,1288147151776038938),(1208,4612208486566060326968),(1209,2332704912893443004169322554933273),(1210,9298010295746184970396),(1211,76169411027718040785748122),(1212,7651246166),(1213,102816753819802),(1214,37783396497499936803749944),(1215,15705227350),(1216,8633918497494601515146),(1217,74960522106096258303393944),(1218,1693481561117065272),(1219,13872496542762679066649),(1220,9298275992726473170974),(1221,1697920838911410258),(1222,1139539913509396685),(1223,8053899350),(1224,136355147202680),(1225,9150639008432972570679),(1226,8053997654),(1227,828762947891413043),(1228,1139543211708489904),(1229,132506721984687),(1230,990912325216264334),(1231,13651153631026661179442),(1232,4464580488031405129753),(1233,21139824700),(1234,8633913992245169733770),(1235,175930249584699),(1236,1116976274834137143),(1237,1445688469694529562),(1238,76171218835662161023672476),(1239,8929070911221921120426),(1240,14020088512500852293692),(1241,8053768270),(1242,16242229475),(1243,3121467),(1244,129207784136843),(1245,129207784259693),(1246,74961665682618988334882871),(1247,4612122917624928157722),(1248,129207784038539),(1249,175929981149239),(1250,1966177),(1251,1589837195895308344),(1252,1139543212648317098),(1253,1058448728581857422),(1254,103674724075314193145274424),(1255,1139544862318485724),(1256,7084261359569871495198),(1257,1116999922856960055),(1258,13651108582383788974135),(1259,8855419025868774957083),(1260,139104396075113),(1261,1085496718383251629),(1262,176477455179807),(1263,4464359791307088150553),(1264,35737886253082),(1265,990912328639144083),(1266,139104060407989),(1267,1139531663749259406),(1268,9335151512111625502806),(1269,96218677321870),(1270,37782916774058281436413978),(1271,11585073225236054728730),(1272,16913399932),(1273,1103514963975757970),(1274,1058470171944280203),(1275,132506990731465),(1276,986391134678106271),(1277,1135026963334570077),(1278,14698438810),(1279,1013416029702013078),(1280,1135040155125456974),(1281,1040455769877454919),(1282,1139544860908855483),(1283,123709823819987),(1284,1116998270905163831),(1285,15101239507),(1286,131954280882240),(1287,8412728729038447247554),(1288,7084252354570109820987),(1289,1058469622188753101),(1290,1080969475833340072),(1291,9150670557827942875336),(1292,8412728726839155589314),(1293,7084401006900703273116),(1294,123709823377565),(1295,188022327369750),(1296,120410617782426),(1297,13872496542762007986201),(1298,113643639274792352479641625),(1299,8412728728488423030978),(1300,1058442130840731787),(1301,106115020226720),(1302,1080970025589129376),(1303,1425515),(1304,9150598488137598763160),(1305,1013416029701955726),(1306,869297544030929050),(1307,131955757334607),(1308,139104060383445),(1309,990912329109119178),(1310,40213913798365657639554313674317578374),(1312,1085473625619144864),(1313,1013412731167121555),(1314,1139544861244612796),(1315,1288077324264357913),(1316,2842911),(1317,21139546138),(1318,138553901154351),(1319,1292566082363932698),(1320,1139531116342124698),(1321,1053963273782313164),(1322,702630266581557309),(1323,4464634531777360658488),(1324,986391685037965471),(1325,623992811276126011666770133146),(1326,136905372786864),(1327,869298094524833945),(1328,1121528813870096557),(1329,8412728726838417309849),(1330,1085463729074946190),(1331,262474119589653374185372729350),(1332,134702725243050),(1333,1288061931101593622),(1336,986376289995956366),(1337,995348849868939324),(1338,986391685037899935),(1339,396364601467592726),(1340,3247018808627060531226),(1342,1139516820946149533),(1343,4612208495364301095000),(1344,869297544769020057),(1345,226514227175512),(1346,132506923172013),(1347,4612172457769041363003),(1348,557137701925101506208675774598),(1349,4612122915974116999197),(1350,128655746777152),(1351,132504104542368),(1352,1585333595798208599),(1353,7969714103204348854407),(1354,981870484633411611),(1355,1139544862318100653),(1356,1288077325875011610),(1357,10588976081698453446681),(1358,9150427321111833264248),(1359,1085473625619234989),(1361,4243165518152600313935),(1362,1058466323049701515),(1363,11437373169657520209951),(1364,227052842377241),(1365,1139544312227045589),(1366,106114683740217),(1367,15100805209),(1368,9150598488137263218840),(1369,869297544366383261),(1370,132506990280809),(1371,1139535513248047272),(1372,136905372827879),(1373,87971601760395),(1374,4464634531777360658457),(1375,12765709898993713274909),(1376,157236269932573),(1377,175926222970905),(1378,128658297061440),(1379,8892393559566422908984),(1380,981886983818403975),(1381,1139543212715376813),(1382,1139540462862344379),(1383,391848905467682847),(1384,238048629981240),(1385,12618009843415447429145),(1386,129207784521837),(1387,34758794281953104282992662),(1388,1121523865061097589),(1389,5132063721132041249219137427275970),(1390,7158129430352400441490),(1391,544983389170819097),(1392,986375739837407374),(1393,8265136760399987286172),(1394,1139516821147631786),(1395,12617969311018800898073),(1396,33853944816845430664478764),(1397,93696068076206599713513494),(1398,1139543212648267957),(1399,31133086873890274500886550),(1400,7626953570371634206016490371997718),(1401,9335169527061367455961),(1402,1139543212648358115),(1403,8486322025257252274310),(1404,111838699131638170830815282),(1405,4612208489316651565116),(1406,14905428604010761609222),(1407,8154447280511064170674),(1408,1139516821147566234),(1409,157236001693727),(1410,1103515515208163498),(1411,3579082729848245280797),(1412,1585335794821431325),(1413,9150670557827942875305),(1414,73146911988722182323912850),(1415,8929066404872709161106),(1416,1139543212648243401),(1417,1966187),(1418,1585405617769291864),(1419,8929282601297611768013),(1420,76473450479740094625972418),(1421,1117015867454570701),(1422,132504104575136),(1423,869298093987979421),(1424,1085497268072095913),(1425,175926223003677),(1426,100067437764751),(1427,626472622208523650349258932396),(1428,12618090910408166268950),(1430,37783396492985339442855992),(1431,4243161012903637934102),(1432,4243161012903637934105),(1433,824246703410593939),(1434,6899902026121131114550),(1435,27808651491857247890653210),(1436,15435874401),(1437,1884207),(1438,72846340947973834312057026),(1439,1103488024195801248),(1440,579425455863373846531030057047),(1441,4612208489316382900253),(1442,131953543487662),(1443,12765561280206010277917),(1444,12214607926),(1445,15033876534),(1446,15704965174),(1447,1585335794821455960),(1448,1139541013624504350),(1450,131953609793590),(1451,12214738998),(1452,7121262956105425346614),(1453,563003285641371677),(1454,1116992773347090489),(1455,1058448728716075162),(1456,14020088505352482938909),(1457,1058448728715903115),(1458,35738154688538),(1459,123615100291544634567647238),(1460,562985691508981786),(1461,986403780672577695),(1462,851283146058317978),(1463,102816485294234),(1464,819754099772031030),(1465,13651153631026661310546),(1466,4612077867333056913439),(1467,1058470171877130378),(1468,1085473624813813926),(1469,3579078226249758760989),(1470,581900129672843494267743715462),(1471,450647957474929413375727951926),(1472,869291496448458905),(1473,106115020071065),(1474,1139542662825058485),(1475,1049465169229701263),(1476,1040428282691272873),(1477,103366643761299),(1478,1103514961828012178),(1479,132506990272685),(1480,292766965087682586),(1481,9298023808193931870364),(1482,9298023808193931911324),(1483,873796744135131270),(1484,16107962464),(1485,8929066404873044705419),(1486,7158124910807975280774),(1487,968376734960574611),(1488,1884334),(1489,111829918476942290041921591),(1490,11437499272096421175334),(1491,129757943210096),(1492,76171182131347188388020378),(1493,13872514559911175979064),(1494,986404327542382734),(1495,599229175598864247485581377675),(1496,963870386017198219),(1497,1089992620221554834),(1498,9298140864396686942298),(1499,6973707030560253272199),(1500,136905372827849),(1501,16107651130),(1502,131956428636239),(1503,8855446079355061280857),(1504,391848905736118303),(1505,12617969311018801094687),(1506,842261101920100502),(1507,837756402579128347),(1508,8855274911783164182555),(1509,8634112172066230509657),(1510,67705675501939922743779378),(1511,1089970077414260850),(1512,8412584591307564245127),(1513,120410617364573),(1514,788217906391597191),(1515,788217906391621767),(1516,986376289995923603),(1517,8412526042313250930856),(1519,34760196396652087829258266),(1520,15033909306),(1521,846779545692659851),(1522,7158183480145401471146),(1523,7158183480145401471149),(1524,810742502202261534),(1525,9335169527061367193780),(1526,864790096045736000),(1527,842260551761551502),(1528,72844938756707060769087634),(1529,15033958464),(1530,7084391984856363483200),(1531,986399381686542483),(1532,1058448729185902765),(1533,8486466149785069477952),(1534,8670996655217579475082),(1535,102816753819818),(1536,101716571013289),(1537,76473487157030168680571050),(1538,76473708765660331235451051),(1539,6862977020473640075402),(1541,16241279073),(1542,136355548954703),(1543,16644964472),(1544,139104395583661),(1545,1139539913509134509),(1546,1139539913509036205),(1547,842269349196808334),(1548,8264857502583775559738),(1549,1013397337601654926),(1551,869294795520335926),(1552,1139543212648366256),(1553,69520060742900351029821599),(1554,968361891486474387),(1555,1053962723422060682),(1556,788217356300238983),(1557,968370137823658119),(1558,16242180210),(1559,15705309290),(1560,16913268860),(1561,73146948904731627220058258),(1562,238052388118583),(1564,846779545021571211),(1565,1139547611231781052),(1566,819711762869313590),(1568,10201473048),(1569,626471413208682846405227020459),(1570,76473413397078220452782240),(1571,6899802946929194852494),(1572,8670987648018593210506),(1573,1058470170803527855),(1574,9002857885867424759829),(1575,131951864963100),(1576,16107913306),(1577,9298172442926029996188),(1578,15704342625),(1579,1917102),(1580,1040428282691043463),(1581,96768768532615),(1582,8671010152272834715817),(1583,74959009283906837427200087),(1584,1085496717980590253),(1585,1085497268139139241),(1587,1053944579802652841),(1588,1139516821147680944),(1589,1121528814205984944),(1590,132503836164269),(1591,1008923974476701785),(1592,1117015863091470423),(1593,10603995166),(1594,1878051626175143962),(1595,9335174003719671251113),(1596,136905372336297),(1597,716156463526002742),(1598,132506721837225),(1599,1966127),(1600,1139544862318485692),(1601,8080547694432385982598),(1602,1117015867252736089),(1603,16644833400),(1604,963853889651286094),(1605,711652309847171095),(1607,8412728719690920362137),(1608,8892199937224012447774),(1609,127004197142558),(1610,128104850071694),(1611,15704719384),(1613,58639839069350577686372486),(1614,1103511113872875695),(1615,123709756276893),(1616,1062978719844090060),(1617,15235178663),(1618,74960522106096258035064984),(1620,10469777436),(1621,10200932376),(1622,130305752514731),(1625,8670951598329846628490),(1626,15772459226),(1627,16175112368),(1629,8892384588107202551974),(1630,7158129430351393734795),(1631,37783396492990288788684829),(1632,37783396492990288788676637),(1633,824246703410593945),(1635,9298240006267967209642),(1636,4624869764775942602002249773301894),(1637,8412584591307564245134),(1638,1116991675178483832),(1639,846824135148410040490903928854),(1640,9298249001915302977622),(1642,74962292980016535538368664),(1643,139104395591853),(1644,1058442681200779430),(1645,1085473625417834557),(1646,86871821639814),(1647,68915893012529460567990440),(1648,103366643605651),(1649,8633923006042299809964),(1650,15033679902),(1651,9335137998014611202235),(1652,139104396075184),(1653,1139543211641249949),(1654,132504641470633),(1655,9335169527061702738093),(1656,68917073748281861346967709),(1657,16241279089),(1658,16242311282),(1659,124806650757288),(1660,8412557571359201657000),(1661,1026919682631073959),(1662,9298249016208954138736),(1663,8929206002164486258781),(1665,1026919682631098536),(1666,66800641758581733673123996),(1667,9150548930945954291766),(1668,15385107038258567241778),(1669,8670843516337842946223),(1670,68915671624569631903293594),(1673,103367622207080622914215958),(1674,626472622208523650349258932401),(1675,9298240006267967250602),(1676,124826055505240290765250582),(1677,1013416031379914905),(1678,626470506071704371203474423965),(1679,11437499272096421175318),(1680,8375664084311025746090),(1681,1139513522210095258),(1682,123709554942109),(1683,810742502202212376),(1684,74961665822243225328156759),(1685,98967590600782),(1686,8892199934474763706503),(1687,15705358383),(1688,96768767647783),(1689,1288149350664855583),(1690,1974501),(1691,188572083085343),(1693,963853886832238615),(1694,9150620988537844391975),(1695,711654509138894875),(1697,963870386016215063),(1698,11437373169657520111647),(1699,4908922536848503224489126426689708),(1700,720663361889624199),(1701,136904298455193),(1702,1916975),(1703,123708548309145),(1704,1139543211641364653),(1705,86742604520875811462660118),(1706,626472924403067048164303847581),(1707,981870485908709403),(1708,1013416029702013070),(1709,238050374803487),(1710,14942425704640249831490),(1711,206716307021912),(1712,173181470515259),(1714,1058470171944239243),(1715,8043744286519219970071),(1716,981871590655615111),(1717,10847144907794660253719),(1718,1103507265045233832),(1719,1094503917302759510),(1720,6863008500583537827867),(1721,14362173526),(1722,963875885588070457),(1724,8892294512816187367510),(1725,132506923163821),(1726,132506654736553),(1727,12214255663),(1728,1085496717511073962),(1729,14362222678),(1730,173179188764703),(1731,8892366571509669748870),(1732,113643491624268673533354039),(1733,35738087579677),(1734,126454440779806),(1735,64684505060910222651138134),(1736,1116992768381034553),(1737,123709756547229),(1738,37783396492990288721575965),(1739,72846193301954303540723881),(1740,29058392090),(1741,626470506403817828721353949353),(1742,139103321694361),(1743,1292583674616979482),(1744,1080962878159519856),(1745,111829881506892948957519927),(1746,139104395698349),(1747,76473450286063868091728028),(1748,126456722620463),(1749,19109680895795185690650148076645335046),(1750,1026919682966642856),(1751,1049464069583937707),(1753,1139543762806513837),(1754,132504104665261),(1755,8670956114573656211590),(1757,1080944184179867695),(1758,1139543209829400749),(1759,9150422813660022513722),(1760,9335137998015349399721),(1761,139104395731117),(1762,1116976276981882958),(1763,1585403418477600860),(1764,9150566947541339070491),(1765,76472970675220451356410024),(1766,1134960438653182030),(1767,12987642871347264888923),(1770,1134992874514653262),(1771,14630469679),(1773,8486186877131357364311),(1774,940910601334199779885021052988),(1775,8043649714780571410522),(1776,34759975017706603835285526),(1777,16107626670),(1778,1499183),(1779,136354877866031),(1780,1058470170803527819),(1781,1080994214576505000),(1782,7969822201691778523286),(1783,126454038126616),(1784,128653061382168),(1787,8855401009271242760281),(1789,1085497265521926305),(1791,7158160953350030549130),(1792,7626810007715158032282968411471928),(1793,1067478468093370536),(1795,42041866001038104140269792904680480924),(1796,5132063721132262569601880192155829),(1797,1053939631262097546),(1799,16108011744),(1800,11585046203638290464813),(1801,623996741502664501104538255512),(1802,9150548933144977547322),(1803,8043618171438351753274),(1804,8929093430319905046642),(1805,76171182140359338062487722),(1806,8486484144393913065499),(1807,7158178974346951868550),(1808,1966310),(1809,136355549855864),(1813,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577002,get4 s2577002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d40cd84f91071 0xadc42d8a4d06ba 0x62c51e835d0326 0x1cd400089b51c42) (w 0x158c34f418b8ac6 0x66e0c58193879e 0xd742b183cf030d 0x70c6b241878316)) (q (w 0x26d40cd818716fa 0xe4c6cb41878002 0x1c1c4cc84110e9e 0x1e745f6820703ea) (w 0xadc539418b93fa 0xcd41038cec8337 0x237449b83930022 0x98c0cd84110e9e))) (q (q (w 0x26d42b18a3d0316 0x30444fe88bf05aa 0x404981871742 0x158c51e8bcb1c42) (w 0x61e4da80011742 0x104c267841914fd 0x13dc3ca418b898a 0x13dc3bc419b8f3e)) (q (w 0x19441e141a98f0a 0x17fc30188e510ce 0xeec1cb8435134e 0x68a0fac38109ee) (w 0x191c327815d1316 0x7d43de88211aba 0x22b429884ff0702 0x22b45e981a9057e)))) (q (q (q (w 0x62c1ab81a9057e 0x26d42dc84b50a62 0x61c130819b0132 0x244c0498e210002) (w 0x2bb40f1418b830e 0xd1405e41a3939e 0x10440d1809883c7 0x68e0008e210316)) (q (w 0x2b141338b070509 0x14220fac419087e 0x98e6ff813903de 0x2f1c35f82bd0541) (w 0x254c15043358f2a 0xcd427b879f1282 0x27d40d881a904c6 0x16b40fa84d31392))) (q (q (w 0x106421f84550c86 0x158c21a83cf0346 0x61c0c589fd1742 0x47108093136a) (w 0x61e5fd87948003 0xab2000c55d0001 0x24da0c5c563091a 0x1ae20d1c0f901f6)) (q (w 0xa120fac7a90856 0x3ac37d8ac516b6 0x14c449f8b4281d7 0x1bec1338ac5050a) (w 0x3ac49b80e70d0e 0x62c0d189130346 0x26fa075c0010126 0x184446488af070e))))) (q (q (q (q (w 0xdc3f9418b8e2a 0x1c6c3de88051072 0x203a0d1c4f909f6 0x133c15b84030962) (w 0x13342638b8b0696 0x23e40d1835d0386 0x115431c863b0c56 0x30c0c580e513f6)) (q (w 0x1fe20c5c9b51372 0x1fac13c8797093e 0x158c0c5825d079e 0x407584530126) (w 0x68e1e788ac8317 0x1c1c45782c91b29 0x18742b186111192 0x26e40c580ed01f2))) (q (q (w 0x3ac4da80010126 0x19e406884228317 0x24c0c5843512ae 0x3460c589130ac6) (w 0x97630784f70775 0x1ae40fa82c71159 0x98e3b987a50f52 0x1afa13cc2c91685)) (q (w 0x9e419ac6c909ee 0x9e45ad859c84f3 0x974073826304c2 0x34448989b51372) (w 0x404980eb0316 0x158c5a0869e81a3 0xab434382850842 0x3ae000893701d2)))) (q (q (q (w 0x26e4262831f02c1 0x3ac0c5c4d31392 0x3444da80011c42 0x23041c3869e81d7) (w 0x1a1c14284210ac6 0x381c5f54263855a 0x26d426989c90552 0x3ac072826304f3)) (q (w 0x40618e2108a6 0x9e2075c19301a2 0x3ac4da818b01ca 0x3440008e2108a6) (w 0x3ec0c5893681d7 0x26d400080eb01f2 0x9a2075ce2101a2 0x100c0f68803071e))) (q (q (w 0x18e438f862b0a12 0x1f1c1e7841908aa 0x58421a806f00d2 0x2e3c1a5831f0ac6) (w 0x27241a989b9098a 0x4061809909a6 0x3ac71080d1136a 0x165c07382ea8317)) (q (w 0xc7c205816115da 0xd4c4dc84c5171e 0x62c04c84d31392 0x24c4da80d101d6) (w 0x62ae80011c42 0x1f9a068c3891b55 0x4075c83b09ee 0x64e4d58b228317)))))) (q (q (q (q (q (w 0xad2131c24704d1 0x3ec5d742798382 0x99415a42ad8016 0xe4e1cb89e284cb) (w 0x1b9435f86f10ef1 0x108e10d89de8807 0x340a1afcc8b06bd 0xe54509448d8416)) (q (w 0xf6c46e8adb1432 0xf6e1e98696872b 0x25c2184c16d0611 0x12c6164849f8a62) (w 0x1172184c1650611 0x51422e45758286 0x3bc07986148b3b 0x28cc058889c8c9f))) (q (q (w 0xc3c14b89748ca3 0x85c11e46798622 0x134c650407980f2 0x8f65048754842f) (w 0x1a1e58984ed107d 0x218452480db0801 0x201c27987d68df7 0xdae1b58a168e3f)) (q (w 0x1ac61b3838b0d61 0x1cd658986870fc1 0x21d23cec2771125 0x97c67b87c78516) (w 0xbfa3f0c1471706 0x13cc40b480396ba 0x236c09148178fb2 0x21d61968ae290b7)))) (q (q (q (w 0xd7245fc4d3142d 0xf7c45548db98fe 0x221e44387a291ef 0x1b92489ca550fd1) (w 0x19b24a0c6bf157e 0xacc15882250372 0x1de42798786929b 0x262e64a84b2929f)) (q (w 0x5824d5c1470529 0xdec40b49bf8382 0x20fe279883e93f7 0x260a504c55f0131) (w 0x1c945724a13945a 0x834246472585a2 0x22fe48188be891b 0x1472516c8650dc9))) (q (q (w 0x28043f3451d89a6 0x1fa427988449403 0x20dc4db8664947b 0xa7c4db89b0947f) (w 0xdbe1b7862c936f 0xd7e6a1835f0db5 0xf22316c20906b9 0x229c37248e191c2)) (q (w 0x1d9a526c7d50eb6 0x29563f986ef114e 0x29b634288a70d19 0x29be36482c70f09) (w 0x672539c14b113d 0x230c5a34a7b8046 0xa341448bda94ff 0x7dc5c381fa851b))))) (q (q (q (q (w 0x1f5c1c389409543 0x26ba4a0c7d50fd2 0x2afe63482d10512 0x2afc14489030139) (w 0x27663482d118ee 0x215e44688571125 0x3432082c10508c1 0x17c3054abf81da)) (q (w 0x154305405f873e 0x78452e40558752 0x26c308439f9572 0x12c53243a9813e) (w 0x117403280ba8c17 0x2b160798b628177 0x4ca571c00b1979 0x4fc5e24b078282))) (q (q (w 0x2d0659487989657 0x2d0e07c806d184d 0x344c29888e71445 0x305c4f5800c96a7) (w 0x135c5d44b638382 0x12b44514b87898e 0x2ea61238594895b 0x1bda5d7cd370791)) (q (w 0x81c1ae4bc588ce 0x292652484049797 0x2f4e00680071991 0x229a5eecbff135d) (w 0x86c3c44bfb8436 0x73402382ac9813 0x14b43228342808f 0x1a440458754855b)))) (q (q (q (w 0x75c0ea82a08687 0x8f65ae823c83af 0x1d3a296c4370ea1 0x4fc22e4b5d888a) (w 0x21f43e14c1d8892 0x16244fb88aa986f 0x10dc2a2458988b2 0x11e02381ca8a8b)) (q (w 0x10020e5c4d307d5 0x318c2be43eb870e 0x318439d4c3f8956 0x2f9a631c0991676) (w 0x12a42be4be78406 0x210469581cb071e 0x1f743d689cf187e 0x30820e5c4d3098a))) (q (q (w 0x151c69584ab040e 0x318c4e481c50396 0x26459d873b0c82 0x11442041cb8aa6) (w 0x12a66c88794808b 0x2dda39dc3d315cd 0xb642704ae79372 0x30fe0e188da89c3)) (q (w 0x492631c4190801 0x5343dd4c658b56 0x31de24c89b48f77 0x1334267834b13d9) (w 0x30c2128c77098e 0x90416a82b50ffa 0x1ec40d281f117a6 0x77c0e182b70fe2))))))) (q (q (q (q (q (q (w 0x9046bc8a368697 0x1f5445780ef056a 0x2b043738469009a 0x7fc17e85ff0b8a) (w 0x1e5c0e182b70696 0xd2e14c81e710ba 0x1b9e002800b009d 0x10b4217821d0719)) (q (w 0xd2c6ee85150a26 0x1ebc3f787f919a2 0x17fc34087fd0ff6 0xadc17c860111f2) (w 0xb4c16a86c11ade 0x1e5c23281c3055e 0x1c4210ecd790412 0x7dc5c4849313b6))) (q (q (w 0x337a1a5c1c31af2 0x110c22f438d9702 0xb5c6c7442f9152 0xb341008be48fdf) (w 0xb3438849db8372 0xd7c43249ed8596 0x7ec53d81f6946f 0x2e06039822e94f7)) (q (w 0x2f72602cc0517b9 0x322e0ec81e11876 0xd5626c83551239 0x210226cc0f712dd) (w 0x5cc50a496f8816 0xb545348592942b 0x32560e189c8991b 0x25fa029c0531155)))) (q (q (q (w 0xe46c187f7192a 0x329e241898e9933 0xadc4f688f112f9 0xe424e850317ca) (w 0x159c6c187f70f62 0x3b46244caf899e 0xb2432986c11372 0x180447c8583056e)) (q (w 0x8243cb88f105fe 0x70c26384cf0ace 0x32c66c187f70072 0x32c45c48caf0a15) (w 0x1fdc01c81c3098e 0x32be3fe897f1b06 0x32ba217c149085d 0x326664c8ca719a2))) (q (q (w 0x43a653c1c30d3d 0x196410e4c999932 0x8243cb88f105fe 0x11946c187f70eba) (w 0x222429a46598072 0x23c43608b5f12e2 0x27b43f782410f2e 0x334432c8be5056e)) (q (w 0x5cc3fc87b10ffa 0x26d41a585530ff6 0x11c40e18d830fee 0x323229ac0391932) (w 0xd2c0e1853509a6 0xe464c8471136a 0x21aa1a5cd830fee 0x1fec4788535893a))))) (q (q (q (q (w 0x14d428246598a0a 0x1c442a386588a6b 0x134c2c9852f0f2e 0x1c4416a8d830fee) (w 0x9ec437486b8072 0x1ee1a5807a9933 0x1362083c1070c05 0x134c1a6434b8186)) (q (w 0x15e2657c73d09b3 0x134c3904cb18a92 0xe3e1c78bff12f6 0xb44106896b0615) (w 0x360c3fb80390e22 0x360c6e187f69973 0xab42368398997b 0x281402184d3039a))) (q (q (w 0x150c5728d230af2 0xb4465e8cb9044a 0x360c3fb87b10606 0x366a156c03900f6) (w 0x150c6bc85410fe2 0x1c446bc85090f62 0x1fdc03d89e90a86 0x156434f43999b06)) (q (w 0x360c3fb807b139e 0xe416a8d791332 0xbea236cd830fee 0x1fec4788507020e) (w 0x11b4297853f0b16 0xe6415b82d51af2 0x1ec6c187f70072 0x14d2083c2ad0f2e)))) (q (q (q (w 0x14fc3fd88f1195e 0x1ec6c187f70a5e 0xe6608382ad0f2e 0x11b639e84d90b25) (w 0x1fc42c785591615 0x273c1a644d98ace 0x1ec236873d09b2 0x143c4ca8d830fee)) (q (w 0x41c388839900f6 0x348c39082ae869b 0x5cc11282d510d6 0xab401c807b069a) (w 0x14bc32c4107820e 0xb6426f8a971876 0x1ec6c187f7020e 0x41e15687970072))) (q (q (w 0x1ec28784f912f1 0x129c6538aa0855b 0x1fdc14c885d13da 0xe4156835d1b06) (w 0x35d42a8821c869b 0x29ec2818b95098e 0x1fdc083807b0eba 0x1fd40e1834d1b06)) (q (w 0x1fbc156835d1ae6 0xd3603d85590072 0x70c1a682070759 0xab41ae8d730fea) (w 0xd366c187f70072 0x25fa1ccc9c71611 0xd745f283ad8386 0xd3401c87b1055a)))))) (q (q (q (q (q (w 0x8941d682ae88db 0x11b4156835d1af2 0x360c3fb807b069a 0x156403d434d8072) (w 0x161c10e89ba875b 0x15441a587eb084a 0x1fd46ba81c316be 0x18046b985c511f2)) (q (w 0xb4c17e86c10bfe 0x41c3fe875d056e 0x1ec01c8d79044a 0x360c3fb82090f2e) (w 0x41c65382ae820f 0x1fdc6bc8225075a 0xe601c807b1b06 0xe601c82ad0e79))) (q (q (w 0xd346c1850b0fed 0x3bc02740398072 0x1ee0fd8ae315ba 0x32fa083c287123d) (w 0x2f6a10ec76111ea 0x1da2156c2d705a6 0x9c5cb434b89e6 0x1d7a1a6c88116be)) (q (w 0x1dc447284371652 0xaf433d8b2d0bfe 0x4fc3aa823d0d6a 0x1d521d6c76f028a) (w 0x115432186071006 0x1366261850888db 0x1dac236820903f6 0xeb43b0875b09da)))) (q (q (q (w 0x4d43b68d070072 0x10642ac85530abe 0xc340d58dac88db 0x156447d458b861e) (w 0x126a32cc1c11736 0x64a34fc55908e2 0x2ddc1a54193857a 0x7fc4f5819d0932)) (q (w 0x8f433d46c18eb6 0x1d9c2a984610286 0x17cc01584f70bfe 0x34c36081b10542) (w 0x2c3ad8753057a 0x1b063af8a330eaa 0x4e4388c34d0695 0x1d6c3ac86c1166a))) (q (q (w 0x13dc3b346c18016 0xd343a9846d0e43 0x105c09c8c27010a 0x3c44ce8ae1175a) (w 0x1d6c3ac800b0d82 0x12644dc834a869b 0x157c544804303fe 0xd3437f875b043e)) (q (w 0x1d6c3ac87108087 0x2bb43b8434d8006 0x8f46d68a25075a 0x81c3b6876f1a0e) (w 0x1d9c3b585590aa6 0x1d6c3b284f709da 0x219c01c81430d1a 0x1d4c4d28b230c06))))) (q (q (q (q (w 0x316c3aa81ff069a 0x356404280ab004e 0x10c00181350272 0x1ad40c98752869b) (w 0x22041a541938186 0x1d6c3aa8193075b 0x9c0ff81b1069a 0x316c60f86b50086)) (q (w 0x165a0c9c6b50086 0x1dac2698aed05d6 0x11b621b89e709da 0x1c821c2c38503fd) (w 0x1dc41c286c1832a 0x1d4c080834b08da 0x10c00280030eb6 0x1d5435a834d0186))) (q (q (w 0x1592080c193113a 0x115c1a441938a86 0x1b043ad43499156 0x1d6c0218101075a) (w 0xac23040438d6a 0xd2e021812d0203 0x1dac3b48545139d 0x14bc3b88b5709e6)) (q (w 0x341c11e8a57165a 0x15642a9876d0ede 0x1d6c3ac87650e42 0x5143aa82bd0286) (w 0xe162af8720869b 0x1d6a1a6c75b069a 0x2b443304385870a 0x190428c823d075b)))) (q (q (q (w 0xfe41c38c4908ca 0x328c0fb4457842a 0x10dc17a8b95170e 0x1cc22b875f0822) (w 0x194c5af82b70446 0x1d540a18b4d0386 0x1d4c1c28039028a 0xd2c35a8101069a)) (q (w 0x10c025804d0dfe 0x3492021c3dd0eda 0x2d2c021834b8056 0xd36269824e8087) (w 0x28da1eec4d31239 0xf7c1ca4457847a 0x136c2658618872b 0x24e2ab809288db))) (q (q (w 0x1b2a265cb85164d 0x1dca30cc845084a 0x1bd2360c78d04ee 0x1e22388c76d1606) (w 0x2c3239ec80901b6 0xa723aecac5038e 0x12e62fa88f90972 0x2e2219fc33f0935)) (q (w 0x236468f47b1840e 0x1fc604583c70fdf 0x31145a247f587a6 0x130457247fb9456) (w 0x146c29386370af2 0x2c640e546378ab2 0x347c46a88928397 0x7240ec8ce88ffb)))))))) (q (q (q (q (q (q (q (w 0xfb467441c99392 0x211613b8c7a87db 0x4f453e897b0b15 0x217607082db0566) (w 0x70c0fd81a51101 0x235632084c690d7 0x297a3a3c06f0e8d 0x8fc2c548d989a2)) (q (w 0x9d438448f1861a 0xfa41f78ada91eb 0x23ee0e38be287df 0x19b248ec095175d) (w 0xbc40fb897f8406 0x134c61b42218442 0x183c49a893709e2 0x1e5e5a0879689e3))) (q (q (w 0x2062270c44509c1 0x1b5c37549359bee 0x24de0e184c68daf 0xc424cac6231011) (w 0xf3c584499d8282 0x69c4bd8d029377 0x126c260869e938f 0x2c840c784a71712)) (q (w 0x27a604583c693cf 0x43468249eb87a2 0xb445728b010b86 0x1e9c511869093db) (w 0x171443385ff05f6 0x12ac63e4a338b92 0x28de15488888957 0x300a52fc2071af9)))) (q (q (q (w 0x10f43a74a8982ee 0x1d3e07d8610887b 0x1d3a513c437144d 0xb645e7474f81f2) (w 0x259613b896495a3 0x380a56dcce10271 0x3cc4a84ae188fe 0x6ee0dd860a92a3)) (q (w 0x2d0a278c00909e1 0xb3c46c460b8016 0x285e69a8a1691b3 0x1e21f3c98d07cd) (w 0xcb41b540798582 0x5d60ba84ac8583 0x173a1b5c17d17a5 0x5dc1c7415982b2))) (q (q (w 0x12b613d87f4871f 0xfba2e7c1df1915 0xc6402f43ef87e2 0x1fd60798b6280bf) (w 0x1d72068c31901a1 0x12042c4475d8016 0x263616c8c048b13 0x2278c00f09e1)) (q (w 0x9bc03c40018ace 0x9be19982c080f3 0x1fd2160c3e10729 0x70c5c343338096) (w 0x1fd60bb898c872b 0xa1e1458287000d 0x25b24c6c09f1851 0x50c22f496d81c6))))) (q (q (q (q (w 0x27364e683c495c7 0x2f0a584c1451199 0x18dc0384b0b9a6e 0x1c616882b1140a) (w 0x33da586c3cf10dd 0x9e2591c2d905aa 0x2c34375427981f6 0x27464e886da966b)) (q (w 0x1baa5a0c8b71521 0x14bc5024b4388b2 0x2e0c0a3858a96af 0x2e160a5845c96c7) (w 0x2e1e16889031b95 0x366598cb50019 0x21aa42fc85f1a65 0x170c3364b899382))) (q (q (w 0x2e265c48c48972b 0x14125d7cd1703f5 0xda426a85091b5e 0x1a3c13e878c89ab) (w 0x2f8e0a3825e97a7 0x1de244ac5ab1129 0x300e37287d701b6 0x293e54a8a4f1a65)) (q (w 0x1bda602c1bd14f5 0x1b043a94c1f93a2 0x1e8c13b88488d83 0x135410b4c298ed6) (w 0x1adc164878e89ab 0x37343eb493f927e 0x25fe103897e98f7 0x105e2098bb3082d)))) (q (q (q (w 0x1332543c2bf150d 0xa8a570c4c515c2 0xe1c10d84051186 0x230e67f884e880b) (w 0x2ece3b380950ddd 0x2eca59ec3b51679 0xf141e18bc3187a 0x10c25d9c3c31272)) (q (w 0x86c51f443186ca 0xc341658c90947f 0x9ec342814d0622 0x1bdc36d826b183e) (w 0x31f61c38726987b 0x217e0d4885f1275 0x38ac645c4f70d2d 0x157411e8ac707a6))) (q (q (w 0xadc16a885f1a9e 0x33dc0cd85430b26 0x3ac6bd810f0412 0x5d42a8855b19d2) (w 0x32d461b89b51156 0xd7425a84d3042e 0x11042248b3b0132 0x43e7108437088a)) (q (w 0x14d20bac2df0a6d 0x13cc365444184ee 0xacc3a382ae90bf 0x324602088408e8f) (w 0x34aa653c50918fd 0x1ada657c82509e6 0x2a543be80c91a7e 0x4a60948400952b)))))) (q (q (q (q (q (w 0x32ce3d684f30f85 0x315e284820318ad 0x1e5242fc85f0d7d 0xd7265ac6bf057a) (w 0x9ec3f34cb994be 0x347c55689ee997b 0x17242d485c70bea 0x24c1728982955b)) (q (w 0x32fe6b8875e85cb 0x2c3a662c2071261 0x1a6a664c0051ad2 0x1fac3cc880d003a) (w 0x1fae53180bc803b 0x622668c4a91499 0x1fc2d985d509f6 0xc412c83a3046a))) (q (q (w 0xce419d8061016e 0x1c2456f85bd0b52 0x21c3dd85c911c6 0x9ec1e981450d5e) (w 0x16ca3ddc0930d6a 0x8d403f833d0ba6 0x1842de80b70746 0xf4c0938adf0b92)) (q (w 0x9642458572846b 0x49c2e488670b52 0xf4c0a286af010e 0xcf604986b504f6) (w 0x21c38480190469 0x1abc19e801984f6 0x1eec04986b5028a 0x51435783d311c6)))) (q (q (q (w 0xcf61f98a18846b 0x9f435a80930d71 0x92c5d443a384f6 0x1eee1b883c68ba7) (w 0x2d1a50cc5c911be 0x24a61c38b291252 0x162a1d1c3a30d05 0x2ea615882b3044a)) (q (w 0x23944688aeb0789 0x1e6c6c5877e95d7 0x1baa669c6c50dd6 0x1162670c76111d2) (w 0x10f458c42c18582 0x33fe0f7835c99db 0x83a221c4431439 0x66a680cce907da))) (q (q (w 0x223c5af4d0d8ab2 0x134c3a582169a1f 0x4cc06e87068e97 0x34962af8da89a23) (w 0x2e8a24ac2cb0929 0x13462c4d338a62 0xd3e1a78b3698b3 0x38e0718d4914e1)) (q (w 0x20f641e82c90d91 0x2ed246ec8dd1729 0x29c628c8515070e 0x8c6134855d0461) (w 0x7da55ecc6f1579 0x2cde0c881b90406 0x267a5dac4f30d7d 0x1ff42ff83c10d02))))) (q (q (q (q (w 0xe8c51286828783 0x24be49786608747 0x117a637ce1b098d 0xd3a47bc46111ee) (w 0x6d63c68843036a 0xd3e06f80dd0c51 0x2db245bc8b71125 0x2db664d83330382)) (q (w 0x330a40acddb1029 0xc1c66f4c9b8286 0x4e409e8ac89987 0x309269ac0ab026e) (w 0x12544da4d39827a 0x272c1048ccb175e 0x41c5ed4baf8386 0xc3a665ccb71986))) (q (q (w 0x1d1c532438d871a 0x51c0a081b9059a 0x34fe1fc8cb7071a 0xfe42bf895f0bf5) (w 0x17ec56082848bf7 0x6bc48f82b70db2 0x51c69f8ccb0a9a 0x142c65b838d0282)) (q (w 0x16845d58662850b 0x15fc6e7863d10ce 0x330c48f826b0ab2 0x32dc40b80990a9a) (w 0xa16142850b093a 0x29ec48f81b90519 0xa1463c84a31986 0xa162858cb70126)))) (q (q (q (w 0x28ac52081af17b5 0xa141c6ccb70622 0x13ec3f242858a16 0x1b66224845e8bf7) (w 0x1c72520c5731099 0x1c760e18c6f1a2e 0x1842560c0ef0c21 0x1d325d5c04d0096)) (q (w 0x130c59045fb8bf6 0x22a4507845e8e9b 0x2c8602e87f89153 0x33ba082c10508bd) (w 0x2462637cd011b4a 0x157c24c8bb11372 0x11a4001809315ee 0x241a63cc04b038a))) (q (q (w 0x18d43d24d0181be 0x194c58782b70126 0x17ec0e0800b010a 0x34fe17e87a49a2f) (w 0x2202142c2090509 0x2d7a013c0270042 0x1f2c3088b9700d2 0x1bd2034c5fb004e)) (q (w 0x1f2c4158b6d1a2e 0x2db603485fb004e 0xf44dc8c771101 0x198c2fd806916da) (w 0x2db613d825880d3 0x234a63bc49918c1 0x35063788d17918a 0x7ec0d88d170541))))))) (q (q (q (q (q (q (w 0x213c06382c70bf6 0x345e37a86cf0f16 0x350e06382c716c9 0x1e946a4c20919e9) (w 0x17ec68b8d431a9f 0x1e2c36786f5109e 0x17ec17e8d4e9a2f 0x350e42786cf058e)) (q (w 0x230c027849913e9 0x20e408480230bf6 0x17043f2866309ee 0x17142ff8d4303ee) (w 0x171c2fa82a10362 0x234c42782c7018e 0x345c2fd86cf0dea 0x82469f41098f16))) (q (q (w 0x27a61e989e891a7 0xf3430d855f1641 0x10b4212845911fe 0x213c41487c90832) (w 0x34c405442d8d9e 0x2ba422c81d7141e 0x9f45638539079a 0x133c55c89f7109a)) (q (w 0xdc42168a870b0a 0x17cc47288f906ee 0x17fc3008839108e 0x1e9417e84f709da) (w 0x1f240a181450d52 0x12d43f287cb1056 0x1e2c16381090cc6 0x42661686cf109e)))) (q (q (q (w 0x21ac0968b650de9 0x17ec0b9817105d6 0x1e9408582b70186 0x10b616a8ad083af) (w 0x53c123824d0fd5 0x211c5e78d8102a6 0x22240138cf303be 0x42c3e5882b0e9e)) (q (w 0x54e0eb85fb0386 0x54c4618d9f0249 0x1b3c15b80c30dea 0x42e0eb842d0216) (w 0x18440ca89b51891 0x3bc07b80f303fe 0x17ec0e1810b025a 0x54e5b487a48217))) (q (q (w 0x28720ebc5fb0412 0x135c2c382f30832 0xc3c515857f099e 0x1274520442d828a) (w 0x9ac216850718d6 0x1bd2216c1450622 0x20e40eb842d024a 0x198c27684f7108e)) (q (w 0x17e42d582990fca 0x17cc33b85f710ce 0x52c084442d8542 0x117420c88ba89af) (w 0x13b41e6884703ae 0x17cc33b87e5085a 0xa642bf84d70542 0xadc6a4830e83af))))) (q (q (q (q (w 0xa642fd84d703ae 0x54e61681530afe 0x17ea0ebcce90cc5 0x17cc2ff81d711a6) (w 0xa860a9884f0542 0x20e44fb85491a39 0x198c27b84d31902 0x250c3e5882b0fca)) (q (w 0x80c10387a5179e 0xa8415b81d70412 0x54c42782990bf6 0x75e50c812682a7) (w 0x2f3a150c095079e 0xdc447e442d94be 0x141e104899c89af 0x84a2a4c1470f8d))) (q (q (w 0x161e0ef81730596 0x1fe2308cc7703ed 0x140c24d46cf8abe 0x95c04586a88e9f) (w 0x1bd44688bab1836 0x9dc17f88e90bfe 0x82406182150f4a 0x342c32982af1716)) (q (w 0x1a4605881b0f96 0x2b023e4c5fb0386 0x1bd448d8137009a 0x17ec061810b1532) (w 0x25fc308406980d2 0x1a45af8b6f179e 0x1e944e185ff0b8a 0x21343b687c91c32)))) (q (q (q (w 0x70c2a985610f62 0x33d436785fb1056 0x42e101861080d3 0x33d42fd85770a15) (w 0x21409c86f48aef 0x5fc0f882591a8a 0x151457646118bf6 0x1f2c415813f0212)) (q (w 0x192a3e4cc0b1036 0xf4c0188573005e 0x2141d482590d52 0x11a43e4802f8266) (w 0x79c2bb86110e22 0x1a427f86cf0906 0x219c2ff88d10b8a 0x213413b82fb0c06))) (q (q (w 0x1e9415b876d0aa6 0x33d43d8810b179e 0x2c64230410b8bf6 0x37417783a996ba) (w 0x1f2c415812d1756 0xbbe605881b0bf6 0x65424c8c8315cd 0x2a6437a82ef03fe)) (q (w 0x1b3c3e5810b0186 0xbec2ff85c500d2 0x17ec2a9884d04ee 0x1e9415b876d19ea) (w 0x4fc3e482ea8217 0x1c440178c0b1036 0x6f40e281530186 0x2344433810b0362)))))) (q (q (q (q (q (w 0xbec2ff86030b8a 0x79c2a9884d04ee 0x13fc36784830bf6 0xadc034878b19ea) (w 0xbe2b0876d0f4a 0x206c53982dd0859 0x33d42fd802f1816 0xbcc4988bce8217)) (q (w 0x17ec017820900d2 0x28aa0a9c10b19ea 0x54a0dec2df0212 0x82408581bd150a) (w 0x1a467a85fb005e 0x33a40848104805f 0x302c40d8cf50f96 0x1624640410b80d2))) (q (q (w 0x154c5ae8b1902a7 0x1a43e5882b0212 0x302c40d8cf5005e 0x6f62a983a88213) (w 0xbae60584611035 0x95c05b82151899 0x298c35482930116 0xedc2b9849d07e6)) (q (w 0x213413b82eb079a 0x1b3c2b085530eda 0x16f443385ff11a2 0x1e944a182fd0c06) (w 0x35ec1038bcf0412 0x4240de810b005e 0x17ec605881b19ea 0x426034882b0f96)))) (q (q (q (w 0x206c67a87cb0209 0x1dc12b410b9816 0x23442de80b714ae 0x17fc301808b07a6) (w 0x1db4149823d109a 0x15842a982bf134e 0x81c10187a5179e 0x6f4427810b0412)) (q (w 0x1a43c586cf0bf6 0x42421786a9005e 0x302c40d8cf51056 0x154c22b402f8f96) (w 0x10bc36783bf0ac2 0x4fc37a87cb1056 0x424017814b0f4a 0xbe3318c0b1036))) (q (q (w 0x323a034c27510c9 0xbc2dc4077829a 0x4262818aa0805f 0x1ae2085c37111c5) (w 0x52c341429381a6 0xbbe64586a285d7 0x43c22c42fb8abe 0x2c4451c83f68753)) (q (w 0x16b415d43b789a6 0x1a2215dc21b0be2 0x107447f43bf81ba 0x297c59343f38836) (w 0x243a1fbc7f5052a 0x106e096804d111e 0x24c038824b19a9 0xc2c48189db051a))))) (q (q (q (q (w 0x10b61688be50556 0x342c21685590bb1 0x24c5aa442d85a2 0x238c19c8a5488af) (w 0x1c244ad845713ce 0x8545368903051a 0xc2c135855b0072 0x24e219cc09305a2)) (q (w 0x17bc31283c70ab2 0x1bdc36d83d304ae 0x945268a6d0672 0x243c4a68215111e) (w 0x2f940e0826b085a 0x240c4ed828d0072 0x24c1af82d10616 0x150c03843398ab6))) (q (q (w 0x271c0d382ab170e 0xce20d3c2d11206 0x7040d381fd0836 0xc3c18589db17ca) (w 0x514479433985a2 0x276c26883388837 0xce6168830b0afe 0x172424588670ae1)) (q (w 0x1b8c0908a7910b6 0x1c409687bf0a5e 0x69c15581fd0ab2 0x317c3e7830f04d6) (w 0x4c2a88009001e 0x15fc26886950116 0x1d6401c82d10616 0x69e06180930672)))) (q (q (q (w 0xabc60084950cd9 0x1c243dc86e2885b 0x10b40d3890f042a 0x240c2bf84d10d2a) (w 0xb44187830b04d6 0x69e19c80930eb2 0x30c10a88e90dc5 0xa5c4a682af0282)) (q (w 0x1d6413581710372 0xce42a881a70126 0x24c01c830b061e 0x310a0d3c2d11206) (w 0x8045c384950a86 0xb440d38209040a 0xc8c18f8c4a834f 0x26e44b78c4a8673))) (q (q (w 0x10b650282d10ca6 0x194c01e8ca31451 0x115e16881c3055e 0x4b4664843711e5) (w 0x115c0b181951102 0x2e2c19c842d136a 0x194c0e1810d055e 0xb440498a0509c6)) (q (w 0x8145c38c45034e 0x82439a442d8412 0x8145c3842d193a 0x29140098724885b) (w 0xc3c481814500a6 0x2e72029ca0505a2 0x4b407781fd032a 0x4340298cb302a2))))))))) (q (q (q (q (q (q (q (q (w 0xfec4bd824b140a 0x13440e0830f07ee 0x2f740e184cb0afe 0x10b41858093013a) (w 0x2742b282d1034e 0x14e0d38093085a 0x69c02981b91511 0x6fc4ac40538126)) (q (w 0x14c0498db31512 0x76429f8ca4813b 0x69e1688093112e 0x260a0ecc05312b1) (w 0x24c186830f0b9e 0x3292125c17705a2 0x24c56683d91bd6 0x11b21ecc17105a2))) (q (q (w 0xf6408681d91a0a 0x69c51a82af0496 0x43604e805305a2 0x2e2c07f800f00ed) (w 0x232c2c58449086e 0xb44481814d1752 0x3fe270809d02ee 0x4341818297153d)) (q (w 0x164a07fc09301fe 0x784157810d8a3e 0x3fc0a2830f0b16 0x2740bb82d11206) (w 0xca4549888e81ff 0x21d42a083f5089e 0x19407b82af0b26 0x2ea42c5828f03c2)))) (q (q (q (w 0x232c186830f1872 0xb44481814110ba 0x19607f809d02ee 0x2c343b788e90ded) (w 0x366433841d999c2 0x10642b78d5110ee 0x76667081d9079e 0x2b3420c8b0d12b9)) (q (w 0x85415781bf03ba 0x14c168803903b2 0xa3c135806501fe 0x2f343b041d98126) (w 0x8545668419161a 0x30c580890f03ba 0x19407f803903b2 0x21da0ecc09304d6))) (q (q (w 0x2a4432185cd024a 0x85451a80c319c2 0x2a5c03888970832 0xe40ec852f140a) (w 0x24c07f809d05a2 0x34f207fc26b00ca 0x17242d48d450ab2 0x1dbc37b8095024e)) (q (w 0xe4135828f01fe 0x14c049835d013a 0x784086406580ca 0x19448680ff98d2) (w 0xaba032c09d05a2 0x27403281a701fe 0x154414a40ff85a2 0x19407f817102ee))))) (q (q (q (q (w 0x2152032c093013a 0x27602983030aa6 0x26bc5ee8b4518d1 0x284a07fc2d10126) (w 0x14c42a410d8126 0xd7427c8766834f 0x12320ecc09300a6 0xabc6748c810326)) (q (w 0x9ec384821519c6 0x76427c883b0d46 0x27403282d11206 0x24c029835d034e) (w 0x14c0a2835d1b1a 0xc341c789828327 0xb4404981a70326 0x1c20c9c09d00a6))) (q (q (w 0x1daa038c543044a 0xd720d3c6a70116 0x7620eec0531bde 0x24c01c81dd0116) (w 0x64c2a5835c83bb 0x6447141e180a6 0x92e20c8b568033 0x199c3f384550ade)) (q (w 0x9642f788d10c7e 0xd740c2837b197a 0x14c0c9809d190a 0x78459c81e103ba) (w 0x764029835d1bde 0x260c1c787fa830b 0x24c3ad4193861a 0x3dc5fb841683b3)))) (q (q (q (w 0x7640498b5883bb 0xec0d9816883c3 0x3441198609018a 0x15340178b870706) (w 0x52c11a876b0ab2 0xdec3b0837706fa 0x171c19d803106da 0x1b6c09388e315be)) (q (w 0x61403281e106be 0x256c3b187570dfa 0x1a3404e876f0072 0x76402980930e62) (w 0xee1c7810c8063 0xb4404980310325 0x27b2018c09d00a6 0x2bfc22740c58986))) (q (q (w 0x164c6588367048a 0x31616880c5159a 0x34663e824b0c45 0x1a145e286eb0dd2) (w 0x64598880c82d3 0x64e597869a8033 0x5a40c984fb0031 0x5441ae8103082a)) (q (w 0x24c03280530072 0x321401881850906 0x1b0a00cc02f013a 0x2812068c6d101a2) (w 0x5462978aeb1506 0x13d420c8ce7100d 0x203413d815110de 0x3444a5873f1296)))))) (q (q (q (q (q (w 0x346168890310ba 0x344341894b0d35 0x346168890310ba 0x338c0618c6319cd) (w 0x249c12b82150562 0x189c31083870be2 0x3444de8ccf0ffe 0x19402982d10072)) (q (w 0x27464280310126 0x3460388019005e 0x91402384c30af1 0x34452c8a7503ba) (w 0x14c16880710032 0x15345c3401980ca 0x660c280650032 0x1a6a068cdf10d15))) (q (q (w 0xac452c80c317be 0x339c6408419048a 0x2e1c038802f01a2 0xd7c045869d0a9a) (w 0xb4401c8c850032 0x24c04e806500a6 0x151200cc031030a 0x240c2698ce710fa)) (q (w 0x61400c855905a2 0x2c0c61e825681a3 0x20320a8c5cd0be2 0xf241c3869b07a6) (w 0x240cb4169878e 0x5a419b869f0692 0x15e428181510c4e 0x31a45ca8245086e)))) (q (q (q (w 0x240c01c8173071e 0x24c0a2835f0062 0x640c28559005e 0x3446718215013a) (w 0x351c168805300ca 0x24c2ac80d119c6 0x614032805305a2 0x66029835d18fe)) (q (w 0xc634e808b199d 0x20640d388831329 0x260c029803a81a3 0x64186809d0126) (w 0x314262401985a2 0x12646a6803b89a6 0x6945c381990422 0x24c1ae857f11b2))) (q (q (w 0xc340a0814d18d2 0x14c16880650caa 0xcfc704409d8032 0x31624d831d1ad2) (w 0x23ac0f18b3d0179 0x140c24d831d018a 0xaac2e18243191a 0x1c42b2803b19c6)) (q (w 0x24c181820d170e 0x31a42bf88d91206 0xc3404e8141029a 0x14c16880650caa) (w 0x534479403b8032 0x19432a830d0076 0x2d1201dc01905a2 0x19546348beb1146))))) (q (q (q (q (w 0x6402982d100ca 0x134c26080fe813b 0x19044da8491013a 0x14c01d863708e2) (w 0x2cc1da80bc8077 0x382c0238003089e 0x90c2bc8c8109ba 0x2e5403882450446)) (q (w 0x243c46d820d091a 0x5340a0803b1602 0x236432a8c69061a 0x240c02980650032) (w 0x662bf809305a2 0x27fc6ac8bb10571 0x21c17d403b8126 0x14e2ac802e808f))) (q (q (w 0x1042032c4811ad9 0x26ac4994071886e 0x24c0bb81711b7a 0x2ab4091409d8606) (w 0x3fe21b88ce818b 0x25406d892f1b45 0x11e0238d3a82a3 0xf341f08b290071)) (q (w 0x61628d802e82d3 0x1b420c9cb050b21 0xe342854199818e 0x6ce42c85f8834b) (w 0x1c740ecc4e91049 0x8141658cf71b42 0xdf469541dd8402 0x296470941e19b42)))) (q (q (q (w 0xc340f08289047e 0x776102820103ba 0x194a0f1c551005d 0x1ec460642059372) (w 0x8461108c0c841b 0x212449b84930a19 0x7940fb84ed0b42 0x33343f382b303be)) (q (w 0x2dbc3f3820d01d6 0x842106c1c301d6 0x1b42108c7e7105e 0xdec164881d0292) (w 0x171405c85ff05fa 0x214447a81250d56 0x21241fd8c810f4e 0x2e345ee824309da))) (q (q (w 0x1564108876f135e 0x9c10a81c30fce 0x7c402680eb0dee 0xa9c0378d0b0c52) (w 0x83401e80c30f9e 0x8465b287a680df 0x1b9c56e858717a2 0x1f3c41786f7009e)) (q (w 0xadc106803d0186 0xf60e1806f055e 0xf411ac04d1539 0x824108403d841a) (w 0x1f3c01e86e715ba 0x1bc15782b70186 0x83411a86f70386 0xba037c5a1007b))))))) (q (q (q (q (q (q (w 0x2d7c1ae420d8ab6 0x8d6255835c8423 0xf12125cd37078d 0x8240d24289879a) (w 0xa3e2b0819a834b 0xa5e06d82bf053d 0x8141b480ed06b1 0x32044da883d1896)) (q (w 0x81c4bf8065044a 0x2f9c68582af0ca6 0x70c41187bf056e 0x81430282fc840b) (w 0xd7471084f3106a 0x982102c4f709f6 0xaae71082bf19d2 0x22604483d103ad))) (q (q (w 0x9fa15cc20319b1 0x248c01742d186f6 0x280463d886e85f7 0xd266ea886e866f) (w 0xba1b3c55d005d 0x150c0174225844a 0xdb6235802e86d3 0x11c21bbc50f0a9d)) (q (w 0x1484017438d8a1e 0xf66295802e871f 0xba1f0c525005d 0x143c11743f58a4e) (w 0xfde2a0802e845f 0xba1cdc50f0735 0x143c2b244158a52 0x8b6287822c885b)))) (q (q (q (w 0x259a115c22b005d 0x143c4f944578a1e 0x11b628789b488d7 0x93a238caab005d) (w 0x143c3a8424f8a1e 0x122e28787488903 0x2bca246c50f162d 0x143c5cd44918a1e)) (q (w 0xe76287839c892b 0x33ba260c50f1865 0x143c67e44cb8a1e 0x1386287883289a3) (w 0x2faa271cc3b005d 0x143c59344e98a1e 0x14362878d1489eb 0x380228dc50f135d))) (q (q (w 0x143c2c6451f8a1e 0xb8e28782e28a43 0xf9a292c50f1c11 0x143c1a943e78a1e) (w 0x10f6287843c86a7 0x2d72293c50f1401 0x8a401745298a1e 0xebe28783ae8453)) (q (w 0x2f72295c50f0a59 0x143c2a2452d8a1e 0x15062878b8c8a7f 0x1d721a6c50f0699) (w 0x143c58745438a1e 0xfbe28783ee8a8b 0x105a2a5c50f1511 0x143c63744178a1e))))) (q (q (q (q (w 0x1546687802e8a9f 0x33b22acc50f1701 0x3434017455b8a1e 0x6f628781bc8abb) (w 0xba018c50f0061 0x143c19b402f8326 0xcde44387888327 0x3402287c04d1a69)) (q (w 0x312404c4565827a 0x3dc001855f08de 0x2b9438e45719856 0x2b740b181650412) (w 0xce40e180ef01e6 0x317423685508aef 0x276c23d8cf70666 0x70c2bb8b6f0672))) (q (q (w 0x2de42af8d868667 0x2c04199871d0412 0x24c2b881c30aee 0x337c2a6809888f7) (w 0x15e623d8209196e 0x128c14681b91541 0x128e1048cb70126 0x161e38f82851479)) (q (w 0x266c251897b0529 0x5042bc891f12d6 0x128e1048093034a 0x23ca2bcc0531c41) (w 0x2e7c39c45898946 0x16246ac81450096 0x52251c4a30ae2 0x3cc1dd847b09e6)))) (q (q (q (w 0x11ee25180ef0ae2 0x54251c4f30775 0x59407b8c490b13 0x1636079857101de) (w 0x15422dcc5710945 0x540e183390a8a 0x94c2c685710b72 0x31844e48b928ae3)) (q (w 0x4442af846d1c42 0x11bc62443938726 0x2e2c5cf847b0726 0x28242b8858d056a) (w 0xe4c0e18a088727 0x9dc2584393841a 0xe4c2b1804288df 0x246c02586588727))) (q (q (w 0x2b62c68393015a 0x2bda1c9ca7f0cc9 0x11ee001804b038a 0x347a06fc0df1231) (w 0x253c258c5ff11a2 0x165426e82508ae3 0x20320bdc17b0b2e 0x336a128c7ff079e)) (q (w 0x53402344dd84d6 0x291c1c38a9a8b1b 0x11162228b1a8b2b 0x8f2245ca3b0915) (w 0x160a2dcc1450286 0x10c629889b10862 0x4922e7c13f193d 0x91c14845fb81b2)))))) (q (q (q (q (q (w 0x184601584588523 0x154c3af8d071661 0xe1401c86110872 0x1d643b2842f0d1a) (w 0xd2e1a586db043e 0xd2c27b80530ecd 0x52422d43858eb6 0x1c7c210885e88b7)) (q (w 0x19563a58c568c6f 0x1966586837b0951 0x19643cd861f0a69 0x83401c8c870a6b) (w 0x82c0ef85930a5e 0x106426f82530a12 0x78c26f8acb086e 0x196600984f08417))) (q (q (w 0x13c6009855309e1 0x5e42788bb90875 0x272404c443b89be 0x165c53081db08da) (w 0x10ee105843b09be 0x10ec278cda50995 0x19646aa420b8416 0x137c0bc8ceb073e)) (q (w 0xe7c17484ca873f 0x132e60887448877 0x132e265843b00a5 0xbec27c84410f3d) (w 0x36b41ae82fb1bce 0x5dc2658ce90406 0x14bc1cf817902e2 0x137c174843b0b26)))) (q (q (q (w 0x15cc2d0409d813a 0xaf409842e98ce2 0x1e843c380d30cf6 0xd72098c8070d96) (w 0x80c51742fb971e 0x5c40dc8a7a873f 0x34bc5f3835c8877 0x1e143df8c1305b2)) (q (w 0x318421d82668883 0x110427c835d0406 0xbea133c46d04a6 0x27ba17dc4df09f2) (w 0x1e7c15e84419346 0x27417d8e1d0d92 0x99e133820b1b86 0x2032149c2930f31))) (q (q (w 0x19ac2b642fb81a6 0x12a43f387950997 0x99c20484f08cb3 0x102613b84ca84cf) (w 0xbee20482fb0da1 0x6d2265cda509c5 0xa6432c8dd70a6a 0x80c282849d06ba)) (q (w 0xe435884191b86 0x113c13384e3041a 0x165c10585930772 0x27426f8cd703be) (w 0xbec14941b584a6 0x370c282849d036a 0x274105826709c6 0x6d626f8cd703be))))) (q (q (q (q (w 0x1e340ef8ab50811 0xbee26f8d510b2e 0x1e1c204839f1569 0x1024421439f8f1a) (w 0x2f9c282849d145e 0x164c1dc844f0652 0x82c26f839f05b2 0xe7e0da82fb013a)) (q (w 0x113c1fb8da51901 0x82c17d839f0d62 0xbee0da8267013a 0xee422786b11519) (w 0xb642cb8be70b26 0x137c17d87930ee6 0x6d46e1809d0416 0x6d613384df0996))) (q (q (w 0x6d42978da5152d 0x2b2c1338053021e 0x27dc08741b589be 0xc8c32a42fb9156) (w 0x6d415b85970416 0x165c0bc82fb09be 0x5e626f81b5056e 0x1ac46e18a2f1325)) (q (w 0xee422785090406 0x165c10581790b26 0x6d415b84e3013a 0x210a17dc26709be) (w 0xe44ae8a2f161a 0xbec20c8253041a 0x113c35885090406 0x138c29783b902f2)))) (q (q (q (w 0x6d415b85970b26 0x137c105809d04ce 0x95c6b58254813b 0x6d63e38be882f3) (w 0x99e1c3892b1651 0x1d5217dc58f13c5 0x1d64454814d1b16 0x83408e835f0eca)) (q (w 0x1d843a983850d6a 0x904116439f86f6 0x311c38e85888773 0x1c2c3d5803687ef) (w 0x113e06884ed0fae 0x113a265c5310e4d 0x31f2227c039177e 0x13ec3eb87e70a4e))) (q (q (w 0xe46558d7f09bf 0x13c6477835c89c7 0x1d843bf808b1a3d 0x195645a8d328a6b) (w 0x2a8a01bc3cf006d 0x19961e78663883e 0x2fc2341c0f30929 0x140048007032a)) (q (w 0x25c0478a668d13 0x189432e83c91b46 0x17e42fb835106e6 0x86c1c382a3080a) (w 0x1e245bd86cc86a3 0x205c1e785a0880b 0x1340ca81fe8bef 0xc413a85ca8d17)))))))) (q (q (q (q (q (q (q (w 0xc601c879b0ec2 0x23ca2e5cc890fb1 0xc434e469f94ba 0x257c22788168063) (w 0x1aa6445881c889f 0x3bc5c581f315b5 0x1ac416a8cae8d63 0x33ea361c6830b12)) (q (w 0x57c23f80ef16de 0x1b0c0e18339126e 0x1a0c0c781950932 0x2c8c4e446c38ac2) (w 0xbec49b46cf8426 0xe1c62846f59712 0x1bf62ff86810a32 0x2dac482827705f2))) (q (q (w 0x3244198824e8e23 0x1c4479433186b2 0x119438884bf0662 0x1cc36782070dea) (w 0x2e2c5af82b7042a 0xf40e1868301de 0x5944fc8c48807b 0x2204345803d02c6)) (q (w 0x1a0c48b81c30672 0x1b0c2b080430aa6 0x1cd41038cae807b 0xac411185888663) (w 0x3bc2c446cf85aa 0x1c4652f87348deb 0x1c446954725904a 0x1b3c392c72509e6)))) (q (q (q (w 0x1584341804d0dea 0xf416a83308e4f 0xdaa398c6c303fa 0x81e481850d040e) (w 0x1b3c2c980290e9d 0xe3409c82b1048a 0x5ec281833e8053 0x18ac20084190b2e)) (q (w 0xbfc38f85ff070e 0x1bd434c800904ee 0x6401480c301ee 0x1cc41038735071a) (w 0xf439381fd0d06 0xe436185530086 0xf42d080190ac2 0x642b080390aa6))) (q (q (w 0x504483402986ba 0xf648d80f31762 0x1bd45eb81dd11e5 0x3840498209007a) (w 0x9c2bb41dd826a 0x77609a813703ba 0x772103c6f50271 0x77601482090836)) (q (w 0x7f40ca865111e5 0x5041fb42458126 0x7f40ca838d048a 0x916049803d1396) (w 0x514058860b0b0d 0x81c12281a51996 0x7f44e5818f032a 0x24c01e802903ba))))) (q (q (q (q (w 0x35f44bd8bda83bb 0x32dc48f830f025a 0x153466f42078412 0x81e1048cb7040e) (w 0x81c0f08c5d0e69 0xc320f0c1dd0596 0x24c159852d025a 0xcce199838c848b)) (q (w 0x13040398c27089d 0x5140a0812d0562 0x7bc1858b1f061e 0x784199871d048a) (w 0xf40ee804d040e 0xf601484830126 0x34ac65b837d104d 0x162411187111a06))) (q (q (w 0x7dc0e186f50562 0x22ca096c04b009a 0x2fd448a8951117a 0xacc5c5806f03bb) (w 0x4b40f7804d0aa6 0x64a096c03d0052 0x8f4208803106f6 0x4fc09d8111190a)) (q (w 0xbd42ac806b0266 0xc65b782b50a8a 0x1bc01880ef03b9 0xf401485610aa6) (w 0x2612018c12d009a 0x1cd451e850b0a62 0x9dc17c860310ce 0x154c021806f0d32)))) (q (q (q (w 0xc40e181ef0ac2 0xf4014812d056e 0x32dc1568a5a8063 0x1ee19c871d00f6) (w 0x142c5b781d91b41 0x1bd203dc07b0dea 0x1ec53a82b31892 0x12c0268499092e)) (q (w 0x1ee0f881f3031e 0x28f430c84251769 0xa403d8030825b 0x3bc0af4031807a) (w 0x22045628a5b0d16 0x1ee3c986990386 0x1a2c5ce83390de9 0x64e07780f30552))) (q (q (w 0x1c7c13c860b075d 0x180447c89b1025a 0x2d7c2d08a3d05fa 0xadc169824100f6) (w 0x1a8203dc1930272 0x1384666836b157a 0xcc40fe41d997da 0x4ec0ec886b031e)) (q (w 0x4d403d82f500b6 0x1c7a03dc2b70326 0x144c10a838714b2 0x1a6425b83ad0a2a) (w 0x12a42d08a3d0a62 0x13cc25485a709e6 0x168451e85310d32 0xf342ba85f68327)))))) (q (q (q (q (q (w 0x14c4512856f0d4a 0x127c20c866b0b42 0x1a640c987691326 0x57a0c9c5a1147a) (w 0x220447d86b10d16 0xe20ecc1c30672 0x64e03d81d90326 0x6540ec86b10b11)) (q (w 0x205c2fb862283bb 0x4ec0a1895f0e3e 0x241c5d88a75010a 0x7740e0891b01e6) (w 0x15b20eec1d90072 0x239443383c91406 0x78617f85ff0c06 0x1c7a0f8c8450479))) (q (q (w 0x7841c08387184e 0x244a095c38d0256 0x4aa0f0c94709e6 0x4e409a81f1010a) (w 0x1a6429881e101c2 0x7fc0e085a1147a 0x64c0ec803903ba 0xa401e803100f6)) (q (w 0xf60a188f28053 0xd742b085530051 0x3c407a870280f7 0x24fc50887a88257) (w 0x2e9c27687dc8327 0x179a0ecc47f08fa 0x24dc1ae41dd9682 0x81e21c857a83e3)))) (q (q (q (w 0x90613b83cf0a01 0x3f607e8439119d 0x9e61e288e70ae5 0xab643080db1491) (w 0x64e0c9893f0ee5 0xbe63af82ad0ea5 0xaca198c13b1a01 0xcce0ec82cf16c6)) (q (w 0x2f6a145c28b1171 0x1d7a1d6c1d917c6 0x137c3b0877116fe 0x76445543c99956) (w 0x106e0ec845687ef 0x42227c1d914c5 0x764003401183b2 0x115e0ec8b18800f))) (q (q (w 0x112a1f2c1d907c9 0x764336444b83b2 0x11fe0ec8bd088fb 0x2f6a24fc1d917f9) (w 0x76467c44b783b2 0x73e0ec81ce8983 0x33226fc1d91a05 0x76450740cd83b2)) (q (w 0x14060ec8cf089c3 0xa321b5c1d906d5 0x76455f428d83b2 0x14fe0ec853e8a1b) (w 0x162a217c1d9085d 0x7646d6457783b2 0x72e0ec81ca8af7 0x8822c3c1d919f5))))) (q (q (q (q (w 0x7641f7422183b2 0x16260ec8a2687df 0xcf2143c1d9050d 0x7644bf433d83b2) (w 0x13560ec84d48b17 0x110a30cc1d91985 0x764454444383b2 0x19b60ec8bae8cd7)) (q (w 0x862341c1d911e1 0x7642ad421983b2 0x1a860ec88f68ab7 0x1da0dec1d90379) (w 0x764344407783b2 0x1a260458b6c83b3 0x28ac1888c67096d 0x1b0e09e889f0d63))) (q (q (w 0x2a9a367cd5b0cfd 0x27742f346f58c3e 0xd8402a80b68e23 0x2f8c5c181b480ab) (w 0xc6c5b941b5828e 0x13cc3d547278632 0x1cfe2af80188e63 0x192a3a2c49d0731)) (q (w 0x2e0c1d6464b8342 0x1eba1d6c2090a92 0xc5448e85498abe 0xc6c4ea47498632) (w 0x10645a3431b8632 0x19ac2ba86bb0f66 0xc641898143085e 0xf3c2a987cc8d77)))) (q (q (q (w 0x22c34986bb0f6e 0xc541e18a1f079a 0x18943a486e10632 0x14c18d865f0c62) (w 0x1114248431b8a92 0x1c9c3e884d308ae 0xf341e186210cb6 0x1f3418c8313062a)) (q (w 0x30d431344458f5e 0x1f3418c83150786 0x643c887af0aa6 0xc6e18d87750abe) (w 0x1a4c3db81430379 0xc6c18983d3079e 0x157c3d785530f9a 0x1f043a486e100a6))) (q (q (w 0xffc3d941bd8e62 0x15d40a184190cd6 0x18c41e183cf0f6e 0x132c32f86930c4a) (w 0x11140de87d10e4e 0x154c2af87cd0f5e 0xc641898317062a 0x1b8402987310f82)) (q (w 0x13dc3d541bd8e92 0x6f60de87bd0627 0xc5621b84150821 0x6f43e2837d0f55) (w 0x10dc5888458837b 0x6f42b08756862f 0x13aa0dec3130f7a 0x3e40af4313857a))))))) (q (q (q (q (w 0x6444fa833916fa 0xc6e505839a8633 0x2792131c263055d 0x21ac0ce437d8816) (w 0x170c117419d9102 0x305c5b7836a8787 0x137a1ffc1c310d6 0x5c4602441583b6)) (q (w 0x2cec5e58e20888b 0x13ae3a58aec8923 0x135a2a4c8150fe5 0x13ac26a44d7818e) (w 0x10dc548881889ab 0x6fc28d45c38832 0x154c42442d785ae 0x86c37989df0d27))) (q (q (w 0x229447946bb8f12 0x1b8606186bb0d4e 0x1b844258a4b0de1 0x1e2410d86cd0de6) (w 0x30c07880f901ce 0x2a642f3898e8dc3 0x17e42f985ab0bfe 0x1b843d183370626)) (q (w 0x1b3407886f30186 0x1e2410d848301ce 0x38842b0876b01f2 0x2a42073ce2100a6) (w 0x224353433790e2 0x2ef2044c8190fee 0x1bcc6a0884b00e2 0x1f8c3c486cd007a)))) (q (q (q (w 0x212c5ba87a28dc3 0x4ec52881470de6 0x1e2407380b90dc2 0x195c36646e18ed6) (w 0x19c10a86e08de3 0x140058013172e 0x15e4116823f00e6 0x12b2116c7f7025e)) (q (w 0x38842a9884906e2 0x1a9c3fb87e30f12 0x4bc11685790ed6 0x8fe2af8e20845b) (w 0x1bc4379422d845a 0x2c61f8c26895b 0x11b2370c0e700e6 0x1b8446d84c718ba))) (w 0x15e40608da109ce 0x2c6138a210446 0x273c0e700e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035928528602734689),(3,98967590600839),(6,1058465771280498856),(8,98967590600851),(10,1053922586415644778),(12,139102583791803),(14,931005870987166365753912754266),(19,1058448728514551943),(20,41210753635845696407498759588218298414),(21,14564114486),(23,9335115480016474161266),(24,4685766513304089212805740812460078),(25,9150621011629736468569),(27,20106906165920360379722851520185122850),(28,14362787926),(29,68009973429076835031007384),(30,131952201162905),(33,100067303481398),(34,121510666264731),(35,83566574952471),(41,1892466),(42,3122240456195116081670165679162816794684637190),(45,1013412731167154318),(46,846853145309220565352855535686),(47,247616118444883903609112182790),(50,134702188298408),(52,292764214429425686),(55,1116995523670302840),(56,1139534415481421978),(59,1013422079365095577),(60,126034796605192810220724249),(61,69823362131476081516896302),(62,2213875024314985824278),(68,72543814282076663019331615),(70,117570471175457090184601610),(73,1581239),(76,1917158),(78,139104395567159),(86,118210050777247),(93,68010047157498637863559318),(95,1013428676367556761),(96,1058452027854921882),(98,477898052143236709364611104790),(102,76473708761179823499968706),(104,39881383673095563170576202846341627991),(111,788217356501565579),(113,986376289995956359),(115,1080984317495238768),(117,16644882552),(126,8302021228702559617179),(127,139103322202307),(128,123707273248822),(130,1085491218274975904),(131,8892199941622327533721),(132,72846525437937515333279914),(133,396364601266266137),(134,74962256122560483270328472),(135,139103657795805),(137,66801121378429599340478610),(139,66498447071048940483936394),(143,13909362977973501091862),(148,3394610782210705539094),(149,8080511661237051899962),(150,1135035759427559515),(151,1966263),(152,4746623647146921537925904060579895),(168,34760233285634434651316255),(169,626470506330044370373699977404),(172,262473513392659557448776220682),(173,11289920815357093109778),(174,194620672491619),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(180,846826250805483333048840445974),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(186,1139534413736353945),(188,767611684168065468537604784168),(189,76473450412170705508991157),(190,107214464712872),(192,299616552599018869327990562838),(194,16443531378),(195,1035945574924869696),(196,10847144907794660253702),(197,1117019163707097185),(201,1135012671697158205),(203,819750800968704134),(204,9150287688076464742427),(205,15436611648),(206,71032878246906568029356166),(209,37783396492990289057341500),(210,1085473625619161248),(211,8855256894083166822423),(212,15436562490),(217,173178920296479),(218,7121231429258632699934),(219,777516413555760094553181634604),(221,1085463729074856075),(222,67),(228,9335137998015013798062),(229,76473745654670719161221198),(230,1053937981860438154),(231,1121520015293808797),(232,1053944579064422538),(235,396364601266266134),(236,72846303838287613058605191),(238,36573585126071831024336951),(240,1135035759427330109),(241,2039922),(248,1062978719843835950),(250,9298023790046486437952),(258,1927667096901771329),(259,1013430326775996573),(261,1139543211574140983),(262,1761394),(264,1058448728715903022),(267,9335137998015014060236),(268,1121520016971808928),(270,41210611658976957585359223545498353693),(271,15436529718),(272,72844680538322124993282214),(274,102816485367922),(276,842273747041992818),(277,102816350888050),(278,8855423545965573988464),(279,819754100241612915),(280,56221839838157080735432850),(282,136905372278830),(285,1819518574713471015),(286,1116998272919207993),(287,1966295),(288,4464621025927757307959),(290,58337607614444171949105267),(293,3247018808627060531222),(295,9335169523761758765171),(296,9150593986729276547159),(302,126453636219014),(303,869290946961080477),(304,16913318012),(305,56524034390564292112203926),(306,842273747041992855),(307,34760011924706101771321366),(311,1117025214175879373),(312,123617129618052973334986786),(316,36573843362474465589395478),(319,15436873824),(321,1414234198319259698),(322,596757829361011390874142089307),(323,869296444452053127),(324,1540350375411466262),(325,1085473624411078809),(326,9187347845152077373612),(327,12886401088),(328,9150449855604658192552),(329,8043645193032022056987),(331,94905288935630121780789279),(336,4464548962835624288287),(341,8671005639319170293819),(342,3357676757270472679446),(348,1085496714558021798),(349,1072109273214080734491128037431),(352,76473229073770815925444802),(353,8276139231400080858977336694308914),(360,15436873807),(363,71031291804397131225342067),(368,8486484127351483146333),(369,9335169523210190692467),(370,76473708544979550105477272),(372,15939103901042480971832),(373,8301904116418267545624),(375,15436283928),(376,1085468127255675049),(379,2398346976348290105366),(380,539798078894022058797917528086),(381,76473302833720013427794067),(385,139104932995265),(386,8633913992795529773222),(388,76171182131329593450250374),(393,11584848044704326213661),(394,9335065931621728469106),(395,9335137998014946959561),(396,71032730817071915745009831),(397,1013427578063700083),(402,1805998431794724930),(408,788217356501590155),(409,869297542957056153),(410,15436316700),(411,1292599620019126359),(412,129205704024239),(414,72846451646454874437771458),(415,8560329705973458714759),(416,69521130735115920240394375),(417,7084369463005371957271),(420,623968932371431165813678784568),(421,1013409982253522998),(422,76473708761182572816007283),(423,9150301219222755262584),(424,1282437145588588169503867508872468180469301274),(425,626472622171607639805522198643),(426,9335110967619747274927),(428,119860459298954),(429,128656552321162),(430,1425454),(431,963870386419859479),(433,50478224155869445255217178),(435,1499250),(436,139104664068210),(437,810744151738220686),(438,129208120270962),(439,414381198799003674),(443,1117027411990839411),(446,9335115471219240378523),(447,9150666047630171045977),(450,123707273224246),(453,129206173704365),(454,15705333875),(455,134705409581170),(456,1085496717980950733),(457,37782326473739374294351901),(458,76170997623352613364146330),(460,37783396443450692887576605),(461,963886882650996851),(462,121510196109427),(463,542273958972736937284570701847),(464,9335137971074227364009),(465,930978063257944152151251673116),(468,139103657795800),(470,1085473624813707417),(471,70730241085215083955568755),(475,76473708761182572614697112),(476,851282596369686643),(477,80273610948686),(479,48060594305462168882036760),(480,436943330768375441550184389349291197915186),(481,9335043393282626437235),(484,41875712459469586383053874963440918575),(492,124808731189362),(493,684613669787197518),(494,9335137998013403193519),(496,15235440754),(498,1121515617918664857),(499,8670987648570161209459),(501,12765664863547799822362),(502,139104396075177),(503,76473229073769164979773555),(505,14315123814493904920642),(506,15235178610),(507,1139534415615557826),(509,1085473625216540847),(511,1058448728514576526),(513,94907539740198321588387890),(514,594267439663483219696270639186),(516,4464634540573453680695),(522,103915929821352),(523,8080637785666051260531),(525,626472621913249611393849704563),(529,36574249060222102396944409),(534,1117019165787865203),(535,123708078530713),(536,517249969361716922252418954640480748929052),(537,8670987639222433071242),(538,14362820694),(541,8486344547104082747565),(542,9335169526510470668403),(544,4243043903918284660762),(545,1013419880341561501),(546,8671005642625155195053),(549,1139532215182966941),(551,1013429226861772953),(555,9335137998014409965762),(557,1013430876867109017),(563,9335174030106943537182),(564,1058442130840871051),(565,1103499570611110003),(566,15436898419),(567,37783396492987538466070557),(568,1139540463198052466),(573,8671005642625087955083),(574,98968060395688),(575,869293696008708231),(576,70730278001254219290083443),(581,8117553800061971415155),(582,8670983144970533838963),(584,15436488873),(586,6899902034917157068915),(591,1058465771481809034),(592,1621357445551800360),(593,80273610948715),(596,1116998272918601785),(597,136905372328105),(598,594258977182804472331392925718),(599,238052656554043),(600,11843327641718031310870),(601,1117024664621220008),(603,810744701695393960),(604,126035128903319903525101618),(605,1032479775976032704315389599826),(606,209465354231867),(608,842273747646120104),(613,37783396492984790827851801),(616,9298239943588489093232),(618,1139543212648317146),(619,26599578120807475541418006),(620,1085496716437094571),(622,1085473624812920889),(623,98967590625448),(624,1013431426891710658),(625,623996741244392052081371799599),(626,824246703410618515),(627,623994323429551738128857981040),(628,9335169523759611019379),(629,9335137998015014060213),(632,1139516820207960110),(634,626472622134709627167352127603),(638,14905473672996545216558),(640,8302030247998388715677),(643,8892199939422901493913),(646,8080516178031825715357),(647,65894390138245979537924231),(653,6936818044912748806259),(654,1139543212648046767),(655,7626810007715084128178995918143544),(656,76473708689116180537311347),(657,1062978719373934731),(658,5132063720829219372387287820574835),(659,1135043453391888462),(660,9335169526510873321587),(661,626468390340871114055342456947),(662,6936818046562150465651),(665,13872496542212319518776),(666,6288101630491383426676629151612953),(667,1013416031648391321),(670,10478313633852252463130),(671,76473450479738445626884211),(672,1103481976277581939),(673,71031291804385585078034547),(674,6899902032168378056819),(676,8486511197880870289497),(677,9334894774494520754291),(678,132506654875817),(679,76473708761182570936647795),(680,581890458266250536891381235826),(684,950359589014364275),(685,626472622171607635959312040051),(686,12885835840),(690,869290946021531787),(696,97024930938033243708383254),(698,1013430876934234265),(699,869298094256513184),(700,1966194),(701,98967926169768),(707,98967590600871),(708,9335065931624144797890),(709,1085466478256726191),(710,8301904116411758010391),(714,36574249204354882658844697),(717,14351864145614343323654),(718,1013430876934512799),(719,14499438098204019736582),(720,16644915320),(721,14942159955973048975366),(722,15089733908562725388294),(723,4612208495362153349176),(724,3449143),(725,3514655),(726,3547451),(727,1860050425496748082),(728,14499591230488700059682),(730,3219733),(732,9150598470542459920441),(734,3449113),(735,3547417),(736,3416349),(737,871586261070430910127161606231),(738,3383583),(741,1008923974476439630),(742,3547423),(743,123709756268701),(744,16107618358),(745,139102986379445),(746,3186983),(747,990912324880752787),(748,16108044518),(751,1139547611097555175),(753,3383599),(754,3186995),(755,1441218405574606903),(756,20871389240),(758,252231819058208790),(760,3547447),(761,3383611),(762,3416379),(763,1117021365481447511),(765,157236269932555),(766,711649014735487006),(771,3547457),(772,1824012830304206914),(773,1053962721878532243),(774,1139543212648317130),(775,1035908187906162790),(776,123709823565878),(777,1837523629186318402),(778,1080944184179867760),(779,9335151511563212128460),(780,7121294495597542572193),(781,3187027),(782,702641815480746012),(783,9150593972441799458873),(785,34760196396652087829258262),(786,3514711),(788,1116972981198831736),(789,3383643),(790,132504104607790),(792,3514715),(793,4612167953620597465117),(794,35738154688534),(795,1053962170041901149),(799,3514721),(800,2040035),(802,1859767),(805,4132543606549993807878),(807,8855279415932480438384),(808,557137702331033461370897154182),(809,1058449279075868826),(810,2535600816705977789725482202652727),(811,4611951758295274070038),(812,74960485185550224135405628),(813,3416435),(814,3449203),(817,37783175050993312446734415),(818,37783396492990288990232655),(821,1013430325702033561),(822,76170997641370311213834382),(825,708177872841491411419981119575),(826,15100805213),(828,5111781296717240300404234865836184),(829,1441187618846343197),(832,3383667),(833,869298094189404320),(835,16108044367),(836,11437526309087280939033),(837,1040427732599824519),(841,131956898463856),(844,15705047104),(847,136904701640880),(848,1139534415212855456),(852,9298276029017134923869),(856,70729281728434558066852000),(857,824246153520562329),(861,4868350289395431048617426036146201),(864,9150449853955188408377),(865,596757828217281727059444621469),(867,810742502202245148),(871,209463072481311),(875,9298167939323516395550),(876,139103321718941),(883,10604404879),(886,10603585566),(890,51512615428902368443526764086327394335),(893,3394610782212584628246),(894,97025152443077319117692978),(895,819735405792378934),(897,837749804301860922),(899,864771402066083904),(900,252231819058208793),(902,8265123215508995563547),(903,9150404801458388541468),(904,4464503914743447609375),(906,981864992377716826),(908,1008886590141939808),(910,9298240006267967332527),(911,15705260122),(912,126456051654710),(914,1053969318478733484),(917,12987642871347533324375),(919,16912449583),(921,1135039612953878729),(922,1966314),(923,554655172828305338993608933524),(924,131951194357894),(925,12618117929806504124441),(926,8855419042361449373723),(927,139103724642491),(928,9150422813659485626426),(929,9335137998014946812064),(930,70424541223559463946354717),(931,65893393987035604224016527),(934,72846451641939178571522217),(957,9150593984536695742522),(961,837768498281513018),(971,846816881224440323224990384150),(974,11806479223652350386231),(984,1085494515534741673),(989,1540279456911450134),(995,869290946692645017),(1008,1022423230030520473),(1014,16643981359),(1015,12654984380961251581974),(1016,284752808613717738307371589657),(1022,37783174906860530037088278),(1025,1441288232415461441),(1033,1008905284121591904),(1035,15705309280),(1051,114852565094406981922807837),(1055,131957099724879),(1056,121510666264714),(1065,1085473625686343726),(1066,16108011694),(1067,4612095881731566403615),(1071,15704752156),(1073,29058670648),(1074,35737886253078),(1075,3449209),(1076,3088705),(1077,1058448728514699406),(1078,8892199937223676985390),(1079,4464634536726975152184),(1081,3088695),(1084,544999332492353592),(1085,15101296729),(1086,15839617219),(1087,1544801200426909752),(1088,1058448728514674830),(1089,8855419025868775497821),(1090,10551947485560669921311),(1091,8855301932278463569979),(1092,66195846802871445708161179),(1094,157236270161951),(1096,11437526296992653131814),(1097,1441220604597854264),(1098,235848935399449),(1099,139104596893867),(1100,2629947),(1101,1445688469694595114),(1102,1013416029701980302),(1103,1085473624679514269),(1104,8154325639884241059904),(1105,139104396075240),(1106,1139534415481282713),(1107,391843957598208031),(1110,37783396492990289057349692),(1111,963850593868234838),(1112,544983388030165023),(1115,1589839392301080632),(1118,4612231017210325770269),(1119,76473708761182573486997692),(1120,3579082731499056414746),(1122,2580767),(1123,37783211917454912755327005),(1124,1134987379708313724),(1126,139103322202272),(1127,14765744323),(1128,3383607),(1130,136905037275306),(1131,391848905400434713),(1133,1966254),(1134,1139531664017686696),(1135,3449175),(1136,1292580927314640918),(1138,3383639),(1140,3209985700644520189978),(1142,12483747926),(1145,1966304),(1146,292764215704543257),(1148,3416445),(1149,1058449279075737739),(1151,1747451636638908482),(1152,16107421726),(1154,16107700288),(1156,720663361889706131),(1157,842261101920067731),(1160,436899747295928380),(1161,1134992873239355453),(1167,1085473625686343855),(1168,13651113095329869389874),(1170,986406526632845459),(1171,3416411),(1172,284754017687192385712879280150),(1174,2066283061724846440470),(1176,9335137998015349260457),(1178,8855446079355061403737),(1180,1035914781552861214),(1181,15436333086),(1182,15704768542),(1183,1135009371148263485),(1184,856730677555863145197710762062),(1186,37783396492986989851140125),(1188,12885426223),(1189,34760196392146838866862102),(1191,15704997946),(1193,8486340030308973068315),(1194,66196141802114400809312278),(1195,15436824666),(1197,9150404799260976144438),(1199,1135030266030686301),(1200,129206173802669),(1201,16174678121),(1202,226507516026935),(1204,940939013525403965817992208413),(1206,986375740105891990),(1208,4612208486566060326968),(1209,2332704912893443004169322554933273),(1210,9298010295746184970396),(1211,76169411027718040785748122),(1212,7651246166),(1213,102816753819802),(1214,37783396497499936803749944),(1216,8633918497494601515146),(1217,74960522106096258303393944),(1219,13872496542762679066649),(1220,9298275992726473170974),(1221,9150666052577034363022),(1222,788217356300263559),(1223,8053899350),(1224,136355147202680),(1225,9150639008432972570679),(1227,828762947891413043),(1228,1139543211708489904),(1229,132506721984687),(1231,13651153631026661179442),(1232,4464580488031405129753),(1234,8633913992245169733770),(1235,175930249584699),(1236,1116976274834137143),(1238,76171218835662161023672476),(1240,14020088512500852293692),(1241,8053768270),(1243,309521584070553912365539541018),(1244,129207784136843),(1245,12987070844371909402653),(1246,74961665682618988334882871),(1247,7158178969948368552070),(1248,129207784038539),(1249,175929981149239),(1250,1966177),(1252,1139543212648317098),(1254,5131994359914411246737367526473750),(1255,1139544862318485724),(1256,7084369466306188484638),(1257,1116999922856960055),(1259,8855419025868774957083),(1260,139104396075113),(1261,873804443132747949),(1264,35737886253082),(1265,990912328639144083),(1266,139104060407989),(1268,12618117929805699014681),(1269,12618009843414642122777),(1271,11585073225236054728730),(1272,16913399932),(1274,1058470171944280203),(1277,15705309263),(1278,14698438810),(1279,1013416029702013078),(1283,123709823819987),(1286,131954280882240),(1290,131954281717937),(1291,1117025214578606280),(1293,7084401006900703273116),(1297,13872496542762007986201),(1298,113643639274792352479641625),(1301,106115020226720),(1302,711611626440556566),(1303,1425515),(1304,9150598488137598763160),(1305,710652543034858720026270597176),(1307,66195846811884692344004763),(1310,16913350780),(1311,37783396492986988307603485),(1313,1013412731167121555),(1314,1139544861244612796),(1319,8043483010668542902303),(1321,1053963273782313164),(1323,4464634531777360658488),(1325,623992811276126011666770133146),(1327,132506654728361),(1330,1085463729074946190),(1332,134702725243050),(1333,1288061931101593622),(1335,8486340029207381065789),(1336,916151799441142539984130727986),(1339,396364601467592726),(1340,3247018808627060531226),(1341,8486322025807343861928),(1342,1139516820946149533),(1344,869297544769020057),(1347,563009333223759931),(1349,4612122915974116999197),(1351,132504104542368),(1352,1585333595798208599),(1354,8043618172539943247899),(1356,1288077325875011610),(1360,8597218666330316988586),(1362,1058466323049701515),(1363,11437373169657520209951),(1364,227052842377241),(1367,15100805209),(1368,9150598488137263218840),(1369,869297544366383261),(1370,132506990280809),(1371,1139535513248047272),(1372,136905372827879),(1373,87971601760395),(1374,554661820739554943554306932761),(1377,175926222970905),(1378,1058448728715944075),(1379,8892393559566422908984),(1380,981886983818403975),(1383,391848905467682847),(1385,12618009843415447429145),(1386,129207784521837),(1387,34758794281953104282992662),(1388,1121523865061097589),(1389,6936818032266620067982),(1390,7158129430352400441490),(1392,1058470170803470504),(1393,123709823377561),(1396,33853944816845430664478764),(1397,1022573837773095336522956595222),(1398,1139543212648267957),(1399,31133086873890274500886550),(1400,7626953570371634206016490371997718),(1402,1139543212648358115),(1404,111838699131638170830815282),(1405,4612208489316651565116),(1406,14905428604010761609222),(1409,157236001693727),(1411,869282149592932502),(1412,1139534415481282719),(1413,396364601467789343),(1414,4464634536726975143992),(1417,1966187),(1418,1585405617769291864),(1422,132504104575136),(1425,1139535512979595432),(1426,100067437764751),(1428,12618090910408166268950),(1429,1013412731167154326),(1430,37783396492985339442855992),(1432,4243161012903637934105),(1433,824246703410593939),(1434,554644894634359674985068822558),(1435,8892172917275381571719),(1437,1884207),(1439,1103488024195801248),(1441,990910675881295902),(1444,12214607926),(1445,15033876534),(1446,15704965174),(1447,1585335794821455960),(1448,1139541013624504350),(1449,309521584070549423609117614102),(1450,131953609793590),(1453,563003285641371677),(1456,14020088505352482938909),(1459,123615100291544634567647238),(1461,986403780672577695),(1463,102816485294234),(1464,819754099772031030),(1467,1058470171877130378),(1468,1085473624813813926),(1473,106115020071065),(1474,1013430876934512797),(1476,8670987648018593210537),(1477,103366643761299),(1480,292766965087682586),(1481,9298023808193931870364),(1483,873796744135131270),(1484,16107962464),(1486,7158124910807975280774),(1487,968376734960574611),(1488,1884334),(1489,111829918476942290041921591),(1490,11437499272096421175334),(1494,986404327542382734),(1496,963870386017198219),(1497,103371643899066700337438802),(1499,6973707030560253272199),(1501,16107651130),(1504,391848905736118303),(1505,12617969311018801094687),(1507,837756402579128347),(1508,8855274911783164182555),(1509,132503030800430),(1513,9150422813657874776121),(1514,788217906391597191),(1515,788217906391621767),(1516,986376289995923603),(1520,15033909306),(1524,810742502202261534),(1526,864790096045736000),(1527,842260551761551502),(1529,15033958464),(1531,986399381686542483),(1532,1058448729185902765),(1533,4243142982560129671199),(1535,102816753819818),(1536,101716571013289),(1537,981886983951990811),(1539,6862977020473640075402),(1540,8855274888140710928435),(1542,136355548954703),(1543,16644964472),(1544,139104395583661),(1546,1139539913509036205),(1548,8264857502583775559738),(1549,1013397337601654926),(1550,1139534415279677597),(1551,9150449851754554531870),(1552,1139543212648366256),(1553,69520060742900351029821599),(1554,968361891486474387),(1555,1053962723422060682),(1556,9150666030035837517881),(1559,15705309290),(1560,16913268860),(1563,15839289450),(1567,131957167448235),(1568,10201473048),(1572,8670987648018593210506),(1575,131951864963100),(1576,16107913306),(1577,9298172442926029996188),(1578,15704342625),(1580,1040428282691182727),(1581,96768768532615),(1583,74959009283906837427200087),(1586,28789956634),(1590,132503836164269),(1592,1117015863091470423),(1593,10603995166),(1594,1878051626175143962),(1595,8892389116445774422183),(1596,8670839005589510750347),(1597,1135026959375114318),(1598,36574286205931623916429337),(1599,1966127),(1600,1139544862318485692),(1602,1117015867252736089),(1603,16644833400),(1606,1139540460647653546),(1609,127004197142558),(1610,9335137998015013806255),(1611,15704719384),(1612,36574286124867380446683161),(1613,1013410532143874201),(1615,123709756276893),(1616,1062978719844090060),(1619,15839133743),(1620,10469777436),(1622,130305752514731),(1625,1917123),(1626,864776895597092923),(1628,132506654679086),(1629,8892384588107202551974),(1631,8043618185727237677083),(1632,37783396492990288788676637),(1634,9335137998015349252265),(1635,9298240006267967209642),(1638,1116991675178483832),(1640,74961296887361751136976946),(1641,8265006138415520120928),(1646,86871821639814),(1650,15033679902),(1652,139104396075184),(1653,1139543211641249949),(1659,124806650757288),(1663,97318255845422),(1664,788217906391654539),(1667,9150548930945954291766),(1668,15385107038258567241778),(1669,8670843516337842946223),(1672,475417337985142373782020735040),(1673,103367622207080622914215958),(1676,124826055505240290765250582),(1677,1013416031379914905),(1679,11437499272096421175318),(1680,8375664084311025746090),(1681,1139513522210095258),(1682,118210385412143),(1683,810742502202212376),(1684,74961665822243225328156759),(1685,98967590600782),(1686,8892199934474763706503),(1688,96768767647783),(1689,916113412467674390415538610231),(1692,968380033428332691),(1696,562982392370028573),(1701,136904298455193),(1702,1916975),(1705,86742604520875811462660118),(1707,981870485908709403),(1708,1013416029702013070),(1710,14942425704640249831490),(1711,206716307021912),(1712,173181470515259),(1715,8043744286519219970071),(1716,981871590655615111),(1725,132506923163821),(1727,12214255663),(1728,1085496717511073962),(1730,173179188764703),(1732,113643491624268673533354039),(1733,35738087579677),(1736,1116992768381034553),(1737,123709756547229),(1742,139103321694361),(1745,111829881506892948957519927),(1747,76473450286063868091728028),(1754,132504104665261),(1755,8670956114573656211590),(1757,1080944184179867695),(1759,9150422813660022513722),(1760,9335137998015349399721),(1762,1116976276981882958),(1763,1585403418477600860),(1764,9150566947541339070491),(1770,1134992874514653262),(1775,8043649714780571410522),(1776,34759975017706603835285526),(1777,16107626670),(1778,1499183),(1780,1058470170803527819),(1782,7969822201691778523286),(1789,1085497265521926305),(1791,7158160953350030549130),(1799,16108011744),(1800,11585046203638290464813),(1802,9150548933144977547322),(1803,8043618171438351753274),(1806,8486484144393913065499),(1807,7158178974346951868550),(1808,1966310),(1809,136355549855864),(1813,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1064366846f0d25 0x11b43d1884b0ed6 0x2e404486f28d27 0xb5c0888d210062) (w 0x1c742368693040e 0x236c0f383ff0ca6 0x88c4f180670af2 0x139c61387e3044e)) (q (w 0x2e5c039822d047e 0x4c07380050016 0x1cc0058c27187e 0x2122018c22d01ce) (w 0x163c0ee84c70c82 0x236c32981c3056e 0x1c400c88190f46 0x1dac4f184190062))) (q (q (w 0x1cc0058c27044e 0x8fc3fb822d01ce 0x1a1c27d82108063 0x226268884880cf) (w 0x44613a80870ff9 0x39c0eec0670fc5 0x52464f40318062 0xc4c0a687a2844f)) (q (w 0x171c21b85f508be 0x1b342568a6b1096 0xc43c482270de6 0x52c47a87a2844f) (w 0x8b63b5821b193e 0x8b45e486bb1c41 0x86c04a82270d4e 0xc43c4812f0ed6)))) (q (q (q (w 0x89e3fb86f30af2 0x8b6710855306fd 0x92e04a83710495 0x1fdc37987e3045a) (w 0x4bc3b54227844e 0x89e11f8227045b 0x1fda16bc03d0265 0x38840d383138abe)) (q (w 0x38842a9880286ff 0xdfc68f88d10bfe 0x1dac13a8579016a 0x19ea273c0310f12) (w 0xf45ec44b18962 0x1e8c11384e70d4e 0x24d43dd87f6807b 0x1f8c07389ff0abe))) (q (q (w 0xdfc68f85ef0c4a 0x1a9c13d80310f12 0x388401e85531092 0x4bc3b58579044e) (w 0x1fdc2e1851e89cf 0x139c03680a70822 0x17bc468863f0cce 0x1a9c1bf827b1a3e)) (q (w 0xc43c4857901ce 0x4bc2a988490ed6 0x2c1a018c2271c42 0x4bc01e80310136) (w 0xb5a018c0e7044e 0x2b8c40c403d8136 0x37401884191106 0x11945bb40e7807a))))) (q (q (q (q (w 0x6c4317865d0a32 0x1c8c1a883eb070e 0x6f410d87e31012 0x2c4c27b80530626) (w 0x30c0058e210e6a 0xc4002864f0f12 0x39c097876b007a 0x8fc3fb403d8fc6)) (q (w 0x212c224811681cf 0x1fdc2b384cb1462 0x73c42441178d4e 0x4c0998063022e) (w 0x4fc599876b0016 0xe1c4e2881901ba 0x15e43fb80311012 0x5545994063807a))) (q (q (w 0x101406880ef0126 0x1fdc1c38819126a 0x34601e80311012 0x118a08bc2750961) (w 0x17bc20c86250512 0x5561c38d1f12e6 0x5a420084190b39 0x27bc2fc86250c62)) (q (w 0x9ec1868849056e 0x1e8c0a2815504d6 0xe1c3b580d3022e 0x27fc03581dc822f) (w 0x4bc0d381170f12 0x1fdc03186cd01a2 0x202401e86a70af2 0x346442441558062)))) (q (q (q (w 0x215456185530bfe 0x119410a86fc82d3 0x1cd4624806705fe 0x5a413a800b0fc6) (w 0x45c3c481550f46 0x4bc3b581a70d9a 0x15e43fb806301a2 0xc4404803d0d4e)) (q (w 0x94c045811680cf 0x19c3278789045a 0x1fdc03186cd01a2 0x1a9c0188809000a) (w 0xf611f8579007a 0x1a9a031c04710c9 0x11c0a587a300d2 0x2024442878880cf))) (q (q (w 0x34632d8ba280d3 0x13441678c290add 0x1a407286d90232 0x189c47285cd0cce) (w 0x212422383871786 0xf8c1f8844f0fee 0xc44048013079a 0x4bc3b5803d0de6)) (q (w 0x1a60a480810af2 0x1b9c040c3ff06b9 0x45e01e883f09f6 0x1a60a4806908c1) (w 0x466230850108bd 0x45c3f141558026 0x1bec09487890186 0x4bc3b580470832)))))) (q (q (q (q (q (w 0xe1c01e86f300d2 0x20242bc81550fee 0xf3459841178062 0x5543fb811708c6) (w 0x1a9c2bc80311012 0x45e01e86f300d2 0x4bc3b5806900cd 0x19e01e86f3022e)) (q (w 0x1a63c4873d15ad 0x2ca408bc41910f5 0x171c493880907d6 0x275c09185c911be) (w 0xf4379803100ce 0x254073403181ce 0xc601e86f30062 0x168a033c579045a))) (q (q (w 0x6f42d240e7837a 0x5560de83248247 0x23fa0b4c1bd0c11 0x6f430941cf837a) (w 0x89e0de859a83bb 0x2d9a116c1bd0b3d 0x6f4574423f837a 0xb5e0de8d5c8513)) (q (w 0xfca046c1bd0119 0x6f42184313837a 0xde0de8036864b 0x2a5202ac1bd00a9) (w 0x2b428741bd823a 0xdfe049898286a3 0x19421f8c0ff0b11 0x30541ca43f38126)))) (q (q (q (w 0xffe63b82b8872b 0xa2202c7250131 0x24c33c4029815a 0x111e6c586d08863) (w 0x118e04a88e11531 0x2bc202ac27b00a9 0x50c33544d184ee 0x1406090893c89cf)) (q (w 0x143e00186451891 0x1734433888d0039 0x160c217867f0cfa 0x3ac1558531149e) (w 0x9840cd893b0352 0x4bc26a8509099e 0x158c24f81b103de 0xc049846d0aae))) (q (q (w 0x143c2b0804d0012 0x13dc5e3401d86ce 0x9ac4cb449f92a6 0x22fa287c301053e) (w 0x143c15b8193062e 0x171c2e285f50bfe 0x24ec049849f024a 0x2724130451f8352)) (q (w 0xaae15582bf03de 0x17142fa85ff0a1d 0x2eda287c1250b8e 0x273c08d82ed048e) (w 0x10441cd846b0766 0x10e4155850f0186 0x12449d81a90a3e 0x7423683e70572))))) (q (q (q (q (w 0x158c097819b0006 0x842b081910aae 0x24c0268367000a 0x88413180068237) (w 0x91e0c88b3705e2 0x28546008bf9000d 0x7dc0498021048e 0x98e0c8811b0386)) (q (w 0x10dc29082a70821 0x11b42b1871d0636 0x98c2b082690aae 0xd9c0fb8247142a) (w 0x8400e811b0386 0x760c880050126 0x7f411881ab06d5 0x7f40498a148237))) (q (q (w 0x22040018c070236 0x6ae0028191003a 0x2ac4016c3450059 0x2a1c130423188c2) (w 0x98e0cd82478352 0xb404984590832 0x11b41968ca1099e 0x7444083670ac2)) (q (w 0x158c2b083410322 0x46c2758191003a 0x15842368003180e 0x220400281ab06ce) (w 0x2bb2016c191003a 0xd1c28242a7886e 0x116424584c3142e 0x158c2ab856103fe)))) (q (q (q (w 0xd9c0c8801d005a 0x37b413442ab8356 0x6440048281089e 0x131426782628503) (w 0x8c40a781390816 0xaac20c84390502 0x158c016848d054e 0xd9c2b0846d0aae)) (q (w 0x14049811b0356 0x740018881180e 0x19c4512402d8322 0x155c5e9878d10c6) (w 0x46e21a868f0f1e 0x10420d5c56101d5 0x19cc36983810872 0x38aa118ca250e76))) (q (q (w 0x1a5c59684f70ac2 0x6ac11886ad057e 0x2140908a6b0186 0x289437c4231886a) (w 0x10d411886850dee 0x171447288670aae 0x46c17f85ff0c06 0xb405480af0146)) (q (w 0x2be0c8801d1102 0x6ac13e856105dd 0xb405180af0aae 0xdaa016c093051e) (w 0x43c710849115da 0xc603802d0ac2 0x64400e888103fa 0xd414f401d86ce))))))) (q (q (q (q (q (q (w 0x21c034402d853a 0x1a0c159403584ea 0x1a60708ab3059e 0x36420e85111181) (w 0x1794113815502b6 0xeac03f85b30b6e 0x8dc05b801700ae 0x15c55485ba80af)) (q (w 0x19bc2f7898704b2 0xf5c0438709112a 0x28e0298b3a80af 0x2be3f3827b0d2d) (w 0x262a087cbd71a21 0x54208dc49b0aa6 0x1b8a0a8c36d08ca 0x55604280950272))) (q (q (w 0x1ed20adc4f30f59 0x1f3c4648d3313fa 0x30c3e1855319d2 0x196c15184f30e72) (w 0xeec10d85eb0bea 0x183431f872a844f 0x4ec38c87c30aa6 0x306c27987390bf2)) (q (w 0x1b8c34a82a3026e 0x55404a808b0186 0x7b4113825b010a 0xc7c0b281b102fe) (w 0x4de0b083bb0436 0x26940fe85030989 0xc74193811b0936 0x5840b28137063e)))) (q (q (q (w 0x46e38186ff00a6 0x274c34a8507009d 0x4de3e7826b04f6 0xafc34a81070f25) (w 0x347c4be808b056e 0x2b842988227026e 0x127430684a71192 0xc7c26284cf0f9e)) (q (w 0x154c39c8cbb02ca 0x46c0f981ef0936 0x1c0c18e81650362 0x74208dc25302c2) (w 0x157c21a41378866 0x59409b811b02ab 0x1d6208dc161063e 0x14c0b0811b0ac2))) (q (q (w 0x4de27d83ba8237 0x18340cb84b30935 0x56c00a41978386 0x5cc2a9819703a3) (w 0xc9c18e831f0ac2 0x65e08d816502c2 0x7b620c83371531 0x185c1e6811318bd)) (q (w 0x6bc04a827909ea 0x17f4059849d094e 0xce40c780290936 0xca418e816503ce) (w 0xddc45787cf0dfe 0x36ea059c17d0656 0x2cc1ae841b0c1a 0xddc4e98387112e))))) (q (q (q (q (w 0x157c029873f115e 0x46c18f832b02ca 0x158437f81610e2a 0x7b2059c553032e) (w 0x233c45787cf0186 0x1c642af855313fa 0x2cc5b580ff0bfa 0x46c0b0831f0642)) (q (w 0x742059c5610dfe 0x23e42c084cf10fa 0x1f3c54c85310b8e 0x157c2a98053115e) (w 0x27f446780c30832 0x2cc46485610dfe 0xc8408d8b6b0bfa 0x188a089c161063e))) (q (q (w 0x22bc3e78095079e 0x107c2af855300a6 0x158437f81610e32 0x2cc46481130e2a) (w 0x324199861c82fb 0x2abc13340c98186 0x25408d814d0192 0x1c541c384cb0d2a)) (q (w 0x157c45785530f9e 0x158437f80b31192 0x21fc59440c982c2 0x18740a48461079a) (w 0x32438389d3118e 0x25429884cb0d2a 0x154c45787cf070e 0x2cc46481610abe)))) (q (q (q (w 0x1bfc0be81130e2a 0x2a044e940c98ac2 0x2394333856f04d6 0x52422e83cd1652) (w 0x25429884cb0d2a 0x154c45787cf070e 0x1064212861d0abe 0x2cc464817d0192)) (q (w 0x46c02981130e2a 0x3262b086ff02c2 0x132c34a81430ce9 0x22bc1c385530f9e) (w 0x1f0a0a4c6ff0abe 0x23e425d858115aa 0x2c9468d417d863e 0x274c042849b113a))) (q (q (w 0x15bc594849d04d6 0x5f433486210ad6 0xc740b283cd0292 0x1f3c26586950a62) (w 0x157c45783870aa6 0x1a540a184610dfe 0xe1c2a987cf0996 0x23242af88af0e2a)) (q (w 0x19943d641498dfe 0x22bc3e781490e32 0x232438a855f0aa6 0x44c02980c90dc6) (w 0x2ce059856102c2 0x27f2064c7ad02c1 0x13dc06440fd81fa 0x148a059c0b30c1e)))))) (q (q (q (q (q (w 0x47c2b740c9838a 0x149c27680888227 0x526604876a8113 0x14520becb511279) (w 0x13dc1704197890a 0x1afa0d7cc7b04c2 0x12a44f041c5989e 0x6bc1b741d18f2a)) (q (w 0x11b4710880509aa 0x22642f341ed89ee 0x23418941ef93de 0x1cb441885ab0bf6) (w 0x5fc12a41f3883e 0x6c418581f704d6 0x17e44f782a3056e 0x89e632821b0bde))) (q (q (w 0x8c625482ff0f29 0x1e346df8c990d1d 0x73c0468126846f 0xbfa046c5ab06ea) (w 0xf5404682558c0a 0x107c576878e84c7 0x112c0bd42678832 0x174c172428185ce)) (q (w 0x11841ef8442851f 0xb860018b768557 0x1ce2018c0310c29 0xd72033c4ed00ce) (w 0x14c45864285850a 0xbb610d825a85cb 0xd72185c4f70a91 0x276c1ae43138406)))) (q (q (q (w 0x6e60dc835c863b 0x118a193c86b06b9 0xe1c06d82ad06e6 0x2032194c80d0fce) (w 0xafc596432b9652 0xbe43808056865b 0x9e41fe80db08ea 0xe1c311894b0b2a)) (q (w 0x1d7c5fd877c80af 0x1fbc594405780ae 0xbe61b887f084f3 0x2682199c8b7169d) (w 0x15219cc487091e 0x18e412c8455002e 0x239406b85bf0be2 0x5e4f58a790c4e))) (q (q (w 0xf1202ac13d00d1 0x219c2d488df09a2 0x96628e835c80d3 0x2d221a0c04f03f5) (w 0x29941ae43458126 0x24c100844486ef 0xe6e07385dc8403 0xe404a81d719a1)) (q (w 0x1a419541d78436 0x237c3cb806991be 0xeae5768be88657 0x4c18f80b30999) (w 0xbb604a82ec8027 0x4a1d9cb030ecd 0x198c3c740098012 0x10d43be87790ef6))))) (q (q (q (q (w 0xf5e04a8de08027 0xbf21efc2030875 0xca43c643e78592 0xcdc4424329812a) (w 0xda41738c80866f 0x2541cf875a86d3 0xc8c0078008873f 0x3e102819a8013)) (q (w 0x20b20fdc1fb06b9 0x279467b42059abe 0x134c26a832399d6 0xafc4f743fd9262) (w 0x106e3d3876f10a2 0x11c20ec7d3085d 0x10ee10684348867 0x232221c6a906dd))) (q (q (w 0x18fc22a85fb07aa 0x17fc30282670b8a 0x27466289c30f06 0x1c043c084fb06ba) (w 0x98a046c4f30f0e 0x107c1b7886f01b2 0x1b04046878f0a62 0x1c043b9878d0ea6)) (q (w 0x1ad2046c77f0f02 0x2bb419186c7013a 0x134c1b784190842 0x1d840a8815481b3) (w 0xd7426a8cc501b2 0x13cc61780db09f6 0x95206cc561011a 0x86c13b892d03e6)))) (q (q (q (w 0x36c1b7841f0ee2 0x7ce15f81ee82a3 0x36c0a8881f0ec2 0x95620f836e82a3) (w 0x110c0a8879b0f52 0x158404680db01b2 0x36629f8aec811b 0x1354662809d19ee)) (q (w 0x1ddc217806282a3 0x1adc70b846e80c7 0x1b040a8878f00c6 0x1dcc3c687870ea6) (w 0x13ec1ae84f30eee 0x1dba031c561011a 0x98e3e785a102a2 0xd64020849303f1))) (q (q (w 0x286c0ed89611842 0x14fc576859716e2 0x14a443e8151070a 0x76e26984d5198a) (w 0x108c098842f0d49 0x76c3e18b4d1326 0x13ec1ae84f304c6 0x36c6c2841a83b7)) (q (w 0x1ad4367883683f3 0x98e13b83850ee2 0x64c0f788570ee1 0xafc219426781b6) (w 0xe1410d81ef125a 0x7e406d826304ce 0x1a4421786b884c7 0x1d543d48423147e)))))))) (q (q (q (q (q (q (q (w 0x76c0fc82630f26 0x2342b0806301b6 0x1d8412a877080c7 0x18e0318052811b) (w 0x234468f855f1acd 0x1d7c13b89c30bfe 0x14c406877d0ac2 0x1fa2031c0630f32)) (q (w 0x1de43f3875b0f3a 0x300c0e841db8f2a 0xf5a031c063023a 0x158403141d1879e) (w 0x269c434856a80c7 0x7e62988505093a 0x7e426784bd0b05 0x23ca0fcc531057e))) (q (q (w 0x3674425425580c6 0x7bc0f986a7110e 0x2eec06d876b006a 0x13b403182550ac2) (w 0x116a01ac063181a 0x1a5c3f484350892 0x108c0f988e9196a 0x1d6c254821b03de)) (q (w 0x2eec06d80350fce 0x314412a80630ac2 0x15a4068403580c6 0xf5c44288e90b8e) (w 0x18c01a890481a3 0x6c073403580a6 0xa6c0ae81eb0c8e 0x10441c085170a26)))) (q (q (q (w 0x18d406180d701aa 0x178c2e284b5024a 0x106417e85ff0d02 0xbf430088f90b0a) (w 0x10fc6544063857e 0x134c15b82bd0b2e 0x24604880e683d7 0x35c38584fd0eb6)) (q (w 0x18d4092837b00b2 0x7ac17e85ff0b8a 0x95627f84b50906 0x204c669843f15d9) (w 0x79c662820304aa 0x14245f08561023a 0x80e2a7803509a6 0x17cc01680d50121))) (q (q (w 0x7cc3fe82bf09fa 0x12a43f485ff0436 0x1c2c3f381db0eb6 0x13fc25a848306f6) (w 0x2461018be10ac2 0x18041d288f90649 0x1e746a08b2d12e2 0x187c15f85310436)) (q (w 0x204440e881f0ec2 0x149c03187e881ab 0x35404884fb0e16 0xfe42418be10406) (w 0x3332031c561006a 0xb5c3234091998a 0x10441c0851902ba 0xa2206ac4b50832))))) (q (q (q (q (w 0x161454383a703aa 0xa741ba80d51222 0x30c2f9868111f2 0x269c22085ff0c02) (w 0x35615f821b096a 0x17fc4688aa702a9 0x1dac614815d85fe 0x18c2b083790292)) (q (w 0x1d6c12081548293 0x5243f187e70ac2 0x14c0318b9900c6 0x52604a87fc80c7) (w 0x1d542af82a10869 0x1e543cd87a70ac2 0x3504428406380c6 0x80e21c84370da2))) (q (q (w 0x1dc436980c703dd 0x180447c89b10f1e 0x10e421b819305fa 0x2bb404842418832) (w 0x10bc36840918416 0x214408886570d56 0x86c1ae82030122 0x1e343b787ed012a)) (q (w 0x24621a811d01fa 0x24421a88b10ea5 0xd403185610abe 0x3f42ad84588407) (w 0x1c3c0a486d28417 0x7bc30841498d6a 0x5260c98149018e 0xd2c12ac23d17f5)))) (q (q (q (w 0x80c1058149085e 0x157c21a80910482 0x47401a806301fa 0x1b0456740918ac2) (w 0x86c0ae41498ea6 0x10d40a48b5504ee 0x15840488c0f0abe 0x2542f48d1e8123)) (q (w 0x524048875b0952 0x14c2b0855f086a 0x52632b86b88123 0x114c1fc84391142) (w 0x80e12a875482bb 0x82c21781490f51 0x86c0ae811d01fa 0x80c50687730eaa))) (q (q (w 0x1d542af8435012a 0x1dcc03180350ac2 0x18e02980910f2a 0x2bb46758cc51025) (w 0x2d342fb81d68123 0x253c2af811d086a 0x7e20a4c56100c6 0x524029415d879e)) (q (w 0x75e227814e8293 0x10dc3998cb309c1 0x80e0318149006a 0x157c5298a070901) (w 0x5240318035087a 0x12e4365420b8406 0x7bc2988601018e 0x2d3451e821b0bce)))))) (q (q (q (q (q (w 0x82c0c985a1129e 0xc02105c56100c6 0xec424042418ae2 0x10f42af8a4514a6) (w 0x253c3fe8a3c84ab 0x11c12082b704aa 0x82c1a5842f047a 0x15840318149006a)) (q (w 0x30c0f9420b8406 0x1f3c3ac87d3081e 0xc8418f877701fe 0x52401a82030416) (w 0x14c03187350ac2 0x26201ac0630d32 0x3fe01a846d09aa 0xb4424f8cb51721))) (q (q (w 0x11b44e481b1023a 0xcbc50b4149806a 0x134c0a4843f069a 0x26407f8be1006a) (w 0x17540e740ff806a 0x80e13b89e08293 0x3fc105c0351c41 0x158c39081da81ff)) (q (w 0x9dc1e78607086a 0x26c44b888ad0cfe 0x98415f80eb0a62 0x57421a42558352) (w 0x6a4130827f0ac6 0x208406a876682bb 0x2344448426389ee 0x19642ff821b0912)))) (q (q (q (w 0x98c0ed87df0eb6 0xafc12a81af02ba 0x984075827f0a62 0x13fc07f80350352) (w 0x3fe01a80990416 0x1a8a0aec03501d5 0xea2105c6c9085e 0x134c294887d08ae)) (q (w 0x2f2131c0ff006a 0x98c13040bd889e 0x1efc1054263806a 0x98c01a80988417) (w 0x22fa131c0351c42 0x99e18b82a71b4e 0x7e214dc0350351 0x23e42c2841910f6))) (q (q (w 0xafc29889a70c02 0x57407f82630536 0x57627b87ac81ff 0x2d4081842f0416) (w 0xd407f8e2083f3 0x98e01a819a81ff 0x25421d40ff81fe 0x11e423b85828543)) (q (w 0xda41f68ccc854f 0x13e41ae8d7b088e 0x20ec4288e231322 0x9dc39084a885a3) (w 0xc5e1e78ac685af 0xea445183470199 0x12d42698c3708e2 0x83418b8434819b))))) (q (q (q (q (w 0xb5c26980cd04fe 0xa6c168809906ce 0xd471080ff006a 0x215a168c03504c2) (w 0x3ac4ab836705ae 0xa6c16880ff006a 0x17141cf8126863f 0x224c10685ff086a)) (q (w 0xd4075836705ae 0x3fc18f829b05a2 0x1074356403584c6 0x77611f81dc81ff) (w 0x19aa11fc58d08c1 0xd143b04263829a 0x5a457e429b8126 0x11541c1801f06c2))) (q (q (w 0x5a653b8205078e 0x9ec1888d1b05d5 0x77415142d184d6 0x2a440f4818306c2) (w 0x17d42d4863905da 0x171c2e485c50706 0x86c04a8b0314ee 0x1c2c3ad87e7079e)) (q (w 0x60e04984fb0fb6 0x18e4176819f02d1 0x171443385a911be 0x25458185ed0b92) (w 0x5a60c184830436 0x8241d681990189 0xf3c3f384ed1092 0xd1404a816918e2)))) (q (q (q (w 0x114c21a818306ba 0x1d4c3bd824a82d3 0x24c22981690ef2 0x256c26b4169886a) (w 0xe1435a826306be 0x24c3ac875b0ec2 0x2f1a0c1c435023a 0x98c34b84231b26)) (q (w 0x13ec3d687e70fb2 0x74c2d84199823a 0x35c01682a30472 0x67c0c485db045a) (w 0xbb41e38157003e 0x219c2d488df040a 0x171c2e483890bea 0x2545818a770bda))) (q (q (w 0x12b200fc1990436 0x229422e884b0872 0x21241e986a7029a 0x195c35f40d7879a) (w 0x229422e87e90872 0x1f9c1e98697029a 0x4745cc80d709da 0xeb436240d7879a)) (q (w 0xf6c3f3418998e2 0xc440a586d0833f 0x624453826b05a2 0x35c10480c5018e) (w 0x86c0cc835d003e 0x7e21a8183012a 0x172428888671445 0x2545818a770bda))))))) (q (q (q (q (q (q (w 0x1d0434780c784f6 0x1e343a9877f04c6 0x24c0b4801f0eee 0x14c2af84350906) (w 0xb147088582803f 0x171c13885f511f2 0x2be206bc1270bda 0x35c2e386490cb6)) (q (w 0x15a06bc21b024e 0xf3c1d6869b04f6 0x3146e481bd01b6 0x15e04a80930412) (w 0x203c0b4c5310301 0x34aa0c0c80d0d36 0x51c5c1889f0516 0x1de46a98126828f))) (q (q (w 0x60e08e84fb1806 0x1f9c3eb81d102a9 0xd7427d87790eb6 0x1ad20c4c01f0126) (w 0x23420c842107fa 0x1d7c65f836f0412 0x24c5a6875b0ba2 0xf5c0aa408d88a6)) (q (w 0x7c6288189011a 0x5541e783288333 0x7c0c4808d0332 0x15c0aa41999776) (w 0x6240cc801f011a 0x114c674801280af 0x82402b894f0abe 0x14c00f81890332)))) (q (q (q (w 0x23629880d680af 0x92418640d7901e 0x86c06883288313 0xf8c02340d181b6) (w 0x3440aa4199847e 0x174400f8c5103a3 0x1ffa0e9cbbb0126 0x7c049876103a2)) (q (w 0x53423041d180ae 0x55404985950d1a 0xac3b7875f197e 0x7760e8801f0126) (w 0xd74279815101ad 0x1c4c40087d70e3e 0xca406881830f6a 0x74c00f8483012a))) (q (q (w 0x3460ee821b03a2 0x54440781990119 0x1c7c27984fb06ba 0x1c4c40087d7101a) (w 0x60a046c4830f6a 0x66406240d78332 0x36c06b835d0412 0x86c0688435011a)) (q (w 0x74c00f81d103ba 0x6f470b8128811b 0xe1c63e868f075a 0x24c3a9877d012a) (w 0x5443c781550a62 0x1dfc4a784fb06ba 0x1ddc3c687790ea6 0x7c04981d3011a))))) (q (q (q (q (w 0x7e2a9805300ae 0x17d43f48b850805 0xf342e383730832 0x221423182ad0df6) (w 0x4741c3809507ae 0xe4a02bc21b01b6 0x67c089408d884a 0x98c3f38527015e)) (q (w 0x34646687ad0432 0x26206bc01f1c41 0xeb41774113803e 0x54600f811d093e) (w 0x34b41a04087810e 0xb744aa84b7195a 0xa3421a891f07a2 0x9840b480eb0aaa))) (q (q (w 0x127c2848ce902a2 0x30c1008209023a 0x7c23689f5010e 0x12ac6ef415581ae) (w 0x14740c0828d123e 0x80410481bd075a 0x55406d801f010e 0x5a043c11301ae)) (q (w 0x1f7c3ed870b0672 0x3ac1e8827b0216 0x83421a801f02a2 0x35c04382a103c6) (w 0x35c1048226802f 0x32b45504087802e 0xe04284850b081a 0xf3c5488bb30832)))) (q (q (q (w 0x7c08e809301d6 0x83421a81e30412 0xcdc67481ae8217 0x237c085895701d6) (w 0x2a642e286390b92 0x21c0f1820d086a 0x82400f8113002e 0x6c403e401781ae)) (q (w 0x24c00f821e810f 0x13744374017802e 0x5c5d0410b915a 0x7c13f4017803e) (w 0x7c0d44017802e 0x10ea00bc01702a3 0x87a0aac093073e 0x6061318093008e))) (q (q (w 0x5c00f8d93093d 0x31410f4183823a 0x2cec1ae82090306 0x7c04981510302) (w 0x47400b80d701fa 0x15cc24389e88303 0x1f7c34b80af033e 0x34c403e41bd81d6)) (q (w 0x13dc3518a6f0d12 0x219c59d835d037a 0x4842e488df0b52 0x341c577407d81d6) (w 0x364c03e87670eb6 0x78c21a80cd04c2 0x60c1ae8209041a 0x6040aa81511676)))))) (q (q (q (q (q (w 0x47404980fd04c6 0x3f606b8017003e 0x5c00f805712ad 0x8240624057886a) (w 0x2cec4ab835d01b6 0x15c00b801f0332 0x13540498151043e 0x35c07e801f08da)) (q (w 0xadc0438c0080af 0x28ac188830f096e 0x5340a5807c810f 0x10d41308095010e) (w 0x8040f1820d019a 0x255c1ae80db0412 0x5c00f81511676 0x87c02b80fd01ae))) (q (q (w 0x331a00bc093003e 0x1f845c187c709be 0x15e1048430803f 0x18a200bc0170225) (w 0xe8425b407d97b2 0xd4c10483111456 0x3392043c09d0606 0x38c05940c5802e)) (q (w 0x28ac1878c2305e6 0x27d410082090622 0x941e540d78126 0x249406b8ba081fb) (w 0xc4206bc46d010e 0x44e1008209051a 0x24c06b842d1742 0x31ca06bc8f3018a)))) (q (q (q (w 0x3094059411d802e 0xc441878c2312ea 0x11ec100820906a2 0x24c08e8b3b06ba) (w 0x2ce13f846d09aa 0xc3c07582b70ca9 0x6bc1ae82090226 0x6a459d826112ae)) (q (w 0x2cc21a846d09aa 0x2ce06b88f304fe 0x35e0998bd50255 0x2aec5ea80f10e71) (w 0x44e63f835d0266 0x2adc67b8b3f1901 0x21e04e8dc1010e 0x6d4342835f02d1))) (q (q (w 0x330427d86af06ba 0x1b9437b83cf0df2 0x10d400b80930dba 0x2de4141830e8243) (w 0xf3c03e41518412 0xd5c20b407d990a 0x175a07ac00b01ea 0x106462d87030256)) (q (w 0xd74085820901ae 0x1e343bd84fb0a62 0xd7206bc7790f1e 0x57c27d810b96f2) (w 0xd7208dc3bb0236 0x2bc0bf84fb02a2 0x17c42d68d1f04b6 0x104420c84550c86))))) (q (q (q (q (w 0x3c4099808500da 0x10d403e811b17b2 0x2f5c02b407d8436 0x46e1e78cc081e3) (w 0x13ec3f487e70d7e 0x1f407180f106ba 0x154c09080f501ae 0x23cc043855f086a)) (q (w 0x153425b407d8166 0xd741ff82091456 0x23cc03e87d909f6 0x28fc3f3407d8166) (w 0x34e427681c50fd2 0x13ec436403d807a 0x5ac0b6816f0776 0x38e2af80b281af))) (q (q (w 0xda078c20918b1 0x1c2c3eb87e718f6 0xa541d6872a806f 0xadc15d864314be) (w 0xc44515830f04d6 0xdc27d835d0412 0x24c07184350026 0x23cc043807d0906)) (q (w 0x34e421a40138166 0x159434e871918fa 0x13ec1ae80f1075a 0x20742988a3f0d8a) (w 0x1dfc3ff87d9103e 0x21c2a980130dd6 0x2cc00b807d11e6 0xde10486b08027)))) (q (q (q (w 0x308c188407d86ba 0xc3a059c0930412 0x8240598a2b082a 0x38e00b893c8167) (w 0x28f451f8bd90e3d 0x27402b86bf01ae 0x3c401b86c30376 0x13cc51785a10412)) (q (w 0x2642a980e3129e 0x4e4798013185e 0xde3f38c7b1521 0x2ca06bc0130af1) (w 0x14c051835d151e 0xa6c00980c501ae 0x1eb44fd80090027 0x10ac5b040138026))) (q (q (w 0x2ce13d82f88147 0x962062c51d0391 0x24ea06bc6ef09f2 0x37ec64040f1802e) (w 0x134c062846d030a 0x8da090c01311e6 0x1adc3c6842b0a62 0x330419a412b8f1e)) (q (w 0x4ac13080eb0066 0x4c08e813d0282 0x23944f540338242 0x26ec1cc8639090e) (w 0x1adc3c6878504f6 0xe62095c78f0d1e 0x28c13d84cf156a 0x6f427b86c90d46))))))))) (q (q (q (q (q (q (q (q (w 0x82447288f910ce 0xd7431c863b0c7a 0x2cec13080eb0e56 0x83421a8c850256) (w 0x4f40a088f30066 0xce0908013023a 0xc2c2e540a38aaa 0xa742fc863f162a)) (q (w 0x26b415b8a7b0362 0x824100828d123e 0x2cec0d4835d0436 0x50447980930146) (w 0x484009811d027a 0xce01981e30066 0x16ba051caf50189 0x371c11b86390436))) (q (q (w 0x2bb464084190a5e 0x31467b8ab708ca 0x50404e83031b82 0x23cc01980530026) (w 0x2cc3f440c5823a 0x1b42059c6ad10a2 0x39c11d41218746 0xcec01682f90712)) (q (w 0x2b4c4f581d504b6 0x1f9c57d829d0116 0xb1c5b087290d56 0x2cc090842b1982) (w 0x16b447288f910ce 0x18e431d863d0be2 0x10d4642872b0c86 0x5045f0821b0abe)))) (q (q (q (w 0x14c0628013027a 0xcc2a9811d0066 0x24f2062c0990067 0xba2090c0170066) (w 0x37145d285f112c6 0xb7c48f826b129e 0xc140bf818f0b0e 0x14c2798a2f0412)) (q (w 0x30bc00981210282 0xc0c04e80c50066 0x2bc3a2412191e6 0x28f46e2899b0b42) (w 0x28bc10486bf0d3e 0x4740a0813d09e6 0xcc61780c50242 0x15b2019c8f30026))) (q (q (w 0x86c2988ba5032e 0x28e0518816818b 0x10d429a88731449 0x14c40e89bd0abe) (w 0x9fc051881f0aa6 0xcc37581410d3a 0x5c049801311e6 0x29f4224828e8027)) (q (w 0x25a44064033828a 0xfca051c78d10a2 0x35a08ecd591592 0x1d0c50b40d7802e) (w 0x35e26980d7028a 0x4860a282090209 0x4c078c0f11742 0x5743df412b9c42))))) (q (q (q (q (w 0x24020a8c12b027b 0x19c0574155802e 0x17c409a8d1f009a 0x26c44db867f0186) (w 0x303c63f835d0436 0x117c20c89f1058e 0x7145dd8113010a 0x3d458480770b9e)) (q (w 0x14c0a2855f091a 0x5d405f800c80ef 0x22c494400d87de 0x106462086bf033e) (w 0x13422f803100ce 0x314463f835d18f2 0x34019811d1776 0x5142af82e3086a))) (q (q (w 0xd72006c07700a6 0x6441ae40318386 0x2fe0ca835c8067 0xd72089c18d06b9) (w 0x79c028404d809a 0x4760fb835c80a3 0x7320aec1fd06b9 0x79c107415f83ce)) (q (w 0x5ae0ff835c82d3 0xd720bac1c106b9 0x11a41ae404b8096 0x60e5ce835c8303) (w 0xd720c2c49506b9 0x2f5c1ae418d88fe 0x646608835c831f 0xd720cacadd06b9)))) (q (q (q (w 0x31241ae41979802 0x6be440835c8333 0xd720dacd2106b9 0xfec1ae41c19112) (w 0x73612f835c8387 0x7220e8c2f106b9 0x27d41ae41c983ce 0x7760f3898083a7)) (q (w 0xd720fbcaa106b9 0x194c1ae41fd86d6 0x8061ca835c83ff 0xd720ddc1bb06b9) (w 0x10c1ae4107820e 0x81664a835c8087 0xd72104cd0b06b9 0xf741ae420f94f6))) (q (q (w 0x89e3d8835c8433 0xd72116c35506b9 0x8841ae4237946e 0x8e64c6835c8443) (w 0xd7211dcb8906b9 0xffc1ae423f8b16 0x92e30c835c8493 0xd7212cc1e70a9d)) (q (w 0x34041ae425b8aa2 0x9c638e835c84bf 0xd72141c66d06b9 0x9c1ae428d94b6) (w 0x4360f3810c804f 0xd72084c10906b9 0xaec1ae406f80de 0xee0f3803a851f)))))) (q (q (q (q (q (w 0xd72150c2b906b9 0xcc41ae42a3937e 0xae6202835c855b 0xd7215dc3df06b9) (w 0x7641ae42c588f6 0xb46345835c83b3 0xd7216ec35106b9 0xa41ae40ad815a)) (q (w 0x37e06f835c8053 0xd72171c6c306b9 0xc641ae41a5834a 0x6760ce835c85d7) (w 0x378a176c44506b9 0x43c1ae41e783ce 0x326064835c821f 0xd72178cbd506b9))) (q (q (w 0x15c1ae401d803a 0xbce662835c80af 0xd7200fc01f06b9 0x4841ae40918122) (w 0x11946d1836c8243 0x4e009829a85f3 0x4c0a68b1d00f9 0x4c0068e208537)) (q (w 0x38842a9873502aa 0xb1c0698362801b 0x1ce40e28abb0302 0x51401e82dd0556) (w 0x31444f88c7f0436 0x31fc0e6801e807b 0x4540c4837e803f 0x10042c280c3056e)))) (q (q (q (w 0x28c422f80490832 0x7140e6825f003e 0x1a0404686310cee 0xe449083870cbe) (w 0x27c40448c51007a 0x514049807718fe 0x340aa8e210026 0x154c39a8bbb0436)) (q (w 0x54a006ce210af2 0x2fa429482df08ae 0x5c04e80d71b82 0x41200fc00d0026) (w 0x4c37284fb0c5a 0xe201ec017001a 0xa3c2af86711446 0x9ec37284fb0c5a))) (q (q (w 0x5343578685058e 0x26240a8803d0296 0x4c049801f0df2 0x5c37b86dd001a) (w 0x7c6498150803f 0x4a00fc01701c6 0x22c068403d8242 0x98c2af86970072)) (q (w 0x1a5a024c1450126 0x157c0a3803918fa 0x1243eb8a3f0d7e 0x1de43f385270fd2) (w 0x4ac043803d09f6 0x7c0a2800d0126 0xa6c02b403d8026 0x18b403e82e309e2))))) (q (q (q (q (w 0x514006803d1a9a 0x4aa00fc013003e 0x26200fc01f00a6 0x154c078403d80a6) (w 0x36009800d003e 0x7e0ad80090f85 0x24c080400d801a 0x24c00b86db028a)) (q (w 0x24ea006c013001a 0x66a009c00d006a 0x7ac13f4017801a 0x270c2ff85f3053a) (w 0x11b426a89c90362 0x2f8410d8e21002e 0x345f9404981d6 0x9dc18b827e80af))) (q (q (w 0x83401c84d300ae 0x126129804911e6 0x321a02bc0dd1211 0x1de13080498092) (w 0x10a438d801b00bd 0x3145d2802d133e 0x86c12a81f30ffa 0x17cc4688277001a)) (q (w 0x180c43385ff0d02 0x1e7430088f9054e 0xdc43ef407d857e 0x73c30d805d090e) (w 0x36241998429084e 0x83401c83cf1522 0x219c31f82a700fa 0x180c30288e511f2)))) (q (q (q (w 0x1e7415f85ff0c02 0x6a413b825300ee 0x3ac13f8049002e 0x46421783b68093) (w 0x135202ecc1d027e 0x33402e846d04ce 0x12400680091c42 0x26c38340778026)) (q (w 0x56203ec18f021e 0xd0c01c408783aa 0x1e4c09f8119085e 0x3462128c74819b) (w 0x128403f85b50c99 0x68429c853b00c2 0x15cc1e28257016e 0x38ac04586891446))) (q (q (w 0xe40de84f70d46 0x4f408c406184a6 0x239443385bd00c2 0x1e742ff860311a2) (w 0x40c09f81f904c2 0x342030c27709fe 0x6f427389571aae 0x31435f820d0072)) (q (w 0x14f203fc25309ee 0x1b2427388051c3a 0x1e40d08086816f 0xb414e85a70812) (w 0x9dc10d8531174a 0xa9c2ff85f311a2 0x1e62f3860111f2 0x1a242b9833b0c95))))))) (q (q (q (q (q (q (w 0x8344bc8e2b13d2 0x1b2405b86a300f2 0x13fc25a807f0fbe 0x1a0447288d104ee) (w 0x219c30085c10bfe 0x98409e85e70c06 0x6a4030893f00c2 0x4c03b8e21002e)) (q (w 0x1260758b3b0092 0x18623c84730a29 0x1de14485f31c21 0x131c2c1810915b1) (w 0x231414b407983aa 0x151c640407f910a 0x2f2c2bd8087856e 0x27240d88ce9053a))) (q (q (w 0xecc2aa8038816f 0x2dc27b85f90b56 0x31600483910396 0xa740d8807902b1) (w 0xf9433f84b5005a 0x94c3ed8697095e 0x86c004846d0722 0x9b4139826b057e)) (q (w 0x208406a40798ffa 0x13fc0d9807909ee 0x155401c80950222 0x11b410d80c504c2) (w 0x9fc0cd893b04a6 0x3884024800d0352 0x1fc0f689b2818b 0x24ec4ab826101b6)))) (q (q (q (w 0x6a410d801704fe 0x31426a80490ace 0x320203fce2108da 0x21c17e40c5856e) (w 0x33a42ff8bcb0af6 0x21e4e480b70be6 0x25b42678dd5048d 0x1e40d88085098e)) (q (w 0x21c13082bf053a 0x66c024846d0436 0x358471080b5001a 0x86c043826104fe) (w 0x388403f819b08da 0x1e65f0800d0092 0x2d613a808b0ff9 0x98405a80790d2d))) (q (q (w 0x66c236821b010e 0x155401c8be1001a 0xdec1298e210092 0x159c4d9407984fe) (w 0x63c02b83ba816f 0xe1c04686bf0276 0x2d44d940b7816e 0x86c2b380b70d2e)) (q (w 0x66c4ab826106f6 0x1e426a8be104fe 0x38842368049001a 0x1e6129807f058a) (w 0x2cec03c81e30091 0x1afc217869680f3 0x195a03fc20b09ee 0x1fc273893b012a))))) (q (q (q (q (w 0x1fa05bc2ef0012 0x255c1c3808d0d7a 0x2d417781f9016e 0x21c13085550072) (w 0x94c00b81a90436 0x11b403c8e210092 0x5e02481e31676 0x1f2024c0850265)) (q (w 0x1f615680798276 0x240203fc0d303dd 0x21e00b800d00c6 0x1a5a05bc55f002d) (w 0x21404581330286 0x1afc0f784b10186 0x226a068c277196a 0x221c16885e70362))) (q (q (w 0x303c06884ed00ce 0x94c01c80f50b9e 0x15c39c40678436 0x2732069c25f031e) (w 0xcb404589f10892 0x356607819f0d2e 0x69c06bc7ef1a25 0x34c06a84ed0d4e)) (q (w 0x4fc6078c51070e 0x1fc36640d384a6 0x314406884ed110e 0x303a03fc0d3181e) (w 0x2414033807f04ee 0x3400b80871776 0x94c05b803911e6 0x1fe18b803880cf)))) (q (q (q (w 0xcb437c84d3062d 0x157c01c4087879e 0x1bdc4e88087016f 0x21e37586df04a6) (w 0x27422482f30755 0xe941b2807681a7 0xcb42d389710bfe 0x1be44c4879d057e)) (q (w 0x1bdc27f84b501a6 0x59c0db40778436 0x39c2ee85e102f2 0x17cc448801b01a7) (w 0x17fc06780cb11a2 0xaf433d84b103de 0x120c25a80770d5e 0x21c10d86d50dee))) (q (q (w 0x1bdc4e886dd0dbe 0x3400b806304a6 0x157c03f406380ce 0x2c3203bc25309a6) (w 0xb9c20c8c810a5e 0x157c5f6803915da 0x1fe129809d05e6 0x3d468f80790685)) (q (w 0x107c33887990be2 0x14c41e78b0d0ade 0x1fc2af87a90072 0x1f411e407984a6) (w 0x1e63d3825300f2 0x684016839b02f1 0x23c5d28573056e 0x16b44338c81012e)))))) (q (q (q (q (q (w 0x18f42978aeb0be2 0x115458686430c72 0xe457683cf0832 0x274179855f17da) (w 0x1c1410d848304a6 0x7d4172803880fb 0x94c03e855f0f52 0x101c04d807480fb)) (q (w 0x8e407a84c90e0e 0xa7406182930362 0xadc1dc824d053e 0x27642b54075801a) (w 0x219c03a8c810a5e 0x1154321863d0b5a 0xe457683cf0832 0x134c179855f17da))) (q (q (w 0x5c129800d013a 0x46c01c40758436 0x8f403a855f0f52 0x1e6c03c86b900fa) (w 0x3400b82530f4e 0x1d60318be100ce 0x1a043ff82f9042d 0x17fc01c843f089a)) (q (w 0x270c2af80770122 0x232203cc27704a6 0x4ec156818f00ae 0x9dc1e7832d0166) (w 0x1e741e0832c80af 0x157c01c8057103e 0x9dc10d825300f2 0x25c04780d280af)))) (q (q (q (w 0x17cc15e84b1005a 0xe438b86c511a2 0x270c2af80770bfe 0x86c24184b504a6) (w 0x164069407984ee 0x347c01681570036 0x17fc46885f3174a 0x64c00dc5e703de)) (q (w 0x12d413b805700f2 0x19c00680170906 0x1d40318be10436 0xb409182c280af) (w 0x25c04785f30d02 0x86c18084b10bfe 0x15c6434059857a 0x14c463e877c80af))) (q (q (w 0x1e3c34785cf0072 0x4fc02e842f0232 0x15c031806704a6 0x3643c140758f1a) (w 0x19c00b809d05e6 0x157c70a407980ae 0x2cb420c83cd0aea 0x1e40c9878f08de)) (q (w 0x1dcc36080750d6e 0x5c129800d0f1a 0x1e6203ac05700c6 0x3343d4869116a6) (w 0x35a03cc23d0f4e 0x1f607f880f0116 0x7cc3fe80c30091 0x1aaa024c13f00fa))))) (q (q (q (q (w 0x1e40248851016a 0x46411e85cf0072 0x94c09f805d085e 0x2bb413c88a08093) (w 0x1a441a18bed07a6 0x17604e857f04a6 0x347c04580d91a4d 0x1744e185ff11a2)) (q (w 0xe423081430b72 0x14a4179855f08ae 0x1762298253013a 0x1a441a1811f1449) (w 0xe43cc84e7047a 0x1ae43d4855f147e 0x9dc00d407984a6 0x12d402e819300f2))) (q (q (w 0x12410d80170906 0x19c031805700ea 0x16e402c401b801a 0x333401c84610466) (w 0x14a4179855f08ae 0x12d4129857f013a 0x263a02cc7290906 0x28c27386ab0116)) (q (w 0x18042f9862b11f2 0x120c18084b10bfe 0x1243688059057a 0x15c03a801b0f4e) (w 0x5c006806700c6 0x2341c3898e80bb 0x1744d484e7101a 0x1e9c368805910a2)))) (q (q (q (w 0x1d410d80490036 0x19c00680170906 0xefa00dc05700c6 0x214045813305e2) (w 0x2400d404984be 0x2200dcc7f0013 0xa7202bc00d1292 0x14540f4852f018a)) (q (w 0x23442f986811122 0x1f9c10d89c30bfe 0x1de402b81c908ca 0x6e004801b09f6) (w 0x17cc14e81e91121 0x1fa42ff82bf11a2 0x13ec129800d03b6 0x6c3f380090436))) (q (q (w 0x2427d80570ef2 0x2402980168013 0x242a980168013 0x1a6200bc7350013) (w 0xfc200dc009001a 0x349401c4057887a 0x176004894e80b3 0x2400680351279)) (q (w 0x19e004809880c7 0x13cc65a8d5703dd 0x5240bc40758262 0x14cc22a81a106c2) (w 0x18fc174889100c2 0x181c468868110ce 0xbfc2ff86030c0a 0x9dc241821b0bee)))))))) (q (q (q (q (q (q (w 0x6c02e8067102e 0x19c12980b70012 0x9e203cc0090b42 0xf3438f80390092) (w 0x4fc60e85cf0d42 0x1266598253085e 0x4c401c84f301a1 0x94c00684e70abe)) (q (w 0x2413b80491966 0x24006807480fb 0x22c120407584ee 0x5ec27982b70d4a) (w 0xe415c832f01a2 0x10dc21e80570a56 0x9dc024807d00ea 0x5c04e8253001a))) (q (q (w 0x18c03380091966 0x168400d805d00f2 0x2401e40178012 0x353200bc017007b) (w 0x19c2a980170012 0x12613b85a0802f 0x17a02bc55f00cd 0x26c44cf85a706ca)) (q (w 0x1840ab85a10a62 0x23e45d289ef005a 0x25c46885f30d02 0x224c3fe85ff0c02) (w 0x12415f821b0012 0x94c51e80570072 0x17400d8009002e 0x260338553007a)))) (q (q (q (w 0x158436d40178086 0xb600485d08037 0xb201ec0a905e1 0xd400d402d825e) (w 0x4e0098009001a 0x155c00dc009043d 0x15843aa40358026 0x4a024c009001a)) (q (w 0x9fa009c0350aa6 0x2d2a01ac19b04aa 0xdf409c40578012 0x33fc6ff8bcb03fa) (w 0x18344e480c919d2 0x4c0c884d309aa 0x46c19a405d805a 0x6a4075827f04c2))) (q (q (w 0x2842b1896d086a 0x438c405f80ae 0x63c272834f0003 0x28406f813b0d66) (w 0x1844af803480c3 0xd602b800d00be 0xbbc15f85311579 0x66c0d480eb04c2)) (q (w 0xd402b8563001a 0x4c02b846d00ba 0x15a01acb3b0132 0x10a01ac0350ac2) (w 0x243ad805789f6 0x34024819a80bb 0xf4c59682608093 0x10d413382bd04fa))))) (q (q (q (q (w 0x2640d4833505de 0xb4273800d0ac6 0x4c01a805d0b9e 0x4c02e85610092) (w 0x36009805d0356 0x139401e825f04b9 0x158401a8013027e 0xd601a80090696)) (q (w 0x9844a2838711d9 0x6a44ab833509aa 0x1584016846d0132 0xd4009800d002e) (w 0x340d5876e801b 0x15843ad400d8012 0x240068b3b09f6 0x155c2a9801a801b))) (q (q (w 0x15c009400d801a 0x341b380090eb6 0x1d642b0813d001b 0xa64004c009001a) (w 0x151420583c2801b 0x1cc17d40138012 0x4e00480131716 0xad40c28559184d)) (q (w 0x2200bc00916de 0x894004401b8446 0xd61658008805b 0x2201ec2d50011) (w 0x6fc004404985a6 0x1760e3800880af 0x22018c0310011 0x3e4004405f81f6)))) (q (q (q (w 0x18e076800880c3 0x22033c0f70011 0x3a4004407381e6 0x1e6070800880eb) (w 0x2203ec0ef0011 0x394004407f859e 0x22e1578008810f 0x22046c2b30011)) (q (w 0xb6c004408f8562 0x25e15a80088123 0x2204dc1b90011 0xb3400440a182ea) (w 0x2ce11580088147 0x2205ac2a50011 0xaa400440c585b2 0x32e48580088193))) (q (q (w 0x22066c97b0011 0x29a400440cf9486 0x306060800881a3 0x2202dc05b0011) (w 0x3460c40d3830a 0x3565f78008801b 0x2206bc1990011 0x2e7c00440d9835e)) (q (w 0x3765ff800881b7 0x2206fc4c10011 0x2fdc00440e1954a 0x396691800881c7) (w 0x22073c1b50011 0x25dc00440e98382 0x15602a800881db 0x22077c1dd0011)))))) (q (q (q (q (w 0x8a400440f19bd2 0x3de296800881e7 0x2207cc51b0011 0x2b1400440fb83fe) (w 0x406108800881ff 0x22081c2010011 0x99400441058c16 0x4462868008821f)) (q (w 0x2208acc8d0011 0x814004411983e2 0x47e10480088237 0x22090c2190011) (w 0xc740044123864e 0x4be2a180088257 0x22098c22d0011 0x2dac004413d91f6))) (q (q (w 0x53659180088293 0x220a8c2370011 0x2b6c00441538442 0x55e2a2800882ab) (w 0x220acc54b0011 0x1d1c004415b8476 0x5d6125800882cf 0x220bcc2850011)) (q (w 0x9c4004417b84b6 0x61614180088303 0x220c4c28d0011 0x640044027804e) (w 0x63e5b780088033 0x22037c06f0011 0xaec00441918546 0x66610380088327)))) (q (q (w 0x22056c0ad0011 0x1ec00440298052 0x686122800880f7 0x220d3cb2b0011) (w 0x1cfc00441a5834a 0x6ae17580088353 0x220d7ce1f0011 0x204004419d833a)) (w 0x2600780088103 0xd6c5e589990825 0xc401e843d09be 0xf8142))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69521499593425204844478585),(3,98967590600839),(4,235310924955727),(6,1008893738108371040),(7,42041866001032964692669203665075986478),(8,98967590600851),(9,626469296813802820954270023795),(10,1053922586415644778),(11,70730240941108692509417518),(12,16980295873),(13,12148170899),(14,1058469619772219438),(15,195),(19,129202750808110),(20,74961924031618763497300014),(21,14564114486),(22,12148170866),(23,9335115480016474161266),(24,15771983918),(25,100616522227758),(26,12953559221),(27,106394770402113077853741134),(28,14362787926),(29,68009973429068588358238255),(33,100066228879406),(34,121510666264731),(35,83566574952471),(36,12685058205),(37,87420772114478),(38,87420772081710),(40,78624343506991),(41,1892466),(42,12953313437),(43,15772000427),(44,864791189785149487),(45,123705729720462),(46,15771984011),(47,14698111115),(48,14698111123),(49,14698127515),(50,134702188298408),(51,14698143899),(52,8539508527287539113596986302324758),(55,136349039394862),(56,1139534415481421978),(57,10671579275),(58,10537361547),(59,5132046387855723013661559368384567),(60,10671595675),(61,8523359626942741372974),(62,10671579283),(63,12953559197),(64,129202952192046),(67,10537361555),(68,1135043461646295155),(69,12617924778),(70,12617859226),(71,12617924762),(72,16980091037),(73,1581239),(75,11946770586),(76,1917158),(77,11611234350),(78,139104395567159),(80,11476754478),(81,12953559213),(86,14429708334),(87,1116976275706552375),(89,12013690994),(90,12685041835),(91,15503638614),(93,68010047157498637863559318),(94,68009604498704457622798484),(95,127004801294382),(96,129205569691802),(98,16980091053),(99,36574249190844085387386905),(100,12684976283),(101,87971601784979),(102,12416622746),(103,123705729687699),(104,16443154602),(105,819739803905843246),(106,87421443268750),(107,1058470171876868142),(108,129203757498414),(109,118208238706835),(110,12416622762),(111,100617327837352),(112,129207314825355),(113,120410080772243),(114,139100369076378),(115,1022418831782789166),(116,8080547699380926505006),(117,16644882552),(118,9298023803246062305434),(119,1053940179675463727),(120,129207784521867),(121,100616723710066),(122,8670956120620299018355),(123,846778446986428531),(124,846776797584769139),(125,129205233991726),(126,7969961829221199372423),(127,129204562944139),(128,129204562903086),(129,1058470168857100334),(130,128657558528147),(131,8892199941622327353390),(132,72846525437937515333238830),(133,1085473624478236718),(134,74962256122560482330738735),(135,100616723710103),(136,986388935117963421),(137,92919940833326),(138,139104060088490),(139,15100256345),(140,129758144512046),(141,1139543212648316974),(142,96768433111086),(143,1058452577677869102),(144,1139543212648120366),(145,129203958825006),(148,3394610782210705539094),(149,106665581322286),(150,1135035759427559515),(151,8670789457197181001843),(152,1139539913039519790),(155,80273610948655),(158,129205234032779),(163,1085473623605715022),(164,120410617757855),(166,139103456174248),(168,8080547706528154738734),(169,8892154900677513232430),(170,846764151456030862),(171,819748601005752435),(172,1139510772894089331),(173,1058470171877122094),(174,96768164479022),(175,1053936882281431087),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,8043627186336402997391),(180,864788446778294319),(181,93469629595694),(182,873793445264703622),(183,873797843311214726),(186,869298643206938670),(188,72846414716920331638628398),(189,71031549932690281230909486),(190,139104127008798),(192,1135039063265132590),(193,7157994304219489812526),(194,9298217485518836449326),(195,1035945574924869696),(196,76170997470221978421116974),(197,1117019163707097185),(198,869293696008380462),(199,12148097178),(200,873792345753042990),(201,1085493966248714286),(202,7158129427602614665262),(203,101716235460654),(204,123709756686493),(205,15436611648),(206,8671005642622873157678),(207,1116976276444995662),(208,7121289982650992418931),(209,37783396492990289057341500),(210,132504104468526),(211,123705729720470),(212,16980435137),(213,8670987648568080523310),(215,873798945037435014),(221,1085462628623540270),(225,1085473625216540718),(232,1085468126920122414),(233,1058470171943985198),(235,557138609431280603302462734492),(236,72846303838283764163731502),(240,1135035759427330109),(241,2039922),(243,16107626543),(250,9298023790046486437952),(251,8597218666330316947502),(253,96768432914478),(257,544971292730974234),(262,1761394),(263,8486322025807008301102),(270,41210611658976957585359223545498353693),(271,15436529718),(275,1085494515199189038),(279,819754100241612915),(280,1441288233086795854),(282,136905372278830),(286,1116998272919207993),(287,1085466478256726062),(292,1085496718316118062),(295,9335169523761758765171),(296,9150593986729276547159),(300,76473708761182570936164399),(304,16913318012),(305,1013430325702303897),(311,1117025214175879373),(319,15436873824),(320,9335137978771412787357),(323,869296444452053127),(325,1085473624411078809),(328,9150449855604658192552),(336,1085496714423746606),(352,76473229073770815925444802),(354,8671005642624014049326),(360,1040424983082360878),(363,74961887183172107359494201),(368,1058470171877130375),(374,8671005642625155178542),(375,15436283928),(379,2398346976348290105366),(388,76171182131329593450250374),(393,132503030833198),(394,9335065931621728469106),(397,1013427578063700083),(405,69955653855569445169670854628402978838),(410,15436316700),(414,72846451646454874437771458),(415,8560329705973458714759),(417,7084369463005371957271),(420,623968932371431165813678784568),(428,119860459298954),(429,128656552321162),(431,963870386419859479),(435,1499250),(443,1085462629361762350),(450,123707273224246),(453,129206173704365),(454,15705333875),(455,134705409581170),(462,121510196109427),(471,70730241085215083955568755),(484,41875712459469586383053874963440918575),(492,124808731189362),(496,15235440754),(498,1121515617918664857),(499,175930249584669),(501,12765664863547799822362),(503,76473229073769164979773555),(506,15235178610),(507,1139534415615557826),(534,1117019165787865203),(535,123708078530713),(542,9335169526510470668403),(563,9335174030106943537182),(566,15436898419),(567,37783396492987538466070557),(574,98968060395688),(593,80273610948715),(596,1116998272918601785),(618,1139543212648317146),(620,1085496716437094571),(623,98967590625448),(624,1013431426891710658),(625,623996741244392052081371799599),(626,824246703410618515),(628,9335169523759611019379),(640,1288158146891825174),(658,5132063720829219372387287820574835),(659,1135043453391888462),(660,9335169526510873321587),(667,1013416031648391321),(671,76473450479738445626884211),(672,1103481976277581939),(678,132506654875817),(684,950359589014364275),(686,12885835840),(699,869298094256513184),(700,1966194),(714,36574249204354882658844697),(720,16644915320),(723,4612208495362153349176),(724,3449143),(725,3514655),(738,3383583),(742,3547423),(743,123709756268701),(744,16107618358),(748,16108044518),(751,1139547611097555175),(755,1441218405574606903),(763,1117021365481447511),(766,711649014735487006),(771,3547457),(788,1116972981198831736),(790,132504104607790),(793,4612167953620597465117),(795,1053962170041901149),(800,2040035),(802,1859767),(813,3416435),(844,15705047104),(848,1139534415212855456),(875,9298167939323516395550),(883,10604404879),(886,10603585566),(890,51512615428902368443526764086327394335),(895,819735405792378934),(899,864771402066083904),(902,8265123215508995563547),(904,4464503914743447609375),(911,15705260122),(917,12987642871347533324375),(919,16912449583),(921,1135039612953878729),(922,1966314),(923,554655172828305338993608933524),(934,72846451641939178571522217),(1025,1441288232415461441),(1035,15705309280),(1056,121510666264714),(1065,1085473625686343726),(1071,15704752156),(1073,29058670648),(1084,544999332492353592),(1102,1013416029701980302),(1118,4612231017210325770269),(1130,136905037275306),(1131,391848905400434713),(1134,1139531664017686696),(1140,3209985700644520189978),(1145,1966304),(1148,3416445),(1152,16107421726),(1154,16107700288),(1161,1134992873239355453),(1168,13651113095329869389874),(1171,3416411),(1180,1035914781552861214),(1181,15436333086),(1182,15704768542),(1184,856730677555863145197710762062),(1188,12885426223),(1202,226507516026935),(1208,4612208486566060326968),(1220,9298275992726473170974),(1240,14020088512500852293692),(1244,129207784136843),(1245,12987070844371909402653),(1248,129207784038539),(1249,175929981149239),(1252,1139543212648317098),(1254,5131994359914411246737367526473750),(1266,139104060407989),(1268,12618117929805699014681),(1279,1013416029702013078),(1290,131954281717937),(1302,711611626440556566),(1305,710652543034858720026270597176),(1310,16913350780),(1323,4464634531777360658488),(1336,916151799441142539984130727986),(1339,396364601467592726),(1349,4612122915974116999197),(1352,1585333595798208599),(1356,1288077325875011610),(1368,9150598488137263218840),(1372,136905372827879),(1409,157236001693727),(1413,396364601467789343),(1422,132504104575136),(1430,37783396492985339442855992),(1434,554644894634359674985068822558),(1437,1884207),(1441,990910675881295902),(1446,15704965174),(1449,309521584070549423609117614102),(1453,563003285641371677),(1467,1058470171877130378),(1481,9298023808193931870364),(1483,873796744135131270),(1494,986404327542382734),(1496,963870386017198219),(1504,391848905736118303),(1509,132503030800430),(1549,1013397337601654926),(1551,9150449851754554531870),(1555,1053962723422060682),(1560,16913268860),(1576,16107913306),(1577,9298172442926029996188),(1578,15704342625),(1590,132503836164269),(1598,36574286205931623916429337),(1599,1966127),(1602,1117015867252736089),(1611,15704719384),(1613,1013410532143874201),(1619,15839133743),(1628,132506654679086),(1635,9298240006267967209642),(1646,86871821639814),(1659,124806650757288),(1668,15385107038258567241778),(1684,74961665822243225328156759),(1701,136904298455193),(1702,1916975),(1708,1013416029702013070),(1716,981871590655615111),(1727,12214255663),(1728,1085496717511073962),(1736,1116992768381034553),(1754,132504104665261),(1755,8670956114573656211590),(1778,1499183),(1791,7158160953350030549130),(1799,16108011744),(1808,1966310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x169a01ec0310131 0x9840cd82d70a62 0x1b9c0ab41b181d6 0xb240d841b38102) (w 0x18b4130819b066a 0x133c0d9806301d2 0x23cc23681190236 0x5344e441b1807a)) (q (w 0x1d5454c86de836b 0x6de30385cd05fa 0x6dc321872b1a51 0x2f2c0da820d0072) (w 0x30c03181510c5a 0x5460458097056e 0x36dc07083e101e1 0x4740ca811302f6))) (q (q (w 0xb4059823f08fa 0x23cc0c981b102a2 0x6ca059c099007a 0x2f0449c40f18062) (w 0xf941af83c7030e 0x189c2be83cd0056 0xbd40db80d101ba 0x3460188039056e)) (q (w 0x9fc0cd8b5b0669 0x15042be83cd1862 0x18b406880f70116 0x30c031806101d2) (w 0x235408d810901e2 0x15540c980311b02 0x2cc47981e30c82 0x11b40d540b38132)))) (q (q (q (w 0xc408080f302a6 0x9c019826881a3 0x6d417a80dd02de 0x3a418980df0116) (w 0x444068805f00c2 0x346049803103a2 0x3c1ad80e3075d 0x26206fc43d0142)) (q (w 0x2ce05988f301a2 0x3e2000c0010c51 0x26e406b40d1942a 0x38c06980d681c7) (w 0x4460fb850a81ef 0x402089c0310c5a 0x11b41fa802f008a 0xc44e484d30242))) (q (q (w 0x11623680f6805f 0x16ac31c8009006d 0x83401c8b030b8a 0x44c10f802f008a) (w 0x9fc0598e0f1276 0x264059804503c6 0x38c4e080808013 0xd9c059846d01ae)) (q (w 0x10b2004c0990012 0x2ce0048037815a 0xb140bd804d0101 0x2cc033809901ef) (w 0x21042cc411b8012 0xe3c67b84db0716 0xb60a6808b005a 0x3ac19a83cf16b5))))) (q (q (q (q (w 0x61413f82610336 0x5940268123005a 0x1e403e819501c6 0xe401882c501ee) (w 0x46c0598009015a 0x1cc251402d8132 0x13409c40b380fa 0x262054c18b0152)) (q (w 0x4026803301b2 0x6054807300fa 0x404026804b035d 0x413f40338102) (w 0x331a000c02d0012 0x104423e858f046a 0x11b42ac81030232 0x3dc08080fb031e))) (q (q (w 0x2403380010062 0x11407b40098132 0x402281e2805b 0x2004c0990012) (w 0x309a000c0090aae 0x260188191072e 0x2400b804f0101 0x55a004c42d01a6)) (q (w 0x260048005007a 0x12e07083e103a5 0x6240c083d90331 0x4740c681df047e) (w 0xc54025817b0046 0x20408080fb031e 0x8e04c80010062 0x8fc08840098012)))) (q (q (q (w 0x2a601a85368097 0x24022c0450131 0x1ad41f3877081a7 0x56a070c755070a) (w 0x63c062847d07ea 0x602062c08d012e 0x25c00480c507ea 0x12c2ec80d3007a)) (q (w 0x2601e818f012e 0x12e00082c10859 0x424216833d08b1 0x464205804b0302) (w 0x2642368001099a 0xf6022803d0012 0x48a025ca1505e9 0x200c2ae40c599ba))) (q (q (w 0x11c09385c50bfe 0x34e3738194808f 0x83c043817305e9 0xc4176811f032a) (w 0x11640eb845e81d7 0x360403184cd0816 0x42601880e90c5a 0x8f402382f70ea9)) (q (w 0x24e44f48684808f 0xd7c02386db0dee 0xadc0db80bd0c4e 0x33dc0458027049a) (w 0x42407383f502ca 0x3a46c0862d1796 0x24061805f00c2 0x83401c81930062)))))) (q (q (q (q (q (w 0x11e01e80011c42 0x1246b48cdd0339 0x3ac0458bcb19ee 0x38c017811307ea) (w 0xc47108193008e 0x2604c803d0012 0x262017c0f10131 0x40178e210212)) (q (w 0x240f1804508da 0x8c017c0370013 0xbba011c00900ce 0x306c0bf819b11ae) (w 0x13401380d9113a 0x3dc06b807d02ca 0xe400082c50086 0x8c0178009015a))) (q (q (w 0x27fc5c940238132 0x173c0268013172e 0x40c040810101f6 0x23540f182c5005a) (w 0x240008641099a 0x38a009c0310046 0x1904009802d80ce 0x2604c80230012)) (q (w 0x3cc0d7846d1381 0x400e80810202 0x60a009c0310012 0x18402f8023809e) (w 0x4c0048001003a 0x38c23683668003 0x26400980090002 0x2401980988003)))) (q (q (q (w 0xb404c40138002 0x241b3846d0026 0x1bd43b040018002 0x4e01887348013) (w 0x402987350366 0x5d40e1808e803b 0x42a681a509be 0x26ea016c09b003a)) (q (w 0x1ea435c879b0c72 0xbe58187110b8a 0x1ea43cd81f50345 0x1dc410e86b48067) (w 0x157c1d740378ede 0xf601880a10002 0x25439b8c8514ed 0xa4415b893d006e))) (q (q (w 0x32e426f824d0092 0x10e01c809b0062 0x11641e68b0b0055 0xe4021873309c2) (w 0xe0401e8105072e 0x740008c27001e 0xb449e80a10136 0x32e426f400f8062)) (q (w 0x26c2015c09b01ca 0x23e438f8a3d025a 0x10e34c85e70c02 0x3c0248b4d0b42) (w 0x137c016808f056e 0x74018802b1972 0x1ad2007c09b0002 0x1dc43ad875f0c66))))) (q (q (q (q (w 0x10a015c6db0ed2 0x129419f404383c2 0x190c548870c808b 0x1a6413b886311d2) (w 0xa045a685a102fa 0x64405f804507ee 0x237400d85930832 0x32e406f84df00ca)) (q (w 0x74000855f0072 0xb4018838d0136 0x11e00780b5042a 0x218c33089210e3d) (w 0x14c434c8b4d04ee 0x168410a802d147a 0x6c01e855f0072 0x400e8cb909be))) (q (q (w 0xc4023800f0136 0x6e1898c6c801f 0x2624357842512e1 0x1b7c60f86e90df2) (w 0xf60078096805b 0x2340c7801b08f9 0x400e803d044e 0x3e0008053001e)) (q (w 0x140200dc55f0001 0x14c42b686710b9a 0xd7c24e806f147a 0x41c285815d04d6) (w 0x1494061862d10a6 0x26c2af8cb909be 0x64405f80450192 0xc41c6800f00c2)))) (q (q (q (w 0x1a6200ec0010026 0x17145a685a112ca 0x7401ec93d024a 0x76018800f0186) (w 0xcac49383eb04a1 0x2a6404a85c70b92 0x64405f8044808f 0x11600080870502)) (q (w 0x2d3440b8637008d 0x45c09440478072 0x2541c385c900d2 0x11c5a6871f1532) (w 0x30c0d486990072 0x157c65c84df008a 0xe34009809b0002 0x24f400e800f0062))) (q (q (w 0x5e438f40458062 0x11e0d2814b147a 0x5740238d69009d 0x284316850b092e) (w 0x1140008013001e 0x1a2009c031003a 0x2a6404a85c90bee 0x1b5c59a4047969a)) (q (w 0x28f42988047183e 0x165464b40478b42 0xe4217893d0e3e 0x134021802a809b) (w 0x16840098699008e 0x74022801b0072 0x4e018800f0186 0x205c2fb82771515))))))) (q (q (q (q (q (q (w 0x2d342d08699147a 0x40098052803b 0xc2404880f88027 0xc6043807502de) (w 0xadc01c87110e0d 0xc24045855f0352 0x18a437f85fd02c6 0x17c03080130002)) (q (w 0xef405e4045801e 0x12fc0a78591049e 0x10dc18d840d08be 0x6b424d855f11e6) (w 0x5640988213032e 0x3a403080630352 0x5ac0128027001e 0x1140008013017e))) (q (q (w 0x12c01a818c804b 0x22428a404783be 0x240409285c70cb6 0x1194023808b042a) (w 0x3a402280250302 0x4c00780c300c6 0x11624c80d8804b 0x38c0a6804782ce)) (q (w 0x4c0628031004a 0x33da025c001001e 0x2412026c12b006a 0x17142ff80e10bce) (w 0x13e0b5806f024a 0x13c037802f006d 0x6c24c803902d6 0x30c15b804d005a)))) (q (q (q (w 0x314018802501c6 0x12c000800f0026 0x4c0008031008e 0x6e007802501c6) (w 0xb60d4809101a1 0x174448087111209 0x3422017c2b700fe 0x4942e38c510112)) (q (w 0xbc04582151202 0x1bc2af8039005a 0x2fc6b4819502d6 0x4012801b000a) (w 0x1cd4009800f0186 0x134c08a8cf68037 0x8f451940259392 0x1ea40198531017a))) (q (q (w 0x17fc15b824d05fa 0x8f4474402d8b8a 0x90c00480e1017a 0x1cac016808b042a) (w 0x17142d485ff0c72 0x2606e81250b92 0x106421583cd1685 0x307c23782c914ae)) (q (w 0x1be44c486af0dbe 0x157c01c80090db6 0x9c003816b00de 0xc4c0128023017e) (w 0x17c6c080e90c5a 0x3c061806300c2 0x4009801b044e 0x960ac80248013))))) (q (q (q (q (w 0x240718cdd0089 0x1b7a013c001001e 0x173409286db1386 0x85453886610c0e) (w 0x33dc01c80490116 0x5ac150806f0abe 0x9c05f8d690216 0x240718465004a)) (q (w 0x6c113800f0186 0xf2004c0010026 0x3c06180e90c5a 0x9600480130036) (w 0x3c06181a90079 0x7ea013c0090002 0xb6009800f01a6 0xac34c80430b41))) (q (q (w 0x1bc1018b4c8057 0x8c05f816b0d32 0x24f4015808700ea 0x94013802d0c5a) (w 0x30c000801b0012 0x40298013001e 0x2004c0010ac2 0x26004800f8aa6)) (q (w 0x404d802900a5 0x50414a40138012 0x77c24c811c8037 0x1ec0ac818101f2) (w 0x40048013015a 0x4e00080530e6a 0x4c0bb80290af1 0x5b2009c0090002)))) (q (q (q (w 0x1cc000809b05a2 0x4a011c00900fa 0x36d2009c0010aa6 0x5c400481a50036) (w 0x6e0098177001e 0x96056824900f5 0x32c00e813b10bd 0x14c463e8c97019e)) (q (w 0x5c5a68a3d0e3e 0x1bc0ac8039004a 0x2b403d809b06ee 0x3c0ec816d0036) (w 0x5dc0b881bb0046 0x24056800100f6 0x158400080530026 0x2659d80018002))) (q (q (w 0x3e01a80cd0619 0x2009cd4d0001 0x27423381a904b2 0x200bc0090026) (w 0x5c379801b89de 0x17142ff8230802f 0x2da00ec12709f6 0x6a400e8023812a)) (q (w 0x2ae400b80090002 0x31fc004801309a6 0x154c00440178002 0x6c2ef876a803b) (w 0x9600480170026 0x400d82590ed5 0x2401280130352 0x31fc0004017802e)))))) (q (q (q (q (q (w 0x961e980c68037 0x1afc13189bb0fb1 0x249c31c81471282 0x942e385c50d2e) (w 0x1f9c2af80391606 0x44a484fb0fd2 0x2400b801b0aa6 0x36440118a2c802f)) (q (w 0x42a9801709f6 0x2600086ed0012 0x15840048d7f0001 0xc32004c0011676) (w 0x5840ab4017806a 0x4cc01080508047 0x2e5c09c4025826a 0x57a013c00100a2))) (q (q (w 0x3bc0ab822f02ee 0x8c05381388053 0x24097800100a2 0x2c02880d48057) (w 0xbe0288138805b 0x8e004812f0045 0xc601c8c850791 0x3ba019c64509a9)) (q (w 0x149c43c403580d6 0x1f9c3ad8d9100ee 0x1f541e785610aa6 0x154c3f389490abe) (w 0x1f6459d801b1a9a 0x55a01bc00109f6 0x24c015403d807e 0x5243a68096807f)))) (q (q (q (w 0x3c036806b0022 0x522007c0c10266 0x25c5d6830709b2 0x3c0138051011e) (w 0x154c0d480310036 0x24c011802d025e 0xdc01f80010012 0x46a680011676)) (q (w 0x42af8b3a801f 0x149c05783488023 0x13ec3ec875b0fce 0x24c00c8553190a) (w 0x50400880551676 0x40078003004a 0x3152007c009006e 0x5840b280b316ee))) (q (q (w 0x19c03e8073001a 0x5a006c009001e 0xa2c58e8007050e 0x2cea003c14111e6) (w 0x6400380310aa6 0x3c033800d0022 0xdc04980090002 0x3601e8028800f)) (q (w 0x2eb2007c5630055 0x5a4653401780a2 0x3b402b84c302e6 0x1c40a48027012e) (w 0x1c0008023002e 0x5e004800f01ea 0x6bc04b8dff005d 0x400780f5002e))))) (q (q (q (q (w 0xe1c4e640178012 0x14fc3eb819f0fce 0x8f463f84fb1292 0x1c0008b3b0aa6) (w 0x1f9a00dc0850072 0x154c254819f165a 0x1cbc27d89491676 0x4e40aa82b70036)) (q (w 0x8c097803900a2 0x5c00780090002 0x401981e6801f 0x6bc0b080968037) (w 0x1040878138804f 0x4f45c981e50992 0x6c013805d01fe 0x294017401b8012))) (q (q (w 0x5c007801b0016 0x142005c0090002 0x2402d8001025e 0x43a007c00b000e) (w 0x3c272802700ba 0x24005813f034e 0x2d4c3d3400b800e 0x1a443d483430f32)) (q (w 0x2c6a6400f847a 0x67c52b400b8002 0x14bc27d89490fce 0x14fc2cb8591056e) (w 0x4401c8c7f09a6 0x4003801d047a 0x149c4898a56802f 0x13ec4a487e7033e)))) (q (q (q (w 0x4012813f002e 0x4401c80070006 0x24005801d047a 0x1400180010052) (w 0xe0008de50016 0x4cc04f80230019 0x326c0a18135019e 0xc0008009000e)) (q (w 0x8c06d803a8007 0x840a280930002 0x1c00489ff1ab2 0x27fc053800c800b) (w 0x2400080931ab2 0xd2005c005000e 0x1400580b11762 0x356401080930002))) (q (q (w 0x16003800913fe 0x33c01180930019 0x27fc6ac8021000a 0x1c00480010126) (w 0x4dc00040038006 0x24001807d00e6 0x13a406484c8800b 0x134c29f835913ca)) (q (w 0x1cc0008c7f0a52 0x74004800300ce 0x3c02c400b800e 0x1fa445e87d6801b) (w 0x13ec007c6bf0fce 0x379403c8067001a 0xc000801d0016 0x2cc00a400b8012)))))))) (q (q (q (q (w 0x3532006c07d00e6 0x352c005c0010016 0x1182008c0070012 0x24005814307de) (w 0x3c4a4400b800e 0x4008800b09f6 0x24001806700f2 0x62005c0011a9a)) (q (w 0x2c00481450d42 0x5845bb400f800e 0x1f4033807302ca 0xb82008c0090006) (w 0x2ac4064855f08da 0x560a28067021a 0x11441da80fd1139 0x117c055839d04de))) (q (q (w 0xc03c80670abe 0x138c0038009028a 0x24c0008011002a 0x2c0a2800f18a6) (w 0xc03c8067000e 0x3e009801d0012 0xa1c051805701f1 0x2ec1f480830172)) (q (w 0x1f403c8005013e 0x240a280930006 0x2c003800f0152 0x28c2bb81a0800b) (w 0xfa404180b9050e 0x3404f889d0176 0x51400780a9000a 0x1f403c80070016)))) (w 0x2cec02980090006 0x1f0002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h103 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577002 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4125,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1210,(R (R Z2299 u47 47) u61 61),Z3615⟩,⟨Z486,Z1423,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z669,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u55 (R u40 Z2865 40) 55),Z3985⟩,⟨Z926,Z2064,(R (R Z3198 u61 61) u64 64),Z4057⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1262,Z2333,Z3718⟩,⟨Z544,(R (R Z1471 u31 31) u61 61),(R Z2670 u36 36),Z3933⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 (R u65 Z1694 65) 98),Z2947,Z4008⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3323,Z4074⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4159,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1319 82),Z2367,Z3763⟩,⟨(R Z617 u68 68),Z1506,Z2733,Z3950⟩,⟨Z809,(R Z1793 u103 103),Z2997,Z4025⟩,⟨Z1063,Z2174,Z3452,Z4093⟩⟩,⟨⟨(R u1 Z426 1),(R u123 Z1376 123),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3841⟩,⟨Z647,Z1540,Z2799,Z3967⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1916 34) 40),(R u127 (R u123 Z3062 123) 127),Z4041⟩,⟨(R u82 Z1115 82),Z2255,Z3524,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4129,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1217,Z2309,Z3620⟩,⟨Z519,Z1433,(R u55 Z2601 55),Z3921⟩,⟨(R (R Z695 u6 6) u16 16),Z1649,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3992⟩,⟨Z940,Z2080,Z3220,Z4061⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1274,Z2343,Z3730⟩,⟨Z555,Z1481,Z2690,Z3937⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u98 Z1731 98),(R u123 Z2954 123),Z4013⟩,⟨(R u82 Z1000 82),(R u34 Z2135 34),Z3333,Z4078⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4163,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u82 Z1328 82),Z2371,Z3774⟩,⟨Z622,Z1516,(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z816,(R (R Z1850 u68 68) u104 104),Z3010,Z4029⟩,⟨Z1070,(R (R Z2196 u47 47) u59 59),Z3463,Z4097⟩⟩,⟨⟨(R u65 Z443 65),(R Z1388 u95 95),Z2511,Z3859⟩,⟨Z652,Z1546,(R u63 (R u55 Z2808 55) 63),Z3971⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3087,Z4045⟩,⟨(R u55 Z1142 55),Z2262,Z3572,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1231 u72 72),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z529,Z1442,(R u123 Z2622 123),Z3925⟩,⟨Z713,(R (R Z1657 u95 95) u128 128),Z2922,Z3996⟩,⟨Z960,Z2089,(R (R Z3224 u125 125) u128 128),Z4065⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4151,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z1286,Z2351,Z3739⟩,⟨Z562,(R (R Z1496 u95 95) u125 125),Z2697,Z3942⟩,⟨(R Z771 u95 95),(R u98 Z1739 98),Z2966,Z4017⟩,⟨Z1023,(R u98 Z2151 98),Z3363,Z4082⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z4167,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1337,Z2380,Z3810⟩,⟨Z627,Z1530,Z2776,Z3959⟩,⟨(R Z825 u72 72),Z1867,(R u127 (R u123 Z3045 123) 127),Z4033⟩,⟨Z1075,Z2230,Z3489,Z4101⟩⟩,⟨⟨(R u65 Z450 65),Z1398,Z2539,Z3864⟩,⟨Z657,Z1550,(R u63 (R u55 Z2817 55) 63),Z3976⟩,⟨(R u82 Z906 82),(R u55 (R u40 Z1964 40) 55),(R Z3095 u59 59),Z4049⟩,⟨Z1161,Z2268,Z3579,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4137,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1247,Z2329,Z3661⟩,⟨Z533,Z1447,(R u123 Z2635 123),Z3929⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),Z4000⟩,⟨Z965,Z2112,(R Z3228 u125 125),Z4069⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4155,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1299 18),Z2359,Z3758⟩,⟨(R Z612 u68 68),Z1501,(R u55 Z2704 55),Z3946⟩,⟨(R (R Z776 u95 95) u111 111),Z1763,Z2977,Z4021⟩,⟨Z1051,(R u98 Z2160 98),Z3427,Z4086⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1366 u31 31) u59 59),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3833⟩,⟨Z633,Z1535,Z2787,Z3963⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u103 103),(R u127 (R u123 Z3055 123) 127),Z4037⟩,⟨(R u82 Z1103 82),(R Z2247 u36 36),Z3498,(R Z4105 u103 103)⟩⟩,⟨⟨Z471,Z1403,(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨Z663,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u63 (R u55 Z2824 55) 63),Z3980⟩,⟨(R u82 Z912 82),(R u40 Z2019 40),(R u123 Z3106 123),(R Z4053 u103 103)⟩,⟨(R Z1178 u119 119),Z2276,Z3595,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4126,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1212,(R (R Z2300 u47 47) u61 61),Z3616⟩,⟨(R Z510 u66 66),Z1425,Z2594,Z3918⟩,⟨Z671,Z1643,Z2898,Z3986⟩,⟨Z934,Z2067,(R (R Z3199 u61 61) u64 64),Z4058⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1267,Z2335,Z3719⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),Z2678,Z3934⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2948,Z4009⟩,⟨(R u18 Z985 18),(R u34 Z2126 34),Z3325,Z4075⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1322 82),Z2368,Z3764⟩,⟨Z618,Z1508,Z2736,Z3951⟩,⟨Z810,(R Z1794 u103 103),Z2998,Z4026⟩,⟨Z1064,(R (R Z2191 u47 47) u59 59),Z3456,Z4094⟩⟩,⟨⟨(R u65 Z434 65),(R u123 Z1382 123),(R (R Z2487 u104 104) u128 128),Z3849⟩,⟨Z648,Z1541,Z2802,Z3968⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1917 34) 40),(R u127 (R u123 Z3063 123) 127),Z4042⟩,⟨(R u82 Z1119 82),Z2256,Z3536,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1223,Z2311,Z3632⟩,⟨Z522,Z1437,Z2604,Z3922⟩,⟨Z700,(R (R Z1654 u95 95) u128 128),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3993 u103 103)⟩,⟨Z948,Z2083,Z3221,Z4062⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1280,Z2345,Z3733⟩,⟨Z556,Z1490,Z2691,Z3938⟩,⟨Z751,(R u98 Z1732 98),Z2958,Z4014⟩,⟨(R u82 Z1007 82),(R u34 Z2137 34),Z3337,(R Z4079 u103 103)⟩⟩,⟨⟨⟨Z340,Z4164,Z340,Z340⟩,(R u82 Z1329 82),Z2374,Z3793⟩,⟨Z624,Z1527,(R Z2751 u125 125),Z3956⟩,⟨Z819,Z1852,Z3012,Z4030⟩,⟨Z1071,(R Z2218 u111 111),Z3465,Z4098⟩⟩,⟨⟨(R u65 Z446 65),Z1394,Z2525,Z3860⟩,⟨Z653,Z1547,(R u63 (R u55 Z2811 55) 63),Z3972⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2265,Z3574,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1234 u72 72),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z530,Z1443,Z2624,Z3926⟩,⟨Z716,Z1659,(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨Z961,Z2097,(R (R Z3225 u125 125) u128 128),Z4066⟩⟩,⟨⟨⟨Z194,Z4152,Z194,Z194⟩,Z1288,Z2356,Z3741⟩,⟨Z564,(R (R Z1497 u95 95) u125 125),Z2699,Z3943⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1740 98),Z2968,Z4018⟩,⟨Z1026,(R u98 Z2152 98),Z3412,Z4083⟩⟩,⟨⟨(R u1 Z408 1),Z1341,Z2435,Z3816⟩,⟨Z628,Z1532,Z2781,Z3960⟩,⟨(R Z827 u72 72),Z1875,(R u127 (R u123 Z3049 123) 127),Z4034⟩,⟨(R u18 Z1081 18),Z2233,Z3491,Z4102⟩⟩,⟨⟨(R u65 Z452 65),Z1399,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z658,Z1551,(R u63 (R u55 Z2820 55) 63),Z3977⟩,⟨(R u82 Z907 82),(R u55 Z1970 55),(R (R Z3096 u59 59) u64 64),Z4050⟩,⟨Z1167,Z2269,Z3589,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1248,Z2330,Z3697⟩,⟨Z539,Z1464,(R Z2643 u119 119),Z3930⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u123 Z2940 123),Z4005⟩,⟨Z966,Z2114,Z3317,Z4070⟩⟩,⟨⟨⟨(R (R Z218 u6 6) u7 7),Z4156,(R (R Z218 u6 6) u7 7),(R (R Z218 u6 6) u7 7)⟩,(R u18 Z1303 18),Z2361,Z3759⟩,⟨(R Z613 u68 68),Z1502,Z2706,Z3947⟩,⟨Z804,Z1764,Z2978,(R Z4022 u103 103)⟩,⟨Z1052,(R u98 Z2161 98),Z3432,Z4090⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1367 u31 31) u59 59),(R (R Z2483 u104 104) u111 111),Z3835⟩,⟨Z634,Z1536,Z2788,Z3964⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1901 u103 103),(R u127 (R u123 Z3056 123) 127),(R Z4038 u103 103)⟩,⟨(R u82 Z1107 82),Z2250,Z3500,(R Z4106 u103 103)⟩⟩,⟨⟨Z472,Z1404,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z664,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u55 Z2826 55) 63),Z3982⟩,⟨(R u82 Z914 82),(R u40 (R u8 Z2020 8) 40),Z3111,Z4054⟩,⟨(R (R Z1179 u95 95) u119 119),Z2283,Z3596,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,(R (R Z2302 u47 47) u61 61),Z3618⟩,⟨Z512,Z1426,Z2598,Z3919⟩,⟨(R (R Z693 u6 6) u16 16),Z1644,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3987⟩,⟨Z935,Z2070,(R (R Z3200 u61 61) u64 64),Z4059⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4144,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1268,Z2339,Z3722⟩,⟨Z550,Z1478,Z2679,Z3935⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u123 Z2952 123),Z4010⟩,⟨(R u82 Z997 82),(R u34 Z2128 34),Z3327,Z4076⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1323 82),Z2369,Z3765⟩,⟨Z620,Z1509,(R (R Z2747 u119 119) u125 125),Z3952⟩,⟨Z813,(R u98 Z1827 98),Z3003,Z4027⟩,⟨Z1065,(R (R Z2193 u47 47) u59 59),Z3460,Z4095⟩⟩,⟨⟨(R u65 Z437 65),(R u123 Z1383 123),Z2488,Z3854⟩,⟨Z650,Z1542,Z2804,(R Z3969 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R u123 Z3068 123),Z4043⟩,⟨(R u82 Z1120 82),Z2257,Z3553,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4131,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1226,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z524,Z1438,(R u55 Z2606 55),Z3923⟩,⟨Z701,(R (R Z1655 u95 95) u128 128),(R (R Z2911 u104 104) u128 128),(R Z3994 u103 103)⟩,⟨Z949,Z2086,Z3222,Z4063⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4149,(R Z139 u68 68),(R Z139 u68 68)⟩,Z1283,Z2348,Z3735⟩,⟨Z557,(R Z1494 u95 95),Z2692,Z3939⟩,⟨Z752,(R u98 Z1735 98),(R Z2963 u125 125),Z4015⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),Z3339,(R Z4080 u103 103)⟩⟩,⟨⟨⟨Z343,Z4165,Z343,Z343⟩,(R u82 Z1331 82),Z2375,Z3794⟩,⟨Z625,Z1528,(R (R Z2752 u119 119) u125 125),Z3957⟩,⟨Z822,Z1854,Z3013,Z4031⟩,⟨Z1072,Z2223,Z3467,Z4099⟩⟩,⟨⟨(R u65 Z447 65),Z1395,Z2537,Z3861⟩,⟨Z654,Z1548,(R u63 (R u55 Z2814 55) 63),Z3974⟩,⟨(R u82 Z902 82),(R u40 Z1959 40),(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨Z1156,Z2266,Z3575,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4135,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1235,(R Z2327 u125 125),Z3642⟩,⟨Z531,Z1444,(R u123 Z2628 123),Z3927⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),Z3998⟩,⟨Z962,Z2102,(R (R Z3226 u125 125) u128 128),(R Z4067 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1296 18),Z2357,Z3745⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2700,Z3944⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),Z2971,Z4019⟩,⟨Z1038,(R u98 Z2154 98),Z3413,Z4084⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1363 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3823⟩,⟨Z630,Z1533,Z2782,Z3961⟩,⟨(R Z829 u72 72),Z1886,(R u127 (R u123 Z3050 123) 127),Z4035⟩,⟨(R u18 Z1083 18),Z2235,Z3495,(R Z4103 u103 103)⟩⟩,⟨⟨Z455,Z1400,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z659,Z1552,(R u63 (R u55 Z2821 55) 63),Z3978⟩,⟨(R u82 Z909 82),(R u40 Z2013 40),(R u123 Z3101 123),Z4051⟩,⟨(R Z1176 u95 95),Z2270,Z3591,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1251,Z2331,Z3704⟩,⟨Z541,(R (R Z1469 u31 31) u61 61),Z2647,Z3931⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),(R u123 Z2941 123),Z4006⟩,⟨Z967,Z2115,Z3318,Z4072⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4157,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1311,Z2363,Z3760⟩,⟨(R Z615 u68 68),Z1503,(R u55 Z2716 55),Z3948⟩,⟨Z806,(R Z1769 u36 36),Z2991,Z4023⟩,⟨Z1053,(R u98 Z2163 98),Z3434,Z4091⟩⟩,⟨⟨(R u1 Z421 1),Z1369,(R (R Z2484 u111 111) u128 128),Z3837⟩,⟨Z645,Z1538,Z2793,Z3965⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R u127 (R u123 Z3057 123) 127),Z4039⟩,⟨(R u82 Z1109 82),Z2252,Z3505,(R Z4107 u103 103)⟩⟩,⟨⟨(R Z483 u2 2),Z1413,(R u98 (R u82 Z2583 82) 98),Z3876⟩,⟨Z665,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u55 Z2829 55),Z3983⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u8 Z2021 8) 40),(R Z3123 u128 128),Z4055⟩,⟨(R (R Z1180 u95 95) u119 119),Z2285,Z3613,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1215,Z2307,Z3619⟩,⟨Z518,Z1432,(R u55 Z2600 55),Z3920⟩,⟨(R Z694 u16 16),Z1646,(R (R Z2907 u119 119) u128 128),Z3988⟩,⟨Z937,Z2076,(R (R Z3201 u61 61) u64 64),Z4060⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1273,Z2341,Z3724⟩,⟨Z551,Z1479,Z2680,Z3936⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1730 98),(R u123 Z2953 123),Z4012⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3328,Z4077⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1325 82),Z2370,Z3773⟩,⟨Z621,Z1510,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨Z815,(R u98 Z1839 98),Z3004,Z4028⟩,⟨Z1069,(R (R Z2195 u47 47) u59 59),Z3462,Z4096⟩⟩,⟨⟨(R u65 Z440 65),(R u123 Z1387 123),Z2499,Z3858⟩,⟨Z651,Z1545,Z2805,Z3970⟩,⟨(R u18 Z890 18),(R u98 Z1936 98),Z3071,Z4044⟩,⟨Z1129,Z2261,Z3564,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4132,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1229 u72 72),(R Z2324 u111 111),Z3637⟩,⟨Z528,Z1439,(R u55 Z2613 55),Z3924⟩,⟨Z704,(R (R Z1656 u95 95) u128 128),Z2912,Z3995⟩,⟨Z950,Z2088,Z3223,Z4064⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4150,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,Z1285,Z2349,Z3737⟩,⟨Z558,(R (R Z1495 u95 95) u125 125),Z2693,Z3940⟩,⟨Z755,(R u98 Z1736 98),Z2965,Z4016⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z3341,Z4081⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z4166,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u82 Z1332 82),Z2377,Z3799⟩,⟨Z626,Z1529,Z2753,Z3958⟩,⟨(R Z824 u72 72),Z1866,Z3015,Z4032⟩,⟨Z1074,Z2229,Z3488,Z4100⟩⟩,⟨⟨(R u65 Z449 65),Z1397,Z2538,Z3863⟩,⟨Z656,Z1549,(R u63 (R u55 Z2815 55) 63),Z3975⟩,⟨(R u82 Z903 82),(R u55 (R u40 Z1961 40) 55),(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨Z1158,Z2267,Z3578,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4136,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1236,(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z532,Z1445,(R u123 Z2629 123),(R Z3928 u103 103)⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),Z3999⟩,⟨Z964,Z2103,(R (R Z3227 u125 125) u128 128),Z4068⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4154,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1297 18),Z2358,Z3756⟩,⟨(R Z588 u16 16),Z1500,(R u55 Z2701 55),Z3945⟩,⟨(R (R Z775 u95 95) u111 111),Z1746,Z2972,Z4020⟩,⟨Z1046,(R u98 Z2157 98),Z3417,Z4085⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1364 u31 31) u59 59),Z2474,Z3824⟩,⟨Z632,Z1534,Z2783,Z3962⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,(R u127 (R u123 Z3051 123) 127),Z4036⟩,⟨(R u18 Z1094 18),Z2242,Z3496,(R Z4104 u103 103)⟩⟩,⟨⟨Z459,Z1401,(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨Z660,(R (R (R Z1627 u16 16) u24 24) u31 31),(R u63 (R u55 Z2823 55) 63),Z3979⟩,⟨(R u82 Z910 82),(R u40 (R u8 Z2015 8) 40),(R u123 Z3105 123),Z4052⟩,⟨(R (R Z1177 u95 95) u119 119),Z2273,Z3593,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1260,Z2332,Z3716⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),Z2652,Z3932⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 (R u65 Z1692 65) 98),(R u123 Z2942 123),Z4007⟩,⟨(R u18 Z972 18),(R u34 Z2122 34),Z3319,Z4073⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4158,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1316 82),Z2365,Z3762⟩,⟨(R Z616 u68 68),Z1504,Z2732,(R Z3949 u103 103)⟩,⟨Z807,Z1782,Z2992,Z4024⟩,⟨Z1058,Z2170,Z3439,Z4092⟩⟩,⟨⟨(R u1 Z424 1),(R u123 Z1371 123),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3840⟩,⟨Z646,Z1539,Z2794,Z3966⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1906 34) 40),(R u127 (R u123 Z3061 123) 127),Z4040⟩,⟨(R u82 Z1113 82),Z2254,Z3521,(R Z4108 u103 103)⟩⟩,⟨⟨(R Z484 u2 2),Z1421,(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨Z666,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2859,Z3984⟩,⟨Z917,(R u40 (R u8 Z2031 8) 40),Z3177,Z4056⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3614,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
