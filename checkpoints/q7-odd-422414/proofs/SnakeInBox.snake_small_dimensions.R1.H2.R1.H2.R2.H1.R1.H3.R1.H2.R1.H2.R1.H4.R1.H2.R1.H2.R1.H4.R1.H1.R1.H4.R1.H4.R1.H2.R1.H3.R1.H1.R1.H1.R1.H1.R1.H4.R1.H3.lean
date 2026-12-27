import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087752250) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 62128917192783) (lf 3547567)) (node (node (lf 112710479126669) (lf 16643981408) (lf 112710479126669) (lf 112710479126669)) (lf 16174817457) (lf 51133398278219) (lf 3440961)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 132506789404873) (lf 3277173)) (node (lf 121508719763613) (lf 1745101) (lf 2007157) (lf 133051376877596))) (node (node (node (lf 4764852231) (lf 12885729344) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 12470512450370236071954) (lf 3178773)) (node (node (lf 79174434898054) (lf 138554169589866) (lf 79174434898054) (lf 79174434898054)) (lf 4094074931) (lf 68725987057693) (lf 3359055)) (node (lf 48932092846101) (lf 68723570860085) (lf 129758144512202) (lf 85771570872336)) (node (lf 1288046537603203086) (lf 5973286921) (lf 991287) (lf 16107044894))) (node (node (node (lf 9731907719) (lf 15704342595) (lf 9731907719) (lf 9731907719)) (lf 7315267629) (lf 16443449557) (lf 3522847)) (node (lf 7674638256168252850312) (lf 11437233557518980268054) (lf 12986944727638820388896) (lf 3244381)) (node (lf 32437673631771) (lf 138551351550108) (lf 139104396091597) (lf 138548129792016)) (node (lf 53328528744465) (lf 129206375243915) (lf 136905641107641) (lf 16912449571))) (node (node (node (lf 10403029131) (lf 16241279054) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 118761350283414) (lf 3522863)) (node (lf 14161436819) (lf 66524816023577) (lf 6913024071) (lf 3359083)) (node (lf 102814874558611) (lf 680003) (lf 132506722107568) (lf 138548666662936)) (node (lf 434211) (lf 13758980237) (lf 139104597410012) (lf 102266795671606)))) (node (node (node (node (lf 9518817198302440800262) (lf 12483076154) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368201) (lf 53331750395921) (lf 3227913)) (node (node (lf 1171471) (lf 16107044965) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 1558296054712582170) (lf 3547567)) (node (lf 100615582834823) (lf 103916399648939) (lf 15638257865) (lf 3342711)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 112434528969722038816768052) (lf 11677319198))) (node (node (node (lf 9597689991) (lf 133053792796736) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 1744981) (lf 3522841)) (node (node (lf 26940249612303) (lf 136355683172466) (lf 26940249612303) (lf 26940249612303)) (lf 3825639445) (lf 138553297895628) (lf 3539279)) (node (lf 84628054252200188107210772) (lf 68723839311925) (lf 129207784521898) (lf 102264245534736)) (node (lf 35736342749213) (lf 15638012103) (lf 1684412238985478198) (lf 11677319203))) (node (node (node (lf 110511187435657) (lf 16241279043) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349415) (lf 16443416725) (lf 3260709)) (node (lf 1812127763) (lf 100617327796375) (lf 133606435250403) (lf 3473761)) (node (lf 32437539397643) (lf 1441187618913452080) (lf 138554573168844) (lf 100065759117336)) (node (lf 106113677893785) (lf 1679437) (lf 136905573990584) (lf 11677491246))) (node (node (node (lf 11476787339) (lf 827482) (lf 11476787339) (lf 11476787339)) (lf 62125695688721) (lf 66526963769417) (lf 3522871)) (node (lf 46731190542357) (lf 136902151184567) (lf 128108608413863) (lf 3539307)) (node (lf 102265051635850) (lf 1728707) (lf 7852679251) (lf 100066027552796)) (node (lf 30239724199943) (lf 15906611405) (lf 3162371) (lf 12214452278)))) (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 1908913) (lf 132505178546321) (lf 3457291)) (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 102816619585683) (lf 53332555817037) (lf 3260741)) (node (lf 12282159239) (lf 103366643761306) (lf 16712016073) (lf 3375485)) (node (lf 8117414155484147122316) (lf 15503777927) (lf 139104664576213) (lf 548894))) (node (node (node (lf 11208417415) (lf 1597518) (lf 11208417415) (lf 11208417415)) (lf 102266259726474) (lf 7852466261) (lf 3391773)) (node (lf 88520417992841) (lf 1499191) (lf 53332555800657) (lf 3342675)) (node (lf 6789122479188201341064) (lf 95509714816837451367415836) (lf 68726792478765) (lf 9664413712)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 8121131065) (lf 639011))) (node (node (node (lf 1812062219) (lf 16912449603) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 14564352151) (lf 3211559)) (node (lf 5570256915) (lf 100617260679318) (lf 827491) (lf 3162467)) (node (lf 50029859659795) (lf 106115557105825) (lf 13577312604388730732592) (lf 10201186328)) (node (lf 105563922071704) (lf 7315529805) (lf 1711436585663037500) (lf 11677728814))) (node (node (node (lf 13624500363) (lf 16241279066) (lf 13624500363) (lf 13624500363)) (lf 11216124835161333661712) (lf 16711885013) (lf 3473723)) (node (lf 116558434312338) (lf 12953526425) (lf 127558852591782) (lf 3285391)) (node (lf 51131384569883) (lf 696387) (lf 134706483716307) (lf 13087506460)) (node (lf 12282355879) (lf 1504246261309063238) (lf 3227907) (lf 126456051843126)))) (node (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (lf 1044936280432230536) (lf 131955422724240) (lf 3457297)) (node (node (lf 43432789794823) (lf 138553901154406) (lf 43432789794823) (lf 43432789794823)) (lf 102266796662930) (lf 68725987057749) (lf 3211591)) (node (lf 31337759301641) (lf 35738222026797) (lf 1630362445917470762) (lf 3506557)) (node (lf 10551681742394114621454) (lf 7047028807) (lf 138554908754132) (lf 786462))) (node (node (node (lf 13745036271623) (lf 1597536) (lf 13745036271623) (lf 13745036271623)) (lf 3288703019) (lf 14832804051) (lf 3408159)) (node (lf 6493974569610265067656) (lf 3825655831) (lf 1585320401323098192) (lf 3391835)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 110016824881924623227781164) (lf 128652524994576)) (node (lf 35736342732825) (lf 50033081278475) (lf 66528306077785) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 827470) (lf 5033385995) (lf 5033385995)) (lf 96768768688294) (lf 1728711) (lf 3359023)) (node (lf 12013707411) (lf 66524816023607) (lf 1892455) (lf 3178857)) (node (lf 50031738707987) (lf 106115489988768) (lf 132506990739664) (lf 128653061865496)) (node (lf 352291) (lf 7315496973) (lf 139104664527069) (lf 131953073193006))) (node (node (node (lf 9887797121270329483274) (lf 15435874400) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 106114751783057) (lf 16711884953) (lf 3326269)) (node (lf 17044108140551) (lf 1116998273120780440) (lf 62129454243913) (lf 3482023)) (node (lf 121506840682651) (lf 1679555) (lf 134156727894226) (lf 10469810204)) (node (lf 15503646887) (lf 1712209) (lf 3350935) (lf 136351656640566))))) (node (node (node (node (node (lf 155655) (lf 12482887738) (lf 155655) (lf 155655)) (lf 127005875298439) (lf 53331750412305) (lf 3383707)) (node (node (lf 112159850864778) (lf 16912449632) (lf 112159850864778) (lf 112159850864778)) (lf 16174686353) (lf 51133398212635) (lf 3473729)) (node (lf 10256632912558071889926) (lf 1414163272303001626) (lf 16175145191) (lf 3309941)) (node (lf 121506572181645) (lf 116561924391106) (lf 68727597867123) (lf 136349911810076))) (node (node (node (lf 2617434119) (lf 126456722931776) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 16309199059) (lf 3211543)) (node (node (lf 95667176464522) (lf 133057014022256) (lf 95667176464522) (lf 95667176464522)) (lf 3557187605) (lf 105181121517887267174711324) (lf 3408207)) (node (lf 48932092846089) (lf 68723570860077) (lf 129758144512170) (lf 9663922192)) (node (lf 1318945) (lf 99135754527527676485877768) (lf 942183) (lf 16241279006))) (node (node (node (lf 10268778631) (lf 15705071722) (lf 10268778631) (lf 10268778631)) (lf 7315365933) (lf 14564368533) (lf 3178789)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 1859683) (lf 3318163)) (node (lf 50029859676187) (lf 1581121) (lf 138554573168874) (lf 85772107743256)) (node (lf 53330676293657) (lf 128656552321218) (lf 136904835801273) (lf 100067235512366))) (node (node (node (lf 11476770955) (lf 16643981390) (lf 11476770955) (lf 11476770955)) (lf 35737416622125) (lf 1777753) (lf 3178801)) (node (lf 7748434236364146507923) (lf 11511308765289750364184) (lf 6912794663) (lf 3391851)) (node (lf 102814874558603) (lf 811075) (lf 1085497268139327664) (lf 10469228572)) (node (lf 434221) (lf 14832771277) (lf 139104597409980) (lf 105565330604086)))) (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 1908903) (lf 62128917192777) (lf 3260681)) (node (node (lf 43431850270727) (lf 16241279077) (lf 43431850270727) (lf 43431850270727)) (lf 63225475784723) (lf 1558295504352788506) (lf 3178821)) (node (lf 10268893319) (lf 102816351084699) (lf 136905372803273) (lf 3449251)) (node (lf 8117288054694580748428) (lf 12027736542807803314182) (lf 112434676557187076642734132) (lf 12214255646))) (node (node (node (lf 10134610055) (lf 136352327729216) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 5973385299) (lf 3244315)) (node (node (lf 82209907356971112272592904) (lf 138554706460786) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7852204085) (lf 121510263619740) (lf 3162451)) (node (lf 84628054252200188107210760) (lf 35738221912093) (lf 1941613) (lf 105562780467216)) (node (lf 53328528793629) (lf 14564335817) (lf 2039929) (lf 12214255651))) (node (node (node (lf 13490069641) (lf 16241942642) (lf 13490069641) (lf 13490069641)) (lf 26941189349391) (lf 9003002018649834406036) (lf 3309861)) (node (lf 3422740499) (lf 101167352135846) (lf 128658297348290) (lf 3490145)) (node (lf 50029725442059) (lf 1441187618913452064) (lf 1974385) (lf 102264782405656)) (node (lf 106113677893777) (lf 5436448843) (lf 136904768684216) (lf 13087653934))) (node (node (node (lf 13624270987) (lf 15435874394) (lf 13624270987) (lf 13624270987)) (lf 35737416605713) (lf 53332287234073) (lf 3211577)) (node (lf 10182981059645284720658) (lf 12416639129) (lf 127008828350631) (lf 3178861)) (node (lf 102264984453258) (lf 1859779) (lf 64329148424243) (lf 102265050841116)) (node (lf 56628540203047) (lf 14832738445) (lf 3187075) (lf 12214550582)))) (node (node (node (node (lf 1597579) (lf 136351925076026) (lf 1597579) (lf 1597579)) (lf 1515657) (lf 131955422757064) (lf 3244301)) (node (node (lf 25840603750411) (lf 131956831289446) (lf 25840603750411) (lf 25840603750411)) (lf 133603213631667) (lf 68725987057755) (lf 3293509)) (node (lf 819738705199775878) (lf 102816283967642) (lf 1925227) (lf 3391869)) (node (lf 8117414157133615890572) (lf 1035937878814244998) (lf 139104933028053) (lf 1597470))) (node (node (node (lf 13356032135) (lf 737347) (lf 13356032135) (lf 13356032135)) (lf 128655344124075) (lf 5973385237) (lf 3490077)) (node (lf 114909770817679) (lf 3825655859) (lf 53332555800609) (lf 3211609)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 68727060930605) (lf 9664462864)) (node (lf 35736342749201) (lf 1663051) (lf 8121032793) (lf 737315))) (node (node (node (lf 2885804043) (lf 16913031292) (lf 2885804043) (lf 2885804043)) (lf 1360113478899384334) (lf 1777863) (lf 3162411)) (node (lf 5570453523) (lf 1515577) (lf 860261) (lf 3195235)) (node (lf 32437673615371) (lf 106115288670369) (lf 1657386792527724592) (lf 10201284632)) (node (lf 105563922071696) (lf 5436448781) (lf 1711436585662906428) (lf 11677769774))) (node (node (node (lf 7453250302387237781643) (lf 16643981402) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12953460911) (lf 14564368537) (lf 3506491)) (node (lf 116558702747794) (lf 16711688377) (lf 127008761233574) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 696393) (lf 134706483716275) (lf 10469621788)) (node (lf 11745419399) (lf 1504246261309063182) (lf 3260675) (lf 128655075131446)))) (node (node (node (node (lf 4764803079) (lf 12885540928) (lf 4764803079) (lf 4764803079)) (lf 1400875) (lf 1728595) (lf 3490065)) (node (node (lf 43433863667727) (lf 131957099724906) (lf 43433863667727) (lf 43433863667727)) (lf 133053122240658) (lf 53332555767837) (lf 3342663)) (node (lf 48929945346057) (lf 35738222026781) (lf 1630362445917274154) (lf 3539325)) (node (lf 1288047087694594070) (lf 4899528713) (lf 138555110105300) (lf 827422))) (node (node (node (lf 1188989885118226438) (lf 1597541) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 4094009387) (lf 16443416787) (lf 3440927)) (node (lf 7674566190327676371080) (lf 3691405351) (lf 1585320401323098144) (lf 3473755)) (node (lf 1269787) (lf 105565801365660) (lf 139104396091627) (lf 131951059927056)) (node (lf 53328528777241) (lf 58829174300683) (lf 66527500640313) (lf 16107044899))) (node (node (node (lf 5033517067) (lf 15435874382) (lf 5033517067) (lf 5033517067)) (lf 96768768688270) (lf 1728663) (lf 3408175)) (node (lf 12013723795) (lf 66524279136281) (lf 7047274595) (lf 3211625)) (node (lf 50031738707979) (lf 106115221553312) (lf 132506990739632) (lf 131951596797976)) (node (lf 417827) (lf 14027432139) (lf 139104664527037) (lf 133052584837166))) (node (node (node (lf 9887797121271134789642) (lf 15704342624) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 132504104607919) (lf 136903762026649) (lf 3350935)) (node (lf 30238650343447) (lf 1531963) (lf 66528037642313) (lf 3506545)) (node (lf 121508719730843) (lf 1745091) (lf 134156727894194) (lf 126454307012636)) (node (lf 15503515783) (lf 53331750412365) (lf 3449251) (lf 138550679928886))))) (node (node (node (node (node (lf 286727) (lf 12482986042) (lf 286727) (lf 286727)) (lf 1450151) (lf 62127843434513) (lf 3178761)) (node (node (lf 112160656171146) (lf 15435874405) (lf 112160656171146) (lf 112160656171146)) (lf 132504104607889) (lf 1558296054712647754) (lf 3506497)) (node (lf 100615582834835) (lf 1414163272302936090) (lf 136904835915977) (lf 3342709)) (node (lf 121508719730837) (lf 1630279) (lf 68727597867093) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 128655746220096) (lf 4764917767) (lf 4764917767)) (lf 90067113590792198824411146) (lf 16309182611) (lf 3277079)) (node (node (lf 95667176464518) (lf 136355548954736) (lf 95667176464518) (lf 95667176464518)) (lf 7852171315) (lf 139103053717661) (lf 3457359)) (node (lf 84626873552489231146975240) (lf 68723570860061) (lf 129758144315562) (lf 95667175669776)) (node (lf 18144022470681) (lf 14027399367) (lf 942135) (lf 16643981342))) (node (node (node (lf 13490004103) (lf 16107044931) (lf 13490004103) (lf 13490004103)) (lf 7315234829) (lf 16443482325) (lf 3195173)) (node (lf 1543675923) (lf 101717107957911) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 32437539397651) (lf 35738222010417) (lf 131957302051020) (lf 10200793112)) (node (lf 53330676293649) (lf 112163810721930) (lf 136905574121688) (lf 102266258800686))) (node (node (node (lf 13624254603) (lf 16912449614) (lf 13624254603) (lf 13624254603)) (lf 35737416622097) (lf 66526963769429) (lf 3162419)) (node (lf 29138736029715) (lf 12953526455) (lf 128108608643271) (lf 3457387)) (node (lf 85772310036618) (lf 1630403) (lf 1990771) (lf 10469269532)) (node (lf 1315106070263595042) (lf 15906513101) (lf 139104597278908) (lf 12214362166)))) (node (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (lf 1515697) (lf 62128917192721) (lf 3293449)) (node (node (lf 25840603766799) (lf 16643981413) (lf 25840603766799) (lf 25840603766799)) (lf 32439284424723) (lf 1810525) (lf 3195205)) (node (lf 12282175639) (lf 103366643826858) (lf 16712081641) (lf 3187075)) (node (lf 8117414157133615939732) (lf 15503794375) (lf 139104933028083) (lf 12482723870))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 7852433491) (lf 3277083)) (node (node (lf 82209907429036952849072140) (lf 138555109113976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094074901) (lf 138553297895580) (lf 3277139)) (node (lf 84628054252200188107194376) (lf 68723839311917) (lf 68727060930667) (lf 9664225296)) (node (lf 18144022437905) (lf 15638077641) (lf 8121131113) (lf 12482723875))) (node (node (node (lf 1138699) (lf 16643981379) (lf 1138699) (lf 1138699)) (lf 11142049619144025096206) (lf 1777875) (lf 3326245)) (node (lf 5570224147) (lf 101167352135830) (lf 133056343859394) (lf 3514795)) (node (lf 50031738724379) (lf 1441187618913386528) (lf 1657386792527921232) (lf 105563317338136)) (node (lf 106113677861009) (lf 6241755211) (lf 2072701) (lf 11677581358))) (node (node (node (lf 11476885643) (lf 15704342618) (lf 11476885643) (lf 11476885643)) (lf 62126769446957) (lf 66526963769369) (lf 3359035)) (node (lf 86321931657363) (lf 16711622839) (lf 127558852821190) (lf 3244397)) (node (lf 1286173) (lf 598083) (lf 7718199347) (lf 105563585773596)) (node (lf 56628003266567) (lf 15906480269) (lf 3195139) (lf 12214599734)))) (node (node (node (node (lf 1597587) (lf 138550948364346) (lf 1597587) (lf 1597587)) (lf 1908921) (lf 114912656949392) (lf 3293453)) (node (node (lf 43432789794827) (lf 133056342933606) (lf 43432789794827) (lf 43432789794827)) (lf 133602945163411) (lf 53332555816989) (lf 3342661)) (node (lf 1253401) (lf 1548349) (lf 59930564976683) (lf 3416479)) (node (lf 18144022454287) (lf 1646665) (lf 138555110105330) (lf 639006))) (node (node (node (lf 7305658333200028598407) (lf 1597530) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128654538793098) (lf 7852433429) (lf 3522845)) (node (lf 97317584773261) (lf 31339772698647) (lf 53332555735073) (lf 3277145)) (node (lf 7969822190145161576596) (lf 139101174472891) (lf 110016382146554406048989228) (lf 9664503824)) (node (lf 53328528793617) (lf 50033081294923) (lf 8121032761) (lf 786467))) (node (node (node (lf 5033287691) (lf 737358) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 1777815) (lf 3244331)) (node (lf 82814444134824463330082835) (lf 35737953558581) (lf 893029) (lf 3309923)) (node (lf 50029859659787) (lf 106115490054320) (lf 1657386792259289136) (lf 10201333784)) (node (lf 105563922038928) (lf 7315628109) (lf 1711436585126035516) (lf 126455514972206))) (node (node (node (lf 15944059559947) (lf 16912449626) (lf 15944059559947) (lf 15944059559947)) (lf 11879702673) (lf 16711885001) (lf 3522875)) (node (lf 1237015) (lf 136902151184537) (lf 1908841) (lf 3408241)) (node (lf 85837127663781805736280076) (lf 11953940565911115726914) (lf 134706483585203) (lf 10469720092)) (node (lf 15503581351) (lf 1504246261309030414) (lf 3293443) (lf 131953610063926)))) (node (node (node (node (lf 1543626759) (lf 12885639232) (lf 1543626759) (lf 1543626759)) (lf 32438747504683) (lf 63228026200147) (lf 3522833)) (node (node (lf 96216999387275) (lf 133056611369066) (lf 96216999387275) (lf 96216999387275)) (lf 133053390676114) (lf 68725987057741) (lf 3375433)) (node (lf 48932092846103) (lf 68723839311931) (lf 1630361895557480490) (lf 3383707)) (node (lf 1288047087694594062) (lf 5973352521) (lf 991347) (lf 15435874334))) (node (node (node (lf 1188989885655097350) (lf 15435874371) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 7315234859) (lf 14295916693) (lf 3473695)) (node (lf 7674638247921714299016) (lf 3691405335) (lf 1585320401323032608) (lf 3490139)) (node (lf 17044376608787) (lf 138551351550138) (lf 132507057873101) (lf 133050571571216)) (node (lf 53328528777233) (lf 99739700883462732043010058) (lf 136905641238745) (lf 16241279011))) (node (node (node (lf 80396297311661228071944203) (lf 15704342606) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 96768768655502) (lf 14161600663) (lf 3457327)) (node (lf 14161207443) (lf 35737953542169) (lf 7047274567) (lf 3309929)) (node (lf 85231410240267290920763402) (lf 581699) (lf 1085497268139327664) (lf 133051108442136)) (node (lf 811043) (lf 14832738507) (lf 139104664395965) (lf 136351119769646))) (node (node (node (lf 86321394720907) (lf 16107044960) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849681) (lf 136903761928345) (lf 3375425)) (node (lf 30238247673863) (lf 33539064422427) (lf 13282196222757368004680) (lf 3539313)) (node (lf 103914654638229) (lf 1679561) (lf 134156727763122) (lf 128653330300956)) (node (lf 100617059360903) (lf 53331750412361) (lf 3482023) (lf 105565599039546))))) (node (node (node (node (node (lf 548871) (lf 12483035194) (lf 548871) (lf 548871)) (lf 1515687) (lf 62128917192781) (lf 3211529)) (node (node (lf 112160656195725) (lf 15704342629) (lf 112160656195725) (lf 112160656195725)) (lf 1466419) (lf 1558296054712647706) (lf 3522881)) (node (lf 10268893331) (lf 1414162721943142426) (lf 16712016103) (lf 3252619)) (node (lf 121508719730829) (lf 56630151028807) (lf 68727597867061) (lf 286750))) (node (node (node (lf 4765048839) (lf 131954281152576) (lf 4765048839) (lf 4765048839)) (lf 90068884532266470469812234) (lf 1089987672217763986) (lf 3424537)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 4094107701) (lf 139103053652125) (lf 3490127)) (node (lf 84628054144109948558278664) (lf 35738221977629) (lf 1062978719843958954) (lf 100065222246416)) (node (lf 18144022470673) (lf 14564270279) (lf 843831) (lf 16912449566))) (node (node (node (lf 10268844169) (lf 16107724912) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 14832803989) (lf 3227941)) (node (lf 1812111379) (lf 101717107859607) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 50029725442067) (lf 35738221944865) (lf 138554371817676) (lf 95667712540696)) (node (lf 88521223381137) (lf 128656485138570) (lf 136905574121656) (lf 105564793733166))) (node (node (node (lf 10403045515) (lf 786522) (lf 10403045515) (lf 10403045515)) (lf 62126769446959) (lf 53332287332377) (lf 3424567)) (node (lf 29139004497941) (lf 106115288719513) (lf 128108608643239) (lf 3506539)) (node (lf 102265051635858) (lf 1663171) (lf 7852679267) (lf 95667980976156)) (node (lf 1368103) (lf 14027432077) (lf 139104060407996) (lf 13087719478)))) (node (node (node (node (lf 1597575) (lf 131953878499386) (lf 1597575) (lf 1597575)) (lf 1450121) (lf 132505178579089) (lf 3326217)) (node (node (lf 43432789811215) (lf 16912449637) (lf 43432789811215) (lf 43432789811215)) (lf 92487031301390908245950482) (lf 53332555817045) (lf 3227973)) (node (lf 12282159251) (lf 103366643826842) (lf 16175145161) (lf 3219847)) (node (lf 8117414157133615939724) (lf 13490512007) (lf 136905641320661) (lf 12885426206))) (node (node (node (lf 13355835527) (lf 639043) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 6241853525) (lf 3375389)) (node (lf 82209907429036952849072136) (lf 7852236853) (lf 138553297830044) (lf 3293523)) (node (lf 119307817394325) (lf 68723839311901) (lf 68726792478797) (lf 9664315408)) (node (lf 35736342749209) (lf 15638143177) (lf 8121131097) (lf 12885426211))) (node (node (node (lf 1006739467) (lf 16644595832) (lf 1006739467) (lf 1006739467)) (lf 1360113478899417126) (lf 14564352199) (lf 3162407)) (node (lf 3422773267) (lf 101167352037526) (lf 133056612294850) (lf 3539297)) (node (lf 32437673615379) (lf 1441187618644951072) (lf 1657386792527921200) (lf 13087473688)) (node (lf 88521156264080) (lf 7315497035) (lf 1711436585663037532) (lf 11677679662))) (node (node (node (lf 13624369291) (lf 16107044954) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 12691900403601361141784) (lf 3391803)) (node (lf 117108525703317) (lf 136901614297241) (lf 127558852821158) (lf 3309933)) (node (lf 33537051025421) (lf 630851) (lf 13651113095330339110962) (lf 10469531676)) (node (lf 10847144912192639614982) (lf 8707854109071898132620) (lf 3219847) (lf 12214640694)))) (node (node (node (node (lf 106662426919046) (lf 12885450816) (lf 106662426919046) (lf 106662426919046)) (lf 1908873) (lf 131955422757008) (lf 3326221)) (node (node (lf 25840603750407) (lf 136354877866086) (lf 25840603750407) (lf 25840603750407)) (lf 133603213598867) (lf 68725718605853) (lf 3162439)) (node (lf 31337759301653) (lf 35738222026805) (lf 1630362445917470794) (lf 3473789)) (node (lf 17044242358287) (lf 5973286983) (lf 136355885498580) (lf 737310))) (node (node (node (lf 1122313) (lf 786499) (lf 1122313) (lf 1122313)) (lf 128655344099466) (lf 14564368595) (lf 3359007)) (node (lf 114909770817677) (lf 3825655847) (lf 53332287299617) (lf 3359067)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 53330676293663) (lf 58829979639883) (lf 8120901689) (lf 15435874339))) (node (node (node (lf 2885902347) (lf 786510) (lf 2885902347) (lf 2885902347)) (lf 792729753094504590) (lf 14564253847) (lf 3326251)) (node (lf 10403094675) (lf 35737953558553) (lf 958565) (lf 3342691)) (node (lf 50031738740763) (lf 106115490054304) (lf 132507057856721) (lf 126454038577176)) (node (lf 319523) (lf 6241755149) (lf 14020088509751603462204) (lf 128654538260526))) (node (node (node (lf 24740957921293) (lf 827488) (lf 24740957921293) (lf 24740957921293)) (lf 16174686383) (lf 14564270233) (lf 3277117)) (node (lf 17044108140563) (lf 16711622809) (lf 66528037642343) (lf 3457393)) (node (lf 88521223397525) (lf 1646787) (lf 133605898215603) (lf 10469769244)) (node (lf 12282290311) (lf 1504245711217672206) (lf 3326211) (lf 133053121708086)))) (node (node (node (node (lf 2617368583) (lf 12885688384) (lf 2617368583) (lf 2617368583)) (lf 32438747488267) (lf 63228026183699) (lf 3424531)) (node (node (lf 96216999387271) (lf 136355146301546) (lf 96216999387271) (lf 96216999387271)) (lf 3825639475) (lf 53332555702301) (lf 3162443)) (node (lf 31337759285257) (lf 33539064504349) (lf 130307900334251) (lf 83572547584016)) (node (lf 1288047087694561294) (lf 7047159881) (lf 991335) (lf 15704342558))) (node (node (node (lf 84122371432583) (lf 15436636262) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 14832836821) (lf 3490079)) (node (lf 7674638256168252850316) (lf 3691307031) (lf 1585320401054597152) (lf 3539291)) (node (lf 17044376608779) (lf 138551150198940) (lf 139104127639757) (lf 136349106503696)) (node (lf 53330676293661) (lf 99740291233316286277107722) (lf 136905641238713) (lf 16643981347))) (node (node (node (lf 9597722763) (lf 16107044942) (lf 9597722763) (lf 9597722763)) (lf 96218677297294) (lf 1630359) (lf 3506479)) (node (lf 12013756563) (lf 66524816023605) (lf 7047274535) (lf 3342697)) (node (lf 85232590957988797898440714) (lf 614467) (lf 132506990543024) (lf 136349643374616)) (node (lf 368675) (lf 15906480331) (lf 139104127525053) (lf 138550143057966))) (node (node (node (lf 112710479093899) (lf 16241279072) (lf 112710479093899) (lf 112710479093899)) (lf 12953460881) (lf 1117012018828214424) (lf 3408193)) (node (lf 30238650327059) (lf 11584825526706189451290) (lf 136905372803303) (lf 3391859)) (node (lf 103914654638221) (lf 1745097) (lf 133605831098546) (lf 131951865233436)) (node (lf 127005875364007) (lf 62127843434569) (lf 3514795) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22be39982690fa1 0x1f1a458c4d50a6d 0x1caa459c26904de 0x22ce459872504ce) (w 0xe0a45ac40107e1 0x1c7431b48b78756 0x66c45dc67d1173 0x21e427b8880917b)) (q (w 0x23062368756917f 0xd32461c71d0cf9 0x11b43ad48c59176 0x66a463c8a510fa) (w 0x204c0db88c982ae 0x1a1a465c8730f4a 0x23361a786878c02 0x230644b88c110f1))) (q (q (w 0x18fc1a785ff0d09 0x234609d830e919f 0xe0a469c4c909d9 0x1c7432c48d588ee) (w 0x23660db84be91af 0x67c46dc8b90d89 0x237e38e866c91bb 0x1b0c32548e18d8a)) (q (w 0x238e1ba81e50d26 0xb32472c1c5097d 0x23a616888e7840e 0x1482475c8c30cb1) (w 0xb32476c36706d6 0xf6c45b48ef85a6 0x23ce38e86f291e3 0x190247ac0df0afd)))) (q (q (q (w 0x1c1c37646418c02 0x14de1ba85370d1e 0x97a30dc6cd0c35 0x86c18848f78456) (w 0x674128813b11f3 0x180c31b865911f7 0x4240fe82ce91fb 0x24062b8852091ff)) (q (w 0xd3a481c8d70de5 0x12543bf490584ce 0x1be431e490790de 0xc6c3ba49098cba) (w 0x3d4166490b8696 0x243e0f382d0921b 0x6dc488c1570339 0x167c2d087f09227))) (q (q (w 0x1fe42d38896922b 0x8841284917922a 0x246e3c4878d1233 0x24760db81b30e65) (w 0xd3c25f85bb0aa9 0x16ee33e86c50de6 0x21aa48fc297002d 0x16742cf88710992)) (q (w 0x190c38686649243 0xd22147c1e5051e 0xc842e84665863a 0xe941c949238b0e) (w 0x96c0358524924b 0x24a6484819c924f 0xd2c0ce831511a1 0x180c2fe867d0c7a))))) (q (q (q (q (w 0x67a32cc6590cba 0x19f2468c1b101f6 0xd2c180892b91be 0x207a496c1b7063a) (w 0x14ec2ac492f8392 0x24ce0ff84ee9263 0x15f249ac4790b95 0x14ec29049378b1a)) (q (w 0xd3445d819e9273 0x20b419988149277 0xce419b87fc927b 0x1c54363493d927a) (w 0x250625e893f8e26 0x17be2f786b308dd 0x1b2a359c6030e21 0x251634289438d9a))) (q (q (w 0x1be43524947897a 0x2526140835a8d4b 0x197c353c6cd0d4d 0x17ee2fd86669297) (w 0x664333c8db0979 0x1c4c38a867e8333 0x253e38e86b6929b 0x17fc33949518d8a)) (q (w 0x255638a866e92a7 0x254c35e49578c72 0x256641a801692a7 0x5a4adc94f0e21) (w 0x206400b495d90a6 0x258641c801692bf 0x1e7a4b1c801002d 0x11cc46a49658442)))) (q (q (q (w 0x259e4a2834c91ab 0x94c32ec5fd0cb9 0x440b349698d06 0xa1c181416782d2) (w 0x18de479863682d3 0x25ae2aa86010df9 0x218c4b6c5a10fd1 0x25c63f3801692df)) (q (w 0x1c4a4b9c6010cc1 0x17fc31f49758e2a 0x25de23c85c88c7f 0x22024bcc2f50b1a) (w 0x25ee3f6881f05b2 0x794335870f0c89 0x25f634583748cd7 0x25fe3c585a10f49))) (q (q (w 0x17e60f285f90c99 0x172a326c58d0b91 0x1b418649818416 0x235c3624983861e) (w 0x1f441148960930b 0x26261158258930f 0x20a24c5c22b0a49 0x263e415898d8b3a)) (q (w 0x26463f185a11055 0x1fb44c9c5a11101 0x17fc36584bd132b 0x265e13d83548bff) (w 0x148a359c6b30d41 0x7fc12e49998992 0x267638e86a09337 0x26861fa899f8d8a)))))) (q (q (q (q (q (w 0x1c5435c49a3897a 0x226427f88a6934b 0x26a62c685c4934f 0xfd44d5c6a50c79) (w 0x26be2a0855e935b 0x26c60fa850309e1 0x17be1ba85ef0d19 0x97a4d9c1ff09e1)) (q (w 0xc6c3c249b583fe 0xc6c3bd49b7863a 0xc6c40849b99016 0xdac27949bb8f02) (w 0x233c0cf49bd86ca 0xb8e33582e2937f 0x1f2c00b466b911a 0x270e41880169383))) (q (q (w 0x27163bb814310cd 0x271e1298909033d 0x1582492c9250ac1 0x9cc12e49c98416) (w 0x1dea4e6c1f11397 0x273e405879d0282 0x41608282910599 0xeae1d583af0ac1)) (q (w 0x15544e8c5fd0ded 0x220c24b886693a7 0xf942a449d58eee 0x276638e86e093af) (w 0x276e19282210609 0x2e24eec265069d 0x1b824efc06300d2 0x230c37049e191e6)))) (q (q (q (w 0xd2a4f1c34b1187 0x21aa4f2c5d3129a 0x1c424f3c7eb03d6 0x19f41a549e993b2) (w 0x27b638685e893d7 0x27be0f280090c86 0x157a37fc7150dfd 0x110c07949f184c2)) (q (w 0x944475834c93e7 0x27de132831d13eb 0x17a62f585e90011 0x146a2f5c46d0981) (w 0x25d437a46e18dc2 0x1b8630186e093f3 0x19bc4fdc7150cb5 0xb5c16c875e8cdf))) (q (q (w 0x204c11087dc93fb 0x1f0c16c87c693ff 0x280e18a88f89403 0x1752300c6010ce9) (w 0xc942e946758a56 0x1b40378528940b 0x1a40358528940f 0x282e16c834e9413)) (q (w 0x1a0a350c8f30d41 0x111425545fd8bfa 0x17f62fe86f691e7 0x94237bc53b0bc1) (w 0x11042cb4a0d8112 0x284637c86e4941f 0x146a509c20504b5 0x1c543714a158442))))) (q (q (q (q (w 0x28661728354942f 0x179a50dc27504b9 0x18041804a1d8a56 0x28862808558943f) (w 0x1b8a481c90304a1 0x11142f346e393f6 0x1a2c38686aa93f7 0x1a7e386869e8d57)) (q (w 0xef61ba83bd0d16 0x154a511c3350bc9 0x15844134a2584c2 0x1f64132873a944f) (w 0x28ae12382671453 0x1752514c8b31451 0xb6c4154a2d8a5a 0x28be296855285b7))) (q (q (w 0x157a518c43f0705 0x27c2519c5590422 0xa1c16849f18a56 0x28de2cc85c4946b) (w 0x171251cc4f50431 0x172a51dc4f50b02 0x28fe1698a3d89ea 0x29062e282150b91)) (q (w 0x154a521c2110b95 0x25ac3304a459206 0x1d3e3a780168cc3 0x180e30187110ba9) (w 0xdd400489ed0d15 0xa2414689ee8d17 0x27b62ee859a92d7 0x291e1ac820d06ad)))) (q (q (q (w 0xc4a524c29305a1 0x12c1c14a4b8526 0x29364b384ba8097 0x12b62568381095d) (w 0x1bea257c40d097d 0xa4c4744a4f8d9a 0x294e222857894a3 0x295628884750b89)) (q (w 0x295e1f183eb0179 0x5a52cc27904b5 0x238a52dc10f0222 0xb7c21a83d9048a) (w 0x5cc0ba85d30baa 0x19f431787110696 0x66c46d84ba848b 0x2976149857e87b3))) (q (q (w 0x1a2a52fc7150c71 0x912530c3b50772 0x9160d4832f0286 0x165a531c32f0695) (w 0xfa42a34a658aea 0x121430186b694cf 0x29a6140855a8c07 0x10041f9899f0971)) (q (w 0x29b6296851694d7 0xd5a537c4ff0ac1 0xc743fd4a718392 0x297e52f86b894e7) (w 0x29d60ab84891192 0x29de1db81430911 0x1aea53cca670ab1 0x12fa372c6e50df2))))))) (q (q (q (q (q (q (w 0x29f60ce8a7b91b6 0x66a53fc08f0806 0xd9c1e24a818282 0x2a1624984889507) (w 0x12ea509ca1304bd 0x2a262438a8792a2 0x15ea365ca4f0d95 0x82c2794a4f8526)) (q (w 0x1324546c4ed1517 0x12fc4cf83f0951f 0x2a4e2d087c29523 0x290254ac3150621) (w 0x1f7254bc58f08e2 0x66a549ca971526 0x10042a64a7b94f6 0x1f0c2d387d49533))) (q (q (w 0x2a761178a4a9537 0x1f7454fc59f0fa9 0x13ba551ca971543 0x2a9e0fc8aa58a06) (w 0x13242bc85910a92 0xff425f4aa98702 0x2ab623684ba9557 0x2a4e5498aa91545)) (q (w 0x1f72551c4010fb1 0x1b1c25d4aa98b3e 0x296c1c98460955f 0x2ace19b87669563) (w 0x2ad624984950fbe 0x7dc55bc2eb059d 0x2aee1998a709573 0x29c234ac69506e9)))) (q (q (q (w 0x4343a34abd8672 0x25364a685d4957f 0x2b0618e81c30696 0x1b14561c3f90979) (w 0x2b1e117891e958b 0x2b2614c80110461 0x298a565c2f106b5 0x19a2566c6cf0d0e)) (q (w 0xc9418146698d12 0x153436584b8959f 0x1c5438985d495a3 0x2b56350854c95a7) (w 0x172a56bc28106a9 0x12e456cc4f508c6 0x2b6e3e684010a9a 0x68c13080bf0e49))) (q (q (w 0x172a054c0890152 0x10042a94add85da 0x1b1c37a8ada95bf 0x173c17687130e2a) (w 0x1f7c2bc85810b36 0x118c27a8ad095b7 0x2aa452082ed0b8e 0x2b6c2b987cd0802)) (q (w 0x1f543ec852b1536 0x14fc3ef84930a7a 0x2a6e3e58a930706 0x22ca56dc4630975) (w 0x172c10982f30186 0x13d427b82610fba 0x15342a981a308c6 0x1f3420084bd0972))))) (q (q (q (q (w 0x1c4c38a86c70dea 0x2a6c2be85810b9e 0xfb41f2852b0926 0x1f7c29e87d50fb2) (w 0x1f2c54983830a7e 0x2b2237ac7cf0fa2 0x13bc01981f9158e 0x14a42cd850709da)) (q (w 0x1bd426485790afe 0x2a4c1c183df0a7e 0x254425e46f58f96 0x2a4e17682cc8e27) (w 0x116c2268a410aea 0x167c2d387dd0f86 0xb3a54dc7d50dea 0xa145654ae1841a))) (q (q (w 0x6c43e387250e8e 0x2b8e0d181b7036a 0x172a06ec0dd0599 0x2b9628384ef040e) (w 0x141c573c1f909dd 0x1a3e347837495d3 0x173a575c4c915c9 0x16bc576c54d13f2)) (q (w 0x13d42a64aef8b66 0x2a3422c86f495e3 0x171237aca9b0992 0x55c3e24a9b89fe) (w 0x2bd62c685e095e7 0x149257bc6c50979 0xb3257cc21b0766 0xc1a57dc57d0b82)))) (q (q (q (w 0x2b1c3e28afd82ae 0xe4c2308afb050e 0x1f0c3e787890f96 0x2bfe10d87d50b4e) (w 0x292457d803308c1 0xba43e34b018526 0xc14143831d059a 0x2c043e28157060e)) (q (w 0x1f0c3e7878915fe 0x2bfe10d87d50b4e 0xcc581c2ef059d 0x6c423087470726) (w 0x1b1425c84bd08c6 0x1f2c57f866d0e3a 0x1f542d387c30f12 0x19b63e787d10926))) (q (q (w 0x15cc17689810595 0x149433684551482 0x1f3420086f50a42 0x169c3e187d90fa2) (w 0xa5457d4aff8faa 0x2ac652d8ab1002e 0x22d4231838508c1 0x1c5436286a30972)) (q (w 0x122435b86b90e3a 0x2ac458087c502ae 0x2bfc1d983c114b6 0x1f3c3c487cb0926) (w 0x1f643e887cd0802 0x1ade3ea85a70f86 0x12e410d88e10601 0xa4c23185250f8a)))))) (q (q (q (q (q (w 0x12341ee8315050e 0x2bd42f1857d1482 0x1f0c35b87df0b1a 0x10043ea86f50b4e) (w 0x1ade3ec87d10f9a 0xe0a35cc4551301 0x1c9235bc7cb0d6e 0x55c244471d838a)) (q (w 0x1a4e349837491c3 0x15e235bc6b71541 0x103c2af4aa18b36 0x2bee28685589563) (w 0x2c0657a8aff87c6 0x23c1f9899f0979 0x2c1e20181b5160b 0x296c0cc822f15e5))) (q (q (w 0x19b40da808f01ea 0xf6c20785250e4a 0x169c3e18afb07f2 0x1adc58087df0926) (w 0x1f3437a87cb0706 0x6663e887890faa 0x55c0a18ab30f89 0x1f540cc8aa88cdb)) (q (w 0x1aae35583748333 0x1f3a35bc9a1097d 0x1b3435e41998332 0x66654b81988d7b) (w 0x12ea52dc0ef0895 0x1c41e24ab3959a 0x2afa566c5230a42 0x28063e38a0105c2)))) (q (q (q (w 0x123424985e10fbd 0xe1407a8460957f 0x1f540cc8aa895e7 0x2aa635383f48333) (w 0x8c2580c21506a9 0x1f2c1e24b098612 0x14844cc838100e2 0xf160cc86f50992)) (q (w 0x141c276845315c9 0x179c586caa11617 0x26642bf80711612 0x1f2c1e2838307ba) (w 0x66437a84c90a42 0xf1627f85588333 0xd3a587c08f0339 0xc41654b1185ae))) (q (q (w 0x26b40ce4b13859a 0x243a58ac08f135b 0xba42e4490f81ea 0x13361b584cc962f) (w 0x109a58cc0d901e5 0xd941c9442786d2 0xf0e1b383c28727 0x23c21e3c367078d)) (q (w 0xd0c51448f186ce 0x27b622289ec9453 0xefa1c5c35d0715 0x76411343bf86be) (w 0x13f626984fc844f 0x16222c5c4d70b15 0x135429c458989ae 0x14d626a85348a73))))) (q (q (q (q (w 0x892210c3610841 0x75c0f7422583b2 0x131e0ee84c683df 0x2ae2262c1dd0989) (w 0x76c14741098212 0x19ae3df866a851f 0x2492530c35f14c1 0x17d4004492586ca)) (q (w 0x17de2fb80088beb 0x222f6c5ed0011 0x17cc00445f18be2 0x176308805c8013) (w 0x79206ac61f01a9 0x19140f245f38c86 0x187e32381e48c23 0x792321c64903c9))) (q (q (w 0x1a341ba41e58c96 0xdd634883748c8b 0x16a21d1c69d0745 0x1c5431845a98e12) (w 0x189e38586268c63 0x186206ac70b01a9 0x1be402e46198df2 0x18ce366863280bb)) (q (w 0x18a230ec6890c39 0x1a2431a46298d12 0x191e38686d08c6b 0x193a324c70d0d2d) (w 0x1c34329464b8e1a 0x194e38786d28c9f 0x18422f6c70f0bd9 0x1c3c32246118e1e)))) (q (q (q (w 0x182638386088c8b 0x187a2f8c7070be1 0x1c1c347461f8e0e 0x182e378860a8d13) (w 0x190a004c6f10011 0x1bc41ba46438de2 0x1836361860c86eb 0x1aba30ac6c30c29)) (q (w 0x1b0c2fa468d8d86 0x1a3e36186928beb 0x185a307c67b0c1d 0x19ec32b46178cf6) (w 0x19e633d86788caf 0x131a2fbc67b0bed 0xd8c26244c786c6 0x131e26884c6898b))) (q (q (w 0x132a262c4d10989 0x10ec532467b86d6 0x1a4e1b580168d23 0x5a34bc793002d) (w 0x212c00b469d907e 0x1b0e42380168d5f 0x5a366c771002d 0x6d453f46d19086)) (q (w 0x1bc64d286a28da7 0x2b3a37cc5471465 0xfa42af4707829a 0x1c2e03682348e13) (w 0x1c36187806d02c9 0x146a387c2350625 0x1144166471585fa 0x122428a85d68ee3)))))))) (q (q (q (q (q (q (q (w 0x25544d28975060a 0x299652f819c8baf 0x15fa529c43914a5 0x67253fc57b0876) (w 0x2b3e1fb8ab99356 0x17e258dca5f0915 0x163c54d4b1d865a 0x2c86170834a963f)) (q (w 0x154a591c49714ed 0x130c28b4b2593a2 0x25364a6834c964f 0x1b5a594c59b0af9) (w 0x8d2595c4c70bee 0x17dc3584b2d80d2 0x2cc620d857c965f 0x7e45244b33850e))) (q (q (w 0x2ae655c83f2966b 0x29e259bc08f080a 0xa1c4774b3989fe 0x14ac130894c91df) (w 0x253627f85590ac2 0x270259dca170a2d 0x270259ec10f0222 0x8141654b3f8722)) (q (w 0x98418a83589683 0x2d1620f8a609687 0xfc25a3c6870695 0x14b41db85cf0d66) (w 0x2cee59d86a28d67 0x180e29683b70c05 0x2d262ea852b0abd 0x121a5a5c59d0fb9)))) (q (q (q (w 0x15ae2e987070ad6 0xfc2383c8bb0695 0x1f52350c54d0d42 0x11240c64b4d8b46) (w 0x19b40a185e50ece 0x14ac5124b4f8276 0x2d462958520944b 0x15325a9c3370bc9)) (q (w 0x5a5aac5e10a56 0xa1c4864b57805a 0x14d434786ee96b3 0x2c3a5adc2430ddf) (w 0x14b42a64b5d8282 0x2d862a285e096bf 0x17225b1c157161d 0x15aa5b2c2d30b02))) (q (q (w 0x15522b5c497029a 0x172a5b3c34f0bfa 0x125c2434b6985d2 0xb9c5384b6b8286) (w 0x2db62cb85e094e3 0x164455f86f50a89 0x2cba5b7c7cb0706 0x88c06884210042)) (q (w 0x1f14242848907e6 0xa4c1db851d07e2 0x15e42be87d70986 0x16843e184230332) (w 0x1b144ce894f13b2 0x10a42c88b6f0972 0x1ea43e487cb0706 0x1f6420087db0fba))))) (q (q (q (q (w 0x2a445798a7a8447 0xb9c1ab4af38802 0x6c43e387470672 0x19b45794b2f836e) (w 0x14ac2f085e70ae2 0x2a344ec84c30a2e 0x2a4425f83850d8a 0x1f642008789165e)) (q (w 0x1d9c2d087c3076e 0x1f7454f848d092a 0xdcc2104af38f9e 0x17dc34d86b10716) (w 0x1224010805101a2 0x253c5b8c8b5090a 0x12e453586c5133a 0x1ea43e483b715e6))) (q (q (w 0x1f3c3ec84010fb6 0x2bce3ee8a9f09b2 0x148454683c1167d 0x1bd40cc84c9084a) (w 0x1f7454f8af30fae 0x1f343e782230fb6 0x2bce33687888447 0x1c741a64b3f8912)) (q (w 0x156c2ac8261081e 0x2ad411885228e3b 0x123455f85e70ae2 0x145c11e8538956b) (w 0x1c743e3423d8a3a 0x15042f383150672 0x14e624a8767091a 0x2392593c52b164d)))) (q (q (q (w 0x103c34287251286 0x15641fc85590e3a 0xc5419c87c70a06 0x1d9c24685410bce) (w 0xb845a3471d892a 0x1f1c3a386e90386 0xce426180ef0a2e 0x15e4225852b062a)) (q (w 0x16442118abf0bca 0x12543b3871d0706 0x1562077c7cb091a 0x2d1e1f188e58a06) (w 0x12e4362894f167d 0x23961fc88e4967f 0x2d1c2f34b3f967e 0x2d1e1db8541167e))) (q (q (w 0x108259fcb3f0bc5 0xff41fd86ab8d56 0x121424484b901a2 0x145c37386bd1286) (w 0x15e42618b3f0a56 0xe0c21485910846 0x167c3ea80ef168e 0x1f243e987cb076e)) (q (w 0xf042904b3f8fb6 0x2ad655f8ab50ae2 0x15c451983e30ded 0x14841ed8a32968f) (w 0x6642118383168e 0x1f2c59f87d70dea 0x121259fc7db0fba 0x2cfc1114b47876e)))))) (q (q (q (q (q (w 0x88e3ef87cf0f9a 0x22d459fc0210715 0x12e25b9c40107e6 0x2d2c1114b759286) (w 0x17dc34d42238fa2 0x107c0288b778042 0x122445a83f316e6 0xe0a5bcc401090a)) (q (w 0x179c5bdc4a5094e 0x1d9c3e3833916fb 0x2dfe3e581ab036e 0x29dc5a784a50ecd) (w 0x157c1418724969f 0x2e0625e83f90806 0x50c3368b7d0ecd 0x19b624487890f96))) (q (q (w 0x253c230841b0909 0x1a8408686f3070a 0x16842d987c30a9a 0x14ac37a87d7076e) (w 0x1a86200846d0e8e 0x106c29083b30909 0x19b25c1c1990992 0x2e165c187d7076e)) (q (w 0x12f45bfcb7f0f11 0x1f545c289a50d8e 0x1f3c20086a10b3e 0x1af45a784888d43) (w 0x130c3c485170dce 0xedc2c884230af2 0x1bd42a087d70706 0x2e025a7c7cb0a56)))) (q (q (q (w 0x2e144d286c716fe 0x1f645a7859f0faa 0x1f743e787cd0d42 0x1a863ef8b4b0fb6) (w 0x167c2d98ad516e5 0x14ac37a87d7076e 0x2ad40cc4b4f88d2 0x2dfe3ed8b6f156b)) (q (w 0x2dcc1a586870d51 0x1f5c1db859f0b6e 0xc5419c87c716fe 0x1f6c3ec8b4f0bce) (w 0x1d9c25884b3091a 0x12443228699092a 0x11a423287c90fa6 0x16442118a5a96ff))) (q (q (w 0x2ad62a08ab494b7 0x14e450082170271 0x1f1c18a834b05a6 0x12342a085e70672) (w 0x2cfa29cc4950ece 0x26741f983f10b3e 0x1f5c1db85390cfa 0x2dfc52d8383156a)) (q (w 0x125432287670d32 0x123424884b30962 0x1d1c5a587db0d42 0x88c234846508da) (w 0x1f443e487d30f96 0x1f7c3e787cd0fba 0x1a6c06885f68447 0x14e602b80210967))))) (q (q (q (q (w 0x2dcc45a84850912 0x13ec1db851b14d6 0x14ac37a8ad10fae 0x1a8620087a90f92) (w 0x26742cf87d5170a 0x1f6c36289d9129e 0x118c20084b90b3a 0x1f7c3ee87d90fa2)) (q (w 0x2dcc2638b3a956b 0x191434786990daa 0x2a461db8a909677 0x4345b9c1f9156d) (w 0x2a7c2d087c31703 0x1f6c5b7838108fe 0x1f743e88ab51696 0x13c254fc7df0f9a))) (q (q (w 0x140c55ac1f908a6 0x167c2d087d50f86 0x253c3364b6f8fba 0x2a7a336c4b90d8a) (w 0x88e3e7822316de 0x70c17089e30a2d 0x23542bc87470986 0x1a6459f49e38f96)) (q (w 0x12c432283f307e2 0x70c1a54a9f88d2 0x2e1e4ba85ce96df 0x13245c4c4591519) (w 0x1f6c0cc859f0faa 0x2e2e3ee87d70b3a 0xd625c6c52d0b9d 0x1bb429a4b8f8672)))) (q (q (q (w 0xe3428084ec8a6b 0x2b8e57187889723 0x68c0d58b2f0ecd 0x250c25e8789165f) (w 0x16cc3e1854d0df6 0x2e4e200852b0b42 0x88c5c281a30e25 0x2e565a587db0fbe)) (q (w 0xedc3eb84c91599 0x12f4362894f090a 0x118420d8789165e 0x4345ca837d071a) (w 0x167c2d087d50f86 0x118c3e587df1726 0x11b43a38b4b0fb6 0x2e4e3ec84010fba))) (q (q (w 0x2e2c5cbc37d1599 0x14ac29687d70992 0x2e4c2cf8aef0faa 0x2d2c3ed87dd0f96) (w 0x2e425c5c7d90802 0x3442104b938992 0xea41d285589733 0x157c1d6855a9737)) (q (w 0x2e7e5c986f4973b 0x15e423084eb156d 0x15041c185910846 0x1b5255bc10d0f96) (w 0x34426384210d1a 0x276454284850a2e 0x1a362e78711129e 0xe345d0c1f909e1))))))) (q (q (q (q (q (q (w 0x1f7c55b8ba38a02 0x2e7c3eb83b70d1a 0x2ade3ea87db0a56 0x27041c8820309e5) (w 0x2b340cc83c1084a 0x1f2c2648b930a42 0xa141a787c69383 0x1c943438ba584c2)) (q (w 0x12dc20186bf0abe 0x1f7c5ca8b8507f2 0x2adc3ea85b70fb6 0x167c2d785a10f86) (w 0x119423687471716 0x2e165a584630fba 0x2e565428b990909 0x2cfe1f98b3f07e1))) (q (q (w 0x100c2af8ba50e49 0x1a9459f83f9096e 0x2e5435f86bb0d0e 0x19141ba86990d5a) (w 0x1f243e9868d0a5e 0x83416644b7876e 0x2e745c884610aee 0x1f5c25b8b851736)) (q (w 0x1f0c0868ab71382 0x16842db85af0faa 0x119423484630b3e 0x11b43a38b4b0fb6) (w 0xd3a55bcb8b0fba 0x14e459f4b8584c2 0x29ac2428489116a 0x234c3eb83b70a36)))) (q (q (q (w 0x2b441ca838d09ea 0x1ea43e4852b0d42 0x2e0a29cc7d50802 0x1a863e584c9172e) (w 0x1f5c1db8b7114d5 0x253c4ec85390d42 0x167c36287d5133a 0x1ea43e484010972)) (q (w 0x2adc5a587db0fba 0x1a8614285608a73 0xe0c2e785410fbd 0x14ac3e58429085a) (w 0x27065cf89c096e3 0x14401080d11655 0xfcc24484850a2e 0x26744a789d907e2))) (q (q (w 0x2cae1db84b90d8a 0x276428b84c31541 0x2dc41c187110a82 0x34420d86ab0852) (w 0x1f4c3e58489090a 0x2dc629587db0f92 0x88c34785850b9d 0x12ec26381a30daa)) (q (w 0x284436387110a2e 0x2dc435d89a5129e 0x1f5c3ee87c90fa6 0x14ac3ed87d51382) (w 0x250c57184ba96e3 0x2e4426185170dce 0x2cac1fe83fb16e2 0x2adc3d487c90a56))))) (q (q (q (q (w 0x1f0c4e087d7076e 0x1f742cf87d50b42 0x2d2c3ed85390fb2 0x10841b98b3e9657) (w 0x242f686ad0d32 0x1214028802101a2 0x253c1f883f30912 0xdce25c86c5133a)) (q (w 0x1f5c1db8b2b11ca 0x16843ea87c31382 0x2adc29c87d90b3e 0x1f6c3ee87a90f92) (w 0x132429045399696 0xecc1db87d711cb 0x1f243e987d5153e 0x234a55bc48f0922))) (q (q (w 0x2cae1db87d70a12 0xe34379899d153e 0x12c42958b4f0a9a 0x1f4c23486450d32) (w 0x1f5424784910f92 0x124c5bf87de969f 0x122c57985e696e3 0x2dc41c684610836)) (q (w 0x155412088b1076e 0x26744d286f30a9a 0x1f645a78ab70d46 0x118c24987df091a) (w 0x1a2437687db0962 0x12443e487d308d2 0x8f255bc7d5091e 0xedc54f86a3142e)))) (q (q (q (w 0x2adc2a589c10fae 0x1f5426387c3021a 0x1b542cf85a10b66 0x1a2434787470dda) (w 0x1f243e9846908da 0x12445a587db0fba 0x8f629c848f0926 0x110436ac4230af1)) (q (w 0x2e440778383153f 0x1f5c1db85170986 0x1c743e5852b173e 0x1b5255bc4930fbe) (w 0x12409c46d58b22 0xb843a38477038e 0xd3c16987c71402 0x158413082850f8e))) (q (q (w 0xc544f14a018a02 0x108c0e585e50f8e 0x3bc1c182230b22 0x100c25a87251402) (w 0x1d9c24687cb07f2 0x124c3ef871d092a 0x1f0c4e087d7076e 0x1ba4343852b0b42)) (q (w 0x8f42cf87d5156e 0x1f745a587db0a72 0x3bc57184be81df 0x8f455b86e71286) (w 0x1f742cf87d50a72 0xe0a077cb4b0fb6 0x3bc55f85911746 0x124c3ef87cb0e3a)))))) (q (q (q (q (q (w 0x8f45a587db0a72 0x16843e1859f0faa 0x1bcc57840ef8fba 0x2cfc3eb899d11a6) (w 0x10043ea87db1676 0x1f243e986450d32 0x1f6c1ca838d1656 0x88a25ac52b0faa)) (q (w 0x1bec4a184bf0346 0xedc59d84fb0a9a 0x14ac25a86f50fae 0x2d2c3ed87c90fa6) (w 0x14e4249848f0922 0x10043ee859f047a 0x13c225ac0ef0fb2 0x1f541c681f90a12))) (q (q (w 0xb840e3874689f7 0x1a1c1a6834b1166 0xce425f87c70d9e 0x88c2f381a3062a) (w 0x124c3ef848d0fba 0xb3a111c4950ece 0x13ec11146fb83f2 0x3bc3ec8401096a)) (q (w 0x8f42cf85a10f86 0x17da077c7dd0a72 0xfd41f88055003a 0x1a2436084a28447) (w 0x128e142835a847b 0xfd41f88055077d 0xefe2fc86de80ab 0x174c25ac93f0975)))) (q (q (q (w 0x14e64a284ba89f7 0x3bc3e746898696 0x1b0658c813681df 0x15223e9c3b307e5) (w 0x270647286f506fa 0x278e27983a909dd 0x1bda500c3350621 0x2b32480c53b1202)) (q (w 0x2ade26488e507ba 0x178a55fc6670335 0x58c1884ae38ae2 0x2b32579c22f15e3) (w 0x125c1224ae395c6 0x2cae2a48520848b 0x2cee31c89a516d5 0xb2a077c0ef0fa1))) (q (q (w 0x17e43824b4b8526 0x2d3e1f485488e0b 0x16042e34b718a42 0x25d41a585d305a6) (w 0x12f436786c70d0e 0x253627f894d07f2 0x17225bfc2e906a9 0x11c41c14b8b88c6)) (q (w 0x11ec1c14b9588ea 0xbd41ad447b88fa 0x10fc1f188b688fb 0x156c10685ca916f) (w 0x2e6629f8382972f 0x67a5cfc2f50b95 0xd2a08dc0af0236 0x1b7427e4ba3863a))))) (q (q (q (q (w 0x2e9618e834c8dbb 0x2d5627a85bd16a9 0xc3418880df0535 0x2ea627a84ec974f) (w 0xb425a8c3b316a1 0xbb43e14bab8522 0x173c51d854c975b 0x1b1c4ba86c913a2)) (q (w 0x2ebe2838adc9477 0x1f6c2d287c301de 0x2e5a5d8c7db169a 0x4e25cbc53b0a1a) (w 0x27645364bb3808e 0x2bb43798567176b 0x1f64200852d0a9a 0x13d42d187d509fe))) (q (q (w 0x1f5c1db87db01de 0x12f22b3c7cf0926 0x141c3ea4bb79476 0x107620e8b449773) (w 0x6540cb83450255 0xc541aa87890f8e 0x2de42b4839b0ba6 0x29ac542848507e2)) (q (w 0x1b3c31487a90f92 0x25d4362894f133a 0x124c20084b90d8e 0x139c167412b84c2) (w 0xecc22a8521032f 0x14ac4e885550256 0x100425c8ad10d92 0x170c2b384ff0fb2)))) (q (q (q (w 0x124c26c846309ea 0x1d1c2d287c30f9e 0x2ec407787db08f2 0x139e14185608257) (w 0x100c3ec85678e4a 0x2932392c3f90802 0x4ac55a4b45863a 0x2ec43ed85a50f86)) (q (w 0x12341f4866c8257 0x12fc36489d116aa 0x118c27f87d90802 0x19b623a87cb172a) (w 0x2e8255ac9510911 0x114c3c48b2f0cda 0x1f4409587df0f9e 0x3bc3ed85a50f86))) (q (q (w 0x170c0cb466d9762 0x148422984551742 0xecc1db87d70a7e 0x16943e18b950cda) (w 0x2ec43e787db0f96 0x3bc3e8812b0fbe 0x65e1fc85608257 0x4ae3ed812b1699)) (q (w 0xebc2e1c44d0331 0xe9c22781988cdb 0x11d42e1444f91a6 0x12f22e1c12b01de) (w 0x1b1c1f985550152 0xf841ed86a513a2 0xecc56686bb134a 0x270437a8b830802))))))))) (q (q (q (q (q (q (q (q (w 0x132427f85050fb2 0x13d43ef84930f96 0x116c28881988153 0x6641d484609383) (w 0x2b362b88a408333 0x2cf24e0c9c10332 0x55c0cc87c5153a 0x1214244841b0276)) (q (w 0x1f1c177835a8333 0x68c0d881b70e8e 0x1b1c2aa84bd04c2 0x66435d89a513a2) (w 0x66620084f50f12 0x6641d989c10a41 0x270628687d88333 0x142c2a441998332))) (q (q (w 0x124c0cc86f506fa 0x1f542d387c30fbe 0x3bc09585c30152 0x169c57587d48153) (w 0x2a42e582ed0f86 0x1f3c2e1812b01de 0x169c5d640a98fa2 0x113c2e387d50333)) (q (w 0x1634520858d0cda 0x2a6077812b0152 0x1f541b984ff1545 0x2b42227c7a90f92) (w 0x15e2285c4010a5a 0x136426585c3889a 0x15943e5844f0cdb 0x124c2de83b70256)))) (q (q (q (w 0x113e07787d708c6 0x1ea43e4872506e5 0x1b121b9c12b0aca 0x142c25c84db176a) (w 0xbf428e44db8802 0xfc424485d309c2 0x26744a789d912ea 0xedc25c86c50d8e)) (q (w 0x100c2b346f58926 0x1f142c086f507f2 0x4ac2268a5d0af2 0x136c3ec85a70f86) (w 0xedc231849306e6 0x1f2c1b984d90996 0x124c23187d7076e 0xc744a6444f889e))) (q (q (w 0x1f4422787de8997 0x1f2c336444f8152 0xd2c4a284be89b7 0xce420087c70386) (w 0x17943b387d9062a 0xb4c24684950e3a 0x1f545dc85c706e6 0x2e5423c874709b6)) (q (w 0x118c3eb83b70f96 0x113c09580ef0b1a 0x1e22227c0a90fa2 0x253c1f98489032a) (w 0x153425e86f3133a 0xedc200852d1476 0x3bc4e081958926 0x121226dc4f50fae))))) (q (q (q (q (w 0x1c44346894f0856 0x28ec2e784dd0972 0x100429681950d66 0x1d1a0cac493076e) (w 0xedc1b9456785ee 0xdce3ef84930fae 0x119c346852b096d 0xedc095856508d6)) (q (w 0xb4c1b985670926 0x16040ca87d90b96 0x1f5c3ef84db0b8a 0x664077812b0aca) (w 0x1f7c26d80ef0b96 0x6662c68a40832b 0x3bc095844f032a 0x66a054c0a90fa2))) (q (q (w 0xa4c18740ef81f6 0x2a605487ce8257 0x15aa0cac40116bd 0x14f41c14373864a) (w 0x12de3658552889f 0x12aa26dc5830ba5 0x9b42fc456786fe 0x19b609d819c8ad7)) (q (w 0x1622346c29f051d 0x28c2359c68f0e06 0x190446446f587ba 0x162638285888e07) (w 0xabe15784310d65 0x1c16211858f0af1 0xabe2ea82af0b9d 0x1b3a38ec8e71491)))) (q (q (q (w 0x8342b04725919a 0x1d9e2818a688e8f 0x6823d4c2970625 0x55c24487c594be) (w 0x141628285c48f97 0x12fa3e8c2870af5 0x109a3eac54d0d96 0x15045b647d7886e)) (q (w 0xbdc2e547d98702 0x1512466c5070fbf 0x1b2c2aa48e78702 0x28c620684af1383) (w 0x4ca551c91f061d 0x254c1824133820e 0x2b4614382ca92a7 0x1222054c0a90f99))) (q (q (w 0x15045ca47cd929e 0x2cbe07d8a7495d7 0x2c8a59ec6a70dcd 0xbcc2e54a6594ca) (w 0x17842de8558969b 0x9841aa4b558a82 0x2db6220859896bf 0x12dc2574b798b8e)) (q (w 0x270425f44af881a 0x2e0e10d8518896f 0x121a5d6ca3d0aa9 0xcdc3b44bb1829a) (w 0x2ee624984950ff6 0xc425a2c4931689 0x12845594bbb8452 0xcbc2508a4c9567)))))) (q (q (q (q (q (w 0x2efe17087f8977b 0x2e925e0c6cf0979 0x14a25e1c493128e 0x9e412e4bc58992) (w 0x17a431080ea978f 0x11b4170868881d7 0x23ae47582508c43 0x174a5e4c46511c5)) (q (w 0xaae194834b0556 0x17d25e5c2630be5 0xd2a5e6c15102aa 0x26ba5e7c31705ba) (w 0x98c0f249af881e 0x2f4e24a8a8897a3 0x9725d4c4c31751 0x9f412d4bd5813e))) (q (q (w 0x2f66115831097af 0x2ad60ab8ab50971 0xd625edc23704bd 0x7d42774bdd8346) (w 0x148c1ef8a8297bf 0x267c1f94be18a52 0x2b2a5f2c4bb17c7 0xa5c1874be784fe)) (q (w 0x2ec10780be97d3 0x63c06b81928177 0x2fb610b80c297d7 0x173a5f7c54911c9) (w 0x7d412c45b98b72 0xc4406f830c97e3 0x2fce1f48a3281bf 0x276a5fac0830315)))) (q (q (q (w 0x50c0ce49db829a 0x25ec23c875497ef 0xc541a6497b85ae 0x2fee0de876297f3) (w 0x94a5fec3150609 0x16645204bff83ce 0x300e29585529803 0x278628e89e10aa9)) (q (w 0x240a330c66104a5 0x1052481ca2f0442 0x36c00b4c0587b6 0x302614c857e980f) (w 0x27ba47ac42511e9 0x7fc1674c0b8476 0x303e0e18752981b 0x1fb2608c66f0609))) (q (q (w 0xe34546497b92f6 0x19be33783009827 0x146a60ac2310a51 0xe341c14c178dc6) (w 0x28bc36584c09833 0x178c1f484aa8983 0x9a43944c1b8bca 0x2c461338b10983b)) (q (w 0x203a60fc66f04a9 0x9945d24c218abe 0x2b460f38ad09847 0x13ba612c1eb10f1) (w 0x14944364c2789fe 0x113e1d5844e9853 0x27ba51ac1e71469 0xa6203ac07500ee))))) (q (q (q (q (w 0x178c1ee85270612 0x2e5203bc53f0bc2 0x15e4070807706d2 0x1634520858d0af6) (w 0x148c1ef852880ef 0x24404d872287bf 0x1e54046872e8a4f 0x169c3f14c2b8a4e)) (q (w 0x216a617c823185b 0x21e2618c7e90b4e 0x1552619c7ed0b4e 0x169c4494c35880a) (w 0x10043ea4c378fea 0x2f8e5f184be8fab 0x6d43954c398802 0x1dca61dc81f0f1e))) (q (q (w 0x200c61ec7950282 0x1e840a0877e987f 0x128425d4c41901e 0x311607d89be9887) (w 0x311e3c585a70f39 0x1fea2e1c5c31481 0xfca624c8990b4e 0x99c40d4c4b8802)) (q (w 0x31362a6854f0802 0x313e1ef85490a45 0x314640d809b0f1d 0x314e39e82791051) (w 0x96c12c806716ad 0x166a5abc31101be 0x151a62ac57b14fe 0x315e2ad856107ca)))) (q (q (q (w 0x96262cc4c909dd 0x165a62dc20d040e 0x81c12b49fb93f6 0x27ec2ca4257841a) (w 0x100c206885e8b2b 0x124c24a878493f7 0x1e0c236874298bb 0x21cc236875298bf)) (q (w 0x201c24a876a98c3 0x31964ce83f298c7 0x131a633c53b0ab5 0xfc2634c5f90dae) (w 0xedc1f94c6b876e 0x31be0fe82d098db 0x31743ba84a110e9 0x31ce2c685e298e3))) (q (q (w 0x21263ac52f0b9d 0xf9e05c80c107ce 0x4c263bc9750ce9 0x15124f9c13913e6) (w 0x81c12e4c7987d2 0x31f61158be098f7 0x2752598c5811661 0xbcc1ad49d598e2)) (q (w 0x31fe212857c98e3 0x1792640c52d0f3d 0x104a63cc5e318f2 0xeb61f283ad0aae) (w 0x155e015803104b9 0xb3c1658c83980e 0x2dec1f184aa990b 0x82c2e34c87888a))))))) (q (q (q (q (q (q (w 0x166422089809913 0x6401e4c8b9912 0xdf420c40198742 0xe0420a4417882e) (w 0x323620084bc8833 0x8da5eec26117b9 0x316c647c25d00d2 0x1332648c20d040e)) (q (w 0xcd41aa4c938ae6 0xe8400d803c992b 0x100c05784bf07ea 0x178c64385e68037) (w 0xe8627f855a807b 0x1e2a643c20d0ac5 0x32663d18c978b4a 0x29042e5858d05da))) (q (q (w 0x158a64ec50d1937 0x22dc286820d15d6 0x17642ac4c9f8f26 0x327445b8c9f0b8e) (w 0x325264ec50d0f26 0x2bac2f04c9f85e6 0x11541674ca18f26 0x1e743c581f91947)) (q (w 0x17043d185a30b4a 0x327664e8ca10b1a 0x326a650c5a50f45 0x1e2a64dc50d193a) (w 0xedc3cb4c9d8b4e 0x329e1db8488994b 0x1e72654c4110705 0x1441824cab89fe)))) (q (q (q (w 0x88446b88df04a2 0x32be1108518995b 0x234a658c4930f2d 0x3052659c3af074e) (w 0x7e40fa82990022 0x32de28384ee996b 0x2b1c2818cb509dd 0x13243c9852917de)) (q (w 0x32d614a897e97df 0x1c465a83910d2d 0xe442128696996b 0x1c465a857f1973) (w 0x7e44bf4cb58992 0x1b542a4850309de 0x148c1ef838d0706 0x32d62648793196a))) (q (q (w 0xe0453f86d517dd 0x8541674bef8992 0xa640fc84ef1977 0x2a8422e859b0af6) (w 0x8bc5f783830a7e 0x23943c9800b0022 0x11762648cb50a52 0x32e45f78b991541)) (q (w 0x239426487930722 0x2f222ec45d196a 0x9541278c2b04c2 0x10142b087a097df) (w 0x2f4391852707ea 0x11761c6845c996b 0xcc0fa8ac70461 0x13243c9850709de))))) (q (q (q (q (w 0x1e4c1c183df08ba 0x13242bf845d0b1e 0x15e265eccb9071a 0x32e62648cbd1972) (w 0x32f62648ae900ed 0x2ba62648ae908b9 0xf7c1c183a715c9 0x1e4c2c78299158e)) (q (w 0x32e4008800b0992 0x13242e18ae908ba 0x252c5f7458f88ba 0x1e241028209196a) (w 0x86c116806313ae 0x3062574c1e70f2a 0x163c53f879307be 0xe145744bef8992))) (q (q (w 0x13bc03888e51412 0x32f465c8bef0a0e 0x2b92574c4c908ba 0x2ba429e83830756) (w 0x239428384ef040a 0x163c53f8bef00e2 0x13243c9845d1972 0x163e24685e688bb)) (q (w 0x234a574c4250afd 0x1176264845d1516 0x174a545c06f02d5 0xba41654bef9282) (w 0x32d6172835a9833 0x38414e4cb984e6 0x1a412c4cbd8aea 0xb2c06d829c997f)))) (q (q (q (w 0x4341674cc1859e 0x42c09c4cc3840a 0x8b44934cc58086 0x32fe65f825c924f) (w 0x179c03083ed0105 0x1e7a663c18d0326 0x246c12883f315f2 0x1c8c3ca8c2b0806)) (q (w 0x169c65547898f12 0x1e8a655c78b12fe 0x1674664c79d08ba 0x7144fb4ccb8b3e) (w 0x171c220844e93ef 0x972220c5cb18ae 0x315a227c2110416 0x6940774ccd8a1a))) (q (q (w 0x333e0fa867a81df 0xc3c1888229180d 0x191400381ee99a3 0x13f436c86db0c96) (w 0xccc1ab400789a6 0x7143cc4cd385ea 0xa620e2c91d0e46 0x247606c8b190666)) (q (w 0x123450eca1d0aa5 0x335e032808499ab 0x12fa66cc09b0fd1 0xdac2674cdb8802) (w 0x7160e28c3a899f 0x334a37ac3670de9 0x4446374c3b8392 0x296e2398a5a98df)))))) (q (q (q (q (q (w 0x1aaa4bdc34312f5 0x135c35946ab86c2 0x2ef60df8bbc8d67 0x28e051800b0149) (w 0x148429180711505 0x296e2528a5a814b 0x2b8a310c1c30c41 0xcbc4f24ae386d2)) (q (w 0x337629d87f499a7 0x1d0266fc9430975 0x1dca670c8650806 0x962671c7210806) (w 0xf6c5414ce5991e 0xae01582ce9507 0xb3a228c4510af1 0x10045484ce79912))) (q (q (w 0x33a608780169523 0x148c29080710461 0xefe1df84fc80e3 0x33ae399840510ad) (w 0x212676c3b70a39 0x1c2c1874cef87da 0x28661408a188e17 0x3152678c10d0599)) (q (w 0x1b9428e4cf38526 0x33d61db8c648dcb 0x2d2c62a81f90cf5 0x8145a54cf78526) (w 0x1cf4202886099f3 0x19de321867699f7 0xbcc67ec27306a9 0xc44037816499ff)))) (q (q (q (w 0xde459540df81be 0x17da595c36b06ce 0x17da680c13f027a 0x9fc1ad4d0381f2) (w 0x68c0de87231a0b 0x28ba683c1bf0f1e 0xc324fcca2d13f2 0x43c1664d098526)) (q (w 0x2d2c01882cc9a17 0x15ac34a4d0d8526 0x16562ca85e29a1f 0x165a688c3150619) (w 0x239e63c859511ce 0x344e33d839109e1 0x345600780130d2d 0x1662015c02d0055))) (q (q (w 0xa44685402d8526 0x346650488f69a2f 0xb2a68dc2690e45 0x1bcc5174d1d83fe) (w 0x121c59885d29a3f 0x34862cf879c9663 0x13ec3cc4d2383f2 0x171c0d184630b02)) (q (w 0x348c3d28c7116d2 0x1d8c18a8797092e 0xb9419a87a70666 0xb94165820b040a) (w 0x34965bc8b689a47 0x1e742838b79175d 0xb942ce87a50b46 0x348c19a82930f46))))) (q (q (q (q (w 0x341c17887449a47 0x349e19987630376 0xa0418a86750ab5 0xfe425e86c712ea) (w 0x1e9c3cc84a11a4e 0x32ac1998763066a 0x32ac2b046759a46 0x19d61408d230cea)) (q (w 0x3272693c58703c9 0x1e7a64ec79d1a46 0x2b6c2e54d2988ba 0xbcc2838d0715b7) (w 0x28b438c894312fe 0x3284250845d0f3e 0x1e6433a87a1193a 0x1e9c1998763062a))) (q (q (w 0x19d6691878b066a 0x2db62e38b6d0b95 0x171a64ec2f30a0e 0x81c2784ca185e6) (w 0x115422f85cb1a0f 0x30441284d2389fe 0xd264b483489823 0xbac695c1f1059d)) (q (w 0x274426e8c349a5b 0x24440ab863d162a 0x1052697c08f080a 0x34c62ad85610a82) (w 0x34ce42d81eb0fd1 0x2f9604883b717c9 0x34d63fb85a30fe1 0x244469bc1410ee9)))) (q (q (q (w 0x305c48c4d39833a 0x1b8c1294c178442 0x176c53446e38a2e 0x34ee56b850d0b8e) (w 0x2f9269ec58d0b8d 0x20143948803092a 0x2f96406876b100e 0x34fe42b83b710cd)) (q (w 0x22746a0c5a31121 0x34de0ab8d369a87 0x29d26a2c2f31a75 0xcd41864d47876e) (w 0x352e19a85e29a93 0x258a6a6c21b04b1 0x169c44a4d4f997e 0x1fc269acd350b4a))) (q (q (w 0x25626a8c5a30b4a 0x1b363668961092a 0x354e0de81bb0e3d 0x64c0c680610105) (w 0x22a42d287f89aab 0x16742d087f69aaf 0x16744404d579aae 0x55c3b14d5990fe)) (q (w 0x16944304d5b829a 0x50c3b54d5d8fd2 0x1fcc63687e89abf 0x6b40d887329ac3) (w 0x94448489109ac7 0x26164c282509acb 0x271a6b3c59d10fd 0x1e3407d808d03d6)))))))) (q (q (q (q (q (q (q (w 0x35a63a587291016 0x252e128894b07e5 0x1e026b5c08d1ac9 0x100c5f24d6d8b3a) (w 0x1dac39481bd1006 0x8840da8d6a837b 0x237604d88dc97cb 0x14c6054d6f991a)) (q (w 0xd326b8c253049e 0x6bc1a54d7384ce 0xfb42a44d7585ae 0x35e626f84fc9aef) (w 0x35ee083810b002d 0x215a6bec5071699 0x26c4e34d7f8136 0x99404689be9b03))) (q (q (w 0x12ec2c08b8a9b07 0x22cc4134b8b8ba6 0x9e41ac48b39456 0xda41bd8aa09457) (w 0xa4c2be4d8586d6 0x254e4a984889b0f 0x6720f9c1f304b9 0x35aa6c4c157011a)) (q (w 0x1a1c5b74d8b8442 0x363e1708b6e9b1b 0x247a58ec3291639 0x364665f825d013e) (w 0x1a52029c053044d 0x1aca6c9c49d0932 0x16043e84d958862 0x93c02982528fa3)))) (q (q (q (w 0x2aae2348aaa80a7 0x3302337c66f049d 0x161c6344d978aca 0x7c0f74c698b06) (w 0x12fa00fc24f04a2 0x102e205854d073e 0x1a3a2a6c5b90971 0x10041de45b988ca)) (q (w 0x102c249849d0932 0x27444a18a2d145e 0x19fc341868512ea 0xe0a1dec52d069a) (w 0x192c00f440b93c6 0x86c183401f8be6 0x192e2b5869a8be7 0x96a29bc3d50a6d))) (q (q (w 0x124c25e4d99845a 0x367634d838a9b37 0x2d4654c8b511895 0x337a491c9230bf1) (w 0x279438c8d9f8b6e 0x2aac3774da18ba6 0x1a144ba89430ba2 0x16bc3444da38cfe)) (q (w 0x32da2d8cda10b62 0x187c29a468983ea 0x17544f8834c8a6b 0x36861378c3493e3) (w 0x369610d826104b5 0x29626d3c39d0d55 0xe743594a598436 0x12ec14483cb0856))))) (q (q (q (q (w 0x2a1424385d3097a 0x26944ba86c50606 0x124c31c88b912aa 0x25d44d28b308513) (w 0x2a166478bf08797 0x22e4598c6c51919 0xc144ab81a0991f 0x10362068d9a8343)) (q (w 0xe0a6cdc1010bd1 0x103c208847b163e 0xe743454da994de 0x10d4062801d1b57) (w 0x12f42e983d3009e 0x5cc0ce819b0976 0x18fc4a1871102ea 0xc0c33988df0c66))) (q (q (w 0x7619281410942 0x10d60ab8493157d 0x163a6d6c947069d 0x250c2a984bd0a56) (w 0x163e341868513a2 0x29da6d7c4650d29 0x36ce5878db194be 0x2ec26dac8b90339)) (q (w 0x14ec1d04db7892a 0x143423d85ca9b73 0x17926ddc2f70a82 0xacc1814dbd8b1a) (w 0x1a1c3008dbf8696 0x32426e0cc8d0d9e 0x157a6e1c21518ce 0xaec1804ac39586)))) (q (q (q (w 0x26c4fa42bb849e 0x235c46f82ba9b8b 0xacc15b866e8577 0xc7415d867d0cca) (w 0xeac1f483828577 0xad40cf466f8abe 0x366e07f8d9a9b8f 0x19c415f865d04a9)) (q (w 0x25aa6e4c3050342 0x372e10e821f03d2 0xe0a6e6c4930ba5 0x132403b4dcf8a82) (w 0x374e66f86e69ba3 0x17d26eac26104a5 0xa626ebc0970126 0x14ec2af4dd981c2))) (q (q (w 0x13242c8840a9bb7 0x19be21f866e8817 0xd26132808d0691 0xf2a6eec90904a1) (w 0x55c0b4849302ae 0x37861db88e09bbf 0x14b465683bd0a35 0xd3433e89d90442)) (q (w 0x32a21dec31d04ce 0x243c12a4ca9881e 0xa1c45c88d7033e 0xc741a5892d0cfa) (w 0x2ffc167490f836e 0x24ec33e80f511ae 0x2b0e2958ac297ff 0xa9437782210601)))))) (q (q (q (q (q (w 0xf4421886b303c6 0x237c4ba85d50ba6 0x2d1433e867f073a 0x124c18e834d1786) (w 0x250c56185d483c7 0xa9633f868512ea 0xc1418080cf0d19 0xff41fd8d94819f)) (q (w 0x12f425d82ab0ba6 0x1a3607a88c8873b 0x30341658cbf1905 0x2d641814ac383fe) (w 0x19f445c88df1192 0x370a5a2c157069a 0x7c412c4b5984ee 0x321665f8c849907))) (q (q (w 0x2b9a656c2111a79 0x10445104ae7842a 0x370e07a81369b2b 0x102a6f1c4010aa9) (w 0x10442b0440b8a7e 0x36545be4de58a02 0x379e50b851c9b2b 0x14926f4c2150ab5)) (q (w 0x26c48847d38fa6 0x28561db8a149bd7 0xb3a6f6c1f11981 0x37c60f38def81ea) (w 0x8846084df3833e 0x1106220855a9823 0x160e3c085830f09 0x20b43fd82d90695)))) (q (q (q (w 0x22b424988729beb 0x282e1328a0a9bef 0x280e1a68a0304a1 0x9326fccbcd03c9) (w 0xc44167821b03ce 0x67c18a813b01ea 0x25cc320834d033a 0x7f4642424d8d0e)) (q (w 0x8a45784dfb801e 0x37f61c284f095e3 0x57a6ffc341061d 0x952700c5f10c56) (w 0x86c484c19f1212 0xb3418981e701ea 0x2344e34e038596 0x261c07a81e704ca))) (q (q (w 0x42408282cd0596 0x3aa082c31305d6 0x5cc2c38585009e 0x18c419789e502ea) (w 0x1fd2027ca630cfe 0x25d45c540eb8a1a 0x161645c86c50c72 0xcc24c3c50d0ac1)) (q (w 0x23449d46778cee 0x381626483de9717 0x1102703c32f0ee5 0x382e1418e098a1a) (w 0x170a0f9c27503e5 0x216a706c5750aee 0x1722707c85f09fe 0x9945c54e1188f6))))) (q (q (q (q (w 0x384e2b984ee9717 0x38563f884ff0fe9 0x1cea704c2811c11 0x27ee4fd872f0802) (w 0xb3a70bc3b31789 0x50c1ec4e198416 0x32de2648cb687b3 0x1a2a70dc50709e1)) (q (w 0x5e418744098812 0x11140164e1d8302 0x124c20188549c3f 0x139a710c4bb097e) (w 0x33643c544e78a1a 0x27f45df874899b3 0x27f416d874c977f 0x27f60f38dfc85b7))) (q (q (w 0x2e126fec7b31c01 0x26c0cf4b8585a6 0x9d40f8825c9c03 0x7c4570825c9c47) (w 0x5e46de829a9c4b 0x20a713c33702c2 0x3b411a81910a7e 0x36f42f3829b0022)) (q (w 0x2c6406d81369c53 0x290432685930536 0x4da14dc04705ee 0x4da715c04705ee) (w 0x15042f34e2d81e6 0x94a717cb7b0706 0x38ce4ee8e31856e 0x1034367868712e6)))) (q (q (q (w 0x188a71ac08d04ca 0x2772311c1030bda 0x994343824d05a6 0x229429d889e9c6f) (w 0x1cec29d87389c73 0x38f617582cc9c77 0x21f21ecc49507b1 0x11a42044e3f84ce)) (q (w 0x12ec25e815508ca 0x3fc45c8943033a 0x360c33e86850202 0xc3a204c08d1416) (w 0x1c2c1864e299c52 0x1434141855a8e17 0x26164c284bc9c83 0x179c188848d0436))) (q (q (w 0x99404889f49c87 0x36ee6dd8e409c8b 0x2412592cb250c79 0x390613384010b1e) (w 0x2b7a723c50f0ac1 0x2b6425f4adf84ce 0x1a144e889430aaa 0x99c200834d0d06)) (q (w 0x2ffe5ff834c95b3 0x34c41bf83ab1c59 0x380e04d8e029c5b 0x2b7c365c6cb1919) (w 0x10044e08c8c9c93 0x161415c819a9383 0x206c3b9832f13ca 0x392e43287950fd2))))))) (q (q (q (q (q (q (w 0x1cbc71a85a71c1d 0x21943ca87e91036 0x124c4374e0f90aa 0x1bcc25e8555114e) (w 0x94432f88d71286 0x38d605489fb1166 0x39363a084930e61 0x1e543b981431c95)) (q (w 0x99c4e04e4b90aa 0x394619785849c9f 0x1dfc04d8bf7114e 0x394e727886f0f42) (w 0x2fda58cc4491631 0x31443b68827191e 0x323e729878f103a 0x2a44fd88b31309))) (q (q (w 0x32c665887a6930b 0x19f446b82bf04a5 0x251e20189469ca7 0x39563bf832f114d) (w 0x395e3bf814310dd 0x32344a2c9451209 0x1c9c2d387369cb3 0x27ec20184ff1cb7)) (q (w 0x397645c86c5097a 0x393c28682b90fe9 0x2a472e819f09ea 0x27ec4598dac9cbb) (w 0x36b672e850d0152 0x393c6d68cab0f41 0x2a470784f51856 0x6c30586b49b5b)))) (q (q (q (w 0x186435286c508de 0x18f445c842f072e 0x4ec0ce86d3162a 0x2e2a305c4030346) (w 0xc540be82171b86 0x68c08a860b0622 0x143471a460b84ca 0x3934658860b0436)) (q (w 0x11e461585ab1b5a 0x68c49a8e0f09ea 0x2334411460b8152 0x11e430587e30b4e) (w 0x371c129460b85ee 0x1a1c4b9864113ba 0x233443c4dad84ca 0x182c3f684790b4e))) (q (q (w 0x1604725460b83a6 0x370e23c82f70b92 0x1e7c200826713f1 0x1e8c4a6845d0f42) (w 0xcbc2d385a50f3a 0x371e3d3878b0ec6 0x323a707c39308c1 0xbdc49a84f50a1a)) (q (w 0x32da647c9d51b86 0x21fc43d82d31302 0x169453b8a6310f2 0x22e44d2867d0b4e) (w 0x2754433819d0c72 0x1ddc23c89c50136 0x1e6440f88570fda 0x182c0e38c8f1106))))) (q (q (q (q (w 0x1022305c0a90346 0x2164397849305b2 0x206c431882f0f62 0x215443287950fd2) (w 0xc44320866c8813 0x261425e821b0d9e 0x168439f466d93f6 0x2612647c403130b)) (q (w 0x323c25e86cf1b5a 0x358410d8e16991f 0x25cc4ce825107e6 0x167436786c50fee) (w 0x100c13284bd122e 0x323c39387eb0ff2 0x1faa65bcc2b12fe 0x385e4398dc38b42))) (q (q (w 0x16843fd4e358926 0x38d671a8e4b915a 0x26542048991196e 0xfec34544098346) (w 0x12f409e813f0202 0x22e44a1819d033e 0x19f4342846508d2 0x25c07f804e827b)) (q (w 0x19f445c819d0336 0x1dcc16c814314c6 0x206c431882f0f62 0x215443287950fd2) (w 0x2acc09e8a62809f 0x1ecc419877505b2 0xe7209ec87310d2 0x22e44ba867d0d8a)))) (q (q (q (w 0xcbc5fb85a50c72 0x168404d884d0f06 0x16c209ec09b027a 0x1da43fc8469865e) (w 0xfec5e4413d827a 0x12ec131868b864e 0xd3c6fa8aab097a 0x2fdc45c867d0d8a)) (q (w 0x21d43fd878505b2 0x214444787c1115a 0x1d8a09ec09b027a 0x2f263d387a508d2) (w 0x27540278991027a 0x10240e38995009f 0x2a40d181150c16 0x10262c68a9a827b))) (q (q (w 0x169c2d2885b10c2 0x217c66a866c8c17 0x36b437e860b13f6 0x1fa440d872f04ca) (w 0x2a461581a30f2a 0x36b45e0460b866e 0x102439e4cb78806 0x33562d385a50e6e)) (q (w 0x8ec33b4df5996e 0xd3412882a71cbb 0x1b3c343897313ba 0x1c9c2018265097a) (w 0x19b272fc7ef0f56 0x39726fac0a91bea 0x27741a6825105aa 0x12f4367868712e6)))))) (q (q (q (q (q (w 0x1e6c391840304ca 0xbec72f8df50f0e 0x37d60548c2b0b9a 0xfcc1db8b971049) (w 0x100c25e86c5133a 0x1e3c40e872b0cda 0x19b60548c2b1bea 0x1ad41ba85a51115)) (q (w 0xf34217839708de 0xfcc1fa84bf06be 0x100c6d686a90d9e 0xcdc71483109beb) (w 0x18fc0ce8d149c53 0x944288865f0706 0x14fc17b88b3126a 0xc34385821b0a76))) (q (q (w 0x38a409d81611c4e 0x12342f285e70b26 0x5b419b860b0cda 0x68c23c81d31856) (w 0x397a305c13d0152 0x5b42e682fb191e 0x282a336c0a91322 0x1e2c3d28723128e)) (q (w 0x25bc615866d0f1e 0x21a411e466d8152 0xedc2d08e38928f 0xf342178397128e) (w 0xfd425f8adf06be 0x1aa436786fd07e6 0x14ac2e684031b5a 0x10be24685e7130a)))) (q (q (q (w 0x1bf46b08adf19b9 0x3972647c52b0d52 0x27741a6825105be 0x323c66ec68712e6) (w 0x1fac3fc840304ca 0x10bc3f787ab0e4e 0x264424685e70b9a 0xcdc4b7866d12fe)) (q (w 0x68c0e98c2b02da 0x4f430580a905f6 0x21e4204887e885f 0x1f7a204c5a70b4a) (w 0x21f46d0860b89ea 0x2446d686fd0812 0x68c23c873310ae 0x1e643f6881f0152))) (q (q (w 0x19f2204c13d085e 0x2204505866d91fa 0x74c3cc83370812 0x1fb4399809104ca) (w 0x68c217881f10ae 0x35c2204c13d0152 0x3fc08082b512e6 0x100425e8d6f0d9e)) (q (w 0x6742958b2481ff 0x3fc24681710bce 0x39042c782d5069a 0x3fe13384010136) (w 0x11e46ae82f70c99 0x41c06b8e2a8203 0xa6c4c1830f02ca 0x12546d840d788f2))))) (q (q (q (q (w 0x21bc44d809b033a 0xa6e3bf87a11cae 0x1254217cdb117ed 0x274430585548fbf) (w 0x1004133834d0d06 0x1fd42d288a28c17 0x1f8c2d2882891fb 0x24d428688fd0c16)) (q (w 0x35c18a819905ee 0x71c0d184790202 0x99c71889048203 0xd346dd8e3e8c17) (w 0x19f441c80d7062a 0x1e644e2819d1172 0x207c42b87990136 0x35e0e381a30202))) (q (q (w 0x36ba080c66d069d 0x12ec680866d87f6 0x250c0ce8aab097a 0x23f633e86851172) (w 0x126e24f849b0d29 0x127e25e866d0975 0x22343df80ff0f05 0x3fe72082d9109a)) (q (w 0x1fe45fb88b90b75 0x99c07f87eb0ed2 0x12ea07fc09b0802 0xd2c55584bd0d16) (w 0x40433e86c504c6 0x67424a82d91172 0x21bc3dd8889114a 0x1dfc3fa88451cae)))) (q (q (q (w 0x103c47945bb8136 0x14ec6ed85e70bc6 0x1a2e2d087828cdb 0x227c479c2830cd9) (w 0x2fdc31c89a514ee 0x168404d8873092a 0x1fca592c0a90d16 0x18e44d28a7711e6)) (q (w 0x1fac3b4849517ee 0x26c07f85bb164a 0x3fe4c8897f0152 0x120c29585151851) (w 0x312c56f8c8d0766 0x26744e88943033a 0x1a0c342821b1172 0x99c1a689f50cfa))) (q (q (w 0xb6438345158136 0x1fd472b88a5033a 0x1c1e1fd88e28b77 0xaa4219826307fa) (w 0xd2c1a684bd0976 0x18c433e86c502e6 0x50c5fb86391172 0x1efc3c18873092a)) (q (w 0x238e04d884d111a 0xaa421982630e0d 0xd3455584bd0976 0x19f436281730696) (w 0x50c31c88b90c62 0x1fac3b4849517ee 0x16843f787ab0fca 0x26444bf809b11c6)))))))))) (q (w 0x3fe05480ff062a 0x71c06b896f132a 0x68c054813d0812 0x4f60868e1881af) (w 0x35c154c2ef126a 0x813 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,297137347494770285183347638311),(4,14794586003383372562438),(12,1188999232510689289),(13,479173073410974450647488144716274939863054),(14,20771215915279992755492794126762762269),(15,50180425894264476946820393908281098274),(21,101167351849095),(22,9298262511619103187123),(30,9335115465721481019580),(37,954875284208885897),(39,5111781296414861154410959290499096),(41,747805852612901954708832616486),(42,827043686533867342118183862342),(46,128451098641342737766514699),(56,1062978719843827886),(58,2028404384167642876792489273040902),(59,9335174031210683580598),(81,11678122127),(82,129758144512204),(84,1425454),(93,936836693155233932),(103,6368958896100940945220406138470442),(106,127242468005662085500534803),(107,7084391997502022492313),(110,950360688727310483),(111,914334090999971996),(117,1121524412534620214),(119,10551785325185745502233),(127,344406965286544745905353536405043986161696),(128,3813556014708317592197497857761294),(130,31074416523183080059600681323978809361),(132,12282175623),(141,47525417885100442990887960881211252750),(149,1094478076094898330),(153,7969714099905478418568),(158,128105454166169),(179,12483526811),(180,1414228693312036890),(202,111225787599529900205940815),(203,132506721845329),(204,139104933011672),(208,18136064199188363872485390),(222,579412159192202771585355431983),(226,12886081569),(241,11419319741546961422224856298497859665496098856992),(242,1819509228529090594),(247,1324114369164140550),(249,96216999379079),(273,8296332496021207130562548075782162),(274,10994520702001000833034),(275,10994736881380184383498),(286,2515266406971510306941989988876316),(290,560806112327559904653583697038207839625245),(294,71948258538071699694848073926311141390),(299,101716571013262),(324,3200327097113337261698534762414663941807669274),(327,34458075451054643992690706),(333,594281946773318595245561471008),(338,794830349495662835124685733920),(340,16711606425),(341,114859759342597481028821024),(343,517249969341432039186687935647780430217282),(349,37781330205429361757511722),(365,1116998270905163831),(369,297135834677153679078179749912),(420,19647258430253989441560593),(441,940939013525403965817992208413),(442,14794739153262386675778),(453,1468229558448218118),(457,126457260597382),(462,34714589253346086977417229694064527287759648817184),(464,1121528814205984944),(465,124523196739434889154707464),(469,132505715417264),(470,15906709713),(478,20771479611373918284407259527203119136),(479,297137347494842340577020051490),(481,15705145547),(482,1121528814205984976),(483,15705137290),(485,1032515441575152628765896966170),(492,29319808829410534100279318),(495,129207784546474),(499,53198639723788536736989320),(516,9187343342651827298457),(517,626471715551038917278556504230),(518,106390084321065885076029457),(523,16107839632),(524,117112015749264),(526,2332724719933924086383570313297926),(528,1522279351851835410),(531,133055135768722),(535,264946977058585738679398146062),(538,309514329630138465305336471574),(544,76171514199765411928932528),(551,15637799054),(552,1099011914909556887),(558,133606435250206),(564,37783396411922745173213213),(573,1121515617918664857),(574,1121502421899804825),(589,123314123386407213708361757),(591,67797767492822911137718506662618742816),(593,1085473625417711761),(598,16913244316),(599,34156139337730741036646417),(601,98832748210268439733944326),(602,1715924790516842528),(603,34155991763778153507848224),(608,2535581007247682056356713288040480),(610,194620672491619),(611,194621209362531),(613,5050916748228279694518374927654944),(614,16242229475),(615,16242262243),(621,14020088512500852293692),(627,136905372598417),(637,37783211944482009621430304),(638,1621361843598311496),(642,1121530463137759433),(645,309519165923820841466545766479),(650,279803768244499927495080149023),(659,79170139185167),(666,277331515939669825596508438562),(667,2515288693821595332952751874785324),(668,1445708812874612768),(678,7708187196958688130282974519984208),(683,96768768532615),(691,121509726724252),(693,123616834470152191827386402),(705,9298248970029465772060),(706,710652844971044110869247524896),(708,297140974715023048830643175458),(709,13724936103172250435636),(711,794833976715789493584905240608),(714,1139547061408858300),(724,1837534626316075062),(728,37783396411922745173442592),(732,1002768005516987078039959044162),(733,41210936098294595000126596284309299214),(737,136905574211810),(747,8458074324795364698291946002014234),(756,14351864145614343323654),(757,106389936675052951844421657),(758,14499438098204019736582),(759,297135835857880420980431011864),(760,14647012050793696149510),(761,1414224295198343194),(762,14942159955973048975366),(763,15089733908562725388294),(764,1842027226665943074),(765,3449143),(766,3023169),(767,15828423408012115968032),(768,3547451),(769,309519165923766794971811274812),(772,3252489),(773,792372903211281205311991709710),(774,3318025),(775,3350793),(776,1769969632628015138),(778,3318029),(779,3350797),(780,3481873),(781,3514641),(782,3547409),(783,1787984031137497122),(784,4464548965583463874585),(785,163424406938721689829441093638),(787,3449113),(788,3547417),(792,3416349),(793,3514653),(794,3547421),(795,3023135),(799,3514655),(800,3547423),(801,1805998429646979106),(802,14499591248083033849922),(803,3187043),(804,3187015),(805,98833855168052293745909794),(806,1139547611231617208),(807,3186987),(809,3219811),(811,3350827),(812,750248187656341085507639566350),(814,3481903),(816,34155991687194967395319822),(818,11806479192865622130736),(819,1292586425543950368),(820,3547447),(821,74957828291419568188260376),(822,76473450479718101641560209),(823,8892326058356624605360),(826,106115557187614),(827,307039355139028688265558638620),(828,3350845),(829,15705358563),(835,3547457),(836,136904701657263),(837,136349911277596),(838,10552217703737335218207),(839,14942313105852063088706),(840,136355885244595),(841,124804368777350),(842,15052993570294320398402),(843,80273610948638),(846,1035908187906162790),(847,3187019),(848,1085495067505336465),(850,3481935),(851,3514703),(853,34458075586179676921987090),(855,1089951383434608754),(857,297140974714950986839901093940),(859,29319698112943135964528654),(860,136901547057303),(862,3514715),(864,534854176828931903333271257224),(865,1080944184179867760),(869,13614206086488030568480),(870,702641815480746077),(872,1053922586415644778),(873,3579064710499651502097),(874,139104530219221),(878,1819520227202613320),(880,1860046026913169450),(881,267427390867211961919565250574),(882,1562807901146923050),(887,2271899778577775247328590166507564),(888,2842959),(890,121510599155912),(891,1139544862318485724),(892,1135039612953690316),(893,127005942538390),(895,3416435),(897,15975290227836303171606),(898,136905506963669),(900,1085489020191482032),(901,1053945679448522926),(902,6936818042713121456274),(903,8633918497494601515146),(905,1562802403186180128),(906,109411771653769707727052827),(910,1094477526070608022),(914,1589806406348177440),(931,132506722107577),(935,684627416971264024),(947,132506990731457),(952,977397129965658290),(964,6775072594736872621048468771045406),(980,1094477525197996179),(994,1562766114872803342),(997,27808651491856696255627278),(998,1860037229746405402),(1000,133605830336563),(1001,100954013859463703286112270),(1002,34156139369260888915304480),(1003,133055471313042),(1004,9335169527061703000269),(1007,264948488215860256965866528782),(1111,783705507583754289),(1112,13429788191944845393964),(1113,8855301942176215605295),(1114,12322934001327489499206),(1115,121510599205058),(1116,3383583),(1117,2629919),(1118,1445673074652561430),(1119,1117019159009239136),(1120,1117019161626460249),(1121,2974017),(1122,1292568831210160160),(1123,1117024659184681049),(1124,10551947470165694996502),(1125,86447346525242053827764246),(1126,136904701575321),(1127,1292568830941724704),(1128,10551974489564368805902),(1129,1094503917638443206),(1130,119310703411353),(1131,3383599),(1132,12986944725439260139551),(1133,2892063),(1134,13023757126250176700438),(1135,3383611),(1136,12765561280205473407007),(1138,1094504467595583690),(1139,9335169527061636006076),(1140,12282380438),(1141,1445681871819456526),(1142,15839617219),(1143,100615380738099),(1144,119311240405195),(1146,133605830647955),(1147,1058448728514674830),(1148,103366643630123),(1149,6125995858831688525919073555701774),(1150,29322725930164816423163065368326040398238706679814),(1151,828762948495417479),(1152,76473524293741835720483018),(1153,309519165923712734181814820878),(1154,11806425149669892284448),(1155,1080949679992873053),(1156,14206428078128464511811598),(1157,96719821358681035907727392),(1158,101167352135703),(1159,30408625944960421894378119083044626446),(1160,10551947470165694996494),(1161,86441775180659589822799886),(1162,15436529785),(1163,16644882614),(1164,11142315338119512449038),(1165,91280762353385084899541006),(1166,7822288785896996495509),(1167,8965991420966902775942),(1168,129207850967130),(1169,8296446400106786553870087828635682),(1170,8892375605098747134086),(1171,1062978716488294539),(1172,1364608281359892494),(1173,2629947),(1174,309514328670813196232205615135),(1175,725165861937872960),(1176,1139543212648366288),(1177,1044962122311065775),(1178,136904768422041),(1179,1139547611231568050),(1180,1139543212648317130),(1181,19647258394216945615552526),(1182,851266649557827642),(1183,3121505),(1184,1715924790516776992),(1185,3514721),(1186,13023910258534722691104),(1187,307037240588872625725987373084),(1188,132504104665248),(1189,24181431311148993462222862),(1190,5050916748228279694518374927663136),(1191,3383643),(1192,2892123),(1193,27808651491857247890653210),(1194,3416379),(1195,2580767),(1196,80273610948698),(1197,3121499),(1198,1134987379708313724),(1199,864771402066083904),(1200,80273610948704),(1201,837749804301860922),(1202,1053874751552184350),(1203,1589806406616612896),(1204,1445681871819423758),(1205,2028404386284037923462672724082694),(1206,12214804558),(1207,16644489294),(1208,819735405792378934),(1209,3547439),(1210,3416445),(1211,136905573728409),(1212,1139547611231428761),(1213,977381181140508729),(1214,14315123807345938333762),(1215,16644489246),(1216,136903694680231),(1217,103366643826827),(1218,136349105971216),(1219,136905372598448),(1220,1058448728581857446),(1221,1062978718233223343),(1222,133053792854080),(1223,136355683762240),(1224,136352328237120),(1225,16643784759),(1226,16644489312),(1227,1085473625686343855),(1228,1094504467595583658),(1229,1040432131049119886),(1230,3383631),(1231,2892111),(1232,1589814654229069838),(1233,29319845686895725640941582),(1234,3416411),(1235,9298280537558256320614),(1236,1139547611231748312),(1237,2744607),(1238,24181431293125797785845774),(1239,1139543210634641553),(1240,132506654916783),(1241,1044962120432017583),(1242,1040432130981970062),(1243,1134992872366907451),(1244,8486340029205837258813),(1245,8929061886975671803965),(1246,15503745190),(1247,19647110820264355939139598),(1248,34155991763780352463994912),(1249,80273610948686),(1250,85768349671451),(1251,14508844000472858901004302),(1252,132505111232679),(1253,106114617491598),(1254,106115154436238),(1255,1035930179346415643),(1256,3481969),(1257,1914091971019407408),(1258,16912711773),(1259,138554573168849),(1260,3383659),(1261,94905289007702009469853725),(1262,11806208971939372072977),(1263,6494024117452704669832),(1264,279806791481534797538126069802),(1265,127008761258150),(1266,37783211921949166198521888),(1267,1035927975893524519),(1268,3121515),(1269,1855518784631537696),(1270,136355885326525),(1271,247607957051759257103510880262),(1272,7708108003858232444792497196466208),(1273,55616491363022193669849224),(1274,19647258394225192691040270),(1275,309514328670813191283866214414),(1276,37783101309053563100954672),(1277,131951059804241),(1278,127558851551271),(1279,9150422825756194070571),(1280,1139516821147566234),(1281,6491118845475226862268143154495502),(1282,14020088509750529450013),(1283,129207784136843),(1284,129207784038539),(1285,96718529974000387191210001),(1286,1360165705768886314),(1287,136355885498585),(1288,3481963),(1289,11745443982),(1290,109411771653779054783848495),(1291,3416427),(1292,132504104698039),(1293,96218408689806),(1294,111230510447942460804562992),(1295,1950091627960090666),(1296,1085497268072218825),(1297,1139544860908855483),(1298,1657454966879428688),(1299,8560226104488653357120),(1300,1080959577744744497),(1301,869298093920878737),(1302,14020088508102268911676),(1303,13577366650333239574576),(1304,34155991763778151360233489),(1305,16175169744),(1306,100615380688935),(1307,9298280542513307254996),(1308,828759099600601193),(1309,874060931337305936670510252112),(1310,136903694680169),(1311,136903694032953),(1312,16712106200),(1313,136903694680241),(1314,34156139261147557071765518),(1315,12953551008),(1316,1094477526070509718),(1317,1094477526070542490),(1318,29319845722916825407553568),(1319,1099011914909311159),(1320,133603213631638),(1321,133605831188693),(1322,16712106185),(1323,8154384215269987958920),(1324,869290945081884715),(1325,1139544310682984601),(1326,1094498968359362743),(1327,2842911),(1328,2028466290842674116885172300431366),(1329,11806479192865420607517),(1330,2535566147130843000300927109513230),(1331,138554371817693),(1332,132506990739649),(1333,34155733486843123370377230),(1334,13356005721448725102666),(1335,1121528813870252208),(1336,869298094457725081),(1337,9297978704020017471542),(1338,27808651491856696322809878),(1339,104576031414278396255133725),(1340,9298244509318241820880),(1341,29319698112917294823981078),(1342,29319698112917294823981070),(1343,133605831123122),(1344,10551803340134145040406),(1345,14027415690),(1346,8634116660276386717862),(1347,1562802403186245664),(1348,29319845736440270149648410),(1349,111612913737874),(1350,15503999174),(1351,133606435250374),(1352,279806791223248859707182989344),(1353,136901480038550),(1354,102815746965565),(1355,16712098005),(1356,13577312604388730871887),(1357,1121530463808970968),(1358,8966176068551893532811),(1359,133605831155925),(1360,9298276039463033012434),(1361,73449401725068866288173190),(1362,132506655146150),(1363,132506655146167),(1364,1932088225909227534),(1365,12987052816778052313120),(1366,12987052816778924392473),(1367,1873550777474809888),(1368,1085497266327126161),(1369,37782510927659966457446429),(1370,240188176272918691969226989599),(1371,8966180598543021744322),(1372,24181431311140196295327758),(1373,869297544769020057),(1374,1139516820946133145),(1375,29319845686869884500394006),(1376,309517654397557380915957006361),(1377,8523269561548874842287),(1378,1855597951952060448),(1379,73450914385104509913620614),(1380,837769598262952107),(1381,106114684551321),(1382,1121529913113510099),(1383,23879015370781403396653070),(1384,101167351095335),(1385,1878069771338743868),(1386,1508768004824694864),(1387,132504104698040),(1388,5050775587399456383787711003484192),(1389,106394659649572349860872224),(1390,136904768684215),(1391,111225344855148633803726895),(1392,100617193570454),(1393,76473524271223836979593404),(1394,136904701657304),(1395,127008761127095),(1396,133605830836371),(1397,9335174030111306096834),(1398,37783212016548400826384464),(1399,37783396483989137116569680),(1400,846779546028187787),(1401,1058449279075721355),(1402,1139547611231781084),(1403,1855536378965262368),(1404,129758143275051),(1405,136905372827856),(1406,11584965138294637936671),(1407,1121528814205903053),(1408,128106058186928),(1409,1121496923670519958),(1410,240188175867049786649616834577),(1411,3579082724901046706193),(1412,851278747542053002),(1413,16711999714),(1414,9298253514867826393298),(1415,10551893412126692425745),(1416,96718234826095207838384153),(1417,101167352135815),(1418,24181431293125797785845777),(1419,1121530462130938039),(1420,134702188167317),(1421,1292583126337929242),(1422,15089999657227778498594),(1423,9187573055923462799573),(1424,11806461178467179560985),(1425,104576695564619044209549341),(1427,1630433372470599754),(1428,9298276039462093471922),(1429,138554573152451),(1430,128654538793103),(1431,227808473021290068920909422617),(1432,15200626076827052007456),(1433,134156726722611),(1434,1094501715594895510),(1435,34155069322960886986653713),(1436,76171514199766513923891408),(1437,10588994098295986184221),(1438,2974031),(1439,100957333674368742474727496),(1440,101167352135857),(1441,106113609998385),(1442,3732416480631746550397719739105311),(1443,12765628834750780817487),(1444,114856845130878787506634812),(1445,1094477526137757862),(1446,136904768684225),(1447,138554573168861),(1448,7464753749122787689680940827271182),(1449,1139544860908806301),(1450,76473745654662473696542925),(1451,7158183480145401471146),(1452,1139543209359646895),(1453,2271899778577775247328590166507581),(1454,86441110953739604382162961),(1455,106115490054193),(1456,9335151511563212128460),(1457,86441553765684209432911889),(1458,136903694131257),(1459,34155991687204313848217632),(1460,1121523865061171383),(1461,12765709898993713274909),(1462,1135044011537268920),(1463,11806353092076122865689),(1464,9298240006267967611082),(1465,127005875183766),(1466,1932097572630626384),(1467,98832305488410670100766730),(1468,9298280542513307263160),(1469,1139532215182966941),(1470,9335115460773275992221),(1471,1121502422705299632),(1472,15503646873),(1473,1630397080600928354),(1474,1441253597462929440),(1475,1878069771875745884),(1476,15503999187),(1477,19647258389713345988182033),(1478,14020088509751939129436),(1479,1139516820409286813),(1480,132506655146185),(1481,1094507216374653129),(1482,136903761952962),(1483,1139547611097555160),(1484,9335119983615564906690),(1485,132506990485703),(1486,132506990485680),(1487,1121523865061171353),(1488,127558852591799),(1489,11806479192865622130720),(1490,11806479192865622065184),(1491,1089974476467519658),(1492,127006881423459),(1493,842273746773524627),(1494,111230362855973273595412528),(1495,136904701575351),(1496,12765561280206010277917),(1497,7969822190145161576593),(1498,15237573616967099367498),(1499,5050854819189338533401534304747552),(1500,57128644878783260614418486),(1501,846779546028163211),(1502,4612122915974116933661),(1503,1116992773347090489),(1504,1945608371512672288),(1505,309514329630138468605683433504),(1506,1094503917571096746),(1507,869290946491195534),(1508,623996738956468816301122650142),(1509,117269494144196338226946082),(1510,122407096840658888262115334),(1511,11806208973589042167833),(1512,122105197422654854925770786),(1513,29319808829438021958082586),(1514,792729752825897095),(1515,1085463728873414798),(1516,1058449279075868826),(1517,8633913992245169733770),(1518,106115488948257),(1519,127558852821167),(1520,129207784259722),(1521,29319698112943136232964110),(1522,264948488215770193770485899281),(1523,106113610752145),(1524,1094478076094660755),(1525,8117414157133615882380),(1526,8597119583838905966732),(1527,37783211944482009084559392),(1528,127005405601962),(1529,132505983910093),(1530,544755278406032920444406988938),(1531,10551947455322220896270),(1532,1441255788969852960),(1533,702614870398582801),(1534,1414234190802927642),(1535,3732416472773544201412099336036366),(1536,1135044011537137876),(1537,1657454962584191024),(1538,114912589840528),(1539,873796744135131270),(1540,8966135548799832473746),(1541,2028404386888390116771249403281414),(1542,1040432681274695830),(1543,684600475714592801),(1544,32340979549718945017839630),(1545,15503999177),(1546,8670987639222433071242),(1547,32644945066125572801159182),(1548,1121502422369714342),(1549,1139544860371943580),(1550,6862837375892594237487),(1551,18136064235225958058344462),(1552,8707800053779794886714),(1553,96718677547955175890878481),(1554,1035880694544719911),(1555,1121528813870399654),(1557,9664061455),(1558,105565330923584),(1559,126456723587136),(1560,15436529742),(1561,15436529760),(1562,13577312602188029493265),(1563,131956831862896),(1564,34155733468823776722681870),(1565,1121502422637977753),(1566,85767141941275),(1567,102265051004955),(1568,1080966175620202523),(1569,12987070831177165439005),(1570,160949132097932079029763121166),(1571,15436529694),(1572,138553901629564),(1573,12322934001327489499150),(1574,111228259463236327041671215),(1575,1135039063265132714),(1576,105557411618831),(1577,8929021365024385925136),(1578,1135043461848514738),(1579,1135039612953886896),(1580,1094503917638443174),(1581,12416573610),(1582,1134992874514653275),(1583,9150287705671201398812),(1584,1116976276981891161),(1585,837755298839748666),(1586,1860030631871332366),(1587,1139543212648366256),(1588,309521584144385946649568313378),(1589,12322906976431257542726),(1590,12322906976431257542670),(1591,100617260753031),(1592,136902151110816),(1593,1139547611231781052),(1594,14020088509751536353357),(1595,1878131345130750012),(1596,1139544862251368636),(1597,101716638163086),(1598,1058470169796796554),(1599,134156727500947),(1600,1053911039865626654),(1601,100617126535338),(1602,7158165463547868733606),(1603,1085497268139327673),(1604,136905573728423),(1605,1135044011536875687),(1606,12987016787981905813536),(1607,4817305368020009602160611056382087641258385422),(1608,128655344214191),(1609,134705611301043),(1610,1139516821147680944),(1611,12214755358),(1612,16241836062),(1613,139104932995102),(1614,1135044011537260737),(1615,1139547607875936432),(1616,136905574121665),(1617,119309361143974),(1618,58829174300702),(1619,12765628834750780792858),(1620,1085484072456175761),(1621,132506789003294),(1622,1139547611231355057),(1623,13355929156955920621615),(1624,138544975421470),(1625,1094503917571219657),(1626,106115154444448),(1627,16118755626189814193650019795971743758),(1628,106115154436256),(1629,128105386918038),(1630,134704335896755),(1631,96768768655499),(1632,1089973376754573478),(1633,101167352127641),(1634,972878685320454279),(1635,76472675504782428916056208),(1636,129200267509790),(1637,15771574302),(1638,1135044011470176432),(1639,128658095595687),(1640,58639839069350577686372486),(1641,37783211921949165929889821),(1642,76473745654660269773086736),(1643,112163810410637),(1644,100059182391311),(1645,12987016787981637378080),(1646,39553270871183151380703763555361585130001186037774),(1647,1932097572630626336),(1648,1134986279256858705),(1649,702640713217220636),(1650,1053944579198673062),(1651,1121530459983372438),(1652,873798943158386822),(1653,79172421288017),(1654,13355924648408021327914),(1655,130302598029450),(1656,101167352135833),(1657,9298276039463032807607),(1658,15237492540077366697998),(1659,76171477315285562806436023),(1660,1094477526137757873),(1661,1089950282312196177),(1662,106115490054319),(1663,136902151209135),(1664,123615100178952994481725446),(1665,1012654900665982928595003260938),(1666,106115221422225),(1667,127558852591801),(1668,1094478076094898346),(1669,101167352135827),(1670,1094477526137757831),(1671,18777373889419200718953653516160606242),(1672,102816283967549),(1673,1053969871388590215),(1675,102816686727315),(1676,8670987630975357599883),(1677,648580472037040158),(1678,1040432681274720431),(1679,15200680128819680116784),(1680,15436029982),(1681,136905372786839),(1682,76171514204269011489194167),(1683,122106120012095857086529570),(1684,133606165790750),(1685,101167352111254),(1686,100617059246230),(1687,2292167328366708793777896890294289),(1688,9335137996364001443984),(1689,1035927975088218151),(1690,16242229430),(1691,85765866643483),(1692,10552240204141474078734),(1693,1139547611097211064),(1694,1139547611231748280),(1695,7181434955),(1696,128658296430698),(1697,133056612319338),(1698,139104932995265),(1699,264946977058585753522872246294),(1700,1139516821147631786),(1701,1139544861982597307),(1702,96768768655403),(1703,56221544654215406439940154),(1704,15436529779),(1705,684626314707345437),(1706,66498447197151379519078544),(1707,16644980918),(1708,16644980832),(1709,85768014356507),(1711,6862891406993494630427),(1712,100953939833753197487767566),(1713,79167052046361),(1714,225322920576877649162462814222),(1715,16241336416),(1716,4665414768478992427858285438558240),(1717,225322920576877649162462814225),(1718,133051376934940),(1719,279803768724178316658479456278),(1721,11806425149670160719904),(1722,11806208974138932191257),(1723,138554573168781),(1724,1621361843598065703),(1725,106662896787594),(1726,136904701575361),(1727,52779712503823),(1728,23878056036510077672480790),(1729,19647110815760756311769105),(1730,138555110088899),(1731,1099011913835569335),(1732,86441553675605619815735313),(1733,264946673646399610962649014289),(1734,15975317252734481530905),(1735,11806461196059701379097),(1736,601697498894834647785387901073),(1737,123315045737123898500644930),(1738,626470506366937841476809498769),(1739,837770698042949747),(1740,1058442681200525451),(1741,117570471175457090184601610),(1742,1837524727892598790),(1743,15827851404130195546144),(1745,1967817821630490199919465393753594343009768475436633128992),(1746,96216797290539),(1747,282280555386455861530536280082),(1748,616567590700032047328494035089),(1749,16617155289764583561958757454873444358),(1750,1072075721095061590671534202894),(1753,2170445636063934371261629612638225),(1754,1860004240370647054),(1755,12765583798204147130397),(1756,9335174030111171993776),(1758,1139547611231649980),(1759,792376528217830102324822147098),(1760,18777313061998336828591735116642123802),(1761,12214804570),(1762,195614173465484308626752667679),(1763,343046001769459591154332473474569732358174),(1764,148570638399438489150583685134),(1765,2028404386284037923464322595741730),(1766,14020088509750865256508),(1767,9335137999113586016450),(1768,9335174031210683621558),(1769,1634859997224173600),(1770,1360184397399375886),(1771,122406174417886809864421391),(1772,116010960470195),(1773,1139543212648169648),(1774,1292559484488859662),(1775,8458542304514273450104985848602655),(1776,104576031414278396255363103),(1777,13577312602189237706800),(1778,1085494517279621265),(1779,1878059875062857770),(1780,132506990354608),(1781,86441553765684210439553055),(1782,1089973376754573487),(1783,101167352037399),(1784,101167350997015),(1785,86444985328445285539766286),(1786,22106550441386830718465656226795214718469868232718),(1787,1135043453593067613),(1788,2028466285401511664806881327800326),(1789,828762948562706567),(1790,222849156487340519047714390022),(1791,9298023807094353002650),(1792,10551893420373096783894),(1793,3793266213132243371076600690114591),(1794,1094503917571121322),(1795,702630266581557309),(1796,9298280541961001115832),(1797,9298280541961001042065),(1798,136905506840755),(1799,8486475166888049688710),(1800,9187577539179641766041),(1801,9039999098385983758502),(1802,9187527987483609186358),(1803,16644489306),(1804,128105454166166),(1805,136904701427878),(1806,995398333932773533),(1807,9298262516566905512115),(1808,12987070831177165438993),(1809,100617059180686),(1810,100617059221646),(1814,344405803023337388795743024533462777462920),(1815,76473450376141908490027165),(1817,6491118808599336832133614406869006),(1818,1135043457753817181),(1819,8782746403266620561577615816794126),(1820,9335169524304802873450),(1821,9335119933581074186256),(1822,100617260572822),(1825,344404971363421421651615620782007716675598),(1826,23878683284360327426474001),(1827,132505111437488),(1828,279807093454708262015361998880),(1829,138555109589116),(1830,1134986277444886544),(1831,279805884528888647386187292704),(1832,5821668106002793356240876059492381),(1833,11843057419692470886414),(1834,9298239962829606625341),(1835,1080949679992332315),(1836,279803768724178326555694850080),(1837,126456052187152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e43678aab093d 0xcac08082d3049a 0x127e04d8315064e 0x23f446b802304a5) (w 0x127c1a6893b0cfa 0x2aac24d449f8136 0x67445c85f90d8a 0x26c193832b02e2)) (q (w 0x8c2fb849a82e3 0x94c55580c9027e 0x22e446b8943033a 0xd3449d867d0d0a) (w 0x315209fc09b02e2 0x16dc08041718992 0x1b3c71085b1062a 0x219413284931c6e))) (q (q (w 0x218c39788550f2a 0x124c5e047079856 0x1e9443984031c6e 0x12ea471c8ad0e7e) (w 0xb4c12686cf0b6e 0x12f42d88ce0849b 0xd3c18a86851286 0x23ce615824d0202)) (q (w 0x86c47ec1e704a9 0xa4c6848a490cb2 0x2c962ce873c8cb3 0x16c418a83450cb2) (w 0x43447982650e82 0x37f21a2c0a91856 0x16c0ce80c90906 0x19f401289f51172)))) (q (q (q (w 0x4041a789bf062a 0xfcc25f835d0b6e 0x38dc35486cf07ea 0xd14726840304ca) (w 0x16e0548c2b05f6 0x332c3628cf50f3d 0x1c8c6588403097a 0x1c1c471805b0f2e)) (q (w 0x5a02dc0a91856 0x1c1e0b1834582c2 0x292443c81050406 0x167443f859f0526) (w 0x20e439987991102 0x16e0b6810d00b6 0xb4c430829319e1 0x1e5413281010b3a))) (q (q (w 0x2a461588630e5e 0xf3424785ee820b 0xfcc25e84bf072e 0x38dc35486cf07ea) (w 0x1cfc3d288730806 0x17be426888d1102 0x33c2126c24d0201 0x434149865905a6)) (q (w 0x9341328b248cb3 0x9360548c2b0cb2 0xdfc01981f90725 0x1a44507859708c2) (w 0xbac0868cf1059e 0x1964126848d0bca 0x93605483371856 0x1e7a348c26519b9))))) (q (q (q (q (w 0xfcc1db88e39996 0x1c8c20186910d52 0x9343c3879b0f2e 0x17340b68c2b05f6) (w 0x9360548337020a 0x9343cc86591acd 0x16c19b81050bde 0x102406b81a3022a)) (q (w 0x16e0548c2b03a6 0x2632082c3851551 0x9364158e3d0526 0x35c086840900b6) (w 0x17be3208bf680b7 0x218c3b9846910c9 0xe72479c9d510ae 0x1b145b585d30ad2))) (q (q (w 0x22e44d289750cfa 0x1e0c1978bf70c72 0x213444088ad10e6 0x4ec6da439d93aa) (w 0xb4c1a58dff0cfa 0xa4c32c8cf1062a 0x16c41978d6c931b 0x283c2ce88aa941f)) (q (w 0x26c1ce898d1ace 0x2f243cc439d93aa 0xe764ea88f3073a 0x2184479c2931c79) (w 0x434431898d8b3a 0x38e4141855e941f 0x12f464683f9114a 0x22e44d286c514ee)))) (q (q (q (w 0x1e0c24a8bf70c72 0x2a404d888110e6 0x2c9608688f29553 0x19b25e0c59d10e1) (w 0x228c44e849f04c2 0x32343de88491116 0x2694362859d14ee 0x35b45fb86391172)) (q (w 0x319c44e449f8136 0x26942ce8a771146 0x8146b68bf70c72 0x145417582cf0416) (w 0x26c5e0849f062a 0xe4c21e8460893f 0x235420881370706 0x1b3410580130ac2))) (q (q (w 0xbac08482cf0df6 0x1f6471e8291008e 0x4fc130826710de 0x21a43d988330eea) (w 0x434592849f091a 0x42424a8d6c8213 0x426592810d093e 0x2a45548b251ace)) (q (w 0xa0c4e482ce827f 0x16743d1443d85d6 0x283c09f87a5164a 0x102405481a3073a) (w 0x93402d81c701ae 0x16e06b8409021a 0x202c24d84ff15b5 0x26fc0f582d30bf2)))))) (q (q (q (q (q (w 0x20243ff87ad138e 0x4fe64d87a081af 0xcac171424d84ce 0x1a141a6834f064e) (w 0xcae0fc8cc0864f 0x94c0cf82d31be1 0x1a1c4b9864113ba 0x1ca420188d90d9e)) (q (w 0x68c5de876b038e 0x1a44367439d8136 0x74c201816d11b2 0x20243d681a30e52) (w 0x8142ad44098136 0x19b628685ca893f 0x14946ed8b9d1809 0x66440a46cd8a76))) (q (q (w 0x45465b84931bea 0x197a3ecc5ab100a 0x32f41298461020a 0xb3c16685c903ce) (w 0x1f643f0810d05de 0x200c201826508f2 0x12f42db8724820b 0xe760d18493073a)) (q (w 0x16cc4808555101d 0xedc2468461101a 0x12f440883850766 0x1bf42ce83f507e6) (w 0x1a4423186a90d9e 0x4341ce88150812 0x41440985a10fc2 0x201439482650806)))) (q (q (q (w 0x68c3d688091006 0x4160e9816d1856 0xe7632e867d1c65 0x244c132863d1172) (w 0x30ac3f488550e5e 0x21bc18e85148813 0xafc1a4469190ea 0x21d418e8b8b0572)) (q (w 0xe743fd43498fd6 0x37ac5e1863d1172 0xd2620182650692 0x16ac65b81991be9) (w 0x1a9464787d2873b 0x18f432087f30436 0x1fac6f58d8b1aca 0x9942018349073a))) (q (q (w 0xc74144439d822a 0x22cc48c87388513 0xa243a08cd51ba2 0x169c2d287370e7a) (w 0x55c6f5863d0cba 0xe7439387310e5a 0x11e42d58c2b0812 0x244a1cec0a90552)) (q (w 0x21543978a0b1176 0x102661587e910c6 0xf34392c465128d 0x1b3c1f98aab11b2) (w 0x20cc65b8dad0d52 0x1f4e20188730fd6 0x1ec00c86090c25 0x2b412984bd07ae))))) (q (q (q (q (w 0x186432e86c5015e 0x18f445c821f043a 0x55c6f58d650da6 0x100c1a485cd0fa6) (w 0x2614393401984ca 0x30ac20480190693 0x79c16982ce8033 0x19f412989dd0813)) (q (w 0x182631e88b90cba 0x2154397891304ca 0x16bc46c46139856 0x126424e89431b46) (w 0x16c4342821d0442 0xc7461189f70a96 0x21a420188750d22 0xf5c392421d9066))) (q (q (w 0x2b455584bd11b2 0x22e430c86c507af 0x1a4641984030c7a 0x100c30d894307ad) (w 0xbf412843d79066 0xf5c342865f069a 0x8742e68691033a 0x37aa10ec26510e6)) (q (w 0xf5e132821d0c12 0x18261298409069d 0x1a464aa831d1bbd 0x1c962958a151c75) (w 0xfcc47283b70e71 0x2e742af83f9180a 0x28a434887410e4a 0x1cdc304826104ce)))) (q (q (q (w 0x19f42ce859f0e7a 0x22e450b865d0d4a 0x1cfc6f586390c7a 0x43430983d70e62) (w 0x454082839d0032 0x16c0548c2b0346 0x21fa082c1d302da 0x21e46e887258b4a)) (q (w 0x21ec3f681eb0fa7 0x43458147d99106 0x18223ecc1e70fb2 0x22042d087ed021a) (w 0x19f41298c230fb2 0x18f445c8d8b0cba 0x219c3998deb04ca 0x30ac082880710ae))) (q (q (w 0x41602d80a90346 0x8ec15382b501ad 0x944129834f069a 0xad62d3880a81af) (w 0x197406b826114de 0x12f41fc867d0c7a 0x35e5fb88b90d8a 0x9847288ddb1029)) (q (w 0x35c3f0832705de 0x20243d681150b56 0x1b1425e83f90c7e 0x17e206bcbf71172) (w 0xd3c1a6823b054e 0x20546ed826104a2 0x204c23282450d2a 0xfec1fe880f01ae))))))) (q (q (q (q (q (q (w 0x12ec646880d07f2 0x19f43628a77097a 0x18f445c89a50cba 0x26c6318bf70c72) (w 0x202440188050ed6 0xc1206bc7ad0ffe 0x1a14339834d0496 0x3141e98daa848b)) (q (w 0x232425e84bb0866 0x18fc4a1817302ea 0xc6c24a82450c66 0x216442a8c3d0ee6) (w 0x26c049882f0f62 0x15b46d34097812e 0x12ec21580d307a6 0x36dc0ba8303097a))) (q (q (w 0x30f43b9831b092a 0x24d2062c85910aa 0x21bc169824b8a1a 0x1dd418d85150696) (w 0x22e436280c50cfa 0x18e43188955134a 0xa6a1e9c0971a72 0x37441698a9b120a)) (q (w 0xa243c2864d0b1a 0x169c2d2877b0f02 0x22e433e876f0ed2 0x1fbc14742898b56) (w 0x98c151856d0566 0xd2c181817301a6 0xc6c24a8db7069a 0x26944aa86310512)))) (q (q (q (w 0xa2645c867d0c72 0x12401f84e90725 0x2c6465e813708c2 0x33c416789350b92) (w 0x55c144810d05de 0x18c423c80c507a6 0x1b1431c89a512aa 0x2a404b8d391172)) (q (w 0x87c1fd8078807f 0x126c17f84bd02ea 0x2f442fc82870c2a 0x98c16982df19e2) (w 0x16841a6834b0fd6 0x1dd4555831b0282 0x215443487b31066 0x18e44aa863110e6))) (q (q (w 0x34e445c86c50cfa 0x18c40624049812e 0x1b1431c89a512aa 0x1e604b8d391172) (w 0x1fca062c68b0ed1 0x98415983f91bb6 0xc0c25e8a770b76 0x125428a834d0696)) (q (w 0x255402780c50636 0x1b1433e8639134a 0x13e69c81571172 0x5d625d83b50b71) (w 0x1a3a10fcaab11c2 0x2aac10f8491091e 0xb7c18b834a843f 0x1d943c1821f17a2))))) (q (q (q (q (w 0x33c2144c76f0ef2 0xd2c18182d3050e 0x1824144831b0547 0x55c03c804f021a) (w 0x19f4362803f0092 0x22e44aa89a50cba 0x25c69c86390c7a 0x2a40d1811501ae)) (q (w 0x4140e380a700b6 0xacc67887ec807f 0xc0c143834b05a6 0x18e445c89550cfa) (w 0x1ddc4e28deb0636 0xfc403885710ce 0x2a40d18105038e 0x23343ce403f80b6))) (q (q (w 0xaa43c540978b4e 0x182204bc479012e 0x18f445c865d0cfa 0x250c303801a820b) (w 0x197c308861b0d4e 0xd3430482a70632 0x238a00dc26513ba 0x6c33e88d71236)) (q (w 0x1e942d0878b021a 0x1c8c6158265012e 0x1e6c3c381a3022a 0x1e3405487950f32) (w 0x4fa00dc05b007e 0x356c3c58dc71b82 0x1e5c3b184950636 0x24d428687a0812f)))) (q (q (q (w 0x1e5404b82ef15b2 0x19ca04bc7630636 0x33c414383031b3e 0x332c4b242ff85a6) (w 0xd2c33e88df060a 0x25c3d2897f05fe 0x1d8c6ad831b092a 0x1e343cb801b038e)) (q (w 0x2a40d1803f0f32 0x2a3c411401b80b6 0x11bc2d5859f131e 0xe5c24783750d6a) (w 0x205c41086d3097a 0x20942018b15070a 0x100c1f983b5076e 0x207c0d181150e56))) (q (q (w 0xfe40e881b0f1e 0x208c06985f31789 0x16742cf898f0d56 0xdd435a846f0b56) (w 0x12f425d83fd0856 0x12540ab88171042 0x238441283b3076a 0x1db424a8db714ee)) (q (w 0x1a94362803f038e 0x18f445c8955134a 0x207448881570c72 0x1ff43c7881b18a2) (w 0x16c054801b103e 0x172a00dc1150346 0x1fbc171403f89fe 0x25e0db8bfe80b7)))))) (q (q (q (q (q (w 0x2fda171c08d04ca 0x1eac3b483270c7e 0x2d6a17fc1b70fde 0xc9e2e785d307a2) (w 0xe5e23184b11759 0x19f431e865d0c15 0xa0c6ed43d19172 0x141c286889287a7)) (q (w 0x10ce0f381eb0432 0x25a232ccdf0cbd 0x2c746c940978136 0x2c006816a88df) (w 0x19341058cc089d3 0x27fc44f45b98b96 0x169c466885a8b77 0xaa42f9c7e908f2))) (q (q (w 0x67409d8a028c0f 0xadc15c8d808c17 0x18c672989be8c2b 0x6dc319c615069e) (w 0x16c080468b8136 0x45418a8329065a 0x26c34587ab036e 0xff453083f68d6b)) (q (w 0x138c0f681510862 0x67412985d3097a 0x26744ba89430fe2 0x1a144a688b911ae) (w 0x29343fa867d0cfe 0x124c35a8515069a 0x1a2c3f787ab0fd6 0x7b6054809b036e)))) (q (q (q (w 0x1ad62d188cd0fe1 0x404169864d0fee 0x1fac3fd82ff066e 0x11e40db81150d16) (w 0xbdc12542ff8136 0x2a40f682fe8497 0x2b941b58da883db 0x1694435887105ff)) (q (w 0x2d1c29a47658b4e 0xff434a82af0856 0x1b1425d84bd07f6 0x18e445c89a512ea) (w 0x5546cd476f8926 0x1de63b7819f033a 0x269a3c0c8cd1125 0x158453788911bb6))) (q (q (w 0x12f424483f9076e 0x22e43628639134a 0x169c12587808fb3 0x92c3fa478188f2) (w 0x181c0f682670f02 0x6643fb41ed8152 0x7b615481ec8c0f 0x2c745e585a50ef1)) (q (w 0x223442681b70652 0x99c431809b0f7e 0x1dbc0cf477984c6 0xb542fc85a50572) (w 0x124c3bc82a50696 0x1efc446884d036e 0x98c13088630136 0xe0a152c267114a))))) (q (q (q (q (w 0x22a42a082d594b6 0x245c2d28de51b2a 0xcdc3b7c7f9109e 0x994456873f01fe) (w 0x98413388a5054a 0x218c43981b70d16 0x1de60f687f90152 0x173a04bc2eb012d)) (q (w 0x157c34a852b0862 0x12ec1fc83fb07fa 0x22e44ba86c5097a 0x2dcc44b47818c72) (w 0x1bea471c8a90b46 0x251e086890185a6 0x225a311c0230c45 0xa4c47149658b46))) (q (q (w 0x7b43bc810d1c7a 0x1de6086898c83db 0x2eca471c59d10c1 0x23e412a498585d6) (w 0x16843bc87e8931b 0x37946e78d948ef3 0x27266e181ec934f 0x1a1c4b986410c15)) (q (w 0x14643f9460b836e 0xf4c121823b098e 0x25f43fd86770c8e 0x123c24987270fea) (w 0x100c20083fb092a 0x16dc46c84bb07f2 0xb7c17d859f0b3a 0xb643f287ab0fde)))) (q (q (q (w 0x2aac37483150202 0x2a404d860b0d9e 0x13d462c4101836e 0xf4e2d081ec85bf) (w 0x250c1fb8aab02e9 0x95432f81758d4e 0x8c18880250436 0x6740cf813b179a)) (q (w 0xca458e878117a2 0xc5404d81b70926 0xd94546460b84c2 0x1fdc52d89a706d6) (w 0x3fc353c9150b3a 0x16ac0db860b0ff6 0x1eac3f78261062a 0x1c9c13387f50fca))) (q (q (w 0x2724080826507a6 0x40605481ed0ef2 0x94c0aa81510c45 0x19f445c88d7033a) (w 0x16c21e9c34d1276 0xcdc353460b8926 0x16ac30587fb01fe 0x1c9c13085150fea)) (q (w 0x1eac3f283d304ca 0x168408a81b70136 0x7b43bc89c90202 0x2dcc44a40ff8152) (w 0x40632c859f0b3a 0x26c0868315036e 0x23cc43846598152 0x7b407f810d0b3a)))))))) (q (q (q (q (q (q (q (w 0x7640eb82548d4f 0x43404d8100922b 0x22aa080c1b70152 0xb8a4e4c10d11e6) (w 0x424592873d05d6 0x4042ce89c9066e 0x19642d581b70c16 0x7b4054877901fe)) (q (w 0x1d9443740ff8d4e 0xe74345826104ce 0x215440281b70152 0x21cc15487eb08f2) (w 0x255433e8dbe8203 0x218a084c6391172 0xe7439441ed8be6 0xbfc40742e3836e))) (q (q (w 0x22aa1cec80b1022 0xc74453889905fe 0x99c13282e3073a 0x1a2c2d385a504c2) (w 0x1f8217fc4790152 0x224a17fc2ff14e6 0x1f6450a889b1ba2 0x36f4639848d0a56)) (q (w 0x17ce31c8a170b9a 0x37ac2f988cd1129 0x994171839d02ae 0x169c2d2826104ce) (w 0xc540db80a90d16 0x181a171c47905fe 0x11e417f82e30d6a 0xb8e07f810103da)))) (q (q (q (w 0x22b4130876f1149 0xc7434583d10032 0x1fe40278deb0636 0x45418a82e31026) (w 0x4040f6809b036e 0x1ca200cc0a901fe 0x4246f542e3873a 0x98413282e302ae)) (q (w 0x2a434585a70b4a 0xa7c02d4109836e 0x255433e83030696 0x37ac13186391172) (w 0x1f943f083d302ae 0x42202dc09b0f56 0x6dc054851508f2 0xe0c702889e8213))) (q (q (w 0x22b452d821b13fe 0x13c0ab8dc91bca 0x245c15288a90e7e 0x424409884f114a) (w 0x1a2c2d2826104ca 0x45400c851500b6 0x4040f6809b036e 0x28ca00cc0a901fe)) (q (w 0x261446a8541081e 0x213c086831d115a 0xc0c14f866a809f 0x229439f804f0696) (w 0x19f4133826304ca 0x18e445c810512aa 0x218c0ab8deb0136 0xac408682a91026))))) (q (q (q (q (w 0x6c08a81010032 0x6607f81b70152 0x792027c5a10fc1 0x1fbc3d587e5043e) (w 0x22e44d286c50b42 0x37ac18c83170c72 0x370c0db896d009e 0x87c14f8bd080b7)) (q (w 0x19f436283030696 0x18e445c8955134a 0x1f841e981571bd6 0x16843f787ab0fca) (w 0x370c02d896d0136 0x296c4d3405b836e 0x2a408a805a8203 0x19f4480834e80b7))) (q (q (w 0x67417e825111ae 0x21ac0db809b020a 0x269c43741098b3e 0x296c084826104ce) (w 0x167c2ce886b10e2 0x8743ba88750e62 0x6dc18a831b063a 0x26c41a810d0b56)) (q (w 0x2404435410990aa 0x248a0f6c10d0b3e 0x127424c8d930dde 0x25d448785b10442) (w 0x8760db834b0cfe 0x21d452d89af0705 0x1a144a18aab043a 0x1246f281ed0696)))) (q (q (q (w 0x98413182650e62 0x16744358871012e 0x42428a886f0b3e 0x1ecc41988350136) (w 0x6dc402885510d2 0x251c40540498b56 0x188c12940978b3e 0x25c1a7867d11ae)) (q (w 0x6740cf815502a2 0xac40db8115020a 0x1ffc3d68049021a 0x157a04bc8030136) (w 0xfdc295899d158a 0x95411383b70a2e 0x8c0ba865f0dce 0x2f342638155004a))) (q (q (w 0x1b5c0ce819f0c9e 0x2c743c08bcb17a2 0x26c0db84930652 0x269a084c26304c2) (w 0x42440a8a5b1002 0x167c2ce880b1022 0x99c132880f0e52 0x200c06b809704c2)) (q (w 0x6dc3d687ff1012 0xc54054805b0092 0x167c480885a812f 0x93c51a83068213) (w 0xf7c46a898482eb 0x86c110885d0992 0x19f446b88df02ea 0x216c4308109069e)))))) (q (q (q (q (q (w 0x55c418859f0b3a 0x4260db810d0c26 0x167442d810110c1 0x984133885f0b3e) (w 0x1e443286130212 0xc5408681b71062 0x42618e80a90092 0x21440bac21f17a1)) (q (w 0x18e44d287c1111e 0x6dc6f588b90d8a 0x18e44d2817483db 0x6dc6f588b90d8a) (w 0x222c080888482eb 0x40641d87351112 0x8761ae835f159d 0x40410e891502e9))) (q (q (w 0x99c144859f03da 0x19f4362859d04c2 0x22e408289a50cba 0x37ac1eb86390c7a) (w 0xc5c18e81090136 0xc5404b81570636 0x4342d581b70036 0x3fc00c805b0092)) (q (w 0x20041c140978152 0x20446f28a5b135e 0x1ca42cf859d1016 0x203c40a826104ca) (w 0x26c28a860b07a6 0x1eb43ff880301ae 0x12415881b7022a 0x2d1206bc0a900b6)))) (q (q (q (w 0x379416a410185d6 0x217c4d7885b10c2 0x184c080826104ce 0x434418807910ca) (w 0x16742cf81b70c16 0x255433e82a280f3 0x1e46f586391172 0x12404b80d702ae)) (q (w 0x6402d81b70152 0x2c4c00b401981fe 0x36a439940499306 0x984133826510fa) (w 0x2b4412a405b9072 0x11e446640798602 0x21e42d08881012f 0x35e00c87ed0b4e))) (q (q (w 0x220443c805b10fd 0x16e2d085a70b4a 0x21fa07fc40f11a9 0xaa4440859d11e6) (w 0x35c403810d0032 0x3fc21e41018032 0x13ba07fc10d130a 0x1992082c215040e)) (q (w 0x197433e82530812 0x5c2084c67111be 0x1674181887f050e 0x22042cf88790212) (w 0x304443d810d0552 0x215c04d8883063a 0x35c054886702ae 0x1fb206bc1010032))))) (q (q (q (q (w 0x21f4399805b01fe 0x35c02dc26704ca 0x6405488390036 0x14ac69f8c1681af) (w 0x1c946e88c7310f6 0x26c2d38879132a 0x265207fc7ed10ae 0x21ec3f685a70fa6)) (q (w 0x26c07f83151822 0x3fe433815710ae 0x2204084c59f10f1 0x5d655b85e682e3) (w 0xbac16781f90211 0x3fc08682a91102 0x35c00c81010152 0x16e41c805a81af))) (q (q (w 0x35a07fcd3f10f5 0x6c054801900b6 0x17c4315815c8033 0xedc3be405b81a2) (w 0x100457640d18ee6 0x32ac2c087a10a5a 0x1e5449a85c909ea 0x6543d040d788f2)) (q (w 0x1e72080c4f51956 0x25fc3c585a7012e 0x169c2d28cc882bb 0x122420e848683db) (w 0x130c6f3865a843f 0xb3a144c1e7049e 0x11e417781390412 0x23cc3d142a3821a)))) (q (q (q (w 0x1e3415187a50b3a 0x6c00c815d021a 0x57617b866c8037 0x2262151c53d1561) (w 0x5434e42a58926 0x14b442f42d58026 0xb6443142e390ba 0x323445242d98fd2)) (q (w 0x30402f8cee85fb 0x1e9202fc55f0186 0x88467642ff9a42 0xf460df8772873b) (w 0xf4e450849310d9 0xf5e2ed853f1c21 0x10262bc8dd90af5 0xf5c46684cd00e1))) (q (q (w 0x30521ebc4790c9a 0x10761b5801306ce 0x130c27a840113c1 0x2a6c20485c50f42) (w 0x1c8a126c58d049a 0x99c13287a11b52 0x9343d382bb04c2 0x1e743d18221076e)) (q (w 0x169c2d284790f3e 0xbec3c5897f03da 0x9363cb87950f26 0x1e942cf8b810f39) (w 0x6c12682a9049a 0x178a00dc0190152 0x86c295830d0ae6 0x130c267851d0a2e))))))) (q (q (q (q (q (q (w 0x20e40ba8594849b 0x6400d879882eb 0x6e28883828033 0x264404b8019185d) (w 0x11e457240978032 0xc3656383de8577 0x10f641185a31051 0x25a24cc5730b8d)) (q (w 0x167c41142a98552 0x64154849d9056 0xaa60d5876c8033 0x1db228ac22115f9) (w 0x125453b45e3892a 0x88437288e08be3 0x645c080968be7 0x25e4ad85ce8033))) (q (q (w 0x35f2303cca70f3d 0x16742d287f908f2 0x672305c0191a6a 0xd5a309c1ab0282) (w 0x18ae0e4862385e2 0x133c2d082bb1151 0xaee30587f71a6a 0x6ac2f7c5ef0d7d)) (q (w 0x196604d860b8be2 0x19961db8143166d 0x19b643e866b90ce 0x1ce2338c58d0811) (w 0x1a2e406879f1b12 0x1a9e3ca8d890e5d 0x1e7c3be809b0c25 0x34e2309c80d10ba)))) (q (q (q (w 0x1e5c3ba809b0356 0x245a35ac855100a 0xaec33d86718ce2 0x1bbe17889488dcb) (w 0x140c69847258032 0xbc41aa473586a2 0x2e4439a87658502 0x643728725039a)) (q (w 0x1de621284608edf 0x1cc0fd8693020e 0xe3404383c309e2 0x8cc281837d08ee) (w 0x1bbc0e481cd0e6a 0x28c0b387650032 0x1dbc37781c9039a 0x1ce37282bb0032))) (q (q (w 0x21e24a866717ed 0x8ce4bf80c51c2e 0x27ec4bc83c39856 0x1cd60d181c9039a) (w 0x1d9617a85071a79 0xd6c13f89fb0785 0xce406282f10356 0x1cd43b2862312fe)) (q (w 0xaec054801900e6 0x81427740738dca 0x6d439046238422 0xbc464a46e58356) (w 0x245a3b2c2810e6b 0x6464a82bb195a 0x15cc311476f80e6 0x32543b7870b18f2))))) (q (q (q (q (w 0xaec0398765066a 0x346c3d040738032 0x6417880728c47 0x1e0c4ed887280e7) (w 0x1dbe409889f115a 0x1e060e4833f15ad 0x64392807305ea 0x1f4e5fb86b48f83)) (q (w 0x16842d78a050fc1 0x25d4362876f0976 0x1f4c31c88b912aa 0x3384671897f0942) (w 0x73461587c10786 0x6439281a30392 0x24d2392c0730152 0xbd423e876f8422))) (q (q (w 0x21723ecc0190f83 0x4e241dc8031232 0x245c278845f08a6 0x83c1088205111f) (w 0x88444d48f39596 0x240c39d4901901e 0x243e39487390e82 0x643ec82f111e5)) (q (w 0x205448887a68fb3 0x21c69c876a91e7 0x184c35a88f301ae 0x275425e86cf0c82) (w 0xf0c61589fb05ea 0x68c0e481cd13f6 0x2a400c87250fb2 0x140c48b40d780e6)))) (q (q (q (w 0xa046668c570787 0x1dba392c0730032 0x30ac043476f85ea 0x385c0d5827f13f6) (w 0x2aec1ab8675018a 0x1c943e08acb05e2 0x35e00c80a901ae 0x174c4e082690e81)) (q (w 0x1b1c61889750536 0x12f46be858109ea 0x275423c8977126a 0xd5418a82f513f6) (w 0x27ec615823305ea 0x27ec61582330ede 0x35c0d181c9039a 0x2a400c80730e4a))) (q (q (w 0x1fb423e899280e7 0x172119c28101af 0x7a403a896b0776 0x95411f831f051a) (w 0x1974182830704a2 0x67431c863d12aa 0x1ccc3cc8c2b0282 0x68c0e481cd0eee)) (q (w 0x215c41b87b510ee 0x34f44c9405d8442 0x17456582f10422 0x240a03ac87b100e) (w 0x215c3998ceb0122 0x35c1308be703d3 0x8cc43e80751106 0x2a400c880700ba)))))) (q (q (q (q (q (w 0x1cc3f6887b0576 0xd5c17a899280bb 0x27544fc4075866a 0xd5c67588af062a) (w 0x220c1788be71576 0x1bbc43e801900ea 0x1cc3f6887b0032 0x1d94336407580ba)) (q (w 0x68c02e887b10ae 0x1e6439981c90eee 0x6403a81cd00e6 0x219c2f78b2280bb) (w 0x1e64615805d1106 0x68c0e481cd0eee 0x1cc42b887b00ea 0xd6a02ec0a90032))) (q (q (w 0x1d617380739986 0x1df4201808710d9 0x35e42e879f0e72 0x8ce08686c119e1) (w 0x824698837f0756 0x1d40e68cc10416 0x17400c82e7157a 0x82c1048e2c851b)) (q (w 0x43467882cf052a 0x1d455e81cd051a 0xa0402e801905ce 0x30ac06b428d8032) (w 0x1b3c1108a1e81af 0xa720dec4bf037a 0x4dc11980d90daa 0x82433d81bd08c6)))) (q (q (q (w 0x33c4167828703f2 0xa3406b89fb021a 0x2af403a81a3039a 0xc54054805d05ce) (w 0x81416740758032 0xa366618354837b 0x6402e82e700ea 0xaee0e684a280eb)) (q (w 0xd540e48075067d 0x6402e82e706b6 0x1b945fd872285eb 0x6414082f4863f) (w 0xeee0e68be685eb 0x11f6401809b0f19 0x30fc6208401145d 0x17be1dd80188947))) (q (q (w 0x1e343d389030f41 0xb9c0e480728cdb 0x2554110807880e7 0x1e631e865d0c72) (w 0x203a360c221183d 0xa1c0f386c1183a 0x30ac08682cd059e 0x205468f880e8dcb)) (q (w 0x79c12986c111ae 0x43416682cf050e 0x1b9661589fb0dca 0x1e12377c10d00b9) (w 0x2b40ce84a302de 0x235c30d863f0de6 0xb3c0f382530cbe 0x984487866d0dde))))) (q (q (q (q (w 0x35c372831506aa 0x27ec0398c2b063e 0x2a403a82f50bde 0x1ce00c805d05ce) (w 0x315a03ac2811929 0x1d414082e7027a 0x6402e82e700eb 0x330c64a40ad80e6)) (q (w 0x1cc00c805d05ce 0x227437d8d4081af 0x1bec3ef886a827b 0x9a439e87210b46) (w 0xa4c09e831f0536 0x9a4397413d859a 0x30ac09e816f90be 0x250c4ea84bc827b))) (q (q (w 0x79c09e82530cbe 0xd5433a810d059e 0xeec18f8c2b13f6 0x35c66182e71576) (w 0xb9c0548073015a 0x2462039c01900ba 0x1e432e831516be 0x2d743cc40ad8c7a)) (q (w 0x35e0d181c90eee 0x1ccc04880ad1292 0x201a09ec2e70576 0xb9c054813d00ea) (w 0x35a03ac87b0032 0xc543998c2b00f2 0xb9c1ad8355039a 0x5045fe407990ae)))) (q (q (q (w 0x196c3bb835712aa 0x2b448c8abd01ae 0x7a404887991106 0x1e413083bb0e66) (w 0x6417388070442 0x215c03a887d10f6 0x1e603980a900ba 0xeec39981a70cd5)) (q (w 0x1e455d87770f32 0x215c43d807510fa 0x6402e82e700e6 0x81449a888e80bb) (w 0x641ad820f0422 0x1d60d58a8080e7 0xa046a283c318cd 0x2b663b855e80f3))) (q (q (w 0x1e0209ec1ed0f15 0x6402e807300f2 0x7a61348c3480f3 0x1c840628269072d) (w 0x20d41eb8e1683db 0x12fc48381ed010e 0x22e44e886c5097a 0x1daa0f6c0a90c7a)) (q (w 0x7b415dcd390fa6 0x7240d1805d027a 0x7344fd80a91856 0xd5403c801900e6) (w 0x287448341ed8032 0x274436284bd091a 0xaec17ac63d1172 0x7240d1805d027a))))))))) (q (q (q (q (q (q (q (q (w 0x7344fd80a91856 0x7b400c835104c2 0xaea0f6c07300f2 0x12f409e86cf0c82) (w 0x7b44fd8c2b13aa 0x7240d1805d00f2 0x640548073039a 0xd5410d8bfc80f3)) (q (w 0x5d461241ed8d9a 0x7b4130835104a6 0x201c3f68d450a76 0x98419f835482eb) (w 0xc141818dcb04a6 0x21dc0ba8883064a 0x201c3f688370f6a 0x13d42a841758eee))) (q (q (w 0x149443c852b09e2 0x86c0f381eb070a 0x9441298b150766 0x21f44578ceb166e) (w 0x25544e8865d02ea 0x35c0a086390c7a 0x201c3bb87330f32 0x30ac03c88570fda)) (q (w 0x1cc0d181c9039a 0x1ce00c80a900ba 0x1e63f085a11025 0x1ce00c82f100e5) (w 0x1cba06bc4c9122d 0x7241ac4175836a 0x65c04341cd8666 0x245c0628e170a06)))) (q (q (q (w 0x19d40d183bb1856 0xd6c0e683550496 0x65e178824b132a 0x385c04384030691) (w 0xa040cb41cd818a 0x65e03980190152 0x7b64fd89a31861 0x86c239891d0625)) (q (w 0x83c12881310272 0x92e178835b04c2 0xe1407987790b31 0x85c09b81ed0892) (w 0x25dc49a84790a0e 0x73439741ed863e 0xdc0f38a38839b 0x9a405782530aaa))) (q (q (w 0x92c1a881ed039a 0x67c09d8e5701ea 0x190430e89d1033a 0x12f436786c912e6) (w 0xbc455d89fb063e 0xde19a83bb1856 0x168444085071269 0xdc3f685a710f2)) (q (w 0xbc455d819713aa 0x6433a83350152 0x14ac522403780e6 0x395c5008e430436) (w 0x73617a819d0276 0x1b3c4b9864111f5 0x25fc0e689d5097a 0x30d20e6cc2b13f6))))) (q (q (q (q (w 0xe144e884f1117e 0x33ac5fb8b150c7a 0x1ddc3998867138a 0x73442b879910fa) (w 0x68c6158abb126a 0x8141aa826106ae 0xeec01b83550422 0x2a4039819705e2)) (q (w 0x69c3bb40378032 0x1c84043873080e7 0x1dfc043886e832f 0x34e463184bc839b) (w 0x197c31f89430d6a 0x65c0e6826904a6 0x65e61589fb05fe 0x219c43c88af1a5d))) (q (q (w 0x201c3cc887d0e66 0xcfc633819710ae 0xd6c49a81a30392 0x2dcc0f382050416) (w 0xb9c02e810d059e 0x6401b80a90776 0x6401b82e7051a 0x30141bf8232832f)) (q (w 0xf7c2b0836711aa 0xd541848c4f0a52 0x82c10484cd192a 0xb3c5b98293040a) (w 0x2aec1dd810d19e2 0x17401b819705ce 0x260c0b240198032 0x70c4134037861e)))) (q (q (q (w 0x6c43a6405d8eb6 0x70c3a24197836e 0x37ac3a241cd836e 0x7b63a887530e96) (w 0x8ce3fa85a11149 0x92e3a485a70ead 0x7e42838d3d1981 0x21cc1ec8782851b)) (q (w 0xd5c13f81ce85eb 0x6ac3a1435186aa 0x6ec3b143978362 0x73a1cbc3970e8a) (w 0xf0e1ab8355050a 0xf5e3a8846d10c5 0x190435a83b70c25 0x100461c84bf0d9e))) (q (q (w 0x641a8429b8536 0x154617282470947 0x3d42cf86fb10b5 0x1dcc431885507b2) (w 0x19ec22d85788b33 0x82c28182cf1982 0x157c2b08ddb0bb6 0xfe420089070502)) (q (w 0x22e436284bb097e 0xcd42cc809b0576 0x1d6215dc2e50aa2 0x157c6ed8e3908da) (w 0xfe420088c70502 0x318404d87df010e 0x6415d8c5f07ae 0xba41a842bb848e)))))) (q (q (q (q (q (w 0x216c2d1886086a3 0x154404d829a8aa3 0x34f42ed8c9300e2 0xb34167820b1912) (w 0x16e4146846308aa 0xba469d8351066a 0xa6e12380190576 0x1b14665894f0c0d)) (q (w 0x1e5c24a814d0976 0x1e343a287a508da 0x1d8c17284a30cea 0x91c00c829b0f2a) (w 0xd461058ca28577 0x1e742d187a31a7a 0x19d415d85b9051a 0x91c14d82e50946))) (q (q (w 0xa6e1238019072e 0x227a15dc46d1025 0x94a251c75908da 0x16664b986411be6) (w 0x100c39f846d0e3d 0x17be25d84bd07ae 0x172c2f38c03118d 0x12fc25e8463091a)) (q (w 0x1bf4140821113f6 0x98461585990d9e 0xb941ab83550396 0xa6c19c82470032) (w 0x184e17283568c0f 0xce4303861b8346 0x13dc51846078536 0x13c43d2879d08da)))) (q (q (q (w 0xb3c22a845f0b96 0x1e8410282110cd7 0x98400c87450502 0xd5c0e5872306aa) (w 0x91c14d82e50672 0xa6c19c861b0c0e 0x190430e811a8537 0x3d452487fc8237)) (q (w 0x16740cf89111052 0x289a303c6cf0c82 0x2072336c3f90802 0x11b433684bf0c0e) (w 0x83410382151056 0x640cb874d05da 0x314440d8607848e 0x23e235ac29b0f1e))) (q (q (w 0x244412a87fd127a 0x4ec167881d03ce 0x19040cf819d01ea 0x143424e46cd92e6) (w 0x1cac141866d0a06 0x12fc2008403104e 0x643c781971036 0x2ebc326843c8dcb)) (q (w 0x1b94231846d1056 0x173435a86cd0d9e 0x1e3c0cb8c510e9a 0x1ad612380190536) (w 0x17a366c0871039 0x1cac141866d042e 0xfe42008403104e 0x1ad43b681d10d9a))))) (q (q (q (q (w 0x1e3c40d8c51032e 0x17e12380190536 0x354c3a181c10e41 0x19b624988648537) (w 0x1ad63b0846d1159 0x1a2a15dc2bb0e95 0x16643d2891b1996 0x19044b982470a4e)) (q (w 0x1a9c40145278d9e 0x149e36786410a4e 0x12fc25d849319c1 0x17ba366c5270d17) (w 0x1b3435a85270926 0x3184293c2470032 0x91c00c846316d2 0x1b964fd84be8d9b))) (q (q (w 0x1e843c4852b095d 0x91c61585990e46 0x1b144ce86ef92e6 0x84436686e50d9e) (w 0x68c130827f0502 0x1b36172835706aa 0x1a2c2f784930d69 0x4ec0ce87968e43)) (q (w 0x1d9647188628e4b 0x1dbe0ce809b10a9 0x1904128872511f1 0x318425f86cf12e6) (w 0x1e82392c2470032 0x16643a287230cd6 0x27ec39287210d9e 0x349412380191856)))) (q (q (q (w 0xa0410282111696 0xb941aa826104fe 0x261a2ccc61b0d9a 0x72c638461b8502) (w 0xfe430d466b84fe 0x21b2366c4bf0dca 0x2e5410d822107be 0x15cc40288350602)) (q (w 0xa1c5b485c71a4a 0x3d416782cd0416 0xccc1728315033e 0x1bba1efc66b1856) (w 0xf7c3c98e090c46 0x1b143208601133a 0xccc17286cd0d9e 0x21ba1efc66b0b32))) (q (q (w 0x274442a873103d2 0x18f40cf879683d3 0x143416780f503d2 0x118c5b484f50416) (w 0x19ac61582e507be 0xd461a885c683d3 0x23ca1efc2e5162e 0x1b1c32089751b9a)) (q (w 0x9a469746cd8d9e 0x205443288a71132 0x12f42498cb11c9a 0x35f45b4850d13f6) (w 0x1604366868b08c6 0x19ac61581e907be 0x7a62cc8333062a 0x1b9613f81cb06b5))))))) (q (q (q (q (q (q (w 0x21ac0cf81f91bdd 0x3884367859f0c82 0x1e5c43988750e62 0x7a4123801918c2) (w 0x1bbe17286e51856 0x1ffc4098bcd1a4d 0x67448880f90f5a 0x14d2392c4d7033e)) (q (w 0xfcc2c383b7076a 0x1e543d282690806 0x90439287870e46 0x23cc0f684930baa) (w 0x19044ce897509ae 0x1b3c36286c70d9a 0x30ac37785270e42 0xc54123801903d2))) (q (q (w 0xb9437285990666 0xb341498c8a83d3 0x21bc6b780f5059e 0x21544ea88351c12) (w 0x7a419f867505ca 0x17c445045278b32 0x16144d2878510ca 0x1dca29acc5d0c72)) (q (w 0x67c0cd809b0286 0xc246498c4f0a6a 0x82c16782cb01ea 0xfe46be8b690c36) (w 0xc5425d84bd08c6 0x166419f867505ca 0x149c1ef81e918ba 0x161604d8bf68a6b)))) (q (q (q (w 0x174c2c3c78510ca 0x1b3c363864112ea 0x31741ef85810a6a 0xcfc33a83150a4e) (w 0x49a1efc59903d2 0xfe45a441278076 0x1b1425d84bd0d6a 0x149e31c88b912ea)) (q (w 0x4ec43882931c05 0x215443a876f09b6 0xf642c144db90e6 0xb3c5a580f505ea) (w 0x17542958a690416 0x1b1c4ba82e50ba6 0x136c2c389d50976 0xb9425d86c712ea))) (q (q (w 0xa04293833f0cea 0xc541ef81e913aa 0xbd612380190b32 0x31841eb858518bd) (w 0x64140852705ea 0xcfc33a8315048e 0x7a44ea83df0b32 0xf6620088c685eb)) (q (w 0x149e25d84bd07ae 0x1d940a182930795 0xa4c2c145358ee6 0x2fdc07a8783059a) (w 0x174c29a809b033e 0x19044ba84db0b0e 0xbd429386cf0d8e 0xc54123801913aa))))) (q (q (q (q (w 0x7a419f867505ca 0x1d120f4c3df0b32 0x1c7a0e0c1b50382 0x7060e087230362) (w 0x7a417ac3970dca 0x7a6123801905ca 0x216a1efc2e51291 0x175226dc8630b3e)) (q (w 0x329a29ac86505c6 0x16160ce858394be 0x6240c7844701e1 0x20ac705872a8313) (w 0x32342368403104e 0x22e436284bb097a 0x31442498deb0c0e 0x1e3c0cb881d1036))) (q (q (w 0x206400c874d105a 0x17c0f487fd048e 0x1bec149843c888f 0x19040cf80f5059a) (w 0x207424984bb0d9e 0x3d46b7443d905a 0x82c28682cf104e 0x118c236882b15ba)) (q (w 0x31442498607087a 0x1e3c0cb881d1036 0x17c0f4874d105a 0x17e22382470032) (w 0x393443a8c611c41 0x21d20f4c5ef0e42 0x55c43a443d91e6 0xf8c2544447902a)))) (q (q (q (w 0x202c2cf88128b33 0x186e1c0847e8c0f 0x19d608781110d25 0x1b362ce859f1129) (w 0x1cfa377c59d0e7d 0x100c39e47218b3e 0xd0c02f472590c2 0x200c35388548edf)) (q (w 0x22b400e87828d4f 0x204c42687bf111a 0x1de62ce88a2803b 0x22823c0c09b1871) (w 0x22a23c4c8150442 0x2292366c6cd12ca 0x190470047798ef2 0x1f4e2d188928f83))) (q (q (w 0x100c63247d99146 0xedc3c047df8d8a 0x11f40ab8854911f 0x22fe0cf819b0136) (w 0x11462c684510c99 0xd52471c58d1911 0x2012479c2cb040a 0x6f464a48f998c6)) (q (w 0x23ee2818c56837b 0x16743d2490f8502 0x246e6ad8302922b 0x1dac48ec1431009) (w 0x251e2ce875e9247 0x1dd24a4c2691461 0x301a4b2ca811192 0x844277496b8222)))))) (q (q (q (q (q (w 0x24a4128496d83f2 0x25de11780169253 0x21ba4bcc5a30ead 0x167c44849a3945a) (w 0x27262cf8898934f 0x276e435859f10e5 0x1dd43be8a150ee5 0x22ce12388b293bb)) (q (w 0x31a21dfc4d3077d 0x135429b41dd83ba 0x16e617685b88a6f 0x360a4f0c1b31715) (w 0xbb414641b38366 0x69e0d38664851b 0x3822332c2e91a49 0x6b408d49f79a8a))) (q (q (w 0x936289824c8237 0x2aca0eec4d703b9 0x6ac04349ff837e 0x280e20183f2810f) (w 0x25da20cc37f0831 0x5345e949779656 0x282e13f8cb4940b 0x283e39f859f0e6d)) (q (w 0xc0a50ec2e50379 0x14b443d4a1f8c02 0x28a61b48578944f 0x2ed2518c4051205) (w 0x7c44c44a35876e 0x28e614880169313 0x29161158b2b16ad 0x296e0ff89bd1585)))) (q (q (q (w 0xc7c39980730f31 0xc7e0ff8ce480e7 0x6943bb4a5f84e6 0xa4c33d8c5494e7) (w 0x2aa62cf8892951f 0x2202555cc5f0eed 0x2ccc5d8401d803a 0x2ac646f894f0606)) (q (w 0x28c2559c0891221 0xb941954a3184d2 0x125e24b83ca9577 0x2af619281410605) (w 0x2b1617282731585 0x2fda346c6410d19 0x20143b58729011a 0x2b465298aa09597))) (q (q (w 0xa3c328800303dd 0x32ba001c1db0c22 0xa8400184d109aa 0x14541828255047e) (w 0x1974001c2211232 0x18e431e8955142e 0xa1c28a41db82ae 0xa86139835a847f)) (q (w 0x329a268caa91149 0x53424a8c8d12a2 0x43c1638d4e8c23 0x5346534aa98222) (w 0x2b2e565878c95af 0x2b6604d81db1bd5 0x252a309c3350c25 0x188c3cb8405076e))))) (q (q (q (q (w 0x30ac3d087950e46 0x2b6e0ed8d388c47 0x32fa576c9571bd5 0xa546854afd83e2) (w 0x2c4e04e8d989607 0x2c560cb81cd0f1d 0x5fe060817f0179 0x3732592cd85002d)) (q (w 0x31aa25ac493096a 0x95c5a54b498802 0x8a4189806703e2 0xc544fa42578526) (w 0x2d6e189830f0436 0x241251cca39061d 0x12dc36785b50d0e 0x241225bc267097e))) (q (q (w 0x16cc2db85550bfa 0x71c0984b5d84ce 0xaa43c7413181da 0xd3c2da85548553) (w 0x2d7e211857c8b6b 0x1d8a2f1c5e31039 0xaa615481bf036e 0x2dce40d81b70f29)) (q (w 0x2e2e41181b70f39 0x6dc34b4bad8b3e 0xc6c3104bb192be 0x1bc63788c6a9767) (w 0x21aa5dac4490321 0xc742d84bbd8b3e 0x2bf25e4c4931783 0x9dc6414afd84ee)))) (q (q (q (w 0x28e65dd8a3897a7 0x226206ec0e101b9 0x181c2cf88231782 0x143c02583b09777) (w 0x2f060ea8d548097 0x167c5dd82a510d5 0x1e7c6538794854b 0x2fee52984a897cf)) (q (w 0x138c29283b3159d 0x26c12882530436 0xd2c4778302959f 0x972477c6850ce6) (w 0x16445af4bfd841a 0x2ffe078819096bf 0xe4a601c29515d1 0x99c4b443a98752))) (q (q (w 0x99c2a74969920a 0x1dcc55e8802980b 0x2b9c1954c078f2a 0x305e1308d4c982b) (w 0x1742370c21b0dc1 0x2e1a2e8c21b1a22 0x2445184c1d8a5a 0x307e18d8c109463)) (q (w 0x5160a281490bd1 0x5262b0820f0761 0x13fc27782051999 0xda400a8c089847) (w 0xbcc1ab4c2586d6 0x30f629d80a49853 0x1f8a378c6f1194d 0x329c43a42db85b6)))))))) (q (q (q (q (q (q (w 0x1f8261fc8a110ca 0x268c4364c41856a 0x269461f84871347 0x190c3564c5d92ea) (w 0x2e94155823909ae 0x190e2e9842d0842 0x351c4ac40d381a6 0x44434b86d11386)) (q (w 0x2f1c05446d181ea 0x227a5e3c0890136 0x55c2434c5f8b42 0x31962d3886a98c7) (w 0x10642cc4c698fd6 0x317e62f87f298e7 0x1d5469f8b2f0f31 0x32aa597c7ed10f6))) (q (q (w 0x1ce263bc3b711c2 0x253c63b879f16c6 0x17bc36786c50c82 0x1cba5b1ce17165e) (w 0x1e5442e885517ca 0x358c3cc4be590ae 0x351a0e0c1c10eaa 0x169c4484c7781f6)) (q (w 0x10d442a4c8f8fe6 0x10d443d4caf90ae 0x2dcc42b4cb59a8e 0x32de0db899096e7) (w 0x330643d81b71049 0x1bc2661c1b71039 0x6bc3aa46f182ae 0xa3a665c81f1993)))) (q (q (q (w 0x9b414f82b90196 0x2e941a588c90606 0x1c6c34386410c02 0x206c0ab831d0a6a) (w 0x1e5442c885f10aa 0x23844ad8a2c851f 0x21ec69f8799063a 0xa7e40f887d10ce)) (q (w 0x3d415cc6bd11dd 0x330e661879692b7 0x2a266accc10f3d 0x37ac28d808914b2) (w 0x190450887331222 0x55c35f86bb166e 0x34fc3cc852d11c2 0x296643e886710f6))) (q (q (w 0x28b259bc279017d 0x253c6534b439686 0x337e2d387ec99bb 0x253c3888a2d0465) (w 0xedc6ad895299c7 0x1e5c0d4877499df 0x1d340d2878e9a17 0x6bc3a14d118eda)) (q (w 0x53419289528e87 0x303c40e4d15876e 0x10b42988588981f 0x37342ea87bb1112) (w 0x346e18e82ab145a 0x209c516852d0e29 0x329c1db84851a36 0x27644a786cf0d0e))))) (q (q (q (q (w 0x12ec36389750d8a 0x207418e89a29a37 0x2dd65ba87189a3f 0x34864378d1f0802) (w 0xa3e4328b73051d 0x346c4708bc90f1d 0x12ec362894f076e 0xc1406686429a4b)) (q (w 0x55c4648c63063a 0x34943cf87b9104a 0x1904300894f12ea 0x1b3c36286c70d0e) (w 0x2dd451646438976 0xc740db87a10802 0x1e3c2008ab496eb 0x33541db8b75104e))) (q (q (w 0x252a321cd210c86 0xc545234ab58122 0x12ec36389750a6a 0x27f64fe825296eb) (w 0x3ec1308b7f0fd1 0x1d444e88caf0aa6 0x72436489fb08fe 0x2dd425d81810396)) (q (w 0xdf42568463091a 0x2194171843f0952 0x9fc0614b7590be 0x6c43978751008e) (w 0x1e545ba81a3036a 0x10fc25483eb07c6 0x21bc6f087a096eb 0xedc38a8ca699ab)))) (q (q (q (w 0x234238ac9d9129e 0x1cc43f58d25811e 0x27ec517826116fe 0x1b3c32081810396) (w 0x28ba693c6c913a2 0x16844b84b439686 0x269e4d3889e9a63 0x33ba68ac2211a29)) (q (w 0x3ec45e4d3b8442 0x5a41e548bd9aea 0xdf41bf84a89a83 0x1cc41108e449a9b) (w 0x2443ef84bc9a9f 0xa0463847df8806 0x215c2d888629aa7 0x1a4407f88e09abb))) (q (q (w 0x19f433f8cab129e 0x140c53c40ff974a 0x294c5f984a89ac7 0x35966398d630cf6) (w 0x27c26b3c583161d 0x1b3c363868712ea 0x1cc418e8403097a 0x27c642a8867103a)) (q (w 0xb64348867f1745 0x337444f42d990ae 0x17544ca85b10e22 0x9842af81570a56) (w 0x2ce407f897f05b2 0xb6618e848d14f2 0x55c18185ff0ce5 0x2c7c2be897f050e)))))) (q (q (q (w 0xf8c2548439088a 0xc7424682d907f2 0x157c13080fe85b3 0x12a41f183e914f2) (w 0x123416c867b14a6 0x1e645e487a481ff 0x21ec348863885b3 0xb646ae8ad91bd6)) (q (w 0xc7a2ffc31d0aca 0x2ce42ff80a904fa 0x136415882fb091a 0x118401780169793) (w 0x7fc162825d197e 0xa54054827d1586 0x111458f857d0bfe 0x2f241f184a90872))) (w 0x17fe158848d09b2 0x12a45e4c3e317e5 0x17fc6b6c67b14a6 0x7fcd6501fe)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(3,297137347494770285183347638311),(4,14794586003383372562438),(12,1425561),(13,1121524414548639938),(14,623996740063539188493866762271),(15,50180425894264476946820393908281098274),(21,101167351849095),(22,9298262511619103187123),(27,846779546229506194),(30,9335115465721481019580),(31,1121528813870317752),(36,58639839069355527435075730),(37,4888595568657767060404891605811345),(39,102266796187706),(41,747805852612901954708832616486),(42,827043686533867342118183862342),(45,1683603422718953213516427619811334),(46,8855301930079440609313),(47,100611824025647),(56,1062978719843827886),(57,10470162465),(58,10551974491763392094230),(59,9335174031210683580598),(60,136351925583930),(67,3579078221848289452046),(75,1562817797959811164),(81,11678122127),(82,129758144512204),(84,1425454),(86,126039408962314107372666940),(93,936836693155233932),(98,136351656935452),(103,6368958896100940945220406138470442),(104,1053928080819183644),(105,34714232176000836032636528504545024316930510831648),(106,127242468005662085500534803),(107,1117026314023100598),(110,116010826260627),(111,914334090999971996),(117,1121524412534620214),(119,10551785325185745502233),(127,2810224689523245672122618580875480641917378592),(128,911194295558210286089262456862),(130,15503999161),(132,15436030048),(141,1072082975572320985181528924174),(147,46528334626506628352309383695607922694),(149,1094478076094898330),(152,55616380669045303061651592),(153,7969714099905478418568),(158,15772074014),(159,139104931938334),(162,117570471193471488559898630),(164,8892375597402769924294),(174,136905372663961),(179,12483526811),(180,1414228693312036890),(183,1080943080641011759),(184,16644882528),(186,648571677890060319),(191,62871116281940435107168392),(196,56825417187140972361957516),(202,111225787599529900205940815),(203,864774697848676383),(204,139104933011672),(208,18136064199188363872485390),(211,34156102417216046910119953),(217,2398328957001978265617),(222,9334921798841802350742),(224,10201727009),(226,12886081569),(230,83569393803297),(237,47688366808428672603897123629693132814),(238,4612231018310575874092),(241,11419319741546961422224856298497859665496098856992),(242,1819509228529090594),(244,106394770402076797124223008),(246,10552375363258592526360),(247,1324114369164140550),(249,96216999379079),(270,2914887322415409610766),(271,57491443542417847953778846112267059206),(273,8296332496021207130562548075782162),(274,10994520702001000833034),(275,10994736881380184383498),(281,136355549462640),(286,2515266406971510306941989988876316),(287,94907281256061970101428255),(290,1059696320886729280101571313679),(293,126456052252696),(294,109417121750045719400374346),(299,1094477526070583435),(324,68612701957576669935296554),(326,1139547610426065079),(327,623994323982949516602503708731),(333,702645114417979425),(335,72544183117864100927602747),(336,106115221545120),(337,1085496716571312273),(338,623996741687014832855541620768),(340,105563586043937),(341,114859759342597481028821024),(343,517249969341432039186687935647780430217282),(346,126456319918135),(348,859185701154617269142688104474),(349,9150422813660022513722),(362,126456924520550),(364,74958012911988740397989918),(365,9150449851754151936057),(367,1094503917570801769),(369,1080992561818869838),(378,869295893353603105),(382,871584749912701461206173081632),(383,16644882462),(390,601709891823448838970495361158),(399,8634116660276856488111),(403,517249969260297448407461202620828797698114),(405,1089998115900424375),(418,7158178960051690094726),(420,136351656837136),(424,1121530462197973175),(441,940939013525403965817992208413),(442,14794739153262386675778),(453,1468229558448218118),(457,126457260597382),(459,85772108308513),(462,109411734719758510718410799),(464,1121528814205984944),(465,124523196739434889154707464),(468,128108541304966),(469,132505715417264),(470,15906709713),(477,12953264273),(478,20771479611373918284407259527203119136),(479,36271648864101102147436578),(481,8892199941622528704664),(482,1121528814205984976),(483,15705137290),(485,1032515441575152628765896966170),(488,702614873418768417),(489,1135035756072149085),(491,1116976276981882958),(492,74962255937862865064173647),(495,132504104657056),(499,53198639723788536736989320),(516,1099011914909302966),(517,626471715551038917278556504230),(518,106390084321065885076029457),(523,16107839632),(524,14295900304),(526,129205704016046),(528,1522279351851835410),(531,133055135768722),(535,264946977058585738679398146062),(537,616549756645688114913227431975),(538,309514329630138465305336471574),(542,10552672619530864033806),(544,76171514199765411928932528),(547,1135009369000501275),(551,15637799054),(552,9335174031210079256727),(558,133606435250206),(562,1364644019581943840),(564,37783396411922745173213213),(567,2535548817784198423396315115790370),(573,1121515617918664857),(574,102258474082319),(587,1032515441575152628214060523546),(588,9187573050975391776947),(589,123314123386407213708361757),(590,136354878455872),(591,132506990739623),(593,9150638986442740342873),(598,16913244316),(599,34156139337730741036646417),(601,98832748210268439733944326),(602,37783211944481459865616416),(603,299615645240530850851462701088),(608,2535581007247682056356713288040480),(610,194620672491619),(611,194621209362531),(613,5050916748228279694518374927654944),(614,16242229475),(615,16242262243),(616,136355549855856),(621,16644882510),(627,136905372598417),(628,12483518599),(637,37783211944482009621430304),(638,1621361843598311496),(642,1121530463137759433),(645,309519165923820841466545766479),(650,94904624852840169098043423),(659,106394622792095407274688544),(666,114857251103395480815124540),(667,307042076882487431396084695084),(668,1445708812874612768),(678,7708187196958688130282974519984208),(680,16242229326),(683,96768768532615),(691,121509726724252),(693,123616834470152191827386402),(705,10588913034053053702170),(706,264946977058585738679398121486),(707,708177870553815886262413033503),(708,297140974715023048830643175458),(709,13724936103172250435636),(711,794833976715789493584905240608),(714,1139547061408858300),(716,138553297895633),(724,1837534626316075062),(728,37783396411922745173442592),(730,911220587444230069240163860512),(732,1139547609419432119),(733,9150639005139001606187),(737,136905574211810),(744,114854852747382799903588395),(747,8458074324795364698291946002014234),(753,864776896872423488),(756,14351864145614343323654),(757,106389936675052951844421657),(758,14499438098204019736582),(759,106394622395774242019573792),(760,104576031436796394391986205),(761,264948790484262715057731133471),(762,14942159955973048975366),(763,15089733908562725388294),(764,1842027226665943074),(765,3449143),(766,3023169),(768,3547451),(769,309519165923766794971811274812),(771,136354878406714),(772,6491118844266153468700924303376398),(773,32342344752912628957028366),(774,3318025),(775,3350793),(776,279806791223248854758038175773),(777,1139516821147672736),(778,23878388113937700028153887),(779,3350797),(780,3481873),(781,1117012018358452376),(782,3547409),(783,1787984031137497122),(784,4464548965583463874585),(785,8855085732553952673822),(787,3449113),(788,3547417),(789,106115489833113),(792,6510814431904284138174343830298638),(793,195614173281016867888986054670),(794,3547421),(795,3023135),(799,3514655),(800,3547423),(801,39881586432801488901736946741258346555),(802,14499591248083033849922),(803,3187043),(804,3187015),(805,98833855168052293745909794),(806,1139547611231617208),(807,3186987),(809,3219811),(811,3350827),(812,32342344752912630030786589),(814,3481903),(816,34155991687194967395319822),(818,9298280542513307066551),(819,1292586425543950368),(820,3547447),(821,136902150955153),(822,1134960438653182030),(823,8892326058356624605360),(824,9335147002465489469622),(826,124806851911818),(827,307039355139028688265558638620),(828,3350845),(829,15705358563),(835,3547457),(836,136904701657263),(837,106394769933672195751084064),(838,15975560461407943393311),(839,14942313105852063088706),(840,1032515439619671655611617468447),(841,124804368777350),(842,15052993570294320398402),(843,80273610948638),(846,1035908187906162790),(847,3187019),(848,1085495067505336465),(850,3481935),(851,10552375358862626512928),(853,34458075586179676921987090),(855,1089951383434608754),(857,297140974714950986839901093940),(858,9298275989428407902297),(859,29319698112943135964528654),(860,136901547057303),(862,3514715),(864,32340979549720044529565710),(865,1080944184179867760),(869,13614206086488030568480),(870,16644980966),(872,579411252313379649615890440224),(873,3579064710499651502097),(874,139104530219221),(878,1819520227202613320),(880,1860080661596823626),(881,267427390867211961919565250574),(882,106115221397649),(887,136349106462736),(888,264946977058590268120166260767),(890,121510599155912),(891,1139544862318485724),(892,1135039612953690316),(893,127005942538390),(895,3416435),(897,15975290227836303171606),(898,136905506963669),(899,873801142584434822),(900,1085489020191482032),(901,1053945679448522926),(902,6936818042713121456274),(903,8633918497494601515146),(905,1562802403186180128),(906,1022571117394871315027036971067),(910,1094477526070608022),(912,136349106364432),(914,1089950282312065105),(922,1139516821147615385),(929,5756068733877083168796),(931,132506722107577),(935,684627416971264024),(946,16644980814),(947,132506990731457),(951,106115153797167),(952,977397129965658290),(956,136355684155504),(960,279803768576604378913216659487),(964,9298212957725321977899),(980,1094477525197996179),(992,15975236178043704958998),(994,1562766114872803342),(997,27808651491856696255627278),(998,1860037229746405402),(1000,133605830336563),(1001,131956831314032),(1002,34156139369260888915304480),(1003,133055471313042),(1004,133057014972528),(1007,29319845682389375690997777),(1053,91282533294843413626478606),(1095,2292177233700854658721241505202207),(1111,783705507583754289),(1112,13429788191944845393964),(1113,1080969473349263407),(1114,12322934001327489499206),(1115,121510599205058),(1116,3383583),(1117,2629919),(1118,19647258425742143007178777),(1119,10552375305533225426966),(1120,1117019161626460249),(1121,2974017),(1122,1292568831210160160),(1123,1117024659184681049),(1124,10551947470165694996502),(1125,86447346525242053827764246),(1126,136904701575321),(1127,1292568830941724704),(1128,10551974489564368805902),(1129,1094503917638443206),(1130,119310703411353),(1131,3383599),(1132,12986944725439260139551),(1133,2892063),(1134,13023757126250176700438),(1135,3383611),(1136,12765561280205473407007),(1137,1139547611231355047),(1138,1094504467595583690),(1139,9335169527061636006076),(1140,12282380438),(1141,1445681871819456526),(1142,15839617219),(1143,1059731987518848873676346228762),(1144,119311240405195),(1145,869298094525046962),(1146,133605830647955),(1147,1058448728514674830),(1148,102265051127866),(1149,1135039612953878704),(1150,1360178899841269774),(1151,828762948495417479),(1152,8855491099955487432747),(1153,309519165923712734181814820878),(1154,11806425149669892284448),(1155,1080949679992873053),(1156,14206428078128464511811598),(1157,96719821358681035907727392),(1158,101167352135703),(1159,1135039612953878721),(1160,10551947470165694996494),(1161,86441775180659589822799886),(1162,16643940382),(1163,16644882614),(1164,11142315338119512449038),(1165,11585257889863274291250),(1166,837701418608730139),(1167,8965991420966902775942),(1168,129207850967130),(1169,837755296490446875),(1170,8892375605098747134086),(1171,1062978716488294539),(1172,14508844018487257410519054),(1173,2629947),(1174,309514328670813196232205615135),(1175,725165861937872960),(1176,1139543212648366288),(1177,1044962122311065775),(1178,136904768422041),(1179,1139547611231568050),(1180,1139543212648317130),(1181,19647258394216945615552526),(1182,851266649557827642),(1183,3121505),(1184,1715924790516776992),(1185,3514721),(1186,13023910258534722691104),(1187,136349643333656),(1188,34155991763778151293124625),(1189,24181431311148993462222862),(1190,5050916748228279694518374927663136),(1191,3383643),(1192,2892123),(1193,27808651491857247890653210),(1194,3416379),(1195,2580767),(1196,80273610948698),(1197,859185698018648258062359674903),(1198,1134987379708313724),(1199,864771402066083904),(1200,80273610948704),(1201,837749804301860922),(1202,10552240204141474078742),(1203,1589806406616612896),(1204,34154552733070276633559054),(1205,873798945037541514),(1206,127008761110705),(1207,16644489294),(1208,819735405792378934),(1209,3547439),(1210,3416445),(1211,76171182131325746837340294),(1212,126454038683672),(1213,977381181140508729),(1214,14315123807345938333762),(1215,16644489246),(1216,136903694680231),(1217,103366643826827),(1218,7969817686545534206097),(1219,136905372598448),(1220,1058448729051627695),(1221,1062978718233223343),(1222,91280836198934013349773326),(1223,136355683762240),(1224,136352328237120),(1225,16643784759),(1226,16644489312),(1227,1085473625686343855),(1228,1094504467595583658),(1229,1040432131049119886),(1230,3383631),(1231,2892111),(1232,1589814654229069838),(1233,114856808354456190638047292),(1234,3416411),(1235,136355147202666),(1236,1139547611231748312),(1237,2744607),(1238,24181431293125797785845774),(1239,1139543210634641553),(1240,132506654916783),(1241,1044962120432017583),(1242,1040432130981970062),(1243,1134992872366907451),(1244,8486340029205837258813),(1245,8929061886975671803965),(1246,15503745190),(1247,19647110820264355939139598),(1248,34155991763780352463994912),(1249,80273610948686),(1250,85768349671451),(1251,14508844000472858901004302),(1252,138553901154425),(1253,106114617491598),(1254,106115154436238),(1255,1035930179346415643),(1256,3481969),(1257,1914091971019407408),(1258,16912711773),(1259,138554573168849),(1260,3383659),(1261,16644882522),(1262,109416420453971355838570524),(1263,6494024117452704669832),(1264,2398346971400487747601),(1265,127008761258150),(1266,37783211921949166198521888),(1267,1035927975893524519),(1268,3121515),(1269,1855518784631537696),(1270,136355885326525),(1271,247607957051759257103510880262),(1272,4888575755570147857161611328839712),(1273,55616491363022193669849224),(1274,19647258394225192691040270),(1275,1121528811387101368),(1276,37783101309053563100954672),(1277,131951059804241),(1278,91282459710525253729247246),(1279,4612122915974116999197),(1280,1139516821147566234),(1281,12322861933837510909966),(1282,29319808829438023770046493),(1283,129207784136843),(1284,129207784038539),(1285,106115154313361),(1286,1360165705768886314),(1287,136354878062608),(1288,3481963),(1289,11745443982),(1290,109411771653779054783848495),(1291,3416427),(1292,132504104698039),(1293,96218408689806),(1294,1139516821147672726),(1295,1950091627960090650),(1296,1085497268072218825),(1297,1139544860908855483),(1298,1657454966879428688),(1299,1053911039865626720),(1300,134156727894211),(1301,869298093920878737),(1302,14020088508102268911676),(1303,13577366650333239574576),(1304,37783101309046414865981457),(1305,16175169744),(1306,124826203070194478018682959),(1307,9298280542513307254996),(1308,58639839069354977142194310),(1309,874060931337305936670510252112),(1310,136903694680169),(1311,136903694032953),(1312,16712106200),(1313,136903694680241),(1314,76171182131326297667141807),(1315,12953551008),(1316,1094477526070509718),(1317,1094477526070542490),(1318,29319845722916825407553568),(1319,1099011914909311159),(1320,133603213631638),(1321,133605831188693),(1322,16712106185),(1323,8154384215269987958920),(1324,4868357719150069374536425230786592),(1325,1040432681274704047),(1326,1094498968359362743),(1327,8634116664125348569263),(1328,2028466290842674116885172300431366),(1329,11806479192865420607517),(1330,2535566147130843000300927109513230),(1331,138554371817693),(1332,132506990739649),(1333,34155733486843123370377230),(1334,13356005721448725102666),(1335,1121528813870252208),(1336,869298094457725081),(1337,702614320642777113),(1338,27808651491856696322809878),(1339,104576031414278396255133725),(1340,9298244509318241820880),(1341,29319698112917294823981078),(1342,29319698112917294823981070),(1343,133605831123122),(1344,10551803340134145040406),(1345,14027415690),(1346,8634116660276386717862),(1347,1562802403186245664),(1348,29319845736440270149648410),(1349,111612913737874),(1350,15503999174),(1351,76171477315285565692141751),(1352,279806791223248859707182989344),(1353,136901480038550),(1354,102815746965565),(1355,16712098005),(1356,13577312604388730871887),(1357,1121530463808970968),(1358,8966176068551893532811),(1359,133605831155925),(1360,9298276039463033012434),(1361,73449401725068866288173190),(1362,132506655146150),(1363,132506655146167),(1364,56221876731643029735268410),(1365,1116978479696125980),(1366,12987052816778924392473),(1367,1873550777474809888),(1368,8377239354492949303023205873852442),(1369,10552181674940316254239),(1370,24181431311148993462222865),(1371,8966180598543021744322),(1372,24181431311140196295327758),(1373,1089998116370202807),(1374,11585118260681968443421),(1375,29319845686869884500394006),(1376,309517654397557380915957006361),(1377,8523269561548874842287),(1378,1040438179503988911),(1379,73450914385104509913620614),(1380,837769598262952107),(1381,86445058993882116544389152),(1382,1121529913113510099),(1383,50183144071409987215124336249617506330),(1384,9298276039463033086162),(1385,1878069771338743868),(1386,1508768004824694864),(1387,104576031414278396255363101),(1388,18943669410329915909079727572120764447),(1389,212355140628075931116316942480199668457486),(1390,136904768684215),(1391,111225344855148633803726895),(1392,100617193570454),(1393,76473524271223836979593404),(1394,136904701657304),(1395,127008761127095),(1396,133605830836371),(1397,9335174030111306096834),(1398,95206265957890271956172831),(1399,37783396483989137116569680),(1400,846779546028187787),(1401,1058449279075721355),(1402,1139547611231781084),(1403,1855536378965262368),(1404,129758143275051),(1405,136905372827856),(1406,132503433502859),(1407,1121528814205903053),(1408,128106058186928),(1409,133603012305043),(1410,240188175867049786649616834577),(1411,3579082724901046706193),(1412,851278747542053002),(1413,16711999714),(1414,9298253514867826393298),(1415,10551893412126692425745),(1416,96718234826095207838384153),(1417,1058442681200550027),(1418,105563317608481),(1419,1121530462130938039),(1420,134702188167317),(1421,1292583126337929242),(1422,15089999657227778498594),(1423,9187573055923462799573),(1424,11806461178467179560985),(1425,104576695564619044209549341),(1426,9298276039457663697030),(1427,1630433372470599754),(1428,9298276039462093471922),(1429,138554573152451),(1430,128654538793103),(1431,579410950118593028835812794400),(1432,15200626076827052007456),(1433,134156726722611),(1434,1094501715594895510),(1435,62871263851391074423652492),(1436,76171514199766513923891408),(1437,10588994098295986184221),(1438,2974031),(1439,100957333674368742474727496),(1440,101167352135857),(1441,7708226831593123118503808989888592),(1442,3732416480631746550397719739105311),(1443,12765628834750780817487),(1444,100949475383920686996774982),(1445,1094477526137757862),(1446,136904768684225),(1447,138554573168861),(1448,7464753749122787689680940827271182),(1449,1139544860908806301),(1450,76473745654662473696542925),(1451,7158183480145401471146),(1452,1139543209359646895),(1453,463043377573595008880301309966),(1454,36574175408367542557073440),(1455,139104530112690),(1456,9335151511563212128460),(1457,337600155725604758670869955404729135095840),(1458,136903694131257),(1459,34155991687204313848217632),(1460,1121523865061171383),(1461,12765709898993713274909),(1462,1135044011537268920),(1463,11806353092076122865689),(1464,9298240006267967611082),(1465,12885540897),(1466,5111761502069392815090273767505979),(1467,98832305488410670100766730),(1468,9298280542513307263160),(1469,1139532215182966941),(1470,9335115460773275992221),(1471,1121502422705299632),(1472,15503646873),(1473,1630397080600928354),(1474,1441253597462929440),(1475,1878069771875745884),(1476,15503999187),(1477,1035933474257379361),(1478,14020088509751939129436),(1479,1139516820409286813),(1480,132506655146185),(1481,1094507216374653129),(1482,136903761952962),(1483,1139547611097555160),(1484,9335119983615564906690),(1485,132506990485703),(1486,132506990485680),(1487,1121523865061171353),(1488,127558852591799),(1489,11806479192865622130720),(1490,11806479192865622065184),(1491,1089974476467519658),(1492,127006881423459),(1493,842273746773524627),(1494,1035933475532447777),(1495,136904701575351),(1496,7084207325725359611937),(1497,36573585126059735993524249),(1498,74054823978158554413744268),(1499,5050854819189338533401534304747552),(1500,57128644878783260614418486),(1501,5111781307900025510752596957823008),(1502,15436030042),(1503,1116992773347090489),(1504,544755279586764154399802687632),(1505,309514329630138468605683433504),(1506,1094503917571096746),(1507,7121190889709925294095),(1508,16175046861),(1509,117269494144196338226946082),(1510,122407096840658888262115334),(1511,11806208973589042167833),(1512,122105197422654854925770786),(1513,132503433502890),(1514,792729752825897095),(1515,1085463728873414798),(1516,1058449279075868826),(1517,8633913992245169733770),(1518,106115488948257),(1519,127558852821167),(1520,129207784259722),(1521,29319698112943136232964110),(1522,8633724787727324807215),(1523,12766200791903456444442),(1524,1094478076094660755),(1525,8117414157133615882380),(1526,8597119583838905966732),(1527,37783211944482009084559392),(1528,127005405601962),(1529,132505983910093),(1530,544755278406032920444406988938),(1531,10551947455322220896270),(1532,1441255788969852960),(1533,1135040711928553676),(1534,101716570980494),(1535,544757697290689817830759743628),(1536,1135044011537137876),(1537,133605830877331),(1538,13577312604388730609711),(1539,11585393033590585540658),(1540,8966135548799832473746),(1541,2028404386888390116771249403281414),(1542,1040432681274695830),(1543,864774697849143329),(1544,32340979549718945017839630),(1545,15503999177),(1546,1089998118584795319),(1547,96218407903275),(1548,1121502422369714342),(1549,1139544860371943580),(1550,15385147571206445949020),(1551,264938815628572115872812056590),(1552,8707800053779794886714),(1553,9298280541963685781730),(1554,133603750527158),(1555,1121528813870399654),(1556,136902151209120),(1557,9664061455),(1558,105565330923584),(1559,126456723587136),(1560,15436529742),(1561,15436529760),(1562,13577312602188029493265),(1563,131956831862896),(1564,34155733468823776722681870),(1565,1121502422637977753),(1566,1139543212648317132),(1567,12766281934764289785882),(1568,126456320933946),(1569,12987070831177165439005),(1570,160949132097932079029763121166),(1571,15436529694),(1572,138553901629564),(1573,12322934001327489499150),(1574,111228259463236327041671215),(1575,1135039063265132714),(1576,105557411618831),(1577,8929021365024385925136),(1578,1135043461848514738),(1579,1135039612953886896),(1580,1094503917638443174),(1581,12416573610),(1582,1032518163946133919180303859738),(1583,136355146809450),(1584,1116976276981891161),(1585,12765561280206010277919),(1586,15435776055),(1587,1139543212648366256),(1588,15436529754),(1589,12322906976431257542726),(1590,12322906976431257542670),(1591,100617260753031),(1592,136902151110816),(1593,138553297870992),(1594,14020088509751536353357),(1595,2170445636063934492872013892542489),(1596,1139544862251368636),(1597,101716638163086),(1598,1058470169796796554),(1599,134156727500947),(1600,1053911039865626654),(1601,100617126535338),(1602,7158165463547868733606),(1603,1085497268139327673),(1604,136905573728423),(1605,1135044011536875687),(1606,12987016787981905813536),(1607,128658296979562),(1608,128655344214191),(1609,134705611301043),(1610,1139516821147680944),(1611,12214755358),(1612,16241836062),(1613,139104932995102),(1614,1135044011537260737),(1615,1139547607875936432),(1616,136905574121665),(1617,119309361143974),(1618,58829174300702),(1619,12765628834750780792858),(1620,1085484072456175761),(1621,132506789003294),(1622,1139547611231355057),(1623,37781883693322163913482262),(1624,138544975421470),(1625,1094503917571219657),(1626,38882454405717718983980421916605538326),(1627,9150449851750460694559),(1628,106115154436256),(1629,128105386918038),(1630,134704335896755),(1631,96768768655499),(1632,1053947873034772511),(1633,105559626563617),(1634,972878685320454279),(1635,76472675504782428916056208),(1636,684599924280795167),(1637,864774697781567519),(1638,1135044011470176432),(1639,128658095595687),(1640,58639839069350577686372486),(1641,37783211921949165929889821),(1642,104580938338282792509104187),(1643,112163810410637),(1644,100059182391311),(1645,12987016787981637378080),(1646,15237492540627860709402),(1647,12214657120),(1648,1134986279256858705),(1649,859205349520126897028248338492),(1650,1053944579198673062),(1651,1121530459983372438),(1652,873798943158386822),(1653,79172421288017),(1654,13355924648408021327914),(1655,386269634417324117662334672938),(1656,101167352135833),(1657,9298276039463032807607),(1658,15237492540077366697998),(1659,76171477315285562806436023),(1660,1094477526137757873),(1661,1089950282312196177),(1662,106115490054319),(1663,136902151209135),(1664,123615100178952994481725446),(1665,1012654900665982928595003260938),(1666,106115221422225),(1667,127558852591801),(1668,1094478076094898346),(1669,85767947296801),(1670,1094477526137757831),(1671,18777373889419200718953653516160606242),(1672,864776900563173409),(1673,1053969871388590215),(1674,309517351981630540618521763869),(1675,102816686727315),(1676,8670987630975357599883),(1677,21924665601663726905742508694022516508416880893984),(1678,1040432681274720431),(1679,940906974040006873023993561147),(1680,39881586432801488274525129137485111355),(1681,136905372786839),(1682,86441775126610894857117713),(1683,2164070049548364165185944521648094253276074401388327854105),(1684,133606165790750),(1685,101167352111254),(1686,100617059246230),(1687,2292167328366708793777896890294289),(1688,819735405792379001),(1689,1035927975088218151),(1690,16242229430),(1691,85765866643483),(1692,10552240204141474078734),(1693,386269634417324117662334672943),(1694,1139547611231748280),(1695,7181434955),(1696,8458542304514273427586987711750170),(1697,133056612319338),(1698,139104932995265),(1699,264946977058585753522872246294),(1700,1139516821147631786),(1701,1139544861982597307),(1702,16913244361),(1703,2920931929297993432087000225538080),(1704,15436529779),(1705,136905372475552),(1706,66498447197151379519078544),(1707,16644980918),(1708,16644980832),(1709,85768014356507),(1710,74958012916499487253823520),(1711,6862891406993494630427),(1712,100953939833753197487767566),(1713,9298244509318174712016),(1714,9298253520365921476752),(1715,264946977058585738679398121489),(1716,4665414768478992427858285438558240),(1717,225322920576877649162462814225),(1718,9298253520365921550557),(1719,279803768724178316658479456278),(1721,11806425149670160719904),(1722,11806208974138932191257),(1723,138554573168781),(1724,1621361843598065703),(1725,106662896787594),(1726,136904701575361),(1727,52779712503823),(1728,23878056036510077672480790),(1730,138555110088899),(1731,1099011913835569335),(1733,264946673646399610962649014289),(1734,15975317252734481530905),(1735,11806461196059701379097),(1736,601697498894834647785387901073),(1739,837770698042949747),(1742,1837524727892598790),(1746,96216797290539),(1753,2170445636063934371261629612638225),(1756,9335174030111171993776),(1758,1139547611231649980),(1762,195614173465484308626752667679),(1766,14020088509750865256508),(1767,9335137999113586016450),(1768,9335174031210683621558),(1769,1634859997224173600),(1770,1360184397399375886),(1771,122406174417886809864421391),(1773,1139543212648169648),(1774,1292559484488859662),(1775,8458542304514273450104985848602655),(1776,104576031414278396255363103),(1777,13577312602189237706800),(1778,1085494517279621265),(1780,132506990354608),(1781,86441553765684210439553055),(1782,1089973376754573487),(1787,1135043453593067613),(1788,2028466285401511664806881327800326),(1789,828762948562706567),(1791,9298023807094353002650),(1792,10551893420373096783894),(1795,702630266581557309),(1797,9298280541961001042065),(1798,136905506840755),(1799,8486475166888049688710),(1801,9039999098385983758502),(1802,9187527987483609186358),(1803,16644489306),(1804,128105454166166),(1805,136904701427878),(1806,995398333932773533),(1807,9298262516566905512115),(1809,100617059180686),(1810,100617059221646),(1815,76473450376141908490027165),(1818,1135043457753817181),(1827,132505111437488),(1828,279807093454708262015361998880),(1829,138555109589116),(1830,1134986277444886544),(1831,279805884528888647386187292704),(1834,9298239962829606625341),(1835,1080949679992332315),(1836,279803768724178326555694850080),(1837,126456052187152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f405482211b89 0xf8c1f4855f04c2 0x132c33d8a530952 0x21b442a85b110e6) (w 0xc7407f88670f2e 0xaba07fcd65091a 0x157c29585cf0b5e 0xfe41fd83fd04fa)) (q (w 0x37ac25e84bb0152 0x253c32086c50e22 0x20940ab8ca70d7e 0x206c40b881f0f1e) (w 0x123407f8821103a 0x29e207fcd650aca 0x2c7c4bf45ff9956 0x17fe2ff83e30952))) (q (q (w 0xb4404f8295002d 0x7fc12e8cbf1043 0x9f42ff8a79821a 0x35943cc8b150032) (w 0x10e425445ff81fe 0x14ac2af857d07c6 0x175413e82870b02 0x1c4405483030ba6)) (q (w 0x1afc4a782210c02 0x55c1db8ca712a6 0x62660c48d1982 0xf8c1f4855f04fa) (w 0x2c5433d8a530952 0x359466087990bfe 0x17fe18e80ff16e6 0x2642660c4ff18ad)))) (q (q (q (w 0x29e613e8cc114f2 0x1f2c15ec2bd0005 0x29e40548c510a2a 0x2c54412856509b2) (w 0x26123e5c78f02ae 0x208c2d387e3021a 0x207c58a81a30f96 0x1afc3008973076e)) (q (w 0x55c65386bb1422 0x12344128b730f1e 0x17fe07f8d650bfe 0x3fc2ff8cc310cd) (w 0x13241f48bfa81ff 0x2b436345ff956e 0x100c5e184bd04c2 0xc743cc87950e46))) (q (q (w 0x18040b4857c815b 0x12a438d8439088a 0x123429583e90baa 0x19fc46f8d408f97) (w 0x9845d289858cfa 0x2b40ab87cb0abe 0x2b618e848d18e6 0x12a453cc4451481)) (q (w 0x2e8a660c27d0546 0x111434385c905a6 0xf8c25e84a90d9e 0xb64141898707f2) (w 0xb66056848d0f32 0x2a433e88b91bd5 0x3506130827d174a 0xa1c0548aed0605))))) (q (q (q (q (w 0x10e4222857d190a 0xf8c10a820b0952 0x245c6a0855f0ab6 0x2bb60ab831d09b6) (w 0x215c42c882f03c5 0x98413e8d410152 0x24ac5d141e38a96 0x172414382d30606)) (q (w 0x12a421c84450afa 0x16ac0f1855f07c6 0xb640ab87cb15da 0x3fc2ff8565015a) (w 0x330400c40ad863a 0x1e6458a82ff03c7 0x2b40e280ff0bfe 0x167c0f1888085b3))) (q (q (w 0x6dc0d788790eaa 0x17fc05681c505b2 0x199c58740ad81fe 0x17c05442d98806) (w 0x169c41587e31982 0x123416c872b0b3e 0x17fc411881f1036 0x2b43c7815701fe)) (q (w 0x167c0f1882a8abf 0x208c2af81c5162a 0x3fc2ff80ad103e 0x123463989f0815b) (w 0x78e05688671986 0x17222afc3e30e11 0x157c254844505da 0x78c2d387eb0506)))) (q (q (q (w 0x330c18e85b110e6 0x2b4433881d10d6 0x2b607f85ff091a 0x26546a3895b194d) (w 0x2b4207fc15710f6 0x2c7c2cc41e38986 0xa042af45999672 0x1c2633d8a530952)) (q (w 0x2a23e5c90f1ad9 0x984142827b17ca 0x256e3e580ac9257 0x27c64ad85ff05fd) (w 0x12a422282f30b91 0x27c4568c2810abe 0xb944cb49f1815a 0x1dbc05483df0302))) (q (q (w 0x2b40b88917095a 0x2da2576c95b0bfe 0x21e466f8b1f8a1a 0x2bb44ad85ff015a) (w 0x2c7c2d387e897cb 0x265c054485b90b6 0x169c393876f05d2 0x354c0c081cb0e6e)) (q (w 0x33060ab848d05b2 0x337e66081a31aa5 0x27c45768be510b6 0x256c2ff80ad095a) (w 0x3406d8e0e90b7 0x2a413d831e92b7 0x169c3f5431f8ede 0x72c5f6856293e3)))))) (q (q (q (q (q (w 0xfac1f483e3050a 0x2c7e58f89f08ac7 0x2bb25f2c5ff13b5 0x1f2c2ff886b163e) (w 0xa92056c0ad10b6 0x1f2e4568e4b1336 0x16642af867b17f5 0x224054827d0f96)) (q (w 0x1afc320843d1bd6 0xb643a082fb187e 0x21d40ab882d036e 0x123444188650f4e) (w 0x216e2868adc8f97 0x167c2d388ad0ff6 0x2b43e585ff1132 0x392c18f88988f97))) (q (q (w 0x22b444182fb0b3e 0x266e4ad8298863f 0xc7c4e4c5ff1391 0xc7e3e580ad115a) (w 0x12a40da85630e81 0x166433d8a531982 0x1e9c4328883095a 0xc7c3e580ad10ea)) (q (w 0x2bb42ff8cde95db 0x21d44328883095a 0xc7c3e580ad0f4e 0x15f458b899a815b) (w 0x174a18fc439088a 0xa3a3e5c3030fa2 0x338c6f047d18aca 0x2bba576c97f18be)))) (q (q (q (w 0x1e843d2852d0802 0x1b1c17e4b1f8f3e 0x2c7c34881b70b62 0xc743e8829f0c86) (w 0x190a17ec48d0aca 0x2094200852d15de 0x206c40f88271056 0xbf62b2848d05fa)) (q (w 0x1c5c4e885b30329 0x347c439886d1a42 0xbf4433885510de 0x2a217ec0ad091a) (w 0x25bc2d9c76f14be 0x28ba3e8c85709b6 0x1b1437984bd17ba 0x100429683150e2a))) (q (q (w 0x26541198c5f15da 0x21f42d9889295db 0x284450a45b385f6 0x238452f86bb0152) (w 0xedc17d879910f2 0x238458f84b8942b 0x1c4438c894f1286 0x16b42d7850a95df)) (q (w 0x28542008aef0b9e 0x2bb42cf85b30a5a 0x142e17d87d1076e 0x65426e8399077d) (w 0x28b44e883210646 0x23843788aef0d76 0x1e943df88a50802 0x1f441db850b1102))))) (q (q (q (q (w 0x297c448439985f6 0x227c3b7859f0152 0x1f44576839910f6 0xbf405682fb091a) (w 0x21ac56280a88733 0x219c70b859f0ede 0xbf617e839910e6 0x167c43c8b8b0549)) (q (w 0x1b1c64642a585f6 0x20ac3d28691036e 0xa944408863114a 0xbf4056848d0bfe) (w 0x72c16c8736854b 0x2a465c83998346 0x1cfa285c8790ede 0x32e40d181cb05b2))) (q (q (w 0x167c440876f0152 0x136c17f81570a16 0xa9425685ff122e 0x2ada152c2fd091a) (w 0x21cc2cf886b169e 0xbf41528be48b5b 0xbf61cf83be854b 0x317418280d30605)) (q (w 0x323436786c70c02 0x1aaa069cc8d127e 0x121425e839f87fa 0x19f4342894f1286) (w 0x16bc15585888b5f 0x14c41db8d1b0862 0xaae2ea85d30a5e 0xe7e21583fb073d)))) (q (q (q (w 0x253c4a18485097a 0x346c15587110e32 0xbf40ca42ab876e 0x100436286f30972) (w 0x209440f852d0e2a 0xc8c3d7881b104e 0xc0a191c31d0642 0x232415586010196)) (q (w 0x1a440db86bf0c72 0x22243d08cd502ae 0x209c065c5650f76 0x6dc4c280d28557) (w 0x226c412879f02ae 0x2ea2069c5650f72 0x31ac28b8195070a 0x1c5c4ce89d913a2))) (q (q (w 0x28b429684010e22 0x34c155852f876e 0x17fc191829f051e 0x2b42b2848d09b2) (w 0x329a147c2a50b56 0x2fa04bc52d012e 0x1d440e381350306 0x3d408e872f07f2)) (q (w 0x12f416982610112 0x244c46484bb081a 0x18e43638ba3174a 0xc740ab8691130a) (w 0x217c40d879516e6 0x2e2a05fc48d10ae 0x3234635851709c2 0x1c4451d899d13b2))))))) (q (q (q (q (q (q (w 0x32c516852d0802 0x16ac14f80d3076e 0x34e1778cf08197 0x1e646468183962a) (w 0xc140ab813d0f42 0x14945b8821b0ae6 0xfa41ee86011286 0x174c254871b0e32)) (q (w 0x2fc0658581088a 0x2b4152828f095a 0x32e1528a41091a 0xc0c64682870305) (w 0x1c6c38c86011286 0x290424685810ba6 0x207c0ab85a70fc6 0x32c413878f1046))) (q (q (w 0x12b405f828f054a 0xf2435940cb815a 0x25c21884a9070e 0x20943218a530de2) (w 0x205c2b2848d0cf6 0x207c41384011046 0x32320c1c78f02ae 0x253c36280d3032e)) (q (w 0x123420d8cbd18c6 0x19d423042ab85f6 0x15cc637822d0726 0x17c29285210152) (w 0x12a41f483dd0556 0x2b44138d4d088a 0x1f8c0c18a41103e 0xc843c788230b4e)))) (q (q (q (w 0x12b405f80cb063a 0xa942d580ad051e 0x32e4aa8dde817f 0x13942bc41838c72) (w 0x8fc2bd428f8b8a 0x17cc35f84c30c02 0x8fe0ab83b7194e 0x35ba155c0fb1969)) (q (w 0x1e82190c1b101f6 0x329c39c43239902 0x173c191815705b2 0x1b14363894f12ea) (w 0x72c52c89fb097a 0x35f405f44318346 0x28ec2064531854a 0x217c171872f13f6))) (q (q (w 0x1dbc3c5458990ae 0x16be3ce87990b4e 0x1e5433581750b11 0x290c638417590ae) (w 0x5d421885b385e6 0xb320baca410b02 0x32bc07a8c3105d2 0x215c0d181cb13f6)) (q (w 0x23ca2f9c7950b66 0x60409e86b385d2 0x169c39346f18b66 0x55c619839905b2) (w 0x1acc1ccc1cb0346 0x1bc42d9848d0302 0x5d429085730be6 0xc7c1c183e907ba))))) (q (q (q (q (w 0x14c42568d4d1482 0x2fc05682fb091a 0x16045f740bf854a 0x219c2008a411986) (w 0xa94246881d063a 0x2b405f886f10aa 0x14c61528d7d02eb 0x1fac0cf82e91219)) (q (w 0x1b3c2d3808f0c82 0x72c25e87970e62 0x2dc443645f38346 0x12f43a98c931a4e) (w 0x12340d181c90be6 0x21ac43788550802 0x12a41ee87970b66 0x219c298831f1482))) (q (q (w 0x2fc0ba84ad1a9a 0x2fe05682fb054a 0x5d60db871311c1 0x100445082a5876e) (w 0x123444185ff0f4e 0x229c416887510ca 0x34ba18fc0ad017e 0x31bc707453184de)) (q (w 0x29042b980a90836 0x1fec5b88deb18c6 0x2284320894f115a 0x1b142cf85a701ea) (w 0x2afc1d983b70d9e 0x55c0db8175097a 0x353444187a70802 0x1234416831f1132)))) (q (q (q (w 0x219405688a710ea 0xeec3b0431f817e 0x323404781b10e82 0x253c35286c507e6) (w 0x228461f83b70d76 0x17ce432840110ea 0x68c0e582d90e81 0x167c2d988ac8de3)) (q (w 0x17cc2ff88990de2 0x12b444187a702ae 0x219443a88a7063e 0x2b624680ad017e) (w 0xa7a05fc1a90e85 0x6dc557429f8c86 0x20ac44087a50d22 0x190e513887c863f))) (q (q (w 0x1e545b98691155d 0x2eb417d8bba8de3 0x2dba18fc31f0212 0x1bc440d471785a6) (w 0x1e7a378c85710aa 0xacc0674743968e 0x86c29240cf8602 0x2e8c2ea8241019e)) (q (w 0x135c343860112ea 0x293427d86cf0d8e 0xf741f4831d0976 0x2dd2067c48d08c6) (w 0x3ec3f48b7f1256 0x18046ef819b062a 0x12ec36786c70c82 0x1d443ca81b102ae)))))) (q (q (q (q (q (w 0x2b4a159c463091a 0x12e436286c70e2a 0x323c61b84010a5a 0x1bc44d8829e89af) (w 0x114c2318565091a 0x19ec6a6847f0032 0x2b421f844d1542 0x1f4617882a08f5f)) (q (w 0xc7c2d648898392 0x22243d785ff1792 0x118c246847f0032 0x10fc2548d4d095a) (w 0x16f42bc431f815a 0x16b659c85590cf6 0xa7e2b2829f0de1 0xace42b82b310a9))) (q (q (w 0x2964378c66b0381 0x23ce66a889a8f5f 0x1fca486c3b714d9 0x24343cf87590556) (w 0x253c4ec84c311e6 0x27ec2c086c50af2 0x68c0e584310d16 0x1fd40d88c768557)) (q (w 0x1a2e3ad889b0f42 0x1e7c19187150a5d 0x377c18a8c288e2b 0x1b1436386010e2a) (w 0x1a2c20084b90d9e 0x2a2155c7af0556 0xba402f868b981a 0xaae1a187af0556)))) (q (q (q (w 0x25d41ac83151345 0x13043638d2704c2 0x21bc0d884010976 0x1d4c433886d0f2e) (w 0x10c415044c1891a 0xba402f85810152 0xaac33d84d70af2 0x12b422a84c10f5e)) (q (w 0x16b414f82b30686 0x22dc21f84a907d2 0x11e42468463089a 0x339a14fc0ad063e) (w 0xb4c150c2cd1926 0x22f44c287ed1746 0x1e6418e81af02ae 0xaae433881f0eaa))) (q (q (w 0xc1c3f182871525 0x208c30081570b4e 0x33c367881d0f1e 0x12341558b150976) (w 0x11e422a84630aca 0x86c29085ff063e 0x353437a829f0a4a 0x2b421f84a907d2)) (q (w 0x219c6f58798819f 0x250c35384bb0557 0x30ac128865f0c7e 0x704130827b0152) (w 0xbec24685630cde 0xba415042b388c6 0x22459b87268543 0x244436980fb0152))))) (q (q (q (q (w 0xe640ab84351bd6 0x12e436786410362 0x4f4125840118d2 0xa846198c31186e) (w 0x149410d80cf0566 0x11e414f85ff0a42 0x1bd41f483eb063e 0x12b46a684a9116e)) (q (w 0x10fc231848d08aa 0x2a1c47040cf815a 0xedc3d3829f836e 0x220c43a88651142) (w 0x123445689c9105a 0xace06780ad08c6 0x21d461f81570f4d 0x70c25d86c5129e))) (q (q (w 0x123423184790ec2 0xe6671280a8863f 0x10f46f584318112 0x169c3fd84550f4e) (w 0x190418f85ff1132 0x1d840e184bb0d9e 0x123441682b308f2 0x21d4432846305f6)) (q (w 0xace05680cf1106 0x12b423f88890031 0xacc056843f1a9a 0x229c0ab85f2863f) (w 0x123422685ad0f4e 0x1fea260c3e910ea 0x148444c85a70542 0xc7c26085ff08aa)))) (q (q (q (w 0x12a437a83e90566 0x33c45b8d4d1106 0x1e0a056c0ad087e 0x33e4dc831b0b3e) (w 0xace48b82fb11de 0x351c35e831f81ea 0x2b5c62f44c1994e 0x135e4a78e17018a)) (q (w 0x31462f86111329 0xc6c4a945638466 0x12de5ae84b68b5b 0x20943b68611104d) (w 0x1a9e2d0875e8be7 0x135c5df831b13d5 0x3fa37ac0c51322 0x207c3bb87990636))) (q (q (w 0x227c5d9875881ff 0x1b144a78ca70efa 0x6a43cc47158a4e 0x6a6154881f0eee) (w 0x21ec69f88e10f31 0x1d0e63187428553 0x215a3d7ccb712fd 0x43469640ff81fe)) (q (w 0x1d444a9c019127f 0x1dcc4b7831b0c42 0x23ba4c2c81b10c6 0x188435e8745021a) (w 0x1e7c4bf831b194e 0x356c3b1878f0f4a 0x2246d2834c8d7b 0x182c33e801919de)))))))) (q (q (q (q (q (q (q (w 0x317c26b86f50636 0x1d6226bc0c51322 0x227c18d862112a6 0x2e1467246f58efa) (w 0x2a4606868703fe 0x329c56c80f50d7e 0xbec2b286f51a8e 0x1bd61588d5b09b2)) (q (w 0x7fc4dcc27d04b9 0x17c30580a90112 0x1bd4412876d0e56 0x261435e82d909ae) (w 0x135e6ad848d01fe 0x158c4a987150be5 0x123426b80ff130a 0x130426d40ff9ab6))) (q (q (w 0x3fc17f849d134e 0x379207fc48d1ab6 0x1a3423044c184fa 0x2a2425d841b0d9e) (w 0x254c1eb44d782ae 0x25bc5bd838d09ae 0x123442b879509b6 0xb442bb84f28be7)) (q (w 0x2a41c6846103fe 0x351c56c887901ea 0x1e645bd85a10b3e 0x1234440899510f6) (w 0x11b46e9468d8aca 0x6411087450a3a 0x2e444d984c30152 0x2dec1db838d0a02)))) (q (q (q (w 0x12343d2879f12fe 0x2e445938a208d7b 0x1aec1fc8a1116f6 0x317c1db8ca702ea) (w 0x5d60ab848d1322 0x2a400c8ad90945 0xe3428084d71366 0x5d415884d90aca)) (q (w 0x5d6346848d0d7a 0x2f3c2da864b167d 0x1d14343899d13a2 0x254c36786c50d92) (w 0x25fc1db8401191a 0x1e6c3c3879f0f42 0x128e26c878f0f4a 0x264462f84010549))) (q (q (w 0x221c53042a58466 0x26421580cd0f72 0x24446318ca711c2 0x1004320894f157e) (w 0x149c46386cf0d8a 0x55c26b82a512a6 0xe541c681750946 0x17cc346848d16f6)) (q (w 0x128e0448e2482eb 0x19046f584311221 0x351c65380f50d7e 0x245c17f89a702ae) (w 0x123407f85f302ea 0x3b40994175815a 0x6bc4a987548267 0x16d64ca881f0f32))))) (q (q (q (q (w 0x13044a982a512fd 0x6dc24e42a58032 0x2dec15284c185fe 0x7140d485b5162a) (w 0x2b4246817516e6 0x1d4c4a98e1682eb 0x21cc3ba831b0c42 0x119412a42a590ce)) (q (w 0x79c110809b18c2 0x26cc27880a90032 0x21ac1c6850908cb 0xa945bd8e170b3e) (w 0x219c43687971986 0x5d442a8873103a 0x33a0bac0ad091a 0x14ec5ce40cf85f6))) (q (q (w 0xfa436a84aa8b6b 0x424325cab70992 0x82c46946bd815a 0x1bd6264838d13c6) (w 0x220435e8b7b0212 0x159a35ec175015a 0x10043d0456786fa 0x287c36747158f2a)) (q (w 0x2d7c25e8315050e 0x28cc25583f9007a 0x159c246853b1792 0x4344a182b2910f) (w 0x18844498757191a 0xace06789170b3e 0x323455f8943063d 0x221c15988a50802)))) (q (q (q (w 0x127426d82ff1a6e 0xace056848d0c96 0x129c25286f50705 0x2b40ba86bd0566) (w 0x2b3c11680a8863f 0x18f41d9865d0a4a 0x19d44648a751182 0x55c48b80f5021a)) (q (w 0x318c18a82b8910f 0x221c230841b15c6 0x2e6c052826109ae 0x55c48b853b0b6a) (w 0x2afc1ec84d68573 0x55c07a845f021a 0x37ac218891287b3 0x323436786410863))) (q (q (w 0xbfc15c83d909a2 0x12342f98917093a 0xacc25384a50706 0xc7c05681750d7a) (w 0x102215cc31f13b6 0x13244a9831f8bb2 0x1af458a84c1156e 0x2b417d81750572)) (q (w 0xa3e147846082eb 0x219c42b823f0f31 0x17f4626423f90f6 0x6640ba42b9920a) (w 0x3ec4844175815a 0x1d0c0ab87c4894b 0x135e32589168983 0x36c23084eb19c9)))))) (q (q (q (q (q (w 0x12ac5298b5f0532 0x25fa35ec27b0abe 0x317c062896f0cb2 0x2a470b8659932a) (w 0x1af617d86bd0f8b 0x3024443c95b0afd 0x159c17d86bd0cf6 0x1cc00c8b628d7b)) (q (w 0x1564142892b04f6 0x12ac1f183e90abe 0x5d424686bd0872 0x266c5af4073815a) (w 0x192c5e484ab0872 0x159c05682fb00e6 0x25fc0d5856280e7 0x385c4ca80c512de))) (q (q (w 0x135e05684d70ac7 0x2d644cb407380e6 0x2b40ba80730672 0x17642be46bd85f6) (w 0xc408980db0ece 0x14041c6846109e2 0x2e6c23048c78032 0x30242bf85d901b6)) (q (w 0x2dec463867b0af2 0x26c15e84c09257 0x25fc26c851502ae 0x1804508891718be) (w 0x1d0c35f86bb12e6 0x2a4495841b12de 0x2b42b2848d0d7a 0x385c17d807302ea)))) (q (q (q (w 0x68c51581c0857b 0x18ac28ac5270983 0xedc470894f0d8a 0x265462f896f12fe) (w 0x33d4362462b8672 0x317c4fd8c2b12de 0x68c0e58b2f0a4e 0x18ac0548019148e)) (q (w 0x123415e8e170672 0x1ce056817500e6 0x2a6215ec2810b69 0x132418f45b589ea) (w 0x2b417d8917156e 0x19ea039c073063f 0x157c2558a53158a 0xf4519462b84f6))) (q (q (w 0x159c2ec89ed0d7b 0x24ac3b7823e9257 0x2b4246862b0152 0x1e942f58798847f) (w 0x18fc4a1896503da 0x1dbc43341ed85f6 0x2a40f686731236 0x68c1678c8501ea)) (q (w 0xf7c1dd82e50416 0xa1418a828718ce 0xfe420c803d16be 0x2f2429d8a330956) (w 0x159c056848d047e 0x7fc5e38d38807b 0x21e439981ed8c82 0xaa42cf81a70d7e))))) (q (q (q (q (w 0x215c3bb887d0f32 0xe4a11fc88110f6 0x9cc12e803303fe 0x34e407a808908c2) (w 0x121c20d8be712ca 0x1b3c3628641129e 0x356c260823f0a4e 0x1d540d2823e850b)) (q (w 0x122211fc7770f32 0x1b144a78ab101a2 0x177411f83970a4e 0x356c2b38285062a) (w 0x7b439840d1891a 0x167c36986cf10d6 0x31841cb85271a6e 0x215443988670f2e))) (q (q (w 0x346246893f01a2 0x26c0d2859f15b5 0x215c3bb87990eaa 0x17c440887b10ce) (w 0x159406880a90032 0x272a068c2b10686 0x106c23083930066 0x253c69c84870112)) (q (w 0xf6436786c50c82 0xe5c29384db05fe 0x159c246893f02e2 0x1cc01e80d10c96) (w 0x7b66ad80ad02ea 0x7b4054805f02e1 0xf4068864b0686 0x276c056817500e6)))) (q (q (q (w 0x2b401e80d10c96 0x1ca01ec07302ea 0x5d401e83391432 0xaf45bd40d1815a) (w 0x312c5bb8b3e83db 0xedc635815b02b2 0x1e1c3cf8be70b3e 0x10043a183610f4a)) (q (w 0x11841c689a6847f 0x8fc0ab83d9194e 0x23cc20d8b7b072a 0x1b144ce894f0e86) (w 0x13042f9868d0a2a 0xce40398a71091a 0x2b40688175007a 0x18045088002850b))) (q (q (w 0x26c35f86bb12e6 0x1e64154859f02ae 0x17c440887b10ae 0x159424682850152) (w 0x1cc15881750686 0xa160e58a2a8007 0x55c37a859f0a15 0xaa644088570f32)) (q (w 0xaf60568b7b091a 0x55c28582d90e41 0xaf456284db05fe 0x29c424684c1050a) (w 0xaa215ec0ad0672 0x2dec15e80a900be 0xf41a1848d0006 0xe0ba80ad00e6))))))) (q (q (q (q (q (q (w 0x17b434c859f0715 0xfd40a9814f01f2 0x1cc40478b0f033e 0x1b141428641133a) (w 0x6c41ca80a90d9e 0x2dec3b784010972 0x21bc3cb8c610ea6 0x1ecc42a887310ce)) (q (w 0x29c406880031066 0x1234039803d0672 0x2b40cc80ad02ea 0xf61e8881a8007) (w 0x2e44130828909e1 0x2dec33783af074e 0x25bc11083b7116e 0x1ce054891718be))) (q (q (w 0x1472068ccb30211 0x194c2f684c703b2 0x8434c815b02b2 0x22d459f8ca706ba) (w 0x1b144ce894f13b2 0xedc2008a6b0972 0x317c4b7823309b2 0x25140544021922e)) (q (w 0x70c17089b30976 0x218c42f875109b6 0x26cc70b41099036 0x167c72c886b0152) (w 0x192c1598170829f 0x3fe0d480ad01fe 0x123407f82a51039 0x2b644d980a881ff)))) (q (q (q (w 0x2654158859f10f2 0x1e6442b888110f6 0x1d540d780d102a7 0x1594440881f0f32) (w 0x2efc1a74159875e 0x5d610284f082b7 0x15642ec85790cf6 0x269a0ccc8b70cde)) (q (w 0x37ac65380a91366 0x424479823f02ae 0xe542b281990042 0x26743678641075e) (w 0x2c5425d86c5129e 0x129c46a815908c6 0x114c22680ff16f6 0x42624680ad0006))) (q (q (w 0x136c17f8431122d 0x19040848cb3093a 0x56458a84bb0d9e 0x11542298463091a) (w 0x3fc25388d516f6 0x21ba084c003015a 0xd3c130866f029e 0x12ec17086cf0d0e)) (q (w 0x20744338cc30ea6 0xebc084885510e6 0x3fc2538b7b11aa 0x2b42468453116e) (w 0x6207fc00308c6 0x12ac23f855f04f6 0x3fc001843f0ace 0x11fc4a989948213))))) (q (q (q (q (w 0x53e001843f0ace 0x5660d18a0b0381 0xebc1d3899502a6 0x15940a78b7b08ee) (w 0x53e05680ff0006 0x2b40a7864b02e1 0x54c0688b7a82a7 0x2b4001814f1102)) (q (w 0x6449f856281a3 0x10fc2b3847f0212 0x17c03941098006 0xd0c1d5827b0152) (w 0x2b407f8b7b01a2 0x82039c0030212 0x55c3e640218aca 0x136c17f86c5076e))) (q (q (w 0x2a428a89b3134e 0xe9c039802100be 0x2dec46a8395075e 0x123408484a70672) (w 0x3fc1a1800308c6 0x135a010c0d1015a 0x11fc5e48019127e 0xc21f85670956)) (q (w 0x17c15e80a880e7 0x3440108073063e 0x21aa010c0ff0686 0x6c470b859f08ca) (w 0xebc1d387530f2e 0x1cc2538b7b11aa 0x219c42a848d10da 0x8443980ad0006)))) (q (q (q (w 0x3463258bbc80e7 0x3445bd8cb31779 0x2b4010887300e6 0x11342be40218006) (w 0x1afc3008303050e 0x21ec3bb814d194e 0x172039c58d10ae 0x12ec25c803d0802)) (q (w 0x246c5998486807b 0x253c36786011ab6 0xf1401e405d8d8a 0x11342bc805d0cf6) (w 0xfa41f1847908c6 0x306c18a80730956 0xc010858d087e 0x339a039c48d015a))) (q (q (w 0x3282068c67b08a2 0x11342bc867b0a0e 0x84056858d00e6 0xf8c33740738006) (w 0x6ec52682610956 0x219c24684630eea 0x163421f8c1b062a 0x8423c8753015a)) (q (w 0x34207fc81d0006 0x21bc13380a91586 0xb4c16b87eb01fe 0x984367868716de) (w 0x123440e8a4d0976 0x10fc60d831508c6 0x1dd40dd80ad0b1a 0x1cc43384790ea6)))))) (q (q (q (q (q (w 0x1faa068c0030042 0x19ec2d38451059e 0x34f4283820b10d6 0x8403980d105e6) (w 0x11d40568b7b015a 0x24c2039c0030042 0x13e41d140d18a1a 0x47c34a83ff070e)) (q (w 0x21f41a6834b0ad6 0x5cc07380e901a2 0x6e4558867d0c5e 0x1ddc43c881f029a) (w 0x20dc3da88570eaa 0x11e42c6846310ee 0x17401e40e9862a 0x163423180e901a2))) (q (q (w 0x318a01ec31508f2 0x25544d2891b1666 0x1e640d282ab0c72 0x3463bb88570152) (w 0x86c04480fb0341 0x149422787990fda 0x32b447180d1190a 0x1ddc0a682f31a7a)) (q (w 0x12ea068c58d0eaa 0xf4068839700ba 0xc5423c858d08c6 0x306c17d833a807b) (w 0x84056858d087e 0x5140b940d18006 0x187c02a80e70712 0x22c437586ed0d3e)))) (q (q (q (w 0x13d454c89c10482 0x34f431a899d13a2 0xbcc36786c50d92 0x35144378401191a) (w 0x1dd443581bb01a2 0x1ecc42a88670ea6 0xc5401e883310d2 0xf241f183e907ba)) (q (w 0x123432584ab1836 0x2b42c6843f0b9a 0x144c001802108f2 0x8423a8b7b00e6) (w 0x12aa001c0ad0006 0x12a2010c37906f6 0xa7a01ec37906f6 0x2ec4368846108c6))) (q (q (w 0xd941b4800f1032 0x20e43c980150026 0x20c441a8843076e 0x145413d8c8280ab) (w 0x29c418380a90436 0x15430086c50ede 0x210c65386bf129e 0x17742c688390a42)) (q (w 0x55c010803d0bb2 0x15fc2bc82870f26 0xd9c41a8831184a 0xbec001836b06d2) (w 0x50c6d94003891a 0x20343b5878d0e52 0x6e43b140219006 0x15668880bf0e8a))))) (q (q (q (q (w 0xd2a039ce0710c9 0x86c49440ad977e 0x3465478916817f 0x1e144508a770f4d) (w 0x50c07740e790ca 0x1e3459d8aca81d3 0x3be40288150ed6 0x3fe3b98b6b0f29)) (q (w 0xedc3be8b6b0f3d 0x299207fc48501fe 0x42644d87a11cae 0x47e3b485a70ef5) (w 0x1c6c3208bf70279 0x10cc25241458ba6 0x53e3ad87a10fea 0x1f7a08fc145023d))) (q (q (w 0x1ca44038145876e 0x54e401880d0152 0x353421f8b3908fd 0x6962018b048333) (w 0x23ea0dccc731ac5 0x2a8a0dcc1b904fa 0xe444d841d995e2 0x90600c81d4847f)) (q (w 0x6745e880f91799 0x1a1c320834f117e 0xb8419484bb0d9e 0x1d2c40985b10576) (w 0x1ff43c6847d100e 0xa263d688090ffe 0x23ea152caf71329 0x6e412082a98506)))) (q (q (q (w 0x144045805a8373 0x253c1f98485194e 0x100c25e86c5133a 0x2aa44104051876e) (w 0x7fc561825d197e 0x157c5ca405b84fa 0x1f842d088130b32 0x694394827d00b6)) (q (w 0xedc403848d0f1a 0x6dc3c6408b901a 0x1ff4403808b0483 0x1c8a045c0031006) (w 0x1e443c3805180a2 0xedc62f42b38f3e 0x25bc1598349034a 0x5b424681a5932a))) (q (q (w 0x316a15ec003095a 0x2d2c0878b250452 0xa4c0ff8c6f05a2 0x2ce404582bd063f) (w 0x8045ea42bd98e6 0xc2463f801686cf 0xe8e0fa8bf1197e 0xe9e38381d913da)) (q (w 0x9f41b38a670742 0x12b404582bd075f 0xaf41d781c4857b 0x385a045c4ad0116) (w 0x20146398b39063e 0xc544a642bd8006 0xd9c38383a703b2 0x207466182bd04fa))))))))) (q (q (q (q (q (q (q (q (w 0x22c43a880510ce 0x22e2568003091a 0x359a0a9c48d02a5 0x9941498b5b0276) (w 0x207c3998799034a 0xaf6615885710f6 0x2d6c684813b017d 0x1cbc6ae8265062a)) (q (w 0xe9e1498c2b0f2a 0xb640ce85830e71 0x9942d8873e875f 0x4ec0958b5b062a) (w 0x30ac1d382b3075e 0x51439543a78526 0x1d021d7c81b104a 0xe9c43288a1028a))) (q (q (w 0x2a415e81a5075e 0x54c6398b3902da 0x22c2568003091a 0x123400c8288828b) (w 0xc40a808b0152 0x2ce445b859882a7 0x1c3a0a9c1530513 0x1f411a42bd923e)) (q (w 0xe9c00c8188874f 0x16c418a8be90622 0x26c62f85850276 0x12ea1d3c48d0152) (w 0x1b1424283f3073e 0x18f445c89a50d4a 0x643af439f8c72 0x22343fc839f11a2)))) (q (q (q (w 0xedc2c28151074e 0x25bc4bf809b18be 0x51405489950aca 0x12b404581530372) (w 0xe7e7258991091a 0xe9e10181111491 0x3424095806d0689 0xa0c10980b887a3)) (q (w 0x61c1898b2d19ee 0xa4c1d383d102f6 0x22c0dc84ad073e 0x6620a2c153028a) (w 0x10fc23c84a907c6 0x5160a281538b32 0xe9c1e883150b61 0x61e40288731c2e))) (q (q (w 0x21d440e88670512 0x12b4001848d028a 0x1ff41208806828b 0x5143d789948333) (w 0x71410989de8483 0x1c3c1898cf7041a 0xa4c1d383d102f6 0x5140dc81990482)) (q (w 0x54c00184ad0116 0xfa457f408b9ada 0x294c487867a828b 0x66613d855f0952) (w 0x2a4403876f009d 0x204c001808b0332 0x243c068404f8006 0x2342027c08b009e))))) (q (q (q (q (w 0x54c38440d19356 0x173a027c08b009e 0x2844388890d03ba 0x121419686bb129e) (w 0x22e29683b70c06 0x1bcc388854d0329 0x14b437389d91286 0x78c48641538802)) (q (w 0x22c20d880702a6 0x20543fe880f1026 0x13642468803101a 0x1aec508890c8117) (w 0x6660b08692832b 0x6920dccaf103b2 0x8441b341a5838a 0xe8a0eec2011a26))) (q (q (w 0x7740dc89ed04ea 0x5b4045831f034a 0x2e2455041a5891a 0x6960d28a5303bb) (w 0x317c11983b71871 0x2efc72c823283c7 0x25bc4ca8991162a 0x2922120c0a90032)) (q (w 0x9ee6c381f908b6 0x9041d383d113da 0x13c04581a5091a 0x226a045c003095a) (w 0xd1c51741a58802 0x27644a186f3191a 0x1bca120c4010dce 0x894517805719ba)))) (q (q (q (w 0x131c36b86570ad6 0xca41208a6d0a36 0x14bc2968401065a 0x1ff44078807076e) (w 0x200c4068809102a 0xa2612384d90f5a 0x21f448689e91459 0x386a18fc88310f6)) (q (w 0x1a4a194c3910402 0x316c22f822901c6 0x29042e584f10ae6 0x5ec0c281f50a0e) (w 0x1462071c3290372 0x616432885d05c6 0x386a071cacd01c5 0xca622981b983ea))) (q (q (w 0x12342b2828901c6 0xe4410084f281c7 0x2bc41a281d88513 0xc0718688865b) (w 0x38e256808b009e 0x99c200824113f1 0x203c40380a9121a 0x200c40688150ffa)) (q (w 0x70c29c8b10868b 0x206c42f87e90ea2 0x230c48241c390ae 0x207c43e897b121a) (w 0x1d621a3c88310f6 0x20943f9889b1622 0x1a1c4ec839f99da 0xd1c25d86cf0d8a)))))) (q (q (q (q (q (w 0xc440c4821b0346 0x118c261869302c6 0x6660b181988747 0xfdc1fa83b70349) (w 0xf661918e48834b 0x1fcc44d83210eb1 0x19fc4ba82ae87bf 0x70c5b98b1108d6)) (q (w 0xb8c42f87e90ea2 0x216441788651036 0x190c44142af90ae 0xe8c23181c287ff) (w 0x15dc2b98063051e 0xc3c18886930226 0xa3e1e8819917d2 0x2dcc1578407176d))) (q (q (w 0x215c43282e310be 0xc470d42af8b56 0x1c2a018c39108c2 0x130c1a280310aee) (w 0xd1a018c48d0006 0x207c3cc8755035e 0x329c1ef8be6868f 0xc4410d839e8747)) (q (w 0x253c4ec83a30276 0x12ec36786c50d0e 0x118c0e18347162a 0x2a414783a70062) (w 0x38c26183450032 0xc02784ad0116 0x2d6c1d74031891a 0x7e4165428f9856)))) (q (q (q (w 0xa3a1a3c29305da 0xc4c4ef8b151166 0x834109831f0e1e 0x29042e582af0ae6) (w 0x2a428385650032 0xc2618345068e 0x13ec450428f891a 0x15f410d858119da)) (q (w 0x12ec36289d90626 0x15cc10385c6855f 0x114c58a82af09e2 0x11e40e1831f089a) (w 0x5ec18a828f08c6 0xd1c05485070302 0x12b426183450062 0x22c2468003009e))) (q (q (w 0xe9c1e8403181c6 0xedc6758ab481c7 0xa3e43d887d0e66 0xabe25e8967075d) (w 0x1d54133809b1889 0x1fb443e897b0f32 0x3ec700431f903e 0xd163fa87a10eb6)) (q (w 0xa9c12182b7003d 0x39647248d7309a6 0x7e0eb82671382 0x1e643aa81af063d) (w 0xafc6b0431f903e 0x22c0188b0a868f 0x219c66181868063 0x22e40e8875091a))))) (q (q (q (q (w 0x13d454c8cc30d95 0xcb41c8820109e2 0x9642618b82830f 0x9840fa868913b2) (w 0xc544d189f90e22 0x1004436852d030e 0x330c724418790de 0x219c0c387cf073f)) (q (w 0x21b4437852d0116 0x215443a8805103a 0x12b4001848d0062 0xccc5234031809e) (w 0x258c02682248117 0xa2436b84250cae 0x131c11d8a531542 0x54c536851b0986))) (q (q (w 0x201c1db852d0a5e 0x203440a880f1026 0x13642b2848d1006 0x9cc5804187848e) (w 0xcb41c8820109e2 0x1e20c3c1870666 0x89640380a90ede 0x35bc39380fb0e3d)) (q (w 0x188c4ca82330fbe 0x72c62f896f076e 0x64054808b0346 0xf4438383110436) (w 0x13c0c382250666 0x12b4018848d0006 0x5e411a83108747 0xccc1d1800b148e)))) (q (q (q (w 0x12b40018187044a 0x2d5a0c3c031009e 0x130c28c82730436 0x896199832d0512) (w 0x8943e7876f1c2d 0x21cc296886702a6 0x21d4402886d10de 0xc246818710aa)) (q (w 0x54e018804f095a 0x1e341428b070e51 0x61e1db852f062a 0x118c5cf86f30b69) (w 0x312c535874b133a 0x200c3c6847d0642 0x61c054876f0fc2 0x203c40383b70a5a))) (q (q (w 0x61e401880d102a 0x12ba112c33319fd 0x1cbc2c4816f08c6 0x215c43282e310be) (w 0x21f4457828e82df 0x9541a38e00850b 0x1b144b98641133a 0x30ac15984bd0d9e)) (q (w 0x5bc0e58c28851f 0x215c3ca87510362 0xa120b7cc3b0666 0x5e40e583110436) (w 0xa161998c290666 0xc444fd821b051d 0x12340d181790396 0xa14523833302da))))))) (q (q (q (q (q (q (w 0x2a4199848d02de 0xccc11280e302df 0x1e5a0c3c48d030e 0x1d4c3e787eb0642) (w 0xccc61d822501c6 0x2154402886f10ce 0x12340188153030e 0xc602784ad0006)) (q (w 0x19ec3038cf3122d 0x245a071c0030062 0x169c3f04153949e 0x22d4270890c830f) (w 0x3234362899d13b2 0x12343fe878d036e 0x203c401880d076e 0x32e2142c807102a))) (q (q (w 0x1dbc0548cff0302 0x202c4038285030e 0x61e11480168303 0x4ec38886e10621) (w 0x14b41db80970b9e 0x26041088258812f 0x146c10d8c5b0b96 0x14b42e7871113b2)) (q (w 0x160464783b7186e 0x6bc4f242859482 0xa3e40f897b0f32 0xc541478b150969) (w 0x30dc1258581012e 0x11e42268c8f0af2 0x30c4624828508c6 0x38c00181810cf6)))) (q (q (q (w 0x1234256804f0062 0xa3e60e86c6850b 0x207c3cc81af1ae5 0xacc58a8c8c8567) (w 0x1c6c38c86871286 0x14b404b85cf062a 0xace2268a40812f 0x92c04b85810b85)) (q (w 0x646248c8f186e 0x123461882850152 0xc25680e30302 0x25e02780310cf6) (w 0xf440bd81870625 0x29420bdc29318de 0xa1652e818788b6 0x13c0718181012e))) (q (q (w 0xc433d8003095a 0x5bc14986b2812f 0x60404b8333044a 0xc402784ad0006) (w 0x300c0bd409781c6 0x201443584ad13e2 0xc433d8003012e 0x20741cf88668063)) (q (w 0x21d42968855091a 0x1dbc19087ea82df 0x30ec3cb875310ce 0x21bc01887cf02de) (w 0x25c42a880510da 0xc246804f01c6 0x17fc3034031895a 0x262a027c0030062))))) (q (q (q (q (w 0x323204bc3e907ba 0x17fc48b40e3836e 0x38c3c5416f8062 0x38e3f487f50fda) (w 0x361a0bdcc2b04a1 0x361a0c0c439088a 0x61e0c0859b030e 0x3102027c04f02de)) (q (w 0x6cc72d416f8006 0xc42ff816e844b 0xd1e6468c3282df 0xfd409d84e31319) (w 0x25cc320899d033a 0x6c436786c50fe2 0x92c25c809b0642 0x30dc6198401027a))) (q (q (w 0x29e21cfc3331862 0x12a21d1c4a9172a 0x2fca0a2ca79028a 0x5141d7cb95116e) (w 0x28fc4e04145809e 0x30cc0e682671cb2 0xf7e6188c2f186e 0x24a41af87ab1bf1)) (q (w 0xb7407c84d50a66 0x396404d87810642 0x4f41258d6f1c92 0x312461b8b1504ce) (w 0xf7c6188463063e 0x64054821b185e 0xfa41ee80970a4a 0x123462081450746)))) (q (q (q (w 0xc42ff804f0006 0x22dc140866e828b 0x38742d9431f95a2 0xe7c2318a411926) (w 0xf7404b85210152 0x30ec18f83a307d2 0x12b4246814502de 0x51601885ff009e)) (q (w 0x51402783af10b5 0x99c23e825082df 0xb3c0fe8016863f 0x8b417686751606) (w 0x1b3c4b9831f0152 0x1e3410d81b7191a 0xfa41ee85210a4a 0x201c0b7880f0746))) (q (q (w 0xc24688030ffa 0x5be0a28031009e 0x7f62af82ed19f1 0xbb46868d1712ed) (w 0xfa41ee81fd0a4a 0x13c0b781810952 0x19d20b7c1450062 0x148429282a1045a)) (q (w 0x2a41d183e907ba 0x122150c8070ede 0x2c0c15082930666 0x17fc0a2816f05d2) (w 0xc42568003009e 0x291413089c08093 0x13e19988890982 0x1fac01885ff18c9)))))) (q (q (q (q (q (w 0x195402941458092 0x2d2c30f897303ce 0xb4c16e86cf0a66 0x99c72c8c8d1c92) (w 0x14c0fe886e80a7 0x61c0698753181e 0x21a4289848d103a 0x219c14988750f66)) (q (w 0x12a404b87cf10aa 0xc40281450302 0x1f3c3b780490062 0x60443384a9012e) (w 0xc40248805028a 0x11f430540318006 0x3632024c8030f1a 0x1d2c367831505ae))) (q (q (w 0x10fc23c84bb1836 0x1dac0df848d08c6 0x1ff43f08a41100e 0x2e5428240538b1a) (w 0xad402984a716f6 0x1f8401880790b1a 0xc03c40538006 0x17c40d5871281a7)) (q (w 0x2014246876b0f1a 0x35144078401101a 0x51600188030062 0x2dec5ca85050569) (w 0x34c2c68145094e 0x201c3f0803100a6 0x374415a40538006 0xc3f0805301a6)))) (q (q (q (w 0x10bc41240538062 0x9bc4df40d38eda 0x2d7c2554145811e 0xd9c114855f123e) (w 0x1cfc0b7cbd704fa 0x1f743058b070112 0x3142d0897f076e 0x12344ca8c5f0cb2)) (q (w 0x61e4b780530062 0x385a0d5ccbf123d 0x16844394187830e 0x32344a885f083fb) (w 0x317c11980c512fe 0x6a44b781fd132a 0x1f0a0c3c48d030e 0x22404d872702de))) (q (q (w 0x12343c5860b160e 0x1fac1db87ed0ed2 0x7f653b878a82df 0x1fd464686c5129e) (w 0x1fcc3f181bf02de 0x1fac3f487690fda 0x14c018848d030e 0x192c018416f922e)) (q (w 0x5be0b78187922e 0xa8644081b70f49 0xad63f681b70f15 0x80414485091a25) (w 0x1ba2100c337065a 0x26c12688d10c82 0x16844bf83b70ebe 0x2e444ca8e1718be))))) (q (q (q (q (w 0x1b3c3208344863f 0xc7c4c985271cb2 0x2764126431f977e 0x1fd425d8b910d8a) (w 0x1d2472c83b708da 0x1fac3fc87ed0fe6 0x645df896f063e 0x245c19b82010152)) (q (w 0xc4029816f16f6 0x27c0f9424d891a 0xc7e19b832d03e7 0x640e68cc90f31) (w 0x14c12681c5063e 0x245a0e6c03102de 0x5bc5bd81cd0dea 0x31e20b7c9910062))) (q (q (w 0x1c346a441cd866a 0x10942ba824d866a 0x26c652879e863f 0xa92190c3f507e2) (w 0x2a44b78321133a 0xfe4059838504ba 0x140c10386a109e2 0x12340d181cf06a6)) (q (w 0xcd452383350786 0xfd40ce87148167 0xe1418780890276 0x81c278891f17fa) (w 0x2d5c1b382150452 0x291c0d18279192a 0x19044ce87c5066a 0x73c29386cf0d8a)))) (q (q (q (w 0x25bc52389950346 0x5bc19a848d0166 0x2ce48b803100a6 0x2cc00c82730e69) (w 0x2ce018805302de 0x2cc5bd8201122d 0xeaa100c03100a6 0x38742bb88c70502)) (q (w 0x80452389171722 0x5bc19a80b316f6 0x245a100c03100a6 0x291c70e85731826) (w 0x2cc5bd8201039a 0xc4029816f066a 0x73629d86bc8167 0x8062b9851f1a95))) (q (q (w 0x12ac1ee83e90a41 0x61c05942798daa 0x8ac1398b56830f 0x387452342a5866a) (w 0x82c01a4321866a 0x15e4226845b0762 0x28c10080a50bb2 0x5e40e58a01082e)) (q (w 0x247c523838f008a 0x7b45bd84a70642 0x61c152833515e6 0xc4029816f0166) (w 0x5be1db8b068167 0x21f439981a70f31 0x61e433877710f6 0x20720d3c43f14f1)))))))) (q (q (q (q (w 0xa6c4fd8a4d055e 0x321c69e41ed9166 0x7b40c342018a1a 0x83410981c30186) (w 0x141c5208d3d08c6 0x6e40e880a90b1a 0x113422985790cf6 0xf8c1f582011482)) (q (w 0x306c25583150bbe 0x69e2c6848d034e 0x16340d384791481 0x24da0d3c0310166) (w 0x14941848a41089a 0x306c25585df07ba 0x10fc52041c38b1a 0x163402981a70386))) (q (q (w 0x29020d3c0310166 0x69c6a583e9172a 0xc4059858d00a6 0x69e52a8b7a80a7) (w 0xc4059858d00a6 0x181c02d880e80a7 0x2a44a786c5191a 0x1e34010804914ee)) (q (w 0x1dac0df8803101a 0x14c24688070ffa 0x1b8a010c003100a 0x14ac0f382610136) (w 0x13c46f284c30152 0x2e44280805b1442 0x1ca43038411071a 0x201c406878d160e)))) (q (q (w 0x25404c84b28093 0x312c59f8ca7090a 0x1b142cf899d129e 0x1244078401191a) (w 0x1ffc3d6878d036e 0x20341db87fd1026 0x845bd8395100e 0xc24688051006)) (q (w 0x3422010c0530062 0x2a32024c12b00da 0x95c524845f0cea 0x177413d405b83fe) (w 0x592036c2931306 0x1b415e8b35021e 0x2dc3a700b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16309264443),(3,297137347494770285183347638311),(4,14794586003383372562438),(12,1425561),(13,1121524414548639938),(14,623996740063539188493866762271),(15,3568530311641554682739263685392266027726069792),(16,74962366987690653534126266),(21,101167351849095),(22,9298262511619103187123),(24,138554774364354),(27,846779546229506194),(30,16913244355),(31,1121528813870317752),(36,1094478076094898315),(37,4888595568657767060404891605811345),(39,2810220605137089961036304871044948184942739535),(40,1605799311266002683757540822708370737977344028),(41,133605495423158),(42,105563586494497),(45,5132051339313649150692298910523548),(46,874059421176295198406792937531),(47,100611824025647),(56,1062978719843827886),(57,1134992873239355453),(58,10551974491763392094230),(59,9335174031210683580598),(60,136351925583930),(67,3579078221848289452046),(69,106115422748829),(75,1058467422225785007),(81,11678122127),(82,129758144512204),(84,1425454),(86,96723215973969593341804576),(93,936836693155233932),(95,51683349887643250088689678),(98,136351656935452),(101,1032515439619671655611281924127),(103,9150620974240502358075),(104,12359755408787904864270),(105,38883813485617791311710777597212483598),(106,127242468005662085500534803),(107,1117026314023100598),(110,116010826260627),(111,914334090999971996),(113,12987588791863825932342),(115,104581381609606656260014171),(116,10551947467966604615705),(117,1121524412534620214),(119,623978000606476453233373339680),(127,104580717175522187203534930),(128,911194295558210286089262456862),(130,15503999161),(132,39881586343669805999375561905334886414),(141,1072082975572320985181528924174),(143,319903643902345794926991093206473288974350),(147,46528334626506628352309383695607922694),(149,1094478076094898330),(152,55616380669045303061651592),(153,7969714102104837218440),(158,15772074014),(159,139104931938334),(162,279798327561762279809043578897),(164,8892375597402769924294),(167,2776769478865242419447889472990606012895723534),(169,9150684072475115667643),(172,106115154247713),(173,96723215973969593341706272),(174,136905372663961),(179,12483526811),(180,1414228693312036890),(183,32342344757422828875407377),(184,16644882528),(186,127558852591793),(189,1360166255524700202),(191,62871116281940435107168392),(192,1094496219781619895),(193,710651029405472784137509625887),(194,109417084915129649931599914),(195,8855491083464960901199),(196,56825417187140972361957516),(202,104878927046553096636031055),(203,864774697848676383),(204,1022419930287661190),(208,18136064199188363872485390),(210,827016490425324027076103684110),(211,9335174031759499608221),(212,12886179873),(213,601697498894834647785387901062),(217,2398328957001978265617),(220,136904701427887),(222,9334921798841802350742),(224,10201727009),(226,12886081569),(230,9335137998013269033148),(236,601697498931764164178862096518),(237,47688366808428672603897123629693132814),(238,9298276039463368671444),(241,41210936227048216550348426738795806734),(242,1819509228529090594),(244,106394770402076797124223008),(247,1324114369164140550),(249,11745239175),(254,856709517258293228830286331933),(270,2914887322415409610766),(271,57491443542417847953778846112267059206),(273,8296332496021207130562548075782162),(274,569507429509022450074656170006),(275,10994736881380184383498),(281,136355549462640),(286,2515266406971510306941989988876316),(287,132506654728327),(288,7362824205291480153206371719323709),(290,1059696320886729280101571313679),(293,126456052252696),(294,9334921798841399476370),(316,9335147005214268825756),(322,133605830910135),(324,127008761045127),(326,1139547610426065079),(327,13023964329771623342172),(335,240188176272918688670088126495),(336,136347495440417),(337,1085496716571312273),(340,1135039612953878673),(341,10551969999160760197152),(345,16712106195),(346,100059920646177),(348,3894502450994833706587220494114848),(349,9150422813660022513722),(362,126456924520550),(364,29319845682366284873023505),(365,9150449851754151936057),(367,1094503917570801769),(369,1080992561818869838),(378,869295893353603105),(382,36271648864110447996272674),(383,16644882462),(390,601709891823448838970495361158),(399,76473598089712133861761180),(401,1080992561818869790),(403,517249969260297448407461202620828797698114),(404,136904701583535),(405,1089998115900424375),(406,73449401725068867697614982),(418,708174244735713846544371671072),(419,106393958448078534530949152),(420,136351656837136),(424,1121530462197973175),(435,1040428282691068039),(441,940939013525403965817992208413),(442,14794739153262386675778),(453,1468229558448218118),(457,126457260597382),(459,85772108308513),(460,100615381434414),(462,109411734719758510718410799),(464,1121528814205984944),(468,128108541304966),(469,132505715417264),(470,15906709713),(477,12953264273),(478,20771479611373918284407259527203119136),(479,36271648864101102147436578),(482,1121528814205984976),(483,15705137290),(485,1032515441575152628765896966170),(488,73449401725068868234485894),(489,1135035756072149085),(491,1116976276981882958),(492,326709954698558637939305040810972184576030),(499,53198639723788536736989320),(511,1135039063197065312),(516,1099011914909302966),(517,626471715551038917278556504230),(518,106390084321065885076029457),(524,14295900304),(526,129205704016046),(528,1522279351851835410),(531,133055135768722),(535,264946977058585738679398146062),(538,309514329630138465305336471574),(542,10552672619530864033806),(544,76171514199765411928932528),(547,1135009369000501275),(551,15637799054),(552,9335174031210079256727),(558,133606435250206),(564,37783396411922745173213213),(567,2535548817784198423396315115790370),(573,1121515617918664857),(574,102258474082319),(587,1032515441575152628214060523546),(588,9187573050975391776947),(589,123314123386407213708361757),(590,136354878455872),(591,132506990739623),(593,100617059221519),(594,136187610749469958703415500814),(598,16913244316),(602,37783211944481459865616416),(603,36574175444396339576037408),(608,869298093920813089),(610,194620672491619),(613,5050916748228279694518374927654944),(614,16242229475),(615,16242262243),(616,136355549855856),(621,16644882510),(627,136905372598417),(628,12483518599),(637,37783211944482009621430304),(638,1621361843598311496),(659,106394622792095407274688544),(663,4685546137609459657245335354990652),(664,2292167328366708820805541968470033),(666,114857251103395480815124540),(667,307042076882487431396084695084),(680,16242229326),(683,96768768532615),(691,14832705692),(693,123616834470152191827386402),(706,264946977058585738679398121486),(707,708177870553815886262413033503),(709,13724936103172250435636),(711,794833976715789493584905240608),(714,1139547061408858300),(724,1837534626316075062),(726,227808473021317092718367973402),(727,126456789590046),(728,37783396411922745173442592),(729,136903694753952),(732,1139547609419432119),(733,9150639005139001606187),(737,136905574211810),(744,114854852747382799903588395),(747,8458074324795364698291946002014234),(753,864776896872423488),(756,14351864145614343323654),(758,14499438098204019736582),(759,106394622395774242019573792),(762,14942159955973048975366),(763,15089733908562725388294),(764,1842027226665943074),(765,3449143),(766,3023169),(768,3547451),(771,136354878406714),(772,6491118844266153468700924303376398),(773,32342344752912628957028366),(774,3318025),(775,3350793),(776,279806791223248854758038175773),(777,1139516821147672736),(778,23878388113937700028153887),(779,3350797),(780,3481873),(781,1117012018358452376),(782,3547409),(784,4464548965583463874585),(787,3449113),(788,3547417),(792,6510814431904284138174343830298638),(793,195614173281016867888986054670),(794,3547421),(795,3023135),(799,3514655),(800,3547423),(802,14499591248083033849922),(803,3187043),(804,3187015),(805,76473524266718038999974044),(806,1139547611231617208),(807,3186987),(814,3481903),(816,34155991687194967395319822),(818,9298280542513307066551),(819,1292586425543950368),(820,3547447),(821,136902150955153),(822,1134960438653182030),(824,9335147002465489469622),(826,124806851911818),(827,307039355139028688265558638620),(828,3350845),(829,15705358563),(835,3547457),(836,136904701657263),(837,1040432681274490926),(839,14942313105852063088706),(840,1032515439619671655611617468447),(841,124804368777350),(842,15052993570294320398402),(843,80273610948638),(846,1035908187906162790),(850,3481935),(851,136349642842136),(853,34458075586179676921987090),(855,1089951383434608754),(858,9298275989428407902297),(859,29319698112943135964528654),(860,136901547057303),(864,32340979549720044529565710),(865,1080944184179867760),(870,16644980966),(873,3579064710499651502097),(874,139104530219221),(878,1819520227202613320),(882,106115221397649),(887,136349106462736),(888,1121502420624670753),(891,1139544862318485724),(892,1135039612953690316),(893,127005942538390),(895,3416435),(897,15975290227836303171606),(898,136905506963669),(901,1053945679448522926),(906,131947905556510),(907,11806749426435853090841),(910,1094477526070608022),(914,1089950282312065105),(931,132506722107577),(935,684627416971264024),(946,16644980814),(947,132506990731457),(951,106115153797167),(952,977397129965658290),(956,136355684155504),(960,279803768576604378913216659487),(964,9298212957725321977899),(980,1094477525197996179),(992,15975236178043704958998),(997,7708093149182888012823166202634266),(1000,106114617442457),(1001,131956831314032),(1002,34156139369260888915304480),(1003,133055471313042),(1004,133057014972528),(1040,4929105909737411996040937256116362),(1053,91282533294843413626478606),(1069,136905372663991),(1091,73450730061794905893175443),(1092,106114617417881),(1095,2292177233700854658721241505202207),(1111,783705507583754289),(1113,1080969473349263407),(1114,12322934001327489499206),(1115,121510599205058),(1116,3383583),(1117,2629919),(1118,19647258425742143007178777),(1119,10552375305533225426966),(1120,1117019161626460249),(1122,1292568831210160160),(1124,10551947470165694996502),(1125,86447346525242053827764246),(1126,136904701575321),(1127,1292568830941724704),(1128,10551974489564368805902),(1129,1094503917638443206),(1130,119310703411353),(1131,3383599),(1132,12986944725439260139551),(1133,2892063),(1134,13023757126250176700438),(1135,3383611),(1136,12765561280205473407007),(1137,1139547611231355047),(1138,1094504467595583690),(1139,9335169527061636006076),(1140,12282380438),(1141,1445681871819456526),(1142,15839617219),(1143,1059731987518848873676346228762),(1144,119311240405195),(1146,133605830647955),(1147,1058448728514674830),(1148,102265051127866),(1149,1135039612953878704),(1150,1360178899841269774),(1151,828762948495417479),(1152,8855491099955487432747),(1153,309519165923712734181814820878),(1154,11806425149669892284448),(1155,1080949679992873053),(1156,14206428078128464511811598),(1157,96719821358681035907727392),(1158,109412398870107956041179215),(1159,1135039612953878721),(1160,10551947470165694996494),(1161,86441775180659589822799886),(1162,16643940382),(1163,16644882614),(1164,11142315338119512449038),(1165,11585257889863274291250),(1166,837701418608730139),(1167,8965991420966902775942),(1168,129207850967130),(1169,837755296490446875),(1170,8892375605098747134086),(1171,1062978716488294539),(1172,14508844018487257410519054),(1174,309514328670813196232205615135),(1175,725165861937872960),(1176,1139543212648366288),(1177,1044962122311065775),(1178,136904768422041),(1180,1139543212648317130),(1181,19647258394216945615552526),(1182,851266649557827642),(1183,12282355865),(1184,1715924790516776992),(1185,3514721),(1187,136349643333656),(1188,34155991763778151293124625),(1189,24181431311148993462222862),(1190,5050916748228279694518374927663136),(1191,3383643),(1192,2892123),(1193,1499289),(1194,3416379),(1195,2580767),(1196,80273610948698),(1197,8486475166888049926291),(1198,1134987379708313724),(1199,864771402066083904),(1200,80273610948704),(1201,837749804301860922),(1202,10552240204141474078742),(1204,34154552733070276633559054),(1205,873798945037541514),(1206,127008761110705),(1207,16644489294),(1208,819735405792378934),(1209,3547439),(1210,3416445),(1212,126454038683672),(1214,14315123807345938333762),(1215,16644489246),(1216,136903694680231),(1217,103366643826827),(1219,136905372598448),(1220,1058448729051627695),(1223,136355683762240),(1224,136352328237120),(1226,16644489312),(1228,1094504467595583658),(1230,3383631),(1231,2892111),(1232,1589814654229069838),(1234,3416411),(1235,136355147202666),(1236,1139547611231748312),(1237,2744607),(1238,24181431293125797785845774),(1239,1139543210634641553),(1240,132506654916783),(1241,1044962120432017583),(1242,1040432130981970062),(1243,1134992872366907451),(1244,1085463728604979342),(1245,8929061886975671803965),(1246,15503745190),(1247,19647110820264355939139598),(1248,34155991763780352463994912),(1249,80273610948686),(1250,85768349671451),(1251,14508844000472858901004302),(1254,106115154436238),(1255,1035930179346415643),(1256,3481969),(1257,1914091971019407408),(1258,16912711773),(1259,138554573168849),(1260,3383659),(1261,16644882522),(1262,109416420453971355838570524),(1263,6494024117452704669832),(1264,2398346971400487747601),(1265,127008761258150),(1266,37783211921949166198521888),(1267,1035927975893524519),(1270,136355885326525),(1271,247607957051759257103510880262),(1273,55616491363022193669849224),(1274,19647258394225192691040270),(1275,1121528811387101368),(1277,131951059804241),(1278,91282459710525253729247246),(1279,4612122915974116999197),(1280,1139516821147566234),(1281,12322861933837510909966),(1282,29319808829438023770046493),(1283,129207784136843),(1284,129207784038539),(1286,1360165705768886314),(1287,136354878062608),(1289,11745443982),(1291,3416427),(1292,132504104698039),(1293,96218408689806),(1294,1139516821147672726),(1297,1139544860908855483),(1298,1657454966879428688),(1300,134156727894211),(1304,37783101309046414865981457),(1305,16175169744),(1306,124826203070194478018682959),(1307,9298280542513307254996),(1308,58639839069354977142194310),(1310,136903694680169),(1312,16712106200),(1313,136903694680241),(1314,76171182131326297667141807),(1315,12953551008),(1316,1094477526070509718),(1317,1094477526070542490),(1318,29319845722916825407553568),(1319,1099011914909311159),(1320,133603213631638),(1322,16712106185),(1323,8154384215269987958920),(1325,1040432681274704047),(1326,1094498968359362743),(1328,2028466290842674116885172300431366),(1329,11806479192865420607517),(1332,132506990739649),(1334,13356005721448725102666),(1335,1121528813870252208),(1337,702614320642777113),(1341,29319698112917294823981078),(1342,29319698112917294823981070),(1343,133605831123122),(1344,10551803340134145040406),(1345,14027415690),(1346,8634116660276386717862),(1349,111612913737874),(1350,15503999174),(1352,279806791223248859707182989344),(1353,136901480038550),(1354,102815746965565),(1355,16712098005),(1356,13577312604388730871887),(1357,1121530463808970968),(1358,8966176068551893532811),(1359,133605831155925),(1360,9298276039463033012434),(1362,132506655146150),(1363,132506655146167),(1365,1116978479696125980),(1366,12987052816778924392473),(1369,10552181674940316254239),(1371,8966180598543021744322),(1372,24181431311140196295327758),(1373,1089998116370202807),(1374,11585118260681968443421),(1376,309517654397557380915957006361),(1378,1040438179503988911),(1379,73450914385104509913620614),(1380,837769598262952107),(1386,1508768004824694864),(1388,18943669410329915909079727572120764447),(1390,136904768684215),(1391,111225344855148633803726895),(1392,100617193570454),(1394,136904701657304),(1395,127008761127095),(1396,133605830836371),(1397,9335174030111306096834),(1401,1058449279075721355),(1402,1139547611231781084),(1404,129758143275051),(1405,136905372827856),(1406,132503433502859),(1411,3579082724901046706193),(1412,851278747542053002),(1413,16711999714),(1414,9298253514867826393298),(1415,10551893412126692425745),(1416,96718234826095207838384153),(1417,1058442681200550027),(1418,105563317608481),(1419,1121530462130938039),(1420,134702188167317),(1421,1292583126337929242),(1422,15089999657227778498594),(1424,11806461178467179560985),(1425,104576695564619044209549341),(1428,9298276039462093471922),(1429,138554573152451),(1432,15200626076827052007456),(1438,2974031),(1439,100957333674368742474727496),(1440,101167352135857),(1441,7708226831593123118503808989888592),(1442,3732416480631746550397719739105311),(1444,100949475383920686996774982),(1445,1094477526137757862),(1446,136904768684225),(1448,7464753749122787689680940827271182),(1449,1139544860908806301),(1450,76473745654662473696542925),(1451,7158183480145401471146),(1453,463043377573595008880301309966),(1454,36574175408367542557073440),(1455,139104530112690),(1456,9335151511563212128460),(1458,136903694131257),(1459,34155991687204313848217632),(1460,1121523865061171383),(1462,1135044011537268920),(1465,12885540897),(1468,9298280542513307263160),(1469,1139532215182966941),(1470,9335115460773275992221),(1472,15503646873),(1475,1878069771875745884),(1476,15503999187),(1477,1035933474257379361),(1478,14020088509751939129436),(1479,1139516820409286813),(1480,132506655146185),(1481,1094507216374653129),(1482,136903761952962),(1483,1139547611097555160),(1484,9335119983615564906690),(1488,127558852591799),(1489,11806479192865622130720),(1490,11806479192865622065184),(1491,1089974476467519658),(1493,842273746773524627),(1495,136904701575351),(1496,7084207325725359611937),(1498,74054823978158554413744268),(1500,57128644878783260614418486),(1502,15436030042),(1503,1116992773347090489),(1504,544755279586764154399802687632),(1505,309514329630138468605683433504),(1506,1094503917571096746),(1509,117269494144196338226946082),(1511,11806208973589042167833),(1512,122105197422654854925770786),(1513,132503433502890),(1516,1058449279075868826),(1517,8633913992245169733770),(1519,127558852821167),(1520,129207784259722),(1521,29319698112943136232964110),(1523,12766200791903456444442),(1525,8117414157133615882380),(1526,8597119583838905966732),(1528,127005405601962),(1530,544755278406032920444406988938),(1531,10551947455322220896270),(1532,1441255788969852960),(1534,101716570980494),(1535,544757697290689817830759743628),(1536,1135044011537137876),(1537,133605830877331),(1538,13577312604388730609711),(1539,11585393033590585540658),(1540,8966135548799832473746),(1541,2028404386888390116771249403281414),(1542,1040432681274695830),(1544,32340979549718945017839630),(1545,15503999177),(1546,1089998118584795319),(1547,96218407903275),(1548,1121502422369714342),(1549,1139544860371943580),(1551,264938815628572115872812056590),(1552,8707800053779794886714),(1553,9298280541963685781730),(1554,133603750527158),(1555,1121528813870399654),(1557,9664061455),(1558,105565330923584),(1559,126456723587136),(1560,15436529742),(1561,15436529760),(1562,13577312602188029493265),(1563,131956831862896),(1564,34155733468823776722681870),(1566,1139543212648317132),(1567,12766281934764289785882),(1568,126456320933946),(1569,12987070831177165439005),(1570,160949132097932079029763121166),(1571,15436529694),(1572,138553901629564),(1573,12322934001327489499150),(1574,111228259463236327041671215),(1575,1135039063265132714),(1576,105557411618831),(1577,8929021365024385925136),(1578,1135043461848514738),(1579,1135039612953886896),(1580,1094503917638443174),(1581,12416573610),(1583,136355146809450),(1584,1116976276981891161),(1587,1139543212648366256),(1588,15436529754),(1589,12322906976431257542726),(1590,12322906976431257542670),(1591,100617260753031),(1592,136902151110816),(1594,14020088509751536353357),(1596,1139544862251368636),(1597,101716638163086),(1598,1058470169796796554),(1601,100617126535338),(1602,7158165463547868733606),(1604,136905573728423),(1605,1135044011536875687),(1606,12987016787981905813536),(1607,128658296979562),(1608,128655344214191),(1610,1139516821147680944),(1611,12214755358),(1612,16241836062),(1613,139104932995102),(1614,1135044011537260737),(1615,1139547607875936432),(1616,136905574121665),(1617,119309361143974),(1619,12765628834750780792858),(1620,1085484072456175761),(1621,132506789003294),(1624,138544975421470),(1629,128105386918038),(1631,96768768655499),(1634,972878685320454279),(1635,76472675504782428916056208),(1637,864774697781567519),(1638,1135044011470176432),(1639,128658095595687),(1640,58639839069350577686372486),(1641,37783211921949165929889821),(1643,112163810410637),(1644,100059182391311),(1645,12987016787981637378080),(1648,1134986279256858705),(1650,1053944579198673062),(1651,1121530459983372438),(1652,873798943158386822),(1653,79172421288017),(1654,13355924648408021327914),(1657,9298276039463032807607),(1660,1094477526137757873),(1661,1089950282312196177),(1662,106115490054319),(1663,136902151209135),(1664,123615100178952994481725446),(1665,1012654900665982928595003260938),(1666,106115221422225),(1667,127558852591801),(1668,1094478076094898346),(1669,85767947296801),(1671,18777373889419200718953653516160606242),(1673,1053969871388590215),(1674,309517351981630540618521763869),(1675,102816686727315),(1676,8670987630975357599883),(1678,1040432681274720431),(1681,136905372786839),(1682,86441775126610894857117713),(1684,133606165790750),(1685,101167352111254),(1686,100617059246230),(1687,2292167328366708793777896890294289),(1688,819735405792379001),(1689,1035927975088218151),(1690,16242229430),(1691,85765866643483),(1692,10552240204141474078734),(1693,386269634417324117662334672943),(1694,1139547611231748280),(1695,7181434955),(1697,133056612319338),(1698,139104932995265),(1703,2920931929297993432087000225538080),(1704,15436529779),(1706,66498447197151379519078544),(1707,16644980918),(1708,16644980832),(1709,85768014356507),(1711,6862891406993494630427),(1712,100953939833753197487767566),(1716,4665414768478992427858285438558240),(1717,225322920576877649162462814225),(1719,279803768724178316658479456278),(1721,11806425149670160719904),(1722,11806208974138932191257),(1723,138554573168781),(1724,1621361843598065703),(1725,106662896787594),(1726,136904701575361),(1727,52779712503823),(1728,23878056036510077672480790),(1730,138555110088899),(1731,1099011913835569335),(1733,264946673646399610962649014289),(1735,11806461196059701379097),(1736,601697498894834647785387901073),(1739,837770698042949747),(1742,1837524727892598790),(1756,9335174030111171993776),(1758,1139547611231649980),(1766,14020088509750865256508),(1767,9335137999113586016450),(1770,1360184397399375886),(1771,122406174417886809864421391),(1773,1139543212648169648),(1774,1292559484488859662),(1777,13577312602189237706800),(1778,1085494517279621265),(1780,132506990354608),(1781,86441553765684210439553055),(1782,1089973376754573487),(1787,1135043453593067613),(1789,828762948562706567),(1791,9298023807094353002650),(1792,10551893420373096783894),(1797,9298280541961001042065),(1798,136905506840755),(1801,9039999098385983758502),(1802,9187527987483609186358),(1803,16644489306),(1804,128105454166166),(1806,995398333932773533),(1807,9298262516566905512115),(1809,100617059180686),(1810,100617059221646),(1815,76473450376141908490027165),(1818,1135043457753817181),(1827,132505111437488),(1828,279807093454708262015361998880),(1829,138555109589116),(1830,1134986277444886544),(1831,279805884528888647386187292704),(1834,9298239962829606625341),(1836,279803768724178326555694850080),(1837,126456052187152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27b4095804902c9 0x16c33d8c03149e 0x16e02980210062 0x34240248c6f0469) (w 0xa4c02d833707a2 0x8602980310042 0x84018864b0c0d 0x13d43ea40498006)) (q (w 0x234c295880f0576 0xe3455b8b9312a6 0xc403880300a6 0x6dc0248b7b0c0e) (w 0xc3fe88070f1a 0x2942024c0210062 0xf74292822f0cea 0x60413c84ab07d2))) (q (q (w 0x292202dc03100a6 0xf44036c11103ee 0x84024805b066e 0x181a010c0530062) (w 0x201c02f80a9158a 0x14c01083430006 0x2ce23f84608093 0x2eac173867b09d6)) (q (w 0xc7c68b810f1806 0xa4c60d8567049a 0x184a095c3350302 0xc4010812b1c3a) (w 0x4ae02980490526 0x16c1e881111439 0x8402483350256 0x69a010c0530062)))) (q (q (q (w 0xcec60d40498b1a 0x16340248a41087e 0x1932024c0310042 0xa4c6c382ed0ee2) (w 0x249c33d405b8b1a 0x2b1413984510cea 0xfa43b780a919ce 0xba458b8b95100e)) (q (w 0x842c6805b0092 0x86001803100a6 0x4c00a8a5d1a61 0x213c1b58369001e) (w 0x200401e85790b1a 0xc010836b06d2 0x16842d288a88007 0xb446378ce8802b))) (q (q (w 0x7600e87a48043 0x2d32018c211197d 0xbcc5bc803d8a1a 0x28a2024cd450a1a) (w 0x15041c1805386d6 0x1f8202dcaf50b1a 0x34ec3c6412b9ad2 0x5963ca87970f3e)) (q (w 0x200c406842f0ed5 0x23246af4181900a 0x23c0cf41a78336 0x154c12183be8387) (w 0x79c27841ed8aaa 0x79c4e3420189ea 0x99c3188904846b 0x93604d82670c2a))))) (q (q (q (q (w 0x155415f87c10df9 0x1cf467d82690cc2 0x174a12bc8610136 0x233469a4279865e) (w 0x9ee00a84790562 0x24ea14dc49310e1 0x22aa152c08f04de 0x2a6c2c9846b08de)) (q (w 0x2e541c184bd11b2 0x15846ba83e507f2 0x19f43628de50742 0x1cf445c84ff04c2) (w 0x6cc70088a3137e 0x222c425824d0136 0x34d400a87bd1092 0xb5c07d88610562))) (q (q (w 0x21fc13d875d035e 0xaf628f8c5a855f 0x2e5401f8ae5099e 0x9f41d0856107ca) (w 0x2a400a884b09fe 0xac469a8c99055e 0xec072812484fb 0x1a54307856b0bee)) (q (w 0x25404c846708d6 0x189c4a188d111b2 0x19f434086851172 0x10040d782d701f6) (w 0x119c235869485cf 0xab406389ee863f 0x234409480950132 0x12fc36786410c52)))) (q (q (q (w 0x2b92094c0fb14f6 0x20445d3822b099e 0x118c18f856b062e 0xb9c6ba83150252) (w 0x1ef4424888b04da 0x1d740d782d7002a 0x34d415780a904f6 0x218443f84010562)) (q (w 0x54411e43218792 0x28dc68085f70b9a 0x118c233846b063e 0x250c0cd8c8d11b2) (w 0x19f434284f51172 0xd3c5b380950132 0xe041e48321137e 0x543de88491116))) (q (q (w 0x1d740d782d701f6 0x218443f840104f6 0x11ac34786dc847b 0x323446c83d508ce) (w 0x1a144e889430aa6 0x6bc1a78b670d06 0x133c34443218802 0xc5c4088ba70456)) (q (w 0xc7c6ba856b062a 0x2a469a87bd05ce 0xb5c43f8321055e 0x1684430827b0eba) (w 0x212415885a7002a 0x2e8c40842e79116 0xe0c2c988ab148a 0x6e452084cf071a)))))) (q (q (q (q (q (w 0x9ec3ae82d715ca 0x545ca82b11a6a 0xf3c54c43539096 0x1b244ce89d1167e) (w 0x2cfa1cfc4010d8a 0x32341e683d515aa 0x1a6c36f84fd073e 0xc541a9439f8802)) (q (w 0x98415780a91aea 0x21fc4518321035e 0x218413d875d05ae 0x222c42485a70b42) (w 0xec063812486a7 0x66c04a80990bee 0x1a0445c862711a2 0xe7c30783530cfa))) (q (q (w 0x3ec3de846b05ce 0xb5c43f823d035e 0x1684430827b0eba 0x49645188490b4e) (w 0x4a436786871ae9 0xc841368125097e 0x29c13e88a30802 0x169c3de88491116)) (q (w 0x6bc16b88610b42 0x326443f827b0eba 0xe140dc41258562 0x70c31e86a507ea) (w 0x49439e8725011e 0x6bc43f82af0152 0x3ec4308d35002a 0x9ec3ae82b11932)))) (q (q (q (w 0x1260248014824b 0x20a469a8d7d0029 0x972094c2b1024a 0x2240548c5303ea) (w 0x1b3c32088d11c02 0x21fc0d88401097e 0x218469a812908c6 0x228c13d875d01f6)) (q (w 0x326409288290092 0x6e400a41298562 0x1a941fa83851a6a 0x3ec0d6819f0c7a) (w 0x1014047827b0eba 0x20a402488a30252 0x21841588c99024a 0x95c1008d80802b))) (q (q (w 0xe1400a87db04d2 0x67c31e86a507ea 0x29c0478405035a 0x20a402488a30252) (w 0x3ec4308d35024a 0x9ec3ae82b11932 0xb3c07a81c2802b 0x198437e81e70c82)) (q (w 0x133a024c09b186a 0x30341068ae71312 0x1dbc1338828824b 0x4a643f80150fee) (w 0x154a0d6c42b0d55 0x1b1437984bd07aa 0x91c00c4201880e 0x95e04d8860847b))))) (q (q (q (q (w 0x28f42a7427b8f46 0xb4c16e81e50486 0x8044828d730d1e 0x2124445867d0de6) (w 0x1fdc3b788290f7a 0x274a100c87f002a 0x25f43418d79080e 0x15c2f4834f0db2)) (q (w 0x94407b80f9023a 0x9ec0cf8253033a 0x1d7410088b911ae 0x212444585ab047a) (w 0x20a40db84630f7a 0x1e8c00a87f70ede 0x1004430420190fe 0x6dc10088a916ba))) (q (q (w 0x543fb876f1052 0x1d72100c87f0f46 0x22a4236823d8032 0x9f643f824704f7) (w 0x12f2157c09b07e9 0x9f2173c3fb0922 0x1fdc10088a310b6 0x37b2100c463002a)) (q (w 0x1fdc3b780a9192a 0x321213ec87f002a 0x212c139827d1916 0xba443f876f0152) (w 0x9f641480150fee 0x212c13e8ac50d99 0x1fdc414876f0152 0x1fda13ec87f002a)))) (q (q (q (w 0x1aba190c01503e2 0xb3c0158353821e 0x1fdc190825d197e 0x48c25f402b802a) (w 0x51430c86c5015e 0x218431e88b904de 0x2740cf873d0e4a 0x48e13e887f0112)) (q (w 0xd4a0a2c9ab1895 0x543fb83218222 0xfc22b89b286a7 0x8a414e439f89fe) (w 0xe7c4518123136a 0x1e8c0db81ff0596 0x1d74008887f04fa 0x1fdc07a8353021a))) (q (q (w 0x31c0934123802a 0x13e40f285f50c1a 0x155415380990486 0xd3c0cf81c30aa6) (w 0x190431489d1069a 0x236436786c90d0e 0x31e20081b714f6 0x222c06384631485)) (q (w 0xac13087bd1092 0x218443f827d0f46 0xd4c086875d009a 0x225400a87f701ea) (w 0x9dc45140c78246 0x1fdc695802b018e 0x163c1a7402b802a 0x48e07b85f6818f))))))) (q (q (q (q (q (q (w 0x543fb82ed0055 0x49e1068dec8057 0x2c543ae82e1137d 0x303407a810d0f46) (w 0x22a413e834310fe 0x96413089b50112 0x1fdc01586cd03fe 0x7fc12c820d002a)) (q (w 0x543fb802b0d9a 0x10042ae88a2853b 0x147c25f886107f2 0x8543ae84cf08da) (w 0x1a144a182eb15ce 0xb3c10688a910fe 0x1fdc01586cd03fe 0x22aa1a9c29d002a))) (q (q (w 0x147c1c68ba316fa 0x133c4d988111376 0x212c5738215024a 0xd4c1a58315053a) (w 0x1b340ff82cf05a6 0x9f400a87f70056 0xd4e0db87a2824b 0x49613e887f024a)) (q (w 0xc841148127197d 0x1b340ff829d024a 0xae00a87f70056 0x1102092cddd033d) (w 0xbb442d855b15d6 0x119c100429d8a1a 0xac3ed887f08d6 0xc8624788708403)))) (q (q (q (w 0x32402b80231815 0x67c0ce825304a2 0xe7e153864112e6 0x222c1a7834d04ae) (w 0x1f6c13e87bd1092 0x12fc36786870056 0xe6c01d425790fe 0xb741a582ad025a)) (q (w 0x18145e586250206 0x9402c85e90012 0xabc1f9819d0192 0x994430809b1c02) (w 0x1904314899d04ae 0x12fc36786c50d0e 0x543de88491116 0xac3ed827d10fe))) (q (q (w 0xee1308986804b 0x1b3402cc5030ac1 0x98401283f90076 0x40e19086948077) (w 0xd34153887f0bf2 0x21243de827d069e 0xedc438412d9116 0x1ba4096823b0a36)) (q (w 0x222c1a7834d073e 0x26c13e87bd1092 0x57a096c02b0fb6 0x18b434a849b091e) (w 0x8c02b80090bee 0x94c12889190192 0x22e446b8e01033a 0x14ec44e812d0cfa))))) (q (q (q (q (w 0x21fc3de88491116 0x14ac01587db0136 0x8c02b85f6825b 0x67412982510192) (w 0x26c45c88d71c02 0x4b414d88aa80af 0x9443083fb07fa 0x21fa096c03b10fe)) (q (w 0xc542f388ab0536 0x57e246827d069a 0x57c33e80570205 0x1ef4424888b025a) (w 0xfec1fe802b0fb6 0xec43f802510c2 0x1a1c1cf834e804b 0x9425d8a4d0d9e))) (q (q (w 0x222c430809b0076 0x9f443f87bd1092 0x172a012c02b0fb6 0x943d1403b972a) (w 0x1fdc42d86cc804b 0x942318057802a 0xac100823c8207 0x984537827a825b)) (q (w 0x40c015887f025a 0x2c744a64103804a 0x11b424988a90b52 0x222c00c875d10e2) (w 0x9443f80150f7a 0x5626c827d0056 0x22ac13d85931535 0x32a4231887f002a)))) (q (q (q (w 0x9409682650e7a 0x40c13e802b0fb6 0x9423180571096 0xd3c1cf834c802b) (w 0x25cc30440258d0e 0x1b3c25f40578d0e 0x1e8c100809b004a 0x9f43de88491116)) (q (w 0x218420087db0252 0x643ae88a310fe 0x9f41a9802b002a 0x20446a401590fe) (w 0x40e1158a128057 0x4a6221812f01e1 0xc440318191031e 0x1ada096c1630022))) (q (q (w 0x37c292412f8802 0x57e249848481bf 0x207a0cac1951645 0x814651420180be) (w 0x8f6176885b0477 0x1e620aec47b02b9 0x95e399887b1b16 0x133a13dcbbf05b5)) (q (w 0x14344d48ae5172e 0x55c58d891084fb 0xab64ab83048537 0xb6e43c85a310fd) (w 0xc864b281a71009 0x1fb43aa89c51179 0xf6c0524353903e 0x6bc45e439b8a42)))))) (q (q (q (q (q (w 0xe8e0f88c84873f 0x17440c243a785da 0x219417186e90e36 0xefe1728cfc875f) (w 0x27340f88cbf0141 0xf2624984ba8787 0x1e7a1e6c8f90301 0x1e643d087970c22)) (q (w 0xf3e3b187950f1a 0x21740a68267183d 0x200c40d885f10aa 0x384c2e343d18ee6) (w 0x93a1eac20d040a 0x1a1c4b9834f056e 0xf6e04d8632856f 0x99c482809b11d5))) (q (q (w 0xfae24a848887bf 0x10dc2ad83ab1b9d 0x34f44d4857d041a 0x20721f8c58d0a1a) (w 0x5341f543fd9216 0x101e2648be087d7 0x5860b081630d85 0x1de220bc2e51909)) (q (w 0x34ac17681f11492 0x10be1068cbe8857 0xb1421788470041 0xb2c010c42b058e) (w 0xb1c0ff84d0858f 0xb1c1498778858f 0x43c08886c2858f 0x2ebc22b81b8821f)))) (q (q (q (w 0xb1c5a5842b0fb2 0x2072010c1f10042 0x23843b542c79a16 0xff2215c7630eea) (w 0x203a163c805058e 0x207a1fec86f02ae 0x99c1274197832e 0x10be4ab8abc849f)) (q (w 0xd7c1b185171081 0x10ce2d180148863 0x10de6b985fd15bd 0x10e66ed82111261) (w 0x3112020c0410185 0x2c409a443f85ae 0x1ac54140b1826e 0x111604d83f68887))) (q (q (w 0x114613788c5161d 0x1e62152c2a50e6d 0xdec20b44658faa 0xb6e3b782da882f) (w 0x300420b846f8152 0xa4c5d78211192a 0x105e5b482c50592 0x141c22bc45709e1)) (q (w 0xa4c164841708de 0x33fc1848258882f 0x105e164841704e6 0xa4c21989bd05a9) (w 0xb5614880170592 0xe6a0bdc8b302f5 0x424437447593ae 0x21e40d887568213))))) (q (q (q (q (w 0x6bc0cb44778f3a 0x11ee3aa8799032f 0x7046828485962a 0xf8466b449b8346) (w 0xb5608882d48953 0x216a257c4550b91 0xcbc4f044b388aa 0x208c44c877b0e6e)) (q (w 0x2ed401644b98866 0xffc602402d9c3e 0x1e72263c81f10fa 0x15442198823054a) (w 0x8a4164825e854b 0xc54152425f85aa 0x105c04e8a390d12 0x3d4267825f00ce))) (q (q (w 0x8416a80130016 0x133212fc2930966 0xa4c68c845f0372 0x97a152c2d50592) (w 0x97e15282c50936 0x2a2152c43b084d 0x126a12fc10d04be 0x3c220bc2c5021a)) (q (w 0x14445bd81910032 0x129c09644278b96 0x31e42c98427172a 0x2bcc0b1831100c6) (w 0x182c3bd412d8026 0x10cc6a1886b0f3a 0x10ee6158187084f 0x74406184d38aa2)))) (q (q (q (w 0x84410b8c950032 0x91c14983ed175e 0x172c1d684b304be 0x2f426944d7858a) (w 0x115426b854489c3 0x12cc12f8247025a 0x135e162829105aa 0x179c26b853f0035)) (q (w 0x17242c985cb0026 0x6e16282d508aa 0x138206fc22f01bd 0x172c5d78211042e) (w 0x226c2c2886e89af 0x161443344e18f42 0x13844e0879910f6 0x1e844e0879889c3))) (q (q (w 0x135a270c4e10136 0x19c03084ab07c6 0x176406f85930622 0x4b400d84550b92) (w 0xb14259825f048e 0xf8e14982d50522 0x85c1c18a5709a5 0x1a45d782110a22)) (q (w 0x6c2ec80df07c6 0x11542e485cb0b26 0x4c1488293025a 0x97c12382c505aa) (w 0x387c257401b8966 0x1722034c01b058a 0xb40c8818f0252 0x18c188402d8522)))))))) (q (q (q (q (q (q (q (w 0xb540348163005a 0x10ea016c2c50036 0x304459406993be 0xc4409d806709c2) (w 0xe042a8841300d2 0x74422a89d51802 0x85c1aa802d0032 0xb5428382110a22)) (q (w 0x12cc20b825f048e 0x6c1628b6d09ea 0x117c279402d8526 0x206c039893a80d3) (w 0x274462640c18f2a 0x66c171876f0c7a 0x1e5442f886510ae 0x4a623287a081bf))) (q (q (w 0x300406084630972 0x2f41c088b31856 0x84410b854906aa 0x149429583ad0a0e) (w 0xc44033806f00c2 0x13d4016822f15e6 0x3d4149801b16da 0x12cc12f82c505aa)) (q (w 0x99c416401b882e 0xa942e4402d914e 0x26c21340678fae 0x154421988790f3a) (w 0x176c5d784cd0a46 0x1a423783408183 0x172406082c9099e 0x97c00d8309048e)))) (q (q (q (w 0x1332096c293058a 0x3040968c4f175e 0x97c00d83090b92 0x30614982c50966) (w 0x1e543cc8e4f0f1d 0x1154060412d8f42 0x1e64658812c8183 0x58e6b78550825b)) (q (w 0x10cc33e8d731045 0x58a0c7ce011172 0x219442a88570926 0x58e09687d9031e) (w 0x141c0b180190935 0xccc19b8b6d09ea 0x6c18a80f50182 0xb14259825f048e))) (q (q (w 0x32c43cc401b8526 0x38044d584448183 0x27ec675887c82c7 0x1e9c06083d8831f) (w 0x1e843ca87990f1e 0x68c05c81c484bf 0xa961178c4e8523 0xb2600d82ed059d)) (q (w 0xa4c16482c31915 0xb263b78d588587 0xdec4b542d58152 0x25b436642e38b2e) (w 0x288c0bc8a010a3e 0x16544738af305c6 0x6f413f801b039e 0x286400c835706aa))))) (q (q (q (q (w 0xa4c19a83bf05ca 0x6f614982c882f3 0x6f60de83bf0151 0xc2416a82731905) (w 0x5e41618293037a 0x82c22a8adc82f3 0xba40bc8c19059a 0x2a43b78170837b)) (q (w 0xb2c0de81f103f2 0x8da0bcc2e502f2 0x32fc12c8c8511da 0x6f613981f105ca) (w 0x14c64241cf82f2 0x9cc0f882e51bda 0x73c1df82c98bb6 0x137409741cf82f2))) (q (q (w 0x3212171c7d505ab 0x7c41728ded1b0a 0x229a0e7c1cf04e6 0xd5e25e88650802) (w 0xedc55c43ad8ba6 0x219c697885687b3 0x5ba1f1c1a30f32 0x19ac1e1416f8926)) (q (w 0x6f4164833f1bf6 0x73c17483bf04e6 0x23436041bd82f2 0x21ec40387330f32) (w 0x19942b980710ede 0xa1c0f3820b0b8e 0x6f40548a93059e 0x23618a82e902f2)))) (q (q (q (w 0x19ac45783e30e65 0xcfc403887d10f2 0x2ebc10883550ede 0x2a422a8add10b6) (w 0x73e0bc82e9037a 0x1ccc10d88af1ad5 0x313c403887d10ce 0x2a42a1876f0b5e)) (q (w 0xa72164c179037a 0x2341648ccd083a 0xd542b9833f0cd6 0x7e410285c70cca) (w 0x73c54982cf0416 0xba40bc81bd0346 0x16cc11d8c70811b 0x16e2046c2e9011a))) (q (q (w 0x23417481791946 0x73c47182da839f 0x6f4054808d051a 0x1e62046c2e902f2) (w 0xa1c48d41cf8ede 0x7e431c82cb12aa 0x21e442b88670556 0x1b941aa83150b3e)) (q (w 0xb94440880704fe 0x2a4046876f02b2 0x8ee0de801902f2 0x7e402482df04ad) (w 0x21fc42b8ceb10ce 0x22042cf859d10f2 0x56411d88af0e66 0x1dbc403887d05ca)))))) (q (q (q (q (q (w 0x2a404681cf0032 0x2a9a024c179037a 0x56211dcabb0992 0x21ea0acc1bd0032) (w 0x215c4338ad90476 0x5642cf859d10f2 0x73c15888071102 0x5e40de80a9011a)) (q (w 0x6f4054876f0092 0x215c68a87768093 0x201c433887b1106 0x26c084408d93aa) (w 0x217c453877f0f42 0x55c0ed819c8213 0x5e620283f482b3 0x2a020dec1f119c9))) (q (q (w 0xc9443a41cf885e 0x269418184890856 0x34dc69c863912aa 0x8ee00d82ce83b7) (w 0x1e5c3b184970f4d 0x19f433f88b9033a 0x67424b863884af 0x1e3c3b6881d105a)) (q (w 0x297212bc2570696 0xb2600b869306d2 0x141c0fc84570df5 0xb2a16dc2ed175e) (w 0x7dc176823b8476 0xb962c6857885bf 0x10fa08ac115032d 0xbcc4fb4197835e)))) (q (q (q (w 0xb660da82d8835f 0x12a070c0e112b5 0xd0c15c404b86fe 0xba628183d48573) (w 0x96a00fc01f049d 0x1044025424f8456 0x96e249852e8097 0x34f20a2c145033d)) (q (w 0x8d2192c5071a0e 0x884484423581ea 0xb3411a82ca8687 0xb3669b891c846b) (w 0x1dec44c81cf0f39 0x1dec25082d8839f 0x22644e7879d0e6e 0x1f2c1e9887a877f))) (q (q (w 0x25d418287890442 0xf0e0ce863912aa 0x21b442a8d4f1039 0xfdc1af85ec87ab) (w 0x8c0f7883b0ca2 0x3244b4826703ae 0x267445f819d07fa 0x422011c8b911ae)) (q (w 0x3264ea808d191a 0x16ea084c1810f19 0xc1461f8d230b62 0x19ec4aa89a511de) (w 0x34e41e186390c7e 0x4244db81651a6e 0x8040d489d5011a 0x1d62046c0490152))))) (q (q (q (q (w 0xb4c326889f05c2 0xc141a584550442 0x426024820111de 0xc6c2f3852b13b9) (w 0x19f4084c109062a 0x22e431f8955142e 0xf3469b8d390c72 0x12410081a90006)) (q (w 0xedc24a85ac82cb 0x1d8c3c68d5b0442 0x1e543cb87990f3e 0x6040b2808c8303) (w 0x23602480a90402 0x2341e881090191 0x255450b867d0d8a 0x34e431c88b90c7e))) (q (q (w 0x8040c083cd1a6e 0x1240d480030152 0x3262f180d2811b 0x29cc3aa40d39036) (w 0x2ab43d24109872e 0x1b1464d81658f32 0xbec1f583cf129e 0x12543ca879f076e)) (q (w 0x6063cb87990ec6 0x1e64646813f02c9 0x1e3c38b8d3c827f 0x1e3454c8a2309ea) (w 0xc5464d805d0f42 0x163457a8dbd0a56 0x1b3c3438763092a 0x292a0b2c6c913a2)))) (q (q (q (w 0x146c09d897f0436 0x2f9c1e783b703af 0x13dc3ce845d1a52 0x1d8c24a87950252) (w 0x27644a787970f32 0x1e2a094c7a10f4a 0x363c2d0878f0092 0x1e320f7c5e7062a)) (q (w 0x6045f383b703ae 0x14ac094853b0f3e 0x5943d2846d03de 0x1b14343894f13b2) (w 0x12543ca813f0d9e 0x4a63cb87990ec6 0x25fc02484690f1d 0x1e3209fc4950f4a))) (q (q (w 0x172402e844d1b0e 0x27fc25a82d30b02 0x1e5c3cc84950792 0x1d8c024878f065e) (w 0x298c5b2827880bb 0x1b3c363868712ea 0x323442d87a082cb 0x1e3c02e846302ca)) (q (w 0x4fc24a87950092 0xe5c00181290f4e 0x1d143cb87990ec6 0x1e8465585c480bb) (w 0x5944f28c8d0b02 0x5963c5832f05ae 0x1e3c646803d0f41 0x1e5424a805d02ca))))))) (q (q (q (q (q (q (w 0xc09487a7027e 0x1e5c3cc8763072e 0x160463a403d8e8a 0x4040a385c5035a) (w 0x4f43cf8be701fe 0x1b1c4a789d112ea 0x11ac01e86c50d92 0x1e543cd856508c6)) (q (w 0x4a43d3813f092a 0x1e643b183970006 0xf602e87450f2e 0x14ac1918a690f1d) (w 0xb020b2c5cf04f2 0x13c400481e701fa 0x114c16982870d5a 0x17142e3857d0842))) (q (q (w 0x106c0b28581085a 0x40407f81470296 0x253c4e88975194e 0x1b1c3cf879d0cd2) (w 0x169c36786c50d92 0x1e2c01e83c9027a 0x4a43d3813f00ba 0x1e643b18397092a)) (q (w 0x1e1c3ca87450f2e 0x2600185650f22 0x40a01ec11702e5 0x2f7a02ecc7d1412) (w 0xaf42ad40fd8a06 0x247c5af83828203 0xe446728cbf0a82 0x7d42ad88fb071a)))) (q (q (q (w 0x40e28182771362 0xc745d280cb0cfd 0xc740c189128197 0x4a61528c7c822f) (w 0x28ca09fc5490149 0x9c20a3c53d0736 0x89c3278663015a 0xc440d182fb062a)) (q (w 0x13450380b91812 0x101c22180650022 0x94c10d8239178a 0x1aa4343897304aa) (w 0x29c4b7809b07ea 0xe1402c83f9082a 0x234c0f38209040a 0x2a42818aa718b2))) (q (q (w 0xdfc2a580fd0032 0xe0428984230e0a 0x29436a854908ba 0x1b542a440ad8702) (w 0x181a07ec381014a 0x118407a859f039e 0x52e0c88393003a 0x2f840328a8b0016)) (q (w 0x18c0a541658a52 0x594118800b140e 0xb84560414b848e 0x1e9c06087a50f1a) (w 0x332a0b2c7450f32 0x640b2814b036e 0x52e02482470402 0xb140b9c02f08c1))))) (q (q (q (q (w 0x2bf412e8c85002e 0x52c054827703e2 0xc0248293067a 0xa1c38286d506f6) (w 0x14ac21185790892 0xdfc53f80ad01c2 0xe0405280fd153e 0x68c0c6805481c3)) (q (w 0x1d4c07d87ea80ab 0x52e089846081fb 0x1c1405680e1122d 0x149c1fc86f8815b) (w 0x1c1448b40e1897a 0x124c1db829e8303 0x167c5de88c11132 0x3842eb86c68307))) (q (q (w 0x22b42498157063a 0x269c303818310e6 0x2c5417f849d09b6 0xcc0058bda81c3) (w 0x4342308393005e 0xa4c0b880e10032 0xe041bf81810092 0x160453f8705153e)) (q (w 0x1b5405684230af2 0x2c2070cb810067 0x13bc5ed80a1042a 0x302400880db03ea) (w 0x2a7c00c828901c2 0x108c2bc844914fe 0x8ca058c033015a 0x26744b78c5f1692)))) (q (q (q (w 0x60670b85270d8a 0x26447258cd30189 0x60415481d517ea 0x36c23083851c6a) (w 0x302413d801111ea 0x29fc54f83810006 0x15e422485810e0a 0xcc36a80ad0846)) (q (w 0x30fa0c1c0b1162a 0x88a0d6c7a7088e 0x2a9c4fd8c6b0f72 0x108423086b1070a) (w 0x3fc07a8361019a 0x2416381a7180e 0x10a40018565031a 0x112453f8287153e))) (q (q (w 0x1a1c0ea81830066 0x267436786010c82 0x253c0d685d3062a 0x1b1c4ba80ad0d8a) (w 0x2c5438286d503d2 0x108c2bc85810162 0x59c0308192819b 0xabc345406182d6)) (q (w 0x27ec16980f5070a 0x241908c07151a 0x1840c68aa7019a 0x25d40d685d3062a) (w 0x1904300899d129e 0x7a436786c50d8e 0x29fc143800303aa 0x15e422485810e0a)))))) (q (q (q (q (q (w 0xcc36a80ad0846 0x60c60180b1162a 0x2a404d808c819b 0x3d46038c0d01ff) (w 0x18044a78321035a 0x12ec36786c50c82 0x59e00482d30b6e 0x113a07fc0ff0011)) (q (w 0x1dca0c9c933013a 0x2a407f820119a6 0xa240c98016834f 0x3fc0d388648327) (w 0x7658a801d02ce 0x205207fc33d0319 0x1e9c450887515b2 0x151c610416790ca))) (q (q (w 0x200c05a80b71cb2 0x279418a831d0322 0x1d2c1708812816b 0x56404d8862816f) (w 0x16c43d28873113e 0x2d40c641a7863a 0x16c42c283150276 0x2034409847d016e)) (q (w 0x69c401878d100a 0x59c1008003003a 0x136458a82b10152 0xdec06681930aca) (w 0x1c1453f82870702 0x108c2bc84490b02 0x2c401986d5015a 0x24b200ec1831806)))) (q (q (q (w 0x1d4c40282e10442 0x2c5410081670926 0x2d61e980c10562 0x24cc0ff8031002d) (w 0x37dc05a80a90512 0x2c40c18c03003a 0x1c1436a837b0aca 0x13640568a7f050e)) (q (w 0xbd40c0401d8066 0x38d4024890f020a 0x1b5401980ad0e0a 0x302406d8461070a) (w 0x108c53f801d0092 0x8dc5f84031953e 0x44018801904e6 0x108c00e80491812))) (q (q (w 0x265200ec033015a 0x45459040318092 0x237c070867d0eaa 0x207c18e8303132a) (w 0x201c44081570062 0x743cc888310ce 0x1b543828a7f050e 0xa4c3828994803b)) (q (w 0x8ca018ca7f003a 0x317c4b7825b0206 0x31419789908163 0xc545ab832d04e6) (w 0x8a41498e4b0162 0xdec1448e17123e 0xa4c01980ad0e0a 0xc436a8a7f003a))))) (q (q (q (q (w 0x2c5404583968163 0x81447d408b8346 0x2a341c28181154a 0x2c400c8e350116) (w 0xcc00e82930062 0x1b5453f8705015a 0x6aa018c1dd003b 0x7d45ef8211137a)) (q (w 0x140c24f84ee8067 0xc340c080ad8a82 0xe141b2838d0706 0xa4c045801d151a) (w 0x304c1c140b18062 0x1fd205ac01d061a 0x1e2c3f987eb111e 0x33623685a10fd2))) (q (q (w 0x227c07d83b702c5 0x1fe43d2886310e6 0x16843a440cd819a 0x2a443fa40e18ebe) (w 0x16843f487f30fd6 0xcdc196411588da 0x21cc24a87830307 0x38406680a9022a)) (q (w 0x64e1498a8d070a 0x64c5c880ad0705 0xc4045801d016a 0xd9405940318162) (w 0x74018837706d2 0x2c2c14b82930226 0xc401980188063 0x2f7c1088bf08063)))) (q (q (q (w 0xc458589948067 0x7ec27940318526 0x15fa018c0310722 0xc601880ad9712) (w 0x1e343d38bc30f1d 0x55c40140b18f2e 0xe5a059c79510aa 0xd0a05ac1a30316)) (q (w 0x62e436880501fa 0x64e0778c2b03b5 0x215442b80cb1005 0x226c56c880e8197) (w 0x7e427941a790de 0xc421284590532 0x1a416741ab815a 0x2c52034c10503f2))) (q (q (w 0x38406681a306b6 0x8dc01980a9132a 0x34dc1568d38819b 0x203c15d8c38835b) (w 0x244470b41cf9006 0x75e18086730c7e 0x68c0eb81cf100d 0x86c04480a10186)) (q (w 0x266422783b307c2 0xc54038839b11ca 0x140c10b82110bce 0x4dc066840b08ba) (w 0xa1c2818211042e 0xe14277858d184a 0x30944f1838309e6 0x13bc2798453042a))))))))) (q (q (q (q (q (q (q (q (w 0x44006801d0006 0x1a460480db01b2 0x6ac2bc80ad0062 0x1504281849e815b) (w 0x332061cb910706 0x641188385080e 0x82c10281f509da 0x163405680c3020a)) (q (w 0x446128579003a 0xc40d580691812 0xc600e81ab161a 0x27140a189c10ee5) (w 0x494494814f01fa 0x1a608488b31856 0x12a404283ed0a41 0x7440348bed13be))) (q (q (w 0x84410b821b09ea 0x1dd408f878480d3 0x215407e8d6e810b 0x220a056c9c50286) (w 0x279c69983cb191a 0x22e432e86c504aa 0x2b40ce86390c7a 0xd4044814f010a)) (q (w 0x116c2128459002e 0xa9459583090afe 0x1a41aa8315067e 0x644ea80090212) (w 0x16f44c084750152 0x84410b8c4f0436 0x1a601885c30b7e 0x2160d18c711629)))) (q (q (q (w 0x68c0428c7108f5 0x26744e88b50810b 0x2b664686c50d92 0x30cc042814f1862) (w 0x2046bb80a48187 0x22461580bd019b 0x9a44a58c3081b7 0xb208fc9fb1c9a)) (q (w 0x5144a580fd0926 0xb6200811f0cd6 0x9540ce848313cd 0x2a6437e89730c82) (w 0xb41d985210a56 0x53c06180c11862 0x1a40428c3301b6 0x11d410d82170422))) (q (q (w 0xc400c80a9189e 0xb62e185bf09ea 0x6740cf848301f9 0x14ac54c86fd0c82) (w 0x111a034c3b30a42 0x51455c80fd0926 0x30dc619840100d2 0x2b461b40698182)) (q (w 0x1a661880691866 0x1a40e082750109 0x2ba407940c38252 0x55c22840db9632) (w 0x24bc4038733063a 0x219c42b888310fa 0x3f60e381a30f32 0x226440a85311059))))) (q (q (q (q (w 0x2b47268c690926 0x203c08b8826823f 0x30c2092c8a710de 0x1e8208fc125023e) (w 0x47c3ca80c1015a 0x36c0e381c901fa 0x35ec09b81390346 0x170c018801d0186)) (q (w 0x32fc0448129184a 0x8441058217089e 0x13d42de85bf005a 0x23c72d402d8b86) (w 0x1482056c13d1862 0x2b207ec3ed07c2 0x2b208fc089017a 0x11d407e811f04ea))) (q (q (w 0x31ea056c5cb172a 0x83c12e411f841a 0x22408f80ad0412 0xefc16a8c36815b) (w 0x75407e8c0917d6 0x118c5ca844d00d2 0x172c49a8c311866 0x9d4106833d038a)) (q (w 0x3094056800304e6 0x1fc2034c0310252 0x190409788d109ba 0x1b3c09e824b186e) (w 0x100461b41ab897e 0x30c461981ab0393 0x24d423180c3010a 0x109444341ab8b96)))) (q (q (q (w 0x12f426e89a0839f 0x27c0c889d5077e 0x73c00b80f102d6 0x72409f837d01fa) (w 0x21419e8c311866 0x47c17b82f30186 0x313c11681ab0b82 0x4a461280ad00d2)) (q (w 0x170c018801d0006 0x39641ef80c080d3 0x30c46198c2f186e 0xb4c10682f3010a) (w 0x5ea056cc4f0436 0x12ec36789730082 0x106042835503a2 0x1b3c01a89731419))) (q (q (w 0x12ec1308205041e 0x6444ea8041016a 0xc24563830b01e2 0x114c2bf8ac9052e) (w 0x172c231844d08aa 0xde407e8c33015a 0x313c23a813f0436 0x64018801d0006)) (q (w 0x3232020c0690152 0x1a66188c4b133e 0x102056c09b1861 0xb60188917005a) (w 0x5c020c2df0b35 0x2d61528b2b149e 0x24a44ba85cf088d 0x30ac0bd88b30cb6)))))) (q (q (q (q (q (w 0x275400481d10176 0x281c50480550322 0x8c419e80fd0a56 0xc23a813f00e2) (w 0x6407880490152 0x740168c03016a 0x220a05acc4f0436 0x25d436285cf06ae)) (q (w 0x672061c6391172 0x276a08fcd391246 0xb34167848905da 0x5c21581f10222) (w 0x23b4290822d0766 0x30c4d2852b0a46 0x128a0d5c1290c72 0xc8408f81cf81ea))) (q (q (w 0x300c01880090356 0x6ae05a8129005a 0x6aa0b5ca0702d5 0x3340c841ab93aa) (w 0x6aa066c0ff03aa 0xc07880cd00aa 0xcf4601816b003a 0xb402480b50252)) (q (w 0xb601680b5127e 0x640948d2d0811 0x47c46d85ee816b 0x2904044809f02e2) (w 0x313c11680171c4a 0x33402a89d50012 0x10240b58049067a 0xc02980310252)))) (q (q (q (w 0x116c05a80f1089a 0x16042bc8425003a 0xa4c48b4129805a 0x25cc0bd416b8462) (w 0x74429380bb0d9e 0x5c4066805513aa 0x28242048049067a 0x3f40b582a5140e)) (q (w 0x11d409f821b1482 0x11342bd8031189e 0x7422d80b501e2 0x4a40548579084a) (w 0xb6001802d0b02 0x300c52780410591 0x2446e84bc8083 0x15fc5848d5513aa))) (q (q (w 0xd461880f508b6 0x2c5405181d507f2 0x30cc02583b1040e 0x2e54022838f0b96) (w 0x3c07881af0706 0x640188003001a 0x2f8411880410152 0xb40a3850d003a)) (q (w 0x26c0d884a4816b 0x270c34b874f03d6 0x2ee4b889610d3a 0x33621282970afd) (w 0x1b3c01a897311f9 0x22c0f480a31856 0x113422d8c330096 0xe0c5508045071e))))) (q (q (q (q (w 0x33405d800f016a 0x2f84118821b0082 0x640a38031003a 0x6b2007c02d0152) (w 0x3bc0048035936e 0x1545e08c2f1856 0x11640d7804b067a 0x30242cd841b089a)) (q (w 0x2a401880030812 0x51c0098383140e 0x7400880f1005a 0x3c117821b0032) (w 0x30ac01a80ee8083 0x106c22684590096 0x1165ca8adc806b 0x64400480351542))) (q (q (w 0x124100833d00aa 0x86c11780630082 0x3c450380a90006 0xe0c28780190022) (w 0x51c00e800f0026 0x12c0c94035805a 0xa1c20d844d08b2 0x240228c551542)) (q (w 0xcf402a819113aa 0x2a40018049153a 0x6400880f1140e 0x7400983830a1e) (w 0x1941d9802d028e 0x10600780350a52 0x2ae2031c031122d 0x3fc07780091a6e)))) (q (q (q (w 0x38340ea83131862 0x5241fc8063035e 0x11640258c2b0382 0x2a4001841b089a) (w 0x6400880f1140e 0x7400983830a1e 0x14a41d9802d028e 0x3c0188041006a)) (q (w 0x11841068924806b 0xd45508b950b96 0xe0c28780410226 0x3c00580130022) (w 0x51c018801d0032 0x236c08f400b805a 0x275400484bd001f 0x22400684e90312))) (q (q (w 0x974050808303aa 0xfe46548c33045a 0x21419e8c5b040e 0x5740d785cb130e) (w 0xe0c2cd850f0756 0xc400e8c250812 0x51c005805d04ee 0x3c0044013805a)) (q (w 0x7040b88bc103d2 0x5c175809f01e2 0x74001829d190a 0xcf457e8c030062) (w 0x974044805d0092 0x2c13b801303e2 0x2062007c02d028e 0x1e4c41c8853022e))))))) (q (q (q (q (q (q (w 0x2240078801106a 0x4c02481f104ba 0xb4005827700ba 0x3e11e8ccc8017) (w 0x3862009c20515c1 0x116c0098c57042a 0x37a007c00f1542 0x99c6f1402d8166)) (q (w 0x131c016809b024a 0x97c45f863d13a2 0x8042e5808509ea 0x115422d80a91542) (w 0xb3c0de80f5021a 0x2c00780491696 0x235c48c402d803a 0x241433e89a70c0e))) (q (q (w 0x136a01ac12504ce 0x2c5412f80350136 0x6f405481710402 0xb4c17582ed19e6) (w 0xef442f40358092 0x215c42e886516e6 0x26c23e882f10b2 0x258c03e81d48083)) (q (w 0x4ec5d2818d0322 0x18fc33e819d087a 0x176129865f11ae 0x152032c12510f9) (w 0x17202ac1a300c2 0x104046806504ce 0xc19e805504be 0x12405482010032)))) (q (q (q (w 0x7c400c80f1050a 0x3c60181e703ee 0xb202ec01d0016 0x2a8416285cb0422) (w 0x7422a845b0afe 0xd4167402d80ba 0x3c02e802d0026 0x3e0058031003a)) (q (w 0x2092016c3b70535 0x1e7c436880d022e 0x257c08b8962806b 0x25844ae89590d2e) (w 0x31a202ec089013a 0x1ac1e340618926 0x1b141d683fe80d7 0x18e445c80c312ea))) (q (q (w 0x3400880a08107 0x3c406c8ae8801b 0x28e0568c468023 0x2b60be817703b1) (w 0x24d205ac00f00c5 0x2d605a8211041a 0x36c0be8177061d 0x290466281370aea)) (q (w 0x7423c82f708c2 0xa401789170216 0x2d412e8cbf0142 0xa600c800f0062) (w 0x27c34e85a712e1 0xbe13a825d197e 0x3c01880290032 0xa0c6664029819a))))) (q (q (q (q (w 0x3ac1418c56813f 0xedc2498069186e 0x1fac3fd809b0362 0x30c412589170f16) (w 0x27c61b4069991e 0x26c07d83b7028a 0x169c3ce886b08ee 0x92c6188c8f00d2)) (q (w 0x33401780a9122e 0xc4005800f0052 0x21ac0b788988053 0x1fac0b787fa805f) (w 0x396c623802f0b4e 0xa4647802f9862 0x30cc007800b0062 0x2e32014c00f0062))) (q (q (w 0x1b1c4ba8c4900c2 0x10042c08463097e 0x323c61b8c891302 0x81c62b89171862) (w 0x2e2a034c20b040a 0x814103835b185a 0x1a462381b70346 0x2c01880291866)) (q (w 0x24d40424029801e 0x1a61058205040e 0x9740998cc500b9 0x6402382f708f2) (w 0x31c404281c50352 0x1b941cb405d8346 0x83449a81c1162a 0x176034805d0422)))) (q (q (q (w 0x31a4249828f1919 0x30dc6248c31191e 0xba02ecc3300ba 0x30cc6478ccd0506) (w 0x10242c0859b00ba 0x74005800f0052 0xc4338800b8062 0xa60ab89da801f)) (q (w 0xbfc110809b0342 0x3d430384db134e 0xc541058215059e 0xbe05485e70ab6) (w 0x269c17f802d07a9 0x704615860709b6 0x106c22684590096 0x176c02985790706))) (q (q (w 0x1240548019062a 0xc40de802f0a82 0xb60058003003a 0x12e1c18ca91c8d) (w 0xc6158bc10119 0x213a029c0190092 0x14c025883f0b3e 0x440178541005a)) (q (w 0xc0de80190152 0x3c0058031003a 0xc5449d82fe805b 0x44100808d198e) (w 0x2a40e081d51856 0x9dc14180f5021a 0xc400e80030026 0xb413080490016)))))) (q (q (q (q (q (w 0x295402d400f801e 0x74001800f0b1a 0x55c433400f8016 0x26c4fa8c11162a) (w 0x269c17f82670442 0x804268860709b6 0x2d144ed402d8092 0x70424e860705fe)) (q (w 0x6f4648827504c2 0xb6024802d0152 0x26c0c8813b1251 0xbfc13380cf0442) (w 0x134430384db134e 0xbe0248201062a 0x331c24e80cf0c0d 0x2a40de827503aa))) (q (q (w 0x1542a283ed005e 0xc01683150bce 0x300c007800b0062 0x744a980110092) (w 0x4622685b8801f 0x3e005800f05ca 0xd52016c2a11055 0x19c2017c5e7144a)) (q (w 0x3e0058031001e 0x2aca029c1471879 0x1b3c07a8e250c82 0x12dc25f8a7b0152) (w 0x167c20081571182 0x181c26d82ff177a 0x5c458a84d1093a 0x3d41cc40558092)))) (q (q (q (w 0x29ec02ec0890136 0x2b7a042c40105c6 0x343a046cdeb0c6e 0x1b142a98bcf05ce) (w 0x18f445c89d10cfa 0x73c488409f8802 0x234054809f1196 0x55c1ca808508ce)) (q (w 0x20ac452875f0706 0x225c426888d10e6 0x1efc3d288631026 0x5c458a8055109e) (w 0x14c052852b12a6 0x5cc71240538092 0x31bc088847f0aea 0x1c41e0801712a6))) (q (q (w 0xde429f85e10a42 0x18c601805306fa 0x3c018801d0006 0x4403b401d8016) (w 0x2c007801d05ca 0x163415982e4801f 0xc40a9400b8016 0x18a008c00b001e)) (q (w 0x15d438e800b8016 0x46007845b0022 0x150465483a50829 0x761b2855b0ac2) (w 0x440078a5d0015 0x96c1208a6c8017 0x25bc62f8493076e 0x26441198e171c96))))) (q (q (q (q (w 0x11342398b28801f 0x18e450b8cec8023 0x201c43d82ab0442 0x22fa018c86710ae) (w 0x1e543f4875101f6 0x156084800880a7 0x1e5443280cb1035 0x200c348881a80c7)) (q (w 0x317c1db851680e3 0x265203bce1712de 0x1943d04085801e 0x396c24982d8813f) (w 0x311c63481571892 0x2960e08c330256 0x207c05ac1970ea9 0x2cf41f940bb8fda))) (q (q (w 0x243403840c38a2e 0x323436286c713b2 0x1c6402880d0926 0x33b407d87030dd1) (w 0x1fec40a88a10ec2 0x32e3c4886510ea 0x317c2d085bb19d9 0x234431c8a171c2e)) (q (w 0x33635380a90136 0x1fac3f081590fe5 0x33e054809b019a 0x14ac03b40d992fe) (w 0xc5431c85e7142e 0x55c07d839f1192 0x36e70b88130ff2 0x1e5c3c6839d1a51)))) (q (q (q (w 0x132c3d240df8f2a 0xc7412d86210f42 0x1e343c787451a52 0x1e5c3cc87a70182) (w 0x1c2075c4850f2a 0x99c03184011206 0xd6020803500ca 0x7c471186751041)) (q (w 0x245a020c00b06d6 0xc12c851f15ea 0x2c4c00580410992 0x41c098406384ea) (w 0x81c69e891680cb 0x2c26480630416 0x18e13a8b130082 0x22e436283471861))) (q (q (w 0xd040d48a45023e 0x6643d4407193aa 0x3ec3f140ef8456 0x92c08b843501e3) (w 0x7246208c4918d2 0x4ca07ec4851862 0x11c0e38beb0056 0x3bc19e8c3301fa)) (q (w 0x104264800300e2 0x2c1b581f3002e 0xae03182751626 0x12d421a831d01e1) (w 0x31246348c410496 0x160404080bd07f2 0x118c48b8c89172a 0x260448b407186d6)))))))) (q (q (q (q (q (w 0x1942428c3300e2 0x1c610482070016 0x74405ec935122d 0x81c104807107ce) (w 0x224227824f04ba 0x5c02084c90056 0x2c4c005836b03e6 0x4ca015c06304ea)) (q (w 0xac61b4063838e 0x2c4c00580410992 0x2a5c48b402b84ea 0x132401582a30096) (w 0x2c4c005836b0082 0x2c4c020813d04ea 0x29545cc402b84ea 0x1062c68af5152e))) (q (q (w 0x12e00584c9188d 0x2c1b580030081 0x1324038c9170083 0x2f62078c00b01df) (w 0x310409d868717f2 0x103408b82d90d9e 0x30cc137808f0926 0x30c46348c371cb6)) (q (w 0x13240788c2f1892 0xac02581c50016 0x26241068b4a8097 0x14c440340fd83e2) (w 0x207c43c873310fa 0x7143cc886710ae 0x226402088c081ff 0x2c2648d2f0da6)))) (q (q (q (w 0x10426d410982ae 0x13245e1810910ca 0x1262084c26f0016 0xbb41d382cb0422) (w 0xbfa085c1f106d6 0x13244ed8a0f0212 0x132426881c50016 0x1274303818f0016)) (q (w 0x254c07e80ff0216 0xac00584c90096 0x321428f8de88057 0x9dc1b581f117a6) (w 0x2c264802b122e 0x10408084408097 0x9dc005836b0a1a 0x2a015c02b0096))) (q (q (w 0x15cc37b404b81ae 0x8545a582cb067a 0x1b40cc40fd8416 0xd0419e851f1496) (w 0xc07e8c670ab6 0x45c35a406d8016 0xa453e40fd98c2 0x136c303809b01fa)) (q (w 0x147c684817102ca 0x1324633855b0a56 0x12fa014c201090a 0x22e404d86c501fa) (w 0x3fe45f84db0c0e 0x73407a817105fe 0x85428782cf1696 0x80403680290416))))) (w 0x2c264836b0096 0xac00c84850152 0x53 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1990877),(3,297137347494770285183347638311),(4,133601133002782),(5,1990882),(6,9866182799),(7,5111781310923889788992383095685217),(8,9298276039462428754073),(9,12282372246),(10,1982578),(12,1425561),(13,1121499123834839191),(14,9335137996364806938800),(15,435611610307806968107820274095735599087648),(16,1080966727188471920),(17,309065215357443746273600396914905932544750851425681418),(18,71946493676246668789299004826024402958),(20,74962367019223547372765264),(21,133606434930863),(22,136352327729185),(23,911200341589567198147782778960),(24,8633913949909273665568),(25,127008761045162),(26,23021360655213298490080561797456388367159237279775),(27,846779546229506194),(29,1121523864255873208),(30,5760432126540293277546574053056535),(31,1121528813870317752),(32,139104933011691),(34,1121523864255873207),(36,1581239),(39,2810220605137089961036304871044948184942739535),(40,1605799311266002683757540822708370737977344028),(41,86445059110980106244710432),(42,133601133002785),(43,1072111387911702669827462397966),(44,132506654998704),(45,76473745663681218024734920),(46,824202164598661135),(47,100611824025647),(48,1035927978242744413),(49,7969700589106529181832),(50,6789108968389117878408),(51,1121529362283692178),(52,16711475233),(53,15705137295),(54,73451135930683728600686768),(56,1139544312159977654),(57,1134992873239355453),(58,10551974491763392094230),(59,13356559730728378400866),(60,136351925583930),(65,710653753731935060901342183456),(66,623996742056138890257859264610),(67,3579078221848289452046),(69,102814538539041),(70,18777536180887004683810397234389057567),(75,1058467422225785007),(79,76171292834310937016926222),(81,126456051392527),(82,5111736728760058133310561321353263),(84,1425454),(86,601697498894816625139333111942),(88,623979815101798849317039243294),(89,12482887707),(90,45942723212982276443070478),(91,9150422813657874776121),(93,58035154640944953802612750),(94,1044961569736671385),(95,51683349887643250088689678),(96,16912195614),(97,32644945174223510810738702),(98,136351656935452),(99,5131915129334377353029298560565280),(100,38883813485619302468985295883680866318),(101,41875428411640810834671752586276896799),(102,337598991677426513592342029043951187976223),(103,22655884819017547770662637504482401787274464591903),(104,12359755408787904864270),(105,4746559263381262508412808141725710),(106,127242468005662085500534803),(107,1117026314023100598),(108,2765610939821477999348466492246386936923152416),(109,2821381866606490865750321845644109033028968473),(110,116010826260627),(111,109416752833177538234015774),(112,136351656902680),(113,12987588791863825932342),(115,104581381609606656260014171),(116,10551947467966604615705),(117,76171292793778540370919454),(119,1139544312159953078),(120,139104530292918),(126,41875712506491357463644437231339560974),(127,23021416411159018483913138732649720757194978484246),(129,8966203115991402561711),(130,15503999161),(135,1080964526017429616),(138,594281947732589819474500386841),(139,601676641603635984366515249166),(141,1072082975572320985181528924174),(145,1012654900665982928595003195398),(147,1089973376687415471),(150,76171181937625324805423134),(151,34155733468823776454246414),(158,15772074014),(162,279803768244540444497489870862),(165,65289742783513725425041542),(167,2776769478865242419447889472990606012895723534),(173,96723215973969593341706272),(175,12765709902292852555850),(176,8855279414832968810608),(177,23879015370789649801011222),(178,76171477058535298767003678),(179,5111746632278232422880332944367648),(180,1414228693312036890),(184,16644882528),(186,127558852591793),(188,12322933991431280402446),(191,62871116281940435107168392),(192,5030631863653346994569982744510496),(193,76473524082046261934661766),(194,109417084915129649931599914),(195,8855491083464960901199),(197,38883691855551185294784610016933699598),(199,16107307089),(202,309519165923793816569373777949),(203,2398324453952106733582),(210,827016490425324027076103684110),(211,326709955935788104175976265862590593499167),(212,12886179873),(215,136905372483777),(217,2398328957001978265617),(220,136904701427887),(222,1053944579668443311),(224,10201727009),(225,10551893412126692392977),(226,12886081569),(241,41210936227048216550348426738795806734),(242,1819509228529090594),(244,106394770402076797124223008),(246,61146921975063847792725458119500890146),(249,11745239175),(254,856709517258293228830286331933),(256,105565397712943),(270,2914887322415409610766),(271,57491443542417847953778846112267059206),(274,569507429509022450074656170006),(275,10994736881380184383498),(281,136355549462640),(282,455617249380524399311005671438),(285,1121499123901980838),(286,136905372393649),(287,132506654728327),(290,1059696320886729280101571313679),(293,126456052252696),(294,34155069282441135797829663),(299,41875610968181315392596215903927091214),(301,571966081251154743316013768764),(303,76171182126824887666606110),(317,1116998272919207993),(318,1139547611097522392),(326,1139547610426065079),(328,7084342435913606955041),(334,1121528811387019440),(346,100059920646177),(347,130868618297737561342558240),(348,279807093712985189348247199776),(353,1135044007845879987),(365,16711999671),(367,136901748514951),(371,12986944727088460570656),(372,9187573055923462496433),(382,36271648864110447996272674),(383,16644882462),(399,123314123386405014953541657),(402,1139547611231740102),(403,517249969260297448407461202620828797698114),(404,136904701583535),(405,1089998115900424375),(406,73449401725068867697614982),(418,708174244735713846544371671072),(420,136351656837136),(424,1121530462197973175),(425,475423986966447242110038179871),(435,1040428282691068039),(441,940939013525403965817992208413),(442,14794739153262386675778),(453,1468229558448218118),(459,85772108308513),(464,1121528814205984944),(465,873799495061995695),(467,1121502972125511855),(468,128108541304966),(469,132505715417264),(471,8762624943101504550179002905280590),(477,12953264273),(482,1121528814205984976),(487,8855491099958440099870),(491,1116976276981882958),(492,264946674421302465400494309390),(493,23878683261842879380979743),(501,12765583798203610259485),(504,9335174031211085971634),(510,1080966172666748955),(524,14295900304),(536,199027308986435),(539,279807093454649707523289243680),(540,139104396075216),(544,76171514199765411928932528),(546,12322780866295170981919),(578,12886147105),(598,16913244316),(602,37783211944481459865616416),(603,36574175444396339576037408),(608,869298093920813089),(610,194620672491619),(614,16242229475),(615,16242262243),(616,136355549855856),(621,16644882510),(627,136905372598417),(637,37783211944482009621430304),(638,1621361843598311496),(659,106394622792095407274688544),(666,114857251103395480815124540),(667,307042076882487431396084695084),(680,16242229326),(683,96768768532615),(707,708177870553815886262413033503),(709,13724936103172250435636),(732,1139547609419432119),(753,864776896872423488),(756,14351864145614343323654),(762,14942159955973048975366),(763,15089733908562725388294),(764,1842027226665943074),(765,3449143),(768,3547451),(771,136354878406714),(773,32342344752912628957028366),(776,279806791223248854758038175773),(779,3350797),(780,3481873),(781,1117012018358452376),(782,3547409),(794,3547421),(795,3023135),(799,3514655),(800,3547423),(802,14499591248083033849922),(803,3187043),(804,3187015),(807,3186987),(814,3481903),(819,1292586425543950368),(821,136902150955153),(822,1134960438653182030),(826,124806851911818),(827,307039355139028688265558638620),(828,3350845),(829,15705358563),(835,3547457),(839,14942313105852063088706),(841,124804368777350),(846,1035908187906162790),(850,3481935),(851,136349642842136),(860,136901547057303),(870,16644980966),(873,3579064710499651502097),(887,136349106462736),(888,1121502420624670753),(891,1139544862318485724),(893,127005942538390),(895,3416435),(901,1053945679448522926),(906,131947905556510),(931,132506722107577),(946,16644980814),(947,132506990731457),(960,279803768576604378913216659487),(1000,106114617442457),(1001,131956831314032),(1069,136905372663991),(1092,106114617417881),(1114,12322934001327489499206),(1115,121510599205058),(1116,3383583),(1117,2629919),(1119,10552375305533225426966),(1124,10551947470165694996502),(1126,136904701575321),(1127,1292568830941724704),(1131,3383599),(1132,12986944725439260139551),(1135,3383611),(1140,12282380438),(1143,1059731987518848873676346228762),(1144,119311240405195),(1147,1058448728514674830),(1149,1135039612953878704),(1151,828762948495417479),(1152,8855491099955487432747),(1154,11806425149669892284448),(1155,1080949679992873053),(1158,109412398870107956041179215),(1160,10551947470165694996494),(1162,16643940382),(1163,16644882614),(1164,11142315338119512449038),(1168,129207850967130),(1177,1044962122311065775),(1178,136904768422041),(1180,1139543212648317130),(1181,19647258394216945615552526),(1182,851266649557827642),(1184,1715924790516776992),(1185,3514721),(1187,136349643333656),(1188,34155991763778151293124625),(1191,3383643),(1192,2892123),(1193,1499289),(1204,34154552733070276633559054),(1206,127008761110705),(1207,16644489294),(1209,3547439),(1210,3416445),(1212,126454038683672),(1214,14315123807345938333762),(1215,16644489246),(1217,103366643826827),(1223,136355683762240),(1224,136352328237120),(1226,16644489312),(1230,3383631),(1234,3416411),(1236,1139547611231748312),(1237,2744607),(1238,24181431293125797785845774),(1239,1139543210634641553),(1240,132506654916783),(1241,1044962120432017583),(1244,1085463728604979342),(1247,19647110820264355939139598),(1248,34155991763780352463994912),(1256,3481969),(1258,16912711773),(1260,3383659),(1261,16644882522),(1273,55616491363022193669849224),(1278,91282459710525253729247246),(1280,1139516821147566234),(1281,12322861933837510909966),(1282,29319808829438023770046493),(1291,3416427),(1293,96218408689806),(1297,1139544860908855483),(1304,37783101309046414865981457),(1305,16175169744),(1306,124826203070194478018682959),(1312,16712106200),(1315,12953551008),(1316,1094477526070509718),(1318,29319845722916825407553568),(1320,133603213631638),(1325,1040432681274704047),(1328,2028466290842674116885172300431366),(1334,13356005721448725102666),(1335,1121528813870252208),(1341,29319698112917294823981078),(1342,29319698112917294823981070),(1346,8634116660276386717862),(1353,136901480038550),(1354,102815746965565),(1355,16712098005),(1356,13577312604388730871887),(1357,1121530463808970968),(1358,8966176068551893532811),(1365,1116978479696125980),(1388,18943669410329915909079727572120764447),(1390,136904768684215),(1391,111225344855148633803726895),(1394,136904701657304),(1395,127008761127095),(1404,129758143275051),(1405,136905372827856),(1411,3579082724901046706193),(1415,10551893412126692425745),(1416,96718234826095207838384153),(1432,15200626076827052007456),(1438,2974031),(1440,101167352135857),(1441,7708226831593123118503808989888592),(1445,1094477526137757862),(1449,1139544860908806301),(1450,76473745654662473696542925),(1453,463043377573595008880301309966),(1456,9335151511563212128460),(1459,34155991687204313848217632),(1462,1135044011537268920),(1475,1878069771875745884),(1479,1139516820409286813),(1482,136903761952962),(1488,127558852591799),(1495,136904701575351),(1496,7084207325725359611937),(1500,57128644878783260614418486),(1505,309514329630138468605683433504),(1511,11806208973589042167833),(1512,122105197422654854925770786),(1521,29319698112943136232964110),(1528,127005405601962),(1531,10551947455322220896270),(1534,101716570980494),(1535,544757697290689817830759743628),(1542,1040432681274695830),(1546,1089998118584795319),(1547,96218407903275),(1553,9298280541963685781730),(1555,1121528813870399654),(1557,9664061455),(1559,126456723587136),(1560,15436529742),(1561,15436529760),(1563,131956831862896),(1564,34155733468823776722681870),(1569,12987070831177165439005),(1571,15436529694),(1572,138553901629564),(1576,105557411618831),(1580,1094503917638443174),(1581,12416573610),(1583,136355146809450),(1584,1116976276981891161),(1588,15436529754),(1589,12322906976431257542726),(1590,12322906976431257542670),(1604,136905573728423),(1606,12987016787981905813536),(1608,128655344214191),(1610,1139516821147680944),(1611,12214755358),(1614,1135044011537260737),(1615,1139547607875936432),(1616,136905574121665),(1619,12765628834750780792858),(1620,1085484072456175761),(1624,138544975421470),(1629,128105386918038),(1631,96768768655499),(1634,972878685320454279),(1639,128658095595687),(1640,58639839069350577686372486),(1644,100059182391311),(1645,12987016787981637378080),(1648,1134986279256858705),(1654,13355924648408021327914),(1660,1094477526137757873),(1663,136902151209135),(1665,1012654900665982928595003260938),(1668,1094478076094898346),(1673,1053969871388590215),(1675,102816686727315),(1678,1040432681274720431),(1681,136905372786839),(1682,86441775126610894857117713),(1684,133606165790750),(1694,1139547611231748280),(1695,7181434955),(1698,139104932995265),(1704,15436529779),(1707,16644980918),(1712,100953939833753197487767566),(1721,11806425149670160719904),(1722,11806208974138932191257),(1725,106662896787594),(1726,136904701575361),(1727,52779712503823),(1736,601697498894834647785387901073),(1739,837770698042949747),(1742,1837524727892598790),(1756,9335174030111171993776),(1758,1139547611231649980),(1766,14020088509750865256508),(1770,1360184397399375886),(1771,122406174417886809864421391),(1778,1085494517279621265),(1787,1135043453593067613),(1791,9298023807094353002650),(1797,9298280541961001042065),(1802,9187527987483609186358),(1803,16644489306),(1809,100617059180686),(1815,76473450376141908490027165),(1828,279807093454708262015361998880),(1829,138555109589116),(1834,9298239962829606625341),(1837,126456052187152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1968144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15cc37b80ff0161 0x33e45a080f502e2 0x2a426482010026 0x8341308019090a) (w 0x13240018029122e 0x1492014c02b0016 0x2d6c478813b017e 0x30c429e80a50ab2)) (q (w 0x172c6158573172a 0x98410682830b8e 0x143400584c906d6 0x892025c041152e) (w 0xe942b8846101ea 0x14f45ca83831482 0x15842ad82d31952 0x311c617804b0882))) (q (q (w 0x2a400584c906d6 0x14340158019090a 0x12e0148041152e 0xa4025823d0539) (w 0x112014c00b06d6 0x1162868afb0a7a 0x24ec670831d016d 0x3d40b88165137e)) (q (w 0xa0c0098cf91856 0x12e00c8261041a 0x167c49081171131 0x26c07e84bb1bee) (w 0x22e436284db0c0e 0x5c40b280f5117e 0x82c10a8d09059e 0x147c025856100da)))) (q (q (q (w 0x6424284c90a56 0xac05482010872 0xdac01483f9008a 0x143448b40458016) (w 0x28cc022800b0992 0x245a025c02907f2 0x12c2b0820d0076 0xfe4519853d008a)) (q (w 0x2c264836b0052 0x30bc1338c368053 0x30dc0308e488077 0x1fec0cb8760808b) (w 0x18605a87ec8097 0x124c01286cf01c5 0xf6c3f587e50f56 0x12c030804509aa))) (q (q (w 0x12146238c2f0076 0x21f413380608077 0x30c2022c799103e 0x35fc3cc403b8076) (w 0x1c4051803a8097 0x64054800b0992 0x225a01dc0290056 0x2d9c4b484b709be)) (q (w 0x1b620082670136 0x178405b852b0119 0xb4c11a85730526 0x134413389db00da) (w 0x121400184db0136 0x2c26481710402 0x2a401d80290032 0x10417f80410056))))) (q (q (q (q (w 0x2a4a020c00b0992 0x2c456e829308aa 0x13d427b82670f4a 0x1e7409687150f42) (w 0x2902036c2010f32 0x1ae4165407186a2 0xbb403885731526 0x100426840718016)) (q (w 0x12140b880ff09b6 0x1bc292408d8402 0x15240468a9d045e 0x19d42be859b0702) (w 0x10403680f508b6 0xac0548019090a 0x1324014803b00e2 0x1be01d88e90016))) (q (q (w 0x1b3c25b8df70979 0x27c133840100ae 0x23426d80f50136 0x1c4037829302e2) (w 0xec100804100da 0x6405484850052 0xa600584c90056 0x159412f803502cd)) (q (w 0x5fc615402b8062 0x276406f80230112 0xc5419d834b0cfa 0x2d842f085e507ca) (w 0x12fa011c4d90056 0x26744a183f507ae 0x2e433e86850112 0xcec03e817d0696)))) (q (q (q (w 0xfe420c844b062a 0x23ec2b0801d0bca 0xe4400b804d0046 0x804278838508a6) (w 0xbb410a82130062 0xa540de80a905a6 0x292416785730aee 0xdac001801305a2)) (q (w 0x19ec0fc82b10986 0x254c242800b0052 0x1e840d3885e8047 0x1d4417088628077) (w 0xc5401d84370572 0xac2f085e50a56 0x2a42b980310402 0x85465f82cb1696))) (q (q (w 0x13c427a85030422 0x115422f8675175e 0x254c0fc84850046 0x130c00185650562) (w 0x2c014867b09b2 0x1fcc56c87e08047 0xae3f4878b0fd6 0x114c4d480350195)) (q (w 0x1594067850709e2 0x91c011867b09b2 0x130c24280290062 0xadc37440358016) (w 0x1e3406f822104ce 0x130c01a8d290f42 0x136401184850056 0x1594014800b0cf6)))))) (q (q (q (q (q (w 0x14c45d8b10806b 0x37a01dc85f0ea2 0x2c4433e83db13b2 0x9343a2404184ce) (w 0x26c0a740418082 0x1043d08901019e 0xd410382050412 0x130c01882470076)) (q (w 0x136401184850056 0x1594014800b0cf6 0x3ec1db8144806b 0x314401dc8270e9a) (w 0x1e3c40e881b104a 0x1594018802b006a 0xa433d84d90986 0xd624280230016))) (q (q (w 0x118c020c5070b95 0x10040ab8a7b1322 0x209c3a687fd01f6 0x1e3c40f87e3103a) (w 0x114c2e5404d890a 0x1b628380538372 0x26542d080db001d 0x286c393400f8d4e)) (q (w 0x55c61c86d30112 0x1fd43f0846d076e 0x1fb43f587f30e92 0x1214026800f0ff2) (w 0x25bc4bf81f51922 0xd40548c9100da 0xa433d84c30006 0xd22007c0230016)))) (q (q (q (w 0x224047825d04ea 0x317c20083d8806b 0x385c0ab89950466 0x25fc4b7803500f2) (w 0x32fc0328016806b 0x13613a8367008e 0x1b401a81c50352 0x3c00c8c9103ea)) (q (w 0x2c014867b06d6 0x134242400f8046 0xd60fa81c50352 0x1e3c40f80c91039) (w 0x26540f18e16809b 0x1184231806592de 0x5c10c842509ca 0xd40118367008e))) (q (q (w 0x2241b58cbf1af6 0xa433d81f504ba 0x74c4f9406f8016 0x15dc0be830e80e3) (w 0x3314230813702ee 0x10c038806508c6 0x1bc050800d0722 0x32fc12e8d7b0112)) (q (w 0xd40fa800f0046 0x2c1b580290cf6 0x4dc05681d280df 0x344c22f84530272) (w 0x844107827509e2 0x7d4007836b00de 0x1be00580290cf6 0x317c70b899d18d5))))) (q (q (q (q (w 0x178c0ad867d12de 0x61c42b40718302 0xe14042818300e2 0x98410884f11a26) (w 0x7d400780230986 0xdac014867b006a 0x1c60c7806f0016 0xc541a9808718c1)) (q (w 0xde00480371556 0x19401b8b530109 0x155c23085770ae2 0x224050800d0722) (w 0x63c0388cbf04ba 0x3c01184c30006 0xa433d803503ea 0xde037800b06d6))) (q (q (w 0x130c1b581830109 0x182c70b40798cf6 0x25bc042cc5f018a 0x2404fc995011b) (w 0xd9c12e808900f2 0x19ec0fa800f04ea 0x8c037800b0052 0x118c044806480df)) (q (w 0x1bc038803704ba 0x7d4011836b006a 0xd600580290cf6 0xde3c780d31039) (w 0x284031809f12fd 0x344c04484530d26 0xbe45fe8cbf09e2 0xd410682150426)))) (q (q (q (w 0xa433d81f50046 0x2cc403940358016 0x67412b88b91caa 0x27546ff80370276) (w 0x141c4d482d30012 0x2ff404482f7090a 0x15cc00781f500da 0x19ec0dc84531482)) (q (w 0xde00580350052 0x1a1c4ce83f5075d 0x96c49e40638cfa 0x207440d8825104e) (w 0xfbc1fc80630696 0xdc1968081062a 0xe1417d84c30006 0xdac1c6838305a6))) (q (q (w 0x22417b8485152e 0x16044d4854300d6 0x6e42298a410ae6 0x2ff41068cbf0142) (w 0x141c689800f00da 0xa433d81f5006a 0x2cf41fb40378016 0x215c43d8d3f19da)) (q (w 0x86c044803710ce 0x1b41c28c5b17fa 0x130c0fa80350372 0xd600580290cf6) (w 0x24140ad82d30081 0xfd423186a90d0e 0xde1338401025e 0x21bc1a289ab0349))))))) (q (q (q (q (q (q (w 0x1f8c068874c80c7 0x100401b83f50f1e 0xec412403780c6 0xee3c787e3103a) (w 0x1fbc6b080250d51 0x99c12687eb0f56 0xb5c19b80c6804b 0x1e2c004874504be)) (q (w 0x1004133802500c7 0x9624280450076 0xc5416082870e15 0x19f46768d750492) (w 0x18ec45c8a170bf6 0x3ec0cb82d70c72 0x226c3ad87f5068a 0xec01287a110de))) (q (q (w 0x19ec261803706ba 0x1214007800b0052 0xd400c80a9008a 0x99c0cb40258046) (w 0x1fa440d885f0ea2 0x6401180250f2a 0x612012c0350152 0xde6de83110436)) (q (w 0xc5419b866d0a69 0x66c3b9813b006e 0x22e44ec897501d2 0x3ec33e867f12de) (w 0x21543f487511622 0x100403140378f2a 0xc13380370136 0xde0258c51090a)))) (q (q (q (w 0xee3d0809b10bd 0x640548025006e 0x2c261800f006a 0x32a2007c0230052) (w 0x23ec2b08b530b22 0x30ac04d82830012 0x2a400c85030006 0x19ec1b5800f0206)) (q (w 0x1c2a012c0290016 0xcdc5a980358ae6 0x3041418050806f 0x240b6803711f6) (w 0x1e1c3cb87991a52 0x6424280030f22 0x19ec1b5800f0206 0x11617d80290016))) (q (q (w 0x1b3c343834f1321 0x12c0f480ba8097 0x13c4229803f04f6 0x98410682050506) (w 0x12e242850311f6 0x8340308d3d0119 0x12c01b850304c2 0x40c00180230032)) (q (w 0x2c33d836b001e 0xa5c0a540518052 0xc541a940618aee 0x7ec030870b011a) (w 0xe0c19284f10756 0x156c20c8541003a 0x121428180510ac2 0x8c00c804b006e))))) (q (q (q (q (w 0x19ec1b5800f0206 0x76001800b0052 0x179418a808506a5 0x26bc1c18a970b22) (w 0x13400e82831bca 0x94022804b006e 0x6424280230006 0x19ec1b5800f0206)) (q (w 0x25fa00ec0290016 0xba41d54025819a 0x2a5c1f8827d00b6 0x130c0188003004a) (w 0x64242801d0056 0xdac00781030152 0x2c33d84d90046 0x12a012c5650052))) (q (q (w 0x7401280eb0136 0x40c05480190046 0x2c33d836b001e 0x2a5c4b7401d8052) (w 0x1cbc14185611952 0x1d4407d82d70366 0x743ca87e91036 0x140c08180190152)) (q (w 0xa433d8023001e 0xd2007c00b06d6 0xe5a00eca23066a 0x25bc06781a3171e) (w 0x34fc06140238092 0x14ac04d802310f6 0x25fc024896f0152 0x16400c83f9003a)))) (q (q (q (w 0x23ec26c87670206 0x130c00185650cf6 0xdac0d782810092 0x6bc06b800f0016) (w 0x3c024800b06d6 0x96410580bc8047 0xcfc02484c90456 0xbc41aa800b1112)) (q (w 0x96007801904e6 0x4dc230842301e5 0x3400883910086 0x9746bd83090142) (w 0x333c5f8806d197e 0xdac19f80250cf6 0xd5400588890776 0x3c00c827305e2))) (q (q (w 0x19ec6678a84801b 0x3464a80ef0023 0x2c00c827305e2 0x3c2006c00f0092) (w 0xfd2012c00f0092 0x241c43186a50802 0x60407081150c7a 0xe140048995033a)) (q (w 0x22468984f1065a 0xd5412e82150276 0x13041398ccf061e 0xcd400e85730b1a) (w 0x1241b580031446 0x19ec0068023001e 0x4200ec00b004a 0x364018401184e6)))))) (q (q (q (q (q (w 0x36f452381a312de 0xa605480490aca 0x2a401880cd12dd 0x141c2c68ca0806f) (w 0x154004802b006e 0x4405480290672 0x9433d84d9003a 0x2c26180030aca)) (q (w 0xe006800f0092 0x12d43358c2b0315 0x8141aa8315067e 0x114c2c084f103ce) (w 0x35f417985c708c6 0x12406580370a0e 0x1c8a004c0a90062 0x1e343d3866b1462))) (q (q (w 0xf3c69487a112fe 0x159401580090f2a 0x12400680230986 0x44054867b09b2) (w 0x26001800f0016 0x34a43d0825b0f4d 0x463ca87970f32 0x444ca81b101c1)) (q (w 0x9fc3358359062a 0x240d181c100aa 0x3c024800d0046 0x26001800b0cf6) (w 0x141c17980350b8d 0x1ddc199899519fe 0x21ec43e8883032a 0x124261886710ae)))) (q (q (q (w 0x161c43a40118cf6 0xccc4ea84fb0106 0x2a43858069062a 0x1b42c0857309e2) (w 0xbcc2e3846308a6 0x4433d85071afa 0x3c01180030012 0x14b462f401d8016)) (q (w 0x276407380770466 0x149c70b86c5129e 0x28d470b402593aa 0x1b141198c5f1c96) (w 0x291c0e581e912de 0x7404580250666 0x3401184c30022 0xc005800f0092))) (q (q (w 0x68c5a140098012 0x250c3798711097a 0x30448686e713b2 0x34a438a87a10f4e) (w 0x243ca87970f32 0x8c00784c30cf6 0x4f2004c00b0006 0x46004800f0092)) (q (w 0x12400681b10495 0x2c00484c9001e 0xecc3c0401d8022 0x364418480a90a4a) (w 0x3224231844d0afa 0x17542c0852b1482 0xd5418a833f1b9a 0xbcc008827f0cd6))))) (q (q (q (q (w 0x30dc64686c712ea 0xc1b589171862 0x132400780490046 0x124c00e800b0012) (w 0x252402780a8804b 0x13743b487e108ce 0x5441c4838714c2 0x1fbc3f880871222)) (q (w 0x2c3c0bc8b070f56 0x9472d8d25011e 0x1b3c3628641133a 0x30dc1258401191a) (w 0x8c249801d1862 0xc0078049001a 0x4400580090992 0x460248c68801b))) (q (q (w 0x124008800d1891 0x242648003001e 0x242648c330016 0xe005800f0092) (w 0x29ba004c2770745 0x52005c3a107ca 0x3e2d2800d8006 0x4628687470b95)) (q (w 0x5d200ec123063d 0x316c68e40238422 0x7fc1068258804b 0x8ec4c740298456) (w 0x1240ff82930052 0x296a012c22b004a 0x31641088029842a 0x94093402b83fe)))) (q (q (q (w 0xbb44c740258056 0x1f1c015802514b6 0x133c60a40258092 0x25b42ab402b804a) (w 0xc241858cbb19a2 0x24cc0ff88190056 0x1243e38025099e 0xac5738d1c8057)) (q (w 0x1243e38025099e 0x943e384cf0066 0x25f2001c0030092 0x8a012c48f0922) (w 0xc411402388a6 0x1bc41cb402b8402 0x100c33381c28063 0xd62b284ce8067))) (q (q (w 0x327201bc5650999 0x159436640438aca 0x12e2b28550808b 0xcaa026c5650ec9) (w 0x15946ab404f8aca 0x1562b2812680a3 0x19a02dc56516d9 0x294400a40618aca)) (q (w 0x18e6118050802b 0x1fca032c47900a1 0x12ec362894f03fa 0x327a033c7e908c6) (w 0x86c00f87e30046 0x19c04b85250152 0x168c1e287f50fd2 0x25cc25687eb1aa2)))))))) (q (q (q (q (q (q (q (w 0x6ec25d86cf0d0e 0x1d241f483dd0fda 0x118c2468479172a 0x1443b487e7116e) (w 0x8e1948d50803f 0x2c3fa406980a2 0x1f8c5268d7304c2 0x1b3c3438315066a)) (q (w 0x14fc033406b8976 0x12546a8806b0bce 0x2a400f84630fd6 0x6ec3f38b9500d2) (w 0x1da423c87490fda 0x1e2c66c8bf6803f 0x1b3c32087eb0152 0x6ec00f87fb1886))) (q (q (w 0x118c23c87490fda 0x7e02880690ed2 0x19e3b484950fd5 0x1e2c0a0803d00e9) (w 0x1a1c32086350696 0x1d2403384bb0d9e 0x118c0df805108f2 0x7c3f087690636)) (q (w 0x2e54028403d8fda 0xdf430d40678fce 0x1ae6a28c2280d3 0x1fd43f586110fd1) (w 0x1f843f9803500d6 0x1da43f681bb003e 0x354401e87e300a2 0xc1c57c83ea807b)))) (q (q (q (w 0x1b3c3628601129e 0x281424a856d0976 0x118c29f87eb029a 0x1fb40dd801f0fc2) (w 0x1f9c0288b950ed2 0xdcc3f5403d807a 0x1b1c300894f12ea 0x1fec62186cf0d8a)) (q (w 0x1da423181bb007a 0x7e3f6801f0fc2 0x7e00f80650e91 0x1d243f681b10f15) (w 0x1ae0d187d0807b 0x6403582b50fc5 0x1734031403d807a 0x19da031c0350fea))) (q (q (w 0x24146b98243054e 0x2744367868715be 0x1fd2036ccdb0d92 0x29f41fc840116aa) (w 0x1fa43c58cd902ae 0x1fac028803d08c6 0x129c3e187ed0fc2 0x1be033801f0ff6)) (q (w 0x1b243f189d1005d 0x1fbc2008cdb00da 0x1fec17d803d0f56 0x1fd45a985c10fd2) (w 0xdf43f383811c5e 0x118c0b687ed0f86 0x7c253806f066e 0x7e02880670ff6))))) (q (q (q (q (w 0x25cc4ce89fd07e9 0x1c9c36786c50122 0xf141fc840f097e 0x2c29e87e904c2) (w 0x118c3fa8e1500c6 0x1f0c03387ed007a 0x35442d18051003e 0x99c02187e2805f)) (q (w 0x336427881e704a6 0x336c36789730f86 0x17342838453007a 0x1fb40288d51003e) (w 0x8c3f48463005e 0x7e032806700d2 0x4145f8822b0069 0x8040014023841a))) (q (q (w 0x81411d804e8007 0x169401e402f841a 0x205c54a8d72807b 0x86c11087ff1402) (w 0x674428813b0a3a 0x285c31f867d14da 0xd7c32d865f11ae 0xbb4426404386c6)) (q (w 0x1f9400a859d059e 0x13e0f380f5057e 0x205c0278a951275 0x874417404f9402) (w 0x1ffc129804f0276 0x10c128821b1232 0x1f942ce8014809f 0x3d415f84df000e)))) (q (q (q (w 0x1904379819f0a9e 0x14b453686e913b2 0x94c3ff804f10a2 0xd8c1af80431232) (w 0x1e1b8836d06de 0x561b0835f02bd 0x10e00685a31079 0x544228db910a1)) (q (w 0x15c4d2826104ce 0x167435486a3109a 0xd7c1ae84450136 0x205c3c881b7001a) (w 0x1f9402188370092 0x564178833001e 0x6dc1af835d02c5 0x1f9402488170f22))) (q (q (w 0x3d44178837001e 0x99c0034015802a 0x12440b8791036e 0x1e41b800f0fca) (w 0x14ac0f38dd50741 0x285c4228431184e 0x1a8c003884d12e6 0x111404d859d0d52)) (q (w 0x544208035105e 0x1e44006835f06ba 0x305c2aa40078086 0x267450b86f30a3a) (w 0x20bc45a84010d46 0x16744268c27108a 0x20dc1b1835f06ba 0xd449984f503fe)))))) (q (q (q (q (q (w 0x3c3f2800d0a26 0x5602180070f92 0x22442289b90e59 0x20bc1fb88b5011e) (w 0x20dc1af835d0d52 0x3c3f281ff0f22 0x13e02180070f92 0x22447b805504b9)) (q (w 0x10c0ff80151082 0x3c3f280070f92 0xbb46064015801a 0x213400a819f01ea) (w 0x1e440db800d0b3a 0x1f9441b8049102e 0x10c00387c9001e 0xaa003c04f0c82))) (q (q (w 0x3c00687e30b46 0x2540aa819c802b 0x1c07b8d028057 0x13e467819c8087) (w 0x5a010c021101d 0xb3a02ac22f03ee 0x345c1178055021e 0x15e105823a80ab)) (q (w 0x22404d8e230151 0xcdc03f8bfe80c7 0x16c5ca8471094e 0x345c34e820b0b96) (w 0x254c17682df0476 0x50c405877b107e 0x35443ce886b02ae 0x15202dc13b008a)))) (q (q (q (w 0x1fd202ac84705da 0x19600685a505be 0xc4c00d82ed0df5 0x12ec2318bae8037) (w 0x67448388b90d8a 0x15400d813b02c2 0x3c01d887d0fea 0x3e05487a100ca)) (q (w 0x6e42f8c6d1135 0xee0cd802b0085 0x17da02ac0070be9 0x1c1ba4065800e) (w 0x1a6003868e80cf 0x1912036c00712f9 0x1c2f4406f800e 0x1ce0038dd680e3))) (q (q (w 0xc9a03ac0070a6d 0x1c18f4077800e 0x96003802480f3 0xa003c0070039) (w 0x6d401940038092 0x12f42488078803b 0x1674006403391b2 0x1e7401787a480ff)) (q (w 0x342d1859d192e 0x2061a78002805f 0xb3c2d181f90f39 0x16e2041c00d08aa) (w 0xbb404185cb00ae 0x3464b800d122a 0x336c15382fc80af 0x19f4362834d069e))))) (q (q (q (q (w 0x2417689148107 0x382a004c793001a 0x25042e7408585da 0x167404287a48117) (w 0x2405482650e46 0x1e3c02b8793001a 0xe9c3d240098092 0x1e8413380a90b3a)) (q (w 0x34024878f0012 0x2a6a004c02f0f26 0x325a005c00b172a 0x19fa004c00d0012) (w 0xd3c2c0852b170e 0x1e74001800b0742 0x1e4c00685a3192e 0x1e9c3cc8cb1005e))) (q (q (w 0x2e169800900ae 0x325c34380810f39 0x1e8464686cf0b46 0x243ca82d30016) (w 0x15c658859d0f4a 0x260a005c00d0f32 0x80c00b83150586 0x1a1c68b823b069a)) (q (w 0x12f45e186cf0f1a 0x1e9400487970f26 0x15c65887a70b3a 0x1e74001800b0f32) (w 0xe0068c970b46 0xc1fc8a6f0e29 0x16743d285a30f3a 0xe0068799005e)))) (q (q (q (w 0x296c106821100a5 0x169402687e905da 0x792004c00d0096 0x1ec442c8319062e) (w 0x200c2d287e900be 0x215c00480a9001a 0x1fa40fc804a8017 0x29bc42f40178b4a)) (q (w 0x5a2017c26104ce 0x5c33e82d111be 0xcc1fc802f069a 0x1cc00588ef1286) (w 0x216407a80f70086 0x17c026804b0f62 0x200c05985a50fd2 0x3442a80190ea2))) (q (q (w 0x2a4001809310ae 0xa34432400b8012 0x66c31f8245063a 0x17c026804b0016) (w 0x200c05985a50fd2 0x24054800d0006 0xfe4019400b90ae 0x2164131802f0bf2)) (q (w 0xb4c6cb40178f62 0x5c129834f03ce 0x197433e86c5179e 0x2c488863d1172) (w 0x169402687e900be 0xc00688030096 0x1d44054885710aa 0x8ea004c0090032))))))) (q (q (q (q (q (q (w 0x12c00482ed03f2 0x26006804d001a 0x3400485a50fd1 0x2e0a880708013) (w 0x11400bc28300b1 0x1f4a017c00d09ce 0x342ce88a505b6 0x1bbc16d8736808b)) (q (w 0x342d18045005e 0x29bc6918012805f 0x67404c821e8027 0x4c00b873e808b) (w 0x367200bc00d0b3a 0x67c0d280f90086 0xff40108063001e 0x2401585a302ae))) (q (q (w 0x167445287bb0006 0xfe4017404b801a 0x18c007801a805f 0xc0ab83fd0042) (w 0x7fc50d400f8012 0x6e044809b0152 0x1cec3e9800f14fa 0x16740048003114a)) (q (w 0x12fc362899d001a 0xe142818ba0801f 0xc004806307ea 0x14e16d86ee809b) (w 0x342d1805b009a 0x29f402e819a809b 0x24001804d00af 0x1b144ce86cf0c82)))) (q (q (q (w 0x3e017800f097e 0x1bec0fc821509e1 0x67c1fa80f5070a 0x1904362899d0802) (w 0xc0048cdb0d9e 0x14c00480030036 0x16c02b401b801a 0x100436786410036)) (q (w 0x24001800f19b6 0x2ba007c00d0b46 0x8200dc34f0232 0x99413780a91362) (w 0x741fa83850036 0x120c343861d133a 0x55c02d86cf0d8a 0x23c36984bf17c6))) (q (q (w 0x24001800f0806 0x12400a800d0b46 0x32fc11f80a0801f 0x2a401081ff04ba) (w 0x2444130826500b6 0x168c320811b161e 0x29c0248015001a 0x6e0018009011e)) (q (w 0x2bc055826b00f5 0xe2c31e80390c32 0x120c30b8649161e 0x12f401983b900da) (w 0x1b3c50183f505ce 0x100c04780870d52 0x46c137801a803b 0xc201808f003a))))) (q (q (q (q (w 0x5400685a30012 0x3c23584670092 0x19e40f083308037 0x124c2488079000e) (w 0x1924036401d81f2 0xfd41f9838b076a 0x7425e86c5133a 0x4741a7834b04da)) (q (w 0xac488819f01f2 0x11ac23386870c82 0x2a6200ec401010e 0x8613684fd00ea) (w 0x15542a982430105 0x1433e8021069a 0x1b6c0ce838b1172 0x1bc24984830c92))) (q (q (w 0x31b417384bd00da 0x1b3c37e83f507e6 0x11ac233801d0d52 0x1d42a940058802) (w 0x7635486fd18d6 0xb7408e88c90661 0x1a1c320834d069e 0x18dc0cd401d803a)) (q (w 0x19427e81510aaa 0xe2c00e81df0086 0x1bc32486790db6 0x1254248802500f2) (w 0x100423584670926 0x760028099012a 0xb742e587bf03d9 0x27441a6834f05a6)))) (q (q (q (w 0x1b3c36484f50d0e 0x118c00e84bd1382 0x87a00ec40108d6 0x18ea010c4bd12a2) (w 0x107c14580e501aa 0x1c03885f90336 0x84248802500f2 0x9740ff87b700b6)) (q (w 0x2a400e826104da 0x22404d80950132 0x16742d18401000a 0x24e4448400588d6) (w 0x7601b88931132 0x48468e828701a9 0x974130834f05a6 0x31ac1d9801d03fe))) (q (q (w 0x2694352867d0916 0x18e431d863d1172 0x1c038819b083e 0x22404d80950152) (w 0x11ac01284910926 0x5540054007935a 0x94324838b000e 0xa1c2b7400788d6)) (q (w 0xb4c16e8d1d0b16 0x2e129804f0152 0x89a010c0291365 0x98c12a8bd1179e) (w 0x2c13080210152 0x120424184c5003a 0x31b41c280270766 0x1a9433e83f507e6)))))) (q (q (q (q (q (w 0x18f445c86ff0cba 0x26407c819f0c72 0x16742d180070002 0x240248015000a) (w 0x1a4249800d0006 0x1c04012864f0c8e 0x119c235849100ce 0xb6c3df4001801e)) (q (w 0x16742d180010f6e 0x12c39d4001801a 0x1b144ce86cf0c82 0x6c2358045009a) (w 0x12400a800f000a 0x190400680030012 0x1b144a7899d0d9e 0x1efa003c001097a))) (q (q (w 0x167400387bb10b6 0x54007800508c6 0x3400180090092 0x1edc02d8044800f) (w 0x1b14320894f000e 0xc00084bd0d9e 0x11ac00685a30012 0x1dc00e4001801e)) (q (w 0x329c24485690766 0x18e44d28975090e 0x1e2d1805b0076 0x167400b8baf1149) (w 0x1c1fc801b08c6 0x425883fb00f2 0x11ac0248015000a 0xc004800f08ce)))) (q (q (q (w 0x4c3df4007801a 0xfe400387bb0f6e 0x5400780050002 0x168c00480030092) (w 0x22a000c00d0b3a 0xfe43fd852b0926 0x834008827d0742 0x1fd454d803f0b02)) (q (w 0x1e0118d50800b 0x79404c80f700a9 0x1f845e789111192 0xd3c054826d000e) (w 0x16943d582d3120a 0xec01940078056 0x1a140ab88b91286 0x2ee41a587e10cfa))) (q (q (w 0xe0c29f85e7062a 0xd42c984f1071a 0x141c5728a41040e 0x1f9c3d58003091a) (w 0x14400f80050802 0x342d280011aa2 0x1a005c2d30012 0x12f436786870c82)) (q (w 0x2c3fd40078802 0x2400180070926 0x3544028801f000a 0x10400685a50002) (w 0x400f80511aa2 0x52001c00d0b4a 0x14400f80031afa 0x342d280011aa2))))) (q (q (q (q (w 0x167416d88728003 0x43f585a310d6 0x2232000c00d0b4a 0x168c442859d05b6) (w 0x3400085a50fde 0x118406e80608003 0x23fc49a84790752 0x25e400c810d05de)) (q (w 0xe000800d05b6 0x340018953128d 0x16943a440038002 0x14400f88cc800b) (w 0xc00285a51aa2 0x2202000c00d0002 0x168c2ce887905b6 0xe00685a50fda))) (q (q (w 0x7cc5d840018002 0xb2002c019038a 0xa42003c4790b3a 0x71403e809d008e) (w 0x40e282750352 0x40d187d10032 0x1ac00c40098032 0x3b400381348017)) (q (w 0x240d18005020e 0x34001800b0352 0xbbc01e40058002 0x2c002807f005a) (w 0x142002c001001a 0x1214018800d0092 0x280030002 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h59 h61 h84 h95 h107 h111 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4052,(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,Z2019,Z3339⟩,⟨⟨Z288,(R Z4139 u112 112),Z288,Z288⟩,(R u84 Z1226 84),Z2281,Z3616⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),Z2679,Z3847⟩,⟨Z713,(R u98 Z1739 98),Z2965,Z3958⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4071,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,(R Z2088 u43 43),Z3412⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4161,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u18 Z1293 18),Z2345,Z3680⟩,⟨Z581,Z1507,(R (R Z2747 u119 119) u125 125),Z3896⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1814 34),(R u63 (R u59 Z3025 59) 63),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4093,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u18 Z1089 18),(R u98 Z2157 98),Z3467⟩,⟨Z404,(R Z1362 u31 31),(R Z2461 u64 64),Z3745⟩,⟨Z621,(R (R Z1552 u86 86) u90 90),Z2793,Z3917⟩,⟨Z795,Z1888,Z3113,Z4015⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4111 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,(R (R u107 Z2220 107) u123 123),Z3543⟩,⟨(R u65 Z452 65),Z1413,(R u59 Z2608 59),Z3801⟩,⟨Z650,(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),Z3939⟩,⟨(R u18 Z887 18),(R u98 Z1938 98),(R (R Z3224 u125 125) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4057,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u84 (R u82 Z999 82) 84),Z2026,Z3353⟩,⟨⟨Z300,Z4145,Z300,Z300⟩,Z1236,(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z546,Z1478,(R u84 Z2683 84),Z3857⟩,⟨Z718,Z1765,Z2989,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,Z2117,Z3439⟩,⟨⟨Z361,Z4165,Z361,Z361⟩,(R u18 Z1302 18),(R (R Z2376 u109 109) u112 112),Z3688⟩,⟨Z588,Z1513,(R (R Z2752 u119 119) u125 125),Z3902⟩,⟨Z780,(R u98 Z1828 98),(R u59 (R Z3042 u43 43) 59),Z3981⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,Z1130,(R u98 Z2163 98),Z3493⟩,⟨(R u1 Z417 1),Z1381,Z2525,Z3761⟩,⟨Z626,(R (R Z1628 u31 31) u64 64),(R (R Z2805 u86 86) u114 114),Z3923⟩,⟨Z815,Z1905,(R (R Z3120 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4125 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1192,Z2240,Z3579⟩,⟨Z472,Z1427,Z2630,Z3809⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 (R u65 Z1694 65) 98),(R u59 Z2915 59),Z3944⟩,⟨Z934,(R u98 Z1948 98),Z3317,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 (R u82 Z1009 82) 84),Z2056,Z3366⟩,⟨⟨Z310,Z4153,Z310,Z310⟩,Z1273,Z2331,Z3637⟩,⟨(R u107 Z558 107),(R (R Z1497 u95 95) u125 125),(R u84 Z2693 84),Z3873⟩,⟨Z722,(R u107 Z1792 107),Z2997,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1070 u81 81) u86 86),(R u34 Z2131 34),Z3452⟩,⟨Z384,Z1341,Z2446,Z3706⟩,⟨Z612,Z1525,Z2762,(R Z3908 u109 109)⟩,⟨Z784,Z1850,(R u59 Z3075 59),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4101,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2200 107),Z3500⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨Z631,Z1646,(R Z2882 u55 55),(R Z3928 u103 103)⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1917 34),(R (R Z3199 u61 61) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4130 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1208 u20 20),(R u107 Z2252 107),Z3594⟩,⟨(R (R Z509 u66 66) u90 90),(R u84 Z1437 84),(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨Z681,(R u34 Z1716 34),Z2946,Z3948⟩,⟨(R u84 Z948 84),(R (R Z1979 u47 47) u55 55),Z3321,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4066,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u84 Z1021 84),(R (R Z2062 u103 103) u112 112),Z3395⟩,⟨⟨Z318,Z4157,Z318,Z318⟩,(R (R Z1282 u81 81) u90 90),Z2341,Z3644⟩,⟨Z573,Z1502,(R (R Z2722 u55 55) u61 61),Z3878⟩,⟨(R Z746 u47 47),(R u34 Z1802 34),(R (R Z3016 u90 90) u114 114),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z146,(R Z4086 u112 112),Z146,Z146⟩,(R u18 Z1077 18),(R u98 Z2148 98),Z3462⟩,⟨Z400,(R u59 Z1351 59),(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨Z616,Z1542,Z2779,Z3913⟩,⟨Z789,Z1867,Z3085,Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4106 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1177 u95 95) u119 119),(R u111 (R u107 Z2207 107) 111),Z3536⟩,⟨(R u65 Z440 65),Z1401,Z2594,Z3793⟩,⟨Z637,(R (R Z1656 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z3935⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z3220,Z4030⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4135 u112 112),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1216,(R u107 Z2259 107),Z3604⟩,⟨Z517,(R Z1443 u90 90),Z2653,Z3830⟩,⟨Z701,(R u98 Z1731 98),(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨(R u84 Z952 84),Z2011,Z3328,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4053 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,Z963,Z2020,Z3341⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z4140 u112 112),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u84 Z1227 84),Z2285,Z3617⟩,⟨(R Z536 u43 43),(R (R Z1470 u31 31) u61 61),(R u84 Z2680 84),Z3848⟩,⟨Z715,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2966,Z3959⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R u107 Z2093 107),Z3424⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4162,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u18 Z1296 18),Z2354,Z3682⟩,⟨Z585,Z1509,(R (R Z2748 u119 119) u125 125),(R Z3897 u79 79)⟩,⟨Z777,Z1824,(R u63 (R u59 Z3029 59) 63),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4094,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u18 Z1094 18),(R u98 Z2158 98),Z3488⟩,⟨Z405,Z1369,Z2488,Z3756⟩,⟨Z622,Z1606,(R (R Z2801 u86 86) u114 114),Z3918⟩,⟨Z796,(R (R Z1899 u103 103) u109 109),Z3117,Z4017⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4112 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1184,Z2223,Z3545⟩,⟨Z455,(R Z1418 u20 20),(R u59 Z2614 59),Z3803⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),(R Z2911 u128 128),(R Z3940 u79 79)⟩,⟨(R u18 Z894 18),(R u98 Z1942 98),(R (R Z3225 u125 125) u128 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u84 (R u82 Z1000 82) 84),Z2028,Z3355⟩,⟨⟨Z307,Z4147,Z307,Z307⟩,Z1245,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨(R u107 Z547 107),Z1490,Z2690,Z3861⟩,⟨Z719,(R Z1770 u43 43),Z2991,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4077,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,(R u34 Z2119 34),Z3445⟩,⟨⟨Z375,Z4166,Z375,Z375⟩,(R u18 Z1303 18),(R (R Z2377 u109 109) u112 112),Z3697⟩,⟨Z590,Z1514,Z2753,Z3903⟩,⟨Z781,(R u98 Z1836 98),Z3071,Z3983⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4098,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1132,Z2166,Z3495⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R (R Z2537 u81 81) u114 114),Z3762⟩,⟨Z627,(R (R Z1629 u31 31) u64 64),Z2859,Z3924⟩,⟨Z817,(R u34 Z1906 34),(R (R Z3122 u123 123) u128 128),Z4021⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4127 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1196,Z2241,Z3582⟩,⟨(R Z483 u2 2),(R u84 Z1428 84),Z2636,Z3810⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 (R u65 Z1695 65) 98),Z2922,Z3945⟩,⟨Z935,(R u98 Z1949 98),Z3318,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4063,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 (R u82 Z1010 82) 84),(R (R Z2058 u103 103) u112 112),Z3375⟩,⟨⟨Z314,Z4154,Z314,Z314⟩,Z1274,Z2332,Z3639⟩,⟨(R Z559 u79 79),(R (R Z1499 u95 95) u125 125),Z2700,Z3874⟩,⟨Z723,(R Z1795 u103 103),Z3003,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4083 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1071 u81 81) u86 86),(R u34 Z2132 34),Z3456⟩,⟨Z388,(R u59 Z1345 59),Z2448,Z3726⟩,⟨Z613,Z1529,Z2768,(R Z3909 u112 112)⟩,⟨Z785,Z1852,(R u59 Z3079 59),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4102,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1154 u31 31) u55 55),(R u111 (R u107 Z2201 107) 111),Z3517⟩,⟨(R u1 Z426 1),Z1394,(R u34 (R u18 Z2557 18) 34),Z3767⟩,⟨Z632,Z1649,(R (R Z2883 u55 55) u64 64),(R Z3930 u109 109)⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1918 34),(R (R Z3200 u61 61) u64 64),Z4026⟩⟩,⟨⟨⟨Z244,(R Z4131 u109 109),Z244,Z244⟩,(R u84 Z1213 84),(R u107 Z2253 107),Z3595⟩,⟨(R (R Z510 u66 66) u90 90),(R u84 Z1438 84),(R (R Z2646 u119 119) u123 123),Z3826⟩,⟨Z694,(R u34 Z1720 34),Z2947,(R Z3949 u103 103)⟩,⟨(R u84 Z949 84),(R (R Z1982 u47 47) u55 55),Z3323,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4067 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,Z2064,Z3397⟩,⟨⟨Z320,Z4158,Z320,Z320⟩,(R (R Z1285 u81 81) u90 90),Z2342,Z3651⟩,⟨Z574,Z1503,(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1803 34),(R (R Z3017 u90 90) u114 114),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4089,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R u18 Z1081 18),(R u98 Z2151 98),Z3463⟩,⟨Z401,(R u59 Z1356 59),(R (R Z2458 u47 47) u64 64),Z3738⟩,⟨Z618,(R (R Z1547 u86 86) u90 90),Z2781,Z3914⟩,⟨Z790,Z1868,Z3091,Z4009⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4108 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1179 u95 95) u119 119),(R u111 (R u107 Z2209 107) 111),Z3538⟩,⟨(R u65 Z446 65),Z1404,(R u59 Z2596 59),Z3794⟩,⟨Z638,(R (R Z1657 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z3936⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3221,Z4031⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4136 u112 112),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1217,Z2265,Z3613⟩,⟨Z518,Z1447,Z2664,Z3831⟩,⟨Z707,(R u98 Z1732 98),(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R u84 Z953 84),Z2013,Z3333,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4055 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u84 (R u82 Z997 82) 84),Z2021,Z3351⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z4141,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1228,(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨Z541,(R (R Z1471 u31 31) u61 61),Z2681,Z3849⟩,⟨Z716,Z1746,Z2977,Z3960⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1044,(R u107 Z2106 107),Z3427⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4163,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u18 Z1297 18),Z2374,Z3684⟩,⟨Z586,Z1510,(R (R Z2750 u119 119) u125 125),Z3900⟩,⟨Z778,(R u98 Z1826 98),(R u63 (R u59 Z3031 59) 63),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4095,(R u84 Z177 84),(R u84 Z177 84)⟩,(R u18 Z1095 18),(R u98 Z2160 98),Z3489⟩,⟨(R u1 Z408 1),Z1370,Z2511,Z3758⟩,⟨Z624,Z1617,(R (R Z2802 u86 86) u114 114),(R Z3919 u79 79)⟩,⟨Z797,(R (R Z1900 u103 103) u109 109),(R (R Z3118 u123 123) u128 128),Z4018⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4113 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1190,Z2235,Z3553⟩,⟨Z462,(R u84 Z1425 84),Z2623,Z3806⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1689 65) 98),Z2912,Z3941⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u98 Z1943 98),(R (R Z3226 u125 125) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 (R u82 Z1007 82) 84),Z2031,Z3357⟩,⟨⟨Z308,Z4149,Z308,Z308⟩,Z1247,Z2329,Z3633⟩,⟨(R u107 Z548 107),(R (R Z1495 u95 95) u125 125),(R u84 Z2691 84),Z3866⟩,⟨Z720,(R u107 Z1780 107),Z2992,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,(R u34 Z2125 34),Z3446⟩,⟨⟨Z377,Z4167,Z377,Z377⟩,(R u18 Z1305 18),(R (R Z2378 u109 109) u112 112),Z3703⟩,⟨Z591,Z1515,Z2755,Z3904⟩,⟨Z782,(R u98 Z1837 98),(R u59 Z3073 59),Z3985⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,(R Z1150 u31 31),(R u111 (R u107 Z2197 107) 111),Z3496⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R (R Z2538 u81 81) u114 114),Z3763⟩,⟨Z628,(R (R Z1630 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z3925⟩,⟨Z820,(R u34 Z1910 34),Z3177,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4128 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1197,Z2242,Z3589⟩,⟨Z486,(R u84 Z1429 84),(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨Z671,(R u34 Z1714 34),(R u59 Z2928 59),Z3946⟩,⟨Z936,(R u98 Z1950 98),Z3319,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 (R u82 Z1011 82) 84),(R (R Z2059 u103 103) u112 112),Z3378⟩,⟨⟨Z315,Z4155,Z315,Z315⟩,Z1277,Z2333,Z3641⟩,⟨Z565,Z1500,Z2710,Z3875⟩,⟨Z726,Z1799,(R (R Z3013 u90 90) u114 114),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z139,(R Z4084 u109 109),Z139,Z139⟩,(R (R Z1072 u81 81) u86 86),(R u34 Z2137 34),Z3458⟩,⟨Z393,Z1349,Z2450,Z3729⟩,⟨Z614,Z1530,Z2776,Z3910⟩,⟨Z786,Z1854,(R u59 Z3080 59),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4104 u103 103) u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),(R u111 (R u107 Z2203 107) 111),Z3521⟩,⟨Z429,Z1395,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z633,(R (R Z1654 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),(R Z3931 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),Z4028⟩⟩,⟨⟨⟨Z249,(R Z4132 u109 109),Z249,Z249⟩,(R u84 Z1214 84),(R u107 Z2257 107),Z3596⟩,⟨Z512,Z1439,Z2647,Z3827⟩,⟨Z695,(R u34 (R Z1729 u2 2) 34),Z2948,(R Z3951 u109 109)⟩,⟨(R u84 Z950 84),(R (R Z1983 u47 47) u55 55),Z3325,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4069 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1025,Z2070,Z3399⟩,⟨⟨Z329,Z4159,Z329,Z329⟩,(R (R Z1286 u81 81) u90 90),Z2343,Z3652⟩,⟨Z575,Z1504,(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1810 34),(R u63 (R u59 Z3019 59) 63),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4091,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,(R u18 Z1083 18),(R u98 Z2152 98),Z3464⟩,⟨Z402,(R u59 Z1357 59),(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨Z619,(R (R Z1548 u86 86) u90 90),Z2782,Z3915⟩,⟨Z792,Z1874,Z3111,Z4011⟩⟩,⟨⟨⟨Z218,(R Z4109 u103 103),Z218,Z218⟩,(R (R Z1180 u95 95) u119 119),(R u107 Z2211 107),Z3540⟩,⟨(R u65 Z447 65),Z1406,(R u59 Z2602 59),Z3799⟩,⟨Z639,(R u34 (R u1 Z1663 1) 34),(R Z2908 u119 119),Z3937⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3222,Z4032⟩⟩,⟨⟨⟨Z275,(R Z4137 u112 112),Z275,Z275⟩,Z1218,Z2269,Z3614⟩,⟨Z520,Z1455,(R Z2671 u20 20),Z3832⟩,⟨Z709,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨Z960,Z2016,Z3335,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4056 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u84 (R u82 Z998 82) 84),Z2025,Z3352⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z4143,(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,Z1235,(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨(R u107 Z542 107),(R (R Z1473 u31 31) u61 61),(R u84 Z2682 84),Z3854⟩,⟨Z717,Z1752,Z2978,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4075,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1048,(R Z2115 u109 109),Z3434⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,(R u18 Z1299 18),Z2375,Z3686⟩,⟨Z587,Z1512,(R Z2751 u125 125),Z3901⟩,⟨Z779,(R u98 Z1827 98),(R u63 (R u59 Z3036 59) 63),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4096,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1129,(R u98 Z2161 98),Z3491⟩,⟨(R u1 Z411 1),Z1375,Z2512,Z3759⟩,⟨Z625,Z1620,(R (R Z2804 u86 86) u114 114),Z3922⟩,⟨Z814,(R (R Z1904 u103 103) u109 109),(R (R Z3119 u123 123) u128 128),Z4019⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4124 u109 109) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1191,Z2236,Z3575⟩,⟨Z471,Z1426,Z2624,Z3808⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 (R u65 Z1692 65) 98),(R u59 Z2914 59),Z3943⟩,⟨Z917,(R u98 Z1944 98),(R (R Z3227 u125 125) u128 128),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4061,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 (R u82 Z1008 82) 84),Z2053,Z3359⟩,⟨⟨Z309,Z4151,Z309,Z309⟩,Z1259,Z2330,Z3635⟩,⟨(R u107 Z554 107),(R (R Z1496 u95 95) u125 125),(R u84 Z2692 84),Z3868⟩,⟨Z721,(R u107 Z1781 107),Z2994,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4079 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,(R u34 Z2128 34),Z3451⟩,⟨Z378,(R u18 Z1306 18),(R (R Z2379 u109 109) u112 112),Z3704⟩,⟨Z604,Z1516,Z2761,(R Z3906 u103 103)⟩,⟨Z783,(R u98 Z1839 98),(R u59 Z3074 59),Z3987⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2198 107),Z3498⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z3764⟩,⟨Z630,(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3927⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1911 34),(R (R Z3198 u61 61) u64 64),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4129 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,(R Z2247 u43 43),Z3591⟩,⟨Z498,Z1430,(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨Z679,(R u34 Z1715 34),(R Z2937 u61 61),Z3947⟩,⟨(R Z941 u20 20),Z1955,Z3320,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4065,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u84 (R u82 Z1012 82) 84),(R (R Z2061 u103 103) u112 112),Z3380⟩,⟨⟨Z317,Z4156,Z317,Z317⟩,Z1280,Z2339,Z3642⟩,⟨Z568,Z1501,(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨Z735,(R u34 Z1801 34),(R (R Z3015 u90 90) u114 114),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4085 u112 112),Z141,Z141⟩,(R (R Z1074 u81 81) u86 86),(R u98 Z2145 98),Z3460⟩,⟨Z394,(R u59 Z1350 59),Z2453,Z3733⟩,⟨Z615,Z1536,Z2778,Z3912⟩,⟨Z787,Z1866,(R u59 Z3081 59),Z4005⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4105 u103 103) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1176 u95 95),(R u107 Z2205 107),Z3525⟩,⟨(R u65 Z437 65),Z1400,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z634,(R (R Z1655 u95 95) u128 128),Z2897,Z3934⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1923 34),(R Z3202 u61 61),Z4029⟩⟩,⟨⟨⟨Z261,(R Z4133 u112 112),Z261,Z261⟩,(R u84 Z1215 84),(R u107 Z2258 107),Z3602⟩,⟨Z513,(R u84 Z1440 84),Z2652,Z3829⟩,⟨Z698,(R u98 Z1730 98),Z2958,(R Z3952 u112 112)⟩,⟨(R u84 Z951 84),(R (R Z1984 u47 47) u55 55),Z3327,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4070 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1037,Z2083,Z3405⟩,⟨⟨Z332,Z4160,Z332,Z332⟩,(R u18 Z1290 18),Z2344,Z3661⟩,⟨Z579,Z1506,Z2733,Z3895⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1813 34),(R u63 (R u59 Z3023 59) 63),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z172,Z4092,Z172,Z172⟩,(R u18 Z1087 18),(R u98 Z2154 98),Z3465⟩,⟨Z403,(R u59 Z1361 59),(R (R Z2460 u47 47) u64 64),Z3741⟩,⟨Z620,(R (R Z1551 u86 86) u90 90),Z2787,Z3916⟩,⟨Z793,Z1877,Z3112,Z4013⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4110 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1181 u95 95) u119 119),(R u111 (R u107 Z2214 107) 111),Z3542⟩,⟨(R u65 Z449 65),Z1407,(R u59 Z2603 59),Z3800⟩,⟨Z643,(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),Z3938⟩,⟨(R u18 Z886 18),(R u98 Z1937 98),Z3223,Z4033⟩⟩,⟨⟨⟨Z282,(R Z4138 u112 112),Z282,Z282⟩,(R u84 Z1225 84),(R Z2275 u112 112),Z3615⟩,⟨Z524,(R Z1468 u31 31),Z2678,Z3835⟩,⟨Z711,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z3957⟩,⟨Z961,Z2017,Z3337,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
