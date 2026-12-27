import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2574920 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15436914790) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2287612463763440320526) (lf 132505178579089) (lf 136905641238745)) (node (lf 96217938911367) (lf 16443154611) (lf 8255152155) (lf 3350935)) (node (lf 3959660571) (lf 8389107771) (lf 61029942616135) (lf 95667980976156)) (node (lf 1482925) (lf 5973352521) (lf 62129856716849) (lf 12214362166))) (node (node (node (lf 13355786375) (lf 136355683172466) (lf 13355786375) (lf 13355786375)) (lf 3288719405) (lf 1089987672217763986) (lf 139104664527037)) (node (lf 10403094675) (lf 12282388631) (lf 68725987057749) (lf 3228003)) (node (lf 837755303000948874) (lf 516143) (lf 1044962122311188646) (lf 102265185058846)) (node (lf 8486285992611741450374) (lf 7315497035) (lf 64329148555315) (lf 123157785346106))) (node (node (lf 5033385995) (lf 132503030800529) (lf 14564384919) (lf 909407)) (node (lf 1237015) (lf 136901614297269) (lf 6510338079) (lf 95667175669776)) (node (lf 10671579287) (lf 581699) (lf 9150634525732254580904) (lf 1335363)) (node (lf 15637749897) (lf 4058707078016750108686) (lf 139104933028083) (lf 15436636262))) (node (node (lf 25840603766799) (lf 133603213631667) (lf 123709622509769) (lf 3195139)) (node (lf 100615985488019) (lf 4501284810151336165402) (lf 15101272273) (lf 95667712540696)) (node (lf 123155772539024) (lf 1876181) (lf 16980484301) (lf 16912769148)) (node (lf 3020251149) (lf 62128917192781) (lf 1990871) (lf 138552290541646)))) (node (node (node (node (lf 1597575) (lf 16242221170) (lf 1597575) (lf 1597575)) (lf 4058562945234340462606) (lf 132506252353681) (lf 8389615675)) (node (lf 6420178585566483398790) (lf 16443220149) (lf 549490837760393290) (lf 3260741)) (node (lf 3959676955) (lf 8389107741) (lf 495453140528414758) (lf 113260167282716)) (node (lf 1368103) (lf 13490512009) (lf 4722875450107657584688) (lf 123157516910646))) (node (node (lf 11208417415) (lf 62125695688721) (lf 16443416787) (lf 139104597409980)) (node (lf 14161207443) (lf 3825655861) (lf 123709890928797) (lf 3211631)) (node (lf 414364153013288972) (lf 4228309039) (lf 66527500754985) (lf 117658348077086)) (node (lf 3288670247) (lf 14832738507) (lf 549502933931802674) (lf 131953878499386))) (node (node (lf 11476787339) (lf 1080961229026295952) (lf 53332287348821) (lf 8658067577)) (node (lf 47832447000599) (lf 136901614280857) (lf 6376054863) (lf 113259361976336)) (node (lf 10671595673) (lf 1630403) (lf 15906463915) (lf 14362632278)) (node (lf 10994520700901422022666) (lf 113813078204559) (lf 139104933028053) (lf 16241942642))) (node (node (lf 25840603750407) (lf 8929061901273753084066) (lf 119311441666201) (lf 3178789)) (node (lf 118209782210711) (lf 103916399583387) (lf 13060808269526108487714) (lf 13087473688)) (node (lf 811043) (lf 98530627489893313900199942) (lf 9298240007367613317292) (lf 13087653934)) (node (lf 12684992683) (lf 62128917192721) (lf 1761463) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 16913309820) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 8855446076609906933904) (lf 2072701)) (node (lf 11879456911) (lf 279253966913847318) (lf 1810525) (lf 3211591)) (node (lf 102815008792731) (lf 139100906021037) (lf 128108608643239) (lf 126454307012636)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 132506789224625) (lf 131953610063926))) (node (node (lf 92919001391241) (lf 7583703081) (lf 14832803989) (lf 1139544861982818492)) (node (lf 7748434236364146507923) (lf 66524279136297) (lf 139103053717661) (lf 3309941)) (node (lf 14832607389) (lf 4094107697) (lf 132506789404841) (lf 131951999451166)) (node (lf 12416524455) (lf 15906611405) (lf 134706483716275) (lf 13825065027))) (node (node (lf 13624500363) (lf 32439284424723) (lf 66526426882073) (lf 8658034801)) (node (lf 87421443301523) (lf 1116994424628740248) (lf 53332555800657) (lf 126453501706256)) (node (lf 15100797081) (lf 11953940565911115726914) (lf 129757540335786) (lf 15436374118)) (node (lf 12550774955) (lf 114363102445710) (lf 9298276040563618513076) (lf 16913031292))) (node (node (lf 96216999387271) (lf 1482805) (lf 136904298930377) (lf 3309861)) (node (lf 12416393367) (lf 103366643826842) (lf 860261) (lf 15369175064)) (node (lf 1859747) (lf 113812943986823) (lf 7449927759) (lf 11677769774)) (node (lf 15906250925) (lf 123709085573321) (lf 576527280542384184) (lf 138552827412566)))) (node (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 7718232147) (lf 4722929499901061333052)) (node (lf 7674638247921714299016) (lf 12416639155) (lf 6510321693) (lf 3277145)) (node (lf 102815008776331) (lf 851282596235411612) (lf 15504007367) (lf 138548935098396)) (node (lf 100617059360903) (lf 13893214411) (lf 132506722107568) (lf 12482797626))) (node (node (lf 2885787659) (lf 97318524493969) (lf 423386749323591702) (lf 1056831)) (node (lf 117108257235091) (lf 3825541145) (lf 1135028616360984732) (lf 83572547584016)) (node (lf 423372451913875478) (lf 70372905418800) (lf 136904835670185) (lf 11678277678)) (node (lf 11879653513) (lf 61028331806795) (lf 68727597867123) (lf 15033172035))) (node (node (lf 918828891648401546) (lf 100617462112403) (lf 103971162662587912732344344) (lf 1056881)) (node (lf 100615985504407) (lf 33539064487979) (lf 576514084926324816) (lf 138548129792016)) (node (lf 15100780689) (lf 1745097) (lf 13429734148748914294828) (lf 16241680498)) (node (lf 12550758539) (lf 53331750412361) (lf 2040039) (lf 126457662455886))) (node (node (lf 113811198713999) (lf 7852204085) (lf 9150593986187843240136) (lf 3244331)) (node (lf 7969822186296669536392) (lf 1548349) (lf 1908965) (lf 136349643374616)) (node (lf 1482915) (lf 8486466157489772093634) (lf 1974385) (lf 133052584837166)) (node (lf 61026184060971) (lf 123709085573265) (lf 16712114393) (lf 133055940280416))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 4058562945784431853606) (lf 132506252353737) (lf 1121530463204868280)) (node (lf 113810124955783) (lf 12685090997) (lf 8255070283) (lf 3178821)) (node (lf 2080595987) (lf 68723570860061) (lf 61029808365607) (lf 100066027552796)) (node (lf 1876141) (lf 14027399367) (lf 4722875450107926216784) (lf 13087719478))) (node (node (node (lf 10134610055) (lf 138554706460786) (lf 10134610055) (lf 10134610055)) (lf 3288719401) (lf 1744981) (lf 139104664395965)) (node (lf 12013707411) (lf 12282290327) (lf 68725987057741) (lf 3211625)) (node (lf 837756402512576650) (lf 516127) (lf 1908841) (lf 10603749406)) (node (lf 8486322021408760414342) (lf 7315529805) (lf 64329148424243) (lf 12483076154))) (node (node (lf 5033517067) (lf 797232803100295312) (lf 14430036119) (lf 909375)) (node (lf 30238247673875) (lf 101717107875993) (lf 778327) (lf 100065222246416)) (node (lf 10671579279) (lf 614467) (lf 9150666052578913616040) (lf 1597603)) (node (lf 8560118009301034123400) (lf 114912858300615) (lf 139104664576213) (lf 16107044931))) (node (node (lf 43432789811215) (lf 133602945163411) (lf 136904298930391) (lf 3285391)) (node (lf 118208171532435) (lf 4501284809600976371738) (lf 123709823844560) (lf 100065759117336)) (node (lf 319523) (lf 1026937276964864194) (lf 16980484269) (lf 100067235512366)) (node (lf 7315267629) (lf 53331750395921) (lf 1990839) (lf 123159664394326)))) (node (node (node (node (lf 1204363) (lf 16643981413) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 8265082710607389065360) (lf 1007731)) (node (lf 7600770206283894702214) (lf 1499191) (lf 549490837760393242) (lf 3293509)) (node (lf 3959644171) (lf 103916399665309) (lf 495453140528185382) (lf 117658213859356)) (node (lf 30239724216359) (lf 14564335817) (lf 132507057856721) (lf 12214640694))) (node (node (lf 13355901063) (lf 3288702993) (lf 14832836821) (lf 139104597278908)) (node (lf 12013756563) (lf 3825655849) (lf 139103322218701) (lf 3244399)) (node (lf 12684861595) (lf 4228309023) (lf 108807456308923179341512744) (lf 123155906297886)) (node (lf 7046832169) (lf 15906480331) (lf 549502383035138098) (lf 133053390143546))) (node (node (lf 13624270987) (lf 1080961228892078224) (lf 53332287348809) (lf 8658067569)) (node (lf 30238650327059) (lf 136901614182553) (lf 6376054815) (lf 117657408552976)) (node (lf 10671595665) (lf 1663171) (lf 15235375275) (lf 15033720928)) (node (lf 102816082665643) (lf 114363102478534) (lf 139104933028021) (lf 16643981379))) (node (node (lf 43433863667727) (lf 8929043885775664726162) (lf 136904298930389) (lf 3195173)) (node (lf 118209782145159) (lf 102816351084699) (lf 16309346531) (lf 113259898847256)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 7584211047) (lf 113261375242286)) (node (lf 15906218155) (lf 123709085573325) (lf 1117025763931635894) (lf 131955757547606)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 68727732084797)) (node (lf 114910844559501) (lf 279253416822489110) (lf 6510321749) (lf 3162443)) (node (lf 102814874558611) (lf 139100906021021) (lf 15638257863) (lf 131951865233436)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 132506990739664) (lf 133053121708086))) (node (node (lf 900803498022609030) (lf 7583703057) (lf 9003002018649834406036) (lf 1056891)) (node (lf 1220629) (lf 66524279136281) (lf 139103053652125) (lf 3252619)) (node (lf 8117414155484147122316) (lf 34088887451696) (lf 136905372803273) (lf 133051511095326)) (node (lf 11342766217) (lf 15906480269) (lf 16309313715) (lf 13826023502))) (node (node (lf 7453250302387237781643) (lf 63225878470707) (lf 66526963769429) (lf 8658034785)) (node (lf 100615582834835) (lf 1116994424628641944) (lf 4722803383716721393744) (lf 131951059927056)) (node (lf 15100797073) (lf 1646787) (lf 15839346858) (lf 16107044899)) (node (lf 102816082649227) (lf 113813011087502) (lf 9150688575524852891828) (lf 117661569302606))) (node (node (lf 113809185431687) (lf 3825639475) (lf 123709622395033) (lf 3326245)) (node (lf 14563877015) (lf 103366643761306) (lf 893029) (lf 126454038577176)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 7449927727) (lf 15369355310)) (node (lf 15906349229) (lf 132505178595529) (lf 576527280542253112) (lf 15369764960)))) (node (node (node (node (lf 4764917767) (lf 133057014022256) (lf 4764917767) (lf 4764917767)) (lf 96768768655502) (lf 102158438002440724053245970) (lf 4722929499901061201980)) (node (lf 1204243) (lf 12416639143) (lf 8389369941) (lf 3342681)) (node (lf 711654513434574986) (lf 1135011022027194524) (lf 15504007335) (lf 10940039198)) (node (lf 127005875364007) (lf 13893197963) (lf 1085497268139327664) (lf 13087752250))) (node (node (lf 1812062219) (lf 132503030849705) (lf 423386749323493398) (lf 1007727)) (node (lf 99516339658901) (lf 8120639529) (lf 794719) (lf 85771570872336)) (node (lf 423372451913875470) (lf 70372905386032) (lf 9150666052579048063176) (lf 12215148598)) (node (lf 15637815465) (lf 4058707078566841499718) (lf 66528306159701) (lf 15033983072))) (node (node (lf 918828892453707914) (lf 133603213615283) (lf 123709622509781) (lf 1056865)) (node (lf 118208171548823) (lf 67624059232283) (lf 576514084792107088) (lf 85772107743256)) (node (lf 15100747921) (lf 1876169) (lf 16980517101) (lf 16643981347)) (node (lf 6862972516324592599178) (lf 62128917192783) (lf 2040023) (lf 131955220676686))) (node (node (lf 96217938911371) (lf 12416622771) (lf 9150562459341049888920) (lf 3326251)) (node (lf 1269787) (lf 4094124085) (lf 1941733) (lf 138548666662936)) (node (lf 1417385) (lf 8486430125394151096454) (lf 62129856946257) (lf 136351119769646)) (node (lf 61026184060967) (lf 132505178595473) (lf 16712114361) (lf 136354475212896))))) (node (node (node (node (node (lf 1204359) (lf 16108003440) (lf 1204359) (lf 1204359)) (lf 4058562945784431853582) (lf 123709085524113) (lf 8389615731)) (node (lf 113811198697607) (lf 16443187381) (lf 8255070235) (lf 3195205)) (node (lf 32437673615371) (lf 8389107765) (lf 61029808136231) (lf 102265050841116)) (node (lf 1876149) (lf 14564270279) (lf 4722875450107926216752) (lf 113261912113206))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 3288719377) (lf 14564368595) (lf 139104127525053)) (node (lf 10403111059) (lf 828762948696850582) (lf 68725987057693) (lf 3244397)) (node (lf 1286173) (lf 4228341815) (lf 66528037642343) (lf 13087522846)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 549502933931933778) (lf 15369453626))) (node (node (lf 13624254603) (lf 1080961229026328744) (lf 972895731106496662) (lf 778303)) (node (lf 30238650343447) (lf 136901614297257) (lf 778319) (lf 102264245534736)) (node (lf 10671546511) (lf 680003) (lf 15906660555) (lf 13825761358)) (node (lf 1400875) (lf 114912858300559) (lf 139104664576181) (lf 16107724912))) (node (node (lf 43433863553039) (lf 133603213598867) (lf 123709622509721) (lf 3293443)) (node (lf 100615985488007) (lf 103916399648939) (lf 1859683) (lf 102264782405656)) (node (lf 352291) (lf 1630279) (lf 139104396091597) (lf 102266258800686)) (node (lf 7315365933) (lf 62128917192777) (lf 1892567) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 16644874360) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 8855378520966094717072) (lf 8255332411)) (node (lf 7600842263877932630150) (lf 279253966913945638) (lf 549490837760327706) (lf 3342661)) (node (lf 87421711769747) (lf 139100906021045) (lf 495452590436827174) (lf 123155772080156)) (node (lf 56628540153895) (lf 15638077641) (lf 132507057856689) (lf 15369420854))) (node (node (lf 13356032135) (lf 7583703085) (lf 16443449557) (lf 139104060407996)) (node (lf 14161240211) (lf 3825655833) (lf 123709890863261) (lf 3285391)) (node (lf 14832345243) (lf 4228243487) (lf 136905372803303) (lf 15369224222)) (node (lf 7046897705) (lf 14832771277) (lf 16443662563) (lf 136351925076026))) (node (node (lf 11476885643) (lf 1466419) (lf 66526963769431) (lf 8658067553)) (node (lf 30238650327047) (lf 833265998702641304) (lf 6375989279) (lf 123154966773776)) (node (lf 15100797085) (lf 1728707) (lf 15839543498) (lf 1876131)) (node (lf 11745468587) (lf 936862535504150670) (lf 139104664330421) (lf 16644595832))) (node (node (lf 96216999387275) (lf 8929061900174174208146) (lf 123709622493337) (lf 3227941)) (node (lf 7896026202252887867526) (lf 846779546229620890) (lf 8929260084949279064226) (lf 117657945423896)) (node (lf 1400995) (lf 118211393167559) (lf 7584211023) (lf 117659421818926)) (node (lf 12685025453) (lf 132505178595533) (lf 2039929) (lf 133055269191766)))) (node (node (node (node (lf 873787397950750854) (lf 133056342933606) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688294) (lf 1728595) (lf 68727731888189)) (node (lf 11879456905) (lf 101717107957927) (lf 6510321741) (lf 3342667)) (node (lf 102814874558603) (lf 139100905971869) (lf 15638257831) (lf 133051376877596)) (node (lf 96218610196615) (lf 1663051) (lf 132506990739632) (lf 136351656640566))) (node (node (lf 900812294115631238) (lf 97318524526737) (lf 1761367) (lf 1056879)) (node (lf 86321931657363) (lf 3825639449) (lf 1135030266232471756) (lf 3187075)) (node (lf 1302559) (lf 576494841190875184) (lf 136905372803241) (lf 136350046027806)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 14362001475))) (node (node (lf 42333143965709) (lf 92487031319405306755432466) (lf 66526963769417) (lf 1056889)) (node (lf 118207768879251) (lf 1116994424494424216) (lf 576514084926357592) (lf 133050571571216)) (node (lf 10537345169) (lf 1679555) (lf 15168258218) (lf 16107462768)) (node (lf 12550791339) (lf 1712209) (lf 9298262528114529304756) (lf 123159127523406))) (node (node (lf 96217938927759) (lf 4094074931) (lf 136904298930329) (lf 3162407)) (node (lf 10268876937) (lf 846779546229620890) (lf 958565) (lf 131951596797976)) (node (lf 1384611) (lf 118211393151111) (lf 7449731119) (lf 126455514972206)) (node (lf 15906218125) (lf 114912858284177) (lf 576527279736946744) (lf 126458870415456)))) (node (node (node (node (lf 4765048839) (lf 136355548954736) (lf 4765048839) (lf 4765048839)) (lf 96218677297294) (lf 118211795902611) (lf 4722929499900524331068)) (node (lf 3422740499) (lf 100617327796375) (lf 8389369933) (lf 3318163)) (node (lf 837756402579759250) (lf 516155) (lf 127008828350631) (lf 95668115193886)) (node (lf 127005338427527) (lf 927853687049044106) (lf 1990771) (lf 113262180548666))) (node (node (lf 2885804043) (lf 132503030849681) (lf 423386199232135190) (lf 1007711)) (node (lf 117110136316053) (lf 8120639513) (lf 6510338135) (lf 86871082516496)) (node (lf 423372451913842702) (lf 70372771168304) (lf 9150666052579048063144) (lf 12482723875)) (node (lf 12416524425) (lf 4058707078566841499662) (lf 66528306159669) (lf 1876163))) (node (node (lf 1171471) (lf 133602810945683) (lf 136903762043093) (lf 3162371)) (node (lf 100615582834823) (lf 4501284810151336230954) (lf 15101305049) (lf 86871619387416)) (node (lf 86871888822416) (lf 1745101) (lf 16175177933) (lf 16644333688)) (node (lf 3288703019) (lf 53331750412305) (lf 2039991) (lf 133054732320846))) (node (node (lf 113810124955787) (lf 12685058227) (lf 8255152211) (lf 3277107)) (node (lf 32437673631771) (lf 4094124077) (lf 2007269) (lf 86871887822876)) (node (lf 1482921) (lf 8486466154191170060422) (lf 62129856946225) (lf 138550143057966)) (node (lf 61026184060943) (lf 132506252353741) (lf 16712016089) (lf 138553498501216))))) (node (node (node (node (node (lf 1335431) (lf 16241279077) (lf 1335431) (lf 1335431)) (lf 4058562945784431820814) (lf 132505178546321) (lf 1024123)) (node (lf 113811198828687) (lf 12685058197) (lf 8255004699) (lf 3227973)) (node (lf 2080595979) (lf 8389107757) (lf 495453140528414790) (lf 13087506460)) (node (lf 1026919682631073954) (lf 15638012103) (lf 4722875450107926020144) (lf 117659958689846))) (node (node (lf 13355835527) (lf 7583703087) (lf 14832804051) (lf 139104597410012)) (node (lf 12013723795) (lf 1515577) (lf 139103322218709) (lf 3309933)) (node (lf 414364153013288980) (lf 4228341791) (lf 66527500755017) (lf 113260301500446)) (node (lf 1384489) (lf 14027432139) (lf 549502933931933746) (lf 126456320278586))) (node (node (lf 10403045515) (lf 1080961229026328720) (lf 1777753) (lf 576527829895462974)) (node (lf 47830836387863) (lf 136901614297241) (lf 778271) (lf 13087408144)) (node (lf 87421510402190) (lf 811075) (lf 15906660523) (lf 14362001443)) (node (lf 10994466657705893576714) (lf 114912858267791) (lf 134706483601589) (lf 16241279043))) (node (node (lf 25840603750411) (lf 6863008549520194945170) (lf 136903762043081) (lf 3350935)) (node (lf 118208171532423) (lf 103916399648923) (lf 13060754226330580041762) (lf 10201096216)) (node (lf 417827) (lf 56630687948871) (lf 139104396091565) (lf 11677491246)) (node (lf 11879686315) (lf 53331750363153) (lf 1892535) (lf 15369683030)))) (node (node (node (node (lf 1597579) (lf 16912449637) (lf 1597579) (lf 1597579)) (lf 97318524477583) (lf 8855446076609906966672) (lf 1007675)) (node (lf 1187857) (lf 279253966913945622) (lf 549490837089239066) (lf 3162439)) (node (lf 87421711769739) (lf 103916399599773) (lf 15638257891) (lf 15369207836)) (node (lf 56628540203047) (lf 15638143177) (lf 132507057660081) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 3288670225) (lf 16443482325) (lf 1139544861982818492)) (node (lf 14161436819) (lf 8120639543) (lf 139103322218653) (lf 3342703)) (node (lf 121506572230797) (lf 4228358201) (lf 132506789404873) (lf 126454441230366)) (node (lf 11879653543) (lf 15906513101) (lf 16443662515) (lf 138550948364346))) (node (node (lf 13624369291) (lf 63225610018867) (lf 53332287348761) (lf 1056893)) (node (lf 47832447049751) (lf 1116994424628740264) (lf 1843297) (lf 15369109520)) (node (lf 10671562897) (lf 1859779) (lf 15839543466) (lf 15435874339)) (node (lf 102815948431499) (lf 114363102478478) (lf 9298276040563618513108) (lf 16912449603))) (node (node (lf 113809185431691) (lf 8929061901273685835922) (lf 136903762026649) (lf 3260709)) (node (lf 1253401) (lf 103366643826858) (lf 827491) (lf 123155503644696)) (node (lf 1466531) (lf 127007486189767) (lf 7584210991) (lf 123156980039726)) (node (lf 11879686285) (lf 114912858316945) (lf 576527280542384216) (lf 136353804124246)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 792729753094504590) (lf 7718215763) (lf 4722929499901061333084)) (node (lf 14027202705) (lf 101717107957911) (lf 8389402717) (lf 3162451)) (node (lf 102815008776339) (lf 139100905906333) (lf 128108608413863) (lf 136349911810076)) (node (lf 127005338443943) (lf 12175202411205714526218) (lf 132506990543024) (lf 138550679928886))) (node (node (lf 900812294652559497) (lf 132503030849709) (lf 423386749323591750) (lf 1056863)) (node (lf 99516071190675) (lf 8120639541) (lf 1008927826794610844) (lf 3219847)) (node (lf 52228882915351) (lf 70372905418808) (lf 132506789159081) (lf 138549069316126)) (node (lf 12416589993) (lf 1695823) (lf 2007157) (lf 14362894422))) (node (node (lf 774704907479523466) (lf 102816619602099) (lf 66526963769369) (lf 8657969249)) (node (lf 87421443301511) (lf 1531963) (lf 576514084926357584) (lf 136349106503696)) (node (lf 15100780697) (lf 1679561) (lf 1941613) (lf 16241279011)) (node (lf 11745452171) (lf 53331750412365) (lf 2040051) (lf 15369617486))) (node (node (lf 113810124972175) (lf 7852171315) (lf 136903761928345) (lf 3162411)) (node (lf 12416393365) (lf 102816283967642) (lf 1876195) (lf 133051108442136)) (node (lf 1417379) (lf 127007486173319) (lf 13503521126143398363182) (lf 131953073193006)) (node (lf 1433647) (lf 132506252353743) (lf 16712114409) (lf 131956428636256)))) (node (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 1089988771796639938) (lf 139104664527069)) (node (lf 3422773267) (lf 12282388647) (lf 8389369885) (lf 3162467)) (node (lf 837756402579759242) (lf 516151) (lf 15503777959) (lf 100066161770526)) (node (lf 6715398561535624495238) (lf 5436448843) (lf 67627817787443) (lf 117660227125306))) (node (node (lf 2885902347) (lf 132503030833297) (lf 14564384967) (lf 1007679)) (node (lf 954862087519273109) (lf 101717107974297) (lf 6510338127) (lf 10939924496)) (node (lf 3468267126078467915790) (lf 1597507) (lf 8855486620552901755048) (lf 12483584058)) (node (lf 15637881001) (lf 4058707078566841466894) (lf 112434676543674628493180980) (lf 15435874371))) (node (node (lf 17043571204107) (lf 102816619585683) (lf 119311441764505) (lf 3187075)) (node (lf 118207768879239) (lf 4501284810151336230938) (lf 15101305041) (lf 10939990040)) (node (lf 123155906789520) (lf 1876173) (lf 16175177901) (lf 16912449571)) (node (lf 4094009387) (lf 62127843434513) (lf 1990887) (lf 136353267253326))) (node (node (lf 113811198697611) (lf 12148170901) (lf 8255152203) (lf 3309875)) (node (lf 2080612379) (lf 4094124061) (lf 1892455) (lf 10940022812)) (node (lf 1876137) (lf 1646665) (lf 62129856913457) (lf 102266795671606)) (node (lf 61026049777679) (lf 123709085556881) (lf 16712016057) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209e11982270d81 0x20a62b5856d0fb1 0x20ae1a083470a0d 0x20b60b181690a11) (w 0xf3a417c38b06c5 0xe0c1e7483187aa 0x209c2c4483387a6 0x204c2b78774906b)) (q (w 0x15ac2b98776906f 0x1841024837906e 0x20ee112833a9073 0x4e241ec4570de5) (w 0x115c37a483f8212 0xf3a420c81d0fee 0x20f43fa484387de 0x8cc19d483d902e))) (q (q (w 0x211e08487a0908b 0x17ba234c46906c5 0xc7c3b148498a4a 0xaf419d484b8642) (w 0x213e3078646909b 0x1b42428c3230279 0x191a429c81307d2 0xabc14648558ad6)) (q (w 0xd3c2a64857863e 0xe9c41748598696 0xd8a42ec3d110b7 0x8721f7c3ef07ea) (w 0x63c10143f583aa 0x2186113833a90bf 0x20fa431c4990e25 0x1c4a432c4bd019e)))) (q (q (q (w 0x148c2f7486785fe 0x21ae1f484d890d3 0x21b618e831f0efd 0x21be25d84c30fc5) (w 0xf4a438c1090275 0x149441a485d90ba 0x12ec263872a906b 0xc8418e876490e7)) (q (w 0x21de22684d890eb 0x21e60b782650029 0x150243dc0e9028d 0xcd243ec3870a2e) (w 0x89c101487f8602 0x220e29285f49103 0xe0c1bd83ed06c5 0x8640258552910b))) (q (q (w 0x7a40f58628910f 0x222e18083369113 0x156c2c9488d8c9a 0x22461fb8592911f) (w 0xce2449c55b0a99 0x1d2400a48958646 0x21c3c248978f6e 0xc7419c48998ec6)) (q (w 0x227619287209137 0x1e8244fc6070f5d 0x193c3fe48a18cb6 0x229626187f09147) (w 0x229e3b087d10029 0x22a63a587bb0029 0x1cfe3cd873f0029 0x19cc1a886670d19))))) (q (q (q (q (w 0x22ae1b983ca8d1b 0x22b625584a706c5 0x1f5222fc45f08d1 0x1dba234c8a900fa) (w 0x472457c7d5010e 0xd8a08ec11f0016 0x132c3e9411f87d6 0x132439448b18e4e)) (q (w 0x1e1a458c8b1099a 0x130c3f348b38986 0x1d363a68014916b 0x189a45bc4bb0fe5) (w 0x5245cc4fb09fa 0x1fba39dc7830e76 0x22f63c388bb855e 0x1e243c3844d0f29))) (q (q (w 0x230615787fa917f 0x21c10c48c38f12 0x231e302861a918b 0x19bc12a86630cf9) (w 0x1f9c3a481868cc7 0x19f634183508cdf 0x1d2627d84fd0c51 0x1d864088761030d)) (q (w 0x19ca464c2a30439 0x1c7a333c1730cce 0x1ec3b54673863e 0x75410a48cb80fa) (w 0x233e03d8146919b 0x45c00a48d18232 0x7542a948d38232 0x235e18f878891ab)))) (q (q (q (w 0x153a46cc087028d 0x100c45648db89d6 0x237639687370e62 0xf4246fc6550e69) (w 0x19543f748e186da 0x196c32a87fa91c7 0x239e09e871c91cb 0x23a638e84cb0ed9)) (q (w 0xf441e5804b0111 0x23b61a4837c91d7 0x23be3e0856b0f89 0x23c626384c30e51) (w 0x1c9a479c19b0439 0x205247ac72f0ae2 0xbfc38c48f78832 0x181432348f98602))) (q (q (w 0x1e9c17f871091f7 0x1c5417f87aa91fb 0x24060e9821c91ff 0x240e38083090ef9) (w 0x241619183210e39 0x52483c4c70e69 0x1fa2484c7390ed2 0x52485c7d30ae2)) (q (w 0x8623a2c7b30e8a 0xcb4103490d83a6 0x22164428598921f 0x15020d0c16b0341) (w 0x24462cb8595071a 0x1662489c25705dd 0x154a48ac38b071e 0x11343bd4917809e)))))) (q (q (q (q (q (w 0x127c3fe49198eda 0x7cc2a9491b8e1a 0xebc2b4491d83d2 0x16e42f9491f89f6) (w 0x248e1bb83d09243 0xb42492c309066d 0x20ea168c2d302fa 0xb7a169c6450c6e)) (q (w 0x18dc19d492784a6 0x14942c149298c8a 0x24b600281209257 0xba497c1b70485) (w 0x94c2d3493186ea 0x24d61ba83d29267 0x24de07380e30029 0x24e63f585e11035))) (q (q (w 0x24ee2f285e11029 0x24ec3f485df0fd9 0x9ec14182f09277 0x24fe26287d4927b) (w 0x433486b50cb9 0xf142cc494182e6 0x25162dc87349287 0x1fa42dc85d90fdd)) (q (w 0x14324a3c93b0fe2 0x176c46149498312 0x17943f7494b8bd2 0x1fa24a7c817129b) (w 0x253c4a8c5d90bb6 0x25164a28736929f 0x254e2eb85db0fd9 0x20844aac5e10fdd)))) (q (q (q (w 0x178c3f6495792a6 0x17843c949598f0e 0x24acc9590bd2 0x23b232ec65f0cba) (w 0x934149465f8706 0x257601583d092b7 0xa424afc2b30521 0x197c1e74961855a)) (q (w 0x714170465f87a6 0x22f419b49638432 0x259e10f833892cb 0x222e32286371115) (w 0xcea4b4c2f9066d 0x5b410e496b843e 0xabc37c496d82d6 0xabc3b1496f855a))) (q (q (w 0x230c44587a092e3 0x24fe25d893e92e7 0xd8a4bac2b30be5 0x63c104497787e6) (w 0x5c427b84ec8413 0x25ee180861892f3 0x22bc36688c105a5 0x21cc4bec14700ee)) (q (w 0x1e2449f83b70bb6 0x25fe25d886f0bd2 0x24dc234839b07a5 0x1eec22180e701c6) (w 0x1552221c3b70e96 0x153a234c04d009e 0x4444b949818aae 0x176c439844312fe))))) (q (q (q (q (w 0x21bc25d85e90ffa 0xc2430d4973927e 0x25cc48d870d12ff 0x1fec2dc863d0c6e) (w 0x17843fc87fd0bb6 0x15524b9c86f0976 0xcea4c1c0490096 0x156c2a74985855e)) (q (w 0x1dbc0c7828c930f 0x262e2db85a69313 0x17a43c4844312f9 0x24fc1db886f0bb6) (w 0x71410e497d8976 0xa34171898d8312 0xcda4c7c6450c7a 0x191431b899185fe))) (q (q (w 0x18b421784b69327 0x265e0ea8218932b 0x24c60d781b91261 0x1914129898f1311) (w 0x63c1fa876e9313 0xc340c3498f8312 0x153c17789310ac6 0x161a498c1d5132e)) (q (w 0x155c2ad87f7044e 0x25cc32086370a9e 0xba44ca86289333 0x24c43b789990a92) (w 0xf544c7828d049a 0x234c088837507a2 0x19140a189890f42 0x1fcc07d897912e6)))) (q (q (q (w 0x17943fa85e90f12 0x1d2c49b85e10ff2 0xd2c437897d009e 0x230449f839910e6) (w 0x21bc2ed85e90f12 0x2306129828c8e97 0x1622498c5490c59 0x189a49bc52507d2)) (q (w 0x12ec3a549738ab6 0x1e242ee87fa8e97 0x17742ed878692fb 0x263e02e82049313) (w 0x16aa4cac2af0f99 0x155c2c3499984a6 0x17642eb84ec9337 0x178c2f384ec933b))) (q (q (w 0x26862f488c2933f 0x252e43784bb1295 0x268e0b8834f09d9 0x4343d089930e19) (w 0xf4c1ba88a911a6 0x21cc4a58143009a 0x268c2aa816d127e 0x1eec3a588b70bca)) (q (w 0x1d2e25d886f0bc2 0x22bc03b82d30d99 0xedc4a5874b028e 0x21bc49f88730886) (w 0x10b42e944438976 0x21be0c782068e97 0xacc439c0c5051d 0x117c06a8444915f))))))) (q (q (q (q (q (q (w 0x94c14748b78026 0x18b41448626927f 0x7ac0f882189297 0x7a40f682189347) (w 0x269e4d1862d134b 0x68a4d4c1af0431 0x86410e81af0052 0x16d413e82669357)) (q (w 0xf424d6c5e30c56 0x155c31649af87e6 0x14bc2c949b185f2 0x136e1f484da9367) (w 0x5824dac2f90671 0x10bc31649b780ee 0x1a0c35a86969373 0x1a4e35a86928d07))) (q (q (w 0x138a34bc5b90fc1 0x21c48449bb87ee 0x18dc42249bd8106 0xe1c0e148458c8a) (w 0x89436949bf8712 0x7dc11389c18eee 0x270641389c09387 0x17c2441c6371105)) (q (w 0xa40a349c58b6e 0xdcc1e949c78106 0x272e04383ce9393 0x92a4e6c36d0795) (w 0x6ec2a049cf8302 0xd8a4e8c5930b2e 0x11841b149d3885a 0x7b418c49d588b6)))) (q (q (q (w 0x27661fb859693af 0x16924edc47106c5 0x155c30b49dd8b72 0x2786213836293bf) (w 0x91a4f1c5b90be1 0x51a124c24902f6 0x94c2d449e5878e 0x27a6291850a93cf)) (q (w 0x8724f5c5250b09 0xfc408f49ed83ae 0xfe403b83cc823f 0x27c604383d293df) (w 0x1f024f9c3f70795 0x17a42f28783031e 0x8a41e9805d040e 0x27c448489f30f8a))) (q (q (w 0x130c3db89ef0d8e 0x2400780130692 0x225a114c6450c82 0x1b7c00a49ef8986) (w 0xd2c11446df8dd2 0x27d626287d68453 0x524fbc4c50fbd 0x13143a2417582ea)) (q (w 0x27ee201836293f3 0x1baa4fec4c50f09 0x130c3e949ff898a 0x98417b4a01898a) (w 0x1a3634681729407 0x189a502c3df0b0d 0x13243b64a07885a 0x4043854a098ed6))))) (q (q (q (q (w 0x2836261876c9417 0x1b82507c4c30dd9 0x1faa508c763055a 0xa2418d4a138986) (w 0xbfc44d4a158c46 0x18fc3198336942f 0x286e2eb877a9433 0x18f4319844f09a9)) (q (w 0x287e4b8828e943b 0x1b0a510c7630ef6 0x18ac3be4a2380c2 0x198e3318172944b) (w 0x4e213bc2770b3e 0x31c09c459f8c7a 0x14744bc4a278996 0xc9c18082de9453))) (q (q (w 0x28b632686469457 0x13b62f085e509d9 0x183c517c4190915 0x28ce07e8a269463) (w 0xcda492c64f1249 0x19643234a358caa 0x4e251cc84b146f 0x123251dc109064e)) (q (w 0x11b41b14a3d8212 0x11ac4ed4a3f88e6 0x27ee1fe89fa93b7 0x2906140828905dd) (w 0x17d2521c0630275 0x1232522c52508ae 0x872523c607092e 0x11c1e749a99352)))) (q (q (q (w 0x15d43234a49809e 0x2936413833a9497 0x191a527c2bd0be9 0x15842a64a51906e) (w 0x1dc1e84a538732 0x295e43586c094ab 0x10ea52cc3db0b05 0x18c09e4a5b8192)) (q (w 0x1ddc2ad877c94bb 0x2986328864914bf 0x1352531c0cf0875 0x33c09c4a658932) (w 0x149452f4a678656 0x29a632385070c0e 0x280a535c6070ef9 0x125c26a4a6d83b2))) (q (q (w 0x29c6291850694df 0x1352539c3dd09b1 0xd9c21d4a758922 0x29e624b861694ef) (w 0x76a53dc4a509a9 0x191a53ec87903d6 0x2a063ba8a7f8ae2 0x12643be83130e01)) (q (w 0x125c5128a83892e 0x170c53c877c944b 0x29ae2e18a6b0b6e 0x3e2512c4911449) (w 0xf6c52f40bd817a 0x297e26a84d9092e 0x1dda542c6090c8d 0x14942834a879092)))))) (q (q (q (q (q (w 0x2a2e3bb88371513 0x181c2db855714f1 0x1dd2546c5c30efa 0xcac4394a8b9516) (w 0x2a3e03e814690e7 0x134a548c3d509ad 0x2a563be8a93892e 0x2a5e3bb88371255)) (q (w 0x2a5254cc3d50eea 0xf542ab8a990ab6 0x29f254ac9190ef6 0x29f62d985550092) (w 0x1da41be8a950795 0x7ac2aa4a958bae 0xd742e185ad0ad2 0x1dbc4f98a969533))) (q (q (w 0xf542eb877b152a 0x1784506837d0796 0x2a563ba85570ed2 0x2a5e2b8852514b1) (w 0x1dda54dc6070c8d 0x191a54ec557152e 0x76443c4a9f898a 0x2a7c19287651543)) (q (w 0x1d8c3b485b50aaa 0x15c454f4aa38bc6 0x1d9446982f6953f 0x151c54f8325864a) (w 0x298c38e8aa30b66 0x2a742ad877d0c0e 0x246453585e30ec6 0x15c42ab87690e72)))) (q (q (q (w 0x1dec3b68367098a 0x29ae272850691a7 0x54416880330385 0x10240c38a630e3a) (w 0x138c2af858b0b1e 0x171c216842f1532 0x178c3b187730e72 0x99c00581da8067)) (q (w 0x22b4315827d05ca 0x16d42aa81eb0ad2 0x99c2728a8a84cf 0xd743b487730e72) (w 0x51c0a880ec84cf 0x76c00584690b8f 0x16d42aa8a7d1542 0xd9c5344a7d8bc6))) (q (q (w 0x151c1928571098a 0x1c7453e84e50b66 0xcc133855f14c6 0x1dbc3bd8367098a) (w 0x17843b685d711a6 0x1dd454a876b0ed2 0x1ce42f181a50ec6 0x18c06788e68067)) (q (w 0x544360871d120a 0x1c72192c76b02b6 0xc94370454782a2 0xcc53ec45114d3) (w 0x234c3b785e30ec6 0x17843b685d70ef6 0x1dd454a876b098a 0x234e0a889048067))))) (q (q (q (q (w 0xeea543ca870ee9 0xfdc3b5857106ce 0x138c1ea8a871517 0xe543ba8a8d0ede) (w 0x28342eb877b0eda 0x10bc21685b70bc2 0x25c44928700952b 0x1b840a88157120a)) (q (w 0x2a5448c84510ede 0x1db42f185c30efa 0x2a562eb877b0bc2 0x21e41cd8a970ed5) (w 0x20dc51c860f0eca 0x29bc3be855b0eee 0x178c3ba85570ed2 0x2a5e3b785d70ef6))) (q (q (w 0x2a5a54ec3db09b1 0x2a542da85e1141a 0x191a54bc0330a8a 0x2a8e2f18aa19096) (w 0x1b8406482b3051d 0x40416f4aa588da 0x12a43808aa78606 0x28c3b28aa50866)) (q (w 0x1dac1cd801510f2 0x1ce43038aa30ae2 0x1db43b187750ed2 0x9342eb877b0bc2) (w 0x2a962f185b51096 0xbe451c89711431 0x156c3158777106e 0x2a5c552877d115a)))) (q (q (q (w 0x1dec3b485e30ee6 0x2a542f08a0d0bae 0x22251cc0330a8a 0xfdc1e8815102b6) (w 0x20dc2b8876b0736 0x91c0e140898eea 0x3d407b815b030e 0x18ac219853b04fa)) (q (w 0x1df4456855b0ac6 0x1b8442580891536 0x111c48c84510ede 0x283454a85b51472) (w 0x69401985450ee6 0xdf43b687390bc6 0x175c3bd87690bc2 0x1144534876e8067))) (q (q (w 0x42451540899232 0xf3c01383ca81eb 0x3de1ea84d2804f 0x9c3b541c3804e) (w 0x14ee2288974848f 0x1dbc4dd83250dc2 0x2a545068a99151a 0x1db42f187630ee6)) (q (w 0x16dc2eb877b0bc2 0x91a192c42f085a 0x14942c183d507b6 0x1dd42ab8777106e) (w 0x297c3b542478ede 0x156c3be84970386 0x1dec5068919048e 0x1dbc01985e10bae)))))))) (q (q (q (q (q (q (q (w 0x28944d6877c8387 0x135439c8491092e 0x1dbc48c81c30a8a 0xcc19285d7000a) (w 0x160a0e1c5e1141a 0x1dac013824787aa 0x20dc133852506ce 0x178c3ba85570eee)) (q (w 0xc942eb877b0eda 0x99e0e185e10066 0x2a8a39cc3f7004d 0x156c4d6c77d0c0e) (w 0x99c39c876b0ae2 0x178450680330eea 0x127c24640338386 0x14944b885f484cf))) (q (q (w 0x287a512c7750eee 0x287e3218763019e 0x25c40a689031469 0x1db42f18a1f0e3a) (w 0x9342eb877b0bc2 0x1df43038aa30c86 0x1dec2f18a250ab6 0x287e2f08a0d0bae)) (q (w 0x1c7419580cf1441 0x287c22886e102a2 0xcc2a285b5049a 0x1db42f187630386) (w 0xc942eb877b0bc2 0x298450d40338bbe 0x9c1be40338066 0xf6c2c341c38796)))) (q (q (q (w 0xdf623184e2864b 0x286e37080c70875 0x296250fc44708ea 0x298c2a34a218c96) (w 0x1dbc2718a7d08f6 0x1dac29283671442 0x1db450681c30ef6 0x178c2f085d70ec6)) (q (w 0xeac2ab8775106e 0x15743bb83af0762 0xcc1b185610efa 0xce2ef87730ed2) (w 0x10da2a3c1090915 0x16dc4244a2186ce 0x28ae1ca84889093 0x135251cc9050c8d))) (q (q (w 0xf6c2694a599232 0x1a1e343835094bf 0x2882531c10905c1 0x70c3b58a090112) (w 0x1dd43b483ab075e 0x295a044c77b0eda 0x33c370871d029e 0x1d8c48c84390192)) (q (w 0x1dec3bb8a610eda 0x1dbc12384e29413 0x10942138a0d1412 0x20dc292808906c6) (w 0x155c3b487730eee 0x177c3ba8033082a 0x29842f085e30ec6 0x29ba044c5d70ef6))))) (q (q (q (q (w 0x91e3bd8a611232 0x1dac1b38a7d086d 0x2834123876f1376 0x1df41b18425084e) (w 0x1dec044855b0aba 0x175c3ba87630eda 0x10542ef85e30bc2 0xce3b487730066)) (q (w 0x134a044c0c50271 0x70a123c3db097a 0xd8c08f8a098732 0x1a2e345835094af) (w 0x1dac1cc80f70385 0x298615e833681ef 0x29a629286510bdd 0xefa53ec65309a5))) (q (q (w 0x1a0c1a84a8d80c6 0x28f63078a3c8d07 0x123254ac3670a0d 0x4ca54bc60f0202) (w 0xfdc4e84a9980b2 0x1534028839c9547 0x129c3134aa58a9e 0x1dbc555c5c31553)) (q (w 0x2ab632486530efa 0x124424b86270ef9 0x2ac61ea8a7d155f 0x2aa44d64ab393a2) (w 0x1dd43b58571135b 0xcc4d64ab58066 0x1dcc55a8aa3106e 0x28924d6c5d70066)))) (q (q (q (w 0x1dbc48c877b0bc6 0x28962f085d7135a 0x26b43b789191561 0x175c4e885e10ef6) (w 0x26b651287730066 0x28963ba85711535 0x2892551c8ad0c4d 0x2742512c76b1096)) (q (w 0x28943be4ab193f6 0x178c0198a571546 0x1dcc3b489ad0bc2 0x2abc12380f6944b) (w 0x2acc3bb876d0ed2 0xd8c512876f1232 0xcc3b48773135a 0x3de2eb877b0bc2))) (q (q (w 0x14942db89710be1 0x1dec2f187750eee 0x178450680f70bae 0x27441ea8a8a848f) (w 0x1db43ba8773048e 0x16b42a683950bae 0xcc2f08a0d01ee 0x170c537877c848f)) (q (w 0x1ddc4e883a706c6 0x91c3b789191092 0x1dcc07b85ad0a9a 0x1dec3ba80330ed2) (w 0x3de2f08a0d0bae 0x2ab43bb8ab10edd 0x1dec07b86510ca6 0xcc3b487730bae)))))) (q (q (q (q (q (w 0xb940f481da8067 0x91e296859281ef 0x191a019c5df0065 0xaf451a42e58c96) (w 0x26b6156833a9093 0x20d61ea83f91069 0x28a24bcc34f12f1 0x5bc1364a258692)) (q (w 0x67e0b5819e84db 0x173a0d2c16b0349 0x13f42e945cf89fa 0x175627e85d48ba7) (w 0x9aa1bcc34906f1 0xd34210426b82de 0x76e0b681da8843 0x107a1cec34b0739))) (q (q (w 0x5ac0d1441f869a 0x9be0b7826e8347 0xdea43ec4f910f9 0x13f42e8437b8692) (w 0x9a60b782688ba3 0x14f242dc34b10b5 0x13e429f453d89f2 0x150e27c85428a7f)) (q (w 0x15022b4c4fb0ad1 0x1f44de454189f2 0x1d2e27e874a937b 0x267a4cec1711339) (w 0x5c4276499f82e2 0x3de0b780f689db 0x14aa0e3c165038d 0x13d42df452b89e2)))) (q (q (q (w 0xe5e1a183968b7f 0x9520e4c1650391 0x13cc2ac425582ce 0x106e1a2841a8ab3) (w 0xdaa0b1c1630321 0xd041b441918682 0xdae0b484e686d3 0x28ea273c16909d1)) (q (w 0x1ec4f644e9898e 0x28a625d8a4693db 0x21fa435c65710d5 0x1c9446e487f863a) (w 0x25b64b689aa91bb 0x21924d5c4c110e1 0x13d413b48658656 0x2236191888c84ef))) (q (q (w 0x10ea457c32b115d 0xc9c5194a3b897a 0x291e30384889467 0x1362545c65b09a9) (w 0x13345214aa3897e 0x2abe25d8a6e955b 0x2212558c4bb0915 0x193c47d48858692)) (q (w 0x29163298a4491f7 0x287a52dc44f14b5 0x23a44734a1f8996 0x23a62268a7c91cf) (w 0x226dc65709b5 0x198400046658cca 0x198633481728003 0x5ca334c66b02e5))))) (q (q (q (q (w 0x19c40b9466b8cda 0x19b6342835082e7 0x15da1a8c68906a1 0x1aa42bb46718d56) (w 0x15de35785768d0b 0x1a3a344c6b50d3d 0x1ad433a468f8d6a 0x19de35a86768ceb)) (q (w 0x19a2000c6b70001 0x1adc33646698d6e 0x1a7e35986a08cdb 0x1a1a335c6b30cd5) (w 0x1ab41a846878d66 0x199634e866486a3 0x19ea345c69d0d15 0x5ac00a467b8d02))) (q (q (w 0x5e60bc801482d7 0x520b8c1710029 0x5bc00a416d82da 0x5de0bb801482df) (w 0x52340c7410029 0x1d4400a469d8e36 0x1aa63ac80148d43 0x52355c7550029)) (q (w 0x1d7400a46ad8dfe 0x5635f80148d5f 0x61a003c007030d 0x440c3400d801a) (w 0x61e3a181868023 0x139a1b5c34706d5 0x13bc1b544e7868e 0x139e27784e686d7)))) (q (q (q (w 0x21f2359c7bd0e99 0xd3c4ce46b5836a 0x1afe1a7899e8d6f 0x5c2276c34f09d9) (w 0xcfc3404171869e 0x61e3de81868d03 0x1a8234ec7250d39 0x1f2435446a18f82)) (q (w 0x1aae3e286aa8d53 0x1aba356c7070d59 0x1b1c00a46af8f9a 0x1b1e327887e802b) (w 0x26aa37fc4cb14cd 0x59c13b471b864e 0x1d062638a3c84ef 0x2aba3a1c04d122d))) (q (q (w 0x130c518474d8c9a 0x1d5626488e88ea3 0x5ba3acc3650795 0x165a3aec00d000e) (w 0x14a4346487d8762 0x46c17845278a4e 0x1a36180889a8a53 0x19fa43fc10905bd)) (q (w 0x32421c467f8cca 0x289c37048e98ec6 0x267607f86fe922f 0x199a4cfc56513a1) (w 0x3840b849ab860e 0x209c4264a3181ca 0x2846508833a909b 0x242251ec96b0b2d))))))) (q (q (q (q (q (q (w 0x299e0068011000e 0x289a53ec2bd0be5 0x259c2cc4ab381fe 0x33c09e4ab58a5a) (w 0x14c40f68242956f 0x15942c985970c5a 0x2aee2ec877a9573 0x28ba55ec9030c35)) (q (w 0x182c55e4abf8c16 0x12a4248877d0b72 0xd8c25380330ef2 0x2af63bd87690ee6) (w 0x2a82560c4e50b49 0x1de430588370bba 0x2af42ec8abd0066 0x2b0e2ed8a0c9543))) (q (q (w 0xcda550cabd1542 0x180c15389031096 0x1da41fb8aa50b16 0x1dac51581c2958b) (w 0x2b1442588fb0ae2 0x17742ed876d0832 0x12a4253877d0922 0x17643ba89790c16)) (q (w 0xd8c217842b1542 0x1de455e87690ee6 0x2a8655e8ac30066 0xf4255ec1010915) (w 0x2b16025800311da 0x160a563c60b0c8d 0x31c21c4ac98aae 0x1b8438e8acb88a2)))) (q (q (q (w 0x28e2566c157029a 0x1dac206856d02a6 0x1ddc01987790c16 0x182c24f897e959f) (w 0x384484497f8b72 0xc4c3154ad181ca 0x2b560f5856895a7 0x293a56bc56d0c8d)) (q (w 0x1db42288ad98a4a 0x179c2f486e10eea 0x294256dc84b11a6 0x25c419d4add8bca) (w 0x209c32388370bce 0x2b6c3058acf07f2 0x138c01987790eee 0x189a567c77b1542))) (q (q (w 0x16e45434ac99592 0x2b7e012816a95b7 0x23a2570c2bd1241 0x23a656388370bce) (w 0x1df431582f90679 0xaf40a988271242 0x18aa571c777120a 0x1df415e8ae592d2)) (q (w 0x2b343808ae312fe 0x2b643ba4ae38832 0x1db457186e095b3 0x111c22d846d085a) (w 0x1da43b98363159e 0xcc3bc877b1542 0x2b8e2db85a4959f 0x28843ba4ae789ca))))) (q (q (q (q (w 0x2b943be4ae98bce 0x1d8c2f3877495d7 0x1b842288ae095db 0x11445744aef91a6) (w 0x1dac42588d30dc2 0x4ea574c4191376 0x1c74380806301fe 0x56c0a881570d82)) (q (w 0x2bce22886e115e3 0x10dc064836715d9 0x2bcc57886e10872 0x26ec3b5841915d2) (w 0x2bb62f4884a95d3 0x7942ac868b0d4d 0x19a4351852a8d4f 0x10a62148ae48cd3))) (q (q (w 0x1dd2575cae115d5 0x2bce53f8af18bca 0x1dac574876d15da 0x1de43058aa11376) (w 0x10645104ae98066 0x2bbc4b9877c9443 0x10b401987791542 0xd8c574845b0eda)) (q (w 0x2baa576c7690ee6 0x1b845768aeb857a 0x2ba4223846d085a 0x1da43b98363159e) (w 0xcc3bc877b1542 0x2ba62dc8a68959f 0x1dda576c05d07a5 0xd407c4aef95ae)))) (q (q (q (w 0x2bde306864695eb 0x1ddc320883509c5 0x2bc4262876b1376 0xaf44224835941a) (w 0x20d422d8a0c95f3 0x1da43b98363159e 0x1b0241ac77b1542 0x10642d24a439486)) (q (w 0x20d42ee884a8b4b 0x2bee3058aee959f 0x2a0257ec0c70279 0x20d43b58aff8bb2) (w 0xcc3bc860b159e 0x26ec2ec8a509603 0xcc3bc860b1602 0xd8c41a846b1542))) (q (q (w 0x2a8656787690ee6 0x2a82567c55f0b29 0x122a41ac8351586 0x2b5a550c0ff093e) (w 0xa243164ac38c16 0x20d41fe8aee95af 0x2c0601987790c16 0x2882581c2890ba5)) (q (w 0x1b843b6877508a2 0x212c46985e90bce 0x12b44bf8700960b 0x2b0c3bb83fd09c6) (w 0x1de441a877b160a 0x2c042714b078066 0x2c14583877d0956 0x1dac41a80330ef2)))))) (q (q (q (q (q (w 0x182c2444b018ef6 0x15744348592960b 0x2c0c31648698b72 0x5344824b038c4e) (w 0x2c261d4854c960f 0x7b4533c77314cd 0x106e341841a9617 0x1a0e2488a830c59)) (q (w 0x1de252fca5f0eed 0x9042054b0d8066 0x2c3e29885950b26 0x191c24483b909a5) (w 0xc5c5878a669623 0x18b4587c5cd06ba 0x1dd42ad89731606 0x2b0c3bb8ac70ae2))) (q (q (w 0x1dbc24884990e02 0x14aa589c59d0ed6 0x106458841ad835a 0x1dd42f2876d0a57) (w 0x182c5898ac70ae2 0x1df43b5876f161a 0x12c42598362961b 0x16aa589c62d1623)) (q (w 0x15c45784b1589ca 0x2bc648c876b158e 0x246258bc4150911 0x2bc657887790bc2) (w 0x2c3258cc1ed0c59 0x281a578c76f15e2 0x2c365818a078856 0x156c1ab84ed1549)))) (q (q (q (w 0x1dcc3b4877d15e2 0x156258dc919099e 0x79630b88c703ca 0x27422acc6a50ab1) (w 0xa041784b1d8bca 0x2c6e1db8b1a963f 0xf542c9852f15e1 0x2b0c58d877695e3)) (q (w 0x1a1c35281e49637 0x1d9c3b883d71643 0x2b0c58d85b909ae 0x2c6e3bd845308aa) (w 0x156c2678af109a5 0x2b0c3bb83b70efa 0x2c6c56385710eea 0x1a1c20b848895e3))) (q (q (w 0xf641eb81e50d4a 0x2bc426985b90772 0x2b0c3bd87670ee2 0x2c3a0f2cb1b158e) (w 0x2c0c313862d06b2 0x2b1c2b887750ab6 0x125c24c877d0e02 0x2b0c3bb81e50922)) (q (w 0x79626783b70b3a 0xe0e1c383830b25 0xf5e2cb838d0b29 0x1de41ecc5df1501) (w 0x13ac2a641e583ca 0x17d413c85be882f 0x6b42f942798bde 0x6b633686a30bde))))) (q (q (q (q (w 0xe0a2dfc91909b1 0xa042e946878ab6 0x1a962d6854e8d47 0xf5c2e285371615) (w 0x156c4b9888f0c5a 0x1d541ea83db0eee 0x134a540c55b0d06 0x1dd41b3843708fa)) (q (w 0x2a043bb83db0bbe 0x1de430787650066 0x1dec303877d0c16 0x11f648c876d03ca) (w 0x2a94540c5ad0c51 0x297c1db87690ab6 0xd5c1ac84b70626 0x1d9448c84cf0066))) (q (q (w 0x1df430587790c1e 0x11f424881e50c0e 0x297e13e826a88fb 0x2bc617b8ac385e6) (w 0x2c2e1c5838f111d 0x1de2587c2b31489 0x11f40f2860b0bc2 0x11f608a82f283cb)) (q (w 0x3544844b1b83b2 0x111c43440d581be 0x1dec1db83fd1602 0x37e0f2876f106a) (w 0x21a622384731435 0x1b8206fc0df0ef1 0x138c223847315d6 0x7943b784030ef6)))) (q (q (q (w 0x286c56684b89437 0x1dec3bc876d0832 0x173c0f2876f06ae 0xf643be80df06b2) (w 0xf664818a6081bf 0x15a250dc5df0ee9 0x37c5774acd83a2 0x153206fc77d0c0e)) (q (w 0x20d2566c555159a 0x2bae271840307fa 0x1de43028af301bd 0x37e06f85e10efa) (w 0x37c579c5651605 0x1dbc41a8afb06ba 0x2baa580c77903ca 0x1dbc575c0df1616))) (q (q (w 0x1de43058aef03ca 0x14bc4bc4aef9602 0x156c4478aa51603 0x12ac26f8afb154b) (w 0x1dcc3b48aef115a 0x7943b780df076e 0x2b643bb4aef8ef2 0x21a61b3886895b3)) (q (w 0xca56cc45115b1 0x7943b78aef15d6 0x54456c86e095d7 0x2b64546871c95b3) (w 0x1dec2ef877506ce 0xf5457587770ada 0x2bbc01984050d82 0x1dbc27181e50ede))))))))) (q (q (q (q (q (q (q (q (w 0x17843b64a8d83ca 0x2a365778a8d15b3 0x1c72426c1531099 0x2bac3bb884d10d2) (w 0x1b84230876d0ef6 0x2bbc0198a8d08e6 0x2bbc50d81e50ede 0x21a62ad8a3c909b)) (q (w 0x21a450dc9c10675 0x54c06f884d09be 0x544370877b057a 0x290a546c1e50ede) (w 0x2a3438e80ff02b6 0x1dbc42684af0e02 0x3fc48b80df03ca 0x12bc3808a8d0e3a))) (q (q (w 0x37c0f2876f109a 0x2b5206fcaef15b2 0x7962a685550762 0x71a426ca911569) (w 0x135a33cc66b0cf2 0x1594313491787b6 0x2a362ae854c9487 0x1176233845d06c5)) (q (w 0x119e23b846f06c5 0x11be21583ad105d 0x18b223bc55d0b25 0x18aa417c5630622) (w 0x9aa55ac5cb061a 0x2b5617782f30156 0x1de43058aff01bd 0x2bae14485d495b3)))) (q (q (q (w 0x2bbe2b183170c59 0x20d257dc1e70485 0x223a57fc35906ba 0xc5c5334b2393f6) (w 0x2bbc3804b25862a 0x11da593c4910932 0xc04426447793f6 0x2ca60f9862a909b)) (q (w 0x18a2595c313096d 0x175c56c4b2d8ace 0xe543ac40df81be 0x25e454688368eb3) (w 0x122256cc3991156 0x10da3acc4370eb2 0xe140e14b2f8832 0x13543b74b318796))) (q (q (w 0x2cd61cc83629667 0x242259bc1eb03b5 0xe5a59cc07300de 0x135a349c67d0d26) (w 0x1043494b3b87d2 0x1224245844b0892 0x182c52840418eb2 0x1041cf84888d27)) (q (w 0x1dac3b3877109ae 0x3e2020c76d01be 0xe7e476802b0042 0x1db420c860b0081) (w 0x1dbc3bc8a910bb6 0x10dc00d81908083 0x10643ac401b8872 0xd8c2b08b028eb3))))) (q (q (q (q (w 0x2c2c50384789523 0xe645464b3d8ab6 0x2cfe05c80b0951b 0x12da5a0c5b9118d) (w 0x8c43334b4386b2 0x182c56e4667845a 0xdb41e189d095bb 0x3542448415088a)) (q (w 0x155c1d0854d0736 0x1dc43b986171642 0x1dec2dc85790ece 0x13b406f876b0efa) (w 0x2c721d0c5e50ee6 0x1112590c36d0786 0xe6c06a8b21162e 0xe842ad854d072a))) (q (q (w 0x1b842298455088e 0x1dec5998add08ae 0x13b43b787790082 0x182c06f876b0ee6) (w 0x15ec30b40d58ef2 0x1d621d0c5b909a6 0x37c3b584d307aa 0x35448c876d0ef2)) (q (w 0x1de4305876f0082 0x3561c383ca8083 0x210a2bdc39b079d 0x741b448438732) (w 0xeac2c9401d8a12 0x2c5e1cc83ca86d3 0x27324bbc3ed12ed 0xd5c50449cd87e6)))) (q (q (q (w 0x2c8650383629413 0x13a2599c55b1616 0x99417b4b45819e 0x17842eb8a58968f) (w 0x2782020c76f0082 0x155c2a649e18752 0x2d2e2dc85ee9693 0x1043b784970ef9)) (q (w 0x2d3e2f2876c969b 0x15342a7839b03b5 0x1a0e2ad8b270d06 0x1de45a789790d26) (w 0x1dac0208b4d0ede 0x1a0c528469381be 0x6a593c97914a3 0x1d9c3b8867d0d1e))) (q (q (w 0x13625a7c41901be 0x124c24a8b4f07ca 0x1de4349877709fe 0x25ca5a7c76f0082) (w 0x2d3c3418ae795ce 0x1dbc020860b0922 0x1dac3bc86930832 0x1dac5938b4d01be)) (q (w 0x1043058b4d01be 0x2bca341c7790ede 0x29443b54af386ba 0x1dbc5a6860b01be) (w 0x24642ec89790082 0x1dbc34984350d06 0x6bc0cf46838ef2 0x1a4e1d78362833f)))))) (q (q (q (q (q (w 0xcc29b83f3111d 0x12442ad862d164a 0x9e2528c4990e02 0x149413cc68b0d62) (w 0xcc3ba877b06fe 0x29443bb85df0bae 0x37c3b587670ee2 0x2d34341859d0c22)) (q (w 0x1dbc0208493092a 0x7600e85068083 0x1042f085d71231 0x1b02020c6830ede) (w 0xdc41e8450790d6 0x1ac620c84388d07 0xf2a3b8c1590081 0x28f45434a2b9456))) (q (q (w 0x11ec15e85b906e6 0x1de437084470ef6 0xe1441a83ab0066 0x2bfc08f83cf07a2) (w 0x1dac3b487730082 0x287c3b64a5181be 0xf441b28a5108c6 0x1dac0208aff023e)) (q (w 0x287e3b4877301be 0x1db2528c0c70d61 0xcc2308b2595fa 0x31c4734b278ef2) (w 0x239e38e84630eda 0x111c4738ae10ef5 0x55c370814d09c6 0x1da43b98aff023e)))) (q (q (q (w 0x1b8450f805d164e 0x138c0a681570e3a 0x1dac0208aff023e 0x1df43b4877301be) (w 0x28464e08a1091cf 0xe6c2a4887905e9 0x1de42f18a110b26 0x1d043b284890832)) (q (w 0xdb41c383710eda 0x47c1e783d1072a 0x1dcc06f876b15fe 0x181c02088350ed2) (w 0x108422242f58efa 0x23ae47580050046 0x47c2ce8b2506da 0x37c3b5804115fe))) (q (q (w 0x17438e87690ee6 0x1de42f08b249423 0x1b8417a805d1422 0x4c40a681570e3a) (w 0x12b441a84dd025a 0x1dc402088e70922 0x1dec4e88ada85eb 0x2bfc08f846306e6)) (q (w 0x1dcc06f876b0082 0x1db23b8c4470ed2 0x179454348e78eb2 0xeac58e4a118ef6) (w 0x277c3b84a1f8796 0x1dec2dc8a11143e 0x47c231846113aa 0x37c3b5804115fe))))) (q (q (q (q (w 0x127c30287690ee6 0x111c17a87010efa 0x2bfc08f844711ce 0x1dcc06f876b0082) (w 0x1df424f86050ed2 0x2b1a3b8c2f50e02 0x2bfc08f859d15b2 0x1dac3b487730082)) (q (w 0x138c17a84b901be 0x1dcc57f811f0ee2 0x10406f876b0ed2 0x70c4bf8aba91cf) (w 0x138c25c83a906ae 0x1dcc57f811f0ee2 0x1df406f876b0ed2 0xbd402088e70e02))) (q (q (w 0x1dec1ec86e08ee3 0x12e4271847108e6 0x37c3b58aff023e 0xd5c17a87690ee6) (w 0x1043b887790066 0xf662ec8a5685eb 0x1dac3b4877315fe 0x11c4231804101be)) (q (w 0x22b454847718082 0x1b8422388e891cf 0x11843b6841908e6 0x1dcc57f88e70082) (w 0x1dc402082f50ed2 0x14b452b47718ef2 0x276c23185650b26 0x1dcc57f811f08e2)))) (q (q (q (w 0x1dac02082f50ed2 0x22b457948e981be 0xbd43b48773106a 0x1dc458588e90082) (w 0x2b743bc477185ea 0x20dc1b78a2a91d3 0x23a43b684190c8e 0x1de445684910c16)) (q (w 0x2bfc08f877109c6 0x37c3b587690ee6 0x2bea474c2f50082 0x25e41e8854f0122) (w 0x14bc29b83870b2e 0x138c4568b230ab6 0xbd457f811f0ee2 0x23a402087690ee6))) (q (q (w 0x1d8a3b8c0df0ed6 0x11c43bd82b30bc6 0x17d401984730dc2 0x1ddc2ef87750a4a) (w 0xcc238877b088e 0x1232474c0410ee2 0x267438e4a11872a 0x293250fc7630e02)) (q (w 0x1dec4b88a1f02a6 0x17843b685e30bae 0x138c25787770ee2 0x1dcc57f811f11d2) (w 0x10406f876b0ed2 0x25c443448e985ea 0x14cc3bd811f0bc6 0x1da43b98aff1646))))))) (q (q (q (q (q (q (w 0x1dac3b888e90066 0x10617a804101be 0x1dba06fca210ee9 0x193c02042f58cb6) (w 0x4043a847718efa 0x21a632c80408ea3 0x1dda474c5f90c4d 0x14b406f486990d2)) (q (w 0x15943b687790b26 0x11c44ed84630066 0xce3b98769088e 0x22b406fc533111d) (w 0x1dcc3b4803309c6 0x1dea019c2f50ed6 0x171431449718caa 0x1040198970943f))) (q (q (w 0x189a019c8690ee2 0x17244b94a2b8b16 0x1da44fd84a7149b 0x21a401989710ee6) (w 0xce02082f50ee2 0x10217ac4191609 0x180431348698cb6 0x1ddc543c5650b26)) (q (w 0x276c45683eb0cb2 0x1043b9876908e2 0x1dc4434876f0066 0x1dda548c04112e2) (w 0x1dcc456865901be 0x10454884e30ed2 0x25c4434876f0ee2 0x19643bb47718082)))) (q (q (q (w 0xcc020877107ee 0x1db2019c8690ede 0x7641794041889e 0x1e5c18987028ee3) (w 0x154a434c4970932 0x1264545497183ae 0x2aee0e982f29523 0x81256cc10d0e75)) (q (w 0x12945454adb838a 0x15b42b7889895bb 0x2c9615e8794960b 0xbda593c49909ad) (w 0x115c3a64b4d83aa 0x2d461e88784969f 0x21aa5a9c1c50431 0x43c56c4b5588ae))) (q (q (w 0x113c25e84d895b3 0x2d660ec82f696af 0x1b0c24c814b0e05 0x1b8c227878696b7) (w 0x8625aec0d101c6 0x89c19c4b5f92ce 0xadc182833696c3 0x884111866096c7)) (q (w 0x2d9e03c899696cb 0x2da625684a906c5 0x88c0b94b6b89c6 0x196c26c42218442) (w 0x2dbe13e82f696db 0x9f40034b7185e6 0x6bc17982f7134a 0xf425b9c219043a))))) (q (q (q (q (w 0x3439d4b758b1e 0x18b25bbc78d0022 0x2c145a84b79894e 0x16e44ef4b518ada) (w 0x276c3ca859313bf 0x18ec31a878d0f06 0x1e3c2ef879306ae 0x1e4444787970ae2)) (q (w 0x2dee1c7838b0ada 0x134c5bec3dd0d85 0x18d42238915047a 0x1e242ba87630c82) (w 0x2dee2b6879116f6 0x2dfe11e8a730d85 0x111c2388789122a 0x15b43c886410c6a))) (q (q (w 0x6b25c0c5750ec6 0x15c431a84a30942 0x29f437141ad8ada 0x1e040d6878908e6) (w 0xdfc31a84470f16 0x2e043ca85b916f6 0x15b43c8888f0f2e 0x1e3c2ef87930716)) (q (w 0x1b0a0d6c38f0ae2 0x1e0c42e807910d6 0xd6432084470f1a 0x15bc3b181ad0f0a) (w 0x125c3cb8b0b0f22 0x83c0cf44a1870a 0x111c26a419f804a 0x83e25086410c6a)))) (q (q (q (w 0x226438f80c710a1 0x1514290878f0ae6 0x19042cc8593033e 0x67e02e87850796) (w 0x12862ef8a510f25 0x15ac582878f0e3e 0x2174320819f0f22 0x11cc23086e30f0e)) (q (w 0x6b43c2820f0f12 0xd641c783850716 0x67e223878d0f06 0x25ca0d6c00716ed) (w 0x14b430089791612 0x83e447855b1666 0x1e12251c5fd0b25 0x1e1c24b852b0eb2))) (q (q (w 0x15744ed845d0f12 0x1e0c10787970946 0x190c31a84470f1a 0x83e3c986410c76) (w 0x16e431d863514f1 0x18ec31a861688bb 0x534528871e8947 0x1e1c251849f0e06)) (q (w 0x1e2451f89d50dc6 0x156c3cb85b908ba 0x1e343c185570aba 0x11763c98641088e) (w 0x1e4c31a84471695 0x1e5422e85930a46 0x2c7459e452b841e 0x1e5c5998af3115a)))))) (q (q (q (q (q (w 0x83c3ca845d0a56 0x83e0cf878d0f06 0x85222ec5710f09 0x6d410a452b8a2a) (w 0x9745bb823b0b32 0x157c2a285490b6a 0x10b421285d713a2 0xe6c04283630e76)) (q (w 0x1e0c1e583d10732 0x1e14107819f0f1a 0x1e3c2b987630ae2 0x18b2107c20f0bbe) (w 0x2c5c3c2425d8626 0x26a40d644258ada 0x18ac5778549062a 0x12643cb8703140e))) (q (q (w 0x10b4215878d092e 0x28fc43587888eb3 0x1e1c20c8acb0dc6 0x1b0c2ec85e50f2a) (w 0xf445a880790e3e 0x1d8c3208447084a 0x1e142ef87930ade 0x1e442b5878f0ada)) (q (w 0x83e3c1878d041e 0xf5432086351525 0x15b43c883fd0f12 0x2bca212c447041e) (w 0x177c21287970bb2 0x1e3c3c1878d08de 0x83c2b687910ae2 0x18d42238a92884b)))) (q (q (q (w 0x25cc3cb83d50c82 0xd8c216856d0f22 0x83c237819f084a 0x1e22212c7830f1a) (w 0x83c212878b89c2 0x294611e8218884b 0x136253cc1d505e5 0x111c1ea86410c6a)) (q (w 0x83c1fb878914fb 0x134a549c4250f0a 0x190431a84470eb2 0x1d8c1e9820f07aa) (w 0x1e44582885d0ade 0x1e143c1878d1526 0x134e107878b084a 0x1e1c37184a10f1d))) (q (q (w 0x1e4422d846d0ad6 0x190422383f7023e 0x1e143c1878d041e 0x1096269871f084a) (w 0x10943c48a7d041d 0x10962c78218841f 0x862250c5910435 0x38c39d44d3846e)) (q (w 0x1454250475981ce 0x1e2e03f83d28943 0x2a4e4d481a30439 0x872582c27d0c55) (w 0x2cbc3c94b4b8a3e 0xd942238b2e96a3 0x2dde3c38641041e 0xfb42ae86b713a1))))) (q (q (q (q (w 0x1e3c2b58791151a 0x105c5a84b7b8f1a 0x105e1b9878706ca 0x128c0ab849f0e05) (w 0x11e423d87930b72 0x1e5c2ec85df0f2a 0x190420b85570ac2 0x2dec1b9839906ba)) (q (w 0x105e1078447033e 0x1e4a23cc5490439 0x128e107843f16ee 0x125c320863509a9) (w 0x2dde016821c96a3 0x2ccc3cb844716a1 0x177c3c7856b0f22 0x105c3c1878d0946))) (q (q (w 0xf24016847896a3 0xfdc0e189d111da 0x1e4410789db13aa 0x1e3c2b987630ad6) (w 0x67c20b84a30bbe 0x1e220cfc7830f1a 0x28920cfc19f16a2 0xc5431544178b3a)) (q (w 0x128e2ec878e88f3 0x2d46235847713b5 0x128a5bdc23d0435 0x128e0cf87850ae2) (w 0x18d42238b7f0b31 0x1d8c2b687910c82 0x29f40cf87850aea 0x15c43c7820f0a26)))) (q (q (q (w 0x164a53ec19f0f0a 0x29f43c4851309c2 0x15c43c7856d0f22 0x83e107819f0f0a) (w 0x177c3718ae10f25 0x15742ad8a3f0f2e 0x1e5453e8789041e 0x15b43c787910946)) (q (w 0x18d40cf87850ae2 0x67e223878d0f06 0x2d32107c08707a1 0x128e425886d014e) (w 0x2dca53eca210f1d 0x3cc25180ed03aa 0x3ce425886d0f1a 0x29439d802907e9))) (q (q (w 0x212c43680f30232 0x1c7c0a283230e3e 0x96c17740f38646 0x1e5c4d38007061a) (w 0x128e3c68491093e 0x138404b858f0825 0xf4c2a7838b074e 0x6740168979041e)) (q (w 0x87408c81170e76 0x7540438147132e 0x8740ce8a7c934f 0x1cea53ec1d50102) (w 0xe72570c119022e 0x2dce2aa854f0756 0xbdc03d824d162a 0x1e1453e8ae1028e)))))))) (q (q (q (q (q (q (q (w 0x111c2ce8419134e 0xc8c38f86450c7e 0x212c0ea80f30f0e 0x252410e4a7d90da) (w 0x16cc17b8ae10102 0x177c3c781d509ca 0x1ec027814696ff 0x2dfc5c0c55516e6)) (q (w 0x1e3c0ea878506ce 0x128c5084b7f8bbe 0x444016870307a6 0x51c10e89a901f6) (w 0x177c5bf80871526 0x3cc0ea8a7d0f26 0x191431f819f0f0e 0xc8c38f884b10da))) (q (q (w 0x7544d38b8081e7 0x269e10f833c8947 0x178427684410945 0x21b4425871f01e6) (w 0x6b2079c78d0646 0x99417841ad8f1a 0x17642f288be84cb 0xc8c32d86468883)) (q (w 0x113c4c487948947 0x176c2a04a1188ae 0x29f628983870386 0x18b228fc51f0345) (w 0x6d40d14b7f83e2 0x2e0e0cb82149703 0x2e1617980ab05dd 0x2df25c3c1ed0b2d)))) (q (q (q (w 0x22663b1889900ea 0x3fc5bec4c70275 0xdd403983d09713 0x15e0f780569717) (w 0x9aa0f7c3f30795 0x8c0b74b8d8502 0x8dc4884b8f814e 0xe9c2054b9182f6)) (q (w 0x2e5615686ee9727 0xc6a5cbc2ad066d 0x2e6e0f68b9984fa 0x5ba5cec2ad051d) (w 0x74c5784b9f814e 0x2e763228b9c9743 0x8725d1c1890525 0x27c25d2c16d02d6))) (q (q (w 0x15325d3c3490696 0xb4a59bc555166e 0x22f419d4ba992de 0x19de33b86609757) (w 0x25025d6c2271359 0x142a277c34709de 0x164c402450b831e 0x1a324a0c4f909f6)) (q (w 0x188c5754baf843e 0x2ec60f9856895d7 0x2ece07280e1112d 0x3b6001800b01d9) (w 0x26ba5dac3091469 0x3244af49af86e2 0x2ede041892292bf 0x23b25dcc2250671))))) (q (q (q (q (w 0xe144764bbb870e 0x2efe3228924977b 0x15525e0c5330b25 0x1af25e1c54f0756) (w 0x1b225e2c06500d6 0x2f165e2872700c2 0x22c622184631161 0x4f25e3c3df0b11)) (q (w 0x33c21c4bc980d6 0x2f362af854e9797 0x207a5e7c6ff0e61 0x4b425c4bd18cb2) (w 0x2ec41794bd389c6 0x1eb25d8cbc30a9e 0x178c3bc4bd58bba 0x3400386a897af))) (q (q (w 0x5b410a4bd99012 0x5ac0c3800d000e 0x1cfa5edc00d000e 0x2f763d2800d000e) (w 0x2f6a44ec89d0e3d 0x2e1434e4bdb830e 0x86410a8025008e 0x191431c84d697bf)) (q (w 0x72c5ef82f297c3 0x8540238ade97bf 0x10645584adf8432 0x2f960088bdc97c7) (w 0x2b7a5f3c11905e5 0x445ed4be9970a 0x2fa65f482f297b7 0xc8c3394beb8396)))) (q (q (q (w 0x16a620c85a88ce7 0x1a72213c4270841 0x443968007001a 0x10bc2e94bed8e5a) (w 0x2fc63168bef8c52 0x7b45f9c29905dd 0x2fd65f6872103ce 0x72c5fa829b0429)) (q (w 0x241418e872117da 0x2fd633982c3057e 0x2fd25fbc23715bd 0x2044d24bf58646) (w 0x34408b814697f3 0x2ff612f82f097f7 0x135a5ffc3670a19 0x1afc5b94c0187ba))) (q (q (w 0x301614182ee9807 0x301e0db81b10429 0xc442b18bef105d 0x21de1ee887697df) (w 0x2b52604c63f17c5 0x26e42e94c0b8622 0x26e60e6821c8ba7 0x1e741b383dd077d)) (q (w 0x1e7c3d386c50f42 0x2012606c6450c86 0x22e42ca849109b6 0x203436787f3089a) (w 0x19bc18d84f909f6 0xbdc0e5820d0022 0x17a40438c0d17fa 0x30360a3805d0bce)))))) (q (q (q (q (q (w 0x299c5fe81e905ed 0x53c0a88c0d10ea 0xc745fa82990292 0xb0c16382bf0642) (w 0x30362b38b9097fb 0x734607c5630a9d 0x304e04081469823 0x30560e589a505e5)) (q (w 0x54444b88771151 0x1d1435780150bd2 0x20403d8075137a 0x2fd43228639028e) (w 0x21de5fe82c70642 0x17a432286390b7d 0x1dac0a8876f07ba 0xb1c0a786c1137a))) (q (q (w 0x21dc1908bfd17ea 0x2c9a2dfcbf5028e 0x2fd444c86450c72 0x524381831f0642) (w 0xc7c2df8bf5028e 0x21dc0a8878890ef 0x3c418f8bf50b7e 0x16fe13d8c0481e3)) (q (w 0xc743bf81d51095 0x16fc3bf4877863e 0x2c9e43b831f063a 0x2ff60db81b10425) (w 0x6b45fb8b3b0f21 0x126443b8b2717fa 0x53c0a886c311ae 0x45c08880810e06)))) (q (q (q (w 0x212c3bf878315c2 0xc745fa86450c72 0x174243bc0f1063e 0xfa43ed45d38ba6) (w 0x126438c4b2787ba 0x66410e4b3b892e 0x22a25fec87717ef 0x30163d08119022e)) (q (w 0x1ea43d389370d89 0xc7432186390f5a 0x54460282ef126f 0x8dc11a82950336) (w 0x86410e89a5043e 0xb1c078831d17fa 0x244214acbf510ee 0xa525fec1830abe))) (q (q (w 0xa565fa80f10286 0x191431c85e914b1 0x5443b78499058e 0x21d4088870110ee) (w 0x296619080f117ea 0x1e940084295852a 0x12646044c17822e 0x1c3c3f988091813)) (q (w 0x306600385e302a2 0xbbc5ed82f9134d 0x19bc60c86b302de 0x2f7408c81110bd2) (w 0xa540c38a67182e 0xc8418e82a70c72 0xb0c15f80f101f6 0x306214acbf510ee))))) (q (q (q (q (w 0x19bc0b68bdd0222 0x3ec18e8187182e 0x72c52c46b3809a 0xafc16182950d66) (w 0x269e5fa80f110ee 0x21d40cc80810435 0xb0c35981e7134e 0x2fd40788877057e)) (q (w 0x113453249a7852a 0x191431c8151180a 0x21dc163879f0f5a 0x269c39f810d0e0a) (w 0x3c45fa8295009a 0x72c48442c7863a 0x1acc4d382c7022e 0xb0c15f832117ea))) (q (q (w 0x3c414a804d10ee 0x1662078c8770bd2 0x18e4539429593f6 0x29143bb42c78c8a) (w 0x1dec37087750ede 0x21de52287a88d67 0xb424d3c55b0b29 0x2992168c0f10bb6)) (q (w 0xb4252cc6450c72 0x125c55842d18bd2 0x299e1908a6694cb 0x29ce5cf808d028d) (w 0x135234bc6970fb9 0x16e436a4bdd9676 0x18e42f94bf58db2 0x1e1c194876c982f)))) (q (q (q (w 0x306e2e086289833 0x1e1260ec065077d 0xc341774c1f86ce 0x308e0d8821a9843) (w 0x1e3a612c1d516e5 0xc7c0d64c27863e 0x30ae0ea85549853 0x281632186391409)) (q (w 0x12e2616c31f0d85 0x246a25cc35706b2 0x67410d491b9676 0xffc2028362985f) (w 0x8c014821a87ff 0x8ec11b8bec9863 0xeb445684b69867 0x2f7a61ac42f1622))) (q (q (w 0x1afa5efc1f303e2 0x7345e64c378e5a 0x96400889791873 0x15bc2c4425984c6) (w 0x103c1ab841084c7 0x104644d8720881f 0x165261dc35d0815 0x181c39b4c3d836e)) (q (w 0x15cc11389ea987f 0x8fc1208bec93d7 0x310e30587329883 0x2b5e2ad8ad712e5) (w 0x30d63148c350c59 0x2af2622c65b09ad 0xc343144abd8c1e 0x110c5454c478b96))))))) (q (q (q (q (q (q (w 0x156c6234a8b899e 0x187c0db86029893 0x187e29a85930b32 0x1c9445688dd08e2) (w 0x23762bc86110e5a 0x1cac24884471515 0xf546224c4b91ba 0x110c3958c4b0c3e)) (q (w 0x269a30fc49111ba 0x27ec27148dd8a6a 0x163c12e815e988b 0x180c2e48c45111e) (w 0x1c9446e8c41036e 0x237630f85350e5a 0x1cac156865b066d 0x119c4ed86730dba))) (q (q (w 0x189c315856505f2 0x177438f88dd0bf2 0x2fb430f872d0e4a 0x30cc0ed461f9892) (w 0x153c2a689a700a2 0x5f439686b70ab6 0x269a46ec61f0a6a 0x3112620c603036e)) (q (w 0x32449f4a4d949a 0x227439487330dba 0x175c15382c90e3e 0x1c8430185dd0bb6) (w 0x156c3144c4b8b96 0x1bf420c8abc989b 0x1cb439284911622 0x313e25e89730e66)))) (q (q (q (w 0x1cac4568a2b09c5 0x176c2eb8729189e 0x2fb42e58c4b0a66 0x1c84396872511ba) (w 0x22b452148dd8c3e 0x290e396872513b6 0x1bf2625c60112e5 0x1cac6258b111522)) (q (w 0x14cc3008a430886 0x2374223872d0e4a 0x1cb4237888e9487 0x312e52188dd0e4a) (w 0x87c627c65b1359 0x17742cc871f113a 0x119c4ed86dd0e56 0x1cb439286270aca))) (q (q (w 0x2db4395489d8bf2 0x25dc4fd88b116db 0x111c3968725140e 0x22c644e858f07aa) (w 0x15944ed844316d9 0x1cb439288b10b2a 0x187c44e83d5088e 0x187e6258a4311ba)) (q (w 0x313244ec40706c5 0x1e41e748b1861a 0x196c45148dd87f2 0x246648c876e9147) (w 0x290e3d684510dc9 0x17a43bd84510ed9 0x2db63b186e10bba 0x312e37185e90dd9))))) (q (q (q (q (w 0x31463ca84510dc5 0x1aba629c38d0a85 0xba62ac6df08a2 0xbe04080e50332) (w 0x315e22684510ddd 0x315c37c844f0ff5 0x1f8c22b86ec98b3 0x316662c87ef18b7)) (q (w 0x225a55ec4991579 0x113c3fc4c5d8bd2 0x64c5f64c5f8dee 0x221e0eb888698c3) (w 0x2f161fb84091789 0x86a631c5df0e65 0xbda0dac1bb036a 0x38412f81470422))) (q (q (w 0x319e03d890c98cb 0x3092634c3671475 0x45c0b58171174e 0x1d12635c1470232) (w 0x2e7a636c16b174e 0x31be17882f303a6 0x1a52638c31f0f0d 0x195c131467b8cf6)) (q (w 0x31ce07e82de8d2b 0xce263ac5cd06c5 0x13dc35b4c7785fe 0x1afe27b86be8d6f) (w 0x2baa276c4f709d9 0x2b42134aeb885e 0x8a61148442884f 0x3ca59cc0791671)))) (q (q (q (w 0x3a45d940f3863e 0x147e016851e9767 0x316a220c5e70881 0xd344f04c5798ae) (w 0x2786327868c869b 0x1d725aec0e116b9 0xfcc5e0475d8022 0x2d063248b4098b7)) (q (w 0x1ac25e5c4cb1795 0x60c6064c798986 0x134e0e684d2981b 0x2a9a550c4c71541) (w 0x131c4384aa78c0e 0x28862628a2090e3 0x2ada5b1c64916c5 0x13042514ab78996))) (q (q (w 0x13060b484ee8947 0x245a277c34914f9 0x6045f749178cae 0x2f1e2b68bc694fb) (w 0x167a4f5c65113d5 0x12f452d459f8c7e 0x2afe2618abe94b7 0x106a490c6491241)) (q (w 0x176c58e441b868a 0x2eb618f8bac963b 0x191a5f7c17b17f9 0x19244bf4bfd8c92) (w 0x2b2e2658aca92ff 0x2a9263dc64f0c35 0x194c5304aa586a6 0x31f6261848e94c3)))))) (q (q (q (q (q (w 0x135a63fc4c30911 0xc841024c818976 0x26b618f89ac9907 0x149a542c31d1509) (w 0x132c57e452789e2 0x2bf632984d88997 0x2182627c31f189d 0x19041d04c858642)) (q (w 0x321e32a8a3c8743 0x1352426c31d1099 0x1441ce4c898976 0x1d72645c54d0a9e) (w 0x181c550475d830e 0xc9e19388709543 0x2ada438c4c3165d 0x12fc48b4ab78656))) (q (q (w 0x245e25d8a90897f 0x2e82597c1831721 0x19645d64b918016 0x2a961ab8aa49743) (w 0x2a12346c65b0d19 0x130c17a4a858c9e 0x321632c8c8485eb 0x21321d0c6350741)) (q (w 0xf7460e484d8cb6 0x25e260ec4bd06ce 0x1a8a646c51b0b66 0x1e945f246a38b5e) (w 0x323e191864697cb 0x1ebc648c30918f5 0x2a262b58a889927 0x2e02496c0031259)))) (q (q (q (w 0x1b6228bc02d0a2e 0x150264ac7e107ba 0xe9c1ce4c978bba 0x326e29185089933) (w 0x13dc1af84fb1915 0x13e427d8594993b 0x1f841b38818993f 0x5f42f381a09943)) (q (w 0x66c0c989108343 0x3296028865e9947 0x31f2551c3db1545 0x32a61e78ca7872a) (w 0x1b5a655c04d15bd 0x191453b42c7858e 0x32b62f1881a94ef 0x153c2a6805103b5))) (q (q (w 0x32c604189ae995f 0x32ce07080e51749 0x32d636683df0fa9 0x31f631f841918f9) (w 0x32de042807f0d39 0x15a265cc08512b9 0x20822b4c54f1786 0x2e9265dc8150a4a)) (q (w 0x3941524cbd8022 0x443574cbf8332 0x33064068007001a 0xc661c39b0cbd) (w 0x1fe463c87e2998b 0x28ee1b28a3a998f 0x33263f685b90fe1 0x32cc464c0511191))))) (q (q (q (q (w 0x33362c7854c9997 0x46a21fc43f0795 0x73410a4ccf814a 0x16e1d9805a99a3) (w 0x15321d9c0470115 0xbc2669c597078a 0x127c5a04cd5814a 0x33662b3862c99af)) (q (w 0x234e5b688d31231 0x336e2b385d31659 0x275266ec5e90ed9 0x114453b4cdf895a) (w 0x3fc24f8abe94ef 0x33862ee877a957f 0x203440485b91021 0x229c2dc8bd899c7))) (q (q (w 0x1c00680110d5e 0x1408d4ce399c6 0x34008817099cb 0x1d72673c4f7000e) (w 0x440b54ce984ae 0x1b541ef87dc99d7 0x207c2dc881a87bf 0x33be24f871699db)) (q (w 0x2f82678c49f0e29 0x16e43ca4be187d2 0x13c08d4cf38f26 0x1e1a67acb8505e6) (w 0xe3406a4c5198a2 0xd241e540d58a7e 0x2cc6270838d9662 0x2b3267bc1d517d1)))) (q (q (q (w 0x33e61a7834b06aa 0x147648f851d0799 0xbb267dc8f312f1 0x87267ec30b04ae) (w 0x9841774cff80e2 0x340e62c84d49a03 0x153a682c1990d39 0x1c840ea8bdf186e)) (q (w 0x2f1c35e4bdf863a 0x30de023869c978f 0x8ec398821f1409 0x32da502c557120a) (w 0x1c840ea83f5170a 0x64c5028727063a 0x1cc2502c9050ce6 0x17d44a285251162))) (q (q (w 0xc7439086390be6 0x1ccc1428735054e 0x11442f185e70e5e 0x3c436e85dd0e6a) (w 0x72c5f685e90e52 0x19cc482831d0e42 0xc7446687209163 0x22c414d81b7120a)) (q (w 0xb5460389048537 0x19cc2ee829b0b7e 0xa6e078831d0e42 0x2fb216ac45118f1) (w 0x3c34e48b18622 0x11c4d24d078012 0x30cc10a4d0985ee 0x33f608a8cfc9a17)))))))))) (q (q (w 0x19ca684cd0905dd 0xc344584d0d8bba 0x64c3998cd70e6e 0x44c15286fd0bc6) (w 0x2e1417b82f9014a 0x97c68687350536 0x22c618e87210ce6 0x2412687c25f05dd)) (q (w 0x341448248b19162 0x19cc18e8721022a 0x1cd466b87369a0b 0x178c39982f91a1a) (w 0xbdc68286fd0ce6 0x3416458831d0e42 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,807167736690852362737047683144),(14,807170154911494033511581073480),(19,114363102478471),(23,7305734908138730094727),(25,95663820357678),(32,7895990143215137570841),(43,797222905616375946),(45,1067447680156934282),(68,3468267139272943026201),(94,65289853400927223210492040),(106,8855486620551492485288),(111,1139547611097333961),(118,963870386017198219),(120,12416393279),(121,14564114495),(122,563017027590438943),(123,851278747542053002),(142,102265185861787),(143,8412728724089973891266),(177,10847144907794660253702),(181,873790146729820294),(182,873792345753075846),(183,873796743799586950),(184,124804368777350),(185,14905419600110310195234),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(200,12027736546106405347334),(207,119309226336310),(208,824258249289425030),(209,1035927981128999046),(210,1035927981531652230),(214,819754099772031030),(218,128104850071694),(225,69521130771167260737863874),(227,1342097980676988938),(228,1342104577746755594),(237,837765199746654346),(242,1135039062661112010),(247,1085481323207401670),(260,33249260347934903093248014),(263,936862535235526815),(272,14905419600110645796898),(276,113812541005919),(291,1121528814205984976),(292,131953275027600),(298,11289920815357093109778),(300,596756620582720688440323932307),(302,1139540462862295197),(305,4722875446807511826479),(306,1094478076094660755),(307,4612235509263939903514),(308,1089973376620331187),(309,1089971177462849682),(310,1089973376486105234),(311,1089973376620322962),(315,37178785752499914044407826),(316,174245177351909003295848051172846326054978),(330,72846340947976033335263408),(333,101715429285918),(355,74958714018885524687282239),(360,14429921343),(361,52230560800785),(362,544998782669103126),(370,4612235519711716819006),(378,63228093325386),(402,38689795687284131098124336),(403,3959676942),(422,1026942225236975816),(424,14794739153262386675778),(436,1085495067505434827),(437,23757373539),(444,1035945575865450695),(445,1035941177416278150),(446,1121520017039089872),(449,132506990485703),(454,8486479672687237652682),(459,1486230763086635018),(462,113263389532298),(463,569517707961641409315949715604),(464,2535603294400293739227754827317336),(473,7600770212331275804806),(491,132506990485680),(492,616563056637836130814403346626),(495,8929151952371149840465),(503,8412670175645416308881),(506,102816082608270),(511,8412728724089973784721),(519,1080987069898670224),(520,6862900434533848842270),(523,124807925784691),(525,282280555275775397087943393298),(527,133055269994707),(528,133055135768722),(530,8892398111550401233038),(531,133055739748507),(532,76472675617400455199965240),(543,977399330599723210),(544,127008626122806),(545,1835103),(558,927841586246377526),(559,8412692696941886718105),(563,9187505488733100589209),(564,15167873163),(567,1026942225639678146),(571,72846340947976033335353538),(572,1139544860908757149),(574,846779545692643467),(592,8892380109248801398926),(593,67077592064031),(604,138553297805468),(607,62128917282895),(608,29922832695026112912244742),(613,391847254522273806),(617,132502896615566),(621,508960090381549585),(627,23757471843),(628,3959676950),(630,1859799),(631,8597119600884155211944),(643,52593586324489687966351406),(645,4058752127206894788655),(651,128106460790951),(654,41875550232383128860478830525384286350),(655,109413622153383),(659,2454431560583041301546289728946210),(660,56826413405898744144216202),(661,1049465718582927530),(669,4722911482202070376473),(670,1117024664621465768),(671,1080992019110232232),(672,1117020816129196200),(673,1117024664621220008),(675,4501428942933141708831),(684,1783487032405360684),(692,1135039062660710570),(699,15053047628335000698926),(701,114363101986955),(719,67622045696022),(722,549502933931933783),(724,549502933931843634),(735,102816753819818),(739,557137701925101506208675774598),(743,1135043461982863572),(744,1135043461982863540),(745,9150688575525389566132),(746,1135041812513849524),(783,9335174030106943537182),(814,14351864145614343323654),(815,8486466158039661658246),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,14942159955973048975366),(819,15089945614031377539106),(820,2271889873848535090615370251567138),(821,14647165183078376472610),(822,14499591248083033849922),(823,963869287847886934),(824,14610325770565971460142),(825,12215107647),(826,3186983),(827,11031603344631304355874),(828,247603725590029681966163705866),(829,2711851),(830,14315123807345938333762),(831,11326598117525976858630),(832,80273610948675),(833,936862535436583047),(834,14462751817976295047214),(835,139104395796679),(836,3187043),(837,14942313105852063088706),(838,68725986779184),(839,3187015),(841,8744783628215627874498),(842,4169432588351288246319),(843,9298248997517256466510),(846,711649014735487006),(847,3252579),(848,1035908187906162790),(849,136355885252787),(850,134706483789994),(851,277331515718236839119298248765),(852,1089951383434608754),(853,1080944184179867760),(854,702641815480746012),(855,1116972981198831736),(856,517965640100405270),(857,614090803521236669991085342766),(858,136355079839911),(859,2040035),(863,1859767),(867,68723436617776),(879,684627416971264024),(895,47832447049754),(909,53330273624078),(924,1085491219147604103),(925,819735405792378934),(927,837749804301860922),(928,50582501416991),(929,15838961803),(930,927821796849270862),(932,16980418748),(933,1117027414004408500),(934,8389402712),(936,517964540521439261),(938,4464548965584940433487),(940,7932919694248597602358),(942,1026919683100868776),(944,1135006073687965820),(952,103366643630219),(965,932356186829086859),(1043,95667176218673),(1044,126457662546031),(1045,60480119693379),(1046,60480119693347),(1047,139102986395821),(1048,113813010628689),(1049,113813011112078),(1050,8301953677456122576942),(1051,131956831797359),(1052,33247747651866065744683025),(1053,576494840922365969),(1054,9150621011629736509529),(1055,423372453792964630),(1056,9150666047626010296409),(1057,113813211979918),(1058,62128782770193),(1059,1008908577555079195),(1060,66524614721561),(1061,12215238719),(1062,616566985867709923647397003323),(1063,576521231751692347),(1064,51679127060494),(1065,8855473062466563088465),(1066,4722915984153504366654),(1067,66524144877606),(1068,1933507),(1069,1026940026280878283),(1070,68916778559838786648817806),(1071,33249260347934903160397866),(1072,576522878871601199),(1073,1080949679992873053),(1074,436896996570619935),(1075,1080949679992578107),(1076,6973711533054597242934),(1077,508960090515767313),(1078,12483739711),(1079,33249260347934903160397838),(1080,63227824889926),(1081,252231819058208793),(1082,12483674175),(1083,594267438372170602137740836889),(1084,8965991420966902775942),(1085,968374535870169230),(1086,1085489020191482032),(1087,4501284810151336230943),(1088,4169459590705384341542),(1089,4464621029226829250616),(1090,596757225119620152176533700742),(1091,129754184671371),(1092,139104596893867),(1093,68725852561464),(1094,563003283695140895),(1095,139104396050640),(1096,1085497268139466959),(1097,139104396001482),(1098,70372771102751),(1099,963850593868234838),(1100,55011991501149145550733358),(1101,70372771192880),(1102,72846193301957052991029393),(1103,138550948356154),(1104,123157785616442),(1105,16913268865),(1106,138552827412575),(1107,1134987379708313724),(1108,1008886590141939808),(1109,1040449725382910154),(1110,9335079445721964413122),(1111,544965794837291033),(1112,765698807937097758),(1113,117659958763574),(1114,15369683039),(1115,68916704763853643288092819),(1116,16980418780),(1117,1117010361103884343),(1118,1117010367546572857),(1119,9150593984536427307062),(1120,4243030392569445408806),(1121,1117015865104793657),(1122,932341891634380959),(1123,4722929496602459209788),(1124,7490202348875288789131),(1125,716150965162065966),(1126,102816149790886),(1127,788217356300238987),(1128,842269348257251467),(1129,74961296806245824178077742),(1130,129755929600175),(1131,123157516910655),(1132,932341340804694166),(1133,133606502359210),(1134,1013423729169260689),(1135,136350046101534),(1136,968388282987126926),(1137,136353804197974),(1138,16644833409),(1139,626472622208469602207538938050),(1140,1139547610761887961),(1141,329429224696597639594661628985422627602575),(1142,1035945575462789254),(1143,131956831969391),(1144,14362591327),(1145,1040432130981970062),(1146,1035941174596984862),(1147,1089997560506671187),(1148,138548934582331),(1149,563013182722654270),(1150,1035930179346415677),(1151,1089973374874959933),(1152,842269348726947979),(1153,1135002774078464046),(1154,11678236735),(1155,136350046027871),(1156,783706608773414958),(1157,1035945575864721494),(1158,842269899086741643),(1159,4058499894839288782862),(1160,74962293209726508034556072),(1161,846779546565255338),(1162,132505715417264),(1163,6510280733),(1164,9150593984535890436142),(1165,138553498763357),(1166,13557538989),(1167,1135039063399211180),(1168,563016481593032760),(1169,1040445877024571527),(1170,68723637944349),(1171,36876480528639309231087642),(1172,6375800880),(1173,38690090848701209583083600),(1174,102265051635847),(1175,833263249520951440),(1176,1139531665628430507),(1177,4501528034770401321015),(1178,968387732895285383),(1179,614090803521065516708879917104),(1180,131949046661206),(1181,7651246166),(1182,102816753819802),(1183,4243030392569445408790),(1184,15369633904),(1185,8892375592454631850127),(1186,9298275992726473170974),(1187,1135024761694109782),(1188,752161617823416390),(1189,139104060407989),(1190,136354944974934),(1191,8053899350),(1192,16710942806),(1193,16711041110),(1194,136355750281302),(1195,8053997654),(1196,7651115062),(1197,806178421851078678),(1198,936862532081139847),(1199,4464503913093844484121),(1200,279253416017076246),(1201,435807789572486786967824457754),(1202,74961296842296063217352764),(1203,97315369500732),(1204,103912439267384),(1205,97315369500728),(1206,8486322025257252348046),(1207,136349642858551),(1208,129755929501835),(1209,139104597450972),(1210,4722911482202137485337),(1211,8892357580805304344770),(1212,16242229475),(1213,4722929499901061333051),(1214,123153356161078),(1215,68727597850653),(1216,15167996013),(1217,15167774859),(1218,576527276918104112),(1219,139104396001450),(1220,16710811702),(1221,1103448986633388082),(1222,96216797241383),(1223,5276264235128024588330),(1224,576494841123766301),(1225,52230762201117),(1226,136352528539703),(1227,102816149790862),(1228,4501523521823851372599),(1229,8744333213820420489264),(1230,47832447049757),(1231,626472622171585122908373622984),(1232,1117015867319386169),(1233,130303873360014),(1234,103915594293390),(1235,139104396050608),(1236,96218677321870),(1237,123617277192007761833295906),(1238,70372435558425),(1239,1085481323139809415),(1240,139102985756733),(1241,1085497268072218825),(1242,103912439267376),(1243,8265073677566389452943),(1244,96218878623886),(1245,1085491220020134095),(1246,932332543839166510),(1247,7416487435123968778406),(1248,131953073455153),(1249,131951059410991),(1250,1103452285570973752),(1251,932336942758183047),(1252,1040449725315760270),(1253,936862535503962271),(1254,1085485721589465289),(1255,1080963428250878096),(1256,74962293209726508034818248),(1257,9039931536143424225474),(1258,8412728726839155589314),(1259,851282596235452572),(1260,1085497267669557424),(1261,9187505493132019597506),(1262,4612235524110098907218),(1263,71633577741666679998275676),(1264,8389091376),(1265,4722929499351238377528),(1266,7711671377345536802966),(1267,4501528034769327579191),(1268,1049399193229639718),(1269,544997684567400495),(1270,96218408804491),(1271,963850593868234847),(1272,932356186829086879),(1273,1085491219147604166),(1274,15369617503),(1275,136353267253343),(1276,927821796849270879),(1277,8892357587952331268290),(1278,113261912252470),(1279,113259898986520),(1280,14362984543),(1281,1094477526070542490),(1282,586840404665700735169249656849),(1283,139104060383445),(1284,8486466158589753532610),(1285,963856087936098331),(1286,117659421892654),(1287,117657945497624),(1288,819708464468508697),(1289,131955757547615),(1290,1103503417425625244),(1291,70372703993885),(1292,8254881848),(1293,8855220860889174884408),(1294,553996086655246361),(1295,1139544312226742453),(1296,517970587902730319),(1297,6715263390866586460175),(1298,133056142303399),(1299,391847254522282009),(1300,68725986902042),(1301,9335151512112900833489),(1302,4612235518061576962110),(1303,4501523519625499435034),(1304,1022417731398590602),(1305,391845605254864921),(1306,66524614721592),(1307,549501284328915006),(1308,6420178576768980861022),(1309,896269658066968598),(1310,8892393607397863047224),(1311,8412728726838417309849),(1312,134702725243050),(1313,9150422813659485626426),(1314,4464621029226963206169),(1315,563001636642504778),(1316,114363102093451),(1317,4722915973706533027887),(1318,626472924403031017717950513346),(1319,576527279736946713),(1320,1085463728873414798),(1321,139103389212877),(1322,936862535235395729),(1323,569521335144991680368236626114),(1324,53332220043293),(1325,436896997308817433),(1326,3468343704314898989073),(1327,1089975025887764626),(1328,544988885387018265),(1329,4501284810151336165407),(1330,563017030140837914),(1331,810743601982406719),(1332,544999334170386520),(1333,1022377595532795974),(1334,1094477526070411403),(1335,576529478290489432),(1336,1049399193229869126),(1337,4178656753193337445729113929236614),(1338,995365892903387224),(1339,36573806464478319221088278),(1340,103366643802266),(1341,4722929486155689426973),(1342,1139547061408456877),(1343,4722915978655342125118),(1344,1139544312227061948),(1345,6973711528656550731822),(1346,68726859481147),(1347,76473745654662473696542925),(1348,544997684231815238),(1349,6510313560),(1350,132506319446221),(1351,932332544376094859),(1352,53332622901277),(1353,8486322025257252274310),(1354,4058752127208774099023),(1355,423388947474243613),(1356,4462635249165255837419295248351370),(1357,576529479162904638),(1358,4722875442960160981071),(1359,576527829425578046),(1360,68724979916829),(1361,576522881220673615),(1362,9335142504911968256201),(1363,562984042241605661),(1364,1139544861982859477),(1365,1139544312227045589),(1366,355818457503318033),(1367,70377133580376),(1368,549492487027834906),(1369,391847254522306585),(1370,1139547609687875765),(1371,47832447049742),(1372,626470506182420868841535291536),(1373,846779546028163211),(1374,436900846404853789),(1375,563013181178634269),(1376,1022384193407967314),(1377,73146911988722182323912850),(1378,69521130771167260804972683),(1379,576523981604765758),(1380,626471412470542826792909865040),(1381,544983389170819097),(1382,9298240001318688735419),(1383,132506721845421),(1384,6752292044734167334958),(1385,1139544860908806301),(1386,8929070911221921120426),(1387,139104395952309),(1388,6715331001493094449206),(1389,6309281903255759478798),(1390,563003286044213277),(1391,7158129430352400441490),(1392,6899902026121131114550),(1393,1103448986633388114),(1394,9335151500560981016632),(1395,76473450443706893184426066),(1396,4612231017211802476632),(1397,134706416558269),(1398,113813011087375),(1399,139102986281117),(1400,8929066404872709161106),(1401,9335169527061703000269),(1402,4381495706021261461097490666356870),(1403,4722884457306241089595),(1404,544997683694346257),(1405,797232803033186448),(1406,544988887534731344),(1407,1013427025824710702),(1408,1090003616613032137),(1409,9335169527061367455956),(1410,1139544860908757171),(1411,123706736353343),(1412,129757540491469),(1413,139104395927753),(1414,9335169527061367455961),(1415,4464621029226963197977),(1416,9335079443521531822237),(1417,76473265980758765432438941),(1418,1022384193340588082),(1419,114363102503110),(1420,1139540462862213293),(1421,103366643654795),(1422,8892393618398818992328),(1423,1103485275349622938),(1424,76473265980768111952462018),(1425,76473450466229296280797378),(1426,1116992766971658265),(1427,1080977166776803345),(1428,1139544862049927341),(1429,76472823227382396752470203),(1430,1139544862318100653),(1431,9150670557827942441133),(1432,8486515703133926711498),(1433,9335137994166119268546),(1434,8412670174545636294850),(1435,1017924578943811722),(1436,932325396946477102),(1437,138548934877277),(1438,9335169526510806311126),(1439,64383048328715367900954771),(1440,563016481593065532),(1441,1008927826257715356),(1442,47832715681823),(1443,1094477525197996179),(1444,15168258157),(1445,1040440927074992270),(1446,102816284008602),(1447,68727597703193),(1448,75264524646614667106132162),(1449,96768768458795),(1450,4464621025928226742289),(1451,576514084456497177),(1452,102816283836555),(1453,6715330968503584210960),(1454,5866744739803985289270),(1455,6457126115808912064572),(1456,576522878871633967),(1457,68727597416501),(1458,14315123789751940145186),(1459,932347939015483537),(1460,8412728729037172129949),(1461,68917073725758914401157277),(1462,783709904019308590),(1463,851283146058317978),(1464,102816485294234),(1465,124258639757450),(1466,8892398110452433166478),(1467,896312544523829383),(1468,1139540463198052540),(1469,1085463728604979342),(1470,34086941048846),(1471,1139531664621707437),(1472,1049465169229701254),(1473,1040428282691272873),(1474,103366643761299),(1475,1085497266528559277),(1476,34086941073422),(1477,968388282986668167),(1478,1103514961828012178),(1479,873796744135172234),(1480,8929066404873044705419),(1481,8265082710607321956496),(1482,1008889885857620023),(1483,576494841190866969),(1484,1135011021960085660),(1485,1135011021960126620),(1486,427872204525608982),(1487,873796744135131270),(1488,62126098341913),(1489,752135226322731030),(1490,7158124910807975280774),(1491,113812541137055),(1492,9150269659933791608849),(1493,74961296842296063217352752),(1494,576522878401765401),(1495,97315370016827),(1496,9298240001317547622554),(1497,824246153117778006),(1498,563016478036000797),(1499,1040445877024710791),(1500,576494841190801425),(1501,1049465171377447046),(1502,1035947225669755014),(1503,68725852536861),(1504,1121528814205796553),(1505,15168282794),(1506,8892344068353730928655),(1507,391232578466561740325857394718),(1508,3468343704315972804630),(1509,396364601467789343),(1510,132506319167658),(1511,8855148785700199391258),(1512,138554572284028),(1513,76170628643448889009602715),(1514,102266863288378),(1515,100616991817774),(1516,8929034874177625145458),(1517,8412526042313250930856),(1518,9297861645066738319448),(1519,6752296556030845247518),(1520,508960090381344785),(1521,4501523521274766876698),(1522,837768498281513018),(1523,846779545692659851),(1524,7158183480145401471146),(1525,7158183480145401471149),(1526,810742502202261534),(1527,1117025214175510701),(1528,9335169527061367193780),(1529,846779546699489450),(1530,9298248963432396005392),(1531,824254950485901447),(1532,851276548451590279),(1533,842260551761551502),(1534,4612235524109763330110),(1535,4058747620859629396006),(1536,4722803383716721319953),(1537,1026933977020448906),(1538,8264857502583775559738),(1539,101716571013289),(1540,4243188033950035714074),(1541,76473487157030168680571050),(1542,9335169526511208620205),(1543,139103388934314),(1544,139103388950701),(1545,788217356300238983),(1546,842269349196808334),(1547,544999332492337208),(1548,963870387493060671),(1549,1139547611231781052),(1550,33249260505578484384784401),(1551,7600878270131204579382),(1552,1139513522210095274),(1553,833262699832221838),(1554,1017926778034184330),(1555,126456051843135),(1556,819754099772031039),(1557,124258371461295),(1558,100065222320144),(1559,1040428282691043463),(1560,96768768532615),(1561,8892141388779454971934),(1562,76473265980763713637466300),(1563,5829869265508407230494),(1564,132506319184045),(1565,8265100726655300206736),(1566,1085497268139139241),(1567,138549069307934),(1568,76473745668184818457444521),(1569,133051511169054),(1570,72846193360509896266252482),(1571,1139547610761617589),(1572,1139547611097161909),(1573,83568655515672),(1574,139104597450940),(1575,53330005327897),(1576,9150548930945954291766),(1577,1117024664621293736),(1578,74959009283906837427200087),(1579,1008923974476701785),(1580,1117015867252736089),(1581,1121528814205788361),(1582,824239005419749462),(1583,8929233021562488823895),(1584,55314997863460324179689502),(1585,127004197142558),(1586,56524034363536646295732371),(1587,842269899086880907),(1588,3800466176732373311510),(1589,56523739179598271273353350),(1590,52896666536813259746492494),(1591,58639839069350577686372486),(1592,117659958689855),(1593,36874525164759746403885085),(1594,76473598022154291630325941),(1595,576494841123700765),(1596,63227824889878),(1597,563017031415988284),(1598,517961790869987354),(1599,549489737913221194),(1600,70375254491216),(1601,495422350444281870),(1602,7583760431),(1603,8892393607397393285176),(1604,70375254491224),(1605,129757540368588),(1606,15235178663),(1607,576527829895462943),(1608,563017031415988253),(1609,76169189374019990347792413),(1610,9298086833846011830353),(1611,1049465170437791912),(1612,114912791191690),(1613,1049399193229869094),(1614,1876174),(1615,16175112368),(1616,9298194954321929101383),(1617,614091105974070521880817033383),(1618,69521130766643865874161798),(1619,914297800404647962),(1620,62871780211585455974137882),(1621,7158129430351393734795),(1622,131953677189232),(1623,1062973769357050028),(1624,1085481323139948679),(1625,58639654547857848767987850),(1626,8265069165717538734161),(1627,7637740263321761865758),(1628,936862533691826311),(1629,9150675058121249792105),(1630,4624869764775942602002249773301894),(1631,6789226075725204021383),(1632,1116991675178483832),(1633,8486466158035635101830),(1634,1035945575932084363),(1635,8929233055646141317142),(1636,9298249001915302977622),(1637,61360143506397979670143118),(1638,1085491769037635761),(1639,711654513434615946),(1640,96768768712870),(1641,8892393617298770231439),(1642,846779546229465235),(1643,563016481592803357),(1644,1139543211641372845),(1645,76473708765689468830515373),(1646,100616991588398),(1647,68917073748281861346967709),(1648,100616991866926),(1649,76171477310752275358351477),(1650,711654513434509447),(1651,124806650757288),(1652,8412557571359201657000),(1653,564559297457987292910505246854),(1654,9298249016208954138736),(1655,1116978477884440669),(1656,1089956880120168541),(1657,9150675031733708955702),(1658,7490224873471770607772),(1659,873801694353686703),(1660,138554572824763),(1661,8929246549407895470222),(1662,6899906541816393212043),(1663,788223404419457159),(1664,1094478076094898346),(1665,614085967227338116650052075612),(1666,623978908112615043774741471262),(1667,107212988104734),(1668,6899884020519922909323),(1669,72844422247871347634192414),(1670,16711401535),(1671,846779546565165203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2414186831118c1 0x19cc18e87211a0a 0x30de0118c3698c3 0xa9461b821d1209) (w 0x22c4339829b18c2 0xa6e18e872105ee 0x1c9a61bc98307e9 0x87c11c8525178e)) (q (w 0x87410a872f196e 0x64c68587310bce 0x18e4396831119d2 0x95c4588d0d0e6a) (w 0xc74390829b0ce6 0xb9c35f8bb0978f 0xa6c12b8d0b178e 0x95e18e87210ce6))) (q (q (w 0x95c0c98bdf19d1 0x1c84339829b0e5a 0xbbc12bc905063a 0x153a14dc31d0e42) (w 0x1af2173c56903e2 0x153c56f8239140a 0x19cc3968bdf19d2 0x1c8417988b11a0e)) (q (w 0xa6c4828257063a 0x95c68084ff12f2 0x95e18e87210ce6 0x19cc12b85e70e5d) (w 0x1c840ea890484af 0x248212bc257063a 0x1441e7429b88a2 0x2ba439840498092)))) (q (q (q (w 0x28162b5872e9163 0x13525e3c3670e4d 0x18146314bdf889a 0x2bac26e860298c3) (w 0x16fc6038ce695d7 0x341618682f09a03 0x283a56dcadb0aa5 0x324436d4d078bb6)) (q (w 0x178437b814d0b72 0x341c37c84430c7a 0x124450784c70dba 0x312c2ed8ba89a0f) (w 0x54c35c820f0dc2 0x341c37d88ad06da 0x130c50784c70dba 0x137c22186e90de2))) (q (q (w 0x16e46484ba98886 0x2ea65d489fe9a0f 0x1bc400680110dbd 0x2e12685c6f1000e) (w 0x1c0b64d0d8396 0x1c3a24d118022 0x344e3eb8011001a 0x34563ec818f0f09)) (q (w 0xca68bc31d05c1 0x1844874d1990ea 0x347651087a69a37 0x1e72493c60d124d) (w 0x63c4604d1f9442 0x113c63c4d218652 0x1943ee4d238192 0x33c06286ec9a4b))))) (q (q (q (q (w 0x34a632986469a4f 0x34ae35684991151 0x3400880071151 0x230618e88c09a5b) (w 0x34be08081090df9 0x34c626284c70e4d 0x1e1a699c0ff0e09 0x34d669386e3018e)) (q (w 0x1a82696c7f31a59 0x20040068011000e 0x2f660088bd89a6f 0x34e63ca818f102d) (w 0x166269dc4430c8d 0x13341e04d3d87f6 0xd9c03583c09a7f 0x33c1484d418ae6))) (q (q (w 0x351618e82de9a87 0x303a6a3c2270669 0x7141014c0f83a2 0x34fe1b38d3e9a93) (w 0x21426a5c18f12bd 0x10644f34d4d80c2 0x353e191825693cf 0x223a6a8c32d04ad)) (q (w 0x9122e7c5cf12ee 0x195440e4d53836e 0x1d45284d558cb2 0xd9c2b883be9aaf) (w 0x3566307848c877f 0x27826adc1950435 0xe1c2cc8d5d843e 0x1edc4fd836313e6)))) (q (q (q (w 0x1741934d5f8fce 0x358e66485f09ac3 0x26aa6b2c90b0c8d 0xf40e449ab860a) (w 0x58a0e4c203040e 0x74c68440198032 0x3426089889682c7 0x24ca6b3c3950e81)) (q (w 0x1fc430487ed1992 0x35a603989229267 0x862486c06d1219 0x66410d4d6b80fe) (w 0xc745314d6d810a 0x2592531c3010c12 0xc7419b4965863a 0x35c6180864f1adf))) (q (q (w 0x1faa2acc66b0ab1 0x298c394466b90aa 0x19ba531c79f038a 0x191a6b9c23b046e) (w 0x23c45424d75863a 0x27441c183d09aef 0x70c1ac8d5e9af3 0x154a6afc3f70f6e)) (q (w 0x35f62ae8d7b8732 0x18246bfc31d1a75 0x15144e84d818c9e 0x105420d85b506fe) (w 0x123c128849d0936 0x182418e82df0e82 0xe542eb85df0b3a 0xdfc4e94d838212)))))) (q (q (q (q (q (w 0x127424d841b1376 0x1d0424782510922 0xe540848d8305be 0x22343f183f71abe) (w 0x15ac48587eb1afa 0x1edc3f387e50c82 0x177c1808609063a 0x22f46bb859d1276)) (q (w 0x94639487870bae 0x182420dc31d10fd 0x1fb412983010937 0x4dc16f449d8f0e) (w 0x12743944137927e 0x193c19b425184a2 0x94c18e8136893b 0x298c12841379aea))) (q (q (w 0x106c39442518f3e 0x274e2eb88bc8837 0x298e06080fb11b1 0xc7416f81491415) (w 0x13944c042df8c12 0xb744998619038a 0x184418e894f128e 0x94c180864f0c12)) (q (w 0x1e7a499c4ff0fda 0x138a4a3c9d31ae2 0xc0416f49818922 0xab437687ed04a6) (w 0xb7e3c3879f1ae2 0xb7a6bbc2af1ae1 0x13a2128c251128e 0x1745a942df9a6a)))) (q (q (q (w 0xb8618e813b05c2 0x1fa24b1c31d12c5 0x71468b4b538bbe 0x361662c85f29b07) (w 0x126a6c3ca0b1a89 0x1e7c1808251049a 0x33432e449b8e52 0x362e5cb86ec9b13)) (q (w 0x2ac46c89331215 0x1e1c4a3826f014e 0x94624d879f04a2 0x126a137c4cf1b01) (w 0x9bc3f18d8b02a2 0xc043278787063a 0xb82128c2510f3e 0x274c19b426f8c76))) (q (q (w 0x269a24dc31d05c3 0x274c19d49338a62 0x1e7c18e821f128f 0xbe424d4d818cb6) (w 0x18b26c6c65b0f3e 0x9443f88d8f8ab6 0x364e2ad83d69b23 0x1f9c6c88d959622)) (q (w 0x363412887f10f6e 0x36060ab87e31b02 0x36043f58233128d 0x5543f186cb0cb6) (w 0x251e3cf831d02ae 0x26126c0c51f07a1 0x196c19c4d8d8caa 0x365e18e87e31b23))))) (q (q (q (q (w 0x126a6ccc0251701 0x35d224dc70b05fe 0x19544ab4d9b8c1e 0x16743cf89d31ade) (w 0x1e7c4a3870b05fe 0x367617c8332928f 0x367e69a84e90f3d 0x1ca26c7c4af1b1d)) (q (w 0xcea4a3c9471b3e 0x47c2714d9f8cb2 0x31de32d8c769b43 0x365e0ab821f1b2d) (w 0x253a33ac6750cc1 0x4ea281c5ed0a06 0x130408282e3007a 0x140c14980cb019a))) (q (q (w 0x94c306831d0b4e 0xaac31585b70fda 0x1e1c18e833b117a 0xbf417c821f0fe2) (w 0x1f8c32d844305f6 0x1fb430687e30946 0x128e3068d74820b 0x55c08244c18fda)) (q (w 0x55c22141058e52 0x4160828d968a07 0x9be3cf810904dd 0x22f419d857f0be1) (w 0x1fa42ec86350fde 0xc742ad87eb0ad6 0x16dc3cf82510fe2 0x9443f8862b0c5a)))) (q (q (q (w 0x106a137c26f05f2 0x1e1c3f682530c1a 0x363c3f5441b8f3e 0x130432d86590fc6) (w 0xbe43cf82510fe2 0x140c082826f0836 0x251c39482510f3e 0xc746398728820b)) (q (w 0x1e1c3f682530c1a 0xbfc639426f85fe 0x1ca418e81050e16 0x251c3f682530c1a) (w 0x1fb2082c79f0f0e 0x1e1c3cf8253128e 0xab418e828e8837 0x1bb43c387291a6a))) (q (q (w 0x4163cf841b020a 0x1ca418e860f10fd 0x15fe29982948983 0x33432e803d05c5) (w 0xc7409c813b0196 0x198401ec1090c1e 0x1d1c3f287b50556 0x554365413b8f0e)) (q (w 0x1ed401e8661045e 0x4ec19d87470fca 0x1c2c25787e30cb6 0x130417e82ff05f6) (w 0x23c43948787063a 0x1e7c20d810505be 0xf639482510fe2 0xc746c581058292))))))) (q (q (q (q (q (q (w 0x1f8a09dc7870f3e 0x4ec16fc65b029a 0xc744b5413b807a 0x1bb415682df0837) (w 0x1fbc0a68d848983 0x1fc431585b70b82 0x16dc4b9487f84a2 0x251e2b685f30fd6)) (q (w 0x21c10d81891181 0x31644a387d312d7 0x251e37682ad0fde 0x251c4b585d91215) (w 0xab443f87ed029a 0x4ec17c84c10dda 0x1fc401e82df020a 0x13063cf878704a2))) (q (q (w 0x183418e814d1a75 0x25ae3068d7e928f 0x21fc3f684c1128d 0x1e1c08286ed055a) (w 0x4ec17c803d05be 0x87c50b41058f3e 0x5443f1813b8cb6 0x414385879f007a)) (q (w 0x130618e892685bf 0x21fe37682ad0665 0x1e1c18e821f05be 0x1e7c082870b05fe) (w 0x249e119889a85bf 0x126e3cf81050935 0x1fb430682531b0d 0x1c2c17f87870936)))) (q (q (q (w 0x1652082c79f020a 0x126e4b986210bee 0x18ac2e485f91889 0x1f8c3f787eb0936) (w 0x1f9c32d86550cb2 0xb7c12887f10f6e 0x94c6a24105820a 0x126e0a9803c85bf)) (q (w 0x22b422184d70fc5 0x1f9c2cb83d707aa 0x2152310c4910f6e 0x254c4a789478c1a) (w 0x3652639c5ed063a 0xab420d87e70f6e 0x4143c381490dda 0x1e7c12887f1007a))) (q (q (w 0x1f8c2218d028837 0x253c2b5896a9a07 0x1fac68185ed12a6 0x1e7c25781490836) (w 0x124401e82510fe2 0x285c385441b820a 0x25ae10f879f0836 0x1c2c681c2ff1add)) (q (w 0x34ee45e879f0836 0x18826b7ca011ac9 0x1fc463987eb0ab6 0x25ac3cf810504a2) (w 0x1faa310c4431a76 0x1edc3f3857f124e 0x126c365870b05fe 0x34ec31088ad094e))))) (q (q (q (q (w 0x1edc3f3841b12d6 0x41412887f10f3e 0xbfc10f887e8837 0x129c385857f02a2) (w 0x1fbc3f584af115a 0x196c32a86590fc6 0xc743db87e70836 0x9443f887870f3e)) (q (w 0x269a01ec105007a 0x17643f44105837e 0x1fa424b884c84a3 0x106e2b785730fd6) (w 0x126e180864f12c9 0x17b43b68573129d 0x1fc424d8a850c43 0x126e478803d0f3e))) (q (q (w 0x1fc424ec3010939 0x213645e879f063a 0x2134542841b0ed9 0xf43cf84430fc6) (w 0x54c365441b8fe2 0x544376484d844a 0x1fc4363887f855a 0x126c20d8787109a)) (q (w 0x106e3cf803d0eda 0x2d4a24dc8c10fd9 0x7ec46049658ae6 0xb7618e82dc92d7) (w 0x35d2065c0cb1b11 0x183c542c5730cb6 0x35fa639c7e30886 0x34ee2b987e30cb6)))) (q (q (q (w 0xf43b68c730f3d 0x1e7c2ef849a98e7 0x7ec19a449b8f0e 0xc7424d8647063a) (w 0x110c01e876d0f3e 0x183c3f487e30cb6 0x126e3cf88bd18e6 0x126a6bfc5c912ed)) (q (w 0x2d4a24dcc7304a2 0x1db422187e3150a 0x173a5a9c79f007a 0x18a42588b110a5e) (w 0x1fac3e9855b0c5a 0x1edc3f3856f0aea 0x2a143f48b530c8e 0x106c01e876d063a))) (q (q (w 0xbe43f1865b0886 0x1e7c24d82ff0e16 0x94224dc79f0c1e 0x1e7c24d860f1a76) (w 0x1992128c03d0eda 0x18aa24dc06900ce 0x156c2cb45cf8b86 0x1fac36584090ccb)) (q (w 0x2a1610f8227044a 0x2d4e32a831d066a 0x80c11281590d95 0x63c2b9831d05b2) (w 0x215c5a982ff0e16 0x94c49d4203831e 0x9443f788bd0406 0x1e1c01e876d0836)))))) (q (q (q (q (q (w 0x22f45a942d98f3e 0x1db420d82510fde 0x1fb25a9c79f007a 0x1a241b585df0b4e) (w 0x1f9442b818b0cc2 0x18ac2db87e90e8e 0x18b20c5c4af0406 0x34d43944203895e)) (q (w 0x1c2c16c818a8e8f 0xbe417e82ff05f6 0x1e1c3cf88bd16a6 0x94420d803d0eda) (w 0x111c271418b8fde 0x1f9608484c085b3 0x261c31484e51315 0xc7417181c50ab6))) (q (q (w 0xfdc2cc498b85f2 0xc74281864696a7 0x34d45ce86468a07 0xbfc38585030dda) (w 0x94c394831d026e 0x262c3f241378f0e 0x4dc32c87eb0212 0x4de3c382530e52)) (q (w 0x1bb40ab826f0e15 0x175c3f68137055a 0xf43c3879f0c42 0x4de0c582510836) (w 0x62e17f814d0e15 0x1db4426831d0665 0x1e7c09b887f0316 0x183c128803d0f0e)))) (q (q (q (w 0x4de2f1803d8f3e 0x1fb4128c4971681 0x4dc3cf87e30602 0x94209bc7ef0fe2) (w 0xc045a042518602 0x79c0f8855284df 0x106e200889c8667 0x4da281c0871725)) (q (w 0x1d0209bc03d0bba 0x8ec3378ad70922 0xf1410d46218f3e 0xe5431086651946) (w 0x3034485855b0a9a 0xf43f385e70d7e 0xa0c31446218e52 0x41611d81048fcb))) (q (q (w 0x8dc0e68ca30429 0x1f9614287e4909b 0x1f9c2ad884d0cde 0x188457b8958909b) (w 0x110c145879f063a 0x1fac01e87e30cb6 0x165c1eb8c348c43 0xf4082884c90ff)) (q (w 0x9640968120820b 0x83456b82a5028e 0x1f9c11d8d730416 0xf40eb8bb30bce) (w 0x6d403a850284b3 0x19944d3891107ae 0x156c4c3854d04b2 0xf435f85e70fce))))) (q (q (q (q (w 0x1fac09b8621020a 0x1fa2082c03d0bba 0xc742f38959128e 0x110c01e828b0f3e) (w 0x1db408287e30cb6 0xc743078d28820b 0x15cc3f184430f3e 0x4163f781050fd2)) (q (w 0xf209bc4071365 0x27aa082c1050bce 0x6246a445038aae 0x14bc20385988c43) (w 0xf42ee8104909b 0x227609b8b12820b 0xaf44a3c1570dd9 0xc04082831d146a))) (q (q (w 0xc7442a498b8f3e 0xe54505826693d7 0x262c504870b1abe 0x182408287b707ee) (w 0x182418e8d650f3e 0x19ac3cf87f10c9e 0x1fc43278609063a 0x179c3f787e90f3e)) (q (w 0x5444784267807a 0xcdc15e86ed0cd7 0xc043278105063a 0x99c3f887ef0f3e) (w 0x222e15e888a84cf 0xf24c5c97f0e15 0x99e1338a0b8bba 0x1fac2ad83f71af1)))) (q (q (q (w 0x35bc193856b00ba 0x183c18e87e715ee 0x251c3854af78fd2 0x226c19d82ff057a) (w 0x27624a3c655063a 0x15ac48587eb0ab6 0x179c57b49d98fd2 0x99c08285e30fda)) (q (w 0xf43cf87ef0caa 0x35cc3f2825895ef 0x27643f5855b130e 0x179c3f486bf0ad6) (w 0x2bdc3948647007a 0x1fbc32a8105063a 0x1e7c2f187ed0c1a 0x251a12cc03d04ce))) (q (q (w 0x1fbc1338105150a 0x9663cf82590eda 0x962133c53706c5 0x12c1ce42599416) (w 0xaf40c58336928f 0xc74478866b0dda 0x1fbc31b81050f3e 0x41601e85dd04b2)) (q (w 0xcda0c5c04b0665 0x19fc12a4259855e 0x19ae24b882484ab 0x215a33fc063156d) (w 0x7c07c49d9849a 0x2a1611289849417 0x31e223ec1d308f9 0x246c26a4af78182)))))))) (q (q (q (q (q (q (q (w 0x2e4e2988d3c9627 0xbc417b81e90635 0xd041a2843c973b 0x59c04f825498e7) (w 0x9561128894813f 0x2812617c085185d 0x26a2502c7310bbe 0x181c30d4d3b80fe)) (q (w 0xc243844d49892e 0x359637f87969abf 0x208a67fc1d519fd 0x21410e4d6f8c16) (w 0x36161c880349af3 0x2c9c36483db0da5 0x35be3038d6e964f 0x15d46c3c5730fb1))) (q (q (w 0xfa4226881c9b13 0x2f826c5c4d709aa 0x292c6c34be1894a 0xab450c4a4b8c8e) (w 0x14d412085989b0f 0x2c943714d8f87f6 0x32436e4b2592de 0x1b826cac4351a6a)) (q (w 0x346884d978642 0x15846bd4d11830e 0x44006811a9af7 0x15341a58b349b47) (w 0x182c58d86a8966b 0xd8c2b2862c9b4b 0xc346964da79622 0x15cc4374da98622)))) (q (q (q (w 0x36ae2ad881c90df 0x21c26d6cac71041 0xabc4304daf86ca 0x2f664048bd890c3) (w 0xc926d8cab70f21 0x2c9c26c4325844e 0x36d61888cd89b67 0x36de2ba856f0fb5)) (q (w 0x36e636b82af0d85 0x36ee19c8337044a 0x1dba6dec6ff0f21 0xc844844dbf8642) (w 0x1de451087749b83 0x125c6404dc38ed6 0x371e24b881e9b8b 0x102a6e4c4970db1))) (q (q (w 0x125c39b4dcb875a 0x373e023811a9b9b 0xbda6e8c0ff0e25 0x1fb26e9c75d1a22) (w 0x96439a4dd58c0a 0x196c3f14dd78e3e 0x16a631d85a89bb3 0x1cda631cc630e5d)) (q (w 0xc5c66c4ddb93c2 0x37760dd824299b3 0x191c19381fd13c1 0x13c42f74ddf8c1e) (w 0x71464145ef89ea 0x37864ce86ba9907 0x185c30d83a30d4d 0x1354240859e8d4f))))) (q (q (q (q (w 0x378e02e8b888b3f 0x379632d83230675 0x34226f3c4990e29 0x11343a64d09822a) (w 0x33960018ce49bd3 0x34126f5cac70d51 0x48a6f6c00d19d2 0x191a6f7c003000a)) (q (w 0x37742c94df19ade 0xabc6f24ddd8b2e 0x37ce17f86ba9bcb 0x2e4a430c65510c1) (w 0x44c4544b938482 0x193c6ef4df5822a 0x11342fa4ddf8646 0x2fb26fbc65b055e))) (q (q (w 0x19ba5f6c30f0616 0xabc3ef4df98616 0xabc6604dfb8f0a 0x443564dfd835a) (w 0xce26ffc00d000e 0x443554e018642 0x16aa701c00d000e 0x381e1298e058832)) (q (w 0x91a704c8750c8d 0x79c6884e0b8aca 0x14fa707c1bb1c1b 0x183c44f453f82fa) (w 0x38463078720913f 0x384e30686091045 0x384c3d786050f55 0x385630386d89c27)))) (q (q (q (w 0x1cc270bc6070f2d 0x38663d48791168a 0x1eaa70dc6ff0e55 0x1bda70ec60b0c1e) (w 0x183c3bf4e1f8c16 0x191c227859e9c43 0x387c323459f818e 0x380e4028e029c47)) (q (w 0x1f7a712c3671025 0x1eb2713c6eb08ae 0x4b43164e2988ae 0x1b5c22b86b89c57) (w 0x135426b8e2707ba 0x1bec22b88249c4f 0x38a671486e49c5b 0x3252717c4a50e2d))) (q (q (w 0x38c626c84d5092e 0x371e6e4886b1b8d 0x389e71384971c59 0x38b637d844f0fe1) (w 0x38c2717ce2f1049 0x246c5a04e279c4e 0x38d622786f29c67 0x32ba71bc11105e5)) (q (w 0x260c6624caf8ab6 0x38ee2f388369c73 0x2ac2557caaf1031 0x1eba71ec4970212) (w 0x10bc2ea4e3f8212 0x1f741ee86d48bab 0x17a42ee87ee9c83 0x12fe25f881a9c87)))))) (q (q (q (q (q (w 0x33aa722c1d90aa9 0x33ae0068187000e 0x1ea2723c60f0f39 0x21dc3d34e498c1e) (w 0xd2c42e48778f5a 0x1eaa1b9c3731392 0xa0413649c98212 0x393670986469c97)) (q (w 0x1d82727cac71035 0x1c3c6ff4e518c0a 0x394e41b8df09bff 0x1faa72accf50aa9) (w 0x1e7a72bc6f5089e 0x2d0272cc6e5089e 0x21dc3724e5b894a 0x349669286d490ef))) (q (q (w 0x32da02dc1f500b5 0xa2c6ca41f5810e 0xb8e18e82e2996f 0xefa553c31d154d) (w 0x54422143bf8992 0x2af625d8abc9b2b 0x282223bc35f08ed 0x29c66a4a0986aa)) (q (w 0x30762ba8c1c99ab 0x3502044c32b0111 0xc7c5cb44c98992 0x20ee190883a972f) (w 0x336a488cc9f1221 0x45c6324cdb8302 0x279e30589e698cb 0x15fa279c4f30ab1)))) (q (q (q (w 0x15d4192455986b2 0x15fe6d28e1c864b 0x21ba542c3211509 0xca4430486f8652) (w 0x35063058e0690c3 0x17ca442cc9f1109 0x19242f845f38ca6 0x261618f89849b4b)) (q (w 0x362a266c4cd1791 0x12ec35844bd897a 0x2f2612b8dd68d63 0xb9213cc5ef04f1) (w 0x12ec56342e58c0a 0x11de1aa84768977 0x24fa2f7c32b1a85 0x19346a4493f863a))) (q (q (w 0x15661a985589a87 0x2a12192c6590649 0x18ec1d04a858caa 0x31de18e8c768743) (w 0x13324c2c6551309 0xd6461d44cd865a 0x7ae0f58d109877 0x34ac44b8be30d51)) (q (w 0x2f8e08c80fb099e 0x12dc1ab83ad13a1 0x6143168629085e 0x352651087d49a57) (w 0x1cba695cd2b17e1 0x183c3624bc7978e 0x375e65d85f49b17 0x335a521ca430f3d))))) (q (q (q (q (w 0x40438c4e078606 0x397e24f87049cbb 0x68613e81a10549 0x1fec3fc8e330ff9) (w 0x39862f388149c67 0x15a2639cc730f69 0x4043884e6383e6 0x399e0c988cc9ccb)) (q (w 0x14a2734c25f02dd 0x33b2294c2a501a6 0x371c60b8bf509b6 0x1b1443587a089b7) (w 0x2aba6e3c31d0f52 0x11343d04e6b8ad6 0x15c43ed479f8f3e 0x191c414c8291026))) (q (q (w 0x27ae4f588169cdb 0x2fa2737c7ad103a 0x31e267cc1d519f2 0x16e437d4e71889a) (w 0x39d66ba87ac9ce7 0x39de3fa85710fa9 0x331273cc5710fc1 0x11343f84e7b80fe)) (q (w 0x8341e74e7d8ffa 0x2d543624e7f8aa6 0xe825aac6e50f42 0x39e440c43a1892e) (w 0x3a0630787a69cf3 0x3a0e3d4856b0f4d 0x3a163fb856b0fe9 0x19bc660844d1a59)))) (q (q (q (w 0x3a2630687a89d0f 0x20743f5844d0fed 0x3a3630687ac9d17 0x3442747c79f0f59) (w 0x15ac40b4e918396 0x2d543d44e93903a 0x2ba43d54b558f5a 0x3a563d787a90f4e)) (q (w 0x15a274bc557110d 0xaf46424e9982da 0x3a7635586df1d37 0x1aca74fc2bd0dbd) (w 0x365c2678321057a 0xc3c17646b39ca6 0x26a410e824b053a 0x46403d81d318ce))) (q (q (w 0x1ec08c814702c2 0x133c62c84db1d3e 0x21ac00a44db8d66 0x31640a58b1298cf) (w 0x136e6a784db099e 0x97c0708c650549 0x2fd44358cec9627 0xa9c0a380750be6)) (q (w 0x136c58980e1022e 0x133c62c832304ae 0x7545d844db8d66 0xb9c56f4c6592f2) (w 0x31946f888ef03aa 0x7cc5c24c6592f2 0x7542a785691be3 0x1acc4bc84db18ca))))))) (q (q (q (q (q (q (w 0x29ec0a5870489b7 0xc8c3d78b5504ae 0x136c2678c59063a 0x29ee1808d428d67) (w 0x39ac5aac81f19da 0x31643598e950c8e 0x178c26d8e13099e 0x7c448f44db8bd2)) (q (w 0x1fc10c8553079e 0x1a82359c1d70736 0x1dda632c6ab0ad6 0x1b04380877d17c2) (w 0x24140a781490642 0x1a8457488a68d83 0x36458988d10d52 0x2ba63608d4f01e2))) (q (q (w 0x36458988d10d55 0x2f86078832304ae 0x1b0626d86c115d2 0x133c2f483211231) (w 0x2c4c4688c5c9233 0x2464191825701b2 0x136c07886c1089a 0x2ec2574ce530d83)) (q (w 0x1b043234bb188d2 0x2ec262ece6b1ade 0x37c43554bb183a6 0x2ec40ea854f0ad2) (w 0x25e45748c5d1763 0x25643028e7c98bb 0x17a43f44ced8bd2 0xa2c6764df18ad6)))) (q (q (q (w 0x33b46f8864699db 0x2ba45d884cf089a 0x178c4bc86c118ba 0x1b1411989368d83) (w 0xc8c12b8937829e 0x2052574c31d0f52 0x191c2b588190742 0x136c3608ae91c26)) (q (w 0x136e3608e9516aa 0x2ba622685e90209 0x136e2f186c109b6 0x1dd42928a4f1b2d) (w 0x53c48246c18642 0x246419086c10a0e 0xbcc1888dec8a0f 0xbdc14e821c8d83))) (q (q (w 0x234408c807b149f 0x2e9c5d24b5583a6 0x3a7c52286a09763 0x1d40b046df8dbe) (w 0x45c17881470626 0x1b7c12f80e118bb 0x319a36fc4cf16aa 0x36458988d1029e)) (q (w 0xc8c12b86df01e2 0x2c4c46888968dbf 0x113462c80f101b2 0x95c36f85e9099e) (w 0x141e26d85070646 0xc7437282bd10ed 0x1b7c0a78dc68dbf 0x141c1918257099e))))) (q (q (q (q (w 0xc7449b8e288dbf 0x141c36f832304ae 0x58411c82128a0f 0xbdc3608313053a) (w 0x74c08c807b18de 0x201407086ab001e 0x1aac12f8c5c8dbf 0x95c5f086df11a2)) (q (w 0x1ea419083230eee 0x136c267831d0a0e 0x1b7e03b81468a0f 0x73e36081cf1bd9) (w 0x178c64282bd1c45 0x1b062838033106e 0xbda25dc4bb1029 0x26d43b847779906))) (q (q (w 0x21de2838033044e 0x26d4178825f1bd5 0x24de2f18033044e 0xbcc178825f02d9) (w 0x20dc43b893697c3 0x140c2a948778a0e 0x12ec026804f0066 0x21dc28388370bc6)) (q (w 0x1aa43058be28977 0x140e08b81110bd2 0x97c68786210a51 0x15fa294c2270236) (w 0x191c15385290226 0x26d42f18033190a 0xcc11385e30a06 0x141c41b88770976)))) (q (q (q (w 0x182c3ee44bb8d82 0x141c2f18e4e8a07 0x15ea25dc4bb106e 0xfa46c5806f80de) (w 0x183c39f452987aa 0x1b062f18e1c8c43 0x141c25d88370c8e 0x21de08688628977)) (q (w 0x20a249bc1d3149d 0x13ec0e74a4f9986 0x74c61b854f0326 0x74c17b826112f2) (w 0x15840498412839f 0x8641e7883300a6 0x75c1cd855300fe 0x14a472340539052))) (q (q (w 0x87c74b409387b6 0x24c29285890b06 0x73c02986471d02 0x12ec28384db099e) (w 0x98628386468127 0x14a602385e9149d 0x13c2f189790aa9 0x24e0498583809a)) (q (w 0x293e0ea825f05ed 0x304070883f0e5d 0x178c47b483f8ad6 0x3176653865e97c7) (w 0x2f8c62e805d0e35 0x1cbc2b588290212 0x20a4082883f11b2 0x1c6e5278e830ad6)))))) (q (q (q (q (q (w 0x160626c85810675 0x98463285e90e35 0x98604984bb0a0e 0x1c6e30585e30d51) (w 0x98438d8a4f0d81 0x191a130c0930976 0x2f7c3f4483f98ca 0x215438884990bd2)) (q (w 0x141c049883f0226 0x2f8c62e483f84c2 0x2a7442987d900f2 0x98457480fb15fa) (w 0x12ec41f88550fd2 0x1604323483f8a0e 0x20fe2f4883e8b03 0x440c98c070549))) (q (q (w 0x153c186831109f6 0x178c4bc81d5170a 0x1b04429c0a50156 0x24c130883f0e36) (w 0x191a049c4bb09b6 0x2f82029c4cf00a6 0x14a432342618626 0x38446c8e6c8a53)) (q (w 0x141c26d80530d56 0x3922360c0930976 0x12ec03d8147126e 0x36ca360c6c10126) (w 0x3a2c0a388d900ea 0x1b0435585e901c2 0x1b0604984bb099e 0x2b7c4d483330495)))) (q (q (q (w 0xbfc53086f5029e 0x46408787a90e26 0x2c0278047009a 0x2ba426a471b801e) (w 0x1c6c355811710ee 0x1aac4298e488e37 0x1c6c360483f8b06 0x1b0604984bb0a0e)) (q (w 0x24c3558a4f0975 0x214e20c8cac8e37 0x214c43bcd6118b9 0x17a408488290fd6) (w 0x24c3d486c10e62 0x14c38d86c18c8e 0x14e26d85070976 0x1aaa0e7c1cf1c91))) (q (q (w 0x14c0e78e49149e 0x14e04984bb09b6 0x73e02985070a51 0x1352294c5e91d15) (w 0x14a4360811310c6 0x14c0e786ab099e 0x14c41f80930a0e 0x14e04984bb09b6)) (q (w 0x20743bd832110a9 0x2082049c053102e 0x316435881cf8bc6 0x12ee3f780c101b2) (w 0xc8c39a85e911a2 0x205c2b58647099e 0x136e0498053103a 0x31643ef8075058d))))) (q (q (q (q (w 0x38407888d9028e 0xc8c39a85e91626 0x1abc163c647099e 0x207440b856b09b6) (w 0x14c737809300a6 0x141e03d887a8127 0x73a294c0e111b1 0x24c02981cf8c16)) (q (w 0x1eb453688208127 0x1eb2360c60f0c16 0x27ac3d6471b8c1e 0x136e029881d09b6) (w 0x15ac08b8c8f0e69 0x136c357881d102e 0x14c737809300a6 0x45c08c86ae8127))) (q (q (w 0x14c0e7809289b7 0xbcc5e68b9880a7 0x25e40ec898705ee 0x261c71340938bc6) (w 0x52c4bc81d91c72 0x14c2f180930292 0x1c740fa8cc4839f 0x191c397800b0ae6)) (q (w 0x1ccc2268a210e4e 0x73c12b872f0e52 0x28e20e7c5e90bc6 0x24140198d89026a) (w 0x8ec10c483f826a 0x33f427d800d107e 0x153c4c18e39179a 0x73c029809303b2)))) (q (q (q (w 0x2942049c5e312f2 0x17a404941cf80da 0x68649e81a08127 0x2f841908a8309a9) (w 0x20fe6e080131232 0x1c42429c0930c8e 0x2abc64482610932 0x1a843f48013089a)) (q (w 0xcc2f488530ae6 0x5ba41fc093107e 0x75417b85550696 0x25e441f8853949e) (w 0x10e2049c5e30126 0x3a3c0a384190182 0x95c283807b020a 0xc7443a87ab0646))) (q (q (w 0x38e43ec483f899e 0x25e432385730aea 0x24c41f85e91a32 0x113473d8e30907f) (w 0x10942a84875820a 0x75c1cd807f079e 0x73c2f48874884b 0x25e441f81d7130e)) (q (w 0xd8a0e7c09300a6 0x178c0e7483f933e 0x261c0f48cda839f 0x94440c4875995e) (w 0x15cc3d38815120b 0x25e443a8d191c12 0x24662f180530126 0x16e46a1832f182d))))))))) (q (q (q (q (q (q (q (q (w 0xcbe18e87ab0f5e 0x347a43bc10910ed 0x1eac19182570a52 0x113418e87a70e7e) (w 0x1aa412888a6926f 0x29bc3d742518e7e 0x1a5c53d499f889a 0x21dc6e649eb8fc2)) (q (w 0x14a426ac41909aa 0x1134128857113d6 0x246449b8647133e 0x24140498105039e) (w 0x21de0498105133e 0x113443b8a6f1045 0x86a43bc093020a 0xe7411d819319a6))) (q (q (w 0x2b5c45c8af30022 0x29d4482c55b0a9a 0x261c2a6834b02da 0x113443b8c0d0ab6) (w 0x24640e78093020a 0x1eba049c97900a6 0xfb441f41cf8e9a 0xc0463d487786ba)) (q (w 0x24de24b85b91233 0x24e2f185e90125 0x28e611d81930429 0x1c52536c55f165d) (w 0x76422682611522 0x35bc3e4898712b2 0x182c14589791c3a 0x24e04980530bc6)))) (q (q (q (w 0x9864c381e9195d 0x1e72537cabb17c1 0x2c1253dc7a70ae2 0xe2407c4a838502) (w 0xbfc68b4389870a 0x2a766ea87f09523 0x31ea557c11317b9 0x10645324abb894a)) (q (w 0x35bc35488a7112e 0x25e423480fb155e 0x34244c587ec94cb 0x17a45328e7d089a) (w 0x24a4c5c093099e 0x3932532c97908d2 0x13544f5432f865e 0x1d3440c88230ae2))) (q (q (w 0x384c4cf8bdd021a 0x2994128832f020a 0x2ba42f480931316 0xd2c0b642519316) (w 0x156c4c384690a9a 0x261c1748d2a865f 0xcbc08989790ab6 0x24c02984cf12f2)) (q (w 0x113453a432f84a2 0x17a40b68105120a 0x11a42a68b2f0696 0x24c2ad898710ea) (w 0xcbc029825112f2 0x13c023865e8127 0xcbe1c488ec84a3 0x24a1c4c2830631))))) (q (q (q (q (w 0xf141ce40938bc6 0x262e1fd806e89ab 0x191a4cfc07914a1 0x15cc19086af0d82) (w 0x27ae04988170ef6 0x27ac28384bb119d 0x12ee04984cf0d5e 0x1dec2b983211b59)) (q (w 0x29462f18093102e 0x182c73a8571058d 0x24c40b85711042 0x294429487df0bc6) (w 0x1aba163c0930976 0x1f7a25dc979084a 0x205c36084bb14fe 0x27ac35782c71a9e))) (q (q (w 0x12ee2f1809300a6 0x15cc1638d4f158d 0x24c41088170ef6 0x38f439a46c18bc6) (w 0x15342488d6693d7 0x27ac4128dab120a 0x106442987ad14da 0xb1c39a85790fde)) (q (w 0x14c36084bb0016 0x24c410860b12f2 0x110a163c5e30bd2 0xaf441d44bb82a6) (w 0x8740db8e908d83 0x270449449058436 0x156c4bf88a49253 0x284c65883f713a2)))) (q (q (q (w 0xaf42f38959108a 0x5440a68a0f0e16 0x28043f784bb0d96 0xa2c22188f1116a) (w 0x1cba25dc4c30bba 0x131c39b49eb898e 0x1cb6263872c94a3 0x12ea532c4c50fb5)) (q (w 0x324c38244bb8bd2 0x21c5d84a758c7a 0x2abe0e982f694ff 0x29d653a88f918f5) (w 0x1cc2582c4c70d39 0x131c38e4b2f898e 0x2ec626386dc8e3b 0x110c5eec8ad09c5))) (q (q (w 0x21146f986c497bf 0x22c43994be3866e 0x29d2458c4c70e5e 0x131c3994a758c7a) (w 0x31762f488f0982f 0x319e1a4834b0795 0x2c1600780131609 0x14415082f70209)) (q (w 0x12ec128865f028e 0x320e62e807d0986 0x209c082825f0eed 0x14a402e8077141a) (w 0x14a62618641028e 0x284c29481170209 0x130c5d984bb112e 0x12ee2f48c5d1906)))))) (q (q (q (q (q (w 0x14a6322863717c5 0x12ee25d85e91401 0x118c22d8461107d 0x16e453a477787ee) (w 0x2c2c43b8b32904f 0x29d60ea824290ef 0x2c8c4c38a7d0376 0x54c25381050cca)) (q (w 0xfdc2ee88771376 0x22d462e84bb0886 0x178c4bc84c30f6e 0x283c15e892090ef) (w 0x22d42218447147e 0x248645284c30f6e 0x5342488c910e15 0x332450489211376))) (q (q (w 0xfdc31e85dd0fde 0x1fb462e84bb0886 0x21dc45285e30986 0x13e427d85928977) (w 0x12ee2f484ba90ef 0x2802490c2a105ed 0x13143f044bb8976 0x12ee2f484ba97c7)) (q (w 0x1b222bdc07d0af5 0x131438446c9898a 0x380262ec925098b 0xebc5864c83844a) (w 0x12ea586c46313aa 0x30449f44bb8bce 0x153c174862c991f 0x24ae2ab892a9927)))) (q (q (q (w 0x1c7a656c0c5127d 0x2ec2661c4bb098e 0x26ec223846512ea 0x34c447884430c6e) (w 0x305c48385b91986 0x179416c88b092eb 0x241c478844312ea 0xd2c1cc89d485b3)) (q (w 0xd242ae89d49163 0x22c445589f313a2 0x1c824bac9bb08c2 0xb6452844c7898e) (w 0x2ec62f288f085b3 0x17c4662c2af1985 0x27ac292863719db 0x305c52885b91762))) (q (q (w 0xb641fb8b2f120e 0x23c42ed8d310886 0x2c160048b0485b3 0x138c22d846111cd) (w 0x2b2267ec44306fa 0x27ac29286410c6e 0xfdc59789071762 0x2c1467e83d50886)) (q (w 0x23c469882d90e5a 0x2ec44f58525138a 0x2cbc31b8907198a 0xb644788cfd07ee) (w 0x34c4221872d160a 0x1d1a16cc8f10bb6 0x17844784747996e 0x22ac4e842d985b2))))) (q (q (q (q (w 0x2942455c3a90762 0x18dc4568b1d13be 0xfdc16c84910c7a 0x34c44788b050e5a) (w 0x7546ee49c58886 0x131c179854903a2 0x4c40ac8c7b0602 0x29445e984b90b72)) (q (w 0xfdc16c84910c7a 0x110c582872d13aa 0x34c447889cd06b2 0x83404888ea939b) (w 0xf444e68665130e 0x27544e2835906da 0x34c422183f7151a 0x13b460b8b050e5a))) (q (q (w 0x16e467648eb91e2 0x110c31b88ad14a2 0x1494582872d05b2 0x278c528472d965e) (w 0x33d24e2ccc50c6e 0x7542a789cd8c4a 0x149431b85f093c7 0x2b266908cc294a3)) (q (w 0x199c2c283a30b11 0x116434c869b06a2 0x20ac441815d01de 0x133c3208637105a) (w 0xb64257837f0986 0x29442de85bb09ea 0x1e45978525138a 0x110c6628ac90e3a)))) (q (q (q (w 0x23ac396836d07a2 0x241c60b85e513d6 0xd462638d3111e2 0x63c28485a10519) (w 0xe8e66186410c8a 0xd441d189e30e39 0x33144e284af14a2 0x110c396836d0796)) (q (w 0x13b460b8d3105b2 0x27ac4758b2f0a4a 0x137c48388f10bca 0x23c42f082d90886) (w 0x1ea216cc8f10bb6 0xb640a687131326 0x2f8a1a8c5290886 0x27e21d1c645176a))) (q (q (w 0x1166004800f0026 0x131e3228565190d 0x131c27ac84514c9 0x53426289f70746) (w 0x27f44b781530d92 0x275416c84650976 0xe8e22189f508b2 0x2c92262cbbf0989)) (q (w 0x12ec22184c782a2 0x2dac62e450985b2 0x27f415784430c8a 0x2f7c5f189f70976) (w 0x28044fa83a308b2 0x8a611482d88747 0x19140a88b251249 0x116616c84bb0886))))))) (q (q (q (q (q (q (w 0x2a4a294c8250e2e 0x83c4e583750a92 0x161616c84bb010e 0x2fd436c8c910d75) (w 0x39c22245898c7a 0x20d22d0c2d906ea 0x22ac4e885851076 0x2f7c2c485e50c6e)) (q (w 0x54459283a30452 0xb640a681530976 0x178422184e30922 0x5340a983508b0b) (w 0x2a4c0ea844305b2 0xb640a88b25010e 0x168449484bb0886 0x54c2c281e5069a))) (q (q (w 0xb640a884bb164a 0x17944bc844309c6 0xe8c1148bdf0bc2 0xb640a68bdf0a52) (w 0x7961d182290886 0x21dc36788451c05 0x7940c2817f0306 0x110c0a88153164a)) (q (w 0x10fa0f2c2d90976 0xd3622183a31162 0x179415988831001 0x1e3443b86f11c06) (w 0x6140bf8183101a 0x7942238465069a 0x3a620f2c4bb0886 0x11643f8434d82ee)))) (q (q (q (w 0x22d438587b717be 0xb640a681e50986 0x116438543a38886 0x130c16c8443029a) (w 0x10b4572443f83ca 0x22ec3228d9508f6 0x22d421f88a5115a 0x12ec45984430f6e)) (q (w 0x794261863705b2 0x178455241e58746 0xb64271814d0972 0x280422181e508c2) (w 0xb640a986c909ea 0x34421d1c4430a12 0x14dc1788d050622 0xd6c4478875130e))) (q (q (w 0x13b421080af1436 0x2c9425c84450bc2 0x5340a981450286 0xdb4271820f07a2) (w 0x12ec322863708c2 0xb640a883a306b2 0x2832210c1e50886 0x18dc1b7820f1076)) (q (w 0x54450782b30746 0x110c0a986cb1166 0x130c21087ef03ca 0x283221fc2d90976) (w 0xc4417842d385a6 0x21e41078243022e 0x19941c3853713de 0xf41a9888f1962))))) (q (q (q (q (w 0xb640a984bb0986 0x211450944598886 0x17ac2bd845909eb 0xacc1d184b9087e) (w 0x22cc0f28151141e 0x1b2c0a687ef0976 0xb64261842102a6 0x83c169443f8886)) (q (w 0x1b2c21f84e3070a 0x283c15983a302a6 0x79422182d902a2 0x10843f784bb1166) (w 0x341c40c41e58986 0xd360b8834c85a7 0x20ea1d1cb250675 0x176c5004421855a))) (q (q (w 0x29d222cc1e5087f 0x153c2c981bb03ce 0x249445245098b2e 0x54c32285090ab6) (w 0x53438584bb007a 0x13d4261844305b2 0x1adc4c486cb055a 0x54c0f284c30bb6)) (q (w 0x110c16c81511752 0x5345df870a89eb 0x12ec45982ad0986 0x13d41be8151141e) (w 0x14a622182d903ca 0x176431383ab1661 0x276c29487f10bf2 0x116426188b50f6e)))) (q (q (q (w 0x79427a84e306fa 0x17640e141e58886 0x79426f844286fb 0x11666ca82d88757) (w 0x1aaa27ac41d0889 0x2a4a294c1170232 0x1f141b1458583a6 0x32449f4589900a)) (q (w 0x21122ddc2b30b43 0x13145f145bd855a 0x53425d89fd0566 0x27fc4fb82d90886) (w 0xbdc0ec816c898b 0x131231ec4bb14be 0x130c01e443f887e 0x209a262c4bb0bc2))) (q (q (w 0x1abc45386ad093e 0x1acc49446678d52 0x79421f83f907ee 0x199c25d8443164a) (w 0x110c16c814d098a 0x1e9444586f08ccf 0x247a34cc80d1022 0xf0c2e8854d0302)) (q (w 0x28405684450866 0xf41fb81210282 0x53426f84bb0986 0x110c0f284e105b2) (w 0x17460418146815b 0x2794222469b81ce 0x1a6c33380e3083a 0x130c01e843f05b2)))))) (q (q (q (q (q (w 0x110c0f284e10976 0x199c23480ac8ccf 0xd8a056c4c5087e 0x8a427680ad0d32) (w 0x110c21f83f107d6 0x12ec261803d03ca 0x12ec261803d0bb6 0xb6407184f4815b)) (q (w 0x7541738996898b 0x2c941e28a1b09eb 0x18dc27685db159a 0xfe41f584bb0c8a) (w 0x10fc0f2844307ee 0x16f436540ad815a 0x2b437687871426 0x10fc1fc83f70976))) (q (q (w 0x116426181e50886 0x10fe2ad8c8a815b 0x27dc57c8a6507fa 0x2b40f284ed0bb6) (w 0xb640a986c91402 0x199e22c89ff0886 0x2aac49d892b12ad 0x1edc3f38a13023e)) (q (w 0x190431b859d0bc2 0x199c1fb80ad07aa 0x190626181e50886 0x199c1fc83f706a1) (w 0x110c16c814d03ca 0x11642ed84bb164a 0x1a6664980ac86a3 0x15541e184290889)))) (q (q (q (w 0x2c9408f86450c6e 0x11642ed8b0d0976 0xb6445c81e50282 0x110c33380ad09da) (w 0x152449a816c8283 0x50c08b86990282 0x199c27682d908d2 0x18f41e184c48283)) (q (w 0x13b40f282f30aaa 0x10a616c86670d36 0x5b407189e50989 0x50434d842903b2) (w 0xb64586811f06a2 0x22e4320866703ca 0x8a422180ad0756 0x16f43c340ad8cce))) (q (q (w 0xfe436583f71426 0x12ec221866703ca 0x2b416c8d950dda 0x50632380ad8986) (w 0x7963288649103d 0x8a6324864b1039 0x2a5a16cc0ad0a8d 0x3142744351815a)) (q (w 0xd5c1ac84b48757 0x110e0568c008853 0x35d222ccd5d0b2d 0xeb443e44b5815a) (w 0xeb41d889d08977 0xea419984ba8763 0x13160568a2c8987 0xac6158818d0521))))) (q (q (q (q (w 0x20922a3c2330da1 0x2b424541e583ca 0x16f632a87de8917 0x366a09cc0ad0271) (w 0xd5c5a14637815a 0xb6630782d88c7b 0x2092320c4611159 0x1f82322c64f0caa)) (q (w 0xc845b046479abe 0x79611481e48ccf 0x1cd43ca80ff0111 0x22605686f90e2e) (w 0x454089816d15bd 0x1a6611d8d5a8453 0x150a244c0ad0911 0x44c0b84543836a))) (q (q (w 0x3ec5be46c9822a 0x1c763278bd08d9f 0x2fa2396c1d302d9 0x209e19b821f05f2) (w 0x1e42415c0ad1495 0x1b12416c813031e 0x1ac5be483580c6 0x21f60568d28908b)) (q (w 0x1fda413c8270675 0x2742441c7fb10c2 0x222e3a4855b186a 0x1f7a452c5350b25) (w 0xee426b46978d2e 0xee6056848d015a 0x10da09ec0ad0279 0x2b426c4437815a)))) (q (q (q (w 0x4fe056813e89af 0x123226cc0ad10d5 0x2b421d448d815a 0x10f6056843c8877) (w 0x123a21cc0ad0871 0x2b41de448f815a 0xeee05683ba877b 0x21421e0c0ad0781)) (q (w 0x2b447d4851815a 0x22ae0568a4690d7 0x2b1a459c0ad17f9 0x2b425148b5815a) (w 0xce05680328947 0x2b7200dc0ad0035 0x2b457e48bb815a 0x23c60568d5891d7))) (q (q (w 0xb9247dc0ad1535 0x2b442742e5815a 0x241e0568d4c909f 0x377a48fc0ad14b9) (w 0x2b42cf4929815a 0x24ae0568a368b3f 0x28ba42ac0ad10a9 0x2b46394935815a)) (q (w 0x24e05680929327 0x1602029c0ad00a5 0x2b41634581815a 0x5bc011821c815b) (w 0x2fda163c25f053a 0x100c06f49c58046 0x37e3e48809115a 0x208a4f1ca8713b5)))))))) (q (q (q (q (q (q (q (w 0x26ec06f89e58c9e 0x17f41b449eb88e2 0x27921b4c3f713b6 0x70c1b489bb115a) (w 0x20242ed85d913d6 0x138a4f5c3f70f92 0x2f7206fc47101be 0x289a4f7c8090f92)) (q (w 0x278c4f749f58c72 0x1f2440480df115a 0xefc4ab40df93ca 0x1ccc03185d9102a) (w 0x27ac3ee85ed029a 0x278e20486d507aa 0x17403289050065 0x2f6418c81b1077e))) (q (q (w 0x162c2b386030506 0x18e44ab86270c56 0xf543ee88090bda 0x22b42e485d9102a) (w 0x102436a840313d6 0x1f2440489fb08d6 0x2df2032c0df13c6 0x1944f240df81fa)) (q (w 0x34d43a3871e80cb 0xefe32787f08363 0x10e23a3c0c90871 0x193c3cb49058362) (w 0x279632786fa93c7 0x27ea4f5c64f1031 0x20424f7c34f09ee 0x193c3e848118c9e)))) (q (q (q (w 0x27e624f835093ef 0x10ea4fec0c90875 0x193c3f049ff86ca 0x157c19985969403) (w 0x283e3278736941b 0x10f2509c5d700c9 0x28cc3d34a1b86ce 0x28b637987110e5e)) (q (w 0x28be10c80250345 0x180a51bc36713f9 0x366410c4a4796a2 0x13a46994a4b842a) (w 0x368c6e94a518272 0x299655f87ea94bb 0x320253ac1d51ca9 0x8cc44a4a978922))) (q (q (w 0x199e17c8666912b 0x382a54dc4970885 0x1744284abf87fa 0x2b264f08822958f) (w 0x1de2566c9250e29 0xe542444add9076 0x22ae1ca88aa95cb 0x2e1a57cc3d51901)) (q (w 0x2e2438a4afd8ace 0x2c362b78140960b 0x15d40a04b1d9036 0x2052598c7dd165f) (w 0x3443544b438bb2 0x15b40a04b5181ae 0x4645ac4b618fba 0x2e1e157879296b3))))) (q (q (q (q (w 0x38725d4c00b1955 0x35bc216862b0626 0x206c2ad8d6e9763 0x18b46b74bb589b2) (w 0x1fe40a586d5176a 0xc4c6b74bb5829a 0x2ed670e8447176a 0x174367893105e5)) (q (w 0x216c31f839d07a2 0x2ed43998e1d0626 0x20245d88363070a 0x1584316485b8f92) (w 0x3874189885b1263 0x17e43a5485b9ade 0x17e631582f10502 0x18aa3a5c63f1089))) (q (q (w 0x25e417785d90d46 0x1d2c0198c2503aa 0xd8c1c580270fba 0x3ec31f87c91012) (w 0x44c35489310bf2 0x1ccc6b783130bf2 0x38745d8885b176a 0x35bc18987708bf3)) (q (w 0x17e62fc8e1d022a 0x1bda351c3211255 0x1bda3a5c2bd029e 0x20843bc814f1d36) (w 0x9762ad825c8ee3 0x2b6a422ce9b1041 0x161c2ab832d072a 0x379a42dc56d077a)))) (q (q (q (w 0x111c0a08a8b0bf2 0x10ac190856f0cb2 0xbe415e83348bf3 0x11b431588210dee) (w 0x89c2fc87f908d6 0x10b421583210cb2 0x17e44b9881a8bf3 0x1fb2215c42b085a)) (q (w 0x1dc36a44498892 0x2a8c26b87dd07d2 0x24ae22b89568bf3 0x321c551c3a709a9) (w 0x255c4b7855b0a9a 0x3bc2ed895909da 0x1e4a4abc3210fda 0x17e440d4adb9742))) (q (q (w 0x51c32d800b12ae 0x17e649587ed01c6 0x322c5ec893312f1 0x30d41fd830d0622) (w 0x156c3328d930802 0x89411386d51036 0x35bc3e48809043e 0xc4c38a49579c3a)) (q (w 0x320461a84991763 0x1f2440483d5080e 0x2efe2ec8820976b 0x2f462f287ed089a) (w 0x11345efc5e50fd9 0x153c35b8a7c97c7 0x35bc2b18e1d03a2 0x1a8e2b786a297eb)))))) (q (q (q (q (q (w 0xfa41e880730da9 0x1fe432b8c8107aa 0x2c7c5f84bf786e2 0x2c7e2ad8c5b0c52) (w 0x4f406281550ded 0x2ff63bc81351aa2 0x19741b684490cf9 0x174033806907a2)) (q (w 0x26c3c986d517fa 0x2f841ea83e907c2 0x2fdc6448c8102da 0x4b458f881b0cae) (w 0x12443ab87c7100e 0x2c441bf84af0ff2 0x76418987c91012 0x30821bfc1d50ef2))) (q (q (w 0x11264048bd919d2 0x8724dbc9b7028d 0xa8c0728cb3194a 0x2d5461242a38bce) (w 0x1741e04b1f8d7e 0x2fde1ea83ba96ab 0xfd25fec44f1911 0x1fc0b74c018332)) (q (w 0x29417b4c179af2 0x106421e4c2184be 0x8540c5821c98bb 0x62e0e9829d19d2) (w 0x84a14cc29905ed 0x75454942139736 0x122620c848898e7 0x74c4d48c150019)))) (q (q (q (w 0x324e67482f69923 0x2e72652c0c905a9 0x32ae12f8be10342 0x2c620f80bf0161) (w 0x23aa05fc19918d5 0x137c1e8441f87aa 0xdd40a183d0996f 0x33162768c249987)) (q (w 0xff423b8531107d 0x2c8a676c35706ba 0xa0c315426784ce 0x341630f873499fb) (w 0xda2684c23b0065 0x191438e881113ee 0x11c4231837d1146 0x19144fb89db07fa))) (q (q (w 0xda638e88a31022 0xefc22388711425 0x228c38e864508c6 0xda423183bf1942) (w 0x19142ec88a30c8a 0x175452343698c9e 0x2bea2eac17d036e 0x1554048864f841a)) (q (w 0x10642488ae5079e 0x2d4c4fb85d50c66 0x20444dd85d912f2 0xfdc3228a130b3a) (w 0x1756451871d06d2 0x1222408c39505e9 0x175429981c3072a 0xfdc4dd84910bb2))))) (q (q (q (q (w 0x1c7450989f70c66 0xefc1b488a30c8a 0x12261d4839c86d3 0x33c4f28151141d) (w 0x278c21e88a30192 0x17644f583670bba 0xefc20c83691402 0x228c322871d1426)) (q (w 0xefe07d82e286d3 0x3600680071979 0x18e448f44d389a6 0x264022805a8bab) (w 0x176c1b44045879e 0x196c696405b8c8a 0x196c32c87f686d3 0x5fc0c183688c8b))) (q (q (w 0x196c3dd471d830a 0x18a418883689147 0x153a4f1c05b188e 0x156c1338d930c9e) (w 0x12ac456836d07a2 0x319c3bb89bb094e 0x23946aa83f710ee 0x16c27685e50bb6)) (q (w 0x2bf454089788c9f 0x16c57d8243130e 0x1eb44c2877e93cb 0x18a4186874113d7) (w 0x25e467386bf0b5a 0x83c10688df130e 0x87c24889e5181a 0xe542c9853707ae)))) (q (q (q (w 0x26cc1c189f307a2 0x21dc63389bb115a 0x16c6aa88e507ee 0x279632a87ac87af) (w 0x16d44fbc6551041 0xf5a20ac4150832 0xf5e02d8d550ab6 0x3442500c6590b11)) (q (w 0x172430181b70fca 0x79c2c8858f12ee 0x16c1fb871d1146 0x165429a89e2941f) (w 0x2a0632c881a93c7 0x328632c84190fd5 0x32f616582c91a21 0x346632c88f10f51))) (q (q (w 0x346438981010f51 0x12444e583950cb2 0x346602d8645095e 0x41468c86591c31) (w 0x217c3c84d1983aa 0xcc4e186591026 0x138c2ec85dd1a32 0xf5c32786390c6a)) (q (w 0x217a68cc645038a 0x18e431a80331382 0xa0c06a86029a3f 0x347c0ea831902fa) (w 0x17742ec87911026 0x16c44481c507ae 0x2d143d448898cb2 0x53418987311a3f))))))) (q (q (q (q (q (w 0x19643f588890f22 0x177431385490c9e 0x16c2e484a70c56 0x19141f883eb1402) (w 0x2822444c3d71a32 0x316c4bb8363048e 0x142450789e29a33 0x15341ca83511142)) (q (w 0x2c44456870d0d6e 0x34642e489730922 0x193c1eb865b18b6 0x16c444855b10b2) (w 0x327c50788769143 0x22261eb88891142 0x228643b83f70e39 0x278e301858b1869))) (q (q (w 0x261a507ca2f0429 0x22241eb805b0d6e 0x348632d87f8945f 0xda2694c55b00b5) (w 0x16c316894b15fa 0x34c64bc89869a57 0x158c699c6b70a9d 0x34d602d83d71112)) (q (w 0x1ea26a1c6591c05 0x16dc56a879113ce 0x14e430185dd15d6 0x350c32c87eb0b12) (w 0x12ac25388891a6a 0x16c1eb85d71502 0x193c517864509c6 0x176457280d48a73)))) (q (q (q (w 0x14e40be85cb0c06 0x18cc2eb8a811942 0x138c24883d70c9e 0x356517864500b6) (w 0xbbc54087510f51 0xf5c13d82830bae 0x1fac06a84911112 0x12bc32c87130c9e)) (q (w 0x28bc02d864509c6 0x2a04650843c84f7 0xe4c2eb80c906ca 0x6f40df87910dea) (w 0x9ec70182c50596 0x193c32c87eb0b12 0x138c25584a707ae 0x35402d8a2f0c8a))) (q (q (w 0x9ee2ee83d6837b 0x2f3a165c99d0e61 0xb343d481510202 0x17742eb8c0b0f22) (w 0x5ec0c0864500b6 0x6f432c87eb0e26 0x16c27184af01aa 0x191444483d70c9e)) (q (w 0x23144e040d5945e 0x18e43158d9d043e 0x129c1eb85c91112 0x16c0a886f5055a) (w 0x3541f883eb1402 0x28bc32c87910c8a 0x1c4c13d87910596 0x28bc32c864f0fd6))))) (q (q (q (q (w 0x1e441898d1e837b 0x196402d85dd0c56 0x1fac0de814d0e62 0xf5c2e4864f0cb2) (w 0xfac500805b094e 0x28bc32280d507e2 0x6f6164860281ab 0x9ee6aa84710c89)) (q (w 0x9ea165c6551981 0x9ee06a805b1616 0x1be2166c6550d5d 0x41426583938caa) (w 0x10b40ae862b0626 0x2ae446f8363147e 0x193c31c807f00fa 0x319c456805d01aa))) (q (q (w 0xfdc450827b00b6 0x10643a343d791ca 0x177c2f388210f2a 0x1954223846d0df2) (w 0x55c02b85968997 0xd8c23d8565076a 0x132c3f74057915a 0x3541eb80570caa)) (q (w 0x319c1e7864f0386 0xfdc450827b00b6 0x2afc1b1405791ca 0xfdc2358c670386) (w 0xed4451837c876b 0x35413d88a100ae 0x1bba1bec05b0c9e 0x111c32d897d0e8e)))) (q (q (w 0x3764690841901aa 0xfb423385ed0c9e 0x15c1da837d1146 0x193c06a827b1142) (w 0x15e02b85d700b6 0x19141bec3eb1401 0x193c13d846b071a 0x15c6aa80d50c8a)) (q (w 0x15e02b8d550bb2 0x28046aa846b0c89 0x35402d83991666 0x15e02b834b04f6) (w 0x1c6c655101a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,68915929865478614002499726),(8,1026919682631073939),(10,657604719695413264),(12,10847144907794660253719),(13,98531217830747915955060808),(14,807170154911494033511581073480),(19,114363102478471),(23,7305734908138730094727),(25,11677450286),(30,117660227911766),(32,7895990143215137570841),(34,586846450401634976841080094856),(36,114363102224523),(41,74962256289190918019350625),(43,125358218281089),(45,2064513),(50,9187568552323432063090),(55,114363102011531),(68,9150404802564007854200),(73,74961887142613322904313953),(79,282270278373146871828672757766),(86,74961887142624318423302241),(88,40213487833089871499438319610413367443),(94,65289853400927223210492040),(95,56524034363536646295699598),(101,117570471175457090184601610),(106,118761148514433),(111,279255614570602510),(118,963870386017198219),(120,12416393279),(121,14564114495),(122,563017027590438943),(123,851278747542053002),(130,14362820694),(142,102265185861787),(143,8412728724089973891266),(155,1085497268072161425),(156,34086941048854),(157,97313289101341),(158,34086941016078),(159,279240221072211982),(160,70376932360254),(177,842270998598623371),(181,873790146729820294),(182,873792345753075846),(183,873796743799586950),(184,124804368777350),(185,14905419600110310195234),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(197,564557181948514960797456326795),(200,12027736546106405347334),(207,119309226336310),(208,467997858884264306003884032134),(209,1035927981128999046),(210,1035927981531652230),(214,819754099772031030),(216,963870386419859479),(218,128104850071694),(222,9187577554574280925337),(225,69521130771167260737863874),(227,1342097980676988938),(228,737845511161783546451987890214),(231,1135009367189028922),(237,837765199746654346),(242,138555110064257),(245,1067478468093370536),(247,1085481323207401670),(250,932341339932188702),(257,1139540463197847709),(260,33249260347934903093248014),(263,936862535235526815),(265,623978908149531051570102501518),(272,14905419600110645796898),(276,58639802126322834567553158),(291,1121528814205984976),(292,131953275027600),(296,8486466158036507517062),(298,576493740806627345),(299,10603716638),(300,576527276918145079),(302,1139543211641364637),(304,9335137993064728445102),(305,4722875446807511826479),(306,1094478076094660755),(307,626470506071762924596371144873),(308,1089973376620331187),(309,1089971177462849682),(310,1089973376486105234),(311,563016481593065531),(315,37178785752499914044407826),(316,21270163250965454503833656164096737346),(317,113812943536257),(330,72846340947976033335263408),(332,842274847426166938),(333,4612231017210057261081),(337,529900905883468770265670017166),(344,4464575970687882436630),(355,480377259277109102104450097290),(357,1116991675178483841),(358,1116972981198831745),(360,14429921343),(361,623991297536010052495511093277),(362,544998782669103126),(364,50583038287903),(366,549472143847866410),(367,4501523500931586908186),(368,73450139567777776748970044),(369,549471593488007194),(370,563013182924111934),(371,1135039062660751530),(378,63228093325386),(402,508966138030972975),(403,3959676942),(407,569517102945257196904988704902),(409,13557440685),(422,9298239983722609852550),(424,50582501416989),(436,1008905284121591937),(437,23757373539),(441,69823878775441777262977166),(444,1035945575865450695),(445,1035941177416278150),(446,72543851166588953641418881),(447,5132048859503676069333632507854879),(449,132506990485703),(452,851282596570955932),(454,136353334558849),(457,136349643448344),(459,1486230763086635018),(462,113263389532298),(463,569517707961641409315949715604),(464,37783396492999086425514072),(465,9150404799263593185328),(469,32439284260889),(472,74962293182703810289180872),(473,7600770212331275804806),(476,38690127733175009847926810),(477,495439944778072134),(478,495439944778072078),(479,698125016411553834),(480,495439394686681102),(492,616563056637836130814403346626),(495,8929151952371149840465),(503,8412670175645416308881),(506,102816082608270),(511,8412728724089973784721),(519,1080987069898670224),(520,6862900434533848842270),(522,74962403845126360071331923),(523,124807925784691),(525,8892357580805304238225),(527,114907086069848),(528,576490992027508753),(530,1085491768903196811),(531,133055739748507),(532,138553499295945),(533,9335142491718163513391),(539,48384350765126),(540,48384350765078),(541,48384350666774),(542,47834259308566),(543,1139543212044173516),(544,127008626122806),(545,576514084792033297),(548,626470806790395641032617558130),(556,1085497266528034875),(558,927841586246377526),(559,8412692696941886718105),(563,9187505488733100589209),(564,15167873163),(567,1026942225639678146),(571,1085495068646342861),(572,1139544860908757149),(574,846779546028187787),(580,121509860958346),(581,67076383981594),(582,67076383916058),(583,67075712827418),(589,122406174417886809864421391),(590,68723637968952),(592,8892380109248801398926),(593,70376462598203),(602,70376932360251),(604,138553297805468),(605,132505983885488),(606,74962255829776474208657425),(607,8929305058264664997967),(608,517946946456313882),(609,132505983885485),(610,563017031013376062),(611,1117016414861123641),(612,3800421135787424604191),(614,43433863667734),(617,72846193220876314833387662),(618,941364485930737802),(619,70375254458448),(620,62128917250065),(621,9150427321111833264248),(627,23757471843),(628,3959676950),(630,1859799),(631,8597119600884155211944),(633,33853944681719847509622818),(634,9298240001317547663502),(641,133054732394574),(643,7932924206644854997131),(644,8892393617298837430416),(645,4058752127206894788655),(651,128106460790951),(654,41875550232383128860478830525384286350),(655,109413622153383),(659,2454431560583041301546289728946210),(660,8855279415932480438384),(661,1049465718582927530),(669,4722911482202070376473),(670,1117024664621465768),(671,1080992019110232245),(672,1117020816129196200),(673,9150666052577034363022),(675,1035907086716551217),(684,9187564041576979701936),(692,1135039062660710570),(699,15053047628335000698926),(701,114363102126219),(703,8929070894726830407803),(704,38690127742182208834093112),(705,126456119386251),(706,69520134529876093897367686),(708,1080980472493310064),(719,38689684948261346463703065),(720,4243142982560129671193),(722,549502933931933783),(724,522480786143371314),(733,4464630027627574779929),(734,136353267327054),(735,102816753819818),(739,557137701925101506208675774598),(743,1139544311153205436),(744,932332544376094855),(745,9150688575525389566132),(746,581007784720646161),(759,391843957598109727),(761,544999333096521784),(764,42041744103533529745487805517538910233),(783,9335174030106943537182),(784,837749804301860987),(795,8590835771),(798,123160135016604),(800,76472970819354333613318338),(802,16107962497),(803,1135020366264647741),(814,14351864145614343323654),(815,8486466158039661658246),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,139104395854000),(819,103912439685167),(820,2271889873848535090615370251567138),(821,1135043453593067613),(822,14499591248083033849922),(823,963869287847886934),(824,14610325770565971460142),(825,12215107647),(826,10884029392041627942946),(827,11031603344631304355874),(828,247603725590029681966163705866),(829,2711851),(830,14315123807345938333762),(831,391856601981771793),(832,80273610948675),(833,936862535436583047),(834,14462751817976295047214),(835,139104395796679),(836,3187043),(837,14942313105852063088706),(838,68725986779184),(839,3187015),(841,8744783628215627874498),(842,4169432588351288246319),(843,9298276038911934242894),(844,1085463728806281351),(845,968387730009702535),(846,711649014735487006),(847,3252579),(848,1035908187906162790),(849,8188207151),(850,134706483789994),(851,174245343525695840191992633337432903319618),(852,1089951383434608754),(853,1080944184179867760),(854,702641815480746012),(855,1116972981198831736),(856,517967289367846934),(857,1135039061385666699),(858,136355079839911),(859,2040035),(863,1859767),(864,576527275911225361),(867,68723436617776),(868,1022419930287661190),(871,85216312156174),(879,932332544376094865),(895,47832447049754),(909,136351925100664),(910,15369764993),(918,7158178969948368552070),(924,1085491219147604103),(925,819735405792378934),(927,837749804301860922),(928,50582501416991),(929,15838961803),(930,927821796849270862),(932,16980418748),(933,8928940283738889011257),(934,8389402712),(938,4464548965584940433487),(940,7932919694248597602358),(942,1026919683100868776),(944,1135006073687965820),(952,74962329823952440323358833),(955,5132046386344455527119172654457026),(965,932356186829086859),(975,8265105217604838694970),(1010,139104060121269),(1032,111608148492375),(1043,58639802121816484214194232),(1044,131956832059503),(1045,8486430085806564032559),(1046,8855473083357954695207),(1047,139102986395821),(1048,113813010628689),(1049,113813011112078),(1050,6862837357200896417807),(1051,131956831797359),(1052,33247747651866065744683025),(1053,70372502659089),(1054,9150621011629736509529),(1055,5132063720829625326867595944067266),(1056,9150666047626010296409),(1057,113813211979918),(1058,9150674994349507731481),(1059,1008908577555079195),(1060,66524614721561),(1061,12215238719),(1062,1085494517279621265),(1063,70376126660667),(1064,2080555022),(1065,68311208714765065155330182),(1066,576527830096863294),(1067,66524144877606),(1068,1933507),(1069,316946805163296326203885215758),(1070,68916778559838786648817806),(1071,33249260347934903160397866),(1072,66528037232687),(1073,1080949679992873053),(1074,436896996570619935),(1075,1080949679992578107),(1076,6973711533054597242934),(1077,68727195156542),(1078,12483739711),(1079,463901001410535438),(1080,63227824889926),(1081,252231819058208793),(1082,76473708765689471380701358),(1083,16175112400),(1084,8965991420966902775942),(1085,968374535870169230),(1086,549505682375450686),(1087,76473450484243692709707952),(1088,4169459590705384341542),(1089,9150666047622251733039),(1090,72846340956976084891861126),(1091,129754184671371),(1093,76473708761179822694613180),(1094,563003283695140895),(1095,139104396050640),(1096,1085497268139466959),(1097,139104396001482),(1098,576522878737178641),(1099,963850593868234838),(1100,55011991501149145550733358),(1101,70372771192880),(1102,5132046388157954950503711359869073),(1103,16912957563),(1104,132506520772737),(1105,15033983105),(1106,1121528814205796521),(1107,1134987379708313724),(1108,1008886590141939808),(1109,111608819581010),(1110,9335079445721964413122),(1111,544965794837291033),(1112,8412728726839155613899),(1113,563017031751680062),(1114,70376462598206),(1115,68916704763853643288092819),(1116,16980418780),(1117,68725987016733),(1118,1117010367546572857),(1119,9150593984536427307062),(1120,517946396499173414),(1121,1117015865104793657),(1122,932341891634380959),(1123,4722929496602459209788),(1124,7490202348875288789131),(1125,716150965162065966),(1126,102816149790886),(1127,788217356300238987),(1128,842269348257251467),(1129,74961296806245824178077742),(1130,129755929600175),(1131,123157516910655),(1132,932341340804694166),(1133,133606502359210),(1134,1013423729169260689),(1135,136350046101534),(1136,968388282987126926),(1137,136353804197974),(1138,16644833409),(1139,626472622208469602207538938050),(1140,1139547610761887961),(1141,66526963761232),(1142,1035945575462789254),(1143,131956831969391),(1144,50582501416986),(1145,1040432130981970062),(1146,1035941174596984862),(1147,1089997560506671187),(1148,138548934582331),(1149,70377133686846),(1150,1035930179346415677),(1151,1089973374874959933),(1152,842269348726947979),(1153,1135002774078464046),(1154,64684246675877801038110802),(1155,25840603807761),(1156,783706608773414958),(1157,1035945575864721494),(1158,842269899086766219),(1159,4058499894839288782862),(1160,9150670557827942449320),(1161,846779546565255338),(1162,132505715417264),(1163,6510280733),(1164,563017031415988283),(1165,138553498763357),(1166,13557538989),(1167,355818457503285265),(1168,842273747041992855),(1169,1040445877024571527),(1170,68723637944349),(1171,576522878737408017),(1172,68723436544031),(1173,513463689807577113),(1174,102265051635847),(1175,833263249520951440),(1176,139102986543292),(1177,1139543212379472041),(1178,549502382632525850),(1179,4612235524110098899003),(1180,131949046661206),(1181,7651246166),(1182,102816753819802),(1183,517946396499173398),(1184,15369633904),(1185,8892375592454631850127),(1186,9298275992726473170974),(1187,113263389532303),(1188,752161617823416390),(1189,139104060407989),(1190,136354944974934),(1191,8053899350),(1192,16710942806),(1193,16711041110),(1194,136355750281302),(1195,1089938737439580207),(1196,7651115062),(1197,806178421851078678),(1198,936862532081139847),(1199,4464503913093844484121),(1200,279253416017076246),(1201,53199193063047703353057306),(1202,1094492364644991023),(1203,97315369500732),(1204,103912439267384),(1205,34760712756848120325087279),(1206,8486322025257252348046),(1207,136349642858551),(1208,129755929501835),(1209,139104597450972),(1210,614091105678909126246164725967),(1211,8892357580805304344770),(1212,16242229475),(1213,4722929499901061333051),(1214,123153356161078),(1215,68727597850653),(1216,123709555343453),(1217,15167774859),(1218,8120623152),(1219,139104396001450),(1220,16710811702),(1221,132505043869835),(1222,96216797241383),(1223,5276264235128024588330),(1224,576494841123766301),(1225,14361845782),(1226,136352528539703),(1227,102816149790862),(1228,4501523521823851372599),(1229,8744333213820420489264),(1231,1085481321395208337),(1232,1117015867319386169),(1233,130303873360014),(1234,103915594293390),(1235,139104396050608),(1236,96218677321870),(1237,15089999657227509891106),(1238,70372435558425),(1239,1085481323139809415),(1240,139102985756733),(1241,1085497268072218825),(1242,103912439267376),(1243,67707483566623862532800662),(1244,96218878623886),(1245,1085491220020134095),(1246,932332543839166510),(1247,7416487435123968778406),(1248,131953073455153),(1249,131951059410991),(1250,824254950485975175),(1251,932336942758183047),(1252,1089973372055707675),(1253,936862535503962271),(1254,626469296887589799997283221660),(1255,1080963428250878096),(1256,74962293209726508034818248),(1257,1094492369409720377),(1258,8412728726839155589314),(1259,851282596235452572),(1260,98414411309094),(1261,9187505493132019597506),(1262,4612235524110098907218),(1263,71633577741666679998275676),(1264,8389091376),(1265,344407132494863229838164023287323135803576),(1266,136351925149754),(1268,1049399193229639718),(1269,1116994974383554608),(1270,96218408804491),(1271,1085492319867273425),(1272,932356186829086879),(1273,1085491219147604166),(1274,581012182767190041),(1275,136355683246194),(1276,68724443275293),(1277,8892357587952331268290),(1278,396364600662482969),(1279,109407313256470),(1281,1094477526070542490),(1282,1094506661450473502),(1283,139104060383445),(1284,1035945575999725773),(1285,65288783413194361027068039),(1286,132505111445677),(1287,8486322025807343861928),(1288,819708464468508697),(1289,1121528813466951794),(1290,1103503417425625244),(1291,70372703993885),(1292,8254881848),(1293,463918595878543382),(1294,553996086655246361),(1295,1139544312226742453),(1296,517970587902730319),(1297,6715263390866586460175),(1298,133056142303399),(1299,391847254522282009),(1300,68725986902042),(1301,9335151512112900833489),(1302,69520097528291110731694167),(1304,1022417731398590602),(1305,391845605254864921),(1306,66524614721592),(1307,3800425643785434095641),(1308,1085468127255675049),(1309,896269658066968598),(1310,8892393607397863047224),(1311,8412728726838417309849),(1312,134702725243050),(1313,9150548933144977547322),(1314,4464621029226963206169),(1315,616567892931491473280401424568),(1316,114363102093451),(1317,8597218666330316988586),(1318,626472924403031017717950513346),(1319,842273747377537171),(1320,837755296758882326),(1321,139103389212877),(1322,936862535235395729),(1323,569521335144991680368236626114),(1324,53332220043293),(1325,436896997308817433),(1326,68915671611059932532818076),(1327,1089975025887764626),(1328,544988885387018265),(1329,932341340803653655),(1330,72543444946354481026818077),(1331,810743601982406719),(1332,544999334170386520),(1333,1022377595532795974),(1334,1117025214175502509),(1335,58639839069354977142194310),(1336,1049399193229869126),(1337,4178656753193337445729113929236614),(1338,8338775100862745526428),(1339,36573806464478319221088278),(1340,103366643802266),(1341,1035941176476033082),(1342,1139547061408456877),(1343,7637740263871517638790),(1344,133057014145138),(1345,139102986346675),(1346,66524144853009),(1347,76473745654662473696542925),(1348,544997684231815238),(1349,6510313560),(1350,132506319446221),(1351,932332544376094859),(1352,549471592951029786),(1353,8486322025257252274310),(1354,4058752127208774099023),(1355,121504625598544),(1356,4462635249165255837419295248351370),(1357,576529478290366481),(1358,1135040161366630486),(1359,576527829425578046),(1360,68724979916829),(1361,114912589373578),(1362,9335142504911968256201),(1363,68723436568605),(1364,1139544861982859477),(1365,1139544312227045589),(1366,355818457503318033),(1367,842270998598467723),(1368,549492487027834906),(1369,391847254522306585),(1370,1139547609687875765),(1371,47832447049742),(1373,4612235521360111566877),(1374,53331817357341),(1375,9335174030110903509197),(1376,1022384193407967314),(1377,73146911988722182323912850),(1378,69521130771167260804972683),(1379,9596821526),(1380,1135040154655219760),(1381,544983389170819097),(1382,8928926761944420433976),(1383,132506721845421),(1384,6752292044734167334958),(1385,1139544860908806301),(1386,8929070911221921120426),(1387,139104395952309),(1388,6715331001493094449206),(1389,8929043849487350882329),(1390,8929007828386980495377),(1391,7158129430352400441490),(1392,6899902026121131114550),(1393,1103448986633388114),(1395,76473450443706893184426066),(1396,837770144125821017),(1398,113813011087375),(1399,139102986281117),(1400,8929066404872709161106),(1401,9335169527061703000269),(1402,4381495706021261461097490666356870),(1403,83020846137431),(1404,114907555831900),(1405,797232803033186448),(1406,1139543210836074669),(1407,1013427025824710702),(1408,1090003616613032137),(1409,9335169527061367455956),(1410,8928926755893616566286),(1411,123706736353343),(1412,129757540491469),(1413,139104395927753),(1414,576527830096527407),(1415,4464621029226963197977),(1416,9335079443521531822237),(1417,6899911046515867771027),(1418,1022384193340588082),(1419,114363102503110),(1420,1139540462862213293),(1421,103366643654795),(1422,73148867100368275818135599),(1423,927844339857875103),(1424,76473265980768111952462018),(1425,76473450466229296280797378),(1426,136351656902713),(1427,1080977169931051089),(1428,1139544862049927341),(1429,76472823227382396752470203),(1430,1139544862318100653),(1431,576527827814826031),(1432,73147612721771263568625711),(1433,9335137994166119268546),(1434,8707890147764991549640),(1435,1017924578943811722),(1436,932325396946477102),(1437,138548934877277),(1438,9335169526510806311126),(1439,64383048328715367900954771),(1440,563016481593065532),(1441,136905438937190),(1442,47832715681823),(1443,1094477525197996179),(1444,15168258157),(1445,1040440927074992270),(1446,102816284008602),(1447,68727597703193),(1448,8928940288138948984946),(1449,1085495068646301872),(1450,644075225155715142),(1451,576514084456497177),(1452,102816283877515),(1453,6715330968503584210960),(1454,5866744739803985289270),(1455,6457126115808912064572),(1456,73147612721771263569043518),(1457,68727597416501),(1458,14315123789751940145186),(1459,932347939015483537),(1460,8412728729037172129949),(1461,68917073725758914401157277),(1462,783709904019308590),(1463,851283146058317978),(1464,102816485294234),(1465,124258639757450),(1466,8892398110452433166478),(1467,896312544523829383),(1468,1139540463198052540),(1469,1085463728604979342),(1470,34086941048846),(1471,1139531664621707437),(1472,1049465169229701254),(1473,1040428282691272873),(1474,103366643761299),(1475,1089971173502894137),(1476,34086941073422),(1477,968388282986668167),(1478,1103514961828012178),(1479,873796744135172234),(1480,8929066404873044705419),(1481,1085494517682217105),(1482,1008889885857620023),(1483,70372771160089),(1484,1135011021960085660),(1485,1135011021960126620),(1486,9298001285247925452954),(1487,873796744135131270),(1488,62126098341913),(1489,752135226322731030),(1490,7158124910807975280774),(1491,113812541137055),(1492,873795096478441611),(1493,74961296842296063217352752),(1494,576522878401765401),(1495,97315370016827),(1496,9335142476323255894044),(1497,824246153117778006),(1498,42041744306580481455317324802957394017),(1499,1040445877024710791),(1500,576494841190801425),(1501,1049465171377447046),(1502,1035947225669755014),(1503,133056410091634),(1504,1121528814205796553),(1505,15168282794),(1506,8892344068353730928655),(1507,8486430102296889712670),(1508,9150404802562128052254),(1509,396364601467789343),(1510,132506319167658),(1512,1089998111067873369),(1513,76170628643448889009602715),(1514,102266863288378),(1515,100616991817774),(1516,1089970077414260850),(1517,8412526042313250930856),(1518,76472970819351584230146242),(1519,133056410042454),(1520,58639839069354975732777094),(1521,8929264529717450252377),(1522,837768498281513018),(1523,846779545692659851),(1524,7158183480145401471146),(1525,7158183480145401471149),(1526,6973711525362110013470),(1527,1117025214175510701),(1528,9335169527061367193780),(1529,846779546699489450),(1530,16241762427),(1531,941312800562167878),(1532,851276548451590279),(1533,842260551761551502),(1534,576514084792098841),(1535,4058747620859629396006),(1536,842273747377438855),(1537,1026933977020448906),(1538,8264857502583775559738),(1539,101716571013289),(1540,4243188033950035714074),(1541,76473487157030168680571050),(1542,9335169526511208620205),(1543,139103389049005),(1544,139103388950701),(1545,788217356300238983),(1546,842269349196808334),(1547,512565815771121345115649622159),(1548,963870387493060671),(1549,1139547611231781052),(1550,3800466176182080364561),(1551,7600878270131204579382),(1552,842273747041968275),(1553,833262699832221838),(1554,1017926778034184330),(1555,126456051843135),(1556,819754099772031039),(1557,124258371461295),(1558,100065222320144),(1559,1040445325188653191),(1560,96768768532615),(1561,8892141388779454971934),(1562,76473265980763713637466300),(1563,1017916331868340363),(1564,132506319184045),(1565,1008923428546789520),(1566,1085497268139139241),(1567,138549069307934),(1568,76473745668184818457444521),(1569,133051511169054),(1570,72846193360509896266252482),(1571,1139547610761617589),(1572,1139547611097161909),(1573,83568655515672),(1574,139104597450940),(1575,53330005327897),(1576,9150548930945954291766),(1577,1117024664621293736),(1578,74959009283906837427200087),(1579,1008923974476701785),(1580,1117015867252736089),(1581,1121528814205788361),(1582,63227757641750),(1583,8929233021562488823895),(1584,1040418383730794526),(1585,86869069840414),(1586,8855473063568490938479),(1587,13960339651),(1588,3800466176732373311510),(1589,56523739179598271273353350),(1590,52896666536813259746492494),(1591,58639839069350577686372486),(1592,117659958689855),(1593,8486344547104015368326),(1594,76473598022154291630325941),(1595,53330273763357),(1596,63227824889878),(1597,563017031415988284),(1598,517961790869987354),(1599,549489737913221194),(1600,70375254491216),(1601,70372771094545),(1602,7583760431),(1603,8892393607397393285176),(1604,70375254491224),(1605,129757540368588),(1606,15235178663),(1607,680106769611423799),(1608,68915671611061580860604555),(1609,68915671624570731549229210),(1610,9298086833846011830353),(1611,1049465170437791912),(1612,114912791191690),(1613,1049399193229869094),(1614,1876174),(1615,16175112368),(1617,614091105974070521880817033383),(1618,544998782669348889),(1619,914297800404647962),(1620,62871780211585455974137882),(1621,343036863428467489912269571095365558550662),(1622,4243016880121228550169),(1623,9335137993064527020204),(1624,1085481323139948679),(1625,58639654547857848767987850),(1626,8265069165717538734161),(1627,1013431426086387854),(1628,936862533691826311),(1629,9150675058121249792105),(1630,9187505471138766872729),(1631,6789226075725204021383),(1632,1116991675178483832),(1633,7933036814227725312135),(1634,968387182133108874),(1635,8929233055646141317142),(1636,9298249001915302977622),(1637,61360143506397979670143118),(1638,1085491769037635761),(1639,711654513434615946),(1640,96768768712870),(1641,8892393617298770231439),(1642,103366643605651),(1643,563016481592803357),(1644,1139543211641249949),(1645,9335169527061702738093),(1646,100616991588398),(1647,68917073748281861346967709),(1648,100616991866926),(1649,76171477310752275358351477),(1650,86871888846983),(1651,124806650757288),(1652,8412557571359201657000),(1653,1026919682631073959),(1654,626472622171576114059650023593),(1655,1116978477884440669),(1656,1089956880120168541),(1657,9150675031733708955702),(1658,7490224873471770607772),(1659,873801694353686703),(1660,9298239980426826743983),(1661,8929246549407895470222),(1662,1139544860908789941),(1663,842269348726972551),(1664,8375664084311025746090),(1665,70372704059421),(1666,9335137963375833579550),(1667,4612235524110098858013),(1668,1085464828317253678),(1669,810742502202212376),(1670,846779546028318867),(1671,846779546565165203),(1672,1026919682631098536),(1673,927840490828922958),(1674,8486430115490425069607),(1675,549472143847800858),(1676,616566986052641299475461693634),(1677,4058499894839288782865),(1678,69520097334598938997153850),(1680,133055940403314),(1681,517967289300475929),(1682,8929151952371149299727),(1683,963853886832238615),(1684,16175177857),(1685,72846488503911475454476417),(1686,1008905284121591904),(1687,86871888060443),(1688,1139543762806816938),(1689,16712040618),(1691,1035926881885814886),(1692,9150620988537844391975),(1693,932341341543014539),(1694,1085495067438088337),(1695,33249260460538089728892942),(1696,517967839056322615),(1698,549472143847866394),(1699,4722875423716425531439),(1700,67707446474948190558421079),(1701,36573806464468972835561497),(1703,1294399),(1705,1080965627274182828),(1706,16644964481),(1707,1085463728873529489),(1709,792729753027199111),(1710,11879292987),(1712,9597050911),(1713,623994927707701334441653354552),(1714,9297978736457355091994),(1716,1040445877024596103),(1717,932341891634380939),(1718,932345739992227975),(1719,16913416315),(1720,8389091384),(1721,8892294512816187367510),(1723,68727597391927),(1724,932341341542989959),(1725,139102114128042),(1726,132505044361386),(1727,626472924550663518751311913154),(1728,7674777879852872949902),(1729,770182610516664346),(1730,1049431081818857606),(1731,67623992090649),(1732,126457662529583),(1734,66524614680624),(1735,1121528812259319953),(1736,53330475188272),(1737,139104395796656),(1739,95667712679960),(1743,62126568177712),(1744,68917073743777711762563266),(1746,563016481660272696),(1747,626470506071704371203474423965),(1748,9335061411529963667552),(1751,109409125204055),(1752,8855256872091256086542),(1754,1139543211641364653),(1755,131955220668463),(1756,1116992772810154000),(1757,74960116079538558355341359),(1758,8855256872091256086554),(1759,123156980039743),(1761,73148498516796158119698478),(1762,70377133580368),(1764,1134986277444886544),(1765,8265136755452319170704),(1766,1134993974026280990),(1767,711654513434574991),(1768,1080949679992332315),(1771,5030636814202585928514251344511032),(1772,123159664664662),(1773,1134993971475775518),(1776,5756032717176168505360),(1777,78619242389533),(1778,544988884917157919),(1780,68727597703255),(1783,102265185853575),(1786,8264983604474263158880),(1787,544992736026746935),(1788,64684505060910222651138134),(1789,1117005969499996217),(1790,9150404814659709632569),(1791,810742502202245148),(1792,70372771102767),(1793,1080962878159519856),(1794,549502383035179058),(1795,563016481592795165),(1798,1026919682966642856),(1799,1049464069583937707),(1800,102265185591326),(1801,138554706968699),(1802,138548129783824),(1803,138550679920694),(1805,8264852966545400717338),(1806,16241868923),(1807,133051108515864),(1808,102266796204086),(1810,8855473044873370263623),(1812,9150422813660022513722),(1813,1139540460714565787),(1814,9298122867041077305433),(1815,9298275991627162722397),(1817,76171477310776463539830844),(1818,8486186877131357364311),(1819,846779545692659869),(1821,131953677680751),(1823,1135009369000501275),(1824,8929151952371149709393),(1825,12281905238),(1826,124258371461259),(1828,131953878589552),(1829,1103514962096447634),(1832,9297969755651815989363),(1835,8855401009271242760281),(1836,7896044216647773003834),(1837,4612231017210728382493),(1838,1134992876326314011),(1839,837755300987248698),(1840,133053188816998),(1841,9298240007367478976682),(1842,1035913683047768091),(1843,842273747444818089),(1844,7158178974346951868550),(1848,544998783340699670),(1849,9297843626821280489496),(1851,1035951073422860384),(1852,1135033563760001135),(1853,1035945575932354699),(1854,9298167937122211668057),(1855,8707800065326412341423),(1857,1080990366889271354),(1858,1080990369439408224),(1859,74961665921321318558793817),(1860,1080966173405634672),(1861,9150666047630171045977),(1862,1116994970424639603),(1863,9150593984536695742522),(1865,1117024664419237999),(1869,66528037167129),(1870,72541157644677579078049839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed632c894100ad 0x11ac1da83f706f9 0x3561c6827b01aa 0x15e06a871d00ad) (w 0x1c5a06ac5d911c9 0x177c4fb427b8caa 0xe3632c871286fb 0x1bd21dac6590e61)) (q (w 0x19643f543d78cb2 0x3fc265c9f507d7 0x2afc1c683b507ae 0x138c02d846313b6) (w 0x15c0ad815902a6 0x2441b9453998ce 0xd742b2859708f6 0x26cc590437386ae))) (q (q (w 0x1d1e048885c8c9f 0x1d461b1884d070a 0x279408489f50725 0x10b4315830d020a) (w 0x193c2b382cb0ea2 0x237c5c9837313aa 0x22e463385391aaa 0x56c0a984e300b6)) (q (w 0xd74599437380ae 0x355402d88b918ce 0x1d1c48a442d89c6 0x1ddc216847b070a) (w 0x16c45c8d5518ce 0xdcc02b815b09c6 0x2a1c63389da86e7 0xf5c55983ea870b)))) (q (q (q (w 0x118c1c2838d076a 0x54c0ac815b06e6 0x22e402b863909c6 0x156c695437380b6) (w 0x15c3228d8f00b6 0x19121b9c37311ca 0xe1602b83fb07f2 0x261a216cd290c89)) (q (w 0x175c562897903b6 0x10b462d8c470386 0x8fc11e83690bb2 0x228c1c2805b0cca) (w 0x239402b86451b1e 0xf421b4c8e50bb6 0x10b62cb83830122 0x228463388ad0ab6))) (q (q (w 0xe141b9836900ae 0x132c1eb453980b6 0x14e42ed8d5487af 0x54c1da80ff07ae) (w 0x12bc29c838d02b6 0x15c02d837306d2 0x196c3ea4057870a 0x175c690436980ae)) (q (w 0x16c2fe888e86e7 0x23a21c2c64511ca 0x1c74451846f0b1e 0xe14472864500b6) (w 0x16c2008b32871b 0xe14322871d1146 0x189c30089a687af 0xe341eb840b075e))))) (q (q (q (q (w 0x1914472805700b6 0xe2c38e88a308de 0x276c2de4385870a 0xe2e1c280570f66) (w 0x276a032c06513ed 0xe1432a88170f82 0xebe2708384871b 0x2400780130599)) (q (w 0x1be40648794859b 0x100621d83d78caa 0x177c2f1838d06ce 0xd741c5846d088e) (w 0x11ac22d88e306c2 0x179c1eb440b870a 0xe3423683d798f2 0x116c471838b1442))) (q (q (w 0x11ac2058065088e 0xe2e1ae8361070a 0x238a205c2ff0981 0x111c4ea838d1442) (w 0xb3402b85bd070a 0x5fc0c182ca88df 0x12ac57944cb830a 0x14e632a879489c3)) (q (w 0x275451f83d711c5 0xb3426584e108de 0xe14032844700b6 0x1804456897280cb) (w 0x156c447885909f2 0x19423883af00b6 0x13fc41f4065870a 0x132c166838b00b6)))) (q (q (q (w 0xebc032859d1426 0x205a1c5c38f070a 0x2bf416543d78caa 0xebc1c583d70a62) (w 0x252c1c2859d1426 0xe2e02d80650c5a 0x164a103cd39040d 0xe321c5c3af0716)) (q (w 0x16f42238a370bbe 0x2754471853900ae 0x167450982cd0996 0x28fc37c838500ca) (w 0x167450982cd0996 0x15942f1838500ca 0x1954032805b0716 0xe362ef80648717))) (q (q (w 0xd9c47185e30801 0x11cc471838d07ae 0x132c1c588ad0c82 0x167450985bd059a) (w 0x111c02b805b00ca 0x19644094065870a 0x1942ec8d548717 0x28842eb8a80871b)) (q (w 0xfac223838d0716 0xe140328d5508c6 0x15c32c87da870b 0x1960328385071b) (w 0x17743c880c90879 0x17641c583670cb2 0x2a042ed83eb0832 0x2ab21c2cd550bae)))))) (q (q (q (q (q (w 0x55c1da86d31ba2 0xe1437a815102b6 0xe1632286590c72 0x13b447284e1087d) (w 0xe1402b805b0bb6 0xe9c284438b8b3a 0x16c2ad854d087e 0x4140a986b700ae)) (q (w 0xe141c58dd911c6 0x284c1b9438b8832 0x9f4535841486e7 0x303416585c50c52) (w 0x148c29b850b0066 0xd9c2f185930a72 0x17844d988e307ae 0x2aac4fd8c45115a))) (q (q (w 0xb344fb86390c6a 0x239402d80650996 0x156c1c2838b06e6 0x34aa165c38500b6) (w 0x10fc1d383a9114a 0x239402b805b0a9a 0xdcc2ce80d512f2 0x16c2ad838511ca)) (q (w 0x156c1c240d5870a 0x1724554437380b6 0x13f442c8c448717 0x10fa1d7c38b0c4e) (w 0x284c2ce897900ae 0xe141b983af0956 0x176402d80d500ca 0x22b426f8aa486e7)))) (q (q (q (w 0x132c1668057076b 0x167406a805b070a 0x16c1c2897306e6 0x18cc560843e87d7) (w 0x167427082cb00ae 0x16c1c280d506e6 0xdf4165c3eb0b6e 0x2a54471437d86e6)) (q (w 0x148c21f85e109ca 0x2aac6228b230956 0x27dc1be83d70ab6 0xb3402b86350596) (w 0x1941c283730996 0x1b5a165c0d500b6 0x237c27184090baa 0xe1447280650596))) (q (q (w 0xb342578088859b 0xe4c06288e500b6 0x195416588df0a72 0x18c31c8b888113) (w 0x55c38b82cb11be 0x23940ad86550dae 0xb342f48088859b 0xb3632a86d68113)) (q (w 0x31c1c9815704f5 0x239431c813d1712 0x22447182cb11be 0x102411e86648113) (w 0x1ac0318033059a 0x18e447288df0112 0x226165838500b6 0x166213dcc2317b5))))) (q (q (q (q (w 0x1b3c17942cb8a66 0xdce2ad83ae859b 0x223a1bec9ef1915 0x2f041b1439389f2) (w 0x129c42c837d0726 0x3542ad83730956 0x15c03283850112 0x28ac301408980b6)) (q (w 0x1f5c52685bc81ab 0xe341b480570f66 0xed402d80650112 0x1ecc2de8a130b3a) (w 0x16c1c687d706d2 0x2df202bc0570112 0x15c0a0405b80c2 0x13a417a87aa80cb))) (q (q (w 0x24b446c861f0362 0xf445dd802b073e 0x311c0828261041a 0xd8c4c384311a22) (w 0xea42488b1115fa 0x70c3138629072a 0x14d42fb85ff0b1a 0x17742eb88770a66)) (q (w 0x223c2ed86650d6e 0x89443740898bb2 0x56350873b002a 0x2162044cc670111) (w 0x15c57c43698ab6 0x424260897c86e7 0x36a439587a10ff2 0x17b417c85d706e6)))) (q (q (q (w 0x1c321bec08907ee 0xe1602b87a11322 0xfcc0c185671869 0x3204696438d86d2) (w 0xfdc1ea8057071a 0x2c442e4862a871b 0xe321c9c3f312ee 0x31021bec08906fa)) (q (w 0x5fc4bb85c90a6a 0x15c19b438d86d2 0x2241c6837c873f 0x32043a087a086fb) (w 0x25e42c5854d072a 0xa0c18685d70c06 0x172c1fb83d500ae 0x1e821c6c1810c3e))) (q (q (w 0x1bbc5cb82ff1892 0xb0457c870d0f12 0xe341c989e30592 0x15c1be81850b96) (w 0x17641b483f707e6 0x13f46bf42c18112 0x1e245cb86ee8593 0xbe41cf437d80ae)) (q (w 0x18ac06a8d4f054e 0xb0424883690592 0x2a5c3f942c18112 0x180a1b4c0571172) (w 0x261a1c6c535187a 0x23c21c9cce71a22 0x1e842a68101072a 0x175c4bc83730e1a))))))) (q (q (q (q (q (q (w 0xda41c98315061a 0x188c1c683d507ee 0x175c698438d8c4a 0x521c6c38d03d2) (w 0x3c009834b15da 0x30d200ac0090692 0xe341c9c55b10b2 0xf541fb836907e6)) (q (w 0x2e9c00a8768871b 0xfec2ee862b0592 0xf5e4258032875f 0x189c2b3858f04f5) (w 0xb2406a82830bf6 0x25ca06acba7010e 0xe342ad88590592 0xfec00a82c884f7))) (q (q (w 0xebc06a83d712e6 0x17741b4827b0922 0x22416083f707aa 0xe9c64540158bb2) (w 0x30e43b540898a9a 0x8dc5f540d59b12 0x1e1418f814084f7 0xb0602b80150bba)) (q (w 0x156c2a6848912e5 0x14d411d89a68593 0x75c16485cb1a26 0x1dac35b80d5130e) (w 0x176400a82c11b12 0x542eb850281ab 0x181c40c401581aa 0xb060ea882681ab)))) (q (q (q (w 0x14f2164c04f0911 0x19ec0e343698376 0xfec2cb41c7872e 0xe5e2f189d2871b) (w 0x15c41d82c10065 0x1444567866e874f 0x7546b982151706 0xfae59787d2875f)) (q (w 0x2df2200c4911515 0xc3c6fc441580ba 0x5f40c082448863 0x132e1f48c8088df) (w 0x3212285c4991901 0x182c3f685d7117a 0x2142298c76d0d46 0x2bc13545398362))) (q (q (w 0x162e62786ec84d7 0x16f63f68c191169 0x1fb212ac2f904a9 0x9d433145d5916a) (w 0x8b413b85f084eb 0x1fbc292833b0462 0x1fa43f6809d0bae 0x15ac0a0828d0522)) (q (w 0x177c1cb82d70fd2 0x15c01e87870fda 0x15ac45a409d98e2 0x31c43c382af129e) (w 0x172408f422d80ae 0x272118c4e30c56 0x6746bc409d845a 0x2743db82c0845b))))) (q (q (q (q (w 0xf4298805718e2 0x175c4da8ad4813b 0x87c6388057156a 0x62401e81d5042a) (w 0xb9a13bc531013a 0x75410a85790d6e 0x14c404e8189007a 0x225c0428c24872f)) (q (w 0x153c61b8625170a 0x9dc35b83f503aa 0x62401e8531072e 0x22f4160409d813a) (w 0x14c402b8c71013a 0x18a204ec7b7007a 0x261a13bc30d1482 0x14bc14a439783aa))) (q (q (w 0x19a214ac8ad094e 0xe5c01e41ab8356 0x253a297c09d0fd6 0x31c45d5453189fe) (w 0x22f46d245fb843e 0x13522ffc5ed0a46 0x163c4cb84d59306 0x7542a78bc30aaa)) (q (w 0x19242f685fa8c03 0x17fc30085988bf7 0x2743f5803d0bf6 0x1e1c10f89848bf7) (w 0x14c466485fa8bff 0x17aa297c52f0fe2 0x162a298c52f0bda 0x291c30187e308ce)))) (q (q (q (w 0x153c2df8a410b1a 0x87c3f387b71786 0x1fbc3f581d51ae6 0x1f4c48583bc88cf) (w 0x15541ea83c5072a 0x292c10c859900ba 0x119c0ea809d0fd6 0x14bc04e803d0f0e)) (q (w 0x17fc3f744678a62 0x1c2c24f8c7a8a5f 0x14bc5f482f90862 0x1edc3f88a9d1992) (w 0xebc2ec87ef02fa 0x75404e87eb12f2 0x9da297c03d08ce 0xebc0ea852f0ab6))) (q (q (w 0x1fac01e846712f2 0x90c6c943af813a 0x22f451e8c350836 0x1f9c3db866f0b96) (w 0x18b421780571832 0x2743f5855b0c52 0x156c2ec8bf088cf 0x119a297c97902fa)) (q (w 0x119e01e866f061a 0x28d2298c2b30be5 0x2a14365458b855e 0x1db460c83ea8bf7) (w 0x2be43f143eb875e 0x2743f583eb07ee 0x1f8c1ea8dc48bff 0x1f9c1c987f107ee)))))) (q (q (q (q (q (w 0x2743f583eb07e6 0x1fc424b85fe8c03 0xf4285870b0626 0xfac1fb87e307aa) (w 0x182c300809d0fd6 0xebc2de43eb8fda 0xebc60c8baa8b7b 0x16f42b987e90bb2)) (q (w 0x2743f58599043e 0x16f61f583af0eda 0x22f451e855b1ac5 0x148c1f583af1832) (w 0x1fac2de852d0fde 0x15cc2ea43eb813a 0x1db460c83eb0fd2 0x33da1d7c057075e))) (q (q (w 0x31343db85c51ae6 0x2743f5803d075e 0x15c17083ae87d7 0xfac170c2f918e2) (w 0x28f420d85fa87d7 0x1662296c7e70f6e 0xcec365821f0836 0x15941b18537150a)) (q (w 0x170c3f788bd0a5a 0x1f9c3c387b70b82 0x15c1d7809d0fd6 0x14de1f5876d18e2) (w 0x15c63889691899 0x14dc4e9809d0fd6 0x119a29bc3af0cde 0xfae1f5853702fa)))) (q (q (q (w 0x1db43f788bd0a59 0x2cb413d8c1b0b86 0x1edc1f583110ace 0xebc04e87eb0f0e) (w 0x2766388057007a 0x15c1d7896511f5 0x276638809d0fe2 0x1edc04e8cf70065)) (q (w 0xf663882e1007a 0xeba04ec5730281 0x15cc42f427b8bae 0x87c13d8baa85c3) (w 0xf602b8c71007a 0x9ee187830b17b5 0x19da1d7c3831159 0xb840e482ab02ca))) (q (q (w 0x35ba0e4c18f0676 0x1adc6dd43eb8bbe 0x2b5417c863f0c66 0xf2c2a5854504ee) (w 0x14641f58e1d0d7e 0x259c46644678bbe 0xbe431f86330a36 0x152c2a2827715aa)) (q (w 0xfac70e86bf0796 0xcda296c5df0a32 0xcc233815b164a 0xbe431f86330a5a) (w 0x1adc5818313096e 0x9dc56a8b1706b2 0x1afc1e5854b0a8a 0x177c28c83eb1c3a))))) (q (q (q (q (w 0x119e2ec879487d7 0xfd45a68029173d 0x14de1808d168a5b 0xfcc2a2c20d07a1) (w 0x222c2dec36d1b26 0xc043cb45c18bca 0x71468b82f90b82 0x183401e89890f06)) (q (w 0x33cc4bd45c192b2 0x153c4c385570f2e 0x15c01e84ed0bc2 0x17044ac860d1312) (w 0x170404e87628b83 0xc742f2878f00ae 0x170601e89590c1a 0x42438f875911b1))) (q (q (w 0x13b421285c101f6 0x177c4b64425807a 0x14b42e0c1d31722 0x21c3c18ae111b2) (w 0x23643c1852c8bab 0x15c1d145fb810e 0xe2c4fc87968bff 0x1e240a6811f0e06)) (q (w 0x1e3402b85ff16ae 0x87c371803d0f06 0x1dfc2a4831d07aa 0x35e41e983950bf6) (w 0x35c0158c311972 0x21c46c89c701ce 0x6d4629438b8006 0x17ee2ec85210b22)))) (q (q (q (w 0x156c41984131395 0x1e5c31685610a92 0x1e243718a110e9a 0x4b40a5812b0292) (w 0x140018121029a 0x21c1fa8d790716 0xf5428587888827 0xe2c088870300ae)) (q (w 0x1806209802d041e 0x2b5427a85b305dd 0x92c0c0882f134a 0x25c30084df07ee) (w 0x83c0ca81d5132e 0x137e0438413005a 0x1e243718a1109ad 0x137c090814d0292))) (q (q (w 0xb410783d500ae 0xe2c00280030826 0x21c5a58a928717 0x26a404b824a8827) (w 0x146c2a7858f1346 0x2314107821d1526 0x137e1c580870826 0xe543c985df0cbd)) (q (w 0x10d4245848d0832 0x15ac43e44f58932 0x17943ca87910f1e 0x13d401e8989084a) (w 0x388407d877f063a 0xe2c56c87030baa 0x8cc50b4425810e 0x1b0c27ac79100ae)))))))) (q (q (q (q (q (q (q (w 0x10943c4815307ee 0x17543bf8ad90e06 0x13d438144258716 0x54c0a683f70d86) (w 0x15c26b44f58efe 0x13d43c48b5d0c03 0x17541ea842511b2 0xe2c26f81d70e76)) (q (w 0x2d7421d803c884b 0xd9439d80c101c6 0x187e24c835089eb 0x2362311c7890e06) (w 0x1e24311810d09ea 0x75c39d85d50efe 0xf3c1ca83d10716 0x137e26f8087084a))) (q (q (w 0x12d41a8819f1301 0x137c02b814d0e06 0x10941e78e21072a 0x21c1c585d50efe) (w 0x68c28d8b728717 0x10961c5821d1352 0x15c0a88b251321 0x4046c1842489bf)) (q (w 0x2c3bf8e2105fe 0x1e4c16a8794884b 0xf437185df0bb2 0xf4628843a89eb) (w 0x175c62e87928877 0x13d43c783670876 0x304071803d0877 0x10945708151028e)))) (q (q (q (w 0x12d2212c38b0f0a 0x1e143c785711c42 0x13d63bf80570716 0x13410e851b08d1) (w 0x1cec27a85e50b8e 0x170446844f5884a 0x109439d84f515c2 0x30421d8784884b)) (q (w 0x2b5c3cb443b807a 0x544073843a89eb 0x10ee212838b028e 0x1c0c21d892d0849) (w 0x13b45ff803c8877 0x1e3c2b88c2509ca 0xc3c28189033a 0xe2c212843b07ea))) (q (q (w 0x2a7c3c744258e06 0x171e0a184248877 0x188e3c785710945 0x188c3c985d709bd) (w 0x137a311c31d00ae 0xc743c286230bb2 0x1e142f2843a89bf 0xd64442443b8716)) (q (w 0x8cc1bd83870f22 0x2bc19e8445043e 0x179417982f705f2 0x137c0ea877e815f) (w 0x3cc057838b0e06 0x20403d873b0876 0x137c3bf8057028a 0x109403a86c30b8e))))) (q (q (q (q (w 0x5442ed8b250e06 0x10d44ac860b0716 0x2be0ea8b4680eb 0x3092079c60b0f26) (w 0x2d341268419162a 0x1dfc0798075007a 0x1cec2e3870309be 0xe2c212807b0102)) (q (w 0x137c3bf80af0f26 0x1ec040873b0b8e 0x5341c58703084a 0x32241ee8b5a80eb) (w 0x2e42057c05709ae 0x18dc3bf8c2508d2 0x11043c789790ae2 0x15c1c58785015e))) (q (q (w 0x2be2ce80750f12 0x27a20a2c0570945 0x8f410d85990312 0xf741ed86c30f22) (w 0x1e240fb83d51132 0x1e3c1b3857100ea 0xe2c3c287930bbe 0x1e2219ec0af12b2)) (q (w 0x17842eb88bf0c02 0xcf403a80af0f26 0x2be2ad88d480eb 0xcf61f183e70cf9) (w 0xdee2488dd10919 0x66c5c285830d55 0x7540cc87c514de 0xc341888e028717)))) (q (q (q (w 0x15a21c5c1930716 0x33a435f8b4d05d2 0xe2e1c58193100a 0x7a40f986bf0a9d) (w 0x25e42a7438b8716 0x6643e28a6e884b 0xa7c177443b8716 0xbba14fc38b0396)) (q (w 0x7546874441809a 0xa7c67484410d56 0x10ec1c58193100a 0x25e461b429f8332) (w 0xe2e14f85e30bce 0x85460381ed1c05 0x2041fa443b8506 0x128e5f982a48883))) (q (q (w 0x1cc43ed88291a7d 0x1740408085072a 0x204c1fa81d50aaa 0x179c2f487eb12f2) (w 0x97c355829f0bc6 0x10ec251438b8716 0x75414f838b054a 0xafc1618e02853f)) (q (w 0x1aac2948aae857f 0xb0e14f80e101ca 0x8744e280470d55 0x353c19c438b853e) (w 0x87c18681e50877 0x1f144d28adf001a 0x1aac02382f9100a 0xbdc1c581930332)))))) (q (q (q (q (q (w 0x79614f8c210586 0x87c03d80570875 0xa7410e8215058e 0xa7c3e282f903ca) (w 0x79415082ee83cb 0x7962ee81d5053e 0x1ea214fc2af0f59 0x218441042a18212)) (q (w 0x76456142c38f26 0x159c48842c796b2 0x192c42a438b82f6 0x137e11d8b828947) (w 0x522b4c45113f9 0x2f8c40a45839666 0x32ec00e45c78ad6 0x11342738be3102a))) (q (q (w 0x114c33e868f0d12 0xf841c088070f8e 0x7641083db0b8e 0x34621c0c09d1029) (w 0x113464444e78aba 0x18065f18c888b8f 0x2efa311c6670c59 0x33c5ef4641855e)) (q (w 0xe6c0eb85548c8b 0x193e32083368c97 0x10f2320c6410675 0x1f241da4655819e) (w 0xcac12b46639012 0x19a647f83388ccf 0x25e42b589871035 0x34941de4677902a)))) (q (q (q (w 0x38741898b1a8cf7 0x1b2e0cd87928cfb 0x1b3e33281bb111d 0x18fc53c83250065) (w 0x1bb62ab81110626 0x156c376860b1035 0x1a6c35446ed9c3a 0x1bdc62f87ed0bf2)) (q (w 0x1b5440d84d90292 0xcc281814b0c16 0x133c31f8a790ab6 0x1bb470e81110626) (w 0x17e62ee8b8c89b3 0x316c02e89c10409 0x1466a8a73028e 0x71431d8b110bf2))) (q (q (w 0x174c31f8a790066 0x13f417982810c5a 0x44417884d90296 0x15fa140ce1d0626) (w 0x18a22bfc0090026 0xc4c26c857f0502 0x182c5ec42819c3a 0x320423f83bc89b3)) (q (w 0x140c720863b0c66 0x2e1c51e43bd8c16 0x311c44588210bce 0x199411f8bd9061a) (w 0xef45da86cf154a 0x1f2470e863f0c66 0x156c281806b0c16 0x140c30584bf1ade))))) (q (q (q (q (w 0x153c3128b84877b 0xdc41b786a912f2 0x140c1ff83d100de 0x174030806b0daa) (w 0x22b425381c51c3a 0x2e2440487c91ade 0x35bc25787150c7e 0x2c044c3447f8c16)) (q (w 0x1f2445684a71646 0x2b6c40d457f9012 0x1f241ac88091646 0x11fc10245f99ade) (w 0xd8c17c89308ddb 0x18cc4ab842b0672 0x1f244048d6f0c7e 0x1f2440488ad09c6))) (q (q (w 0x11c4422442b9ade 0x2c2c40d84731c3e 0xb043bc471d9ade 0x208470f82bd0e3a) (w 0x18fc319847108e6 0xb0238ec7c91c3a 0x18fc3198793055a 0x206a3a3ce1d0f92)) (q (w 0xe5c22882bd1bae 0x177435f89591042 0x18cc3a3828b0bce 0x138a3a3cd6f1c3a) (w 0x15542a78157139a 0x19ea3a8c151023e 0x2e421efc3df0c76 0xf7c3bc854f0d7e)))) (q (q (q (w 0x154c1ca839d009e 0xf7e4cd85031c3a 0x18ec31f847f1071 0x1d441f5897888ff) (w 0x8cc23f877903aa 0x54408f8c4309c6 0x202451f83591c3a 0x56c36a87c906ae)) (q (w 0x2e221f5c81b1ade 0x18fc36a850300c6 0x25e4287888e8cf7 0x28fc5ee4751872e) (w 0x1c5433d8d7b07d6 0x1f24404815b02ae 0x38746b7875103aa 0x10ae38e842a87d7))) (q (q (w 0x1bb631d863f0dd9 0x1c7631d863f0409 0xf7e38e81c507bd 0x1c763c985dd1041) (w 0x32145d08751857a 0x1dde2ee88448eb3 0x15fc3678afb0cc9 0x1e1c3ac881a8f0f)) (q (w 0x10ac27181f702a6 0x1ddc2fc47c19ade 0x56c1e88e1f070e 0x17403586d50a06) (w 0x206c4ab86ed08fe 0x138c40487c9115a 0x387a23fcd6f0856 0x11fc39981510f82))))))) (q (q (q (q (q (q (w 0x18ec31983de88ff 0x47c1efcd2512ae 0x202425584a707fe 0xf5440d8d6f0f92) (w 0x10141ef43ff88fe 0x188a1efc3d506ae 0x35bc319840d0ac2 0x1ac42d44059036)) (q (w 0x54c399440d8c66 0x140c1ef8405081a 0xf7e1ea881b12ae 0x544202c7591c3d) (w 0x155c12a8b78881b 0x1b542068c430b0e 0xffc1ef811f07f2 0x18cc40d847f07aa))) (q (q (w 0x35bc3e488090c76 0x26d41c9425592ae 0x202431f86330806 0x1e1a1efcd6f12ae) (w 0x138c4568663085a 0x9542ad83df0856 0x7dc6b787c91012 0x25e428c878a84ab)) (q (w 0x29d408d8cf50cf6 0x7545c28a791886 0x92a1efc7151c3a 0xfd44d48c8d1822) (w 0x387a1ffc1d50286 0xffc1ef81570e8e 0x33dc1778a791ade 0x9543bc81d50f92)))) (q (q (q (w 0x15fc31643df9c3a 0x146c4bc43ff8ab6 0x24453a840d87ea 0xffc1ef815302b2) (w 0x1de40ea87c919ee 0xf7e6b78e1d04aa 0x387c7338b970f25 0x1de4319815b0472)) (q (w 0xc445ec82f904aa 0x38746b783df061a 0x2f0c26a855487ff 0x7544cb8b8312f2) (w 0x310c0ae83eb12ce 0x9543bc863f0c66 0xc445ec831305f2 0x38746b783df061a))) (q (q (w 0x361c07943eb87fe 0x21c0a181751806 0x26a470f807b0102 0xc445ec83eb02a2) (w 0x20241ef82f9061a 0x9543bc81d50f92 0xfd2079ce1d1ade 0x9560ea8219035e)) (q (w 0xf7e1868a8305dd 0x18fc67b83131609 0xfae70e87c91ade 0x179c042897916e5) (w 0x19f45c28ad50d52 0x9545c487150626 0x7546b7863f17b2 0xc445bf43ff9c3a))))) (q (q (q (q (w 0x38746b783eb07fe 0xfac18682cc87d7 0x38740ea8d6f0c7e 0x20844ec8792859b) (w 0xc3455a844905de 0x75412a8d6f0302 0xb3402e83f50312 0x33ec60543eb9c3a)) (q (w 0x9541f5800d1822 0x20246b782cd00ba 0xb3670e81d50f92 0x25e417c89671705) (w 0x21c0ba8c25170a 0x18cc12a807b0102 0x38740ea87c90c7e 0x387441784d887d7))) (q (q (w 0x1ccc1f583df1ade 0x35bc70e81d5059a 0x38741ef8d6e859b 0x1c5424c84ca87bf) (w 0x1ccc31986d50502 0xf7c0ec877107d7 0x387456b8ab51036 0xb3407987f91ade)) (q (w 0xb343b843df8e66 0x1774170879287ff 0xcc4ab85d9102a 0xfaa215c63f059a) (w 0x1fe46b7842b07fe 0x7640e2873301e6 0x142c38a43eb9c3a 0x1b3c31683d50626)))) (q (q (q (w 0x34441f5881b0ab6 0x35bc70e863303a2 0xf7c07987f91012 0x1c541ea850a87d7) (w 0x18b45ec83130d9e 0x3874319855b105e 0x10ae07987f91ade 0x254c644814f18bd)) (q (w 0xffc14087150932 0xfa428186d500de 0x35bc31983d507b6 0x206c39980f30ff2) (w 0x38da1efc3df0856 0xf7c64043ff8626 0xfac1ff87150932 0x35bc70e86330e66))) (q (q (w 0x206a1efc0f30ff2 0xfae2ab855b0b0e 0x3cc3fc86330a15 0x18fc319833887ff) (w 0x339452486a888ff 0x11fc17c82f3170a 0x12641de83ff07aa 0xcc4ab8e1d024a)) (q (w 0xf7c09a863f059a 0xfaa092c0f30ff2 0xf7e6b7863b0c66 0xb3401989570c5a) (w 0x49438a83130c7e 0x10121f5ce1d1ade 0x206c1f486d502aa 0xb34019862d0ab6)))))) (q (q (q (q (q (w 0xc4c07987f90c7e 0xfac1ffce1d1ade 0x26fa092c1250e2a 0xf2c1b181a50122) (w 0x15242e48027079e 0x32f4316862b0ac2 0x2eb419c86f705f2 0x17745ec879317a2)) (q (w 0x1f244048d6f156a 0x74431f803312ae 0xb3440d8e1d024a 0x7407987f90c66) (w 0x140c1f486d507aa 0x3cc3fc881b07b6 0x9e3198c88803b 0x9c24c83ff0e29))) (q (q (w 0x7607987f9003a 0x746b78ad70855 0x12645d8862c803b 0x38743198c8107be) (w 0xb3401989571ade 0x7407987f90c7e 0x255c5b38778803b 0xfa41ed86d50a06)) (q (w 0x38741ea86651036 0x87c07987f91ade 0x153c5c18978804f 0xc34188862517b2) (w 0x4963e481d519ee 0x1fe431980271901 0x9e00e849101e6 0x3cc3fc86331901)))) (q (q (q (w 0xf3a0d2c01d0922 0x6941ea82cd931e 0x152440d83250a06 0x35bc31d85570ab6) (w 0xcc01380f30ff2 0xb32192c1c50c7e 0x18f425b8c350752 0x387431d83bd06fe)) (q (w 0x3cc3fc87c91012 0x18fc01980270922 0x35bc314842f038a 0x1adc59a42cd803a) (w 0x20246b782810c7a 0xa0600e80f30ff2 0x12242a6852f097d 0xb3439982810a06))) (q (q (w 0x76424880f30ff2 0x10bc0be8e1d17e2 0x746b783250c52 0x35bc00e81250503) (w 0x1dc4399437f9c3a 0x6941f486d5059a 0xef619280f30ff2 0x311c1de887f1035)) (q (w 0x7409287c9064a 0x7441bf8d111ade 0x18cc4da88091c3a 0x26d2192c63f004e) (w 0x9c1bfc63f0c66 0x38742ee8ad4877b 0x4bc039809887bf 0xbcc01886a90236))))) (q (q (q (q (w 0x1dc43ac86f7170a 0x1b54281806f07be 0x206c5ec83e907b6 0x1fe41ea866517ea) (w 0x74092803301e6 0xc9431f8e1d1ade 0x1fe43198c81077a 0xc600e849101e6)) (q (w 0x1be0c0817d0891 0x205417081df0391 0x18cc19c82c30bb2 0x9c40382d70c76) (w 0x1e4c138863f0066 0x387400e812500de 0x1be1928d6f0062 0x199404ccd930725))) (q (q (w 0xc34037881b024b 0x20246b78e1d0062 0x20843a58a3c8063 0x344421785cb0836) (w 0x18cc14086290486 0x743e488090c7e 0x1ccc6b7855b0062 0x156c013837f059a)) (q (w 0x1804410406f9ade 0x1bc4c389790bb2 0x124407987f90c66 0x160a037cd6f003a) (w 0x336c26186d50886 0x18cc0378311047e 0x1f244048d6f1c3a 0x7424880f30ff2)))) (q (q (q (w 0x11bc1ef406f8062 0x1bc5fa82450502 0x111c301412f8062 0x4bc1898a151516) (w 0x3cc3fc8d6f1c3a 0x6ec6a9801d0922 0xc40378bf5048a 0x14c0aa8ce4825f)) (q (w 0x1bdc17985e70ee2 0xb0c17c82bd0502 0x4bc41083390676 0x206c1248bf5048a) (w 0x18fc319803300de 0x9c07987f91c3a 0x9c23f406f8062 0x8dc13b84d8804f))) (q (q (w 0x7546b7855b0476 0x8b4354412f9c3a 0x1d0c4bc84890393 0x77e0ea854f11aa) (w 0x2ce42248d8107e9 0xf6c36a85030472 0x158c0d283d507d2 0x2e14097881b03be)) (q (w 0x75401382f914f2 0x35bc70e806f03ee 0xc400e80f30ff2 0x25e4612401d8c16) (w 0xc60558dce804f 0x2a8a037c2ad10e5 0x11cc47340f38096 0x7645f3412f88da))))))))) (q (q (q (q (q (q (q (q (w 0x77e66a8146834b 0x1d72122c6591129 0x740a04249846e 0xb0e41b81408503) (w 0xb3637d86050ded 0x3172170c0570501 0x31e43b6432586ce 0xc840a0437f8ef2)) (q (w 0x36fc1908040877b 0x15c1de40419b2e 0x1f603e8900877b 0x1ac21edce570fed) (w 0x1db4019876f0082 0x2c9c65a87f687bf 0xffe604870087d7 0x153a020c0411911))) (q (q (w 0x319c3d9440583aa 0x3ec08883fe8837 0x17a43b6831d0eca 0x1444188b5687ff) (w 0x364568876d0dc2 0x97c4de814710f6 0x18e41ff82f305e2 0x1dac3bc831d0eca)) (q (w 0xf7c06089b68857 0x11262ee80ac87bf 0x3640a380830bce 0x17a41ef446d8c72) (w 0xc4c267877908da 0x10ac1ff831d0eca 0x31f21efc7790ed6 0xffe07d83cf072a)))) (q (q (q (w 0x10ae08f868314ad 0x242466183ff0ed9 0x1de408c8117137a 0x1da431c8aff023e) (w 0xffe18e87650ee6 0x1db43bd845106fd 0x51c43d80c10bba 0xbc41bfc25f137a)) (q (w 0xc743b281510dc2 0xdfc3b2446d87fe 0xd9462e437f863a 0x3045688051079a) (w 0x1463b68779028e 0x232c4de8ad10161 0xdfc2f482f700a2 0xffc236830d0626))) (q (q (w 0x54457f86e1023e 0x1dac31c83df0ede 0xc743b287690ee6 0x24d43b640518bc6) (w 0x1df424f863f0bd2 0x44438085e30ef2 0xc743b2876301f6 0x2db457b40b184ae)) (q (w 0x2f5c3b180e90eda 0x179c049411f8ec6 0x2c1c6df85dd0ef6 0x2f8412f81a1173a) (w 0x2a3c0a38083137a 0xc743b28639023e 0x26f208fc7630ed2 0x2a3c0a380831956))))) (q (q (q (q (w 0x2c408f814901b2 0x1d8c3b5876900a2 0xc7c12b831d0eca 0x298c55840518642) (w 0x18fc22784190d62 0xc7c03a82568163 0x2fc1fa411f80a2 0x2e9c07482a286ff)) (q (w 0x21c1bf42a3810e 0x53449688d8879b 0x197c20c8ca687bf 0x113e2f4810507ff) (w 0x178c3d585e707be 0x21c31f831d079a 0x197a1e6c8d901f6 0xa8c1e643df9192))) (q (q (w 0x4640e98920879b 0x95c1e6811e88db 0xa7417b43cd80a2 0x32cc08c81d300fa) (w 0x95c0438ba7023e 0x2e9c665407d80a2 0x28ec4f8446f810e 0x1e840828e5908de)) (q (w 0x30407480d900fa 0x14412b811f063a 0xc128407d879a 0x11ce2c7824a88df) (w 0x17743d6892d0125 0x18e418e81490bce 0x156c3d4447f91b2 0x1ebc15e862d148a)))) (q (q (q (w 0x2c42ee84970f5a 0x179c3d385e30f56 0x584372812d0256 0x1e8446c810508fe) (w 0x32fa058c5e9063a 0x6646bc80f105d6 0x45c0888ba502c2 0x1f446c80b111a2)) (q (w 0x95c0438ba7023e 0x94203ec3cd00a2 0x86a026c04d11e6 0x23cc0cd8049012e) (w 0x3940748cb307be 0x2922058c087174e 0x3962074cba9012e 0x30143828a590bd2))) (q (q (w 0x94618e819918d6 0xc7460285dd00a5 0xdfc09043cd8c72 0xf34002808711b2) (w 0x54c11e85e711b2 0x2c446c80e90296 0x94410d40e9974e 0x54c0a7814b01d2)) (q (w 0x21c03e80b111b2 0x1f608f805104ae 0x47c18e837f0f39 0x2c603e825700a2) (w 0x45c12f8b4d00a1 0x47c18e807d0f3a 0x2c4040874504ae 0x2344028825700fa)))))) (q (q (q (q (q (w 0x1f43ce805104ae 0x11b43a240b1863a 0x1e7405880e501c2 0x95c028811f00fa) (w 0x4d46a74051863a 0x1f60a0805180a2 0x135a058c3f710ed 0xdbc10740e9889a)) (q (w 0x604605411f87e6 0x95e1888bd884a3 0x16621e6c6331905 0x13ec0f543df8a6a) (w 0x11b622685f283d7 0x2f3223bc35d08ed 0xd6c2ac447f83a2 0x132e32b84ca897f))) (q (q (w 0x37a191c323144d 0x194c04940df863a 0x135619088808127 0x70a26cc87713a1) (w 0x1d2461a450398ce 0x14d646980328a5f 0x8122acca7700a1 0xfdc4ba4205865a)) (q (w 0x8262b98208865b 0xec2195c32b0271 0x5fc133435786ae 0xec61af8cec84cf) (w 0x19e2006c1870019 0x13c40d5416582ca 0x4be23a812e830f 0x10b2026c0470099)))) (q (q (q (w 0x46464841ab87f6 0x11d61908dba885b 0x1602163c00b058d 0x18d41dc44f18cb6) (w 0x10ae004842a8773 0x24a2b0c0570671 0x15bc26a40938bda 0x826194820889ab)) (q (w 0xec21abc35f06ad 0xc026435586aa 0xec603d842c809b 0x304a216c0851ab5) (w 0x1bfc3ca457f81ae 0xc441868ce68b03 0x17e6157871e8b97 0xf3a300c2331b3d))) (q (q (w 0x1c32305c8330d26 0x260c12a46238202 0x383c2c94633984a 0x2f0c2ae80890b2e) (w 0x1b9415e87ac8c7f 0x1c9c084879c8ca7 0x196e59486268caf 0x22a0e6c1cd141d)) (q (w 0x1cd2331c0050016 0xa7c3bf46798bf2 0x1e44157881c853f 0x18fe31f843e8cf7) (w 0x1cd436e8b0f0e61 0x19f6395872f0e3e 0x1d32341c8410be5 0x367a2f6c5ed1c52))))) (q (q (q (q (w 0xe7a349cd4f0cf2 0x89c34946ed9a9e 0x1cc403587da8d27 0x1d1e30387fc8e87) (w 0x1eba3a4c1a30435 0x1d2e47c87050612 0x1d6606a818f1c2d 0x92223cc5c508f1)) (q (w 0x15c440b42498476 0x305c10e47658fbe 0x6ec2a482168ed3 0x1ad41c3854113a2) (w 0x71402e82088377 0x30ac2aa860b0066 0x15061cc835d0a9a 0x7ae2a681eb0aa9))) (q (q (w 0x182e26c846109c5 0x31b235acdaf07a1 0x1dae1fa8117005a 0x208a3b8c56b1031) (w 0x345c171830104a6 0x23142a485948ee7 0x152c10585fa8eef 0x87428d854e8417)) (q (w 0x27c43bb858f0416 0x82e043820f0942 0x208a250c3c31999 0x38943ed477799e2) (w 0x1e3c067872e8efb 0x1dfc30687928f0f 0x1e6c30687c88f17 0x1bec30486e48f83)))) (q (q (q (w 0xf7e11d83de8f8b 0x1e1a3e3c5d70039 0x10e421b8bcb183e 0x1c6a3c3c437178e) (w 0x7740b2471b8f8e 0xfe6a282dd007e 0x2a9a0eec19d0439 0x15cc1de47e784a6)) (q (w 0x20e635180329063 0x151a422c5e50079 0x15ac38945478ad6 0x3a0c426c2ff11fa) (w 0x20062b5880090b7 0x12ac25388ad0b12 0x2acc379485d91de 0x190c39787110fd2))) (q (q (w 0x15ac1bd873090bf 0xe541b6815310be 0x1e446e815b07a2 0xfc441b863b095e) (w 0xdea437c82910ba 0x1ad21bdc63b095e 0x178c40e881b08a2 0x1a1c1bc46b58bba)) (q (w 0x1bc434388ac86f3 0x223a343c3490dea 0xfdc43b88ad070e 0xd241bcc37910e7) (w 0x7543d4487b886a 0x1ad424684130202 0x1cc41e183c906e2 0x20dc42e871306f6))))))) (q (q (q (q (q (q (w 0x12bc248887b1052 0x1cc21e1c3950c76 0x12321bdc37b02a2 0xde41bd441381fe) (w 0xd2421a83c30d0e 0xd244394379872a 0x10fc2f089788787 0x15e41bc83c31216)) (q (w 0xdec34346b58956 0x1cba1bdc6b5072a 0x1bcc0a884138826 0x12441bd856b0e22) (w 0xdee1ca863b095e 0xa9c1568b130ba9 0x18d419c833b10b6 0x151c41b88290c86))) (q (q (w 0x3bc632856b10be 0x3bc1bc87ea81df 0xe6c1b6837106f6 0x1ad4414885d10de) (w 0x2e2439840ef895e 0x190c25783798e26 0x3bc419808700ba 0xdee42e8829106e)) (q (w 0x23dc2f186ff0f1d 0x1fa439780ff0916 0x21c1bd856b0e22 0x20dc42e883306da) (w 0x18ec25784911052 0xdee1e180ef81de 0xdec2ad8c9d075d 0xce2077c34901de)))) (q (q (q (w 0x1baa1bdc6430c6a 0xbe41bd43af8ae2 0x87c67385c50c52 0x99c2eb866514da) (w 0x10fc42c897913de 0x129c6c480330ab6 0x261a1bdc6430956 0x7b466d8b2d0b5a)) (q (w 0x1994107824315f6 0x1c421e1c3f70d9e 0x1042209c63b0826 0x3e417c80c110a2) (w 0x1f9413b80b70c52 0x5744bc81710b5a 0x83411b898719ce 0x104c2b98033010a))) (q (q (w 0xe4410f81ab0786 0x1744568b330b06 0x1b3c2ad83950736 0x21dc20d888f0cca) (w 0xedc1fb89f307a2 0x12ac257849106f6 0xdee07786430c6a 0x1244209856b06f1)) (q (w 0x20dc1078643095e 0xf4402e83cb072a 0x20a4077885d07e2 0x40424640ef86f6) (w 0xdee07f848a86f3 0xc6179803105dd 0xe4607f8d2f0e09 0x12bc38787071159))))) (q (q (q (q (w 0x104e17f87088823 0x106e0cf8995147d 0x99e2ad8aab04cd 0x1092245c23b1265) (w 0x178c2f3856303a2 0x1cd422886dc884b 0x11de23b89d48957 0x1552142c28519f9)) (q (w 0x7541a7c34f0696 0xf62321c2c10bab 0x139a1ecc46b08e2 0x25dc165435d86ba) (w 0x12c42e7446b86c6 0x12c6326861688e3 0xca273ce1b0f11 0x15241048cd3041a))) (q (q (w 0x90a104c05d038a 0x2d322e7c6650d9e 0x15cc286468790f2 0x2c2421f46b5831e) (w 0xfdc4e147e58ab6 0x45c527485b87f2 0x309c19087751a9e 0x2344350831d0f4e)) (q (w 0xc743d383210eea 0x2041bf485d9a9e 0xc843ba885d10bf 0x309c6a7831d0f4e) (w 0x7060e08d8490bb 0x16a62dc82530b51 0x107a437c393111d 0x328c10d441f889a)))) (q (q (q (w 0x1064084848e90e7 0x21f622688ea90f7 0x300243fc0e50ba1 0x3a2c4754881810a) (w 0x1c42442c81d0fee 0x16fa444c8190612 0x11fc28480070a92 0x325c1b883f303de)) (q (w 0x6fc27c85e312f2 0x177429e40078bce 0x1e2f381bf000e 0x14f41b4842d0585) (w 0x7402b80510bba 0x10da0dfc3b70bc6 0x2743f441ef889a 0x1bcc0ab871086d3))) (q (q (w 0x2064565897f085b 0x205440b88f70a13 0xa042b9853d8e5e 0x173c1e8808306d2) (w 0x177400e805707ee 0x179c4bc81bf08fe 0x14444080330bc6 0x97440c4895876e)) (q (w 0x124424c84970e22 0x205c3fa844d1912 0x7402b809d04bb 0x178c2f381bf0bba) (w 0xedc02888810066 0x7402b8369112a 0x220401985e70bc6 0x206244ac3b700a2)))))) (q (q (q (q (q (w 0x205c388889992fe 0x261c1408573102a 0x15c43f811105d6 0xcc2f185e712f2) (w 0x21fe1db80511102 0x205c47b850904b9 0xa042b9872f102a 0x222a284c3b700a2)) (q (w 0x24001898701ee 0x3dc284836881ef 0xb401582a510fe 0x2204019889506e2) (w 0x15c02881bf0bba 0x178c2f38979003a 0xb0a003c007076e 0x1cc207bc05700a2))) (q (q (w 0xb0a0dfc6d300c2 0x7402b80511102 0xdc61db85e30bce 0x9762b9825d0fd1) (w 0xf441fb85dd0502 0x15c02880230056 0xdc42f383b70bc6 0x97602b825c8a13)) (q (w 0x1fa440b80e90fe9 0x14412e814081d3 0xedc2f1801d00ae 0x17741b883f70bce) (w 0x97429e87e8912b 0x178c02882e10ae6 0x6bc36782a510fe 0x7c449782430bba)))) (q (q (q (w 0x142444a85990b26 0x179c1db80510066 0x1e4408371000e 0x22143fd8e9b0ddd) (w 0xfec1fc8c5909ae 0xcc003805707aa 0x1c5a1b8c3b700a2 0x167c24c87350296)) (q (w 0x741db80f689af 0x20c437940f78bc6 0x1cba29ec01d0a13 0x2b2c1b28a55013a) (w 0x10641db805110e2 0xda41db80510702 0x15c1db805118b2 0x27629e801d000e))) (q (q (w 0x11fc2a482411925 0x840ac8ce5008a 0x26bc1e8887709b2 0x1c039873902a6) (w 0x15cc26b8c888043 0x2743f788170ff6 0x3dc29e802118b2 0xcc003805706e2)) (q (w 0x178c4bc83b700a2 0x97400e83bc8043 0x178c1db80510066 0xb0c003802102b6) (w 0x14402b85e3003a 0x33fa010c5e7076e 0x177400380210332 0xa8419186f4800f))))) (q (q (q (q (w 0x38fc51340218e62 0x2572022c6fb0e6e 0x24a439740738046 0xa942f1826c813b) (w 0x9062f1801c81ef 0x1bea12ec2270d29 0xe6c4b8426d8c0e 0xe6c024855286d3)) (q (w 0xc03f85848093 0x135e2ba83bc86e3 0x14f65a68b9914f1 0x1c422c2c17d139d) (w 0x1c2a34ac56b0bca 0x179c38845a98b52 0x1c142d487030ad6 0xb9c64687688b53))) (q (q (w 0x7541778cf9170a 0x21c6731854e8e73 0x13942dc86050b49 0x16a40ea873910e2) (w 0x1c0438486950e16 0x1c1c172856f0ada 0xb9630887170af2 0x15f6326857d0c39)) (q (w 0x169607380e30d5d 0x31bc1d881d316dd 0x165c73f81da8b53 0x35f41cc855d141a) (w 0x38d43fa41db87da 0x1a561908bd68c9b 0x179c383c0751095 0x30b2385c31f1a9e)))) (q (q (q (w 0x5340a588d71536 0xfd4040816e8e73 0x212e5a68a4f13da 0x18e40a680411b7d) (w 0x5343b740418292 0x2a6c3d0476f8642 0x18e40a586c5029a 0x21de6a7831d00a2)) (q (w 0x331a43fc0e5028d 0x3042ee8c59015a 0x5345018149119e 0x44431c800303a6) (w 0xc9435448818bd2 0x20431c8448910b 0x1c2c43b8111028e 0x177462c44499a9e))) (q (q (w 0x11243f187f91a92 0x1441db85e3029a 0x11266a781490bd2 0x3945d985e31109) (w 0x14422480c101c2 0x353c38588771102 0x21de24b8bfc8893 0x353c02886390e71)) (q (w 0x18e443b87f48e73 0x1bcc0a6870b0fd2 0x1ce42f484490292 0x3092224c70b1a9e) (w 0x353c02883b71462 0xbdc14e82128e73 0x1ec0e9811914de 0x1ce46a780e5001e)))))))) (q (q (q (q (q (q (w 0x9a109c4490c22 0x353c46883b70bc6 0x1d4385821300a2 0x2f52013c31f1a9e) (w 0x21b42f187ab0b72 0x290a109c31d004e 0x84c30d429d82a2 0xc7472f86390c0e)) (q (w 0x112430880270e96 0x1c0466b8ce0804f 0x18442f187791206 0x84e013832107ae) (w 0x1126190869507ad 0x186e1908cdd07ad 0x9c6a784970edd 0x186c21a80410426))) (q (q (w 0x9e6a780270426 0x6c2020c5db0079 0x33c42242138bca 0x18e603f86ae8c37) (w 0x179c4108b251469 0x2a7c40a83090bb2 0x1a56709882300ae 0x75443882e719f1)) (q (w 0x1c0608b86a885cf 0x1c2e02b88d916c1 0xec43858b8f0a59 0x20245a68a7904fa) (w 0x2d343bc452d8f92 0x1c2e18e87ab0642 0x1ce6040807b0d51 0x36441085590ded)))) (q (q (q (w 0x1ce40a385dd0182 0x97c3f685e7102a 0xc7c3bc87930bd2 0xc743d58d4f0642) (w 0x3941bf45598e16 0x1de43c986a90e72 0xc8418f8119022e 0x156418e87ab1a9e)) (q (w 0x5022acc06506ff 0xb82385c01d06fe 0x15bc385476f86fe 0x15244f948458ef2) (w 0x206c1fd866490db 0x15c1bf8779161a 0x21dc10f8c4e90ef 0x125c4118b2f0fba))) (q (q (w 0x21de02b837f0ef2 0x133c37b8c5f1255 0x15c43b8c891103 0xe0243bc01d0dee) (w 0x15c3bc837f0bce 0xe0643b8793003a 0x15cc40a82bd177d 0x15c41d88778ef2)) (q (w 0x1de41c086d50dee 0x9042108792910b 0x1bdc02b88850ab2 0xe063bc83810daa) (w 0x108636a805715b9 0x21dc3c982410281 0x15c1bf8421055a 0xdfc19d44218dee))))) (q (q (q (q (w 0x564566487780ae 0x21dc10f86651046 0xe043fc837f0812 0x321440d43818842) (w 0x1d421c0c7790702 0xe0637b8381055a 0x179c3c98645120d 0x15cc40a81510e66)) (q (w 0xe043bc815b0daa 0x15c42244218ede 0x33c2f387928ea3 0x211640a85e50fda) (w 0x7f409e87790ae6 0x1fe243bc77906fe 0x1fb63f684211bd2 0x15cc5a148858bca))) (q (q (w 0x25407c48958ef2 0x321c5ec82a7016e 0x1b3c59e855b047e 0xdfc44288230cca) (w 0x35a435485e51042 0xe04210898b07f6 0x34c6f28792812b 0x21dc44a8821012a)) (q (w 0x262c1fd8d690d52 0x15cc2ba88150fba 0xe0421087f90ef2 0x2563b787511036) (w 0x156c3328b190b9d 0x173c57e8cda816f 0x208c3f688208b9f 0x15cc40a85d90b9e)))) (q (q (q (w 0x740a0856f1036 0x1de41bf8057012a 0x5042b988150bca 0x1de41bf8057003a) (w 0xc4c4e4805a8ea3 0x1c546e288230726 0x1d441ea83f31712 0x15bc2ba881b0fba)) (q (w 0x1b54030801d0282 0x1de41bf8809012a 0x25621087f900ae 0x15c210c37f0671) (w 0xe4c1f98b308ea3 0x15c3bc837f1012 0x15c3bc837f163a 0x1de4112875105f2))) (q (q (w 0xe021c9c01d1046 0x1d4604a8733029e 0xe041c9814f0da9 0x1c521c9c0950e66) (w 0x1ccc1c083090292 0x89419c8095812a 0x206c3ee83fb0daa 0x1de41bf856f0aea)) (q (w 0xce63b7839300ae 0xdfc3a88bb90da9 0x2541c0c0570ef2 0x31342fb85ce812b) (w 0x743a88b1d111e 0x254411838105f2 0xdfc3bc80570672 0x161c24889b0812b)))))) (q (q (q (q (w 0x320411983e900ae 0x23fa19cc3e900ae 0x2edc3548bfb0292 0x1f7440a80870af6) (w 0x25419c856d0ad6 0xe040a887f88703 0x2fec0e486768703 0xce404381a503aa)) (q (w 0x5243fc840f11fe 0xe0417c809502a2 0x7260a7881b0daa 0xbe40a581a511fd) (w 0xda42b687dc8703 0x92c00e85630ab2 0x1ec10c89a90702 0xe0640d809503ae))) (q (q (w 0x2c942f28c5709e1 0x19dc2ec819b1042 0x52c3fc86d50672 0xdfc47f814d1c3a) (w 0x25410e81c91036 0x67433b81408673 0x29e408b801d0d52 0x2541bf821d0672)) (q (w 0x206c32c838105f2 0xaf422b84f08673 0x15ac40a85d91042 0x53470e87f90ab2) (w 0xce21c0c37f11fe 0xe040ea8a790286 0x1bdc40d82f9012a 0x152c2fd41c98392)))) (q (q (w 0x674116892307a6 0xce60428c2f06ee 0x3ec53c84e90f55 0xbe404a80cf0dfe) (w 0x179c49d87330f26 0x72440d856b102a 0x2084328870a8393 0xdde0e4881b0bb2)) (w 0xe0600e81c90ab1 0x62c1c9cac704a9 0x3044048b4d15e2 0x62e04a81d30016))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,963884132261617799),(6,8412526041763293757582),(8,1026919682631073939),(10,1139547611097399374),(12,10847144907794660253719),(13,98531217830747915955060808),(14,1982587),(16,8855274911782895747159),(19,1024063),(23,7305734908138730094727),(24,6936818038314202529935),(25,11677450286),(30,14362787926),(31,2474701577789425112011351532093480),(32,16711598166),(34,76169189536169370290151486),(36,129756332417163),(38,7896138809287613046923),(40,639039),(41,74962256289190918019350625),(43,129),(45,279249017500811281),(50,8188182590),(55,30239925461017),(57,114363102060679),(58,100067303481398),(62,70376932360270),(68,129757540393166),(73,1035928528602734689),(74,16241770610),(76,9335137994165582266544),(78,8486213911373840605231),(79,282270278373146871828672757766),(86,74961887142624318423302241),(87,1139543210433405103),(88,132506520920271),(91,9335137989767468531856),(94,65289853400927223210492040),(95,56524034363536646295699598),(101,117570471175457090184601610),(106,138553901146214),(111,32437673631758),(116,74961887327304888091459664),(118,963870386017198219),(119,1139537164663234671),(120,12416393279),(121,14027415695),(122,563017027590438943),(123,56221839838157080735432850),(130,14362820694),(142,102265185861787),(143,8892371088854870253727),(146,1139543212178243760),(151,76473487341701395385958553),(155,1085497268072161425),(156,34086941048854),(157,97313289101341),(158,34086941016078),(159,279240221072211982),(160,70376932360254),(162,7718420539),(177,842270998598623371),(178,30225064158939170161885194),(181,873790146729820294),(182,873792345753075846),(183,873796743799586950),(184,124804368777350),(185,14905419600110310195234),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,277330306866150144393750085666),(197,73146911862605997514047519),(200,12027736546106405347334),(207,119309226336310),(208,467997858884264306003884032134),(209,1035927981128999046),(210,103366643671179),(213,1085497266461548689),(214,819754099772031030),(216,963870386419859479),(218,128104850071694),(221,41210956506996452066857397384623022222),(222,9187577554574280925337),(223,8855148803294063091727),(224,128102769434758),(225,69521130771167260737863874),(227,23576857725379736531984394),(228,9335142504355903430717),(230,8486322025807343886504),(231,1135009367189028922),(237,1085481323408605322),(238,1040427732599685255),(239,6936818032266620067982),(242,1080966727188471920),(245,124258371403944),(247,544988887064920134),(250,932341339932188702),(257,1139540463197847709),(258,4058499894839557218318),(259,5030607089134238046538736750419982),(260,4888620325947210877400686107541559),(261,8892371088854668927135),(263,936862535235526815),(265,1040431580085157911),(272,14905419600110645796898),(276,58639802126322834567553158),(278,1040445325121503367),(280,5132066192780510480413265766138044),(288,1499259),(290,62126433755153),(291,1121528814205984976),(292,8892357563211104788655),(296,9335142475223409205418),(298,102816082632846),(299,76473487166040116714340466),(300,576527276918145079),(302,508963939007725615),(304,9335137993064728445102),(305,4722875446807511826479),(306,1094478076094660755),(307,76473524293736337088463017),(308,1089973376620331187),(309,1089987120515678387),(310,138548666654744),(311,563016481593065531),(314,2312442301262406305528384630046738),(315,1139540460647653546),(316,21270163250965454503833656164096737346),(317,68915745429563624255717533),(320,133049497796670),(322,139102986379445),(330,626470506182456906985476997296),(332,842274847426166938),(333,4612231017210057261081),(334,74961702814812763639717946),(335,1116994974383554617),(336,1080966172666748955),(337,932345739924988055),(344,4464575970687882436630),(351,8855270421928506237040),(352,7158178969945482182712),(353,8855473078960982540350),(355,8929066404871970963595),(356,121509860958363),(357,1121528812326690992),(358,1135040157205880856),(360,14429921343),(361,623991297536010052495511093277),(362,544998782669103126),(364,50583038287903),(366,549472143847866410),(367,4501523500931586908186),(368,16241246270),(369,549471593488007194),(370,74959156763271189135605788),(371,1135039062660833455),(378,63228093325386),(401,47830836396057),(402,517970587835555862),(403,3959676942),(405,30238650351638),(406,74962293173694961699971279),(407,569517102945257196904988704902),(409,13557440685),(412,127007485976711),(414,117269494288329120636485649),(422,9298239983722609852550),(423,1597610),(424,50582501416989),(426,9335169526510873321641),(427,1117025214175879373),(430,75264524628592570807197890),(436,129756265046155),(437,23757373539),(440,8486434621845811880075),(441,14026547292),(443,9335142504363755192381),(444,549489737040617501),(445,549489737577259037),(446,1008906382290452540),(447,16241279039),(448,1139543762738757693),(449,132506990485703),(450,8264979100320919961656),(452,851282596570955932),(453,9335169526511208628397),(454,1085497266461343889),(456,837756402578743323),(457,842269348927365142),(459,1139543212044017839),(462,113263389532298),(463,4161241144),(464,37783396492999086425514072),(465,9150404799263593185328),(467,873801136208281617),(469,32439284260889),(471,927825093571960856),(472,8412557569709665673355),(473,7600770212331275804806),(474,626470808782846692116961804482),(476,4501505506876257329178),(477,495439944778072134),(478,8188182575),(479,698125016411553834),(480,495439394686681102),(481,626472622171562593364693213328),(486,67623992025105),(491,12215238702),(492,75264044999737505213964482),(493,8855446079355061403737),(495,1121528812326477993),(501,1080987069696835665),(503,8412670175645416308881),(506,102816082608270),(511,4665484109743848984188945919827994),(512,14831853656),(514,129757540212911),(517,517946396431851546),(518,1089995916944203918),(520,1139534415615557660),(521,927827290380279867),(522,78619242389530),(523,124807925784691),(525,5030602150373612557629543152476217),(527,114907086069847),(528,1089941486218739760),(530,139100771770541),(531,133055739748507),(532,138553499295945),(533,569521335144991680368236150919),(534,1035951616198672408),(536,7896057746692873887830),(539,48384350765126),(540,48384350765078),(541,86870009020464),(542,47834259308566),(543,1139543212044173516),(544,842269348727087239),(545,576514084792033297),(548,11677876287),(551,4665466772237951104937732906835994),(556,1085497266528034875),(558,927841586246377526),(559,8412692696941886718105),(563,127005807804470),(564,15167873163),(565,616566985757421332853243265200),(566,544999333096513592),(567,1035945575932190859),(568,1139544310683238557),(569,8744698040578771058832),(570,9150404794865546657839),(571,72846340947976033670979778),(572,1139544311152943261),(574,846779546028187787),(575,132506319282349),(580,121509860958346),(581,1139543212379463849),(582,67076383916058),(583,67075712827418),(589,122406174417886809864421391),(590,68723637968952),(592,8892348571956647878833),(593,563017031214751806),(597,9150296712869919252510),(600,4612235521360850067548),(602,70376932360251),(604,138553297805468),(605,132505983885488),(606,74962255829776474208657425),(607,1121528813467541680),(608,517946946456313882),(609,132505983885485),(610,563017031013376062),(611,1117016414861123641),(612,3800421135787424604191),(613,62128917282833),(614,43433863667734),(617,72846193220876314833387662),(618,62125561430054),(619,8187928623),(620,9150670557827942711496),(621,9150427321111833264248),(623,1085494515534741673),(624,9335169527061703041229),(627,8264961087021922312218),(628,3959676950),(630,1859799),(631,8597119600884155211944),(632,4501514514075243495480),(633,33853944681719847509622818),(634,8892321535513731235894),(641,8486466158589753508040),(643,7932924206644854997131),(644,1035911485366591512),(645,70375254392861),(651,128106460790951),(654,41875550232383128860478830525384286350),(655,109413622153383),(659,2454431560583041301546289728946210),(660,8855279415932480438384),(661,1049465718582927530),(662,4908806166554768341194933590171710),(663,9335115465721481019580),(664,4464634536726706446361),(666,9150548926543679635502),(667,563017027590373402),(668,7896026205551488917518),(669,4722911482202070376473),(670,9298001282498743730330),(671,1080992019110232245),(672,4624949001099813052472647364362295),(673,9150666052577034363022),(674,7674777888649570017451),(675,1035907086716624945),(684,133049095176302),(688,4161241136),(692,544983388365709337),(699,15053047628335000698926),(702,309521886228307428464094838833),(703,788217356300263559),(704,9150404781668655423514),(705,76473745654666870870523982),(706,131953543487632),(708,1080980472493310064),(709,66524614721591),(719,38689684948261346463703065),(720,4243142982560129671193),(722,9150553421901131235448),(724,4624869766891562727773359695814790),(733,4464630027627574779929),(734,76473450389656556132491435),(735,102816753819818),(736,56523997470041351514079371),(739,576527279267217495),(741,1139535512979595432),(743,76473708765689470172643472),(744,932332544376094855),(745,9150688575525389566132),(746,13087760559),(758,6862873411290911219770),(759,391843957598109727),(761,544999333096521784),(764,819742001720664094),(767,1116992773347065904),(768,62126568177681),(773,614091105974079552172769075408),(781,1040431573171953687),(783,53331280486429),(784,837749804301860987),(785,1008892084880891931),(793,1017926778034184361),(795,8590835771),(796,74961038556363733322481784),(798,123160135016604),(799,9335137994166723264692),(800,73148535058970547509977136),(801,842269346176155704),(802,8929264525865199591447),(803,1135020366264647741),(805,124258706907275),(806,8486511163792654278743),(807,73148535058970547510018103),(809,1116994972370288697),(810,391858252256043039),(811,927843788423544859),(813,139104597278893),(814,14351864145614343323654),(815,8486466158039661658246),(816,14315123789751604543522),(817,927828394523099279),(818,139104395854000),(819,10603716663),(820,73146874978112403287818288),(821,1135043453593067613),(822,14499591248083033849922),(823,963869287847886934),(824,14610325770565971460142),(825,12215107647),(826,10884029392041627942946),(827,9335142498862103412847),(828,1116992773749678110),(829,1117024661197946937),(830,614090803521236674389535293470),(831,391856601981771793),(832,80273610948675),(833,5030631860629925501287845489025080),(834,14462751817976295047214),(835,73449401720558669591036038),(836,3187043),(837,14942313105852063088706),(838,68725986779184),(839,3187015),(841,9150404802561121312798),(842,623994926674791748855006740509),(843,9298276038911934242894),(844,1085463728806281351),(845,968387730009702535),(846,711649014735487006),(847,3252579),(848,1035908187906162790),(849,8188207151),(850,134706483789994),(851,174245343525695840191992633337432903319618),(852,1089951383434608754),(853,1080944184179867760),(854,702641815480746012),(855,1116972981198831736),(856,517967289367846934),(857,1135039061385666699),(858,463924642386993199),(859,2040035),(863,1859767),(864,576527275911225361),(867,68723436617776),(868,1022419930287661190),(869,8929264559407821111350),(871,139104395853993),(879,932332544376094865),(886,10603692088),(895,47832447049754),(896,73146911885126194607210610),(899,100066228953142),(909,12483256440),(910,133048960958518),(918,7158178969948368552070),(924,8929012349031186292850),(925,819735405792378934),(927,837749804301860922),(928,50582501416991),(929,8855364983772758269967),(930,927821796849270862),(931,138553498493024),(932,69519950035413760782483590),(933,138550948626493),(934,8389402712),(938,4464548965584940433487),(940,9298194941127722131495),(942,1026919683100868776),(944,1135006073687965820),(946,1117019165250486383),(948,62569069307998211073687698),(949,492756659374724916684545671246),(951,16241279086),(952,1135033558256984175),(953,76171255409324907253022746),(955,1135040157474242653),(958,8855473096552094556231),(963,69520835506141545387188306),(965,1089973376619864118),(975,8265105217604838694970),(992,133053994713211),(994,1135009370880303128),(995,2039931),(1010,1139543212044296398),(1011,563013179299782685),(1024,126459206049903),(1032,111608148492375),(1043,58639802121816484214194232),(1044,131956832059503),(1045,8486430085806564032559),(1046,8855473083357954695207),(1047,139102986395821),(1048,8188125231),(1049,113813011112078),(1050,6862837357200896417807),(1051,131956831797359),(1052,95665699823678),(1053,70372502659089),(1054,9150621011629736509529),(1055,5132063720829625326867595944067266),(1056,9150666047626010296409),(1057,113813211979918),(1058,1089933788831801367),(1059,1008908577555079195),(1060,66524614721561),(1061,58639802157848032563159194),(1062,72544035516906956923576379),(1063,70376126660667),(1064,2080555022),(1065,68311208714765065155330182),(1066,576527830096863294),(1067,66524144877606),(1068,1933507),(1069,1013424829015400495),(1070,126453904359487),(1071,6899906538517120073863),(1072,66528037232687),(1073,1080949679992873053),(1074,436896996570619935),(1075,1080949679992578107),(1076,6973711533054597242934),(1077,68727195156542),(1078,8892398120348641968299),(1079,9335137996365880688828),(1080,1135039062660849834),(1081,614091105974070521880817033358),(1082,76473708765689471380701358),(1084,8965991420966902775942),(1085,4501523515776000548895),(1086,66526963753040),(1087,824246153319137415),(1088,1089954680358576217),(1089,9150666047622251733039),(1091,129754184671371),(1092,1135033560404377661),(1093,76473708761179822694613180),(1094,563003283695140895),(1095,139104396050640),(1096,1085497268139466959),(1097,139104396001482),(1099,963850593868234838),(1100,9298194907592081063965),(1101,70372771192880),(1102,5132046388157954950503711359869073),(1103,16912957563),(1107,1134987379708313724),(1108,1008886590141939808),(1109,111608819581010),(1110,9335079445721964413122),(1111,544965794837291033),(1112,8412728726839155613899),(1113,563017031751680062),(1114,70376462598206),(1115,68916704763853643288092819),(1116,16980418780),(1117,68725987016733),(1119,9150593984536427307062),(1120,517946396499173414),(1121,1117015865104793657),(1122,932341891634380959),(1123,4722929496602459209788),(1126,102816149790886),(1127,788217356300238987),(1128,842269348257251467),(1132,932341340804694166),(1133,133606502359210),(1136,968388282987126926),(1139,626472622208469602207538938050),(1141,66526963761232),(1142,1035945575462789254),(1144,50582501416986),(1145,1040432130981970062),(1146,1035941174596984862),(1149,70377133686846),(1150,1035930179346415677),(1151,1089973374874959933),(1154,64684246675877801038110802),(1155,25840603807761),(1158,842269899086766219),(1159,4058499894839288782862),(1160,9150670557827942449320),(1161,846779546565255338),(1163,6510280733),(1164,563017031415988283),(1165,138553498763357),(1166,13557538989),(1167,355818457503285265),(1168,842273747041992855),(1169,1040445877024571527),(1170,68723637944349),(1171,576522878737408017),(1174,102265051635847),(1175,833263249520951440),(1177,1139543212379472041),(1178,549502382632525850),(1179,4612235524110098899003),(1180,131949046661206),(1181,7651246166),(1182,102816753819802),(1183,517946396499173398),(1185,8892375592454631850127),(1186,9298275992726473170974),(1187,113263389532303),(1188,752161617823416390),(1189,139104060407989),(1190,136354944974934),(1191,8053899350),(1192,16710942806),(1194,136355750281302),(1196,7651115062),(1197,806178421851078678),(1199,4464503913093844484121),(1200,279253416017076246),(1201,53199193063047703353057306),(1203,97315369500732),(1205,34760712756848120325087279),(1207,136349642858551),(1209,139104597450972),(1211,8892357580805304344770),(1212,16242229475),(1215,68727597850653),(1217,15167774859),(1218,8120623152),(1219,139104396001450),(1221,132505043869835),(1222,96216797241383),(1225,14361845782),(1226,136352528539703),(1227,102816149790862),(1228,4501523521823851372599),(1231,1085481321395208337),(1232,1117015867319386169),(1233,130303873360014),(1234,103915594293390),(1235,139104396050608),(1236,96218677321870),(1237,15089999657227509891106),(1238,70372435558425),(1239,1085481323139809415),(1241,1085497268072218825),(1244,96218878623886),(1245,1085491220020134095),(1248,131953073455153),(1249,131951059410991),(1251,932336942758183047),(1252,1089973372055707675),(1253,936862535503962271),(1258,8412728726839155589314),(1259,851282596235452572),(1261,9187505493132019597506),(1262,4612235524110098907218),(1263,71633577741666679998275676),(1264,8389091376),(1269,1116994974383554608),(1270,96218408804491),(1271,1085492319867273425),(1272,932356186829086879),(1273,1085491219147604166),(1277,8892357587952331268290),(1279,109407313256470),(1281,1094477526070542490),(1282,1094506661450473502),(1283,139104060383445),(1284,1035945575999725773),(1285,65288783413194361027068039),(1287,8486322025807343861928),(1291,70372703993885),(1292,8254881848),(1293,463918595878543382),(1294,553996086655246361),(1295,1139544312226742453),(1296,517970587902730319),(1297,6715263390866586460175),(1298,133056142303399),(1299,391847254522282009),(1300,68725986902042),(1302,69520097528291110731694167),(1305,391845605254864921),(1306,66524614721592),(1308,1085468127255675049),(1311,8412728726838417309849),(1312,134702725243050),(1315,616567892931491473280401424568),(1316,114363102093451),(1317,8597218666330316988586),(1320,837755296758882326),(1321,139103389212877),(1325,436896997308817433),(1326,68915671611059932532818076),(1327,1089975025887764626),(1328,544988885387018265),(1330,72543444946354481026818077),(1331,810743601982406719),(1332,544999334170386520),(1336,1049399193229869126),(1338,8338775100862745526428),(1340,103366643802266),(1341,1035941176476033082),(1342,1139547061408456877),(1343,7637740263871517638790),(1345,139102986346675),(1346,66524144853009),(1348,544997684231815238),(1349,6510313560),(1350,132506319446221),(1352,549471592951029786),(1353,8486322025257252274310),(1356,4462635249165255837419295248351370),(1359,576527829425578046),(1360,68724979916829),(1362,9335142504911968256201),(1363,68723436568605),(1365,1139544312227045589),(1366,355818457503318033),(1368,549492487027834906),(1371,47832447049742),(1373,4612235521360111566877),(1374,53331817357341),(1380,1135040154655219760),(1381,544983389170819097),(1385,1139544860908806301),(1386,8929070911221921120426),(1387,139104395952309),(1391,7158129430352400441490),(1393,1103448986633388114),(1395,76473450443706893184426066),(1396,837770144125821017),(1399,139102986281117),(1400,8929066404872709161106),(1402,4381495706021261461097490666356870),(1403,83020846137431),(1405,797232803033186448),(1406,1139543210836074669),(1409,9335169527061367455956),(1413,139104395927753),(1416,9335079443521531822237),(1417,6899911046515867771027),(1423,927844339857875103),(1425,76473450466229296280797378),(1426,136351656902713),(1429,76472823227382396752470203),(1430,1139544862318100653),(1433,9335137994166119268546),(1435,1017924578943811722),(1437,138548934877277),(1438,9335169526510806311126),(1439,64383048328715367900954771),(1440,563016481593065532),(1442,47832715681823),(1443,1094477525197996179),(1444,15168258157),(1446,102816284008602),(1447,68727597703193),(1448,8928940288138948984946),(1449,1085495068646301872),(1450,644075225155715142),(1451,576514084456497177),(1452,102816283877515),(1455,6457126115808912064572),(1457,68727597416501),(1458,14315123789751940145186),(1460,8412728729037172129949),(1461,68917073725758914401157277),(1463,851283146058317978),(1464,102816485294234),(1466,8892398110452433166478),(1467,896312544523829383),(1469,1085463728604979342),(1470,34086941048846),(1472,1049465169229701254),(1473,1040428282691272873),(1474,103366643761299),(1476,34086941073422),(1477,968388282986668167),(1478,1103514961828012178),(1480,8929066404873044705419),(1481,1085494517682217105),(1482,1008889885857620023),(1483,70372771160089),(1484,1135011021960085660),(1485,1135011021960126620),(1486,9298001285247925452954),(1487,873796744135131270),(1489,752135226322731030),(1491,113812541137055),(1495,97315370016827),(1497,824246153117778006),(1499,1040445877024710791),(1502,1035947225669755014),(1505,15168282794),(1506,8892344068353730928655),(1507,8486430102296889712670),(1508,9150404802562128052254),(1513,76170628643448889009602715),(1516,1089970077414260850),(1520,58639839069354975732777094),(1522,837768498281513018),(1526,6973711525362110013470),(1527,1117025214175510701),(1528,9335169527061367193780),(1531,941312800562167878),(1532,851276548451590279),(1537,1026933977020448906),(1538,8264857502583775559738),(1539,101716571013289),(1542,9335169526511208620205),(1543,139103389049005),(1544,139103388950701),(1546,842269349196808334),(1549,1139547611231781052),(1550,3800466176182080364561),(1554,1017926778034184330),(1556,819754099772031039),(1557,124258371461295),(1559,1040445325188653191),(1561,8892141388779454971934),(1564,132506319184045),(1565,1008923428546789520),(1567,138549069307934),(1570,72846193360509896266252482),(1571,1139547610761617589),(1573,83568655515672),(1574,139104597450940),(1576,9150548930945954291766),(1578,74959009283906837427200087),(1580,1117015867252736089),(1581,1121528814205788361),(1584,1040418383730794526),(1585,86869069840414),(1586,8855473063568490938479),(1588,3800466176732373311510),(1593,8486344547104015368326),(1594,76473598022154291630325941),(1595,53330273763357),(1596,63227824889878),(1597,563017031415988284),(1599,549489737913221194),(1600,70375254491216),(1602,7583760431),(1603,8892393607397393285176),(1605,129757540368588),(1606,15235178663),(1607,680106769611423799),(1610,9298086833846011830353),(1612,114912791191690),(1613,1049399193229869094),(1615,16175112368),(1618,544998782669348889),(1620,62871780211585455974137882),(1622,4243016880121228550169),(1623,9335137993064527020204),(1624,1085481323139948679),(1627,1013431426086387854),(1631,6789226075725204021383),(1632,1116991675178483832),(1634,968387182133108874),(1639,711654513434615946),(1640,96768768712870),(1642,103366643605651),(1644,1139543211641249949),(1645,9335169527061702738093),(1647,68917073748281861346967709),(1648,100616991866926),(1649,76171477310752275358351477),(1650,86871888846983),(1651,124806650757288),(1653,1026919682631073959),(1655,1116978477884440669),(1658,7490224873471770607772),(1659,873801694353686703),(1664,8375664084311025746090),(1665,70372704059421),(1666,9335137963375833579550),(1667,4612235524110098858013),(1668,1085464828317253678),(1669,810742502202212376),(1670,846779546028318867),(1672,1026919682631098536),(1674,8486430115490425069607),(1675,549472143847800858),(1677,4058499894839288782865),(1678,69520097334598938997153850),(1681,517967289300475929),(1683,963853886832238615),(1687,86871888060443),(1689,16712040618),(1691,1035926881885814886),(1692,9150620988537844391975),(1693,932341341543014539),(1694,1085495067438088337),(1696,517967839056322615),(1699,4722875423716425531439),(1701,36573806464468972835561497),(1703,1294399),(1707,1085463728873529489),(1710,11879292987),(1712,9597050911),(1714,9297978736457355091994),(1717,932341891634380939),(1718,932345739992227975),(1720,8389091384),(1723,68727597391927),(1724,932341341542989959),(1725,139102114128042),(1726,132505044361386),(1732,126457662529583),(1734,66524614680624),(1735,1121528812259319953),(1736,53330475188272),(1737,139104395796656),(1739,95667712679960),(1743,62126568177712),(1744,68917073743777711762563266),(1746,563016481660272696),(1747,626470506071704371203474423965),(1752,8855256872091256086542),(1754,1139543211641364653),(1755,131955220668463),(1756,1116992772810154000),(1758,8855256872091256086554),(1761,73148498516796158119698478),(1764,1134986277444886544),(1765,8265136755452319170704),(1766,1134993974026280990),(1768,1080949679992332315),(1773,1134993971475775518),(1776,5756032717176168505360),(1777,78619242389533),(1780,68727597703255),(1783,102265185853575),(1786,8264983604474263158880),(1787,544992736026746935),(1789,1117005969499996217),(1790,9150404814659709632569),(1791,810742502202245148),(1792,70372771102767),(1794,549502383035179058),(1795,563016481592795165),(1798,1026919682966642856),(1800,102265185591326),(1801,138554706968699),(1802,138548129783824),(1803,138550679920694),(1806,16241868923),(1808,102266796204086),(1812,9150422813660022513722),(1813,1139540460714565787),(1814,9298122867041077305433),(1815,9298275991627162722397),(1817,76171477310776463539830844),(1821,131953677680751),(1823,1135009369000501275),(1824,8929151952371149709393),(1825,12281905238),(1826,124258371461259),(1828,131953878589552),(1829,1103514962096447634),(1832,9297969755651815989363),(1835,8855401009271242760281),(1836,7896044216647773003834),(1837,4612231017210728382493),(1838,1134992876326314011),(1839,837755300987248698),(1840,133053188816998),(1842,1035913683047768091),(1844,7158178974346951868550),(1848,544998783340699670),(1849,9297843626821280489496),(1851,1035951073422860384),(1852,1135033563760001135),(1853,1035945575932354699),(1854,9298167937122211668057),(1855,8707800065326412341423),(1857,1080990366889271354),(1858,1080990369439408224),(1859,74961665921321318558793817),(1860,1080966173405634672),(1861,9150666047630171045977),(1862,1116994970424639603),(1863,9150593984536695742522),(1865,1117024664419237999),(1869,66528037167129),(1870,72541157644677579078049839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574920 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6014802307e9 0x1aa45cf80a51699 0x29604a80290f92 0x20242d4818b0e65) (w 0x29404a80290f92 0x11c20684688317 0x29604a80a50316 0x2520c5c51b1871)) (q (w 0x1ccc07e830312c6 0x1eac4118e130e2a 0x87c1818420881b 0x103441180570e2a) (w 0x17406f440d8f56 0x1eac38a8733081a 0x345c0e28b5e81bf 0x103604a830306fe))) (q (q (w 0x1032207c44d1175 0x1c5470980570202 0x37c04388230f56 0x1540e3440d812a) (w 0x345c24681e10072 0x298441040398252 0x32041bf83d5048e 0x1fe4252861d0aae)) (q (w 0x5042b888150e2a 0x1bdc3ee837f1036 0x4a62b684c480ab 0x1540a78e411901) (w 0xdfc3fc84a50252 0x1563ee87150606 0x1f740a8837f0d29 0x15438a80df081a)))) (q (q (q (w 0x208c3d580df081a 0x290202ace1300ae 0x2df439940df83aa 0xc6412a805d0286) (w 0x2541bf817d02f6 0x95a094c12b01f6 0xdfc4b341c7861a 0x91e02b82f903c3)) (q (w 0x1ccc1238415132d 0x91e04a80fb06fe 0xb9c2028b751849 0x1aa4016819d12f2) (w 0x45c08c821d0432 0x7540e382470286 0x38aa094c129012a 0x182429b41438256))) (q (q (w 0xdfc3228138848f 0xbe4404812484af 0x2c442e686308607 0x1e4a210c3f312ee) (w 0x15c440a85e70c82 0x20242c784210fba 0x2f6410f837f0f92 0x108604a823b046e)) (q (w 0x20544d985cd1b4d 0x1f742b8855b189a 0x19da22bc7c91012 0x2c444d983830a8a) (w 0x115c3e4880915ae 0x25411d823717b2 0x23fc210855b08af 0xb5c68b82f90606))))) (q (q (q (q (w 0x2082181c2471046 0xc0c25a448d857a 0x226a252c01d00ae 0x129412388230702) (w 0x18da262c21f00ae 0x129440d88150ad6 0xdfc12c453780ae 0x72c212825084b3)) (q (w 0x2e0c13e8bd8884b 0x151604a81d5169a 0x7140ea82470f55 0x35c43d5457b812a) (w 0x2541bf87c90582 0x24a2d4c2af0b0f 0xf420cdc1990336 0x155228bc21b0a2e))) (q (q (w 0x1e4a2fbc9f1144a 0x146410545fb935a 0x2c94278420b930e 0x23cc10585d91036) (w 0x278441186771102 0x21c3b7863b06fe 0x1c540a4821f012a 0x82e26281c50276)) (q (w 0x156c18a842108ad 0x8dc5ec876f00ae 0x2b24210c0950476 0x1f742b6881b08af) (w 0x1dbc09d87150416 0x44453c420b843e 0x111c50544c58616 0x1ce40b088bb07ea)))) (q (q (q (w 0x2e1413f88230d52 0x234426782ef189a 0x7542df80df014a 0x9fe04a84c50e2a) (w 0x9fc0e381290a79 0x8dc11e8bd9098a 0x1c0213fc0950476 0x1f7440a88d9045a)) (q (w 0x9fc40d856d0ad6 0x294468876f03aa 0x15c4d6427f812a 0x1bdc28cc21f098b) (w 0x18c607080d10f26 0x4ec40d84570e29 0x18c446c87dd0ada 0x3ec10f876f012a))) (q (q (w 0x18c613f87ab0416 0x87c267845702c1 0x1dbc2b6881b047a 0x4ec38a4161812a) (w 0x4ee13f87ab0292 0x5843ee82a30bf5 0x1ce40a3813b0dee 0x1eac10580fb0c62)) (q (w 0x15c04a821f04fe 0xa8c4b087928277 0x62437b837f0182 0x25409d80870436) (w 0x14dc61786a882c3 0x75c0e280fb021a 0x25446281d50f56 0x82c0b088d88417)))))) (q (q (q (q (q (w 0x345a0b0c13b012a 0x91c18188230392 0x1eac0b087150202 0x71431d805703aa) (w 0x4ec04a876f118a 0x71408084a482c3 0x82e28b85988393 0x492123c515134d)) (q (w 0x161c19b882305f2 0x15c1bf8809055a 0x15b440d86f70276 0x9fe3b781610fba) (w 0x1dbc3ee85711cc1 0xcdc13f8792866f 0x91c02a416182c2 0x15140c5821484ff))) (q (q (w 0x33dc0ea881b102a 0x23643ee852d0ae2 0x29431d837f0f92 0x29604a876f0276) (w 0x29408b81d515bd 0x29609d80950f92 0x103440d8381124d 0x15c46281c5094a)) (q (w 0x1b5405287ab0292 0x58404a813b029e 0x1ddc640433781f6 0xc0c0e28215048e) (w 0x15b42b8881b102a 0x53c19b87dd1c82 0x18ec02b809501f6 0x5840a4813b0ede)))) (q (q (q (w 0x852123c0a50f56 0x7240a4809504fe 0x15b42b8881b102a 0x1c5409d876f0fba) (w 0x2943d581610292 0x23640eb8b50814b 0x4ec04a80a5118a 0x2722052c24702c2)) (q (w 0x1bfc09e805d132e 0x179c49d8793019e 0x294399809506fe 0x42429b413b89fe) (w 0x25410c8161838a 0x86609d80a50e66 0x30ac0128b811285 0x1662123c8cd132e))) (q (q (w 0x82610483c51496 0x86410481610aa9 0xdfc3c982470f56 0x25e40528733012a) (w 0x15ac40d85710fba 0x5863b7813b102a 0x17746b680931041 0x20542b887dd02c2)) (q (w 0x4ee3b780950276 0x1ccc2f382570f25 0xaec38e4161814a 0x87c1bf833b0556) (w 0x23fa104c0570276 0x10842ad862901be 0x1ccc1bf8b7c8433 0x8645ec4257814a))))) (q (q (q (q (w 0x4ec04a82370476 0xb45ba421985f2 0x13fc35489790a9e 0x29e423e811307ea) (w 0x1eac38a857703aa 0x208c4f083091356 0x1d5c0f082f90432 0x1dbc02b81f7100e)) (q (w 0x4ec04a8579043e 0x95c031805d0fba 0x8f436a80a50e66 0x826104813b012a) (w 0x206c2b581611029 0x27220b0c76f0412 0x1ccc04a81ed14f2 0x58407d813b014a))) (q (q (w 0x1dbc2b588448413 0x1cca10cc0a50e66 0x58405282578212 0x7545b78a7884ff) (w 0x8ec5ec827f0f56 0x4ec04a82191036 0x4ee104816101f6 0xbdc13e839317b1)) (q (w 0x1ccc04a81d514f2 0x8240b080fb014a 0x29439989c90276 0x16a43c940a582c2) (w 0x208432888230bce 0x1e4a09dc81b0bb2 0x208432885e704b2 0x4ec1bb881b0bb2)))) (q (q (q (w 0x5862d488208277 0x1f2467b821f1b19 0x16a2104c09506fe 0x8240e3882300ae) (w 0x179c26f88210f26 0x4ec04a81d50bb2 0xbe41bf864e838f 0x8262f3879300ae)) (q (w 0xff41fb89470aa1 0x8662ca85970a22 0x71c404812500a9 0x1eaa12cc2090276) (w 0x15c33441c98392 0x71c1bf8259043e 0x179c2ec83a284b3 0x96402b815706fe))) (q (q (w 0x85213ec0a50ff2 0x1bdc2bd8b970d96 0x208c180805702ae 0x4ec13e821f024a) (w 0x1eac40480950412 0x2943fc8259038e 0x9640a687330212 0x2943fc81c70f56)) (q (w 0x71e02b8b968277 0xe1c62283d10769 0x261c4478b0b041a 0x29e2104c3590cca) (w 0x272c12b4259825a 0x1f741fb80950a92 0x20542b5881b0ae2 0x4ec05287f90af6))))))) (q (q (q (q (q (q (w 0x17f45b542579046 0xf4438a83830376 0x164c73f820d0392 0x1f2440482570b2e) (w 0x15c43ee83f7012a 0x15ac40d80a50ff2 0x6ee3d5813b102a 0xfdc31a81e10b2d)) (q (w 0x2943fc85710fba 0x20543b7856b1036 0x163452541c98276 0x95c5d7859884af) (w 0x1f741fb80950516 0x206c05287f90ae2 0x18d409d88150ad6 0x208c18081bb0392))) (q (q (w 0x5820ddc7ab0ede 0x2f6406f85bf148e 0x11fc12b82470476 0x208c0dd81d5080a) (w 0x25e404a87c91012 0x15c43ee86350516 0x20543b7856b1036 0x37e05287f90276)) (q (w 0x304456b86cf17b1 0x1f741fb80df01de 0x1dbc2b585711036 0x205405287f9012a) (w 0x136206fc13b12f2 0x25e42ad82090bba 0x1f2440483f702c3 0x25405287f90276)))) (q (q (q (w 0x206a0ddc0df0f26 0x9040dd81c990aa 0x15c09d881506fe 0x156206fc0df0f26) (w 0x205406f87dd0ae2 0x72206fc01d0276 0x15c09d881506fe 0x28243ee41bb803a)) (q (w 0x9f609d88150ae2 0x20244ed84630ede 0x9fe05287f90f92 0x28fc37b82bd0b0d) (w 0x15c43ee832d04fa 0x6ec13f88210282 0x1fe41bf87c91012 0x15c09d8815014a))) (q (q (w 0x137400e80df1046 0x1f7213ec0a50ff2 0x9f40dd83f7153e 0x205405287f906fe) (w 0x6ee00e80570276 0xc0438a82590f55 0x208c04a82f90612 0x15c43ee89bb01be)) (q (w 0x6ec09d88150ede 0x123212cc0a50ff2 0x55c25486f708d6 0x208c2c387c91012) (w 0x9640f084bb01be 0x15c43ee89bb00ae 0x6ec09d88150ede 0x33da0ddc0a50ff2))))) (q (q (q (q (w 0x6ec02a853d0252 0x1f240f085970abe 0xfdc04a80df00ae 0x20543b785710fba) (w 0x96405287f90276 0x15c09d88150392 0x29a202ac01d06fe 0x15204ac8e71ce6)) (q (w 0x25402a40a58bc2 0x178437c86e90de2 0x1bcc22d8461088e 0x1574305409588c6) (w 0x25437a89fb06ae 0x1bc437489d508c6 0xde204ac5e508b6 0xc7c62540df893e))) (q (q (w 0x4ee0a08129886a 0x19242f082cd0281 0x1b8c18f86f90df6 0x277c20241bb8bd2) (w 0x1784276849100aa 0x15c401986eb1376 0xc7c0dd863b0ae6 0x1bcc04a85e90dc6)) (q (w 0x6ee37d86f90c92 0x2544dd84911231 0x72454f86ea8393 0xc7437c86fb0c92) (w 0x6ec37287c50de6 0x6ec2dc80a48377 0x17942ed86f90df6 0x22b44fd8aa48377)))) (q (q (q (w 0x1bc404a8c450bc2 0x1b720e4c1bb0dd2 0x71410f86e1040a 0x82402e80910786) (w 0xf442ad854f1b26 0x3bc2ed81c906da 0x6ec4fd8c45115a 0x25e404a86e90de2)) (q (w 0x15c409d40918bc2 0x1bcc25389bb0dd6 0x7404a81bb00ae 0x2462f280910bc2) (w 0x1bcc2b585e105c1 0x4a404886f50bca 0x25608084c08123 0x156c5858a0708f5))) (q (q (w 0x4ee2ef80548253 0x1520ddc49711e1 0xebc37941c98bae 0x816260805483c3) (w 0x18e36180630f09 0x82637a80c90f21 0x2e3212cc7f70d62 0x72055c0ab0b5e)) (q (w 0x314048427d8bbe 0xcaa13fc1b10123 0x1bfc01e40ff81fe 0xc0e1fb83ce85c3) (w 0xd241a589f30f65 0x8162f08204866f 0x152048c0911a4d 0x1a9431343578b5a)))))) (q (q (q (q (q (w 0xdde0e282dc86db 0x742c788551039 0x2b7c27685e1080a 0x14440b87cd03aa) (w 0x2141e88005076e 0x11ca1bcc05706ea 0x13b404b854f03e2 0xc09188c51352)) (q (w 0xdd404283d1000a 0x1fec0dd882483e3 0x4ac0a6812d0c5a 0x7c449681230a92) (w 0x1400180fb0f5a 0xdd404283d3072a 0x14420a412386f2 0x1445af8735076e))) (q (q (w 0x2e1417c8057076e 0x1fba0ddc11701f6 0x179439a804d0b02 0x3ec11684db0d5e) (w 0x1abc0038580809b 0x13407d843508de 0x178c4bc8c2a83e3 0x1fba1bcc04f06e2)) (q (w 0xde4357812303e2 0x4f439a404d809a 0xedc028805d010e 0xedc0288b5e83e3) (w 0xde60f8805705f2 0x15ac40e891309a5 0x23cc40b87cd101a 0x9041db80510282)))) (q (q (q (w 0xbb21bfc05706f2 0x21435781bb04be 0xdfe1bc837f00fe 0x1440f88ba30439) (w 0x9341bf8795076e 0xbba176c37905da 0xde41db805112b6 0xde60c4837f0f2a)) (q (w 0xde46bc86390439 0x26a2176c2ed0376 0x15ac14041f183e2 0x2d1c1db8051102e) (w 0x6ec10a823b103a 0x26a469d80850d5e 0x33c4a6437980ae 0x7c41bc85e70f2a))) (q (q (w 0x7c64d480870e6a 0x1be407c854108bd 0x203406780c50fde 0x28c1db80510f9a) (w 0xbdc1268b9f0526 0x301c1db80510f9a 0x6cc0c480870e6a 0x2d1c0cb8979102e)) (q (w 0x26a404286af0376 0x7c40c987951a76 0xbb406787ee83e3 0x7b439a8a0f0bca) (w 0x2e7c660879511b2 0x2e1417b8b7104be 0x1f34002800b0376 0x2140bb41bb83e2))))) (q (q (q (q (w 0x33040f689a51ad6 0x7c43e68b7105e6 0x6ec02643798376 0x142c3fd404d86f2) (w 0xbb406486f902a2 0xf443f7879507aa 0x48c01681990e2e 0x136c088821d045a)) (q (w 0xde4026873503ea 0x13602b81bb03e2 0x92436b82451039 0xbdc10e821500da) (w 0xec439a82f305f2 0x2552036c80d16e2 0x1cd43ef891f019e 0x20345b883b10cce))) (q (q (w 0x6bc48686d70f2a 0x1b450180030346 0x87c10a406d809a 0x85401289968247) (w 0x1e5433382f912ce 0x9602b8a0305e6 0x2045fc89a91981 0xbcc0368879004a)) (q (w 0x963e682f716e2 0x10ec036c08110fd 0xbe452f81990246 0xbcc02b8005004a) (w 0x1343b281408247 0xc7c012801d00ae 0x48c357825f0f2a 0x1fbc06083248247)))) (q (q (q (w 0x2e446a7850711a2 0x15440b804d0fbe 0x1d9414080250246 0xbdc02b8025009a) (w 0xbcc1888cc0804b 0x9c47d412396e2 0x14442cd414180ae 0x247444384051932)) (q (w 0x8540a0856d103a 0x1f7c17981ed03e6 0x181c41241a3809a 0x95460a8cc0835f) (w 0x20920ddc1d516e2 0x940918cc10346 0x297a091c1d516e2 0xa020d1c6630bce))) (q (q (w 0x68c4258795063e 0x6ec17982f70f9a 0x20742b681970bbe 0x945c1823909be) (w 0x75402687df0246 0x2df439a402580ae 0x48e01280fb00ba 0x48c0d1c08109b5)) (q (w 0x940d18d4f004a 0x68e5a380548247 0x351a0ddc05711f5 0xc0426041f180ae) (w 0xc040928e78848b 0x334212fc82905f2 0x15c25a4281846e 0xc96194806485db)))))))) (q (q (q (q (q (q (q (w 0x1f2194c8db00a9 0x15c415407d80ae 0xdfe34b85f286f3 0x1521c0c5e300a9) (w 0x171402a425b84b6 0xe8e2da80548727 0x1521d7c4eb00a9 0x16c402a43b190f2)) (q (w 0xff62d980548787 0xcd219dc0570675 0x170c02a433580ae 0x105602b85f4881b) (w 0x185a210c0570be1 0x15c30e443b80ae 0x116e02b861888af 0x17aa22fc0571901))) (q (q (w 0x167413444618b3a 0x118e02b889a84d3 0x25e2235c057118d 0x2aac02a446f8b3a) (w 0x11f62ce8b0288f7 0x22d2246c0570a75 0x16745c8449f80ae 0x9e602b8278894b)) (q (w 0x174a253c057142d 0x167421344b58b3a 0x98e02b8262884f 0x29f2132c26500a9) (w 0x167466d44bb8b3a 0x13762ce8ce289a7 0x2fc2275cc1b00a9 0x15c31b450b8b3a)))) (q (q (q (w 0x145e50280548a2b 0x20ea296c0571791 0x16746e1453780ae 0x150602b86a68a77) (w 0x380225ec0570979 0x15c2cf454580ae 0x15662ce8e328aa3 0x14a2bbc59d1c25)) (q (w 0x167443a405380ae 0x2b602b80ac8af7 0x209a221c0570885 0x1674270458180ae) (w 0x161e501805489c3 0x38722cdc59d15a9 0x16741da459f8b3a 0x16a602b8d02876b))) (q (q (w 0x2d5a23ac05708e9 0x15c54f45ad80ae 0xb0602b82c08b5f 0x171a163c59d058d) (w 0x15c42745b180ae 0x762ce801c8b67 0x4ba2dac59d15e1 0x1674166412f8b3a)) (q (w 0x9462ce8250859b 0x1522e1c0570c85 0x11e402a426784ce 0x17162ce878a88f3) (w 0x1f022e3c59d0ee5 0x11c402a45d38b3a 0x175e02b86c088e3 0x2152074c05701d1))))) (q (q (q (q (w 0x15c16145df80ae 0xb0e2ce85ce80af 0x392a2e7c68700a9 0x167413545e18b3a) (w 0x10962ce842484d7 0x5822f1c59d0bed 0x287c02a41618b3a 0x1561b680548bd7)) (q (w 0x1c6a1b6c59d06fd 0x1ea21bfce21055e 0x20041b1459d90ce 0x20a40f583990b12) (w 0x17c624c87fa8b13 0x11ca2fac31f00c9 0x101410789a3012e 0xb40ca8997184a))) (q (q (w 0x20400184ed0882 0x99439682f2805b 0x1106414806484cb 0x45c0b88a7f1849) (w 0x173a2fbc119005a 0xb40ea85d50b6a 0x3312016c28b0bee 0xb407185f711b2)) (q (w 0xb42f48074805b 0x234403d85c0805b 0xb62fb802d0a0e 0xc03d81d71525) (w 0x43e08788ce8a0f 0x18b4315856518e9 0x4241714565830a 0x17de0808a908b83)))) (q (q (q (w 0x17ee18e8d1d00a1 0x17f622284270149 0x19ca305c19f093d 0x155c22d46178e0e) (w 0x182e30b860a8c33 0xb2a167c283059d 0x121421c42cb847a 0x1c7c0d880650646)) (q (w 0xf437183b700a2 0x2c9424e443998a2 0x1f61db807c890b 0x53421c449d9c42) (w 0x185e30580a48873 0x185c4dd86010f21 0x18061db80510d86 0x4c430bca790065))) (q (q (w 0x337c1f88bd30a6e 0x12bc5b484ad0952 0x10e4592849d0c02 0x56436187830f1a) (w 0x1d8a21cc3b700a2 0x17943c78a790ae6 0x6c44838616893b 0x1c7c1db8051093a)) (q (w 0x1274242877e893b 0xfc45e9814d0262 0x2da425684a90f2e 0x1b0c3c1878d095e) (w 0x67c1db805102b2 0x1e4411985fe890b 0x1440ac86c31376 0x10e4242819f076e)))))) (q (q (q (q (q (w 0x1d8c03a871e833f 0x12162b5849e8873 0x1e3c0a68d4f0f22 0x26ec2d78784893b) (w 0x5346a784af095b 0x12fc6ae877e8c03 0x1e143b1819f14f2 0x4c403285710ae6)) (q (w 0x1e5c2568b69025a 0x1e0c3c681570c02 0x1e3c305814d1a9e 0x67a24ec49d003a) (w 0x1272256c1570bb2 0x6c448f46018bca 0x1b0c6a781570c02 0x53438f878502b2))) (q (q (w 0x1804256849c8c03 0x67e0ab819e893b 0x55c24e80a50a71 0x1c7c0ac819f00c6) (w 0x67e24e81c9029a 0x134a1c5c13b0715 0xc4428544ad862e 0x7b41c546018302)) (q (w 0x17d600e85f48c2f 0x80e18b85670405 0x159c275846f0fc9 0x176400a83b7062e) (w 0x2a2c3dd401599b2 0x12cc00a84471666 0x60c1018cd90922 0x164a101c4ad002b)))) (q (q (q (w 0x110c3ef89771936 0x1fec36b8d390ae6 0xca42728985102e 0x8dc70683d7130e) (w 0x49442c821f047e 0x60c0bd81810516 0x12bc2488471002a 0x159c18b82030c5a)) (q (w 0x80e2d48708802b 0xc5e0bd81cb141d 0xf5a194cc0f0f4d 0xca4221c5731872) (w 0xca6237828b0bea 0x110c732840b0e21 0xca423780150516 0xa7c1cf43298bea))) (q (q (w 0xc7c22f83848887 0xe1422f88c2870b 0x216414a43858516 0x2bf41ea8491070a) (w 0x176430084d303da 0x60c2b38329002a 0x37ec21087de852b 0x11c669784c0870b)) (q (w 0xe142ba852b07ad 0x165429181e907ee 0x134c0f68afd0bea 0xa2c2b383290bb2) (w 0x12b614a865b0b6e 0x30ec1eb8d5708e1 0x17d40f483b70aea 0x134c17c8afd0886))))) (q (q (q (q (w 0x159c23e831f0c02 0xa2c00a83290bb2 0xf5a256c4ad052a 0x130469788c508ea) (w 0x16dc2568385071a 0x148c22182950cb6 0xbe40f681e90b2a 0xca42ec84d30c02)) (q (w 0xc7c00a85670516 0xca61578420852b 0x117a080c1010e2d 0xca41ea87170be2) (w 0x165c2ca8523002a 0xca43fd43858ace 0x159c2ca8523070a 0x1362194c2950392))) (q (q (w 0x18f427583ad0276 0x18a421784b7052a 0x159c19481ed0c5a 0x185c5964329802a) (w 0x72414a83290b6e 0x7241c54329852a 0x3bc0324385852a 0x321a1c5c329063e)) (q (w 0x4ec1c5871b06fe 0xb5c14a831f0516 0x100c437438b8ace 0xe140f6838b0b22) (w 0x18b21c2c3290306 0x7242b383850c2e 0x36d42214385852a 0xc7c2c5438b8392)))) (q (q (q (w 0x36e41e68064875b 0xc7c145896f02b6 0x303407783d7073e 0x60c45689fb1366) (w 0xe2c0e4856708f6 0xc7c14a8329070a 0xca62b388590516 0xcea1c2c56710b1)) (q (w 0x26cc18f8bef043e 0x10bc1c289fb115a 0x13ac0c1862d0c52 0xa542b3832905f2) (w 0xabc19882068717 0x36e433c80610516 0xe2c4b7815b02a2 0x26cc60680ef07ae))) (q (q (w 0xa2c1c288ad13f6 0xa54275831f0306 0xbe43168629085e 0x12da103c5670652) (w 0x18a421782070986 0x5419482f90c5a 0x6414640158ace 0xbe42314019851e)) (q (w 0xa5628a877e840f 0x12320dac1b50019 0x325422f43298b72 0x316463c43318ffa) (w 0xe2e2b68790870b 0x1c4a1e6c1190949 0x772201c7a9157a 0xab429b41dd8102))))))) (q (q (q (q (q (q (w 0x12b60b88c248887 0xf5a261c66b0ff5 0x2dc467543d78bce 0x10140b584fb022e) (w 0x67428d81d50baa 0x5ae2f383cd032e 0xbe418f82af0669 0x48c0ea821f170a)) (q (w 0xfd40ee8087095a 0x17641e688cd03aa 0xf5c0b585e700ea 0x65e291842082d7) (w 0x1f5a0eec58b0f2d 0x13dc2b885891122 0x13ec27c836106b6 0x5fc0c18d370f7a))) (q (q (w 0x39440328335830a 0xf5e18f878c879b 0x176419a849f0391 0x1bc21ebc5dd07ae) (w 0x381c246870f02ae 0x1e3401e84050f4a 0x179c2f2803309ba 0x13dc19a856f0276)) (q (w 0x1d841eb880d09f6 0xcd60c2818302fe 0x60c0bf81bb0ec1 0xf320ddc335030a) (w 0x5fc0c283810bce 0x1b1c3d243358306 0xcd41218dfd080a 0x5fc3b083d709ee)))) (q (q (q (w 0x164c20481850306 0x327c10f84fb09f2 0x1d8401381bb100a 0x9e0c1817f030a) (w 0x13dc02883b71915 0x20e20ddc4fb06be 0xd4440287a5080a 0x7ac64583950162)) (q (w 0x5fc27b8185003a 0x13ec1ad841106be 0x6ec01388b90922 0xcc6fe81f0866b) (w 0xd4440287a5080a 0x7ac64583950162 0x10441eb835f09ee 0x13f431482f906b6))) (q (q (w 0x9c45c849109f6 0x6140bf81830376 0xc62013c3350702 0x18a40c181850262) (w 0x2cac45c84fb09fa 0x9c27d84fd0c52 0x2c61af83611172 0x87c202868d0f49)) (q (w 0x16242b98c9f0066 0x13ec1b0835b09ee 0x1d8401387f30f7a 0x5fc0c18d370162) (w 0x39440328131830a 0x60c2ec80b10392 0x1d320ddc18502fe 0x1d8424f80a51d0e))))) (q (q (q (q (w 0x6140c1817f0162 0x7ae01387f30376 0x4ec2f28e870741 0xd6c27b88050b12) (w 0x9c3f987bd06c2 0x6140c1817f0ec2 0x3a1c47541f1901a 0xf540bf8183030a)) (q (w 0x13ec27c81f10b26 0x7c601387f3101a 0x7c2098c13103d5 0x6ec0f581310bca) (w 0x3a1c51040b18162 0x17742f48d370cde 0x14461483810bce 0x5fc0c280270162))) (q (q (w 0x113427840278306 0x15cc03e40b1855e 0x1f2098c2410e5e 0xe6c350407d8482) (w 0x13a43d3417f8ae6 0x6164e085608307 0x20620ddce7d1049 0x7ae40b87f51bd2)) (q (w 0x7c63668dc908bd 0x12c219ac89f00c9 0x9c1b14351892e 0xd7e01388ac86b7) (w 0x27ea1b0c027116d 0x9c4ed4363804e 0xf360138a3e8743 0x2cca008c0270021)))) (q (q (q (w 0x9c59143d7804e 0x10460138b108813 0x3112256c0270eb9 0x9c4bb44b1804e) (w 0x13a60138c0289bb 0x3442275c0271139 0x9c41f44f7804e 0xcb6013832c89f3)) (q (w 0x2da227dc0271161 0x9c00644fd804e 0x14ae0138a5c801b 0x9ea1dac0270769) (w 0x9c118427b804e 0xfbe01383ee8463 0x33aa2b3c0270b05 0x9c2154583804e))) (q (q (w 0x4be013812e8857 0x11da1ecc02707b1 0x9c20d4477804e 0x92601382488837) (w 0x18fa1aec02706b9 0x9c04c4589804e 0x16460138da08133 0x5822c9c02710e5)) (q (w 0x9c12f4161804e 0x496013812484bf 0x318a013c0270369 0x33c4c941b58ae6) (w 0x27722fac7b50b2b 0x18063e78345068e 0x185e1a283471331 0xcea30ec5f50e45)))))) (q (q (q (q (q (w 0x125c16c462783fa 0x18c6180858a85b3 0x162c10f82f90249 0x17d22c5c2af0676) (w 0x744cc45f58bca 0x1ee231ac345068e 0x114422686e702a2 0x1f2c1a28341086e)) (q (w 0x1c8c2f287b50bb2 0xd040f745f58bea 0x15a437341ef868a 0x1f2c0f787b902a2) (w 0x1c8a0f7c3410392 0x2943da81ef0b2a 0x147c1fa41ef8c6a 0x160228fc087041e))) (q (q (w 0x7bc3cc81d5067e 0x1ec42b883ba8b2b 0xd04202858f048e 0xf5423787bf0686) (w 0x165435a8766848f 0x17d43df83470682 0xd1c1a086b48b2b 0x1ed231ac5f50f7e)) (q (w 0x1c8c55b8247014a 0x292c462805d0b32 0x7542fa828b132e 0x16662c78d32848f) (w 0xa2c2ed851f0c39 0x8ec15787cb0b32 0x18d43b381d5048e 0x21ac0e442478b2a)))) (q (q (q (w 0x223c3e782af0f96 0xd04538451f8b2a 0x17d43df8571068e 0x16645fb851e8b33) (w 0x1efc2b883430682 0x91e12387b10bea 0x1f1c3cc86170391 0xabc3e54247848e)) (q (w 0x91e18f8595048e 0xc9228fca890f95 0x7412387c30ade 0x16560e483258ece) (w 0x1f0c1a383411511 0x4ec3df4599848e 0xc942ca87cb0b32 0xedc02885b2864b))) (q (q (w 0x1e644a483f48b2b 0x15ac1a383410b2a 0x21c12387c30f7e 0x1f1c28f4595864a) (w 0x2942ca861c8a3f 0x91c24287c28b2b 0x1efc2ca83b700a2 0x1efc2b582ec890b)) (q (w 0x1e6428f82470f86 0x1f0c3df83470682 0x2d541fa451f848e 0x12143d883250686) (w 0x15ac28681890a3e 0xd041a382470f86 0x5ac30e43438f7e 0xa2c128834303ee))))) (q (q (q (q (w 0x1f3c1a185e5064a 0x18343cc81d50c0a 0x12161a1813b064a 0x2d3408b85e50c39) (w 0xd0c09d85ab049a 0x1e642428345068e 0x1472286c32503de 0xe6c69d83f50b96)) (q (w 0x1fc0b183690c96 0x934177850d0d02 0x75409d822d0b56 0x15b43d881ef0f32) (w 0x1f0c1a2834700ca 0xc941a1831f048e 0xd0421b407f890a 0xe043c04163868a))) (q (q (w 0x17743e541ef80fe 0x1fc3c08163089a 0x58c2f487b482c7 0x58e3dc807f0f02) (w 0x91e03f85e70f01 0x1d9c12388310f7d 0x582123c1ef003a 0x7bc03f8781067e)) (q (w 0x15c43d883f7048e 0x58c3df856b0f86 0x91e0f787cb0c02 0x58e0b181511a9d) (w 0x58c3738451086d 0x91c03285e90f6a 0x1fc3c083450682 0x1fc3c085e70f96)))) (q (q (q (w 0x7403f87810bba 0xe641ad407f83de 0x1ea20b1c34906de 0x38c45341ef83ca) (w 0x2dc400640e781ce 0x91e0ea8255182a 0x2e2a192c41d167d 0x5ec0e6433f87f6)) (q (w 0x36246848828839b 0xf04243813e8683 0xcc209fc63b00d6 0x1ea2198c4cf1676) (w 0x207c3c8881d0c62 0xd160fb80568687 0x189c09e861b0f21 0x4f61a2867b00ca))) (q (q (w 0x116a1a3c0cf18f1 0xa6c3d643698b72 0xdbe3f28ad68537 0xc7c18e85e90efd) (w 0xc7414e8e8e8783 0x4142fd85dd1a9e 0xc7418f877f0782 0xc7c18e877f0702)) (q (w 0xc7c18e877f0bce 0xc760ec8986853b 0x11242ee85351441 0x17a43b6831f00a2) (w 0xf062f383210eea 0x54421bcc551441 0x17a444b838100a2 0x48c04988a90d42))))))))) (q (q (q (q (q (q (q (q (w 0x2c4c46885e70bba 0xf046a78081053a 0x87417582a48247 0x48c0a383c1053a) (w 0x353c09180bf1a9e 0x31e205fc3c1053a 0x24840e98bb318aa 0x30414e83c11626)) (q (w 0xe046a780d901ca 0x1a82091c0bf0bba 0x48c08c8bb3086e 0x39406c83810bba) (w 0x179c1e08b13017e 0x2fe14e8d4f00a2 0x4641db846f1849 0x14427f8d4f053a))) (q (q (w 0x114467041238702 0x2fc0788d970642 0x14409183811442 0x3942f3885c8247) (w 0x179c35041d39a9e 0x353c14e81170232 0x217a091c12303a6 0x48c3b688971766)) (q (w 0xa741908119022e 0x48e05f8d4f05a2 0x1b6091806d1a9d 0x74e6a78123028d) (w 0x38414b872d05ed 0x1edc091829d03a6 0xb44190876d00da 0x214a0e9cd4f017e)))) (q (q (q (w 0x11bc09181d300f6 0xc843b6806d09fe 0x353c05f82d1053a 0xb442f387e90702) (w 0x75414e406d817e 0xedc29d838080f7 0x146190806d00a2 0x299c22882c50ef5)) (q (w 0x1b414e81d100a2 0xc8405f80f11b2e 0xa742f3893d00f6 0xa7414c8123017e) (w 0xc7c3838123017e 0x1b62d780519a9e 0x21f203dc05100c9 0xdbc2c440bf87d6))) (q (q (w 0x48e028849e81e3 0x1bfc02e80fb048d 0x14414741d3956e 0xa5e0288b88851f) (w 0x74618781d10b35 0xa660288e8900c9 0xa7640e86830fed 0x1102162ce8b1515)) (q (w 0x1d0c6d842d180a2 0xab465642eb8e62 0xc862f38828863f 0x1b4c43181c90979) (w 0x5440a781490fee 0x61646c81848783 0x1fda21bc13b106d 0x1764745444182a2))))) (q (q (q (q (w 0x5243fb88631516 0x74032883702a2 0xf043f5444980a2 0x218c22f43c18892) (w 0x5240a887f707d6 0xf04224c8d9029e 0x34422443c181a2 0x114600e80568893)) (q (w 0x112402880a50bca 0x2a9c40f43c18782 0x121620c84028893 0x20744318ae91515) (w 0x14a408685dd0882 0x1102243c0050782 0x11061e0810d10c6 0x1ea407d859d0409))) (q (q (w 0xf0408680050a52 0x81624387910fd6 0x12143fb81c90589 0x142948205086a) (w 0x1fdc22083c1021a 0x1794414420582a2 0xf062d686f4858b 0x7be38985a903dd)) (q (w 0x7bc63985a90f51 0x724389881d057a 0x81437a8005029a 0x7be09d8829010e) (w 0x1fdc0e488411515 0xa72220c7f710c6 0x152c1d181c90b6e 0x29c07182ad0cbe)))) (q (q (q (w 0x110408688d90152 0x7bc1c087911526 0x1409d8829010e 0x2a621b82050dea) (w 0x1bd40a583eb0b59 0x23620f7c7eb099e 0x6a14ec10d15ee 0x1fc1f3833d0d1e)) (q (w 0x15cc54584930b5a 0x200c369829d0066 0x1fac72b84190dea 0x81405481ef076e) (w 0x1fda00dc14b00a2 0xc8200dc01b029a 0x96406081170dbe 0x1fdc1ed86b10806))) (q (q (w 0x1fac20c820502a6 0x38ea0f7c01b0152 0x1440c2425983ca 0x38412c859d0642) (w 0x16a20c2c01b03de 0xa763c88259855a 0x1ea41568013074d 0x6143c88713053a)) (q (w 0x1bd40f786d30036 0x197a0c2c051040a 0xe5471d85e7010e 0x9643c88321091e) (w 0x61407d85290f52 0x1fac20c801b0e26 0x18ec10286f5000a 0x2a62f4801b8152)))))) (q (q (q (q (q (w 0x27020c2c2c50035 0x1c4c086814b11b2 0x6c07185a90676 0x2a43c882ad030a) (w 0x2a602882050dea 0x6c01685e5106d 0x6c05487a88037 0x14430780650037)) (q (w 0x2a62f4879080cb 0x20720c2c0511a95 0x81437a81c91092 0x1ea408b82f105f2) (w 0x6c24f805100ca 0x127c1d841ef80a2 0x2c009800503de 0x14403287a90036))) (q (q (w 0x99417c81c680cb 0xcc00980050226 0x56436986f5120e 0x55c1c087910122) (w 0x7be02880650e62 0x1e440f783ab0f51 0x1cc40ab86f50702 0x55c37a41ef80ca)) (q (w 0xa842f487eb144e 0x81602880650e62 0x8140f28e3b0245 0x17a43f5420583de) (w 0x15e028805684b3 0x9962f2846f05cd 0xa76089831314f1 0x992162c93f0f51)))) (q (q (q (w 0x1b4c4838033053a 0x1bd415682c502b2 0x8143c881570122 0x144032873103de) (w 0x1940e9873084cb 0xab416289070066 0x1e4404881590da6 0x19439881ef040a)) (q (w 0x9943f581570dea 0x374409c41ef80a2 0x144032873103de 0x8140ad8090840b) (w 0x1b4a132c0650e62 0x37443ed8265155a 0x144032873103de 0x9a408e832484cb))) (q (q (w 0x10cc1e385cd18e6 0x164420e80b9088a 0x4c23285e509c6 0x3bc24f411d800a) (w 0xa2c00e8057023a 0x24413285e50182 0x1cc410280cf0fd6 0x47602881ef00ca)) (q (w 0x1ea2132c05108a1 0x11bc40f87e705ce 0x7bc3898265023a 0x81406787eb0bca) (w 0x2a408ec0650e62 0x1cc4389881f14ca 0x86a054c06503de 0xd40c981b91bc6))))) (q (q (q (q (w 0xafc1f880b901f2 0x4bc60884e30b22 0xcc2f3846f1052 0x1c4c002829900b6) (w 0x4743c889350922 0x3040f78dd1003a 0x31c37a815b0da6 0x2a400980650e62)) (q (w 0x179c02b405b80a2 0x1e4400e805b03ca 0x1cc46e88139023a 0x964028806503de) (w 0x36f202bc11d0f22 0x7bc6e889390702 0x16e02b80650e62 0x802054c0510271))) (q (q (w 0x14419d40c780a2 0x4be0288560823b 0xa4209cc05116f9 0x1441cf41e580a2) (w 0x806028828c83df 0x21aa102c0510525 0x14451a425980a2 0x9a6028892484cb)) (q (w 0x321a146c0511165 0x1fc345429180a2 0xa6603f866c8527 0x214ec07f0cb9) (w 0x144530400180fe 0xce0288032857f 0x9e2178c05116c5 0x1fc293427980fe)))) (q (q (q (w 0xcee028895e8643 0x32a19ec07f0935 0x1fc2a040cb80fe 0x1fe03f809e873f) (w 0x367a04fc0510aa1 0x14427843a380a2 0xeae02885fe874f 0xac21d8c0510b01)) (q (w 0x14452842b180a2 0xb0602882c0878f 0x36421f5c0510945 0x1442e1441d80a2) (w 0x11602880448867 0xb9221bc0510bbd 0x1441bc42e580a2 0x2c602880b086f3))) (q (q (w 0x77200cc0510031 0x1442c541dd80a2 0xcd602883348883 0x4fa1a0c0510681) (w 0x1441a1413f80a2 0xd1602883448687 0x4f2228c0510c4d 0x304054405180a2)) (q (w 0x119616b8104827b 0xe42218c4310209 0x176c1ec4391826a 0x9fe09a827e87b3) (w 0x91a0e8c18103a1 0x62c14044858ed6 0x121e2b6807a8317 0x1ea24dc7c700f5))))))) (q (q (q (q (q (q (w 0x1240ed449f9cf2 0x4e2024c3ed0aba 0xbe40f741db81f6 0x1fc47168c688947) (w 0x12f63f886fb0192 0x52404783b70661 0x19fc39b408f897a 0x30aa047c7f1011e)) (q (w 0x30741dd8033072a 0x13fc1ee838108de 0x1e5c3f883670ae2 0x23e2b88335011e) (w 0x472198c05d0271 0xb5437a43bb843e 0x12f647a807a85ab 0x135a267ca7b00f5))) (q (q (w 0x362409144f1803a 0x1c60388b7a8a1b 0x21400186bf1849 0x179c04282d08a3b) (w 0x97c132451f803a 0xa9c0918a7b0eca 0x149e2ee817d01ee 0x29ec3b2825f06d1)) (q (w 0x155c091801d1cf2 0x147c07885271222 0x11bc2ee84e9041a 0x2140cc80050006) (w 0xe04011851d0bce 0x3dc0db800c8047 0x15ac01040f78436 0x56c0ac8a2d00f6)))) (q (q (q (w 0x26e407b858502a6 0x4142f3821b000a 0x7401183f50bd2 0x222010c1990702) (w 0x39e20dbc3f70b1e 0x7403d8a7b13c2 0xe0410d85e7043e 0x8360cc802307ea)) (q (w 0xc0c4d7854909b1 0x11bc0db820d04bf 0xe042f385dd0436 0x8c0cc821d0042) (w 0x8740db825f06de 0x11bc4dc80f70436 0x841c085dd0bce 0x66401183f5000a))) (q (q (w 0x1774329829a8043 0x6de08286e50f5e 0x66401183bb0435 0x1bec15e8824841b) (w 0x6dc10685dd13c2 0x87c01080eb01ba 0x66401183f50436 0x3ae2cf807a81bb)) (q (w 0x20a41a08ad70019 0x3a0c103862c836f 0xf441e983f70a92 0x179c09180ef036e) (w 0x87c10e89b901ba 0xfd4010802b0436 0x861c081990046 0x1cc406181490de9))))) (q (q (q (q (w 0xbec33080cb053a 0x1d4c40187a90b3a 0xab406282c48047 0x3762f281048187) (w 0x83615081b78dfe 0x97e15084c10f51 0x32c02f81550da5 0x19843a981390152)) (q (w 0xa843a988030556 0xbf417d80c30dea 0x17e3d4825f0b3a 0x97e3a2856d0d55) (w 0xa6e2728d41075d 0xa7629085d90a85 0x30406781470e49 0x7140c48205077e))) (q (q (w 0x15320c4c16d04a6 0xa74290821b0b1a 0x6241a5834906a6 0x4ec0b685d302e2) (w 0x36920c4c73f0e76 0x224c45385b9132a 0x5c41a587cd0a46 0x97e12f807a8437)) (q (w 0x174c12f85c103e9 0x176410d873f04a6 0x7140c482110a42 0xa2c0b6834902e2) (w 0xd2c0b88b3701ba 0x179c3c1418982da 0x62609d816d0312 0xcc44986a30d55)))) (q (q (q (w 0xd2c0b8827d0baa 0x39c20c4c16d0312 0x4ec44b87cd019e 0x5b445485e50bb2) (w 0x1ab20fac5e70e76 0xca43748aa102ae 0x176444b87cd0832 0x624453816d0bca)) (q (w 0x4ec2f3873b03ea 0xd2c5a4843a83eb 0x54437442118c0e 0x225c2ec87cd0652) (w 0x86e39d88a70bca 0x86c45484970421 0x5c42ec87cd0b72 0x4ec0fa8725114e))) (q (q (w 0x6260c485e702da 0xcc0fac5730245 0x1aaa108c1890d42 0xd2c0b8889309aa) (w 0x86c0a088a68437 0x1cec0c78573038a 0x1a84108816d0702 0xf4a108c0330312)) (q (w 0xd240ea873f1ac2 0x1ecc5d3869d0696 0x1a84036821102da 0x175431041898312) (w 0x6260b682110312 0xb8a108c4971cf1 0x47210dc857131a 0x94c457425f9bf6)))))) (q (q (q (q (q (w 0xa76180826484fb 0x1eb471485310dc9 0x4740c384208557 0x125c56b87ae830f) (w 0x10442b242e38922 0x30fc03d4341862a 0xd2e0c781e48693 0x1ea1a9c26d00f5)) (q (w 0x15bc09143699b6e 0xeee2f2850c86df 0x1c4a1dfc01d05a1 0x48a172c71905ca) (w 0x10dc3fb44218ada 0x13564cf80328877 0xca274c0790065 0x27fc1e8451d847a))) (q (q (w 0x17ca268c3d509a2 0x72c019451f8b72 0x149e60a80328397 0x214212ac2550065) (w 0x74c0194531906a 0xafc309846c83a7 0x1ea15fc07b057a 0xebc078446d8e36)) (q (w 0x1416282833a8a6b 0xca1d8c3b10065 0x91c019453b8582 0x15065e38a5a848f) (w 0xca160c2c10e41 0x1ac43d044338866 0xab422888508a87 0xb8e1718a8a88a3)))) (q (q (q (w 0xca2a6c2ad1ae1 0x3a3c2a143df87be 0x1d3424884f48aa3 0x22fa27ac44d1516) (w 0x1e52232c465168a 0x15f420e44f589ea 0x1e3a20ec4970602 0x3a3c0e7445d88ba)) (q (w 0x19e41d38730839f 0x1596741807a8ac3 0x1cbc2bec4370e61 0x8de11b83168b03) (w 0x381c260819f0e05 0x35dc16043178602 0x15ac3c742c18e4a 0x10ec3fa45898f22))) (q (q (w 0x73e0e787a08877 0x13722c5c4810b61 0x8d40e6458d881a 0x163e2b8878e846b) (w 0xc561c983151899 0x621c9c3010a59 0xe4c39b40198cea 0xedc29a83348727)) (q (w 0x5f412143358246 0x49462684eb096a 0x339a25ac55b09a6 0x2092269ccd91296) (w 0x242275c795048a 0x130c1dc452d82ae 0x61a2cac63b0ff6 0x17cc182830708aa))))) (q (q (q (q (w 0x1ebc2dc849718f6 0x1eb43bf829f0882 0x15e427f87a10e7a 0x5438141878c76) (w 0x126456b84d31bfe 0x156c31d83b90922 0x1e2414d80dc860b 0xedc078848b060a)) (q (w 0x61c08485750066 0x62182c3350bce 0xbec08e88c10352 0x94c15784c105fa) (w 0x125c3af880f0f2e 0x4242ba863b0772 0x1ff412287888033 0xc142ca81090032))) (q (q (w 0x13fc2f381870212 0xed456b4019866a 0x3c4245801519ce 0x2440ac8530830f) (w 0x397c68341a982ae 0x61c3d781a90e0a 0xedc3cd87ad0efe 0xcd42ba80330c76)) (q (w 0x85a0d4c5e70032 0x269c1ce804b0a22 0x6b44eb81e9123a 0x67c1da8ad70c5a) (w 0x122c2708859030e 0xcc1db855b01e2 0x13aa0c3c3350aea 0xc5c3cb41e98212)))) (q (q (q (w 0x7ba10bc109055e 0x14b414743058e96 0x85c182819f04a6 0x179c0d4818703d2) (w 0x35c200cc13b0032 0x11043c24187857a 0x35dc3f041a98fbe 0x85e3ce87df0f0a)) (q (w 0x2a2c2488ae312e5 0x139400e87a11d1e 0x12da182c1050832 0x18b435d842f1086) (w 0xbe417f84b5189a 0x1740fe806108c6 0xcc2ad8859064e 0x195c0db8784866b))) (q (q (w 0x1dfa1dcc019026a 0x12de3d684b58882 0x6b42488aef0e05 0x22fc27a8a8b157a) (w 0xdac2d582530f12 0x7dc24586710d3e 0x106400e857909fe 0x26ea19ac5e5066a)) (q (w 0x13844d983d706be 0x41425b833507ee 0x642ad85e510b2 0xcd609185e70772) (w 0x32a21dcc44d09cd 0x1e24193805d083e 0x42409a83b9068e 0x13043c244d38832)))))))) (q (q (q (q (q (q (w 0x195c3f083010bce 0x1d32273c1350f3a 0x55c2a844eb9d1e 0x33c55086e50e0a) (w 0x17940828419091a 0x1eb43bf87af0b72 0x359227ac5e7066a 0x41408484d3062e)) (q (w 0x13d40f485e5062f 0x7419a84e70bce 0x11e45f240198032 0x6409d41e999b2) (w 0xcd65a287948033 0x16e4180861908b1 0x1e7421087a888b3 0x1e7424387a888f3))) (q (q (w 0x4240db879089cf 0x1446210801909eb 0x1e14296c0b101b9 0x139c28887db0fbe) (w 0x139e00c801d0bce 0x139c3ea84870fed 0x11e2243c01d0032 0x108400c85e709ea)) (q (w 0x104c0ab86ea8843 0x1f7c3c284c104fa 0x179c23c81090842 0x3a3a209c4870032) (w 0x113406e44218bca 0x58e211816281bb 0x179c00c820d0f21 0xa7c1d387a08033)))) (q (q (q (w 0x4240db420d8842 0x4142328346836f 0x6410685e50f2a 0x412211c01d0bce) (w 0x36e41f485e510fa 0x14b436644659186 0x8cc08e44878d86 0x1196232848709cf)) (q (w 0x106455e81550e05 0x2c9446185e5020a 0xe9c3c44155855e 0x179408283b9068e) (w 0x424211846502aa 0x7409a8019041a 0x6dc3d641558bce 0x24414741b78f2a))) (q (q (w 0x41420c86548123 0x1e41e885e506ca 0xcc27386c507f2 0x6dc3bf829f10c2) (w 0x104c2f381550032 0x8cc2538702836f 0x2461298090868f 0x1bfc24e83470d85)) (q (w 0xd1e08485e5020a 0x4141b2c4191951 0x15bc01980790bca 0x4241a383f900f6) (w 0x104c00e8019036e 0x6609d81550bce 0x1ea0aac2210a89 0x2d040ee41b78aee))))) (q (q (q (q (w 0x8862d8810483bb 0xeb21a3c55b08f9 0xe2c3c243b98e96 0x1ea21fcc07b0717) (w 0x35dc3fe420d841a 0x108e2c980328827 0xa92232c6a31039 0x11bc078447d850a)) (q (w 0x1eb224ec019090f 0xb8c00644f58882 0x17a404286991d1e 0x11bc2bd8c390126) (w 0x12dc171c7a10f5a 0x41225bc49d0032 0x741ca85e910f6 0x269a288c46f1126))) (q (q (w 0x136411d80f3004e 0xd1c56b8359035a 0x11bc4498c390ab6 0x9c2de8410804f) (w 0x11bc2ad8859130e 0x9c2698104804f 0x1e243ca861f0e06 0x224c00e83950af6)) (q (w 0x1702013c51108de 0x11bc00e8987038a 0x6425b802704a6 0x642b24027893a) (w 0x11f21a3c01d004e 0x30424880f71506 0x113420c8c791562 0x17a40028085020a)))) (q (q (q (w 0x11f608480930336 0x94c193805d0435 0x304400e847d0b12 0x11bc4148109106e) (w 0xd1c0918e931d0a 0x1b62013c0270032 0x9c0db408f811e 0xc045a08764868f)) (q (w 0x84423eca7b1cf2 0x9c00c83471cee 0x278410f89628423 0x424193805d0602) (w 0xc9e3d688250aee 0xca22bc49108ad 0x6440b8573064e 0x15e41cf845e864f))) (q (q (w 0x125c2f9845508a6 0x1e8c27585e9053e 0x15dc3d7839f8b72 0x114e0138347064e) (w 0x12441f682f91531 0x1bec38c84630176 0x245c0068ab11952 0x87c11d84190646)) (q (w 0x4140dd80710502 0xc6f78d6d010a 0x4d404985e90336 0x171a0cdce3f0aee) (w 0x1d041ca8555038a 0x1e419f874888c7 0x5cc0d3822f0db2 0xc8420a84550526)))))) (q (q (q (q (q (w 0x87c23184950926 0x130417d82fd130a 0x66c18b8797055e 0x203c3af85730066) (w 0x6423788191c7e 0x8441a383270aee 0x15dc49b8453004e 0x114c0138347064e)) (q (w 0xe5419883d282e7 0x34c05a832f10f6 0x278410f8d6d1152 0x1bbc4d081051cf6) (w 0x246c10882a7057a 0xcc122878904de 0x643fa8573108e 0x1e843fd87fd068e))) (q (q (w 0x35c4013857702e6 0x5cc3d080270ffa 0x34e2bb8564816b 0x15dc40c8437103d) (w 0x66e749807a82e7 0x34c0b98019126e 0x2d401385770032 0x1ff42b5828c81a7)) (q (w 0x34c3fd87f50fee 0x9c2bb8019016a 0x1d9407789ba804f 0x1f3427083d700f6) (w 0x209400c8e8d004e 0x2d600c8e8d0336 0x3bc27189bb0111 0x138442c83d700f6)))) (q (q (q (w 0x9c00c846f0ab6 0x17a402281048113 0x4d4048879702ae 0x1bec15e81570f5e) (w 0xf3407c404582ae 0x2cc09e80f88123 0x26ec24880fd024e 0x165c0e0855d079a)) (q (w 0x56c097821f16a6 0x1f4415382bd0df6 0x843d7871907ee 0x13043cb81ef0066) (w 0x1143a5871901fa 0x206403d8e790ae6 0x2d400c80890f5e 0x30c3c84045804e))) (q (q (w 0x31940ab80210dea 0x192c741805b10ce 0x16e414846f106e 0x9f408285e90b11) (w 0x22674181090646 0xbfc02d856b0859 0x151c097405b9d06 0x15ac379815b0167)) (q (w 0x16240108c6500ae 0x424044805b0982 0x20dc414846f0c96 0x64022807b1d06) (w 0x11600e80b5004e 0x28cc721405b84b2 0x123a044c6f90e2e 0x116c0b285a30086))))) (q (q (q (q (w 0x8ac302803f1a2e 0x165c0ac85570dae 0x22408489e1043e 0xc0440582b50572) (w 0x1be418f879507ee 0x1d943d680451ae2 0x6440b8573004e 0x115c4dd403f80b6)) (q (w 0x165c2ab855d079a 0x55c38b84a7043e 0x1d9418083f7007e 0x181400c87cd0f5a) (w 0xfe02d8027008a 0x47410f819716a5 0x1c12021c5b90ca6 0x29ec021815712fe))) (q (q (w 0xfc02d80270032 0x181422c4043808a 0x59c0b485a68113 0x11ac1d281e309e6) (w 0x15e430289e108b6 0x11402183010b72 0xa7401f82bb056e 0xfe022803f0086)) (q (w 0x181440b83eb1039 0x2d630285648087 0x1bcc4f0815b0a8d 0x1acc63280570ad6) (w 0xabc15e85890042 0x20dc41480430c22 0x10c05a805b053a 0x640138045007e)))) (q (q (w 0xfe1aa8266804f 0x1fd2021c18d10ad 0x2941104045885a 0x7a202bc71b004e) (w 0x15c3d084af007e 0x16e3cd889f004e 0x15a05ac0270149 0x27aa02bc07b0902)) (w 0x56436282330482 0x16c15080570f42 0x15e03d83910902 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1769933346462318598),(3,963884132261617799),(6,810744151738220686),(8,98967590600851),(10,139104395567159),(12,136354945515551),(13,1080951331609247855),(14,1007731),(16,123707340480647),(17,39880612679050762345827399152898752518),(18,1116995523670392952),(19,136351925035039),(20,102816082485383),(22,118210050777247),(23,7305734908138730094727),(24,6936818038314202529935),(25,1425454),(28,2474681776188999659203928877383697),(30,14362787926),(31,76473708761177073512685682),(32,16711598166),(33,544992183452057641),(34,1035883995830911000),(36,132505044361402),(38,9150517408498885935224),(40,74962256072984599323861023),(41,9150666050926625734753),(42,1139540462862155890),(43,9150422790567660609563),(47,72542411883648704059990047),(49,7600878292668978028559),(50,131952066846832),(54,8188125263),(55,30239925461017),(56,1085463728604979335),(57,114363102060679),(58,100067303481398),(61,999534),(62,13893034094),(63,34456525915544701768908806),(68,8892267460978094792763),(71,76170222490771708669861967),(72,557134680053386916845965181064),(73,1035928528602734689),(74,517946946456313885),(76,1139543210903175344),(78,8486213911373840605231),(79,495449291163426841),(82,1761394),(84,2080587798),(85,134702389682331),(86,9150620989089882620001),(87,1139543210433405103),(88,4501550551668959666231),(89,1035907086716624956),(90,136353871773727),(91,9335137989767468531856),(94,65289853400927223210492040),(95,72543814246043468557983831),(99,216198623455920142),(101,14351814606019314769930),(106,138553901146214),(110,1040433776624935001),(111,563017028597145629),(115,9298127374490807648380),(116,9150621011633897259088),(117,12483190894),(118,963870386017198219),(119,1139537164663234671),(120,139104396001486),(121,14027415695),(122,563017027590438943),(123,3772981326741708165829318463864974),(127,30238650376214),(128,1116978477548396571),(130,14362820694),(135,788217356501565579),(142,458800),(143,8892371088854870253727),(145,942190),(146,139104395690160),(148,9335169526510336524440),(151,491568),(152,8486434619645176963102),(155,1085497268072161425),(156,2080587790),(157,1892466),(159,4538254864989173309462),(160,1024110),(161,139104059891867),(162,7718420539),(170,14905419604508893634594),(176,5132046386344344770080890200383603),(177,1040445327000789077),(181,8523238029752802369582),(182,873792345753075846),(183,873796743799586950),(184,124804368777350),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(191,69520872494198690998509615),(193,1035930175721955350),(194,4464575984431777832985),(195,68727597391897),(196,94018043199622),(197,132506654728365),(200,12027736546106405347334),(205,1117024664419254392),(207,123707273224246),(208,467997858884264306003884032134),(209,842266599142613106),(210,103366643671179),(212,9335169526509598064718),(213,1085497266461548689),(214,819754099772031030),(215,138555109105784),(216,963870386419859479),(218,711631420736790558),(219,138550948290670),(221,9298276029016866521177),(222,9187577554574280925337),(223,8855148803294063091727),(225,69521130771167260737863874),(227,4026982425),(228,2039922),(229,102815948431406),(230,1035927981665935533),(231,9298276029016867029050),(232,842273197487530099),(233,842220962765455391),(237,10402127886),(238,9297978734809967198268),(239,6936818032266620067982),(240,1035941174194331672),(242,30790016876566),(245,9298276032316072312919),(247,491576),(248,1135030261064007696),(250,7718363183),(256,30790016974886),(257,927827290380263480),(258,30239925518358),(259,12684058672),(260,8855256894083166822423),(261,72845455409661261185933454),(262,614090803558130164737588019258),(263,936862535235526815),(265,1040431580085157911),(267,9298276019119383298126),(268,596758434082319724361089867919),(269,433321935118029937529722388506),(276,58639802126322834567553158),(278,1040445325121503367),(280,626472923812699173613550977212),(282,1035927981598810257),(283,8892366574258851537069),(288,1499259),(291,102814673125422),(292,1085466478256726191),(296,9334894774494520754291),(298,102815679758382),(299,72846525437937515333279914),(300,8389550190),(301,102816485367922),(302,508963939007725615),(303,1117005969499996208),(304,9335137993064728445102),(305,508963937866612783),(306,8120664120),(308,8389066781),(309,950359589014364275),(310,138548666654744),(314,2312442301262406305528384630046738),(315,1139540460647653546),(316,307045703955143722258691358792),(317,6973711529761297465501),(319,8301854571868054609943),(320,132502896615590),(322,139102986379445),(327,30790016974870),(328,1085497266528002104),(330,102266796097590),(331,2080612366),(332,1769969634775760968),(333,1040456314331291703),(334,68727597391928),(335,1116994974383554617),(337,932345739924988055),(341,74960263689513350329745463),(344,544992183451983894),(351,4612231014461949534233),(352,52896334342283796245045278),(353,76473708761167726321467507),(354,72542411883648703992881174),(355,6899902026121064046707),(356,121509860958363),(357,9187564030580252598417),(358,1134990677236408344),(359,1116996623853338792),(360,131956832059514),(361,623991297536010052495511093277),(362,72541157532074942533394454),(364,563003285238669343),(366,549472143847866410),(367,4501523500931586908186),(368,963870379506655258),(369,42041866001036290530102863290216374330),(370,9298276037809067155484),(371,1135039062660833455),(373,72543150055178119934566447),(374,8188182587),(376,8389599285),(378,63228093325386),(385,1085491219147604110),(386,5132063720829514628389853211811898),(394,1139543209023873138),(398,1139543212044017803),(401,47830836396057),(402,64987621918987124745617555),(404,4612231017210057252889),(405,30238650351638),(406,9150670551779957727439),(408,9596821530),(409,13557440685),(410,9150404781668655652895),(411,132506252238926),(412,127007485976711),(413,544983387358937113),(414,14942074387581001416719),(415,1085485721588998279),(416,9335137978771412787357),(417,9298276037811080970352),(418,131956831371311),(420,138549069201438),(421,463901551636111382),(422,9298239983722609852550),(423,1597610),(424,563017031416119393),(425,138548666548248),(427,16443531378),(429,116561924391106),(430,9187564033879190380738),(431,1139534415615557826),(432,7933045819780329840787),(433,1085491219483205826),(434,62871780211585457853227034),(436,131955220758575),(437,23757373539),(438,5111781300643850835637586866323512),(439,7718445103),(440,8486434621845811880075),(441,14026547292),(443,770182610516664370),(444,126457662619695),(445,549489737577259037),(446,1008906382290452540),(447,102266796204089),(448,1499250),(449,132506990485703),(450,74961665921305921570136086),(452,851282596570955932),(453,1080977172481302582),(454,1085497266461343889),(456,102265050619931),(457,9298276005923363708958),(459,1139543212044017839),(462,113263389532298),(463,41210956484700229375288157677781000250),(464,1121520016837673154),(465,7583760432),(467,549501283456450616),(469,136351656902704),(470,8120664119),(471,15504007282),(472,873801143456038958),(473,7600770212331275804806),(474,76473450434700249323290739),(476,1135009371148722231),(477,118211325354031),(478,8188182575),(479,131956832059507),(480,8855121764103106519120),(481,134705409581170),(483,102265050619926),(486,1013429226861772953),(491,1139543211440177346),(492,1121520016837697730),(493,8855446079355061403737),(495,1121528812326428718),(501,68727664943207),(503,954878033860771985),(506,102816082608270),(508,1080977172481392694),(510,15235178610),(511,4665484109743848984188945919827994),(512,14831853656),(513,8855274910680699641938),(514,129757540212911),(516,9335137996365679460546),(517,517946396431851546),(518,139104664330354),(519,563016480385064989),(520,1139532215182966941),(521,9298167885993041420343),(522,66527433523256),(523,124807925784691),(525,614086269569707701620798513209),(526,4612235519711783952443),(527,114907086069847),(528,9150625515231645474874),(529,74962293209700666021363758),(530,1139513521807401075),(531,121510196109427),(532,138553499295945),(533,69521536626561229226360967),(536,963874235381686358),(537,12549816366),(540,100059182383134),(541,1080990369439498336),(542,47834259308566),(543,1139543212044173516),(544,139104395141175),(545,30239724085265),(548,9298239938636793921565),(551,4665466772237951104937732906835994),(552,4095424908183629668374),(556,72845455040333102701240379),(558,1035941176207597622),(559,6510313552),(560,1117019165787865203),(562,1117024657171480623),(563,127005807804470),(564,15167873163),(566,12483231854),(567,15436898419),(568,5829873752060033720375),(569,8744698040578771058832),(570,1116992772810178607),(571,8892375602351176343746),(572,1080977172749770810),(573,1139540463198052466),(574,623996741687077883249922269276),(575,132506319282349),(578,60150959396328724308770894),(579,1139543212312608883),(580,121509860958346),(581,1139543212379463849),(582,544999332425162777),(589,2039918),(591,1135033563760001146),(592,8892348571956647878833),(593,1548344),(594,6899902034917157068915),(597,9150296712869919252510),(598,98968060395688),(600,8892344074404938547394),(602,9335137971074025594938),(604,138553297805468),(605,1139547057717354611),(606,1035941174597074974),(607,1121528813467541680),(608,517946946456313882),(609,1135043460572577885),(610,3691380761),(611,1117016414861123641),(612,3800421135787424604191),(613,62128917282833),(614,43433863667734),(615,1035941176476123194),(616,62567150477274290288467990),(618,1085481321059459118),(619,8187928623),(620,9150670557827942711496),(621,9150427321111833264248),(622,1085484072456282306),(623,1085494515534741673),(624,9335169526510873321587),(627,7583760401),(628,113809185431598),(630,1859799),(631,8597119600884155211944),(632,7718166575),(634,9335169526508254871607),(635,98967590625448),(636,626472622171585114112280559810),(637,1013429227600077003),(638,1013431425616593053),(641,8486466158589753508040),(642,36574101684445491195469849),(643,1035927981598695563),(644,1035911485366591512),(645,9335169523759611019379),(646,126457662562351),(650,901179),(651,1080950779638833182),(652,11878719513),(654,132503030603822),(655,4612231017210728611896),(659,842268248410013742),(660,8855279415932480438384),(661,6899893026069574566044),(663,9335115465721481019580),(666,1139543212379717746),(667,3758481425),(668,7896026205551488917518),(669,106665177710638),(670,9298001282498743730330),(671,1080992019110232245),(672,569514683580593104144614801433),(673,67706708605176995234922518),(678,68723436609561),(684,76171477229674284100354108),(688,614090801750051972748568887326),(690,1080990366889361466),(691,9335174030109091315790),(692,544983388365709337),(699,138550948356211),(701,76473708761177622731669619),(702,1080950780175638558),(703,788217356300263559),(704,1080990365010313246),(705,98967590600871),(706,131953543487632),(707,842273747041992818),(708,1080990366620835894),(709,554009281130323995),(710,76473598080703836034973810),(711,1035927977303072822),(712,8302025743848804311234),(717,6936818044912748806259),(720,4243142982560129671193),(722,9150553421901131235448),(724,3959881757),(726,53332153073689),(728,66526963794007),(730,6899902032168378056819),(733,4464630027627574779929),(735,102816753819818),(738,837769594504372278),(741,1139535512979595432),(743,58639802121807688792850546),(744,932332544376094855),(747,66523607801873),(752,1103484175300837491),(753,62569364437886242936578163),(757,1139540460714762354),(758,6862873411290911219770),(759,391843957598109727),(760,1117015860944019485),(761,544999333096521784),(763,67074169061405),(764,819742001720664094),(766,8154433776309922652310),(773,119309226369078),(781,1040431573171953687),(783,53331280486429),(785,1008892084880891931),(793,1017926778034184361),(798,123160135016604),(803,1135020366264647741),(805,124258706907275),(806,8486511163792654278743),(815,8486466158039661658246),(816,14315123789751604543522),(817,927828394523099279),(818,139104395854000),(828,1116992773749678110),(830,614090803521236674389535293470),(834,14462751817976295047214),(836,3187043),(838,68725986779184),(841,9150404802561121312798),(844,1085463728806281351),(845,968387730009702535),(848,1035908187906162790),(849,8188207151),(855,1116972981198831736),(857,1135039061385666699),(859,2040035),(863,1859767),(868,1022419930287661190),(871,139104395853993),(886,10603692088),(895,47832447049754),(909,12483256440),(931,138553498493024),(933,138550948626493),(934,8389402712),(938,4464548965584940433487),(940,9298194941127722131495),(944,1135006073687965820),(946,1117019165250486383),(948,62569069307998211073687698),(952,1135033558256984175),(958,8855473096552094556231),(963,69520835506141545387188306),(975,8265105217604838694970),(995,2039931),(1032,111608148492375),(1044,131956832059503),(1046,8855473083357954695207),(1047,139102986395821),(1048,8188125231),(1049,113813011112078),(1051,131956831797359),(1054,9150621011629736509529),(1057,113813211979918),(1062,72544035516906956923576379),(1064,2080555022),(1065,68311208714765065155330182),(1067,66524144877606),(1068,1933507),(1069,1013424829015400495),(1072,66528037232687),(1073,1080949679992873053),(1074,436896996570619935),(1075,1080949679992578107),(1076,6973711533054597242934),(1078,8892398120348641968299),(1080,1135039062660849834),(1086,66526963753040),(1089,9150666047622251733039),(1092,1135033560404377661),(1093,76473708761179822694613180),(1094,563003283695140895),(1095,139104396050640),(1097,139104396001482),(1099,963850593868234838),(1100,9298194907592081063965),(1103,16912957563),(1109,111608819581010),(1117,68725987016733),(1119,9150593984536427307062),(1121,1117015865104793657),(1122,932341891634380959),(1126,102816149790886),(1132,932341340804694166),(1136,968388282987126926),(1142,1035945575462789254),(1146,1035941174596984862),(1150,1035930179346415677),(1154,64684246675877801038110802),(1155,25840603807761),(1159,4058499894839288782862),(1160,9150670557827942449320),(1163,6510280733),(1165,138553498763357),(1168,842273747041992855),(1169,1040445877024571527),(1174,102265051635847),(1175,833263249520951440),(1177,1139543212379472041),(1178,549502382632525850),(1181,7651246166),(1183,517946396499173398),(1186,9298275992726473170974),(1189,139104060407989),(1191,8053899350),(1192,16710942806),(1196,7651115062),(1205,34760712756848120325087279),(1207,136349642858551),(1209,139104597450972),(1215,68727597850653),(1217,15167774859),(1218,8120623152),(1219,139104396001450),(1221,132505043869835),(1227,102816149790862),(1233,130303873360014),(1234,103915594293390),(1236,96218677321870),(1239,1085481323139809415),(1244,96218878623886),(1245,1085491220020134095),(1249,131951059410991),(1251,932336942758183047),(1253,936862535503962271),(1264,8389091376),(1270,96218408804491),(1271,1085492319867273425),(1287,8486322025807343861928),(1292,8254881848),(1293,463918595878543382),(1294,553996086655246361),(1297,6715263390866586460175),(1300,68725986902042),(1308,1085468127255675049),(1316,114363102093451),(1317,8597218666330316988586),(1321,139103389212877),(1325,436896997308817433),(1338,8338775100862745526428),(1340,103366643802266),(1341,1035941176476033082),(1343,7637740263871517638790),(1346,66524144853009),(1349,6510313560),(1350,132506319446221),(1353,8486322025257252274310),(1360,68724979916829),(1363,68723436568605),(1371,47832447049742),(1373,4612235521360111566877),(1374,53331817357341),(1381,544983389170819097),(1385,1139544860908806301),(1387,139104395952309),(1391,7158129430352400441490),(1395,76473450443706893184426066),(1402,4381495706021261461097490666356870),(1405,797232803033186448),(1423,927844339857875103),(1426,136351656902713),(1437,138548934877277),(1438,9335169526510806311126),(1442,47832715681823),(1446,102816284008602),(1447,68727597703193),(1449,1085495068646301872),(1452,102816283877515),(1458,14315123789751940145186),(1464,102816485294234),(1467,896312544523829383),(1473,1040428282691272873),(1474,103366643761299),(1481,1085494517682217105),(1482,1008889885857620023),(1484,1135011021960085660),(1485,1135011021960126620),(1486,9298001285247925452954),(1491,113812541137055),(1499,1040445877024710791),(1502,1035947225669755014),(1505,15168282794),(1506,8892344068353730928655),(1513,76170628643448889009602715),(1520,58639839069354975732777094),(1522,837768498281513018),(1526,6973711525362110013470),(1538,8264857502583775559738),(1539,101716571013289),(1542,9335169526511208620205),(1543,139103389049005),(1544,139103388950701),(1554,1017926778034184330),(1561,8892141388779454971934),(1564,132506319184045),(1567,138549069307934),(1571,1139547610761617589),(1574,139104597450940),(1580,1117015867252736089),(1581,1121528814205788361),(1584,1040418383730794526),(1586,8855473063568490938479),(1593,8486344547104015368326),(1595,53330273763357),(1596,63227824889878),(1597,563017031415988284),(1599,549489737913221194),(1602,7583760431),(1606,15235178663),(1607,680106769611423799),(1618,544998782669348889),(1623,9335137993064527020204),(1624,1085481323139948679),(1627,1013431426086387854),(1631,6789226075725204021383),(1632,1116991675178483832),(1639,711654513434615946),(1642,103366643605651),(1650,86871888846983),(1651,124806650757288),(1655,1116978477884440669),(1658,7490224873471770607772),(1659,873801694353686703),(1664,8375664084311025746090),(1666,9335137963375833579550),(1667,4612235524110098858013),(1669,810742502202212376),(1670,846779546028318867),(1674,8486430115490425069607),(1677,4058499894839288782865),(1681,517967289300475929),(1687,86871888060443),(1691,1035926881885814886),(1692,9150620988537844391975),(1694,1085495067438088337),(1696,517967839056322615),(1710,11879292987),(1714,9297978736457355091994),(1718,932345739992227975),(1720,8389091384),(1723,68727597391927),(1725,139102114128042),(1726,132505044361386),(1732,126457662529583),(1735,1121528812259319953),(1737,139104395796656),(1755,131955220668463),(1756,1116992772810154000),(1764,1134986277444886544),(1765,8265136755452319170704),(1766,1134993974026280990),(1768,1080949679992332315),(1773,1134993971475775518),(1776,5756032717176168505360),(1780,68727597703255),(1786,8264983604474263158880),(1787,544992736026746935),(1789,1117005969499996217),(1790,9150404814659709632569),(1794,549502383035179058),(1795,563016481592795165),(1800,102265185591326),(1802,138548129783824),(1803,138550679920694),(1808,102266796204086),(1812,9150422813660022513722),(1815,9298275991627162722397),(1821,131953677680751),(1823,1135009369000501275),(1826,124258371461259),(1828,131953878589552),(1836,7896044216647773003834),(1837,4612231017210728382493),(1838,1134992876326314011),(1842,1035913683047768091),(1844,7158178974346951868550),(1851,1035951073422860384),(1852,1135033563760001135),(1853,1035945575932354699),(1855,8707800065326412341423),(1857,1080990366889271354),(1858,1080990369439408224),(1865,1117024664419237999),(1869,66528037167129),(1870,72541157644677579078049839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574920 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c1c0837f1431 0x15e03d802700ae 0x16e0678a1b0fbd 0x30e05286ff0209) (w 0x3f61c080d38efe 0x49e1f788e106b5 0x3f209ec4e70d89 0x136202bc02700ae)) (q (w 0x24c43e89af07aa 0x223c1c384d881fb 0x145402b41658ab6 0x59e6b6803280af) (w 0x5a61588275051d 0x32c03f80430cc1 0x41c0818169019a 0x9c1c084b48087))) (q (q (w 0x15c00c8e830f5a 0xbc41838042819b 0x1dfc39e87a303de 0x34c3d687a70702) (w 0x3343d78381053e 0x25ca021c019004e 0x364c26e8411081a 0x3304066c23b0d9e)) (q (w 0x412069c7cd062a 0x1e543fd80a510ca 0x3bc23d84b082d3 0x1241eb816902e7) (w 0x3a4c3b2855b0702 0x37ea0b4c7cd104a 0xa420cbc2af0b1e 0x4140cb81c1883e)))) (q (q (q (w 0x78e73b855b014a 0x1c0c17f84990071 0x8f41c641e98d86 0xc540668dfc8423) (w 0xedc15788c303d2 0x156c108885903ee 0x7042208788819b 0x18ec2ad8109019a)) (q (w 0x15c021838103c6 0x41400c8c0d004e 0x219449d40cd816a 0xcc2b9878f0fea) (w 0x15c0218381019a 0x13e2066c019004e 0x5cc1b18409071e 0x5ce2ad885908f6))) (q (q (w 0x15c0138019019a 0x162408480c2819b 0x10c0b48381019a 0x30e00c802700ae) (w 0x38fc0528d650209 0x30e01380c30702 0x35c2066c5710e11 0x643b28381032e)) (q (w 0x10c0618057004e 0x4141c0833482d3 0x65e0218027016a 0x35c204ec5730139) (w 0x65c1c08de91186 0x41402180c3004e 0xe436b40b5816a 0x55c0ad871719de))))) (q (q (q (q (w 0x1e5408481c70df2 0x4d404e83010c76 0xe542814109876e 0x26ec38184b901be) (w 0x2c9420d82af02ae 0x35c41fb86110c76 0xe040248109014a 0x15c02180c3004e)) (q (w 0x1260b480b50032 0x3a4c1c08d770b11 0x15c01380190092 0x1bea013c0c30086) (w 0x1824412404382ae 0x126c01340498f5a 0x2d62ec802680af 0x492061c1410f5d))) (q (q (w 0x9844c38caf03ce 0x1f542b687f68213 0x1ff4703870c826b 0x65e224871282d3) (w 0x1f7a0e0cdb70245 0x2a4a0e3c81d0ada 0x82a0f1c3d316ee 0x296a03cc3fb00f2)) (q (w 0x1b43c241e78a0a 0x7a6418878e80db 0x8140f2827300fd 0xee01d818f00d2) (w 0x1ea03fc2b30829 0x176439a418f8b12 0x1e9c5538710840b 0x8466f486ae8417)))) (q (q (q (w 0x1ea110c1410f2d 0x1d4019422b9c22 0xd3a117c57500eb 0x4c004800f0312) (w 0x3e2f2883c8013 0x1eb2009c9cb0065 0x1c4203fc6e500fe 0x348c37d40cd819a)) (q (w 0x1bec2dd88248313 0x91673282de847b 0x8aa007c00f18b1 0x986398872f0ad6) (w 0xca0c9c1930065 0x75401941d783ae 0x6660cc803283ab 0xca042c0850065))) (q (q (w 0x654019419d833a 0x2060408032832b 0xca046c1f70119 0x8ec0194215842a) (w 0x90e0fb82428477 0x20da10ec21d0065 0x21c019426783ee 0x8e611c8032810f)) (q (w 0xca137c1f7125d 0x269401942739346 0x9f64f6803284eb 0xca146c9a90065) (w 0x2334019428f9526 0xa8625280328527 0xca153cba70065 0x30cc01942b19706)))))) (q (q (q (q (q (w 0xad64dc80328567 0xca15bcadf0065 0x309401942b9980e 0xaf661c80328577) (w 0xca017c02f0065 0x236401942db87ea 0xbc665f803285bf 0xca107c20f0065)) (q (w 0x340401942fb9a1a 0xc5e73f8032862b 0xca18fc1f70af5 0x1acc01943219472) (w 0x4260fb8108864f 0xca0d0c1f70341 0x214c019432f9cf6 0x8a61148032866b))) (q (q (w 0xca1a3c1f715f5 0x2c7c019434f9496 0x36006803286ab 0xca1c3ca750065) (w 0x2d34019438f94f2 0xfbe4628032874b 0xca13dc27b0065 0x304401943f5880a)) (q (w 0xe5e1cb8032880b 0xca204c64b0065 0x283c019440d99ee 0x2be05780328823) (w 0xca20ac6990065 0x8b4019441b89be 0x107e4cb8032845b 0xca216c57f0065)))) (q (q (q (w 0xa8c019411f823e 0x10de31980328547 0xca224c7690065 0x121401942498492) (w 0x2de0fb80b688a7 0xb0a0c5c18b0065 0xce401942c383ee 0x11562e780328673)) (q (w 0xca1b8c3710065 0x14f401942e785ce 0xa6014803288af 0xca212c4250065) (w 0x95c019416182c2 0x96012803284af 0xca22dc5e30065 0xa04019404d809a))) (q (q (w 0x8de11b80328503 0xca165c2cb0065 0x29fc01944638a0e 0xb6016803288d7) (w 0xca087c10f0065 0x734019448198e6 0x7de0fb8e3a839b 0xca160c2c10065)) (q (w 0x1c401940f781ee 0x86010803280e3 0xca242c48b0065 0x78c019407980f2) (w 0x8d611a803283c7 0xca069c0d30065 0x5a43fd40338436 0x86e013826082d3))))) (q (q (q (q (w 0x9c130c4410e69 0x23d4115421b8436 0x9c1c987208457 0x159210dc28b0436) (w 0x6340114393803a 0xcc42b893f0216 0x319400b83ad05fa 0x94c157856b0036)) (q (w 0x5e03d8267010e 0x52407d884d0981 0xf441e80db05be 0x5c40980b1074e) (w 0x1ec1338e8508c6 0x7410d828b0726 0x740cd8017855e 0x20a40a283928047))) (q (q (w 0x36e22080238046 0xb7c30f81430e2d 0x36c3d687fb0b4a 0x224c1ca84630ab6) (w 0x8c237831f08c2 0x8a085c28b0436 0x1d94176402389ea 0x42c011860d01b6)) (q (w 0x53c714807e8047 0xa7c27386c50f42 0x1e9c3d685250516 0xf203fc7a90436) (w 0xa2c05880db814a 0x1fe28a807e8217 0x50e0a4892d0859 0x37dc2808a5b0dea)))) (q (q (q (w 0x204c63280a5007a 0x18ec742810b0036 0xa2c231802300fe 0x2184724407f8436) (w 0x11b203fc07f068a 0x83a03fc07f1d26 0x110403f410b82ca 0x71410f83ee831b)) (q (w 0x1c6c38b85f718ee 0x34e3fd87ad01a6 0x634069876508d9 0x1fc00a80230436) (w 0x205c38d88308047 0xf42011c023031a 0xfec03b807f82ca 0xf4058834280ef))) (q (q (w 0xa2c0118017014a 0x5e011889f0876 0x8c00b889f05a1 0x5c024819a802f) (w 0x16c401e40178046 0x3ec01940d3814a 0x94c04380e705be 0x16a438c40338f5e)) (q (w 0x13442d840e7855e 0x52437d80c90b5a 0xa2c019803d01ce 0x1bea019c7af010e) (w 0xf4073814903ce 0x1ebc40c8033014a 0xa2c10d84630046 0x5242f6403380f6))))))) (q (q (q (q (q (q (w 0x2943cf88bb0e0a 0xcc10d8017073e 0x206200bc0331aee 0x20c43d340339062) (w 0x5c0198d7701cf 0x5e011889f0046 0x133c6bb8023093e 0x5e011889f002e)) (q (w 0x8c00b84130f41 0x6366b88824802f 0x53c36b81010071 0x15c40a487171c5e) (w 0xc0440b87fb00f6 0x86c0c6896f104a 0x5c01187ad0092 0x5c02488171062))) (q (q (w 0x11042be40178046 0x35dc39b40238e5e 0x384401387210046 0xfdc0854023804e) (w 0x1ec7418a7b0073 0x1c4a024c023002e 0xabc2b5814d0b52 0x53447e83ac83cf)) (q (w 0xe424341e783ce 0x12403d81e702e6 0x2da024c023002e 0x99c6c4815307ee) (w 0x5c024807b01de 0x5341dc40498046 0x12600b80230092 0x1aea09ec13d0f51)))) (q (q (q (w 0x7bc43382ff09ce 0x8c0a68153027a 0xa42011c2af002e 0x741bf847b06c6) (w 0xa2c011855b0012 0x12444f8049002e 0x8c38d819b0047 0x4f63b2807a8093)) (q (w 0x1cd402480170072 0x1c5a0b9c0270046 0x5341ca819b81be 0x1ec3b283f70026) (w 0x1eb400b8173104a 0x12401180270e6a 0x1c6c01188171062 0x8e24d80178046))) (q (q (w 0x176c01e80cf0305 0xb12024c28b002e 0x33c024856b00be 0xa2c00b85db007a) (w 0x1cbc2b587308093 0x5c02481c882e7 0x2ca024c02302e6 0x1240a4884d029e)) (q (w 0x16820c1c0231d06 0x60c37981e7855a 0x176c01e81c90ad6 0x8c741828b002e) (w 0xf6c1048c788307 0x60c0328c650286 0xf40e484630046 0xa2c00b80490bb6))))) (q (q (q (q (w 0x50e00b87c7068a 0xf47418b4502e5 0x14fc30141838516 0x60c0a683890632) (w 0x8c42c883f10b92 0x176c52983a109c6 0x5c01180ef1052 0x11bc20280090286)) (q (w 0x1f1c1a280170392 0xfac3d74143802e 0x1e9c00b87c70286 0x35c440c41838f52) (w 0x223440f42098286 0x60c0a182090ad6 0x82601181731d0a 0x17c10dc41d0ee1))) (q (q (w 0x8c74281730412 0x60c0a180170f8e 0x524090842c80bf 0x31946b882ad0dea) (w 0x3a1410d881f00ca 0x60c02f84630046 0x50c00b87c70516 0x17e00b87c7068a)) (q (w 0x65a020c0cf0081 0x5343a581530166 0x17c0a187c700f6 0x60c1298049002e) (w 0x159a024c0170392 0x17e00483b714a6 0xfb41cc83170b2d 0x176c00b40b38aba)))) (q (q (q (w 0xf5440885028243 0x16414481328287 0x14cc1658429037a 0xf7c5f281430176) (w 0x2a407d845f07aa 0x125c2238e59078e 0x1ebc3d082bd0a86 0x124059846f00be)) (q (w 0x1e9c2b9832f002e 0xa2c01e80cf0046 0x1bfa02cc7210242 0xf205dc7371c7e) (w 0x1552099c28b168a 0x60e1bb81439156 0x1cac6e683010832 0x94c237805f0266))) (q (q (w 0x1f1c05d828b007a 0x12402c846f00be 0xa2c090803d002e 0x23b41b9820e80b3) (w 0x3442354121925a 0x52409082df085a 0x396406485428243 0x1e84145803d0dca)) (q (w 0x20cc2a481428267 0x125c099812118b6 0x21c3d087af0832 0x11bc02f805908c6) (w 0x5c2ed803d0092 0x2af438c41218516 0x1ff420c81890292 0x125c18081828267)))))) (q (q (q (q (q (w 0x5245ca41838832 0x2a9c0c1870d1ae2 0xf409082530266 0x1643e3828b0bb6) (w 0x12400b846f00be 0xb740fc868c80b3 0x1fd440c82530602 0x17c02c85730f4e)) (q (w 0x5c02487c708de 0x8e00b81c90046 0x12fa02cc51d00f1 0x55c27e86e50a32) (w 0x1c8406780a90722 0x1e614585db007a 0x11c427e8d5d097d 0xf403c80bb0602))) (q (q (w 0x26ec2b3828b0bb6 0xedc19b80b30742 0x1e600b80490046 0x2ee039892d0ba1) (w 0x12e405d85db11d9 0xfdc03c814d041e 0x2cc1d089bb0ace 0x8c00b83b7066e)) (q (w 0x1e600b81c90092 0x39c019809d00f5 0x5c024805f0f8e 0x962019c07908de) (w 0x2763d387af0ae6 0x27403d85730489 0x17c019814d0e96 0x8c03c87c708de)))) (q (q (q (w 0x5c0e480170092 0x1c8453d80568047 0x23d407a8e788067 0x1f1c019825300f6) (w 0x12423780f1002e 0x29ec06140338046 0x8c024846f01e2 0x2a9c0a4870880f3)) (q (w 0x2742a686ea813b 0x1534379409d84a6 0x2742b8820b0292 0x1e4129807b1cf2) (w 0x8c00b87c701e2 0x724019804908de 0x741064017802e 0x1cac22685608047))) (q (q (w 0x3b408740338e6a 0x43464782de8093 0x524592804908d6 0x1c5a024c3390516) (w 0x10642018abd0162 0x1e6145803d0c1a 0x1e438686230815 0x183401e80330092)) (q (w 0xa2c00b80190046 0x11e2011c0170bca 0x5a024c023028a 0x52c05f40798bca) (w 0xcc0248135038e 0x8c23c860d007a 0x27614580170032 0x4d40e380b10805))))) (q (q (q (q (w 0xf420c809d0092 0xa2c01184790c1a 0x12ac482402380f2 0xf420c803d02ae) (w 0x102c37e40498516 0x6439080491a5e 0x12603c8023002e 0x54c36282330755)) (q (w 0x1243d4828b02a2 0xabc101409d8046 0x1b6c07d840a8163 0x24fc06080c905be) (w 0x25438940bb82a2 0x71c058856d10ce 0x2560a2814d0176 0x27404a815112dd))) (q (q (w 0x1e401e80230092 0x116c13e40238516 0x1cda024c04f03ae 0x1cd42fc829d0882) (w 0x5c00c87210516 0x524155404f8046 0x2aec38240798f42 0x16e403c85770e96)) (q (w 0x1e843d684410f5e 0x52411e40798046 0x179401e82af053a 0xee204ac28b0882) (w 0x5c04a809d8882 0x25602780790046 0x12cc08f829b087d 0x33044a78ad70682)))) (q (q (q (w 0x2c627f8015090a 0x2c40c6814912dd 0x124408089348163 0x1214660894f15ae) (w 0x2ee30684ff002a 0x4c10781630531 0xf741f387df0d0a 0x1b5c22f83d507c6)) (q (w 0x38bc6b8896f029e 0x1fec05880bb104a 0x1e40a280951016 0x8c2bc801709fe) (w 0x5340274013809e 0x110401140798026 0x1d2c13240958f5a 0x1eb414f8079012a))) (q (q (w 0x329402140798516 0x4c0a6809c8087 0x16a2011c023009e 0x8c38b828b098e) (w 0x4c0278079029a 0x21843d440138012 0xbb2011c0130f5a 0xabc306811d12d6)) (q (w 0x1194011804f8026 0x8e011860d0026 0x5143d68441036d 0x179418240798046) (w 0x147c3d740958212 0xa7c3d08421012a 0x350401e40958f5a 0x25408484e50bca)))))))) (q (q (q (q (q (q (q (w 0xa2c00b80130046 0x15d41458216813b 0x1a245b289e08163 0x2ec1b58d408177) (w 0x179401e8d710552 0x13c3ad880b104a 0x13fc1458095013a 0x13e0098023002e)) (q (w 0x2561fb81530585 0x1ebc19481510dc9 0x1e742f2803d012a 0x5c00c828b0e42) (w 0x13c00980790aea 0x3974260409d8046 0xf404480430e96 0x110405885e507ee))) (q (q (w 0x4c00b828b013a 0x10e02780790046 0x2a9c37c81570e2d 0x25401e882503ce) (w 0x1cd43ef82530bca 0x15d402780430f5a 0x5c00c828b00f2 0x5a009c0230026)) (q (w 0x138a009c0130276 0x1764009401986be 0x1a8c40f4013802e 0x8e10f83aa802f) (w 0x512021c1fb0239 0x13e013872102e6 0x664178828501ed 0x434315846b0bc2)))) (q (q (q (w 0xb7c043812b025a 0x1e449683fe80f3 0x102420285e9020a 0x3ec120808708de) (w 0x4c03a82a305be 0x4c0c7404f809e 0xad42c280f680f3 0x434235819902ce)) (q (w 0x27616f80870296 0x1d2c49680530ab1 0x1e415182df013a 0x13c2bb8581064e) (w 0x90403d404f804e 0x9c009871f0a2e 0xe0403a4053809e 0x13e027801300a6))) (q (q (w 0x14e00985e70e3d 0x2c6027809d804e 0x179c05dc01300e9 0x13e02780b1017f) (w 0x177402787c700f1 0x13e02785d9009e 0x10e4009858900ad 0x9c2c040798026)) (q (w 0x1e42ee80790482 0x84120844e8163 0xb7c07d804f010e 0xe0405880790546) (w 0x2d438f404f80f2 0x4c03a8013009e 0x9a027c04f0bce 0x1e6009871f0bb6))))) (q (q (q (q (w 0x1e4082841905b1 0xedc05985670f2e 0x1e0c027871f004e 0x72400987890efe) (w 0x1e6009871f004e 0x37c2ed83950385 0x1e5c3e3877f0972 0x1c0c27183b70ace)) (q (w 0x2cc3c183a107ee 0x67c027871f004e 0x4c03a801300f2 0x9c21c40798bb2) (w 0x3f203cc01300f2 0x1cd404980850ab6 0x4140b3821f1bb6 0x1e402785e90126))) (q (q (w 0x2c601387210e6a 0x1cda059c3f702c1 0x1cac1fb80b30112 0x1cd439087250162) (w 0x22603c804f004e 0x222058c0b901f1 0x222a044c0790bba 0xb8c1f9821f040e)) (q (w 0x156c01c810b0846 0x224153808700f2 0x66c4124039809e 0x4341ca81690126) (w 0x124043846b0cbe 0x2240e782a305be 0x12603c82410072 0xdc01784a106c9)))) (q (q (q (w 0x1c420a892d0292 0x1240cc81671962 0x21c120804f020a 0xa8c16f846f01f6) (w 0x1e42f480790112 0x23b41ac8bd2805f 0x83c1cc85e9177a 0xbc1fb80210606)) (q (w 0x1e402782a305be 0x177401c8089010e 0x179c03c838100f2 0x38841de402f80f2) (w 0xde01782670026 0xbc01b82410689 0x4c098871e806f 0x7a201cc027005e))) (q (q (w 0x3882024c02f0026 0x1f4024c0490026 0x25422c8818809f 0x24c3fa83f70702) (w 0x13c2b987a7102e 0x1241208037005e 0x53449640718072 0x17a41ea80e880f3)) (q (w 0x1e4017804f0ae6 0x1c402480e50ba2 0x1d3440c40898072 0x113404483d102ca) (w 0x13c2b988170fea 0x17a40828083005e 0x12407285d100f2 0xde01b803900e2)))))) (q (q (q (q (q (w 0x1ea01cc8310e5d 0x14c01b404f82fe 0x17143514053804e 0x4c14a40718026) (w 0x1e44017856f00f3 0x179c01b40898026 0x422044c0890167 0x10643cb849115ce)) (q (w 0x1794082874d1516 0xdc06e802f0b8a 0x1e5a05ac0130f2a 0x2d41d781090e9a) (w 0x1e5401b80dd005e 0x22400987890026 0x1e5a044c0370bce 0x1e4404a84c7053a))) (q (q (w 0x1dfc029802f00e2 0xdc09d80130112 0x1e52017c0370bce 0xbe009802f0166) (w 0xde1db835d0acd 0x12601785dd0091 0x14e11281530d85 0xbe01785d90091)) (q (w 0x1260098e2107f2 0x1e2038c02f077d 0xe02044c02f1052 0x122038c08900e2) (w 0x12f2024c0710bce 0x9c708802f004e 0xbc1154027813a 0xbc009845c80e3)))) (q (q (q (w 0x9c02b80898bba 0x1764013405780e2 0xbc078402780ae 0x11f40db40578092) (w 0x1c601781491236 0x1d9473c818703c1 0x15dc03d802f14f6 0x9c237805700e2)) (q (w 0x15c05f802680af 0x1e142e284d680e3 0x179c038802f0026 0x534013405780ae) (w 0x381c73c405780ae 0x11bc53d80cd01e2 0x2ec2f38049005e 0x12602b8123004e))) (q (q (w 0x1243ca85e70ec9 0x126091802f0026 0x36242ba85e70f09 0xbc00981230092) (w 0x176404480ea8093 0x9a024c3810092 0x4c0178785045e 0x2062009c04900f2)) (q (w 0xb5c0094027811e 0x1cc40e987ea805f 0x1260098791014a 0x4a02bc25b0025) (w 0xc2c0094071861a 0x2260ec801280f3 0x4a047c1d50025 0x454009409d8232))))) (q (q (q (q (w 0x2d608880128167 0x4a05cc1170025 0xbbc00940bb8226 0x30e1798012817f) (w 0x4a06ec3130025 0x72c00940df85ee 0x3a6188801281cf 0x4a075c30f0025)) (q (w 0x20bc00940ed85d2 0x3de434801281eb 0x4a07ec1a30025 0x2e1400941018526) (w 0x4261508012820b 0x4a085c02f1809 0x12ec009410d8576 0x44616d8012821f))) (q (q (w 0x4a089c5270025 0x16fc0094115988e 0x46666a8012822f 0x4a08fccf50025) (w 0xc54009412185f6 0x4c66fa80128257 0x4a099cbed0025 0xcd400941358342)) (q (w 0x5865f08012828b 0x4a0b1c4db0025 0x8a400941658d92 0x5a61d8801282cf) (w 0x4a0bfcb9d0025 0xd5400941838a52 0x6267228012830f 0x4a0c6c5870025)))) (q (q (q (w 0x166c009418f8a56 0x6661c38012832f 0x4a0cdc38f0025 0xe9400941a196b2) (w 0x6de49080128347 0x4a0dec2770025 0xfd400941c384f6 0x73e1cb80128397)) (q (w 0x4a0eac40d0025 0x95400940af815e 0x76629d801283af 0x4a0f3c2c70025) (w 0x172c00941a5834a 0x80e607801283f3 0x4a103c41f0025 0x16d400941df83be))) (q (q (w 0x82e23f80128413 0x4a106c2510025 0x10cc0094217886e 0xc601880128437) (w 0x4a114c4530025 0x1154009422b95a6 0x8c61b88012845f 0x4a119c2e70025)) (q (w 0x1c009423d88ae 0xa60148012800f 0x4a122c4250025 0x2dc40094025804a) (w 0x136026801284a3 0x4a11bc2370025 0x5ac009402d805a 0x94e734801282d7))))))) (q (q (q (q (q (q (w 0x4a12ac4810025 0xc740094247848e 0x74e0e9801284b7 0xea009c1d10025) (w 0xa34006402f805e 0x944089c1130077 0x1bfc55b80fb00ba 0x9de2f4800683a3)) (q (w 0x113439a805b102d 0x16e01e8787117e 0x9ee01d83310565 0x9e3fe80270fc1) (w 0x1bc1be83a70de9 0x111c305867d164a 0x29c230844506c2 0xbe412683c904d6))) (q (q (w 0x68c2aa82510412 0x23c5e182470336 0x74168846f003a 0x3a40ca858280df) (w 0x30c06f816f0892 0x8c404780fd04a2 0xff410b419580de 0x63c06f819504d7)) (q (w 0x30c074825101ba 0x44a0cac06f011e 0x94406f816f010a 0xff411940fd81fa) (w 0x23c06f81950227 0xabc10d406f80de 0x13403d8589032b 0xff4101427d811e)))) (q (q (q (w 0x37405f8057095a 0x17412a81d719ca 0x762101c0fb0272 0x385a142c2030cf2) (w 0x2fc17c81ef055e 0x134142823307fa 0x1bc13e801d011e 0xa16234810c84fb)) (q (w 0xefa144c9850e3d 0x9f4168428b84fa 0x36e0e980da8527 0x7e40d68057017d) (w 0x17403181d7046a 0x3ec06d8139011e 0x87c0ea4063850a 0x19e41d683a305f2))) (q (q (w 0x12602480630e3e 0x12439a80db0f29 0x88405282e08093 0x3ec1498049187e) (w 0xa2c13e882900de 0x18e0e9803c8093 0x1622037c4ed0465 0x160401e812303a6)) (q (w 0x6b60e485db003a 0x8d614281090219 0x592024c1ad0091 0x91a014cccf0052) (w 0x2a442880fb00ba 0xec07986ce82cb 0x156c05781bd19ce 0xd420d6c08f130e))))) (q (q (q (q (w 0x6543cb427d8b72 0x153c2ab827d0517 0x13411b81ad08de 0x12406d827d811e) (w 0x1e5c24b80d281b7 0x8dc0d6827d01b6 0x34e047804d0092 0x6b406986070515)) (q (w 0x23c0268049046e 0x1cdc33c82c081a7 0x23c02680d30e3e 0x34e0248237035a) (w 0x1e5c20c84970285 0x1adc2ed803d0392 0x10640a140db811e 0x36c0e98dcd0e6e))) (q (q (w 0x72435b85db007a 0x8dc0d6808f01a6 0x230c10d40d38092 0x36c2ed806281b7) (w 0x34e06987890e56 0xff402a82c90345 0x261c2ad80af08de 0x11bc11a4055811e)) (q (w 0x36e0ca813c815f 0x34c06d806d0f1d 0x1e5c0ca882480db 0x34c02a806d0c0e) (w 0x39dc0a040498092 0x72402440558ffa 0x5a2024c0d3015e 0xf2a036c04d055e)))) (q (q (q (w 0x24c02640d389de 0xc05640db84ee 0x23c06d810d050a 0x36e74281228007) (w 0x17a40a184190fc5 0x36c0e787fd1236 0x9dc20481450262 0x36e237808f0092)) (q (w 0x4341428983048d 0x124237800301b6 0x5e206dc0490702 0x482098c0b30176) (w 0x36a090c01101d2 0x1182024c0490bba 0x4f602480db805a 0x118c1178081048d))) (q (q (w 0x5a615781d88287 0x23c024806d00e9 0xccc244862e80db 0x15c1e18ce70ac6) (w 0x3320cac1f9017e 0x127c03d8765081e 0x3342d881ae819b 0x75c0ca891b00aa)) (q (w 0x1b414281710102 0x50c05a80b9056e 0xb401e808f08c6 0xa02ac13d0092) (w 0xe12001c38108de 0x42c16f80c101b2 0x9dc1c080030fc6 0x1540248187005a)))))) (q (q (q (q (q (w 0xb604382468007 0xb601680af0285 0x9cc23940558092 0x75c047846f0a9e) (w 0x83c04b81c9040e 0x21c1db8229040e 0x12402a809d0006 0xc05781c88093)) (q (w 0xe00185dd0092 0x189427184fb08c1 0x1561a78b528093 0x3cc02482330492) (w 0x66c2aa81cb04a2 0x23c05782470346 0x4ba036c00308de 0x67c38187970612))) (q (q (w 0x3361448734812f 0xff410b898301f9 0x37c12880e9095a 0x37c08982470186) (w 0x3f2061c06d011e 0x9ac20840d98462 0x37c06c80c30492 0x1b6036808f04a2)) (q (w 0x216042837507a1 0x81c67281590495 0x662061c255051a 0x3cc02484e3095e) (w 0x91423084fb0186 0x11bc0e585550466 0xf2466784448093 0xcb41478427025a)))) (q (q (q (w 0x95c230808508ee 0x15540e5804907ee 0x1b4118846f0006 0x852024c0af011e) (w 0x8aa042c1b90366 0x2fc08d80ab095e 0x17e437640ab820a 0xc05582f90406)) (q (w 0x134118804900da 0xf3405e40d9811e 0x10ac00682cf0732 0x44413a81b1003e) (w 0x1bc12a828d03c6 0xc0b2813900ba 0x8cc014808f01f6 0x36118806d01b2))) (q (q (w 0x2fa00fc5850635 0x23c024800d07fa 0xd22006c0d90466 0x3606c800d02e6) (w 0x2444dd84b90069 0x3394667815d079a 0x45c05f8079050e 0x15413d823b00ae)) (q (w 0x8dc0d68d7d00b2 0x3ec001808f001a 0x36118804900da 0x22c0ad8b250dd9) (w 0x7e467281d7008e 0xff405f82f901ba 0xa1404780490006 0x292006c00d00da))))) (q (q (q (q (w 0x5f418d40298092 0x75415b84110176 0x33201ac08f039a 0xd410f809700c6) (w 0x1b4001800d0052 0xf1431284e2801b 0xd6123819b0053 0xd406180290155)) (q (w 0x8cc1cd83a10ac6 0x15545e181cb015e 0x11bc001800d011e 0xa423781ce8053) (w 0x1541288248806b 0x63a024c08f0346 0x10bc301811f0506 0x2f4c12b89bb0952))) (q (q (w 0x2f0c0e583d90092 0xfdc1ef808f0aaa 0x8dc2378003001a 0x72405780350052) (w 0xa606d800d801a 0x9d41198c8d017d 0x32dc1fb824b01ea 0x4440eb8207041e)) (q (w 0x21c1db808f0452 0xc118803582a6 0x13140f04049801a 0x1ec262826c80ab) (w 0x75c0a8819500aa 0x5c415b8081043e 0x1d40a1810d0172 0x34001808f08c6)))) (q (q (q (w 0x32014c0490052 0xd4142402d805a 0x3423186b7005a 0xa92006c0030052) (w 0x333c0c781930572 0x23c05f80dd00e2 0x45c25c8af48053 0x46c0c784e30142)) (q (w 0x55c1e6815b199e 0xc8c685402d87ee 0x3ec03c81330862 0x17a401684d502ba) (w 0x7cc01482330642 0x10241298145017e 0xe0423781cb1786 0x23c00680030042))) (q (q (w 0x94c23789828053 0x8412381a3031a 0xd6047800d0006 0x34142846f0701) (w 0x92a014c0350052 0xa12024c1c301d6 0x2e404e802108d6 0xc1c0846f006a)) (q (w 0x572001c029001a 0x198c6bd815f0122 0xac415c80850472 0x91c00180dd0242) (w 0x29c05182510336 0x360d1808f0412 0x14e407c81d10c15 0x7b4125812b010a))))))))) (q (q (q (q (q (q (q (q (w 0x8cc019851b0202 0x25fc3cb4021807a 0xbe402482e5075a 0x8f41d6819e8053) (w 0x1794010802902f6 0x174012801d09d2 0x28c0cd82f9048e 0x852010c209014e)) (q (w 0xce0f680298a36 0x824128819b0022 0xc047800d0466 0xd411c82b0806b) (w 0x1400680210116 0xc12381090412 0x12b2006c08f0346 0x4ea010c20d04a2))) (q (q (w 0x1e22006c003001a 0x1e543cb87031cb6 0x12648d81dc806b 0xd2010c02101bd) (w 0xa042af8219075a 0xbe425682490026 0x91c0d1819b04a2 0x3420d8021004a)) (q (w 0xc09d808f0006 0x8648d85b0801b 0x5e41a680dd032d 0x57a012c0bb0166) (w 0x94038803b09d2 0xc116800d041a 0x105c1e94035811e 0x414018811f0892)))) (q (q (q (w 0xeaa018c199017e 0x87c05080350122 0xae40428175199e 0xec0c780470562) (w 0xc41068d7b00e2 0x34001822d004a 0x7b400f4035811e 0x146c10e821509d2)) (q (w 0x94018803510e2 0x23c0068003045a 0xe2c0b481c6803f 0x7e00f801d00f6) (w 0x6b2012c51b0221 0x5e413d4035841a 0x4c05d80b302ce 0x4e001822d01f6))) (q (q (w 0x62c524802d02b9 0x35f426a841b07ee 0x340478003045a 0x4c01882f90092) (w 0x7c006804d006a 0x6f46734013811e 0xa12016c9870ab6 0x3404780130052)) (q (w 0x246c49a40298006 0xecc0124031803a 0x4c14280290a3a 0x9600f8003001a) (w 0x2fc126801d1c09 0x1794673803d00f2 0x940ce8ce50502 0x34009828509ca))))) (q (q (q (q (w 0xc047801f0836 0xc2f380030276 0x4e20c837a801b 0x3600185d90019) (w 0x39c00fc16b0275 0x65a012c00d0006 0x5ac10682330066 0x4ec001800d004a)) (q (w 0x60400f40258006 0x7e0068003004a 0x34001818b02d5 0x179c001813b003e) (w 0x741a240038006 0xd14001400d8006 0x93c1548200803f 0x1b440308296804b))) (q (q (w 0x15cc1fd872f0e22 0x1b3c06e807b1b12 0x261c2ad84f70a16 0xc006846f0416) (w 0xc02f83788053 0xa6006846f0052 0x31ea019c2af0085 0x32c24b8661060e)) (q (w 0x9408380c5008a 0xcc09c8851052e 0x1d3c3ff88190b72 0x1a82012c0030ae6) (w 0x262c19f8127064a 0x93401e80c10de6 0x17bc0f284c50da2 0x7fc0fe806110ae)))) (q (q (q (w 0xabc0d3802500ba 0x15cc54688171a6e 0xa4001807b1b12 0xe4006846f0416) (w 0xa600181e90006 0x7c2019c8310005 0xd61ea8bc507f6 0x1843ec8d8f0da1)) (q (w 0x104428403b80d6 0xc0198d370076 0x11bc00680290416 0xc0f480030072) (w 0x125c17a400d803a 0x56c1e787f5072a 0x17403086d107f6 0x13143798951018e))) (q (q (w 0x2542014c8190006 0x362401481ff156e 0x7c03d872f0006 0x1060be80d28053) (w 0xe34020854904a1 0x87c6c483fb1a7a 0x1ec00182250da2 0xa600f800d0052)) (q (w 0x3401481c504a1 0xa42ad81148053 0x205a014c01f001a 0x92020c029130a) (w 0x104111807b03fa 0xa440b872f0006 0xd1c2038290804b 0x261c2ad81251116)))))) (q (q (q (q (q (w 0x205c157802500e2 0x5f423780030052 0xc418801f001a 0x3600e800303d2) (w 0x3200fc871032d 0xcf40aa402583b6 0x1a84098809b1112 0x1b4437f803d067e)) (q (w 0x11a4138802500c2 0x1f643ff874f08de 0x3407d800309ae 0x3144bf8044804b) (w 0xf3c1ca80a91452 0xec368881707f6 0x34dc0ed805d00c2 0x82c40c87d9004a))) (q (q (w 0x3ec00184d708de 0xe40018831001a 0xd1400181e90006 0x13a012c01d0006) (w 0xe0c2fe811900e6 0xf5c1ad84dd08c2 0xea4244842f0ace 0x224c076862d0c52)) (q (w 0xc4c3855b04b6 0x135c1a2802988de 0x74012800d0006 0x9630d8850801b) (w 0xee00a84411a09 0xc01d836f0e61 0xc26b81a88077 0x2640388cc08083)))) (q (q (q (w 0x102021c9330cca 0x10600685d9003a 0x11e00e83690005 0x176400640418082) (w 0x1362f2800c8093 0x13e00e86a300a1 0x1461fb815b0585 0x12401d804f0005)) (q (w 0x1ec0ff81e4809f 0x1734626405592de 0x4dc660835b00e2 0x156c36b88431726) (w 0x2adc02e80610882 0x13401e804f002a 0xc01d80410092 0x1334001403b801a))) (q (q (w 0x15e1b78002809f 0x2a2c24880f70c59 0x14402cc789117e 0x1e442ad88510426) (w 0x12438f800300ae 0xec00680410bca 0x15e351800280a3 0xfec09b801900b1)) (q (w 0x7402b87910ab6 0x1042f280511446 0xec305871f0092 0x1ea00cc00d0006) (w 0x3201dc73718c2 0x6401d4041804a 0x1043938575001a 0x9643f0403b8006))))) (q (q (q (q (w 0xc01d801900d6 0x1440fe825e80a3 0xc01d806b0092 0x1c9c63084d68077) (w 0x34001803b0e6e 0x5c001403b8032 0x64421e4017803a 0x1a4424b8a8b0896)) (q (w 0x40c0ac80010fee 0xc03480671ba2 0x2a420c80cf0ea6 0x6fc2f2803d019e) (w 0x13fc00181230ade 0xec0128017076e 0x31fa000c00d0032 0x17401a83cf072a))) (q (q (w 0x2614261401780c2 0x378200bc419002e 0x5c02a815b02ae 0x13401e80cf0bb2) (w 0x104030812303fa 0xec000801d0006 0x812000c00d0032 0x6439b872b1bd2)) (q (w 0x40268729001a 0x1bf433c8268802f 0x1cd424686dd02ae 0x1ca400b85d9128a) (w 0x3400c8737009a 0x181426b40018002 0x400187850f2e 0x1a8c3c840178032)))) (q (q (q (w 0x643cb86050006 0x37a423340258002 0x179401e87970f12 0x1c0c2488012806b) (w 0x181401a819f1376 0x182c2f2803d0f2e 0x438f8017004a 0x179c000c00d0032)) (q (w 0x4e2f48000801b 0x99200bc5dd0001 0x13c400140198c8e 0x9407887e0804b) (w 0x964006846f008e 0x96001800d1b12 0x62201ac00100fa 0x7dc000403b8736))) (q (q (w 0x26ea020c003006a 0x112023c0ef07ae 0x11c40c8aa11596 0x2a3404987f50832) (w 0x3423788170fd2 0xc01a8573002e 0x400980070082 0x3401c4013804a)) (q (w 0x400982410006 0x360b682088003 0xc00e85d906f1 0xf5406b83c08027) (w 0x5b401e8bb70ba2 0x410481e70bca 0x2eda00bc7f70bce 0x2d40c1886306e6))))))) (q (q (q (q (q (q (w 0x6c13387f7002e 0xc091856f1b6e 0x79c00640178002 0x1afc078400d8002) (w 0x224c1e282c28037 0x38c2768077028e 0xbe423a40258bca 0xdc491852f07f6)) (q (w 0x7400180290ab6 0x40418cb1076e 0x4740fd833a806b 0x37ec220836c8073) (w 0x179c2ec87df0f0a 0x1f7c2f287d3089a 0x1f546c480170bb2 0x10600181230aea))) (q (q (w 0x17cc3888149001d 0x206415785b912fe 0x17943c787f5102e 0x400685db004a) (w 0xc0918573002e 0x2c426e40458082 0xb0c121826f0372 0x1134068814f0086)) (q (w 0xc0918573001e 0x42ec810f0082 0x2e4c23a4043802e 0x2b5c316801105f2) (w 0x43c02184010ab6 0x5c2ec80030082 0x1e2422087fa8023 0x176401e8b3d0022)))) (q (q (q (w 0xc2423a4011802e 0x11340dd814f0e2e 0x2cec545803d001e 0x2a2c29b8dc88087) (w 0x52c0a48c59164a 0x1c32021c5730086 0x1bbc0a4891b1a0e 0x1e243fd87fd0652)) (q (w 0x42ec80110086 0xf400181230c76 0x10e01b84608023 0x1b444448225025d) (w 0x2a2c326814f0292 0x1fd40218819092e 0x5c000800d0022 0x10400181230ae6))) (q (q (w 0x1fd2008c045007a 0x15cc2ee85e7015a 0x4600880030246 0x3042ec800f18f1) (w 0x35c34d8007007a 0x16b4379400f8ba2 0xf41ea800f0fea 0x1a6c00380d700e6)) (q (w 0x15cc00080110ba2 0x3e02080030246 0x17942ec8211112d 0x5dc35089870ec2) (w 0x5c40b6817502f2 0x405c809d0216 0x179400380348023 0xc2b980410022))))) (q (q (q (q (w 0xc400780170246 0x3ec2f28007007a 0x15cc0078011016a 0x10400b81230006) (w 0xb4c4a740118002 0x1c4421a85e90052 0x1fa2014c001016a 0x1c4424c8029126a)) (q (w 0x2d407d80110fea 0xc2b98575001e 0x5c00081230c76 0x460008153001f) (w 0x37ec00bc2650fbd 0x48c2ba8d890bb2 0x4404681df05f2 0x4001800d03ce))) (q (q (w 0xc60fb807a8053 0x6e00e80030036 0xd6129816d01bd 0x154c02581b7028d) (w 0x6840d28b9903e6 0x400d80350112 0x38404681468037 0xa4008801b0016)) (q (w 0x40a680010006 0x157c5cc400b801e 0x37c0cb854f003e 0x9444c401184a2) (w 0x15cc13388170e22 0xc2f285db0246 0xdc161401b8002 0x7e00783f70006)))) (q (q (q (w 0x1e3c36884430de5 0x2d4a012c0030bb2 0x65c0088b9b0a1e 0x21b2008c25101be) (w 0xfdc5a985970a26 0x9423080110046 0x15cc2b78065003e 0x54c001801b0246)) (q (w 0x34000800f0016 0x36000800f029a 0x4601d85e708dd 0x4d40bf80950061) (w 0x58401a814d01c2 0x9042ee801104a6 0x4001800b001a 0x1a6c1dd400b801e))) (q (q (w 0x3600580010006 0xb343cb84430db1 0xfdc1a240118c0a 0x4c2e8801d00e6) (w 0x400580030bb2 0x15d400b401b801e 0x18b417c801d00f6 0x2c940e0855b076a)) (q (w 0x5e001800f0036 0x1f7a008c01100f5 0x5c00885750032 0x3c0a98003029a) (w 0x46000801b164a 0x148c13182d51039 0x216c2a584610a42 0x1cc1e983d507ee)))))) (q (q (q (q (q (w 0x271c2e880c10056 0xc10480110106 0x2c002800f0002 0x1600d800d007a) (w 0x3942e885e70a19 0xc000800b000a 0x16007800102a2 0x5b40bc831b017d)) (q (w 0x2d404e816f02ee 0x2e00080050172 0x154a006c01d0779 0xe744a5850b01da) (w 0x704270855b076a 0x4002809d0006 0x1f82008c00f0026 0x15d438487df12fe))) (q (q (w 0xc0098011001a 0x360008005016a 0x17642ed80370689 0x46006801d0006) (w 0x2e404e8e9d02c5 0x270c13b83aa8027 0x254009801782a6 0x3c00280030022)) (q (w 0x92008c001001a 0x54c00185dd03ea 0xd32009c001001e 0x2740078003002e) (w 0x3400080050172 0x1182002c0130022 0x2edc1e88375000e 0x44000800b0106)))) (q (q (q (w 0x3c00283f70026 0x40078151001a 0xe02002c1c90003 0x405240078002) (w 0x36000813a8017 0x3e5928c8505d5 0x14001800b007a 0x1bac04f87d48023)) (q (w 0x429a4013899a 0x1cac2a0871e802f 0x5c6c480130dba 0x44005803d0362) (w 0x8fc0ae40118006 0x12c42f584af19ce 0x4a423d81f91222 0x3c2ad803f01e2))) (q (q (w 0x44006800b007a 0xe0400280010006 0xab43c2400f8002 0xab438f40118dd6) (w 0x3141a940138dba 0x72459240178442 0x185450e40198002 0x1bac3f083bd03de)) (q (w 0xc6c484cd0faa 0x1c7c1a5872e8037 0x4a00dc0030036 0x6c400d8011009e) (w 0x34007800b007a 0x67c13487028023 0x214413f80138f2e 0x79200dc00300d6))))) (q (q (q (q (w 0x6c3c28d1504fe 0x340088003001e 0xc6c4800f0692 0x41c08019001a) (w 0x1df42b4881c801f 0x32143c886f50023 0x14592800d0006 0x313200cc00b007a)) (q (w 0x407883570946 0x9b406481e48037 0x2c94001801b0eb2 0x14005800d007a) (w 0x3dc3aa401b8032 0xa441ab83d5189a 0xafc3cb855b01e2 0x1e1437187890f2a))) (q (q (w 0xf459280010036 0x14005800d1b12 0x362403d80030032 0x4200cc003001a) (w 0x1bd2008c003190a 0xc008801b990a 0x24440a983468023 0x156c01f8015005a)) (q (w 0x385200ac0010006 0xc262822502a6 0x541a9801d80f6 0x3624005803d0022) (w 0x6400080030276 0x3e002800f164a 0x1e543718e9b0005 0x11ec4f782908023)))) (q (q (q (w 0x1e44009855b01e2 0x2c9400787950022 0xe0400c8001000a 0x20b419d400f8002) (w 0x32143c886f5103a 0xc0028b25007a 0x2c00680010702 0x4e2b9809e8023)) (q (w 0xa4410f84c50f29 0x1c7a00ac55b0cca 0x4c366401984c2 0x4e00a83fb0da2) (w 0x1be435c83fb0521 0x156c00c89070026 0x4e59281b1007a 0x13640d584af02b9))) (q (q (w 0x4a400983f71376 0x442ad800b006e 0x3c1c08003001a 0x6d403d40118002) (w 0xc3ac81e48027 0x88403d80010702 0x140068b250022 0x4400b80010702)) (q (w 0x114200ac0010702 0x15cc3c786f3018a 0xe040068003002a 0x4c00140158002) (w 0x54009cc3f0002 0x61440e40118022 0x345928c851026 0x2c01e8003000a)))))))) (q (q (q (q (q (w 0xc00d80010702 0x41c08005164a 0x110422186d6802b 0x5c22086f8802f) (w 0x14008800300ee 0x5600a800f001a 0x1e4403b85d70d85 0x543718795190a)) (q (w 0x1459280110006 0x40078381001a 0x9b40c281ae801f 0xc005803d01aa) (w 0x41c0800d000a 0x20c440b4015801e 0x2d3c40c40178006 0x1fd401c801c8037))) (q (q (w 0xf400181850036 0x5400b80110016 0x340028b25001e 0x5428480010702) (w 0x25a00ac00d0006 0x256415f878900a6 0x1e3c3ca87970ae6 0x4400180150dc6)) (q (w 0x41c0800d000a 0xbc37f400f801e 0x4606780010006 0x89c40b8d39121e) (w 0x2c01e88610006 0xc002800d04ce 0x16c42498278802b 0x22fc12e83e507c2)))) (q (q (q (w 0x1e54292800b007a 0x400a87890f1e 0x1844002800d0006 0x5600180050d26) (w 0x204c01e8011156d 0x439880a50f22 0x205c0d780328023 0x99c110800310c2)) (q (w 0x3400880150006 0x4fa008c007000a 0x1f7c067883106ce 0xf40018795102e) (w 0x5600680050016 0xf4264848300b5 0x1e3c3c480050016 0x1e1426b80030f0a))) (q (q (w 0x3400180150882 0x8941c686d6802b 0xfec03f4017843e 0x346c48786d700ba) (w 0x205c69c8573002e 0x100431640178ab6 0x245c2ad870301ba 0x1400588bf0f12)) (q (w 0xc00a80170882 0x640088005001a 0xcaa008c011000a 0x6bc70b80cf0b16) (w 0xcc0f540158e8e 0x34005803d002a 0x4400980050022 0x3fc35d4007800e))))) (q (q (q (q (w 0x33c0ab815b120e 0x3c001800b007a 0x288c14b4011800e 0x1c0c001800f02b6) (w 0x460038011033e 0x1af411280050199 0x44003800f02b6 0x1e00083810006)) (q (w 0x46003814f001d 0x132a009c149001d 0x21f438b86d70be2 0xfa46dc8c84802b) (w 0x220c3c44015802a 0x4c005803d002a 0x1c00180050022 0x1b4c542881c802b))) (q (q (w 0xc00880150f22 0x372c26c4005800a 0x3c41ab89730c7a 0x40e480130ab6) (w 0x36240a04015800e 0x1400a800b004e 0x5600680030022 0xc4b9858d016d)) (q (w 0x11d400140178002 0x5c31e888b05f2 0x1c0e480130022 0x3400280150002) (w 0x1d1c0098020800b 0xf400081c9035e 0x1ec00380050016 0x205c54286d0800b)))) (q (w 0x72400285730f1e 0x4400680010006 0xe04003800f02a2 0x90002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h45 h80 h95 h96 h109 h117 h123 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4142,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1150 u151 151),Z2053,Z3111⟩,⟨Z343,(R u82 Z1323 82),(R u45 Z2286 45),Z3613⟩,⟨(R u45 Z628 45),(R u32 Z1504 32),Z2600,Z3943⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z2869,Z4036⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1184 32),(R Z2115 u109 109),Z3221⟩,⟨(R u65 Z437 65),(R u123 Z1383 123),Z2341,Z3769⟩,⟨(R Z669 u109 109),(R u63 (R u32 Z1562 32) 63),(R Z2643 u119 119),Z3965⟩,⟨Z966,(R u34 Z1911 34),Z2921,Z4056⟩⟩,⟨⟨(R u1 Z212 1),Z1227,(R u123 Z2206 123),(R u63 Z3244 63)⟩,⟨Z512,Z1424,(R u63 Z2392 63),Z3900⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1663 1) 34),Z2697,Z3991⟩,⟨(R u82 Z1012 82),(R Z1984 u167 167),Z2992,Z4092⟩⟩,⟨⟨Z308,Z1274,Z2254,Z3319⟩,⟨Z550,(R Z1471 u157 157),(R u80 Z2479 80),Z3922⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1742 98),(R u117 Z2787 117),Z4016⟩,⟨(R u18 Z1082 18),Z2025,(R u127 (R u123 Z3056 123) 127),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1155 u151 151),Z2057,(R u63 Z3128 63)⟩,⟨Z347,(R u82 Z1332 82),(R (R u45 Z2297 45) u173 173),Z3637⟩,⟨(R u45 Z634 45),(R u32 Z1516 32),(R (R Z2616 u59 59) u179 179),Z3949⟩,⟨Z917,(R u98 Z1829 98),(R Z2884 u184 184),Z4041⟩⟩,⟨⟨(R u65 Z128 65),Z1192,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R u32 Z1395 32),Z2368,Z3820⟩,⟨(R (R Z695 u16 16) u142 142),(R u63 Z1571 63),Z2656,Z3970⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R (R Z2935 u59 59) u185 185),Z4061⟩⟩,⟨⟨(R u65 Z232 65),(R Z1233 u96 96),Z2224,(R u63 Z3265 63)⟩,⟨Z522,Z1436,(R u63 Z2399 63),Z3906⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1689 65) 98),(R u117 Z2736 117),Z3996⟩,⟨(R Z1048 u53 53),Z1997,Z3003,Z4098⟩⟩,⟨⟨Z317,Z1283,Z2258,Z3488⟩,⟨Z557,Z1481,(R Z2513 u53 53),Z3927⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,Z2805,Z4021⟩,⟨(R u82 Z1107 82),Z2031,(R u127 (R u123 Z3063 123) 127),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,Z2062,Z3177⟩,⟨(R u80 Z387 80),(R (R Z1366 u59 59) u155 155),Z2329,Z3644⟩,⟨Z647,Z1535,Z2624,Z3955⟩,⟨Z940,(R u98 Z1841 98),Z2904,Z4046⟩⟩,⟨⟨Z184,(R u32 Z1200 32),(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨Z455,Z1403,Z2374,Z3848⟩,⟨(R u80 Z713 80),(R u32 Z1617 32),Z2680,Z3977⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z2947,Z4079⟩⟩,⟨⟨(R u65 Z239 65),Z1247,Z2233,(R u63 Z3269 63)⟩,⟨Z539,(R Z1443 u96 96),Z2446,Z3912⟩,⟨(R u80 Z810 80),(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2749 117) u119 119),Z4006⟩,⟨(R u117 Z1058 117),(R (R Z2009 u111 111) u119 119),Z3013,Z4102⟩⟩,⟨⟨Z332,Z1288,Z2266,Z3495⟩,⟨(R u80 Z597 80),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,(R u63 Z2823 63),Z4026⟩,⟨(R u82 Z1115 82),Z2042,(R (R Z3093 u59 59) u188 188),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),(R u45 Z2076 45),(R Z3199 u190 190)⟩,⟨Z402,(R u123 Z1371 123),(R u45 Z2333 45),Z3729⟩,⟨Z658,(R Z1547 u96 96),(R u123 Z2634 123),Z3960⟩,⟨Z960,(R u117 Z1881 117),(R (R Z2910 u119 119) u128 128),Z4051⟩⟩,⟨⟨(R u1 Z200 1),Z1214,(R (R Z2193 u59 59) u171 171),(R u63 Z3236 63)⟩,⟨Z489,(R u32 Z1411 32),(R Z2380 u109 109),Z3895⟩,⟨(R (R Z747 u16 16) u143 143),(R (R u32 (R Z1630 u16 16) 32) u160 160),Z2693,Z3982⟩,⟨(R u82 Z1008 82),Z1961,Z2966,Z4085⟩⟩,⟨⟨(R Z296 u66 66),Z1264,Z2245,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z544,Z1452,(R (R Z2460 u16 16) u176 176),Z3917⟩,⟨(R u80 Z818 80),(R u98 Z1736 98),(R Z2776 u53 53),Z4012⟩,⟨(R u117 Z1069 117),Z2016,(R u127 (R u123 Z3049 123) 127),Z4108⟩⟩,⟨⟨Z336,(R u18 Z1303 18),Z2270,Z3521⟩,⟨Z615,Z1500,(R u98 (R u82 Z2583 82) 98),Z3938⟩,⟨(R u82 Z903 82),Z1793,Z2859,Z4031⟩,⟨Z1133,Z2046,(R u123 Z3100 123),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1151 u151 151),Z2054,(R Z3123 u128 128)⟩,⟨Z344,(R u82 Z1325 82),(R u45 Z2293 45),Z3632⟩,⟨(R u45 Z631 45),Z1510,Z2607,Z3944⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R Z2880 u184 184),Z4037⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1187 32),Z2117,Z3222⟩,⟨(R u65 Z440 65),(R u123 Z1387 123),Z2343,Z3794⟩,⟨(R Z670 u109 109),(R u63 (R u32 Z1563 32) 63),Z2647,Z3967⟩,⟨Z967,(R u34 Z1917 34),Z2922,Z4057⟩⟩,⟨⟨(R u1 Z213 1),(R Z1229 u96 96),(R u123 Z2216 123),(R u63 Z3245 63)⟩,⟨Z515,Z1428,(R u63 (R u45 Z2394 45) 63),Z3901⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1666 1) 34),Z2699,Z3992⟩,⟨Z1021,Z1985,Z2997,Z4095⟩⟩,⟨⟨Z309,Z1277,Z2255,Z3324⟩,⟨Z551,(R Z1473 u157 157),(R (R Z2482 u111 111) u128 128),Z3923⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R Z1745 u66 66) 98),(R u117 Z2788 117),Z4017⟩,⟨(R u18 Z1089 18),Z2026,(R u127 (R u123 Z3057 123) 127),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4149,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,Z2059,(R u63 (R u45 Z3136 45) 63)⟩,⟨Z348,Z1341,(R (R u45 Z2299 45) u173 173),Z3639⟩,⟨(R u45 Z638 45),Z1532,(R (R Z2619 u59 59) u179 179),Z3950⟩,⟨Z922,(R u98 Z1836 98),Z2897,Z4042⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1196 32),(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R u32 Z1399 32),Z2369,Z3821⟩,⟨(R u80 Z700 80),(R u63 Z1572 63),Z2670,Z3972⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R (R Z2938 u59 59) u185 185),Z4062⟩⟩,⟨⟨(R u65 Z233 65),(R Z1234 u96 96),Z2228,(R u63 Z3266 63)⟩,⟨Z524,Z1440,(R u63 Z2401 63),Z3907⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1692 65) 98),(R u117 Z2745 117),Z4000⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),Z3004,Z4099⟩⟩,⟨⟨Z320,Z1285,Z2261,Z3489⟩,⟨Z558,Z1490,(R u117 Z2525 117),Z3928⟩,⟨(R u82 (R u65 Z859 65) 82),Z1769,(R u63 Z2811 63),Z4022⟩,⟨(R u82 Z1109 82),Z2039,(R u123 Z3068 123),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1176 u95 95),Z2063,Z3184⟩,⟨Z395,(R (R Z1367 u59 59) u155 155),(R u45 Z2330 45),Z3661⟩,⟨Z650,Z1536,(R u123 Z2628 123),Z3957⟩,⟨Z948,Z1850,(R (R Z2906 u119 119) u128 128),Z4047⟩⟩,⟨⟨(R Z189 u66 66),(R u32 Z1202 32),Z2166,(R u63 Z3232 63)⟩,⟨Z459,Z1404,Z2375,Z3854⟩,⟨Z722,(R (R u32 (R Z1627 u16 16) 32) u160 160),Z2690,Z3978⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R u123 Z2953 123),Z4080⟩⟩,⟨⟨Z244,Z1248,Z2235,(R u63 Z3270 63)⟩,⟨Z541,(R Z1445 u96 96),(R Z2456 u176 176),Z3914⟩,⟨(R u80 Z812 80),(R u98 Z1730 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4009⟩,⟨Z1063,(R (R Z2010 u111 111) u119 119),Z3015,Z4103⟩⟩,⟨⟨Z333,(R u18 Z1290 18),Z2267,Z3496⟩,⟨(R u80 Z598 80),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,(R u63 Z2824 63),Z4027⟩,⟨(R u82 Z1120 82),Z2043,(R (R Z3094 u59 59) u188 188),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4162,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1180 u95 95) u119 119),Z2088,(R Z3200 u190 190)⟩,⟨Z406,(R u123 Z1376 123),(R u45 Z2335 45),Z3732⟩,⟨(R Z666 u109 109),(R Z1552 u96 96),(R u123 Z2635 123),Z3962⟩,⟨Z961,(R u117 Z1894 117),(R Z2911 u128 128),Z4052⟩⟩,⟨⟨(R u1 Z205 1),Z1215,(R (R Z2195 u59 59) u171 171),(R u63 Z3238 63)⟩,⟨Z497,(R u32 Z1412 32),(R u63 (R u45 Z2385 45) 63),Z3896⟩,⟨(R (R Z748 u16 16) u143 143),(R (R u32 (R Z1631 u16 16) 32) u160 160),Z2694,Z3984⟩,⟨(R u82 Z1009 82),(R Z1979 u167 167),Z2968,Z4086⟩⟩,⟨⟨(R Z298 u66 66),Z1268,Z2250,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z545,Z1457,(R (R Z2461 u16 16) u176 176),Z3918⟩,⟨(R u80 Z821 80),(R u98 Z1737 98),(R u117 Z2781 117),Z4013⟩,⟨Z1070,Z2019,(R u127 (R u123 Z3050 123) 127),Z4110⟩⟩,⟨⟨Z340,(R u82 Z1316 82),Z2273,Z3525⟩,⟨Z618,(R u32 Z1501 32),(R u98 (R u82 Z2586 82) 98),Z3939⟩,⟨(R u82 Z906 82),Z1795,Z2862,Z4032⟩,⟨Z1136,Z2047,(R u123 Z3101 123),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1153 u151 151),Z2055,(R u63 Z3125 63)⟩,⟨Z345,(R u82 Z1329 82),(R u45 Z2295 45),Z3633⟩,⟨Z632,(R u32 Z1513 32),Z2613,Z3945⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R Z2881 u184 184),Z4038⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1190 32),(R u98 Z2145 98),Z3223⟩,⟨(R u65 Z443 65),(R Z1388 u95 95),Z2345,Z3813⟩,⟨Z671,(R u63 Z1566 63),Z2652,Z3968⟩,⟨Z969,(R u34 Z1922 34),(R (R Z2933 u59 59) u185 185),Z4058⟩⟩,⟨⟨(R u65 Z227 65),(R Z1230 u96 96),(R Z2218 u111 111),(R u63 Z3246 63)⟩,⟨Z518,Z1429,(R u63 (R u45 Z2396 45) 63),Z3902⟩,⟨(R u80 Z755 80),(R u34 (R u1 Z1668 1) 34),(R u117 Z2732 117),Z3994⟩,⟨Z1023,Z1988,Z2998,Z4096⟩⟩,⟨⟨Z310,Z1280,Z2256,Z3325⟩,⟨Z555,Z1478,Z2488,Z3924⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2793,Z4018⟩,⟨(R u18 Z1094 18),Z2028,(R u127 (R u123 Z3061 123) 127),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,Z2060,(R u63 Z3137 63)⟩,⟨Z349,(R (R Z1363 u59 59) u155 155),(R (R u45 Z2300 45) u173 173),Z3641⟩,⟨Z645,Z1533,(R (R Z2620 u59 59) u179 179),Z3952⟩,⟨Z926,(R u98 Z1837 98),Z2898,Z4043⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1197 32),(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u32 Z1400 32),Z2370,Z3823⟩,⟨(R u80 Z701 80),(R u63 Z1573 63),Z2678,Z3974⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R u123 Z2940 123),Z4063⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2229,(R u63 Z3267 63)⟩,⟨Z529,(R Z1441 u96 96),(R u63 Z2402 63),Z3909⟩,⟨(R u80 Z807 80),(R u98 (R u65 Z1694 65) 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4004⟩,⟨(R u117 Z1053 117),(R Z2006 u111 111),Z3010,Z4100⟩⟩,⟨⟨Z329,Z1286,Z2262,Z3491⟩,⟨Z562,(R Z1494 u95 95),Z2538,Z3929⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,(R u63 Z2814 63),Z4023⟩,⟨(R u82 Z1113 82),Z2040,Z3071,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4155,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2064,Z3187⟩,⟨(R u80 Z396 80),Z1369,(R u45 Z2331 45),Z3670⟩,⟨Z652,Z1545,(R u123 Z2629 123),Z3958⟩,⟨Z949,Z1852,(R (R Z2907 u119 119) u128 128),Z4048⟩⟩,⟨⟨(R Z190 u66 66),Z1211,Z2170,(R u63 Z3234 63)⟩,⟨Z486,(R u32 Z1406 32),(R Z2376 u109 109),Z3866⟩,⟨Z724,(R (R u32 Z1628 32) u160 160),Z2691,Z3979⟩,⟨(R u82 Z1000 82),Z1955,(R Z2963 u125 125),Z4081⟩⟩,⟨⟨Z262,Z1260,Z2240,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z542,(R Z1446 u96 96),(R (R Z2458 u16 16) u176 176),Z3915⟩,⟨(R u80 Z814 80),(R u98 Z1731 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4010⟩,⟨(R u117 Z1064 117),Z2011,Z3016,Z4105⟩⟩,⟨⟨Z334,(R u18 Z1293 18),Z2268,Z3498⟩,⟨(R u80 Z602 80),(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨(R u82 Z901 82),Z1790,(R u63 Z2826 63),Z4028⟩,⟨(R u82 Z1121 82),Z2044,(R (R Z3096 u59 59) u188 188),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1181 u95 95) u119 119),Z2094,(R Z3201 u190 190)⟩,⟨(R u1 Z420 1),Z1381,(R u45 Z2337 45),Z3756⟩,⟨(R Z667 u109 109),(R u63 (R u32 Z1557 32) 63),Z2636,Z3963⟩,⟨Z962,(R Z1900 u109 109),Z2912,Z4053⟩⟩,⟨⟨(R u1 Z206 1),Z1218,(R (R Z2196 u59 59) u171 171),(R u63 Z3239 63)⟩,⟨Z501,(R u32 Z1413 32),(R u63 Z2388 63),Z3897⟩,⟨(R (R Z749 u16 16) u143 143),(R (R u32 (R Z1632 u16 16) 32) u160 160),Z2695,Z3985⟩,⟨(R u82 Z1010 82),(R Z1982 u167 167),Z2969,Z4090⟩⟩,⟨⟨Z300,Z1271,Z2252,Z3317⟩,⟨Z546,(R Z1469 u157 157),(R u80 Z2474 80),Z3919⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1739 98),(R u117 Z2782 117),Z4014⟩,⟨(R u18 Z1077 18),Z2020,(R u127 (R u123 Z3051 123) 127),Z4111⟩⟩,⟨⟨Z341,(R u82 Z1319 82),(R u45 Z2282 45),Z3559⟩,⟨Z621,(R u32 Z1502 32),(R u98 (R u82 Z2587 82) 98),Z3940⟩,⟨(R u82 Z907 82),Z1796,Z2863,Z4033⟩,⟨Z1139,Z2051,(R u123 Z3105 123),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1154 u151 151),Z2056,(R u63 (R u45 Z3127 45) 63)⟩,⟨Z346,(R u82 Z1331 82),(R u45 Z2296 45),Z3635⟩,⟨(R u45 Z633 45),(R u32 Z1515 32),(R (R Z2615 u59 59) u179 179),Z3948⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R Z2883 u184 184),Z4039⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1191 32),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z446 65),Z1394,Z2367,Z3816⟩,⟨(R (R Z694 u16 16) u142 142),(R u63 Z1569 63),Z2655,Z3969⟩,⟨Z970,(R u98 Z1932 98),(R (R Z2934 u59 59) u185 185),Z4059⟩⟩,⟨⟨(R u65 Z231 65),(R Z1232 u96 96),Z2223,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z519,Z1430,(R u63 (R u45 Z2398 45) 63),Z3905⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R u117 Z2733 117),Z3995⟩,⟨(R Z1046 u53 53),Z1991,Z3001,Z4097⟩⟩,⟨⟨Z314,Z1282,Z2257,Z3328⟩,⟨Z556,Z1479,(R Z2511 u53 53),Z3926⟩,⟨(R u18 (R u1 Z838 1) 18),Z1763,Z2794,Z4020⟩,⟨(R u82 Z1103 82),Z2029,(R u127 (R u123 Z3062 123) 127),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4151,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1161,Z2061,(R u63 (R u45 Z3140 45) 63)⟩,⟨Z353,(R (R Z1364 u59 59) u155 155),(R (R u45 Z2302 45) u173 173),Z3642⟩,⟨Z646,Z1534,(R u123 Z2622 123),Z3954⟩,⟨Z935,(R u98 Z1839 98),Z2901,Z4044⟩⟩,⟨⟨Z139,(R u32 Z1199 32),(R u98 Z2160 98),(R Z3228 u125 125)⟩,⟨(R u65 Z452 65),(R u32 Z1401 32),Z2371,Z3825⟩,⟨Z706,(R u32 Z1607 32),Z2679,Z3975⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),(R u123 Z2942 123),Z4064⟩⟩,⟨⟨(R u65 Z238 65),Z1239,Z2230,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z531,(R Z1442 u96 96),Z2435,Z3911⟩,⟨(R u80 Z808 80),(R u98 (R u65 Z1695 65) 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4005⟩,⟨Z1057,(R (R Z2008 u111 111) u119 119),Z3012,Z4101⟩⟩,⟨⟨Z330,Z1287,Z2265,Z3493⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3931⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,(R u63 Z2815 63),Z4025⟩,⟨(R u82 Z1114 82),Z2041,(R (R Z3092 u59 59) u188 188),Z4122⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R Z1178 u119 119),(R u45 Z2070 45),(R Z3198 u190 190)⟩,⟨(R u80 Z399 80),Z1370,(R u45 Z2332 45),Z3697⟩,⟨Z656,Z1546,Z2630,Z3959⟩,⟨Z950,(R Z1875 u53 53),(R (R Z2909 u119 119) u128 128),Z4049⟩⟩,⟨⟨(R Z193 u66 66),Z1212,(R (R Z2191 u59 59) u171 171),(R u63 Z3235 63)⟩,⟨Z488,(R u32 Z1407 32),(R Z2377 u109 109),Z3868⟩,⟨Z737,(R (R u32 (R Z1629 u16 16) 32) u160 160),Z2692,Z3980⟩,⟨(R u82 Z1007 82),Z1958,Z2965,Z4082⟩⟩,⟨⟨(R Z294 u66 66),Z1262,Z2242,(R u63 Z3272 63)⟩,⟨Z543,Z1447,(R (R Z2459 u16 16) u176 176),Z3916⟩,⟨(R u80 Z816 80),(R u98 Z1735 98),Z2753,Z4011⟩,⟨(R u117 Z1065 117),Z2013,(R u127 (R u123 Z3045 123) 127),Z4107⟩⟩,⟨⟨Z335,(R u18 Z1297 18),Z2269,Z3517⟩,⟨(R u80 Z603 80),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨(R u82 Z902 82),Z1791,(R Z2829 u53 53),Z4030⟩,⟨Z1129,Z2045,(R u123 Z3099 123),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R Z2111 u109 109),Z3220⟩,⟨(R u1 Z423 1),(R u123 Z1382 123),(R u45 Z2339 45),Z3765⟩,⟨(R Z668 u109 109),(R u63 (R u32 Z1560 32) 63),(R u123 Z2640 123),Z3964⟩,⟨Z964,(R u34 Z1906 34),Z2919,Z4054⟩⟩,⟨⟨(R u1 Z211 1),Z1224,(R u123 Z2204 123),(R u63 Z3240 63)⟩,⟨(R Z511 u66 66),Z1423,(R u63 Z2390 63),Z3899⟩,⟨(R Z750 u143 143),Z1659,Z2696,Z3986⟩,⟨(R u82 Z1011 82),(R Z1983 u167 167),Z2990,Z4091⟩⟩,⟨⟨Z302,Z1273,Z2253,Z3318⟩,⟨Z547,(R Z1470 u157 157),(R u80 Z2476 80),Z3921⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1740 98),(R u117 Z2783 117),Z4015⟩,⟨(R u18 Z1081 18),Z2021,(R u127 (R u123 Z3055 123) 127),Z4112⟩⟩,⟨⟨Z342,(R u82 Z1322 82),(R u45 Z2284 45),Z3560⟩,⟨(R u45 Z622 45),(R u32 Z1503 32),Z2594,Z3942⟩,⟨(R u82 Z909 82),Z1799,Z2866,Z4034⟩,⟨Z1148,Z2052,(R u123 Z3106 123),Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
