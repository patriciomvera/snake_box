import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12550758539) (lf 14832836821) (lf 3244397)) (node (lf 6420178585566483398790) (lf 1466419) (lf 1859683) (lf 12483584058)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 62129856716849) (lf 133056342933606)) (node (lf 53328528777233) (lf 127008023060679) (lf 136905573990584) (lf 53328528777233))) (node (node (lf 13355901063) (lf 1433647) (lf 972895731106496662) (lf 131951059927056)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 127558852821190) (lf 126455514972206)) (node (lf 10671579283) (lf 35738221912093) (lf 4501537042520553046098) (lf 10671579283)) (node (lf 417827) (lf 15638143177) (lf 4722929499900524331068) (lf 417827))) (node (node (lf 11476770955) (lf 11745419407) (lf 136903761928345) (lf 136349643374616)) (node (lf 99516339658901) (lf 66524279136309) (lf 136904835670185) (lf 105565599039546)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 139104664576181) (lf 6936696433977169445004)) (node (lf 30239724199943) (lf 1704078) (lf 974959) (lf 30239724199943))) (node (node (lf 25840603766799) (lf 132503030849709) (lf 16980353229) (lf 10940039198)) (node (lf 118207768879239) (lf 864792845361676440) (lf 16980484301) (lf 16241279043)) (node (lf 10671546511) (lf 576496490189815840) (lf 7986896983) (lf 10671546511)) (node (lf 15637815465) (lf 14430150867) (lf 3293443) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 7315234859) (lf 14832803989) (lf 3342715)) (node (lf 88520417992841) (lf 92487031319405306755432466) (lf 133056343859362) (lf 1335392)) (node (lf 17044376608787) (lf 12550758555) (lf 4722875450107657584688) (lf 136355548954736)) (node (lf 53330676293657) (lf 15503777927) (lf 8389615731) (lf 53330676293657))) (node (node (lf 92919001325703) (lf 61026049810471) (lf 66526963769431) (lf 85772107743256)) (node (lf 14161191059) (lf 12685058197) (lf 1908841) (lf 138550143057966)) (node (lf 12550627467) (lf 106115557187741) (lf 134706483716307) (lf 12550627467)) (node (lf 1466531) (lf 7315529805) (lf 139104127525053) (lf 1466531))) (node (node (lf 765696608578928779) (lf 26941189365777) (lf 14832787611) (lf 95667980976156)) (node (lf 17044108140551) (lf 66524279136297) (lf 1117024664621220008) (lf 131953878499386)) (node (lf 8117414155484147122316) (lf 1581243) (lf 136905641074869) (lf 8117414155484147122316)) (node (lf 127004935774343) (lf 62128917192781) (lf 8658067577) (lf 127004935774343))) (node (node (lf 96216999387275) (lf 132503030849681) (lf 139103053652125) (lf 105563719991326)) (node (lf 1253401) (lf 33539064487979) (lf 139104396091565) (lf 131955757547606)) (node (lf 18144022470673) (lf 12953460897) (lf 7986667575) (lf 18144022470673)) (node (lf 8560118009301034123400) (lf 14295916691) (lf 3227941) (lf 8560118009301034123400)))) (node (node (node (lf 1543626759) (lf 11611234445) (lf 4353854988144777773078) (lf 10939924496)) (node (lf 97316510998665) (lf 133603213598867) (lf 1892455) (lf 16241680498)) (node (lf 32437673615371) (lf 35738222026805) (lf 132506789224625) (lf 138555109113976)) (node (lf 88521357598865) (lf 7047159881) (lf 2072701) (lf 88521357598865))) (node (node (lf 110511187435657) (lf 495422350444281870) (lf 53332287234073) (lf 10200989720)) (node (lf 12013756563) (lf 65424633258023) (lf 136905372803303) (lf 14362001462)) (node (lf 121506840682651) (lf 139100906021037) (lf 134156727763122) (lf 121506840682651)) (node (lf 1417379) (lf 14027432077) (lf 139104060407996) (lf 1417379))) (node (node (lf 95118293082253) (lf 35737416622097) (lf 1802394) (lf 117658213859356)) (node (lf 30238650327059) (lf 66524816023577) (lf 1933482) (lf 117660629778496)) (node (lf 423355959239458830) (lf 1532063) (lf 1117027414004367540) (lf 423355959239458830)) (node (lf 1035923583015338118) (lf 14027432081) (lf 8658034801) (lf 1035923583015338118))) (node (node (lf 9731956871) (lf 106114751733905) (lf 6376054815) (lf 126454441230366)) (node (lf 119309428007063) (lf 67623924949019) (lf 7584211047) (lf 15435874400)) (node (lf 35736342749209) (lf 1679561) (lf 4722911483303528562744) (lf 35736342749209)) (node (lf 10994466657705893576714) (lf 133605092909203) (lf 3244331) (lf 10994466657705893576714)))) (node (node (node (lf 10134610055) (lf 12684992653) (lf 118211661586583) (lf 105562780467216)) (node (lf 6493974569610265067656) (lf 1089973376418857106) (lf 4353927053985891008550) (lf 102266258800686)) (node (lf 102814874558611) (lf 68723570860085) (lf 132506722107568) (lf 102814874558611)) (node (lf 106113677861009) (lf 13490512009) (lf 68727731888189) (lf 106113677861009))) (node (node (lf 2885804043) (lf 97318524510351) (lf 136903762043081) (lf 10201333784)) (node (lf 1220629) (lf 531455546046595094) (lf 136904835915945) (lf 16107044918)) (node (lf 121506572230797) (lf 106115557073053) (lf 139104933028083) (lf 121506572230797)) (node (lf 1482925) (lf 1062970472298815628) (lf 1056863) (lf 1482925))) (node (node (lf 918828891648401546) (lf 62126769446957) (lf 53332555702301) (lf 133051376877596)) (node (lf 87421443301523) (lf 106115288604825) (lf 13429788191944442740780) (lf 133053792796736)) (node (lf 10805829775) (lf 35738222010417) (lf 8121147495) (lf 10805829775)) (node (lf 12416524455) (lf 132505178579089) (lf 8657969217) (lf 12416524455))) (node (node (lf 11745222795) (lf 7084346957107568115856) (lf 4722803383716721393696) (lf 138549069316126)) (node (lf 119309428007049) (lf 549471593488007194) (lf 62129856946257) (lf 16912449632)) (node (lf 53330676293663) (lf 1630279) (lf 136905641238713) (lf 53330676293663)) (node (lf 12550774955) (lf 14564368595) (lf 3293509) (lf 12550774955))))) (node (node (node (node (lf 1138823) (lf 6862972516324592599178) (lf 16443449557) (lf 3252619)) (node (lf 79724190736521) (lf 32439284441139) (lf 13060754226330580041762) (lf 12886237248)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 4722875450107926216784) (lf 136354877866086)) (node (lf 53330676293661) (lf 118210990497927) (lf 1121530463204868280) (lf 53330676293661))) (node (node (lf 13356032135) (lf 61026184060971) (lf 118761685827734) (lf 133050571571216)) (node (lf 3422773267) (lf 12685090997) (lf 127558852821158) (lf 131953073193006)) (node (lf 10671579275) (lf 68723839311917) (lf 4501537042520553046066) (lf 10671579275)) (node (lf 811043) (lf 14564270217) (lf 139104664527069) (lf 811043))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 1117012018962530504) (lf 138548666662936)) (node (lf 117108525703317) (lf 35737953558569) (lf 1117024664621465800) (lf 117660227125306)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 134706483601589) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 13960265870) (lf 974943) (lf 56628540203047))) (node (node (lf 25840603750411) (lf 97318524493969) (lf 14832738461) (lf 95668115193886)) (node (lf 118208171532435) (lf 1116998273120764072) (lf 16980484269) (lf 14362083414)) (node (lf 720663361889681550) (lf 12953559225) (lf 7986896951) (lf 720663361889681550)) (node (lf 12416524425) (lf 133605092925651) (lf 3326211) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 7315365933) (lf 9003002018649834406036) (lf 83572547584016)) (node (lf 97316511015049) (lf 102816485367955) (lf 827491) (lf 15436374118)) (node (lf 17044376608779) (lf 102816351084699) (lf 132507057856721) (lf 138554572243056)) (node (lf 53330676293649) (lf 127008023044231) (lf 8389615675) (lf 53330676293649))) (node (node (lf 110511187370119) (lf 61026049777679) (lf 53332287348761) (lf 86871619387416)) (node (lf 10403111059) (lf 16443220149) (lf 66528037642343) (lf 12482723894)) (node (lf 6862900449933387776138) (lf 103916399665309) (lf 133605898215603) (lf 6862900449933387776138)) (node (lf 1859747) (lf 7315628109) (lf 139104597410012) (lf 1859747))) (node (node (lf 86321394720907) (lf 62125695688749) (lf 1802450) (lf 10469425180)) (node (lf 30238650343447) (lf 66524279136281) (lf 15906660523) (lf 133053390143546)) (node (lf 8117414157133615890572) (lf 1581231) (lf 139104664330421) (lf 8117414157133615890572)) (node (lf 127005338427527) (lf 62128917192777) (lf 8658067569) (lf 127005338427527))) (node (node (lf 9731956875) (lf 106114751766673) (lf 1135028616360984732) (lf 117658348077086)) (node (lf 84122774184073) (lf 67624059232307) (lf 132507057627309) (lf 133055269191766)) (node (lf 35736342749213) (lf 869298094524989600) (lf 2039929) (lf 35736342749213)) (node (lf 1400875) (lf 133604958691475) (lf 3309861) (lf 1400875)))) (node (node (node (lf 10134560903) (lf 15906218155) (lf 4353854988144777674774) (lf 95667175669776)) (node (lf 114910844559501) (lf 837768498751226002) (lf 61029808365607) (lf 16644333688)) (node (lf 87421711769747) (lf 35738222026797) (lf 132506990739664) (lf 87421711769747)) (node (lf 88521223381137) (lf 14027399367) (lf 68727732084829) (lf 88521223381137))) (node (node (lf 110512261243017) (lf 495422350444249102) (lf 66526963769369) (lf 102264782405656)) (node (lf 14161240211) (lf 252231819058266134) (lf 132506789404873) (lf 786486)) (node (lf 86322065875085) (lf 139100906021021) (lf 133605831098546) (lf 86322065875085)) (node (lf 1482915) (lf 15906611405) (lf 1056891) (lf 1482915))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 1720474) (lf 10469769244)) (node (lf 30238650327047) (lf 106115288703129) (lf 15839543466) (lf 12885688384)) (node (lf 423355959239426062) (lf 1433759) (lf 1135041812513849524) (lf 423355959239426062)) (node (lf 1384489) (lf 16174948553) (lf 8658034785) (lf 1384489))) (node (node (lf 10671497359) (lf 132504104607913) (lf 53332555800609) (lf 131951999451166)) (node (lf 101715094446217) (lf 549472143847866410) (lf 7584210991) (lf 16107044960)) (node (lf 53328528793625) (lf 1745097) (lf 4722911483303528431672) (lf 53328528793625)) (node (lf 10994520700901422022666) (lf 16309182611) (lf 3162419) (lf 10994520700901422022666)))) (node (node (node (lf 11208351879) (lf 15906349229) (lf 118761685926086) (lf 117657408552976)) (node (lf 7674566190327676371080) (lf 12416622771) (lf 128108608643271) (lf 105564793733166)) (node (lf 10537361555) (lf 68723570860077) (lf 1085497268139327664) (lf 10537361555)) (node (lf 864779649745649816) (lf 14564335817) (lf 4722929499901061333084) (lf 864779649745649816))) (node (node (lf 2885902347) (lf 11879702695) (lf 119311441666201) (lf 126454038577176)) (node (lf 86321931657363) (lf 531454995955236886) (lf 136905372803273) (lf 16241279030)) (node (lf 103914386137229) (lf 139101174472877) (lf 136905641320661) (lf 103914386137229)) (node (lf 98967590600866) (lf 14027382927) (lf 1007735) (lf 98967590600866))) (node (node (lf 918828892453707914) (lf 35737416572945) (lf 68725987057693) (lf 136349911810076)) (node (lf 118207768879251) (lf 136902151184553) (lf 16980517101) (lf 136352327729216)) (node (lf 87421577519247) (lf 576496490458316848) (lf 8121147479) (lf 87421577519247)) (node (lf 15637749927) (lf 132505178546321) (lf 8657838145) (lf 15637749927))) (node (node (lf 10671480967) (lf 8855301943827497320616) (lf 4722803383716721328160) (lf 11678277678)) (node (lf 6789122479188201341064) (lf 12685107379) (lf 62129856946225) (lf 16241279077)) (node (lf 35736342732825) (lf 14430052551) (lf 136905641107641) (lf 35736342732825)) (node (lf 11611234443) (lf 14832804051) (lf 3318163) (lf 11611234443))))) (node (node (node (node (lf 1204359) (lf 3288703019) (lf 14564368533) (lf 3187075)) (node (lf 97316511015053) (lf 32439284424723) (lf 13060808269526108487714) (lf 14362001443)) (node (lf 7969822190145161560200) (lf 12550824107) (lf 4722875450107926216752) (lf 138553901154406)) (node (lf 35736342700049) (lf 15503909063) (lf 136904768684216) (lf 35736342700049))) (node (node (lf 7305658333200028598407) (lf 61026184060967) (lf 118211594469526) (lf 136349106503696)) (node (lf 10134659219) (lf 12416622741) (lf 127558852591782) (lf 133052584837166)) (node (lf 12550660251) (lf 68723839311901) (lf 4501537042520552914994) (lf 12550660251)) (node (lf 1368227) (lf 15638012041) (lf 139104664527037) (lf 1368227))) (node (node (lf 11476787339) (lf 1450033) (lf 977398781112287384) (lf 86871887822876)) (node (lf 954862087519248530) (lf 35737953558553) (lf 1080992019110232232) (lf 12483035194)) (node (lf 8117414157133615939732) (lf 9298023808194401697964) (lf 139104933028053) (lf 8117414157133615939732)) (node (lf 96218610196615) (lf 1622158) (lf 909407) (lf 96218610196615))) (node (node (lf 25840603750407) (lf 132503030849705) (lf 16980353181) (lf 10603642910)) (node (lf 118208171532423) (lf 1116994424494424216) (lf 15906480301) (lf 14362124374)) (node (lf 1318945) (lf 12953559217) (lf 7986798679) (lf 1318945)) (node (lf 15637881001) (lf 118211795902611) (lf 3350935) (lf 15637881001)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 1761367) (lf 85771570872336)) (node (lf 114908697059465) (lf 133603213615283) (lf 860261) (lf 16107462768)) (node (lf 32437673631771) (lf 846779546229620890) (lf 132507057856689) (lf 136355683172466)) (node (lf 88521357631641) (lf 1035945575462789254) (lf 8255332411) (lf 88521357631641))) (node (node (lf 110512261111943) (lf 216198623455920142) (lf 66526426882073) (lf 10939990040)) (node (lf 12013723795) (lf 16443154581) (lf 66528037642313) (lf 12885426230)) (node (lf 3394471143134332141588) (lf 139100906021045) (lf 134156727894226) (lf 3394471143134332141588)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 139104597409980) (lf 10773348927599370633250))) (node (node (lf 95117487743115) (lf 35737416622121) (lf 14765670554) (lf 102265050841116)) (node (lf 47830836387863) (lf 66524816023605) (lf 1933538) (lf 136351925076026)) (node (lf 1302559) (lf 1581215) (lf 1135043461982863572) (lf 1302559)) (node (lf 783718705347707014) (lf 62128917192721) (lf 8658067553) (lf 783718705347707014))) (node (node (lf 87420906365063) (lf 132504104607917) (lf 6510338135) (lf 10603986974)) (node (lf 101715094462613) (lf 67624059232283) (lf 139104127393965) (lf 136353804124246)) (node (lf 53328528793629) (lf 811075) (lf 66528440295513) (lf 53328528793629)) (node (lf 32438747504683) (lf 16309215443) (lf 3326245) (lf 32438747504683)))) (node (node (node (lf 11208302727) (lf 12685025453) (lf 119311441748167) (lf 9664118800)) (node (lf 114910844559497) (lf 1089973376486105250) (lf 4353927054535982596134) (lf 16912769148)) (node (lf 87421711769739) (lf 35738222026781) (lf 132506990739632) (lf 87421711769739)) (node (lf 106113677893785) (lf 14564270279) (lf 68727732084797) (lf 106113677893785))) (node (node (lf 900812294115631238) (lf 495421800352890894) (lf 136903762043093) (lf 105563317338136)) (node (lf 14161436819) (lf 531455546046693414) (lf 132506789404841) (lf 827446)) (node (lf 103914386186389) (lf 106115557138589) (lf 2007157) (lf 103914386186389)) (node (lf 1417385) (lf 14832738445) (lf 1056887) (lf 1417385))) (node (node (lf 112711552868493) (lf 62125695688721) (lf 1810525) (lf 126454307012636)) (node (lf 47830836371463) (lf 136902151184565) (lf 1851562) (lf 126456722931776)) (node (lf 423355409148067854) (lf 105565599940766) (lf 1135043461982617780) (lf 423355409148067854)) (node (lf 3825606697) (lf 14027399313) (lf 8658034753) (lf 3825606697))) (node (node (lf 11745239183) (lf 132503030800529) (lf 4722803383716721393744) (lf 133051511095326)) (node (lf 119307280490633) (lf 549472143847866394) (lf 7449927727) (lf 16241279072)) (node (lf 35736342749201) (lf 1745101) (lf 4722911483302723125304) (lf 35736342749201)) (node (lf 11745468587) (lf 1089988771796639890) (lf 3350935) (lf 11745468587)))) (node (node (node (lf 13355835527) (lf 15906218125) (lf 972895731106496662) (lf 9664462864)) (node (lf 7674638256168252850316) (lf 12685058227) (lf 128108608413863) (lf 117659421818926)) (node (lf 10537361547) (lf 68723570860061) (lf 1990771) (lf 10537361547)) (node (lf 864779649745649808) (lf 15638077641) (lf 4722929499901061333052) (lf 864779649745649808))) (node (node (lf 9597722763) (lf 11879702671) (lf 136903762043033) (lf 131951596797976)) (node (lf 99516071190675) (lf 1515577) (lf 136905372803241) (lf 16643981366)) (node (lf 121508719730837) (lf 139101174472861) (lf 136905641320629) (lf 121508719730837)) (node (lf 1368103) (lf 1704134) (lf 1007727) (lf 1368103))) (node (node (lf 1171471) (lf 62126769446953) (lf 16980353237) (lf 138548935098396)) (node (lf 87421443301511) (lf 136902151184537) (lf 16175177933) (lf 138551351017536)) (node (lf 10671579287) (lf 576496490458316832) (lf 8121147447) (lf 10671579287)) (node (lf 12416589993) (lf 1080978823225868432) (lf 3162371) (lf 12416589993))) (node (node (lf 11745222791) (lf 8855234388183685070992) (lf 4722803383716452892704) (lf 442403)) (node (lf 7969714099905612644488) (lf 12685107371) (lf 62129856913489) (lf 16643981413)) (node (lf 53328528777241) (lf 15503794375) (lf 136905574121688) (lf 53328528777241)) (node (lf 12550791339) (lf 16443416787) (lf 3342691) (lf 12550791339))))) (node (node (node (node (lf 1335431) (lf 4094009387) (lf 16443482325) (lf 3309947)) (node (lf 114908697059469) (lf 63225878470707) (lf 16309346531) (lf 14362632278)) (node (lf 1269787) (lf 12550824091) (lf 4722875450107926020144) (lf 133057014022256)) (node (lf 53328528744465) (lf 14430036103) (lf 1121530463204868280) (lf 53328528744465))) (node (node (lf 84122371432583) (lf 61026184060943) (lf 1777753) (lf 138548129792016)) (node (lf 12013707411) (lf 16443187381) (lf 127008761233574) (lf 136351119769646)) (node (lf 12550627475) (lf 106115557187757) (lf 4501537041969656250418) (lf 12550627475)) (node (lf 1400995) (lf 8560262142083443769480) (lf 139104664395965) (lf 1400995))) (node (node (lf 11476885643) (lf 35737416622125) (lf 1117012018828214424) (lf 10940022812)) (node (lf 1237015) (lf 66524816023607) (lf 1117020816129196200) (lf 126456320278586)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 139104933028021) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 1712209) (lf 576527830432464990) (lf 127005338443943))) (node (node (lf 87420906365067) (lf 106114751783057) (lf 139103053717661) (lf 102265185058846)) (node (lf 963857191810515078) (lf 1531963) (lf 139104396091597) (lf 126458199326806)) (node (lf 18144022470681) (lf 12953526449) (lf 7986798647) (lf 18144022470681)) (node (lf 15637749897) (lf 16309199059) (lf 3178789) (lf 15637749897)))) (node (node (node (lf 89070240874630) (lf 12684992683) (lf 4353854988144777773126) (lf 86871082516496)) (node (lf 114910844559503) (lf 133602810945683) (lf 893029) (lf 16241279011)) (node (lf 32437673615379) (lf 1548349) (lf 132507057660081) (lf 138554706460786)) (node (lf 88521357631633) (lf 7047094345) (lf 1702428837122293818) (lf 88521357631633))) (node (node (lf 92919001391241) (lf 495422350444281894) (lf 53332287332377) (lf 95667712540696)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 108807751456828358694338600) (lf 548918)) (node (lf 103914654638235) (lf 103916399599773) (lf 134156727894194) (lf 103914654638235)) (node (lf 1384611) (lf 15906513101) (lf 139104597278908) (lf 1384611))) (node (node (lf 112711552835723) (lf 62125695688745) (lf 14765670554) (lf 105563585773596)) (node (lf 47832447000599) (lf 66524816023593) (lf 15839543466) (lf 138550948364346)) (node (lf 423355959239458838) (lf 1532079) (lf 1135043461982863540) (lf 423355959239458838)) (node (lf 1035920284480454790) (lf 16174948557) (lf 8658067521) (lf 1035920284480454790))) (node (node (lf 96216999387271) (lf 132503030833297) (lf 6510338079) (lf 10604027934)) (node (lf 101715094462601) (lf 67623924949035) (lf 1135039063399170220) (lf 138552827412566)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 4722911483303528562776) (lf 18144022437905)) (node (lf 32438747488267) (lf 14430134419) (lf 3162411) (lf 32438747488267)))) (node (node (node (lf 13355786375) (lf 15906250925) (lf 119311441748119) (lf 102264245534736)) (node (lf 114910844690577) (lf 1089970077883973778) (lf 4353927054535982366758) (lf 11677384750)) (node (lf 10671595675) (lf 68723839311931) (lf 132506990543024) (lf 10671595675)) (node (lf 106113677893777) (lf 15638012103) (lf 68727732019293) (lf 106113677893777))) (node (node (lf 1138699) (lf 11879702699) (lf 119311441764505) (lf 117657945423896)) (node (lf 7748434236364146507923) (lf 531455546046693398) (lf 136904835915977) (lf 15435874358)) (node (lf 103914386186381) (lf 139101174472885) (lf 68727597867123) (lf 103914386186381)) (node (lf 1482921) (lf 15906480269) (lf 1056879) (lf 1482921))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 53332555767837) (lf 131951865233436)) (node (lf 47832447049751) (lf 136901614280857) (lf 1941613) (lf 131954281152576)) (node (lf 10805829787) (lf 1581121) (lf 8121147507) (lf 10805829787)) (node (lf 11879653543) (lf 16174948497) (lf 8657969249) (lf 11879653543))) (node (node (lf 10671480971) (lf 132504104607889) (lf 3579091739248066953248) (lf 136350046027806)) (node (lf 119309428007061) (lf 549472143847800858) (lf 1974385) (lf 16643981408)) (node (lf 53328528793617) (lf 14228750536) (lf 136905641238745) (lf 53328528793617)) (node (lf 102815948431499) (lf 6241853525) (lf 3227973) (lf 102815948431499)))) (node (node (node (lf 11208417415) (lf 8707709976289488486540) (lf 118761685926038) (lf 126453501706256)) (node (lf 7674638256168252850312) (lf 12148170901) (lf 127008828350631) (lf 11677728814)) (node (lf 12550643867) (lf 68723839311925) (lf 67627817787443) (lf 12550643867)) (node (lf 352291) (lf 14027399305) (lf 4722929499901061201980) (lf 352291))) (node (node (lf 10403029131) (lf 11745452175) (lf 136903762026649) (lf 133051108442136)) (node (lf 117108257235091) (lf 35737953558581) (lf 132506789159081) (lf 16912449590)) (node (lf 121508719730829) (lf 139100905971869) (lf 139104664576213) (lf 121508719730829)) (node (lf 30239724216359) (lf 13960265870) (lf 1007711) (lf 30239724216359))) (node (node (lf 17043571204103) (lf 62126769446929) (lf 14832803997) (lf 10603487262)) (node (lf 118208171548823) (lf 136901614182553) (lf 16175177901) (lf 14362001475)) (node (lf 10671579279) (lf 576496490458251296) (lf 7986896999) (lf 10671579279)) (node (lf 11879653513) (lf 1728595) (lf 3187075) (lf 11879653513))) (node (node (lf 11745353871) (lf 8855301943827363070096) (lf 4722803382616941264928) (lf 1335350)) (node (lf 7969822190145161576596) (lf 12685107355) (lf 62129856913457) (lf 131956831289446)) (node (lf 35736342732817) (lf 13490512007) (lf 136905574121656) (lf 35736342732817)) (node (lf 11745452171) (lf 14295916693) (lf 3342697) (lf 11745452171))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7a389c3ed0835 0x1a6a38ac61d04aa 0x186238bc25504be 0x1c5e38b861304a6) (w 0xf0238cc39b06ed 0x1a8238dc3c50726 0x1a8a38ec6ff09e6 0x1c7638e84f109ea)) (q (w 0xd8238fc0610461 0x70c24c472184a2 0x1bc425586f68e47 0x1c9e219863a8e4b) (w 0xf02394c0450101 0x1cb603a872b87a2 0x1c9e38187270de1 0x1282397c39b088d))) (q (q (w 0x10ec1bb4731890e 0x12ac2ac856e8e67 0x5e4237847c8e6b 0x19cc1e6860e8e6f) (w 0x1cee27885c68e73 0x132239ec2c70569 0x641e1473f83b6 0x1d0e1ea83768e83)) (q (w 0xde4207474587a2 0x180630186008e8f 0x17da3a4c4d90bd2 0x13661b784d90c02) (w 0x11f22fbc1c3045d 0x14a42664601878e 0x1d3612983608e97 0x1d3e1e6818708f9)))) (q (q (q (w 0x1b9a3a8c0e10845 0x1bb23a9c5590ab6 0x1d563a987030aca 0x1d5e353855b0d39) (w 0x1d662ad85690d79 0x1d64376855d0d61 0x15642ae86b68eb3 0x1af42b387028eb7)) (q (w 0x5d430e475b8eb6 0xa44007475d82f2 0x18142f942918352 0x1d7e18b835a8be7) (w 0x8ba3b0c2a70aa9 0xe6c211476384a6 0x12ac24b47658726 0x1da61e783768ecf))) (q (q (w 0x32c0a9476b8726 0xa4a3b7c1730edb 0xc5c1ae47718536 0x1dd62e681790ee7) (w 0x51a3bbc4db0a25 0x10f42c24779867a 0x1df629c85308ef7 0x1b3a3bfc4db0999)) (q (w 0x1b023c0c6dd0652 0x1e063c0833d0666 0x198a3c1c4bb0af9 0x3a3c2c34d0696) (w 0x47400747878d0e 0x173c37c47898236 0x47c34087888f17 0x1e3e34a800e8f1b))))) (q (q (q (q (w 0x3a3c8c683001d 0x1a0400747938d12 0x1e561c283bc8d03 0x1cca3cbc46108a1) (w 0x1dc3c94733886e 0x1a1c03b800e8f33 0x1a7a3cdc79908da 0x11b4368479d80fe)) (q (w 0x1fc34e479f8da6 0x3a3cec79d08da 0x39a3d0c1210246 0x15a433547a38156) (w 0x19fc00747a58cca 0x1ac416386ec8cff 0x15a435f47a78da2 0x1eae23083768f53))) (q (q (w 0x1acc35884290d79 0x1ebe21e85808f5b 0x1acc36982c70ded 0x1ece2c4859e8f63) (w 0x6ea343c6870375 0x17942f646958d2a 0x2bc22745e5835a 0x1ed629c85808bdb)) (q (w 0x1ede238846d0cd9 0x1b0a3dcc4190789 0x1e423ddc6c508da 0x157436d47bd80ee) (w 0x157437b47bf8d5a 0x1d240d647c18d66 0x1f0e29c852e8e93 0x133a3e2c047001d)))) (q (q (q (w 0x48400747c7890e 0x1f2e1bd83c28f93 0x1b9a3e6c5390af9 0x1bda3e7c6e90962) (w 0x1bda3e8c5cd0b92 0x145a3e9c5d10bae 0x174c36d47d589ce 0x175437b47d78da6)) (q (w 0x1af23ebc7d70bb6 0x3123ecc6b30ba6 0x4f61548409027a 0x1f6e18b83150cb9) (w 0x1f7632c83150d95 0x19aa3efc67b001d 0x1ede3db86e308de 0x1f86378846f0ce1))) (q (q (w 0x1a26344846f0cc1 0x1c0a3f1c4630285 0x14623f2c6f10ba6 0xf9420f476b8ed6) (w 0x76c28c47e7886e 0xe7426347e983ae 0x19523f5c5170a2a 0x1fb63638671021a)) (q (w 0x1f4c37985d30e11 0xe6c1d085188fa7 0x1a7421486a68fdf 0x83c10d84d08fe3) (w 0x1fd61d784ee8fe7 0x1fde1b9837507b9 0xd723fcc3890785 0x6e417247fb864a)))))) (q (q (q (q (q (w 0x16e439042e5836a 0x1ffe14382f48ffb 0x200602080450131 0xb8a401c3e10839) (w 0x9e2402c1b50372 0x62c3fe480783ba 0x202e21985729013 0x148a406c3e106ed)) (q (w 0xe1c1e2480f850e 0x204e0f283a69023 0x205607280e3001d 0x177240bc2870575) (w 0x6b400085e70c0a 0x206e25485709033 0x207633380730c2d 0x3ea40fc5370ced))) (q (q (w 0xe8c01a48218116 0x207e40f86789047 0x17762ef85dd0001 0x11fa2efc3930719) (w 0xf34283447f8866 0x202e165880a904b 0x1672413c0210785 0x14dc29248298a6a)) (q (w 0x20b614382f29057 0xae2417c1210f25 0xb1415c48318596 0xf142ef83c09067) (w 0x20d60f582f68bbf 0x11aa41bc7a706b9 0x9141af483987f6 0x20f612283609077)))) (q (q (q (w 0x20fe16282c70c81 0x210634b82c70d35 0x47c3c4807d0405 0xf4c1bb4843808a) (w 0x64055800e908b 0x212614382f8908f 0x212e3cf82c50c6d 0x1352244c1ab0911)) (q (w 0x135c2d0484d808e 0x11426a484f89a2 0x214e163836090a3 0x16e41e682550a11) (w 0x136c26748558b8a 0x216629a852290af 0x16e442dc31506b9 0x217e129850690bb))) (q (q (w 0x16aa430c2870569 0xb1c334486389b6 0x1acc237866490cb 0x21a626b850690cf) (w 0x112c3d5c45d0f55 0x21b61f7845290d7 0x1a24007486f824e 0x21c60e182328d13)) (q (w 0x1072439c0cb056d 0xada20ec73301b6 0x11bc3314875850e 0xdec3d548778d3e) (w 0x16c415585aa90f3 0x21f61ef852690f7 0x144a43fc2710131 0xc3c1af48818966))))) (q (q (q (q (w 0x221620385b09107 0x1fe03d807f0fbd 0x1882443c4a90ae9 0x88412986a304a2) (w 0x222e03d83c49113 0x108a446c2cb0db5 0xfb4229488f86f6 0x224e1c283c49123)) (q (w 0x193a44ac0430781 0x12ac2b84897863a 0x226e20083769133 0x22761d68765083e) (w 0x1ef244fc37b0779 0xe5420f47bd80f6 0x9fe0dc827e9143 0xd0a451c40306ed))) (q (q (w 0xe1c21248a5842a 0x22a61ca8376914f 0x11bc33483ef0f79 0x19a43de83c49157) (w 0x1b4c212846f07de 0xfec1bb48ad8f3e 0x16141538552915f 0x22bc44e48b18afa)) (q (w 0x22be1bd8451075a 0x22bc1e088ab08a5 0x11bc33483870f42 0x1e7c45686d30d06) (w 0x205403b87b89157 0x1b4c23786690d06 0x205409184531156 0x1a0c369846f0cd2)))) (q (q (q (w 0x70c24a46839156 0x205625585048f73 0x15f42c081e50989 0x1a0e341879e9157) (w 0x2062316c62d001d 0x1ee2141c283050a 0xa162e285c30956 0xdda0d7c1af001d)) (q (w 0x954119479f873a 0x22b629a859e8f73 0xaea457c4030b55 0x22b429848b38386) (w 0x22de0e1863a916b 0x22e62e685db0db9 0xf1245dc3cd08f9 0xfb420f48bd80ee))) (q (q (w 0x1d463998750917f 0x113c460c4070a59 0xc541af48c387ce 0x231e2d9835c918b) (w 0x16fc2d9842b08f1 0x15f40f285809193 0x228645084249197 0x1a5c466c0610c29)) (q (w 0x23462df814e919f 0x234e4488107029d 0x53a405c55d1015 0x122246ac471019a) (w 0xc5c17a449f893e 0x23662e685c691af 0x236e1ce83930949 0x16aa46ec4870a59))))))) (q (q (q (q (q (q (w 0x173c3fd48df8436 0x23862ea835c8ff7 0x1462471c2730a29 0x4340a748e58962) (w 0x12ac219857491cf 0x23ae1c2842491d3 0x171a476c1e30069 0x23be38e86a10ab2)) (q (w 0x104a478c4e10999 0x5cc46a48f381ae 0x23de06b814e91eb 0x11e247cc4b50945) (w 0x5b432448fb88aa 0x23fe22d847891fb 0x2406324866302da 0x3ea481c58b0b8d))) (q (q (w 0x23f40a74905804e 0x23e2483c107023e 0x24260dd84ef0392 0x1a6a39ac7350d45) (w 0xf1c23d490b8f0a 0x243e285857c921b 0xa42488c17708f9 0xc7417a49138402)) (q (w 0x4a434c858b122b 0x41c14080b1001e 0x14c433d87890c92 0x112c22e84070d52) (w 0xd44331478988a6 0x1cd639a86a0922f 0x107a48cc5670d2d 0xef248dc41b0042)))) (q (q (q (w 0x11d248ec3c1003a 0x248648e891f878e 0x229c1c380190789 0xc1c48186989247) (w 0x2482492c5650d52 0x1a82490c69f08da 0x2472492c46d124a 0x1fc4492871d121e)) (q (w 0x246c298869d1242 0x117420084070d3e 0x1e24229844b08aa 0xc2e18582028f13) (w 0x14b4490c4070895 0x1a7a3c4c789090e 0x249e35189258bae 0x136c35485cd0d3d))) (q (q (w 0x171a3c4c789124e 0x1cc33149278b96 0x24741c649298c26 0x5dc23d492b877a) (w 0x24be2b385c6925b 0x112a185c0470615 0x1e241bb89318766 0x24ce0bc86628f13)) (q (w 0x11ea49ac46d081d 0xfb4495493782da 0x1e241f38377075e 0x24ee3f884789273) (w 0x12e425181d90b09 0xddc27281ba927b 0x1a5a49fc3fd0a7a 0x1f1422849418ad2))))) (q (q (q (q (w 0x128c26a81c907e6 0x24fc1bb84b90766 0x121c3c4867b07fa 0xc2c22847c59272) (w 0xddc1d984e509aa 0x1f14297848707ce 0x19ec3c48939090e 0x1f161c484a68617)) (q (w 0x1cfe250873f094d 0x1a743ab87f11269 0xde43c483df07da 0x24e4243830b0e7e) (w 0x12c42be430b8d3e 0x13741f383768eaf 0x11f2185c7890616 0x14e42d547898312))) (q (q (w 0x5dc0c5890a926b 0x234c065862e9273 0x107c0b6843d0d2e 0x1e84423866310ee) (w 0x19ec49183c1112a 0x112c23183ad0c92 0x1e8634f837708a6 0x11e2423c0cb029d)) (q (w 0x24e430948d382da 0x198c06b8906927f 0x171c2c58699024a 0x159438e846d08a6) (w 0x1a7c34b86a10d3a 0x1e8635189250f42 0x1aa4483c7ab1269 0x15523d0c30b0f42)))) (q (q (q (w 0x2c410185310372 0x114c023800f024e 0xc2c33d892309a2 0x17e41b749258b22) (w 0x17e63d0892486df 0x14b429982a10aa9 0x112c1d6892a8f43 0x15ba2fcc3770bf2)) (q (w 0x15be25585590ba2 0x17e62fc886b0d51 0x24960b981891215 0x2516317894388f2) (w 0x25262138947887a 0x24a60bc818b1251 0xeb4101820d0a2d 0x114c2258309008e))) (q (q (w 0x11e24a5c4d10cf6 0x252c2fc494d884e 0x184a2fcc30b06ee 0x5e40bb869b04ee) (w 0x253e49c847a9297 0x25461e383d70c26 0x114a4a9c0d7056d 0x24842fc49558252)) (q (w 0x80c0dc82928bf3 0x114c18280470162 0x11742d5492189a2 0xc2c33d892092af) (w 0xbca2fcc5f90a62 0x5b40a7467b83d6 0xc0410782029243 0x256e1c2841a92b3)))))) (q (q (q (q (q (w 0x17e44aec4870999 0x12c428945f98616 0x2586162836092bf 0x7420e6c1a50399) (w 0x6a414b41d1834a 0x80e0d38202852f 0xa620e7c1a5039d 0x6a414a42998352)) (q (w 0xa4e0d48292852b 0x1fa3b8c1a90ee1 0x6a44ac407f80ee 0x7c60cf81f092b3) (w 0x7ca39bc5db0e6d 0x123425741f3833e 0x6860d08288895f 0x1212144c1a30905))) (q (q (w 0x11bc3b744838346 0x1dbe3ce87b6890b 0x1f9a3cdc79b0f6d 0x174c405479d81b6) (w 0x1d3e2eb874e8fcf 0x22ea3e4c6930f91 0x69c421480b8bae 0x104e23684129087)) (q (w 0x235a45dc5db08f1 0x11bc0a748d78b16 0x25962eb850292c7 0x23a2479c56911e5) (w 0x15a42e348e98ba6 0x2426003890892cf 0x22f0c5e10001 0x179c0d640018bc6)))) (q (q (q (w 0x179e2f481ac8bc7 0x163a0d6c5eb0359 0x18242c745e98c0e 0x17ae30285ee8b1f) (w 0x17822f3c6030bcd 0x17ec1b745e18bf6 0x62fa800086df 0x3a0d2c1a5001d)) (q (w 0x6ac00741b38366 0x69e0d3800e8357 0x3a0d4c1a9001d 0x198400741b18362) (w 0x17d6345800e8bdf 0x3a2fdc691001d 0x191c00746038d1a 0x181e349800e8c0b))) (q (q (w 0x6ea007c611001d 0x2c0dd4007800e 0x3600681ba8017 0x120a0ddc36d0511) (w 0x122c0dd428986da 0xa2624582888377 0x1cf2241c5cf0ebd 0x11c447b46098aba)) (q (w 0x191e27987628c23 0x23ca330c04709a1 0x1564474468b88e2 0xf0402287de8d1b) (w 0x2c00381a88d23 0x1cf61d985168d27 0x10423afc31706bd 0xfec4604763819e))))) (q (q (q (q (w 0x14bc1fe85329183 0x23ce0a8866291d3 0x1d5a47bc2d106b9 0x20f428b49698a76) (w 0x25b62ae85c692d7 0x2c00680070fbd 0x25c6063816292df 0x25ce258883b0a31)) (q (w 0x23824bac0d702a5 0x25ba4bbc5b1061e 0x140a4bcc2d505b6 0xff42d7450389ae) (w 0x25f610984ee92f7 0x2606266897f89aa 0x112a4c1c5350a41 0xde41e2498587c2))) (q (q (w 0x225448e87de930f 0x262e2c685c69313 0x25ba4c6c31711c1 0x16ac2d784e30546) (w 0x263e2a288cb0b02 0x171a4c8c0cd02a5 0x171a4c9c69d0ac2 0x41c22849958abe)) (q (w 0x26662a285aa932f 0x16c24cdc1070c21 0xaac2a8499d8556 0x268600e8424933f) (w 0x267e2d5899f0b61 0x107a4d1c1831175 0x11a41bb49a581be 0x1204293446988ce)))) (q (q (q (w 0x26a60f38102934f 0x267c457c401115d 0x26b60c4862e9357 0x1a944d7c5370b35) (w 0x12824d8c4d70616 0x148a4d9c3810966 0xe0425049b58902 0xe5c1c98512936f)) (q (w 0x145c1ce85149373 0x26f613b85189377 0x14524dfc4870f41 0xe04252483b9076) (w 0x270e2a0852e9383 0x242e0b681831215 0x27161bb83e70bf1 0x1f7a4e3c4dd0999))) (q (q (w 0x112c22883ef023a 0x272e1f6844a9393 0x17fa4e6c27706d5 0x5e41ae45ff8bca) (w 0x27460eb81cc939f 0x22424e9c20f0405 0x18044b549d5823a 0x1a6c420866302f2)) (q (w 0x1aa426d834906a2 0x21062c686990b12 0x15ba4ebc12908a1 0xdc4277456f8a6a) (w 0x257426a830b0426 0xa8414949d9890e 0x45c036816293b7 0xe5c25149dd81ba)))))))) (q (q (q (q (q (q (q (w 0xbfc2d849df894e 0x234e469866293c3 0x24024f1c2bd06b9 0x108a480c11f024a) (w 0x43449049e58716 0xe6c1d087769243 0x1504146852e93cf 0x27ae05d80b693d3)) (q (w 0x27b622880b307e9 0x135426681f909dd 0x27c6273899e93df 0x40c08280a50189) (w 0x27d6198896e93e7 0xdda4fbc45b08f5 0x22c24fcc46308be 0x192422f89f9096e))) (q (q (w 0x1e1434d818313f7 0x13541d9897c93fb 0x24344b9497d899a 0x179c2f881f0921b) (w 0x179e01181cc83e3 0x12822f8c4e70b55 0x5422f3c4a30bce 0xff44584973820e)) (q (w 0x179a4ffc4b10eae 0xf642894a01927a 0x12ec1bb4a0389ba 0x10e421a8376940b) (w 0x28260238202940f 0x282e26684d509ca 0x26da506c4b70941 0x10fc1bb49b7896e)))) (q (q (q (w 0x101c4584a0f8882 0x284e25887571423 0x1c6620083ad0e31 0x22c250ac3091411) (w 0x27ea50bc3730976 0x43417b49fb82da 0x286e0ee896e9433 0x16c24f6c9ed0895)) (q (w 0x135250ec4e30fe6 0x161250aca1d142a 0x46c2274a1f85ba 0x288e0ec81cc9443) (w 0x16ba512c33d0b61 0x1142513c547065a 0x13844f04a15942a 0xe7445849e18f2e))) (q (q (w 0x12c44584a2986e6 0x28b615585529457 0x28be27183410b61 0x12f428a81dd0b09) (w 0x151c4b74a3189b6 0x26b64d6869a9467 0x154a51ac20d04f1 0x25ba51bc4c5036e)) (q (w 0x1a8251cc33f0682 0x121c50049199232 0x28f60c488ba9477 0x1a6a51fc3171219) (w 0x25bc324833b0306 0xa4a520c2a31472 0x290e14d80b1060e 0x258a522c4611269))))) (q (q (q (q (w 0x24c45034a47818e 0xeb41bb4a4987da 0x14f414685309497 0x281c5248a44949b) (w 0x25e416b89ac948b 0x14404c49ad92de 0x245e0bc89169493 0x144c28c84df1435)) (q (w 0x293e27485ac9437 0x24d24fac2a313e9 0x1eac528c37709ce 0x121c4db4a5387ce) (w 0x12244e3871c94ab 0x109c503891f0f2a 0x264e4a4899294af 0x25f452cc37513d9))) (q (q (w 0x12c424d8a5b9302 0x27b252ec92b077a 0x297e38c844b07f2 0xdda530c46311f9) (w 0x29844f64a6389ba 0x1a6c21f878506ee 0x11e449289290c5e 0x109c1de83c1072a)) (q (w 0x16244c98a5714be 0x264e354869f0d4a 0x295e1de83951255 0x23ca52fc3f90895) (w 0x27b2479c05d00fe 0x2986220843f0f56 0x298431784271285 0x250e4c9869f1292)))) (q (q (q (w 0x16024a4c2130405 0x1d0421149938a92 0x15144554741870e 0x1ac3ef4a6186e6) (w 0x15141bb4a6580e2 0x29a627185ac94cf 0x198a4d6c9ad1482 0x29940b08613125a)) (q (w 0x24b61de83c5078e 0x256c1c283ef0846 0x27b2535c69d1483 0x112a536c7ab131e) (w 0x29c62038a6f87fa 0x29b452e857d1162 0x1d8a52ec3bd06fa 0x27ec4fe47638856))) (q (q (w 0x299424d83c493f7 0xfa43fb89810afa 0x27b44ff837507fa 0x288a4fdc9fb0896) (w 0x12dc1e285850036 0x11ea4fec37d11b6 0xf1c4fe8a6d13f6 0x250c535840d14ba)) (q (w 0xfa453249fb8d3e 0x27f61e089ed0896 0x80c1f7830908a5 0x1d041e080450fbe) (w 0xddc20389849447 0xebc3fa8a29121e 0x168c1ce857c930b 0x261450a87ab14bb)))))) (q (q (q (q (q (w 0x133426a82131446 0x168c45849858d3a 0xdcc1cb89ed0afa 0x1224266892b077a) (w 0x29ae538890e9447 0xebc51487f506ee 0x285452e8a6c9453 0x13541098a231452)) (q (w 0xdda511c489099a 0x288a4ccc7ab1332 0x27ec2448985081a 0x5c08049439286) (w 0x23ca4c2c38d0042 0x27e422848f3820e 0x2516399894493f7 0x267a3a3c7470779))) (q (q (w 0xf02511c37709c2 0x297626a8a29808a 0x109c39a891f0f29 0x29b635386a50a6e) (w 0x12241bd89b10999 0x1a942c48795077a 0x12ac28184cc9363 0x290435084890e3a)) (q (w 0x1a9c53689b1078e 0xfe451145038d46 0x26c61cd87190896 0x12241bd87ab1429) (w 0x24b2536c795077a 0xdec3b2841b015e 0x29042448a150f56 0x140c3548a6d1362)))) (q (q (q (w 0x24b62008a5e8a07 0x27f43c289f911f9 0x24e449486130d36 0xef41e0837d08f2) (w 0x14dc39a88fd923e 0x1fc447e47358d4a 0x234a4d8c69f1286 0xf341e0861300e6)) (q (w 0x11944b28649078e 0x12ac2668a1509ae 0x26c435084890e3a 0x140c3f887350d52) (w 0x250c353869f0d46 0x24b4399872e8a07 0x1a7c3ca8a41079e 0x1aa42c489ae8d43))) (q (q (w 0x122426684d709b6 0x1a944a186a70d42 0x26bc35446a18a06 0x122426684d709b6) (w 0x1a843f8884111fa 0x250c353869f0a06 0xfbc47945038d4a 0x2622350c44b08a2)) (q (w 0x1cbe22584510166 0x2da39ac01b0399 0x14dc3d94841817e 0xcec19b896e8f67) (w 0x11d427c859a91a7 0xcf42d744f98a6e 0x16ba2cdc64908ca 0xdec2fc48f391a6))))) (q (q (q (q (w 0x1c7448c85c691fb 0x11d41e387951233 0xfac1bb49438d3e 0xe241be87df0bf2) (w 0x24ce499869a92cb 0x192405d8a650785 0x287c0b68105072e 0x11040b2878505ba)) (q (w 0x25042e349898062 0x276438e89430d3a 0x262431749438a06 0x2494448869b1256) (w 0x162c34c8901122e 0xf3430989d91286 0x1a7c23c8475078e 0x1a9c35486a30a06))) (q (q (w 0x160446589ac922f 0x15a41ef87469287 0x10f4220869d0bf2 0xf1c31786971286) (w 0x14e423c8475124a 0xd241a889328e8f 0x5b42cd83549267 0x1d1c48b459b829a)) (q (w 0x1d1e281869f0d4e 0x299248bc9d90a05 0x114c1e0861307e6 0x11d448083c7079a) (w 0x1a8c477858b0d32 0x140c34f86a9122e 0xe741de47478e8e 0x27141be873111df)))) (q (q (q (w 0x2882480c48711e2 0x198c0b6864908ca 0xf04532807307e6 0x11d41e383cd0c26) (w 0x1a7c3a386a308f2 0x29941e047478a06 0x23f647e841a922f 0x3f248bc3d5122d)) (q (w 0xf444e2494381b2 0x262653289170782 0x26b61f9812708a5 0x262430983cd129d) (w 0x24642c58699135a 0x140c35489d90d46 0xe5c47749198d3e 0x15f448088ab11df))) (q (q (w 0x109c28189190a72 0xdda480c6a70e8e 0x245c532894f8e56 0x1c4c43c89ca935f) (w 0x24042b587f11232 0x140c34f8747084e 0x21e61e787948e8f 0xef2480c4790d3d)) (q (w 0x17e248cc5f9082a 0xdf41bb89b187f2 0x140c2438731138e 0x24aa4fec7470962) (w 0x18bc309844107ae 0x251c23c89251272 0x21161e78844928f 0x1d1c34f89fd128d))))))) (q (q (q (q (q (q (w 0xf3c3a08690928f 0xf8c185837709a2 0x227a185c8fd07e2 0x24e423c469187a6) (w 0xf8c1f889af0c26 0x251c281869f11fa 0x26be2588a3a8e83 0x286a4fec3711255)) (q (w 0x286e2be85850a7a 0x27f450d84bb1389 0x290648f8a3b935e 0x2902536c3e70a59) (w 0x140c34f89470e82 0x12ec18547418e8e 0x23f41f188451436 0x109c51d86a7084e))) (q (q (w 0x1a7c3a089510d4e 0x1d063a386a70a06 0x136c4f388af06ed 0x23f60ee8518915f) (w 0x251e28b82150b59 0x25463ef801b094d 0x251428183711231 0x1a7c48f84270d3e)) (q (w 0xdd42214919884e 0x109c480494586e2 0x26c64d884429203 0x24a434d89bd127d) (w 0x26c41ca83a10786 0x1d1c281869f1202 0x247c48c87410ad6 0xc2a480c69f084e)))) (q (q (q (w 0x25441e1430b8d22 0x29741bb896507d6 0x24ac2fc8487138e 0xfae2b587f1123e) (w 0x238a2fcc29d0525 0x15ac49d4919896a 0x2f44a1491f8616 0x252c13a896f0cc6)) (q (w 0xe5c4dc876b09be 0xf4c1b98917077a 0x2494317803102ca 0xfac48f89390c26) (w 0x140c34f89010616 0x26ea05ec7410e8e 0x1804397430b89b6 0xfae34f80bd08aa))) (q (q (w 0x27942448a0b1301 0x47c1c383c50032 0x109c281c4511392 0x116c324845507d6) (w 0x198e34f80bd0d52 0x29943a0c3890789 0x2cc08e87f70fbe 0x296c22889ed0912)) (q (w 0x198c3a3c72f0896 0x2f422d864908aa 0x80a331c6a90d3e 0x122426684d509be) (w 0x24b41f587f10eae 0x47c08e83e114e2 0xf3c1e9845106ee 0x192422a872f0896))))) (q (q (q (q (w 0x198c34f80bd08b6 0x45c22846638d52 0x240622a89ca8ed7 0x288248bc0bd0cc6) (w 0x26bc4ec491f87e6 0xf3c1e989c4924b 0x1a64481871d0e5e 0x25044928451023e)) (q (w 0x1a741f584270fe2 0x116c3248663122e 0x2f422a869f0d52 0x108c057895a8cc7) (w 0x75c2524699870a 0x2cc05588ea922f 0x24a61ba89f0924b 0x24ee25c82df0b09))) (q (q (w 0x2f422a86a10789 0x263c3f846a1870a 0x1a7c1f589ed084e 0x1a8433180bd08aa) (w 0x25061be8a0c8d43 0x122433184551429 0xdda350c0bd0d42 0x240405e4943875e)) (q (w 0x86c1a149018d42 0x28e416b82dd13ea 0x232c2c0862f0b5e 0x1fc42158539126a) (w 0x24041f5869d084e 0x115434f86630d42 0x115439743eb817a 0x24b42814663817a)))) (q (q (q (w 0xf441ea83770e8e 0x24e4309866307ae 0x116c32483eb08aa 0x140e34f80bd0d52) (w 0xfac49c89890c25 0x115422d8649123e 0x1a7c05e86a90a06 0x184e08981628a07)) (q (w 0xddc3c28a710b35 0x166c3b583548b37 0x24cc33183d107aa 0xfac05e84550a06) (w 0xfac48586490d3e 0xfac34f893f0d3e 0xfae19a8140817b 0x1222281c51d142d))) (q (q (w 0xdec20d459b86fa 0x115423b466387da 0x1a862a3858088ef 0x1cbe25e857711e5) (w 0x25bc46985470b5d 0x144c28c84e904e6 0xecc2d6472f8e5e 0x12f42bb837711a6)) (q (w 0x15fa3a3c4010742 0x144c2d184e912f2 0x176c34d872f0e8e 0x175c35185d30d4e) (w 0x299a397c5cd0d52 0x234c2d885af09ce 0x161a3a3c4bb097a 0x9cc4bc896f0a8e)))))) (q (q (q (q (q (w 0x1fc6289851909d2 0x145c2d6826d1465 0x25e42c048f391a6 0x1d1c47985a309d2) (w 0x1a6c39787f1097a 0x1a8c2e986a70bb6 0x1cbe2e686a90bae 0x1fc62d888e311a5)) (q (w 0x25e4479c4030afd 0x1fc427384e906ee 0x1a6c1cd87190e8e 0x1a8c2e986a70bb6) (w 0x1cbc2e686a90bae 0x16b420383768fe3 0x12f43a388d3075a 0x16b23a3c39d0a16))) (q (q (w 0x234c4b789018a8e 0x234e28a88e304da 0x234c27489790b09 0x1a6c39787f10e8e) (w 0x1a8c2e986a70bb6 0x1a7c2e686a90bae 0x1a8e38c857c8d37 0x168c2be46a78b56)) (q (w 0x1cbe2a085ae8d53 0x2f23a3c5410b59 0xecc28940bd8d36 0x257c52b469b86ee) (w 0x1612469c3b30fe3 0x100c2a9490b85b6 0x125249cc57f1267 0x784264493f8902)))) (q (q (q (w 0x121c39f494b8742 0x7c05781a48e7f 0x25961c3842292a3 0x1d6a47dc8fb08a1) (w 0x19fa4bcc759070a 0x202c35c49898226 0x26c629886ba931f 0x1af24dec45b1175)) (q (w 0x121c26a49c585a2 0x262608a89889393 0x26c629a85371361 0x2766215846d08f9) (w 0x1aaa4f3c25f06bd 0x94c1af49f18b16 0xb3418f835c93eb 0x91c12685e2941b))) (q (q (w 0x9361ec87d4848f 0x19fa3eac55f1315 0xef250ac00d0016 0x129250dc39b072a) (w 0x1c50a4a338476 0x100c1fc852c942b 0x28ee49683769473 0x1992520c05d02a1)) (q (w 0x1cdc3564a5b86a6 0x29d6128875e94e7 0x1aac35686bf0316 0xd441a688630d2e) (w 0x18541bb840306a6 0x16dc1eb83cf0d66 0x29de1de87191436 0x1ae427983530d2d))))) (q (q (q (q (w 0x244430a4a7794ee 0x121c51c491187ae 0x1a5c1a58a7294f3 0xf1c21386b909e6) (w 0xef453b86650d66 0x29dc33286b31222 0xf1c2e285b7084e 0x1e41e24911877a)) (q (w 0x29de14e85ae94e7 0x137426882370a2d 0x13d435c8697079e 0x144a53dc6b709e2) (w 0x271c1e784dd0936 0x29fe11f83c094fb 0x121c52c4a8189a2 0x1352541c3b3070a))) (q (q (w 0x1a5c5408a8314fe 0x29ec53e86b909e6 0x25744f64a7d9222 0xe1453e8719075e) (w 0x28ec488837514f6 0x147424f49119436 0x1144059844a893f 0xccc08c814494f7)) (q (w 0x29f62ed85c68233 0x2a0619c83351429 0x2a0e10a82170b61 0x25fa542c1db039d) (w 0xdda4bfc95d090e 0x14f42974a878742 0x85428b4a89851a 0x51410c80589517)))) (q (q (q (w 0x225433f4a8d8286 0xb6450a4a8f8156 0x16fc17a4a9185a6 0xa1c45a86f49527) (w 0x1eac37c831d1526 0x16fc2dc8a7b08aa 0x10941bd80b1020e 0x194c3db83ef0156)) (q (w 0x219c09386c50236 0xf3c42a8672916b 0x183c43b83770952 0x1f41f08765094a) (w 0x248c00c801b00e2 0xe141e280430d12 0x11bc3db89250f2a 0x13343b2894290ab))) (q (q (w 0x70c4334925877a 0xf3c33982550466 0x1f41bb860f10ee 0xf143b2805d00e2) (w 0x21543f085c5123a 0x11bc1c388a707c2 0x60432247e18f6e 0x1c643f0845090cf)) (q (w 0x1edc1c38423123a 0x2041e047e18cda 0x2a5644e844a9527 0x11c333831d109d) (w 0x1914427c6890252 0x27e4055891b0cf2 0x114c22a84010f56 0x2a542df85b90896))))))))) (q (q (q (q (q (q (q (q (w 0xf543db837707c2 0x2ac3444a9787a2 0x2a6e03583c09533 0x1c41df4a9d952e) (w 0x20d426843bf870e 0x10041bb83b3106b 0x199c322831d0896 0x2ac093811b083e)) (q (w 0x21ac33c8453020e 0x16fc1f783bd06f6 0x1a2254fc7b7152e 0x1edc1df8a9f153a) (w 0x1eac2274a97952e 0x2a7e0de8232953b 0xf1438c80430899 0x28442be444d877a))) (q (q (w 0x22c451b88aa9423 0x1e403e86889163 0x2a861e983bc946f 0x29723f0c0190fc1) (w 0x1a241bb8aa3875e 0x13343db838706f6 0x1fd43488376954b 0x84c55283bd075e)) (q (w 0xf8424484cd09aa 0x2a9e3db83ef07da 0x112c1de87190835 0x2a54055884e9553) (w 0x115449185bf0b72 0xdec4fc864508a6 0x213e22587b71552 0xc741bb89311069)))) (q (q (q (w 0x49c20f86670802 0x213c44a86890156 0x2aa41bd89f90c8a 0x112c4918453020e) (w 0x1edc2df8679154e 0xdec43548358922 0x114344484f9552 0x2a9449283c50032)) (q (w 0xfb41f0848909aa 0x213e3db884f07de 0x15f241ac491106a 0x73c12149319306) (w 0x260e1a181b5042a 0x256c22587190779 0x20d43388a95870a 0x1ee43394aab8f6e))) (q (q (w 0x1a4443b81bd0f73 0x1a241bb807911b6 0x21543f0805d0f2e 0x19b42e28795078a) (w 0x19c41c28a970c1e 0x2aac1f083ef106a 0x25442114aab8f6e 0xfbc34449518836)) (q (w 0xe141e28aa90fc2 0x1f863db88350ce2 0xf841d989f908d5 0x236c55484d108a2) (w 0x19b442a87951556 0xe141e287e1008a 0x2aae41a86710f6e 0xeb41bb86910f71))))) (q (q (q (q (w 0xf1402e879508a2 0x2a5c30785c5070a 0x1e443b866d10aa 0x1edc1c283c50fc2) (w 0x2aac0de88350ce2 0xf84226895a8f73 0x19c41c287e10f72 0x1eda226c7b7106a)) (q (w 0x2aa43db47b9952a 0x14c418e88ac8fc3 0x1a2409380b10d8a 0xeb44fc88950ca6) (w 0x21ac22586f908aa 0x11bc2df85b908a6 0x1f841bd8387089a 0x245436248358f6e))) (q (q (w 0x2ac14086890252 0x107c29881070ca6 0x29c444886f908be 0x16fc427844b125a) (w 0x20d41bb83870f72 0x11bc3db87e106f6 0x11c54c4835889a 0x24b426a8453083e)) (q (w 0x12243db87e1070e 0x1a223dcc7b9106a 0x112c1d68895116a 0x1ee41bb8453070e) (w 0x113423787e106f6 0x122449247b98f6e 0xf8420b83ed0922 0x105e3dc87b7082a)))) (q (q (q (w 0x1bc425284a90a11 0x6c0388715082e 0x10c1e3868900fa 0x17142dc83c5077a) (w 0x10541f7844d08de 0x105e22887b90f6e 0x1bcc1de86910ed1 0x11342378415082e)) (q (w 0x105e3db87b907c2 0x64344804308a1 0x1ee41f78423078a 0x2a9220bc4170f6e) (w 0xfbc20b83850912 0x1edc3dc83e107da 0x1a264278aa6882f 0x1da63db87b90f2a))) (q (q (w 0x17143448a9f11b5 0x1841e986f30e2a 0xddc1ea861d10ee 0x1ee41f08417075a) (w 0x113423787690f6e 0x113451b83c4889b 0x1da41d6837706f6 0x1ee41f783e1082e)) (q (w 0xb141ae44178f6e 0x1a2618a844d8b72 0x292a3b4c0ad0351 0x1ede229845107f6) (w 0x1ee629989db0a59 0x14ca3f0c8330d05 0xa84299483387da 0x14ca41ac3ed0a5a)))))) (q (q (q (q (q (w 0x213e1f688350526 0x105a42ac25f0ebd 0x76c0e6487786a6 0x58a456c4a1094e) (w 0x5ec34448b5822a 0x23160bf88c4922b 0x94437983d70c39 0x170c15c492584a6)) (q (w 0x28de03d874093b7 0x1edc09181210f26 0x48c4174a4b882e 0x1bc446d8a4a905f) (w 0x21dc34f81bd0386 0xfa41bb4a958d66 0x1144229837d0766 0x8c40f583bd09a2))) (q (q (w 0x1ec30e879904a2 0x105c2e2805d00e6 0x1a7c35981c30de2 0x2a541e08a9510ee) (w 0x20bc03d87f8952f 0x70c3788a95152e 0x1acc43b869f082e 0x105c48e882e952b)) (q (w 0x2a662dc835e952f 0x1bc445582850ded 0x292c4968a710902 0x21dc34f81eb09aa) (w 0xf541bb822f0de6 0x5fc30e83d707a2 0xc5454b89251532 0x49408b86c50ca6)))) (q (q (q (w 0x21dc34f84170b8a 0x1612142ca950d66 0x18e43db8441073a 0xd5c15e87b1058a) (w 0x25c2525c2850d66 0x292c11982b900ba 0x105c2e185c5124a 0x2a5435988770d3e)) (q (w 0x11942284925850a 0xc5437c865312e3 0xa142dc835b0906 0x283c23184509497) (w 0x231432980bb01fe 0x1ec0b0861d0f32 0xb1431c83c100e6 0x16e452582bd0f62))) (q (q (w 0xa143598357082e 0x1cc1e04285924a 0xa14128861d0f33 0x21dc34f8417124a) (w 0xa1620b83510d8a 0x249626a89490999 0x105c142834d0da5 0x25261d084a4850b)) (q (w 0x292e31b80e30c59 0x3a54ac385094d 0x1cc03b807f0ffa 0x105a03fc41700f6) (w 0xdec01a47fd82c2 0x181c21e84230206 0x62c03f82bd058e 0x6bc039800f050a))))) (q (q (q (q (w 0x105c03b807b0f36 0x2a5e1a686828f37 0x1ec03b867f0f36 0x1dc31687fd082e) (w 0xd823cdc41700f6 0x9442dc8a998f4e 0x16e43af4aa58d06 0xe6407e45b984a2)) (q (w 0x1bbc3cb87ab141e 0x114c0548aa50b72 0x3f22dcc68314f6 0x29ec1de839f0e32) (w 0xfa61f480a906ee 0xdc4552c7b70779 0x18dc2dc83e9154f 0x186c3dd818b08a6))) (q (q (w 0xd44341886d0ede 0x11b43cd8121069a 0x1ff420b8073050a 0x1a0c425880887d3) (w 0xd343b7861b0d62 0xa14236812110da 0xfa4074841700e6 0x1a0c162807e8b73)) (q (w 0x1ec03b834d0cfe 0x16e40078187082e 0x1dc039807b07d2 0x31203fc285082e) (w 0x10f44d280ff07c2 0xb14163862d0c0e 0x60c42e43e9857a 0x1a0430281b307d2)))) (q (q (q (w 0xd4414288110cfe 0x1a0c0b18123022e 0xfa620b807f069a 0xf3c2dcc4c50afd) (w 0x31449581b7055a 0x40c07d843f141e 0xf141c4801706fe 0xd3415e87a71096)) (q (w 0x58c0918787022e 0x105c142846d0d62 0x12661bc8498818b 0x19440c180c510b9) (w 0x45c34183e90f76 0x105c0b1834d06a2 0x31603f828508da 0x105c1a886890f75))) (q (q (w 0x105c54b828502fa 0x105c1a6884a87d3 0x276a316c28508da 0x1a7446d86e70386) (w 0x514187844c8edf 0x27e41bb844f07fe 0x2a9c34181890ede 0x194408b834d0786)) (q (w 0x8431b862d07d2 0x1fc20b80dd003e 0xa142368877018e 0xf041c987b687d3) (w 0x1dbe091862d878a 0x1dbc3c383e90d61 0x1fc142846d082e 0xd343f043e9818a))))))) (q (q (q (q (q (q (w 0x17d433f81c30b86 0x1dbc0d281ab094e 0x1a244fc86048b87 0x1a0c340844f0312) (w 0x10641a6835102ba 0x292c06385c306f6 0x1dbc33f846d01be 0x3943b787df01ca)) (q (w 0x21dc20b80c507d2 0x1bba062c07f050a 0x1134328831708ca 0x18dc22781890d12) (w 0x2bc34187bb0d62 0xd341a880e301b2 0x1fc062812102c6 0x1fe142846d082e))) (q (q (w 0x178a062c3851159 0x94c4b042858bd6 0x11361d683dc87d3 0xdb61b6848b1031) (w 0xdda245c3850949 0x1d943db45c3911e 0xe841cb84228bd7 0x1a26090886c8d07)) (q (w 0x129a3b7c5a71459 0x25c23cdc01b003a 0xfec1fa47bb822e 0x1f860e186f08fbf) (w 0x1fc0ab81590c59 0xf9c54e407f882e 0x25ec54e415786ee 0x128a0acc37308ba)))) (q (q (q (w 0xa0417944178962 0x28040ec88f28ffb 0x20c2404c4a30bce 0xdf44a44831819e) (w 0x2176128835e9097 0xe3243bc7ef14c5 0xe541c64949872e 0x120e163848292f7)) (q (w 0x1a4a4edc4bb0a25 0xa6c18284cf09c6 0x298e2c088cb0ee2 0x14bc182c30509a9) (w 0x2a1c2bf4a978a72 0x298c54b8a878ee2 0x14e4297852d016a 0x134c180829294c7))) (q (q (w 0xc0627085ad053a 0x1a4c27183310b59 0x160446587710536 0x134c51c8a6289a7) (w 0x14bc29680b50602 0xc1454343018a72 0x28e4297852d016a 0x134e2e58902860b)) (q (w 0x297405a891d034d 0xc1426684d5075e 0x1aca182c52f0a5a 0x17641af47e18fc2) (w 0x298e19289f49473 0x15a42084a878b96 0x5dc30c4a9781ae 0x1d8a553c6d30cd2))))) (q (q (q (q (w 0x137c26747638ad2 0x1dc40fc84d49553 0x232c2c0829b0d26 0x14bc29680b5060a) (w 0x11c4be8450860b 0x2c00385fa9557 0x2c0038680955b 0x2c2f74aaf801a)) (q (w 0x1e42558c00d000e 0x2ace003800b001a 0x128a55ac487094d 0x22142a84ab7890e) (w 0x2ae601580fc910b 0x153a55dc4e3099d 0x154050454f910a 0x196c219862880ab))) (q (q (w 0x107c2bd8530910b 0x2afe26d8514957b 0x2b0631385370c45 0x16a561c5390b59) (w 0x2b1604c809f0762 0x1142563c1f51551 0x13cc2844ac9823a 0x2b360ee85149597)) (q (w 0x2b3e03580710bdd 0x2b4627a82531029 0x128c25083930fd1 0x9d45584ad3897e) (w 0xc407e4ad584de 0x11f256cc19915af 0xd822dfc5bf0b66 0x23a41bb4adb8bb6)))) (q (q (q (w 0x136c4ce886295bb 0x2b7e3d585b0933b 0x2a2a570c4b10a29 0xcb42d64a8b89d2) (w 0x12ec3d54ae38a8e 0x1a8a572ca270a32 0x1fc51e46a38a16 0x18ac51e866895cf)) (q (w 0x109c50782d5147b 0x151c03f857d0afe 0x2b94286866d08aa 0x289c57183b30d46) (w 0x168c56646a38a8e 0x289e25e88cb0b0a 0x115416d82df1479 0x28f6213866d00fe))) (q (q (w 0x144a566c5db08f9 0x1c6451e857f0b46 0x2b9a513c4bd144e 0x176c1ae4a3d8856) (w 0x19140c1883a95cb 0x136c2d8830f0666 0x20ee51384bd0bb6 0x19b441d83490cd1)) (q (w 0x15f2351c6a31562 0x216c322483b8a8e 0x176c0c485af08d2 0xb5c334862b0cda) (w 0x151c15e82a305aa 0x136c2d64ae98976 0x20ec574858095d7 0x199c5188ab10a8e)))))) (q (q (q (q (q (w 0x15dc43146a38d46 0x20ee35184bb0f56 0x11542138ae70cd9 0xb5c31582d50cd2) (w 0x2ac2518c5470afe 0x20ec3518a31144e 0x19b40c58acc944f 0x19a41e3842700fe)) (q (w 0x1ddc56a82730c1e 0x1e262ed87889463 0x1e2433482db0afd 0x18ac03f866d0a8a) (w 0x14542738a0f06ee 0xe6c1e384271462 0x20ec3518ab10eee 0x16bc151857e8d47))) (q (q (w 0x20ec51386a30a8e 0xf6e1ed83768d47 0x1e261d083950e61 0x71c14980091249) (w 0x14cc29e89131562 0x17ba41dc4870a5a 0x103a513c0b51556 0x19942b4840f80fe)) (q (w 0x1354213883b07be 0x2574272866b090e 0x14ba518ca7906ee 0x128a513c52d144e) (w 0x138451385771462 0x29e41bb89c712ba 0xe241c28379090e 0x24f45584a2786fa)))) (q (q (q (w 0x2a8a518c4870a7a 0x25fa551c95d090e 0x2d42f78aa30602 0x289c518852f0eae) (w 0x2572513c389090e 0x121c26a8a270426 0x28c625c84a2944f 0x2574272883b1562)) (q (w 0x14ec29e837709aa 0xe242438a270a5a 0x29742f7483b86fa 0xebc27087a107e6) (w 0x289e243837512ba 0xddc46083e70895 0xe241be883b144e 0x121c180483b890e))) (q (q (w 0x244e48984d4944f 0x137452ec4b306ed 0x13241b8897e9547 0x22b2555c5411546) (w 0x20ec243800303fe 0x2d40e585ee959b 0x2a24296852f0406 0x72c1014ae78a7a)) (q (w 0x14bc05a828d0bde 0x150c555452d8a5a 0x84c5588ae70a5a 0x1cc424384a703b6) (w 0x13544ae8acd1076 0x162c33c452d890e 0x174c388483b8cce 0x1b4a3e8c7d10df2))))) (q (q (q (q (w 0x13223c5c8b90f16 0x10b431c48b9873a 0x10ac37b442d8852 0x18da555c42d0c82) (w 0x1672566c6e30866 0x2b343764ae789ae 0x10ac37a4ae99556 0xcd4558442b8c7e)) (q (w 0xedc02c4aed8672 0x5140a585b1007e 0x9cc1368ab095df 0x2bce296867495e3) (w 0x100c43b4af58ce2 0x211a43bc5850afe 0xe5c2c2484782ce 0xe6401a4af78836))) (q (q (w 0x183c0c5866c95f3 0x24c1e0475d8eba 0x643d14afb810a 0x110c1d180fb0136) (w 0x2a3c41083c095fb 0x100457e8719077e 0x2bec0a0814b0e32 0x2a3a410c34d06d6)) (q (w 0x3fc0828013012a 0x20842318a0e951f 0x2bec0a0814b151e 0x27e40a5482186d6) (w 0x9c40298a150182 0x2a3e1b2836904d6 0x5dc23b89730289 0xede1db87f088ef)))) (q (q (q (w 0x1ae41db88d30295 0x10f42138477079a 0xede359807f141e 0x11de139826d1429) (w 0x5dc1db80c1131e 0xda454788cf0c2a 0xd3433283650696 0x1fc5078441084e)) (q (w 0x1741e043b78d66 0x234e27085b08fe3 0x25ce0b6810d02a1 0xedc325898f8fe2) (w 0xd34332807f0d66 0x5421dbc3490d56 0xd34332810d02ce 0x1fc431883490d56))) (q (q (w 0x265c0a84afd876e 0x192c359817313f2 0x19941b887f115fa 0x2bf61db8631069a) (w 0x5cc50389910d61 0xedc3188afd0d66 0xede3f8834d0cca 0x5424c8c05d0789)) (q (w 0x2a3c083861502ee 0x11144b9864b028e 0xd941b483750762 0xd24355834d0cca) (w 0x25ce359839b0e32 0x18c4066817302a5 0x1ac43598973141e 0xd34332807f076e)))))))) (q (q (q (q (q (q (q (w 0x258c086864a92e7 0x101406681730296 0xf4450783770c62 0x1acc4b988cf0126) (w 0xd2c1b283690d62 0xe6c38c83490d56 0xd34332807f076e 0x1afc2e6847c92e7)) (q (w 0xebc35981730b62 0x25cc21e8a070c62 0x1fc1db83c70e32 0xd343328365084e) (w 0x25ce2eb8aca876f 0x1ae434b83c70d66 0x12a41a582450a22 0x2a3e1b383b70b0a))) (q (q (w 0x2bf630a83cd1595 0x9142a48a1504d6 0x2bf257fc5d70d2e 0x1ae42eb8697048a) (w 0x14f43ea86ba9603 0x13cc1a486ab142a 0x1ae42eb834b0d2e 0x9ac5804b038d6e)) (q (w 0xddc25b8b031603 0x16041a586b915fe 0xd9c2c281e10952 0x2bfe1db86b300fe) (w 0x12ec581c54906ed 0x16142c08aff08ee 0x265257fc367076e 0x1aec27a85cd0b16)))) (q (q (q (w 0x151c29e86b70d7e 0x265634b84770962 0x43432589f90289 0xd943f88151020e) (w 0x1fc1568aff06e2 0xedc2c08369151e 0x19941a486ab06ce 0x20843184a8f869a)) (q (w 0x2a3c0b681730c96 0xd940dc82ad04fa 0x1fc359899503c2 0xedc2c0858506d2) (w 0x19941a486ab06ce 0x2852547c34b069a 0x26545478aff9602 0x12a40f0807f0d66))) (q (q (w 0xd9c1db85810b0a 0xede1a486ab0696 0x2bf24cac47715fd 0x1ae4122899504e2) (w 0x262a4cac69708ee 0x135c3e386bb0aae 0xf34118850703d6 0x1a5c27988cf0c2a)) (q (w 0x9c450a42318ba2 0x12ac35b498b84d6 0x174412289950462 0x1acc4c584770d72) (w 0xedc35e83490d56 0x8c61a5834d0cca 0x1aca23bc3af09a1 0x1d642e3499582ee))))) (q (q (q (q (w 0x4c01a4a8f8b16 0x41407f809515fb 0x2bfe08682f4812b 0x11fa580c58b063a) (w 0x254318447f82e6 0x11541b9840908fe 0x41204ac719078e 0x1d943584b058182)) (q (w 0x18c2583c0c7019a 0x11ac1cf8b0508fe 0x1af41b3809506ee 0x199403f8231036e) (w 0x1acc22a8369069a 0x1c641e383b70fb2 0x11943254095875a 0x18c2584c10d08ff))) (q (q (w 0xe7c0638b070206 0x18c4582864a960f 0x2c1c0a7817302da 0x192a583c07f073e) (w 0x2c245838469126e 0xd9c1e38719012a 0x1fc11883490d56 0x11541b4834d0cca)) (q (w 0x2561db87d90d66 0x1fc3f8c7f102a1 0x24de04a834d0cca 0x2e41408535055d) (w 0xc7409682f50b3e 0x227c3d640b98b16 0x1acc22a807f08f2 0x27e404a83b70fb2)))) (q (q (q (w 0x1aac49b810d0c96 0x2561a686650692 0x18c432580c11041 0x5dc0b9816d0c2a) (w 0xd941b386b3012a 0xd34332807f0462 0x2bec57e409586d2 0x304582814b01fe)) (q (w 0x2474549412d836e 0x208644a834d0696 0x18c408381730fe1 0xd34332807f0d66) (w 0xd9403f8231025a 0x11441b4809506ce 0x304223412d812a 0x2bec4104405880a))) (q (q (w 0x4b420281450296 0x25403f823106ca 0x2e2096c3b706d2 0x16bc35f80b988b6) (w 0x8c41b28367055a 0x4341db87d900fe 0x19940b683490d56 0x101604a86b3069a)) (q (w 0x2e60b6810d0171 0x16bc2a0854b1445 0x4b432580b90d7e 0xd24355836506ce) (w 0xd34332807f0462 0xedc04a87d90d66 0x1fc4c786b28173 0xd24355834d0cca)))))) (q (q (q (q (q (w 0xdec47a86b0825b 0x2bec02c47f18786 0x192c0a2814b007e 0x8c40dc8365025a) (w 0xdc41b4809500fe 0x29043f8412d8172 0x30431881730172 0x1fc11884050c96)) (q (w 0xd3433286b3025a 0xdda05cc095132e 0x1fd41d785af0a96 0x121c2f3412d8372) (w 0x10164ca866486d3 0x6f43ad89790949 0x112a3f8c2330b8e 0x1aec29b852107be))) (q (q (w 0x1adc2f38481090e 0x162c3f885c109ea 0x143c3ec85b10d7e 0xd94122827d0a22) (w 0xd24355834b0d2e 0x6e40db83b70d7a 0x2e404a807f0462 0x25e439f86ba8a43)) (q (w 0x162c2e385570eb6 0x1f6427985b10d7e 0x9dc1ea86b9025a 0xd2c34b83650a42) (w 0xedc35e83490d56 0x2e404a807f0462 0x1d6c44987588a43 0x16c435f858b0b8e)))) (q (q (q (w 0x1ae409687d909e6 0x174467827707aa 0x8c404a80b90a42 0x199435583b700fe) (w 0xd341a483650d2e 0xebc45140958696 0xe6c38c8adf0b5e 0xc540c1835e8173)) (q (w 0x283c16b8b048463 0xa8c0ae8140876f 0x14860608b0501fa 0x1cfe06c80dd0cfd) (w 0x131c1d083a50209 0x1dbe203876e898f 0x2a9a3f8c07514c9 0x10b4566475d8eba))) (q (q (w 0x20860398ace885b 0x1d7a44fc53f12ad 0x34349475f8b9e 0x228e1e989da8d27) (w 0x2a5a3d9c5c90f65 0x1fc05e48cf88e2 0x17262e48a0c817b 0x29f2238c47112e9)) (q (w 0x68c1b648f588de 0xdb62e88ad08347 0x215249bc43915ed 0x60c4de48558bb2) (w 0x6360c6852092af 0x23da290c5cf0b3d 0x174c23e48f78ba6 0x13e62e284f892eb))))) (q (q (q (q (w 0x24c24bcc5d512d5 0x11b43b149318ac6 0x1d8e2e78a7488db 0x27da1f4c5d907d1) (w 0x62447b498f8b9a 0x26562e7890291ef 0x1d324dec46113c1 0x16dc27c49e18bb2)) (q (w 0x27de2ed8a3e89f3 0x1972486c5db1219 0x14ba506c6f902da 0x2682511c8e90aaa) (w 0x1409549a18032 0xc942904a3f8006 0x8c24e8a849483 0x127618e87b28047))) (q (q (w 0x1322532c4a90929 0x12ba53ac4a313be 0xaac2bf44af8bfe 0x2a1603e88268bff) (w 0x2a4e38084ab0e19 0x1c005800d0c0d 0x2a9e00185de952f 0x2b3637585370ddd)) (q (w 0x293a567c719089d 0x2ab2568c4e90a9e 0x34303878f0a6e 0x6aa57bc0070016) (w 0x2bee003800b001a 0x154a583c00d0349 0x14dc35e43fd87fa 0x22c620388b08aa7)))) (q (q (q (w 0x246a584c07d0e81 0x4240004b0b87da 0x47c22840018216 0x2c3602185ee8217) (w 0x226a587c54f0b59 0x2c4620f8425072a 0x2c4e2a284010b01 0xe761ce839b0b09)) (q (w 0x183a586c0191619 0x1ecc33b4b1584aa 0x2c662788670962f 0x161258dc58915e5) (w 0xb6c25c857f1266 0x280440488a8963b 0x11c44848098962 0x2c8629b8a40963f))) (q (q (w 0x292e20680e51495 0x69a46fc8df0b5d 0x1452591c00d000e 0x1462592c57f0b4a) (w 0x12f4593c5850172 0x139c56f4b2984e6 0xdda595c54506ee 0x16b42d784e71626)) (q (w 0x2c4e59384bb1656 0x2c4c2d6850d0afd 0x2cae25885e6964f 0x2c00381a710ad) (w 0x151c596cafb001a 0x2c4c1368b29164e 0x25be1a5896e9627 0x2c4c19b833b1659))))))) (q (q (q (q (q (q (w 0x2ca60308232964f 0x1ffa597c5390afd 0xf641bb47ff8b1a 0x9cc25e8b249663) (w 0x16b2589cb13164e 0xd9c28a4b258af2 0x159c0e18860964f 0x1f0c5568349155e)) (q (w 0x285415e81a90bea 0x2c4c16a82db15f6 0x2c4c16d82d5000e 0x2c4c16a82db0016) (w 0x2c4c16d82d5001a 0xb6c57d82211656 0xb544b78b1305aa 0x293a4b7cb1305b6))) (q (q (w 0x9b458985150af2 0x25be26d896f0676 0x18da589c5670e01 0x125a599c0d70196) (w 0x171a24bc1c30ace 0x1c3c94b358ba6 0x16259bc00b001a 0xfe0a58145007e)) (q (w 0x2ccc31880cd0d61 0x5bc0b9861c819b 0x2cce005800e82df 0x2c00680070be9) (w 0x2ab60068aac9673 0x146259dc07f0b8d 0x35c15c4b3d87ae 0x2aee0fc8aba967f)))) (q (q (q (w 0xa262fe82890929 0x1256162817106b9 0x1f5a5a0c4b91215 0x171a5a1c78b0a8e) (w 0x271c52e4b4589ea 0x1840a94a5d8bce 0x137445483bc968f 0x12c442285850a26)) (q (w 0x1dda454c2a70a92 0xef25a4c54d108a 0xddc4e38b4b8936 0x21145a484db1102) (w 0x121c52e4b4d8a9a 0xd2c0db88a9169a 0x2d3e23285ae94bb 0x1baa5a8c6ef0ca2))) (q (q (w 0x1b5a5a9c5630ad2 0x9ea38bc8890e2e 0x24149427b83ba 0x2724acc9591113) (w 0x19aa10ec21d042e 0x2b342b84b5580c2 0x8cc01c81f296af 0x72c3e241f3845e)) (q (w 0xb2416085e48f8b 0x2d6602581408583 0x203a5adc30f06b5 0x1bbc2c586eb159a) (w 0x2d7e03a83c096bb 0x2d861e383cd0c36 0x1b9a5b1ca7b0355 0x2d962b38b53090e))))) (q (q (q (q (w 0x13623fcc0710ff1 0x247c32843ab8756 0x179a26cc45508b6 0x121c47c4b6783ae) (w 0x23e60de81c30dce 0x1b9a5b4c1110bb9 0x162c5b284870e76 0x1d7a5b5c46f0b9e)) (q (w 0x13c42694b6d848a 0x2dc6258857e96df 0x6dc3f58b6f0dd1 0x180428b4b6f8dce) (w 0x160421383a1098a 0x11bc0bc8b6f0afe 0x18060db86d10b9e 0x1b4418b858b05e5))) (q (q (w 0x20b641686ea96df 0x1dd415e82370c01 0x2d9424384cb0da2 0x11f2300c6b10a5e) (w 0x12f421386e916c2 0xaf43d3857f0b02 0x173c30086870eea 0x1b440bc846f03ea)) (q (w 0x1bb43d388e08c03 0x1b440bc831716c3 0x121c0e38a3096e7 0xc5c2e7835c9463) (w 0x13345b586e896eb 0xf041bb83af108a 0x2dcc29d823f0e36 0x20b436886b10c02)))) (q (q (q (w 0x1b4418b858b0d62 0x125431b460183d6 0x18043714b6b8d62 0x1b8a300c6c30cd6) (w 0x273c37147758eea 0x1b4418b85cf0f4e 0x13742684b738cd6 0x161429d8a0496ef)) (q (w 0x18dc5bb8a0f0b02 0x1ba43ba82bd058a 0x1a1a3bac6e709e2 0x162c59d4b7989be) (w 0x1dd45bec5cf16f7 0x20a418247758cd6 0x1dd43e3848709ae 0x173c2c586b116e6))) (q (q (w 0x2b9a3bac6d1062e 0x2d9418284cf0a6a 0x162c35887750eb2 0x1dd636883170b9e) (w 0x1354240887d08a5 0xc5c2c582f5020e 0x41c1ef84529053 0x1b4243ec2f50a4a)) (q (w 0x1bac1438b531052 0x1dd63ba88298d62 0x1dd2573c1790dc5 0x2dd2300c6c30c02) (w 0xd4c3004775858e 0x1b9c2b389028c03 0x1216242863696e7 0x19425bfc58b05e9)))))) (q (q (q (q (q (w 0xb542c04b8195fe 0xd2c3004b838a7a 0x914573835e8c03 0x1b0c36883170b9e) (w 0x4c42254b858cd6 0x7ac26a852b08a6 0x114a098c28116de 0xa4c05a8b878236)) (q (w 0x2e0409886c29713 0x1b4418b82810b16 0x6f430441318d86 0x1e1c54280fe9717) (w 0x27e408e87ef07a6 0x1354295844b08a6 0xa7c14d8b6f03d6 0x173c18b8b6b051e))) (q (q (w 0x1b0c5c482810da2 0x4c630081310c02 0x257426a83af14fd 0x13c4373848712fe) (w 0x4c62c881310dd2 0x3fc582801301cd 0xa3e147829f0536 0x2e043358b850261)) (q (w 0x19ac36883170b16 0x4c636186010502 0x162c098867b1051 0x1b4418b86010502) (w 0x34c2ee41318d86 0x34c02f81528a57 0x95c15f85e30bba 0x173c3af89cf04b6)))) (q (q (q (w 0x235c0878111062e 0x64c03f86e30c36 0x1ac434286e50dbe 0x59436186010502) (w 0x95e0f5824280bf 0x96e18b85cf16d5 0x162c12d805f1701 0x1b4418b86010502)) (q (w 0x1b0a02fc6c30cd6 0x265436845dd96da 0x283c147467b88de 0x146426c83af0526) (w 0x1b0c25889f715c2 0x1b0a26cc66b08de 0xc44fc482990aa 0x29c48f80fd10ab))) (q (q (w 0x29e1478293015a 0x51c0a182a90525 0x283c4fc8053123e 0x20a430d80a70882) (w 0x235a053c6010eb2 0x180414086c3020e 0x29c26c86e89053 0x1d642b386e71052)) (q (w 0x177430086b10cf6 0x19ac09886c300be 0xa042c58b810da2 0x19ac36883170c02) (w 0x1b4457386e30d86 0x1b44361825b0cd6 0x2d4c5be405f8cd6 0x1b44358813100be))))) (q (q (q (w 0x17e1a583530d86 0x29e19f83410d0d 0x20da098c4b5157d 0x277a12dc6d10bb2) (w 0x226437381c7090e 0x214a26cc4e106ee 0x2cbc37685dd8baa 0x150412285ab0a1a)) (q (w 0x19ee51c86e88c03 0x20a637185db06bd 0x1e9c4e74899862a 0x26ec3d548d78a72) (w 0x176c46b85ae93ef 0x20da46bc6d10dc6 0xeb428b4a398a72 0x160450784db10c6))) (q (q (w 0xd7415e87a70a72 0x14e43f386ec94ff 0x1b8c31b86b10a6a 0x211e48a8846950b) (w 0x1b9c2788abf0dd1 0x95a0e3c1c703b6 0x16f40a882f700ba 0x234c1bb41db8b8a)) (w 0xc3c57286e284af 0x138450742f78da2 0x1e9c29c8581126a 0xbde23282f7057a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123615100178952994481725446),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(17,15637995687),(31,544755279439118145865691332752),(42,62871706577759590912499848),(47,963872586583744598),(63,95),(74,12953460790),(83,9335016375532414804054),(92,139102785249468),(94,1425454),(98,1040455773166354566),(102,117657944973335),(133,14765482141),(140,76472675500278829288685715),(150,72544293924475519219761333),(152,1139543212379472041),(158,121508719665298),(171,1139544310079357082),(172,139102516641946),(183,79167052046361),(198,65288672696703320975310984),(208,11289920815357093109778),(209,29922832695026112912244742),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(221,23757373539),(227,626462343903793938560296280150),(230,95668787273862),(231,126455112851590),(232,126455515504774),(237,3570137419430960839150820573569050),(248,247603725590029681966163705866),(249,90069032106221259437998118),(257,837765199746654346),(270,8744693534779314937998),(280,4722803367771587870749),(291,117269494144196338226946082),(294,1139543210634641553),(299,1139531666232508604),(301,74961296887323813153832992),(317,8855301948225745174700),(319,8855301946026721869968),(321,16616688732438838669006218255830958086),(322,11031603344631304355874),(324,123314787545764408914141222),(327,4929160388468537074267587022659737),(328,1094477525801844870),(329,102266662445202),(330,133053390684339),(331,133052988022930),(332,133053390676114),(352,123617129618052973334986786),(370,136351858401432),(379,5132051333267581062445872368500768),(384,139104933011682),(386,136905574211810),(389,139104395796656),(436,1094502268303425704),(438,4464621031976145002543),(439,14942313105852063088706),(462,136903225057464),(469,307042076661126502511570075692),(475,75263159357832243644145800),(479,118211459817607),(493,1085484072456257681),(500,4169256924873861890073),(501,58337349238422802915295372),(510,1135041812513841332),(514,86865042743313),(519,531473140380483654),(521,4353868498943659786262),(523,1121528813870399654),(526,7933045819780329840787),(533,1089954680358510679),(534,117657945710681),(550,1080985420631179408),(564,139103053611165),(566,436896998114123801),(568,391843406298734606),(571,14027432106),(575,139103052415004),(577,4612230989720387510320),(578,64683139596477515096645646),(580,16242229475),(581,127558852731046),(586,4722659249834464370713),(587,4058752127206894788655),(588,7342335626572483805222),(590,4612231017210392829981),(591,124807925784691),(599,2434149150677748454006948261855266),(611,614088687900872197106937569428),(617,4612217505313207337019),(620,189339275292342426460557630994173623360137623308517432),(636,2535603294400293739227754827317336),(641,9298280541962477576307),(656,4612235521359776063548),(661,963137299869344482792256454666),(662,133606166216734),(679,9150688575525389566132),(681,1116961434917298230),(695,1103448436743397464),(711,1837536825943408698),(717,133056142319815),(732,75264635363109004216041640),(735,553996086386753568),(737,972895731240763542),(740,563016478237302816),(750,544971292731113504),(751,126458199654534),(752,14942159955973048975366),(753,14315123789751604543522),(754,15089887040847405711394),(755,1044962122310992040),(756,1819522427433926714),(757,118211527000214),(758,120956615057555),(759,711649014735487006),(760,1139544862318362829),(761,3186995),(762,1035908187906162790),(763,4058747597217511890986),(764,103916332540050),(765,1089951383434608754),(767,1121523863249158325),(768,2821375062122227012618102880692467194562797600),(769,1080944184179867760),(770,702641815480746012),(771,1116972981198831736),(772,544971292731129894),(776,391843406298734618),(777,5903674262249538740366),(790,1261710),(803,508942495175229478),(816,15838961803),(817,133605160050889),(829,72543444770686604279152672),(831,80273610948662),(832,837749804301860922),(833,128107534688406),(835,963869287847886934),(836,14429708435),(837,396364600662482975),(838,4464621029226963206169),(840,16174997705),(841,98968060395688),(842,1135006073687965820),(844,127008090284179),(845,8892375600151817486536),(848,1139547609419415733),(849,9335174030106943537182),(851,9335174031760506552529),(852,9335174027911947329752),(905,133605160050886),(906,783705507583754289),(907,8855301942176215605295),(908,14832836817),(909,1646734),(910,131956831797359),(911,4058499894839557218321),(912,4722659247634904252433),(913,35667370426252419142180911),(914,1117019159009239136),(915,1117019161626460249),(916,6420237140058287759494),(917,13758505102),(918,13758750865),(919,1139544311153000629),(920,133606233923782),(921,119311441690777),(922,95668787273871),(923,436897547735801887),(924,8855148803293056737310),(925,4722915986902954598494),(926,1085489020191482032),(927,716156463526002742),(928,15503310983),(929,116562259968145),(930,14228791441),(931,1139544312226742453),(932,307042076661049923723839471650),(933,134706483790035),(934,4722875425365424463904),(935,4169401061505165893649),(936,968386083359498375),(937,126458199482487),(938,136354878636151),(939,1121530463808970968),(940,16644751479),(941,16644882551),(942,105563720646689),(943,562985691509030944),(944,1135043461982617785),(945,4611978784841914384401),(946,118211527385238),(947,36574359983911165934223398),(948,98416425255046),(949,14765252765),(950,3468235601431167705102),(951,134706416558269),(952,102266997989522),(953,4722929468561154310176),(954,4612230989720387510304),(955,139104396050640),(956,76472675527300427052957836),(957,1121523864993988761),(958,1139547611231568050),(959,16980517090),(960,851266649557827642),(961,1121530463808848073),(962,12952387614),(963,963850593868234838),(964,133606166700233),(965,16913006721),(966,86322065752122),(967,1134987379708313724),(968,864771402066083904),(969,80273610948704),(970,15503909072),(971,16980222106),(972,13959946385),(973,127008760782983),(974,118211795427475),(975,128107333427404),(976,9298276039463033012434),(977,963857192078991494),(978,117658348347422),(979,1117010368217661497),(980,138546787573847),(981,16980353224),(982,136353803870262),(983,1121530462063755417),(984,136352327532601),(985,563016481593065532),(986,1139547611231617208),(987,14027391130),(988,1094498968359354514),(989,16979845277),(990,864778549428609088),(991,136352327721024),(992,16643973216),(993,1139547611231699122),(994,127008761045127),(995,133606502359210),(996,9150301218122102784120),(997,118211460276366),(998,1139547611231748312),(999,9187528005075795230806),(1000,16913465473),(1001,16644964481),(1002,4722884457306845331515),(1003,16644571265),(1004,16644055094),(1005,1134992872366907451),(1006,8929061886975671803965),(1007,1089992620221554834),(1008,126450280030247),(1009,7563885732483294199948),(1010,136354877939814),(1011,544999333096251417),(1012,132505111175335),(1013,9150670557827942449320),(1014,8486340030308973068315),(1015,132505715417264),(1016,80274080784430),(1017,1548461),(1018,1135039063399211180),(1019,131955691233424),(1020,127007552839815),(1021,562985691307573277),(1022,806211407535628330),(1023,517946946456313882),(1024,6494024117452704669832),(1025,972895731307823254),(1026,136352328261805),(1027,7084382987553988771984),(1028,75264524642109966557700270),(1029,4169401061505165950993),(1030,118211661627592),(1031,36876591452328370553446455),(1032,14429569159),(1033,65289669010057027776749704),(1034,38690090848701209583083568),(1035,4353949547791886106646),(1036,2028404384168011861222355525255174),(1037,8596759265629327753272),(1038,837748149664858128),(1039,9298275992726473170974),(1040,80274080784414),(1041,977373487780929670),(1042,38689795687284131097870353),(1043,114359343890567),(1044,7895593808853796782112),(1045,37783433413511580656222258),(1046,599227661046866332254416068650),(1047,87421577379936),(1048,4464643538426188316697),(1049,133605831139506),(1050,133605831139509),(1051,614082944101024231350946201632),(1052,1135028616293875868),(1053,1135009371282956318),(1054,797207507151290400),(1055,1116976274834137143),(1056,64383048328715367900954771),(1057,774713154689261711),(1058,16174973137),(1059,19647221532253445698043929),(1060,4501523500381562552346),(1061,127008157278374),(1062,15167873163),(1063,1094498968694898834),(1064,15167774859),(1065,4722911454162376327200),(1066,995381839580504201),(1067,139104396001450),(1068,9039454100151123853362),(1069,4722659249284775673885),(1070,4722659249833927507985),(1071,38689795687284129957158959),(1072,4353949547791953354790),(1073,139104597450972),(1074,7084261359569871495198),(1075,5829873742162616893457),(1076,8744333213820420489264),(1077,16980263112),(1078,14429667475),(1079,14429937811),(1080,4058747597217511890958),(1081,4353683833214512390169),(1082,4353949547791953354774),(1083,9187564046525251649712),(1084,132506655056077),(1085,139104060407989),(1086,36876591452328368003309618),(1087,58336906516558436010918024),(1088,1085497268072218825),(1089,851250702679670816),(1090,9150287705671201398812),(1091,8596759265629327523896),(1092,102266662445195),(1093,13288857735),(1094,9150449786876590481433),(1095,118761685852310),(1096,16309215386),(1097,15503909006),(1098,13959913611),(1099,7084252354570109820987),(1100,64680704482129753483247645),(1101,121510599164104),(1102,995413729243439254),(1103,139104530301141),(1104,118211594494102),(1105,136905372827849),(1106,7084401006900703273116),(1107,118211594076295),(1108,1121531013564784821),(1109,9187577558973267247304),(1110,1040455772025503878),(1111,139104395927756),(1112,5111783788315420822729688700616904),(1113,4353895502396998934550),(1114,5903674262249538699403),(1115,8486186851289478258712),(1116,1117024664621293736),(1117,3579091739248066830368),(1118,13288857739),(1119,133605160050838),(1120,133605831188693),(1121,133605831123098),(1122,4722659249284238778385),(1123,553978492321464352),(1124,4538335941879778246681),(1125,136905573990569),(1126,648548036309671951),(1127,396364601467789343),(1128,553960348433203222),(1129,139102986543292),(1130,391830761847865369),(1131,5132051335081781462134896166666271),(1132,4612235522460495913054),(1133,127007620407462),(1134,134156727935186),(1135,139104597278893),(1136,544971293066723360),(1137,1085497268139204777),(1138,1121528813870252208),(1139,3468253615829677219862),(1140,133605831123122),(1141,127008023134358),(1142,900821639964467334),(1143,1908937),(1144,16980394189),(1145,1121523865128444088),(1146,4501537039220809932831),(1147,544988885588344857),(1148,601711704769294214176155492391),(1149,5682173688787468222496),(1150,1085495067505270953),(1151,38690238350587407785787421),(1152,1139547610761625781),(1153,4722929497701635309627),(1154,55616491349509745386070151),(1155,1139547611231781064),(1156,623993417178057513059625566343),(1157,1121523865061171369),(1158,5050916748227246663339448310661152),(1159,9187577559523492823249),(1160,14563532854),(1161,1094498966815793286),(1163,1044962120431968425),(1164,1085497268072095913),(1165,118761685926023),(1166,1704071),(1167,133605428011155),(1168,3579091721102299471894),(1169,14430126215),(1170,124257297612938),(1171,4612235522460697346142),(1172,9335169527061703000269),(1173,126458200195272),(1174,1777877),(1175,4722915982504236924983),(1176,616564265231199967617458257975),(1177,1135041812513890484),(1178,1139547611231781084),(1179,1121514518809747640),(1180,76171514204269013099806900),(1181,1121523315305160857),(1182,1121523315976634537),(1183,8375353294700285845542),(1184,136904701657289),(1185,130306356682952),(1186,136354006221005),(1187,9335151512113102061741),(1188,1049465171377447046),(1189,1117024664621359281),(1190,8006463442074871758880),(1191,116561655505038),(1192,972895730300936330),(1193,4353823445353052389407),(1194,14094393483),(1195,4612122919274195460125),(1196,6973707028360961835179),(1197,127008090284242),(1198,16309387495),(1199,1121528814205984976),(1200,4722659247085215547417),(1201,436866758121570326),(1202,118761685434503),(1203,4722915982503632887863),(1204,9187573055923462799573),(1205,72846488431803294284185632),(1206,4722915988552020639799),(1207,139104932995265),(1208,16979828890),(1209,4169432588351288246319),(1210,4464548966684519170080),(1211,76473265944686529046052896),(1212,72846488431799445993488416),(1213,1035947225669755014),(1214,138554573078749),(1215,1135040712868159692),(1216,138554573078732),(1217,38219199569457789008807764962986541190),(1218,569517707961641409315949715604),(1219,1163335),(1220,716158662817660982),(1221,869293696008462390),(1222,4612230989720387518496),(1223,4612122919273658318877),(1224,1622031),(1225,1121515068766748853),(1226,4612217503662865915963),(1227,1802267),(1228,1139547610761756872),(1229,698105774689484831),(1230,139104395952309),(1231,9335169527061367455956),(1232,118211594018951),(1233,3579091739248066830365),(1234,972895731106177177),(1235,8375371313497579864114),(1236,70427898814747242860322966),(1237,9335169527061367455961),(1238,16308986003),(1239,9187573055923462799534),(1240,7748434220419281494070),(1241,1085494518957662409),(1242,8375371313497647243314),(1243,1121523315976626377),(1244,132506990485703),(1245,132506990485680),(1246,16980222139),(1247,9298276039463368556754),(1248,1044962121573015718),(1249,1139544311555596466),(1250,1116928445541433369),(1251,16175087821),(1252,16309346474),(1253,16309256407),(1254,8892199941622528737425),(1255,4722803367771655045151),(1256,97318457368710),(1257,851282595832750218),(1258,133605092466827),(1259,14765482123),(1260,4722803379867624931353),(1261,1121528814205796553),(1262,5903674262249740050567),(1263,127008761258150),(1264,508942495779250208),(1265,833236304170287136),(1266,1040450275608019079),(1267,4722875425365692776465),(1268,1139544311555645621),(1269,63475173277808086433841299),(1270,133055672664276),(1271,1135039062660972731),(1272,102262970998838),(1273,534854176828936409132123234440),(1274,4722875425365692899360),(1275,1139543212715385008),(1276,14832697501),(1277,13423059098),(1278,126458200195277),(1279,76171514204273961841918163),(1280,9187523510829668040878),(1281,132506722082961),(1282,1121528814004502732),(1283,136903762043084),(1284,837765199746654363),(1285,1017926228211253403),(1286,1134992876326101023),(1287,136903761952921),(1288,9298280542513307295960),(1289,76171514204273961841959128),(1290,98967590600758),(1291,9298280542513911234761),(1292,4501275802401184669725),(1293,1777865),(1294,16980345005),(1295,1121523865061171353),(1296,120960373203091),(1297,9298276039463032750258),(1298,1139540462862344349),(1299,139104933011687),(1300,13960044683),(1301,76171514204273961841918164),(1302,1135041812513849533),(1303,139102986281117),(1304,1121529913381609641),(1305,1044962120431968431),(1306,7084346957107501006992),(1307,15503450247),(1308,42041805158754402848007193959885930528),(1309,14564294856),(1310,436899747228819481),(1311,837756402579759239),(1312,4612235521359776063517),(1313,12416606363),(1314,1139547611231625431),(1315,680096872194629658),(1316,53199119357155448965939336),(1317,7932816107608877383704),(1318,1121529911972421813),(1319,1139544862318100653),(1320,76473745663681218024734920),(1321,9335174031211086110920),(1322,1121529913381937353),(1323,126458401571024),(1324,133055672664269),(1325,11744493598),(1326,9039990090635698249909),(1327,14765727957),(1328,9335174029561080512725),(1329,38690238422629056153649181),(1330,8596714223584733315110),(1331,1139547611365736648),(1332,139104597016749),(1333,9187564046524178145489),(1334,134156727894229),(1335,16443474133),(1336,2007253),(1337,13288988811),(1338,9150666051479267508390),(1339,1139544860908757171),(1340,133606166700245),(1341,1802387),(1342,4501537039220810170433),(1343,2821375062122105263688700357235617647668199456),(1344,869298643206905910),(1345,139102986313901),(1346,9335156016810764206166),(1347,4612194960922563051549),(1348,1121529913046163637),(1349,1139543210836074669),(1350,544755278406032920444406988938),(1351,74961296599100035682779195),(1352,869296444452053046),(1353,9150675058121249792105),(1354,127008761372838),(1355,1116991675178483832),(1356,614082944101024231350946103328),(1357,13959831691),(1358,139102315413658),(1359,752161614132011022),(1360,16174883014),(1361,1085497817962438868),(1362,13423394970),(1363,126458199654539),(1364,132506319167658),(1365,136349643120727),(1366,1089970077414260850),(1367,837768498281513018),(1368,810742502202261534),(1369,864790096045736000),(1370,133606166544550),(1371,133606233923750),(1372,65289410570967669760229511),(1373,139103389049005),(1374,75264598357019869989716118),(1375,139104396050608),(1376,9298248963432396005392),(1377,1139547611231781052),(1378,435806883542358030672054009992),(1379,132506319184045),(1380,14765236363),(1381,4722875446807511826479),(1382,9298249001915302977622),(1383,119311106187418),(1384,76473708765689468830515373),(1385,1085494518957547689),(1386,8892141388778314014750),(1387,65289410570967669760229521),(1388,65289410719586457463455889),(1389,436884901741330464),(1390,1094498967956816050),(1391,139104060244156),(1392,1121528814205984944),(1393,1139547610761617589),(1395,963817603619627039),(1396,136353804386393),(1397,139104597450940),(1398,7121294485151041167390),(1399,626464157735231702525732356240),(1400,8892199937224012447774),(1401,127004197142558),(1402,86869069840414),(1403,76171477310752275358351477),(1404,896308694488260742),(1405,124806650757288),(1406,900812294585450633),(1407,4501275802401721540637),(1408,562982392370028573),(1409,1121531011081502901),(1410,65288783476248604570755208),(1411,6641602578041531351174),(1412,15503581319),(1413,133605160050823),(1414,5829869268257387700254),(1415,9335169527061367193780),(1416,995413729243398294),(1417,1089997561647743031),(1418,5829819707764255350814),(1419,74959230550247482564509726),(1420,1035914783298019358),(1421,1040418383730794526),(1422,76171514204268461733347497),(1423,133605092581515),(1424,37783433413509929845137437),(1425,810742502403670154),(1426,9335174027362258354361),(1427,1085497268139204793),(1428,4058499894839288782865),(1429,9187564043226314031272),(1430,1139543208956887208),(1431,1139547611231748280),(1432,1085484072456224913),(1433,54408008319304680359378960),(1434,4501550554418611232862),(1435,98967590600800),(1436,1035926881885814886),(1437,70376932425838),(1438,132506721845393),(1439,4353823445353052291103),(1440,1121523315305357481),(1441,134703060787329),(1442,4722915986902283436079),(1443,3468199572634148716561),(1444,9150688575525725470932),(1445,128108608643280),(1446,9150688575525725462740),(1447,139104597016733),(1448,9002974981652933689372),(1449,133055269232695),(1450,7895918079570966880271),(1451,5111766447781489331753722070089784),(1452,56825417187140972093513867),(1453,851250702679736368),(1454,5111766447781231063814894929797175),(1455,13960077457),(1456,74961296887308968337571872),(1457,124809334833286),(1458,1022434771143934007),(1459,8560329705971848167591),(1460,963137300016918435382201303046),(1461,64683139736089104216457247),(1462,797205857883873312),(1464,1121530463808970936),(1465,4665484085866936749399727428558903),(1466,562985691509096480),(1467,16174915754),(1468,8892398114299515830358),(1469,576529479699906619),(1471,562982942729977882),(1473,1121529912375124149),(1475,14094147731),(1477,752167662586880050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28bc37484d90d0d 0x1d643d385d509b6 0x14e429f85410dda 0x1b442d785b10a6a) (w 0x17c37782f708ca 0x13662ec836085ef 0xc3c2e2ca850b5d 0x18dc37185db092a)) (q (w 0x17c33586ef0d62 0x1bbc36882f708ca 0x226436842f780be 0x19ea44cc6c30ca2) (w 0x1ac41a182a30c02 0x1b443618651062a 0x2d82300ca83048a 0x18042d7867b8a72))) (q (q (w 0x194418a805f0dde 0x180636886c305ee 0x1b4437185db14fd 0x186c3968a0e922b) (w 0x1ba412d825f0b02 0xd0c44c82a3122a 0xc5446b85ab0436 0x17c37786510da2)) (q (w 0x1b8c2ed8a390d86 0x1bbc32886d1062a 0xbdc30086c300be 0x176c118425b8cd6) (w 0x1e9c22085808463 0x176c3d5835d057a 0x19ec36883150dc6 0xc5402f86ef04b6)))) (q (q (q (w 0x1b4436182f70ca2 0x18dc086884684b7 0x96c368866b0ca2 0x96e35886c305ee) (w 0xbde12288290da1 0x128c0f08a2f0d0d 0x12040de84930dce 0xbe401c81508927)) (q (w 0x34406981a30222 0x2d4c29184930576 0x151c37582870b1a 0x1e9c16185af0a6a) (w 0x91437786b106c2 0x1fc1888313061e 0x23d436886e30bb6 0x1bac2c68b530dc6))) (q (q (w 0x171a01cc6d10d62 0x1bac2c6811196a6 0xe601c866a8347 0xbda189c5db0dc5) (w 0x265c0ed40398072 0x29e2d780a7038e 0x149408383df089d 0x29c29a858d05ea)) (q (w 0xa1c5a9805f0dde 0x29e36186b10dd6 0x1e9c1b084ff0ae1 0x71e2db86d10dda) (w 0x2d4c0e384db0dd1 0x16bc29a85b10d62 0x283c49d41c7861e 0x1ba427886e711a6))))) (q (q (q (q (w 0x71c2a3868709b6 0xc3c2d785b1145e 0x29e02f86ef014e 0xe405383130345) (w 0x17c35886c300fe 0xe612d866b0da2 0x2bfa053c58d05e9 0x1b4401c8651062a)) (q (w 0x1bac143858d0cd6 0xe636186b104b6 0x1baa0d1c8370da1 0x1ac4361828704b6) (w 0x2dac2da82b6838f 0x1ac433580cd058a 0x2d4c43a41db8c6e 0x1714377425b8dd6))) (q (q (w 0xe436881db061e 0xb1412d805f038e 0x1b0c01c8637019a 0xe633586d10d62) (w 0x109c03f84790dc5 0x76e22a85390b02 0x1e9c0ed80a70dd5 0x434368835d057a)) (q (w 0x1b4423286510626 0x119432840a78cd6 0xe436880a7062a 0x17c37786c3038e) (w 0xd4c368866b15ce 0x17e29c85ae8073 0x29e38d844d0781 0x1a1a0e3c58d0dd5)))) (q (q (q (w 0x138c56141db8676 0xe212dc58d0dd6 0x94c3af40398696 0xc4e15882f285ef) (w 0x173c4f1444d845e 0x21dc5704493862e 0x13fe37386e90f9e 0x1bba292c03906a9)) (q (w 0x1e622e2c6c316ea 0x62c30d860187ae 0x13cc37485c50cf7 0x1e9c2e386e30d3a) (w 0x173c2c580390eb2 0x149437786c30da2 0x271c40445c580fe 0x19423ccc4870e62))) (q (q (w 0x202622a845b0ed6 0x1b9c404867b1219 0x1a7427984f50dd2 0x173c5b9467b862e) (w 0x20a64ca86ee9013 0xc5c2e7858b0b3d 0x211c22a876a908f 0x1dae3af81830ca2)) (q (w 0x13fc3e7857b1401 0x14d43b5824504a6 0x20242488b65060a 0x1bbc33d882916a6) (w 0x113227fc6b10d3a 0x19ee18b844d8b16 0x1fc37184ff0b89 0x149436880390d86)))))) (q (q (q (q (q (w 0x1fbc1d9837689ff 0x162c50c45258a2e 0x14bc52e8a228b8b 0x1bac297c48711d2) (w 0x1dae15b8281050e 0x1b0c2c587fd0a5d 0x13cc37486ef09fe 0xe434e84f50dce)) (q (w 0x1b0c2c586b1105a 0x218437547ef8dde 0x8a42e089c90ffb 0x1b0c35887ef03d6) (w 0xe434e84f50dce 0x6542e286509013 0x6ec4e48b5c8b8b 0x7ac0f682c10bfa))) (q (q (w 0x1a1437288090fde 0x1b9c2e086c30d62 0x1bb401c869d09ea 0x334165876a8fdf) (w 0x170435881950c6e 0x13d437384f30dd2 0x844554476b8dda 0xa3c06186870296)) (q (w 0x84406682b68423 0x277c1bb8a791182 0x1ac411681bd11f2 0x121c4e385c10cd6) (w 0x13cc37484f50dce 0x10410142118502 0xf5c04e8517043a 0x18430d89c904ee)))) (q (q (q (w 0x1ba4297821100ba 0xc3c27a86e709e6 0x1fbc18e86510ed6 0x1a7427f866b0dde) (w 0x2d72020c6c30072 0x1b942f285fd0376 0xc6c27a85c10d0a 0xad2108c6ef0632)) (q (w 0x1bac1438211037e 0x170435886c30082 0x1fbc37680390d3a 0x257428685e68083) (w 0x9cc0dd8b5d090e 0xaf4160836b0bfa 0x1ac434286e50082 0x1b9c27986e90b82))) (q (q (w 0xc6c18786ed09ea 0x1fbc18e86510ed6 0x1a7427f866b0dde 0x2062020c6c30072) (w 0x218406880d30592 0xba44e486eb0576 0x1040f5822903de 0x1b7c3f7831b0632)) (q (w 0x1ac436186850dca 0x1b9c2e0866b0dde 0x1bb401c869d09ea 0x34e18e86508083) (w 0x1ac429782810569 0x13cc37485c109fe 0xe434e84f50dce 0x1dac06985c48377))))) (q (q (q (q (w 0x25644e440d38dde 0x34c297836b053a 0x6ec15e82cb0c6e 0x1ba427f86b10d86) (w 0x1a7427a86e709e6 0x21820ddc6ed0072 0x1bac0f7c2250b82 0xdac187887c8423)) (q (w 0xaf4165863701a6 0x1bac56682870422 0x91411182250376 0x162c35886ed0082) (w 0x1bbc33584ff0d86 0x10601c869d0b82 0x287c5b888a91265 0x2cf2069c79905ba))) (q (q (w 0x34c24241bb84ee 0x6ec30d869d00c2 0x1f3c35886e70dc6 0x13cc27a86e90082) (w 0x19ac27f80390d3a 0x1b8c2e68a8e8083 0x104361807f0dde 0x173448186c281a7)) (q (w 0xc4c11a42118dde 0x2cf210ec6ef0b16 0xbca111c6e90f9e 0x88c125824f0506) (w 0x1a1437286df048a 0x18430d844d0b16 0x1a7410e806300ca 0x159c36186ef0072)))) (q (q (q (w 0x2da210ec6b10422 0x6fc2f182f9021e 0x8d40e0810f8562 0x1a7434286e50dbe) (w 0xc6418d86b10b16 0x33414182b2837f 0x88c15e82dd049e 0x1b7c117824506d6)) (q (w 0x70635886850dca 0x1a1437286df021d 0x65c0e080650b16 0x18c03280610c36) (w 0xc6c18c8651037e 0x159c10e830f063a 0xe434e86b10422 0x43e27f86c30dde))) (q (q (w 0x1b8c37785cd1205 0x13520dfc6c300fe 0x43c0f581bf16ca 0x34c371807f0d62) (w 0x1ffa020c66b0082 0x34429540d3821a 0x13fc1a68040821f 0x6fe2ed89ce8083)) (q (w 0x70627a856714f9 0x45c4dd879702ad 0x60c374865109b6 0xd6c1ae824504a6) (w 0x163437581578bb6 0x1e9c0df866b0382 0x1ac436886e300fe 0x1b8c2ed8b3a8383))))))) (q (q (q (q (q (q (w 0x1ac4108c4f50ace 0x2afc25d8906843b 0x91412986e909b6 0x283c27089068453) (w 0xb143da86370882 0x1bac114835b057a 0x1b0c0e0821d0b1a 0x10401c869d0d62)) (q (w 0x70637186d10bb6 0x13cc37484db12b9 0x87602080390d3a 0x176c03f82298b8e) (w 0x1ac436187fd0dc6 0x171c112835a851f 0x1fc01c869d051e 0x89637386e30bb6))) (q (q (w 0xd740ab81790cd5 0x8942c686eb0bb6 0x1b443d381c10eb2 0xe434e80410dc6) (w 0x14fc53641578d86 0x8960de89df06ee 0xc02147c4e706ed 0x171c158c6b116ca)) (q (w 0x1b8c2ed86e7043a 0x2112159c04100fe 0x257c35382b78a8a 0x13cc37487cf09b6) (w 0xba65a985c70dce 0xe434e86b10566 0x1b8c2ed807f0082 0x163451386ea8567)))) (q (q (q (w 0x70437381570566 0x55e36880410d86 0x8a20e0c5db1689 0x1d640e086e70bb6) (w 0x1a7403f86e30da2 0x12cc5a442298072 0x16b423384690567 0x13cc37484db0b62)) (q (w 0x70437382290b8e 0x1fc02080390d3a 0x194418786e30bb6 0x1b443618157062a) (w 0x2e2c4ef41c18eb2 0xddc1b686e7090e 0x135c26d84e10dd2 0x11942d785b10a7e))) (q (q (w 0x7042c682eb0dd6 0xe434e86b10dda 0xc54328830f0082 0x70636886c302ae) (w 0x844174846500bd 0xc3c37185db00fe 0x1baa108c3150ca2 0x8442c68b510a72)) (q (w 0x55c18783150382 0x1a7435886c30da2 0x55e02085910072 0x76a0e0c34d0cd5) (w 0x101c5a641db866e 0x24640ed85b10b5a 0x13cc10e86e909b6 0x55c02080390d3a))))) (q (q (q (q (w 0x1a745a286e70b8e 0x174c3ac807f0072 0x2cc2108c6e30dda 0x136c28b89bb113e) (w 0x92c12486e90c36 0x18c0e0421d848a 0x1ba426d87ea8453 0x8a414181d3049e)) (q (w 0x8bc0088245043a 0x1a1437286df046a 0x2afa008c1c30922 0x12a425586e904e6) (w 0x1a1c26d87468493 0x12ac12486e903b6 0x1ba41368abe8493 0x92625484ab0492))) (q (q (w 0x1bac0e180110571 0xa0c03281c08023 0x8d41178229043a 0xb2434286e50dbe) (w 0xbbc00881c30dda 0x1d642de858d0dd6 0xe434e804102ae 0xad2008c6b10d86)) (q (w 0x1a7435881c30eb2 0x4610880110072 0x8740e0c2c10511 0x1bac34286e5045e) (w 0x7b40e0421d8386 0x70c1248011043a 0x1a7435886850dca 0x1bb40ab80410072)))) (q (q (q (w 0x163437585bd0eb2 0x2492008c6c30422 0x1744e4862d008e 0x7ac4e441c1890e) (w 0x163437585bd046a 0x4437381c10d3a 0x844361858d0dd6 0x121c47882250072)) (q (w 0x163437580110dce 0x4602086c30422 0x175c279892f0d61 0x1b9a0e0c96f0dd2) (w 0x1b8c0ab81c1144e 0xe434e804100fe 0x1fc35881110022 0x175c01c869d09e6))) (q (q (w 0x104008896f0dd2 0x1782088c6e302ae 0x1a1a031c06500c6 0xb5416d81db04b6) (w 0x1945328b2e80cb 0x289c24086e70386 0x16ec2c686eb0602 0x25bc37484f30222)) (q (w 0x1a7435886c30022 0x460ab80410072 0x1eaa01cc53f0b5d 0x136c28b40418742) (w 0x446066866a80cb 0x21620abc4010a49 0x11c31641c18902 0x24940edc4d510a2)))))) (q (q (q (q (q (w 0x84618b87b283db 0x876106821709a1 0x145c28c84eb1409 0x8a61ec83da844b) (w 0x9bc343422f844a 0xa8c2d6423584ea 0x88c30d4249854e 0x221c28c422384a6)) (q (w 0x93e1cf80fc8497 0xd7212dc8770a29 0xb1c3254283858e 0xad612888528513) (w 0x2cf2160c2bd1079 0xf7c46742c9896a 0x19cc2968b1885d3 0xbbe27284d085d7))) (q (q (w 0x254a189c6110d7d 0x85457043198ad2 0x174238431b8436 0xd61d2803486b7) (w 0x1ada1b6c5cb0de5 0x231a1d2c5690aca 0x9d428c43db858a 0xdda226c3d7097a)) (q (w 0xfa4383448580a6 0x19941f4867289d7 0x20fc4e2863089ff 0x20fc44686348a4b) (w 0x334067862a8a57 0x7e455440cf881a 0x14be25887988a5b 0x16022b2c00b1645)))) (q (q (q (w 0x184435645c585ae 0x178627084d08b97 0x6b22f2c4f510e1 0xd7c16782cd0642) (w 0x1a4a2fec2530e9a 0x1d323b5c26f04ea 0x11c43564799858e 0x1ff622a894c8fdf)) (q (w 0x1462404c6110d71 0x1cda40cc377097e 0xc943854737878e 0x162437548298cae) (w 0x19941418676905b 0x192c2ae865a907b 0x21462588584908f 0x2382429c17915b5))) (q (q (w 0x176c3a648598b32 0x21d6028814690c3 0x20a243bc02f0131 0x2823a6c35d0e9a) (w 0x3459948298e6e 0x121c38e487d800e 0x1c2c2c586c8910f 0x22665818580911b)) (q (w 0x51243ac34110e9 0x30c0a148a9880e 0xcfc0a248cf88be 0x12d428c48d78182) (w 0x240e163885291f3 0xb223ccc5d50f31 0x12c04d427584ea 0x24562ec89f48593))))) (q (q (q (q (w 0x1832497c02f01f5 0x2bd249dc1830316 0x16024a6c5670ac6 0x15d24a9c2d70a7a) (w 0x25662ed82c70852 0x2656200840901f9 0x1a1a4e2c7190285 0xa2432d432b8656)) (q (w 0x1ea63d486ee8513 0xe9437385670d61 0x1c0068604874b 0xcfc55749cf8016) (w 0x3430149e38682 0xdda500c00b000e 0x14f42bf4a0591e2 0x203e240880e9433))) (q (q (w 0x1b0251cc16d0c9d 0x8342b24a5d8b1a 0x158c2af86b694db 0x29f458986ba94fb) (w 0x2a160b6864c94ff 0x2bea547c33b15a1 0x2a5a572c33b066e 0xb4c16c8a910aba)) (q (w 0x5b40bb860c95ff 0x2c0e58a86728c1b 0x2c4e2eb85cd0e15 0x1c42506ca0d0cf1) (w 0x183a58ac6bf0aba 0x19d2306c60d10ce 0x253433248678b1a 0x2abc2c58694929b)))) (q (q (q (w 0x16342c5870e9633 0x1b3c2c486ca9647 0x5a43294b319646 0x5e40b9863482d3) (w 0x5e40c4862a9667 0x18c42b3863a968b 0x5cc0b686289693 0x18ac0be8644969b)) (q (w 0x136c48c4b4d969a 0x18cc21986cc96a3 0x9ac13b8a0096bb 0x5dc0c3862a96c3) (w 0x183c0b9860a96cb 0x9ac1b54b6596ca 0xcd45564b69832e 0x1f0e34987c296d7))) (q (q (w 0x258a547c1b9151d 0x10e42624b6f820e 0x2da619c8b6896e7 0x2df636385590d99) (w 0x1c02223c375088d 0x1c325c0c5570ab2 0x2c0432d455f8abe 0x1c0a5c2c6cd0e22)) (q (w 0xdaa2afcb810abe 0x108a5c0c329032e 0x80426a4b89870a 0x2e3638f86249717) (w 0x2c1e0058007160d 0x153c534c33b14d1 0x5122a7c33b09c6 0x71c3614197832e)))))))) (q (q (q (q (q (q (q (w 0x275c3ef8954838f 0x2e460d384d4971f 0x2b7a5c9c5890ddd 0x48c448439d873a) (w 0x1c5e1108716972b 0x292a0adc15b1619 0xb7457f4a4b81be 0x2c361388b6095ff)) (q (w 0x24824f1c33313c5 0x25bc547446f88de 0x153e0dc854e9243 0x2c72547c569167d) (w 0x174440a4b1d836e 0xac61588758902b 0x2e3a4acc55d12b1 0x12342574b3f8012))) (q (q (w 0x12be0dc8ad0891b 0xeaa418c55d1061 0x170433d43ab891e 0x19ee0ba885c891f) (w 0x15ca0bac175168d 0x15642ba485d8ba6 0x17f62ec85fc95a3 0x56a493c589124d)) (q (w 0x13c440a415b8156 0x2cfe59f8b30902b 0x13e215ac5d50569 0x9bc11744f98b7a) (w 0x84e1098564845f 0x9be311858d0c2d 0x18fc2eac58d0c65 0x2d862798232968f)))) (q (q (q (w 0xdaa5c7c335166d 0x10a43624b97866a 0x2e1433b46c38d86 0x2e6653d85fa970b) (w 0x183430e81690cd9 0x2e6e03c8aa682d3 0x1c425cec5890e15 0x59c3294b9f8b12)) (q (w 0x221644286529743 0x8e626882390781 0x1e8238fc2550e3d 0x13c436347a19182) (w 0x13c437848c18d92 0x219c3334ba38de6 0x2abc2c68aac90cf 0x1b142c686f4974b))) (q (q (w 0x2ea62c686c8974f 0x10a43794bab8e0e 0x1b325d6c7090dd2 0x2ec63868baf8b1a) (w 0x69a5d9c6c30d99 0x9c41b54bb58156 0x1c242788702976f 0x2ccc5a286689773)) (q (w 0x61e0c386189777 0x18ca5dec2d110b9 0x17d25dfc6c10312 0x14c25e0c60309e2) (w 0x164c45d4bc3880e 0x22ee4be8a7a8b27 0x2d625e2c11d13f5 0x1e5c1bb4b598326))))) (q (q (q (q (w 0x15b45654bc786f6 0x18d22b6c2530b8e 0x64c07d4187830e 0x28e43344acb8176) (w 0x2f26017800a9473 0x14c25e5c1ff09a9 0xde43b34bcd87c6 0x2f3e0c981408ecf)) (q (w 0x171c23e850106c1 0x60c0bc86448a03 0x113a51cca390b8f 0x5e43384bd188ca) (w 0x208c07d4bd38daa 0x5e42f7482381fe 0xc404d4bd58f22 0x2f66232865a97af))) (q (q (w 0x6cc0d488571445 0x27da5edc1ab034e 0xa8453b49f78b52 0x1d8620387608543) (w 0xef2416c82d0ddd 0x10c2ef4a77908a 0x2f7e151834297bb 0x2f8605880b30a65)) (q (w 0x182e0c581890c15 0x18125f1c3d71535 0x60430c4be58306 0x16ba0c0c93b0c9e) (w 0x122230cc8df0686 0xc1e289250712 0x2f3629f8bcc97cf 0x11425f4c12308a1)))) (q (q (q (w 0x6ac54a4beb912a 0x1a661c2869912a2 0x732067c0cf0221 0xe9c3f4823b002a) (w 0x562598519094a 0x42088c8b11155 0x6ac5c848b186a2 0x2fbe292836097db)) (q (w 0x13325f8c2c50e41 0x5ec3264bf3875e 0x1fc4b6417b8c66 0x14ae29586ac92db) (w 0x2fd600e80190845 0x2d9431c816f0cd9 0x134e03f84d296cb 0x1ff223cc07f08f1))) (q (q (w 0x14f43ab47fd80fe 0x18e40c2861c97ef 0x159c35941858c16 0xeb439e460b8de2) (w 0x23625fcc21d0e7b 0x9542f248d980fe 0x2ff6056877097f7 0x2ffe37f85670d71)) (q (w 0x1d42600c5671675 0xeb428947518706 0x194c0b5866c9807 0x14ca602ca390da6) (w 0x301e20f87b9015a 0x2f520a7c07f029d 0x176c36b4c0980d2 0x61c3694c0b8bae)))))) (q (q (q (q (q (w 0x1f0459d4187830a 0x2cdc2e98a96981b 0x3046139826d181f 0x1cea609c0cb029d) (w 0x59c609473b80fe 0x187c0e1861482cf 0x1d2e3a588aa9827 0x5425e1c3fb1785)) (q (w 0x1fc23d415180fe 0x3056083815088f7 0x305e37f81c30d71 0xdb6589836d0df1) (w 0x1db2589c0ed0281 0x1fc59a476d80fe 0x195c0c186f2966b 0x306e3cc86f29833))) (q (q (w 0x307635981790cc9 0x1f0a60fc4db15bd 0x158c38647c395f6 0x155c35e4c218aba) (w 0x54a611cc210d76 0x1fc23e415380fe 0x55603f815488fb 0x11d23a7c07f0e9d)) (q (w 0x1fc208447580fe 0x202e03f880a8823 0x259a473c07f11cd 0x1fc4c7496780fe) (w 0x243603f890c931f 0x255a3eac07f0fa9 0x1fc4ba495780fe 0x268e03f89a292eb)))) (q (q (q (w 0x5d2493c07f124d 0x1fc47f417580fe 0x164e03f859291ff 0x15b2280c07f0a01) (w 0x1fc47d456d80fe 0x1c1c4b7870e80ff 0x19d247dc5d70b9a 0x12f44854c25869a)) (q (w 0x264e16a89929217 0x242a613c10d02a1 0x6dc25e82db1272 0x33c332493992de) (w 0xf7c20740cd819a 0x10461ef8410819f 0x892614c0cd02a5 0x1e0c5284c2b84da))) (q (q (w 0x87428b47838a72 0x31c0a94a5189be 0x30be1a580bc985b 0x186a618c06102a5) (w 0x281c34c4b5596aa 0x224c3ca83d100d6 0x30d65fa86989867 0xf44383874f0c45)) (q (w 0x281c37a8a770c7e 0x30842138435087a 0x2d4c53f8795070a 0x236c12a8a9e8e9f) (w 0xf8453b8aa50e0e 0x29cc02186230d4a 0x256c5fa8c351866 0x1e54449805d0e9e))))) (q (q (q (q (w 0x2d4c61085c1070a 0xd4c05e425594fe 0x2a7e22a847a8e9f 0xb82610c34f0179) (w 0xd3436c4c33854e 0x30de083814e986b 0x1a9261cc05d02a5 0x281c44c4c3b93c2)) (q (w 0xddc2a48aac9133 0x30fe1e3847a987b 0x52a118c2310cb1 0x2db43874c4188d2) (w 0x31161e3847c9887 0x1462475c3ef11d5 0x116c5204c478976 0x257c10b88e49483))) (q (q (w 0x16d42b6847c9893 0x11f22b6c5bb0b82 0x95435d4c4b884e 0x313e0398162989b) (w 0x19640c586230226 0x5e433a81650306 0x1b403385fa98a3 0x11d61e3847498a7)) (q (w 0x2cea62ac2290135 0x31663838c5789e6 0x314c62dc11702c5 0x19640c5862318a2) (w 0x5940bc86750306 0x31766268b3a98a3 0x1a9438384f30bb6 0x31863dd8b3098bf)))) (q (q (q (w 0x315607580c318a9 0x119c234822917ad 0x318e11483c097af 0x3bc2c084830e19) (w 0xf5c04e809b048a 0x1dbc3878c630802 0x31540a1814117ae 0xd4c3658c6118be)) (q (w 0x17ec025811506a2 0x314406c80dd18a6 0x18fc32c86230d76 0x6240c1818b0cea) (w 0x2ab2241c16502f2 0xce419a813710fe 0x21fe2418c348edf 0x2645b482711559))) (q (q (w 0x2f5e07580ed0182 0x41461ac2d31559 0x52c38c826b04e2 0x31465eb809b0132) (w 0x135c25288150e01 0xabc201854d1356 0x1c344a5811f0532 0x2ab416983b7020a)) (q (w 0x91413b82710e0e 0x4e402980510ede 0x30d209cc6590266 0x4e41b5894b85b2) (w 0x843b78c5100a2 0x17ec00c801f0026 0x18fc36c80ab023a 0x113a09cc6590c46))))))) (q (q (q (q (q (q (w 0x283c1cd844307f2 0x4c070809f020a 0x110e2f685fa8027 0xdac09d813f0026) (w 0x1444a580530096 0x2b41a482988027 0x1004232854d055e 0xcd41db8b05032e)) (q (w 0x9c40488aad0182 0x144029894b0026 0x9c443b40138cb2 0x50419c8335155a) (w 0x4e32c801317ae 0x2b60a187190209 0x2b4052806b0bf5 0x110a052c0190142))) (q (q (w 0xbc052803d027e 0x641b58335155a 0x3041f540a59296 0x2940428271155a) (w 0xce45898b68814b 0x4e400980a500a2 0x5b431f86230cb2 0x21fc33a817302ee)) (q (w 0x4e24186d902ca 0x3cc05083ad0e85 0x2da40a381410812 0x29613580510672) (w 0x2841cd83d106ed 0x2ab4138802f0206 0x2944a580c30182 0x5040178b6a8273)))) (q (q (q (w 0x2944a5813901f6 0x4ec5db8aac8273 0x2ab21f5c94b0182 0x3ec0178091172e) (w 0x2944a5813907d6 0x5dc0b686230cb2 0x1b640b2834d0cea 0x3ea052c0130906)) (q (w 0x4dc099836b0122 0x1c045498ad08273 0x6c37584a50852 0x22e42fd8bf5003a) (w 0x3dc04c80a10086 0x1c1c15e80f30176 0x1c6405043eb8e1a 0x1740aa444381fa))) (q (q (w 0x11d4083809d0bdb 0x107c37580d70852 0x1154224844301f2 0x28204ec5d30296) (w 0x3cc06183eb0452 0xb7438685d3013a 0x9ac028833916d2 0x2ab204ec6bb036a)) (q (w 0x252c19a8135125e 0x3ec42a814a87d7 0xdac1388aad0182 0x2744a5813907d6) (w 0x5dc0b686230cb2 0x4c24186d902ca 0x120c36c8c25014a 0x18fc0b98c248027))))) (q (q (q (q (w 0x4e24186d90026 0x55204ec0930295 0x1ac16440a5820e 0x50c07a80a08593) (w 0xfae2ec8c5681eb 0x11d602581150285 0x162009c0130de9 0x120e0a48145031e)) (q (w 0x1eac22583e11409 0x42c78b3a8e87 0x313434786e1021a 0x633a84f30b22) (w 0x18fc3758733111d 0x54400080c901aa 0x4c063871b00ba 0x623087ab0cea))) (q (q (w 0x4c0008c390e35 0xdda000c7ab0cea 0x128c4a081d911e6 0x1f42fd40c98972) (w 0x163e50d8a3a81ab 0x1c7a3b7c4271889 0x23ec386471f89e6 0x1eac36e48558ba6)) (q (w 0x85410c80a090ef 0x21fe35186768433 0x223e55985db166d 0x2d0c447820d10ad) (w 0x21442c084bd0912 0x8363c587b50b0a 0x13a42be8b43111d 0x22e63c588a30976)))) (q (q (q (w 0xddc2738249111d 0x8343c581dd1172 0x144c2bc89470fae 0x77445c837709ce) (w 0x1f5c10688450f16 0x145c25d828e841b 0x1f5c422820d0a32 0x1764369420d8f16)) (q (w 0x834124cc0b0de6 0x90c4d28354841b 0x106c1dd802305c2 0xcc4545857d07f6) (w 0xa8c447820f042a 0x1f5c2a288cb0b02 0x13a42d5878b0492 0x160446582a3111e))) (q (q (w 0x83412487d70a8a 0x1eac2d740238f16 0x1514011878b051f 0x1e2c10683730fae) (w 0x2fe411c82788047 0x144c2bb84bd10c6 0x281c42284e70a2e 0x8c3c584350492)) (q (w 0x257c4fe40238fae 0x836451884506ee 0x223a2bcc4bd11f9 0xa1c18c45d98546) (w 0x228c25d86a89173 0x21ec545888e8d53 0x1762479c78b0b62 0x16bc465858111be)))))) (q (q (q (q (q (w 0x17663c5854508ba 0x1612354c6a90f55 0x1e0c4f645798af2 0x9242ec878b0d52) (w 0x286c2ecc0230fae 0xfe452983f48f07 0x8c3d5886b14f6 0x9243c587830bb2)) (q (w 0x136c47940238fae 0x8c124844d0f16 0xf5c12445d98fae 0x1aa43c547838046) (w 0x1e0c2ec82490fae 0x92426d878a91bf 0xf04039835491e7 0x9a444788f315c6))) (q (q (w 0x237c2008157045e 0x1e2c3eb8249089a 0x8e3c185d90046 0x2b7a124c5250a55) (w 0x8c59d42699372 0x1ddc25e8b2c8a4b 0x176603081508a57 0x14ac28b86a91505)) (q (w 0xa8c147452b89b6 0x12ec29585470b02 0x228c4cc452b8eee 0x14ac15b83cf121e) (w 0xf1c011847a856f 0x1aa62c68b3a8a57 0xf6a3c1c17112c1 0xf5c28b43db82e2)))) (q (q (q (w 0x19ac0bc847a8f17 0x1f5e2ed83c706a2 0xd5c01187211841 0x8d45bc878a8e43) (w 0x2d540a8427584ea 0xd44335488f8cd6 0x42451cae70022 0x228c36888df8692)) (q (w 0x23ce08f80109147 0xb8a47dc05d02a1 0x1ba247ec57b054e 0xcbc195492f8f32) (w 0xcbe04389c48657 0x19ac4518c2d01f9 0x8a4497494180ba 0x28434e86ed125f))) (q (q (w 0x12c03482df03ba 0x228c07381af0206 0x441a486d10d62 0xbc4a080bb0186) (w 0xe9c24240698326 0x794376892f0142 0x1a7408182df03ba 0x1a40378019003a)) (q (w 0x1ac445189410186 0xd24368802f0326 0x283c54c40698022 0x14c1ec80a0890b) (w 0xcbc061822887b3 0x1d643d3824b0326 0x64c1ec8a0f0dda 0x441a48023005e))))) (q (q (q (q (w 0x92e034842711e6 0x1bbc23c84550231 0x228c28085730b26 0x2ec37687590f4e) (w 0xf402981af141e 0x1b4401186e30326 0x1c421380110692 0x20a412586e900d2)) (q (w 0x1b4401786e30326 0x1a421380110692 0x2ec0a141198cd6 0xb2422a81af0497) (w 0x464042808f08f2 0x228c034842700e2 0x8c01786e30326 0x1a647980110692))) (q (q (w 0xf1c04d80530909 0x1b8c0c988a308fa 0xd243688023005e 0x23e12280690022) (w 0x228c4f085850f4d 0x1a7404781198da2 0xd2413181dd03c2 0x1cdc04f408f8022)) (q (w 0x1b8c0c9808f0593 0x441a486d1005e 0xb22047c0690cd6 0x64c04786e9046a) (w 0x1b4401781b70dc6 0x1a433580110692 0xc3c54f8144811f 0x77404f83c706ba)))) (q (q (q (w 0x64c4518105057a 0x1b44011802f0dc6 0x1a447980110692 0x92164c08f084e) (w 0x14c0d783770726 0x7740ec80990096 0x30c017819301da 0x14c3cf44858176)) (q (w 0x1a722c9c09903d2 0x164c13181e10232 0x121408180e7003e 0xd240c982290dd2) (w 0x109c034802f0022 0xb2405d80c3011e 0xddc01083a68233 0x12c0298103035e))) (q (q (w 0x27c04d81dd03c2 0xb2406180bb0232 0x64c034808f084e 0x42034c8b1005e) (w 0x7dc024408f869e 0x1440a080bb0f0e 0x23cc00880690656 0x1f5c04f40498326)) (q (w 0xedc3d38361048a 0xed422a86e31146 0xd243688023028a 0x23cc34380c10282) (w 0x44034832b0326 0x3bc05b41198092 0xddc20383fb055e 0x1e1c14581190062))))))))) (q (q (q (q (q (q (q (q (w 0x5140a083b50096 0xcac02486870182 0x64c479801100d2 0x11ec1e383c28093) (w 0x174c22a80211146 0x14434383b70dda 0x5141da8049004e 0xcac0c988f30282)) (q (w 0x466371801100d2 0x1a1c02887450135 0x4640fbc0c30182 0x124013819300d2) (w 0x7de0c981f68233 0x283c37685d30ff9 0x5140a080fd076a 0x124013811903ee))) (q (q (w 0x1a419586e31146 0x1260c988f30022 0x22c433588a31859 0x11e208cc04900ba) (w 0xb4c21381f78046 0x20c34380fd01f6 0x5140a0845500a2 0xcac37181931146)) (q (w 0x464024801100d2 0x466451847a80d3 0x2ec038806b0f0d 0x12602488f300d2) (w 0x88a034c2a30bfd 0x18da111c24504a2 0xe3c24642638092 0x141c0e9831f0646)))) (q (q (q (w 0x135c109859d0a0a 0x1ba429a84cd09aa 0x14bc3d48a89060a 0x16d434282b1090e) (w 0x15741d285bb0b82 0xd3c05e822316a6 0x159c00883490da2 0x18da0e9c7590d62)) (q (w 0xe240d3422387d2 0xac621389568517 0x2862164c3cd08f5 0x30cc2c2431f85aa) (w 0x228c54c43238afa 0xe9e00d81d0871f 0x88a1dac2530f05 0x283c3da42239146))) (q (q (w 0xfa645189e0876f 0x18c0d6832113e9 0x3440a740638bae 0xb0c15f80630212) (w 0x18dc024865107d2 0x1a1437286d1076a 0x175c35888a30dbe 0x1a74458866b16aa)) (q (w 0x18e37180110692 0x1ac436882530bc9 0x18c00883490d3a 0x1944162826280c7) (w 0x1b4411186b081a3 0x1942084c69d11be 0x228c084804914c6 0x1a7446f86d10046))))) (q (q (q (q (w 0x6b63a283c08213 0x29c422882ff0b5d 0xdf41de422388ba 0x88c3a2837704c7) (w 0x19ac4518c288447 0x1b9c4de822285ff 0x4408486ef00c6 0x2d605a829680c7)) (q (w 0x186c22a82c90dc5 0x237c01188a300c6 0x88e15a86ec8213 0x1bbc2d8830f0cf5) (w 0xb2428384d70b2e 0x2cec08486e3079a 0x1b4412980630c36 0x22c433588df0046))) (q (q (w 0x1a7427981d31146 0x4261a486d080c7 0x18e008834f00c5 0x1fea14bca0f0b0d) (w 0x15ac45186d10f4e 0x8a413c830a8643 0x136c26843b595be 0x121603186e907d3)) (q (w 0x151c3d383b512d5 0x1b4401188a30d0e 0x136c2d685b1080e 0x12921dac0630dd2) (w 0x12d409881d704d2 0x136c1a482fd076a 0x440fc80630dd2 0x1a1c19683b484d3)))) (q (q (q (w 0x9a424243b58022 0x2172134c489011e 0x24cc42844858596 0xb1c470448d96e2) (w 0x17fe15a861a8b27 0x217421680498092 0x1a740e988a30dc6 0x1b4435882c7011e)) (q (w 0x19441348acd11be 0x20b437786e31482 0x9a456688df0da2 0x228c390861a885b) (w 0x9d400888df0da2 0xaf403186e90912 0x1ba421686ed091a 0x9d6134848900c6))) (q (q (w 0xb5c1a88b5505fd 0x18c37484b104b6 0x6dc13c80110912 0x23c34e82750372) (w 0x228c30d822311be 0x1b44047869d0d62 0x10b4376422391be 0xd8419280d085ff)) (q (w 0x34635888a306be 0x1b4401182690dde 0x1d5a111c22311be 0xf1c15386e31896) (w 0x88c122851904b6 0x8c13a82ff0962 0x1ba4451848911be 0x42c328422380c6)))))) (q (q (q (q (q (w 0x42a134c45508b6 0xf1c08c410b93f2 0x9a437741198dc6 0x1b8c26684db0232) (w 0x88c03186e90022 0x7841a483b48233 0x215c032877703f2 0x23c03186e9105a)) (q (w 0x9a659d80110446 0x1b4213ac11903a6 0x32449e42ff871e 0x271c46f82ff1656) (w 0x91413a84f50dce 0x1a7403186e90a32 0x32608c8223011e 0x2d5a111c8a312d5))) (q (q (w 0x1b443d3822309b6 0x1bb4254811903a6 0x18c37480c90962 0x88e083888e8193) (w 0x9a2064c8df0191 0x46406486e709ea 0x326047869d03a6 0x32408cc3490045)) (q (w 0x8a42ff40c98022 0x1462134c8a312d6 0xd8430d82450452 0xddc25f88a3056a) (w 0x1e9c25e8b2e84eb 0x32403186e9057a 0x1e9c13442b591be 0x293c561853f0dda)))) (q (q (q (w 0x1ba4358833109d2 0x1b4401180c900c6 0x441a7869d11be 0x9a4273827485ff) (w 0x14fc34386ed0f4e 0x1ba435885410a72 0x1b4401180c900c6 0x441a7869d11be)) (q (w 0x18c3748aeb05fe 0x1a1c15a835c84d3 0xbfc134830f065a 0x228c46f80230da2) (w 0x12f441b42698022 0x18c37481191146 0x1fea13ac6d10022 0x194436886ef1146))) (q (q (w 0x23fc37142b58656 0xaf43d38581084e 0x9d41958651056a 0x9a437781191146) (w 0x9d646f830f0022 0x4408c88a30345 0x1a1a0d1c30f11be 0x1ba40d184bd0fe6)) (q (w 0x68e13a82ab00c6 0x9d613483210ddd 0x228c13a80490ca1 0xd3c34e86d10d62) (w 0x28c0d040498022 0x91c2f9814f10e6 0x18dc06685c917de 0xd3c335869d0092))))) (q (q (q (q (w 0x228c34286e506a2 0x14740e982e70d62 0x9a437781190192 0x1e9c36886ed0022) (w 0x24fc182404991be 0x8941d8821e8147 0x1a1c1bb81f909be 0x74c051853d0a76)) (q (w 0x68c25480110192 0x13d437484bb097a 0x1243e786b10386 0x28e0088c2100c6) (w 0x68627a893f1511 0x2aa40e184f5127d 0x70c0d0868714da 0x1ac43e7834f0d3a))) (q (q (w 0x12a400880c903a6 0x18c37480a303c2 0x68627a85f68147 0x1b9a024c0a30091) (w 0x23c02480c906d2 0x6e406882788147 0x9a43778119036e 0x1b4404782450022)) (q (w 0xd4411141a391be 0x6820e9c8a3061a 0x9140e9822383d6 0x128a0e9c6e9046a) (w 0x1b9c051848703ae 0x74a051c0490192 0x91408c88a31106 0x4403181a30da2)))) (q (q (q (w 0x1a7435880a311be 0x22c45aa41a3811e 0xa343b585e503a7 0x23c34e80a30346) (w 0x1ba406486b1048a 0x74a047c01100c6 0x1bbc08c85e501a2 0x28e358801104d2)) (q (w 0x28c1288b3d0c35 0x23c02480630dd2 0xda2051c0110212 0xe4c56e40d1836e) (w 0x14541d78731090e 0x137c28a41098a32 0x23c02480630dd2 0x121c48489128233))) (q (q (w 0xebc00881090232 0x1b9c06885190a2a 0x12404782210146 0x18c37480c904d2) (w 0x1241a7869c8093 0x173447f40498022 0x27ea047c6bf00c7 0x24462040a38d22)) (q (w 0x162c2d040c98062 0x5ac42d40d1862e 0x1b3416386c08213 0x1b643cc870c8233) (w 0x2ccc36941a38d76 0x75e1f68a7e83a7 0x8960da84e90fd5 0xada11ac5631675))))))) (q (q (q (q (q (q (w 0x1e744a74247915e 0xf0c514837b0bf6 0x1e740ff85fa84d3 0x18fc12182690e8a) (w 0x4c1b0868d048a 0x1c3436c82c700ea 0x1aec1a58023037a 0x9d6083862c84d3)) (q (w 0xc440df42b5829e 0xdc15a810f0bc6 0x1b843a2879d0bf6 0x1d4009868f0df6) (w 0x1b2c35d834b0db2 0xde1a98675069e 0x18fc01b87670785 0x1d462682690d1a))) (q (q (w 0xb1c1b0825d04b2 0x8c27880130d76 0x1bd41a586d90e1a 0x1c0201bc0751022) (w 0xde03a80371126 0x29ba087c0751125 0x281c53088ab0222 0xf041e883d50e8a)) (q (w 0x1d427b8037021e 0x43e1eb83c0806f 0xde03a80370e0e 0x2fea088cc4d0a49) (w 0x137410641bf80c2 0x4c0d18706841b 0x15ac1a68353017a 0xb1c00989768347)))) (q (q (q (w 0x136c1a686d90d76 0x216c32c42598346 0xd44365801308ce 0x1b6435d82c70046) (w 0x300c1bb4269869a 0x23da15ac9b90936 0x37c232863f0fba 0xad41a686d90846)) (q (w 0x1dfc12c848904d2 0x37e0d184db06a2 0x1bac134c42908f1 0x4c12c845501be) (w 0x27ea06fc34d0046 0x116c32c8259822e 0xbfe3b9870e856b 0xd44365801301be))) (q (q (w 0x1b6435d82c70046 0xbfa06fc6f5069a 0x4c3b7897909b6 0xb1c01183510d96) (w 0x68c1a686d90d76 0x44206fc6f501be 0x68e1a88b31069a 0xad450b83951541)) (q (w 0x68c27a8701121a 0x2f4009870f062e 0x1b641a886cb06a6 0x1bd406f870d069a) (w 0x12c462287768347 0x68c37a80230026 0x109c1a680df0e1a 0xbfe244877e856b))))) (q (q (q (q (w 0x68a15ac1a3056a 0xb0428a431185fe 0xc44258885109b6 0x8c00981a3056a) (w 0x37c386834d0db2 0x57c5f385fa81bf 0xd4c5f4845114f6 0x8c437a41a386a2)) (q (w 0x68c118c6cb08ca 0x1c1c17b870f04a6 0xd44365801301be 0xd3436c8353017a) (w 0xc5c232870e81bf 0x1baa0d1c6cb0fba 0x68c1af42b59126 0x68e1ab80230026))) (q (q (w 0x35c160cc3708a1 0x19d400986bb0623 0x442190c1a301be 0x29cc06a432b86ae) (w 0x1c041c28a7b1126 0xcac27984f10d4a 0x3560d183210dd6 0x1d437582750c21)) (q (w 0x1a9431186bb006e 0x4c06a825304be 0x2d7a01bc0df0cea 0x1ddc62140d587ae) (w 0xef4244849b167a 0xf5c3658013124a 0x1c1c0d1cbe301aa 0x283c4284321806e)))) (q (q (q (w 0xb14163863f0e1a 0x35c15a432b857a 0xd761e788e4856b 0xcae163832b0e1a) (w 0xddc3ce8bcb0bf5 0x271c399842306f6 0x1bac31f84891022 0x184406380cb056a)) (q (w 0x37c33a8013029e 0x19d403086a50d76 0x9d40a8827501be 0x188c06f86750026) (w 0xda601b87070642 0x11a41e9888105fd 0x196418784db0b62 0x1d8c462835f0e1e))) (q (q (w 0x1b2c00980bd04a2 0x30f217fc3570046 0x16045638a17097a 0x1c342448a0f0b0a) (w 0xaf4163832b0c7e 0x1c3c18b8773092a 0x8fc35d8b7707d2 0x188c1b482ff047a)) (q (w 0x37c33a80130642 0x1c1c1ab80230d96 0x313462c4037806e 0x1bd442a834b017a) (w 0x188a17fc0370db2 0x19d402e8061021e 0x1b641a580bd01be 0x1baa01bc2ff006e)))))) (q (q (q (q (q (w 0x19640a980d70146 0x19d40098107021a 0xbfc01b815101be 0x37c33a80130d76) (w 0xf4c56f40378d96 0x24641018ae51452 0x1224268834b1242 0xdc59884db099a)) (q (w 0x1eac53888628147 0x1ca217fc3d3108a 0xbfc1e0891d047e 0x134405186d90346) (w 0xdc59884db01be 0x1eac0968ade8147 0x4b613e8aad07aa 0x623280010cb1))) (q (q (w 0x16143fb85510b5e 0x1a940db81e104e2 0x153a0d1c7070696 0x68c09684e3073a) (w 0xd941a580df0172 0x98c549412d86ce 0x151c2a583770a0a 0x234c54184d7155a)) (q (w 0x37c00085af0b62 0xd94122834b0d4a 0x188a096c12d0e0e 0x16c413884d7104a) (w 0x1c1c37a8001025a 0x16cc12283650146 0xd2c35280df0b7a 0x4b601b86cb1646)))) (q (q (q (w 0x6ba0d1c03d00b5 0xf045f5801d14f6 0x745cc4263877a 0x41de83c117d6) (w 0x2c8c1a586a50e0e 0x37c01b85b30d96 0xf7400d88da8643 0x12245f3832b80e2)) (q (w 0x80c49285fb0bc2 0xda601b86cb1646 0x10c24482b512c5 0x219c0098369109a) (w 0x287453d83210d76 0x1c1c0008451020e 0x1b2c591834b0d4a 0x606f80370b66))) (q (q (w 0x1bd2190c06102a9 0x246457240018002 0xc2c3bf8adf0912 0x2c8c096800109b6) (w 0x1332000c0370d96 0xc44375412d90d2 0x1aec38d87ab0e86 0x13540ed8925047e)) (q (w 0x219c3658b230026 0xb02188c03701be 0x4c38d82b50f56 0x8c403c8b628583) (w 0x1f403a862304be 0x1b2c59186bb0582 0x436c80df10ce 0xc4424480a30e0e))))) (q (q (q (q (w 0x21a433042c1806e 0x2f9c1e081ab078e 0x29ec083815100ba 0x1a94129823108a2) (w 0x16f42d980130582 0x37c43386cb1646 0x1c1c00086d9006e 0x1baa01bc3110146)) (q (w 0x2051c3ef08e2 0x37c33a40018692 0x8c6015810081bf 0x1dda160c19315ad) (w 0x2ef2188c06503c2 0x95a1b4cb4716ba 0x29c42d7425788ca 0x3f212bc46504ae))) (q (q (w 0x23445a380c70052 0x71c5d3817911aa 0x219c22583f907c2 0x1e3408b8135025e) (w 0x1e042328971020e 0x163412b89e30b22 0x38407d438f806e 0x12945a381e703ca)) (q (w 0x1aac24484950716 0x219c10181c511e2 0x4d409789ed09a2 0x13843cb878d022e) (w 0x1e044f1838f06ee 0x16cc12b830f0682 0xdc2c684650b22 0x2d1c24a86aa825f)))) (q (q (q (w 0x27b41b885b30ea2 0x1e3408b886706e6 0x1e041878465025e 0x71601b858d0b22) (w 0xfd405780a90201 0xcc50782df0ef6 0x95e260837306e2 0x2d1c1c7c3db0d55)) (q (w 0xdcc2c6899f04ae 0x16443c0830f025e 0x11940e28bd113c6 0x267a1cec0370b1a) (w 0x921dac37304ae 0x281c4a88bf501ca 0x1a041fa802d0706 0x1aaa012c37306e2))) (q (q (w 0x71c5a38ba708da 0xdcc4cf802507de 0xe7443383b507be 0x4bc4f181c517a2) (w 0x9623280370b1a 0xda2016c1170905 0x5240a280590326 0x16c20a4cbb10b76)) (q (w 0x2472012c465004a 0x258c06382310736 0x5e40a481070f1a 0xb61b8802d10ce) (w 0x20541d084a50d8d 0x4e45828021003e 0x52c12280c90f1a 0x6541b5814515de)))))))) (q (q (q (q (q (q (q (w 0x28bc5d3802d0d82 0x136c36484d708ca 0x169429a80370b1a 0xab41538bb1004a) (w 0x9609783730aa2 0x16ec5ae84850d55 0x2ec429a80370b1a 0x965d38025168e)) (q (w 0x1c6c3c68a0717e9 0xdcc1b8845113da 0x1634232812f004a 0xb65a78025806e) (w 0x71a064c3710ea1 0x1e3435580c90c22 0x1e045d38179020e 0x119401684510b22))) (q (q (w 0xb601b858d025e 0x1644187838f0f01 0xb45a380370b1a 0x9601284650b5e) (w 0x9601287bb10cd 0x226a016c30b183d 0x4be07d80ff0746 0x226080808901fd)) (q (w 0x272080c4ab092d 0x138414b409d812e 0x4e616b8ae30a8e 0x2820a4c5b306c1) (w 0x20e422941c58332 0x1c640ab41c788a2 0x19cc2eb866c82af 0xa5e38e8b3a8463)))) (q (q (q (w 0x19c437881730c75 0x74e0b881d2855b 0xc2e5dd86390cda 0xda632185890c7d) (w 0xe3e59d85611899 0xe7633982530cd1 0x1bca1d1c1e713e5 0x156439d43b589e6)) (q (w 0x1b1c2c5870487a3 0xf762e6867887b7 0x69a1f4cc310c2d 0xc5ee442d8162) (w 0x1bcc38a8b6088d3 0x120e09485fa88db 0x120a242c07d1021 0x15141474483824e))) (q (q (w 0xf8454e448d86e6 0x16cc141449586e6 0x12fe214885c8507 0x14fc273c3e70a61) (w 0x9c416c836a8a7f 0x9562b182548a97 0x152a0e9c0e903a5 0x1184494454b8332)) (q (w 0x11d60c784748a9f 0x125a164c5d70591 0xecc52c449789ea 0x17262ab882a8ad7) (w 0x167a0b8c1710ed9 0x67c0f8459f8b9a 0x7c62b388b2833f 0x14022f0c5d10ae9))))) (q (q (q (q (w 0x2f0459d45018bb6 0xd5c011835e8bb7 0x17262c485c886bf 0x3421e8c5d107a1) (w 0xb4c00340d18b9e 0xcb457d45cf85b2 0x219433243318662 0x17ce08388fa8bc7)) (q (w 0x1094090838b0355 0x17de1f68b951122 0x224a2ffc745077d 0xf02062c0c50f36) (w 0x1cba30dc71b1286 0x162c3624637866e 0x1e3432646758df2 0x19ee22a845b08a2))) (q (q (w 0x14c2342c0430f6d 0x2efc362468797fa 0x2d345d086388d1b 0xa8615086928d1f) (w 0x19b234ec8890405 0x178c33b43dd87ba 0x46608c86aa8d63 0x1ae436b82c70e11)) (q (w 0x1b8e06581f08dbf 0x1b9635585670d8d 0x1b9e02f821b1269 0x1362376c0db1595) (w 0x2b6a26cc6690d62 0x94c26c46ef84be 0xc9436744d98ce6 0x114a192c7db0c9a)))) (q (q (q (w 0x1352387c4510fbe 0x1b52109c4cd0426 0xd0a38ac6d709e2 0x1c861518ba505b6) (w 0x1cbe355858d0d75 0x11c10780250685 0x1e5c26885b110f6 0x1cde59884e108c2)) (q (w 0x2cc42328ac90049 0x13442708a06804b 0x11441fc804713da 0x274c268473b8896) (w 0x1d4627085b10e87 0xd2c39dc4610e76 0x24b450d83770e6e 0xd2c3a847579662))) (q (q (w 0x11843cb8737008e 0x1cde59884e109a2 0x15f415188ef051d 0x2cc42a387570d42) (w 0x138c3908580851f 0xddc4cc8545091a 0x9439b87571662 0x1cd4252472191de)) (q (w 0x1c6c492848906fa 0x266439081fb03ea 0x2cc41478ba509c6 0x2e9427184d10e6e) (w 0x1b620fdcb31051e 0x5223a8c6c10b1a 0x5265a38ba70312 0x8fc0ff819b1589)))))) (q (q (q (q (q (w 0x52412980bd06a6 0x624377826f004a 0x13443a88ba7168e 0x4ac1a982028293) (w 0x66e53d8451008e 0x90c433805d0ed9 0x218405e41ff86a6 0x5ea0ffcba703fe)) (q (w 0x5ee01280130b1a 0x1cbc5d5819b03fd 0x2d1c0ee81d9057a 0x1d440bd8025036a) (w 0x5ee0fd82df05b6 0x1d5c2be85a30291 0xb7c15e87211756 0x6d40f181dd05b6))) (q (q (w 0x16140bd8b3103f6 0x16c20a4c7570e42 0x2e9c49d88a5153e 0x276c4dd83c70452) (w 0x136c3a8899906e6 0x94147814912de 0x5262d98b310e6e 0xdc40a488af0f99)) (q (w 0x27c435f417b8976 0x77410e8b188337 0x7fe2c586dc83f7 0x211428c81fb0b09) (w 0x7ee25d83731436 0x7ea137ca0f143d 0x286c2be417b82f6 0x52425d817b0a7a)))) (q (q (q (w 0x100438c869a82f7 0x11ac1d98c0283f7 0x7ec2be89f90a76 0x2fe458c428f8292) (w 0x52429d853d06ee 0x9e234dc28f097a 0xd9c11b820317c6 0x12f439e8bf916ee)) (q (w 0x114a13cc17b051e 0xf9c29887710162 0x1a6c2c0827906ee 0x80a13cc17b0292) (w 0x8745bb82371452 0x10040ab871906ee 0x5ec3d5817b04f2 0x1a451384c482f7))) (q (q (w 0x23bc3e64279836e 0xa3e3d58a1b0292 0x194c369817f0c39 0xe843da417f8302) (w 0x190c2c586328303 0x1a340c481fe8d37 0x286c2c2468d8d36 0x6dc14946ef91de)) (q (w 0x160c29884c50162 0xddc0e383e7080e 0x160e4be89f9090e 0xfb44488bb5083d) (w 0x27f4268891d1452 0x121c2c183b3075a 0x2d3423c458392fa 0x224444a8bed0242))))) (q (q (q (q (w 0x1c6452b891d087a 0x121c4fc8583084e 0x11540a485b312fa 0xa3c33a86ef02f6) (w 0x1cf61a6883a8e43 0x100420388dd1155 0x5ec0a4846b07ce 0x2af23a8c28f13f2)) (q (w 0x22445f680ab0162 0x247426883ed163e 0x1a6a3abc95d1256 0xeb43ab476385ba) (w 0x52439087510766 0x1a6c0b9873c8ea3 0x19c5f6475785ba 0x3b405d816300da))) (q (q (w 0x2d6c0a04767822e 0xd4c05e82530ece 0x189c34a811700a2 0x62c16f82d71076) (w 0x1d5c36e868d02f2 0xaf444685b302ca 0x1d431347578cea 0x27841b080bd04be)) (q (w 0x232434d425f8b66 0x162c12f86dd05ba 0x11ac3ab8011057a 0x286c38d86630cea) (w 0x1d441b883730dde 0x223422a81490b16 0x2fb20bdc17b051e 0x1dc229807b07e6)))) (q (q (q (w 0x97c0908bec84bf 0x97e0a4807700f6 0x16cc377cc3f0781 0x97c147867508aa) (w 0x1d463b186c084bf 0x29223abc18302fa 0x36410a868100ce 0x14407e814101ba)) (q (w 0x185c58c80310ece 0x62c22082df05ae 0x45c1a686c10d1a 0x5943ab864d13f2) (w 0xa3c33a817b04be 0x5cc3a8425f8e42 0x174377468d82f2 0x11c444880108ddf))) (q (q (w 0x5240cd8151020e 0x1c8412f883b0d1a 0x1bbc147817b0cea 0x1c8412f883b0d1a) (w 0x5ec22a85b30cea 0x5e40ff417b851e 0x66c06b88d10d1a 0x2da431341ff85ba)) (q (w 0x185a12fc6dd141a 0x162c360864d16d2 0x5b40bc817704be 0x4aa12fc14d0cea) (w 0xf1c1dc8057009e 0x5340ff825f0b7e 0x41c53d84e50cea 0x222a027c17b08a2))))))) (q (q (q (w 0xd340bf41ff86f2 0x7fc207425f804e 0x13c41d81230362 0x112c53d845107be) (w 0x44213817b0b76 0x2e6a027ca0f087a 0x7fe58c81491462 0x1f41e28379081d)) (q (w 0x5ec22583df0b76 0x2c6400881ff035e 0x27f20ffc17b14f6 0xa3e00182031392) (w 0x5241478895035d 0xa3e0bd845114f6 0xa3c1d78a0909a1 0x13c58c845103fe))) (w 0x283c21e842702f6 0x9f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241926258),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,14362820694),(9,16241279009),(10,8892371093803142553798),(17,1572993),(18,133053390495867),(22,139104395690160),(26,1049431081818857606),(27,16241868914),(28,1139544311153205436),(31,544755279439118145865691332752),(32,139103859089625),(36,1753174),(39,76171514091653731164823675),(42,62871706577759590912499848),(47,1139547611231649980),(49,563003285641101341),(50,139104395854000),(52,136904768463029),(63,693624717869514784),(68,65288783350142316842197135),(71,9297595910695604715549),(74,12953460790),(78,66498631664601462463430801),(81,599226755274964923006987788302),(82,85214231707662),(83,131956227571854),(86,4239479217460481894408915371786376),(90,133055068405939),(92,139102785249468),(94,1425454),(98,127008761372846),(100,118210990121095),(102,117658348617751),(103,950324398467506246),(104,563009333223759931),(105,4243021385370123362333),(106,16174669969),(111,16241279006),(122,36558171682005433899783182154179158156),(128,36574175502955779451183151),(132,4722659249284775665693),(133,13423304861),(135,16174424206),(136,1089976671128141934),(140,1116998273186873401),(150,8338504844198810353712),(151,66800678634040638034854036),(152,1139543212379472041),(156,9335174025160148033689),(158,121508719665298),(164,136905439527035),(167,17594266632214),(168,17594266632206),(169,17594266599438),(170,17044175241230),(171,132505983983792),(172,139102516641946),(173,85222285762590),(179,247715023881977881),(180,86871888756769),(183,79167052046361),(184,292764214429425678),(186,292759816382890001),(189,136904030240891),(191,105563586428961),(192,9335174031210549158072),(194,83572547919905),(195,105563317993505),(198,65288672696703320975310984),(203,66498041368780108440174737),(205,138550948356150),(207,30225064158939170161885194),(208,463901001410535466),(209,918828892453724301),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14228267150),(215,92918531571846),(216,95117554827398),(217,99515601338502),(221,132506721984657),(223,4169428061659701960721),(224,9039926980311222476850),(226,62871263855890825760309384),(227,138552156586138),(230,95668787273862),(231,126455112851590),(232,126455515504774),(233,105555331112985),(235,126458267328631),(237,1851531),(246,15168127150),(247,34760712756848120325087279),(248,463901001544753174),(249,90069032106221259437998118),(251,864744460943818784),(253,1085495068377948360),(257,837765199746654346),(262,1121528812729434317),(264,4612231017210392879163),(265,15168077992),(268,7674696810111240904840),(270,1450157),(273,770172164820566063),(274,9335169526511208628397),(276,132505379938449),(279,1121528812594897041),(280,131951999590430),(282,576527830231138359),(284,129756332171439),(291,139104932995276),(292,136352327991353),(293,66496823744058005826723980),(294,1139543210634641553),(295,65289705903524282327285908),(298,16241319991),(299,9187568535829147361433),(300,13423075485),(301,1121528813937164464),(303,5866767261103341756449),(305,14765654185),(308,4722911471757045719072),(311,1121523864255864985),(314,1163291),(316,76473745663680666926555317),(317,8855301948225745174700),(319,8855301946026721869968),(321,4538444013425616412704),(322,11031603344631304355874),(324,1116978473857392668),(325,1040440926806360202),(328,1094477525801844870),(329,102266662445202),(330,133053390684339),(331,8855473078960982540406),(332,133053390676114),(336,1139531664017686696),(342,1035914785915191329),(344,977349845126225949),(345,74962440810706742990766281),(346,73148535122020941823205399),(347,139104932995288),(352,65289410557456870878118033),(356,508960090381090833),(370,136351858401432),(372,950307905725718559),(373,1094506661450473502),(375,13758734506),(379,4612194960923368480800),(383,16980517073),(384,139104933011682),(386,136905574211810),(389,105563720712225),(392,139104395853993),(393,9297717507334311501850),(396,391843957598208031),(397,1121528813870096557),(399,1121529913448865973),(400,211686226661654545),(401,9187523502581048737944),(402,1135009371148263485),(405,8855477601807163842695),(407,537329149327595157081480634511),(408,1139535512979595432),(429,644062579161038879),(430,1121528813870227632),(431,35738154827808),(436,1135040157205880856),(438,16913399937),(439,14942313105852063088706),(455,1089941486756020311),(462,8855301933373747224606),(465,4726336291827668145193789743661209),(466,15436791927),(467,126455515504783),(469,37480722217142522764345388),(474,131948845203503),(475,9335174031208602861721),(479,118211459817607),(488,67078330392679),(492,72845344589573134576918664),(493,1135033562417815654),(494,138549069357086),(500,56220363535608104033181718),(501,549504033309073455),(510,1135041812513841332),(514,86865042743313),(519,531473140380483654),(520,950324398467506198),(521,4353868498943659786262),(523,1121528813870399654),(526,7933045819780329840787),(533,1089954680358510679),(534,806238351946498182),(545,4482848325663525781442146834940040),(547,1117012018358452376),(550,136905372278929),(564,126458199761035),(566,72541969292386527460245518),(567,436881601528569878),(568,391843406298734606),(570,8117283551094550700171),(571,14027432106),(572,576514084792107040),(573,576514084792041504),(574,576514084523606048),(575,139103052415004),(577,1089973924563828850),(578,14429839495),(580,16242229475),(581,127558852731046),(582,139104932765884),(583,309520977762821076142776508458),(585,833234654902837280),(586,139102651064474),(587,468430990793433135),(588,7342335626572483805222),(590,4612231017210392829981),(591,124807925784691),(599,9335169527061702738093),(607,4464643554371925893176),(611,614088687900872197106937569428),(617,563014832191553595),(620,614090802118986822883322626078),(627,134156727787698),(629,599235518769451343822939488281),(636,309521584070648515997811310680),(639,72541378640764859150745625),(640,302093037066712476841127903264),(641,9298280541962477576307),(656,4612235521359776063548),(658,105561304514670),(661,941357881747013664),(662,132506319282349),(663,1121529914053157038),(671,139104530112690),(677,869298093518168209),(679,1139547061408899277),(681,1116961434917298230),(687,136355684073591),(690,98967590625448),(693,133056813514957),(694,299617459219596615550576746528),(695,1103448436743397464),(700,9187564043775399035049),(705,5111783787710884040369988364091576),(711,1777868),(713,544971293066715168),(717,133056142319815),(719,4612235521360111829052),(732,75264635363109004216041640),(737,972895731240763542),(738,1121530462130839705),(739,711654509541597217),(740,563016481592983602),(741,7083941572658568880154),(743,869296444452053127),(746,837753101829955608),(748,211686776753045521),(749,594280737478681213076761428086),(750,544971292731113504),(751,126458199654534),(752,4464643552723128221752),(753,864777997994369054),(754,463901001410535438),(755,1044962122310992040),(756,1819522427433926714),(757,118211527000214),(758,78617161973782),(759,711649014735487006),(760,1139544862318362829),(761,85221747982367),(762,1035908187906162790),(763,8966158076145764130966),(764,103916332540050),(765,1089951383434608754),(766,8194393095520625958989047787683869),(767,118211728253063),(768,16174538897),(769,1080944184179867760),(770,702641815480746012),(771,1116972981198831736),(772,544971292731129894),(773,15436013664),(774,711654512695975969),(776,391843406298734618),(777,5903674262249538740366),(780,76473561092630749182853276),(781,15906537614),(790,1261710),(795,1139544311153041589),(803,508942495175229478),(816,15838961803),(817,133605160050889),(826,138550948356192),(829,6862792346496007905338),(831,80273610948662),(832,837749804301860922),(833,128107534688406),(834,114912388046987),(835,9003105598140916899991),(836,14429708435),(837,396364600662482975),(839,711654513232322591),(840,16174997705),(841,98968060395688),(842,1135006073687965820),(844,1040450275607920774),(845,1135009370880303128),(846,6862999541770848927915),(848,1139547609419415733),(849,9335174030106943537182),(851,9335174031760506552529),(852,576525631207882811),(856,1116998271307816990),(865,963872582959571002),(879,1117024661869035577),(881,3800277004654618075161),(882,126456320417850),(883,1139547611231649965),(886,64986551913254707258335368),(903,133055269519506),(905,133605160050886),(906,1080990367291924544),(907,1080969473349263407),(908,14832836817),(909,1646734),(910,131956831797359),(911,508932599234945041),(913,35667370426252419142180911),(914,1117019159009239136),(915,1117019161626460249),(916,6420237140058287759494),(917,13758505102),(918,13758750865),(919,133053390217270),(920,133606233923782),(921,119311441690777),(922,95668787273871),(923,133054665801851),(924,8855148803293056737310),(925,76473745659164423250985134),(926,1135013221452701726),(927,716156463526002742),(928,15503310983),(929,1062953428391936138),(930,14228791441),(931,1139544312226742453),(932,307042076661049923723839471650),(933,616567590663161096973105914056),(934,623994321104969183787210891296),(935,1302574),(937,126458199482487),(938,136354878636151),(940,16644751479),(941,16644882551),(942,105563720646689),(943,562985691509030944),(944,1135043461982691513),(946,118211527385238),(948,98416425255046),(950,247715573772001294),(952,102266997989522),(954,4612230989720387510304),(955,139104396050640),(956,76472675527300427052957836),(957,1121523864993988761),(958,1139547611231568050),(959,16980517090),(961,4722659247085215539225),(962,12952387614),(964,133606166700233),(965,132506990280849),(966,86322065752122),(967,1134987379708313724),(968,864771402066083904),(969,80273610948704),(970,15503909072),(971,16980222106),(972,4464621008333423632416),(973,127008760782983),(974,118211795427475),(976,9298276039463033086162),(977,963857192078991494),(978,117658348347422),(981,16980353224),(982,136353803870262),(983,1121530462063755417),(984,136352327532601),(985,563016481593065532),(986,1139547611231617208),(987,14027391130),(988,1094498968359354514),(989,16979845277),(990,864778549428609088),(991,136352327721024),(992,16643973216),(993,9335174031206992150696),(994,127008761045127),(995,133606502359210),(996,9150301218122102784120),(997,118211460276366),(1000,16913465473),(1001,16644964481),(1002,576523981604839483),(1004,16644055094),(1008,126450280030247),(1009,7563885732483294199948),(1010,136354877939814),(1011,544999333096251417),(1012,132505111175335),(1014,8486340030308973068315),(1015,7083941572658568880142),(1016,80274080784430),(1017,1548461),(1018,1135039063399211180),(1019,131955691233424),(1020,127007552839815),(1023,517946946456313882),(1024,6494024117452704669832),(1025,972895731307823254),(1026,136352328261805),(1027,7084382987553988771984),(1028,8854941606369753817114),(1029,508960090112655377),(1030,118211661627592),(1031,68611041800172726217302071),(1032,14429569159),(1033,65289669010057027776749704),(1034,544997684567400496),(1035,4353949547791886106646),(1036,8892285521011907362985),(1037,8596759265629327753272),(1038,837748149664858128),(1039,9298275992726473170974),(1040,80274080784414),(1041,455612715245090992391564951686),(1043,114359343890567),(1047,87421577379936),(1048,544983387358937113),(1049,133605831139506),(1050,133605831139509),(1053,1135009371282956318),(1054,74959230563730791508213790),(1055,1116976274834137143),(1056,64383048328715367900954771),(1057,774713154689261711),(1058,16174973137),(1059,136349911801884),(1060,4501523500381562552346),(1061,127008157278374),(1062,15167873163),(1063,1094498968694898834),(1064,1121528813870317752),(1065,436884901741330463),(1067,139104396001450),(1068,37783470306985980824322080),(1070,4464643554371925901368),(1071,38689795687284129957158959),(1075,1089973375009251358),(1077,16980263112),(1078,14429667475),(1079,14429937811),(1080,4058747597217511890958),(1081,4353683833214512390169),(1082,76472675437228434505547921),(1083,995405481697574976),(1084,132506655056077),(1085,139104060407989),(1086,810742502202146832),(1087,9335137963375833579550),(1090,1116978479696125980),(1091,1094506666081501295),(1094,1135039059975954544),(1096,16309215386),(1097,15503909006),(1098,13959913611),(1099,7084252354570109820987),(1100,9187446934790850674869),(1101,121510599164104),(1102,995413729243439254),(1103,139104530301141),(1104,118211594494102),(1105,14362001441),(1107,118211594076295),(1108,74054565611136138632970388),(1109,9187577558973267247304),(1110,1040455772025503878),(1111,139104395927756),(1113,4353895502396998934550),(1114,5903674262249538699403),(1115,8486186851289478258712),(1116,4243142982560129671199),(1117,138554573078675),(1118,13288857739),(1119,133605160050838),(1120,1080990366889271354),(1121,133605831123098),(1123,553978492321464352),(1125,136905573990569),(1126,648548036309671951),(1127,7859033637662647066764),(1129,139102986543292),(1131,76472675473257231524511897),(1132,563017031550353505),(1133,127007620407462),(1134,134156727935186),(1137,1085497268139204777),(1138,1121528813870252208),(1139,265729972281516054),(1140,133605831123122),(1141,127008022642835),(1142,900821639964467334),(1144,16980394189),(1146,4501537039220809932831),(1148,1085494517749383337),(1149,78617229123610),(1150,1103501218603802792),(1152,1139547610761625781),(1153,4464548950739385712671),(1154,55616491349509745386070151),(1155,1139547611231781064),(1157,1121528812863496361),(1159,9187577559523492823249),(1160,14563532854),(1162,508942496047685664),(1163,1044962120431968425),(1164,1085497268072095913),(1165,118761685926023),(1166,1704071),(1167,133605428011155),(1168,1139543762806513837),(1169,14430126215),(1170,124257297612938),(1171,563014832325795950),(1173,126458200195272),(1174,1777877),(1176,616564265231199967617458257975),(1178,1139547611231781084),(1179,1121514518809747640),(1180,1121529364297031849),(1183,8375353294700285845542),(1186,136354006221005),(1188,1049465171377447046),(1190,10604175390),(1193,1121529912375025817),(1194,14094393483),(1195,563003285641371677),(1196,4464580493531110973495),(1197,127008090284242),(1198,16309387495),(1202,118761685434503),(1203,576527829895405623),(1204,9187573055923462799573),(1206,576527830633791543),(1207,139104932995265),(1208,16979828890),(1209,4169432588351288246319),(1210,544988887132012576),(1213,1035947225669755014),(1214,138554573078749),(1215,1135040712868159692),(1216,138554573078732),(1217,38219199569457789008807764962986541190),(1218,569517707961641409315949715604),(1219,1163335),(1220,716158662817660982),(1221,869293696008462390),(1222,4612230989720387518496),(1223,563003285104230429),(1224,1622031),(1225,1121515068766822581),(1226,8154420235271450837128),(1227,1802267),(1228,1139547610761756872),(1229,698105774689484831),(1230,139104395952309),(1232,118211594018951),(1233,436899747295928349),(1234,972895731106177177),(1235,8375371313497579864114),(1236,70427898814747242860322966),(1238,16308986003),(1239,9187573055923462799534),(1240,7748434220419281494070),(1241,1085494518957662409),(1242,8375371313497647243314),(1243,1121523315976626377),(1244,132506990485703),(1245,132506990485680),(1246,16980222139),(1247,9298276039463368556754),(1248,1044962121573015718),(1249,1139544311555596466),(1251,16175087821),(1252,16309346474),(1253,16309256407),(1254,8892199941622528737425),(1255,810742502202245148),(1256,97318457368710),(1258,133605092466827),(1259,14765482123),(1260,4722803379867624931353),(1261,1121528814205796553),(1262,5903674262249740050567),(1263,127008761258150),(1264,508942495779250208),(1266,1040450275608019079),(1267,4722875425365692776465),(1268,1139544311555645621),(1269,63475173277808086433841299),(1270,133055672664276),(1271,1135039062660972731),(1273,534854176828936409132123234440),(1275,1139543211708489904),(1276,14832697501),(1277,13423059098),(1278,126458200195277),(1279,76171514204273961841918163),(1280,1080962878159519856),(1281,132506722082961),(1282,139103389253832),(1283,136903762043084),(1285,1017926228211253403),(1286,1134993977985957921),(1287,136903761952921),(1288,9298280542513307295960),(1289,76171514204273961841959128),(1290,98967590600758),(1291,9298280542513911234761),(1293,1777865),(1294,16980345005),(1295,1121523865061171353),(1296,120960373203091),(1297,9298276039463032750258),(1298,1139540462862344349),(1299,139104933011687),(1300,13960044683),(1301,76171514204273961841918164),(1302,1135041812513849533),(1303,139102986281117),(1304,1121529913381609641),(1305,1044962120431968431),(1306,7084346957107501006992),(1307,15503450247),(1308,864778000343506977),(1310,436899747228819481),(1311,837756402579759239),(1313,12416606363),(1314,1139547611231625431),(1315,680096872194629658),(1316,53199119357155448965939336),(1317,968361341193633816),(1318,1121529911972421813),(1320,16174940333),(1322,1121529913381937353),(1323,126458401571024),(1324,133055672664269),(1325,11744493598),(1326,864793391291850816),(1327,14765727957),(1328,9335174029561080512725),(1330,8596714223584733315110),(1331,1139547611365736648),(1332,139104597057709),(1333,9187564046524178145489),(1334,98967926169768),(1336,2007253),(1337,13288988811),(1338,9150666051479267508390),(1339,16174973126),(1340,133606166700245),(1341,1802387),(1342,15436013683),(1344,869298643206905910),(1345,139102986313901),(1346,6862891410292029530143),(1347,4612194960922563051549),(1350,544755278406032920444406988938),(1351,391843957598109727),(1352,869296444452053046),(1354,127008761372838),(1355,1116991675178483832),(1357,13959831691),(1360,16174883014),(1361,1085497817962438868),(1362,13423394970),(1363,126458199654539),(1365,136349643120727),(1366,1089970077414260850),(1367,837768498281513018),(1368,810742502202261534),(1369,864790096045736000),(1370,133606166544550),(1371,133606233923750),(1372,65289410570967669760229511),(1373,139103389049005),(1375,139104396050608),(1376,9298248963432396005392),(1377,1139547611231781052),(1378,435806883542358030672054009992),(1380,14765236363),(1383,119311106187418),(1384,4722911475606074622008),(1385,1085494518957547689),(1386,8892141388778314014750),(1388,65289410719586457463455889),(1392,1121528814205984944),(1393,1139547610761617589),(1394,1139535513248047272),(1396,136353804386393),(1397,139104597450940),(1398,7121294485151041167390),(1399,626464157735231702525732356240),(1400,8892199937224012447774),(1401,127004197142558),(1402,86869069840414),(1403,76171477310752275358351477),(1404,896308694488260742),(1405,124806650757288),(1406,900812294585450633),(1407,869296444452053111),(1408,562982392370028573),(1409,8855148803289835233310),(1410,65288783476248604570755208),(1411,98967590600871),(1412,15503581319),(1413,133605160050823),(1414,869293696008462448),(1415,9335169527061367193780),(1416,995413729243398294),(1418,138555109113975),(1419,74959230550247482564509726),(1420,9297996781647895527547),(1421,1040418383730794526),(1422,9298280542513239957673),(1423,133605092581515),(1424,37783433413509929845137437),(1426,9335174027362258354361),(1427,1085497268139204793),(1428,4058499894839288782865),(1431,1139547611231748280),(1432,138554706968699),(1434,549505682912428129),(1435,98967590600800),(1436,1035926881885814886),(1437,70376932425838),(1439,1135040161366761595),(1440,1121523315305357481),(1442,711652310518341665),(1443,1089973374606598168),(1444,126454038716440),(1445,128108608643280),(1446,711654513232846881),(1448,1139543212379611305),(1452,56825306493165181198278795),(1454,9150422813660022513722),(1458,86871620321313),(1459,8560329705971848167591),(1460,869295894763380881),(1462,797205857883873312),(1463,698111270704111638),(1464,1121530463808970936),(1465,75264487757631218289139880),(1466,562985691509096480),(1467,16174915754),(1469,576529479699906619),(1470,1117019163908300858),(1471,562982942729977882),(1472,7121285486749087408273),(1473,1121529912375124149),(1474,76171477058538600523563058),(1475,14094147731),(1476,127008090284182),(1477,15168135307),(1478,614061785242768743040991707167),(1479,7121294487350735511648),(1480,124254612963462),(1481,1135024762096869462),(1484,1089992065364836466),(1486,1135039055748030576),(1487,1135043453794582643),(1489,131956831281248),(1491,133053390217312),(1492,1080966173405634672),(1494,1117024663345430617),(1495,1116994970424639603),(1497,1117010367815032890),(1500,1117024664419237999),(1501,864778000075071521),(1504,8855473063568490938479),(1505,133605495578802),(1506,13423059083),(1507,1139528917453430938),(1508,6641602569793717756041),(1509,15168037003),(1510,1139544310817661106),(1511,56825306493165181198278796),(1512,139102315061402),(1513,8486367051903113371681),(1514,58034269170230913495998497),(1516,1139547059998621724),(1517,9150679567770338803846),(1519,7084401006901038776476),(1520,133605830647955),(1521,16174424203),(1522,47153494035810483368894497),(1523,1089973376083148935),(1524,14765252747),(1525,14765654155),(1526,9799024774),(1528,38688024552121536008626193),(1529,15168315597),(1530,118761685377159),(1531,9187573055923462799541),(1532,132505983885485),(1534,102266997989527),(1535,131956831346800),(1536,576527829895536695),(1538,105563720744993),(1539,8966135552100313743546),(1540,3894655970672827581642032573849633),(1542,1116963084520243296),(1543,1116991675178483841),(1544,9150670534185087017089),(1545,1035907082286850064),(1546,85214298890254),(1547,1080990361922691111),(1548,1080949679992610849),(1549,72540013721324890240704544),(1550,86865781112865),(1551,139104395788476),(1552,1531950),(1553,16644980855),(1555,265729972281516046),(1557,9187564032779745763501),(1559,1581102),(1563,85214298890262),(1565,73146432067095200283426848),(1571,1121528812326690992),(1572,1121528813870252205),(1574,16241320050),(1575,720663361889681553),(1579,576527830432489519),(1581,720663362091008142),(1582,1089941486756053102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f40db88450b71 0xb5c1d7814912ba 0x24745f581b283ff 0x283c02781ff14f6) (w 0x13e0bd8441087e 0x7fe50d892d0889 0x7fa147c53d0609 0x189a027c04f081a)) (q (w 0x420ffc6170b16 0x5ec0a4804f1396 0x19342c5865c809f 0x129c0e581a6881b) (w 0x27244bf884d1416 0x72e24387310962 0x2f441d81770bb1 0x2fb403e807b03fe))) (q (q (w 0xef41e287450cea 0x7430d874a888b 0x11a42228bed06fe 0x112c1f3804f1396) (w 0x5ec53d8451020e 0x6cc58c401d8292 0x2114528891d04c6 0x11444e58469003a)) (q (w 0x5ec22583e714f6 0x76c145401d8292 0x7424389c90396 0x5ec53d84510292) (w 0x9c0c880fc803b 0x72e1478212809f 0x1eec22580cd0821 0x1b9c16d83430b76)))) (q (q (q (w 0x283c21381b700be 0x13844658a070022 0x5ec0a48539126a 0x297c1bb4263803a) (w 0x232c1318b2f0742 0x52429c893509c2 0x9e2131c01d02f6 0x1f0c15180690302)) (q (w 0x24d402f84db04c6 0x5240bd801d0dce 0x1a625585e0803b 0xbcc01d8205033d) (w 0xd2c185403b85ea 0x5ee0138a488293 0x284a0c0c4f50a49 0x14620cfc4b103f6))) (q (q (w 0x8f405e42059036 0x40c15280fc847b 0x360ee800c84c7 0x232a0d1c1a3013d) (w 0xa2e3e182798a72 0xa962e482870c95 0x1892179c1830ded 0x83217ac6f70316)) (q (w 0x2114623420d86ea 0x290c2c0437f86ee 0x14ec1f3892d0a62 0x11161e988450f6e) (w 0x1422234c061184d 0xa8c3e143918722 0x17e02f87b504f2 0xe2253c48717c1))))) (q (q (q (q (w 0x60c31a403988ce 0x22ba233c6290c72 0x147c43944e58a9e 0x1ddc36b84fd1676) (w 0x15d429b84a90dba 0xf1c21980230fce 0x74c219802308fa 0x92435686db0c6a)) (q (w 0xe1421b8a7683a7 0x48422944fd9712 0x2f228fc7bd07e6 0xfb44d0454f80fa) (w 0x19a402e87ee8aeb 0x15d62ba86d10a3e 0x147c2ba80710eb9 0x10c08d87908aeb))) (q (q (w 0x16ee2ba84530b73 0x1e44035875d0fdd 0x15d402e85bb07e6 0x11c22ddc51f0cd2) (w 0x19a402e86ad180a 0x1b4228fc5bb0a3e 0x167a2ddc51f1122 0x115436986dd063a)) (q (w 0x14d450d844b0f56 0x2ac3608531117e 0x1e4432781270162 0x15d42dd80430b72) (w 0x167e28f86d107da 0x162c50d88770895 0x49c05586c1117e 0xfb42ba80430f22)))) (q (q (q (w 0x22442cf851f0da2 0x17a28fc51f0da2 0x79c01a405f8dce 0x1a641c28a72806b) (w 0x29e43c483768aeb 0x1b406e81628b3f 0x28fc4fc844a8b73 0x16ee1b9862d07ce)) (q (w 0x3f22dfc42912e9 0x10a420745e187f2 0x18840308672881f 0x86610c83448d1b) (w 0x51a34cc019104d 0x1b4602b821f0766 0x25ca2f0c3ff0bc1 0x28a426846ef84a6))) (q (q (w 0x2bc05584528e43 0xeb41d9851a8e97 0x1d4612a8b3a8a37 0x9fa3abc4f11801) (w 0x15b41f5427f836e 0x1d8e2ab89268adb 0x1d9e25181e514e9 0x15d627885750ca9)) (q (w 0xf7c1a782a50c99 0x1d8c27986490896 0x15d2152c65b08aa 0x192432a8b8901c2) (w 0x194459d84f309e2 0x174421388850852 0x194c2c4865b0aae 0x15d427c8b3a8aeb)))))) (q (q (q (q (q (w 0x155c2e88653054a 0x1682152c65b0b12 0x181a27cc5cd09f6 0x213a27dc0e501c6) (w 0x22442fb8121024a 0x13ec09184528aaf 0x15a402483ed0aae 0x15743ad8563189a)) (q (w 0x454033816289f7 0x157427d86768aaf 0xd4c1c589d08aeb 0x281a2fbc731156e) (w 0x13ec2b4804910f2 0x17de25885f68c93 0x25a42fb884511c9 0x15a402484fb0c92))) (q (q (w 0xdda27dc563189a 0x281c4b485f794aa 0x2bec20b464986ba 0x9b41aa4417960e) (w 0x2fdc0ee841704c2 0x121c626465190a2 0x2d9c25147638ac6 0x313432484b10ec6)) (q (w 0x128e2b480490ac6 0xa6c29884151465 0x98420b853d16e2 0x192432884a304ca) (w 0x31342b480490962 0x128e27d82e70ac6 0x19263df82771719 0x17c428689c106ed)))) (q (q (q (w 0x2a5c5e6854110f6 0x2a0c132823b0542 0x9cc31b8a968477 0x8ee541823b06aa) (w 0x1922150c1eb09a9 0x8ec58a82a1091e 0x31342b480490b82 0x128c33b82e70ac6)) (q (w 0x1d8c12284fb0aba 0x1eac3d0423b817a 0x158c626823b07da 0x1243b189b30946) (w 0x20d454b423b8ad2 0x1d8c11d826504c2 0x158c62685690092 0xbe211dc55d0946))) (q (q (w 0x2f84227426183d6 0x15a402483ed109e 0x1d8c1738563189a 0xbe411d815685f3) (w 0x211c23787c08477 0x1c4c063838113f2 0x13ec33b823b117e 0x1242ae84a305f2)) (q (w 0x8ee2b18c4d0ad2 0x19c45a4843d1349 0x1242b3816d02fa 0x3217cc75b0ad2) (w 0x276c28c85f5042e 0x15f41538b0b13aa 0x27e425d89370872 0xbe4378400d87da))))) (q (q (q (q (w 0x10c09542178ace 0xf04229874b02c2 0x123e00683ed117e 0x123c21384790de1) (w 0x16d40068655042e 0x8ec3ad856705ce 0x15a402483ed08aa 0x31342228563189a)) (q (w 0x3611d875b0ac6 0x14ec20f86870b01 0x8ee1bb821787c6 0x294428b82390405) (w 0xf8e1e78b7709ba 0x122247c4bd0af1 0x158c62685691396 0x22542fa400d801a))) (q (q (w 0x112c229874b075a 0x22fc585866306ee 0xbe403144a387da 0x1c144e589f90caa) (w 0x128c2138439148a 0x15a402483ed0eb6 0x159c3788563189a 0x2ff42c1844a80c7)) (q (w 0x14ec53088bf0a62 0xb9c0318373086a 0x1241f6875b001a 0x18e2b18c4d0ad2) (w 0xc1217cc18f0aad 0x1ee420a84a10aee 0x6d42bb85e68943 0xfc426a820311ba)))) (q (q (q (w 0x1bda250c4a10012 0x128e35986391062 0x317227dc34f006d 0x30ea2abc6a509e6) (w 0x436c82d10312 0x159e48e8b9885a3 0x2f8c23c857988aa 0x1b640c4802307ae)) (q (w 0xb4438384330002 0x6240fb42d18c7e 0xef20fbc0010db2 0x12c4380849706f2) (w 0x123c35d83230952 0x22ea24bc0010d4a 0x17a424485fb0b22 0xdbc3ca8a9b123a))) (q (q (w 0xf1c24b87070792 0x10ac21886eb08f6 0xb9c0fb8427085e 0x8c37d86e1003a) (w 0x436c863f0312 0x155a0fbc2d10e1a 0x21b2168c0010046 0x2f8c1df85fb0906)) (q (w 0x7dc168870707ae 0x7dc51e86ea83ef 0xdc00086d90c7e 0x275c1eb856683ef) (w 0x13ac0fb8455006e 0x18fc0c486a50d76 0x44201bc0010db2 0x6245f841118002))))))) (q (q (q (q (q (q (w 0x1a9400080230db2 0x18fc01b86230d76 0xdcc1be8a76806f 0xde01b86f483ef) (w 0xb463db81070bb1 0x17841e4c0210789 0x1d14215c02700e2 0x112c53d85670bf6)) (q (w 0x1bd2217c03713ae 0x115400080130a56 0x17ec05184528863 0xad423744978906) (w 0x434244815100ba 0x4c37a86cb03da 0xaf442942b58d76 0xe241c383ff130a))) (q (q (w 0xddc21884830896 0xf141e0862d0b1e 0xdc37a871b0e56 0x1a9400086d904a6) (w 0x1ac24b4431856a 0xad4218805d00e2 0x27ba15ac0130d76 0xf5423283bd0b36)) (q (w 0x94085842f06e2 0xad432c80370326 0x31342798b3b09ee 0xad600080230d4a) (w 0x20c217c9f90285 0x64c05d80fd0582 0x3d60c980f48863 0x13f437580d70d75)))) (q (q (q (w 0x13d43808037018e 0x125e15a87070d4a 0x54a275c0db09f9 0x1a940098227092e) (w 0x8c2bc8268892f 0x1bac37a80010026 0xf5c3fc85fb09d6 0x161227bc03717c6)) (q (w 0x283c556857d054e 0x11341068c490962 0xf5c3fc85fb09d6 0x1a9427a870117c6) (w 0x240c35d44eb806e 0x1bd424b84eb0e1a 0xad438380010db2 0xad427b8706892f))) (q (q (w 0x136c21881c689d7 0x271c26684830b1e 0x1d2c2758489124a 0x2f8c1e0891d0bf6) (w 0xf5c15a8707006e 0x114a218c2b50e0e 0x1c1c1eb891d0906 0x10c4386801d056a)) (q (w 0x17ea088c4970222 0xf0448e805d0146 0x1aec00983d717c6 0x28e08882b50e0e) (w 0x4c35283d305a1 0x2e22088c0a30c46 0x27b433085fb01c2 0x115426b845114f6))))) (q (q (q (q (w 0x202c164885f084e 0x1fdc279812d0912 0x8c1e381110e0e 0x94401b80130dea) (w 0x28c31180010db2 0x82438f40378d4a 0xe441fb85970756 0xf3440582c910be)) (q (w 0x27ec0e3411184a2 0x225424484db03ee 0x2045bb84d509a2 0x1c1c1e0891d0e52) (w 0x31343708b3b0222 0x4c37a80230d4a 0x188c0a680010db2 0x1c3a000c0370146))) (q (q (w 0x1e540408009112a 0x13d438083c1123a 0x53435280370002 0x1d22000c0df0146) (w 0x13ec00040138752 0xde0f089168003 0x28e25585d115a1 0x18c206fc69b1675)) (q (w 0x2ad400041118ea2 0x8261d28b3a825b 0x211dca070475 0x1cc31642518602) (w 0x2d141ab8467022e 0x1de20c2c1850c72 0x1a6c08842b588ca 0x44632185cd0692)))) (q (q (q (w 0x37e32185cd01bd 0x121c32084a1180d 0xfb406f8b490aba 0xd241a586310222) (w 0x4461eb879481bf 0x13cc27a863d0c76 0x37e1a5862f01be 0x112c231845f0bed)) (q (w 0x1574320825507da 0x212acb490c62 0x25bc31e43019066 0xe462e985d70c82) (w 0x272c5a38c570c5d 0x16c41c884db0c7a 0x95406f8465067a 0xd34315868f16ca))) (q (q (w 0x18d431c834b0692 0xe4432140df830a 0x175c35942558b9a 0x95431c43918d72) (w 0x18940bb86f684ab 0x1f8425143a98cee 0x1874030846c8757 0x173434a43cd8fc2)) (q (w 0x173438243f7966e 0x173430e44318de2 0x95401144678c4e 0x1acc2e686be84ab) (w 0xf0e02e83c28907 0x125e36285cd0d9d 0x128632e85cd0ca5 0x303a251c5330001)))))) (q (q (q (q (q (w 0x13ae011833b066e 0x13de36485d70d89 0x13ee32b85d70ca5 0x13f650085d7166d) (w 0x18430e85d70d19 0x175c37f452b8462 0x14ac61345338de2 0xd3433244fb89f6)) (q (w 0x155e2da88b28a57 0xdac0f08a6d09a1 0xdb42a385a30b4e 0x12222b3c5810046) (w 0x2fe426683f71706 0x214425d837709ba 0x101c2b3896f1216 0x13322b3c5810046))) (q (q (w 0xdaa2bccb830912 0x15e41fb826d0fe6 0x2144011890b12de 0xfdc4c983768b07) (w 0x12ec2c184df09ba 0x160e011896f1216 0x169427e81e106d5 0x7861b6802309c6)) (q (w 0xcec19e83a309f9 0x151c2a281e10b62 0x16042b3858306da 0x78601182dd143e) (w 0x12e42d5871913f9 0x283c270843d0aee 0x2cbc39d43a386da 0x283c16e84fd0746)))) (q (q (q (w 0xdb411080230692 0xcec10e836a8747 0xe8c19b89008acf 0xdb450784e10ace) (w 0xe8e0f0802305ba 0x10f41d1820d141d 0x13ec11841e183c2 0x5941a4834d09ee)) (q (w 0x8c0f081950332 0x119c23484a08747 0xe8c4b783dd092e 0x7840b28199032a) (w 0x6560118349069a 0x2e0c4c98a1706ed 0xf5c233419992de 0x14ec27341e180c2))) (q (q (w 0x155c14082870002 0x26ec57083770862 0x6641fb826d09be 0x32c1a484971216) (w 0x25bc241834d07ba 0x6660ca82550046 0x8bc0f0816f02a5 0x12442bc83f71856)) (q (w 0xd341ee80cb1216 0x954011896f0906 0x66426e8375032a 0x10c44d78a2a82df) (w 0x25bc0cc837502de 0x179a0b7c2210046 0x16d42d9857d0382 0x2c920ccc0231682))))) (q (q (q (q (w 0x234a0e0c02306c6 0x1a8427e833b0f56 0x2d041b884e10382 0xd2427b82870332) (w 0xe441b68a270002 0x706110802302de 0x15144c98a6909f9 0x6640e084b706ee)) (q (w 0x289c5a08001050e 0xd2427b836d0442 0x666011816f0722 0x160446582d509f9) (w 0x7061b6802314d2 0x70429c88170001 0x32c0cc85330386 0xe441b684f70462))) (q (q (w 0xd341a485b502de 0x5be0ca82550046 0x9541c886e30461 0x14cc4da85e68333) (w 0x14e400082870332 0x13f453485350aee 0x5bc11085b50b66 0xd341a484f706da)) (q (w 0x6660ca80230722 0x16bc1d084e11135 0xcdc2a3857f0b5a 0x15fa0e0c02305aa) (w 0x203c26640418082 0x14d429c85a30002 0x13dc2da85b30082 0x7040cc82db0722)))) (q (q (q (w 0x8c1a4816f06da 0x16cc4da84cc8083 0xd2427b82870b6a 0x27b2117c0230722) (w 0x411784e1140e 0xdb429a84030a72 0x2117c04102de 0xa0414383a38efa)) (q (w 0xddc0e183f90576 0xe8425c84e10a66 0x104117857f0b56 0x32c0e0819905b6) (w 0xe441b684f70462 0x8c1a4834d0b6a 0x1060b7819504aa 0xb545b888b30861))) (q (q (w 0x449c828707ee 0xf7406584970b6a 0x9544b78483069a 0xd2402084df032a) (w 0xb6c1fb41998046 0x706011831f0afe 0x167c0e0850b14ad 0x137c26e8a070332)) (q (w 0x8c020896f02de 0x5944e68b648333 0x16dc2da8a648383 0x121c21881c30902) (w 0x1044b78483060a 0x2c9c2bf422f8046 0xa1c2ab42318046 0x12c411784310002)))))))) (q (q (q (q (q (q (q (w 0xd2424b81990462 0x120c1a683dd0196 0x954011804112de 0x7040a94199832a) (w 0x1454289836503c2 0x8c1a683dd0196 0x10c20e0c2550906 0x8cc0de81c3094a)) (q (w 0x91428783950786 0x70426e825b06ee 0x6642bd84030aee 0x5bc020896f0906) (w 0x10601185b7032a 0x8c5a884eb183d 0xacc02087d10fa6 0x9b42038c0f0e8e))) (q (q (w 0x13ac2d8802d15d6 0x1f4426d802316a2 0x1f4a0b7c0410fa6 0x65602087d10efe) (w 0x16d45728a6511c5 0x1f4c3e884db0b6e 0x1043ec87e50386 0x5bc0ca84810046)) (q (w 0xb43a38c108333 0x5bc0ca84890332 0x1043e987d109b6 0x8e0118c2f0046) (w 0x5be3ad80419676 0x105a0cac02316f5 0x4120cccc4917ee 0x61431a41c183ca)))) (q (q (q (w 0x826011820883c3 0x3fa117c02312cd 0x2c14060839f15fa 0xc5c3ff4231836e) (w 0x26fc2a188dc84ab 0xa1c15f803a8567 0x8c11a403b83aa 0x8d63e3800083ab)) (q (w 0xa3a1b6c0230d51 0x8c4b6428f890e 0xe561f680008723 0x2146c28d0001) (w 0x150400043a18a7a 0xf7629880008787 0x15321f6c4870001 0x14742a843f78a3a))) (q (q (w 0xa4614880008807 0xd8220bc5290001 0x8c23e43618046 0x119e01184788863) (w 0x15ca234c5390001 0x8c2b844798046 0xf9e1f3800088fb 0x21fac51d07e9)) (q (w 0xfc400043f387e6 0x120e011850687e3 0x1412243c0230b41 0x8c2ce44918046) (w 0x11ee011847a892f 0xa5214cc51d0531 0x14ec00042958a3a 0x139e01185088943))))) (q (q (q (q (w 0x1222275c8910001 0x230c00044898a3a 0x13ee49a800089ef 0x227ec9bf0001) (w 0x23a400045058e62 0x142644f80008a0f 0x2285c51d1425 0x14744f645298e26)) (q (w 0x14ce4d680008a63 0x229cc0230fa9 0x247c000453b8cc6 0x150642780008a7b) (w 0x28b2182c3050001 0x147450845438a3a 0x154628e8ac08a9b 0x22abca230001))) (q (q (w 0x147425745679616 0x15c628e8af6895f 0x22b9cac30001 0x147458745779386) (w 0x15ee28e8b1c8af3 0x22bfca4d0001 0x2c7c00045838f72 0x166e48380008b2f)) (q (w 0x22cec9e90001 0x289c00045a18f6a 0x14be29780008b4b 0x22d3c9c90001) (w 0xbac00045ab9462 0x16ce011883c85d7 0x157a2dac8870001 0x2374000455f8a3a)))) (q (q (q (w 0x173601185da8b6f 0x24822e8c51d1661 0x147459f45d38a3a 0x176628e8ba68baf) (w 0x1fa2edcbcd0001 0x14742b5407f8046 0x17a65ed80008ad7 0x2f9a2f8c51d10cd)) (q (w 0x2f8400045f78a3a 0x188e28e8c228bf7 0x24e2312c9cb0001 0x14744ff462f8a3a) (w 0x190601187828c7f 0xff2324cb830001 0x8c08443fd8a3a 0xede1db80008213))) (q (q (w 0x2762328cab70001 0xc7c00046598046 0x198628e8a58863f 0x9a212bc51d04ad) (w 0x8c1c742698046 0x14741b4438f8a3a 0x14fe29f800086d3 0x1c3a331c0230e99)) (q (w 0x147439b46878a3a 0x1a6e37380008d1b 0x2145c28b0001 0x147439746378c6e) (w 0x1a9601189e68d43 0x3032102c0230409 0x9e400046a98046 0x9628e802484f3)))))) (q (q (q (q (q (w 0x235dc9d50001 0x147439d4445888a 0x72e0e580008d97 0x67a01cc0390001) (w 0x129c000419f8a3a 0x167e2cf8000894f 0x1d5a28fc51f0001 0x8c62b46d98046)) (q (w 0x8e01182968dc3 0x202fc05f0001 0x22fc0004217842e 0x2d628e80b4852f) (w 0x13922ddc5bb0001 0x2f0c00044e58a3a 0x8ee11d80008a3b 0x2371c7470001))) (q (q (w 0x254c00041998332 0xace15980008dcf 0x1f8a000c28f0001 0x29f402041938326) (w 0x1bae3118040851f 0x119a006c00d0081 0x109c23346f588aa 0x1acc21386f48df7)) (q (w 0x5b41a886648e03 0x1c3623386b28e0f 0x5f404789bd140d 0x109c21e86310d66) (w 0xf2c4b9470f8c96 0xdbc2fe43cb895a 0x1ae435682530796 0x19f435a84e50692)))) (q (q (q (w 0x115c35f86bd0d5e 0x192c37d845b08b2 0x1c1c387834f017a 0xd0a1b7c6b30c96) (w 0x1c0443d85b1143a 0x60c270835706de 0x1baa1a1c64b0d66 0x1afa1e5c6a11222)) (q (w 0x281c37543438686 0x115e1b786a11222 0x115c1a182b10c95 0xdc422342b18d66) (w 0xf2e1b783ca8687 0x1ab41b7834b0d95 0x23c1e58a070562 0x1acc325842702fa))) (q (q (w 0x5f622d849c811f 0x18c421e862306d9 0x24441b786ab011e 0x23c330858e811f) (w 0xd34356408f88aa 0x5b429542b18cca 0x23c325842708ce 0xdd4230853086df)) (q (w 0xdbc4d186ac8797 0x1acc047864b084e 0xdbe04a836a811f 0x47c35f87970b1d) (w 0x111e04780250b12 0x18c435682dd06dd 0x71222bc17302f2 0xcd4540898b005e))))) (q (q (q (q (w 0x18c43568615027e 0x5cc0bc817708ae 0x1994359808f0e02 0x111c48886eb0e32) (w 0x14c3a281c4888f 0x2a040178a0f087e 0x27ea21fc2dd06d6 0x161408284c1026a)) (q (w 0x192c540802f087e 0xdac1a6866502da 0xac221fc16505ba 0x18c435981730312) (w 0x11660c186b288af 0x1ab4295816d0d65 0x62c158445988b2 0x1cfa158c6b302ee))) (q (q (w 0x12760b1809b0096 0x2a4223fc45908fd 0x1ab419e836f145e 0xdbe23f8165183a) (w 0x1b44c4824b0cfd 0x1d12043c08700ce 0x77407d424b8186 0xcfc1a0873f142a)) (q (w 0x264125814b08ea 0x2e40274341810e 0x58c4c48133026e 0x21c1a0804b0e7e) (w 0x16bc0ee88fc810f 0x4dc39f804f01f6 0x127402589890266 0x21c1a6809f0136)))) (q (q (q (w 0x235c50a404f80e6 0x9c017898910ea 0x11fc0b2836f009e 0x21e22c864a809f) (w 0x624359404f809e 0x13c318834d0d5a 0x19940b986b28683 0x13e02786310682)) (q (w 0xd3402784050c29 0x1ab40c586b28683 0x13e02786150682 0x1cfc60e80950d59) (w 0x1ab204ac16501f6 0x262c24e8341983a 0x12c04a80c10266 0x21c0b2809b013e))) (q (q (w 0x1ab42dc8c1c812b 0x4cc05d836b0cfe 0x21c02581650276 0xdac09b8ace86df) (w 0xddc60e83f90d5a 0x41407d839b0e7e 0x12c1d8816506de 0x262a049c093010e)) (q (w 0x11d439f4137866a 0x27409b86ad183a 0x59408280fb0e32 0x24c04c824b010e) (w 0x2560438165012a 0x1b6033806d0cfd 0x19fa125c24b010d 0xfe602180ab0032))))))) (q (q (q (q (q (q (w 0x24c12580ad01f6 0x24e04a808702ca 0x5940508137179d 0x4fc22740ad810e) (w 0x1ab4056808506d6 0x19fc05780ab183a 0x6404980870e7e 0x21604a816501f6)) (q (w 0x39c0a1844709d5 0x24033804b0086 0x41407d8019010a 0x21604a808702ca) (w 0x282056c98b0681 0x214049816506de 0x21c06080ac8127 0x21405d806d0126))) (q (q (w 0x52a042c087012a 0xb644c58a810886 0x3c4043816505a6 0x8a413d409381ee) (w 0x64a04ac0990136 0xd4c04a806d0226 0x24c3568805183a 0x10dc21e873300a6)) (q (w 0x21407b808702ca 0xcbc1518218815b 0xd440898163179e 0xf72078c0f701e2) (w 0x3c460e41378162 0x214043804f02ca 0x85404e40f18d5a 0x26404d80950e32)))) (q (q (q (w 0x3c460e835300da 0x3dc043816506ea 0x10204ac6ad010a 0x30743ac83510336) (w 0x13c04a809d941e 0x25635680ad1222 0x1ab404a80530139 0x2b44888087009e)) (q (w 0x2a440288092812b 0x24e0428087012a 0x2ec09985b90cfd 0x24c0b2873f01fa) (w 0x1ab460e80870096 0x21404380511522 0x2f3c10a8344812b 0x45404c8351031a))) (q (q (w 0xd5c60e873f00ce 0x24c043804f02ca 0x19e04280ed012a 0x2a0404c83f90281) (w 0x59416982d91316 0x1ab204ec0ed010e 0x254042809d00ce 0x19c62d8c1c80cf)) (q (w 0x3072042c08702ca 0x3f405d808500da 0x21c049816500ce 0x262c3a280a0810b) (w 0x98c06180850d5a 0x24c04a806701fa 0xdda033c08702ca 0x51c061821b0772))))) (q (q (q (q (w 0x21c0b284550286 0xc3c3d984ea810b 0x1b42049c04f0d7e 0x2ec1bb867f008a) (w 0x21c0b281410186 0x4bc0498944812b 0x2ec07f81430127 0xb8c60e806d01b2)) (q (w 0x21404a8a810d5a 0x1af404381650372 0x36404980fe810b 0x11543568c1d00da) (w 0x2f3c0a182a3066a 0x5940428a150182 0x11e2042c6bd010e 0x107c4d887ad0eb2))) (q (q (w 0x2a041b582bd01f2 0x1ab405580b30162 0x26240218c1d0cfe 0x1afc0b286bd010a) (w 0x9c0188087009e 0x20c045808d005e 0x2ec217408580ce 0x1ab460e806d1312)) (q (w 0x5943598085087e 0x22c0138031010e 0xb8a036c0670106 0x27e423a40858546) (w 0x26240b180eb0e7e 0x59454086ad183a 0xbc0138031010e 0x1cfa045c06d00ce)))) (q (q (q (w 0x26240b180eb16b2 0x19c013808702ca 0x21a036c08b00da 0x236033803113f2) (w 0x304079898b06d5 0xdaa049c08702ca 0x52c02880911522 0x30743568093011a)) (q (w 0x594033808b00da 0xac430a4067810e 0x1a5a033c45700ce 0xc3c016406d94b6) (w 0x123c25d8322810f 0x15cc10a89f68117 0x46425f408d8d36 0xef2048c6cd0d8a))) (q (q (w 0x142442280939372 0x2763d584e9012b 0x2742d882150449 0x16c4107823509d2) (w 0x13a404684e9013a 0x27600e8040811b 0x12ec2898719056d 0x1ffa056c4e90f56)) (q (w 0x122442b40b1820e 0x2b42d8831b041e 0x122056c08d09d2 0x83c26840eb88e2) (w 0x13a404680ad095e 0x1b6c179865a811b 0x3c617a86da815b 0x1b1208ac4f50081)))))) (q (q (q (q (q (w 0x4fe360864d0306 0x102407f88ed1329 0x6361e386588287 0x8a41bb80310389) (w 0x71622e819384ee 0x93210ac00900b6 0x854347421984ee 0x301404681690432)) (q (w 0x7145a6421588ca 0x86402d82150cda 0x11946028169011a 0x9c08241c58012) (w 0xb6400542158b9e 0xcdc5e4422585a6 0x17bc112836b020a 0x8562008409042a))) (q (q (w 0xddc0c980310345 0x19b45a682150452 0x5a410c8277038a 0x68e602808d02ca) (w 0x145400581e70209 0x16a409e833702ae 0x18120f3c22506d6 0x2b1210ac79302da)) (q (w 0x9c0c989950032 0x1a3c0f3805b042a 0x9dc10c808d0346 0x7140b28c0502d2) (w 0x1e4c0bb800e80b7 0x16e232805a8327 0x1a3a0d1c4f303a9 0x1b8437941c5829a)))) (q (q (q (w 0x856279878483cf 0x1a7a10ccb4d0cd9 0x1bcc2ec834b0dc2 0xd24027856302da) (w 0x68e2c681a28497 0x92c3268657185e 0x2f2125c349009e 0x19cc1a5827b8dc2)) (q (w 0x158c1a4824b0be2 0x13e02d8c05009e 0x1bc436a81830ca9 0x15042fd84ea8563) (w 0x109c033870c856f 0x192a171c62508aa 0x1aec355866511ce 0x2ac33f89550246))) (q (q (w 0xa5c063856700ce 0xb8e275839505c6 0x24745e28a7b0cfd 0x23e047846306e2) (w 0x163a179c3c70861 0x109c21883c7011e 0x1e42047c6b300ce 0xa407d42f597ca)) (q (w 0xc6e254847c8053 0xc8e09081230d01 0xcbe19288970db9 0xd0616384290a01) (w 0x17406380a502b5 0x56e5ea8792814b 0x12421b7c75d00d6 0x5e436b43b984a6))))) (q (q (q (q (w 0xcbc19286c087f3 0xcbe00c83c8864b 0x2a32200c0af01ce 0x120a202c37507f6) (w 0x64c2f7440989ae 0x5a423d846c885f 0x7340da87f508ca 0x134446d8455037a)) (q (w 0x1a1424480bd08a2 0x76c5398043008a 0xef41e383c500ba 0x6453b874517da) (w 0xe541f083c5077a 0x662008419015e 0x1a62031c0630dc9 0xd4c45641bd908a))) (q (q (w 0x5740b0862c8803 0x75c1d240198032 0x58608e845282bb 0x5820ebc0190835) (w 0x18c02041618032 0x10fe25e877a8863 0x102221c11d0281 0x3840d84447804a)) (q (w 0x34e06986c488af 0x2f422cc4f515e9 0x256c00c8b8888db 0x21e423eca0708eb) (w 0x120e113836088ff 0x12764fc811b0289 0x21a256c3ed056d 0xb1c1b08593048a)))) (q (q (q (w 0xfb44e3859e810f 0xe144968a76895f 0xfb426644bd88ea 0x155c34e85a6897f) (w 0x130626f84db07da 0xe54225869113f1 0x1506523889c89d3 0xf8c09580ab1621)) (q (w 0x13a4229844b112a 0x12a42484567872a 0x16a60e4812c8923 0x3122fdc3ed03d9) (w 0x286c29d40c587da 0xd7a29dc39510d6 0x1c643ca45fd862a 0x8a428b460588ea))) (q (q (w 0x1fcc05a830c8cb3 0xecc2e884ef0372 0x109c23a466189a2 0x2a9420c84528d0b) (w 0x1a3c1b889808d1f 0x107a347c6850912 0xd442e84697884e 0xfbc4b2878e8d33)) (q (w 0x1624213868f0d2e 0x26045f9891c8d1f 0x1a3c093878f0d2f 0x162434284890ba2) (w 0x10841f08a768d1f 0x1e3c213832f070e 0x1742197c68f0b12 0x17445c5832f10de))))))))) (q (q (q (q (q (q (q (q (w 0x2032197c6850912 0x1982210c91b0192 0x275c1f083770d22 0x19862e8812912aa) (w 0xf84342c71b06ed 0x19843c7891b17ea 0x19862e8886f0b12 0x49432e81670cf1)) (q (w 0x17442c48107023e 0x59e2c78660824b 0xecc4eb891d0f1d 0x21bc268858908ee) (w 0x119a0b3c1670ba2 0xcbc37c866182e6 0x3241b4845108aa 0x69c22983e106ee))) (q (q (w 0x59c2e8820110de 0xcbe2c486990cf2 0x49432187330841 0x21bc0d386bf065e) (w 0x59c2e882010b12 0x2e7438f8678824b 0x17fc53b807b0c4e 0x4941ba8387078a)) (q (w 0x7ac2c4886f034e 0x59c0fe80bd0402 0x38c3c741258ba2 0x27845d440e581ca) (w 0x1a0c05e8a5d0eee 0xd340b281190eca 0x1e5c0b1837706a6 0x163400e8125092a)))) (q (q (q (w 0x12220b3c05d06a2 0x4943bf84e513ca 0x4fc4f041fd803a 0x7f45d48a5d0b1a) (w 0xd4c1a68119017a 0x59c1918025003a 0x4aa0b3c58d06a2 0x12220fec45114f6)) (q (w 0x1740f6832f9126 0x17545ae866086d3 0x17641f786810192 0x163422a87ab1622) (w 0x1a340fe801d024a 0x59c2c68667004a 0x2fb402e881082cf 0x2fb20b3c16710de))) (q (q (w 0x10cc330438790de 0x199c2ea84550bb2 0x2ac07180db089e 0x745d7868107de) (w 0xf240b383870b1a 0x2f2a071c05d02ce 0x38c02e8369065e 0x59c094862c82cf)) (q (w 0x1b5a071c05d01c6 0xf9442041678692 0xda61eb83be865f 0xb221c3c80d1621) (w 0x1a2c02443bf8316 0x1c121e4c379070a 0xf9611084f50a5e 0x10861c583950849))))) (q (q (q (q (w 0x165c275842d0601 0xc061f6842109aa 0x1bca212c2210045 0xe1421383bd05e6) (w 0x31c06b80491712 0x10424181530d72 0xbce21283570dbe 0x125a0c7c18f0c25)) (q (w 0xf0c2db43578a6e 0x106425142b38566 0x10b618083ed0a0a 0x4b2219c7451535) (w 0x7e210801f0716 0x13521c5c6110dd1 0x2ea4083826184c2 0x1ae409386c9050e))) (q (q (w 0xeb41e044218912 0x2ac14b858f0896 0x1741c580b38166 0x1ae40908673020e) (w 0x19cc08381510842 0x5b4379438b8242 0xe2c210c6570ce6 0x1ba21c5c1210236)) (q (w 0x2ac08388eb1012 0x10841c581210ce6 0xa5a090c1210236 0x158c35c438b887a) (w 0xfcc1f684a28907 0x2400284830522 0x12b437444a397fe 0x128c24186b90ad2)))) (q (q (q (w 0xfcc229448397fe 0xdec20e44a38242 0x19cc0bc8166883b 0x244d3892482cf) (w 0xf7c2518ba90906 0x1b24143812108a6 0x5dc37944838946 0x19cc1f786e908e2)) (q (w 0x18b2251c62106a6 0x128e09084a300ea 0x128c256c05d0c59 0x18b2251c6b90242) (w 0x59c379435b86b6 0x4841a8867306b6 0x59e35c83ef0dd2 0x59c25184830d71))) (q (q (w 0x313a090c12108a6 0xf7c4d341678322 0x120e1a980228323 0x862251c0790c05) (w 0x13c408041c5838a 0x8662ad83408203 0x420e9c62303a5 0x157c0204341871e)) (q (w 0x21ec4c185b0871f 0x21ac3d583e10c36 0xd2c08e834f0e36 0x1e40018893008e) (w 0x165e24481da89cb 0x90a2dbc0791126 0x6e40e784ef0a1e 0x134428e8293036e)))))) (q (q (q (q (q (w 0x16dc31283ad08d6 0xc023811d09ca 0x224c1a783c10012 0x73e03c862d00f2) (w 0x2aac209814f0cd9 0x9fc04b80ff019a 0x16bc30c83ff0546 0x15f4277886b0f56)) (q (w 0x163c538850f043a 0xebc30d85610486 0x13442d3849b093e 0x1c6c1a58c0503b6) (w 0x1241e08a7306f2 0x11c08380790bbe 0x48c0738129023a 0x18b40e780030012))) (q (q (w 0xb2430a407980f2 0x19b204bc6b90d66 0x1bc20e7c0bd079a 0x11940b44243837e) (w 0x1874121866c84ff 0x15a405e840f0de6 0x9b428c42438752 0x40c16e82250486)) (q (w 0x59403c836f16ca 0xde4073804900ce 0xe641dd897b1292 0xc1c6800907be) (w 0x114c316806b00ee 0x20ec0bb8674844b 0xd24011824383fe 0xad403380490ad2)))) (q (q (q (w 0x29dc004800306de 0x1ac5b28169119e 0x594316803d00ee 0xef2011c079044a) (w 0x1cd446d403d873e 0xf41cd810305b2 0x5a45e2837d077a 0x39c011836f16ca)) (q (w 0x1ac03c80090006 0x8e0b2862d00ee 0x7b201ec6051591 0xd2401e80e78912) (w 0x24001836f02d2 0x18b403b806b00f2 0x165a011c02309d6 0xf627584510c0a))) (q (q (w 0x89633982c90c1d 0x8940e1849914ed 0x1994336846d0ce2 0x9a435e4225817a) (w 0x29dc1ad89490afa 0xecc2c782250092 0x76c240841702ba 0xfec02284d10b4e)) (q (w 0x1a1c229845108aa 0x1dc011803d0012 0xc03c862d00d6 0xa8c1ad80968547) (w 0x12040ae82250092 0xfec02285a703b6 0x1a1c229845108aa 0x1dc011803d0012))))) (q (q (q (q (w 0xa8e03c862d00d6 0x894151835b0d65 0x76c2d3848102ba 0x1144343845507f6) (w 0x8c01e804908a6 0x18b4035804500ee 0x1872011c0790012 0x2cd201ec5410642)) (q (w 0xf4336846d1076 0x2f8c4878169170a 0xa4c06381b90fea 0x14740318b110502) (w 0xe544968a7108ba 0x186c1d782e30c4a 0x13441e08aa70912 0x1e405e800903b6))) (q (q (w 0x10c08e8047020e 0xf601181230252 0x48c08e8be302d1 0x5b436240458046) (w 0x4a40ea858d0c9a 0x48c022842109e6 0x19c03c80bd023a 0x11c2d3406b8046)) (q (w 0x1020aec03d0046 0x13cc0ae806b0be2 0x19c2b480450842 0x4a408e8079017a) (w 0xf444980490246 0x19b2022c0230086 0xf7c4358679131e 0xa1c0ed84810a4e)))) (q (q (q (w 0xf041e3871b0be2 0x224c3d28665008a 0x4743228043007a 0x8c09481230cce) (w 0x8c01e80470b4e 0x1ac022899a80d7 0x8c02188930092 0x15f435e406b807a)) (q (w 0x29c403586b30b7e 0x11dc24d861b0b1e 0xf1c02281db09a2 0x224c1e283c10092) (w 0x8c0238043007a 0x8c53d8b908047 0xf653d80230356 0x1892021c395089d))) (q (q (w 0x21340b1404593f2 0x137439083e2808f 0x2a84495406b879e 0x4a63aa804080f3) (w 0x5220aec91d0079 0x8120a4c0e906a6 0x239440f86770596 0xf5c13b806700ca)) (q (w 0x11b45b28673055a 0x13cc07485c10616 0xd34032c0bd09ea 0x1b5a102c1730292) (w 0x13cc0c482050c02 0x5cc0a48065017a 0x8141a68186840b 0x3a40b9814900ca))))))) (q (q (q (q (q (q (w 0x18840bb867280cb 0x2ac45483f681d3 0x1da40c982b3055e 0xb4c41181610032) (w 0x2d940b283350182 0x207c18d85148293 0x19dc016819389be 0xb4c16e83671562)) (q (w 0x11b45b285c1057a 0x8161a68aed0696 0x2ddc05580590281 0x208c0b082030bde) (w 0xdac1368af10182 0x2d941a48165040a 0x1661a68aed0696 0xfc20381bd025d))) (q (q (w 0x80c06082af16ee 0xc1b5826d15e2 0x19dc2e981928157 0xaf416e85cf06ce) (w 0x16400282990156 0x2d942e0816515da 0xd2c1a6846d0692 0xdac187849680b3)) (q (w 0x18bc33c881f09ae 0x9cc098891905b2 0x594236867100b2 0x13d41a68b650b7a) (w 0xd5a02cc34b017a 0xc3c26086270b7a 0x96c26b836b0752 0x12d4098891905b2)))) (q (q (q (w 0xd240b281b704e6 0x13d430f834d16ca 0x21f2055c34b017a 0x1332097c339066a) (w 0x4c6288850d1696 0xf4c11881fb007d 0x52201fc0c1079e 0x144c26e826f123a)) (q (w 0x21f4098803f0eee 0x2d940b2836b04da 0x15442914149825e 0x16f424083ed050e) (w 0xea401681ed0b82 0x4bc0a482dd06ce 0x5dc30f86170156 0x13cc27a80e900b2))) (q (q (w 0xd341a480bd16ca 0x183202cc0670696 0x1d3a02cc059069a 0x4be36b80ab89e6) (w 0x4bc0c580ab0c41 0x1d72055c0590eba 0x78c57c412f86a6 0xfb407f80fd0802)) (q (w 0xd4449240ff895e 0x294440385188293 0x55a0c9c3bb0936 0x201407e8145100e) (w 0x12942588035010a 0x2160e688230326 0x1fa4425837d0029 0x2ddc202884506ee))))) (q (q (q (q (w 0x6d414a8203016e 0x3fc0a48085036e 0x36408980bb02c6 0x8c51b8351001e) (w 0x4bc05e84f50c3e 0x1d7403281e102ca 0x56055805902fe 0x211207fc07b0bed)) (q (w 0xa5447c80b7080a 0x58c04281b7006e 0x3fc0d581130176 0x59445e835307da) (w 0x1d741a8817f0eba 0x3ec0ef88f8816f 0x58c04281930776 0x5fc1a981130176))) (q (q (w 0x2161c481650eba 0x2143c887bd1169 0x1d740b280b70712 0x1dc023408582fe) (w 0x2140b283530292 0x13d405e40478eba 0x2de36a808586a6 0x37406c80230f21)) (q (w 0x540c580b7008e 0x1640f0875d0156 0xfb42c1401580ca 0x8c3a08602808f) (w 0xd4c05e84f30242 0x63a055c01500e6 0x43c05540b781b2 0x2f52055c01500e6)))) (q (q (q (w 0x3665f183d70ff2 0x2f5206ec3f90ce5 0xf1405583890046 0x36406e84f30fe2) (w 0x302206cc0ab002a 0x5e4333406f80de 0x5e436e40dd8d82 0x2bec10940ff8cf2)) (q (w 0x22bc0e08abe8227 0xbc1eb809e825f 0x9940b28bbb0eba 0x12741a783448293) (w 0x1bc1b981b5036e 0xbc1ec80c3025e 0x2eec3ae82651472 0x2062037c14902ca))) (q (q (w 0xbc1ec806f0452 0x9943ae8bbb1472 0xd0c2c7406f82ca 0x9c131412f88ea) (w 0x2a14333414981c2 0x58e032804082af 0x2d340b183490049 0x2d34232862482c7)) (q (w 0x19c0b9857502c6 0x1041a4883a82c7 0x5cc2ba806502c6 0x20ec020416380ce) (w 0x58e1a68162831f 0x85a0c9c3ef170d 0x158c22341bd886a 0x253402041c185ce)))))) (q (q (q (q (q (w 0xd2400e806503bf 0x1960b98163069a 0x19a0b1c56306d9 0xb945b441738346) (w 0x13d4062863a83c7 0xa6c1ee41fb817a 0x5cc6174205854e 0x19603280de8427)) (q (w 0x10206fc60b0081 0x44437842178aea 0x2f427984f50de6 0x7041ca82048223) (w 0x2cdc19a836b0222 0x78e1a486c503c6 0x17fc21981930361 0xb540e08b37037a))) (q (q (w 0x4440f183490d8a 0xdac5b48b8e83c7 0x1941a5816503c6 0x12e421641e380ce) (w 0x8140b08768840b 0x37c2bd801f0602 0xdac19e80650d52 0xcf433a811102ca)) (q (w 0x1940b28b8106d6 0x1bc206fc1e30696 0xae2102c4f50916 0x70432882258fc2) (w 0xd243624205840a 0x76416d87c1040a 0x78c06f82bd03ca 0x18e4033866d0196)))) (q (q (q (w 0xd2c05e834d00ca 0x1f0411280bc81bf 0x1b140e0801f03b3 0x78e05e86f309e6) (w 0xc7c21c801f0989 0x7040f1801f8c92 0x2f413b86f309e6 0x1b141358271166e)) (q (w 0x1bdc0b9801e83c7 0x32c37981e30596 0xd243628b370cda 0x37c13b827104d6) (w 0x18e41a6834b017a 0x2dca00fc06700ca 0x6324831f0002 0x19c16586f702e6))) (q (q (w 0xd2c05e86f30c72 0x4b20f1c0650d8a 0x76415983010832 0x7340f181c10002) (w 0x13cc1a486c5003e 0x19b43798b370196 0x37c13b827104d6 0xd34032863900ce)) (q (w 0x179a00fc34b017a 0x7c0e2406587da 0x7e1a68b65069a 0x37e32e82a50cad) (w 0x4b60708161035d 0x4ec07a843b0f6d 0x3ec09a8103027a 0xbc16c86ed025a))))) (q (q (q (q (w 0x59400f82710a96 0xcd419c869481eb 0x52c07b8bf48277 0x173209ec0510362) (w 0x3cc05082290ece 0x3f20e0c14b0186 0x20c0998733014a 0xadc01281c100a6)) (q (w 0x2bec2e78aff160e 0xdac16982dd027a 0x2492041c11d0236 0x7c1698afb0696) (w 0x5ec0d840a5823a 0x46c08e8083014a 0x5941b5845501ea 0x3b42e14083803e))) (q (q (w 0x65c02980c301ee 0x7c1b58083028e 0x11e2041c45502ca 0xaf416e8a970ae2) (w 0xa1c2e48a96814b 0x3b61ef83fd0f5e 0x29407680b1089d 0x2cdc15b84730ac6)) (q (w 0xce409d8afb155e 0x20c187833d066a 0x3d400f806708aa 0x1ebc53885428107) (w 0x1ecc54b40a585ba 0x4ec57d82b7014a 0xc3c19e83350672 0x20e04180f5003e)))) (q (q (q (w 0x3d41a58afb03d9 0x594041836b05a6 0x27e409e40a5803e 0x6c401380c91492) (w 0x3cc3b280a081db 0x4740a3814113f2 0x29402880ed02c2 0x594041836b003e)) (q (w 0x127421d8ad8814b 0x20c05280db0176 0x20e1a48165003e 0x1272052c0e11209) (w 0x3b606086ed0062 0x3b40d9804b0885 0x12e16980c1014a 0x2abc03381a3056d))) (q (q (w 0x12c052cb0d15f6 0x3d40b2801f0692 0x20c13380bd04d6 0xca419a80a48097) (w 0x99c13580bd0096 0x2cda025c0f50106 0x20e4e78ab102da 0xa0414383f107b9)) (q (w 0x164418e855516fe 0x2e402a40a5821a 0x107c02ac73301f2 0x1be4046824b07e2) (w 0x19c3ce80db014a 0x594135836b05ba 0x5b41a486c5003e 0xe4c2768376814b)))))))) (q (q (q (q (q (q (w 0x13440080a1043e 0x107c20d81b101de 0x1541ca804d9236 0x7c046824b0bb6) (w 0x9ac1b583490ee2 0x1d841ee40a182ca 0x2dfc14383950896 0x1dc40508a0d063a)) (q (w 0xd24362810d014a 0xdac16e806702da 0x12c2a5808304d6 0x652050c01f02ca) (w 0x9ac1b582dd108e 0x20c0b283490c9a 0x284025801f0a96 0x2ff42ed804c814b))) (q (q (w 0x92c1ca841f01b6 0x29432e808d00aa 0x5941a4826b06d6 0x12c00f854b0106) (w 0x137c3c5404d8142 0x1342798657014b 0x9ac050834b017a 0x12c00f854b0106)) (q (w 0x13cc0528672809b 0x286135834b017a 0x2362052c58b07a1 0x29433840ed824a) (w 0x2962c880ed15e6 0xe54294838110d5 0xde4080867081db 0x1541b6852901da)))) (q (q (q (w 0x19c2ba80a5141a 0x2841b582dd0cee 0x55c1a580bd04d6 0x152c04181650692) (w 0x134336804b003e 0x19cc046818e80ab 0x15d4050834900aa 0x9ac1b582dd009a)) (q (w 0x19c0b2854b0106 0xd8c026c04b003e 0x126c1fe841a80ab 0x2c5c21e8a1f0f5e) (w 0x11b2050c4cf0912 0x2840ef80a58696 0x86c506883b08b6 0x7c19d8327041e))) (q (q (w 0x1914336804d061e 0x9e2050c0550096 0x2fc2fc40ed887a 0x2fe4f981050bb6) (w 0x2fc21d839510d5 0x2ac41a48347005e 0x284026804b02ca 0xdb202ac01f00aa)) (q (w 0x55c33980ef89e6 0x12c1a487850cda 0x3ce03380550ac6 0x3d63bf8b510911) (w 0xd241a3805501e6 0x13402580a11562 0xd24125834680ab 0x286025804d00aa))))) (q (q (q (q (w 0x2841a480f5068d 0x286026804b0106 0x1e2a069c0d30ca5 0x134050821b04d6) (w 0x55c109865681e7 0xc9c02a804b02da 0x34c079804d0142 0x12c03380a1064e)) (q (w 0x28602a804d061e 0xe9c0e880031589 0x12fa001c4c303d2 0x10ec399800309c2) (w 0xbc001c0bf01da 0x2841a58083068e 0xd8c0b2801f0096 0x134a069c04d06ca))) (q (q (w 0x86c50682350c16 0x13cc069833b041e 0x1bcc362834b017a 0x34e050804d0096) (w 0xd2c031871d09a5 0x5b432b8067046a 0xcec107821b141a 0xd2c00140ed82ae)) (q (w 0xd1c138802f05b2 0x59406980ed0106 0x154026804b003e 0x1e2a001c3490142) (w 0xc13b804d0436 0x93439980be80ab 0x20c1a3802f05b2 0xc13b834900aa)))) (q (q (q (w 0x7c0b2804d0142 0xe541ee40038096 0x146455184c6805f 0xaa43d782290a2e) (w 0x9dc1b581b70556 0xc0b2801f05a6 0x11541f0840a809b 0x19dc0b6865a80ab)) (q (w 0x10dc02a87b30dee 0x28343d7802f009a 0xcdc15582a9053a 0x59413b836b061e) (w 0x7c00182d30096 0x5b406f802e809b 0x4343ff802e80ab 0x85c02a86530d8a))) (q (q (w 0x195a017c30f00ce 0x13cc088867302da 0xd2c3d780bd005e 0xdac19b82ab053a) (w 0xc169804b02ca 0x102017c04d003e 0x13cc3d78055908e 0x99c05e804d0842)) (q (w 0xc169816d005e 0x152050c04b003e 0x1560b6842109e6 0x28402a81730741) (w 0x99c05e804d0842 0xc0258157005e 0xf0c3d786a880ab 0x13cc00f82d30496)))))) (q (q (q (q (q (w 0x435440a1817a 0x284506831d0ffe 0x15432986c5021a 0x13cc00181b700ce) (w 0x2f4025804d0842 0x85a000c02f04ce 0x58c373405589e6 0x7c0338055087a)) (q (w 0x2f4000866709e6 0x1084001802f04ce 0x20ea000c04b009a 0xbe206867502da) (w 0xc41ee829f0209 0xc61e187ab072a 0x18dc37183b30e66 0xb4c19b804d0496))) (q (q (w 0x4017801f0006 0xc2026c1650096 0x17c431b87ab0876 0x594000802f009a) (w 0x7c00182d30096 0xfc1de40018692 0x179437883850262 0x19c336861d00c2)) (q (w 0x6dc13e80bd048a 0xb4c19a836b0372 0x7c000816902ca 0x5dc00686168007) (w 0xbc0068666805f 0x5dc41d400d80ce 0x16c577402f83fe 0xc02c800d005e)))) (q (q (q (w 0x6e40db827d0692 0x5a419a836b0182 0x59400f82d30002 0xa400340038696) (w 0x10ba006c0e10b9e 0x5a400f80db02c2 0x46c21740298002 0x27ec017c169023a)) (q (w 0xd8c41180fb0066 0x59419c800d0052 0xc0008169003e 0x5c40183768063) (w 0x15c39980fd0056 0x52c01780e1001a 0x7c0b28031028a 0x36001800102d2))) (q (q (w 0xae21d80e11571 0xa407e83990845 0x5944fc843b0056 0x340008169003e) (w 0x21f40bb8b36801b 0xae139826d15e2 0x2e003800b085d 0x1574017c0590081)) (q (w 0xe44033403180ce 0x13d425e86f08067 0xc41a580bd0066 0xd242c882430002) (w 0xb6400540318002 0x59419e808d06d6 0x19e2019c02b02d2 0xfe37c862702ee))))) (q (q (w 0x10fc1b583390015 0xfc01883a905ba 0xc0b2802b0066 0x5a400f800d0176) (w 0x4b44d4402b8002 0xc621e8a1f05ba 0x40c21180170069 0x5c0b08456802f)) (q (w 0xb7450f80310016 0x2ec0018165087a 0x40b4801f001a 0x7c07080288007) (w 0xbc2ae81e68017 0x164412180670aba 0x41a480030752 0xe015834b017a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,968380033361125409),(1,968380033360961569),(3,98967590600839),(5,968380033361174561),(7,657604719695413264),(8,14362820694),(9,307042076661072441721976324130),(10,79172287078433),(12,1728663),(14,16711630971),(15,118210453241889),(17,139),(18,102265118482547),(21,1085485720649580577),(22,139104395690160),(27,127006882013353),(28,1139527816330846322),(29,20273059660432042119401636870020800558),(30,1802374),(31,1134993977180651553),(32,8188248174),(33,120960708722802),(34,118210923044978),(35,1040446975126945906),(36,1753174),(39,9335047883686570516513),(44,869273900369584161),(45,1139543211708235809),(47,1139547609688113266),(49,126456320417847),(50,1044962118821281906),(51,442401),(52,4464643552723061112888),(53,16174915770),(54,3624255518),(55,72844864969728566370246689),(60,1085493968396484806),(63,84668905619488),(65,6641602578040927518753),(66,10671218791),(67,9335137935332045414432),(68,65288783350142316842197135),(69,75264524574546076341108888),(70,16980517037),(71,14563565622),(72,74960485203565722961895482),(73,132506990543049),(74,1139543212715221106),(75,1080943081580576800),(78,136901680873582),(81,544997684231733304),(82,869281597152419870),(83,131956227571854),(85,1040418932546871329),(86,1116998271174115361),(88,698121168188039223),(89,968359141901975666),(90,116010557792371),(91,5866771764703640297614),(92,139102785249468),(94,1425454),(98,127008022839410),(100,118210990121095),(102,117658348617751),(103,950324398467506246),(104,563009333223759931),(106,16174669969),(108,8523260533454066688033),(110,7084387480703087362081),(113,118205755318287),(114,9298127374490807648380),(115,126456320868467),(116,8855148803294063501345),(117,963800558974787598),(119,531487985532100655),(120,1116998270368808993),(122,1139543209829277811),(127,9298023791147810037793),(132,292766415130451997),(133,13423304861),(135,16174424206),(137,12081004712),(138,67078128984111),(140,1116998273186873401),(144,16107331696),(146,138552894513267),(148,1117019165787373678),(151,136354945753240),(155,1098993768202395762),(156,9335174025160148033689),(159,864793393505976353),(161,4482947376886669760739649415938182),(164,65289927174381174294454407),(167,17594266632214),(168,17594266632206),(169,17594266599438),(170,17044175241230),(171,6862900449929494741025),(172,139102516641946),(173,7084261373319203307553),(174,1802448),(179,716157013416132753),(180,86871888756769),(183,136354877882478),(184,292764214429425678),(186,292759816382890001),(190,4612231017210728374301),(191,105563586428961),(192,864758206584119343),(194,83567246057496),(195,105563317993505),(198,941305654273114137),(199,9297996769549643268126),(200,8375772136063640690738),(201,14429692051),(202,68727396483131),(204,75264524642104469267742834),(205,138550948356150),(207,76171514199764863985188979),(208,463901001410535466),(209,517976083514449967),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14228267150),(215,92918531571846),(216,95117554827398),(217,99515601338502),(221,132506721984657),(222,1121514519010951282),(223,4169428061659701960721),(227,138552156586138),(229,136904365637746),(231,8855473078962995986528),(233,74960485050441685088600095),(234,67077927714871),(235,118761685827735),(237,1851531),(240,105563317084184),(243,1080930988697845807),(246,15168127150),(247,34760712756848120325087279),(248,463901001544753174),(249,90069032106221259437998118),(251,16175128777),(253,7932883661600804691992),(254,990894183207370890),(255,1135009370343432208),(257,837765199746654346),(260,126458199490670),(262,136905372647629),(264,4612231017210392879163),(266,106110456291358),(268,302093943761077187263253110816),(270,1450157),(273,770172164820566063),(276,132505379938449),(279,67077591982135),(284,129756332171439),(285,9187446934790850691186),(286,11879440430),(289,9297996769551388205089),(291,139104932995276),(292,136352327991353),(295,65289705903524282327285908),(296,139104932872306),(298,4612203968122623287322),(299,9187428918740993122419),(300,13423075485),(303,5866767261103341756449),(304,1017880589954859034),(308,544988887400505376),(314,1163291),(316,1139547609419292786),(317,95665699864689),(319,1139532212363984929),(321,4538444013425616412704),(322,11031603344631304355874),(324,1116978473857392668),(325,9335174016363585175666),(326,102816485367922),(327,126452025417838),(328,842271545871089778),(331,118761685434482),(336,1851435),(342,1035914785915191329),(344,1035933477881298977),(352,65289410557456870878118033),(360,7711639768576737665041),(369,14429339702),(372,950307905725718559),(373,1080950779638833182),(375,13758734506),(377,5030631829801062681957350729056287),(378,58034195383254618657792033),(379,4612194960923368480800),(380,716158662482206859),(383,16980517073),(384,127008022642802),(386,136905574072434),(389,105563720712225),(392,139104395853993),(393,9297717507334311501850),(396,391843957598208031),(400,211686226661654545),(401,837756952268292154),(402,1135012671697158205),(405,8855477601807163842695),(407,64987621918987124745617555),(408,1139535512979595432),(416,963872583026892910),(429,693602175062114335),(430,1121528813870227632),(431,35738154827808),(432,35737886392352),(436,132505580740743),(438,64878904459323),(439,7084261373319538851873),(447,1121528812595151024),(451,995413728840712342),(453,1121514514984124530),(455,1117019159613300846),(458,14430134386),(462,8855301933373747224606),(465,1139547609016713330),(466,15436791927),(469,9150620972043559690287),(474,131948845203503),(475,9335174009766783688818),(476,4169459615997977174063),(479,508960090381361169),(481,139104664068210),(484,1040440921235578911),(485,139102583890035),(493,1135033562417815654),(498,76171514199706032931725359),(499,14295916658),(500,56220363535608104033181718),(501,549504033309073455),(502,15504007282),(504,118211661160562),(505,14161174642),(506,963886882650996851),(513,1117027411990839411),(516,1067415241476407344),(518,1135009371148738588),(520,950324398467506198),(526,7933045819780531167379),(530,1080990362594361391),(533,7859263322892843229319),(536,1035930177064779831),(543,9187564034427402395801),(546,136905372606578),(547,837755850273480814),(550,136905372278929),(556,711631420736790558),(563,53332488683552),(564,139104933027954),(567,436881601528569878),(568,391843406298734606),(570,15503917271),(571,14027432106),(572,545000433883217976),(573,53332488618016),(574,136904701567180),(575,136905372786903),(577,1080990365077422198),(578,14429839495),(579,563017030879117372),(580,15436898419),(581,127558852731046),(582,139104932765884),(583,1121528812863619241),(584,1049400842967154736),(585,833234654902837280),(586,139102651064474),(587,563017031416119356),(592,136905641074802),(593,8855225365589321105520),(595,127003996086386),(598,1261583),(606,16175128791),(617,563014832191553595),(620,614090802118986822883322626078),(627,508967238012370992),(628,132505580839026),(629,14429667442),(635,124259109388402),(636,309521886228307428464094838833),(637,1139547610761887858),(638,9298276032865023705202),(639,72541378640764859150745625),(640,302093037066712476841127903264),(641,9298280541962477576307),(642,127558852591730),(643,124259109585010),(644,139104060350578),(645,76171514199764863985320051),(653,1085495068377850032),(655,105562713768000),(656,4612235521359776063548),(658,105561304514670),(661,12952453150),(662,132506319282349),(663,1121528813869973618),(664,120960642089075),(665,12550561906),(668,63229301415995),(669,16980303986),(670,120956816351346),(671,139102516559986),(672,547234484875516184432147161114),(677,869298093518168209),(678,9298280537015010918515),(679,9597673518),(681,1116961434917298230),(683,9298276030114096889970),(687,136354877857907),(690,98967590625448),(691,8892299031809581367410),(693,130306490867827),(694,302093943761077183414962348064),(695,1103448436743397464),(697,1139547610761625714),(698,136347428249630),(699,1139534962686836850),(700,9335169523759611019379),(703,1121511768487010418),(711,1777868),(713,544971293066715168),(717,1139547610761724018),(718,1139534963089514610),(719,127008157302898),(720,1139547609419415666),(722,139104932913266),(723,15503540338),(724,1040440376916238450),(725,1121523312553697394),(729,9150296665039216836638),(730,1080988716816547951),(732,5903674260600472608903),(733,7859150731801909059698),(735,544988887064903712),(737,972895731240763542),(738,1121530462130839705),(739,711654509541597217),(741,7083941572658568880154),(744,138550948356211),(747,1135024763170676851),(748,102262836715616),(750,544971292731113504),(751,126458199654534),(752,7859263322892843270280),(753,864777997994369054),(756,9150670508343744839794),(757,118211527000214),(758,78617161973782),(759,711649014735487006),(760,837756400364838942),(761,85221747982367),(762,1035908187906162790),(763,837765197733093491),(765,127006076682354),(766,292766414593589277),(767,118211728253063),(768,16174538897),(769,1080944184179867760),(770,15503958231),(771,1116972981198831736),(772,544971292731129894),(773,15436013664),(774,711654512695975969),(776,391843406298734618),(781,15906537614),(785,16643973235),(786,14765711474),(790,1261710),(795,1139531664957284466),(799,76171514199764863649734771),(800,292764215570325529),(803,508942495175229478),(812,1085497266796888209),(817,76171181775474298347446304),(826,138550948356192),(829,6862792346496007905338),(831,80273610948662),(832,837749804301860922),(834,14228750478),(835,117658080133235),(836,14429708435),(840,16174997705),(841,98968060395688),(842,1135006073687965820),(843,138554573078663),(848,102262836715574),(849,9335174030106943537182),(850,508942496047562769),(851,9335174031760506552529),(856,1116998271307816990),(865,963872582959571002),(876,67077793439799),(880,67078129066031),(882,126456320417850),(883,1121515066619011186),(887,4169432588351288385583),(890,121502545149984),(906,1080990367291924544),(907,1080969473349263407),(909,1646734),(910,131956831797359),(913,35667370426252419142180911),(914,1117019159009239136),(915,1117019161626460249),(917,13758505102),(918,13758750865),(921,119311441690777),(924,8855148803293056737310),(926,1135013221452701726),(928,15503310983),(929,1062953428391936138),(930,14228791441),(933,1237139),(935,1302574),(937,126458199482487),(940,16644751479),(941,16644882551),(942,105563720646689),(943,562985691509030944),(950,247715573772001294),(954,4612230989720387510304),(955,139104396050640),(959,16980517090),(962,12952387614),(966,86322065752122),(967,1134987379708313724),(968,864771402066083904),(969,80273610948704),(970,15503909072),(971,16980222106),(972,4464621008333423632416),(973,127008760782983),(977,963857192078991494),(981,16980353224),(984,136352327532601),(985,563016481593065532),(987,14027391130),(989,16979845277),(994,127008761045127),(996,9150301218122102784120),(997,118211460276366),(1008,126450280030247),(1014,8486340030308973068315),(1015,7083941572658568880142),(1018,1135039063399211180),(1027,7084382987553988771984),(1032,14429569159),(1033,65289669010057027776749704),(1034,544997684567400496),(1038,837748149664858128),(1039,9298275992726473170974),(1040,80274080784414),(1047,87421577379936),(1048,544983387358937113),(1053,1135009371282956318),(1055,1116976274834137143),(1057,774713154689261711),(1058,16174973137),(1060,4501523500381562552346),(1061,127008157278374),(1064,1121528813870317752),(1067,139104396001450),(1068,37783470306985980824322080),(1070,4464643554371925901368),(1077,16980263112),(1079,14429937811),(1080,4058747597217511890958),(1082,76472675437228434505547921),(1085,139104060407989),(1087,9335137963375833579550),(1094,1135039059975954544),(1097,15503909006),(1100,9187446934790850674869),(1104,118211594494102),(1105,14362001441),(1107,118211594076295),(1109,9187577558973267247304),(1110,1040455772025503878),(1111,139104395927756),(1115,8486186851289478258712),(1116,4243142982560129671199),(1117,138554573078675),(1120,1080990366889271354),(1123,553978492321464352),(1125,136905573990569),(1126,648548036309671951),(1129,139102986543292),(1131,76472675473257231524511897),(1133,127007620407462),(1141,127008022642835),(1144,16980394189),(1146,4501537039220809932831),(1149,78617229123610),(1162,508942496047685664),(1166,1704071),(1169,14430126215),(1170,124257297612938),(1173,126458200195272),(1176,616564265231199967617458257975),(1183,8375353294700285845542),(1195,563003285641371677),(1196,4464580493531110973495),(1207,139104932995265),(1208,16979828890),(1214,138554573078749),(1219,1163335),(1222,4612230989720387518496),(1224,1622031),(1227,1802267),(1228,1139547610761756872),(1229,698105774689484831),(1230,139104395952309),(1243,1121523315976626377),(1244,132506990485703),(1246,16980222139),(1251,16175087821),(1262,5903674262249740050567),(1263,127008761258150),(1264,508942495779250208),(1269,63475173277808086433841299),(1276,14832697501),(1277,13423059098),(1278,126458200195277),(1281,132506722082961),(1282,139103389253832),(1283,136903762043084),(1287,136903761952921),(1290,98967590600758),(1293,1777865),(1296,120960373203091),(1298,1139540462862344349),(1303,139102986281117),(1306,7084346957107501006992),(1317,968361341193633816),(1320,16174940333),(1323,126458401571024),(1326,864793391291850816),(1328,9335174029561080512725),(1331,1139547611365736648),(1333,9187564046524178145489),(1334,98967926169768),(1336,2007253),(1341,1802387),(1342,15436013683),(1347,4612194960922563051549),(1351,391843957598109727),(1354,127008761372838),(1362,13423394970),(1363,126458199654539),(1368,810742502202261534),(1369,864790096045736000),(1373,139103389049005),(1375,139104396050608),(1380,14765236363),(1385,1085494518957547689),(1386,8892141388778314014750),(1393,1139547610761617589),(1396,136353804386393),(1397,139104597450940),(1401,127004197142558),(1408,562982392370028573),(1409,8855148803289835233310),(1411,98967590600871),(1412,15503581319),(1416,995413729243398294),(1421,1040418383730794526),(1424,37783433413509929845137437),(1428,4058499894839288782865),(1436,1035926881885814886),(1445,128108608643280),(1458,86871620321313),(1462,797205857883873312),(1463,698111270704111638),(1466,562985691509096480),(1467,16174915754),(1470,1117019163908300858),(1481,1135024762096869462),(1487,1135043453794582643),(1489,131956831281248),(1494,1117024663345430617),(1495,1116994970424639603),(1497,1117010367815032890),(1500,1117024664419237999),(1504,8855473063568490938479),(1507,1139528917453430938),(1512,139102315061402),(1513,8486367051903113371681),(1516,1139547059998621724),(1519,7084401006901038776476),(1521,16174424203),(1524,14765252747),(1526,9799024774),(1530,118761685377159),(1538,105563720744993),(1545,1035907082286850064),(1546,85214298890254),(1547,1080990361922691111),(1548,1080949679992610849),(1549,72540013721324890240704544),(1552,1531950),(1559,1581102),(1563,85214298890262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc041a481a30d89 0xac379800b00ce 0x1872006c34b017a 0x19b400686f1037e) (w 0xac379800100ce 0x1ccc14b400d985e 0x16c2014c8d3002f 0x119439c8b030812)) (q (w 0x2f401580e900b2 0x5a419e800d0696 0xbe0008003007e 0x185c0d1800b0051) (w 0x5dc01580e90692 0xd2c05e8067005e 0xfc0b4833d001a 0x9fc00f80010006))) (q (q (w 0xd340008003007e 0xe1f881368003 0x2e0d581a90aad 0x262006cb7d0081) (w 0x204200fc09f0762 0x1c404d402980f6 0x30140b2873300a6 0xa4185875d004e)) (q (w 0xe0c409402b8002 0x14c0288377000e 0x1c5fa809a800f 0x52407e81030186) (w 0x1d7407080270056 0x40b2830b180a 0x2f4c37840078052 0xbe06e86c48057)))) (q (q (q (w 0xc601480010eb9 0x401880270615 0x29b423b40278052 0x7c0a4810303ba) (w 0x30c5fa80c906ee 0xc2c01380e101fa 0x43ae8007180a 0x1d1200fc02902ca)) (q (w 0x1d74185801f086e 0x1e0148001000e 0x56a00fc3ef1441 0x3014003801f1592) (w 0x8c0ad401f8002 0xb02013c001000e 0x36c05d89f90e66 0xc2c00f8463004e))) (q (q (w 0x7e000875d180a 0x59a013c0ff0df1 0x62400781e11496 0x43c987910316) (w 0x8c00f8689000e 0x45c17a882e8053 0x7c34480290246 0x2f2000c0070002)) (q (w 0x5ac3334007822a 0x1d405e401f8c9a 0xc606a80bc8053 0x942c6801f14b9) (w 0x2e0d9800a803f 0x1a019c4e109f5 0x14dc42e40078696 0xfe2498850806b))))) (q (q (q (q (w 0x12e36981d30cd1 0x119a026c4650ca5 0xd6401d405190b2 0x14e4ce8ab08077) (w 0x19a435885010ce5 0x1ae427886b680ab 0x26638a804080af 0x26e1e1833f15d5)) (q (w 0x27e33483170b65 0x110450784e10b35 0x2fe5b685188143 0x1c42060c22f1145) (w 0x30e36d86bd04aa 0x32636680870d55 0x2eca069c1a51529 0x4206ac42708ea))) (q (q (w 0x1ec445c40db88ea 0x228c0a6802f00ce 0x224a06ec00102f2 0x1f425140df91f6) (w 0x3a62f985f681c3 0x57408382ff0185 0x11bc32d89f913f6 0x1bdc25e801101ae)) (q (w 0x30e0fb86cd0d7a 0x44076c99b00fd 0x3ce06a86ab097a 0x3de17f87ab02b9) (w 0xc9435f899b13f5 0x164c35f40f9862e 0x1eac07cc0f90f66 0x44584803d08aa)))) (q (q (q (w 0x114207dc1f7097a 0x3e422a803d01d2 0x3ec25e80f70022 0x30e06181f701e6) (w 0x12f4074c8b90021 0x30c36286b30f62 0x196c08d835a8187 0x181400880d708de)) (q (w 0x9ec5848607007a 0x1b3435e86f70e12 0x3ce3118023175e 0x115430282690021) (w 0x2f42b682f281f3 0x7f41e38b09004a 0x53407c815d007a 0x3a207cc6230046))) (q (q (w 0x2f4584803d0c0a 0x1bcc35987b10f32 0x30c07980f90d8a 0xfcc25384528187) (w 0x169c0f687c5034e 0x30e01180c307da 0x3a6008842901d9 0x10ec552810701bd)) (q (w 0x3a406fc475070a 0x1b6c0a686ad0096 0x1e42074c0c30da6 0x7b43168b09094e) (w 0x8c07483ed0a3e 0x37606e80c38186 0xf5c0fb89f902b9 0xdf41ea83bc81d3)))))) (q (q (q (q (q (w 0xf4215853081db 0x3ce07689f90896 0x2c2407cc9f90079 0x3741f681ed01da) (w 0x30c0a68c050eba 0x40b280f281bb 0x30c3ae830b180a 0x36402040f3829a)) (q (w 0x13f436e83f30b16 0x228c2ad845f08ca 0x11a07dc6db0002 0x3ec29e806705d2) (w 0x10a40a68c050d82 0x30c00088a30da6 0x11e07980dd0db6 0x30e4c688b90d7d))) (q (q (w 0x1be206ec4eb0021 0x1b8438440f38eea 0x3f6244877e81f7 0x2f6422840ff808e) (w 0xe3a080c107021a 0xefc30b4103808e 0x115422e861b00ea 0x1334020802503fa)) (q (w 0x122436481ed0046 0x11c07f814d0abe 0x445d680ce804b 0xf14408886b06f2) (w 0x48407086030e36 0xdb401240cf8046 0x1b12012c0470abe 0x11c2af802506da)))) (q (q (q (w 0xfbc20e87aa804b 0x442428bc1007a 0x13c428082190e4e 0x157c02b82c7019e) (w 0x23c45dc871d0b7a 0x945d180230912 0x40a012c0ff008e 0x1af2067c0250ba2)) (q (w 0x13d45ba875f0076 0x1bf438186cd0e22 0x1a0201dc5d1008e 0x3fe0118193090a) (w 0x1932048c0910021 0x121407f867b1642 0x14dc27a80bd0122 0x11c2af86cf0d8e))) (q (q (w 0x94067803b0ba2 0x114c19280b08123 0x12140d383ef0326 0x8c16380c30022) (w 0x154c18b84968163 0x135426b80b10d7e 0xec04881ed099a 0x942e880470912)) (q (w 0x1ec45ba403b819e 0x9401d86c50df2 0xee5dc8040804b 0x22ec34b80231781) (w 0x139c10580128123 0xb341678359102a 0x115410840138956 0x11c52e838e8163))))) (q (q (q (q (w 0x11c400840c3804a 0x27ec34886ad019f 0x434316864f00ba 0x30c38a86c1020e) (w 0x1ab2061c025008e 0x30c26a81eb1092 0x9452e86c10912 0x11c0064025808e)) (q (w 0x11940218128801b 0x43408387110cb6 0x1c145e887ec8087 0x41c3a98559072a) (w 0x53400680430082 0x13aa006c025008e 0x25643624043820e 0x1aac06486c90956))) (q (q (w 0x1b3c36380430022 0x30e01280470d9a 0x231a06ec0d701b9 0xa0c0cd40ff8512) (w 0xbb407f89710e22 0x41c00680c3021a 0x30e3088010801b 0x3fe3a287cb06ed)) (q (w 0x30a081c04702dd 0x572082c6bd0a76 0x9a42df8455078e 0x53c06b86b3021b) (w 0x34082853b0022 0x1bd43124105804a 0x4414b84270df2 0x1afc0a780c701ae)))) (q (q (q (w 0x36012800d020a 0x416083802509d5 0x44642e85950b25 0x1b343628bb30082) (w 0x11c3ad800d020a 0x53c082c1190d56 0x1894231864c823b 0x109c39986c512ae)) (q (w 0x31c06582970c66 0x1aac0068025023a 0x65435581050186 0x36023800d0eb6) (w 0x3402380c91181 0xfcc03e86808193 0x41c01184530c5a 0x41636384f5017a))) (q (q (w 0x47629085350005 0x1214192812b0cf6 0x8c36784e909d6 0x414362814d0186) (w 0x13d405e80c90d56 0x9402386c71182 0x3da064c00d0b7a 0x1c445dc84db012a)) (q (w 0xbfc4dc8078812b 0x1e629d84db01ee 0x2e8a082c025008e 0x41429d8011021a) (w 0x94023800d012a 0x4ac47d80b2820b 0x13a427581070167 0x1be2094c023029a))))))) (q (q (q (q (q (q (w 0x1c2c0948011021a 0x254082870509e2 0x2560068025008e 0x15a082c7330b85) (w 0x1f430341298eea 0x8c229862d07e6 0x53427480b280fb 0x1af406181070046)) (q (w 0x13d405e807d020e 0x115408e407d8e06 0x13ac24286250bd2 0x4343d840b38046) (w 0x16f4059801116ea 0x32404a807d062e 0x2ce0238025001a 0xf5c1e982d10c3d))) (q (q (w 0x440358b108187 0x6ac13483f30e96 0x30c0ae891d08aa 0x13d401181ed0de2) (w 0x3403e80b3017a 0x32203ec047004a 0x1f45dc80950252 0x1e42006c00d008e)) (q (w 0x16ec53885df0006 0x1f628f862d0046 0x29c31285cb0021 0x41c03e88450e8a) (w 0x147c0a6862d0782 0x36023800d004a 0x136c18885090451 0x5741f38744804b)))) (q (q (q (w 0x19d43ae804d0896 0x40c00f817902d6 0x1c42026c00d029a 0xc204ac6cd0b16) (w 0x1d745d180b389ea 0x5340bc804d0056 0x6b2026c00d008e 0x40c00f851f00fa)) (q (w 0x34023814d0eba 0x134c36e401f809a 0x13d4018875c80fb 0x13436a801f0e2a) (w 0x360a68047001a 0x1ddc35385450451 0x123c0cc401f89b6 0xb0c12e8360809b))) (q (q (w 0x32600e828e8187 0x140a081c6e50081 0x12ec05f411d8872 0xfc35f40bf93f2) (w 0xf7c498403f811e 0x4a625b83810836 0x138c2c0813517bd 0x123424a83e10816)) (q (w 0x1eac1bb89990a8a 0x281c47889b7025b 0xb8c104413191e2 0x4d60e48b068267) (w 0x210a069c1ab01a5 0x18140fe8477036a 0xef42c784c9154a 0x6c245884b097a))))) (q (q (q (q (w 0x224c01188eb01a6 0x35c0088475070a 0x2642069c14d018e 0x75209bc153070a) (w 0x4345d7413b8bb2 0x4dc008813b03aa 0x34e2b1809d01a6 0x1a8404784750681)) (q (w 0x17ea069c0d3026f 0x34e069813b8696 0x11c4308805d04e9 0x5060868010827b) (w 0x33e06781478d7a 0x33c02e8b6f0c59 0x33e008814701ae 0x44067813d0d65))) (q (q (w 0x51e2f987b6819f 0xe1450d83c5077a 0x192067c0cf08ea 0x51a032c4b315a6) (w 0x17dc48e801b11b6 0x13cc0f681210356 0xd2c00dc023017a 0x18fc225414781a6)) (q (w 0x7dc106819f0b1e 0x51c4b78149897a 0x16d40f64147819e 0x34e06981470696) (w 0x51c069834b0a5d 0x406040cf819e 0xdb2060c0cf00ce 0x1c43c640d38ad2)))) (q (q (q (w 0xf2407683c5154a 0x1b140ab81770c2e 0x34c033814d01aa 0x51e03380011146) (w 0x180c02c80710bed 0x52e27981210de6 0x2f40678023028e 0x52c00e80c0828f)) (q (w 0x8c0a380bd019e 0x228c06980668183 0x119402741478002 0x2d94054824e809f) (w 0x286c0768453077a 0x5944fc811b06fa 0xd2c060414b8e96 0xf5c5a581ba8183))) (q (q (w 0x1874083832082c3 0x5840b4801513f6 0x35c0a681ed03ee 0x2f403380011146) (w 0xd2c06080cf028e 0x5dc0748616828f 0x5340a386c502ae 0x30609d80c1019e)) (q (w 0x35c2b482f10575 0x192067c0011146 0x1194512406587da 0x51e00082088277) (w 0x9820abca7d06d9 0x112a0b1c489050e 0x1c7421841678a82 0x5ce060843082d7)))))) (q (q (q (q (q (w 0x5ae060834b02d5 0x55e060871d02ad 0x1c740ab80c10265 0x4ce0b5834b0182) (w 0x2520abc10701b9 0x13ac008810d0202 0x4062c68107003a 0x55c08081f10de1)) (q (w 0xa080c58d05e2 0xf6c44680950ade 0x114011853b0256 0xe5414b88a1084e) (w 0x74060814d01ba 0x163406b8011018e 0x2f4080814f0266 0xe09980c10696))) (q (q (w 0x1acc35e82e30281 0x4cc2c6801d0006 0x11606081468007 0x235c06ec54b1671) (w 0xf6c232833d10ea 0x7c460982ad0fda 0x5dc1a580bd019e 0x35c0b280c1029a)) (q (w 0x41c03380011146 0x40609982f10006 0x1bc41a581f10179 0x35c06082f10202) (w 0xc03380011146 0x17434241018266 0x4ec0aa803909c2 0x5340b48243067a)))) (q (q (q (w 0x19c00088a301ae 0xc099858d0202 0x18dc51780dc8073 0xf6c32a8465067a) (w 0x376060814d055a 0xf141bb85bb0719 0x174395812b8e36 0x3040a6803902aa)) (q (w 0x19c00088a301ae 0xc099858d0202 0x3041a580e68007 0x1ac00b81fa8073) (w 0x35c065801102e6 0xd6c0084017818e 0x40601c81070086 0x5341ca81670acd))) (q (q (w 0x5c080814e8267 0x5e00180390696 0x1adc01cc4f5051d 0xd2c00b82e3017a) (w 0x1adc27a82090182 0x3041a580bd002e 0x1bc43058006802f 0x1160228016800f)) (q (w 0x6ec1de83971255 0x4022805907ae 0x1c0608003002e 0x1e40cd40078182) (w 0x11600880d7002f 0x7408680790129 0x163406080430022 0x304099804480b3))))) (q (q (q (q (w 0x1c02c814f0b1a 0x1e433a40458006 0xc003858d0182 0x7c406e8c1280b3) (w 0x163406082f1019e 0x35c0b68177000e 0x11403380011146 0x33e1a580bd00b2)) (q (w 0x16340a685ed0255 0x19c06b80cf00d6 0x16402280011146 0xe0608003000e) (w 0x1e00180c10205 0x1b1c00384f5185d 0x13aa003c0030182 0x24fc0f64045986e))) (q (q (w 0x1ccc0eb810480b3 0x162067c37706f6 0x1b1c05e81c30b7a 0x1b2425586e501bb) (w 0xd2c003801d0d9a 0x30400186c70d56 0x2f40e180588203 0x10c09941038696)) (q (w 0x1b1435580d70022 0xd2c07381010006 0x6ec1f440438182 0x2f402180dd0952) (w 0x1aac06086e50696 0x10e0808003000e 0x16f40dd84a900b1 0x185c35580bd0386)))) (q (q (q (w 0x1b1c02181770696 0x1c36280c10dca 0x2492001c1010006 0x208403a83f30912) (w 0x1e01184530c5a 0x19dc2f8853b0281 0xd34336801d0006 0x10e001873d0006)) (q (w 0x11f43ca83ad0c49 0x15d42b485630022 0x19da008c00300c6 0x85433940598282) (w 0x136c04940758006 0x1d4049c2ff01ee 0xd3402180110082 0x19c427a87848183))) (q (q (w 0x19da073c00301bb 0x52402c40f7821a 0xc03a80e7097a 0x440208003014a) (w 0x304001866d0086 0x158406d4011869a 0x442954043811e 0x48c34340118006)) (q (w 0x7421840098012 0x1d61a9871c80b3 0x202052c1f50179 0x88410140818442) (w 0x36e11083548183 0x2f2073c23f0179 0x88438e41018482 0x48e11b80bc820b)))))))) (q (q (q (q (q (q (q (w 0x2f2099c221100d 0x88445641418e5a 0x5362d580bc828f 0x7b20aac2390179) (w 0x8842fb41578442 0x5a61108a3482cf 0x3120b5c4850179 0x88429740c58442)) (q (w 0x5ce11081ce82db 0x2f20bbc2210e85 0x8842fd406f80de 0x38607080bc82f7) (w 0x19200dc2210035 0x2c2405e40658442 0x64e00088a2817b 0x40a0cac93f02ad))) (q (q (w 0x12ac27881930ad2 0xc33886770ce6 0x15a40c741038022 0x20c07a8024831f) (w 0x16c09d887b0c1a 0x19b4008808d09b6 0xc081818f0006 0xc06e80110326)) (q (w 0x7406e8040804b 0x440c98569004a 0x2a9a012c34d0006 0x5840ab407780ee) (w 0x55c0c8844a8107 0x54041867281bb 0x64c2b4804109e6 0x17c43368c2f0022)))) (q (q (q (w 0xe001802515e6 0x9625b8a670b01 0x20e06e80ed13f1 0x42001c34d0005) (w 0x1aaa001c00300ce 0x14e433340118a72 0x119432240f589e2 0x19ac2c98625062a)) (q (w 0x3d403484290326 0x19b433380630ce6 0x1ac433486710cee 0x3f4034c003001a) (w 0x26c56a865881eb 0x19a433685c70eba 0x19a4284808709b6 0x19dc03480f509b6))) (q (q (w 0x1b62034c003001a 0x2cc020409b9076 0x20ec338809f0eba 0x3433986670cf2) (w 0x19c4034809b0006 0x1a6001800d00c6 0x26e24481570e9d 0x27e03480630905)) (q (w 0x12204dc09b00d1 0x3d629d80b3821a 0x1b0207ec74f00d1 0x40e001811913c2) (w 0x3f408189590325 0x1b2436686c10956 0x40e00186c50d8e 0x21ac01085e10359))))) (q (q (q (q (w 0xf142ef817f04be 0x18d428f87bb0e36 0x59400081931062 0x1b4c3a781c301ea) (w 0x26c00186d50db6 0x18c212402180d2 0x306c04d80f48277 0x14920b0c0fd0042)) (q (w 0x28c158417f820a 0x28e16380030f76 0x10a405187bb1831 0x1c940ca40a38326) (w 0x28c37886f30fc2 0x18c07e810502c2 0x196a051c02100d2 0x1c2412987bb0bfa))) (q (q (w 0x2dc4ee860682c3 0x62403b8073030a 0x59400080f1015a 0x28c37b80fd02c2) (w 0x1a400181030042 0x8404d80788043 0x1b5c38a807c8043 0x1de03180030d82)) (q (w 0x3f409d89e11119 0x1f60108077058e 0x10340ff8117000d 0x27c33a81830316) (w 0x1dc0348003001a 0xea003c02100fa 0x840318007012a 0x1b742c58430800f)))) (q (q (q (w 0x21400186c10042 0xee00186d500d2 0x1de03181150e09 0x1dc3ba81150d8d) (w 0xec010806301fa 0x13ac491832280ef 0x1b0c088407d872a 0x174416386cf00fa)) (q (w 0x1a441c3862480fb 0x2cc01180e500d6 0x1dc2e8807d0b16 0x1c010806900c6) (w 0x3cc36240778076 0x1de010803b00ee 0x5203ec1150e9d 0x1dc03180410c02))) (q (q (w 0x27aa003c069000e 0xbe43c7801587e6 0x182415c8281018e 0x1a02042c117058e) (w 0x31c2c582f9002a 0x182415c80850502 0x7fc0e181170b72 0x1c2e883db081a)) (q (w 0x62c0c481850e9e 0x18c01d82c70306 0x1dc0b2802100d2 0x1bc433a807c800f) (w 0x840348063000e 0x1c0c08a80fc800f 0x18c0108007012a 0x18c0018098800f)))))) (q (q (q (q (q (w 0x135200ac007003a 0x29841bb871b01ce 0x8624488f1140e 0x265a01dc059000d) (w 0x1c00e816308ca 0x195a034c65500b3 0x11bc03484f100b2 0x8402488c101ae)) (q (w 0x13c43394021800e 0x8429d40598ce2 0x153c30d40699746 0x119429f803d09f6) (w 0x42418c86550502 0xca03bc8c1000e 0x18ea019c9fd075a 0x1dc15e82c5076e))) (q (q (w 0x163c02f4077800e 0x2304084865708ca 0x18f203ec0070066 0x1f415e82c5076e) (w 0x124019807709e2 0x2e8c02c802100d2 0x1d3c00a80070076 0x18c003801d084a)) (q (w 0x1a5c4be803c802b 0x54048803a8043 0x13e43af40158912 0x19cc17b86788067) (w 0x1241c5863a80d3 0x1de06380d70196 0x1f60248c3706b5 0x1162788077008a)))) (q (q (q (w 0x18b403bc99b0091 0x4845e080e102d6 0xbac0038023008a 0x18c212803b002a) (w 0x563a78007003a 0x1b5428f89870e45 0x18c2128014808b 0x16200ac007003a)) (q (w 0x2e8c38a817900ea 0x5600a80030076 0x22a02cc8f1048d 0x281c11d8845019e) (w 0x145a031c003037a 0x1d626e83cf02aa 0x140c1bb8a6b1255 0x122402c858f099a))) (q (q (w 0x69c3a5841e810b 0x8c0b583e109aa 0x16408e83770117 0x1c00a8075140e) (w 0x5403a80850912 0x1662448157000e 0x24ac11e837306fd 0x1d3c03584450256)) (q (w 0x164035809180c6 0x71a04ac007002a 0x5741e080bf02be 0x1b1c36a8247088a) (w 0x2541f280db09ea 0xec02c806b048e 0xee00380150006 0xc6018874f0eb9))))) (q (q (q (q (w 0x44c03986e7030d 0x163c1e0848f14a2 0x16403580db088a 0x54001803b0062) (w 0x1d3c3334007800e 0x19a200ac003008e 0x10a402a40318e9e 0x1243a786770cda)) (q (w 0x1d3c02a866c8077 0xea02ac475084e 0x11c2ba80150b1a 0x163402a8003000e) (w 0x1c0238575002a 0x52c53d40158006 0x19b402080d90077 0x17c400a8575180a))) (q (q (w 0x1d3c0018007008e 0x26340438678802b 0x199c02ac6770bc6 0xc00380470cd2) (w 0x15602a866880b3 0x14e046805b00a5 0x10a4029881f08f1 0x19b402a819300de)) (q (w 0x199c33b85e30aea 0x540018007008e 0x17c437040158e9e 0x1b22029c5750ce6) (w 0x5436686c10f32 0x3bc36b40558006 0x1c02380150aea 0x75202dc0550006)))) (q (q (q (w 0xb1c2c6836103de 0x16c02a806f802a 0x1c023857501f6 0x1542c680150006) (w 0x16e37086d680ab 0x1b2409f84f3088d 0xc00380470aea 0xed2039c055002a)) (q (w 0x15d4039836d0156 0x1c023801500a6 0x55a029c0550006 0x15d41b640558902) (w 0x45c0fb89fa80e7 0x24c36e817d0c9e 0x1b6c36080530da6 0xc00380470cd2))) (q (q (w 0x24c01a86ce812b 0x1b3408c86c501aa 0x24c02940358006 0x1ee03d81668133) (w 0x2ddc28d821d0181 0x1f2455281c70936 0x7dc12c807b007a 0x164037802302ae)) (q (w 0x11c2ba80350132 0x2540298003000e 0x2ac2234035802a 0xc01786c5027e) (w 0x1d740748c0480b3 0x14dc02a852280df 0xa1c03780ab0df2 0x16404c80730b1a))))))) (q (q (q (q (q (q (w 0xd400a80530aea 0x560018007008e 0x5433b80ab0ded 0x11c2ba805900e6) (w 0x5601a8003000e 0xc023874f15e5 0x540bd8015000e 0x2ac0204015800e)) (q (w 0x158c04e8014806b 0x281c094812c808f 0x1c00a801d0006 0x283c012858480a7) (w 0x1c6c08084a4804b 0xf43d584b706fa 0x5400380db017a 0xc02d40558006))) (q (q (w 0x5da02cc563003a 0x138423085b117d2 0x4c4240805280b7 0x14e00380150006) (w 0x13cc090807b0c05 0x14c004806f8082 0x1d3c2b1801d00b6 0x52004c01500aa)) (q (w 0x16c457405380b2 0x2afc00f813310a2 0x1d3c00484b1011a 0x1c00a800300aa) (w 0x540a480210013 0x4f200fc0070012 0x1560018667005e 0x16601180c109a1)))) (q (q (q (w 0x153202dc03b1809 0x39c01e83c50936 0x13bc2c784d1017a 0x1c00a8009003e) (w 0x7e00484ef00b2 0x1ce31f850b0895 0x540048149003d 0x14343401f800e)) (q (w 0xf407380a6800b 0x7c2688141017a 0x1fd43ca4095800e 0x1c04a80998ad6) (w 0x26402c801f0012 0x16600f8009000e 0x112c2988415006d 0x67c039812302d2))) (q (q (w 0x12c45bb835d1406 0x7c1b8837500b2 0x2400380150006 0xde50785c4803f) (w 0x11e36484f3008d 0xd6c580811b0c9d 0x1b0436e8031050e 0x2f40d880090006)) (q (w 0xc60118007003e 0x35c08d846f0cb9 0x166068867906b6 0x16437c8317090d) (w 0x12422a803100aa 0x11f43a781b1007a 0x134417780bd09ae 0x5400e80070046))))) (q (q (q (q (w 0xc600f80a50012 0x34a02ac60501b9 0xa1c02a80490036 0x742b18031008e) (w 0x1a200dc007002a 0x11c029801b00de 0x5400e80310046 0x540a480090ac6)) (q (w 0x56a00dc009000e 0x1d3c05e8c050076 0x8c00d800300a6 0x1c00480150292) (w 0x3e440e871a8063 0x62c0bc874f00f6 0xc362802f027e 0x1d3c02d81b0805f))) (q (q (w 0x301201dc023017a 0xd4001875d0106 0xbc1438563003a 0x6c00a803b0062) (w 0x79c0018007003e 0x1c00181490076 0x242b18015003a 0x82004c01b003e)) (q (w 0x1694010401b87da 0x2400a801f87da 0xe4c026402f800e 0x271c250859f06ee) (w 0xbc25883050a0a 0x1c00a800907da 0x2622d8032800f 0x5141ff80bb07e9)))) (q (q (q (w 0x11d200ac46517a2 0xc5c004402f887a 0x3400386648013 0xce3a780318006) (w 0x199402b8a7d11e9 0x1c00186ad0d66 0xd63a78033003a 0xcc00380570139)) (q (w 0xec17183a48077 0x1afa01ac007006a 0x1eac020864b0012 0x2601e871b01f2) (w 0x11540048029012d 0x1acc35c80bd007a 0xc35686ab0086 0xd4019801d000e))) (q (q (w 0x19c0198035003e 0x1d40424009800e 0xa4047808a8053 0x23c28183770912) (w 0x3403a8007048e 0x1c33280090006 0x199400680750122 0x1d3c00380090006)) (q (w 0xfb40a681ca8053 0x11fc1068247007e 0x1aac00186ad0012 0x1b2004c029000e) (w 0x1c0018009001a 0x3608e88988013 0x2600380670011 0x1aca008c0070021)))))) (q (q (q (q (q (w 0x1c35e806701ea 0x1adc17b86bf0022 0x1ab435580670d72 0x240828003000e) (w 0x1adc27a816e8023 0x5a014c009000e 0x4401480070d42 0x5e08a86708023)) (q (w 0xc35686a107d5 0xa6004817b000e 0xa402180c50eb1 0x4400480070d72) (w 0xf405886be8053 0x1ab4004807b0126 0x1af401886ab0006 0x44004817b000e))) (q (q (w 0x4606480038052 0x2400386b909e6 0x41404e80028053 0x3b404040318012) (w 0x8c01e87ab0e36 0xd610682468067 0xb8a01dc06b048d 0xa401883a5000e)) (q (w 0x1ae427981368053 0xc00f8009000e 0xec001401f8052 0x1adc1d281148053) (w 0xee0a4816c8063 0x1c35b84f50021 0x1ac03140118012 0xa401d80310022)))) (q (q (q (w 0x1c001801d0012 0x1e1738003803e 0x542004c3490005 0xa34001401181c6) (w 0x7e1968002803b 0xa014c1f90005 0xa4400140318402 0xfe09380028077)) (q (w 0xa021c11f0005 0xccc0014047861a 0x14e6108002809b 0xa02ac3510005) (w 0xc240014057860e 0x16e17d800280b3 0xa031c2fd0005 0x26f400140678606))) (q (q (w 0x1ae299800280d3 0x7ca036cae30005 0x15fc0014007800e 0x1ce2ce800280df) (w 0xa03ac10b0005 0x2aec001407b8662 0x21629680028107 0xa045c1390005)) (q (w 0x1284455400390de 0x2ba403f83aa8123 0x14a03fc0030092 0x17fc0d34095884a) (w 0x19a204bc0310006 0x22415e89e10fde 0x14c316858f00ba 0x1a1c05480af00fe))))) (q (q (q (q (w 0x114c02780970092 0x14c0ac84030b5e 0x1fe00480630f2e 0x180c0ac85ff0d0d) (w 0xc4031807f0242 0x22653e809480ff 0x163c0408bf50009 0xc403f80530c5a)) (q (w 0x122401040058f2e 0x1352002c00500ff 0x1a002c0050912 0x18d2003c207050a) (w 0x54c3d580cb04ae 0x114c316805d08a2 0x19a400280291566 0x122426a80090d5a))) (q (q (w 0x14c12981a08103 0x1eac12b863a812b 0x18b402e845102e2 0xa42b2809508a6) (w 0x1354040800503d6 0x168c46540958912 0xa450a84cd08a2 0x25404780050912)) (q (w 0x88a014c48909aa 0x1994338808104a6 0x160204ac0530052 0x283c267844f0b46) (w 0xb14023862b016a 0xd7c4f0830f057a 0x199402982530f2e 0x12240408029012a)))) (q (q (q (w 0x17ac3434005800a 0x69c229891d0032 0x135400281210062 0x52002c07f0912) (w 0x594602830b009a 0x62c480270002 0x1600480050112 0x18ec02482df087d)) (q (w 0x1db431d401581ae 0xa608a86b68033 0x163c1f78bf5034d 0x114c26a862d0046) (w 0x12244e384710092 0x3fc19785f48063 0x31c31d8be306d2 0x190430f82810092))) (q (q (w 0x1843048a8f0572 0xc402e822b044e 0x271c38186d5058e 0x29f4029828f09ea) (w 0x5c00480050912 0x14c0148a7d00a6 0x1134313404d94fa 0x454029407f8d2a)) (q (w 0x184226861e8103 0x54c0658014812b 0x14c0408b39012a 0x14026808514fa) (w 0x29f402980170912 0x5653e80530052 0x215c26d80630af1 0xe601c8052802f))))))))) (q (q (q (q (q (q (q (w 0xae01c80090055 0x122400b4015802a 0x4942388b928073 0xe62568039009b) (w 0x18e4e382470099 0x18c030824700fd 0x16244e380530072 0x1afa01cc489010a)) (q (w 0x1400a85890126 0x19e4351801680c7 0x2142c480630072 0x162448005002a) (w 0x200bc589004d 0x600a80050012 0xee431d84a90115 0x135c2488586800b))) (q (q (w 0x4c35e806d0a8e 0xaf435a867d0b22 0x3600680488027 0x5602984ad0459) (w 0x18ec16b84710019 0x271c00a822b02e2 0x19c4000848900a6 0x22453e80410daa)) (q (w 0xdc00c400d8012 0x89c4e3837f0a92 0x10402982450912 0x2240008a7d001a) (w 0x3624482a10ce2 0x400684db00d9 0x1774381400d8112 0x3600486d5001a)))) (q (q (q (w 0x3402082270061 0x19c40448a7d00a6 0xa453e8053022a 0x12006ca7d00a6) (w 0x1b436a84d702e2 0x1637f80530012 0x1c0c00487990da9 0x1dfc37f8053000a)) (q (w 0x163828671095a 0x14256887100a5 0x400685bd0b12 0x12b402640058912) (w 0x5400f802c802b 0xef45e38048802b 0x114422e835b0e8a 0x8402980090e2e))) (q (q (w 0x1224000800d002a 0xe7200ac005048a 0x19e400f8009005a 0x14c0028245002a) (w 0x1600685890002 0x1ae41af801313c1 0x16f402980090d5a 0x4e2c486bf011e)) (q (w 0x4c12980090d59 0x1adc35f80930d72 0x40068589000a 0x5c015800180a6) (w 0x1142002c0010012 0x60008005009e 0x174030810f0c3d 0x4540008053182a))))) (q (q (q (q (w 0x19c2002ca7d00a6 0x29f402980050302 0x29f4029817f0012 0xc4c33c40058012) (w 0x142c481251726 0x215a006c001020e 0x1dc000401380b2 0x400281070022)) (q (w 0x191c00389148023 0x278415f82530186 0x2433480130ce6 0x19bc33884f50386) (w 0x122402980110cbe 0x1af2003c00d0002 0x4e3598011821a 0x13543a28067091a))) (q (q (w 0x38c46683c10092 0x1994002815100ba 0x1224029800d000e 0x21fa002c001020e) (w 0x24334808d010e 0x2433484d9000f 0x94315400d80a6 0x1a44f082bd058a)) (q (w 0x19a40038673001a 0x1e02980050012 0x11f2006c7410065 0x174006401580d2) (w 0x247200bc05302a6 0xcc00683cb0656 0x3600a803500a6 0x12400bc0d7002d)))) (q (q (q (w 0x560038005002a 0x1c00280df025d 0x5c0024015802a 0x1e00380150092) (w 0x20fc0ea822b0571 0x3400240158ac6 0x1423a80490026 0x102003c007011e)) (q (w 0xe243c7400d9636 0x17431683c5007e 0x162409285d7009a 0xbc0b8863c802f) (w 0x1b5c17980eb0dae 0x158c02981d509e6 0x540254019802e 0x1744498004802b))) (q (q (w 0x1c00b81d4803f 0xe240d54017800a 0x8c0108121078a 0x174029801709e6) (w 0x2400280070032 0x1be40868b9e802f 0x162409281490092 0x1425e80168033)) (q (w 0x6742c78142804b 0xf3c42287a3007a 0xf04316838907ae 0x9e0fb8075078a) (w 0x52012c02501d5 0x1740028053004e 0x12406b8149003e 0x5c00c8025003e)))))) (q (q (q (q (q (w 0x3a00ac005000e 0x18b41c483d7007e 0x3e01183c50782 0x3200ac0090029) (w 0x19e4029867309e6 0x540028563000e 0x19ac07b866c801b 0x1400384bd0292)) (q (w 0x1ae2006c00d002a 0x1afc2c480530dc2 0x11d40248561000e 0x56006808f000a) (w 0x11d402481490021 0x3400a86b3011e 0x27ea002c005000e 0x30143ae804301da))) (q (q (w 0x30140218001000a 0x18a2000c009000a 0xb14321863d150e 0x15400040058cc6) (w 0x132c22480468003 0xb842d6801d00de 0x168413c805f00f6 0x14ea003c25108d2)) (q (w 0x4f4356400d8002 0x122008c0490cd2 0x109c1d280cd0822 0x16c05c8a56802b) (w 0x169400380150746 0x51a003c00d0002 0x28141be89df026a 0xfb42bb85070106)))) (q (q (q (w 0x20c200ac00100a6 0x1ae431e8709182e 0x16a200bc04913c2 0x20c01d86930712) (w 0xfb400a807303b6 0x92400b40158002 0x540298011000e 0x400a8079001a)) (q (w 0x13fc31540078616 0x4003801a801b 0x46000805302da 0x248a00bc4590081) (w 0x1143564019872a 0x1200ec00100a6 0x22da002c05300ea 0x17438b823302e2))) (q (q (w 0x414002871b07aa 0x1ac5f6891d00a6 0x1aca002c0230002 0x24740028631031a) (w 0x641d2801d0092 0x4011806b17da 0x41400380210902 0x74006801100a6)) (q (w 0x12045f68019074a 0x4003802100d6 0x4402981050046 0x6cc0d78112801b) (w 0x1114528806b123a 0x34008c0010046 0x53c28f8274801b 0x19a431a86ad0196))))) (q (q (q (q (w 0x314029401d8002 0x1e6c005401f8002 0xfb400d800f00d6 0x3340ba80230002) (w 0x340038053003e 0x2e0008af3003a 0x14007c0190bd1 0x401182e30006)) (q (w 0x34005801d000e 0x12403e8012800b 0x160068005019a 0xe5400188a70bdd) (w 0x5c02940078046 0x1c06640178002 0x19c40e182b9018e 0x2c3ad80050cca))) (q (q (w 0x4029800d0492 0x1600480550616 0x8c001801917d9 0x15c28340038002) (w 0x5400d400789ee 0x1941bb400b8002 0xfb40038053138e 0x15ca003c00b0002)) (q (w 0x9e4145807b09c6 0x28400280010dce 0x2e002800104a2 0x11ea006c3730121) (w 0x1b8435280158b32 0x4f433486790c1e 0x14c006874502e6 0x1c00183a50092)))) (q (q (q (w 0x8c0d5891d078e 0x4035800b0042 0x1edc02c84d08033 0x145078441075e) (w 0x305c5948620800b 0x1c5c08280190ce6 0x1c002800d0e8a 0x8401181ab123a)) (q (w 0x14c000806b0016 0x1a9400a80408033 0x185435686bf0d72 0x343a2801902e6) (w 0x6ac48e83c7000a 0xe94010802300d6 0x414000800b0006 0x16008800700a6))) (q (q (w 0xc005c13d0091 0x3626c86688007 0x12ac37783c71239 0x1af435c86b70cfe) (w 0x3400186ad0d66 0x4029802300d6 0x3a001c005000e 0x36000806b0046)) (q (w 0x14400b400b8016 0x19b433b86790852 0x1d6c00586690d62 0x340248093000e) (w 0x12400980050006 0xe0028003001a 0x18b4035807106dd 0x1d740008c050086))))))) (w 0x480550006 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h91 h95 h97 h103 h109 h112 h114 h117 h136
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u101 := (R u117 (R u109 (R u103 Z1892 103) 109) 117)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u117 Z1069 117),(R u98 Z2154 98),Z3813⟩,⟨Z347,Z1235,Z2488,Z3986⟩,⟨Z615,Z1478,Z2869,Z4155⟩,⟨Z792,Z1780,(R (R Z3120 u123 123) u128 128),Z792⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R Z2220 u123 123),Z3914⟩,⟨Z405,(R u82 Z1323 82),(R (R Z2641 u119 119) u123 123),Z4028⟩,⟨(R u109 Z657 109),Z1514,(R Z2933 u185 185),(R u109 Z657 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R Z3201 u190 190),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1172 95),Z2269,Z3938⟩,⟨Z497,Z1398,Z2693,Z4050⟩,⟨Z718,Z1546,Z2998,Z718⟩,⟨Z934,(R (R (R u103 (R Z2008 u101 101) 103) u111 111) u119 119),(R u63 Z3241 63),Z934⟩⟩,⟨⟨Z308,Z1212,(R u109 Z2363 109),Z3962⟩,⟨Z547,(R Z1441 u91 91),(R u117 Z2787 117),Z4097⟩,⟨(R u95 Z767 95),(R (R Z1631 u31 31) u160 160),(R u63 Z3030 63),(R u95 Z767 95)⟩,⟨(R u82 Z1009 82),(R u109 Z2091 109),Z3325,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1083 18),(R u98 Z2161 98),Z3872⟩,⟨Z384,Z1260,(R (R Z2538 u97 97) u114 114),(R Z4000 u112 112)⟩,⟨Z619,(R u95 Z1487 95),(R Z2884 u184 184),Z4163⟩,⟨Z796,(R u103 Z1791 103),(R u63 Z3125 63),Z796⟩⟩,⟨⟨Z175,Z1142,Z2229,Z3918⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),Z2647,Z4033⟩,⟨(R u109 Z664 109),Z1529,Z2946,(R u109 Z664 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z3223,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z244 u101 101),Z1185,(R u109 Z2309 109),Z3943⟩,⟨Z517,Z1403,(R Z2699 u114 114),Z4061⟩,⟨Z722,(R u127 (R u95 Z1583 95) 127),Z3007,Z722⟩,⟨Z953,Z2025,(R u63 Z3265 63),Z953⟩⟩,⟨⟨Z329,Z1218,Z2375,Z3966⟩,⟨Z565,Z1452,Z2794,Z4120⟩,⟨Z779,(R u95 Z1640 95),(R u63 Z3037 63),Z779⟩,⟨Z1021,(R u109 Z2097 109),Z3491,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1108 82),(R Z2193 u171 171),Z3899⟩,⟨Z391,Z1280,Z2594,Z4012⟩,⟨Z632,Z1501,Z2904,Z4167⟩,⟨Z808,(R u34 Z1813 34),Z3177,Z808⟩⟩,⟨⟨Z185,(R (R Z1153 u31 31) u151 151),Z2241,(R Z3923 u91 91)⟩,⟨(R u65 Z449 65),Z1356,Z2678,(R Z4039 u91 91)⟩,⟨Z701,Z1535,(R (R Z2961 u123 123) u125 125),Z701⟩,⟨(R u82 Z902 82),(R u98 Z1944 98),(R (R Z3227 u125 125) u128 128),(R u82 Z902 82)⟩⟩,⟨⟨Z287,Z1190,(R (R (R u109 (R Z2326 u101 101) 109) u111 111) u125 125),Z3950⟩,⟨Z524,Z1413,(R (R (R u117 (R Z2750 u101 101) 117) u119 119) u125 125),Z4068⟩,⟨(R (R Z748 u31 31) u143 143),(R u127 (R u95 Z1595 95) 127),(R Z3015 u114 114),(R (R Z748 u31 31) u143 143)⟩,⟨(R Z969 u91 91),(R u103 Z2041 103),(R u63 Z3269 63),(R Z969 u91 91)⟩⟩,⟨⟨(R u103 Z333 103),Z1225,(R u63 Z2401 63),Z3975⟩,⟨Z601,Z1466,(R u63 Z2811 63),(R Z4135 u112 112)⟩,⟨Z783,(R u98 Z1735 98),(R Z3093 u188 188),Z783⟩,⟨(R Z1046 u53 53),Z2106,Z3521,(R Z1046 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1119 82),Z2211,Z3903⟩,⟨Z400,(R Z1287 u91 91),(R Z2620 u179 179),Z4018⟩,⟨Z650,Z1507,(R (R Z2910 u119 119) u128 128),Z650⟩,⟨Z820,(R u98 Z1829 98),Z3187,Z820⟩⟩,⟨⟨(R u1 Z206 1),Z1158,Z2257,(R Z3931 u112 112)⟩,⟨Z459,(R (R Z1366 u31 31) u155 155),Z2682,(R Z4046 u91 91)⟩,⟨Z706,Z1540,Z2992,Z706⟩,⟨(R u82 Z910 82),(R Z1955 u101 101),(R u63 Z3235 63),(R u82 Z910 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1197,Z2344,Z3958⟩,⟨Z539,Z1437,(R Z2778 u53 53),Z4076⟩,⟨(R u95 Z758 95),Z1617,(R u63 Z3023 63),(R u95 Z758 95)⟩,⟨(R u82 Z998 82),Z2053,(R u63 Z3273 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u103 Z342 103),Z1229,(R Z2458 u176 176),Z3980⟩,⟨Z611,(R (R Z1473 u31 31) u157 157),Z2862,(R Z4140 u112 112)⟩,⟨Z787,Z1746,Z3112,Z787⟩,⟨(R u117 Z1058 117),(R u98 Z2145 98),Z3639,(R u117 Z1058 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1070,(R u98 Z2157 98),Z3854⟩,⟨Z380,Z1236,(R Z2511 u53 53),Z3988⟩,⟨Z616,Z1481,(R Z2880 u184 184),Z4156⟩,⟨Z793,Z1781,(R Z3121 u123 123),Z793⟩⟩,⟨⟨(R u65 Z130 65),Z1133,(R (R Z2221 u111 111) u123 123),Z3915⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),(R (R Z2642 u119 119) u123 123),Z4030⟩,⟨(R u109 Z659 109),Z1515,(R Z2934 u185 185),(R u109 Z659 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z3220,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1178 u119 119),(R Z2270 u112 112),Z3939⟩,⟨Z498,Z1399,(R Z2694 u114 114),Z4054⟩,⟨Z719,Z1547,Z3001,Z719⟩,⟨Z935,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u63 Z3242 63),Z935⟩⟩,⟨⟨Z314,Z1214,(R u109 Z2364 109),Z3963⟩,⟨Z551,(R Z1442 u91 91),(R u117 Z2788 117),(R Z4115 u112 112)⟩,⟨(R Z772 u111 111),(R u95 Z1633 95),(R u63 Z3031 63),(R Z772 u111 111)⟩,⟨(R u82 Z1010 82),Z2093,Z3327,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1094 18),Z2166,Z3895⟩,⟨Z385,Z1267,(R u34 (R u18 Z2551 18) 34),Z4006⟩,⟨Z620,Z1490,Z2897,Z4164⟩,⟨Z797,Z1792,(R u63 Z3128 63),Z797⟩⟩,⟨⟨Z176,Z1148,Z2230,Z3919⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2652,(R Z4034 u91 91)⟩,⟨Z665,Z1532,Z2958,Z665⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z275,Z1186,(R (R (R u109 (R Z2323 u101 101) 109) u111 111) u125 125),(R Z3944 u91 91)⟩,⟨Z518,Z1404,(R u117 Z2733 117),Z4062⟩,⟨Z723,(R u127 (R u95 Z1588 95) 127),Z3010,Z723⟩,⟨Z962,Z2028,(R u63 Z3266 63),Z962⟩⟩,⟨⟨(R u103 Z330 103),Z1222,(R Z2381 u112 112),Z3970⟩,⟨Z593,Z1454,Z2795,Z4121⟩,⟨Z780,(R Z1658 u128 128),Z3071,Z780⟩,⟨Z1023,Z2100,Z3495,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1109 82),(R Z2195 u171 171),Z3900⟩,⟨Z395,(R Z1282 u91 91),Z2607,Z4014⟩,⟨Z645,Z1502,(R (R Z2906 u119 119) u128 128),Z645⟩,⟨Z814,(R u98 Z1826 98),Z3183,Z814⟩⟩,⟨⟨Z187,(R (R Z1154 u31 31) u151 151),Z2242,Z3924⟩,⟨(R u65 Z450 65),(R (R Z1362 u31 31) u155 155),Z2679,(R (R Z4041 u91 91) u112 112)⟩,⟨Z702,Z1536,(R (R Z2964 u123 123) u125 125),Z702⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),(R u63 Z3232 63),(R u82 Z903 82)⟩⟩,⟨⟨Z288,Z1191,(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R Z3952 u112 112)⟩,⟨Z529,Z1432,(R (R u117 (R Z2751 u101 101) 117) u125 125),(R Z4070 u112 112)⟩,⟨(R (R Z749 u31 31) u143 143),(R u127 (R u95 Z1599 95) 127),(R Z3016 u114 114),(R (R Z749 u31 31) u143 143)⟩,⟨Z970,(R u103 Z2043 103),(R u63 Z3270 63),Z970⟩⟩,⟨⟨(R u103 Z335 103),Z1226,Z2448,Z3977⟩,⟨Z605,(R (R Z1469 u31 31) u157 157),(R u63 Z2815 63),(R Z4137 u112 112)⟩,⟨Z784,(R u98 Z1736 98),(R Z3094 u188 188),Z784⟩,⟨(R Z1048 u53 53),(R u109 Z2109 109),Z3553,(R Z1048 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3907⟩,⟨Z401,(R u82 Z1316 82),Z2623,Z4019⟩,⟨(R u109 Z651 109),Z1509,(R Z2911 u128 128),(R u109 Z651 109)⟩,⟨(R Z826 u112 112),(R u98 Z1836 98),(R Z3198 u190 190),(R Z826 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1160 95),Z2258,Z3934⟩,⟨Z486,(R (R Z1367 u31 31) u155 155),Z2690,(R Z4047 u91 91)⟩,⟨Z714,Z1541,Z2994,Z714⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u103 Z1991 103),(R u63 Z3237 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z1199,Z2345,Z3959⟩,⟨Z542,Z1438,(R u117 Z2781 117),Z4077⟩,⟨Z761,(R (R Z1628 u31 31) u160 160),(R u63 Z3024 63),Z761⟩,⟨(R u82 Z1000 82),Z2056,(R u63 Z3274 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u103 Z344 103),Z1230,(R Z2459 u176 176),Z3982⟩,⟨Z612,(R u95 Z1474 95),Z2863,Z4147⟩,⟨Z789,(R u103 Z1777 103),Z3113,Z789⟩,⟨(R u117 Z1059 117),(R u98 Z2148 98),Z3756,(R u117 Z1059 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),(R u98 Z2158 98),Z3866⟩,⟨Z382,Z1247,(R Z2513 u53 53),Z3995⟩,⟨Z617,(R u95 Z1484 95),(R Z2881 u184 184),Z4157⟩,⟨Z794,(R u103 Z1789 103),(R (R Z3122 u123 123) u128 128),Z794⟩⟩,⟨⟨Z139,Z1136,(R (R Z2222 u111 111) u123 123),Z3916⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),(R (R Z2645 u119 119) u123 123),Z4031⟩,⟨(R u109 Z660 109),Z1516,(R Z2935 u185 185),(R u109 Z660 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z3221,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1182,(R Z2271 u112 112),Z3940⟩,⟨(R Z510 u66 66),Z1400,(R Z2696 u114 114),(R Z4056 u112 112)⟩,⟨Z720,Z1548,Z3003,Z720⟩,⟨Z949,(R (R (R u103 (R Z2010 u101 101) 103) u111 111) u119 119),(R u63 Z3244 63),Z949⟩⟩,⟨⟨Z317,Z1215,(R u109 Z2365 109),(R Z3964 u91 91)⟩,⟨Z556,(R Z1444 u91 91),(R u117 Z2789 117),Z4116⟩,⟨Z777,(R u95 Z1634 95),(R u63 Z3035 63),Z777⟩,⟨(R u82 Z1011 82),Z2094,Z3328,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1103 82),Z2170,Z3896⟩,⟨Z386,Z1268,(R u34 (R u18 Z2557 18) 34),Z4010⟩,⟨Z621,(R Z1498 u125 125),Z2898,Z4165⟩,⟨Z804,(R Z1796 u97 97),(R u63 Z3137 63),Z804⟩⟩,⟨⟨Z177,(R (R Z1150 u31 31) u151 151),Z2233,Z3921⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2664,(R Z4035 u91 91)⟩,⟨(R Z694 u142 142),Z1533,(R (R Z2959 u123 123) u125 125),(R Z694 u142 142)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),(R (R Z3225 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z276,Z1187,(R (R u109 (R Z2324 u101 101) 109) u111 111),Z3945⟩,⟨Z519,Z1407,(R (R (R u117 (R Z2747 u101 101) 117) u119 119) u125 125),Z4063⟩,⟨Z724,(R u127 (R u95 Z1589 95) 127),(R Z3012 u114 114),Z724⟩,⟨(R Z964 u91 91),Z2031,(R u63 Z3267 63),(R Z964 u91 91)⟩⟩,⟨⟨Z331,Z1223,(R u63 Z2388 63),(R Z3972 u112 112)⟩,⟨Z594,Z1457,Z2799,Z4122⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),Z3079,Z781⟩,⟨Z1025,(R u109 Z2102 109),Z3496,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1113 82),Z2198,(R Z3901 u91 91)⟩,⟨Z398,(R Z1283 u91 91),(R Z2616 u179 179),Z4016⟩,⟨Z646,Z1503,(R (R Z2907 u119 119) u128 128),Z646⟩,⟨Z815,(R u98 Z1827 98),Z3184,Z815⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1155 u31 31) u151 151),Z2252,Z3925⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u155 155),Z2680,(R Z4042 u91 91)⟩,⟨Z703,Z1538,Z2965,Z703⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),(R u63 Z3233 63),(R u82 Z906 82)⟩⟩,⟨⟨Z289,Z1192,Z2329,Z3955⟩,⟨Z530,Z1433,(R (R (R u117 (R Z2752 u101 101) 117) u119 119) u125 125),Z4073⟩,⟨(R (R Z750 u31 31) u143 143),(R u95 (R Z1600 u91 91) 95),(R Z3017 u114 114),(R (R Z750 u31 31) u143 143)⟩,⟨(R u18 Z981 18),(R u103 Z2044 103),(R u63 Z3271 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u103 Z336 103),Z1227,(R Z2456 u176 176),Z3978⟩,⟨Z606,(R (R Z1470 u31 31) u157 157),(R u63 Z2824 63),(R Z4138 u112 112)⟩,⟨Z785,(R u98 Z1739 98),(R Z3096 u188 188),Z785⟩,⟨(R u117 Z1053 117),(R Z2114 u97 97),Z3613,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1121 82),(R Z2218 u111 111),(R Z3909 u112 112)⟩,⟨Z403,(R u82 Z1319 82),Z2630,Z4023⟩,⟨(R u109 Z653 109),Z1510,Z2912,(R u109 Z653 109)⟩,⟨(R Z827 u112 112),(R u98 Z1837 98),(R Z3199 u190 190),(R Z827 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z1163 95),Z2259,Z3936⟩,⟨Z488,Z1394,Z2691,(R Z4048 u91 91)⟩,⟨Z716,Z1542,Z2995,Z716⟩,⟨Z917,(R (R (R u103 (R Z2005 u101 101) 103) u111 111) u119 119),(R u63 Z3238 63),Z917⟩⟩,⟨⟨Z300,Z1200,(R u109 Z2361 109),Z3960⟩,⟨Z543,Z1439,(R u117 Z2782 117),Z4078⟩,⟨(R u95 Z762 95),(R (R Z1629 u31 31) u160 160),(R u63 Z3025 63),(R u95 Z762 95)⟩,⟨(R u82 Z1007 82),(R Z2063 u112 112),Z3317,(R u82 Z1007 82)⟩⟩,⟨⟨(R u103 Z345 103),Z1231,(R Z2460 u176 176),(R Z3983 u91 91)⟩,⟨Z613,(R u95 Z1475 95),Z2865,Z4149⟩,⟨Z790,(R u103 Z1778 103),(R (R Z3118 u123 123) u128 128),Z790⟩,⟨(R u117 Z1064 117),(R u98 Z2151 98),Z3774,(R u117 Z1064 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1081 18),(R u98 Z2160 98),Z3871⟩,⟨Z383,Z1248,(R u117 Z2525 117),Z3996⟩,⟨Z618,(R u95 Z1485 95),(R Z2883 u184 184),Z4162⟩,⟨Z795,(R u103 Z1790 103),(R Z3123 u128 128),Z795⟩⟩,⟨⟨Z172,Z1139,Z2223,Z3917⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R (R Z2646 u119 119) u123 123),Z4032⟩,⟨(R u109 Z663 109),Z1528,(R Z2938 u185 185),(R u109 Z663 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z3222,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1184,(R Z2275 u112 112),Z3942⟩,⟨Z512,Z1401,(R Z2697 u114 114),Z4059⟩,⟨Z721,Z1551,Z3004,Z721⟩,⟨Z950,Z2011,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z950⟩⟩,⟨⟨Z328,Z1216,Z2374,Z3965⟩,⟨(R Z564 u91 91),Z1447,Z2793,Z4118⟩,⟨Z778,(R u95 Z1637 95),(R u63 Z3036 63),Z778⟩,⟨(R u82 Z1012 82),(R u109 Z2096 109),Z3488,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1107 82),(R Z2191 u171 171),Z3897⟩,⟨Z389,Z1271,(R u34 (R u18 Z2560 18) 34),Z4011⟩,⟨Z630,Z1500,Z2901,Z4166⟩,⟨Z805,(R u34 Z1811 34),(R (R Z3149 u45 45) u53 53),Z805⟩⟩,⟨⟨Z184,(R (R Z1151 u31 31) u151 151),Z2236,Z3922⟩,⟨(R u65 Z447 65),Z1337,Z2671,(R Z4036 u91 91)⟩,⟨Z700,Z1534,(R (R Z2960 u123 123) u125 125),Z700⟩,⟨(R u82 Z901 82),(R u98 Z1943 98),(R (R Z3226 u125 125) u128 128),(R u82 Z901 82)⟩⟩,⟨⟨Z283,Z1189,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3946⟩,⟨Z522,Z1412,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4064⟩,⟨(R (R Z747 u31 31) u143 143),(R u127 (R u95 Z1594 95) 127),(R Z3013 u114 114),(R (R Z747 u31 31) u143 143)⟩,⟨(R Z967 u91 91),(R u103 Z2040 103),(R u63 Z3268 63),(R Z967 u91 91)⟩⟩,⟨⟨Z332,Z1224,(R u63 Z2392 63),Z3973⟩,⟨Z599,Z1465,(R Z2805 u114 114),Z4123⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),(R Z3092 u188 188),Z782⟩,⟨Z1037,(R u109 Z2103 109),Z3517,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1115 82),Z2200,Z3902⟩,⟨Z399,(R Z1285 u91 91),(R Z2619 u179 179),(R Z4017 u91 91)⟩,⟨(R u109 Z648 109),Z1504,(R (R Z2909 u119 119) u128 128),(R u109 Z648 109)⟩,⟨Z817,(R u98 Z1828 98),Z3185,Z817⟩⟩,⟨⟨Z194,(R u95 Z1157 95),Z2253,Z3929⟩,⟨Z455,(R (R Z1364 u31 31) u155 155),Z2681,(R Z4044 u91 91)⟩,⟨Z705,Z1539,Z2966,Z705⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R u63 Z3234 63),(R u82 Z907 82)⟩⟩,⟨⟨Z293,Z1196,Z2342,Z3957⟩,⟨Z531,Z1436,Z2753,Z4075⟩,⟨(R u95 Z753 95),Z1606,(R u63 Z3019 63),(R u95 Z753 95)⟩,⟨(R u82 Z997 82),(R u103 Z2047 103),(R u63 Z3272 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u103 Z341 103),Z1228,(R Z2457 u176 176),Z3979⟩,⟨Z607,(R (R Z1471 u31 31) u157 157),Z2859,(R Z4139 u112 112)⟩,⟨Z786,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3111,Z786⟩,⟨Z1057,(R u34 Z2128 34),Z3635,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1126,(R (R Z2219 u111 111) u123 123),Z3912⟩,⟨Z404,(R u82 Z1322 82),Z2636,(R Z4025 u112 112)⟩,⟨(R u109 Z654 109),Z1513,Z2919,(R u109 Z654 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R Z3200 u190 190),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u95 Z1169 95),Z2265,Z3937⟩,⟨Z489,Z1395,Z2692,(R Z4049 u91 91)⟩,⟨Z717,Z1545,Z2997,Z717⟩,⟨Z922,(R (R u103 (R Z2006 u101 101) 103) u111 111),(R u63 Z3239 63),Z922⟩⟩,⟨⟨Z305,Z1202,(R u109 Z2362 109),Z3961⟩,⟨Z545,Z1440,(R u117 Z2783 117),Z4081⟩,⟨(R u95 Z764 95),(R (R Z1630 u31 31) u160 160),(R u63 Z3029 63),(R u95 Z764 95)⟩,⟨(R u82 Z1008 82),Z2064,Z3318,(R u82 Z1008 82)⟩⟩,⟨⟨(R u103 Z346 103),Z1234,(R Z2461 u176 176),(R Z3984 u91 91)⟩,⟨Z614,(R u95 Z1476 95),Z2866,Z4154⟩,⟨Z791,(R u103 Z1779 103),(R (R Z3119 u123 123) u128 128),Z791⟩,⟨(R u117 Z1065 117),(R u98 Z2152 98),Z3800,(R u117 Z1065 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
