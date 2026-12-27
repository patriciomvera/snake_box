import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155659) (lf 106115288719529) (lf 133606435250403) (lf 155659)) (node (lf 7969822190145161576584) (lf 1745101) (lf 16712016057) (lf 7969822190145161576584)) (node (lf 127005875364007) (lf 53331750412365) (lf 123154966773776) (lf 127005875364007)) (node (lf 106114751783085) (lf 136903762043081) (lf 1687630) (lf 106114751783085))) (node (node (lf 13490135177) (lf 103916399648939) (lf 128108541313192) (lf 13490135177)) (node (lf 121506840682651) (lf 5973352521) (lf 67077994807388) (lf 121506840682651)) (node (lf 58827831877675) (lf 120410953392339) (lf 1245208) (lf 58827831877675)) (node (lf 11289920815357093109778) (lf 120960977617050) (lf 136354475212896) (lf 11289920815357093109778))) (node (node (lf 113261375783055) (lf 106115557187741) (lf 15906472108) (lf 113261375783055)) (node (lf 6509830173) (lf 119860593524939) (lf 3350935) (lf 6509830173)) (node (lf 11879686315) (lf 14564368533) (lf 105565330604086) (lf 11879686315)) (node (lf 12416622741) (lf 121510733455517) (lf 12416622741) (lf 12416622741))) (node (node (lf 5838675991) (lf 1581121) (lf 134156727763122) (lf 5838675991)) (node (lf 434221) (lf 15906611405) (lf 3293523) (lf 434221)) (node (lf 4058562945784431853582) (lf 1777753) (lf 1523770) (lf 4058562945784431853582)) (node (lf 828762948696850582) (lf 778327) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1368201) (lf 136901614297257) (lf 1892455) (lf 1368201)) (node (lf 6107144219) (lf 56630687948871) (lf 1007731) (lf 6107144219)) (node (lf 3825606697) (lf 114912858316945) (lf 133050571571216) (lf 3825606697)) (node (lf 106114751783057) (lf 136903762026649) (lf 1753174) (lf 106114751783057))) (node (node (lf 95118293082253) (lf 103366643826842) (lf 130307900334283) (lf 95118293082253)) (node (lf 103914386137229) (lf 14564335817) (lf 1007727) (lf 103914386137229)) (node (lf 102816082665643) (lf 119861130461395) (lf 113260167282716) (lf 102816082665643)) (node (lf 133603213631667) (lf 6510321755) (lf 1917034) (lf 133603213631667))) (node (node (lf 114910844690577) (lf 106115557073053) (lf 7449927759) (lf 114910844690577)) (node (lf 4362346513) (lf 5436448843) (lf 3260709) (lf 4362346513)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 123157516910646) (lf 12685025453)) (node (lf 9002857885867424759956) (lf 1008927827197329612) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 14429659287) (lf 292768064666533920) (lf 13724918087124272185396) (lf 14429659287)) (node (lf 1482925) (lf 1695823) (lf 3309933) (lf 1482925)) (node (lf 97318524510351) (lf 53332287348761) (lf 117660629778496) (lf 97318524510351)) (node (lf 35737953558581) (lf 436900847076180000) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 1630351) (lf 9150449853405433594024) (lf 127558852821158) (lf 1630351)) (node (lf 6107389979) (lf 14430052551) (lf 8255332459) (lf 6107389979)) (node (lf 12416589993) (lf 123709085556881) (lf 102264782405656) (lf 12416589993)) (node (lf 797232803100295312) (lf 9150593986187708924056) (lf 128657491050586) (lf 797232803100295312))) (node (node (lf 1171471) (lf 35738222026781) (lf 129758144512170) (lf 1171471)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 909375) (lf 8117288054694580748428)) (node (lf 102266259734699) (lf 7852466261) (lf 128653330300956) (lf 102266259734699)) (node (lf 3825639445) (lf 6510321749) (lf 2031736) (lf 3825639445))) (node (node (lf 7674638256168252850312) (lf 4362592311) (lf 63228563054643) (lf 7674638256168252850312)) (node (lf 88521223381137) (lf 7315496973) (lf 3244331) (lf 88521223381137)) (node (lf 15906349229) (lf 423386199232135190) (lf 136351656640566) (lf 15906349229)) (node (lf 279253416822489110) (lf 6510338139) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 1253401) (lf 12953559217) (lf 136355885252788) (lf 1253401)) (node (lf 1324114368627277863) (lf 4058707078566841466894) (lf 3187075) (lf 1324114368627277863)) (node (lf 96768768688270) (lf 53332287234073) (lf 128655746220096) (lf 96768768688270)) (node (lf 66524816023607) (lf 15101305041) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 891803995751956616) (lf 4501284810151336230954) (lf 1908841) (lf 891803995751956616)) (node (lf 14631256219) (lf 15503843527) (lf 8255266875) (lf 14631256219)) (node (lf 15637881001) (lf 1728595) (lf 119856968712216) (lf 15637881001)) (node (lf 1466419) (lf 4501428942933745811482) (lf 126458870415456) (lf 1466419))) (node (node (lf 11745239183) (lf 4362575917) (lf 1639370194860736556) (lf 11745239183)) (node (lf 1318945) (lf 120410416455883) (lf 1843393) (lf 1318945)) (node (lf 3288703019) (lf 16443416787) (lf 105564793733166) (lf 3288703019)) (node (lf 12685058227) (lf 6510321693) (lf 12685058227) (lf 12685058227))) (node (node (lf 116560313385109) (lf 516155) (lf 549502383035138098) (lf 116560313385109)) (node (lf 123705863938193) (lf 13758980237) (lf 3178821) (lf 123705863938193)) (node (lf 61026184060971) (lf 118761685926086) (lf 119859250413626) (lf 61026184060971)) (node (lf 100617327796375) (lf 6376087639) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 119309428007049) (lf 869298094524989600) (lf 66527433523256) (lf 119309428007049)) (node (lf 12282306727) (lf 114363102478478) (lf 100065222246416) (lf 12282306727)) (node (lf 35737416622125) (lf 119311441764505) (lf 119860592590926) (lf 35737416622125)) (node (lf 66524816023577) (lf 1013430876934635680) (lf 66524816023577) (lf 66524816023577))))) (node (node (node (node (lf 17314234378) (lf 106115288719513) (lf 15705358563) (lf 17314234378)) (node (lf 7969822190145161560200) (lf 14228750536) (lf 16711884985) (lf 7969822190145161560200)) (node (lf 15503581351) (lf 53331750412361) (lf 126453501706256) (lf 15503581351)) (node (lf 97318524526737) (lf 119311441666201) (lf 136353267253326) (lf 97318524526737))) (node (node (lf 92919001391241) (lf 103916399583387) (lf 136355079848104) (lf 92919001391241)) (node (lf 103914386186389) (lf 14027399367) (lf 67077994807356) (lf 103914386186389)) (node (lf 58827831894059) (lf 133605092925651) (lf 136349643374616) (lf 58827831894059)) (node (lf 102816619602099) (lf 120960977551514) (lf 128658296356966) (lf 102816619602099))) (node (node (lf 114908697043081) (lf 103916399665309) (lf 7449960551) (lf 114908697043081)) (node (lf 2214797329) (lf 128656686547147) (lf 3178789) (lf 2214797329)) (node (lf 12684992683) (lf 16443482325) (lf 113261912113206) (lf 12684992683)) (node (lf 16443187381) (lf 121510733389981) (lf 16443187381) (lf 16443187381))) (node (node (lf 47832447000599) (lf 35738222010417) (lf 133605831098546) (lf 47832447000599)) (node (lf 160532187676712) (lf 14832738445) (lf 3318163) (lf 160532187676712)) (node (lf 4058562945784431820814) (lf 53332287348821) (lf 133053390143546) (lf 4058562945784431820814)) (node (lf 101167352037526) (lf 778319) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1630345) (lf 136901614297241) (lf 495452590436827174) (lf 1630345)) (node (lf 3959644179) (lf 127007486189767) (lf 1007723) (lf 3959644179)) (node (lf 11879653543) (lf 123709085573321) (lf 136349106503696) (lf 11879653543)) (node (lf 106114751766673) (lf 123709622395033) (lf 136353804124246) (lf 106114751766673))) (node (node (lf 112710479126669) (lf 103366643761306) (lf 130307900137643) (lf 112710479126669)) (node (lf 121506572181645) (lf 15638077641) (lf 1007711) (lf 121506572181645)) (node (lf 129204361732267) (lf 133055269994707) (lf 119857237147676) (lf 129204361732267)) (node (lf 102266796671155) (lf 6241869909) (lf 133056611369066) (lf 102266796671155))) (node (node (lf 6493974569610265067656) (lf 864795044787683500) (lf 7449927727) (lf 6493974569610265067656)) (node (lf 6509830161) (lf 6241787981) (lf 3309861) (lf 6509830161)) (node (lf 11879686285) (lf 1761367) (lf 126456051843126) (lf 11879686285)) (node (lf 1499191) (lf 1008927827197329564) (lf 1499191) (lf 1499191))) (node (node (lf 118209782161559) (lf 292768064666468384) (lf 136905641320661) (lf 118209782161559)) (node (lf 12081004712) (lf 61028331806795) (lf 3309941) (lf 12081004712)) (node (lf 96218744414351) (lf 66526426882073) (lf 119859653066816) (lf 96218744414351)) (node (lf 31339772813337) (lf 436900847076114464) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 1368215) (lf 9150449853405299277976) (lf 1044962122311188646) (lf 1368215)) (node (lf 120409073885339) (lf 15503794375) (lf 8255332443) (lf 120409073885339)) (node (lf 11879653513) (lf 123709085524113) (lf 105563317338136) (lf 11879653513)) (node (lf 864788446912544912) (lf 1794139) (lf 1785946) (lf 864788446912544912))) (node (node (lf 3154255887) (lf 4362575931) (lf 129758144315562) (lf 3154255887)) (node (lf 8117414157133615939732) (lf 1663051) (lf 67077592039486) (lf 8117414157133615939732)) (node (lf 128654538801323) (lf 5973385237) (lf 1277980) (lf 128654538801323)) (node (lf 7852204085) (lf 53332555767837) (lf 136355683172466) (lf 7852204085))) (node (node (lf 7674638256168252833928) (lf 4362592303) (lf 549502933931933778) (lf 7674638256168252833928)) (node (lf 106113677893785) (lf 14027432139) (lf 3211569) (lf 106113677893785)) (node (lf 15906218125) (lf 119311441748167) (lf 105565599039546) (lf 15906218125)) (node (lf 101717107957927) (lf 6510338135) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 101715094446217) (lf 12953526449) (lf 2039929) (lf 101715094446217)) (node (lf 100617059377319) (lf 114912858300615) (lf 3219847) (lf 100617059377319)) (node (lf 96768768655502) (lf 66526963769369) (lf 1572928) (lf 96768768655502)) (node (lf 31339772715033) (lf 15101304993) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 10268844169) (lf 4501284810151336230938) (lf 136904835915977) (lf 10268844169)) (node (lf 3394471143134332141588) (lf 15503909063) (lf 8255135803) (lf 3394471143134332141588)) (node (lf 15637749897) (lf 63227757764691) (lf 123155503644696) (lf 15637749897)) (node (lf 32439284441139) (lf 4501428942383386017818) (lf 128657893703776) (lf 32439284441139))) (node (node (lf 13892722831) (lf 4362575901) (lf 130307900154029) (lf 13892722831)) (node (lf 2214830105) (lf 129206509478091) (lf 16644833472) (lf 2214830105)) (node (lf 3288702989) (lf 14295916693) (lf 123156980039726) (lf 3288702989)) (node (lf 12148170901) (lf 123709890978005) (lf 12148170901) (lf 12148170901))) (node (node (lf 116560313417877) (lf 4228309039) (lf 133605898215603) (lf 116560313417877)) (node (lf 106113677861009) (lf 14832771277) (lf 3293509) (lf 106113677861009)) (node (lf 61026184060967) (lf 118761685926038) (lf 123157785346106) (lf 61026184060967)) (node (lf 828762948696850582) (lf 6376087631) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 6789122479188201341064) (lf 178126521466952) (lf 16712114361) (lf 6789122479188201341064)) (node (lf 127005875314855) (lf 114363102445710) (lf 105562780467216) (lf 127005875314855)) (node (lf 35737416622121) (lf 123709622509769) (lf 123159127523406) (lf 35737416622121)) (node (lf 106115288719541) (lf 1859683) (lf 106115288719541) (lf 106115288719541))))) (node (node (node (node (lf 1171593) (lf 136902151184567) (lf 16242229475) (lf 1171593)) (node (lf 1269787) (lf 1630279) (lf 136904835801273) (lf 1269787)) (node (lf 15503646887) (lf 53331750412305) (lf 128652524994576) (lf 15503646887)) (node (lf 106114751783081) (lf 136903762043033) (lf 123159664394326) (lf 106114751783081))) (node (node (lf 110511187435657) (lf 102816351084699) (lf 1925227) (lf 110511187435657)) (node (lf 103914386186381) (lf 14564270279) (lf 67077994676284) (lf 103914386186381)) (node (lf 10994736874783114616842) (lf 133605361361107) (lf 102265050841116) (lf 10994736874783114616842)) (node (lf 133602945179827) (lf 120410617757850) (lf 1884262) (lf 133602945179827))) (node (node (lf 114910844559501) (lf 103916399599773) (lf 7449960527) (lf 114910844559501)) (node (lf 4362346521) (lf 128657491853515) (lf 3195173) (lf 4362346521)) (node (lf 11611234445) (lf 14832803989) (lf 117659958689846) (lf 11611234445)) (node (lf 12685058197) (lf 123709890928797) (lf 12685058197) (lf 12685058197))) (node (node (lf 5838921751) (lf 35737953509409) (lf 2007157) (lf 5838921751)) (node (lf 1417385) (lf 15906480269) (lf 3162467) (lf 1417385)) (node (lf 4058562945234340462606) (lf 53332287348809) (lf 136351925076026) (lf 4058562945234340462606)) (node (lf 100617260679318) (lf 1843297) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1237135) (lf 106115288703129) (lf 128108608643239) (lf 1237135)) (node (lf 3959644171) (lf 13893181639) (lf 1007707) (lf 3959644171)) (node (lf 12416524455) (lf 114912858284177) (lf 85772107743256) (lf 12416524455)) (node (lf 106114751733905) (lf 136903761928345) (lf 123159932829786) (lf 106114751733905))) (node (node (lf 112161729937549) (lf 102816283967642) (lf 129207851638955) (lf 112161729937549)) (node (lf 121508719730837) (lf 15638143177) (lf 1007679) (lf 121508719730837)) (node (lf 129205167038635) (lf 133055538430163) (lf 123155772080156) (lf 129205167038635)) (node (lf 133053122248883) (lf 6241869901) (lf 136355146301546) (lf 133053122248883))) (node (node (lf 7674566190327676371080) (lf 864795044384964764) (lf 7449731119) (lf 7674566190327676371080)) (node (lf 6510092321) (lf 7315529805) (lf 3326245) (lf 6510092321)) (node (lf 15906250925) (lf 423386749323591702) (lf 128655075131446) (lf 15906250925)) (node (lf 279253966913945622) (lf 1008927827197264028) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 14429905047) (lf 292768064398032928) (lf 136905641320629) (lf 14429905047)) (node (lf 1368103) (lf 61028331806791) (lf 3342709) (lf 1368103)) (node (lf 792729753094504590) (lf 66526963769429) (lf 123158187999296) (lf 792729753094504590)) (node (lf 35737953558569) (lf 436900846807679008) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 1630359) (lf 1531963) (lf 127558852591782) (lf 1630359)) (node (lf 12483526811) (lf 127008023109831) (lf 8255332411) (lf 12483526811)) (node (lf 15637815465) (lf 1008921229322191048) (lf 113259898847256) (lf 15637815465)) (node (lf 864788446912512144) (lf 4501428942933745877066) (lf 133055537627226) (lf 864788446912512144))) (node (node (lf 43433863553039) (lf 4094124061) (lf 129207784521898) (lf 43433863553039)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 2040033) (lf 8117414157133615939724)) (node (lf 128655344107691) (lf 14564368595) (lf 136349911810076) (lf 128655344107691)) (node (lf 7852236853) (lf 6510321741) (lf 7852236853) (lf 7852236853))) (node (node (lf 99516339658901) (lf 532543) (lf 549502933931933746) (lf 99516339658901)) (node (lf 123705863938201) (lf 14832738507) (lf 3277107) (lf 123705863938201)) (node (lf 8707709976289488486540) (lf 119311441748119) (lf 113262180548666) (lf 8707709976289488486540)) (node (lf 101717107957911) (lf 6510338127) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 119307280490633) (lf 12953526433) (lf 66528238960696) (lf 119307280490633)) (node (lf 11745435815) (lf 114363102478534) (lf 83572547584016) (lf 11745435815)) (node (lf 96218677297294) (lf 123709622509781) (lf 136352327729216) (lf 96218677297294)) (node (lf 66524279136281) (lf 15101272273) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11342585993) (lf 4501284810151336165402) (lf 136904835915945) (lf 11342585993)) (node (lf 3394471143134332141580) (lf 5436416071) (lf 8255348829) (lf 3394471143134332141580)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 126454038577176) (lf 8560118009301034123400)) (node (lf 32439284424723) (lf 120410684874907) (lf 1835104) (lf 32439284424723))) (node (node (lf 113811198713999) (lf 106115557187765) (lf 15906717900) (lf 113811198713999)) (node (lf 2214830097) (lf 129207314784459) (lf 3285391) (lf 2214830097)) (node (lf 7315267629) (lf 14832836821) (lf 1425454) (lf 7315267629)) (node (lf 16443154611) (lf 123709890977997) (lf 16443154611) (lf 16443154611))) (node (node (lf 1237015) (lf 516151) (lf 134156727894226) (lf 1237015)) (node (lf 123705863905425) (lf 15906513101) (lf 3342661) (lf 123705863905425)) (node (lf 61026049810471) (lf 118761685827734) (lf 126456320278586) (lf 61026049810471)) (node (lf 101167352135846) (lf 778331) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7969714099905612644488) (lf 1679561) (lf 136905641107641) (lf 7969714099905612644488)) (node (lf 15503532199) (lf 113813011087502) (lf 113259361976336) (lf 15503532199)) (node (lf 35737416622097) (lf 136904298930391) (lf 126457662455886) (lf 35737416622097)) (node (lf 101717107974297) (lf 63229100089443) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1237129) (lf 101717107875993) (lf 16242262243) (lf 1237129)) (node (lf 3959660571) (lf 47834058006599) (lf 1121530463204868280) (lf 3959660571)) (node (lf 3825541159) (lf 123709085573325) (lf 1179664) (lf 3825541159)) (node (lf 97318524493969) (lf 123709622493337) (lf 128657222615126) (lf 97318524493969))) (node (node (lf 2885902347) (lf 103366643826858) (lf 61030211084363) (lf 2885902347)) (node (lf 121508719730843) (lf 15638012103) (lf 67077457805372) (lf 121508719730843)) (node (lf 10994736881380184383498) (lf 133605361377491) (lf 105563585773596) (lf 10994736881380184383498)) (node (lf 133603213615283) (lf 1810525) (lf 136354877866086) (lf 133603213615283))) (node (node (lf 114910844559497) (lf 106115557138589) (lf 7449960495) (lf 114910844559497)) (node (lf 6509830169) (lf 128657491869899) (lf 3227941) (lf 6509830169)) (node (lf 15906218155) (lf 16443416725) (lf 119858981978166) (lf 15906218155)) (node (lf 16443154581) (lf 123709890863261) (lf 16443154581) (lf 16443154581))) (node (node (lf 12282175639) (lf 292768064666533936) (lf 8121131123) (lf 12282175639)) (node (lf 1482921) (lf 8707854109071898132620) (lf 3244397) (lf 1482921)) (node (lf 97318524510375) (lf 66526963769431) (lf 113262583201856) (lf 97318524510375)) (node (lf 1515577) (lf 436900847076180048) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1368207) (lf 106115288604825) (lf 127558852821190) (lf 1368207)) (node (lf 6107127819) (lf 127008023060679) (lf 1007675) (lf 6107127819)) (node (lf 15637749927) (lf 123709085573265) (lf 100065759117336) (lf 15637749927)) (node (lf 864788446912544936) (lf 9150593986187843240136) (lf 126458467762266) (lf 864788446912544936))) (node (node (lf 112161730035853) (lf 1548349) (lf 129758144512202) (lf 112161730035853)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 909407) (lf 6936696433977169445004)) (node (lf 129205167055019) (lf 133055538446547) (lf 126454307012636) (lf 129205167055019)) (node (lf 133053390684339) (lf 6241869853) (lf 1982578) (lf 133053390684339))) (node (node (lf 7674638256168252850316) (lf 4362592315) (lf 1990771) (lf 7674638256168252850316)) (node (lf 53330676293661) (lf 5436448781) (lf 3309863) (lf 53330676293661)) (node (lf 12684992653) (lf 423386749323493398) (lf 1490998) (lf 12684992653)) (node (lf 279253966913847318) (lf 995415378645057692) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 117659959230615) (lf 12953559225) (lf 134706483601589) (lf 117659959230615)) (node (lf 56628540203047) (lf 4058707078566841499662) (lf 3252619) (lf 56628540203047)) (node (lf 96768768688294) (lf 53332287332377) (lf 126456722931776) (lf 96768768688294)) (node (lf 35737953558553) (lf 15101305049) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 1630375) (lf 67623924949035) (lf 127008761233574) (lf 1630375)) (node (lf 14631010459) (lf 14430101703) (lf 8255266907) (lf 14631010459)) (node (lf 12416524425) (lf 1008921229187940496) (lf 117657945423896) (lf 12416524425)) (node (lf 864788446778294416) (lf 4501428942933745877018) (lf 136354072559706) (lf 864788446778294416))) (node (node (lf 5301985295) (lf 4362575925) (lf 1941613) (lf 5301985295)) (node (lf 8117414157133615890572) (lf 12175328513094859710474) (lf 2040001) (lf 8117414157133615890572)) (node (lf 1417261) (lf 14832804051) (lf 100067235512366) (lf 1417261)) (node (lf 12416622771) (lf 53332555702301) (lf 12416622771) (lf 12416622771))) (node (node (lf 117108525703317) (lf 4228341815) (lf 549502933931802674) (lf 117108525703317)) (node (lf 106113677893777) (lf 15906480331) (lf 3350935) (lf 106113677893777)) (node (lf 1433647) (lf 118211661586583) (lf 117660227125306) (lf 1433647)) (node (lf 101717107859607) (lf 794719) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 119309428007061) (lf 12953460897) (lf 66528238829624) (lf 119309428007061)) (node (lf 127005338443943) (lf 936862535504150670) (lf 85771570872336) (lf 127005338443943)) (node (lf 1450033) (lf 136903762043093) (lf 117661569302606) (lf 1450033)) (node (lf 35737953542169) (lf 15101206689) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 13490069641) (lf 4501284809600976371738) (lf 136355080093896) (lf 13490069641)) (node (lf 103914654638235) (lf 5973286983) (lf 8255152189) (lf 103914654638235)) (node (lf 1400875) (lf 12470512453668838203410) (lf 128653061865496) (lf 1400875)) (node (lf 63225878470707) (lf 120960977617098) (lf 133055940280416) (lf 63225878470707))) (node (node (lf 13892968591) (lf 106115557187757) (lf 15906717868) (lf 13892968591)) (node (lf 4362346525) (lf 129207314800843) (lf 3326211) (lf 4362346525)) (node (lf 7315365933) (lf 16443449557) (lf 102266795671606) (lf 7315365933)) (node (lf 12685090997) (lf 123709890977949) (lf 12685090997) (lf 12685090997))) (node (node (lf 3691192343) (lf 516143) (lf 134156727894194) (lf 3691192343)) (node (lf 1008911880453030032) (lf 14027432077) (lf 3162443) (lf 1008911880453030032)) (node (lf 4058562945784431853606) (lf 118211594469526) (lf 128655343566906) (lf 4058562945784431853606)) (node (lf 101167352135830) (lf 6376054863) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 7969822186296669536392) (lf 1745097) (lf 16712016089) (lf 7969822186296669536392)) (node (lf 12282355879) (lf 1712209) (lf 119856431841296) (lf 12282355879)) (node (lf 11215841098488869093392) (lf 123709622509721) (lf 128656685744206) (lf 11215841098488869093392)) (node (lf 136901614297269) (lf 194621209395299) (lf 136901614297269) (lf 136901614297269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa0a2dac32706b1 0xa8c17c45b78552 0x1a41ae45b985fa 0x1694225853c8b77) (w 0x16fe01981608b7b 0x1482205c0ef0815 0x17062d8859d06e6 0x170e01e830905f1)) (q (w 0x103a2e2c2a90721 0x341ae45c78802 0xa0a2e5c2fb0b93 0x94429b45cd8706) (w 0xf5c1f645cf84a6 0x12ca2e9c0cd0ba3 0x3c17d45d58936 0x176600682fc8baf))) (q (q (w 0x108a2edc2bf073d 0xb4c2db45dd821e 0xa0a2f0c2fb0bbf 0xbe22f1c309061a) (w 0x4bc0ba45e58022 0x57a2f4c0ff0bcf 0x6a40ef415f81de 0x17b607f81e28bd7)) (q (w 0x15622f7c25d0a81 0x16922f8c4970932 0x178417e45f38886 0x105408c81dc8bc3) (w 0x32428045f581f6 0xd9c1f645f7819a 0x17ee08184148bf3 0x11c22fec30f05f5)))) (q (q (q (w 0x6dc0d545ff8386 0x177e19a85de8c03 0x9aa301c1010821 0x834075460584aa) (w 0x1826127826a8c0f 0x1562305c3d707d5 0xc2c141460d891a 0x184614a82f48c1f)) (q (w 0x181a307c3bd0c1d 0xde42e64607841e 0x184e18382828b9b 0x154230ac1990435) (w 0x185e2a4854506ce 0x15242b681f10b41 0x186e0c080ea8c33 0x13240d084bd09a9))) (q (q (w 0x12f626c827a8343 0x130607184c10999 0x6c613d81b109ba 0x10ca264c25b0a71) (w 0x100421844cd825e 0x13661e983ea89ab 0x7141a280ad00b5 0x157c24d8590815b)) (q (w 0x40420a45f18be2 0x187e24484b28c3b 0x14e612a825f0a71 0x16a310c25504d9) (w 0xf0c05846238376 0x189e12f81628c4b 0x89a314c4430b51 0xc5a315c23d0346))))) (q (q (q (q (w 0xbec17e82a905a6 0x18b6223853c8553 0xebc2c6462f8b52 0xa0418b46318a5a) (w 0x119c23b463384fe 0x18de03181ce8c6b 0x9a231cc29905f5 0x67c10d463b8476)) (q (w 0x39407482108c7b 0x151c077858e8c7f 0x11de1b984768c83 0x8a2321c1190561) (w 0x76a322c1b7037e 0x6640e841db8332 0x11de0fa84768c8f 0x4d2324c01505f5))) (q (q (w 0x3b40e741358282 0x19360bb826c8c97 0x193e0f781f10a45 0x5ca328c2bf05f9) (w 0x8c41344653802e 0x195e09781708cab 0x7320b1c0ef02c5 0x5240b8465980be)) (q (w 0x42c0b8465b8286 0x137e27884de8cbb 0xe92307c3bb0c1d 0x5f4283465f857e) (w 0x11d2331c53d0cc3 0xfdc17d447588ca 0x199e0fa85748ccb 0xa0a334c29505f9)))) (q (q (q (w 0xef41cf466b877a 0x8d611a85268cdb 0x4c337c01706bd 0x19ce19e82828ce3) (w 0x65a33ac01706b9 0xdd41ae467781d2 0x177e2ef835c8cf3 0x19ee1ba837b0505)) (q (w 0xe8233ec29706bd 0xcdc141467f85aa 0x1a0e1dd866a8d03 0x64e0ca80e50325) (w 0xd620cac19f08ad 0xc2c30942f385e6 0x1a160d481e48c27 0x1472343c1a90459))) (q (q (w 0xa041e6468981de 0xc9c1ad43cb8796 0x1a2e2e685ba879b 0xe841a1c34308b9) (w 0x12b4134468d864a 0x1a4615f82f48d1f 0xda41f446938c26 0x68407146958956)) (q (w 0x12ae255834c8343 0x118a33fc67f0749 0x8cc10d46978352 0xa8c20a469984b2) (w 0x2441cc469b8556 0xe2c1c382828d3b 0xe2e18283ec870f 0x1a7e0308369069d)))))) (q (q (q (q (q (w 0x1a8614183210581 0x1a8e0298005009d 0xe62352c29506bd 0x5d2353c48d0752) (w 0x179417a465d8cba 0x1aa622684b28bcb 0x117a355c5bd0965 0x18c1a746ad8352)) (q (w 0x1abe117822a80c7 0xfa2358c065069d 0xee41f446b38752 0x3e410381e28d6b) (w 0x137626e827a8d6f 0x1ea35cc48f0965 0x97429b46bb8036 0x103c00b84108a6f))) (q (q (w 0x196612e86588d7b 0x11e21f3c3a907cd 0x2fc34746bf83ea 0xd6400a835a8d1f) (w 0x19660fa86588d83 0x176234cc0910d31 0x78a2ecc67d052e 0x1b1600b86c3802a)) (q (w 0x774363c01303bd 0x1b2e030834e8d93 0x1b3612782330431 0x78a367c091072d) (w 0x540f246d18222 0x1b5614c84168da7 0x177620785dd082d 0xe5a36bc0910439)))) (q (q (q (w 0x8140f146d9810a 0x1b761d483ea8db7 0x13223ec47d03bd 0xaf433646df8036) (w 0x82c03381de8cdb 0x9ee26d827a8dc3 0x12ca26dc2bd073d 0x11c2371c48d07ba)) (q (w 0x1b9622e8463037a 0xd2234ec49b0d39 0xdd4360434980ae 0x1ba6160842e8dcf) (w 0x1762375c33f0d81 0xcf436046ed857e 0x1bc61dd85da8ddf 0xd62379c2410451))) (q (q (w 0x7bc13646f5852a 0x1ade03386b68def 0x742353c3d10d4d 0x9740e6425784ae) (w 0x1bee1e9834e8df3 0xe2a37ec48d0729 0xf44359438b87c6 0x1a7e1eb869e8d67)) (q (w 0xa031c36900c5 0x130c0714003897e 0x130e26280e2897f 0x38a262c4c701c5) (w 0x13c427240e38996 0x130e27984c2898f 0x1382262c4ef0989 0x138c13d44cb89c6))))) (q (q (q (q (w 0xe26b800284f7 0xe2a26bc3dd0d39 0xf84358438b8196 0x138e14d832889c3) (w 0xe52272c4970965 0x50c09944ef856a 0x1822278c22d0452 0xae42f244f38466)) (q (w 0xd0e19b83428d3b 0xce622f833908c5 0x1392358c0650df1 0x18bc25944e5888a) (w 0x1c0616282f48dff 0xbf211cc2390981 0x4140f147038532 0x1c1e08c84228e0b))) (q (q (w 0x12ca384c31908c1 0xd7a255c0610956 0xad437e470b8536 0x1c3e0a384408e1b) (w 0x1c4e2178711886a 0x4fc21c827b09d1 0x1c5615f83a2827f 0xbf238bc1e704d9)) (q (w 0xafc3894719802a 0x1c6e18c835a8e27 0x22604483af072d 0xd7a38ec059016d) (w 0xcb41ac471f8022 0x139e27384388e43 0x77a391c28f081d 0x41420b472583fa)))) (q (q (q (w 0xa6c2dd47278536 0x1ca620086e48b77 0x132395c401085d 0x1b4385472d85b2) (w 0x1b02398c3270e5f 0xa3c1ac4733864e 0x3c626780f086b3 0x1ba2149c293082d)) (q (w 0x133e200872b05aa 0x6b239ac29b06b9 0x1cde116822b0372 0x1ce6140832b0cd9) (w 0x10d4217812d0881 0x8fc096822a8e77 0x1cfe0d481dc8e7b 0x1d061e183c10505))) (q (q (w 0x10bc21a82e10e1d 0x131426881248e1f 0x1d0e148835c824b 0x7940f181b7035d) (w 0x1d1e1b083ec8e8b 0xdde1c083770505 0x10bc21a843b0261 0x1d2620d840e8703)) (q (w 0x1cd2391c41b0e45 0xe24141474b80da 0xb6c2db438d871a 0xcac1cf45b7867a) (w 0x1d3e0d682268e9b 0x117a3a8c4010d79 0xd842e8447d88fa 0x1c1603387048ea7))))))) (q (q (q (q (q (q (w 0x8a23aac2db0505 0x69c23047578352 0xa4025475988da 0x1d760d486c88eb7) (w 0x1d32391c4010e45 0x1d7e389870f0502 0x4c23b0c295081d 0x130c2694763828e)) (q (w 0xa5c2e5417f82fe 0xd7400984168987 0x12f426f82b689a7 0x12f615f875e856f) (w 0xbd226fc7410745 0xafc2f245cb8516 0x1d9615685dc8ebf 0xbea3b3c2b305f1))) (q (q (w 0x1dae14c87698076 0x1db613d84eb08d1 0x1bb23b7c29706b9 0xcc43b64771864e) (w 0x6d625384a1036a 0xbd2198c28d05f5 0xaec17a435386a6 0x1bf615986fc8edb)) (q (w 0xe3e13e8281071d 0x1b52340c2d50d01 0xa6420a4773820a 0xcd41964775820a) (w 0x1d963b2840e8eef 0x1d223bcc01306b9 0xc741a647498516 0x95a3bec0610ef7)))) (q (q (q (w 0x4542114257833e 0xb64016477f855a 0x1e0e20085dc8f03 0x4ec16783330361) (w 0x26e04e809b0212 0x154209dc37f06b9 0x1d1c1ad41b183f2 0x4bc11642cf87aa)) (q (w 0xf5600981728667 0xb123a3c4010869 0x17823c2c2fd0612 0x19f414b835d066a) (w 0xda41e983ec8f0f 0x1e2e247853e8f13 0xe045808d0005 0x8dc13481b30949))) (q (q (w 0x5e40bd84be8117 0xf1c1e28282811b 0x12fe15d85c28367 0x170e11581b90459) (w 0x11723c6c0930455 0x5ca3c7c33f066a 0x12bc1f347918072 0x12be097822a87cf)) (q (w 0xca23c9c4010f1d 0x5c0ba4795866a 0x19ae19e866a8f2f 0x4d60b9813502e9) (w 0x89a3ccc2d30589 0xb5c160479b834e 0x1e7e21a879d8862 0x3aa3d0c00b0099))))) (q (q (q (q (w 0x1c42123c249048e 0xa0a388c72b0802 0x10043c986bd055a 0x69c236845e8f27) (w 0x1e8e07b816e88db 0x1e960b8800f02dd 0x2c4059814f0059 0xad615a83988f4f)) (q (w 0xd723d4c28b0505 0x1da2241c1e30906 0x192c20b4769852e 0x1eae1eb859c8c97) (w 0x9323d6c03f05f9 0x1ddc1ae47af8372 0xe8c19b87548eef 0x1ec61518755874a))) (q (q (w 0x118c22e81bd0355 0x1e663cc82fa837b 0x78a2efc5df05f5 0xcd41ae47b38202) (w 0x10ba3dac2970cfa 0x105a3b1c4350ec6 0x1ec417c47b7852a 0xa3c14147b185fa)) (q (w 0xacc21b84328f73 0x19a42ef86a4886f 0x48c10c45df852a 0x1eee0a884408247) (w 0x1ef60078011082d 0xc5a3dfc015082d 0xbfc3b347c18d36 0x1f0e19b832a8ecf)))) (q (q (q (w 0x9aa3e2c0ef0b31 0x8940f247c782fa 0xff61fe84548f93 0xb5e21882d70869) (w 0x1f2e01b803309f9 0x13262e784c90a81 0x14a2e7c7c50a91 0x32c27d47c58056)) (q (w 0x21c29947cd8ada 0x1eec11547cf8ac2 0x159a3ddc2d70862 0x61430d47d1806e) (w 0x14de12f85368c37 0x115a2f7c2550bdd 0x4a40754457863a 0x117c19c85fe8fa7))) (q (q (w 0x1f5e18283ea8fab 0x105a3ecc2990031 0x100420847db8802 0x1f7e0df82268fbb) (w 0x1f86088810d02dd 0x1f23f1c3370651 0x4ac09a40218042 0x196c11547e582ea)) (q (w 0x6dc3ef465b8252 0x444086816c8fbf 0x1fa618285808fcf 0x14623f5c0ff02e9) (w 0x7923f6c59706e6 0x12e42ad41b7836e 0xe9433f82c28fdf 0x1fc607f81e48587)))))) (q (q (q (q (q (w 0x1dde00887770e3d 0x1fce1d483b90a55 0x12c02882df005d 0x1fde12e854e8feb) (w 0x10d23cfc12f0f3d 0x119438447f9825e 0x18c63f986308e13 0x1ef43f9c10302e5)) (q (w 0x1ff607a87908ff7 0x1ffe18883130505 0x11621eac00d07a9 0x24c1d04801863a) (w 0x201615684229007 0x171a403c4850232 0x78a404c2ad054a 0xf417c480b8902))) (q (q (w 0xaac211480d861e 0xd9c1b5851a901f 0x148c1b485a09023 0xdcc28b48119022) (w 0x162e408858b0b0a 0x204608a810f02e5 0x204e13e82c50b71 0x150a40ac2d90169)) (q (w 0xdec3354817806e 0x19ae1aa879486f7 0x1dea3e6c5f70f99 0x1b43f843d987b2) (w 0x2261ee80888fe3 0x1ad2031c3d300c5 0x3438f40cf819e 0x1df61ee877c87a7)))) (q (q (q (w 0x1ae237bc2510ded 0xf84365424f849e 0x12ae1f084aa8d97 0x1392044c48d0111) (w 0x11c422f44e587b6 0x3fc3a248198672 0x203615f880c9037 0x1ec240ec0150829)) (q (w 0xc1429447b1857e 0x7ec075452989ee 0x3fc0b9481f8402 0x104414984229043) (w 0x209600681e29047 0x1922413c1310861 0xb5c2204829807e 0xf642c2482b8862))) (q (q (w 0x18aa2c2c59f0b1a 0x77a315c0e90266 0x6a43ea482d80d6 0x20c61e3867a905f) (w 0x16ba419c1a301d5 0xfc0b9483588ce 0x1c0e01f8702906f 0x117241cc12f0f49)) (q (w 0x24c1d1483b864e 0x8ac1228832907b 0xe40ba483f845a 0x210e0d482269083) (w 0x5d2363c6c70e7d 0xa943394845807e 0xf62152c35b06be 0xa6c20a467386d6))))) (q (q (q (q (w 0x20960078824908f 0x10c2424c28d05ed 0x772218c82b029a 0xdac31a484b81fe) (w 0x213608081dc8c6b 0x77c0f180fb1065 0xe5c38484a4909f 0x214603681e28e13)) (q (w 0x1d7a429c1850f45 0x4bc429485585fe 0x18de0fa863690af 0x21663ef87e101d5) (w 0x216e0ff820901d5 0x150a42ec20101d5 0x87242fc57d01de 0x111c2d1486184b2))) (q (q (w 0x21c29548638896 0x219601986268a57 0x219e12c825b0a7d 0x1a7a31ec4950c79) (w 0x24429548698512 0x1254248855e8a57 0x19402f851690d7 0x21b60cf81cc8a2f)) (q (w 0x145c28780610a89 0x30c06385008a2f 0x154407785a68a8b 0x19fc15283a08aa3) (w 0xab42da42a5864e 0x1940e742a7854e 0x86e12c821a8cff 0x1ab2437c06703c5)))) (q (q (q (w 0x210a23dc82f08f6 0x7ec42e8871825a 0x3bc31b485d84de 0x21d6062826890e7) (w 0xb94220487783de 0x2bc01583c885cb 0x5f431048798166 0x65618e819490f7)) (q (w 0x15ca43ec0870435 0x111c2bf46618cc2 0x44c0c7487f889a 0x1472440c04f009a) (w 0x74c0b74883818a 0x6a423041d3844e 0xa2422482f0910b 0x54c0a6804e910f))) (q (q (w 0x222e2c583ec9113 0x1b22446c0f502e5 0x9ea447c1a90faa 0x8dc11c48918762) (w 0x4bc21887a4846f 0xed41d884dc8473 0x1cfe009873e8763 0x1b52448c3b51121)) (q (w 0xf543d948938206 0x208c08a8119112b 0x208a301c6030202 0x105a208c4111022) (w 0x24c38a46c38d86 0x1e4608187908e2b 0x1c4c21782dd0bc9 0xbfc2f24897857e)))))))) (q (q (q (q (q (q (q (w 0x226e01f81349133 0x1b5a410c8251041 0x96435c46d784b2 0x8cc12c82688d73) (w 0x139e26284e6913b 0xca244fc2590965 0x227219cc4630672 0xc1c34e48a183e2)) (q (w 0xf5e1eb86dc8d3b 0x18f22eac2590ba9 0x96410c463d84b2 0x1b7601b81648433) (w 0x123c1d480910e11 0x123c12c80910c2a 0x5040a684328c2b 0x1c26326816e829b))) (q (q (w 0x6e60dc81bf03b9 0x17ce2f986290b45 0x1642314c1f104d1 0x13622c8c48b091a) (w 0xfa41b38583060a 0x228e244859489b3 0x1812452c6b30a8d 0xfc3f948a782fa)) (q (w 0x10ee21d84328fe7 0x16aa451c48d1145 0x102a2d5c48b0912 0x4bc42048a98512) (w 0xa1c1b286fa9083 0x10ee096843a850f 0x13641f483670a15 0x22ae222858089b3)))) (q (q (q (w 0xee429a85290bf1 0x1fa428344d989b2 0x17e6225857c8a53 0x122c2cd47e9889a) (w 0x22be20e8414915b 0x17e625986a90bf1 0xfb41d483050af1 0x60c0b8457987d2)) (q (w 0x6c428748b18252 0x199c28941b18c9e 0x3cc0b946678c9e 0x112c0b148b3830e) (w 0x22d60f886b082c7 0x166a45bc0fd0525 0x14a41f6459b892e 0x22ee22685809173))) (q (q (w 0x13e628581f109f1 0x13fa45ec3a90b25 0x8ec29948bf8752 0x8740ac86089183) (w 0x1aa20acc0910952 0x12a422b421d891e 0x12cc119815888af 0xb3409f41598936)) (q (w 0x73a09fc4a1094a 0x4143ec42cd82b6 0x128600d80670076 0x18ba252c8c104d1) (w 0x5523ecc5bd0802 0x123c2b048c3845e 0x231e01580b0918b 0x20b60fe81a51059))))) (q (q (q (q (w 0x1320acc25502b1 0x122c2d448c985c6 0xcf41a2807c9197 0x233e0d38228919b) (w 0x232468c48d0b25 0x67c400408d898e 0x191e3238226898f 0x3aa400c0c10a4d)) (q (w 0xd9c37d41418282 0x32c27b46fb8512 0x125c2cb48d38182 0x4c03e48d58b5a) (w 0x2366247855e91af 0x158a306c48f0c19 0x12ca46dc48f0912 0x123427f48dd9176))) (q (q (w 0x2386246858e91bf 0x158a471c0bd0a59 0x144a2b1c4930936 0x1652472c0cd018e) (w 0x158e2b18559092a 0x165606380c10a19 0x160a473c2890b49 0xad2474c51506e6)) (q (w 0xdcc27a42b5892e 0xfac47483050a16 0x51c395430587d2 0xee429a43738e8e) (w 0xee61dc8532892f 0xc1229ac2c51091 0x17041f4472b8752 0x31c27a484987ca)))) (q (q (q (w 0xd1402c48e98196 0x23721a2c0af016a 0x237612f8555091e 0x237412f821d0ac1) (w 0x23760c58278843b 0x122c46c48eb81ae 0x18bc15f837291b3 0x1d7c46c43738b7a)) (q (w 0x3ac1b984b291db 0x6941b9c8ed02ae 0x87417f825f0d92 0x23be15f876291db) (w 0x236c259875f0c5d 0x55c17f88ed11e3 0x23b61f6821d04be 0xfb417f837311e1))) (q (q (w 0x87447681fb02ae 0x1d6a10ec0c704be 0x87445e43738316 0x8761b480c707d2) (w 0x21c2476c2890d95 0x1d740fd80eb047e 0x23c645d84b31196 0x1a1242ec85d0eb9)) (q (w 0x41431c88f3801a 0x206420185d105fe 0x97c478885d0c56 0x12dc0d48369018e) (w 0x187a10ec157043a 0x12ca478c5af1176 0x22642e848f58b56 0x18bc47a4899857e)))))) (q (q (q (q (q (w 0x55c478889911eb 0x8741b480c704be 0x164c3bd85ae91ef 0xda410e88f70ef7) (w 0x2314259421d80c2 0x100436148f79176 0x116c38740fb81f6 0x1a42361c3a3074a)) (q (w 0x1a7c2e8828505fe 0x12ca34fc369018e 0x23dc34f862f11b2 0x1aaa34fc25f02ae) (w 0x8040ab86ff01f6 0x97c34f860d043a 0x3ec34f877a81f7 0x1d7207dc06106d2))) (q (q (w 0x3ee07d821d0402 0x101414c88250ca1 0x8041a588f5097a 0x55c07d88f10ef6) (w 0x874030836904be 0x87633781e281f7 0x1624193834b80da 0x1e3c37244bd81f6)) (q (w 0x20ec37586e48cdf 0x17fa34fc7310806 0xb3c2c045ff8dd6 0xd0405b80290a52) (w 0x25414883910e82 0x7541e682a506be 0xf942ff846101d6 0x162413a826f064e)))) (q (q (q (w 0x1c425e81fb040a 0x1622167c0fb018e 0x8041a5434181f6 0x12dc34f434b864e) (w 0xb3c1a58340897b 0xc9c3b884bc859f 0xb3e07d82cf0b12 0xd061f286311091)) (q (w 0x1cac45f87ed0af1 0x9244754305860a 0x3ac25b8341060a 0x1b240d280c700e2) (w 0x1c41824249859e 0x26443c4305818e 0xd0402c83050697 0x162403883e50646))) (q (q (w 0x12dc06380fb059e 0x924137827503f6 0xa0418a8050860b 0xa441b083911172) (w 0x1c7c1af835b0016 0xc142ff846103aa 0x12dc124827504e6 0x3ec2c4807107ca)) (q (w 0x3e40f14249818e 0x1624124820100da 0x22f41f4424981f6 0x31c03883e50b82) (w 0xc560368588860b 0x1d941ae434181f6 0x1de42e282fa88c3 0x12dc14b88250f6a))))) (q (q (q (q (w 0xf942c4834103c6 0x92612480fb00e2 0x92410282cf0609 0x92601d8786840b) (w 0xb3e03681050d09 0x162425b88190806 0x8140d4885d0c56 0x1aaa102c0fb02ae)) (q (w 0x187c2d7430582ae 0x118614a84608683 0x208a25ec80f05f5 0x1a4419645798026) (w 0x23c22e2c3350b8a 0x101a2ffc20504be 0x1184352835d0b8a 0x17fc18a8589052a))) (q (q (w 0x3ec03883e5096e 0xe7439d4071840a 0x16f41a040fb8e7a 0x81412f815700e2) (w 0x90406b827880e3 0x81614a835c81af 0x148218ac61f0b65 0xe76382834180e2)) (q (w 0xc12035c06b0439 0x8761ce825f118a 0x16bc2d4883507f9 0x8741018520860b) (w 0x12dc291421d80e2 0x80c382407180e2 0x1d721fec071073b 0x16f418a85b38406)))) (q (q (q (w 0x55c03883fd096e 0xd02038c21d04be 0x11cc26c4315873a 0x10c40968190873b) (w 0x90406982788323 0x97c18a86aa87fb 0x1ac2c444d982ae 0xb5c38980fb073a)) (q (w 0x68c1fe80eb025a 0x101410186c90322 0x16cc26c85ab1146 0x8740388341062a) (w 0x8fc46e406b82ae 0x68c06d80eb00e3 0x87435b86c900d6 0x141a035c3410406))) (q (q (w 0x64603580fb8196 0x2e403888330d91 0x1ac0c886b7043a 0x1622035c3410406) (w 0x14a20c8c52106d2 0x222210ec2ff05f6 0xb7621f843d05ba 0xb9218ac32707a5)) (q (w 0x96410f415382a6 0xb961ef8886843f 0x22a2128c25110ed 0x126409143418892) (w 0x65624981948247 0x229a0b1c25b02c5 0x32443d439d8192 0x10f624984c687bf))))))) (q (q (q (q (q (q (w 0x185221fc3e30d51 0x100422e43d187a2 0x131e12e867e8927 0xad226cc25910d9) (w 0x96409142b587b6 0xf6e12f843e8247 0x16c42d288cb0609 0x51e0a380ea860b)) (q (w 0x10fe25c806b0b39 0xb922d9c0930de5 0xc642554035806a 0x17fe25c859c8b8b) (w 0x12ca30ac2410f19 0x8fc40f45638ac6 0x161c1b5851e8c57 0x1a7e08088228cff))) (q (q (w 0x155e2ab83670ab5 0x1aa62d284490b01 0xd9c1ec46ab8966 0x234c47185008d93) (w 0x1bfe24485ae8dd7 0x1b02389c2590ac1 0x19b6193866d0cf6 0x15e238fc6b30b25)) (q (w 0x1d843db8461021e 0x11862338454821f 0xa0a2bcc327073d 0xd8438d435986b2) (w 0x1116222857c8e37 0x1672395c4950ac1 0x1cc62d8858906ce 0x14f22abc5570ac9)))) (q (q (q (w 0x9d4410443f887e 0x59c113427784ee 0x1f4c0e9473b83ba 0x7ec139820104de) (w 0x614419873a83a7 0x2082137c2790302 0x74c13b826f04e2 0x12ca137c43f03a7)) (q (w 0x236c138c5f30e26 0x23a41f6427784de 0x87600a858b043a 0x9dc218816900ce) (w 0x101421f81890972 0x59c415827082d3 0x10fc0c081e304e3 0x5a4202826f11b6))) (q (q (w 0x9c613881dc82d3 0xc14218816710a1 0x5a413884050332 0x60413788db080a) (w 0x69430d4167887e 0x208421f81671096 0x8720b3c5ff087e 0x12e4382882500da)) (q (w 0x10fc44a87b30312 0x11842cf416982ce 0x69446d81690b42 0x22540cc83fb0c36) (w 0x59c08081dd0c06 0x59e137843f0972 0x12ca0b4c8e91115 0x5a41e983270c1a))))) (q (q (q (q (w 0x1aa41ea87450972 0x158412c803f0a52 0x9cc07f81730072 0x59c101826f087e) (w 0x1cbc2c5847882d3 0x79430e845b0832 0x79c25c83d50022 0x4ac20381730406)) (q (w 0x9cc080816f103e 0x80421f81690d3e 0x12e42ce85b102ce 0x5a6066880082cf) (w 0x15ba101c0cd0acd 0x11142d1421d819a 0x96412a855284df 0x110c224857e84e3))) (q (q (w 0x9c4259426f84de 0x9de1a183c884e3 0xf42182c60d113d 0xa6420243d18466) (w 0xfb615f86510ec6 0x17d21f0c3e10b11 0x19ec3d5443f8352 0x111607f889a8887)) (q (w 0x14521f1c3e30b01 0x4443e94449818a 0xe0223cc17302ea 0xf742c94381857a) (w 0x1ed4196867c87bb 0x105440381e08b3f 0xe7a30ec7b708b6 0xcec03e42f385e6)))) (q (q (q (w 0x1c4e19086128d3f 0xa3c397c7790525 0x1cf615c867a8e77 0x110a3b0c05f09b1) (w 0xd4c1cf47718572 0xf8c26183e30ee2 0x1c4c179435387c2 0xf8c1a983070886)) (q (w 0xbce1ee83e10f56 0xf8c3d583ef0985 0xfc4179435385e6 0xbce1f083530f56) (w 0xd0c37286810e1d 0xe7e3dc85b486a7 0x16a1eec2c505f9 0xf8603e80810382))) (q (q (w 0x15021f1c2f30965 0x22ac2d443f18cce 0x16d600885c88887 0x13de06480bf09ed) (w 0x13ba2e4c2f30d9d 0x151428d44ef85e6 0x80c2bd454591d2 0x149c05d85128407)) (q (w 0x199e062850c8177 0xfa2340c2f3113d 0x7d432546cf85e6 0x175617985d48c97) (w 0x10041708343079d 0x9fc1e44771899e 0xbcc3eb477b84fa 0x100417082768f1b)))))) (q (q (q (q (q (w 0x8541824277899e 0x1412267c2f3060b 0xbcc38642b5856a 0xbcc22183048a0b) (w 0x1c3c18c86fc860b 0x1aa420083430dca 0xc1426782f3074e 0x110c2ea43058b26)) (q (w 0x1dc40d98276899f 0x1aac18284cf0e46 0xbcc10a860d04b2 0x133e2da86de860b) (w 0x199a182c3050b25 0x23941f44667817e 0xe5e17983968dbf 0x13f62b380c909f9))) (q (q (w 0x14b2345c2910d15 0x5a60b4856d017e 0x172237ec06d0e85 0x100439d45c98936) (w 0x126c048821a8e1b 0x2ee33380ba8e47 0x110c333c7f707c5 0xfbc2c8874b0e77)) (q (w 0x223c39d47438796 0x16443a1873b8806 0xf2a3a1c3050ac2 0xcdc37343f387e6) (w 0x183417982708dcf 0x9c63a187710d52 0x58233ac6750d09 0x16d444087cb0cc2)))) (q (q (q (w 0x1aa4219843b023e 0xfcc29e82e305b6 0xb5413884cd0a72 0x1dc437383cf05c2) (w 0xf2c1f787430796 0xf3e29b86aa84e3 0x9c61e584b904e1 0xfce29081ef0a9d)) (q (w 0x9c61e584b504e1 0xf8a1e5c1a70fa5 0xf2c114453790fe 0x1e3415a43cb8456) (w 0xbcc12984b2856b 0x154c066855a8967 0xe5617983948a73 0x1f442b781630a81))) (q (q (w 0x11f6335847c8dcf 0xe9c2c084ef0b51 0xf141f783590632 0x9c42c884bb078e) (w 0xfbe14d85fa86b3 0x105a07bc0f7115d 0x1672277c29b0206 0xfa61a280b907d2)) (q (w 0x1343e682b50b39 0xfa41d380850142 0xf4c1af80070b02 0xddc2db82e30536) (w 0x1d643608361070a 0x9c41ac84b50ac2 0xad617983a7060a 0x8a417983a70db1))))) (q (q (q (q (w 0x164415a831908b6 0x105215ac3050ac2 0x3ac20e829b01fa 0x158415a8243048a) (w 0x3f61388359060a 0x167215ac29b09a5 0xe9c17983610dbe 0x1a5a171c385096a)) (q (w 0xad21f4c1a908fa 0x164c1ac80fd05c6 0x14f443384e481fb 0xf4a15ac5550abe) (w 0x9e4050822908b6 0x108c0c288110232 0xa6c08184ef082a 0xad2050c5610482))) (q (q (w 0xbcc2ad853d00d6 0xcf4034839080d7 0x1b6215ac6c106be 0xad418c83a70b22) (w 0xb8e179877b0536 0xb8c114845b0bb9 0xad4182806b0482 0x1dec050877b0536)) (q (w 0xc1407e82710972 0x1ae07e84b70b26 0xe9c2aa85050abd 0x3f610783fc8143) (w 0x1644182873b0141 0x100c1a186e50632 0x1b8a050c59300d6 0xf8a15ac4430bde)))) (q (q (q (w 0x1b433a42e38886 0x2842b082b507d2 0x12dc0358403060a 0x1582035c5930142) (w 0x5dc3d240a1860a 0x1b0422d879e856b 0x1b02182c12f044e 0x29c3dd822d08b6)) (q (w 0x9c41e3867b060a 0x1332053c06b025e 0x1bba182c2e105aa 0xc141e4833d866e) (w 0x29e050806b014e 0x10041a988310e19 0xbcc138806b0d56 0x12e424680a70992))) (q (q (w 0x20c437e81b2860b 0x17e2138c271060a 0x132429e848d05e6 0xf3a182c277014e) (w 0x9c413b848d05e6 0x3aa053c0a700d6 0x1a141c880f9105a 0xb5421d806d0cea)) (q (w 0x1ac3bd833d0792 0x29e0508271014e 0x3bc2a74271896a 0xc1403542778b4a) (w 0xc1605384b704e2 0x10ec42d806d0bd5 0xcf41e482d50142 0xc140358271014e))))))))) (q (q (q (q (q (q (q (q (w 0x32c3c6406b8b26 0x29e43d850a8143 0x59a138c2b504d9 0xbac1f5416785e6) (w 0xad6179839905e6 0xd3a175c2f30731 0xbcc1a8430585e6 0xd0e179834c867b)) (q (w 0xbba1a6c2f30735 0xbcc17842ef85e6 0xd3e179861e85e3 0x33a127c2f3049d) (w 0xbcc35c40cf85e6 0x566179815886a3 0x1ad21a9c2f30ac5 0x340ba42f385e6))) (q (q (w 0x343f5435983b2 0xe66042834c8723 0xe6e2bb86b10a85 0x21821e4c2b305dd) (w 0x343bb43cf8a56 0xdbc1b884dc87d3 0xdc61bf873486df 0x182a1f5c06d0edd)) (q (w 0x24c41f443b85fe 0x132617f85d088fb 0x11040a98151016d 0x2c403a805282a7) (w 0x13361b084c880eb 0x134e44281c308f1 0x1e6417e44ef8eba 0x142e09783908a0b)))) (q (q (q (w 0x1ac2295c31d0729 0xa143654563833e 0xfc60d883f08aef 0xf8a1a6c0910699) (w 0x12441f145eb90c6 0x17e612a85728bdf 0x187e21782d30dd1 0x9c2335c0c50ded)) (q (w 0x7c42634675825e 0x110c20086a88d2f 0x1ad62fc83e28d57 0x1b3a1e3c3c7118d) (w 0x3a40c746b9874e 0x6043d246cb81ce 0x122c1f146d98252 0xbec15c87a88dbf))) (q (q (w 0x2112377c5e305f2 0x1d0438a46f78206 0x1c3622383e28dfb 0xbaa38ac133044d) (w 0xf8a39dc4a7084e 0x112c0af47438896 0xd8c1b284dc82bf 0x1dc619381ac8edf)) (q (w 0x95612a80bf0ca9 0x3aa32ac5f307c5 0x5bc3f087778292 0x12dc0b341bf837e) (w 0x59a3c6c5f90ef7 0x1c220b3c0ff0db6 0x141c06481e70f1a 0x68c07f84790072))))) (q (q (q (q (w 0x59e0b385730bda 0x4bc2d484430bdd 0x16bc23c803f02ce 0x1a142f681a30f1a) (w 0x81c075416781fe 0x59c0f245ed83fa 0x4441ea416781fe 0xf5236dc0eb02ce)) (q (w 0x148406284b10c9a 0x15cc2f6816703ce 0x59a258c6db03f6 0x1714277464d801a) (w 0xdac35a84910b5e 0x16a43f885890bf2 0x7ec258864d0bce 0x7540eb85b10db6))) (q (q (w 0x216c2f6852102ce 0x4a40df822683f7 0x59c0eb81d503f6 0x17bc2d741bf8eba) (w 0x1b520ebc5a9037e 0x75c22185f30202 0x59a0dfc1bf080e 0x17e40df41678a16)) (q (w 0xfe20b3c1d302ce 0x1e8417d41bf870e 0xe1c16c803b061e 0x52c0d9802e83a7) (w 0x6c17d804d051a 0xfe416a830f0076 0x1792017c30f03a6 0x1582017c02f061e)))) (q (q (q (w 0x15b20e9c5930122 0xc40b141d791ca 0xa361b386ce83f7 0xcf216ac87b0a11) (w 0xb4c39642d980ca 0x12c615f85b88923 0x4bc0b8810b0bcd 0x142e17f863889df)) (q (w 0x75a2dcc5bd07c5 0x75e472851b018a 0xf8c45d86510c5d 0x75441281a90dfe) (w 0x17b612f8157002a 0x17b42f7c1670a79 0x141422186b48bdb 0x1ad2326c8a30bce))) (q (q (w 0xbfc3c446b59146 0x22ec31c85210dab 0x167447286b50b7a 0x7642c4864d0a7a) (w 0x1b403381d5104a 0x1dec0d485ed002a 0x94c2b941d5896a 0x6442ce41d987c6)) (q (w 0x15cc460826a8323 0x14a6294859c8bdb 0x140a16fc2df05ed 0x163217bc56f073a) (w 0x15221cec55b0e46 0x1914075464d896a 0x9741f14645821a 0x1b6e3c687f68d6b)))))) (q (q (q (q (q (w 0xb4c17d46ff87c6 0x5c2eb470985fa 0x7560ea81e28baf 0x1c8e00b80150d09) (w 0x1624396c3670ba1 0x1a6c24084228f1b 0x11ea2fac5f5082a 0x12ea3d0c75d0806)) (q (w 0x8b404b824510b6 0x194419c842d1086 0xbec17e85f50f42 0x6a4009806d001a) (w 0x25a3d4c7230eba 0x1f7c3d5c0eb048a 0x1d742168843045a 0x794007865101f2))) (q (q (w 0x1e8423d87230352 0x794007810505fa 0x1c8c3ae81a90f52 0x79407c87aa8f53) (w 0x198413347ab8352 0x1eac1c885730a7a 0x210c11687df045e 0x1c8c0d48651085a)) (q (w 0x17d2116c75d03ce 0x17f411687a1020a 0x1c8c0d482fb05fa 0x8b63ae87a908f6) (w 0x1602133c00f11e5 0x1dec36d8267045a 0x1a1c0a18644845b 0x6a40ef81e50eae)))) (q (q (q (w 0xe4608182928287 0x8240eac1d503b9 0x19fc25540f981f2 0x100c18c82cf0b12) (w 0x16b428f86ad110a 0x1b1c0ff81fd0386 0x70e2d584a9095a 0x15c2255c22309e1)) (q (w 0x1d740f3868f0c56 0x1a1c11780930a62 0x12ae2c885ab0956 0x5b2278c75d0b55) (w 0x99c07f87e70eee 0x70c2d5822309e2 0x21d428f416d8956 0x79c10082070ae2))) (q (q (w 0x1a1c094873f01d6 0x8bc255816d0286 0x50e0e185ab095a 0x19fc13385c509a5) (w 0x1fc42d6851f0b0e 0x3ac0798209040e 0x12a425681290d8e 0x16ac0a188430386)) (q (w 0x24c31d853082db 0x12b42b880c50b22 0x19c3bd851f03ce 0x8b20e1c5ab0eae) (w 0x3b408f84a90dba 0x14f442181c30d0a 0x16ac0a184ad02da 0x236424585ab0eba))))) (q (q (q (q (w 0x63410782788287 0x149c05e84fa82db 0x166c2c640bd89ee 0x80617484428387) (w 0x57a0b6c0db02d9 0x3641e3415f84b6 0x96e13e868a8447 0x582017c0dd005d)) (q (w 0x97c0b2416184be 0x97612e81ce82cb 0xd6212fc25f0b7d 0x94c2524359844a) (w 0xf1e30e86a484a7 0xf1a1a9c21506a5 0x9641a943c7852a 0x12961bf873286a7))) (q (q (w 0x1532255c3850e65 0x5f412f44ad8916 0x97e14482d882fb 0x160a269c48b0b59) (w 0xfc25e425f84be 0xa642fd87f3022a 0x13c618c82d8897b 0x1da2293c3270e15)) (q (w 0x21443045318bc6 0x50c0d485f08a9b 0x161e30683e28287 0x15920b8c43102e1) (w 0x1e920fcc51103f2 0x42c368412b8256 0x3bc02f825c8863 0x15cc0f885b08b37)))) (q (q (q (w 0xcfc23845ad8a9e 0x9461198250867f 0x1632238c0370b01 0x8ec292458d891a) (w 0x123432045258466 0x171604c80b28b7f 0x17d61d187c30749 0x10d215bc2c9056d)) (q (w 0x1a020a3c42f028e 0x239c2c0442f888e 0x187624785548bf7 0x1b3c2e883030761) (w 0x9c09c81248607 0x26a013c21b0432 0x16ac1f1409b8542 0x8663e582f0824b))) (q (q (w 0x70604081c100f9 0xf8a178c36b11d9 0x32427f436b918a 0x2fc29943b18ad6) (w 0x1126224856689ff 0x210a315c20b0e09 0x174a0a2c14f028a 0x1b3a0a7c30505da)) (q (w 0x9a404dc60b0136 0x174e11882590c12 0xde6191837906b5 0x100414788090e5d) (w 0x190600b8504851f 0x14f21f4c44f07d1 0x8f44674645807e 0x1a2e11e879a8cff))))))) (q (q (q (q (q (q (w 0x552347c83303c9 0x2ac3808429085a 0xfe420b80ad077e 0x1f400c804105ea) (w 0x10631f8067020a 0x5562b980c90a0d 0x1d92214c20b10dd 0x235a356c40f08fe)) (q (w 0x71405a46c78036 0x1b463bd8572838b 0x14f236ec77b03ad 0x1d042ed442f885e) (w 0x9fc3d88325012a 0x17a601f85e88e03 0x16ac382c6db0ca9 0x8b42f484070ee6))) (q (q (w 0x1dcc2f5470b85d2 0x14f411684070b56 0x1cbe17486db0e16 0x142239fc1d90a79) (w 0x10d408f817d0912 0x1c1a0bec53d080a 0x194400688251016 0x41414c87750d36)) (q (w 0x1cfa284c2bf0bca 0x1f1a0bec2bf02fa 0x112c281852f0476 0x13dc36d853d02fa) (w 0x142415f85f50126 0x1b443bd870b0e5e 0x10d20bec2e9045a 0x101400b80150f92)))) (q (q (q (w 0xafc28486510bea 0x8ee01d82e9045a 0x6c08b81a30425 0x1dec00c81e503c6) (w 0x8ee11d872e886b 0x82c03f8347090d 0x1f2243c0670036 0x8ec0be4335866a)) (q (w 0x8ee24081d482fb 0x164c2d8805d0ce5 0x1adc42785210b5e 0x8ec40780e50232) (w 0x228c23044f7820a 0x29e2fb82d5014e 0x9b405c80410179 0x29c1c381930cc2))) (q (q (w 0x1f7c0cc88330426 0x10b40f281e70232 0x1db4002800d104a 0x8ec27b86390bca) (w 0x101c2f4853d0b12 0xa643ba877307f6 0x1b443bd86db020a 0x1060be82e9045a)) (q (w 0x29e13e82ab0a69 0x228c0c9c6db0b71 0x17a4109c2e9045a 0xbf40be8709058a) (w 0xb5602088250d8a 0x11e428281a30da5 0x68e01f80ff0bd2 0x1b6c230c1570b71))))) (q (q (q (q (w 0xb540d185b888f3 0xba411688a30db6 0x141a020c04102fa 0x50c45140338066) (w 0x79408c88328287 0x5f410941a383c6 0x14843c4858883cb 0x1b742c5843f0b0a)) (q (w 0x5f417f830f101e 0x10d402e84a10eea 0x79414c803b020a 0xec0f286390082) (w 0x29c21142138082 0xc3c414868e814f 0xec45880ff1166 0x29c3ba865485ab))) (q (q (w 0x3fc42088b30286 0xec0be86db0426 0xe3424340a78082 0xec2eb87090bc6) (w 0x188c13f842082fb 0x84e040807f01a2 0x5f410983890bc1 0x6c25080f90076)) (q (w 0x19c0ef81d50082 0x5f6053820b0d8a 0x794082823b0ee9 0x1b7438b41e5814e) (w 0x5cc16a81d502ee 0x29c0be81e501fe 0x1b4436d80410076 0x1043f280ea8083)))) (q (q (q (w 0xe720bec03f01fe 0x64431885250d9e 0x1e0416f802c83cb 0x92c04c81e5068a) (w 0x1b1406f81990ca2 0x5f408888b303ba 0x4d43f286d10ef6 0xfc07f81730082)) (q (w 0x11405740df8dba 0x1dec0cb88290092 0x6e4073803f02e6 0x7fc0ee81bb03c6) (w 0x194404c87e501fe 0xfc07f81350d8a 0x79402080df03fe 0x7740cc86dd0da2))) (q (q (w 0x37c0ff86c50ca2 0xfc07f8041026a 0x1d8a022c0ff0852 0x23142dc40498576) (w 0x11402086db020a 0x231437f40af8852 0x48a0bec04101bf 0x226c0cc853d0466)) (q (w 0x15843ba848103ba 0xa6408287db0b52 0x48e174822d0da2 0x1944082800d1015) (w 0x48c20387750532 0xf1c2cf41b98ee6 0x796082806d0e6a 0x16bc2c9877d0a41)))))) (q (q (q (q (q (w 0x162409180af0322 0x2be25a81b903ca 0x163a091c00d0c91 0x5dc46141b982b2) (w 0x9220f2c26d04d2 0x11c17d421380da 0x1b414b82a90032 0x3fc0b9804507d6)) (q (w 0xaa2022c4b5007e 0x84c25a83eb052e 0x84c00784828427 0x16f40be806d052e) (w 0xcd2022c0af008a 0x1a4c25d40af8676 0x19f43da822d065a 0xba4053806d052e))) (q (q (w 0x232c46280450ef6 0x5f62468518814f 0xec00d802f00a1 0x1ebc2574213861e) (w 0x39c33b423b8666 0xb7e14282d885ab 0x1efa19ac66f0d81 0x40c208438d8026)) (q (w 0x46c211439d8f7a 0x19c40d411b855e 0x3c0098786855f 0x1a2c20243c78f6e) (w 0x4bc32b861b02e2 0x146c31b85a082e3 0x1b6c27244118a92 0x4c3bf84148843)))) (q (q (q (w 0x6c03d8083002a 0x1d606880748853 0x179a068c3c90749 0x1eb21d2c013001a) (w 0x10521e4c2bf052e 0x1db2085c1150216 0x40c4204115860e 0x4ce0ab8132860f)) (q (w 0x213221ac5910dfd 0xcb4360443f8332 0x120e3ed85ae8903 0x166428080350af5) (w 0x191a01ac5290a76 0x3bc2258165023e 0x10462e78410890f 0x16ba272c05f0a41))) (q (q (w 0xc641fd845108c6 0x1ac153868288a3 0x108c08c8082854f 0x2fc2b944638236) (w 0x122c28f44f78a66 0x1426245857e8a03 0x1424144848b0b45 0x140c064856e8917)) (q (w 0x164c04485328a07 0x52c0a4871c8113 0x32406284f48297 0x14be119863c89eb) (w 0x9a29ac24301d5 0x9e084819f03d2 0x1860308369029d 0x16ba0a7c4d50b5d))))) (q (q (q (q (w 0x113c0d74327864e 0x6960d285ae835f 0x16ba0d3c1a70b5d 0x117c2d7436988de) (w 0x117622e85ae88bf 0x101a200c4010b5d 0x116c2d74407889e 0x6b622781ac88b7)) (q (w 0x16ba196c44f0659 0xc942d743238646 0xcae227832a864b 0x16ba197c44f065d) (w 0x11ac2d741a98352 0x1016227840488d7 0x16ba237c68d0b5d 0x1a142d744d58dca))) (q (q (w 0x15fe39485ae8a77 0x16ba2c2c44f0e41 0x113c3a6458f8b8e 0x168e3ae85ae8b43) (w 0x16ba2dcc44f0e71 0x1e3c2d745c78f06 0x17a622787448baf 0x16ba2fbc7110b5d)) (q (w 0x1e4c2d7446d88da 0x19263ea85ae8c8f 0x16ba32bc82f0b5d 0x1ccc2d7466f8ea2) (w 0x19de22788348ce7 0x16ba33ec8430b5d 0x6f42d746858eb2 0x1a3643885ae837b)))) (q (q (q (w 0x16ba1e6c3cd0b5d 0x11ec2d742a5854a 0xce619c85ae88f7 0x16ba347c7470b5d) (w 0x113c1a946938fb2 0x124e24985ae86a7 0x16ba336c66d0b5d 0x113c2cf46b78d86)) (q (w 0xfb622783ec8b3f 0x16ba035c06b0b5d 0x15e42d742cf859e 0xf2e1e585ae8af3) (w 0x16ba1cfc39f0b5d 0x113c3a746878d0e 0x1b163ee85ae8d87 0x16ba369c7570b5d))) (q (q (w 0x113c39b422d845a 0x1b9622788a28dbb 0x16ba2d5c44f0b55 0x99c2d744ab8956) (w 0x1c1e39185ae84cf 0x16ba2fac44f0be9 0xf442d74145828a 0xa3e14785ae87a3)) (q (w 0x16ba33fc67f0b5d 0x149c2d7468b8d16 0x129625285ae8a4f 0x16ba157c44f055d) (w 0xcd42d7437986f2 0x1c0638085ae866b 0x49218ac3150b5d 0x113c2404125889e)))))))) (q (q (q (q (q (q (q (w 0xa9e15385ae889f 0x13ea240c6ab0b5d 0x1aa41f144f989f2 0x1aae04c80b48b5f) (w 0x6fa385c78b07c5 0x940d9802b0086 0x10e15e883c804b 0x20a0dfc4010471)) (q (w 0x22ec1f140838036 0xd1c0e3805a8e23 0xc9c1be84d480b7 0x96438541c78bae) (w 0x6ec0d642598a7e 0x8d20d6c2290166 0x24431e42298a4a 0x175e1df8802846b))) (q (q (w 0xfaa2cfc06d0b3d 0x17ac29e43eb86aa 0x1040068651088a 0x17ae1f580a70db6) (w 0x1bfc22581b90ab9 0x162c1a141b98a7a 0x18242b0455d8b12 0x157433280b10a4a)) (q (w 0x1c5c0ee40b1805a 0x2c445980eb034a 0x6e40b987e502ee 0x114020800d0132) (w 0x29c18c805d0db6 0xa043f186d10026 0x17ac19783290676 0xf72058c06707d6)))) (q (q (q (w 0xca419782810906 0x1a6c19282828373 0x19440918709080e 0x6e41eec00d082e) (w 0x4c1f580b1001a 0x13d400685fc8163 0x1b44058806703ae 0x3741fc40b18ef6)) (q (w 0x198c13541b9861e 0x2c600a80b087d7 0x105e36d85ab0ca9 0x1b6c2d485f30dbd) (w 0x3400a86510abb 0x8a429285528bd7 0x4c1ee85ea8453 0xcdc3d343dd802a))) (q (q (w 0x3bc26345258502 0x14f42df88648bd7 0x120c30688df074a 0x14f2304c0150026) (w 0x5dc3308663906e 0xf8c25c80130c12 0x3417e8281058a 0xf741978329002a)) (q (w 0x164a304c6db0162 0x16f41d28561069a 0xacc18c86090952 0x3417e82c50906) (w 0xcbc00983290502 0x48a162c01507ba 0xa0413f82c5062e 0x48a162c3dd0652))))) (q (q (q (q (w 0x1cc41a141238876 0x48a18bc58900ba 0x164c2b983a9019a 0xc6418b859d096e) (w 0xb143ca87e30372 0x1be058806f07ba 0x6e603783230a61 0x48a162c06900dd)) (q (w 0x48e2ce85930752 0x6e616281b90a8a 0x144218bc6db0b0d 0x31c28c432f818e) (w 0x8d411785c4869b 0xd342ca80b9042a 0x9041cc80b2846b 0x16541a68235065e))) (q (q (w 0x75c05c833b0dca 0xb1400682fd0566 0x48c058854f066e 0x6e41aa83570b0a) (w 0x48e2ce831900de 0xd5c091800d0ca1 0x1edc32a412380de 0x101c2d586db0026)) (q (w 0x6e60378123064e 0x6e41ab800d0a09 0xbea091c06f0246 0xd5c00685050e26) (w 0x2220dcc12300de 0xc3c18c83f70a4a 0x179c04c86130676 0x15ca044c2fb0ca2)))) (q (q (q (w 0xc3c1f8850707be 0x22429e84b9096a 0x6e400682fb00d2 0x1bc1ab80b10026) (w 0xcb4035406f8246 0x2c639583e28113 0x48e14083c30111 0x6e614082bd0b41)) (q (w 0x8d637a806f0409 0xea42e442c586ee 0xcbe1198628865b 0x11d219ac3270669) (w 0x1004477434d8832 0xe9401f878686ab 0x1b9415f87f886ef 0x100444943998b56))) (q (q (w 0x45608a867a87bb 0x1bb21efc3810505 0x12340ec4475864e 0x149605386fe8a33) (w 0xe822c2c23110f9 0x3aa2c3c2bd0d42 0xca42bf40f981f2 0x1ab42e3877904fe)) (q (w 0x16562418401096a 0x110407280171045 0xb5c0a785a18802 0x53e25a84010b2a) (w 0x165425a84e30afd 0xa0414c86e889c7 0x15fe2ca840109c6 0x15fc21582810bed)))))) (q (q (q (q (q (w 0xf2a0a7c4e3029e 0x5240c7442b8a6a 0x19ac2b944e38d46 0x99c029854f02ee) (w 0x220404983e9000a 0x138c07380e50496 0x364290802b02ae 0x1c7436586a289c7)) (q (w 0xa040ab80d909c6 0x24c46840d98056 0x12c3a182f68503 0x44408b853d0802) (w 0x3e407588590cae 0x1dec2fc82670b46 0x14da08bc67d045e 0x46429e84030eea))) (q (q (w 0x3ac08b88590cae 0x90c12285a301f2 0x17e433e809f014a 0x158204fc2810ef6) (w 0xd6435740a582ce 0x79c0ee81e304d6 0x4bc0b7817704da 0xfe207cc1010da2)) (q (w 0x1ffc1fc4117877e 0x196c2e180ea82cf 0x13ea0eec12f09de 0x30e27a85130186) (w 0x1642135c6a906d5 0xd3422f426d829e 0x3b446584010d8a 0x7360e681cf0332)))) (q (q (q (w 0x171a0e7c5270b21 0xa6c147858f08fe 0xcbc2b0428f8e6a 0xbde2b9854f0b62) (w 0xa6c356845b06bd 0x13242ce432f8e6a 0xd841bf85cd0eda 0x14842c48205052a)) (q (w 0x153c02e805f00ca 0x8141668620840b 0x153c0ab84b30c5e 0x81623082610b5a) (w 0xa841b18469027d 0xb361d4860b0d66 0xe721a6c6350ac9 0x1b6c37143598802))) (q (q (w 0x18c17683e286d7 0x1b6c36f40638db6 0x4c14d848288c3 0x1e643344013851e) (w 0xa6c468800d05c6 0xf8a171c6db0026 0x1b6c00988d10402 0x16c435f852089c7)) (q (w 0xd842a7837d06fe 0x141c065871e89df 0x105420c84ef0b3a 0x16042ef8531001e) (w 0xd7c1b0832309c6 0xb3c14d82e30e6a 0x215c40283ee859f 0x80435488bb0a7a))))) (q (q (q (q (w 0x23441c282e90dfe 0x32c1b0871e8403 0x32e283837f0b3a 0x24c3a0881509bd) (w 0xe0c12080d30196 0x1e1c2c040cb8b9a 0xb8e05080690b6a 0x70437187710b25)) (q (w 0xd743c3800b0d52 0x1a42da86c10e6a 0x1dec06986f30db6 0x22f417143ef8196) (w 0x12e42ce83ef0126 0x1b0a065c0cb0a0e 0x1aa2171c245025a 0x129a1bbc5bd06ee))) (q (q (w 0xb4427343ef9182 0x23041f7809d0116 0x17b4299863b0212 0xfbc09e86db04c2) (w 0x22e36d82610bda 0x13fc06085ff0ae5 0xefc2ce409d8a66 0xf8a084c09d018e)) (q (w 0x16742c4852100c2 0x1b6c2d740618db6 0x15cc2d68268827b 0xfbe062852085a3) (w 0x16c220cc6db0e21 0xb7c34844e38cee 0x13be3e7808a85bf 0x174227ac1ef0ec1)))) (q (q (q (w 0x15cc3bd854f00c6 0x14840308191018e 0x1862ce85890b02 0x1942e882ed0609) (w 0x18bc0a785bc80c7 0xbb636d88728323 0x18a227dc8d10dfd 0x9402744ff8db6)) (q (w 0x96187802f00a2 0xbe354814f0885 0x1bfa027c2510ac1 0x22ec35a4251805e) (w 0xb4636d82d08a63 0x13ac21c80e10599 0x6d413d842709d2 0x234435383e30592))) (q (q (w 0x1b3c305836506c6 0x16242ce8593117a 0x9a2070c6db08e6 0x1b6c0e841b58db6) (w 0x9a636d834e83a3 0x18da164c6db0c75 0x1b6c13842cd8db6 0xd3e36d864a84e3)) (q (w 0x17b21f1c6db0ce9 0x1b6c0f244278db6 0x10e636d870c83cb 0x121a208c6db0821) (w 0x1b6c09244878db6 0x2c636d80b0824b 0x3e21f5c6db07d5 0x1b6c13540f98db6))))))) (q (q (q (q (q (q (w 0x73636d81cc84d7 0x81217bc6db05ed 0x27c34342058db6 0x13a622186fe813f) (w 0x1672275c2db1191 0x2741b084b905e6 0xbce29980970ce6 0x12dc06385c10d65)) (q (w 0x17fc29ac52107ca 0x92409e453780d2 0x14d416788d10196 0x164c29b84b90b3a) (w 0x64a065c2f30126 0x160414b85e1007e 0xde416788d10402 0xa5c09e420180d2))) (q (q (w 0x2344034820106ba 0x14d42c94201859e 0x80625c82010b3a 0x14842ce81090d9d) (w 0xd8403483a706f6 0xc9c33982a50742 0xe82065c0cb0402 0x19cc1b083270d72)) (q (w 0x33c2994109819a 0x32c2b981090126 0x33e33983610b3a 0x4261d0837b0ce5) (w 0x110c20181cd0dfd 0x19b42d8864f0572 0xdf433d854f0af2 0x129403681c706f6)))) (q (q (q (w 0x33c06585730ce6 0x19b4201420180ba 0xf341af81c70536 0x33e19380cf0402) (w 0x33c0e3c8d10e09 0xa3c1bb86fe8403 0x80214bc0cf11a2 0x80614b80cf059e)) (q (w 0x167414bc0cd0ae5 0x64c1d28504854b 0x234400a800d059e 0x110a100c201019e) (w 0x13ea167c6a9037e 0xbce10082cf019e 0x33c46880cb03b1 0x1604179853d089a))) (q (q (w 0x2243f140cb8402 0x33e074814a8113 0x17a2074c0e905c5 0x6bc0f0414b820a) (w 0x46640780e70232 0x12b20d7c06504ad 0x10ec16f41e185b2 0x95e19383a08403)) (q (w 0xb0216fc01b0921 0x12d40a6842304fa 0x101420a84310346 0x1e7c097826702de) (w 0xfc006801101fe 0x52e0a5814e829b 0x5340a586a9062d 0x2920a5c03f001a))))) (q (q (q (q (w 0x15cc24186a9049e 0xfc00880ff0ef6 0x29600680ff0bd2 0x2f411c80f90809) (w 0x52c13387e108fa 0x29409780390ef6 0x44407540a5904a 0x1f940db817303c6)) (q (w 0x2942f381e301fe 0x7e41a640f981fe 0x13cc2c48511096a 0x5dc07c806d00ce) (w 0x3fc05285e702e6 0xfbc368414b8da2 0x52e07c80670296 0xb54016824b0689))) (q (q (w 0x17f438486650132 0x5cc3bd826b0ca2 0x2942f380670fca 0x3fc00a814b0906) (w 0x179c135402d81f2 0x3fc00a8483014a 0x15820a5c14b01f2 0x52c0538651079e)) (q (w 0x3e400a802d0452 0x2942f38175023e 0x1e1a016c77b01fe 0x18f42b040a580da) (w 0x158411980f983a6 0xfec21e840081ff 0x53620081bc8297 0x1e420d1c0650d91)))) (q (q (q (w 0x11fc3bf41b78312 0x78e226836a837b 0x8cc04882b50acd 0x8a60cf865883f3) (w 0x92e034801b0381 0x1482127c2150161 0x12f429e427d818e 0xb8e1f480128583)) (q (w 0x17fa179c26f0dfd 0x9f42ce434584fa 0xd3646586fe84fb 0xd5e14783570905) (w 0xfa21aec4190a79 0x12c02982d30eaa 0x8c1c185cd0056 0x117c24086fe8097))) (q (q (w 0x1d54025833f0c1a 0xe0c2e6830905a6 0x2b40548075070a 0x1a403d80a30102) (w 0x8c10780fd0356 0xd14073818d02da 0x1aaa011c0b90ef6 0x16d2025c0eb0052)) (q (w 0x1d601480b700ee 0x3aa054c023048d 0x2a413c820d0046 0x1d2056c3450172) (w 0x6c12d875b0e82 0x9e41a280ad016f 0xd2a054c0b90152 0x2b62e2835b066e)))))) (q (q (q (q (q (w 0x173403c85b70f89 0x14a03cc5c5015a 0x12c05580890bc6 0x15c03b807306b6) (w 0x1a413c820d00f2 0x8c05c83450972 0x12e01182470152 0x1ce00d83e90eb5)) (q (w 0x9243ad806b00e9 0xff403980690036 0x83407580b70482 0xd1402583fd0482) (w 0x1aea025c0230172 0x3ac106805500d2 0x12c0c580230172 0x1a7c1ad4023868a))) (q (q (w 0x3042ce404b87c2 0x8c299406b8972 0x304299402380d6 0x3ec2ce406b8b3a) (w 0xe0c034802080e7 0x12e401180728043 0x1ce14781ce8047 0x30c06c81350a79)) (q (w 0x19cc1bf867b0cda 0x200c12b8671062a 0x1d6193802309ee 0x75c3e682df0b99) (w 0x8c05c857900ea 0x75a03ac3150ce6 0x1d441887410706 0x1d601184f70ce6)))) (q (q (q (w 0x75c0b4825b0e81 0x1a409d40778046 0xefc34180bb0522 0x189203bc02300ee) (w 0x1b2c29e805901b2 0xdd402680530072 0x2ec061867b0056 0x2e403b83f906fe)) (q (w 0x71411140798046 0x1aa413440898056 0x2408d800b082a 0xdfc061876900f2) (w 0x8c05c84b507f2 0xa9203ac07700ea 0x1dda03ac0750046 0x1de02980b50222))) (q (q (w 0xa0c07582910c85 0x132014c02b0052 0x2e426740798b6a 0xfe412d81b28153) (w 0x8c05c80a90f9a 0x6cc00f80788153 0x2a40eb80c307f2 0xa9a03cc0230172)) (q (w 0x7c15884c3089e 0xfe41e281b30522 0x8c05c81d70186 0x2ac010401f80ea) (w 0xa2010c3f90366 0x92c040807d00ae 0x1a401087cd0036 0x8c05c8079003e))))) (q (q (q (q (w 0x1a400d804a803f 0x2e400f80bb017a 0x8742cc401f8046 0x26403b88248043) (w 0xe402986cb04ce 0x5a401580b9009a 0x1cc37f40298f9a 0xa42a781fb0042)) (q (w 0x1d41e983e90246 0x1134029817700d2 0xec10180390a7a 0xac05c801b009a) (w 0x8c3e681690b9a 0x88a010c01f06fe 0x14f436580d900b2 0xdd402680530072))) (q (q (w 0x19ec061802b1062 0x2ec05c81d7003e 0xb9a014c0230042 0x2642f382c705ba) (w 0x33c0c780eb0112 0x7400480050d46 0x20c401587690052 0x2ec06183750cf6)) (q (w 0x1d400f802103ae 0x1f3200ec0230172 0x2c01180c30276 0x19e43ff401f800e) (w 0x1c00f801b03ae 0x1e00e80230016 0x3142b584210ae1 0x119c06285748017)))) (q (q (q (w 0x2c30f83fb08a6 0xc8c19d86e502a6 0x112436083190642 0xc4418781b306ea) (w 0x148425a83130ffe 0x8c05c80bb0186 0x4440a0400b803a 0x14f200fc17302ea)) (q (w 0xa1400b801f0432 0x20417f813b0b6a 0x184c35484fd0382 0x1f402b87ff0e6a) (w 0x1c05c837f00d2 0x12c011800b003a 0x2e4005806906fe 0x1e01182a5000e))) (q (q (w 0x13e2005c5e305f1 0x2bc194401d8192 0x1e12010c0070172 0x1bfa011c76b0532) (w 0x142437f402991b2 0x12e36c853c8057 0x14f2026c1290a79 0x3dc29e40538cb6)) (q (w 0x7440cc845080b3 0x14f2039c0ef0682 0x9c429e4075873a 0x1e61f1853c80ef) (w 0x14f2044c1f50399 0x9141e5409983ba 0x6fc29e40a98856 0x2b618e832c8157)))))))))) (q (q (q (q (q (q (w 0x1bfa05ac1810255 0x98c01340b784da 0x3260c1812a804f 0x131a067c36709c1) (w 0x79c21f40d984ca 0x1622073c89d0d32 0x3de02e8065051e 0x39e0ac80e70a79)) (q (w 0x1dca088c19f1169 0x39c2b041238802 0x14bc2a741298dca 0x164c09485610122) (w 0x4ae016853c8253 0x45611a82950229 0xd4c45d82af0a79 0x148433b81950a9e))) (q (q (w 0x16242b085930b62 0x4d60948007018a 0x4ee3e684a103ad 0x4ec2a786190ac5) (w 0x1c06685890a72 0x148209dc1350252 0x2e40a9c1550426 0x4d40948181818a)) (q (w 0x1d4c11a41298276 0x173417f876c826b 0x4a42b94135826a 0x1bfc24086028253) (w 0xd5a09dc3db0a7a 0x1acc12e873101da 0x175422180f7029a 0x167409d854f0b5a)))) (q (q (q (w 0x164c30685610b02 0x4a430682510252 0x4ee200860281ef 0x48c2d48445085d) (w 0x3dc09480a70ac2 0x3de01e8022814f 0xaa2091c8930a79 0xb4207bc0f7007e)) (q (w 0x15cc2b080a70466 0x60e0a7859c814f 0x158424d84e9019a 0x62e2c980a70252) (w 0x29c06681290305 0x63e066859c8307 0x1bfc012803d0321 0x13dc05c81550a42))) (q (q (w 0x60c2f8818f018a 0x15cc09480a70316 0xc041da860a814f 0x60e1b783028253) (w 0x62e09481f70982 0x22620cac58709bd 0x7162c481bf86ce 0xafc11a84cd0c21)) (q (w 0x77615f8702839f 0x23ba0fbc7030a79 0xd72101c4011126 0x12ec2b08495005a) (w 0x1741b884e4841b 0x12ec2a781f109b2 0x86610685b10ac2 0x16242b081110a9d))))) (q (q (q (q (w 0x44610685b10432 0x208c2d080e5104d 0x1d8c15e81050906 0x29c09dc13b0802) (w 0xc940a641118222 0x44608882f6829b 0x836341860f0b95 0x176c03781190ebd)) (q (w 0xafc10681050eea 0x46439582048233 0xa6438185c70a7a 0x44415f875f0616) (w 0x4462b980a70976 0xc3417a4119831e 0x6c057420d8516 0x207403e40af80de))) (q (q (w 0x15c231801b0d8e 0xe1c1fc83130ffe 0x2e40aa8521077e 0x16e405f8533018a) (w 0x4640538111000e 0x1f60aa811080af 0xfe4323839d0701 0x4ec0a6807d0ffe)) (q (w 0x46429983bf0172 0x10040538111017e 0xd0a02bc57300ae 0x1304265876f063e) (w 0x4841db83b301c6 0x6740cd85d303da 0x8c42c2825510c2 0x153203ec065010e)))) (q (q (q (w 0xc542854087823e 0x29e11a83610ba2 0xe7a05fc0570051 0x4461dd83bd06f6) (w 0x2fe02b8443017d 0x15e208cc03d0ddd 0x44611a81110e7a 0x1bfc090c4bd0c5d)) (q (w 0x2fe02b88d9017e 0x4fa09dc5ab05e5 0x66e30586cf0542 0x1c920cec7530b69) (w 0xe429e41a5834a 0xe5c38d86b28073 0xfc05242198752 0xb4450854e814b))) (q (q (w 0x16f42f985b10976 0xb605f80df0ac2 0xea41eb876709ad 0xb60168572843b) (w 0x129a0a9c1530d51 0xb2111c2eb086e 0x54c37f418f831e 0x2e405f818f0c1a)) (q (w 0x5520a9c02d018a 0x1aa42de85f3101a 0x3340a980df0b3a 0xb62b9802d017e) (w 0x137205fc1db0435 0x41442340038006 0xe9c3a084ee82a7 0x1f3c1dc808a82ab)))))) (q (q (q (w 0x1d2c24280be8117 0x22c0ca806d010a 0x106c21288c502aa 0xe8a045c40d0466) (w 0x22c39340bf8e1e 0x120c00a880a8117 0x149a082c1050d8a 0x1624058831700ba)) (q (w 0xd6446c405d80ca 0x59410b81d082ab 0x3b414983de831f 0x16a4200814d031e) (w 0x158429e877b0932 0x1bfc0aa853d006e 0x17602e83170162 0x12dc02e861d0dfd))) (q (q (w 0x16a202ec77b04b2 0x17437f849906aa 0x55437f40ed8162 0x6fc46c418f8162) (w 0x3b437f85650b12 0x12e42ce805d031e 0x63e24c85a881db 0x29e08880a70b39)) (q (w 0xc5c058805d01da 0x1dec2a7405d896e 0xb2c13d80f081db 0x1744367831b053a) (w 0x1cc4078c343060a 0xf942c485a9088e 0x223 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,378344154973298715),(3,1761313),(5,954876934013198478),(9,129208120172658),(14,74960485185565614680776737),(15,833264898855452814),(16,8043730759781446647841),(17,8634116677870652891278),(18,68009715026031669142495374),(19,2474738729893471991445764614529070),(20,15704997998),(21,128656685776974),(22,16644571322),(23,1013429776751149167),(25,9664061455),(26,69521499697023389839130711),(28,9731956782),(32,117661637238967),(33,8670960626971792859293),(34,16711803063),(36,8670987641972487307438),(37,106115422855214),(38,102815948431406),(39,102258943909913),(41,842268248410013742),(43,1117021915707867322),(44,1121523314097201198),(45,16442949781),(46,1040437629277814816),(48,1008923978100834426),(49,33551270559020860517572640),(53,15033663521),(55,14161666199),(56,7121285486748886106257),(57,31133049962387730183086102),(58,136354945843246),(59,765647674539360288),(60,8670811923511693918240),(62,166076738726815920383706754377395156025373),(65,7969822190145161560209),(67,770200756619280443),(68,69820004526785198154784790),(69,22747239885704555883836992732890681754685561856032),(70,1598813605334491183),(76,1058448727105191982),(77,240188175129080930765537255450),(78,1277985),(79,842273747042017394),(80,53332488609809),(82,118211393020079),(83,8523382168583599439904),(84,6899870505871676227698),(85,1058472918575366190),(86,517967289569173563),(87,7859263348731836309649),(88,12483190894),(90,129205569708205),(91,1040455223611375726),(93,105563586494497),(94,105563586428961),(95,1058470171944501402),(97,105563317993505),(100,129204361732241),(101,14429937778),(103,544988887064821815),(104,66196436950026726450782222),(107,7121285486749087408273),(108,3210026233041099472929),(111,1523822),(112,75263897394258062166196250),(113,222104838832168),(115,69822218140564999215996960),(116,8670811987840976789619),(118,1581110),(120,19109721485374705342711420684605849622),(123,579425762116763962539180081327),(124,981886981066162231),(125,9664471073),(126,7121285482350571135129),(127,981886981066203191),(130,1121525515335164018),(132,8302021239699286474866),(133,127006882013353),(135,1117019716349255887),(136,337598992245168079486898222084918891249686),(138,1058472921126330575),(139,8302021240248908120221),(140,8523382166934332498065),(141,16644907145),(144,1117021365952176239),(145,127008761307182),(146,15704416366),(148,53331616178208),(149,129207717257262),(153,128654404575279),(154,4766938250748451141713920067903520),(157,128658297176179),(158,15436726394),(159,36876517620303434118471752),(160,98967926169768),(161,128657491681403),(162,842273747243212914),(163,1058470170803470504),(165,71032915320488666857955383),(166,71032915284526946693070962),(167,1058472921126355058),(169,127558852731063),(170,9150625494340186628210),(172,409863304178425888),(175,463901001410535466),(176,495422350444281870),(177,463901001410535438),(178,495421800352890894),(179,8302025743848803926161),(180,123158188490785),(182,869298093518168209),(184,8671005648673207345294),(190,119856968982552),(191,1918682085339255078928),(192,1013423728497270817),(193,15052980056746658889753),(197,240184246304634621209572802585),(199,15704481851),(200,1013429774603665519),(201,15436464250),(205,36876517620306183434436640),(206,968352541476257824),(208,34456525915544702910005266),(209,4464630033127280664631),(210,824258247879999602),(211,102816485367922),(212,102816619585650),(214,544750443698991235197847158899),(215,517961789863288870),(216,1116992773347090489),(217,123709890822301),(218,35738154893344),(219,127006546452625),(220,8670960626972396986483),(222,15638143153),(223,71032472508575398627041312),(224,7969808679346279465096),(225,1053965472737747040),(226,71032472540147876629323808),(227,15705358554),(230,69820004526785198222139414),(231,71032915284528047613288480),(232,30239925518358),(233,14631256091),(234,1121499123901980838),(235,123158188458017),(236,105561304449071),(238,1058472920723611823),(240,8633895949254055837766),(241,6107553839),(242,71333006696401531641987104),(251,127007486197806),(252,34231515416196405704204254206694481952),(253,644071375254192175),(256,4766908537160839793974369289953312),(257,8671010166567828144242),(258,74961038587875731339337760),(262,1040445326933696657),(265,1013423726350508177),(268,64985297377000917966258202),(270,7637591610995262316576),(271,549471593488007194),(273,71030664344834263443013658),(276,544998780790300697),(278,102816619053134),(282,127008090284239),(283,224854490456104),(284,129207784399023),(285,71031476294353117611524250),(292,118211392749713),(295,7718420539),(297,702597279756181536),(302,30790016876566),(303,74961001415153963139481655),(308,942190),(309,15436726458),(311,128658297176175),(315,126456051392551),(318,15033630753),(320,102814874558587),(323,436896997912944662),(326,544988887400505376),(329,127008761258150),(331,12885696545),(338,15033958433),(346,302090920856209824533436432410),(347,32039633637626512138633226),(352,136354945687598),(353,1053962723422486682),(354,1121523315238363340),(356,35737886261277),(358,544983387358937113),(359,927844339320504431),(362,105565264421008),(363,129207784546474),(364,47834259308599),(369,1058472920656568463),(370,463918595744325646),(374,4464575984431777832985),(375,495439944778072078),(376,544992185599778841),(377,128658297176186),(386,48384350666774),(387,1058472918575866001),(394,120410952818802),(395,14631256174),(402,120410819158130),(403,120410953375858),(405,117661972979827),(407,1040449723436286066),(408,114363102470286),(409,1058448728716075162),(410,1117016967100424306),(412,1017933376915914866),(414,47834259308566),(417,48384350765078),(420,73752592536779443454320793),(422,1917038),(423,69823804902845401920643094),(424,901179),(426,71032915284523648158122098),(436,134704470073458),(437,901211),(441,58337054090517622958440584),(451,123709622419609),(453,53332220174353),(454,15503999127),(455,1117015867454570701),(456,127008761258159),(458,549489738181656650),(459,549489738181656602),(460,8338860669255665279091),(461,7896134305131719491634),(466,129205167054999),(472,981890281547448353),(476,10469777501),(483,127008761372879),(484,1058466323385409711),(485,6936818041063652671602),(488,513463689941622843),(489,14430126223),(490,11812593815),(492,517963990832963606),(493,8187928623),(494,1058472919918043250),(499,499952891059699792),(501,783705504362233888),(502,71032472508611137922777203),(504,1116998272919207993),(505,100065759207481),(512,129208120270962),(514,15436898419),(515,15705333875),(517,4058747620858488348719),(520,614087780985137541250898649135),(523,15705358451),(524,13825425455),(531,105563585642528),(532,614088081740830405415163560081),(538,15705260142),(540,8188157999),(545,15705161839),(555,4280162600086766542898),(557,124808731189362),(558,134155586912370),(559,134155586650226),(560,901227),(565,136905641074802),(566,1121520564580032626),(567,1017933926604423282),(568,13824811023),(570,1058466323385409650),(571,544999333096251417),(572,15436038191),(573,1017916332539568242),(576,124808395112559),(579,56826413068072139926716430),(581,8634112167668318134343),(585,1099007517198532722),(587,1116978477548707933),(594,1013430327111262322),(597,1121516718168154226),(598,128655075270710),(599,1058449279075868826),(600,1058466322848489614),(601,67077591801903),(606,136354945687727),(607,1058459725644292241),(608,224853617901608),(610,218256548134952),(611,47832514355238),(612,114905475383328),(614,119311038160928),(617,136355146326136),(618,1117016966630621298),(621,1058466873409683661),(623,986399382491603098),(625,16643956851),(626,10200997911),(627,4021867631414115401768),(628,15705161850),(629,8154384206473894936712),(632,116004315775031),(633,35738087718944),(634,517949695235383321),(635,12886179873),(637,1785966),(638,927847086018904097),(639,544971293066715168),(640,128653062004760),(641,1035933477075992609),(642,1053962173465280654),(644,128656685883470),(651,117659959230487),(652,105560498987055),(658,13893034094),(660,123159127916625),(661,4501523518525920698442),(663,517949695235383322),(664,113257885392943),(669,842273746773524594),(674,123155504037921),(680,9150620988537844391975),(683,9150593984536695742522),(686,1917158),(699,109407313256473),(709,1117015867252736089),(710,123159933050976),(711,1058473471284658290),(712,15705260155),(717,463901551636111385),(719,981902930159788147),(721,102816686727282),(725,15704481907),(726,136352328237113),(729,986394433817034909),(730,14497276047),(733,127008090284185),(734,15436464239),(735,8486484158688973414439),(736,136354475475033),(737,102816485294234),(739,9150643533479386071154),(742,119311441690777),(743,8486511180284925698087),(744,53332220182560),(747,1013430326775996573),(748,118211594543306),(749,1058466873409683663),(750,1117019716349132998),(753,116562259992721),(754,13960339658),(755,1058448728514674830),(757,463918594133516335),(759,12550856750),(762,986405979695562867),(765,126457662332999),(766,1013423728900579470),(767,1581152),(768,102266998014131),(770,35738154827808),(771,106115288629401),(773,53332488618016),(776,1040449725382910154),(777,123709286916303),(778,986394433816969373),(779,9150593984536427307062),(781,106114953126063),(784,35737886392352),(785,116560246309013),(787,495422350444249102),(789,136904701304985),(790,11677851755),(791,15704899695),(792,123159933321309),(793,123159598211216),(796,127007553347726),(799,1116998273120780461),(800,1053962173465026702),(802,13892706350),(803,1058472920589369458),(804,1117016964818419826),(806,136901412257846),(808,1058466322848465038),(809,109413219557518),(812,66524144877593),(814,96218677321870),(815,1058466323049865370),(816,105562780344367),(817,113811265994798),(819,12214812782),(821,35737819283481),(823,129208187412594),(825,120411020517490),(827,8121131123),(831,869297544567668850),(832,8188182587),(834,1121511768487010418),(835,842273747041992818),(836,8486186851289478258712),(837,869297544567799922),(838,8670816494190054449266),(839,1058472919582457970),(840,1058466322915647686),(841,124806247628911),(842,4538335941879778246681),(843,544983388030165030),(844,549489186680823858),(845,127007620407462),(846,123709756661965),(850,1040449725517127830),(852,15436726383),(856,47832514355250),(857,53332421574688),(858,8188182583),(859,8670956114024571551858),(862,15571149026),(865,6936818044912748806259),(870,549474892626935850),(871,53332488683552),(872,1499200),(873,846779546565034098),(874,941305654273114137),(875,549489186345279530),(878,842273197286178931),(880,136901480038553),(882,14630740083),(883,69520835551190734189494319),(885,123155772473377),(888,8670983144970466771151),(891,127007485976746),(892,30790016974870),(893,4464575989931483717654),(894,8670956116774760177821),(895,999534),(896,71032472535644281364398194),(897,127007486197935),(898,15705358458),(899,109413957820530),(906,8633923006042299809964),(908,113813010702478),(911,119853277708320),(917,12483256435),(918,544988887064903712),(920,136354475982937),(925,36876333157366297119916058),(928,121510733349021),(932,1121523315976560841),(941,53199119357155448965939336),(943,129207314809039),(949,127007553347729),(950,1058460275534569670),(955,103915929870504),(957,1581239),(966,963836847220981792),(971,109413152407694),(974,8670987648019868508330),(975,8670987648019868377263),(977,1040428282691272873),(978,11812593834),(984,1058466322848104590),(989,1058470169796755610),(990,15503999119),(992,8523404683283000508560),(997,113259361722383),(998,123158188392481),(1000,927847080649941007),(1007,102816753819818),(1012,126457662529583),(1015,106115355115578),(1018,53199082463666751791022216),(1021,127008761053359),(1022,96768768680081),(1023,123709286916241),(1025,990912328639144093),(1031,136355079921832),(1032,128104850071694),(1033,1053962173465305230),(1035,927841582420713487),(1045,129207784276138),(1052,129205167063215),(1054,990912328102273181),(1058,113811198918822),(1065,1040437628540108969),(1066,129207314800721),(1068,842274846889312426),(1071,8486430115490425069607),(1076,463924093772226585),(1077,128655343706227),(1087,128656685785135),(1089,1035911484024561697),(1094,96768768680078),(1096,222657614946376),(1097,127008761307311),(1099,129207784661199),(1102,35738087784480),(1106,8043600124601765904416),(1110,128657893843040),(1115,127008761258153),(1117,13825335343),(1118,14630527069),(1120,10469515325),(1122,1523835),(1125,1917051),(1126,8154420235271450837128),(1128,1785979),(1130,1117021365079072888),(1132,15704998011),(1136,126458467934310),(1142,463919145969901593),(1143,8670987648569691291822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x116404283190cbd 0x23bc0ae83fb043e 0xafc38184a90a7a 0x1ac40d781070222) (w 0x1624032805d0812 0x4462ff80ed033e 0x4820cac4bd0c59 0x44602e81110406)) (q (w 0x6542af81bf0fdd 0x1742c481110aca 0x44420383c68223 0x174408a859c8243) (w 0xa54090869105fe 0x29c088823506c2 0xc10f40a78222 0xa340ae829d0596))) (q (q (w 0xc6c0d783050ba2 0x67c03284a90686 0x11342a1858306ce 0x41c07840038ef6) (w 0x67c03286f9035e 0x17405380030812 0x3c61b385b08007 0xe2c480ed0006)) (q (w 0x155429f855700c5 0x1743bd83e50006 0xe2ff8589014e 0x18e45d848100e9) (w 0x141a076c0a70b01 0x14f4076838b036e 0x3b602e80a71176 0x3b41b085bb0b81)))) (q (q (q (w 0x29c031800307ca 0x2292001c5ff00ba 0x18e1f2877b0c2e 0x18c2c981a30b61) (w 0x4d429040638b12 0xa5411a85b10452 0x18c2a7810f080e 0x18e2b080030ef6)) (q (w 0xf942c987310d65 0x3b61c78646814f 0x1a4a053c003014d 0xa54087840101ee) (w 0xc02e80a7046a 0x1602031c06307ca 0x24425488bd056a 0xc02e80630b26))) (q (q (w 0x1672001c5ff0ac2 0x1a4352405d8322 0xbe017859c80c7 0xa0c16d819d0371) (w 0x3c17f86330d36 0x16741f6875f0076 0x12dc00140a78c5e 0x3de31781248007)) (q (w 0x167407d803b07d9 0x3de07b80030972 0x12e4083c73107b1 0x153c03280f70b26) (w 0xc00385890ef6 0x77420340f7896e 0x164a07bc0f71126 0x1c2c48065020e))))) (q (q (q (q (w 0x3dc001877b0a9e 0x14c207bc4b9096e 0x3dc3bd854f0e56 0x16740db80fa81ef) (w 0x3dc29e8003020f 0xd5446c40f78972 0x3dc25b868102aa 0x4461aa862e821f)) (q (w 0x3ec2d4814d0231 0x12dc0ca81110b3a 0x3dc001877b021e 0x20a088c317021f) (w 0xce40d586010376 0x3ec29080490c8e 0x1a4c317805d018e 0xc00380b90ef6))) (q (q (w 0x43c088810701ee 0x6243fd40498006 0x167445d80fb0a7a 0xc02483510902) (w 0xe25c856101ee 0xbf2024c18f0e0a 0xf2435440838f2e 0x1aa425b85b1038a)) (q (w 0xfc10e40f78006 0x167407b85930d52 0x231402480030dfe 0xfe46280030326) (w 0x194207bc77b0ccd 0x1aa40c4803d0ca6 0x12400180f701f6 0x16740018193007e)))) (q (q (q (w 0x14417f83e68093 0x12dc2d883670012 0x164c0c4803d02e6 0x3dc07d86a90b7a) (w 0x1c2c480030172 0xe2ce8049007e 0xf625887010505 0x802001c48f0005)) (q (w 0x158201fc319074e 0x66a001c4b90006 0xf7429e404986da 0x41e2fd840a81ef) (w 0x14f2087c1890a79 0x4bc29e40f381e6 0x40e081853c8223 0x14f207ac0f50a79))) (q (q (w 0x55c098412182de 0x4c60ba853c825f 0x16f2080c1010a79 0x61429e413582ae) (w 0x5760b5853c82ab 0x18ba0b5c1870a79 0x197429e416f82ae 0x5d625f853c82e7)) (q (w 0x14f20c2c61b0a79 0x1e9429e41878f46 0x63e3cf853c8313 0x14f20c9c5e70a79) (w 0x204429e419587aa 0x676446853c8337 0x14f20d1c8590a79 0xf2c29e41ab908a)))))) (q (q (q (q (q (w 0x6de257853c835f 0x1c520dcc3330a79 0x20e429e41c582ae 0x77637b853c83b7) (w 0x14f2100c3910a79 0x8e429e42038ffa 0x5c60b8853c842f 0x14f210dc23b0a79)) (q (w 0xc1c29e421d874a 0xd60ab8034843f 0xfaa114c3c90a79 0xe6429e423182ae) (w 0x2a6054853c8473 0x14f20c8c1570321 0x7c29e423b859e 0x91e429853c803f))) (q (q (w 0x17205ac0b50a79 0x55c053405d82ae 0x20e041853c814f 0x14f2064c0c90a79) (w 0x46429e40a5814a 0x55e00385888233 0x15ca016c0030059 0xdac2b5424b8006)) (q (w 0x95600184ba84a3 0x11e212bc3270bb1 0x41c2d24259918a 0x1aa444b80fe820f) (w 0x101400180df0ae6 0x96e00182a481ff 0xafc32f803f0745 0xa1427884da807f)))) (q (q (q (w 0xf42c480950e82 0x8a43d884b10ca2 0xf607f86a90c8a 0x37a04ac1590b25) (w 0x139c251403d807a 0x4e426084ed08d2 0x88c27983ad0756 0x1b5c0f681e9023e)) (q (w 0xf42c98091113a 0xc2b085730466 0xb44628473084a 0x94201ec25901fe) (w 0x96c01e4091826a 0xada01ec02d096a 0x2b42b5408f811e 0xafc0fb40ad8ada))) (q (q (w 0x56615f85f481ff 0x1af2114c79d0d1d 0x3aa08dc4010236 0x70431f810d821a) (w 0xc02b42518102 0x4bc2194057807a 0x3fc01e412f857e 0x6d4013860481ff)) (q (w 0x15cc1198425019a 0x2314001859d0ac2 0x9c09788ba804f 0x336220802781be) (w 0x13d429083850b75 0x15842978572825f 0x9c17083a3010a 0x9e06682bd0006))))) (q (q (q (q (w 0x14aa066c8bb01bd 0x23142ad85590752 0xc36680ac84b3 0x162412c819f118a) (w 0x98e013882b023e 0x98c2c4814b0b25 0x16241598259007a 0x15c16281f7004e)) (q (w 0x7e407c414b807a 0x37c2c9859d117a 0x3e62b088c50006 0xc152814b004e) (w 0x1844266859c8297 0x164a0fcc03d046a 0x162405682598d32 0xaec462800303f2))) (q (q (w 0x9c0a58561033e 0x52c00181750f9a 0x52c12d80f88297 0x2542b940f9804e) (w 0x52e12d80030ac2 0x7e2013c02701f2 0x15c01e82c50576 0x3e4056858881f3)) (q (w 0x2b607f80030aa6 0x1584056819f04b1 0x93a056c8c501fe 0x2b40a58561014e) (w 0x4bc2b940a7807a 0xc01e80570ac2 0x5fc44880a0815b 0x160427980e3050e)))) (q (q (q (w 0x1940da81e903da 0x2b42c481370466 0x29c2b085730b3a 0x231420c8003004e) (w 0x15c25a825b014e 0x3dc04a824a804f 0x9c20088970ac2 0x21c05f4095807a)) (q (w 0xa0a043c2bd05ae 0x53411980870402 0x15842b98401118a 0xc0e5803d004e) (w 0xbc1e88592807b 0xc2b9803d01be 0x33401380950ac2 0x15c25a825b012a))) (q (q (w 0x9c4358704804f 0x110c2038122805f 0xbe058802f004e 0xbc01ec16f0dfd) (w 0x8d2017c02710d6 0x23643824057870a 0x25646c803c810f 0xf041c483250691)) (q (w 0x21a050c11908d6 0x9c0144087804e 0x28415c87c08053 0x14cc0fb81030c72) (w 0x16a41c9807d0c8a 0x1f622180570b12 0x164c0e983a90e75 0xb446c802f00fa))))))) (q (q (q (q (q (q (w 0x92c2b08233010e 0xa601385a90052 0x92c014804f0a41 0x96c01380950b3a) (w 0xa625a802c804f 0xbe2a78027804e 0xa4017804504a9 0x1140458152808b)) (q (w 0x13c3158060809f 0x167435480e70b26 0xbc12580b10ac2 0x13e022872b005a) (w 0x12ec06f81050d51 0x114001804f005e 0xbc22180de805f 0x114135402f808a))) (q (q (w 0xa6014802e808b 0x75a017c4b50b39 0x153c00180450c56 0x12d401680270052) (w 0x4a40c14003805a 0xa610a8002804f 0xb60018405042d 0x3ac0aa80f50241)) (q (w 0xc088804b0d16 0x13e0168573008b 0x44415f86450105 0x16b403c40618006) (w 0x12ea03ec00304c2 0x1602027c04f04c2 0x14a4068408380c2 0x6e4018803908b6)))) (q (q (q (w 0xc03086a90132 0x24c0bb8426810f 0x44404180870312 0xb402784b7042e) (w 0xe404c40838006 0x20c27b87cd0126 0x13e001804f096e 0xa041c6150005)) (q (w 0x69c00140878dba 0x25611e80028117 0xa050c2430005 0x44400140a7825a) (w 0x24e0498002815b 0xa058c2250005 0x89c00140cd8482 0x38e115800281bf))) (q (q (w 0xa073c029024d 0x13400140f78352 0x3e611f8002809b 0xa07fc2210005) (w 0x14ec0014105848a 0x4662d180028223 0xa093c7bb0005 0x63c001412988da)) (q (w 0x4be0c98002825b 0xa029c0530005 0x1f7c00141379006 0x53634280028297) (w 0xa0a9c68d0005 0x68c001417588f6 0x35e06b800282ff 0xa038c0710005))))) (q (q (q (q (w 0x3f40014183835e 0x63e41e800281fb 0xa0c9c6870005 0x6dc001419f8d86) (w 0x69e0dc80028347 0xa0d4c6fd0005 0x17bc00141af838a 0x6e60ed8002836f)) (q (w 0xa0e2c6d30005 0x12c001407980f2 0x72e11680028097 0x6820e9c1d50005) (w 0x1c1c00140298052 0x5160a280028343 0xa0eac67f0005 0x85c00141db8d16))) (q (q (w 0x5c60b8800283db 0xa0fbc5b30005 0x10400141f98436 0x80610e80028083) (w 0xa10ac21f0005 0x121c00142178b86 0x6b60d680028437 0xa10ec5d70005)) (q (w 0x8e400140438086 0x2ae0558002843f 0xa054c0a90005 0x27c00142218502) (w 0x26604c8002813f 0xa074c0e90005 0x8ec00140cb8196 0x5ce0b980ea8007)))) (q (q (q (w 0x13c382405380a6 0x169a027c04f1196 0x896294872d04be 0x33a101c16b0405) (w 0x12b445684d30916 0x2960528040819f 0x3ce10480f303a5 0x82632286410cc5)) (q (w 0x71a113c1ed0e09 0x15ca115c04f015a 0x1914029407d80fa 0x3f4299422d842e) (w 0x1340ea80eb02aa 0x15cc0f8807881fb 0xb420b40798a9e 0x2d4322817282ab))) (q (q (w 0x8ac0aa807d03b6 0x6ac3228640816b 0x8ac02780b502e7 0x19140b88296816b) (w 0x5c4027817282e3 0x234409e822b016a 0x1ea05ac59d009e 0x52e05682010296)) (q (w 0x13c3728405044d 0x164c10c80e082e3 0x8b44688201010a 0x2d40b8804f015a) (w 0x4f2070c04f038e 0x13c070817191a2 0x2d425b829681c3 0x1da05ac59d01c2)))))) (q (q (q (q (q (w 0x29405a407783e2 0x13c202812d014b 0x64c04f809681c3 0x2d402780ad01c2) (w 0x50c05282f281c3 0x13e05a804f01c2 0x57407581ff03a5 0x165a052c0f3009a)) (q (w 0x18438240b5891a 0x4ea070c405043e 0x38604380e1015a 0x3ce07581850339) (w 0x4b630983310505 0x4ee1dd83250741 0x4ec34e86450259 0xc9c084412d809e))) (q (q (w 0x116c10e4109809e 0x6140a481f903da 0x68c10b800f0242 0x13c0568099034e) (w 0x14e10b80528133 0x3ca0a1c48b03c1 0x50c17940f383aa 0x162404c82c30632)) (q (w 0x386070812d0212 0x3842c880ad0e09 0x3543114109815a 0x13fc2b940d580fe) (w 0x13c25c81438a9e 0x424071822f0b62 0x3341d785328213 0x2b42c980790446)))) (q (q (q (w 0xb541264079845e 0x214468807882bb 0x1862d880610212 0x144c1fa83f70101) (w 0x61410882fb00ee 0x3d4004854f0cb2 0x22c0d58645002e 0x1840dc80df0332)) (q (w 0x2b42d88155009e 0x612030c55d0402 0x5ac075407783b6 0x11403e40798192) (w 0x12e4027404582aa 0x14004812e80fb 0x326137834c8013 0x13da022c061008a))) (q (q (w 0x264049818900ee 0x1860568045005a 0x184056822d02e1 0xfd412880c280ef) (w 0x2400b82fb0bfa 0x80425c86450356 0x2b402280b9009e 0x1ec0b580c2802f)) (q (w 0x28c082817f01d6 0xdaa04cc0b90142 0x22c03c83b10d52 0x240c4809901be) (w 0x5c25c84f70402 0x2b4030802d00ee 0x105c00bc045009e 0x11741a384d4805b))))) (q (q (q (q (w 0x6cc06180210166 0x204c089816b002a 0x191410480eb0a0a 0x13dc19c808b01fe) (w 0x8b4096804d0972 0x5c20180070172 0x86016804f008a 0x24c19c80b102e5)) (q (w 0xb4010807d09ee 0x5c2018045000e 0x13410180ea8043 0x9bc0708434805b) (w 0x10d2030c0170042 0x18403e84f70126 0x11400b802104de 0x13a00bc04f096a))) (q (q (w 0x5e2ae80170256 0x104c155819b0845 0x40c14c864505f6 0x5a010c017080e) (w 0x110c1a640458582 0x5a027c1a7008a 0x13a405684070246 0x1e32030c0ad0b56)) (q (w 0x14a422d85b107a6 0x1d4079802d0b3a 0x18404584b90582 0x1de027804d002e) (w 0x151203cc075002d 0x101c05480fd0406 0x1674060853300f2 0x1de05680770972)))) (q (q (q (w 0xcbc14d810b0329 0x70c39688d480f3 0x2dc2c4852909d2 0x1f3203ec443002e) (w 0xb0c03c807d016e 0x1d4016844308b6 0x18404581830582 0x5c05680ff00ee)) (q (w 0x1de0438075809e 0x38c0a481030241 0x42a03cc01700ea 0x3ac02981870022) (w 0x1dc027808b00f2 0x82027c075002e 0x2b446584e9015a 0xc056834c8043))) (q (q (w 0x5a010c021008a 0x2540c2407583ba 0x115203bc14902ba 0x37c0cc848909c6) (w 0x8540f683fb00ee 0x13c00b80930312 0x25407540778042 0x3340a140798096)) (q (w 0x138c22b407d845e 0x66437286ff0b26 0xb8c2c4807d01be 0x40c04b81310b62) (w 0x84027801700ee 0x5c0ee84e880ef 0x1dc03ec5ab0042 0x1514004814a80ef)))))))) (q (q (q (q (q (q (q (w 0x37c08781bb0972 0x3ac0bf807904f2 0x2e400b82470096 0xb5404c819e80f3) (w 0x62410a82010012 0x1e427b8079002e 0x1f403b8021009e 0x76c02580ea8013)) (q (w 0x12b2025c017048e 0xfc428b86ff0df2 0x13c06a8080809f 0x9fc06f81990976) (w 0x6f421181490b6a 0x42c20a80eb0422 0x34008800505aa 0x40c0c481310072))) (q (q (w 0x8402580450006 0x6dc00b80090156 0xb540a4819e800b 0x4402c84b7032e) (w 0x40c09881210072 0x2600b800500c2 0x232c010c0030dfd 0x13407580590532)) (q (w 0x5c00480ab000a 0x48402c8776808b 0x38c02981030022 0x4600b8005008a) (w 0x109a025c04500e9 0x6240bb84350126 0x44022804b0006 0x240558005096e)))) (q (q (q (w 0xb40984003802e 0x1f3400b81030072 0x1425b84b50006 0x6402382d48007) (w 0x1914331863900de 0x12dc01081030532 0x53400b80ab1196 0xe00480050006)) (q (w 0x1dec31084b503ad 0x5dc10581e70da2 0x7fc00f80a50242 0xc080800503a6) (w 0x1623c8003802e 0x12435940098912 0x56c12e40118752 0x66039833c802f))) (q (q (w 0x188200fc03d0005 0x22ec1344017802e 0xc2433040218006 0xb14290876d0cd6) (w 0x15cc001829500ae 0xbf401d8230805b 0x56404982991182 0x23c3054039857e)) (q (w 0xea41b18397072a 0xb6414f802f008b 0xe42c9831d07b2 0x814016858900ca) (w 0xba400184250ae6 0x1224001803d0912 0x1c7a016c0090042 0x8d42ce8361039e))))) (q (q (q (q (w 0x6fc2ff402f822a 0x17fa01cc4b70b62 0x162401c85930022 0x12dc2d88677005e) (w 0xc01e8489084a 0x2401680210912 0x125c42a860a8023 0x442a7402d837e)) (q (w 0x62c11b81b48023 0xbe013817902f6 0xe600885250041 0x4542ce81cf0b3d) (w 0x4d4008816f0042 0x8402080390006 0x83426f40118022 0x2bc09b40398126))) (q (q (w 0x1f3405c87410506 0x12ea020c1d702d2 0xae420380410e92 0x1f340108039057e) (w 0xe6004801102d2 0x2e405d82130179 0x10601080110072 0xcac13f82990bb9)) (q (w 0xefc0c782bf080e 0x1c02084b5043a 0x2401c80210022 0xe604e80108013) (w 0x24c008800702b1 0x3c40786388083 0x4cc149840f01ca 0x1d041458041080e)))) (q (q (q (w 0x24c04180cd035a 0x4405c80030072 0x2401084b70ef6 0x4d444b81248013) (w 0x840018009080a 0x8e01d80228013 0x10a201cc2a50021 0x181c075827900aa)) (q (w 0x31c07d852102da 0x9a40b7859d01d2 0x1dec25b806b019a 0x4405c80030072) (w 0x840c085728073 0xe425c80390022 0xc00486e508f2 0x94c0f785208013))) (q (q (w 0x6614480188023 0x144c2a0859b0add 0x162417885a48043 0x240e585b10a42) (w 0x148401786208073 0x150a020c59d0b02 0x102023c51503de 0x75c001857307e6)) (q (w 0x16c40e6854e8083 0x1604004800307b6 0x11bc32381668093 0x30c04983bf0086) (w 0x53c20080b909ee 0xfc4024404b8012 0x4c28b8041096a 0x2406540418012)))))) (q (q (q (q (q (w 0x4e42608026809b 0x7ac07786e702ca 0x1f442b7802103e6 0x15b42a085670a26) (w 0x1472013c1d70fd2 0x9742e780ef005e 0xbc287404f8c42 0x13e310804f0a92)) (q (w 0x12cc0da849f0d29 0x1fa4027857b0a2a 0x6428e404f8006 0x152a00cc00303de) (w 0x14e2a4850f10d2 0x145c02780470032 0x75c013804d0b12 0x39a00cc0410006))) (q (q (w 0x74426880290002 0x1b9c0b28139098a 0x7cc27281eb01de 0x144c3e8856f0042) (w 0xc3f480090a82 0x153c13b825c8003 0x9e0f185468043 0xc01084e50a9d)) (q (w 0x12d40d840218082 0x109402080010042 0x5d408c40018032 0xd7a00cc0090802) (w 0x15ac193806d0342 0x21a40ec8569091a 0xc00481cb089a 0x642b685130ade)))) (q (q (q (w 0xbc28640218002 0x8bc0e282210a5a 0x72c16481b50c42 0x462014c0030012) (w 0xa437f402f8012 0x72c226802f03ce 0x75c01080030012 0x12d401c40218002)) (q (w 0x8400c80090196 0x21fc23040018002 0x6600180010ae2 0x12ca010c8cb07b5) (w 0xc43f80210a12 0x15c2000c0190002 0x24009401988c2 0xa0c45b80ea8043))) (q (q (w 0x4a423782bd014e 0x2420080bf024e 0x3ac20e866e8053 0x8a42008129014e) (w 0xbb42ba40398802 0x10628985410ade 0x5bc023c8cb0965 0x100444b404f8006)) (q (w 0x64004804f00af 0x24000805702de 0x13c00c40598006 0xc46884b28033) (w 0x14840f78016809f 0xc2b9854f009e 0x72c02680590a2e 0x13e004800105d2))))) (q (q (q (q (w 0x4600181a90021 0x1984313866b0d11 0x44258830d0062 0x43af8003026a) (w 0x143c36a864c8023 0x15cc2c4875f0022 0xba40e582bf04ae 0x64000804f0012)) (q (w 0x660278003026a 0xc018c8d108f1 0x6600c804f00b3 0x11d200bc05f002d) (w 0x442a740618012 0x2400082e90396 0x462b9804f00b2 0x15cc00880470005))) (q (q (w 0x152c00b851c8023 0xfc400180110896 0x72c00c804f0ae6 0x46004800105d2) (w 0x12c2b8844708c1 0x10400881d70006 0xba40e581570006 0x75c25a80090002)) (q (w 0x10e428f40178022 0x75c001804b0a02 0x660088017018a 0xc00c85eb1105) (w 0x12d41f8854f02ae 0xba40e5801103ae 0x600b80090002 0xb32008c0910005)))) (q (q (q (w 0x5e05a817d0b7e 0x242008577069d 0x162c2d885210a9e 0x4c25c85890a2e) (w 0x43bd8009096e 0x6625b80008027 0x11da020c0530a85 0x16642d3828d093a)) (q (w 0xb342c1404791da 0x1fa437f804710be 0x1bec28d40478006 0x11c28a85230a3a) (w 0x162c02080010ef6 0x1342c485170032 0x12e400980010ef6 0x9c2a140138002))) (q (q (w 0x148404485b0804f 0xc026851707b6 0x2400080190ef6 0xc009887f0056) (w 0x150c25683da8057 0xc009877b0056 0x4c064402b8002 0xaac17d40138056)) (q (w 0xa643de858f0b8e 0xae00484b70802 0x14040fa805f0399 0x12dc015801f09a6) (w 0x153c00480130002 0xb2020c0010ef6 0xc208803f0126 0x1dec2c480410026))))))) (q (q (q (q (q (q (w 0xc00b80190002 0x43bd85890082 0x12e44658019009a 0x10400240138002) (w 0x43bd854f0026 0x600084b904fa 0x232009c135020d 0x131c31383ff03d2)) (q (w 0x15cc23882770026 0x4e00181350012 0x200bc3c30085 0x19ca00cc0090956) (w 0x230404d402d8012 0x15cc12984270772 0x24c299859d0006 0x4a014c029010a))) (q (q (w 0x642a78589084a 0x182a00cc4bb0052 0xfc04980298772 0x1842c4854f0b3a) (w 0x6415f85e505fe 0x3dc37080008033 0x6401fc4bb0012 0xc6423284928033)) (q (w 0xd941b18045027e 0xea421286b30c16 0xba42c488d10b26 0xe600480210072) (w 0xe402e858d0965 0x6400480030ae6 0x4d446881d88073 0xe400c80418006)))) (q (q (q (w 0x19410280488073 0x16242a788d10b5a 0x6400185730042 0xfc00c80410072) (w 0x12201cc4b50033 0x153c01c80650b5a 0x24010858900ae 0x400484a4807f)) (q (w 0x10e19286f08083 0x1d7a009c0130a9d 0x162400980430c26 0x1094004803f0082) (w 0x53c00840138032 0x4600c80090026 0x4f42df86970169 0x53c001804d0b12))) (q (q (w 0xe400c80090026 0x4c00180270022 0x189c0f88550804f 0x374109403f8c42) (w 0xcc01f40418002 0xc0c880410cc2 0x440138009029e 0x4600c80390026)) (q (w 0x151c2a5844b0a31 0xc009814f0022 0x15ca008c0190012 0x29c0a9815103ca) (w 0x81c0fe80eb028a 0x24000802f03ce 0x4e15280118022 0x43200cc0670001))))) (q (q (q (q (w 0x6408881df034a 0x2407b809f014e 0x12d400940198002 0xdc1728502804f) (w 0xbfc3ff858f09fa 0xa0c08b82ab0546 0x63c09d8387057e 0xc1df8093002e)) (q (w 0x400981570172 0x5e004801109ee 0xc0c888e10d69 0x153c0098017029e) (w 0x4400484f70032 0xdc06c8162805f 0xbc2c080ef02ae 0x642a780030ae6))) (q (q (w 0x1bfa017c01109ee 0x240c8814f11c2 0x7ec01240338006 0x3bc263801d04ca) (w 0x5c2b9802f0066 0x4c0ab854f0006 0x4427b80b90032 0xd32008c0270002)) (q (w 0x5e001801382de 0x203c02840118022 0x20410782730cde 0x2408d800101b6) (w 0xbbc1cd40198022 0x19240a381990566 0x2040e081e7041e 0x1dec08d88bb0002)))) (q (q (q (w 0xe343de80190f96 0xc00880090802 0x11741928622803b 0x9d403f805b08be) (w 0x44000800901a6 0x1ef400c8529003a 0x12dc076811b071a 0x2400884010042)) (q (w 0x7625b80108033 0x22ec37f80191195 0x13ac26d40198006 0xb418a801b0b9a) (w 0x4406d8009064e 0xab420f40218002 0x3c006811d0102 0x35c3fa400d8002))) (q (q (w 0x181c075818d001a 0x400880db0036 0x664358854e801b 0x1c405380df03ce) (w 0x162400080db01f2 0x15f2007c0110ef6 0x58401b881702be 0x76c13c811f02ee)) (q (w 0x24303800d012a 0x406d80030fd2 0x8400780110ef6 0x33a007c019003a) (w 0x1fa437f80110ef6 0x7419a85890006 0x3c00480190806 0x86c068857c801f)))))) (q (q (q (q (q (w 0x89406680930632 0x1f2c3f4802900ca 0xc00780350a52 0x742a780190022) (w 0x443bd804d0b12 0x1342c4803501f6 0x3e00c8003001e 0x3c00188bb09f5)) (q (w 0xcd40318402801f 0x241938061003a 0x8600780198002 0x134c1b384c90ed5) (w 0x96008800f0056 0xc007802b0079 0x842c480250022 0x176a010c59d003a))) (q (q (w 0x19441928015119a 0x1d7c00d803b0bc6 0x400880db0012 0x4d41a68015801e) (w 0x1d6a010c0030042 0x4cc0a0801b0076 0x7dc041816d0116 0x36c0048003019a)) (q (w 0x8404e80010022 0x8a00ac00f002a 0x54008800f0056 0x3c03482488043) (w 0x3c436740238002 0x18c40118589003a 0x1ea012c0150b3a 0xce40d7842d0e32)))) (q (q (q (w 0x181c04581db00aa 0x6c01d8373001a 0x840118025019a 0x36c00780090006) (w 0x5400e80010022 0x2a010c06b001b 0x6bc21681c906d2 0x22c0ed80550672)) (q (w 0xec1b980eb0c0e 0x84066816d0036 0x36c00a800d000e 0x4400080090006) (w 0xac0094001801e 0x1e00780110006 0x167400e81bf092d 0x182c00780190b12))) (q (q (w 0x3c2ce875f05fe 0xc0038135069a 0xac2c8801e8017 0x3c008800b001b) (w 0x3c00680108027 0x1bfc00588d0801b 0x2e0018013026a 0x24c00b82bf0d6d)) (q (w 0x3c004c00903ee 0x34005c0110016 0x1400588d0801b 0x240084005801a) (w 0x400286eb001e 0x400380308003 0x884b90006 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h56 h59 h67 h79 h95 h120 h126 h128 h143
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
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
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1425,Z2525,(R u1 Z12 1)⟩,⟨Z616,(R u98 Z1739 98),(R u128 Z3115 128),Z616⟩,⟨Z961,Z2013,Z3909,Z961⟩,⟨Z1210,Z2257,(R (R Z4110 u56 56) u120 120),Z1210⟩⟩,⟨⟨(R u67 Z176 67),Z1478,(R (R Z2696 u114 114) u120 120),(R u67 Z176 67)⟩,⟨Z701,(R u34 Z1810 34),(R (R (R u62 Z3198 62) u64 64) u190 190),Z701⟩,⟨Z1032,Z2091,(R (R Z3936 u56 56) u120 120),Z1032⟩,⟨(R Z1260 u17 17),(R (R Z2325 u111 111) u125 125),Z4139,(R Z1260 u17 17)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z1529,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z350 u69 69) u79 79)⟩,⟨(R u15 Z781 15),(R (R Z1900 u69 69) u97 97),Z3328,(R u15 Z781 15)⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z4035,(R u82 Z1103 82)⟩,⟨(R u82 Z1328 82),Z2362,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u15 Z519 15),Z1606,(R (R Z2961 u123 123) u125 125),(R u15 Z519 15)⟩,⟨(R u18 Z894 18),(R u98 Z1948 98),Z3704,(R u18 Z894 18)⟩,⟨(R Z1153 u151 151),Z2223,(R (R Z4061 u56 56) u120 120),(R Z1153 u151 151)⟩,⟨(R Z1391 u123 123),(R u63 (R u15 Z2401 15) 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1429,Z2594,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u15 Z622 15),Z1763,(R u63 (R u62 Z3125 62) 63),(R u15 Z622 15)⟩,⟨(R u18 Z981 18),Z2041,Z3915,(R u18 Z981 18)⟩,⟨Z1216,Z2265,(R (R Z4120 u56 56) u120 120),Z1216⟩⟩,⟨⟨Z287,(R (R Z1496 u95 95) u125 125),Z2732,Z287⟩,⟨Z714,(R u98 Z1836 98),(R u63 Z3238 63),Z714⟩,⟨Z1051,(R (R Z2112 u73 73) u97 97),Z3949,Z1051⟩,⟨Z1274,(R u62 Z2332 62),(R (R Z4158 u56 56) u120 120),Z1274⟩⟩,⟨⟨Z399,Z1540,(R u63 Z2823 63),Z399⟩,⟨(R u15 Z785 15),(R u34 Z1906 34),Z3493,(R u15 Z785 15)⟩,⟨(R u82 Z1113 82),Z2166,Z4041,(R u82 Z1113 82)⟩,⟨Z1337,(R Z2376 u126 126),Z1337,Z1337⟩⟩,⟨⟨(R u67 Z547 67),(R (R Z1629 u64 64) u160 160),(R Z2989 u50 50),(R u67 Z547 67)⟩,⟨(R u82 Z910 82),Z1958,Z3816,(R u82 Z910 82)⟩,⟨Z1158,Z2230,Z4068,Z1158⟩,⟨Z1395,(R (R Z2458 u64 64) u176 176),Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1442,(R (R Z2642 u119 119) u123 123),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u15 Z634 15),(R u67 Z1781 67),(R u63 Z3135 63),(R u15 Z634 15)⟩,⟨(R u82 Z1007 82),Z2052,Z3924,(R u82 Z1007 82)⟩,⟨(R Z1231 u120 120),Z2275,Z4128,(R Z1231 u120 120)⟩⟩,⟨⟨Z300,Z1503,(R (R Z2748 u119 119) u125 125),Z300⟩,⟨Z719,Z1850,(R u63 Z3245 63),Z719⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2131 34),Z3956,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1302 18),(R u62 Z2341 62),(R (R Z4163 u56 56) u120 120),(R u18 Z1302 18)⟩⟩,⟨⟨Z404,(R u63 Z1560 63),Z2932,Z404⟩,⟨Z814,(R u34 Z1924 34),Z3521,Z814⟩,⟨(R u82 Z1120 82),(R (R Z2196 u59 59) u171 171),Z4048,(R u82 Z1120 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R u63 Z2385 63),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨Z565,(R u128 Z1647 128),(R (R Z3017 u114 114) u126 126),Z565⟩,⟨(R (R Z940 u3 3) u17 17),(R Z1983 u167 167),Z3866,(R (R Z940 u3 3) u17 17)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2241,Z4074,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1401,(R u128 Z2475 128),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1469 u157 157),Z2647,(R u67 Z139 67)⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u67 Z1791 67),(R u63 Z3139 63),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1011 82),Z2064,Z3930,(R u82 Z1011 82)⟩,⟨Z1235,(R Z2300 u173 173),Z4135,Z1235⟩⟩,⟨⟨(R u67 Z332 67),(R u62 Z1515 62),(R (R Z2776 u50 50) u56 56),(R u67 Z332 67)⟩,⟨Z777,Z1880,(R u128 (R u127 Z3300 127) 128),Z777⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z4019,(R u18 Z1077 18)⟩,⟨(R u82 Z1319 82),(R u62 Z2345 62),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 (R u15 Z1569 15) 63),(R (R Z2938 u59 59) u185 185),(R (R Z509 u66 66) u73 73)⟩,⟨Z818,(R u98 Z1938 98),Z3632,Z818⟩,⟨Z1133,(R (R Z2217 u111 111) u123 123),Z4055,Z1133⟩,⟨Z1381,(R u63 Z2394 63),Z1381,Z1381⟩⟩,⟨⟨Z611,(R Z1653 u95 95),(R (R (R Z3096 u59 59) u64 64) u188 188),Z611⟩,⟨(R u67 Z951 67),(R (R Z2008 u111 111) u119 119),Z3901,(R u67 Z951 67)⟩,⟨Z1184,Z2253,Z4104,Z1184⟩,⟨Z1413,(R Z2483 u111 111),Z1413,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z1426,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z617,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z3116 128),Z617⟩,⟨(R u67 Z962 67),Z2016,Z3912,(R u67 Z962 67)⟩,⟨Z1211,Z2258,Z4112,Z1211⟩⟩,⟨⟨Z184,Z1481,(R (R Z2699 u114 114) u120 120),Z184⟩,⟨Z703,(R u98 Z1826 98),(R (R (R u62 Z3199 62) u64 64) u190 190),Z703⟩,⟨Z1038,Z2093,Z3938,Z1038⟩,⟨Z1262,(R (R Z2326 u111 111) u125 125),Z4153,Z1262⟩⟩,⟨⟨Z392,Z1532,(R u63 Z2817 63),Z392⟩,⟨(R u15 Z782 15),(R (R Z1901 u69 69) u97 97),Z3488,(R u15 Z782 15)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z4038,(R u82 Z1107 82)⟩,⟨(R u82 Z1329 82),Z2364,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z522,Z1617,(R (R Z2964 u123 123) u125 125),Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1949 98),Z3756,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1154 u151 151),Z2224,Z4062,(R Z1154 u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u15 Z2402 15) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1430,(R (R Z2620 u59 59) u179 179),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u15 Z630 15),Z1778,(R u63 (R u62 Z3126 62) 63),(R u15 Z630 15)⟩,⟨(R u82 Z997 82),Z2042,Z3916,(R u82 Z997 82)⟩,⟨Z1222,Z2267,Z4122,Z1222⟩⟩,⟨⟨Z288,(R (R Z1497 u95 95) u125 125),Z2736,Z288⟩,⟨Z715,(R u98 Z1837 98),(R u63 Z3239 63),Z715⟩,⟨Z1053,(R (R Z2114 u73 73) u97 97),Z3951,Z1053⟩,⟨(R (R Z1282 u73 73) u81 81),(R u62 Z2335 62),Z4159,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z400,(R Z1548 u126 126),(R u63 Z2824 63),Z400⟩,⟨(R u15 Z786 15),(R u34 Z1916 34),Z3495,(R u15 Z786 15)⟩,⟨(R u82 Z1114 82),Z2170,Z4044,(R u82 Z1114 82)⟩,⟨Z1341,(R Z2378 u126 126),Z1341,Z1341⟩⟩,⟨⟨Z548,(R (R Z1630 u64 64) u160 160),Z2994,Z548⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1961,Z3848,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,Z2233,Z4069,Z1167⟩,⟨Z1397,(R (R Z2459 u64 64) u176 176),Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1446,(R Z2643 u119 119),(R u67 (R u65 Z128 65) 67)⟩,⟨Z654,(R u67 Z1782 67),(R u63 Z3136 63),Z654⟩,⟨(R u82 Z1008 82),Z2055,Z3925,(R u82 Z1008 82)⟩,⟨(R Z1232 u120 120),Z2276,(R (R Z4129 u56 56) u120 120),(R Z1232 u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R u62 Z1504 62),(R (R Z2750 u119 119) u125 125),(R u15 Z308 15)⟩,⟨Z720,Z1852,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z720⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2132 34),(R (R Z3957 u56 56) u120 120),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1303 18),Z2342,Z4165,(R u18 Z1303 18)⟩⟩,⟨⟨Z405,(R u63 Z1562 63),(R (R Z2933 u59 59) u185 185),Z405⟩,⟨Z815,(R u98 Z1932 98),Z3546,Z815⟩,⟨(R u82 Z1121 82),Z2198,Z4050,(R u82 Z1121 82)⟩,⟨Z1369,(R u63 Z2388 63),Z1369,Z1369⟩⟩,⟨⟨Z605,(R u128 Z1650 128),Z3071,Z605⟩,⟨Z948,Z1985,Z3868,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2242,(R (R Z4075 u56 56) u120 120),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1402,(R u128 Z2477 128),Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z1470 u157 157),Z2681,(R u67 Z172 67)⟩,⟨(R Z694 u142 142),(R u67 Z1792 67),(R u63 Z3140 63),(R Z694 u142 142)⟩,⟨(R u82 Z1012 82),Z2067,Z3931,(R u82 Z1012 82)⟩,⟨Z1236,(R Z2302 u173 173),Z4136,Z1236⟩⟩,⟨⟨(R u67 Z333 67),(R u62 Z1516 62),Z2789,(R u67 Z333 67)⟩,⟨(R u15 Z778 15),Z1881,(R u128 (R (R Z3316 u120 120) u126 126) 128),(R u15 Z778 15)⟩,⟨(R u18 Z1088 18),(R u98 Z2152 98),Z4025,(R u18 Z1088 18)⟩,⟨(R u82 Z1322 82),Z2356,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 Z1571 63),Z2958,(R (R Z510 u66 66) u73 73)⟩,⟨Z820,(R u98 Z1942 98),Z3639,Z820⟩,⟨Z1136,(R (R Z2219 u111 111) u123 123),Z4056,Z1136⟩,⟨(R Z1388 u95 95),(R u63 Z2396 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z612,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u128 Z3110 128),Z612⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),Z3903,Z952⟩,⟨Z1187,Z2254,Z4105,Z1187⟩,⟨Z1421,Z2488,Z1421,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1427,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u67 (R u65 Z115 65) 67)⟩,⟨Z618,Z1746,Z3117,Z618⟩,⟨(R u67 Z963 67),Z2020,Z3913,(R u67 Z963 67)⟩,⟨Z1213,Z2259,Z4115,Z1213⟩⟩,⟨⟨Z185,Z1490,Z2700,Z185⟩,⟨Z705,(R u98 Z1827 98),(R (R (R u62 Z3200 62) u64 64) u190 190),Z705⟩,⟨(R Z1046 u17 17),Z2096,Z3945,(R Z1046 u17 17)⟩,⟨Z1265,(R (R Z2328 u111 111) u125 125),(R (R Z4154 u56 56) u120 120),Z1265⟩⟩,⟨⟨Z395,Z1534,(R u63 Z2820 63),Z395⟩,⟨(R u15 Z783 15),(R (R Z1903 u69 69) u97 97),Z3489,(R u15 Z783 15)⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),Z4039,(R u82 Z1108 82)⟩,⟨(R u82 Z1331 82),Z2368,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u15 Z531 15),Z1623,Z2965,(R u15 Z531 15)⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3765,(R u82 Z906 82)⟩,⟨(R Z1155 u151 151),Z2228,Z4063,(R Z1155 u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2435,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1432,Z2624,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u15 Z632 15),(R u67 Z1779 67),(R u63 (R u62 Z3127 62) 63),(R u15 Z632 15)⟩,⟨(R u82 Z998 82),Z2044,Z3918,(R u82 Z998 82)⟩,⟨Z1225,Z2269,Z4124,Z1225⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1499 u95 95) u125 125),Z2745,(R (R Z296 u66 66) u69 69)⟩,⟨Z716,(R u98 Z1839 98),(R u63 Z3240 63),Z716⟩,⟨Z1058,(R (R Z2115 u73 73) u97 97),Z3952,Z1058⟩,⟨(R (R Z1285 u73 73) u81 81),(R u62 Z2337 62),Z4160,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z401,(R Z1552 u126 126),(R u63 Z2826 63),Z401⟩,⟨(R u15 Z787 15),(R u34 Z1917 34),Z3496,(R u15 Z787 15)⟩,⟨(R u82 Z1115 82),(R (R Z2193 u59 59) u171 171),Z4045,(R u82 Z1115 82)⟩,⟨(R (R Z1364 u59 59) u155 155),(R Z2379 u126 126),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u67 Z558 67),(R (R Z1631 u64 64) u160 160),Z2995,(R u67 Z558 67)⟩,⟨Z917,Z1964,Z3849,Z917⟩,⟨(R Z1176 u95 95),Z2235,Z4070,(R Z1176 u95 95)⟩,⟨Z1399,(R (R Z2460 u64 64) u176 176),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1447,(R (R Z2645 u119 119) u123 123),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1789,(R u63 Z3137 63),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1009 82),(R Z2058 u120 120),Z3928,(R u82 Z1009 82)⟩,⟨(R Z1233 u120 120),(R Z2297 u173 173),Z4130,(R Z1233 u120 120)⟩⟩,⟨⟨Z310,(R u62 Z1510 62),(R (R Z2752 u119 119) u125 125),Z310⟩,⟨Z721,Z1866,(R u128 (R u127 Z3296 127) 128),Z721⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2145 98),Z3959,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1306 18),(R u62 Z2343 62),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z497,(R u63 (R u15 Z1563 15) 63),(R (R Z2934 u59 59) u185 185),Z497⟩,⟨Z816,(R u98 Z1936 98),Z3559,Z816⟩,⟨Z1126,Z2200,Z4053,Z1126⟩,⟨Z1370,(R u63 Z2390 63),Z1370,Z1370⟩⟩,⟨⟨Z606,(R u128 Z1651 128),(R (R (R Z3093 u59 59) u64 64) u188 188),Z606⟩,⟨(R u67 Z949 67),(R (R Z2005 u111 111) u119 119),Z3895,(R u67 Z949 67)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2250,Z4077,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1404,(R u128 Z2478 128),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R Z1471 u157 157),Z2682,(R u67 Z173 67)⟩,⟨(R Z695 u142 142),(R u34 Z1800 34),(R u62 Z3183 62),(R Z695 u142 142)⟩,⟨Z1021,Z2076,Z3934,Z1021⟩,⟨Z1247,Z2320,(R (R Z4137 u56 56) u120 120),Z1247⟩⟩,⟨⟨Z336,Z1527,(R (R (R Z2800 u114 114) u120 120) u126 126),Z336⟩,⟨(R u15 Z779 15),Z1886,Z3324,(R u15 Z779 15)⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),(R (R Z4030 u56 56) u120 120),(R u18 Z1089 18)⟩,⟨(R u82 Z1323 82),Z2357,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z512,(R u63 (R u15 Z1572 15) 63),(R (R Z2959 u123 123) u125 125),Z512⟩,⟨Z821,(R u98 Z1943 98),Z3641,Z821⟩,⟨Z1142,(R (R Z2221 u111 111) u123 123),Z4059,Z1142⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u15 Z2398 15) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z613,(R u98 Z1735 98),Z3113,Z613⟩,⟨(R u67 Z953 67),(R (R Z2010 u111 111) u119 119),Z3906,(R u67 Z953 67)⟩,⟨Z1190,Z2255,Z4108,Z1190⟩,⟨Z1423,Z2499,Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1428,(R (R (R Z2539 u81 81) u97 97) u114 114),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u15 Z621 15),Z1751,(R Z3121 u123 123),(R u15 Z621 15)⟩,⟨(R u18 Z972 18),Z2039,(R (R Z3914 u56 56) u120 120),(R u18 Z972 18)⟩,⟨Z1214,Z2262,Z4119,Z1214⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1495 u95 95) u125 125),Z2703,(R u1 Z211 1)⟩,⟨Z707,(R u98 Z1828 98),(R (R (R u62 Z3201 62) u64 64) u190 190),Z707⟩,⟨(R Z1048 u17 17),Z2102,Z3946,(R Z1048 u17 17)⟩,⟨Z1268,Z2329,Z4156,Z1268⟩⟩,⟨⟨Z398,Z1538,(R u63 Z2821 63),Z398⟩,⟨(R u15 Z784 15),(R (R Z1904 u69 69) u97 97),Z3491,(R u15 Z784 15)⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z4040,(R u82 Z1109 82)⟩,⟨(R u82 Z1334 82),Z2370,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u67 Z546 67),(R (R Z1628 u64 64) u160 160),(R u62 Z2966 62),(R u67 Z546 67)⟩,⟨(R u82 Z907 82),Z1955,Z3813,(R u82 Z907 82)⟩,⟨Z1156,Z2229,Z4067,Z1156⟩,⟨Z1394,(R (R Z2456 u64 64) u176 176),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1437,(R (R Z2641 u119 119) u123 123),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u15 Z633 15),Z1780,(R u63 (R u62 Z3128 62) 63),(R u15 Z633 15)⟩,⟨(R u82 Z1000 82),Z2046,Z3923,(R u82 Z1000 82)⟩,⟨(R Z1230 u120 120),Z2270,Z4127,(R Z1230 u120 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1500,(R (R Z2747 u119 119) u125 125),(R (R Z298 u66 66) u69 69)⟩,⟨Z718,(R u98 Z1841 98),(R u63 Z3244 63),Z718⟩,⟨Z1064,(R (R Z2116 u73 73) u97 97),Z3955,Z1064⟩,⟨(R (R Z1286 u73 73) u81 81),(R u62 Z2339 62),(R (R Z4162 u56 56) u120 120),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z403,(R u63 Z1557 63),Z2912,Z403⟩,⟨Z793,(R u34 Z1918 34),Z3505,Z793⟩,⟨(R u82 Z1119 82),(R (R Z2195 u59 59) u171 171),(R (R Z4046 u56 56) u120 120),(R u82 Z1119 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R Z2380 u126 126),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z561 u73 73) u79 79),(R u128 Z1645 128),Z3001,(R (R Z561 u73 73) u79 79)⟩,⟨Z935,(R Z1982 u167 167),Z3854,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2236,Z4073,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1400,(R u128 Z2473 128),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1465,(R (R Z2646 u119 119) u123 123),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u67 Z1790 67),(R u63 Z3138 63),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1010 82),(R Z2063 u120 120),Z3929,(R u82 Z1010 82)⟩,⟨(R Z1234 u120 120),(R Z2299 u173 173),Z4131,(R Z1234 u120 120)⟩⟩,⟨⟨(R u15 Z320 15),(R u62 Z1513 62),Z2753,(R u15 Z320 15)⟩,⟨Z723,(R Z1875 u33 33),(R u128 (R u127 Z3297 127) 128),Z723⟩,⟨Z1076,(R u98 Z2148 98),Z4017,Z1076⟩,⟨(R u82 Z1316 82),Z2344,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z498,(R u63 Z1566 63),(R (R Z2935 u59 59) u185 185),Z498⟩,⟨Z817,(R u98 Z1937 98),Z3613,Z817⟩,⟨Z1129,Z2211,Z4054,Z1129⟩,⟨Z1375,(R u63 (R u15 Z2392 15) 63),Z1375,Z1375⟩⟩,⟨⟨Z607,(R u128 Z1652 128),(R (R (R Z3094 u59 59) u64 64) u188 188),Z607⟩,⟨Z950,(R Z2006 u111 111),Z3896,Z950⟩,⟨Z1182,Z2252,Z4103,Z1182⟩,⟨Z1406,(R u128 Z2481 128),Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R Z1473 u157 157),(R (R Z2694 u114 114) u120 120),(R u67 Z174 67)⟩,⟨Z700,(R u34 Z1801 34),(R u62 Z3187 62),Z700⟩,⟨Z1023,(R Z2089 u33 33),Z3935,Z1023⟩,⟨Z1248,(R (R Z2323 u111 111) u125 125),Z4138,Z1248⟩⟩,⟨⟨(R u67 Z345 67),Z1528,(R (R (R Z2801 u114 114) u120 120) u126 126),(R u67 Z345 67)⟩,⟨(R u15 Z780 15),Z1892,Z3327,(R u15 Z780 15)⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z4034,(R u18 Z1094 18)⟩,⟨(R u82 Z1325 82),Z2359,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u15 Z518 15),(R u63 (R u15 Z1573 15) 63),(R (R Z2960 u123 123) u125 125),(R u15 Z518 15)⟩,⟨(R Z828 u79 79),(R u98 Z1944 98),Z3661,(R Z828 u79 79)⟩,⟨(R Z1151 u151 151),(R (R Z2222 u111 111) u123 123),Z4060,(R Z1151 u151 151)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2399 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z615,(R u98 Z1736 98),(R u128 Z3114 128),Z615⟩,⟨(R u67 Z960 67),Z2011,Z3908,(R u67 Z960 67)⟩,⟨(R Z1205 u56 56),Z2256,Z4109,(R Z1205 u56 56)⟩,⟨Z1424,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1424,Z1424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
