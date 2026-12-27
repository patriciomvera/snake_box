import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (lf 87971601793174) (lf 9298023808194401697948) (lf 123709823778976)) (node (node (lf 86321394720907) (lf 123155772080156) (lf 86321394720907) (lf 86321394720907)) (lf 1417385) (lf 1663051) (lf 16443662547)) (node (node (lf 10182981059645284720658) (lf 16912859260) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 96218677297294) (lf 120410953375891) (lf 3293443)) (node (node (lf 32437539397643) (lf 138552827412566) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023605) (lf 51133398278171) (lf 3408193))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 2617368583) (lf 2617368583)) (lf 35736342732825) (lf 12953518240) (lf 2007269)) (node (node (lf 96216999387275) (lf 119857371365406) (lf 96216999387275) (lf 96216999387275)) (lf 8486322021408760414342) (lf 6241755149) (lf 139104664576213)) (node (node (lf 47830836371475) (lf 12482797626) (lf 47830836371475) (lf 47830836371475)) (lf 102816619602099) (lf 14295916693) (lf 3375385)) (node (node (lf 120409073885339) (lf 1884261) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 53332555817045) (lf 3162451))) (node (node (node (lf 40133852274697) (lf 138548129792016) (lf 40133852274697) (lf 40133852274697)) (lf 106113677910161) (lf 1745097) (lf 9150634525732254580904)) (node (node (lf 114909770817679) (lf 1597475) (lf 114909770817679) (lf 114909770817679)) (lf 102816082665643) (lf 581647) (lf 1892535)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (lf 12416622771) (lf 972895731106496662) (lf 3309861)) (node (node (lf 85837127663781805736280084) (lf 16913350780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 123709890977997) (lf 3375457))) (node (node (node (lf 2885902347) (lf 15436283928) (lf 2885902347) (lf 2885902347)) (lf 1335331) (lf 5973352521) (lf 16980484301)) (node (node (lf 5570453523) (lf 16912449571) (lf 5570453523) (lf 5570453523)) (lf 3020251149) (lf 15101206673) (lf 1711436585662906428)) (node (node (lf 119309428007063) (lf 1916995) (lf 119309428007063) (lf 119309428007063)) (lf 101717107957927) (lf 136903762043093) (lf 3424567)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 8265136760400524181660) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 1318945) (lf 1581121) (lf 1594329250314862626)) (node (node (lf 112710479126669) (lf 133051376877596) (lf 112710479126669) (lf 112710479126669)) (lf 1876141) (lf 120410282221707) (lf 1099011914909499570)) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605713) (lf 8929206032956583854226) (lf 3449251)) (node (node (lf 50029859659787) (lf 15436824666) (lf 50029859659787) (lf 50029859659787)) (lf 94300641436780481642561560) (lf 1558296054712582170) (lf 3522881))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (lf 53330676293661) (lf 680003) (lf 15638257831)) (node (node (lf 96217938911371) (lf 15704768542) (lf 96217938911371) (lf 96217938911371)) (lf 7046766631) (lf 15906480331) (lf 9298276040563618513108)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 16443482325) (lf 3391773)) (node (node (lf 120407194820747) (lf 16241279077) (lf 120407194820747) (lf 120407194820747)) (lf 1414163272303001642) (lf 68725718605909) (lf 3408215))) (node (node (node (lf 92919001391241) (lf 10939990040) (lf 92919001391241) (lf 92919001391241)) (lf 106113677893785) (lf 1026937276964864194) (lf 129758144512202)) (node (node (lf 936836693155233932) (lf 14630469667) (lf 936836693155233932) (lf 936836693155233932)) (lf 129205167038635) (lf 5436448785) (lf 66528305946681)) (node (node (lf 6715326495144419672198) (lf 133053792796736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685090997) (lf 53332287348809) (lf 3309863)) (node (lf 121506840682651) (lf 68723839311931) (lf 121510733455517) (lf 3514795))) (node (node (node (lf 10403029131) (lf 138548666662936) (lf 10403029131) (lf 10403029131)) (lf 811043) (lf 7047028745) (lf 1933544)) (node (node (lf 14161191059) (lf 12886327360) (lf 14161191059) (lf 14161191059)) (lf 7315267629) (lf 63228026200147) (lf 139104664395965)) (node (node (lf 7969714099905612644488) (lf 16643981379) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282290327) (lf 123709622509721) (lf 3211577)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 9298167940976408625308) (lf 3359091)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (lf 53328528793629) (lf 1441187618913452064) (lf 8929278099347788546210)) (node (node (lf 918828892453707914) (lf 10940039198) (lf 918828892453707914) (lf 918828892453707914)) (lf 1324080283297005574) (lf 1679437) (lf 66528306159669)) (node (node (lf 954862087519248530) (lf 12214640694) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 7852433491) (lf 3178765)) (node (node (lf 87421711769747) (lf 138553095848026) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719513) (lf 121510733373595) (lf 3227973))) (node (node (node (lf 10134610055) (lf 119856431841296) (lf 10134610055) (lf 10134610055)) (lf 53330676293649) (lf 1728707) (lf 1908841)) (node (node (lf 783713206178758790) (lf 1425443) (lf 783713206178758790) (lf 783713206178758790)) (lf 12416524455) (lf 15906611405) (lf 2040051)) (node (node (lf 100615582834835) (lf 15704997946) (lf 100615582834835) (lf 100615582834835)) (lf 8929061900174174208146) (lf 1761367) (lf 3408159)) (node (node (lf 6862900449933387776138) (lf 16912449637) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103916399648939) (lf 68725987057741) (lf 3293529))) (node (node (node (lf 900812294115631238) (lf 105563317338136) (lf 900812294115631238) (lf 900812294115631238)) (lf 123708011454621) (lf 5839052807) (lf 1941613)) (node (node (lf 1543675923) (lf 1884195) (lf 1543675923) (lf 1543675923)) (lf 129205167022219) (lf 53331750395921) (lf 1693419987324829752)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 16443220149) (lf 66526426882073) (lf 3211569)) (node (lf 103914386186381) (lf 68723570860077) (lf 139103322218709) (lf 3309923))) (node (node (node (lf 11476885643) (lf 11678220316) (lf 11476885643) (lf 11476885643)) (lf 1859747) (lf 13490512009) (lf 15839592656)) (node (node (lf 12013756563) (lf 14631157850) (lf 12013756563) (lf 12013756563)) (lf 11611234445) (lf 102157552558725185994768402) (lf 139104597278908)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 123709622493337) (lf 3359035)) (node (lf 1288047087694594070) (lf 139101174472885) (lf 1585320401323032608) (lf 3539315)))) (node (node (node (node (lf 1105927) (lf 83572547584016) (lf 1105927) (lf 1105927)) (lf 35736342749201) (lf 106115490054304) (lf 958565)) (node (node (lf 2080514063) (lf 105563719991326) (lf 2080514063) (lf 2080514063)) (lf 100617059360903) (lf 6241787981) (lf 68727597867061)) (node (node (lf 47830836387863) (lf 133053121708086) (lf 47830836387863) (lf 47830836387863)) (lf 63225878470707) (lf 7852433429) (lf 3195157)) (node (node (lf 102814874558611) (lf 15705309280) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 120960977551514) (lf 3457353))) (node (node (node (lf 13356032135) (lf 15436218384) (lf 13356032135) (lf 13356032135)) (lf 123705863954589) (lf 1646787) (lf 15638257865)) (node (node (lf 82209907429036952849055752) (lf 12482723875) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15637881001) (lf 5436399631) (lf 1990887)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 4094107701) (lf 1540279456911376406) (lf 3522847)) (node (node (lf 1286173) (lf 16644882552) (lf 1286173) (lf 1286173)) (lf 103366643826858) (lf 68725718491165) (lf 3490139))) (node (node (node (lf 2885787659) (lf 119856968712216) (lf 2885787659) (lf 2885787659)) (lf 123708011454609) (lf 963880284776317062) (lf 15906726093)) (node (node (lf 3422740499) (lf 16241279011) (lf 3422740499) (lf 3422740499)) (lf 8633913991695749628042) (lf 14027432081) (lf 2072701)) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (lf 1396146674501828646) (lf 66526963769369) (lf 3309875)) (node (lf 103914386137229) (lf 68723839311901) (lf 139103322218653) (lf 3228009))) (node (node (node (lf 24740957921293) (lf 10469531676) (lf 24740957921293) (lf 24740957921293)) (lf 10773348927599370633250) (lf 15638143177) (lf 1666395641519816754)) (node (node (lf 1220629) (lf 1884334) (lf 1220629) (lf 1220629)) (lf 15906218125) (lf 118211795902611) (lf 3187075)) (node (node (lf 32437673631771) (lf 15436791894) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023607) (lf 136903761928345) (lf 3506491)) (node (lf 88521357615247) (lf 139100905971869) (lf 123709890896033) (lf 3375481))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506553) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 87971601793166) (lf 9298023808194401632412) (lf 123709555343520)) (node (node (lf 95118293049483) (lf 15369207836) (lf 95118293049483) (lf 95118293049483)) (lf 1482921) (lf 6107537483) (lf 16309313747)) (node (node (lf 10182981059645553156114) (lf 102266795671606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11745443982) (lf 133605361344659) (lf 3326211)) (node (node (lf 50031738724379) (lf 123159932829786) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023593) (lf 51133398212635) (lf 3440961))) (node (node (node (lf 4764852231) (lf 11678122000) (lf 4764852231) (lf 4764852231)) (lf 53328528777241) (lf 1597507) (lf 15638257891)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 1384489) (lf 7315496973) (lf 139104664576181)) (node (node (lf 47832446984211) (lf 13087752250) (lf 47832446984211) (lf 47832446984211)) (lf 102816485367955) (lf 14832836821) (lf 3424537)) (node (node (lf 102815008776339) (lf 1884389) (lf 102815008776339) (lf 102815008776339)) (lf 9150449853405433594024) (lf 53332555817037) (lf 3277139))) (node (node (node (lf 84122371432583) (lf 85772107743256) (lf 84122371432583) (lf 84122371432583)) (lf 123705863954577) (lf 1876169) (lf 130307900334283)) (node (node (lf 114908697043081) (lf 1597603) (lf 114908697043081) (lf 114908697043081)) (lf 96218878664843) (lf 1504246260973486094) (lf 1761463)) (node (node (lf 100615985488007) (lf 15369502784) (lf 100615985488007) (lf 100615985488007)) (lf 12685058227) (lf 1777753) (lf 3326245)) (node (node (lf 85837127663781805736280076) (lf 136355683172466) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026805) (lf 139103322218715) (lf 3408225))) (node (node (node (lf 5033385995) (lf 15704719384) (lf 5033385995) (lf 5033385995)) (lf 319523) (lf 7047094345) (lf 16980484269)) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (lf 7315234859) (lf 1008921229187940496) (lf 1711436585126035516)) (node (node (lf 101715094446217) (lf 1917123) (lf 101715094446217) (lf 101715094446217)) (lf 12416639155) (lf 119311441764505) (lf 3506487)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 9298167940976811344028) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (lf 18144022470681) (lf 35738222010417) (lf 133606435250403)) (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (lf 1876149) (lf 129207314768011) (lf 2007157)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 35737416572945) (lf 1744981) (lf 3514795)) (node (node (lf 50031738740763) (lf 15705260122) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719541) (lf 1558295504352788506) (lf 3547567))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (lf 35736342700049) (lf 811075) (lf 15504007335)) (node (node (lf 96217938911367) (lf 133051511095326) (lf 96217938911367) (lf 96217938911367)) (lf 3825606697) (lf 14832771277) (lf 9298276040563618513076)) (node (node (lf 47832446984199) (lf 12483076154) (lf 47832446984199) (lf 47832446984199)) (lf 133603213598867) (lf 14832803989) (lf 3490077)) (node (node (lf 120409073901723) (lf 16242221170) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272303001626) (lf 68725718605901) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 11678187544) (lf 110511187435657) (lf 110511187435657)) (lf 123705863938201) (lf 1630279) (lf 129758144512170)) (node (node (lf 936836693155233928) (lf 14631067738) (lf 936836693155233928) (lf 936836693155233928)) (lf 102816082649227) (lf 6510223433) (lf 1693419988130267224)) (node (node (lf 7895918115861830975622) (lf 136352327729216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622741) (lf 66526963769431) (lf 3244331)) (node (lf 86322065875085) (lf 33539064504349) (lf 139103053766861) (lf 3539297))) (node (node (node (lf 10403045515) (lf 86871887822876) (lf 10403045515) (lf 10403045515)) (lf 1368227) (lf 99135754527527676485877768) (lf 15839592656)) (node (node (lf 10403111059) (lf 1425475) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 63228026216531) (lf 139104127525053)) (node (node (lf 7969822190145161576596) (lf 16644595832) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828762948696850582) (lf 136903762043081) (lf 3277113)) (node (lf 1302559) (lf 139100906021037) (lf 1843297) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 18144022437905) (lf 1441187618913386528) (lf 827491)) (node (node (lf 1171471) (lf 11678236702) (lf 1171471) (lf 1171471)) (lf 100617059377319) (lf 5436448843) (lf 68727329415253)) (node (node (lf 1237015) (lf 15369420854) (lf 1237015) (lf 1237015)) (lf 32439284441139) (lf 6241853525) (lf 3326221)) (node (node (lf 87421711769739) (lf 15033213024) (lf 87421711769739) (lf 87421711769739)) (lf 136902151184567) (lf 120960977617098) (lf 3260741))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 88521357631641) (lf 1859779) (lf 66527500509225)) (node (node (lf 1187857) (lf 1425571) (lf 1187857) (lf 1187857)) (lf 11342766217) (lf 15906480269) (lf 2040039)) (node (node (lf 118207768879251) (lf 133053390143546) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 48934106587159) (lf 3440927)) (node (node (lf 8043492070650799079562) (lf 16913309820) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 103916399583387) (lf 53332555702301) (lf 3359067))) (node (node (node (lf 900812294652502150) (lf 10201096216) (lf 900812294652502150) (lf 900812294652502150)) (lf 106113677861009) (lf 127008023060679) (lf 68726792233005)) (node (node (lf 1812111379) (lf 1884323) (lf 1812111379) (lf 1812111379)) (lf 6862972516324592599178) (lf 53331750363153) (lf 16712016089)) (node (node (lf 48932092911641) (lf 14630469699) (lf 48932092911641) (lf 48932092911641)) (lf 9002857885867424759956) (lf 66526963769429) (lf 3244337)) (node (lf 121506572230797) (lf 68723570860061) (lf 123709890928797) (lf 3342691))) (node (node (node (lf 13624369291) (lf 100066027552796) (lf 13624369291) (lf 13624369291)) (lf 368675) (lf 14564335817) (lf 1990771)) (node (node (lf 14161240211) (lf 15033811040) (lf 14161240211) (lf 14161240211)) (lf 15906218155) (lf 102158438002440724053245970) (lf 139104060407996)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 136903762026649) (lf 3391803)) (node (lf 1288047087694594062) (lf 106115557073053) (lf 1585320401054597152) (lf 3309941)))) (node (node (node (node (lf 1006706695) (lf 85771570872336) (lf 1006706695) (lf 1006706695)) (lf 53328528793617) (lf 12953551032) (lf 1876195)) (node (node (lf 2080497675) (lf 10603749406) (lf 2080497675) (lf 2080497675)) (lf 127005875364007) (lf 7315529805) (lf 112434528969722038816768052)) (node (node (lf 30238247673863) (lf 136351656640566) (lf 30238247673863) (lf 30238247673863)) (lf 63225610002451) (lf 14564368595) (lf 3277077)) (node (node (lf 120407060603027) (lf 133055940280416) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 990912328639266970) (lf 3359055))) (node (node (node (lf 1122313) (lf 15704653840) (lf 1122313) (lf 1122313)) (lf 88521357598865) (lf 1679555) (lf 15638257833)) (node (node (lf 79724190736521) (lf 12483584058) (lf 79724190736521) (lf 79724190736521)) (lf 15637749897) (lf 663567) (lf 1990871)) (node (node (lf 118207768879239) (lf 13087801408) (lf 118207768879239) (lf 118207768879239)) (lf 3825639445) (lf 1540278906820018198) (lf 3178789)) (node (node (lf 33537319477275) (lf 16913318012) (lf 33537319477275) (lf 33537319477275)) (lf 103366643826842) (lf 105180088500219139439820828) (lf 3539291))) (node (node (node (lf 1812062219) (lf 123155503644696) (lf 1812062219) (lf 1812062219)) (lf 7084274890716363292816) (lf 1035937878814244998) (lf 15906726061)) (node (node (lf 5570224147) (lf 16241680498) (lf 5570224147) (lf 5570224147)) (lf 1417261) (lf 15101206729) (lf 68727329235005)) (node (node (lf 101715094462613) (lf 1876163) (lf 101715094462613) (lf 101715094462613)) (lf 1396146674501828630) (lf 66526426767385) (lf 3391797)) (node (lf 121506572181645) (lf 68723570745373) (lf 139103053717661) (lf 3309929))) (node (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 1384611) (lf 14564270217) (lf 1666395641519685682)) (node (node (lf 15944596496403) (lf 1917102) (lf 15944596496403) (lf 15944596496403)) (lf 1062952877763674252) (lf 133605361361107) (lf 3195139)) (node (node (lf 50029859676187) (lf 15705227350) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136297) (lf 9150593986187843240136) (lf 3522875)) (node (lf 88521357582479) (lf 139100905906333) (lf 123709622460577) (lf 3408249))))) (node (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (lf 87971601760398) (lf 9298010295745849426076) (lf 1013430876934635680)) (node (node (lf 112710479093899) (lf 15436316700) (lf 112710479093899) (lf 112710479093899)) (lf 1876137) (lf 6107521035) (lf 16309313715)) (node (node (lf 86321931657363) (lf 105565330604086) (lf 86321931657363) (lf 86321931657363)) (lf 11745411214) (lf 8043744303020015894674) (lf 3350935)) (node (node (lf 32437673615379) (lf 14630559834) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023577) (lf 1558296054712647754) (lf 3473729))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (lf 35736342732817) (lf 581699) (lf 128108608643239)) (node (node (lf 96216999387271) (lf 15369224222) (lf 96216999387271) (lf 96216999387271)) (lf 3288670247) (lf 14027432139) (lf 139104933028053)) (node (node (lf 30238650327047) (lf 117660227125306) (lf 30238650327047) (lf 30238650327047)) (lf 133603213615283) (lf 16443449557) (lf 3490073)) (node (node (lf 120407194820755) (lf 1917029) (lf 120407194820755) (lf 120407194820755)) (lf 9150418326558640242840) (lf 68725987057755) (lf 3342675))) (node (node (node (lf 92919001325703) (lf 86871619387416) (lf 92919001325703) (lf 92919001325703)) (lf 123708011454623) (lf 1745101) (lf 130307900334251)) (node (node (lf 720655664502898824) (lf 14362001443) (lf 720655664502898824) (lf 720655664502898824)) (lf 129204361732267) (lf 1712209) (lf 1117025763931635894)) (node (node (lf 118208171532423) (lf 15436611648) (lf 118208171532423) (lf 118208171532423)) (lf 12148170901) (lf 53332287348821) (lf 3162407)) (node (node (lf 85837127663781805736230924) (lf 138554706460786) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026797) (lf 123709890977949) (lf 3440993))) (node (node (node (lf 5033517067) (lf 133051108442136) (lf 5033517067) (lf 5033517067)) (lf 352291) (lf 5436416009) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 12215238710) (lf 10403094675) (lf 10403094675)) (lf 4094042157) (lf 1728595) (lf 139104664527069)) (node (node (lf 119309428007061) (lf 16241279043) (lf 119309428007061) (lf 119309428007061)) (lf 100617327796375) (lf 123709622509769) (lf 3522871)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 9298167940976811278492) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (lf 18144022470673) (lf 35738222010401) (lf 8634112179769926238370)) (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 1026919682631073954) (lf 981896882577490058) (lf 68727597867123)) (node (node (lf 117108525703317) (lf 119858981978166) (lf 117108525703317) (lf 117108525703317)) (lf 1369129474381414440) (lf 5973385299) (lf 3547567)) (node (node (lf 50031738707987) (lf 133055537627226) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 121510733439179) (lf 3178821))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (lf 53328528744465) (lf 1630403) (lf 15503777959)) (node (node (lf 711647915559436422) (lf 136350046027806) (lf 711647915559436422) (lf 711647915559436422)) (lf 7046832169) (lf 15906513101) (lf 9150688575524852891828)) (node (node (lf 84023517546404981246148614) (lf 15369453626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8929061901273753084066) (lf 16443416725) (lf 3522845)) (node (node (lf 120409073868947) (lf 16643981413) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272302936090) (lf 68725718605853) (lf 3490135))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 106113677893777) (lf 5839069255) (lf 129758144315562)) (node (node (lf 936836693155217544) (lf 15033172003) (lf 936836693155217544) (lf 936836693155217544)) (lf 129205167055019) (lf 5436416017) (lf 1693419988130267192)) (node (node (lf 7896026202252887867526) (lf 138551351017536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16443187381) (lf 53332287348761) (lf 3309867)) (node (lf 103914386186389) (lf 68723570860085) (lf 121510733389981) (lf 3162467))) (node (node (node (lf 11476787339) (lf 10469269532) (lf 11476787339) (lf 11476787339)) (lf 1400995) (lf 14027399367) (lf 1933520)) (node (node (lf 12013723795) (lf 1597614) (lf 12013723795) (lf 12013723795)) (lf 7315234829) (lf 63227757748243) (lf 139104597410012)) (node (node (lf 7969822186296669536392) (lf 16912449603) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 119311441666201) (lf 3309881)) (node (lf 18144022421519) (lf 139100906021021) (lf 1585320401323098192) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 35736342749209) (lf 1441187618644951072) (lf 860261)) (node (node (lf 17043571204103) (lf 100066161770526) (lf 17043571204103) (lf 17043571204103)) (lf 96218610196615) (lf 7315497035) (lf 68727329415221)) (node (node (lf 47830433718291) (lf 15436529718) (lf 47830433718291) (lf 47830433718291)) (lf 63225610018867) (lf 7852466261) (lf 3457297)) (node (node (lf 102815008792731) (lf 15369764960) (lf 102815008792731) (lf 102815008792731)) (lf 101717107875993) (lf 990912328639266970) (lf 3293509))) (node (node (node (lf 13355835527) (lf 9664503824) (lf 13355835527) (lf 13355835527)) (lf 88521357631633) (lf 630857) (lf 1621353596925313064)) (node (node (lf 82209907429036952849072140) (lf 12214255651) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15637749927) (lf 663627) (lf 2040023)) (node (node (lf 87421443301511) (lf 136351925076026) (lf 87421443301511) (lf 87421443301511)) (lf 3825639475) (lf 1540279456911474758) (lf 3473695)) (node (node (lf 8043618171440365453450) (lf 1917158) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 102816351084699) (lf 68725987057693) (lf 3391835))) (node (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (lf 123705863905425) (lf 118210990497927) (lf 1639370194458083372)) (node (node (lf 3422724115) (lf 1916963) (lf 3422724115) (lf 3422724115)) (lf 8633859947400709554314) (lf 15101206733) (lf 136905641238745)) (node (node (lf 84628054252200188107210772) (lf 14631329882) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 66526963769417) (lf 3162419)) (node (lf 121508719730843) (lf 68723839311925) (lf 139103322218701) (lf 3178857))) (node (node (node (lf 13624500363) (lf 102265050841116) (lf 13624500363) (lf 13624500363)) (lf 368681) (lf 15638077641) (lf 64329148424243)) (node (node (lf 14161436819) (lf 1425509) (lf 14161436819) (lf 14161436819)) (lf 12684992653) (lf 102158438020455122562727954) (lf 1139544861982818492)) (node (node (lf 17044376608787) (lf 14362124374) (lf 17044376608787) (lf 17044376608787)) (lf 35737953558569) (lf 136904298930377) (lf 3440955)) (node (lf 1288047087694561294) (lf 139101174472877) (lf 12986944727638820388896) (lf 3342709)))) (node (node (node (node (lf 2617319431) (lf 86871082516496) (lf 2617319431) (lf 2617319431)) (lf 53330676293663) (lf 106115490054304) (lf 1908965)) (node (node (lf 2080497671) (lf 13087522846) (lf 2080497671) (lf 2080497671)) (lf 127005338427527) (lf 5436448781) (lf 112434676557187076642734132)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 92487031301390908245950482) (lf 14832804051) (lf 3326229)) (node (node (lf 102814874558603) (lf 136354475212896) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184553) (lf 120410617757850) (lf 3440975))) (node (node (node (lf 13745036271623) (lf 133050571571216) (lf 13745036271623) (lf 13745036271623)) (lf 106113677910169) (lf 1745091) (lf 16712016041)) (node (node (lf 114908697059469) (lf 12885426211) (lf 114908697059469) (lf 114908697059469)) (lf 1400875) (lf 614471) (lf 1990839)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 7852204085) (lf 14564384979) (lf 3195173)) (node (node (lf 51129505521691) (lf 16242262130) (lf 51129505521691) (lf 51129505521691)) (lf 103366643761306) (lf 105181121517887267174711324) (lf 3244381))) (node (node (node (lf 2885804043) (lf 10201374744) (lf 2885804043) (lf 2885804043)) (lf 8264866511433774596240) (lf 1646665) (lf 139104127639757)) (node (node (lf 3422773267) (lf 16643981347) (lf 3422773267) (lf 3422773267)) (lf 3288703019) (lf 123709085524113) (lf 1711436585663037532)) (node (node (lf 119307280507029) (lf 1884227) (lf 119307280507029) (lf 119307280507029)) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 121508719730837) (lf 106115557187765) (lf 139103053652125) (lf 3342697))) (node (node (node (lf 9887797121270329483274) (lf 117658213859356) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417379) (lf 15638012041) (lf 1666395090623021106)) (node (node (lf 29139004497941) (lf 16241770610) (lf 29139004497941) (lf 29139004497941)) (lf 96218744414351) (lf 120410819158163) (lf 3227907)) (node (node (lf 32437539397651) (lf 133055269191766) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136281) (lf 9150562459341049888920) (lf 3350935)) (node (lf 720663361889681550) (lf 7084401006900703232156) (lf 123709823844560) (lf 3424633))))) (node (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 87421510402190) (lf 9298023808193998979228) (lf 1859683)) (node (node (lf 95118293082253) (lf 15704752156) (lf 95118293082253) (lf 95118293082253)) (lf 1482925) (lf 129207314784459) (lf 133605898215603)) (node (node (lf 99516071190675) (lf 12214362166) (lf 99516071190675) (lf 99516071190675)) (lf 96218677297294) (lf 8929188018558074372242) (lf 3416479)) (node (node (lf 32437673615371) (lf 15369715802) (lf 32437673615371) (lf 32437673615371)) (lf 66524279021593) (lf 1558296054712647706) (lf 3506497))) (node (node (node (lf 4765048839) (lf 102264245534736) (lf 4765048839) (lf 4765048839)) (lf 53328528777233) (lf 614467) (lf 15638257863)) (node (node (lf 96217938927759) (lf 15436333086) (lf 96217938927759) (lf 96217938927759)) (lf 3825541159) (lf 14832738507) (lf 139104664330421)) (node (node (lf 47830836371463) (lf 119859250413626) (lf 47830836371463) (lf 47830836371463)) (lf 102816619585683) (lf 14564368533) (lf 3522841)) (node (node (lf 102815008776331) (lf 1917157) (lf 102815008776331) (lf 102815008776331)) (lf 1531963) (lf 53332555816989) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 10200834072) (lf 110511187370119) (lf 110511187370119)) (lf 88521223381137) (lf 1876181) (lf 130307900137643)) (node (node (lf 7674566190327676371080) (lf 14362632278) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102815948431499) (lf 6510223437) (lf 2039929)) (node (node (lf 118209782210711) (lf 15705047104) (lf 118209782210711) (lf 118209782210711)) (lf 16443154611) (lf 66526426882133) (lf 3211559)) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026781) (lf 139103053766869) (lf 3490145))) (node (node (node (lf 9597722763) (lf 136349643374616) (lf 9597722763) (lf 9597722763)) (lf 417827) (lf 7047159881) (lf 15839592656)) (node (node (lf 12013707411) (lf 12483674170) (lf 12013707411) (lf 12013707411)) (lf 3288702989) (lf 63227757764691) (lf 139104664527037)) (node (node (lf 6789122479188201341064) (lf 16241942642) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388647) (lf 136904298930391) (lf 3178809)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 9298154428528259072156) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (lf 35736342749213) (lf 1441187618913452080) (lf 8929260084949279064226)) (node (node (lf 918828891648401546) (lf 10603487262) (lf 918828891648401546) (lf 918828891648401546)) (lf 1368103) (lf 1053954476615417994) (lf 66528306159701)) (node (node (lf 954862087250813074) (lf 123157516910646) (lf 954862087250813074) (lf 954862087250813074)) (lf 1369121227708629008) (lf 6241820755) (lf 3383707)) (node (node (lf 50031738707979) (lf 136354072559706) (lf 50031738707979) (lf 50031738707979)) (lf 106115288719529) (lf 121510733439131) (lf 3195205))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 53330676293657) (lf 1663171) (lf 1044962122311188646)) (node (node (lf 783705509597364358) (lf 138549069316126) (lf 783705509597364358) (lf 783705509597364358)) (lf 7046897705) (lf 14027432077) (lf 9298262528114529304756)) (node (node (lf 87421443301523) (lf 15436562490) (lf 87421443301523) (lf 87421443301523)) (lf 8929043885775664726162) (lf 9003002018649834406036) (lf 3359007)) (node (node (lf 120409073868939) (lf 16644874360) (lf 120409073868939) (lf 120409073868939)) (lf 1414162721943142426) (lf 68725987057749) (lf 3539287))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 123705863938193) (lf 4899528711) (lf 129207784521898)) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (lf 129204361715851) (lf 6510223377) (lf 1693419988130136120)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058197) (lf 66526426882121) (lf 3326251)) (node (lf 121506572230805) (lf 33539064438813) (lf 139103053766813) (lf 3195235))) (node (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (lf 1466531) (lf 14564270279) (lf 1900752)) (node (node (lf 14161207443) (lf 14362722390) (lf 14161207443) (lf 14161207443)) (lf 12684992683) (lf 63228026183699) (lf 139104597409980)) (node (node (lf 7969822190145161576584) (lf 16913031292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 136904298930389) (lf 3326265)) (node (lf 17044242358287) (lf 106115557138589) (lf 1585320401323098144) (lf 3506547)))) (node (node (node (node (lf 873787397950750854) (lf 3383707) (lf 873787397950750854) (lf 873787397950750854)) (lf 53328528793625) (lf 106115557171361) (lf 893029)) (node (node (lf 1140973575) (lf 102265185058846) (lf 1140973575) (lf 1140973575)) (lf 127005338443943) (lf 5167996941) (lf 68727597867093)) (node (node (lf 30238650343447) (lf 15704965174) (lf 30238650343447) (lf 30238650343447)) (lf 63225878454323) (lf 6241820693) (lf 3178773)) (node (node (lf 120407194837147) (lf 15436873824) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 120960977617050) (lf 3342661))) (node (node (node (lf 11208417415) (lf 15369109520) (lf 11208417415) (lf 11208417415)) (lf 106113677910173) (lf 11953940565911115726914) (lf 16712016103)) (node (node (lf 82209907429036952849072136) (lf 12215148598) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12416524425) (lf 663623) (lf 2039991)) (node (node (lf 100615985504407) (lf 138550948364346) (lf 100615985504407) (lf 100615985504407)) (lf 7852171315) (lf 1540279456911474710) (lf 3490079)) (node (node (lf 8043618172539877081226) (lf 16242229362) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 846779546229620890) (lf 68725718556701) (lf 3440987))) (node (node (node (lf 1006739467) (lf 117657945423896) (lf 1006739467) (lf 1006739467)) (lf 123708011454617) (lf 127007083520135) (lf 16980484331)) (node (node (lf 1812127763) (lf 1917091) (lf 1812127763) (lf 1812127763)) (lf 8633913990596238000266) (lf 123709085556881) (lf 136905641238713)) (node (node (lf 84628054252200188107210760) (lf 15033172035) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11437233557518980268054) (lf 53332287234073) (lf 3277107)) (node (lf 121508719763613) (lf 68723839311917) (lf 123709890863261) (lf 3211625))) (node (node (node (lf 15944059559947) (lf 105563585773596) (lf 15944059559947) (lf 15944059559947)) (lf 434221) (lf 14027399305) (lf 1666395641519816786)) (node (node (lf 7748434236364146507923) (lf 1876142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 120410953392339) (lf 3162371)) (node (node (lf 17044376608779) (lf 15369683030) (lf 17044376608779) (lf 17044376608779)) (lf 35737953558553) (lf 123709622395033) (lf 3473723)) (node (lf 1288046537603203086) (lf 139101174472861) (lf 123709890961617) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 9663963152) (lf 1543626759) (lf 1543626759)) (lf 18143888220177) (lf 12953551008) (lf 1941733)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (lf 8486285992611741450374) (lf 7315628109) (lf 139104933028083)) (node (node (lf 30238650327059) (lf 105565599039546) (lf 30238650327059) (lf 30238650327059)) (lf 92487031319405306755432466) (lf 16443416787) (lf 3211543)) (node (node (lf 120407060603019) (lf 138553498501216) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184537) (lf 1810525) (lf 3457359))) (node (node (node (lf 22541666230281) (lf 136349106503696) (lf 22541666230281) (lf 22541666230281)) (lf 123705863954585) (lf 1679561) (lf 15638012073)) (node (node (lf 114908697059465) (lf 12886237248) (lf 114908697059465) (lf 114908697059465)) (lf 1342096881098178570) (lf 614415) (lf 1892567)) (node (node (lf 100615985488019) (lf 119859653066816) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025198314593337364) (lf 14564384967) (lf 3227941)) (node (node (lf 85837127537679366701088780) (lf 16644915320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 102816283967642) (lf 123709890978005) (lf 3318163))) (node (node (node (lf 5033287691) (lf 15369175064) (lf 5033287691) (lf 5033287691)) (lf 8265006124671490523280) (lf 5436416071) (lf 139104127639725)) (node (node (lf 5570256915) (lf 16644333688) (lf 5570256915) (lf 5570256915)) (lf 4094009387) (lf 14027399313) (lf 1711436585663037500)) (node (node (lf 101715094462601) (lf 1884355) (lf 101715094462601) (lf 101715094462601)) (lf 1396146124410372118) (lf 123709622509781) (lf 3408183)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 9298167940976811344076) (lf 3244397))) (node (node (node (lf 9887797121271134789642) (lf 119857237147676) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1482915) (lf 8560262142083443769480) (lf 16443662563)) (node (node (lf 46731190542357) (lf 16644423800) (lf 46731190542357) (lf 46731190542357)) (lf 11745444006) (lf 133605361377491) (lf 3260675)) (node (node (lf 50029725442067) (lf 136353804124246) (lf 50029725442067) (lf 50029725442067)) (lf 35737953542169) (lf 1794139) (lf 3375425)) (node (lf 720663361889681550) (lf 9298023808194401697964) (lf 123709823844512) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cba4e4c4730891 0x27363bf89cb902e 0x156443049cf83e2 0x274e0c581f093a3) (w 0x10543c4c70d0f11 0x26e44e8899693ab 0x1054385878693a3 0x1ffc3fe49d78e6e)) (q (w 0x11224edc78313b3 0x1ffc3e249dd8ada 0x17cc4f0c7fd13bf 0x8742f949e38d9e) (w 0x279e4e587c093cb 0x1f024f4c8170ff1 0x205c3b849eb902e 0x1d724f6c7c10ee3))) (q (q (w 0x12944e449e993d2 0x27c6385880293df 0xc1a39cc70d0e71 0xb3444b49f3859a) (w 0x10cc32449f59126 0x62c0f949f7885e 0x87410c883293f3 0x9bc195801693f7)) (q (w 0x27fe121820493fb 0x1cec3aac8070ea9 0xd62500c279063a 0xf242074a0386f2) (w 0xb60168052881f 0x196c181806f0c99 0x45c0fa4a05858a 0x1dc43bf4a07842e)))) (q (q (q (w 0xf2420883a91413 0x9141024a0b843a 0x25042e1894c941b 0x195c3334a0f927e) (w 0x180428d89ee9423 0x27be2cc85970bfe 0x10dc3de87f70f21 0x195c32445bb8b76)) (q (w 0x28564e681f49427 0xe5c1464a178826 0x286e2bb86029433 0x287638d87e50f25) (w 0x287e406880f0f85 0x802510c1390409 0x231c00b4a238272 0x4e40b44a2592a2))) (q (q (w 0x2a400b4a278ad2 0x28a64728909116e 0x22ba515c70f1015 0x1f1a516c89907ee) (w 0x28be3c387c78f92 0x1f9c3cf4a318be2 0x28ce26d86028f3f 0x1cba3b0c7090ec1)) (q (w 0x279c2f8472f9456 0x20344078780946b 0x1ece40b87b2946f 0x1c2c3bc4a398f82) (w 0x28f640787729477 0x28ec3dc4a3f8e62 0x255446580169477 0x29063d9880a9197))))) (q (q (q (q (w 0x5a521ca310825 0x5a522c8e312de 0x5a45fc93b117e 0x5a523c8cf12b2) (w 0x64c45dc9231176 0x28740804a498322 0x1c143cb4a1d886e 0x1122525c743086e)) (q (w 0x107a526c5d50ba2 0xe6c50c4a4f87ea 0x27762b189dc9433 0x6c2513c23f144d) (w 0x164a528c011002a 0x1d72529c42f0862 0x27c43674a55902e 0x295e4ed86ce93e3))) (q (q (w 0x1d8a52cca550efd 0x1cdc1ae8a5b8e16 0x187c31086ec94bb 0x29863ff87aa94bf) (w 0x299629c8a638e66 0x1fe43d3c8170f4d 0x29a63b0873294cf 0x5a535c0eb029d)) (q (w 0x1eb2536c909116e 0xde44bf49f193e2 0x1122537c93d1216 0x152c48d4a718b96) (w 0x1f02539c90f1216 0x203c4064a758f4e 0x1c2e3858736901b 0x243c4a083791339)))) (q (q (q (w 0x1da4404873c8e6f 0x238c50c476984f2 0x29de1ef83e31366 0x231e4bb88c70519) (w 0xee253cc78d086d 0x1bba53dc26d04de 0x286453ec61f0c42 0x238c1464a7b94f6)) (q (w 0xe6c53d88e39366 0x1c143a14a7f872e 0x3bc2cb470584f2 0x2a0605482028e87) (w 0x68c541c12f0401 0x2a1e1ef841a950b 0x5a544c3e30775 0x240c48488b7150a))) (q (q (w 0x2a2e5178412916f 0x291a546c1ab040d 0xbfa547c8f30596 0x2a41034a91859a) (w 0x193254ac1a71527 0x28f43af4a97859a 0x192a54dc3ab1533 0x6941004a9d8c16)) (q (w 0x1e6e40b879a953f 0x1ed2550c4db1499 0x2a963d48aa3901e 0x2a844574aa78b0e) (w 0x202438c4aa9914a 0x2aae27585868e33 0x24244898aa11239 0x2ab6330866c9543)))))) (q (q (q (q (q (w 0x26544cf8a4f0519 0x95c21048cf919e 0x442558c391155f 0x7761a7852b03ba) (w 0x772559ca6503e9 0xf1c4464ab581c6 0xf1c4424ab78792 0xf644804ab9925e)) (q (w 0xf644e04abb90e2 0x275c0fa4abd910e 0x2b0631b88a6957f 0x2b0e45988ed002d) (w 0x39429581cf0221 0x22040bd8982839f 0x2b1e1658302958b 0x190214fc26b053d))) (q (q (w 0x2b26336866908ea 0x2212565c2930609 0x2b3649788a702f2 0x2b3e1ee83210771) (w 0x2b4623984790cdd 0x2b4e477854b11fd 0x22044cf85ad1305 0xbbc17b864c95ab)) (q (w 0xa0414383a495af 0x1dce3b983a895b3 0x1dd43f6c7ff0fd9 0x205e40b87e895b7) (w 0x19bc33484ad0cc9 0x80256ec2850572 0x2b8609c8adf8466 0xe8a571c4f70a81)))) (q (q (q (w 0x1502572c281050e 0x1042573c42d0862 0x28dc3704ae9946e 0x2bb6407875e95d7) (w 0x28ac3f44aef8fd6 0x17d64f085f49457 0x1012578c2b908fd 0x1c244084af38692)) (q (w 0x1992384c7fd0dc2 0x1aec4db46658c3e 0x1ae44be47fd8d7e 0x2bde3fe8af592f2) (w 0x2be61a083490775 0x1b7457dc80d0ff5 0x8dc1004afd8d9a 0x2c0650483aa95ff))) (q (q (w 0x1cec581c8070ded 0x1b32582c2790006 0x1a3c3674b078c62 0x2c262ac86ce8d1f) (w 0x1faa585c68d1159 0x205c3fc47eb901e 0x1a34359897e961b 0x2c3e57b898112f2)) (q (w 0x1c3e38787e90cf1 0x25fa3f4c47b00a1 0x25e2588c9b90d7e 0x2c44589c6b30d6a) (w 0x26fc1bc89469623 0x2c2e58588ae962b 0x2c5e35886b512f9 0x2c5c4e186bb12fd))))) (q (q (q (q (w 0x2c66188836a962f 0x1bde37c86f70005 0x1be60d28743040d 0xd7a58dc68d0cf5) (w 0x291a54cc3a91532 0x27a43684b1d834a 0xf042084b1f86ba 0xddc1bc88669643)) (q (w 0x2c9650483ac9647 0xa0414184050835 0x23941bc88e8964f 0x1c36386877a9653) (w 0x17d43bdc37d1611 0x186c30745f58ab2 0x1dc44054b0984e2 0x1c4039864e9657))) (q (q (w 0x2cbe328864a965b 0x1cdc1be823d10b5 0x138a598c99d06aa 0x2cce334866d08ea) (w 0x2cd6036806f0c9d 0x192a59bc9e10da1 0xe41824b398cae 0x2cee16683028073)) (q (w 0x2cf634583c10de1 0x226259fc6570dd9 0x1ad44854b4186f2 0xde44b54b438d6e) (w 0xc6433e4b459276 0x1c40368202968f 0x1acc358860e9693 0x1af4360860e9697)))) (q (q (q (w 0x29c62e38a70969b 0x1ab25a7c0ef0401 0x4cc2a04b518a4a 0x165a5a9c01513ba) (w 0xd443764b55835a 0xbbc1814b578de6 0x2d6e18c83aa96b3 0x29bc1be823d10ad)) (q (w 0x147c2834b5d86aa 0x2d861c7841a96bf 0x18ba5b1c6390ccd 0x14a43794b65851e) (w 0x10bc218859c96cf 0x1e8640387a096d3 0x1a2c3674b6b8f1a 0x2dbe122820096db))) (q (q (w 0x1bc25b2c63116c9 0xdf44a54b7187c6 0x2dd627f859c96e7 0x21da5bbc5c10891) (w 0x148c2244b7987a6 0xaf4383877296f7 0x149422447078ebe 0x157c2b284488ee7)) (q (w 0x2dfe11c860096fb 0x1ed25c0c5750891 0x19443364aed95da 0x2e162df8b769707) (w 0xc1a5c3c5510d9d 0x212400b4b89859e 0xd2420f484990aa 0x2c0c3c64b8b8842))))))) (q (q (q (q (q (q (w 0x77a3c6c4370006 0x179a041c08307e6 0x5a581c3e307c2 0x136c224427b84f6) (w 0x2e3e04f8202971b 0x2e4630184ab0bfd 0x2e4e21f84450afa 0x2e5610180eb1419)) (q (w 0x9e2194c329077d 0x11cc2ff4a4b9496 0x14943764b978c02 0x25c40c1887c9733) (w 0x183630d860c9737 0x136142804d0891 0x1792545ca8b0bdd 0x16622f1c5e3088a))) (q (q (w 0x2a122f2c5cb090e 0x170c3784b9d847e 0x2e864f385ee973f 0x129c2cb4ba383e2) (w 0x4640f84ba58b3a 0x2ea64078730974f 0x8641d58a3f03e5 0xe1c0ab4bab8792)) (q (w 0x1afc3074387807e 0x2bb41ad460f8d76 0x2bb627583190b0e 0x120e24184850f19) (w 0x2e9c5d6ca3f0759 0xbdc3764baf82f2 0x164c039848e9763 0x29a40fa4bb38b2e)))) (q (q (q (w 0xf642084bb586b6 0x2ee652b8410976f 0x243c5ddc4e11049 0x19ba5dec22f0456) (w 0x29d42f94bbf8c6e 0x92420e4bc18a72 0x1ed65d487b49787 0x2ea60c5858913a6)) (q (w 0x2f162bb85710891 0x2e025e3c6310cdd 0x13545c64b818ade 0xd1c1a883b8971b) (w 0x2f2e4f385f29793 0x2f3604c84cf03e6 0x210a5e7c17903e1 0x14a5e8c819041a))) (q (q (w 0x2f4e06680c90052 0x17ba5eac5a50b11 0x1425ebc5871472 0x19743244bd9856e) (w 0x2f6e11d82048cbb 0x2ba5eec1970405 0x8ec0fe40af966a 0x1eb25f0c09f17bf)) (q (w 0x29a41ad4a5b94b6 0x17ba5f2c1f117c7 0x7d23d5c7ab13be 0x7c24efc53714c6) (w 0x29940f84be79796 0x17ca5f4c12914cb 0xfdc20e4beb8996 0x2fbe1f08bc297db))))) (q (q (q (q (w 0x2f0a3cbc797086d 0x57c0624bf187ee 0x1d764f5875c97e7 0x1eb24f5ca370dc5) (w 0x95430147ad8f92 0x81c11f814c946f 0x28642104bf58406 0x1f2c3c48bb69433)) (q (w 0x1d963c5876497ef 0x10825fcc3d30755 0x2ff63378bfb8572 0xd7a5ffc2570839) (w 0x279c0f94c018eca 0x4a40f84c038be2 0x23a450c884a980b 0x22cc104821d042e))) (q (q (w 0x298429b48b391ee 0x10da603c7c51433 0x95c42547918f22 0x2394594837d1813) (w 0x303635c88f89817 0x303e24385c10b25 0x10da608c18b0b11 0x9145c847958f2a)) (q (w 0x30564f086ca9827 0x10da60bc4d90cd9 0x1f243dc4b6b96d6 0x30660d7859c8f73) (w 0xd6a60dc3f511d1 0x171c3764c1d8252 0x2fde5fb85ee983f 0x192c32480750919)))) (q (q (q (w 0x276e4ed84109843 0x308e35085d10dd9 0x167c2d286ed1201 0x309e1e0841a984b) (w 0x30a630085230c05 0x199a615c6310cd1 0xe145dc4c2d8c6e 0x30c604c81f2985f)) (q (w 0xb2584c4331611 0x9c4306402d8566 0xcc613783308c1b 0x1412354c6210d51) (w 0x188435645058862 0x1abe31086ae8d5b 0x1162308c2710c21 0x9bc1974459885a))) (q (q (w 0x14262188508865f 0xb5a169c26d05a5 0x9b416a42d784da 0x1236217848c85ab) (w 0xa82283c4310a0d 0x10b422d42a184d6 0x1aae31086aa88b7 0xb62196c26f0659)) (q (w 0x10bc24742d984da 0x190630e8640891f 0x2d425afc43116bd 0x9c45a54b518c42) (w 0x2d361388b4c9697 0xafa307c2710c1d 0x185431a42bf84ca 0x1a7630c869c8c6b)))))) (q (q (q (q (q (w 0xc7a34dc6190d35 0x99c18e431f84ce 0x195630b8654863b 0x13c227ac42909e9) (w 0x10a427944f18852 0xa46131829089e7 0x2e22304c2690c11 0x29dc53f4b898152)) (q (w 0x29fe44e8aa894ef 0x2802554cb5d12fd 0x109c2414a0184ce 0x1c0638080028907) (w 0xa381c7030005 0x1bf400146fb8df6 0xe37f80028dfb 0x9e237fc73b04f1))) (q (q (w 0x1cfc13c473b8e7a 0x9e63a082788e7b 0x10da19fc75b067d 0x1e4c21b473f8f1e) (w 0x11ae3cc846a886f 0xcfa394c80f0e51 0x1ffc391433f901e 0x1c563f387148e47)) (q (w 0x1c92235c7e708d5 0x1f2439547258f92 0x1c9e3c587268e57 0x1f32396c78b0e59) (w 0x201c3a24741900e 0x1d6e40487ce8e8b 0x1cea37dc8090df5 0x202439f473b9012)))) (q (q (q (w 0x1e2e3fb87d88e7f 0x1cf237ec7f70df9 0x1fdc3c8473d8fee 0xe3f280028f1f) (w 0x1ec221bc7e5086d 0x1efc38047918f7e 0x1e4e3df87948e03 0x1c72389c77d0e25)) (q (w 0x1df43a7471d8efa 0x1dbe3be876e8e9f 0x5a381c77d0e05 0x9fc00b426b84d6) (w 0x9c6138801684ff 0x5a130c261002d 0x9bc00b426d84da 0x9f613e801684df))) (q (q (w 0x5a3bec891002d 0x236c00b479591a6 0x1ec643780168f33 0x5a3dfc8df002d) (w 0x208400b47c991ae 0x26004828c802f 0xa32007c00f0519 0x230c14640138026)) (q (w 0x184c2158608851b 0x1f36219860c8c13 0x2d2a308c61b0c21 0x10cc5a647cf8866) (w 0x183e219860e8fb3 0x982138c43304e1 0x256c14642619182 0x1df644e877c851b))))) (q (q (q (q (w 0x1e623cac95f0f29 0x21ec3d8479992ce 0x1efe4b587be8f63 0x5a3e4c9630f91) (w 0xf8c53d4017905a 0x1f9e1058bae8fcb 0x1e4a3fbc21b1799 0xeaa2a3c54f0a8e)) (q (w 0x60c5fc47ff947a 0x3c004826e900f 0x203e1e384109013 0x23a2410c4b10cd9) (w 0x1c416a486f883a 0xeec03881b285ab 0x1d6638087589123 0x23063678a670a6d))) (q (q (w 0x230e4728c0b0252 0x1cc2469c09903e9 0x5ec60247ff8ffe 0x236e0b9820291af) (w 0x7d409381210e05 0x80c03381e091bf 0xfcc20f495b8326 0x1cbe39786e294f7)) (q (w 0x2d2e1e483850821 0x794071834f021d 0x1f4a5a6c20103c2 0x93c3004b5d8e06) (w 0x2b0a5d7c5d709ae 0x2b0e00780130012 0x2e9a5e6c0070369 0x944425887102f6)))) (q (q (q (w 0x28625fcc20904ae 0x1bca50cc7330aa2 0xdb46134c3387c6 0xf240d088e6986b) (w 0x30de5db841110e2 0x85443881971125 0x30e61c28c370442 0x230a61dca410b0d)) (q (w 0x95c449884b0aa2 0x2bac5db48c3848a 0x230c4748abb15d7 0x23bc605820909d6) (w 0x167c35f86c11852 0x16fc47885d310e2 0x230e2e889010d1a 0x2ba460c11d1181))) (q (q (w 0x23ec5b782030062 0x5cc0bd86071126 0x1ecc40b85870cee 0x107c1e086e11016) (w 0x2baa057c4eb0d1a 0x23a45948abb044a 0x1afc36088ef015e 0x167c2fc84e11046)) (q (w 0x240434688f110e2 0x174447f88f91186 0x23dc22485bf0ba6 0x2be60688fd11da) (w 0x23e2461c7b50b0d 0x2be0578aeb8d66 0xf4c0c18c3b0dc1 0x201c33a85869877)))))))) (q (q (q (q (q (q (q (w 0x29dc20e4c3d8dc2 0x31063288648987f 0x147c3784c438c0e 0x311e18c8be4988b) (w 0x2862624c3ed0de1 0x13ac5fc8a198232 0x95c42582451126 0x312e08e853697f3)) (q (w 0x2302626c03304d5 0x1c2436748c186fa 0x46410989de8e13 0x2bc2ff4c4f8aa2) (w 0x314e36088f898a3 0x315e4608c5591ca 0x1bb462cc65711f5 0x315c3468c5b9202))) (q (q (w 0x317e3468c5698bb 0x23bc42584eb18b9 0x150c2af85710a4a 0x23b447b844918a2) (w 0x303447e88ff015e 0x49c090848298a3 0x29842c584bd0a76 0x7cc39887331546)) (q (w 0x224c438809902f6 0x95411f824b1046 0x23d42a8854f1096 0x14d2090c2091162) (w 0x2a8c530858b097a 0x5ec0f987310e66 0x208c44988710132 0x82412a823f0496)))) (q (q (q (w 0x2cf43674c618242 0x1e9c3c487f90822 0x47462a4b3d8f5e 0x317c4808b3d0a6e) (w 0x484630884b070a 0x8242758bf911d2 0x2cf635f88f88243 0x2fe632a87930fc1)) (q (w 0x48462acb3d11dd 0x303447e80af0a16 0x48647688f70892 0x1cec630c7d70c69) (w 0x2d765ae860898c7 0x48647f812118a1 0x1b3a628c0a30409 0x302c632c35b0cea))) (q (q (w 0x1d844ec86c111ca 0x2e9c627873311f2 0x224c2a881190132 0x82412b82451096) (w 0x314e6298c0a98cf 0x8244e5877f186e 0x212c2a88c2e986f 0x8e411f8abb18d3)) (q (w 0x1a3461b8c311126 0x2aee0b982090db2 0x272c3bf8c530821 0x138441182091862) (w 0x224c11f8c68986f 0x1bb41e0868b186e 0x2aec48086570de6 0x2ecc0b98c6711d2))))) (q (q (q (q (w 0x303447e88ed0b2e 0x138441185ff0412 0x313a55dc0af0bfa 0x212c4498c378132) (w 0x3172627c257048a 0x2eda629c84b0aa2 0x23946058129142a 0x23a410488f90d82)) (q (w 0x2641258871189e 0x1384411823f1126 0x139428f8c5318b6 0x23b447b84491576) (w 0x17f42ff8c0d11fa 0x23c447f8c55015e 0x84c5d34a158242 0xc640d588e69577))) (q (q (w 0x1d9455d835b1126 0x47436788050e72 0x23e436088e506fa 0x313e0b984e11046) (w 0x180412c8c671045 0x30e2627c173189e 0x313c474838514ae 0x2ecc59f89010d1a)) (q (w 0x295e425859711da 0x146c2b8852511de 0x23c450a85430abe 0x23b447b84490242) (w 0x303447e88ff015e 0x48611f8a20815f 0x107a50ac5ad1875 0x2bac0574c3987be)))) (q (q (q (w 0x1a9635286ec815f 0x30f261dc65b0cd1 0x161a61ec5ad0306 0x1bca627c17b0b5a) (w 0x13540574c5386a2 0x208c61b884a98ab 0x1ab2411c24f0496 0x20842fe4c3786a2)) (q (w 0x78262dc0af09aa 0x199a633c20102ba 0x1edc4ec86cb0c62 0x1f442d4879298d3) (w 0x12f422686090b0a 0x1e9c40b85350cee 0x199c31886cb0ff2 0x1a34248865918d2))) (q (q (w 0x30dc379449189d6 0x129c32445a98dda 0x31ae60688fc986f 0x19a2561c8f71585) (w 0xfec5618c6d8c76 0x13ce5b584f298df 0xfec5618c6d11f1 0x16a437988710d4e)) (q (w 0x19cc2cf85a7184a 0x17b25b5c8f318b2 0x29843e18535096e 0x14d2612c7b71546) (w 0x12d425e85ed14ea 0x31ba612cc250b0a 0xabc31a4c598d4e 0x31c6262866c98df)))))) (q (q (q (q (q (w 0x30ac3654c738bda 0x30962758c2498eb 0x2dac47c86bf11de 0x240447888f318d6) (w 0x176c2ee844896d7 0xfdc63cc6f318ef 0x84410e887111d2 0x17c263dc8f711da)) (q (w 0xe6c5614c7d98e2 0x2b4a63fc3f10842 0x23cc5b58c81967a 0x2e662918b9896d7) (w 0x16a2641c4ab0cd9 0x8bc2084c859732 0x1b841758654990f 0x1f7c32a4c898dba))) (q (q (w 0x22ce45988929917 0x107a646c6570cd1 0x23a44388c8f87ee 0x3246104822f0446) (w 0x2dae2bf85eb16d5 0x13a4157873f18c1 0x27642c286cb0d9e 0x318640588110f66)) (q (w 0x31a43c784e90b09 0x1b7464486510fbe 0x12d426584c718c2 0x3222630c68d098a) (w 0x1f743f18635086a 0xbac15783390e0a 0x1b7437086cb0d9e 0x1f0c3e2880d13b2)))) (q (q (q (w 0x1a3463082af8bda 0x22c447588f516d6 0x19e221acc8111fe 0x316437947dd8c12) (w 0x23ec32b85a90dda 0x169c480887111f2 0x19cc21a859f0b4a 0x11d4334443598d6)) (q (w 0x46444944758cda 0x10745e182371096 0x1bb43458c7496d7 0x36c27a4c5991fe) (w 0x107a27ac5350a72 0x82411488e918fe 0x7fa630cc911096 0x7b60f68893032e))) (q (q (w 0x123a206c40d10dd 0x24c0f6486f8952 0x31820f6c1130412 0x31c42f982291836) (w 0x23d43c787bd0b7a 0x11aa2dec90111d6 0x44c0b4803b1856 0x3244425844d0a72)) (q (w 0xee26585f30412 0x31ec44981970b2d 0x16cc24c88710be6 0x1e9c3e3803b0b7a) (w 0x147c3fc88011006 0x3164292852d0882 0x195c37986ed0b52 0x2b4c477859f1202))))) (q (q (q (q (w 0x31bc367403b91e2 0x93420f45b38d96 0x1ef636088e48b7b 0x165c0d088e70632) (w 0x205c33c867709ca 0x1f4430485b30ff2 0x23d439f87930fae 0x23e42cf880191d6)) (q (w 0x16d4438868d0b62 0x2dac3608b2891cf 0x1b7c36783c106da 0x1f0c3e2880d13b2) (w 0x194456988ef11fe 0x165c0cb88b29653 0x196c5698b290be6 0x23bc29a853909ca))) (q (q (w 0xdb420648b395a6 0x17cc36783c10412 0x20343e287f90dbe 0x22cc3d48a610f4e) (w 0x194447384cb089a 0x1a3456988ef0b3e 0x16d443888ff11fa 0x23ec47886b90076)) (q (w 0x130a206c43511f2 0x23e20f6c53903da 0x2006438868d1002 0x1f14459c9d918e9) (w 0x23fc3468ad30be6 0x7b4459879c91cf 0x139447385930902 0x31c4400844d0a6a)))) (q (q (q (w 0x16c456988ef0b3e 0x21c447f88fd0d1a 0x23c435c803b0b6a 0x103421a88f911f6) (w 0x1cfc3eb85b283db 0x1e9c3fc8c748e7f 0xec346840d03da 0x2b4c47f86b911fa)) (q (w 0xee21a88fb11f2 0x240432b86b90b51 0x23ec01d850b0b5e 0x13c201dc59f11f2) (w 0x7b633c867701c2 0x103632c84870c91 0x3a01dcb3d0075 0x934210450b87de))) (q (q (w 0x1fec4068c888f3b 0x1a343c7873f0fbe 0x16cc3c587de8e7f 0x1e9c40687f91912) (w 0x1cfc27385350f52 0x1a3425b84cb098e 0x31ca157c68d055e 0x195c62c88030f8e)) (q (w 0x23d447d82af1202 0x23bc47f88b111d6 0x11d4538473f8076 0x23ec48086570f17) (w 0x23d447b88ed055e 0x23c447f88b111d6 0x1cfc01d88ef086a 0x310c36e403b98d6))))))) (q (q (q (q (q (q (w 0x1fec40b880d0cee 0x2cf401d42af8ff2 0x10d650f85ee8077 0x28bc2f7473f8dc2) (w 0x320401d478f8822 0x6bc245859a8077 0x20063a482908fbf 0x17ba458c3e30779)) (q (w 0x19fc32548b3980e 0x2b4e1a1832e91cf 0x7c2594c3bf077a 0x11e45084a35946a) (w 0x6741de4b6b88e6 0x16640798506980f 0x17042438c0f1837 0x15dc52b4c0f888a))) (q (q (w 0x23b45c685fd0a86 0x212a52bc44111ee 0x17f42a1857718be 0x23fc47b88ed171a) (w 0x110401d88f311de 0x316c2a184909887 0x23fc47588f509aa 0xec47980af11e2)) (q (w 0x8e441188928923 0x224e5c686009047 0x19ba47ac4e51885 0x303c2484c438c72) (w 0x23cc05788fd11de 0x295a248c8fb0076 0xec47988ff11ea 0x23d621f88fd11de)))) (q (q (q (w 0x1b3c425837d0f79 0x30223dec5430aee 0x2edc36788e90aa2 0x180c10486c11816) (w 0x20443c489d90f7a 0x199c32886dd102a 0x21c447c84db0c72 0x23bc47a859f0b8a)) (q (w 0x23f4346803b11e6 0x124422086a911fe 0x317442547bd9202 0x23fc2fe85430aee) (w 0x13ac01d88f309b6 0x15dc62b884a91eb 0x179c41186030a86 0x1ef447884eb11ea))) (q (q (w 0x23fc47e868d11de 0xec47984db087e 0x240424884410d52 0x2ad40b84491981a) (w 0x17fa354c41d02de 0x31523dec8930abe 0x1242411c5fd09b6 0x2a8c6274491967a)) (q (w 0x11142d448f18e62 0x2e5c30080af095a 0x23ec5b58a3291eb 0x2934248803b11e6) (w 0x124447b88ed11ea 0x16a247ac03b11e6 0x111424888f98cc2 0x2be01d88f3015e))))) (q (q (q (q (w 0x3cc47fc48f0b31 0x24065d98507001a 0x12444118b6b11f5 0x2be057803b11e6) (w 0x284461086391611 0x17e447d88238cae 0x2bc52685d50b86 0x124447b88ed11ea)) (q (w 0xee606803b11e6 0x5bc0b880e30221 0xee575803a815f 0x12462e685c90891) (w 0x23b639e874b057d 0x17c447aca1f0dc5 0x23ee2da83d311ef 0x15862b585610891))) (q (q (w 0x15ae2d785450bd9 0x15ce2bc85730891 0x27222bcc39f0841 0x19a24e4c5230956) (w 0x2ad632b8a578c6e 0x1042575cc1b0b25 0x66c2cb4b3d8792 0x302e1e484129813)) (q (w 0xcba32ec4870cb9 0x30361dc83bd01e2 0x1bca357c3510d5d 0x19a260dc65f07f6) (w 0x1240b74c218c7a 0x315e5c68a1098ab 0x2a2a62cc6590cd1 0x2ba43704c5b8792)))) (q (q (q (w 0x317608b81f095d3 0x30f262fc6630ddd 0xbcc1694c3d87a6 0x31a61528a4a98c3) (w 0x31ae187873b0ea1 0x19b2637c65f0ddd 0x15346254c738cb6 0x29c435284489897)) (q (w 0x31d607683ba8d4b 0x1b8263dc10901ed 0x27842f74c7f8d1a 0x322622085e09903) (w 0xd6a61fc3e3187d 0x4a40fa4c918cea 0x325619a8a009927 0x1a6a1c9c3930839))) (q (q (w 0x112234dc7930fe6 0x1fce32b8b6b1732 0x15ea4eac9d50f95 0x274a64bc43f088a) (w 0x11e42bd4c998252 0x326e11b841e8af7 0x17ca64ec32b077d 0x13f42cb4c9f8a96)) (q (w 0x140e2818c089943 0x1fba604cc150be5 0x111447c4c158f5a 0x328e275853691f3) (w 0x14d2652c19103fd 0x1a345dc4ca789d6 0x46427589de9953 0x32b609f82009957)))))) (q (q (q (q (q (w 0x180c30085751499 0x32be04c8caa8aeb 0x1bba658c1171769 0x4745764cb38d46) (w 0x32d607a850695db 0x17ba65bc34d0839 0x16d439f4cb991ea 0x16d4113873e9977)) (q (w 0x32fe21a86dc997b 0x9aa660c1830b0d 0x2092661c03701de 0x245a662c873046a) (w 0x169462d4cc78916 0x27564ea85f298b7 0x29b2664c2cb0779 0x16d45fb4ccb8322))) (q (q (w 0xf642da8a8a97ef 0x333e1c2891a999b 0x9b2668c2cd077d 0xdc1364cd380e2) (w 0x335e1e986e299ab 0x17c266cc2bd0605 0x64c6654cdb899e 0x27ae4f58c0a9997)) (q (w 0x20942d3823510e5 0x15641c2878e99bb 0x6140c387028f1f 0xe041ea841099bf) (w 0x338e19e86e099c3 0x302a672c3d50822 0x1122673c3c9164a 0x1042674c5d70ba6)))) (q (q (q (w 0x16721bfc3c306fe 0xd0c1df4ceb8356 0x3c5364ced877a 0x2452677c9130026) (w 0x1a3433b4cf18d7e 0x33be0048cee99e7 0x1b545848c37167d 0x195c33646d58c6e)) (q (w 0x195c36a87f299eb 0x1b4c33346d59422 0x1b4e2d28c248ccf 0x2e042b0890f1216) (w 0x1b5448e86670cb2 0x245c2a189131212 0x2f1c36546679232 0x1b7436ac81113b2))) (q (q (w 0x284634685430b4a 0x1ecc65384bd0b09 0x1b744058cf78f4e 0x32bc44a4cf989d6) (w 0x21cc1278239104a 0x242c1048cf90b5a 0x2f145be8601109a 0x148c3468a11121e)) (q (w 0x196432b8449123a 0x150c48989090ca2 0x19b448c891715a2 0xbfa333c6671236) (w 0x164c3238a118c52 0x1b74224859f0a36 0x203433686510cb2 0x242434686cb0ff6))))) (q (q (q (q (w 0x245456885431226 0x23e2657c63111ca 0x19ba67cc7f314e2 0x33e448e8919195e) (w 0x245c333890d0d8e 0x246c484891315a2 0x19b2333c9150d66 0x1ae448a4caf8cb2)) (q (w 0xc12333c66719f3 0x14f45754cfb814a 0x14f648a86b90b26 0x1fda67eccf11215) (w 0x1afc4854cff8316 0x1ae448c85a5184a 0x111429e890d184b 0x129448489131392))) (q (q (w 0x150c33384d5121e 0x1acc47c453d922a 0x272435c853d123a 0x199c48a89091226) (w 0x34061e48c7e8a7b 0x247448a85431849 0x14f42248525167e 0x244c33389c915a2)) (q (w 0x10844824c259212 0x1b3c1b683851a07 0x1a3427582af1a0b 0xabe48a86b91232) (w 0x5cc0ca8c311129 0x20140f189030e72 0x2ee436783c10792 0x18ba5decbbd070a)))) (q (q (q (w 0xa5c33482ff0c8a 0x10841f783a50c76 0x21cc5de8905083e 0x2464157868d0b5a) (w 0x242c42688250d72 0x2f142fd84e11236 0x3094487856f16fa 0x2cfc2c9891d121a)) (q (w 0x245433389c90a86 0x146c292852711ca 0x244c568853d0892 0x84447d42af9212) (w 0x66c0d688731206 0xa740538a6d112a 0x190c323862f0606 0x190e66386690ca2))) (q (q (w 0x7cc0cd821110e5 0x29439c889514da 0xc144028093014e 0x190c31886290d96) (w 0x331c359891b0d1a 0x239448a859702e6 0x13142a1890f09c6 0x1ae448c82af0a36)) (q (w 0x149459f891d122a 0x2724568853d0892 0x190e48489130cce 0xa745dec0ab0609) (w 0x341e0d28a6d184b 0x2aec39989d91a09 0x5cc3468d07112a 0x246c485884d104a))))))))) (q (q (q (q (q (q (q (q (w 0x2f142fd84e10b2e 0x2474321856f16fa 0x1ae46638b3f1232 0x245433389c90a86) (w 0x112428d852511ca 0x24244898ad10a7a 0xb3c18145fb855e 0x123403788e50c87)) (q (w 0xabe157853d0bf6 0x81a29ec2cd0779 0xc122fdc1a5025e 0xabc48b46678c52) (w 0x2aee1a186f0855f 0x246c4268b4b1209 0x329c2758aa69697 0x2dde2918b76998f))) (q (q (w 0x164a682c34902cd 0x2aca683c59901e6 0x18dc62c4ab38232 0xe2684c917122a) (w 0x158401cc459006a 0x2b4448989091a12 0xe22b0c8e5055e 0x1b3c1c2884d13ba)) (q (w 0x150c35c89190d1a 0x158448d8915055e 0x2394484891315a2 0x24742a189e513c2) (w 0x11242918525167e 0x131448b89091226 0x82420f49e195a2 0x1b7c2f983c11a13)))) (q (q (q (w 0x1fec401880d0f8e 0x17cc50f86de9a17 0x108420d82090782 0x194468586cf06da) (w 0x1a344f089050cd2 0x24542a186b91232 0x2cfc48e85611236 0x244c22485230a4a)) (q (w 0x19bc26289171212 0x18b4182452595a2 0x138c2928895014e 0x24541578ad10cde) (w 0xabc31385eb11ca 0x14fc64b4525922a 0x158429282af0bd6 0x245431386688a4b))) (q (q (w 0x2df401c453f855e 0x1494487853f0cb2 0x2b44157891711ca 0x80a01cc9131212) (w 0x14960ca82af8472 0x14fe30686890d89 0x15862f78a390b09 0x189e0d381a314d9)) (q (w 0x193c32584a90919 0x27864898cee8c5b 0x107250fc39b0841 0x33be1f78a39872e) (w 0x29ca685c32b0775 0x1072686c6b30d7e 0x2d0c48d4d0f87de 0x27825a1c5590a9a))))) (q (q (q (q (w 0xa82688c3f307de 0x9042104d13856a 0x345e14b82fe9a2b 0x34661de80f10771) (w 0x7840f182f5011d 0xe5c1cd89e09a37 0x347e0bd81f29a3b 0x1a06340851f0d59)) (q (w 0x165a690c22710d5 0xc6433c4d2394e2 0x3b4018826e9a4b 0x34a61408ac89a4f) (w 0x138a695cb0d0ced 0x2c942094d2d894a 0x34be1a18406964b 0x9ba698c145148d))) (q (q (w 0x50454f4d3381da 0x34de1658b289a6b 0x34e6136826b060d 0x104a69dcaf3083d) (w 0x2c7269ec3c7044a 0x31843244b1d8352 0x5041004c618c9e 0x215c0a088489a7f)) (q (w 0x350e2e7887c9a83 0x1bc437784b10bc1 0x2b6e56d867a9a8b 0xd626a3c3190cf5) (w 0x1ba43574d498632 0x1ba634686cc8d5f 0x3bc1034d4b93b2 0x14742cc4d4d834a)))) (q (q (q (w 0x5326a7cc190a0e 0x1b7a6a8c005001a 0x14742834afb95f6 0x171c6228d229aa7) (w 0x1c22622cb690882 0x2f1a384c68d0ab2 0xd0c1984bc7898a 0x1dc03c8b049aab)) (q (w 0x5fc07d81c0960b 0x192c254864e81f7 0x355e094853682ff 0x250444c821b1051) (w 0x356e0ca82009ab3 0x192a6aec5b50bdd 0x27ec6ac4d5f8cb6 0x2ed26b0c209019a))) (q (q (w 0x1c043a64d638252 0x3c00487989acb 0x2445d4d679356 0x8126b4c92d001e) (w 0x35b609a8d6b8156 0xbfa6b7c1a51505 0x3c004826d04d6 0x152c5eb4d71851a)) (q (w 0x35d603580ac9ae7 0xc0c17f806b1899 0x35a60098d68989b 0x31326bbc1a70779) (w 0x4c6b84d799a32 0x35e66bc83bc9ae3 0x14742844d7b8582 0x3c3be4d7d8b1e)))))) (q (q (q (q (q (w 0x229400988a50012 0x2bee57d86cc9aff 0x240078013117d 0x2ac45f4d819286) (w 0x19bc25686649b07 0x2a46c144ad8cd2 0xb0c055826c9b07 0x1b3a6c2c2ff060a)) (q (w 0x3d42ce4c819902 0x36263ec862c9b0f 0xbfa6c5c3490771 0x8ec6284d8d8562) (w 0x35ce2758d729b1f 0x14126c8c3eb1819 0x2e9424745058a3a 0x2d9c3564ba58b3a))) (q (q (w 0x364e023816896cf 0x192a6cac6631a51 0x362a6cbc2c50cbe 0x2d9c3554d8b8682) (w 0x16942d3888c8d57 0x366611f820496cf 0x366e144865b1591 0x367643882231095)) (q (w 0x19ba6cfc44509c5 0xac41504da1971a 0x368e18182ff0156 0x7a26d2c1911a7d) (w 0x369e2eb8601095e 0x5a69fc1a31a7d 0x36a605580a70152 0x5146d5c0ab040d)))) (q (q (q (w 0x9b42808ba49b5b 0x6ac5b48dad1b5f 0x17d26d8c2cd0596 0x2f5a6d9c4cf0b6a) (w 0x6ac1de4db58b4a 0x2be419783ba9b6f 0x21fc2da89909b73 0x1a3441e4b6796ce)) (q (w 0x1a344c64dbb9082 0x80c03683bc9b7b 0x2e442f34dbf834e 0x349c1dd4dc18bfe) (w 0x1a7c3774d278406 0x1eae3d58ca28d3f 0x2423eac7450fa9 0x370e06280cb095e))) (q (q (w 0x2dd2693cdbf1a4d 0xb343164dbf80de 0x371e166864e9b8b 0x35c229fc6b90a7d) (w 0x37261ef83dd1b1a 0x2d3e0068b4f1749 0x108256acb6715a9 0x1ae43064dcb873a)) (q (w 0x3cc68c8689059a 0x12b2306c0151a16 0x373617f8d0b859a 0x1a2435d858f0a09) (w 0x373e14e83048b1f 0x35fc6e8c29519f5 0x227416082cb04da 0x294050826a9ba7))))) (q (q (q (q (w 0x22746e9830305fe 0x294050877c9ba7 0x135c26e84489bab 0xc401b83049baf) (w 0x293453885e09bb3 0x376e2948c770956 0x16626eec2c51abd 0x367a6efc48b033e)) (q (w 0x1b416b4d9f8882 0xac41408d8d060a 0x378e02581689bc3 0x310a6f2c3e30835) (w 0x110421c8c43971a 0x195c6298b3e9bcf 0x1bbc6ed86f298a7 0x37a633184749bb7))) (q (q (w 0x6c26f5c62505fd 0xe746f24ded80e6 0x37c65c685fc9bdf 0x22a26f9c6570ddd) (w 0x1122560cac1191a 0x6842cb4df589be 0x37e62d288a09bef 0x1122460c5511181)) (q (w 0x292a6fdc6590c72 0x100a525c041007e 0x1bd2200c401050e 0x213a201cc7707f6) (w 0x21326fec9350aa2 0x216a6ffc91b0aa2 0x2672700c54b0aa2 0x380e70088670a9a)))) (q (q (q (w 0x38164b9855910ad 0x1082703c5591089 0x6a41354e09871e 0x38144bf4e0b834a) (w 0x12242ca4e0d9c06 0x153443144898b82 0x15344cd4e0f9332 0xfd420d4e1190ca)) (q (w 0x385603682fe9c27 0xbdc17f829b1591 0x14270bc28105de 0xfbc6bf4e1988ee) (w 0x38541824e1b87e6 0x10fc5e28a329c2b 0xe741cc8d7e9c3b 0x388635c88aa9c3f))) (q (q (w 0x13ac6518c150cf9 0x389615a83049c47 0x3172713c63d0959 0x2a45634c5d8416) (w 0x38ae19183ba9c53 0xeec1de82cb1a65 0x167c2cb8ad49c5b 0xe7c1f0841c9c5f)) (q (w 0x38ce23880509c63 0x27ec40e82311145 0x38d62e289ee93f7 0x5c271bcb7d0c05) (w 0x1a9c2244e398216 0xf1c1148a429c77 0x2dde2b28b769487 0x38f6097813514d9))))))) (q (q (q (q (q (q (w 0x1f3a308c4330c21 0x186c3ec47cf8c36 0x183e30d860e8fb3 0x1aba661c4311985) (w 0x3cc6be46af8a52 0x34761c88d1c9afb 0x33ba4fdc9fb1ab1 0x94c50f4cef8492)) (q (w 0x34363608d0c9ab3 0x38c2700ce011c09 0x4dc71e4e058492 0x307e3508c1e9c63) (w 0x363a404c0131011 0xa246ca4d8f826a 0x38f616283029b2b 0x2eca6fdc61f1bf5))) (q (q (w 0x10a42794e3f94a6 0x1a6e30c869a89e7 0x31126b0c1eb1ac1 0x8a46664447888e) (w 0x33361408d9a988b 0x2d3a201c2890805 0xa047134b4f834a 0x208e21c88229b37)) (q (w 0x24026d9c21f1b65 0x1d4246490194a6 0x2022713c6490c96 0xcac3064809851a) (w 0x34a61448d288c1b 0x208a69bc00d1a6d 0x8bc3c74823887e 0x18ac3428b088f1f)))) (q (q (q (w 0x267c108888c9c83 0x35a64968d689c87 0x6c600280070361 0x2f32722c59f0b2d) (w 0x2b6420d4bcd800a 0xe2c1f8841a9c8f 0x392e26788409c93 0xb5a726c4cf1035)) (q (w 0x191c03a8e4f85e6 0xbfc70a8e4e9ca3 0x394e1c5841a9c9f 0x10fc3324e559ae2) (w 0x3966252848c9caf 0x187630e861f0cd1 0x396e14d82931591 0x397670a80ad0609))) (q (q (w 0xc41b586bd1aa9 0x397672e8d55800e 0x32b272bce570c81 0x88c43b4e5f8322) (w 0x398e0388c4c9cc3 0x2a4732c1930405 0x39a65208c7e9ccf 0x35fa735c68d1979)) (q (w 0x4dc1004e6d87e2 0x192403a82d29cdf 0x25c05b4e718c96 0x8dc5f64097807a) (w 0x27fe05389fe97db 0x34e2739c3d318fd 0x4c3df4e758026 0x39de4d78009001e))))) (q (q (q (q (w 0x266c4c18ca312e5 0x25f434689809cf3 0x39f61d8836a9cf7 0x1b8273fc2c505fd) (w 0x166a520cc4f1482 0xf746b8459b89fa 0xb541dd4e8187be 0xf741438acf05ab)) (q (w 0x3ac14f836a9d07 0x195c619429f800e 0x3a1632286689867 0x317a743c6630de5) (w 0x2df2744c6630d56 0xf6c13c4e8b8bae 0x26ac34689b287b7 0x1a346b349b3935e))) (q (q (w 0x3c00987bf148a 0x9c24d9c9b30012 0x186c004800f0026 0x3a3e19088089d1b) (w 0x263a748c01304d5 0x2632749c88b0b5a 0x246a74ac8890b5a 0x3a6648c8e978d1a)) (q (w 0xeea74dcdff1215 0x35e26c3c1ad1b0e 0x1dc0e14e9d859a 0x824210406380c6) (w 0x3a8611488991d3f 0x1bba60cc48b1831 0x15446514ea38d56 0x3a9e60a867a9d4b)))) (q (q (q (w 0x391272bce570959 0x28ac63f4ea989ca 0x3a841cd88449457 0x35fc1f0886b0446) (w 0x229a750c3df07ba 0x131447b4eab8c76 0x3aac334866f0ca2 0xf746bf83c11d42)) (q (w 0x22bc45185b507be 0x23de1f0886b07c6 0x345a750c1ad1899 0xe6c5574eab859a) (w 0x154408e8b1e9d5b 0xc641ad4b1f86fa 0x362c6c68e8c9d5f 0x3ace1f383ba9d63))) (q (q (w 0x2dd6038807516e9 0x350629881451a81 0x217c00780131091 0x1bc275ac85f0012) (w 0x2b6c1d74bb19762 0x16642c9817309ca 0x3c00487c895b7 0x9b24d3c9a70026)) (q (w 0xbfa75bc0130012 0x5e443f4eb9852a 0x3af60f989f91d77 0x22074c0e91749) (w 0xfd41f88ebf8c3a 0x18740074ec18836 0xfc435987951d87 0x3b06760841b07ea)))))) (q (q (q (q (q (w 0x1acc76089a30025 0x3b0620d83f107ea 0x26d2762c7ed0e65 0x18f46468ec78d66) (w 0x62c75d4ec19d82 0x195c33189a69d77 0x3b26760839d0732 0x1bba765c3e30771)) (q (w 0x18746b84ecd87c6 0xe64561cac31d9f 0xbfa768cec1073a 0x317a769c28f057a) (w 0xfd476086690dae 0x242a36bcec91da2 0x215a62fc8571962 0x291a760c129022e))) (q (q (w 0x3b2600780130012 0x3b4611382231031 0x7a40f18069011d 0xcc16b83029dab) (w 0x62c4354ed7800a 0x4644924ed98306 0x242a76dc84f112e 0x3b76760884d0232)) (q (w 0x3b7e10982171065 0x3b22770c00f002d 0xfc420e4ec9932a 0x359e0098d669dc7) (w 0x3172772c12906b9 0x90420f4ee782f2 0x3bae01882009dd3 0x3bb61bb82150821)))) (q (q (q (w 0xea41d58061057d 0xa9c19e82789ddf 0x119c31a4ef18c32 0x351e2758d469de7) (w 0xeac33d85810dc1 0x160651e87eb101a 0xafc3a787e30ca9 0x11dc05f80508e9f)) (q (w 0xf642d68a409deb 0x3bde05383029483 0x311a50dc23f1435 0x80a623c90b1dba) (w 0x1f8432a4ef9848a 0x3bee2d787928fc3 0x289277ec385190d 0x80277fcd6d0326))) (q (q (w 0xbdc6bc4d279a4e 0xcf619e869a9e03 0x3c0e2d885af0f2d 0x2faa782c48b0c9d) (w 0x16c477d4beb8aaa 0x3c1e05385249df7 0xa42784c46d08b1 0x35240128eef04ea)) (q (w 0x1dc452a8eaf0632 0x3c3601282909e17 0x3c3e1bd83730e09 0x77a788c1991449) (w 0x6445414f138102 0x25f473d8d249e2b 0x3c5e05382029a4b 0x2e3a563c0a1158d))))) (q (q (q (q (w 0x8dc6934f198326 0x25e2693c3e1032a 0x61c37b4f1b8d72 0x322e39e8c8a9e3b) (w 0x19ba78fc4e10cd9 0x13c433e4f2189c2 0x1d243a68f0a89e3 0x375a785c0610e02)) (q (w 0x3c8e30185ff0ba6 0x2e6a792cbaf178a 0x29ba793c173055e 0x947854f298d62) (w 0x35241d583a901ae 0x1dfc52a87711d5e 0x29ba785c3190822 0x1f5431a4f2b8d66))) (q (q (w 0x119c01287d58522 0x1b3c7578d49054a 0x1fec3af840f0d9a 0x181c5974f2d8f02) (w 0xea469286df057a 0x3cb451e87eb101a 0xf2436c8b11161e 0x25e4795897d0632)) (q (w 0x24f4485897b1e36 0x2c1658280b4965f 0x89442b8f1510f9 0x2a44178a250456) (w 0x349610480a70156 0x3aba795c12f1949 0x2cbc4924f2d9536 0x215c77f887c965f)))) (q (q (q (w 0x80c075822b044a 0x34966928209040a 0x3bfe462894f1e15 0x107a797c6250cdd) (w 0x92420f4f3184a2 0x231a79acedd1e67 0x3cd44e94f3787e6 0xeb40498cd89e6b)) (q (w 0xe6c4634cd983e6 0x33bc20f842107e6 0x24c1824f398492 0x171412889ee9e77) (w 0x25dc0b9817910fa 0xac44634f3d92a2 0x10845c583f31e7f 0xc14417824d083e))) (q (q (w 0xbfa7a0c0930132 0x3bec13c4f43851e 0x1ce43868cd89e8b 0x27e425f8bd49e8f) (w 0xeac3bc870b0f72 0x12d42f84f498316 0x272c55187c117aa 0xf4c43e8f350e62)) (q (w 0xc642d28f490782 0x2bca79ac18b1216 0x107c79c842116b2 0x3b7404982571e93) (w 0x1c2c4e989f91e97 0xc6436c83ab0ef2 0x3cd44b9818b1216 0x3cc443e4f4d924a)))))))) (q (q (q (q (q (q (q (w 0x25cc7a683c107a6 0x2872798c9251e6a 0x1a4c34a849b01a2 0x1b8c0e081f108c2) (w 0x1c2c2f885ef0dc2 0x1de43e588150e56 0x5e42da83ab1e8e 0x253c0a88f3910fa)) (q (w 0x3d0443e449b92ea 0xd7a34acbcf140e 0x28f43b083a91da6 0x3b7434a87310e66) (w 0x242c18c849b10ae 0x7c47a581f28937 0x3cf41d587790e16 0xc6436c849b12e6))) (q (q (w 0x3cc44b889251216 0x26462f449b92fa 0x3ce4126836d105e 0x25f418c841f0836) (w 0xf4c43e89251216 0x227c492849b0782 0xaf41478a988937 0x3cda34ac303060a)) (q (w 0xbbc7a14a1d87de 0x10841b68af306b2 0x3c6c24d4a99883e 0x3ce442b449b965e) (w 0x317e108821710fa 0x3cc61d68a3f03ed 0x21f454c81791535 0x107c1e089250db2)))) (q (q (q (w 0x36343838eae9537 0x2a6c79c8a1d1dba 0x242c78d897d0632 0xdb420f83c1124a) (w 0x126c104889f0842 0x16b44b8449b965e 0x231c162897a8e0f 0xbdc52b8da29537)) (q (w 0x2a6e4638a9b074a 0x133c5888b0f0be9 0x20bc43e88570b6a 0x90411b823d12e6) (w 0x25c22fac6d9048a 0x39ec51285811ade 0x25fc05580a90ebe 0x3ce42bc8f491532))) (q (q (w 0x24944be83190db2 0x18ba2c0c41f0782 0x31b433786451e12 0x2a6c1588d8d0572) (w 0x2a66055897912f6 0x2a641828b591e7d 0x107c2108b8b0b02 0x242c78d85f50b03)) (q (w 0x16022fac49b165e 0x126c597890b1e36 0x20ba24dc5f50412 0x49437b4581814e) (w 0x7c230878c8beb 0x127402b851901a2 0x7c42f785f10dc2 0x202c0e181c103e6))))) (q (q (q (q (w 0x1dc4395870b0f8e 0x5e42da83ab0ef2 0xd0420d40d187a6 0xfec46343418686) (w 0x1dc466c449d87f2 0x18ec6464a999396 0x2c3e4bc897b1537 0x195c4bd4b2f893a)) (q (w 0x3cd624d898119b3 0x31da79bc6a30dde 0x198c79ec6f308ea 0x3cf279fc95112ee) (w 0x3cf64a8897719b2 0x3d0623e84770cdd 0x127479f8f37118d 0x3cde24d8981161e))) (q (q (w 0x17fa7a1cdd90159 0xcc6894f49978a 0x104454c877e9e97 0x21f40bc83c71e52) (w 0x227c79b893d124a 0x2c3c79f88c69533 0x32a587c6f10d46 0x169c6604f298096)) (q (w 0x125c07f84f29e6f 0x70c0e080fb1982 0x1a7207dc7291546 0x336437640ff8a22) (w 0x12743738c20892f 0x2ad44bd449d9e7a 0x253c4bc8f0b14de 0x24f424d8981118a)))) (q (q (q (w 0x13ce492897d1216 0x126c4c08f350de5 0x13cc34ec3c10a23 0xea255aca9909e7) (w 0x2a644be4c219da6 0x2a6648589250632 0x3c2e28684930f19 0x17c408f812500be)) (q (w 0x27e460885870bde 0x1c2c3dc87c713a6 0x25cc0c583ab0ef2 0x31dc2ec897108ba) (w 0x25dc4ba894f0b9e 0x167c44f8951118a 0x2c060bc8b009e6b 0x47c09280570ded))) (q (q (w 0x1bfc0bc8bcf03e6 0x1cac38581c305ce 0xdd41b783ab0ef2 0x25d44a784130822) (w 0x167c49e890b118a 0x3cd443e8b0102f2 0x3c2a02bc89f1216 0x17c408f812500ba)) (q (w 0xebc60885870bde 0x1ecc3e381f103e6 0x1dfc3c389cb0ee2 0x28ec6084b018316) (w 0x1bdc02e805f075e 0x7c40f9811f024a 0x13a42ae4f0b8316 0x2a8c3e085870bde)))))) (q (q (q (q (q (w 0x25f478587311396 0x1bfc13c87910d62 0x253c537837906ea 0x54448588c512ea) (w 0x157649e818b08ba 0x20bc12384df1e51 0x3c2c04986ff0616 0x23144ba894f03e6)) (q (w 0x1d3415f47918316 0x19428684930f26 0x30442c385ef0be2 0x28f455187c1075e) (w 0x10543c887311396 0x25cc0c58b010aba 0x31dc2ec897108ba 0xf1c1e1887d0b9e))) (q (q (w 0x25d44a78057078a 0x242c4a888c512ee 0x15e2cf889f127a 0x17bc1e2850d18d1) (w 0x1054249858706ae 0x1d843e08eed06fe 0x272c5808a351546 0x274c5d487310e66)) (q (w 0x25c422e89730316 0x253c2e78c770bb2 0x2544462897712ea 0x3b9a032c3770b3e) (w 0x21f41e381790ffe 0x15c42b8edd00ca 0x242c4928a99156a 0x227c49e849b1302)))) (q (q (q (w 0x1965978b0e80af 0x306c6298a9b118d 0x21f42ec897912f6 0x25cc24d8981041e) (w 0x24f444f8057043a 0x126c032898080af 0x29bc24e849680cb 0x126c49e89811dfe)) (q (w 0x242c032897d124a 0x224c2b785fe86af 0x289414e89788927 0x1a5408981fd0326) (w 0x3cb224ecf2b060a 0x25cc4ff8f270226 0x127442b8377045e 0x2f74032897d0632))) (q (q (w 0x824692882f014e 0x15c485892506ae 0x2cfa032c69d127a 0x15c46eb43578d16) (w 0x13ca24ec5ff0c02 0x30846a444f39e36 0x25ca2aec3190a1b 0x8a44178857093a)) (q (w 0x13cc1048d250442 0x15c49e895112ee 0x6d2032c06510fa 0x80c0758a1b1aa2) (w 0x170c12189ff09ba 0x26044a88977149a 0x15c05380650936 0x2d6c1bc8b1680af))))) (q (q (q (q (w 0x1f2c3c4870d0822 0x25cc5cd82290be2 0x11d42628a4d14e2 0x167c4a889770cda) (w 0x336423a44f390fa 0x1944bb895118ee 0x2bd22b7c49b1302 0x1a563bf877116b6)) (q (w 0x19bc76b86291a25 0x131432b86631c9e 0x1e1c3e385f109e6 0x242c4b982290822) (w 0x1942cf849b1302 0x24942b7887d078e 0x1042279ca6f127a 0x2e6c41782250d2a))) (q (q (w 0x29bc27985c300ae 0x19424d89811216 0x24942b7887d078e 0x2d6a02bcb13127a) (w 0x215a032c77f0ee2 0xdb41be841d04ae 0x15be1cb8bfe89e7 0x378234ac34d0de1)) (q (w 0x231c34ec2b9191a 0x106c56c86950f23 0x126c4c083f71e72 0x1a5420d47ff80ae) (w 0x1f2c63e469587e2 0x5e42d38f4719b2 0x30459948c5924a 0x19b42c98e25094a)))) (q (q (q (w 0x125c37386810cd2 0x1a7421088c512e2 0x231c1e0897318be 0x1ffc43e869507ea) (w 0x144424d898100ae 0x126c24b89808a23 0x1b9c63889e2892f 0x2aa470684970d16)) (q (w 0x1a742108209047a 0xfd4463897f12e6 0x126c4c080570d2a 0x8f450f44979216) (w 0x144424b889e8dcf 0x8f434e83a4892f 0x1a5424b841f0836 0x126c4c08511113e))) (q (q (w 0x311c57a449780ae 0x82c49281790a23 0x215c1be83f710fa 0xfc41fa88c71d5a) (w 0x15c24b849b1302 0x1a5644f890b12fe 0x242c4bf84f30a21 0x21f40bc82570412)) (q (w 0x15c34a841f04a2 0x1a56492889f092e 0x108420f83f50f21 0x125c34a82451716) (w 0x125e02b849b1302 0x11d44628a7112e1 0x1bac43e895112ee 0x126c4c083c107ee))))))) (q (q (q (q (q (q (w 0x15c4b98c5f092e 0x3b9c6a189708d2b 0x17bc3e5873913a6 0x242c42b8edd1c1a) (w 0x19b23c8c9730b3e 0x198c23a87ff9bb6 0xe6c463895112ee 0x1a5420d8791072e)) (q (w 0x126c4c0892518be 0x1a564b9849700ae 0x27643c8cc2b0da1 0xdf411185ef0f8a) (w 0x21f437388571c1a 0xfd41fb86eb118e 0x25fc4b9859f07e2 0x18c4646897a918b))) (q (q (w 0x17bc3e289d90da2 0x82411e8aa91c1a 0x1a5444f88c5083e 0x126c4c0890b12e6) (w 0x125c2cf897f00ae 0x2ea462380fa8d2b 0x317476e820b0e62 0x167c4858975113e)) (q (w 0x1a7421040fb90ae 0x215c1be80fb048a 0xfc41fa88c71d5a 0x25fc02b890b0782) (w 0x2544526845d10fa 0x170c5cd897112ee 0x260434a85d9124a 0x227a07dc4970936)))) (q (q (q (w 0x82412282570a22 0x2e6c07d841f09e6 0x125c34a85d90b86 0x126c4c0890b124a) (w 0x260436b897f00ae 0x2d6a02bc0570936 0x12c422440fb947a 0x3c7224bc66d15a2)) (q (w 0x47c2fa449b830a 0x14462aa85ec89e7 0x28ca2fac3990839 0x2e0430146959702) (w 0x180c2eb8b80918b 0x15c477490b8c02 0x19e407f867c80af 0x1d0407fc7f50c12))) (q (q (w 0x19e23a0c6ff0e0a 0x1f4413c86090d22 0x3fe3e980fe8d23 0x90c3fac4e10c01) (w 0x2a6676e889e92eb 0x17f224bc523092d 0x3cc2c74aa98a86 0x29342ff458f8d12)) (q (w 0x15c3608978956b 0x2bd626c8df495a3 0xeb41d480dd1929 0x2c3e77d87da9603) (w 0xb5e70a82d705fd 0x19ba589c4df16c5 0x31e2597c63909be 0x18fc2244b9b9626))))) (q (q (q (q (w 0x2ffe5c085fe9753 0x242a24ec2550939 0x38e2608c5d3171a 0x89443e438d871a) (w 0x2224346888c9843 0x317e1bc8410988f 0xc7a634c37910e5 0x16944c747598eb2)) (q (w 0x1b6c3674c79938e 0x26fa64ac7f90822 0xb042564cd98a96 0x19ee275867a9a87) (w 0x17ba603c2cb180d 0x29a477246db8db6 0x37d626789e294d3 0x12e629c84b90be5))) (q (q (w 0x324c712c4c10a71 0x1f2c3e087390f4e 0x3b9609485ef1daf 0x14ea77fc2c10075) (w 0x14e2785c4250852 0xea78ec5f3096e 0x24c1478f27860a 0x99c06e87589e53)) (q (w 0x1d66626803a81bb 0x134e2f984d31e05 0x1052796c2ff0075 0x3cf61ba8f358616) (w 0x30125fcc61717f1 0x1b825f1c12917c6 0x1ae44534f3f8b4a 0x3d3625d85f29e8f)))) (q (q (q (w 0x2f027a7c2f714ad 0x2f0622685490996 0x20fa7a8c321080d 0x336e66d85ef0a96) (w 0x3d4e4458e4d193d 0x16d44e38e4b193d 0x14266dccdb1ea6 0x13ac627447d88fa)) (q (w 0x2e8e0bd8ba29ea7 0x21327aac0a10605 0x2142667cb23199e 0x21125b9cb2316e6) (w 0x3d5e2988edd023a 0x3ade146800f1d6d 0x235e46b85a71741 0x2e86009800f0365))) (q (q (w 0x324a5d1c5a71745 0xb541dc4f5994c6 0x359e4d58d6685ab 0x19ba7adc4c519e9) (w 0x191c4374f5d8c7e 0x122c326486f80ea 0x37e66fc88ae9ebf 0xefa7b0c06b0365)) (q (w 0x3a1a5d0ceb71742 0x18543654e8787f6 0x4a448646cb8c32 0x30043d74f6392e2) (w 0xb1e16383bc9803 0x792788c19d1e21 0x1c0d94f65810e 0x20245d04f67800a)))))) (q (q (q (q (q (w 0x240098ee09743 0x3da61a388089dc3 0x6de0028007036d 0x3d927b5c18b1205) (w 0xfe40f14f6587f6 0xe5462a4f6d8216 0x4b638f812c98ab 0x1c7e11482311035)) (q (w 0x14427b7c1310ef9 0x152c36845118996 0x14ac0b44f7186f2 0xf946bf4f738a46) (w 0x27240f04f7587d2 0x3de61f288c69eef 0x5c2634cc691115 0xdbc3824f7b821a))) (q (q (w 0x2400987b09efb 0x64c5f04f7f801e 0xc64275867c97c3 0x19a417b84ac9f03) (w 0x27042d2898a9f07 0xffc17a81e09f0b 0x6340c7870085eb 0x63e3b48388831b)) (q (w 0x19a23b4c21110ed 0x84443a4f8785ee 0x3e2e1fa8e889f13 0x3e364e086d7137d) (w 0x3a323f2c7e51bc9 0x206a7c7c3f507e2 0x107a7c8c2110436 0x390c4574f9384a6)))) (q (q (q (w 0x28e61f88a389c87 0x20727cac2530841 0x2f3a690cf911a42 0x8344404f978422) (w 0x10bc245827a9f33 0x235e10888d69f37 0x3e7610e821710a1 0x3e7e10e822f1089)) (q (w 0x4c00780091195 0x85c10888429f43 0x2114111886a9f47 0x62c49a4fa39f46) (w 0x261c7d04fa5931e 0x3e9e2ac89349f43 0x133c41f85591031 0x3b2a7d4c5ef0be2))) (q (q (w 0x29f47478fab9d6e 0x215c116882e9f5b 0x3ec641b8ee09f5f 0x3b44421822d1035) (w 0x3ad41118f7e9da3 0x3ed61fa8ee89f67 0x271a087c0e7021d 0x213a7dbc8690ab2)) (q (w 0x16d44454fa79f4e 0x17bc2d28e4a9f73 0x16947db4fbb8be6 0x3ee44e34fb79f52) (w 0x3ede7db8fba9f73 0x21127dec24d1b95 0x20627dfc21b045a 0x3efe7df881d042e))))) (q (q (q (q (w 0x220a7e0c54d10c1 0x3ece7d98eb50446 0x3e2a7e1c24d0831 0x195c7384f8b850e) (w 0x328c53189d29ce3 0xeec2238cb49f8b 0x111e0d085cf1bee 0x29ea65ac3f31f85)) (q (w 0xfcc2854df7849a 0x3f0e267883c8a17 0x193a190c3211d05 0x247484e8385a2) (w 0x31ba748c00f051a 0xfd432f86ab07ea 0xa0431d84ac8cbf 0x20dc6778ee08d57))) (q (q (w 0x20ea637c21b1f22 0x5ec4934ee19f2a 0x3dfe4418f7e9f23 0x25e4346854b1979) (w 0x26ec4db88851072 0x195c2c88648997b 0x1c41908c530366 0x3b2c1dd8eb7053e)) (q (w 0xf8c53e8a871d1e 0x392c2da8e4c8367 0x383e707897a853f 0x3936421854d10f9) (w 0x80a169cb4905a5 0x3f1e04f8b498352 0x14a7c3cf87083d 0x14e06280c908ee)))) (q (q (q (w 0x80261ecc3d131d 0xa477a4fc98326 0x350609c8d409deb 0x3d5a778c2631de1) (w 0x110c6f34f5786aa 0x3cae1198f2a9bcf 0x197a7c5c6d71f15 0x8d478c465f850e)) (q (w 0x35560198d549e33 0x2b2270ec4391c39 0xa1c7444ac98c3a 0x322e30b8c8a9d13) (w 0x342792c2471e49 0xfb422340d18422 0x2e561228b94888f 0x125a70ec4431c39))) (q (q (w 0x8445d144978c3a 0x2fde1148bf69747 0x5c3df8e6b1489 0x17ba735c7990f62) (w 0x202214fc5f3053e 0x2b3c32583b90c3e 0x50c09f826c959f 0x147422288fe827f)) (q (w 0x3ada47fcba50a0e 0x20247d54fcb85e6 0x14a464185e09f57 0x19b27e6c6f30dde) (w 0x23e471d4fcf8cc6 0x3f461458a710de2 0x3f4e413822d109d 0xea2771c38b1dc5)))))))))) (q (q (q (q (q (w 0x154440c4fd585c6 0xd8e1b183b89faf 0x3f663018c290af9 0x21d27edcdfd1249) (w 0x21627eec9270b5a 0x3f7e45088310426 0x21127f0c2131035 0x82c4464bd197a2)) (q (w 0xf7473b4fe3915e 0xf746b34fe587be 0x2f143014fe787be 0x16fc2e08dd71fd3) (w 0x82c7f04feb893a 0x15c44494fe197a2 0x218a7f7c5ff1fdb 0x26227f8c97b0aa2))) (q (q (w 0x18027f9c8850306 0x152c7354ff58b86 0x39ae5238a250f7e 0xbfc1d88f4306d5) (w 0x3d0e1498acb1c2a 0x9ba7fbc2931521 0xb345674ff9864e 0x24942a58928959f)) (q (w 0x25e42a88860924b 0x35c417983629ff7 0x106c1c58ac90c3a 0x106a1b1cb610076) (w 0xf4c49443918722 0x1f1c36f829f1102 0x1b3c3fd8803101a 0x26e44de89c10d1a)))) (q (q (q (w 0x383410482370482 0x3ffe56681f29ffb 0x22a4800c8050e72 0x18c44dc8e0d0da2) (w 0x82412e80c10cde 0x337c26950038126 0x206442e884710a6 0x3b6c08c812710b6)) (q (w 0x1f1c0fa81f30dba 0x1fec4018739101a 0x25ec34686cf100a 0x26fc45489bd1382) (w 0x24c7fe9003049a 0x1944179865b0606 0xe2c564861d1ae2 0xd8c01d841b06da))) (q (q (w 0xe447068b610412 0x7ec73e41198d82 0x3a041498acb05fe 0x27020fdc4170c3a) (w 0x3bc0fa8e2f0e5e 0xdac32881130296 0x23dc1d883b30cda 0xbfc04980c1014a)) (q (w 0x3a047fb82931596 0xec0fd861d04ba 0xf8420b83c10412 0x4c4735414b8232) (w 0x38541d8836b1bb2 0x1874740829305fe 0x105c1e082530076 0x52e08c814b07c2))))) (q (q (q (q (w 0x265a0fdce571591 0x3ee465c4363997a 0xd8a1c8c99d138e 0x82432883910482) (w 0x1ce40fa88a689a7 0x16d4623472f902a 0x2182423c6e30dbe 0x17cc25d84b71566)) (q (w 0x25e442388130f8e 0x19441048997114e 0x19441c884d31376 0x38341e082091592) (w 0x46420b814b164e 0xa4c72e8aca89a7 0x8dc1f783f31ae2 0x1b0430e84d3049a))) (q (q (w 0x46420b814b0076 0xf041b1839089a7 0xd8e3608ac90ca2 0x22ec3d881791e61) (w 0x355408981310efa 0x38541b582bd0126 0xe461e082ff060a 0x5b242ecf4100a1)) (q (w 0xe4414c885d06d2 0xd041a783630a86 0x2c9c56482f7080a 0x134c129823d0492) (w 0x105c0a5803b0d82 0xeda08cc2090232 0xc0c14c83611aea 0x394c6b882c105fe)))) (q (q (q (w 0x9641228b610836 0x3d0c740414b8c3a 0x964122814b082e 0x1b04694414b8c3a) (w 0x1b3a1b0c2ff05e6 0x22a44de868d2002 0x24c4e089b91fe2 0xa6c179865b0606)) (q (w 0xdb46b883611cb6 0x8245b0841b1ca6 0x52c30e825704a2 0xbce08c82450076) (w 0x311a1b0ce5d0609 0xd8e37186df0b5a 0x1cbc39c8ebd1db5 0xd8c6de4391902a))) (q (w 0x26441c43638dbe 0x229c1b18391076f 0x341c3cc43639376 0x1b8c36f859f0d1a) (w 0x723 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(22,109962371203209),(28,14564114486),(29,174),(38,7822338328240803946633),(41,50780788066544879878111366),(43,117660227911766),(49,703177750375228977241928114187),(50,11843327642267988451354),(65,58337054090517623562469515),(75,82209907429036953385967623),(87,534854176828936409132123234440),(104,2535548817783202240660741470543901),(110,282270278373146871828672757766),(116,8634062599486860058762),(125,15385102504420222361626),(127,123324084749819053097779250),(135,954862089062776981),(140,623996742129880821210642047137),(144,1013428124329910414),(150,118477903405421912725274630),(159,7158160953350030549130),(165,8301904130714000285857),(191,129207784546474),(198,122407096840672632358789126),(199,2434136759790973803798492227059736),(216,837756402579759239),(217,344403975213171013160794052829561970999452),(219,981886983952621703),(231,121508115734677),(238,121508719665298),(246,916177787583101432530488442964),(253,9298276034515498795176),(304,80273610948643),(309,873790146729820294),(310,873792345753075846),(311,873796743799586950),(312,124804368777350),(316,14905419600110310195234),(317,873791246241448070),(318,873793445264703622),(319,873797843311214726),(326,107214464712872),(328,161630893957126),(335,106394769987741230205435936),(336,1035927981128999046),(343,1013397337870123150),(351,163830185680906),(355,846779545893945483),(361,6862972516324592582815),(362,8633923006042299809964),(363,1053944579131539622),(364,1053944579064422538),(377,623996742129835773669160706209),(378,41875144472763757057525538908229812372),(398,11289920813158069854226),(399,11289920815357093109778),(400,8633945524040772264110),(404,1094477526070542490),(406,1089973376620331187),(407,1089971177462849682),(408,1089973376486105234),(414,297140974714950986839901093945),(415,126034796609696959604080660),(416,12953493683),(427,139103993299061),(432,467997556689711898243825385616),(433,188590895032129507640548588875213138600615150394769440),(447,11806208973589042167833),(451,693282995252667918627511648273),(454,65288746582760457151651976),(456,63143238685186380719965445198768341052),(457,1121502422705299616),(475,126453501124623),(493,1000293334364073782189368819741),(512,1135012671898730652),(513,76473561164692741804105885),(518,129207784661197),(519,11806479192865622130736),(538,1715924790516842528),(539,14794739153262386675778),(547,9335142492817742848157),(556,117661167575174),(557,126457260597382),(565,128452205653182433972502536),(570,1933513),(574,1049431081818857606),(577,247615514018863101733507317766),(580,8302021236950171861131),(582,119860459298954),(583,128656552321162),(584,8412710713539151020189),(585,9187505493132220842144),(587,121510599196866),(589,117570471193471488694116358),(590,8412728728487013326993),(598,138554170474668),(604,871613154393549479221185921039),(632,7505328435577908255056601729613842),(633,117570471175457090184601610),(634,846853145309220565352855535686),(641,1094495670428213395),(642,995415378779332754),(643,1089988771796639890),(644,1089990970819895442),(645,8412584596254762442891),(646,6369444191265729078415270944890930),(648,1585333595798208585),(658,1013412731167154318),(670,1058449279075868826),(671,5030641769895663112414069523923122),(675,122408203798455938494070850),(686,777520042879117319142489129015),(688,29319845736440270149992480),(693,12987070831177098764368),(695,1013416031648391321),(697,9187505488733100589209),(698,76473745596118426715701408),(700,136902150979737),(701,9150634522432981614804),(704,7895994680903249608720),(711,9003105606939358675099),(717,8117553797862142460051),(724,9335169527061367455956),(729,13873572905823675023432),(733,2028478672963555933725056765018140),(734,106115489833105),(753,1135030266232520860),(754,1139539913039519898),(762,1121502422705283232),(765,986375739837407374),(772,2900067),(774,9003105586046356021395),(775,1859799),(776,16242262243),(782,229),(787,6899902026121131114550),(790,1058470171877130378),(794,197919140020264),(800,1117020816129196200),(801,129204361478283),(810,200118431744044),(814,1139539913509396685),(815,9335169527061300125869),(818,1135037413930401964),(819,128108608217230),(829,13651113095329869389874),(832,136355885244596),(839,13872496542212319518776),(840,8195009592078595277545054084071458),(842,75264044999730357515862176),(845,297140974714950986839901093940),(846,1139512972722692265),(847,1139547611231781052),(850,626472924218563573681246240962),(852,66801121396443998319747208),(853,138554170466473),(854,1117027414004367540),(855,134706416558269),(869,206716307021912),(873,4612203985716957085783),(874,1715985815358570584),(875,16980582593),(877,106390084339080283384422432),(883,106114214781081),(884,13872514559911175979064),(891,14351864145614343323654),(892,990912325216264334),(893,14499438098204019736582),(894,14647012050793696149510),(895,14315123789751604543522),(896,14942159955973048975366),(897,15089733908562725388294),(898,15089887040847405711394),(899,8043744255183340355613),(900,309521584070576447955929595929),(901,3514655),(902,3547451),(903,1860050425496748082),(905,3350797),(906,3481873),(908,3219733),(910,3350805),(911,702640713217089569),(913,3449113),(914,3514649),(915,3547417),(916,3416349),(917,3514653),(918,3547421),(923,9150593972441799458873),(924,3547423),(925,14499591230488700059682),(926,14647165183078376472610),(927,37783211944482009621430304),(928,61479310120983581664321861974965420066),(929,990912324880752787),(930,3186983),(935,490934143778381834),(938,3186995),(940,106664037671058),(941,3219811),(942,2892087),(944,3449143),(946,3547447),(948,7084252339176946802719),(951,3350841),(952,3383611),(953,9039931536143424225474),(957,13872496542762679066649),(958,711649014735487006),(964,3547457),(965,9335115476168250974402),(966,2028448957264014187361744988487686),(967,4464548965583463874585),(968,1693483210384277560),(969,14942313105852063088706),(970,126453636219014),(971,15052993570294320398402),(972,1089951383434608754),(973,3383631),(974,106115221397649),(975,3481935),(976,3187027),(979,3383639),(981,284755528881373903497283764246),(982,3514711),(984,702641815480746012),(985,3383643),(986,2842911),(988,3514715),(990,8412728728488422949024),(991,1116972981198831736),(995,3514721),(996,128652659474566),(998,15705358563),(999,2040035),(1002,472917545977176070),(1004,1859767),(1006,1666526483470770226),(1007,8670960626972128403595),(1008,222108664299564),(1010,1139516821147582617),(1011,26296350451642499535708185),(1012,977373487780929670),(1013,3416435),(1014,3449203),(1017,9335110972568355045570),(1018,123709823385745),(1019,436897544447148049),(1022,1761394),(1023,9335115476166841483452),(1024,222104033484806),(1027,11585118278274758623261),(1028,1026919683100868776),(1030,3416445),(1031,11806208973589243494429),(1035,3383667),(1040,14832763085),(1041,9335142501614104477897),(1059,7707939644313202626611048220467260),(1060,684627416971264024),(1079,15906463915),(1096,539798683541831705747122258066),(1097,8412728728488221622432),(1112,1139516821147566234),(1113,29319845722928921511723030),(1115,450658537199416747288189943862),(1117,837749804301860922),(1119,864771402066083904),(1120,4464634531228745654297),(1121,1292583676697788442),(1122,75264044999732556740444320),(1123,963869287847886934),(1125,981864992377716826),(1127,67706967152371988312326240),(1129,1288047087694561297),(1131,29319808829440772280672285),(1133,87971601694747),(1135,8296213655892576140887563882840074),(1137,1135006073687965820),(1139,1103515515208163498),(1142,30225064149931420949954570),(1144,10588994098295986184221),(1146,1589839395187032124),(1148,1139547061408727245),(1149,37782916796570231252451357),(1151,73148646149317537614151818),(1152,73148646153823890047664332),(1157,75264044999732556069077149),(1170,8265105217604838694970),(1197,8117288055794293702795),(1210,123709823377553),(1235,128654941454504),(1241,76171477310752275358351477),(1252,1026942225639678146),(1253,3383583),(1254,2629919),(1255,1445673074652561430),(1256,1117019166458708057),(1257,10551947470165694996502),(1258,29319698112935438443741216),(1259,1292568830941724704),(1260,3449209),(1261,1697892797673570336),(1262,8412692696941886718105),(1263,26599578134303431016497166),(1264,819754099772031030),(1265,36574286124865180886564896),(1266,12986944725439260139551),(1267,2892063),(1268,3088695),(1269,309517654212968340240143351840),(1270,2892091),(1271,68917073743779359821660314),(1272,1544801200426909752),(1273,1058448728514674830),(1274,1058439931279917086),(1275,15839617219),(1276,10551947470165694996494),(1277,1008911880251637793),(1278,8965991420966902775942),(1279,1013406134097330321),(1280,282280554095039643588122443794),(1281,11437526296992653131814),(1282,129204361732235),(1283,10551974489564368805902),(1284,2629947),(1285,309514328670813196232205615135),(1286,1013416029701980302),(1287,8154325639884241059904),(1288,128108608217258),(1289,139103993348298),(1290,4612208486017445355549),(1291,19647258394216945615552526),(1292,10588976081698453446681),(1293,1013424278857834649),(1294,7896075762190894997590),(1295,106114214789273),(1296,968361891486441614),(1297,968361891486449817),(1298,963850593868234838),(1299,8302003194510626160776),(1300,6715330995444975190070),(1301,13688047119174080364604),(1302,6973580914923319853086),(1303,2892097),(1304,1445708812874547232),(1305,123709555286176),(1306,29319845686869884500394006),(1307,1013428677374058641),(1308,1139516820744831129),(1309,2842939),(1310,3416379),(1311,2580767),(1312,37783211917454912755327005),(1313,29319845686888028321480733),(1314,1134987379708313724),(1315,1008886590141939808),(1316,6862904954082770862138),(1317,16617053857904990317674203731435069449),(1318,9335079445721964413122),(1319,139101174341792),(1320,878304192523108507),(1321,14765744323),(1322,3383607),(1323,16712040679),(1324,2629943),(1325,2810167),(1326,1292563883072208918),(1327,16980418780),(1328,3449175),(1329,2810143),(1330,26599578080260235488083990),(1331,3088727),(1332,10588822942266880737311),(1333,7896026205551691227270),(1334,819735405792378934),(1335,9150548936445525671993),(1336,9335079443522806939842),(1337,9150593984536427307062),(1338,2892119),(1339,7121285487298574753916),(1340,14315123807345938333762),(1341,106114483224733),(1342,16980418748),(1343,8302030243596516425758),(1344,788217906391629963),(1345,720663361889706131),(1346,842261101920067731),(1347,106115422945453),(1348,1139516821147631770),(1349,29319845722916825407553568),(1350,986391133402873998),(1351,8264983612170240573536),(1352,129205167055014),(1353,788217356300238987),(1354,842269348257251467),(1355,1062978718233223343),(1356,7896026205551489368087),(1357,139103993389225),(1358,1094504467595583658),(1359,986376289995899027),(1360,8302030243598127038518),(1361,3416411),(1362,2842967),(1363,1544785255830536218),(1364,123709823778905),(1365,12765664863547799822362),(1366,16980246733),(1367,123708011643033),(1368,123708011634841),(1369,26599578080260235488075790),(1370,76472970819351583693226144),(1371,1134992872366907451),(1372,1035930179346112573),(1373,1139544860908757171),(1374,1135035759427330109),(1375,19647110820264355939139598),(1376,139104932315166),(1377,12081004712),(1378,8265123215508995563547),(1379,102816082436235),(1380,136355281420456),(1381,100617059377294),(1382,1035930179481075739),(1383,4766925864093507155963178305028264),(1384,14362820694),(1385,1089975025887764626),(1386,1135030266030686301),(1387,129206173802669),(1388,1116994424628682904),(1389,544759813427198308464242081834),(1390,1135035761374363817),(1391,716158662750707862),(1392,968361341596418201),(1393,8080646800016091431062),(1394,1116998273120780461),(1395,118761685803158),(1396,37783211921949166198521888),(1397,8929215044004330766538),(1398,2332704912893443004169322554933273),(1399,3039543),(1400,65289669010057027776749704),(1401,9298010295746184970396),(1402,1026937277300359313),(1403,933974),(1404,102816753819802),(1405,37783396497499936803749944),(1406,37783396497499936804012088),(1407,869282149794267286),(1408,52174511276858908223245567086349860904),(1409,66801195268999683409158331),(1410,203543699298603833271004418297796624095009789440016390),(1411,1693481561117065272),(1412,16242229475),(1413,9298275992726473170974),(1414,3088755),(1415,109110167356652005697847362),(1416,983126),(1417,129757875871889),(1418,1117021363333701687),(1419,8053997654),(1420,828762947891413043),(1421,13651153631026661179442),(1422,8265127720761850642528),(1423,4464580488031405129753),(1424,1441255788969918496),(1425,1116976274834137143),(1426,19647258443765338347929626),(1427,9298028310144627318940),(1428,8929066404872709161106),(1429,3121467),(1430,129207784136843),(1431,15503794321),(1432,74961665682618988334882871),(1433,129757406134416),(1434,129207784038539),(1435,1589837195895308344),(1436,139103993348266),(1437,129205167054990),(1438,11806479192865622130720),(1439,139104597401820),(1440,7084261359569871495198),(1441,819708464468508697),(1442,1116999922856960055),(1443,13651108582383788974135),(1444,986376289995833483),(1445,6490985149463174725240367836741664),(1446,544757696257681158551681302668),(1447,1053962720066658451),(1448,1117027414004408500),(1449,68916704763853643288092819),(1450,990912328639144083),(1451,139104060407989),(1452,103915594293390),(1453,11585073225236054728730),(1454,3652752582862803386374),(1455,1103514963975757970),(1456,106115490046121),(1457,129757875929289),(1458,1040455772024938535),(1459,1135026963334570077),(1460,14698438810),(1461,139103993274569),(1462,1693488158186602552),(1463,1013416029702013078),(1464,1139544860908855483),(1465,1116998270905163831),(1466,1094495120404078731),(1467,68917073748282960992985282),(1468,7084252354570109820987),(1469,8412710712439907877058),(1470,8412728726839155589314),(1471,1013430876397363357),(1472,9187505493132019597506),(1473,1704045),(1474,8412728729038447247554),(1475,13872496542762007986201),(1476,1058442130840871051),(1477,12953493664),(1478,1026944424327389378),(1479,720663361889640587),(1480,123709555318944),(1481,9150598488137598763160),(1482,1013416029701955726),(1483,123709823721632),(1484,139104060383445),(1485,626468995025182371654363488401),(1486,1013412731167121555),(1487,1139544861244612796),(1488,564566551271195428713596698780),(1489,3579078226246335963158),(1490,1053962723422060682),(1491,10551929440923711389721),(1492,8597209675625615868073),(1493,309504657042854804172140847118),(1494,1292566082363932698),(1495,123708816728209),(1496,139104597278893),(1497,8634067138824709439682),(1498,16926990841650492131688462),(1499,11806479192865420607517),(1500,36574286084320138514333728),(1501,1013424827337719824),(1502,96218408804487),(1503,16711999696),(1504,436896997509955606),(1505,869298094524833945),(1506,8412728726838417309849),(1507,860241),(1508,134702725243050),(1509,1292586425275514912),(1510,981886983818403975),(1511,10551803340134145040406),(1512,5829873772406635765784),(1513,62871522074282909435568268),(1514,12765709902292852490266),(1515,29319845736440270149648410),(1516,900821639964467334),(1517,716156463458951310),(1518,986376289995956366),(1519,5866758253904959512718),(1520,5866771764703841624203),(1521,26296202859679909463449626),(1522,16926990841650492131721238),(1523,29319698112917294823981078),(1524,26599578080272879938953242),(1525,1585333595798052896),(1526,1139516820946149533),(1527,869297544769020057),(1528,1139516820946133145),(1529,55918722804413952234209420),(1530,557137701925101506208675774598),(1531,4612122915974116999197),(1532,4021768552223655608364),(1533,128106058031264),(1534,114362162684064),(1535,75264044999739153810210976),(1536,1544764912113598486),(1537,29319845686869884500393998),(1538,10551929453568162258970),(1539,846779546028187787),(1540,36574286156395326617550880),(1541,11806479192865622065184),(1542,8929070911221921120426),(1543,8929282601297611768013),(1544,75264044999739702894657693),(1545,1013428677173059743),(1546,3039575),(1547,15839371409),(1548,1058466323049701515),(1549,1139539913106366621),(1550,11437373169657520209951),(1551,1139544312226996437),(1552,7895909072372920229905),(1553,1139544312227045589),(1554,127005338361991),(1555,12953518141),(1556,123709354016928),(1557,1933417),(1558,136905037242576),(1559,36574286084320138514137113),(1560,1288047087694594065),(1561,1139539913106530491),(1562,12952510521),(1563,1062978719844114637),(1564,106115422855328),(1565,15772483757),(1566,63145348291007673556275872826944610333),(1567,76471679376105446244032636),(1568,129207784521837),(1569,8523422706478140170434),(1570,4612122915974116933661),(1571,9298248970029465772060),(1572,1139544860908806301),(1573,12618009843415447429145),(1574,873794546387083410),(1575,12765709898993713274909),(1576,720663361621205127),(1577,139103993299125),(1578,65288746528717261354746001),(1579,76473229105300411766177986),(1580,15772483789),(1581,309514329630174497402702397472),(1582,10551785325185745502233),(1583,11806461178467179749408),(1584,8670987639222433071242),(1585,31737992437986521172475938),(1586,7626953570371634206016490371997718),(1587,544759207414955676838149693580),(1588,9150404801458388541468),(1589,30225064172449968842620944),(1590,15839584425),(1591,477896845173195353846318374943),(1592,1933393),(1593,15772287149),(1594,846779544618852499),(1595,9335079443521531822237),(1596,9298276025712023183453),(1597,64383048328715367900954771),(1598,1585396817716805664),(1599,14020088512500852293692),(1600,36574286124867380446691360),(1601,15839502541),(1602,9335169527061367455961),(1603,11806353092076122865689),(1604,8265136760399987286172),(1605,4021732510230617849890),(1606,16980467944),(1607,139101174235293),(1608,93696068076206599713513494),(1609,10551929453568162258958),(1610,8357145076113027251948350610014240),(1611,1117015867454570701),(1612,86441553801713007995387935),(1613,106115489849501),(1614,1094477525197996179),(1615,12987052816778589241376),(1616,990912328840200339),(1617,12618090910408166268950),(1618,5903674262249538740366),(1619,12618090910408166268998),(1620,309521584070535900715876286496),(1621,284753715345052483775252078606),(1622,824246703410593939),(1623,15772287181),(1624,16926990841650492131713038),(1625,1139544312226742453),(1626,869295894763380881),(1627,1103488024195801248),(1629,37783211944479808718897181),(1631,37783211994024354570240032),(1632,12765561280206010277917),(1633,116009685147786),(1634,6715340009785081954320),(1635,34760011924706101771681818),(1636,846779546028163211),(1637,6715331001493094449206),(1638,136355214311597),(1639,1116992773347090489),(1640,1058448728716075162),(1641,873792346357121158),(1642,7158106907954941935754),(1643,14020088505352482938909),(1644,1117021356958621783),(1645,871585959133831136440144814112),(1646,450658839430619424624453533712),(1647,123615100291544634567647238),(1648,11806479223652350337056),(1649,14020088496554242416693),(1650,114859759342597481028821024),(1651,37781330205425513064038426),(1652,8412728729037172129949),(1653,986403780672577695),(1654,102816485294234),(1655,106115020071065),(1656,14429896758),(1657,13651153631026661310546),(1658,16980467920),(1659,124825834040728614888726610),(1660,16308944950),(1661,96218408689799),(1662,12214517814),(1663,3579078226248215027729),(1664,114852565094406981989965883),(1665,828762397732241462),(1666,57128423418805974448898184),(1668,12953550881),(1669,9298203951079246626987),(1670,127008626122806),(1671,869295895300276381),(1672,7121294492848293650486),(1673,1049465169229701254),(1674,106115221414033),(1675,127005338452137),(1676,103366643761299),(1677,544755278406032920444406988938),(1678,869296444452053046),(1679,10551947455322220896270),(1680,711654512695975969),(1681,76472970792326687394119834),(1682,64683988425928083304095761),(1683,873804443132616861),(1684,136355281420461),(1685,1697920838911410258),(1686,1008921229120831632),(1687,9298023808193931870364),(1688,67707778714526292569571424),(1689,873796744135131270),(1690,986406526632845459),(1691,8929066404873044705419),(1692,7158124910807975280774),(1693,76169447916705336953929884),(1694,11806208973588706598929),(1695,968376734960574611),(1696,968361341193633816),(1697,9298212983018318323883),(1698,76473561110659443088392348),(1699,111829918476942290041921591),(1700,11437499272096421175334),(1701,15532721526545035624504),(1702,986404327542382734),(1703,599229175598864247485581377675),(1704,963870386017198219),(1705,1089992620221554834),(1706,6973707030560253272199),(1707,12617969311018801094687),(1708,106114214731921),(1709,842261101920100502),(1710,12987070831177165439005),(1711,129207784284330),(1712,67707520608722000353173535),(1713,26296202859679909463449614),(1714,11031450212346624032774),(1715,1089970077414260850),(1716,837768498281513018),(1717,788217906391597191),(1718,788217906391621767),(1719,986376289995923603),(1720,1026919682832433320),(1721,299616249703458678613349761050),(1723,846779545692659851),(1724,873801694353678506),(1725,873801694353678509),(1726,133055739748507),(1727,810742502202261534),(1728,864790096045736000),(1729,7084337941660231131200),(1730,7158124925652993040530),(1731,986399381686542483),(1732,8670996655217579475082),(1733,102816753819818),(1734,101716571013289),(1735,87421443252359),(1736,76473487157030168680571050),(1737,65289410570967669760229511),(1738,139104865796269),(1739,1139539913509036205),(1740,1013397337601654926),(1741,138555177124009),(1742,783712107270774817),(1743,123159598211216),(1744,1044960472976752834),(1745,8486335539904760856735),(1746,968361891486474387),(1747,8301958174457740894356),(1748,788217355763310608),(1749,788217356300238983),(1750,968370137823658119),(1751,579422135007155613641502441606),(1752,8080642281020750913695),(1753,309521584107469915760302956561),(1754,37782510941183411468107802),(1755,986391685037899935),(1756,73146948904731627220058258),(1757,9298248963432396005392),(1759,8966104026349072146571),(1760,76170628652458287555674268),(1761,51989713904173907562283144),(1762,8670987648018593210506),(1763,1058470170803527855),(1764,68915893012529461171970218),(1765,136902151053472),(1766,9298203951079246626982),(1767,127005338222727),(1768,96218610016391),(1769,56523923683067255363608606),(1770,6457072074813548388382),(1771,8412728724089973784721),(1772,11745288327),(1773,76473265980763713637466300),(1774,129207784300717),(1775,1058466873409249419),(1776,1053944579802652841),(1777,65289410570967669760229521),(1778,139101174456504),(1779,15503990985),(1780,16980189357),(1781,1049465722005479594),(1782,7490215850328657715346),(1783,1139547607875936425),(1784,8412728728488490205378),(1785,139104597401788),(1786,36574286124865179275755537),(1787,106114483200145),(1788,9298140884736309698590),(1789,8744815164959368052930),(1790,9150422813659485626426),(1791,9150404799260976144438),(1792,1008923974476701785),(1793,1117015863091470423),(1794,1121502422637977753),(1795,5829855740962542395422),(1796,106115154387104),(1797,8080547694432385982598),(1798,1117015867252736089),(1799,1053965472469549145),(1800,8929233021562488823895),(1801,139101174431917),(1802,11745411211),(1803,9150611985191109255341),(1804,941344690761965702),(1805,7121294485151041167390),(1806,123708548317337),(1807,9187347845151808798750),(1808,127004197142558),(1809,34760233285634986286137366),(1810,1540279456910983183),(1811,1062978719844090060),(1812,102816082550923),(1813,846779546430816403),(1814,58639839069350577686372486),(1816,716156463526002742),(1817,896308694488260742),(1818,68917073739262014017216666),(1819,68917073721255315042222240),(1820,65288783476248604570755208),(1821,76473598022154291630325941),(1822,129204361732238),(1823,1053963273782313164),(1824,15235178663),(1825,9298167906338033598497),(1826,120410617364573),(1827,9150454358654328348824),(1828,139101174423733),(1829,1134986279256858705),(1830,7895909108658951888924),(1831,1067481767030939814),(1832,130305752514731),(1834,68915893008023661850230952),(1836,119860794843274),(1839,824246703410618515),(1840,7084252339176946802713),(1841,873794545380376715),(1842,720663362090942603),(1843,788217906391654539),(1844,12802603403636021887036),(1846,76471679385112646035685406),(1847,824246703410593945),(1848,9335110971466762797228),(1849,114852565094406981989916701),(1850,4624869764775942602002249773301894),(1851,1116991675178483832),(1852,846824135148410040490903928854),(1853,9298249001915302977622),(1855,129204361732262),(1856,8412584596256037658792),(1857,1058470170803527819),(1858,129208187379883),(1859,139102986281117),(1860,1139547061408465069),(1861,68917073748281861346967709),(1862,124806650757288),(1863,8412557571359201657000),(1864,1026919682631073959),(1865,9150566931049000927325),(1866,8929206002164486258781),(1867,9150404784419448447030),(1868,9150675031733708955702),(1869,9150548930945954291766),(1870,1058452577677959343),(1871,12953518113),(1872,8080547705428576125083),(1873,9335169527061367193780),(1874,103367622207080622914215958),(1875,1544798451580682290),(1876,120406858768467),(1877,1058472918575866025),(1878,123708011520153),(1879,11437499272096421175318),(1880,8375664084311025746090),(1881,1139513522210095258),(1882,810742502202212376),(1883,1026919682631098536),(1884,96218677321863),(1885,981870484633411611),(1886,86446239585456102966550542),(1887,98967590600839),(1888,963853886832238615),(1889,98967590600843),(1890,3039519),(1891,2040042),(1892,1008905284121591904),(1893,1139516821147631786),(1894,1139544861982597307),(1895,98967791960232),(1896,702645114417979425),(1897,11744403495),(1898,544755279439118145865691332752),(1899,106690950599791403847639062),(1900,711654509138894875),(1902,963870386016215063),(1903,1008885483583037465),(1904,1053948428026060816),(1905,1139516820879220896),(1906,29319845722928919699783711),(1907,10551803352778528759833),(1908,106115489849489),(1909,720663361889624199),(1910,11806208974138932191257),(1911,11585897383967863488556),(1912,1819518574713471015),(1913,197919140159528),(1914,114910240563337),(1915,96218677239953),(1916,1013416029702013070),(1917,122408351372412926619615298),(1918,11806461196059701379097),(1919,12550774955),(1920,8744630492082120007850),(1921,123315045737123898500644930),(1922,1058470171944239243),(1923,8301877102517555536017),(1924,117661771554950),(1925,188022327369750),(1926,161630893957143),(1927,123617129618052973334986786),(1928,7896048723000072126550),(1929,56825417187140972093513867),(1930,720663362091032723),(1931,788217906391629969),(1932,87421711687819),(1933,16309207126),(1934,106398090135931332912742422),(1935,15839535249),(1936,15571099793),(1937,68917073725751215135105169),(1938,8412728714190879137937),(1939,1360014),(1940,319503),(1941,716158662683549838),(1942,1392806),(1943,127008828424359),(1944,18136064199188363872485390),(1945,106115489833113),(1946,11806208971938969419793),(1947,12765583798204147130397),(1948,963876433666711638),(1949,11745411087),(1950,11806208971389213605905),(1951,14020088509750865256508),(1954,20771215915288153484462606280588328994),(1955,16308748318),(1956,68917073743771113484451993),(1957,1049465169229701263),(1958,1585320401054203919),(1959,136904701354157),(1960,623979815212884694359401136284),(1961,104576695600647841765384221),(1962,96218677125259),(1963,711652309847171095),(1964,12654858277971051143182),(1965,16980467793),(1966,13960290473),(1967,1062978719373934731),(1968,8043492070650799079567),(1969,8043744286519219970071),(1970,76472675437228434505547921),(1971,981871590655615111),(1972,1103507265045233832),(1973,6863008500583537827867),(1974,76472675473257231524511897),(1975,55314186107630342338822174),(1976,113643491624268673533354039),(1977,8154420235271450837128),(1978,6973711525362110013470),(1979,4624926718783162843926515575586956),(1980,64684505060910222651138134),(1981,65289853400915678606860424),(1982,1012665177679264895597375979554),(1983,810742502202245148),(1984,111829881506892948957519927),(1985,138554170474685),(1986,1135035763588341853),(1987,127556302250144),(1988,6862891410292029530143),(1989,139104462839981),(1990,128655813476472),(1991,1139535513248047272),(1992,8043618117555973234715),(1993,106115489800337),(1994,106115221364881),(1995,10551974491763392094230),(1996,8264843959342521901073),(1997,8670956114573656211590),(1998,864774697848676383),(1999,711652310518341665),(2000,981883686357368922),(2001,711654513232846881),(2002,9150566947541339070491),(2003,9150422813660022513722),(2004,106394622395774242019573792),(2005,76472970675220451356410024),(2006,626455997486016870419141066920),(2007,7895891089862395871265),(2008,810742502202146832),(2009,54408008319310178454085665),(2010,1139516820207952017),(2011,871585959133813122041635364896),(2012,9298275991627162722397),(2013,106394769933672195751084064),(2014,1121502421430018193),(2015,711652313672720417),(2016,1035911483689214039),(2017,1089950282312065105),(2018,284753715345052498618726211606),(2019,986376289995858059),(2020,720663362091008139),(2021,1067478468093370536),(2022,9335115473969026138268),(2023,16980246701),(2024,626472622208429056065789198517),(2025,6862873421734660751393),(2026,11585046203638290464813),(2027,5608458783280471924752),(2028,74961702814824861019668632),(2029,9150548933144977547322),(2030,8043618171438351753274),(2031,8043492068451037167649),(2032,5829873772406635765791),(2033,9297870667660967288857),(2034,9150454359204419666040),(2035,8929093430319905046642),(2036,68917073689727917956006041),(2037,68917073739262014017183889),(2038,68917073743778260310032537),(2039,8412728728487013384345),(2041,1035947771532107803),(2042,1139534415481405600),(2043,1058448729051619497),(2044,7158178974346951868550),(2045,1035945572240924761),(2047,708171222568765808344977104910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229c269c3b71ffd 0xd8c1c888150e72 0x22b43f3893486c7 0xe464bf888b10ce) (w 0x191c1c883631375 0x194401d82bd059e 0xc0c59a80ac86c7 0x7ec1b0829906c6)) (q (w 0x2c9c5848ac905ee 0xbcc1e084170d82 0x91412c803b0296 0x82408c825104ae) (w 0x20cc7cc88a28233 0x38640b8414b9a42 0x2e2c76742f38c06 0xea1b0ce090076))) (q (q (w 0xd84144841f1c2e 0x260208cc6bd0232 0x17ba1b1c99f0a96 0x82c44043918b4a) (w 0x1f9e04c883c8e5f 0x210242ec5a51311 0x164a47bc8af0132 0x5e41d54cb989fe)) (q (w 0x82c4444cbd87a6 0x16b47394d0790ca 0x46636181189aeb 0x164425382450bc1) (w 0x1bbc32481b30d4e 0xe2c61986570392 0x3a3c7718eb30642 0x29f45848e891f5a)))) (q (q (q (w 0x46435e83e316c2 0x197c7fb8ace8367 0x6cc58489b507c6 0x365472a41b38232) (w 0x1af40d9432196c2 0x21ac10f881c8367 0xea21c5cfe117a2 0xb5a353c3c1057a)) (q (w 0x249449a4acf8526 0x138c12280ac96c3 0x192423a80c1094a 0x38546aa865719ea) (w 0xe3c1498acb159e 0x35c41b083211612 0x365430e8e490d7a 0x1b0408c81b30076))) (q (q (w 0x6ce1608eb68233 0xc0a190ce0b0405 0x31346df436180ea 0x190a1c7cb750606) (w 0xbc40294acb8142 0x2262567c30305e3 0x20a25bacf9d1f3e 0x8c46d44bd1845a)) (q (w 0x8bc4244c339b06 0x247c117884e9b07 0x4dc61982049b7b 0x29c5ed4dbf8412) (w 0x169421a8f3e97b7 0x385e2d387aa886b 0x3c4a12fc0a704bd 0xc9c1364e2f848e))))) (q (q (q (q (w 0x3dba724c3bd0776 0x6543d84e53826e 0x167c4594e558346 0x22ce2ce859909ca) (w 0x2e3c72bcbd110a1 0x59a72dc2091cde 0x80272ec105048e 0x394e424877d1ca6)) (q (w 0x21dc09b822310a1 0x1ac1048193040a 0x1da63b488989cd7 0x152c739c6c315a1) (w 0x64c09b88429cfb 0x3b6e024800e9d1f 0x77a771c2cf1e09 0xc9c1df4f05848e))) (q (q (w 0x8744354f13859a 0x165a3b4c7690452 0x8744534f3f8b9e 0x8bc7294f41928a) (w 0x5ac3f481669ca7 0x22fc10e877c8fd3 0x22fc6df8d829e87 0x68c0d387be9b07)) (q (w 0x39be1198e6e9b7f 0x3dbe4538e290075 0xefc1de8d5f1ea1 0x25ea7a8c2d11672) (w 0x22142d3817b1ae6 0x2c2408c8f51137a 0x33dc3e04d738d7a 0x301a67bc4eb0bde)))) (q (q (q (w 0x33dc2d289c107da 0xec4de897b0a96 0xc0c01d4f518d7a 0x3d441688b351f33) (w 0x1af45848f6f1ae6 0xea6b9c6c31312 0x10bc1374f518596 0x3c4c16683bf0c9e)) (q (w 0x3dbe2a5897884df 0x35cc584826f1369 0x26da6b9c6bd0076 0xe0c79a4fad9946) (w 0x24bc67f88389e6b 0x3eb40898a93114e 0x152c7dd87c10f4e 0x2ce47aa86c315a2))) (q (q (w 0x2c2401d89b5059e 0x2ab42244cff9ae6 0x23b613288ec955b 0x3a2267fc6bd19fd) (w 0x39c67388b3905de 0x3eb634683c90869 0x3eb45224fbb9376 0x3eb645f88bb0f32)) (q (w 0x24bc2a58fbb1289 0x26dc6b9811915a2 0x192447c848c9ae7 0x129c2464fbb8cae) (w 0x3eee3248fbb1fc3 0x33fc4da8d730cae 0x2e1a67fc6c31612 0x1af467f4d73870a)))))) (q (q (q (q (q (w 0x33247244cff9312 0x9bc2458d4e9993 0x4644a24e499e26 0xefc1b383069fe3) (w 0x346a7806f00ea 0xdac14981fa80eb 0x32a41df836d0582 0x1e544de832701de)) (q (w 0x33241e08ff10b2e 0x26f2193ccff16d2 0xc9c2cf873f0d1a 0x33fc5b48cc90782) (w 0x33fc01d80751382 0xc9c724803a864f 0x1cfa193ccff1612 0x1b0c1934d4f8d1a))) (q (q (w 0x152c3618978864f 0x1bac3c54327864e 0x166447c848e8f17 0x3fde30e878a9fe3) (w 0x1b0c72480751fe2 0xec5b48cc91612 0x32fa03accff064e 0x19242cc86510b3e)) (q (w 0x32fe2678826864f 0x1f6c3048d2b0b65 0x112422e8efb0fa2 0x26844d1879509fa) (w 0x353c34684e512ba 0x353c722892f0792 0xc9c245892f0792 0x26dc2068b690d1a)))) (q (q (q (w 0x26ec4a289b51612 0x39f408c8cff00ea 0xd1c55d432780ea 0x2cfc6298680868f) (w 0x11bc238816c88bb 0x165c22e89b488df 0x1e5222eccff064e 0x5e44548a9301d2)) (q (w 0x35c41a980f90382 0x393c149836706d2 0x187453884750dca 0x3fdc1e3841106da) (w 0x2da44a28931110a 0x1f2c39687890b9e 0x2cca074c59f0bde 0x3e609f8207014e))) (q (q (w 0x251455c8acd0759 0x3b8c15e892f01f2 0x1c3407486571672 0x173c2e585ef0f96) (w 0x2b442a5845d0b3e 0x2da401d8d950d86 0x4645848075064e 0x1d635e8cff0bd6)) (q (w 0x3a631f804d08fd 0x21da07ccfad1195 0x36d2149c94d0b6a 0x2914512832789d6) (w 0x26421a9c8cb0f32 0x19441e08589108e 0x193c3258d190902 0x1ecc406803b059a))))) (q (q (q (q (w 0x2d9c2f787c10f86 0x2cb40b983530332 0x26d43618f6f1612 0x152c6a7435380ea) (w 0x22fc51283d90b6a 0x1ec43618799148a 0x2cb41a981a1035a 0x26d458480750232)) (q (w 0x2c24596807486a7 0xc9c4a64367936a 0xb7450043279292 0x10441d583ad0706) (w 0x1a643e587890e1a 0x10d42f78d4f0c32 0x26ec62d83c90b4a 0x33c0b9892f064e))) (q (q (w 0x3e41aa898915a2 0x1d408c835306ce 0x3e61a98e7d0d86 0xa4c193c3d31a9d) (w 0x247c4a4894d10ee 0x22141ec8cba86cf 0x280416e83ac86d3 0x1f2c1c180d10e1a)) (q (w 0x259446c88ab1266 0xf646ae8c4517ee 0x186462386990d1a 0x66c1b389bb06d2) (w 0x5cc3ca80cf034a 0x3e473e8b09165a 0x4641aa89b506a6 0x33dc4bd40d180ea)))) (q (q (q (w 0x26f444285a70d86 0x1d43e4819d1312 0x1924217826c81f3 0xd4e32b8b39165a) (w 0x344584807501f2 0x2f5c275897a81f3 0x26f444285a70d86 0xecc7e643679312)) (q (w 0xda658486571672 0x17ac07c819906ce 0x3e6068807502e6 0x3e42a586c312f5) (w 0xd4c0cc836881f3 0x1d42f580f91612 0xd4c3e440f981a2 0x1d407c81ad035e))) (q (q (w 0x3eea07cc0d11612 0x1d44da8657165a 0xff20d7c0d11612 0x9b462986f30336) (w 0x1924694842f0b22 0x26d432b8b39165a 0x2c2406880f9035e 0x1d635e80750232)) (q (w 0x346118822f1031 0x82472d8137171e 0x3e472988be81f3 0x8240f58cad0402) (w 0x8a41178e8e81f3 0x8240358e6b040a 0xd4e11487b0835f 0x46403a80f91e81))))))) (q (q (q (q (q (q (w 0x21dc113882881f3 0x81405383678e3e 0x6bc6c180eb0322 0x46407c8f410412) (w 0x250a03ac03b00ea 0x26e207cc8a5043a 0x69465041af80ea 0x10d62808b5486d3)) (q (w 0x2a6222ec3c116b5 0x27a4757463f9eae 0x106020878c8d03 0x3142423c2251031) (w 0x4e45ed4a99828a 0x884115881a9573 0x211e42388429577 0x2e3e1ec868d15d1))) (q (q (w 0x5a622c4550a81 0xac42104c478456 0x55c07e8a4a98a3 0x15a42ff4a4b82aa) (w 0x328611f85fe98b7 0x2bca656c2450bfd 0x32ee210841f15b2 0x3f607e8313067d)) (q (w 0x211a189c6571c4d 0x88443a433f9576 0x2e2c1d24847909e 0x33de5b989049993) (w 0x206e10c820f1035 0x1ed467fc18b0b0d 0x18e44da4d2b93a6 0x216c76f88a29b07)))) (q (q (q (w 0x31bc7644db59f7e 0x266410e894698df 0x392610e893e9c8b 0x2282727c2311075) (w 0x39144544e499c92 0x17d61f785f49ca7 0x396e450820f10fd 0x21dc428820b1131)) (q (w 0x39f610a88429cd7 0x3a3e4a3822f10c5 0x28ca76fc2151275 0x273a7abcce90472) (w 0x177a776ceed022e 0x26622efc43f0882 0x8ac4194e4f9c9e 0x116a068c0d110b6))) (q (q (w 0x39244c14f6f805e 0x3eee25588209f5b 0x3f3668885bd1049 0x3b225fdcbfb0cd1) (w 0x3fc66e58a7b0bea 0x238a7fec4dd0c05 0x37dc471cd5919de 0x39f61078e7c9fff)) (q (w 0x236e11a80a711b5 0x28da800c9c9092d 0x3a3c4cc4a3789ba 0x400e04f80c69d1f) (w 0x2504440820f1145 0x29740f850058ed2 0x414099816894bb 0x402632b8474a00f))))) (q (q (q (q (w 0x1bfa644c43f1911 0xa0c1fe500b8702 0x403e1128830a01b 0x2502808c0a11e85) (w 0x5a72bc0d11cae 0x9647fe5013841a 0x15962b28a4c9ffb 0x258a80acccf0829)) (q (w 0x88443550178c92 0x39ae7358e7d108a 0x39f6446820f1299 0x202280cc17b18b9) (w 0xef41dd83250582 0x407614e8cfaa037 0x6740cc826d1899 0x40862b48602a03f))) (q (q (w 0x408e0ce819904e1 0x35e2812c2cb04d9 0xee2813c4110782 0x86461841d583aa) (w 0x40a60ad81de9863 0x40ae26e82430c05 0x2072816c7230f05 0x22b2817c86b044a)) (q (w 0x2252818c99d043a 0x2a5a819c90f043a 0x40d601d8a978cae 0x22461f188911d95) (w 0x1ffe53e86570ffd 0x97e100825f040d 0x405e219842f202d 0x201a40dc81b205d)))) (q (q (q (w 0x31fa817cd751656 0x300a595c3ab1656 0x17c225ac4bf096a 0x1f040f98c038976) (w 0x16243dd87b30e72 0x17d46b344b5896a 0x22522facdcb14f6 0x2e3231fcedd0c7e)) (q (w 0x14ea30dc4330c36 0x358c48a4a6394c6 0x24ba76ec979114e 0x29ea81bc88507a6) (w 0x29445b4503984a2 0x40f601982a0a077 0x35c281fca3b1981 0xc0a1cec39d0732))) (q (q (w 0x30327a5c2ff1e96 0x41066f283e30732 0x41041cc8a7d0365 0x6ce6f283e31bde) (w 0xe664fc89cd1679 0x5e469e89cd03e5 0x37be24b86029a7b 0x410626385a30be1)) (q (w 0x17ca821c17903e5 0x37c3c650458f8e 0x34c3c640df8a1e 0x1acc4e140d38a2e) (w 0x8040c887988a1f 0x1e365f08d8f0a2f 0x2f86051809f0f31 0x20f2823caf5018d)))))) (q (q (q (q (q (w 0x8a444482310f1a 0x874455822f10ca 0x3c643cc478d8412 0x20f43c6812f026a) (w 0x8c445588651112 0x1e3610e822f0452 0x82473280a911f9 0x4d409787989ccb)) (q (w 0x7460e880c4a093 0x1e64101802b083e 0x1e344a4820917c2 0x4124432822d107a) (w 0x29c47e504b9cca 0x20f482580eb0406 0x39948248865045a 0x2fcc7ca4e658412))) (q (q (w 0x27c101806917e7 0x89c432883d2092 0x82473288890446 0x2522732c78d1292) (w 0x204035883d17e6 0x359a5f9c83d10ca 0x1064825c39b072e 0xac0e880c5010e)) (q (w 0x3ac5f987990062 0x222441e88651292 0x74682584208057 0x21c1f990291969) (w 0x20f4444802b03a2 0x85c10d821110ca 0x25241048e651156 0x29ec0e8402b8f1a)))) (q (q (q (w 0x1246878d6683a3 0x7444444bf382ce 0x82410088ab0422 0x746015878d1292) (w 0x10625f9d04b17e5 0x7368258bf3039a 0x2fce0b489c90199 0x20f44448df70399)) (q (w 0x2524104821b0422 0x7360e8802b0f1a 0x6443cc80ab11f9 0x23f23c6c20500d6) (w 0x2224113883d17b6 0x7440e688ab0f1a 0x8120e6c02b0412 0x2224100819117c2))) (q (q (w 0x8b411188ab107a 0xac0e68865042e 0x3ff4674402b8412 0x74c06341cd8bfe) (w 0x138424b860083a3 0x8244b389ab039a 0xea0e6c02b1336 0x1e6421082b1177a)) (q (w 0x346c1f781911ace 0x2e4c293895b1daa 0x259c4d587bd1126 0xac4cd85f514f6) (w 0x73441e82131156 0x359a0e9c20910ca 0x17dc24b45f59716 0xac4cd896703a6))))) (q (q (q (q (w 0x74c7ab85fe83a7 0x73441e82131156 0x266c10489671356 0x25d20e6c8650056) (w 0x22ac41e84e11bde 0x7344448d07043e 0x266c104896710ca 0x20845e241cd8056)) (q (w 0x26ac301860103a7 0xac4cd820912ce 0x4d41794497839a 0x2a4181478d82d6) (w 0x256e82488fd1043 0x256c5068ef502d1 0x1e34825841f05de 0x222410688ab1d5a))) (q (q (w 0x15c42ff8ce90a56 0x125c2708b8d107a 0x8244b389ab1c3a 0x7360e6802b1336) (w 0x73e2ff81cf02d1 0x8944448e1d19d1 0x266c10489671356 0x20f40e689490056)) (q (w 0x13840e98602892f 0x8244b389ab092e 0x24620e9c02b1336 0x34731449786f2) (w 0x259c4d5849c8f1b 0x256e0e9802b1336 0x86445584af18cd 0x256c41e82251112)))) (q (q (q (w 0x17fc4b389ab178a 0xac4cd81d30412 0x82430081cd1292 0x74e0e9802b1336) (w 0x64c3cc8d6d11f9 0x89444481d30322 0x20f410c88ab0412 0x74e0e6894912b6)) (q (w 0x3c5c0758dd90f31 0xac4cd820913fe 0x8ac41e82151156 0x7344a481d310ca) (w 0x40ac674495b91fa 0x2048014a0d8bfe 0x33a42fb847b12b6 0x20f41108889141a))) (q (q (w 0x219410a88ab0456 0x266c0e6894903a6 0x26ac4b382090056 0x2040c981e0977b) (w 0x18046eb852712b6 0x20f44448a0d177a 0x85411582211156 0x7344a481d310ca)) (q (w 0x26ac104802b1336 0x1afc22d402b92ce 0x2f1430241cd8a82 0x8f410041d384aa) (w 0x283611c8d5a92b7 0x21425decca3127d 0x3bc5d24be18426 0xd9417f4c67835a)))))))) (q (q (q (q (q (q (q (w 0x299c5c343658596 0x161265acea50d1a 0x2e1a683c7a91546 0x50445f4d0f8d1a) (w 0x298c0fb4d5b828a 0x18f631e866e9cc7 0x399618c817917c5 0x14ea801ca5b0a71)) (q (w 0x2b044564c15982a 0x1ed63da858a9583 0x39d600780091ce9 0xbbc37a4e3d9c7a) (w 0x362c60646f58cc6 0x1a243ec853e981b 0x214408e89048a7f 0xbac17183ac9b17))) (q (q (w 0x333e6678cf685d7 0x23e267bc5c31201 0x375c30050298baa 0x93c2ff504d8486) (w 0x40ac55a504f8bb2 0x4440b450518486 0x176411c85fea0a7 0x2ad65198ab4a0ab)) (q (w 0x17f43728b631499 0x29342fc88228dcb 0x5400b4b638b86 0x1ad44a850578022) (w 0x11245388368a0b3 0x9fc27e852e86d3 0x27dc6ed452f869e 0x1294713505b8cae)))) (q (q (q (w 0x85477644a58c92 0x3bb616690269c4f 0x16f2039c0731fc1 0x160444f505d87c2) (w 0x10822c0c20f044a 0x37261668d791b92 0x231a82fceed0075 0xbfc68b86251876)) (q (w 0x308449e4c3b859a 0x32a610c3dd07ca 0x38aa830c0a50086 0x301c8308a251e22) (w 0x12415c8e5c9c57 0x35ec7168a251d6e 0x25446038d791c56 0x4184788866f12ee))) (q (q (w 0x2e741364c078412 0x25cc44f83031c52 0x21f4114820f0b02 0x254420f893d180e) (w 0x80a603c20920c2 0x160444f83030766 0x3a022c0c209041e 0xb343324e2b943e)) (q (w 0xad406682ff0966 0xf941f688c70092 0x38ac49e858110fa 0x8244bb8c0705ee) (w 0x107a15ac66f0cda 0x33540fe44b39c56 0x29c7148f2b060a 0x21f444f81951dee))))) (q (q (q (q (w 0x12cc49e8229043a 0x2b4415a84e112e6 0xad6104897712a2 0x25cc43e8f07113d) (w 0x16061178221042a 0x301e6c682b91a15 0x3a041ef83e30842 0x25dc2c0893d083e)) (q (w 0x2b4415a88570412 0x3ce443e42b58076 0x20bc118893d044e 0x160615a89731f5e) (w 0x38221c9c3930231 0x2ac442b49738412 0x25cc50e887d043e 0xe4c2c082b5105e))) (q (q (w 0x3ab442b43938412 0xf7c43e88c7043e 0x15c68483e11842 0x160415a882f0726) (w 0x38746748fee8727 0x227c69288ee8b03 0x20bc1c9893d0432 0xc40b442b5856a)) (q (w 0x20be1f48f788727 0x19ba42bc0bd1eed 0x1364066489f8c76 0x4140f044d98112) (w 0x446295811092e7 0x11ce220847320a5 0x25de16083df1af1 0x231a50ec03508b1)))) (q (q (q (w 0xbfa558c3dd07be 0xcba610c303207a 0x15dc51b4cd581ea 0x342e24e8a4d146f) (w 0x1bba692ca1d0609 0x2ce25e4c3e71792 0x17446214e09859a 0xab46314c43949a)) (q (w 0x18bc2368a1c98c7 0x18ec14b889f060a 0x3cc2c88b54943b 0xd0c512848d19a2) (w 0x2a446bc8033166a 0x5fc32789511676 0xb3468b88c7059a 0x12b2463c0571bba))) (q (q (w 0x1602715c6691e02 0x231c4bd45818496 0x3a8438348c792f2 0x29bc43e8cd115d2) (w 0x2ac44178343127a 0x260473d8d790782 0x25fc14182b512a2 0xb345848c3b0d66)) (q (w 0x1c1e02b88c70c22 0xb3438386571791 0x231c3088b091876 0x15e78d88ef00ae) (w 0x38aa383cb371ab9 0x68c056482f9a86 0x231e181878d189a 0x353a477c3970835)))))) (q (q (q (q (q (w 0x25fe4878a730b6a 0x21cc48c891d1236 0xfa41f28d709303 0x3abc3648d4694df) (w 0x1eec3b281291aae 0x13ac3db87ed14c2 0x15142a487968f6f 0x2cfc3c586ee9563)) (q (w 0x242448989170cae 0x2454359891a9793 0x334401b8d329877 0x328c4864d4393e6) (w 0x1dfc48e87a70b86 0x21cc1e3880f1952 0x91411c8905199e 0x318a715c2091236))) (q (q (w 0xdfc36882e585ca 0x2414667878f202a 0x246c42688b51222 0x1f144ec87cb0f12) (w 0x191c5994e2d8bde 0x113471682410606 0x17bc3e087a70a72 0x15c1048e2b121e)) (q (w 0x1afc10189191d36 0x129c2cf86b90d66 0x1ae4308862e894f 0x8fc667880e9c57) (w 0x35d448e4e2d8412 0x38b455a89191236 0x202c48a86b90d66 0xeb43b880390efe)))) (q (q (q (w 0xf1c0c18303057a 0x241448489131206 0x245a5cac90d172a 0x2e5431382071a86) (w 0x24525cac00d1212 0x44c6a18903094e 0x35342ce8207174a 0x2e540d286f90bf6)) (q (w 0x245a253c909001a 0x1c4183862b165a 0x29b448a86bf17ea 0xa7448a44a7894e) (w 0x129e43984a7060a 0x3a6402b84eb1429 0x1ae435986bf1232 0x17fc30189151542))) (q (q (w 0x240c0fc88730072 0x29b40d181a5121a 0x17ee25380ab0152 0x321237cc68d1429) (w 0x33042cf85ff0cae 0x243448c84eb122e 0x28545528ea4942b 0x28562bf891b1232)) (q (w 0x285427586f91239 0x246c48a86b91232 0x2e1401c8a32942b 0x244c50a890d13de) (w 0x285610081131212 0x28544818cd1122d 0x21344848d3310e6 0x8040a080571c62))))) (q (q (q (q (w 0x2ac0548a6d0bf6 0x1acc48a4a15894e 0x2cfa50aca151543 0x1a2c48e891716c6) (w 0x3a6c6678bb91952 0x1ae435989191236 0x8244848913122a 0x91448283c7047e)) (q (w 0x39045484b9599e2 0xbfa5fac57f1b8a 0x101c6af8d4d9c82 0x2fd448685970b86) (w 0x14f4668832301ea 0x240c1228917059a 0x17ec4398a15172a 0x129c05480ab14da))) (q (q (w 0x244c01c8f56894f 0x7822fdc4a71212 0x285668d8601095e 0x28525caccf91231) (w 0x2ac53680e30bf6 0x80c5408f170402 0x30ea2fdc4a70472 0xe42ff4bf59d4a)) (q (w 0x1ea455185870b3e 0x33e448c84eb17ea 0x2134089814500ae 0x2ac6b6890d040a) (w 0x17ec0b98ccb032e 0x3bb2253c4a70472 0x3bdc4828ccf01a2 0x1acc48b82cd1b92)))) (q (q (q (w 0x129c4848913122a 0xdb4687891c8bf7 0x30ee64d842107ee 0xdfc20a8bc105c9) (w 0x333c1178efd0da2 0x246c4398c3b120a 0x245448186b31e6e 0x2d0c45a89110bf6)) (q (w 0x1e2427584a7121e 0x1fe43d48aa30f5e 0xb964268bf50f4e 0x17cc70b84cf1989) (w 0x17ee6518a750412 0x21cc2d384bd0ac1 0x13ac10482370ac3 0x1bc41e08c8694eb))) (q (q (w 0x120c34585850b3e 0x343c3478b87123a 0x24444268ccf022a 0x241448d84eb116a) (w 0x4541198560822b 0x113422886b314ea 0x1ecc4ec8ca7122a 0x1f043e287890f4e)) (q (w 0x17ec27582090f96 0x17bc2678cdc822b 0x45610481150be6 0x454241cd0d1229) (w 0x120a08ac4a7121e 0x2f244c04483894e 0x3d42cb81d70d5e 0x14f466883c115a6))))))) (q (q (q (q (q (q (w 0x245c10484a70356 0xdb420d89048ac3 0x31fc4f183c10792 0x17ee48d86731d32) (w 0x17ec48e90091a45 0x242448985970b3e 0x1abe2f987c3101a 0x24742f2900906d1)) (q (w 0x2424489859f0bf6 0x243c2f987c3101a 0xda60558a29094e 0x16ca53ac6570b51) (w 0x247474c85fb161e 0x28a427e836914ea 0x44c22682070156 0x1abc27285370a6a))) (q (q (w 0x20343d389071222 0x246c3e289d90f86 0x1acc2b08903122e 0x8242f987c1122a) (w 0x120c253890f099e 0x19cc2988115121a 0x6946e78a6c86d3 0x24541b481a903f2)) (q (w 0x2f221b4c115121a 0xf1c4c08bb90d16 0x158648d88730ce6 0x34dc6a18c6711fd) (w 0x15822fdc1ab151a 0x2a842b0c905199e 0x29c11a85fb1206 0xda4412823b0482)))) (q (q (q (w 0x82408a890d0906 0x14c433984a71212 0x3ac6ec8a6c822b 0x29c78b8fc7040a) (w 0x2a6c32f89e086d3 0x19cc2b08cbb1716 0x1acc48b83a70a62 0x158608a84a7122a)) (q (w 0x28a453683211711 0xc864848d6f1ada 0x1abc05580ef1451 0x15840cb8bdd0402) (w 0x245448b86b30642 0x4541b48825099e 0x2f72190c4a7121e 0x21cc6b78d6d1452))) (q (q (w 0x243c1168227109a 0x2d245364561894e 0x21346b78d6d1452 0x20942b083211686) (w 0x454253890f06d2 0xda666582008643 0x1ecc25b87c10bd9 0x21cc2d38f37198e)) (q (w 0x158627581731996 0x15845408e310401 0x120c253890f1ada 0x1abe08a8321121a) (w 0x81410080ab0ac1 0x120c35782e50226 0x129c4878321121a 0x2d3c4864321822a))))) (q (q (q (q (w 0x44c69982e519a2 0x80c54082011452 0x240c08a89090c4e 0xb9448644838642) (w 0x2ac10285fb0226 0x14c433989090906 0xb961908903022a 0x35b445b86271501)) (q (w 0x454190890305ca 0x2e1208acb9519fa 0xc2c80542e589b6 0xc8620984110612) (w 0x120e2c98ded0b2d 0x2862253c9cf0821 0x396c49f456189d6 0x329c2758d068bf7))) (q (q (w 0x27042d688868c4f 0x24d41bc891e8d5f 0x252c107888a916f 0x2e841ee856e9303) (w 0x22ac0158c92939f 0x3e744a04a199232 0x2a36668803a94eb 0x18ba550c49f1915)) (q (w 0x23c480c445788ae 0x2b4e51f8cbc91e3 0x14e452dca5b1d5d 0x15445a1c11d161f) (w 0x3b343228eca9693 0x1ae433f86850f9a 0x3abc52c8b3c8f9b 0x2d3e1bc850e94b3)))) (q (q (q (w 0x2425c4c1290a75 0x32c066806780ce 0x2f260758c749743 0x2e5a123c2471bc5) (w 0xfb464d4bf58472 0x31d63e7864a9877 0x3712643c7c70be1 0x3c47b04ca79612)) (q (w 0xddc10a8cb081e3 0x5ac23d8b7a998b 0x1bc72c4b7b82ce 0x33760cc81de998f) (w 0x742168c2d11aed 0x94c06641d18392 0x4a45318c9299f3 0x341e753853699fb))) (q (q (w 0x229c4cb821710c1 0x228c10a8a749a1b 0x2ffa53acb7510b6 0x2ffe6748baf049e) (w 0x26d249ecbbd1279 0x350e5848bbd9672 0x26526bbcdf91145 0x36744794dcf81f2)) (q (w 0x367630e8e8091e7 0x10826f1c2cd0c95 0x152c6ae4ded847a 0x38b61048b8a9bf3) (w 0x3ada720c0991049 0x108272dc2b115f2 0x19147154e7b84b2 0xa5c31d8d170c5e)))))) (q (q (q (q (q (w 0x1d441864e2b98da 0x47429c430d8e76 0x14ea74cc54d0ea3 0xe7420d4ea78f4e) (w 0x2b4c5e74ecb8582 0x3b361d98ea095a7 0x36826c8c2871b21 0x2df46f84ba99752)) (q (w 0xfac6b34efd8b86 0x3c1e2a585ee9e03 0x3f2a5e4cbc9040d 0x26441f4f118c3e) (w 0x3cae79f90049e37 0x20a279bc39b0831 0x206c43b8899041a 0x39560d38e549e73))) (q (q (w 0x3cda164c2c91abd 0x172c47c4f5784a6 0x1e36008878c91f3 0x3c52161c2c31041) (w 0x3463348218466 0x3d865b48e3498cf 0x40027bbc2b11c29 0x29f46ed4f798c3a)) (q (w 0x3f61e580fc9bb7 0x34f2146c28d1ce9 0x18546314d3d841e 0x2d261be8b4898c7) (w 0xe3a239c47708e5 0x1104074438f8022 0x73609c81cc81d3 0x37a1a8c3510a5d)))) (q (q (q (w 0xa0456740df8852 0x1b9631086e48a5f 0x1d2525c21f1495 0xdc407e40758d8e) (w 0xdc6006838e81fb 0xd42074c4df01d1 0xb346af4351887a 0xe6c1cb8008871f)) (q (w 0x39d609a8daa959f 0x1a2256fc19715bd 0x163a29fc53f0866 0xf8c1dd8b710f9a) (w 0x1a262a58c808b1f 0x2d0444a47cd9146 0x3e761be8c809683 0x3bf27d7c2510bfd))) (q (q (w 0x1fcc5d94efd89ee 0x297c44984d50a36 0x299228dcff514a6 0x2d6420f4bb38982) (w 0xf8c53e8faa96b3 0x3e4675d8f909f57 0x24a208cc6b70231 0x1cbc42d4dbd9b7a)) (q (w 0x2cd459d472f9f46 0xd1c4044fcb9b8a 0x3d0450f8d0c9feb 0x1932686c9970412) (w 0xb14502866d1cb2 0x2cdc1c850018cb6 0x1964252866c966f 0xbd617a81e28cb3))))) (q (q (q (q (w 0x3af2805c24914f5 0x308275ecebb175a 0x340565015858a 0x40c44a55019800e) (w 0x40f65a088aca063 0xc4a45bc8b71205 0x11b427150538cb2 0x19bc3308af520c7)) (q (w 0x29ea832c42d0cd2 0xde459e50678412 0x41ae4ee9006a0d3 0x24da836c13301ed) (w 0x2ade55b887507b2 0x354e2cc8d530b39 0x1f5a4f5c3c913d5 0xce41ed475b8eb6))) (q (q (w 0x1924788864e87b7 0x6a40d288be9e23 0x162c51d83aea0df 0x2712838c4eb0632) (w 0xeb41d783c90632 0x41d67288668a0e7 0x229a74ace951389 0x2ba83bc9150252)) (q (w 0x894419404f809e 0x2be1b388811282 0xd9e1048a1f13f5 0x3c0a83cd0770a6d) (w 0x41ee2f785f30996 0xea403082dd11d9 0xd9c6da507d8756 0xf8c1f68e6a86cf)))) (q (q (q (w 0xeec296810ea0ff 0x6646e9410f83c6 0x39ac2ec8c49021e 0x82483f841f14ea) (w 0x312674e88a8821f 0x36340b35081913a 0x420e07680e70762 0x342a842ccd11151)) (q (w 0x3122843c89d114a 0x421c802889d07da 0xa0408787e5021e 0x420c0cc9084821f) (w 0x1241409081080e 0x43c1048dd3143e 0x29d41f08fa2821f 0x301c6bf43ed9146))) (q (q (w 0x1f961ee83df1cf6 0xe9c4fa8d17114d 0x16ee24f85ba9893 0x39ac7ba8c491151) (w 0xfb683f83ed0fca 0x1f9648584dd17fd 0x35fa1f6c3ed2101 0x287c20f83dd07be)) (q (w 0x35fc17b8f1e87bb 0x8241f683dd200a 0x3cbc7668dc49217 0x27d466884e105fe) (w 0xe9c44e88a9114e 0x40144858343158e 0x420410483ed07ba 0xfb4141810e87bb))))))))) (q (q (q (q (q (q (q (q (w 0x242e14e8306821f 0x33721eec10f07b9 0x3dd484049f5820a 0x38da087c10f07ba) (w 0x1dca1eecbaf09c2 0x1dce2ec904f172e 0x10443188f211035 0x28ec5ad481b8d9a)) (q (w 0x2b1e18c902e9477 0x19bc2fc8dc91151 0x18c401d889d114a 0x2c2c40d86cd1132) (w 0x1b0444a8ac7112e 0x2e144508ce910d6 0x20444ec88150f12 0x22b42cf88ab18fe))) (q (q (w 0x293445786b90d66 0x211240dc8a5113a 0xdb481e837d155e 0x2bf25cbc8ad112a) (w 0x19bc33686310ca2 0x2ffe27588c095fb 0x226420f85f915f9 0x2e5c40d83c107b2)) (q (w 0x22ac35988ad1616 0x22bc2cf86c10d72 0x2274674886b149a 0x33d240dc8a7114a) (w 0x17444da83130c36 0x1ec230dc5c30baa 0x5444e8afda026 0x15ba5cbc00b0022)))) (q (q (q (w 0x13c526456f87e2 0xa0c142839b178a 0x13e2ea85d10bb2 0x312635d86ad0ddd) (w 0x5a266ec379122d 0xee21a5c16f0696 0x21d2078c3bd01e2 0x29326e9c17b1db2)) (q (w 0x293276cc93b1286 0x3cbe2ec888310f6 0x24b649689231499 0x249a7bac53d0075) (w 0x32a6e9cebb1ba6 0x1345d0406780ce 0x230e46181f0809b 0x269a5d0c2cd0075))) (q (q (w 0x404e4da8ebb943a 0x40be43d820f1275 0x2d6a0e9c4e103a5 0x1cc451e8eaf186a) (w 0x3c9a827c7330ec2 0x864412507f8126 0x3dac4865081920a 0x263c6b988589ed7)) (q (w 0x21ca4b8c971127e 0x387268fcd1f1926 0x46443b4d7384ae 0x420e1be838510e6) (w 0x298429c84b713c9 0x27964e587c10e66 0x37ae3348deb0c95 0x13ac6518aa51981))))) (q (q (q (q (w 0x20fc685899c954b 0x884112822910ce 0x20fa4d7c9af12d6 0x210a842c99d0462) (w 0x10bc3275083a106 0x14da843c2cd0866 0x32463d38a551922 0x214232cc40d0cb1)) (q (w 0x4226421885b0452 0xea845c2211101 0x23e43f9508d9842 0x424623280d2a11f) (w 0x2dfa849c60f0c9d 0x4bc6694b7f99d2 0x2f6c78b8ef71ada 0x42564fe8cd099a7))) (q (q (w 0xc4a84bca371709 0x22fa61bc657186e 0x11f284cc2010322 0x420444a42bb8576) (w 0x20a42c08be088fb 0x16025f0c9431276 0x86440c882d106e 0x33fa5f0cbe1042a)) (q (w 0x351a67fc4eb0f6e 0x4d40ff50818d1a 0x3bac5ee509b8146 0x62c2c54eeb832e) (w 0x297c7fa509d89d6 0x26e464f899694bf 0x230c4514ff592f2 0x266a84fc7ab09d6)))) (q (q (q (w 0x274a5f3c8ab17ce 0xcc2850cb3d139a 0x12c40f243318d7a 0xdaa0f2c08d05f6) (w 0x380461742fb8662 0x229410788828663 0x83c3d8436b9286 0x34bc29e44b1917e)) (q (w 0x1a2c3444c2f99a2 0x1e9c3c48c949c03 0x205c58d4c958f5e 0x14ce52c877f0a66) (w 0x210a851c11711a5 0x1efa841d0831a1e 0x2cf2852c1930322 0x4e44ad50a7945e))) (q (q (w 0x3504116801692b7 0x4a854c141028a 0x265a855c3ef07e6 0x90c78b4fc19f82) (w 0x42be53d8d68a15b 0x81410382371799 0x8dc6d24bcd828a 0xc1462882a0a163)) (q (w 0x1c08c80a70482 0xbbc7a78f4a98a3 0xb043598c20a167 0x92407850b58502) (w 0xc0c85a8ad9047a 0xb0461c8a8707be 0xef2078c119095a 0x8f401980ad00d6)))))) (q (q (q (q (q (w 0x30e41ef82ff0606 0x23bc6b843df8582 0x26d285ac61d1d02 0xf7c85a90b78d56) (w 0x156459b43df8db2 0x26f285cc863166f 0x1f144ec89bf0dd2 0xdb435c86d91f6e)) (q (w 0x1b643558e810836 0x18744cc89b50412 0x1b642bf80f10c62 0x3b2c61043df87be) (w 0xf7c6cd86371d02 0x15fc078861d0232 0xae46b843df8db2 0x18742108b8b1872))) (q (q (w 0x1ccc6a5899a8dd3 0x2b145478c5d0c1a 0x2204487885b133a 0x42e44df460d9146) (w 0xbfc1478a5c951f 0x216c562860d022e 0x407454788a3121e 0xe746b881fb069a)) (q (w 0x824318861d0232 0xf7c129824120ba 0xae4374841706da 0x7ee36c857f01e2) (w 0xb0456c86371e95 0xf7c129811903f6 0x1b642bf80f10dd2 0x7ee85b8e8081e3)))) (q (q (q (w 0x187436c80f10836 0x7c404a849a81e3 0x314c63c43df83ea 0x93c1ee44178b3e) (w 0x18361cb8d7087bb 0x2a3e3de82e51c6d 0x2a6478c8da50f31 0x352e36889c298bb)) (q (w 0x4745db902d1495 0x270c48c8ccf0aa2 0x26dc57b86b30d82 0x10244d4896511b2) (w 0x27142db85b902a2 0x9c1484a4b9112 0x1e9c3a3835d0a72 0x1a643bf873b14aa))) (q (q (w 0x15445dc811d176e 0x2bdc4e18919199e 0x26a446c86b30d82 0x25241ec88650056) (w 0x1e626cdc9c5136e 0x2a43cc4ecb8346 0xdf44e14fb78156 0x417670885f2a05b)) (q (w 0x42de70e8b851fdd 0x124c2e086951709 0x2bdc2a589c28b83 0x42e627a897c8d2b) (w 0x1802580c40b1601 0x412428b4def9bde 0x23f41198d6d1cce 0x33441b28b288a2f))))) (q (q (q (q (w 0xd9647e82cb001a 0xde01b803113e5 0x1e6469980eb19a1 0xde47e803712ce) (w 0x18ac584436586ca 0xd940358b2d13e6 0xde4de88fd006e 0x26da1b2c37d06b9)) (q (w 0x22aa85dc97d0d7e 0x42f6089904903ea 0x410a85fc2cd1379 0x17c251fccbd147e) (w 0x20f412a899b0b6a 0x3b9c43284bb0132 0x1de438587c72086 0xaf414d83ad1232))) (q (q (w 0x82447e8303060a 0x27144db817907a6 0x32f649988891156 0xb8402c807b0e9d) (w 0x3b8a3a7c1c30dc6 0x266c12c80ad0c56 0x271447e8e950b6a 0x1f8a773c0331112)) (q (w 0x128c03e86550e26 0x1b8c3a782e100b2 0x26f44db8ee70386 0xaf417f880d0e52) (w 0x5e43988a3d075a 0x24c82189c507a6 0x23f444488ab0412 0x2cc02a80ac80b3)))) (q (q (q (w 0x1d4c16e830f057e 0xcd4155873d0e96 0x2524209841105ba 0xaf417f803300b2) (w 0x272c51e877f075a 0x24c8218a3f0e62 0x23644558179197a 0xf4c10488fd1352)) (q (w 0x1564e289331112 0xd7202cc80d0e9d 0x19443b28a57205a 0x27142f888fb0f96) (w 0x2fe413b869a80fb 0x132c26385150ab2 0x17c46ae86e10dc6 0xc3e2da87c11016))) (q (q (w 0x9044e1878f1291 0xcd62628fc3185a 0x19561be85590f21 0x276432a8a571385) (w 0x194419a85f10f8a 0x266c2da82090dc6 0x2efc4e143359112 0x17c46ae84c50ab2)) (q (w 0x246419a88130f8e 0x23f418289b70536 0x22244cd85b50412 0xde4580465590ca) (w 0x1a6c3c38bb68d37 0xaf435989c30ee2 0x1f043e38303136e 0x290c2f883090616))))))) (q (q (q (q (q (q (w 0x8ec4a4883d1f86 0x266c2da8655047a 0xf4c10488fd1352 0x156c23546559112) (w 0x130403d8bf90c66 0xc2c01f80b70172 0x1e1438a89651b36 0x25244328385176e)) (q (w 0x10405c403f938a 0x194c04b818102fa 0xfc18482eb00f2 0x1dc440687150dc6) (w 0x1dfc3c087850d2e 0x23641c28bb715d2 0x24cc1e989a912ca 0xfe4a48865138a))) (q (q (w 0x366a020c6b3136d 0x1ee4a483090616 0x82401f80411385 0x8fc1228243107a) (w 0x1d4201fc88900aa 0x246426080418aa2 0x1b044e180b512fa 0x292c35980790d7e)) (q (w 0x1e9c4db8865007e 0x104c3c287150efe 0x8fc121883d00f6 0x15412289490412) (w 0x2714499888907a6 0x1e8435f90b8807f 0x16b42fe8a790a86 0x26a44b2859f0b6e)))) (q (q (q (w 0x27aa03cc889138a 0x132425b80791706 0x1e9c01f84c5099a 0x1ec209877f136e) (w 0x9141218949107a 0xf4c02a8209047e 0xfe44489c51266 0x8f448c833510c9)) (q (w 0x280483e40798232 0x26a434c8f3506f2 0x290c208850f0612 0x203437080791292) (w 0x1f0c4db87890e1a 0x3f0c06785f10f96 0x16d40538fb7107a 0x15401f899b0caa))) (q (q (w 0x24cc47e888907a6 0x359201fc9c50412 0xeac17582bf01b2 0x345c4db4055875a) (w 0xa0c14083fd059a 0x3c0203cc1c711fa 0x259c750407b87ce 0x7ca05bc8fd059a)) (q (w 0xdd464540b98fce 0x104c67282e70946 0x1dfc0e186e31dda 0x1cc44e58729101a) (w 0x24c14d81f31232 0x2dc74a8b3b05fe 0x259c46c88ab136e 0x22241e081730412))))) (q (q (q (q (w 0x23f41668949038e 0x1e603c807b138a 0xc1c3cc829d194d 0x7e40d181ab034e) (w 0x1e647e82cd00f2 0x1b6a05bc78b167d 0x9444cd877b0ab2 0x412c20f89c310ca)) (q (w 0x46420d8919073a 0xf241e989491112 0x27643e083ad0782 0x1cc439989cb147a) (w 0x3d12067c8fd1356 0x17cc2f8837f0aae 0x1de43b887c70efe 0x3f0c184830b075a))) (q (q (w 0x21944cd8ce70792 0x8dc11982391292 0x26a44b288d9007e 0xb9e41e86d9074e) (w 0x152c2a485b10679 0x17c42b584110dbe 0x1f1c3bf880b0be6 0xf241d687790ee2)) (q (w 0x41143bc433592ca 0xe7482583ad1c1a 0x252464d84210782 0x22246d2897d066a) (w 0x26ac4cd8fc311f6 0x23f405382e71f6e 0x24c06781f31156 0x2fd43de8d24819f)))) (q (q (q (w 0x10142cf82b11c56 0x194432d86e31ace 0x2e2c36c89671356 0x23f41228421083e) (w 0x295c3188d4a85cf 0x10841b682e70cd2 0x301457b42e7848a 0x26f44db82e71156)) (q (w 0x1c2c08c8919074e 0x202c3ba89d90ef2 0xfa173c3ad0ee2 0x42f40b4433584a2) (w 0xe942958a050126 0x2e346b38e3d1dea 0x1b8c328866d18da 0x259c4d5859f0d66))) (q (q (w 0x23f42108b8b0232 0xb9c2a189b70bfe 0x1dc4385880b137a 0x1b6419a83ad0ef2) (w 0xf0420f42e7874e 0x1b641d3833505ce 0x1b045a7891885cf 0x1dc43bf8411136e)) (q (w 0x252419ac3c9075a 0x2e445542e785ce 0x2e601f8237049a 0x1acc82586bf1c19) (w 0x17c42da888914f6 0xcf64cd8fc30be6 0x31b41828651019d 0x26ac53d90ab0562)))))) (q (q (q (q (q (w 0x23f4210841f05ce 0x16d417b8c7c819f 0x1e640678889080a 0x2e2c19e8acb203a) (w 0x26dc05c841f0842 0x1de44de870b0f8e 0x1b641d388fd075a 0xcd44a482e71336)) (q (w 0x1fdc2a690ba8173 0x326c12488ab10ca 0x22242de883d083e 0x252405c83c107a6) (w 0x2e6173899b066a 0x270a067c2ef1841 0x33d44de4335892e 0x295c3608334867b))) (q (q (w 0x10444de8657136e 0x359c54d89b6866b 0x402432f8ddb07e2 0x1b5c4de865719ea) (w 0x1dfc4b383351292 0x2e44e283ad0ee2 0xdfe804905a866b 0xf044d5833d137a)) (q (w 0x2e605c89c5066a 0x359a19ac65b1bd5 0xb346688d170686 0x18ec742433d91fa) (w 0x1b0448c446b943a 0xb9c49944978252 0xb9e47e82bd059a 0x125e0f5849717cd)))) (q (q (q (w 0x8d47088c5d12f9 0x156458b44c98a2e 0x13362f588651c22 0x24ca2abc6b30d29) (w 0x23f44b38eed167a 0x16de1bc856b8056 0x33d2319c249143d 0x41744be437f86fe)) (q (w 0x197e3148c8c8cab 0x18dc4e18b1f2175 0x2bfa34ac28f0c62 0x2cf41ae89490226) (w 0x1a6e01587890eca 0x17bc2f884c91f85 0x25f2264c5eb0056 0x1e6427285011896))) (q (q (w 0x16944c68ddf0b2e 0x1ebc3e584c90b3e 0x143a264c9bd10ca 0x2714264869b06fa) (w 0x26f4432828f0cbe 0x191450e44c9936e 0x108485582b90cd2 0x143e11b8c9b1b4a)) (q (w 0x1e1c3e384cd0be5 0xf041bf44cd8056 0x15ac20889c50c8b 0x143c4a48377099a) (w 0xc143cc80a71f86 0x26ac26482ff1c2a 0x26f4432802b11fa 0x1b044db44c9936e))))) (q (q (q (q (w 0x5047e18654899b 0x38541828799014e 0x29543e3835d051e 0x97c3bf87870226) (w 0x23f42048377101e 0x222443285eb0056 0x143e26689190992 0x22cc243886f1665)) (q (w 0x1afc7068af7023a 0x2e40c1898d0d66 0xbfc18282bd014e 0x21942f5802b11fa) (w 0x132444489b7137a 0x17d22b5c4cd1232 0x197c01f86951f0e 0x143c4a4856b052e))) (q (q (w 0x26f443288fd0992 0x133448c83a7136e 0xe9c6ec8daa874f 0x1cb403143a791fa) (w 0x46c3e58bd500aa 0x1f42f887710f66 0x3a541e9830f11f6 0x6944e28889131a)) (q (w 0x197c41e8fc30322 0xbfc77b8c4d051e 0xe9c0b980b9057a 0x259446c84cd1232) (w 0x219401588fd12ce 0x97a02ac9b7137a 0x345c4638e8114de 0x2cec16680a70156)))) (q (q (q (w 0x15449980371d3a 0x259c4d589bd136e 0xcf202ac5eb11fa 0x3a7416689b7066a) (w 0x18e47e8967137a 0x18c0d190bf1899 0x162031c8fd12ce 0x17c43e587c30e5a)) (q (w 0x6944e28e9507a6 0xaf417f8c4d0cbe 0x26f47e189b70172 0x1e348248bdb107a) (w 0xac47e896702e6 0x24cc02a85171112 0xfc100405980c6 0xbfc7db865f025e))) (q (q (w 0x1f628b88fd0606 0x179408dc6571665 0x2f6c100898d007e 0xb3c05c90490306) (w 0x23f44db807d057a 0x145c44485eb0056 0x164031893300aa 0x1f0478e4055937a)) (q (w 0xac39989cb14c2 0x21bc334405995ee 0x24cc0c5898d1166 0xc141818b3b0c52) (w 0x16460281f50126 0x155c57b89190252 0x22ac01588fd0d82 0x25f202cc9bd00aa)))))))) (q (q (q (q (q (q (q (w 0x1644db40638d7e 0x125c25b8be880b3 0x1b042ab8af71232 0x15445585eb0056) (w 0x1564db805902e6 0x16647e89671d39 0x2a5410280ab1d95 0x5cc03c8c051156)) (q (w 0xde01b802b11fa 0xdc67683351acd 0x25242db877f1396 0x16403d8fe7138a) (w 0x1b0468b89c31232 0x18c47e82cd0d66 0x331c11c8e34806f 0x19bc50c84010c9e))) (q (q (w 0x2844049865f0c56 0x259c4d5830305fe 0x1dfc4e5803700c6 0x1acc4e183790822) (w 0x246402a899b11fa 0x1664a483c10056 0x8e401f8b6318a5 0x1544cd89671356)) (q (w 0xf423487d480f3 0x15441c381570da2 0x44c824835d10ca 0x1fcc55a403d8402) (w 0x644200807ba052 0x259c4d581f91f6e 0x1f602a899b11fa 0x18ac7058b2d0c59)))) (q (q (q (w 0x22ac03e8307053a 0x259c02c8173180a 0x1dfc4e5803700c6 0x1acc4e183790822) (w 0xf04015891911fa 0x1e41fe40599292 0x266c157820300f3 0x5cc47e82c500aa)) (q (w 0x24cc01582bd0172 0x38d4127883c80fb 0x5e44c688890132 0x1f44558a190316) (w 0x272c03189671356 0x270c1bc84110efe 0x246402a899b0d66 0x2e40b989490782))) (q (q (w 0x24cc0158059057a 0x8e403c407d806e 0x20f401e80551336 0x1f40498a19014e) (w 0xb1416780b902e6 0x27643918059057a 0x1dfc3c189cb14aa 0x1acc4e183790822)) (q (w 0x24cc031802b11fa 0x24644a483c1006e 0x11ac6c6403d8d82 0xfbc6b3842100b3) (w 0x18c298903904a2 0x23f401e80551336 0x101454d8d6680f3 0x2e2a03ec079006e))))) (q (q (q (q (w 0xcd205cc3f1007e 0x2e403e825f858a 0xdc47e803d00f2 0x19a4312864a807b) (w 0x44c54f8e9480f3 0x28641ae86e31f6e 0x1e044e58a55101a 0x19445a784110efe)) (q (w 0xa6c049891900f2 0xac17f8303051e 0x24cc4e283d300c6 0xfc20f89491112) (w 0xf401b89ab06fe 0x3de4519406391fa 0x60c4c689ef170a 0xfc03182e702e6))) (q (q (w 0x259c4d5837f138a 0x24cc02a899b0056 0xfe444803d006e 0x33a2031c6b300f5) (w 0x1f67bc807b9466 0x149c270825f1da9 0x224c30085ff088a 0x23f44b389ab00fa)) (q (w 0xfc01e80551336 0x10444e690a28173 0x270c36083851232 0xdfc4e283c90d66) (w 0x944455883d1292 0x219405c8239049e 0x24cc01e803f0b02 0xac4b389ab006e)))) (q (q (q (w 0xae4de80551336 0x334201bc2571fd1 0x26da01ec1730622 0x17142ff402b8056) (w 0x1560c18876807f 0x2e60de81bb18fd 0x6ee42a885f1719 0x21545be8b8d195d)) (q (w 0x210a0dec55f10be 0x6f443142c584a2 0x3e0c72384ac837b 0x1afc43042e78232) (w 0x2dac5cc857c860f 0x1c34286430f8cae 0x218a19ac3190eca 0x217c5c98ab50fe6))) (q (q (w 0x3764424433d90aa 0x3c5c053820501d6 0x9b21d3c84b1cce 0x2122200c1930322) (w 0x168c53c446b8322 0xe9c84444978b42 0x34442d8f9f0812 0x313442543a78412)) (q (w 0x212404f820300e2 0x212a264ca9910aa 0x13240a08205014e 0x132642d82091f46) (w 0x18441d286bf1439 0x2ac4fe8a88899b 0x38ac4da450d83f2 0xe9415c8da120ca)))))) (q (q (q (q (q (w 0x4642c7834d0d42 0x106c53e8977073a 0xf8c74e8d79076a 0xc447158edc8a1f) (w 0xdb420f82090d76 0xd408c83e30836 0x143c544901b13fa 0x29f46bc82cb0126)) (q (w 0x1a8c2c7403587c6 0x396c15883b51f56 0xd21dac3e314fa 0xb2c1da83050a1a) (w 0x107c20d89771af2 0x1b644bb8a7707c6 0x257a01ac3e30836 0x224201ac0350d72))) (q (q (w 0x9146218b9f002a 0x2dc41f1841f14fa 0xac84f898a876b 0x18fc12e8b2f1fa2) (w 0x976706820900ae 0x68c182829d1a71 0xed44b1825d03f2 0x5cc5b8859f0392)) (q (w 0x13341a08af9069a 0x1b6453b82cb083e 0x4640d98c0d059a 0x1b141f180350836) (w 0x6ce01a81190366 0xd40d982c11b21 0x4d423940358232 0xd601a803a8367)))) (q (q (q (w 0x263a0e4cc910f81 0x14ec27588590aa2 0x47473c425d8a72 0x1b444ce434d90b6) (w 0x27643e086310bde 0x1ccc4e5828f0c5e 0x2fa46028a5d0896 0x15943de43b58e5e)) (q (w 0x146c55a4473956a 0x29347f644cd8b86 0xaa286ce1d156a 0xbc028450f8d72) (w 0x11be2a0816d08de 0xc1a28bc6211ed1 0x170c2cb451b822e 0x159682781f08aaf))) (q (q (w 0x15ae33684751bb5 0xeaa2bec5c314a5 0x37ba18bc3cb062e 0x95c7f743cb89c2) (w 0x3e0476281f68b1f 0x3b022d0c1290316 0x19fc015451b8a36 0x179647386ec8b6f)) (q (w 0x3e0a2fac1791115 0x2a02310c41f0dd2 0x1ac401546558352 0x2a5c72c8cf48cbf) (w 0x1b8c1748c6a8cff 0x271c20385ad0666 0x409c20982ab0cfe 0x1cc44e5880d0efe))))) (q (q (q (q (w 0x7cc4c790010782 0xc0c0498ea11d3a 0x23744d6894b1302 0x222c16680b312d6) (w 0x26e234ac173115a 0x1a5474e8fe51d56 0x35341df469592d6 0x33b473b838f059a)) (q (w 0xb344dc8d17059a 0x1a6e0558dbe871f 0x25ac052901f0d29 0x1a561c7869b00d6) (w 0x25ac34a90191899 0x26fc1c7869b059a 0xdac1048fea871f 0x251234ace6b1e72))) (q (q (w 0x2b1c4a5469b8d72 0x25143608bbf120a 0x138449d8d0b129a 0x24ec10490b7127e) (w 0x40147358f3906d6 0xdae34d802b10ee 0x127234dc2b902e1 0x1a8644e8e1d1036)) (q (w 0x1622351c1291dad 0x35ec01d46b1897e 0x4741d38d8a8d73 0x1b6e1d388508d77) (w 0x247a1f6c3ed1b69 0x27cc01d436b86d6 0x1bb6177841e8dd3 0x2062389d01d0075)))) (q (q (q (w 0x211239ec81d042a 0x1cf639e822b0432 0xea3a8c4bd1cc5 0x371401d4753985e) (w 0x1e3e7a3802a8f17 0x1e460c583c90755 0x1e664af83c11d39 0xc4448a907706bd)) (q (w 0x10d46688f1312f2 0xa3c246826b1d9a 0x2cec17f8033166a 0x1944371859f1d3a) (w 0x378c6e3817f1376 0x1d8c4af8b091a86 0x26d43cc82cd1026 0x3b3484a47998076))) (q (q (w 0x371c0bf8b35091a 0xbfc59d80331d3a 0x5b443047e3859a 0x33140a78f7903ba) (w 0x24541b887df0566 0x425418886871ae2 0x334464e8ced0652 0x3a744d181eb1d9a)) (q (w 0xbfc59d80330126 0xb344af87e31d62 0x33420eec03b136a 0x26d44af87e30d0a) (w 0x1af461042b38076 0x19fc203828306e3 0x774159901f0f1a 0x2cec0198e9d0812))))))) (q (q (w 0x26d44af82cd05fe 0xa041b841dd8076 0xec4da82cd03ba 0x26ea0eec1eb0f32) (w 0xace1e083c906fe 0xaac18c836f20f9 0x1d435b89b886e3 0xc8233fc03b0532)) (q (w 0x3fd424d87cb0f12 0x20e415984cf0fee 0xc1416680a5125e 0x1d42a5801905fe) (w 0x23444d186b71372 0xec4bc89a112ba 0x265c33f89b5132e 0x937))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(21,1982578),(22,109962371203209),(26,139102583791803),(27,68917073689727917956276377),(28,14564114486),(29,174),(30,1058448728513732635),(31,1013430327178428573),(32,12618117929805699014681),(38,4300385880692871759829917903323281),(39,626465670110090427011580559513),(41,50780788066544879878111366),(42,7084252335878412132379),(43,14362787926),(44,8671010163817572589737),(49,626470808561499275680865075360),(50,11843327642267988451354),(51,515044717905919163514049634440),(57,121510666264731),(58,1035928528602734689),(60,1062978720179241127),(61,68917073748281310181589149),(62,8412728729036769198237),(65,58337054090517623562469515),(75,82209907429036953385967623),(87,1008911880117420065),(91,76473561160204537017417917),(92,114852565094406978030247963),(103,8486353554303270363304),(104,1008889889078911009),(105,16617236399593237087901235419493253126),(110,282270278373146871828672757766),(111,2028471242300489109506482273075206),(116,65289521436104438704316561),(120,70730425458098372764213339),(124,1031429878388105249),(125,15385102504420222361626),(126,126034796605192810220724249),(127,123324084749819053097779250),(135,6899870500373311791134),(136,995394484165582994),(138,100067303481398),(140,1581239),(141,1139539913375056016),(144,1013428124329910414),(150,118477903405421912725274630),(159,7158160953350030549130),(165,1008893188419747873),(191,129207784546474),(198,122407096840672632358789126),(199,2434136759790973803798492227059736),(215,1117019163707097185),(216,837756402579759239),(217,4239521313466557398395497812738183),(219,981886983952621703),(221,1013426478417903640),(222,1013429227599626264),(228,874021033058849703535061688342),(230,65289927305007554123473030),(231,557138306314228841378277933192),(232,66800826086393288456257672),(233,68917073743771113484394641),(234,8154303151577884762267),(238,1927667096901656607),(242,61964385010237664757260442),(246,916177787583101432530488442964),(253,76170960738874964674306223),(291,65289410557456870878118033),(302,846825948315481241548315213846),(303,129208119845037),(304,80273610948643),(309,873790146729820294),(310,873792345753075846),(311,581900129672843494267743715462),(312,124804368777350),(316,14905419600110310195234),(317,873791246241448070),(318,873793445264703622),(319,873797843311214726),(326,8412526041763293757582),(328,161630893957126),(329,9298023790046486437952),(335,106394769987741230205435936),(336,1035927981128999046),(343,1013397337870123150),(345,8671005667906472615995),(346,14362001441),(349,128102769434758),(351,163830185680906),(353,96218878566539),(354,8301904116418267545624),(355,846779545893945483),(356,129207784399021),(360,1058449279075737739),(361,6862972516324592582815),(362,8633923006042299809964),(363,1053944579131539622),(364,1053944579064422538),(370,8412728729038447321282),(371,9298276034515633184920),(373,1414190210337841178),(376,428378941370356768791719952518),(377,4564077006535383658608659358941318),(378,5111711971772808855189187672096916),(381,56221839838157080735432850),(387,14429650968),(390,30225506907821285801525282),(391,9335169523211801641112),(393,1139539913509388492),(395,11585073224685896048666),(398,11289920813158069854226),(399,11289920815357093109778),(400,7870367244415686452791706793541649),(403,2535600816706162261670368614023197),(404,1094477526070542490),(406,1089973376620331187),(407,1089971177462849682),(408,4543789635498434097596882393235481),(410,130872676851656352961331255),(414,76473708689113429878964248),(415,702645114417717281),(416,12953493683),(419,139102986346675),(421,7969808679346279465096),(422,56829405717592269223790770980137918519),(424,544759813944144032382082695302),(425,47153494035810483368894497),(427,139103993299061),(432,111612175433867),(433,9298167937122211668057),(434,11437526291493953937430),(435,1008899235867918369),(436,55012028466727876987764790),(437,7084387480707046834209),(440,6368961371981203987926392372650033),(447,139103993364668),(451,693282995252667918627511648273),(453,711654513233231905),(454,65288746582760457151651976),(455,1116995523670302840),(456,12987070831177367224352),(457,65287897906425678936473735),(460,309512515282083774287235506190),(462,9187505475537685831852),(467,1008889883777048600),(474,1520408451906820673887040109669524083173931992390272499734),(475,126453501124623),(485,123708078555281),(493,1000293334364073784938147889181),(494,8412728725738234290321),(495,7890565457472423925014783756255249),(502,67706745768919607565099038),(512,7158106903557298151558),(513,76473561164692741804105885),(518,129207784661197),(519,11806479192865622130736),(523,74962071767705884943982685),(538,990912328974688403),(539,14794739153262386675778),(547,9335142492817742848157),(555,8560329705973458714759),(556,117661167575174),(557,126457260597382),(558,11585406521845049909274),(565,48060594305462168882036760),(567,4381532852081048213366829793575056),(569,9335079445721561710752),(570,1933513),(574,7084369466307731963937),(577,66499000698567076326113426),(580,8302021236950171861131),(582,119860459298954),(583,128656552321162),(584,8412710713539151020189),(585,9187505493132220842144),(587,117269494288334069109948482),(589,69521499733057129358295071),(590,8412728728487013326993),(594,1062978719844090065),(595,19647258430245742634549270),(598,138554170474668),(600,58034195383254618657267743),(601,8412584595155720601753),(602,3579082731495297900570),(604,871613154393549479221185921039),(612,67707778701016043375304728),(614,9335079445721830146208),(617,708171222568765808352493305887),(620,923325895078453384),(632,7505328435577908255056601729613842),(633,117570471175457090184601610),(634,846853145309220565352855535686),(641,1094495670428213395),(642,995415378779332754),(643,1089988771796639890),(644,1089990970819895442),(645,8412584596254762442891),(646,9335079445720152146073),(647,1892466),(648,1585333595798208585),(651,134702188298408),(653,83566574952471),(658,1013412731167154318),(663,52896887902249042893193350),(665,3579439765654531617179110517549393493321203744),(670,1058449279075868826),(671,74962403921718345767469234),(675,122408203798455938494070850),(683,1139534415481421978),(686,777520042879117319142489129015),(688,86744892187379471762055193),(690,477879613958434222971333853206),(693,139104060195004),(695,1139534413736353945),(697,9187505488733100589209),(698,76473745596118426715701408),(700,136902150979737),(701,9150634522432981614804),(702,139103322202307),(704,1026944423119003801),(711,8412728728487013654681),(717,8117553797862142460051),(720,284755831075917288663582760974),(724,9335169527061367455956),(729,13873572905823675023432),(731,16443531378),(733,2211030263823540322784191168659484),(734,106115489833105),(736,9187505493132153733280),(751,1135030266232520905),(753,1135030266232520860),(754,9335147005764628611242),(762,9150287688076464742427),(765,8043645194137707954209),(772,2900067),(774,68915892994508464720248985),(775,1859799),(776,16242262243),(781,139103657795805),(782,229),(784,9298212961577841582240),(787,34760011924706101771714630),(790,1058470171877130378),(793,106114214764697),(794,197919140020264),(798,16711811241),(799,963870386419859479),(800,1117020816129196200),(801,129204361478283),(802,139103993364541),(810,986384536400289931),(812,15772434637),(814,1139539913509396685),(815,2039922),(818,1135037413930401964),(819,128108608217230),(829,13651113095329869389874),(832,13909362977973501091862),(836,36574286124867380379582496),(839,13872496542212319518776),(840,8195009592078595277545054084071458),(842,68010157901031067291451425),(845,70427898747188300177637512),(846,1139512972722692265),(847,1139547611231781052),(848,68917073473529844323196958),(849,13023797680638599102495),(850,626472924218563573681246240962),(851,1414234198319259698),(852,66801121396443998319747208),(853,138554170466473),(854,1117027414004367540),(855,1135035759427559515),(856,1558296054712188943),(860,106665245892781),(861,554655172754491303161277718551),(869,206716307021912),(873,4612203985716957085783),(874,1715985815358570584),(875,16980582593),(877,1008911879848075288),(882,76473598035676636458385602),(883,106114214781081),(884,129205166981262),(886,106114483314848),(890,1139544860908691627),(891,14351864145614343323654),(892,37783396492986989851140125),(893,14499438098204019736582),(894,14647012050793696149510),(895,14315123789751604543522),(896,14942159955973048975366),(897,15089733908562725388294),(898,15089887040847405711394),(899,309521583664748076135027572765),(900,309521584070576447955929595929),(901,3514655),(902,3547451),(903,1860050425496748082),(905,15503335559),(906,3481873),(908,3219733),(910,3350805),(911,702640713217089569),(913,3449113),(914,3514649),(915,3547417),(916,3416349),(917,3514653),(918,3547421),(919,8264852999535111446559),(923,9150593972441799458873),(924,3547423),(925,14499591230488700059682),(926,711652313672458273),(927,37783211944482009621430304),(928,61479310120983581664321861974965420066),(929,990912324880752787),(930,3186983),(935,63144090313623758366330402801736433681),(936,26297162180433289144352782),(937,76170997470230225832083610),(938,3186995),(940,106664037671058),(941,2957667),(942,2892087),(944,3449143),(946,3547447),(948,864778000343506977),(951,3350841),(952,3383611),(953,5132056289260196125301374752891025),(957,13872496542762679066649),(958,711649014735487006),(964,3547457),(965,1058470171877269642),(966,11745321099),(967,10604134430),(968,94905288935630121780789279),(969,14942313105852063088706),(970,126453636219014),(971,15052993570294320398402),(973,3383631),(974,106115221397649),(975,3481935),(976,3187027),(979,3383639),(981,284755528881373903497283764246),(982,3514711),(984,702641815480746012),(985,3383643),(986,1292583126337929242),(987,859166961513258265664530341919),(988,3514715),(990,8412728728488422949024),(991,1116972981198831736),(995,3514721),(996,128652659474566),(998,4543650976844674457477683794411550),(999,2040035),(1002,472917545977176070),(1004,1859767),(1006,1666526483470770226),(1008,222108664299564),(1010,75264044999724857205956753),(1012,455612715245090992391564951686),(1013,3416435),(1014,3449203),(1017,9335110972568355045570),(1018,123709823385745),(1019,436897544447148049),(1022,1761394),(1023,1139539911764361404),(1024,222104033484806),(1027,11585118278274758623261),(1028,1026919683100868776),(1030,3416445),(1031,11806208973589243494429),(1035,3383667),(1037,1013431425616298014),(1040,87421711753363),(1041,9335142501614104477897),(1047,9298212983018788184239),(1059,6862891440529069260833),(1060,684627416971264024),(1067,37887399680271670017446015595208384655),(1070,1035947769452044381),(1097,8412728728488221622432),(1103,15503851689),(1112,1139516821147566234),(1113,542278793642921171429886263318),(1115,9150449853955188408377),(1117,837749804301860922),(1119,864771402066083904),(1120,4464634531228745654297),(1121,27808651527870649867649046),(1122,75264044999732556740444320),(1123,58639802121816486026805382),(1125,981864992377716826),(1127,67706967152371988312326240),(1129,1288047087694561297),(1131,29319808829440772280672285),(1133,788217356501524507),(1135,8296213655892576140887563882840074),(1137,76169447853639547732762748),(1142,3689583026114675408906),(1143,106115490029721),(1144,37782289539703984942719001),(1145,1008901984512835617),(1146,1589839395187032124),(1147,1134993977180651535),(1148,1139547061408719053),(1149,37782916796570231252451357),(1151,73148646149317537614151818),(1152,73148646153823890047664332),(1157,1040427732599685255),(1170,8265105217604838694970),(1174,9335065932722649645114),(1182,846816881224440323224990384150),(1197,968380033428308121),(1208,931005870987166365753912754266),(1209,66496823744058005826723980),(1210,123709823377553),(1211,873804443132747949),(1215,337597330710339236539262759284722513477661),(1235,128654941454504),(1239,9335169459979681013789),(1241,76171477310752275358351477),(1252,1026942225639678146),(1253,3383583),(1254,2629919),(1255,37887561961831118702683090136088150169),(1256,1117019166458708057),(1257,10551947470165694996502),(1258,29319698112935438443741216),(1259,1292568830941724704),(1260,3449209),(1261,1697892797673570336),(1262,8412692696941886718105),(1263,26599578134303431016497166),(1264,819754099772031030),(1265,36574286124865180886564896),(1266,86744006622064543264923670),(1267,2892063),(1268,3088695),(1269,37782916774043986778521632),(1270,2892091),(1272,1544801200426909752),(1273,1058448728514674830),(1274,56826413324833400894414988),(1275,15839617219),(1276,10551947470165694996494),(1277,1008911880251637793),(1279,1013406134097330321),(1281,11437526296992653131814),(1283,10551974489564368805902),(1284,2629947),(1285,309514328670813196232205615135),(1286,1013412731167154326),(1287,8154325639884241059904),(1288,128108608217258),(1289,139103993348298),(1290,557139514502165181710097055882),(1291,19647258394216945615552526),(1293,1013424278857834649),(1294,1040455773099253929),(1295,106114214789273),(1296,968361891486441614),(1297,968361891486449817),(1298,963850593868234838),(1299,8302003194510626160776),(1300,6715330995444975190070),(1301,13688047119174080364604),(1302,6973580914923319853086),(1303,2892097),(1304,1445708812874547232),(1306,29319845686869884500394006),(1307,123708548259985),(1308,1139516820744831129),(1309,12802558334100885135386),(1310,3416379),(1311,37781108803955435071840270),(1312,37783211917454912755327005),(1313,29319845686888028321480733),(1314,1134987379708313724),(1315,1008886590141939808),(1316,6862904954082770862138),(1318,9335079445721964413122),(1319,139101174341792),(1320,878304192523108507),(1321,14765744323),(1322,3383607),(1323,16712040679),(1324,309519768837001462063827255318),(1325,12654984380961251581974),(1326,16926990787607296603275286),(1327,1139531664017686696),(1328,3449175),(1329,1292580927314640918),(1330,26599578080260235488083990),(1331,3088727),(1332,10588822942266880737311),(1333,7896026205551691227270),(1334,819735405792378934),(1335,8412566580757211185309),(1336,9335079443522806939842),(1337,9150593984536427307062),(1338,1008911880251703329),(1340,14315123807345938333762),(1341,106114483224733),(1342,16980418748),(1343,8302030243596516425758),(1344,788217906391629963),(1345,720663361889706131),(1346,842261101920067731),(1347,106115422945453),(1349,29319845722916825407553568),(1350,129205167079578),(1351,68917073739273561842401440),(1352,129205167055014),(1353,788217356300238987),(1354,842269348257251467),(1356,968361891486376071),(1357,139103993389225),(1358,1094504467595583658),(1360,4021809071424283148322),(1361,3416411),(1362,284754017687192385712879280150),(1363,1544785255830536218),(1364,123709823778905),(1365,12765664863547799822362),(1366,9335079438574266417346),(1367,123708011643033),(1368,123314123386405015691821122),(1369,26599578080260235488075790),(1370,9335079445721628819616),(1371,1135009371148263485),(1372,968370137823649937),(1373,702640711069343769),(1374,1135035759427330109),(1375,19647110820264355939139598),(1376,139098825097246),(1377,12081004712),(1378,8265123215508995563547),(1379,37783396492986988307603485),(1380,136355281420456),(1381,129204361502859),(1382,1035930179481075739),(1383,8412584594056007590023),(1384,14362820694),(1385,37781108803955435071840278),(1386,1135030266030686301),(1387,129206173802669),(1388,1116994424628682904),(1389,544759813427198308464242081834),(1390,1135035761374363817),(1391,986375740105891990),(1392,968361341596418201),(1393,8080646800016091431062),(1394,1116998273120780461),(1395,118761685803158),(1396,37783211921949166198521888),(1397,8929215044004330766538),(1398,2332704912893443004169322554933273),(1399,3039543),(1400,65289669010057027776749704),(1401,9298010295746184970396),(1402,1026937277300359313),(1403,933974),(1404,102816753819802),(1405,37783396497499936803749944),(1406,47153494062834282639138847),(1409,66801195268999683409158331),(1410,203543699298603833271004418297796624095009789440016390),(1411,1693481561117065272),(1412,16242229475),(1413,9298275992726473170974),(1414,3088755),(1415,284752808613717738307371589654),(1416,983126),(1417,129757875871889),(1418,1117021363333701687),(1420,828762947891413043),(1421,13651153631026661179442),(1422,8265127720761850642528),(1424,1441255788969918496),(1425,1116976274834137143),(1426,19647258443765338347929626),(1427,9298028310144627318940),(1428,8929066404872709161106),(1429,309521584070553912365539541018),(1430,129207784136843),(1431,15503794321),(1432,74961665682618988334882871),(1433,129757406134416),(1434,129207784038539),(1435,309521583664748077784295014425),(1436,139103993348266),(1437,129205167054990),(1438,11806479192865622130720),(1439,139104597401820),(1440,7084369466306188484638),(1441,284752808613717738307371589657),(1442,1116999922856960055),(1443,13651108582383788974135),(1444,36574249186331140179812377),(1445,6490985149463174725240367836741664),(1446,544757696257681158551681302668),(1448,1117027414004408500),(1449,68916704763853643288092819),(1450,990912328639144083),(1451,139104060407989),(1452,869290946961080462),(1453,11585073225236054728730),(1454,3652752582862803386374),(1455,1103514963975757970),(1456,9150593984536695742522),(1457,626470808561485763232447086753),(1458,1040455772024938535),(1459,1135026963334570077),(1460,14698438810),(1461,139103993274569),(1462,1693488158186602552),(1463,1013416029702013078),(1464,1139544860908855483),(1465,1116998270905163831),(1466,864778000075071521),(1467,68917073748282960992985282),(1468,7084252354570109820987),(1469,4624936620792319960538468557439124),(1470,8412728726839155589314),(1471,68917073689725718932742301),(1472,9187505493132019597506),(1474,8412728729038447247554),(1475,13872496542762007986201),(1476,12617964804669589348383),(1477,12953493664),(1478,1026944424327389378),(1479,309521584070553915114117136413),(1480,123709555318944),(1481,9150598488137598763160),(1482,12214747190),(1483,878288799226003489),(1485,626468995025182371654363488401),(1486,1013412731167121555),(1487,1139544861244612796),(1488,15772115115),(1489,3579078226246335963158),(1490,1053962723422060682),(1491,10551929440923711389721),(1492,8412728724089638240425),(1493,309504657042854804172140847118),(1494,1292566082363932698),(1495,123708816728209),(1496,139104597278893),(1497,26599577909122899556614159),(1498,16926990841650492131688462),(1499,11806479192865420607517),(1500,36574286084320138514333728),(1501,1013424827337719824),(1502,139103657803946),(1503,16711999696),(1504,436896997509955606),(1505,869298094524833945),(1506,8412728726838417309849),(1507,860241),(1508,6936818032266620067982),(1509,1292586425275514912),(1510,65894390138245978464043143),(1511,10551803340134145040406),(1512,7084198295981418356761),(1513,62871522074282909435568268),(1515,29319845736440270149648410),(1516,900821639964467334),(1517,788217356233130129),(1518,986376289995956366),(1519,5866758253904959512718),(1520,8301899610619080089631),(1521,26296202859679909463449626),(1522,16926990841650492131721238),(1525,1585333595798052896),(1526,1139516820946149533),(1527,869297544769020057),(1528,1139516820946133145),(1529,37887480772761607317813633261193232520),(1530,1013430875927601309),(1531,4612122915974116999197),(1532,4021768552223655608364),(1533,129755325472928),(1534,114362162684064),(1535,36574286205931623916429337),(1536,1544764912113598486),(1537,1585320401322639375),(1538,10551929453568162258970),(1539,9298001287996503326889),(1540,36574286156395326617550880),(1541,11806479192865622065184),(1542,8929070911222122463402),(1543,8929282601297611768013),(1544,75264044999739702894657693),(1545,1013428677173059743),(1546,1670883296013762582),(1547,15839371409),(1548,1058466323049701515),(1549,1139539913106366621),(1550,11437373169657520209951),(1551,1139544312226996437),(1552,1035927981598785704),(1553,1139544312227045589),(1554,127005338361991),(1555,12953518141),(1556,123709354016928),(1557,1933417),(1559,623992811276126011666770133146),(1560,1288065229636452369),(1561,58034896418080613427060769),(1562,12952510521),(1563,1139539913509413082),(1564,106115422855328),(1565,1139516821147476125),(1566,63145348291007673556275872826944610333),(1567,76471679376105446244032636),(1568,129207784521837),(1570,7969961829224621981831),(1571,44131105699797613446176793),(1572,76473708738653579025809588),(1573,12618009843415447429145),(1574,873794546387083410),(1575,12765709898993713274909),(1576,8486371564852415193233),(1577,139103993299125),(1578,65288746528717261354746001),(1579,76473229105300411766177986),(1580,15772483789),(1581,1013430876867133593),(1583,11806461178467179749408),(1584,8670987639222433071242),(1585,3874140543242767532066),(1586,7626953570371634206016490371997718),(1587,1053962721878532243),(1588,9150404801458388541468),(1589,30225064172449968842620944),(1590,15839584425),(1591,4543737650481146651058823999266847),(1592,1933393),(1593,15772287149),(1594,136905037275306),(1595,9335079443521531822237),(1596,9298276025712023183453),(1597,64383048328715367900954771),(1599,14020088512500852293692),(1600,36574286124867380446691360),(1601,15839502541),(1602,9335169527061367455961),(1603,1932097572630560800),(1604,1008927827197239452),(1605,4021732510230617849890),(1606,16980467944),(1607,139101174235293),(1608,1022573837773095336522956595222),(1609,10551929453568162258958),(1610,849264650346164774728439889952),(1611,1117015867454570701),(1612,86441553801713007995387935),(1613,106115489849501),(1615,12987052816778589241376),(1616,1013430876934234265),(1617,12618090910408166268950),(1618,5903674262249538740366),(1620,309521584070535900715876286496),(1621,284753715345052483775252078606),(1622,1013430876934512799),(1624,16926990841650492131713038),(1625,1139544312226742453),(1626,309521584070549423609117614102),(1627,1103488024195801248),(1628,1094495670428688586),(1629,623996740321928747606865051800),(1631,837748702038335546),(1632,12765561280206010277917),(1633,116009685147786),(1634,2398324455051618361358),(1636,74960522092585458615976088),(1637,6715331001493094449206),(1638,136355214311597),(1639,1116998272919207993),(1640,1058448728716075162),(1641,7158124918505697648785),(1642,1089987120515678387),(1643,14020088505352482938909),(1644,1117021356958621783),(1645,871585959133831136440144814112),(1646,1053942376483528761),(1647,123615100291544634567647238),(1648,11806479223652350337056),(1649,14020088496554242416693),(1652,8412728729037172129949),(1653,986403780672577695),(1654,102816485294234),(1655,106115020071065),(1656,14429896758),(1657,13651153631026661310546),(1658,16980467920),(1659,626470808524578760987141374156),(1660,7674714813513627435144),(1661,96218408689799),(1662,26297162157928485549760526),(1663,299616249518986732075724759071),(1664,114852565094406981989965883),(1665,828762397732241462),(1666,57128423418805974448898184),(1667,35063091916325800731099158),(1668,12953550881),(1669,9335079445720152088721),(1670,1035951070940217377),(1671,113643639274792352479641625),(1672,7121294492848293650486),(1673,1049465169229701254),(1674,106115221414033),(1675,127005338452137),(1676,103366643761299),(1677,544755278406032920444406988938),(1678,869296444452053046),(1679,708156714351824009264122552334),(1680,711654512695975969),(1681,76472970792326687394119834),(1683,873804443132616861),(1684,136355281420461),(1685,27808651527885493341773846),(1686,1008921229120831632),(1687,9298023808193931870364),(1688,67707778714526292569571424),(1689,873796744135131270),(1690,986406526632845459),(1691,8929066404873044705419),(1692,7158124910807975280774),(1693,76169447916705336953929884),(1694,19647221500728248306376718),(1695,968376734960574611),(1696,968361341193633816),(1698,76473561110659443088392348),(1699,111829918476942290041921591),(1700,11437499272096421175334),(1703,309521584070576447957808676896),(1704,963870386017198219),(1705,8929210537655118545042),(1706,6973707030560253272199),(1707,12617969311018801094687),(1708,106114214731921),(1709,7932964730244871307328),(1710,12987070831177165439005),(1711,129207784284330),(1712,67707520608722000353173535),(1713,26296202859679909463449614),(1716,837768498281513018),(1717,788217906391597191),(1718,788217906391621767),(1719,986376289995923603),(1720,1026919682832433320),(1721,123708548587673),(1722,114852565094406981922807837),(1723,9298167939323516395550),(1726,133055739748507),(1727,810742502202261534),(1728,864790096045736000),(1729,15705383113),(1730,7158124925652993040530),(1731,986399381686542483),(1732,8670996655217579475082),(1733,7084369463005371957271),(1734,101716571013289),(1735,87421443252359),(1736,9335142475223409205418),(1737,65289410570967669760229511),(1738,139104865796269),(1739,1139539913509036205),(1740,1013397337601654926),(1742,869298644482121896),(1743,123159598211216),(1744,1044960472976752834),(1745,8486335539904760856735),(1746,968361891486474387),(1747,8301958174457740894356),(1748,788217355763310608),(1750,968370137823658119),(1751,579422135007155613641502441606),(1752,8080642281020750913695),(1753,309521584107469915760302956561),(1754,1008893188151312417),(1755,986391685037899935),(1756,73146948904731627220058258),(1757,9298248963432396005392),(1758,8265006138415116664865),(1760,76170628652458287555674268),(1761,51989713904173907562283144),(1762,8670987648018593210506),(1764,71032804491461518702272672),(1765,136902151053472),(1766,9298203951079246626982),(1767,1031447472856350753),(1768,96218610016391),(1769,8043618172539943247899),(1770,6457072074813548388382),(1771,8412728724089973784721),(1772,11745288327),(1773,9335115465721481019580),(1774,129207784300717),(1775,1058466873409249419),(1776,1053944579802652841),(1777,1062978719843836079),(1778,139101174456504),(1779,15503990985),(1780,16980189357),(1782,106115221414041),(1783,123709018357920),(1784,8412728728488490205378),(1785,139104597401788),(1786,36574286124865179275755537),(1787,106114483200145),(1788,106390084357094681826557981),(1789,8744815164959368052930),(1790,9150422813659485626426),(1791,9150404799260976144438),(1792,74051171000361621890990112),(1793,1117015863091470423),(1794,1121502422637977753),(1795,5829855740962542395422),(1796,1139539913509134511),(1798,1117015867252736089),(1799,1053965472469549145),(1801,139101174431917),(1803,284755528844466903997535723542),(1804,941344690761965702),(1805,7121294485151041167390),(1806,123708548317337),(1807,9187347845151808798750),(1808,127004197142558),(1809,34760233285634986286137366),(1810,1540279456910983183),(1811,2398346975798534291481),(1812,102816082550923),(1813,127006881996969),(1814,12953493537),(1815,56825306493165181198278795),(1816,716156463526002742),(1817,896308694488260742),(1818,68917073739262014017216666),(1819,68917073721255315042222240),(1820,65288783476248604570755208),(1821,76473598022154291630325941),(1822,71032804491454371071328398),(1823,1053963273782313164),(1824,819734300642762767),(1825,9298167906338033598497),(1826,1053965470992179231),(1828,8043645194133748531233),(1829,1134986279256858705),(1830,7895909108658951888924),(1831,1053965467771215905),(1832,130305752514731),(1833,1053965470993203233),(1834,842260551895662620),(1835,1008911879848984609),(1838,55616380669045303061651592),(1839,824246703410618515),(1840,7084252339176946802713),(1842,284752505349182113926925770781),(1843,788217906391654539),(1844,12802603403636021887036),(1845,864778000343957537),(1846,76471679385112646035685406),(1847,824246153520562329),(1848,76473708765686172845818030),(1849,12483747926),(1850,788217356300263559),(1851,1116991675178483832),(1853,123708011643025),(1854,9298023790048297885727),(1855,129204361732262),(1856,8412584596256037658792),(1857,1058470170803527819),(1859,139102986281117),(1860,1139547061408465069),(1861,68917073748281861346967709),(1862,124806650757288),(1863,1053965470993154081),(1864,1026919682631073959),(1865,9150566931049000927325),(1867,9150404784419448447030),(1868,12618009843414642122777),(1869,9150548930945954291766),(1870,1058452577677959343),(1871,12953518113),(1872,8080547705428576125083),(1873,9335169527061367193780),(1874,103367622207080622914215958),(1875,1860034480363323414),(1876,120406858768467),(1877,1058472918575866025),(1878,123708011520153),(1879,11437499272096421175318),(1881,1139513522210095258),(1882,810742502202212376),(1883,1026919682631098536),(1884,96218677321863),(1885,70730683861149036144091308),(1886,539789007449265794708884676622),(1887,98967590600839),(1888,963853886832238615),(1889,98967590600843),(1891,2040042),(1892,1008905284121591904),(1894,8080547706528893100187),(1895,98967791960232),(1896,702645114417979425),(1897,11744403495),(1900,9335065932722649694272),(1901,68915413320603656676008073),(1903,878307482668359705),(1904,1053948428026060816),(1905,1058470171944280203),(1906,29319845722928919699783711),(1908,106115489849489),(1909,986376289995956359),(1911,11585897383967863488556),(1912,1819518574713471015),(1913,197919140159528),(1914,114910240563337),(1915,96218677239953),(1916,1013416029702013070),(1917,122408351372412926619615298),(1918,626466576952141692661269102786),(1919,12550774955),(1921,123315045737123898500644930),(1922,56825306493165181198278796),(1923,12987052816778924843040),(1924,117661771554950),(1925,188022327369750),(1926,161630893957143),(1927,123617129618052973334986786),(1928,1058470170803470504),(1929,8670811988390866796691),(1930,720663362091032723),(1931,788217906391629969),(1932,87421711687819),(1933,1116971880478400527),(1935,15839535249),(1936,15571099793),(1937,68917073725751215135105169),(1938,8412728714190879137937),(1939,1360014),(1940,319503),(1941,626465367804920604102992543777),(1942,1392806),(1943,1139534415615557660),(1944,18136064199188363872485390),(1945,106115489833113),(1946,11806461178465904492561),(1947,869298093518225561),(1948,864778000343892001),(1949,11745411087),(1950,11806208971389213605905),(1951,1139531116342124698),(1952,1035933478015475745),(1953,58034269170230913495998497),(1956,68917073743771113484451993),(1957,1049465169229766826),(1958,1585320401054203919),(1959,136904701354157),(1960,12550758539),(1961,104576695600647841765384221),(1962,96218677125259),(1963,869298093518168209),(1964,12654858277971051143182),(1965,16980467793),(1966,13960290473),(1967,1062978719373934731),(1968,8412728727934975844506),(1969,8043744286519219970071),(1970,76472675437228434505547921),(1971,981871590655615111),(1973,8043618185727237677083),(1974,76472675473257231524511897),(1975,126457260597385),(1976,113643491624268673533354039),(1977,8154420235271450837128),(1978,129205234262170),(1979,101716571005067),(1981,65289853400915678606860424),(1982,1012665177679264895597375979554),(1983,810742502202245148),(1984,111829881506892948957519927),(1985,138554170474685),(1986,1135035763588341853),(1987,127556302250144),(1988,6862891410292029530143),(1989,139104462839981),(1990,128655813476472),(1991,1139535513248047272),(1992,8043618171432042995739),(1993,106115489800337),(1994,106115221364881),(1995,10551974491763392094230),(1996,1392782),(1997,8670956114573656211590),(1998,299616551934913580619228512281),(2000,981883686357368922),(2001,711654513232846881),(2002,9150566947541339070491),(2003,9150422813660022513722),(2004,106394622395774242019573792),(2005,9334921798841533825192),(2006,8265123235304366096417),(2007,1013430876934512797),(2008,810742502202146832),(2009,54408008319310178454085665),(2010,1139516820207952017),(2012,9298275991627162722397),(2013,1810637),(2014,1121502421430018193),(2015,711652313672720417),(2016,1035951069798801495),(2018,284753715345052498618726211606),(2019,986376289995858059),(2020,720663362091008139),(2021,1058470171877269679),(2022,7121262959953581621264),(2023,16980246701),(2024,626472622208429056065789198517),(2025,6862873421734660751393),(2026,11585046203638290464813),(2027,5608458783280471924752),(2028,74961702814824861019668632),(2029,9150548933144977547322),(2030,8043618171438351753274),(2031,8043492068451037167649),(2032,121510666264714),(2033,9297870667660967288857),(2040,9187487461137498480736),(2041,1035947771532107803),(2043,1139532216458035389),(2044,7158178974346951868550),(2045,1035945572240924761),(2046,1013428676904624273),(2047,9298028294199628144764),(2049,1400667868462891030),(2050,1008911880251736097),(2051,65289927079803932852248712),(2052,16980467913),(2053,106114483200153),(2054,7084401006900166336668),(2055,8043428983966091452445),(2056,3894655970672827581642032573849633),(2057,8634094157671681089708),(2058,8671005642625088069800),(2059,1933507),(2060,86871284777103),(2062,127005338247303),(2064,1013428127618302105),(2065,1022419930287661190),(2066,7158178969948368552070),(2068,1139547061408768205),(2069,1013428676904345745),(2071,878307490922766367),(2072,9150593972440189042721),(2073,8264961087019841667105),(2074,139103993151675),(2075,1035930179346604093),(2077,986395533261389980),(2078,9150449851754554531870),(2079,11621863147636018077725),(2080,1585320401255899168),(2081,10551803340134145040398),(2083,564564738140630336964068999304),(2086,68917073743775511530954897),(2088,76472970819351583290286225),(2089,139103993348314),(2090,1139534415279677597),(2091,107212048482320),(2092,16711704662),(2095,96722736412686113875361824),(2096,7674633752569162375303),(2097,1008921229187932304),(2099,106114483200033),(2100,96718677800160054364004384),(2101,4624921765511848427887129443590280),(2102,64987511238522682488291475),(2103,8080538682834816122944),(2104,284753715308100463677694885914),(2105,777502515926371432365142917146),(2106,127556973445291),(2108,103371643899066700337438802),(2109,1010265462141132823407404531744),(2111,1359887),(2112,916113412467674390415538610231),(2113,930978063257944152151251673116),(2114,9150593946049359388705),(2115,129205704024239),(2117,8264843959344669401113),(2118,126456052400296),(2119,626472622208501129054667874498),(2120,136128400686889749762659555718424179056646),(2121,129207046324394),(2122,601709890642776143012215996550),(2123,68917073748282959448973457),(2124,475417337985142373782020735040),(2125,5903674260600472608903),(2126,104576326557677776622018591),(2128,309512515282083774287235506198),(2130,9150301219222755262584),(2131,13023964301730452537376),(2132,64985629549024475609833505),(2133,8412584596254762442899),(2134,1013406134097363089),(2135,58337533795941580274901050),(2136,968380033428332691),(2137,9187527991336598102189),(2138,7121285481801016737945),(2139,8412728727937257570457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b233fca9d0055 0x13fc01546879c0e 0x1af635e802a89ff 0xaa192c3250055) (w 0x19cc356460b8c16 0x184633986108d5b 0xaa341c6830055 0x19cc19746858d0a)) (q (w 0x14263398508865f 0x141a27dc4fb0055 0x19cc36245078ce6 0xcb6339832c8d8b) (w 0x2d7a195c32b0055 0x19cc58447998ce6 0x1f8e3398b508fbf 0x16a23f3cc230055))) (q (q (w 0x307c01545a98ce6 0x20f633989009033 0x208a432c67315d5 0x19cc60748238ce6) (w 0x22263398c8490df 0x34da281c5030055 0x19cc6be48918ce6 0x23663398db89157)) (q (w 0x3a22473c6731b75 0x19cc4d948fd8ce6 0x1a7e34f802a9203 0x3f4248cc6731d45) (w 0x19cc7c549338ce6 0x111e33984469293 0x23e24b2c6731ce1 0x32e401548f98ce6)))) (q (q (q (w 0x25f6339902892cf 0x23fa194c3290055 0x19cc67b48ff8ce6 0x26363398c0c9303) (w 0x2d8a29fc53f0055 0x19cc594499b8ce6 0x26a63398d909347 0x41ca4d5c6731aa5)) (q (w 0x425401549b38ce6 0x26f63398cd4936f 0x18a4e1c673211d 0x19cc1a640638ce6) (w 0x19ce659802a869b 0x1272015c5e50055 0x8bc5e8449da12e 0x27160558bcc8bcb))) (q (q (w 0x26d24f7c2371ccd 0x1435f860f1b8a 0x31324fecdad0356 0x280684382cd0346) (w 0x38a475587df136d 0x33b484389771d1a 0x17a24bbc2cd1402 0x371433784351b3e)) (q (w 0x1afc122826b1a26 0x372477b82ff1c52 0x25dc6f1817f0c3e 0x421c6938a011162) (w 0x25de08c89fd059a 0x7ee4bb861d03f5 0xb9a500c28115b9 0x25dc310823d0d6a))))) (q (q (q (q (w 0xe741608f4a940b 0x18de30e81190c6e 0x28664c580f11381 0x281431b8af90749) (w 0x8f40fd841b1402 0x7ee4bb81190c42 0x19bc6cf86ad1a89 0x107c75b82450572)) (q (w 0x2be446c8c511b62 0x22c41f18de51b2a 0x1ff435f8c3b0dae 0x7ee08c861d03f6) (w 0x7ec0d181a70f91 0x1f220fdc9fd12ee 0x69c0d582711b8a 0x26da31bc9fd0346))) (q (q (w 0x1f2416690871346 0x22c61aa863713fa 0x1f7c6ee8b391a5d 0x25de21a81d70d7e) (w 0x7ec4bb860f1b89 0x18dc1df8d191a7e 0x1afc4da41fb9162 0x183a0fdc1fb0c1f)) (q (w 0x7ee3fe81fb059a 0x29b2458c379171d 0x3c4c4da49778d86 0x7ec4bb81150d82) (w 0x7ee714863713fa 0x190a31bd03f100d 0x64c54946438152 0x1dfc52a8eae92ef)))) (q (q (q (w 0x38ea502c93113fb 0xa2c37986f10cc2 0x260c2a5898e9467 0x29de12b851a9497) (w 0x291a544c22f074d 0x8444544a939532 0x38c41b44a97910e 0x15862b08ba686d3)) (q (w 0x2a762a088ab0ff9 0x2a7e4f08a4f0745 0x29b256ec5d5192d 0x20946c78d6f1f8e) (w 0x2092575c895109a 0x8fc6674aff9a16 0x16ec36f4b01848a 0x2d322ddc68d18fe))) (q (q (w 0x346a584c449095e 0x157c2938d5110ae 0xabc1008b09088a 0x65c2e28bf50c02) (w 0x29c18242af8472 0x347258bc29710af 0x2ca620e8b1f9bee 0x88c4874b4f87ee)) (q (w 0x244c63b8a4d10e6 0x323c4394b519212 0x8241178223120a 0x225401c902a96bf) (w 0x21cc10f820b104a 0x2d445af890f0bb2 0x347468a4b51909a 0x38745264b5f9f6a)))))) (q (q (q (q (q (w 0x2d7c4128227121e 0x2d4410489091226 0x2bfe57f890e96c7 0x24244898229044a) (w 0x8441068afe9707 0x225257fc9091226 0x2e0c4828aff16c6 0xe6c54f4b6396a2)) (q (w 0x24145f68cef073e 0x82410d8231112a 0x21cc2ec890f16a2 0x3c647184a9f96c6) (w 0x7f40408e30971f 0x29c26f81d1018e 0x242463b804b0076 0x2d3c48241d19226))) (q (q (w 0x20940e881fda066 0x2d8c43985d9153e 0x7f20e8c20916a2 0x24244898d0b0412) (w 0x332c4b98a6c83fb 0x80c05e809f0146 0x2f46c78cca817b 0x28c1b440bd8196)) (q (w 0x278205ec0bd013e 0x1246658f651eda 0x8240fe80bd0086 0x2d7c44a40bd83a2) (w 0x21cc5c18aff120a 0x25d448740bd817a 0x82c111889503fb 0x2f442681d110e6)))) (q (q (q (w 0x25ce1fb8ee886d3 0x25cc482822f03f9 0xda405e884d03a2 0xfdc3b986f092e7) (w 0x8544878905175e 0xda44b98895042e 0x242448980bd109a 0x369a05ec1d10412)) (q (w 0x17fc20e8bc502ca 0x86c1fb884d121e 0x244c44a847d0426 0x20940e882091212) (w 0x8246474165817a 0x243c01c905486d3 0x5941b489050462 0x24120b2c0bd104a))) (q (q (w 0x894426890f0b1e 0x594439821f044e 0x244c0e880bd104a 0xe460940bd9212) (w 0x135c01c860482cb 0x59444a820d104a 0xa320e8c8730412 0x35640538b8b16b2)) (q (w 0x29c472447d8076 0x347404580c90ee7 0x84444a808b9f2a 0x88c4268227104a) (w 0x82443981d1121e 0x243c113882515ea 0x2424489844503a2 0x3bdc47241d190e6))))) (q (q (q (q (w 0x10847748d1d05de 0xbdc33649738412 0x213411181fc953f 0x32820fec87312e6) (w 0x89c426890f178a 0x244c0fe8825043e 0x7f60e888731212 0x213448781d31049)) (q (w 0x22541058211041a 0x242448981d103fa 0x84457541d190e6 0x243c2f18223044e) (w 0x21cc0e880bd0412 0x2424270803683a7 0x12ac04541fd9226 0x74c0e8820903fa))) (q (q (w 0x5960b281d28117 0x242448984e11189 0x7f6104816503a6 0x2f42f384e11851) (w 0x8240b281d303a2 0x16fc26e804c8bc7 0x2b641d285e3170a 0x244c2108b8b03fa)) (q (w 0x74c0e882091212 0x2392045c1650116 0x366471880710606 0x22c412821f109a) (w 0x59643981d31df2 0x8240e980390c05 0x4bc09a8a2883fb 0x2f42bf8dc11ee6)))) (q (q (q (w 0x27240b28ead1dea 0x2134489890903fa 0x74c0458825043e 0x596104887303a2) (w 0x74c0b290b71219 0x213448989090412 0x21cc0458825043e 0x59627086028117)) (q (w 0x18320e8c20d1775 0x245c01d8f9518e6 0x209448981d11ab2 0x74c105884d041a) (w 0x22e045889510e6 0x2094104803902c9 0x2414114890f044a 0x2dea045c8730116))) (q (q (w 0x32a0e8c4450a56 0x426c81941d38412 0x41420c8a6d120a 0x20410481d90396) (w 0x40cc68141d98116 0x8240ec81671c62 0x375a0ecc08b0102 0x12bc0ec8bc51ef6)) (q (w 0x22c10489091226 0x74e10481d3018a 0x76604f80a314d9 0x241420c8d591a21) (w 0x74c08281d92066 0x2424104808b1e4a 0xc453641d39226 0x12be03580eb03fb))))))) (q (q (q (q (q (q (w 0x178e104803902e1 0x178a2f3cf252065 0x426c53641d383a6 0x38c40b481050396) (w 0x22c04080390412 0x21c68e89050bce 0x74c04589091226 0x6740fe80c48397)) (q (w 0x7a4075834907fe 0x1f942e98ae503c2 0x2f410489091226 0x2e3c81941fd8116) (w 0x72c045840903fa 0x77a0fec1d302b6 0xe6c68880c5095e 0x12be0ad808b0412))) (q (q (w 0x178e8198dd70199 0x82448489131c62 0x72c257890503fa 0x28447245e783a6) (w 0x24140fe90470bce 0x8244848913095e 0x40ca0fec1cb03a6 0x244c0638dd7040a)) (q (w 0x5a408681cb1212 0x22c01c820903fa 0x12bc0ec85e2895f 0x4340e589091226) (w 0x8240fe8169020a 0x74a0e5c08b0072 0x22c0e58905163e 0x29b403681e48397)))) (q (q (q (w 0x77c08681050892 0x22c10489091226 0x1dcc819406d953e 0x42c78283ef120a) (w 0x1b6045806d13c2 0x40cc4828d111651 0x22c104806d1996 0x2fc02480430096)) (q (w 0x244c79281cb0176 0x3c92036c08b1212 0x2ee489808b1212 0x24148198ccb0405) (w 0x10c04582091a22 0x2ec03681cb0092 0x5647178e30817f 0x22c1048ccb03fe))) (q (q (w 0x2fc03681cb0086 0x24140af841880db 0x82405d806d2066 0x5aa0acc1cb017e) (w 0x40cc4828039163e 0x22c0ac80bb00da 0x58c20c41598412 0x40cc48281590412)) (q (w 0x72c05d80bf00da 0x107450f8d1080db 0x243a05dc08b0412 0x326c44a821b1e92) (w 0x34741f981e9011a 0x82448489130176 0x2ee03688250116 0x8c405fc581121d))))) (q (q (q (q (w 0x244c05d8159920a 0x1b4412808b1212 0x242448981588177 0x56603688250116) (w 0x11dc0b88a7b1a39 0x22c104858109c6 0x24244e4815900da 0x58e05d84ab1226)) (q (w 0x23920e5c5d7006d 0x225410481d39cce 0x58c0e5890f0436 0x242404580bb02b2) (w 0x76603688251226 0x814014803902d1 0x20840ec8e3114da 0x72c487821b112a))) (q (q (w 0x244c05d815902c6 0x209404582091212 0x35b4472402980da 0xa40828a6d0412) (w 0x22c10481d30116 0x225410d80be8053 0x209448489130052 0x17fa014c08b00da)) (q (w 0x1b6484891300f6 0x1ee01c808b0412 0x2254045c1150075 0x1ec48782170177) (w 0x3c8a014c029109a 0x242401c807b849e 0xa45a540bf9226 0xe411c806c82b3)))) (q (q (q (w 0x1044322891c80db 0x244c3598ccf02b2 0x333a0acc9050052 0x564481905f0d66) (w 0xe40148faf120a 0x24242c08917122a 0x3a6c65541599226 0x5642e286b3121a)) (q (w 0x18fc46989cb0efe 0x16044268cf100ae 0x245401489091226 0x225405f8e41104a) (w 0x203436f406d80da 0x1b45ca40bf8f02 0x262c2d3888682b3 0xa246f48a7082c7))) (q (q (w 0x74e26285ec8397 0x72e33190170395 0x30220ecc50f1b29 0x15c4cc89bf0a96) (w 0x34b431880af12ce 0x19a42628af5171a 0x365433f84751f9e 0xfd4177868b14a6)) (q (w 0x72c3798e871762 0x198c40c828906aa 0x1f7c5de41e58cbe 0x72c3798f4f05de) (w 0x36540e5c1e50cc6 0x19a41778a1083fb 0x72c47e81fd0cc6 0x3aba0e5c03b03ca)))))) (q (q (q (q (q (w 0x262c4988d4715de 0xe8c02b816b0226 0x7961408355050e 0x1eb43fc8ca312e1) (w 0x1aec757876314aa 0x8240f28dbd1c1a 0x293c0e5835500ae 0x7961048289156a)) (q (w 0x11242018c17015d 0x198c14482870d5a 0x222a0fec209149e 0xea23ac94b135e) (w 0x2bc80284ab9dee 0x14b437a8403095f 0x7946f481fd0a56 0xa2455a8a4f0cc6))) (q (q (w 0x1bd425541e58412 0x407405382f083fb 0xec6948cd31dee 0xa0420180af200a) (w 0xa2455a8a4f0cc6 0x37a40f2868b0412 0xbc61fd88fc83cb 0x2b7422484790ce1)) (q (w 0x198c14489c90a46 0x15ee5c6857a8807 0x293c05781fd2009 0x2aec19e41fd8412) (w 0x7f42708bc5128e 0x19a47e7857b088a 0x7943f182f10806 0x293c3318289050e)))) (q (q (q (w 0xfac48c41e58412 0x188c32541fd850e 0x23f41778c8d1b2a 0x405c33181fd03ca) (w 0xbbc25741e58cc6 0x42144a541fd87f6 0x7960f281d88807 0x3cbc005822520ad)) (q (w 0x12be2ea84491db2 0x5a0fec3f503f9 0x24ec43d84e1044a 0x19b40058011002a) (w 0xfec1fa81fd08e6 0x7f610486630512 0x7940fe88fd0ff9 0x293c5a2856a83cb))) (q (q (w 0x7f60f282090cc6 0xde42b5ccd311d1 0x143423a80af200a 0x2dcc1fd82090512) (w 0x7f40f283f5168a 0x19a4859803a83cb 0x8a449441fd8cc6 0x215223ac91f10ea)) (q (w 0x143649d887b0442 0x7f60f2835503f9 0xdfc2bdca571369 0x7940fe86630512) (w 0x198c60d857a83fb 0x1f7c61b89b48af7 0x295c1fd86630d3e 0xfee2bd86630396))))) (q (q (q (q (w 0xfec6ca42f185e2 0xfec178850e87f7 0x19b42fc85e085e3 0x376c33643fb8876) (w 0x384c1d282571912 0x1bcc377852907f6 0x1b5c3318281050e 0x225a1fdc3f5149e)) (q (w 0x249c494892511ae 0x15ee1aa805710ea 0xbc40e5835507f5 0x5b615d816c87f7) (w 0xaee40286d1137d 0x60c40783c700c9 0x262c44389471262 0xa041608c208bc3))) (q (q (w 0x257c1f586b88583 0xde43a043eb925e 0x1dfc407836f06ea 0x2d6c3ba87710fda) (w 0x251446889a1078e 0xb6c36c8ff3110a 0x72c1fd82f103fa 0x24fa0fec3eb0632)) (q (w 0x198c52b405580aa 0xbc60c1898e85b7 0xea1bac9db0d99 0xfee17783eb9422) (w 0x7f416d88fd0cd2 0xde41ba41fd8cc6 0xbc6178888a85b7 0x7f432f81fd03b1)))) (q (q (q (w 0x5ac5ec8f7283b3 0x194c37141fd8a56 0xd6c786835886eb 0x179e1f8841e8bc7) (w 0x2c0088f4312b1 0x19cc41189b48bf3 0x54835460d87f2 0x194e32b8e528c8b)) (q (w 0x176c57a85cf0c1a 0x27ec00a8dcf18ee 0x18343298b9a8c1b 0x373c4fd801507f2) (w 0x194e04380cc8c1b 0x18343298f5d0025 0x29d463b8af50096 0x5410489fb1b9e))) (q (q (w 0xe6c009460d8bb6 0x194e00a8b7b072e 0x18361048c8f0c19 0x265445282111105) (w 0x11240258cf88cc7 0x195c564467195ea 0x33fc29f8d590a1e 0x21f401a88750ce7)) (q (w 0x1c699813301de 0x1b5c445800d002a 0x1a7c08486528d3f 0x19c429485c710fe) (w 0x3400a859f0122 0x19863308c828d3f 0xad401a86730af5 0x26743298d330266)))))))) (q (q (q (q (q (q (q (w 0x147429485c71306 0x1a7c33882110212 0x54003859f0e5e 0x52c33080910cc6) (w 0x1b5c0f2800d0412 0x18348028119017a 0x35643208c8c8ce7 0x152c552853f1c42)) (q (w 0x4cc15a80350af6 0x194c45081131a66 0x42428e85290b8e 0x21ac7d186710882) (w 0x2443398ac11146 0x2f40f286630cc2 0x40140a581190dae 0x1c00a800d0c1a))) (q (q (w 0x5c2084c59f0412 0x3a294cacf0086 0x3b6a007c3970736 0x3c20c817107e2) (w 0x148c29585290efa 0x19c402580668a53 0x3e8c2948af50892 0x198c084889d1146)) (q (w 0x794104814b0cc2 0x401408c80bd0dae 0x14a6007842080cf 0x14fe52382110f61) (w 0x19c47b980311b85 0x24429f800b0086 0x794033872f0a52 0x46436b8661017a)))) (q (q (q (w 0x824802814b0cc6 0x86c00b40678212 0xda403341e5948e 0x27ec59789448a53) (w 0xc4523453f843a 0x32c0ed808102d2 0x29d402582091ac2 0x11244fd8af50a7e)) (q (w 0x176c2ee81090bf2 0x391229fc52900ce 0x17e4224853f16d6 0x17742ed81090a52) (w 0x2dac454453f80ce 0x176c44e85dd0892 0x2c2306c53f00ce 0x76c0408dd50726))) (q (q (w 0x12c30680cd0196 0x8244fd8a7515ea 0x14fc44e84490212 0x14a403385db0bba) (w 0x3e41fb8a7c8163 0x19e03380b1132a 0x222a058ca1f1afd 0x3e643f887519fe)) (q (w 0x82c4278aa510b1 0x3ff42ba854301f2 0xe2c104843909ba 0x1cbc08c80bd0a36) (w 0x7ac7358035056a 0x2934105885481f3 0x170c2cf80f91e5e 0x220a07cc1eb0e5e))))) (q (q (q (q (w 0x38da084c85f0416 0xc1c105887b1bae 0x17442ea810901f2 0x7ac104838b0e5e) (w 0x17641b48a7481f3 0x1b6a07cc1eb01f2 0x19a084c209191e 0xda62ec83f71936)) (q (w 0x265a1c9cfd31251 0x250422480d1165e 0x208a294c959132a 0x250c49d894715ea) (w 0x15d6053803a8a7f 0x17741b48a890a51 0x1792294c5d90bb6 0x250c4a084490a7e))) (q (q (w 0x4241b485291276 0x17742e785db0bb2 0x3c6454c88be8213 0x42a452343699b4a) (w 0x14a61048bcd040a 0x34c229fce670075 0x369454945db8282 0x183610485e58a7e)) (q (w 0x2502330c22f2115 0x198636d86611cc2 0x23a2331c6c11289 0xd6c2c38947007a) (w 0x1ea448f87651546 0x333c49e8aa50f5e 0x13ac33180bd1b16 0x150c5c08b7d056a)))) (q (q (q (w 0x283c10f88292056 0x250c43b88511db2 0x1434735859f0db2 0x19842e185d50bd6) (w 0x29c065403d8212 0x88444145878076 0x29c438466390be 0x19c4110884a8ce3)) (q (w 0x375c10480cb014e 0x39ac331905108f6 0x293419f86610a1a 0x19842e8803d0cc6) (w 0x161a01ec1090a1a 0x29348288dd708f6 0x11ee2e882090197 0x47457681531549))) (q (q (w 0x1afc30d41538306 0x35a40a982b50b0f 0xa1442f88831f56 0x2f4084859f0516) (w 0x198e01e8fb50232 0xad401a81531259 0x161c08c80bd0b3e 0x11ec21c887b10aa)) (q (w 0x11ee01e81090cc6 0x11ec4c389550195 0x32e2e185d10412 0x20c443f821f10b1) (w 0xd40a9882688f7 0x87c08c80bd056a 0x87c41b882d08e6 0x11ec01e859f0412)))))) (q (q (q (q (q (w 0x11ca2c3c1090b86 0x42443d88830412 0x1acc44546638b0e 0x19c2339c37d0ce3) (w 0x3abc3b187ad1d4a 0x47443a861b0ce6 0x161c33182b5006a 0x11ec01e8119017a)) (q (w 0x32e08485c30196 0x21540dd88c50679 0x824065885f060e 0x225a065c5d50ba2) (w 0x38dc15a803502a6 0x22841c5886b09ba 0x206c44e88a5108a 0x8242e185d50196))) (q (q (w 0x2f408480f90b3e 0x228a065c03d0232 0x8242f341bb9f46 0x3ecc57a804c867b) (w 0x21ec4418209067a 0x3ed4220843f0446 0x3e408480cb0376 0x29c479447b807a)) (q (w 0x161e1048141040a 0x3ecc06282b71a29 0x27c1018069067a 0x82454c85870f62) (w 0x345219ec2231f6a 0x1ebc3b28eaf06da 0x393408e88751946 0x21fc19e82b5006a)))) (q (q (q (w 0x220c43d847b14e2 0x6ec08c80bd0446 0xf407c81090196 0x256426f804c867b) (w 0x11ec2f38ec888f7 0x260c2e38a710b96 0xad401a892902a6 0x46405e859f0412)) (q (w 0xf407c81bb1f6a 0xcf4440899512b2 0x291a0a9c1090196 0x11ee54c8fc71a6a) (w 0x266435f87df0c59 0x81469f80a705a6 0x2a647da85db148e 0xc0c47942d388f6))) (q (q (w 0xb4c04f820300e2 0x6ec104833d02a6 0xf407c81090196 0x107c386845c82a7) (w 0x13ac66081830f76 0x1f1c70681d285a7 0x3ecc3bc8dcb009a 0x8241e083f116b6)) (q (w 0x23ca026c119017a 0x107c02681731e2e 0xb4c42c85c70b96 0x132415a8035109e) (w 0x54c42a885b1086 0x2f42cf82091f6a 0x42406581bb0232 0x220201ec03d01f2))))) (q (q (q (q (w 0x3b44419885b043e 0xf608480cb007a 0x1b641cd8397119d 0x13601e82090842) (w 0x32e7d882271efd 0x10741fa83f1143e 0x2bc026803d0412 0x21d4113882681f3)) (q (w 0xe5c52780ca8213 0x2bc02680f90736 0xad2026c03d0412 0x1ee466086bf09d6) (w 0x60c1d587790c36 0x3e847bf8d690632 0x167c20f86e70782 0x46405e856f149e))) (q (q (w 0x82401e804d0b86 0x82436c8a4f187e 0x8947bf40f9807a 0x8020a9cd811f62) (w 0x12ba0c1c12f039e 0x54c14281d39c3a 0x1342e8803d0412 0xa2c0e9415381f2)) (q (w 0x1340a985d101f2 0x9f20a9c209007a 0x6ca0c1c2870306 0xb0c01d41b3800e) (w 0x11dc0d9818303a7 0x12bc21c85771436 0x3e40a982870512 0x1342e8803d0412)))) (q (q (q (w 0x3ce41048a4e81f3 0x33fc6b4415381f2 0xe5c73b8d7f1f42 0xad401a86a9073e) (w 0x167c23b861b0d7e 0x8245cb804f0b86 0x3ce408c80bd007a 0x1342fb815301f2)) (q (w 0x206c1068836809f 0xda05ecf2f149a 0x2e5c05e8443009e 0x1342ea80f91e72) (w 0x2a9c651404d807a 0x287c736404f89d6 0x222a05ec41f149e 0x3caa07cc83f044a))) (q (q (w 0x1f6c2d941538aae 0x241c4888efb1d2e 0x39c19741839236 0x39e1dd81e3068a) (w 0x2a40558c33148d 0xa161a1832c8367 0x36ca144c6ed1d6d 0x24a4413884f0d1a)) (q (w 0xa2e49a893710ea 0x24da161c68d1181 0x247443489c71692 0x24a408e8eae85a7) (w 0x28ac840432d921e 0xfd62a586d2867b 0x361221cc1a71121 0x1c0058009053a))))))) (q (q (q (q (q (q (w 0xd4e1a988be8013 0x5c5238231117d 0x4ac0918b5c8887 0x1eb43f6853b1f02) (w 0x1de43ba8485097a 0xc6427583af20e2 0x11ee64387ee88bb 0x59a242cc250075)) (q (w 0xc646004045808a 0x12be2a180391946 0x2f7a264ccd91331 0x2ac4854557814e) (w 0x1f1c2f7834c8adf 0x10fc016434d8f5a 0x14bc0298dc30122 0x2672016d01d060a))) (q (q (w 0xbf45e4405398f2 0x269a297c1a31a32 0x10e43e4852f07ce 0x68c6768e908aef) (w 0x421c6f1826b0c3e 0xa743158577059a 0x15de3608439052e 0x2ac3e445879522)) (q (w 0x171e0d187c88b67 0xf9c1dd83230f91 0x172e3088eba87cf 0x10e405585c707ce) (w 0x15dc2c383050d82 0x8f454043e78076 0x10e654a81a71aa2 0x28622bbc5c7040d)))) (q (q (q (w 0x42d4122814d18ce 0xa5c14e85770c42 0x10e41f383051676 0x2be46b8414d8232) (w 0x107c0fc853d0d56 0x1aaa0fcc61d0836 0x18740fc8e811d56 0x172a0a6c3e7029a)) (q (w 0x171c1dd87c90646 0x2a405582ff059a 0xb3405485b283f3 0x37343468b068873) (w 0x14f63c189d91382 0x34430e807d1429 0x80454280e3067e 0x317a068c0150412))) (q (q (w 0x251c1bc80d10a7a 0x1acc08a838f0872 0xbfc16683b30d82 0x5341f381f90782) (w 0x30ba068c0a70152 0x421c463861d14de 0x37142e340e3895a 0x18a40718db7077a)) (q (w 0x29c05480ab0c56 0x3a72054c2fd052e 0x337436640e3a10e 0x1abc63f881113b2) (w 0x262c7c1868d0c62 0x4561e089471382 0x5341f380a901a1 0x2e9408a89be8153))))) (q (q (q (q (w 0xa742bb83b31986 0xc147148b3b0606 0x421c2e340d187ca 0x69c1d9856f1a72) (w 0xcc442f41158346 0x36044808e77051a 0x10e614b830483f3 0x101c292823303f2)) (q (w 0x454101820901a2 0x15bc13540d18782 0x421c4f982d10a5e 0x14bc3e44115859a) (w 0x1eaa0fcc29d022a 0x2b544c589990992 0x44c1048233047e 0x69c5408d511b6e))) (q (q (w 0x15c0fc82cb152a 0x2a40688305022a 0x1b0435983e7029a 0x100401640a98076) (w 0x2c5c80e8acb0606 0x6a445d402d814e 0x2de44a640d1834a 0x2efc4df4115956e)) (q (w 0x73e77a81ce829b 0x107a0fccde30075 0x171452942cb87c2 0x93c01f42d194a2) (w 0xf9e7a18a46807f 0x12b629b8a670da1 0x14964e9818b0f69 0x247a1b1c363138d)))) (q (q (q (w 0x1df208ac115156e 0x85c427452f83ca 0x1494481453d912e 0x8cc7334577921a) (w 0x16ce1f08f328b0f 0x5842e3c2490841 0x58608c80050292 0x140a4815f0b8d)) (q (w 0x1874285415f8232 0x171e28487fc8a17 0x57c0b88083001d 0x46400281490492) (w 0x2f0a041c61d02c2 0x140a4808302b6 0x1bc1b040838232 0x14319814882b7))) (q (q (w 0x20e041850b0232 0x20c03580711f31 0x52630e83dc8107 0x57e30e900b1ae1) (w 0x1b34368868d06c5 0xae462c8a0082c3 0x1114243886486c3 0xf7630e844886c7)) (q (w 0x2772224c61d1499 0x187453844878c3a 0x172e30e8b528a17 0x2e322e8c61d16f9) (w 0x187400945e78c3a 0x17de30e86a48027 0x1ef230fc61d0fe5 0x187462b462d8c3a)))))) (q (q (q (q (q (w 0x19c630e88928cc7 0x15ca248c61d0921 0x187463b45738c3a 0x1a7e30e88088ce7) (w 0x375a352c61d1a45 0x18746f846a98c3a 0x1b9e30e8d888d77 0x3ada376c61d1b41)) (q (w 0x187455646f58c3a 0x1dce30e8b848e83 0x33a23dac61d1d15 0x187471e47bb8c3a) (w 0x1f8e30e8af48f7b 0xa323f2c61d17e5 0x18741ce428d8c3a 0x1fce30e904c873b))) (q (q (w 0x266a404c61d1569 0x18742c048318c3a 0x20de30e89ce8b03 0x3d82421c61d1c6d) (w 0x18746e4484b8c3a 0x219630e8d0a90bf 0xb92438c61d16f5 0x18745d442e58c3a)) (q (w 0x220e30e8e9090fb 0x3bf2449c61d1c69 0x187456748a58c3a 0x12ce30e84b2918b) (w 0x2dfa467c61d2155 0x187485b48d78c3a 0x2de30e80b691cb 0x270a2e0c61d0b81)))) (q (q (q (w 0x187454748f38c3a 0x124e30e849291fb 0x11ca2c7c61d0b1d 0x187424e44738c3a) (w 0xace30e82b2893b 0x1332350c61d0d41 0x187403144cd8c3a 0x1f630e807c80c7)) (q (w 0x30421bfc61d06fd 0x187401b49018c3a 0x242e30e8b08806f 0x11f2157c61d055d) (w 0x18740e8447d8c3a 0x1ee30e807a83a3 0x194a322c61d0c89 0x187400746538c3a))) (q (q (w 0x244e30e8b76801f 0x22144c61d0511 0x1eec33840098c3a 0x111621d8445087e) (w 0x3b3a1b2c11d06c9 0x18765c584211bc2 0x188248cc23714f6 0x55a1f1c41f07c6)) (q (w 0x188624c81552122 0x9248058cef0161 0x10a42158cf28163 0x24b635f8034924b) (w 0x57a3eac2a90fa9 0x214c4a1ccef143e 0x82410e82171272 0x18cc677815e92cf))))) (q (q (q (q (w 0x12440cd81e292e7 0x2f3c59d8920930f 0x3c2c04987af0e72 0x10a4212812919fa) (w 0x13841278dee932b 0x26be35f894e9337 0x26410989c399fa 0x1604429899b1056)) (q (w 0x266e2148423084a 0x109404c820d1385 0x13dc2cb49c38852 0x254c4a781730ee6) (w 0xf6447889951c4e 0x37ec4b6893910a6 0x33d4104825904aa 0x2cbc6f78f1f0cde))) (q (q (w 0x21e44e1882b09c2 0x258421484231336 0x8444ca89ae87b3 0xf644ab896110f2) (w 0x317c1e0837e9057 0x19cc1ab82da91e3 0xdfc80486310782 0x2d1a1abc6570cd2)) (q (w 0x2484215c4290856 0x24c3f58b3b0a1e 0x4a47858cfd0f52 0x20ac4b386bf129e) (w 0x10a421283d912ae 0x33021ecc8eb12c2 0x328443c89530b3e 0x108c11f858111ca)))) (q (q (q (w 0x1acc4b4482b8852 0x214c41589570a96 0x14d47858543023a 0xf6444d8429084a) (w 0x10ac3f787b90f5a 0x2222215c9af0a1e 0x25b432b861f15ba 0x14d43d487eb124a)) (q (w 0x10a421184250a86 0x255a415c94f12d2 0x170c47888790452 0x1ebc4a98789088e) (w 0x109c21285350c4e 0x253c35989690852 0x143c35f80351272 0x167c4b0842b1242))) (q (q (w 0x255c11f8062888f 0x108c2a8854b10a6 0x2cfc3fc8b6c80c7 0x18c29a84470f4e) (w 0x109401a893906f2 0x253c35989690852 0xf6444d850f0d7e 0x18e4b0842b1242)) (q (w 0x167c472858512a5 0x152c4ab8ca1047e 0x214c3d687b90a6a 0x25b449282c30fde) (w 0x25a44a7882b00c6 0x109c21286b30d7e 0x143c4b084290846 0x1b42031c3d91136))))))))) (q (q (q (q (q (q (q (q (w 0x25721ecc5f3178e 0x2dac35d406380c6 0x2572211c4410b86 0x18e03189070d82) (w 0x7d2212c59f0bd9 0x9aa213c7391e76 0x3b8c843826f035a 0x6240f9426f8532)) (q (w 0x1f8c33644298136 0x111e21d81488857 0x7ca29acc311071 0x34e401d458593ae) (w 0xd1e1a3832e8bdb 0x405227cc4f918f5 0x2eb40f846278502 0x20a410988989057))) (q (q (w 0x2152429c73d10a2 0x17e243cc89d1dbe 0x8c44164889802a 0xea44dc9591276) (w 0x65c44948eb962e 0x267c0a48840920f 0x22bc7f182170426 0x8d4652492192de)) (q (w 0x24e67e08978924b 0xc9a4a7c54d0be5 0x94c2bc43278b6a 0x10a427984968af3) (w 0x324c0498b3a892f 0x401c15b816a92a7 0xade08285690496 0x17c17687010fc1)))) (q (q (q (w 0x1b8c06d801f092a 0x7c462785890386 0x272c3d98729101a 0x18c2d6877f0f02) (w 0x12563518f0681b7 0x29622c4c9e71e0d 0x1f861bb8117042a 0x165c1b184fd07b9)) (q (w 0x14e21b1c0150922 0x255e25b84bb1eb2 0x139425b84250b2d 0x2c12212c5370a72) (w 0x203a04bc063012e 0x2f6c01d495d93fa 0x734238854092c3 0x3c5a0e6c569144e))) (q (q (w 0x42b401d4967846a 0x25b64ff803a92d3 0x25e62d28a311679 0x324a4cac2091b49) (w 0x351a4cdcc5f139a 0x2cec01d49af8fd6 0x254e4a9803a9387 0x175642185d50c01)) (q (w 0x125e5f58063092d 0x1bf22a3c0630a8d 0x18c00146fd80c6 0x1c0603187008007) (w 0x237a381c0630e05 0x18c21b48df80c6 0x1e4e0318792886f 0x1e5a4e4c06314f1))))) (q (q (q (q (w 0x18c37b479780c6 0x1bee03186fa8def 0x2fe24e6c06319bd 0x18c77d49cf80c6) (w 0x276e0318f0293af 0x372279c06309e5 0x18c0c640dd80c6 0x34e03180d2831b)) (q (w 0x41ea4eec0631561 0x18c1ef49e780c6 0x16ee03185ba87bf 0x188222ec06308b9) (w 0x7ac397406380c6 0x1cbe0dc8f908c43 0x13324f9c1eb1ba5 0x3404144cd8afa))) (q (q (w 0x6ee31081ba8107 0x1412310c5eb1511 0x7ec4e245058b8e 0x108e2be84228b8f) (w 0x22924e2c1191f99 0x240424948a58afa 0x57e319815e8927 0x32ea319c6b51891)) (q (w 0x14c41a649018232 0x27ec5f08f38869b 0x4a45318c0493fb 0x28062da8ae893ff) (w 0x251c4989069137d 0x2412508c9c1122e 0x1e243b2841106b6 0x238a29dc53b0f5e)))) (q (q (q (w 0x2104434894d20ce 0x86c10b821d1c86 0x2722471c99f115e 0xd6c347831b0dee) (w 0x28662b48b908d1f 0xea50dca1f119d 0x28644344a27814a 0x238e10488e31242)) (q (w 0x150250ccfff1c85 0x14747b986bf1ede 0x28647fe85ff07ba 0x238c104896f090e) (w 0x87403d899e9433 0x22bc50c894d1cfa 0x238c4908869090e 0x14242a0407b92de))) (q (q (w 0x174c23b846d200e 0x3ebc01b85c50f76 0x86c446894d133e 0x1ec420820d0432) (w 0x238c4908869090e 0x22bc104896f0ffa 0x1ee14c803a806f 0x275210dc37918c9)) (q (w 0x11b60598e4b0462 0x3712471c23f11c9 0x2162490c0050fb2 0xacc1cc8ca90aa2) (w 0x26ec453892f1372 0xdb41ca8853128a 0x1adc08c828305f6 0x25c217dc6c315a2)))))) (q (q (q (q (q (w 0x204439c89d913f2 0x3af436f8581102a 0x26e415989fd0d1a 0x26ec4a288a7125e) (w 0x414c17d8ac90ca2 0x1adc36186e7057a 0x1c00281190fbe 0x29404982990016)) (q (w 0xc449086c10156 0xdb458c42fb8d7a 0x1ffa1cac4110756 0xe541e081150846) (w 0x1cc44e58a3d0efe 0x229c08c8acd03e6 0x1dfc1ca46e7925e 0x7cc39889cb147a))) (q (q (w 0xffc1a48d54872b 0x1e642908b3f03ce 0xe540b985970a0e 0x27f437385c50566) (w 0x39fc04788a7125e 0x1417d87df081a 0x1b0414c86c3128a 0x2ac35e80070062)) (q (w 0x4640058093014a 0xb3414c82fe8063 0x2b3459240318062 0x314a0f3c945125e) (w 0xc418242b38b86 0x1841d540318532 0x19420940618752 0xf4417586e280cb)))) (q (q (q (w 0x14dc75485ee8533 0x1dfc3c387a70f8e 0x6c2d180d285f7 0x5542f785f308ca) (w 0x1d8c39287c702ae 0x32c41ad8be500b6 0x18a069c117042e 0x17bc2f9801b0312)) (q (w 0x1f1c0ab81f1140e 0x45c10b87250e16 0x168c33a8bd68037 0x1bdc21b831f0312) (w 0x40c38b871b0eaa 0x11a400e80d50a32 0xcdc10b815702aa 0x118c34780dc803b))) (q (q (w 0x17cc0c480210b46 0x1f2c0f88a070bde 0x7439087271396 0x1dec368835d066e) (w 0x34c00d88030ec6 0x6e2ac8217022e 0x7641c822d10c1 0x2e2c33782b90749)) (q (w 0x2ac7df40638842 0x2e2c7d840d39ba2 0x3b4400e829714f6 0x5442f582091cae) (w 0x100410140d5845a 0x2e2c4a2893b203a 0x1ef206ec0a70606 0x251c4a2893b162e))))) (q (q (q (q (w 0x1e720abc0a7045e 0x29ec767431f8562 0x82406e8157063e 0x80a06ec0d5045e) (w 0x21ec4428887005a 0x88c0a8820901ba 0x3c22016c0d5014e 0x34c6d48e2b2162)) (q (w 0x18c5c583051d9e 0x20ec00e8e7f0d66 0x215c72b8ed10232 0x5442f58209005a) (w 0x394456d401d845a 0x31b4585859f1aee 0x28b41b688ad0e12 0x1acc1e088cf07ee))) (q (q (w 0x229c18c85bd0f3a 0xbfc6ea82bd0f1e 0x386a016c5eb060a 0xb445385bd052e) (w 0x6ec29e81190052 0x7453a83ed1b6a 0x85c11781510bd6 0x25cc01d401d8076)) (q (w 0xc1c02c83a4805b 0x218435984211716 0x824016803b10c6 0x1b3202cc119003a) (w 0xc644738679161a 0x20ec6af86070c16 0x3e1c3188a4f107e 0xea069c41f05de)))) (q (q (q (w 0x1b3440280d5866a 0x2234443867f0d1a 0x2b2406982271116 0x4241e082f705de) (w 0x3e1c61c841f0c62 0xe5c1cf80cb149e 0x287c08c802906da 0x37b410480591da2)) (q (w 0x16602c8d211da2 0x190c6128f15002d 0x27ec104883b1072 0x13ac60a40cb815e) (w 0x34e303860b1f02 0x7436d80cb0075 0x4262065c5eb00b2 0x23a432180dd9ada))) (q (q (w 0x55e05789fb0412 0x4bc45f864311d1 0x8c44a38157026a 0x16436d89fb0196) (w 0x15aa02cc01d0bd6 0x4bc5ed40cb9276 0x236c22e41358076 0x232c48489230a1e)) (q (w 0x254415e82cd0536 0x3bdc1828bdd1a72 0x98401d80a71572 0x2b2c01d40a78f62) (w 0x82409a80a702af 0x32c11487130db6 0x1642f5801d0db6 0x29480840a78412))))))) (q (q (q (q (q (q (w 0x34c26085a08197 0x34e30586070252 0xec02c8acb1e85 0x16401d901d014e) (w 0x247c10e8896826b 0x22bc10e894c842f 0xe842b98170845b 0xa5e0408f4284c3)) (q (w 0x2dd410480c920c2 0x17ac4fd80cb0ed2 0x66c248859a8193 0x152c09a86d31c92) (w 0x2a6c15a822d0a1e 0x98481884410d7e 0x1da402484d9021a 0x8245ba843d13f6))) (q (q (w 0xbd2130cf410bd6 0x4c453580ed19a2 0x5c472e85230c3e 0x3232098c10d087a) (w 0x3d0214dc61f0d36 0x37341ff42cd8c76 0x11041408283130e 0x1234130431f887a)) (q (w 0x32c09882b1063e 0xa6c14180a50142 0x1da402484d9021a 0x8245ba843d13f6) (w 0x3d02050c2cd0bd6 0x312050c0a10872 0x5a4065813b052e 0x43405085630c8a)))) (q (q (q (w 0x1da45ba804909b2 0x28610485eb13f6 0x27ec2fc87e30191 0x3d741ee40a58bd6) (w 0x28405280150fc6 0x2dd43b4804909b2 0x2862f5820913f6 0x824062cf170075)) (q (w 0x4a4103889c8193 0x2da44aa40cb8226 0xdfc4b58a452102 0x5cc1e089630d66) (w 0x28f43f583af0752 0x336a098c3190ebe 0x258c3598a130f8e 0x1de41048233148e))) (q (q (w 0xebc1028d9917b6 0x4740b9889d10aa 0xd7c08980cb0252 0x9c415e828f0262) (w 0xc141368319085e 0x32e45d8a6d0a1e 0x21546f68f950159 0x25ac1b6837d168a)) (q (w 0x2154477893a84c3 0x2bec08e83c10792 0x1a3409882611d5e 0x284c31d8a451e22) (w 0x1924328896b0c62 0x1acc3e48271085e 0xaf406582fd0c5e 0x9b445d842d04e2))))) (q (q (q (q (w 0x318416c40cb86aa 0x98635f8ad08263 0x10bc13881310196 0x1b0448440cb84da) (w 0x32e287826d0196 0x10bc1388a130f91 0x27dc3e4413184da 0x1cc440686dd0ca2)) (q (w 0x28944b58c050d1a 0xa5e35f86b30a1e 0xa5c104841f205d 0x5cc1d981a10b3e) (w 0x1b045368b6914a6 0x33ac3be8131148a 0x9b421784310196 0x1ec42d985f8852f))) (q (q (w 0xb0c5d187ab10aa 0x25ac27581290a96 0x1afc359850f144a 0x32c1368a470b4a) (w 0xa5c46586c114da 0xa6e0f58131148a 0xb360bd85b30f61 0x17fc6e08b031e65)) (q (w 0x95c166804f0a86 0x4a4065843b087a 0x232c27582c310aa 0x1afc51286b312d6) (w 0x1b045368131148a 0x1384416404f84da 0xb3627588c30432 0x2364197834502d5)))) (q (q (q (w 0x86457483c10776 0xb340b984e1105a 0x328a166c68d0c06 0x92c166854313e2) (w 0x22fc5a28a410f62 0x1a341618855009e 0x53c4b584eb0252 0x9b435f86b3144a)) (q (w 0x232c0988a450196 0x29b414d81eb052e 0x2fbc5a2404f8d82 0x1e9c3fc86cf06da) (w 0x92c2ff85431946 0x4a434682c310aa 0x1acc512896b09d6 0x167c2d687b10d7e))) (q (q (w 0x4c4522829b009e 0x32c28782971196 0x13e3608a6d04da 0x328c50a80c91929) (w 0x44c0ae88bf168a 0x1ec472a8a0d0b66 0x215411f859f0b5a 0x13ac359896b0586)) (q (w 0x150c53686bf144a 0x1b7462089628193 0x2d120a7c42f101a 0x1fec367836d155e) (w 0x9c42a180c9029e 0x25ac16188550d1a 0x1afc51284eb0d66 0x2d941ae40c994da)))))) (q (q (q (q (q (w 0x1fec3af8b450d9a 0x28340a785b30226 0x3242ff8dc10b3e 0x10f42168271047e) (w 0x25ac16188550d1a 0x289446584eb0d66 0x3265368a450d7e 0x25ac06483f5148d)) (q (w 0x232c35f86b3144a 0x143c027889d148a 0x1b04065826d052e 0x152c5e5404f8262) (w 0x13e02787948193 0x40ea098c2d116d1 0x3d7a0a7ca530b9e 0x54027415d859e))) (q (q (w 0x9b632b88a88497 0x26ea138c11717c9 0xdf4138429790ba 0xa5c25a42718632) (w 0x1f7c4c490530537 0x2d6c5048c5e859b 0x1c2c3e3849685a3 0xb662d288e11362)) (q (w 0xbfc1b6828f06b1 0xebc1e082bd0836 0xc643b1877916b6 0x3e9c7ce884e85fb) (w 0x13cc0fa431f926a 0x41042f889c90976 0x1b3219bc70b0f8e 0x1e1c401841518c6)))) (q (q (q (w 0x314c49b4345866e 0x28ca1acc59f0b4a 0x4b21cac3f90ce6 0x27e44e9809d0df6) (w 0x10c1a5412d8852 0x3e2444b43a18276 0xfd600e830687db 0x14a41ffc0ab0075)) (q (w 0x6540cb8193148e 0xfd410485e51b4a 0x80429f85da832b 0x6561fa8209032a) (w 0x20cc01d8acb1331 0xc1c0ca8881043e 0x15d4102441387ea 0x87c41984130bb6))) (q (q (w 0xc1c10481951102 0x1ed45a6419587ea 0x41644b544138abe 0x424c4da442d8a62) (w 0x13c21dc42f0d7e 0x10f600880150016 0x179a222c4450ba1 0x111465686030ba6)) (q (w 0x117635a8900888b 0x10f422287fd007a 0x32b4104803b03f6 0x159c031403d832a) (w 0x8240ca803d0232 0x65401e85d109aa 0x52422e403d887a 0x82c6038f7e832b))))) (q (q (q (q (w 0xc1c0ca810f1872 0x82420f8349007a 0x17fa087c1491cf6 0x135c26e85d10892) (w 0x43e104810f0baa 0x13c3638d8d0749 0x2c0088015085a 0x39ec20f8349021e)) (q (w 0x20b2087c1190412 0x18b20cac89d0426 0xe2c0ca820b80fa 0xf41838209021e) (w 0x38e1f080e2821f 0x1824233875b0c69 0x1fe433c86cd0d9e 0x3abc3af8a550fd6))) (q (q (w 0x267c3fe868d0632 0x3ef44ce8c8f06fa 0x38c49483070546 0x33243ce41959332) (w 0x45c0ca81191fe2 0x43c6da81bb1146 0xc1c08c80290412 0xf601d803d07ea)) (q (w 0xbca087c43d0b01 0x2bf2002c005001e 0x11ba0cac45b0b96 0x140ca88c50276) (w 0x3ab435f86411f0e 0x1ad470e881b1722 0x2e5c2f3852b0a3a 0x15a42ff8603021e)))) (q (q (q (w 0x20da002c209007a 0x33c579410f9872 0x46401d8e7b083e 0x127435f8d59021e) (w 0x15a40b28004819f 0xf2002c209007a 0xb8c645410f9f26 0xfbc0af803a82cb)) (q (w 0x3b22087c03d021e 0x57e7bf8d7f0422 0x20520cac55d0075 0x16d43fe8c7f01aa) (w 0x293c61c8e4307da 0xe6c1cf815f115a 0x464014820906da 0x228c68483c1007a))) (q (q (w 0x3a7c087886b000a 0xa8e35f899682bf 0xa8c10886bf1109 0x43e087800502be) (w 0xf408783971f29 0x540f2889c821f 0xf20afc00b0022 0x14087814b19de)) (q (w 0x23140228ebe83cb 0xd9c3f440458276 0x20c29742118412 0x43c0a5803d0266) (w 0x31bc70d4083800a 0xa8e0a583f30736 0x1408782110079 0xb2c0db42118106)))))))) (q (q (q (q (q (q (w 0x191471985ca836f 0x3cc79b8013011a 0x7a403481b70a5e 0x52c01e820903c6) (w 0x1a60f28005021e 0x14087814b1436 0x10820dbc209007a 0x1140db852f001e)) (q (w 0x43c0a5806907e6 0x82401e81e5000a 0x67c0cd852e801f 0xa8c21040698296) (w 0x14087803d0412 0x2b8c1ee41b783ca 0x121c0b48047005e 0x1a409d8045011a))) (q (q (w 0x3c0db81e303d2 0x57c0a5803d0412 0x3e0f28005021e 0xbe2b6813b1b25) (w 0x20c43882a3083d 0x82424885cd005e 0x43c0af814b007a 0x11e00781e5000a)) (q (w 0x18cc28482f90ca5 0x2a742a081df0ffa 0x15b42ef847107ee 0x842034c43f0882) (w 0x82403480510736 0x14087814b007a 0x20c023800f03ca 0x59c1518d08801f)))) (q (q (q (w 0x7941048083001e 0x3e01e8005021e 0x8240078a7b0089 0x14087814b007a) (w 0x150c367400f83ca 0x3afc761852e808b 0x3c0828209143e 0x14087814b007a)) (q (w 0x52c1048a7b03ca 0xea002c005021e 0x1afc3ca400f83f6 0x107c1778f2c808f) (w 0x1afc15087950026 0xe6c4ad8a2100d6 0x4640028e2d0842 0x28841ff803d0412))) (q (q (w 0x16104803d000a 0x5141ff82090409 0x20a410f8876807b 0x111c4294051867e) (w 0x289c06340698ba2 0x115457840838112 0x22404383dd1d7e 0x10c066408d8016)) (q (w 0x180c4fd40c78412 0xf40028209018e 0x3363018a74818f 0xf40028209018e) (w 0x1410480cc818f 0x76c01740cd807a 0xbe00586050f76 0x5bc0b4810d0119))))) (q (q (q (q (w 0xbc4fd80430742 0x82406380cd0276 0x4012017c03d000a 0x14104802f0c06) (w 0x3d044cb402f807a 0x31e10b8928811b 0x40144fd80430105 0x141048569090e)) (q (w 0x20e017803d0016 0x29d4017800b00d1 0xf400280831cd6 0x15a43dd85fe805f) (w 0x82442989fb1e72 0x11dc01e800b000a 0x5247354069805e 0x14034804314ea))) (q (q (w 0x214a021c03d0016 0x20e73580698292 0x33601e800b000a 0x17143dd85051889) (w 0x2c003810d0bfe 0x3342b4813b02d2 0x17fa087c0430412 0xd2c0b4810f0222)) (q (w 0x824066813b0ad2 0x1f8a066c043000e 0x82409d8169021a 0x27ec8028a750086) (w 0x2c002803d019a 0x158c3f14043805e 0x33453a89fb0086 0x14005803d005e)))) (q (q (q (w 0x14040cd8594805f 0xf9c6ef8e52807b 0x14802802f007a 0x114c3f1847e807b) (w 0x29d402589970c72 0xea021c00513f6 0x142fc8043014a 0x12442e684870b92)) (q (w 0x401401e8a750bf2 0x121c1234043800a 0x5409981050922 0x29d401e85cd0086) (w 0xf600289fb200a 0x14040cd8153006d 0x148028a750266 0x10e116899e806f))) (q (q (w 0xf9c052c48b1ca5 0xf4002802f006e 0x29600280a4806f 0x1734248804b0c89) (w 0x78c1a182f4819b 0x414280906d019a 0xbc10480a507ce 0x144fd900514ea)) (q (w 0xf9a052c6d9085e 0xdc052819f0336 0xbc0029005007a 0xc1c2b4803e806f) (w 0x1df410c8215002e 0xf60178005117e 0xdc2e2820918b5 0x1401e801100d2)))))) (q (q (q (q (q (w 0x4424e403d806e 0xfe0028e6b1e72 0xf401f84b10ef9 0xf601b802f000a) (w 0xfe00a80050d29 0x5242ff856910a5 0xf400a803f0b8a 0xde0028209006e)) (q (w 0x165421782af0bfd 0x2e4447e403d8b8a 0xfe002850d0412 0x1fcc244833f117d) (w 0xfc2af85d11226 0xf42868d35005e 0x8241008139028e 0x35044b0403d800a))) (q (q (w 0x8941108017060e 0x6a40cb906f0f62 0x34d40178005007a 0x22ac316403d8412) (w 0xf427f84310412 0x8846a08200807f 0x82469a802f0f62 0x288c7e3833e80d3)) (q (w 0x20a2034c20900d2 0x288c183821f1f8e 0x140348877117e 0x1a61048d35005e) (w 0x17145fa890b11ad 0x4e456f40a59446 0xfc0528068819b 0x82401e843109ee)))) (q (q (q (w 0x1b6c6a08ade807b 0x1452388bf045e 0xf41048d35005e 0x3f1c72b403f806e) (w 0x1401f80cd0412 0x291a01fc037007a 0x4e40ff809f06a6 0x1401f8661015e)) (q (w 0xf41048d35005e 0xd4c58e403f806e 0xf401f81a9032e 0x1410480371a6a) (w 0x25840574037805e 0xf600286610272 0x18846ad403f8c1a 0x1a64b080050272))) (q (q (w 0x824034862106d1 0x3c6401f803d000a 0x2654221403f807a 0x8247e48005005e) (w 0xfc0028e570272 0x144183403d807a 0x1a61048842807f 0x15a40c980850825)) (q (w 0x21462388be810b 0x36943028569037a 0xbc00282090bae 0x15a402881bc810b) (w 0x1401f40a5800a 0x8240528602807f 0x2940428068814b 0x1a4008804680d3))))) (q (q (q (q (w 0xbc10480a51b4a 0x35042b48ae6808f 0x24ec416822b060e 0x482034c0050022) (w 0x35042b48ae1039e 0x9fc13d822b060e 0xbc00288bf002e 0x14fc1048da500d2)) (q (w 0x732023c0470412 0x1ac0da80f301ca 0xfc09c81210402 0xdc0178209008e) (w 0x13c2554037807a 0x25b40178141007f 0xc0a01ec037007a 0x82404f8f1700e2))) (q (q (w 0xde01b803d0076 0x4cc80382b71c31 0xf62b4802f0412 0x1df400b8219117d) (w 0x5c0088580802f 0x214c79c802f007a 0x11e002803709c2 0xdc02386bf0119)) (q (w 0x4d44a34047800a 0x1ae153818e80d3 0x29d4038c8790105 0x4082042c037000a) (w 0x214023809f8412 0x1afc01b8005011a 0x11e7aa803a806f 0x21608583e503bd)))) (w 0x27d41f3819d058d 0xbc104808707d2 0x27ec8028a75006e 0x87800a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,14429986849),(4,8523206506205282558087),(7,14429937823),(9,98967590600851),(11,58034269170234212299620385),(13,164713282907300581937537245383196120678425),(14,6509830169),(20,12214255649),(21,9335115480016474161266),(22,12953297049),(23,14429511713),(24,1058469619772547207),(26,139102583791803),(27,14429929505),(28,14564114486),(29,174),(30,557138005152671582097341808673),(31,716152614832652422),(32,12618117929805699014681),(33,9298167925029865488417),(34,1693472765024043064),(35,11409694859),(38,9335047882586253582369),(39,94018043199622),(40,7084252369418885275673),(41,9298276029017134923869),(42,8043645193032022056987),(43,14362787926),(44,9664471073),(48,1414163272303001611),(49,9150521915397517869208),(50,284745856294081232413839851546),(51,1139533865859399713),(52,8523260533453126893601),(53,2434136759790973803798492159950872),(54,1013409982253522998),(56,8302003212652903596065),(57,121510666264731),(58,1035928528602734689),(60,1062978720179241127),(61,12282290311),(62,1013431425213661341),(65,68010010327078477615005729),(66,56523960509000859153277068),(67,1008924525642104865),(69,12215115830),(70,1035951072483721249),(75,24846642980784274510947335659017392610943487320078),(79,1013428127618244641),(80,71031476240306622608187425),(83,8671010151721199214625),(84,8523359635189951357043),(87,1008911880117420065),(88,869281600038445086),(91,9335151508813426213053),(92,114852565094406978030247963),(93,12214255646),(94,9334921783996650299422),(95,1445724207648178236),(98,87971601793169),(99,8265006138415519318049),(100,10588976087196347531296),(101,8523233525602546958470),(103,41875245941758528538444013516121907345),(104,8080511661237051899962),(105,581901642305443158900370497567),(106,15975398314778928021559),(109,53337808857393428150824410414122745871),(110,3894655971277770160843957770207296),(111,2028471242300489109506482273075206),(113,1058452027854938269),(115,544750443698991235197847158899),(116,65289521436104438704316561),(120,70730425458098372764213339),(124,9150287701274698194977),(125,15385102504420222361626),(126,126034796605192810220724249),(127,123324084749819053097779250),(132,6862891436133170233377),(138,1135012671697158205),(140,1581239),(141,1139539913375056016),(150,47521746761528195163645904610094415890),(152,1013430325769355422),(159,7158160953350030549130),(164,1013428126678753425),(166,128658364301432),(167,1139531115335729310),(171,15771771019),(172,123707273224246),(173,13624533131),(174,1062978719373975691),(176,7626810007714493832351594782195768),(177,1053962170041901149),(178,4021732510230550741026),(182,576945347090337350419834077318),(191,129207784546474),(193,62478746290120709115673485226734583862),(198,14942272559708702466054),(199,2434136759790973803798492227059736),(202,94912114339021036592758839),(215,1117019163707097185),(216,837756402579759239),(217,67706930236360894014677025),(221,1008893188419813409),(228,874021033058849703535061688342),(229,139102919172151),(232,66801010720483155689808022),(233,11611136139),(234,8154303151577884762267),(236,16979959863),(238,1927667096901656607),(243,4665429634035850269335508341833760),(246,916177787583101432530488442964),(252,129758144512187),(254,4482947376886669760739649415938182),(261,1013428126678778013),(269,7626953570371634206016490975977494),(291,65289410557456870878118033),(293,107213860454534),(302,846825948315481241548315213846),(303,129208119845037),(304,15503671382),(309,873790146729820294),(310,139104127008798),(311,71032730817071915745009831),(312,299616248301339463385859964953),(316,14905419600110310195234),(317,873791246241448070),(318,873793445264703622),(319,873797843311214726),(322,851282596369686643),(324,869293695605997728),(325,41875712459459914017266282041876889655),(326,810744151738220686),(328,161630893957126),(329,9298023790046486437952),(331,1135033564565086301),(332,114859537981668596111482906),(333,623991301077676815057850458138),(335,106394769987741230205435936),(343,557139214373805751035806064792),(345,1139539913442287797),(346,14362001441),(349,15939103901042480971832),(351,163830185680906),(352,1035930730847658157),(353,37783396492984790827851801),(354,8301904116418267545624),(356,129207784399021),(358,581901339742054953803107786778),(360,299616248522722925113529073690),(361,5111781294601472406989464989786182),(362,8633923006042299809964),(363,1053944579131539622),(364,71284962740797043295105425112717058071),(365,36574286156377732552253472),(370,1013431426891784386),(371,9298276034515633184920),(373,1414190210337841178),(376,9150566931048664883227),(378,5111711971772808855189187672096916),(381,794823699591872109683300106262),(382,129362183930170934248792090),(387,14429650968),(390,30225506907821285801525282),(391,9335169523211801641112),(393,1139539913509388492),(395,11585073224685896048666),(398,11289920813158069854226),(399,5030498141343689653481935330533408),(400,7870367244415686452791706793541649),(402,102816485367922),(403,309521584070576445756839034909),(404,842273747041992818),(405,102816350888050),(406,6288101630491383426676629151612953),(407,819754100241612915),(408,4543789635498434097596882393235481),(410,130872676851656352961331255),(411,4783645974150342695150915080693690535170531338),(414,2535600816705977789725482202652727),(415,702645114417717281),(416,12953493683),(418,49782338622447730383257815596877647070623374105906727938785796106),(419,9335043393282626437235),(421,7969808679346279465096),(422,71284395073505132211378290059744043040),(424,544759813944144032382082695302),(427,626468691428348610828590047264),(428,71031254906359749077065786),(432,138552223932585),(433,581898015048859899945064489075),(434,11437526309087280939033),(437,7084387480707046834209),(440,6368961371981203987926392372650033),(442,14020088496555383291949),(447,16980467900),(451,693282995252667918627511648273),(454,65288746582760457151651976),(455,1116995523670302840),(456,12987070831177367224352),(457,8264979098125117898785),(458,1139520669908115613),(460,309512515282083774287235506190),(462,1121502422503907500),(467,1008889883777048600),(474,1520408451906820673887040109669524083173931992390272499734),(475,126453501124623),(485,123708078555281),(492,113652014096591921078534176),(493,1000293334364073784938147889181),(494,116561924391106),(495,963203790936997240536834424849),(497,1053948428227567776),(499,67706930159792552986853409),(501,15638257834),(502,6862900449929494741025),(509,128108608331949),(511,10671480967),(512,7158106903557298151558),(513,9150593972439249518625),(518,129207784661197),(519,11806479192865622130736),(523,74962071767705884943982685),(529,1139539913442287817),(530,871613158894852276283039735830),(531,15975668589028874379286),(532,1288079523354763275),(533,129756600746129),(538,990912328974688403),(539,1805998431794724936),(540,127005338443918),(541,14430003370),(548,1139534415615557826),(555,8560329705973458714759),(556,117661167575174),(557,126457260597382),(565,48060594305462168882036760),(566,623959260079304414858322509841),(569,1139534415212855456),(570,8265006138415385100321),(573,1670888794243072032),(574,869282699684290705),(577,66499000698567076326113426),(578,15503450247),(579,977399330331181209),(582,119860459298954),(583,128656552321162),(584,995415927595483293),(585,1121520015293808797),(586,299610809352784955445287845919),(589,69521499733057129358295071),(594,1062978719844090065),(595,19647258430245742634549270),(597,11409809553),(598,36573843362474465589395478),(599,537320987417808517285672173590),(600,58034195383254618657267743),(601,869297544165064857),(602,3579082731495297900570),(604,871613154393549479221185921039),(612,1117021365481447511),(614,139103322202272),(617,708171222568765808352493305887),(620,923325895078453384),(632,7505328435577908255056601729613842),(633,14351814606019314769930),(634,846853145309220565352855535686),(636,64987621918987124745617555),(637,120410819158130),(641,990912325082046578),(645,1139532216458084546),(647,1892466),(648,1585333595798208585),(651,134702188298408),(653,83566574952471),(658,27506087995559712257204246),(665,3579439765654531617179110517549393493321203744),(666,10552573517245358268442),(669,31905163512812197951481212663652155414),(670,6862900447730471485473),(671,87971601817739),(675,14942407690241203429452),(683,6457076582811759198353),(688,299616249482075199291347124249),(690,477879613958434222971333853206),(695,1040427732599824519),(698,10671497359),(699,4422025862299828705672540457263126),(700,136902150922385),(701,4543799557759496850596632258363447),(702,139103322202307),(704,123708078530713),(706,19647110820264355939172366),(707,788217356501590155),(708,10588976087196683132960),(711,1013430875458117785),(724,9335169523761758765171),(731,16443531378),(733,517249969361716922252418954640481151582236),(736,1121520016971808928),(739,8043748796171866595463),(752,4746623647146921537925900705128480),(753,11438305414780385902632),(755,123709286916290),(758,873778601589293190),(762,9150287688076464742427),(763,76473745632143924931395778),(765,8043645194137707954209),(772,2900067),(773,129208120270962),(775,1917143),(776,15705333875),(781,139103657795805),(782,8633945523490479505568),(783,1139539912905294018),(787,1058472368484507821),(794,197919140020264),(795,37782326473739374294351901),(798,16711811241),(799,963870386419859479),(801,129204361617547),(802,64987289796530653948436616),(810,986384536400289931),(812,15772434637),(814,1139539913509396685),(815,2039922),(816,1008911880117485601),(817,9335110974767915237570),(818,1135037413930401964),(819,128108608217230),(824,1013430876666085536),(825,1139532215182966941),(829,13651113095329869389874),(832,13909362977973501091862),(833,15235440754),(834,15235178610),(835,9150296712870456139806),(836,36574286124867380379582496),(840,8195009592078595277545054084071458),(842,68010157901031067291451425),(846,1139512972722692265),(847,98968060395688),(848,8301755495981364944926),(849,13023797680638599102495),(850,9335038905077571535002),(851,1414234198319259698),(852,1013426478418247825),(853,138554170466473),(854,1117027411990839411),(855,1135035759427559515),(856,1558296054712188943),(860,106665245892781),(861,1013430876934668482),(862,1499250),(866,1117019165787865203),(869,206716307021912),(873,4612203985716957085783),(874,1715985815358570584),(875,16980582593),(882,76473598035676636458385602),(884,129205166981262),(886,127558450053314),(890,98967590625448),(891,1751918947952836614),(892,37783396492986989851140125),(893,1769933346462318598),(894,1787947744971800582),(895,14315123789751604543522),(896,1823976541990764550),(897,1841990940500246534),(898,15089887040847405711394),(899,309521583664748076135027572765),(901,3514655),(902,3547451),(903,1860050425496748082),(905,15503335559),(906,3481873),(908,3219733),(910,3350805),(911,702640713217089569),(913,3449113),(916,3416349),(917,3514653),(918,3547421),(919,981886975428763675),(923,9150593972441799458873),(924,3547423),(925,14499591230488700059682),(926,711652313672458273),(927,37783211944482009621430304),(928,1139527267917562050),(929,990912324880752787),(930,3186983),(935,63144090313623758366330402801736433681),(936,26297162180433289144352782),(937,76170997470230225832083610),(940,106664037671058),(942,2892087),(944,3449143),(946,3547447),(951,3350841),(952,3383611),(953,1013431426891710658),(957,13872496542762679066649),(964,3547457),(965,1058470171877269642),(966,11745321099),(967,10604134430),(968,94905288935630121780789279),(969,1824012830304206920),(970,126453636219014),(971,1837523629186318408),(973,3383631),(974,106115221397649),(975,3481935),(976,3187027),(979,3383639),(981,284755528881373903497283764246),(982,3514711),(985,3383643),(987,859166961513258265664530341919),(988,3514715),(989,1013431425616593053),(990,8670843511938991063182),(991,1116972981198831736),(995,3514721),(996,128652659474566),(998,4543650976844674457477683794411550),(999,2040035),(1002,57729192615942),(1004,1859767),(1006,1666526483470770226),(1007,15436898419),(1008,37783174906860529969782809),(1009,116562259886225),(1010,4482892891504940055132043203412104),(1011,1139540463198052466),(1013,3416435),(1014,3449203),(1018,123709823385745),(1019,436897544447148049),(1022,1761394),(1023,1139539911764361404),(1024,222104033484806),(1027,11585118278274758623261),(1028,1139534415279964320),(1030,3416445),(1031,11806208973589243494429),(1035,3383667),(1036,1139540462795399282),(1037,1013431425616298014),(1040,87421711753363),(1041,9335110967070192902259),(1045,18136064199188913963876374),(1047,9298212983018788184239),(1048,76473229073771364003094643),(1054,70730278001254219290083443),(1059,6862891440529069260833),(1060,684627416971264024),(1061,1013430323420307610),(1065,864778000075456545),(1067,96218408804497),(1071,8670843519086622007456),(1074,1139534413803233425),(1079,8670983144970533838963),(1086,1013426478082703529),(1089,98967590600871),(1092,1008913531800895521),(1096,6899902034917157068915),(1097,8302021228151058964634),(1101,1008913531800780833),(1103,15503851689),(1106,9335065931624144855244),(1112,309521584070553915114050027549),(1113,542278793642921171429886263318),(1115,9150449853955188408377),(1117,837749804301860922),(1119,864771402066083904),(1120,4464634531228745654297),(1121,27808651527870649867649046),(1122,869296444452053127),(1123,58639802121816486026805382),(1129,1288047087694561297),(1135,1012721393541430119660534218762),(1137,1013430325702025369),(1138,1013430325702033561),(1141,127004935708817),(1142,3689583026114675408906),(1143,106115490029721),(1144,96723400680084068257685536),(1145,76473708734152178757288051),(1146,1589839395187032124),(1147,1134993977180651535),(1148,1139547059865100403),(1149,37782916796570231252451357),(1151,70730241085215083955568755),(1152,76171477090079191346675864),(1155,8302021228151058981021),(1164,8633945523490479399069),(1170,5866771763054372855950),(1174,139103724642491),(1177,626472621359793256983292190835),(1180,1035951073960067161),(1182,846816881224440323224990384150),(1185,869290946088640665),(1188,139101174341747),(1191,12986944724889504055321),(1193,86446866914381592246091807),(1195,26599578129812475840028694),(1198,284745856257174233466464870422),(1202,76473708734156024967446643),(1203,788217356501598353),(1204,123705729695889),(1206,123705729663121),(1208,931005870987166365753912754266),(1209,106114617417881),(1210,123709823377553),(1211,788217356501565579),(1212,309514329630138468605683499040),(1214,1139547060267753587),(1215,337597330710339236539262759284722513477661),(1216,626468390340871114055342456947),(1222,6936818046562150465651),(1229,299607786041985620508739362830),(1233,6899902032168378056819),(1235,128654941454504),(1236,9334894774494520754291),(1237,8080637785666051260531),(1239,126034796857414182844719159),(1241,777502511240898437642916806682),(1243,581890458266250536891381235826),(1246,950359589014364275),(1249,15772115086),(1250,869287097595772944),(1252,1747451636638908488),(1253,3383583),(1254,15089702383366206349318),(1255,490938543972614188),(1256,1117019166458708057),(1259,14942425704640249831496),(1260,3449209),(1261,15053106169082507141192),(1262,15052993577442018517068),(1263,26599578134303431016497166),(1264,819754099772031030),(1265,36574286124865180886564896),(1266,86744006622064543264923670),(1267,123323420671525002857349152),(1268,3088695),(1269,37782916774043986778521632),(1270,2892091),(1271,869290946021531787),(1273,981886983817388059),(1274,56826413324833400894414988),(1275,15839617219),(1276,10551947470165694996494),(1277,1008911880251637793),(1278,864777999537676319),(1279,26297162157928485549760538),(1280,309520072249075010235386822685),(1281,11437526296992653131814),(1282,97024930938033243708383254),(1285,309514328670813196232205615135),(1287,8154325639884241059904),(1288,792357796619918106011788296224),(1289,139103993348298),(1290,557139514502165181710097055882),(1291,19647258394216945615552526),(1294,1040455773099253929),(1295,106114214789273),(1299,9731956871),(1303,2892097),(1305,9335043403179238064309),(1306,29319845686869884500394006),(1307,123708548259985),(1308,1139516820744831129),(1309,12802558334100885135386),(1310,3416379),(1311,37781108803955435071840270),(1313,29319845686888028321480733),(1314,1134987379708313724),(1315,1008886590141939808),(1316,6862904954082770862138),(1317,9150593986729276547159),(1322,3383607),(1323,16712040679),(1324,309519768837001462063827255318),(1325,12654984380961251581974),(1326,16926990787607296603275286),(1327,1139531664017686696),(1328,3449175),(1330,26599578080260235488083990),(1332,10588822942266880737311),(1334,819735405792378934),(1337,9150593984536427307062),(1338,1008911880251703329),(1339,8301904116411758010391),(1343,8302030243596516425758),(1345,720663361889706131),(1346,842261101920067731),(1347,106115422945453),(1349,29319845722916825407553568),(1350,129205167079578),(1355,1053929184693067809),(1356,968361891486376071),(1357,139103993389225),(1358,8154433776309922652310),(1360,4021809071424283148322),(1361,3416411),(1364,123709823778905),(1365,12765664863547799822362),(1367,123708011643033),(1369,26599578080260235488075790),(1371,1135009371148263485),(1374,1135035759427330109),(1375,19647110820264355939139598),(1377,12081004712),(1378,8265123215508995563547),(1379,37783396492986988307603485),(1380,136355281420456),(1382,1035930179481075739),(1384,14362820694),(1385,37781108803955435071840278),(1386,1135030266030686301),(1387,129206173802669),(1391,986375740105891990),(1392,968361341596418201),(1394,1116998273120780461),(1396,37783211921949166198521888),(1399,3039543),(1401,9298010295746184970396),(1403,933974),(1404,102816753819802),(1408,9150598470542459920441),(1413,9298275992726473170974),(1415,284752808613717738307371589654),(1416,983126),(1417,129757875871889),(1418,1117021363333701687),(1419,1040427732532715665),(1421,13651153631026661179442),(1424,1441255788969918496),(1425,1116976274834137143),(1427,9298028310144627318940),(1429,309521584070553912365539541018),(1430,129207784136843),(1431,15503794321),(1432,74961665682618988334882871),(1433,129757406134416),(1434,129207784038539),(1435,309521583664748077784295014425),(1436,139103993348266),(1438,11806479192865622130720),(1439,139104597401820),(1440,7084369466306188484638),(1441,284752808613717738307371589657),(1442,1116999922856960055),(1446,544757696257681158551681302668),(1450,990912328639144083),(1451,139104060407989),(1452,869290946961080462),(1453,11585073225236054728730),(1456,9150593984536695742522),(1459,1135026963334570077),(1460,14698438810),(1463,1013416029702013078),(1464,1139544860908855483),(1475,13872496542762007986201),(1476,12617964804669589348383),(1477,12953493664),(1481,9150598488137598763160),(1482,12214747190),(1486,1013412731167121555),(1487,1139544861244612796),(1488,15772115115),(1490,1053962723422060682),(1493,309504657042854804172140847118),(1497,26599577909122899556614159),(1498,16926990841650492131688462),(1499,11806479192865420607517),(1500,36574286084320138514333728),(1504,436896997509955606),(1507,860241),(1513,62871522074282909435568268),(1521,26296202859679909463449626),(1522,16926990841650492131721238),(1525,1585333595798052896),(1528,1139516820946133145),(1531,4612122915974116999197),(1533,129755325472928),(1534,114362162684064),(1535,36574286205931623916429337),(1537,1585320401322639375),(1538,10551929453568162258970),(1541,11806479192865622065184),(1548,1058466323049701515),(1550,11437373169657520209951),(1552,1035927981598785704),(1554,127005338361991),(1555,12953518141),(1557,1933417),(1562,12952510521),(1566,63145348291007673556275872826944610333),(1573,12618009843415447429145),(1574,873794546387083410),(1576,8486371564852415193233),(1577,139103993299125),(1578,65288746528717261354746001),(1583,11806461178467179749408),(1585,3874140543242767532066),(1588,9150404801458388541468),(1589,30225064172449968842620944),(1592,1933393),(1594,136905037275306),(1599,14020088512500852293692),(1600,36574286124867380446691360),(1605,4021732510230617849890),(1606,16980467944),(1608,1022573837773095336522956595222),(1609,10551929453568162258958),(1612,86441553801713007995387935),(1615,12987052816778589241376),(1616,1013430876934234265),(1617,12618090910408166268950),(1620,309521584070535900715876286496),(1622,1013430876934512799),(1626,309521584070549423609117614102),(1627,1103488024195801248),(1631,837748702038335546),(1634,2398324455051618361358),(1638,136355214311597),(1639,1116998272919207993),(1641,7158124918505697648785),(1643,14020088505352482938909),(1644,1117021356958621783),(1645,871585959133831136440144814112),(1648,11806479223652350337056),(1649,14020088496554242416693),(1654,102816485294234),(1655,106115020071065),(1658,16980467920),(1661,96218408689799),(1663,299616249518986732075724759071),(1664,114852565094406981989965883),(1666,57128423418805974448898184),(1667,35063091916325800731099158),(1670,1035951070940217377),(1671,113643639274792352479641625),(1675,127005338452137),(1676,103366643761299),(1678,869296444452053046),(1679,708156714351824009264122552334),(1685,27808651527885493341773846),(1687,9298023808193931870364),(1689,873796744135131270),(1690,986406526632845459),(1693,76169447916705336953929884),(1694,19647221500728248306376718),(1700,11437499272096421175334),(1703,309521584070576447957808676896),(1704,963870386017198219),(1707,12617969311018801094687),(1708,106114214731921),(1710,12987070831177165439005),(1713,26296202859679909463449614),(1716,837768498281513018),(1717,788217906391597191),(1718,788217906391621767),(1719,986376289995923603),(1721,123708548587673),(1722,114852565094406981922807837),(1723,9298167939323516395550),(1727,810742502202261534),(1728,864790096045736000),(1729,15705383113),(1731,986399381686542483),(1733,7084369463005371957271),(1734,101716571013289),(1738,139104865796269),(1739,1139539913509036205),(1742,869298644482121896),(1743,123159598211216),(1745,8486335539904760856735),(1746,968361891486474387),(1748,788217355763310608),(1751,579422135007155613641502441606),(1758,8265006138415116664865),(1760,76170628652458287555674268),(1772,11745288327),(1774,129207784300717),(1779,15503990985),(1782,106115221414041),(1783,123709018357920),(1785,139104597401788),(1786,36574286124865179275755537),(1787,106114483200145),(1788,106390084357094681826557981),(1790,9150422813659485626426),(1791,9150404799260976144438),(1792,74051171000361621890990112),(1793,1117015863091470423),(1794,1121502422637977753),(1796,1139539913509134511),(1798,1117015867252736089),(1799,1053965472469549145),(1803,284755528844466903997535723542),(1806,123708548317337),(1807,9187347845151808798750),(1808,127004197142558),(1809,34760233285634986286137366),(1810,1540279456910983183),(1811,2398346975798534291481),(1813,127006881996969),(1820,65288783476248604570755208),(1823,1053963273782313164),(1824,819734300642762767),(1829,1134986279256858705),(1831,1053965467771215905),(1832,130305752514731),(1833,1053965470993203233),(1835,1008911879848984609),(1839,824246703410618515),(1842,284752505349182113926925770781),(1844,12802603403636021887036),(1847,824246153520562329),(1849,12483747926),(1850,788217356300263559),(1851,1116991675178483832),(1855,129204361732262),(1857,1058470170803527819),(1859,139102986281117),(1862,124806650757288),(1863,1053965470993154081),(1865,9150566931049000927325),(1868,12618009843414642122777),(1870,1058452577677959343),(1871,12953518113),(1872,8080547705428576125083),(1874,103367622207080622914215958),(1875,1860034480363323414),(1878,123708011520153),(1879,11437499272096421175318),(1881,1139513522210095258),(1882,810742502202212376),(1884,96218677321863),(1888,963853886832238615),(1889,98967590600843),(1891,2040042),(1892,1008905284121591904),(1894,8080547706528893100187),(1895,98967791960232),(1897,11744403495),(1904,1053948428026060816),(1905,1058470171944280203),(1906,29319845722928919699783711),(1909,986376289995956359),(1911,11585897383967863488556),(1912,1819518574713471015),(1913,197919140159528),(1919,12550774955),(1923,12987052816778924843040),(1927,123617129618052973334986786),(1930,720663362091032723),(1932,87421711687819),(1933,1116971880478400527),(1936,15571099793),(1939,1360014),(1940,319503),(1942,1392806),(1944,18136064199188363872485390),(1946,11806461178465904492561),(1948,864778000343892001),(1950,11806208971389213605905),(1951,1139531116342124698),(1957,1049465169229766826),(1958,1585320401054203919),(1959,136904701354157),(1960,12550758539),(1961,104576695600647841765384221),(1963,869298093518168209),(1965,16980467793),(1969,8043744286519219970071),(1971,981871590655615111),(1973,8043618185727237677083),(1974,76472675473257231524511897),(1976,113643491624268673533354039),(1977,8154420235271450837128),(1978,129205234262170),(1979,101716571005067),(1982,1012665177679264895597375979554),(1983,810742502202245148),(1984,111829881506892948957519927),(1985,138554170474685),(1986,1135035763588341853),(1987,127556302250144),(1990,128655813476472),(1991,1139535513248047272),(1994,106115221364881),(1995,10551974491763392094230),(1996,1392782),(1997,8670956114573656211590),(2002,9150566947541339070491),(2003,9150422813660022513722),(2004,106394622395774242019573792),(2006,8265123235304366096417),(2012,9298275991627162722397),(2013,1810637),(2018,284753715345052498618726211606),(2021,1058470171877269679),(2026,11585046203638290464813),(2027,5608458783280471924752),(2028,74961702814824861019668632),(2029,9150548933144977547322),(2030,8043618171438351753274),(2031,8043492068451037167649),(2032,121510666264714),(2041,1035947771532107803),(2043,1139532216458035389),(2044,7158178974346951868550),(2045,1035945572240924761),(2046,1013428676904624273),(2049,1400667868462891030),(2050,1008911880251736097),(2052,16980467913),(2054,7084401006900166336668),(2055,8043428983966091452445),(2057,8634094157671681089708),(2059,1933507),(2060,86871284777103),(2062,127005338247303),(2065,1022419930287661190),(2066,7158178969948368552070),(2071,878307490922766367),(2072,9150593972440189042721),(2074,139103993151675),(2075,1035930179346604093),(2078,9150449851754554531870),(2081,10551803340134145040398),(2089,139103993348314),(2090,1139534415279677597),(2097,1008921229187932304),(2099,106114483200033),(2100,96718677800160054364004384),(2106,127556973445291),(2108,103371643899066700337438802),(2111,1359887),(2112,916113412467674390415538610231),(2113,930978063257944152151251673116),(2118,126456052400296),(2126,104576326557677776622018591),(2128,309512515282083774287235506198),(2130,9150301219222755262584),(2131,13023964301730452537376),(2135,58337533795941580274901050),(2136,968380033428332691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222410484d9090d 0x29d40438ec30092 0x296002900513f6 0x3b0c53a804909b1) (w 0x82480289fb010e 0x4f462a40cd800a 0x5c47bb803a81cb 0x27ec53a80490412)) (q (w 0xf74229808c81e7 0x29406680f3021a 0x67404280871d86 0x82401b8a75200a) (w 0xf7407480051112 0x29406680f3021a 0x214761888913f6 0x1453a9005033a))) (q (q (w 0x2960438209006e 0x78400980490fc9 0x6640998105010a 0xbc10480a507ce) (w 0x27ec8028a75006e 0x21604380051112 0xf74009832309f1 0x4cc08282470092)) (q (w 0xf9c24386450332 0x21c04280810112 0x29d480289fb1112 0xdc01780050412) (w 0x15a406186028103 0x13c4c687fc810b 0x214322838d1c72 0x15a401782090112)))) (q (q (q (w 0x21601b83e50102 0x27d4027843b04fd 0xbc10483e5010a 0x40bc44e4085806e) (w 0x17fc22d8a9c810f 0xbc10486bf15f2 0xd2c0b5804b006e 0x21c13f8133020e)) (q (w 0xbc0028209010a 0x12c2042c0810ad2 0x13c19789a303aa 0x4cc0e886a88113) (w 0xe8c40d8089002a 0x1ad451b85ff0c06 0x1410486c30ffa 0x2042b48037005e))) (q (q (w 0x3dcc35440a5810a 0x206c04480150266 0x1ff451b85ff0c06 0x21401b802f000a) (w 0x15a405280e50092 0x180a024c2090102 0x12479c8017007a 0xbc00282090ad2)) (q (w 0x20400280710102 0x2040a88082802f 0xbe00280170022 0x204017809f060d) (w 0x268a017c08109c2 0x347a887fd0d86 0x5c0178f39033a 0xdc0078005006e))))) (q (q (q (q (w 0x369478c803e800b 0x269a00bc2351532 0x155c01d402f9ab2 0x4bc78c87c8806f) (w 0x6443e44037806e 0x26d201bc0370326 0x28c01d8305053a 0x393c1148887006e)) (q (w 0x17ac4a38e531d1e 0xfcc1f7802e806f 0x82420c402f806e 0x269a01ec037005e) (w 0x3d5c01e83971bee 0x218a017c037005e 0xbe02c802f003a 0x88c41d847d10c5))) (q (q (w 0xbc4438a97044e 0x11f2017c209006e 0x7644d34037847a 0x287c08c89171472) (w 0xf4c19a403d847a 0x37b43e5888706da 0xec28785f312e6 0x245c01789b5099e)) (q (w 0xde01b883b0232 0x270201fc74f0759 0x25ea01bc03d006e 0xf635f86b319b2) (w 0xde01b8049936a 0x24c411e84b30075 0x3c401d4037806e 0x20628789b480e3)))) (q (q (q (w 0x5ec4df8e05110d 0x3e143d588c30a96 0x245c094802f006a 0x13ac01b88a90232) (w 0x183c4bd898b0102 0xdb45f888868107 0x34ac5f18f850b4e 0x20c49883190316)) (q (w 0xbc4c5808109d6 0x245c307897b0252 0x20e01b88a90232 0xdb451e8c2716b5) (w 0xbc6028be30e62 0xdc454860f12f6 0x46448b89310632 0x43436b86ac810b))) (q (q (w 0xfdc7b681e30de2 0x5cc0bc88870492 0x24c401b88a9010a 0x3c1c1e7806a810b) (w 0x1f045ad831706be 0x1ccc4e58a3d0ec2 0x5e47cb8e650e62 0x2142cf85cf110e)) (q (w 0x102401789a511aa 0x183c4bd812902a2 0xc6404180371152 0x21608c89171262) (w 0xd7c78383cd00d5 0x1d843e08b5b0532 0x1ccc4e58a3d101a 0x4a46028be30e62)))))) (q (q (q (q (q (w 0xdd421b406b8632 0xe240c7876b07a2 0x22419c8ce28113 0xa9c2a285490113) (w 0x3abc1af8f070bde 0x272c40687610f82 0x27e18c87310e66 0x139c34985451a0d)) (q (w 0x4a40178bc08147 0x46448b860f12f6 0x300a052c0371152 0x33640980c38f8e) (w 0xd7c061c0c30ec5 0x3340528089054e 0x10240a8809f1926 0xc6404289c10146))) (q (q (w 0x183c4bd81291262 0x46448b80371152 0x22646a89a5005e 0x9e41af80210e01) (w 0x31fc3e583d10eca 0x224783837b06e6 0x61c04f8c93019a 0x10240a8806b030a)) (q (w 0x24c418c80851382 0x22a4307897b0252 0xbc08c8917006e 0x3072035c8d5134a) (w 0x27c649806b0186 0x102401789a511aa 0xc6404289c102a2 0x46448b81291262)))) (q (q (q (w 0x183c4bd80371152 0x2262bc883a80d7 0x23542a489c907be 0x25ec094802f134a) (w 0x22a408c89170c1e 0x8c06f409f806e 0x355c052c5f308be 0x358c02d8129161e)) (q (w 0x1d8c3e387ad17c6 0x26fa061c319183a 0x30c04fc54b013e 0x235460e87630e16) (w 0xc64051802f134a 0x46448b81291262 0x183c4bd80371152 0x2144e0806b0b62))) (q (q (w 0x183c04f897a819b 0xec4e682fc813f 0x1c2c3b0835f0042 0x23544ee809f0e66) (w 0x24c418c80a3134a 0x22a408c89170252 0x16c4307897b006e 0x27e04289c100d6)) (q (w 0x272c53087c10971 0xa42051c02f0e66 0x84072c6fb0e8e 0x3a63b1835f054e) (w 0x1f1c6ab80a50a71 0x6140c380e90f5a 0xbc04f80a3180a 0x22a4307897b0252))))) (q (q (q (q (w 0xc644d288d5006e 0x16c408c89171262 0x33404289c100d6 0x14e422f85f2813f) (w 0x28e2d889db13ba 0x4a401380490a71 0x46448b860f12f6 0x1c12052c0371152)) (q (w 0x27345ad83d1079a 0xd7c15380a3014a 0x28f43b08a610f82 0x324c39887331396) (w 0x270403580cd013e 0x23544988319010a 0x25ec094802f134a 0x22a408c89170c1e))) (q (q (w 0x167c783406b806e 0xf840d089bf01ce 0x46401782491c0a 0x20c035860f12f6) (w 0xcec19c81c0810b 0x2f8c1af82a70712 0x1d8439887290252 0x20ea04fcc050e66)) (q (w 0xf0403b841d04a6 0x1c0c08081c1037e 0x1dbc04f831b062a 0x54420488d50e3a) (w 0x245c60287310e52 0x1de4df839f0232 0x4092051c4d11dc1 0xeec1dc82d5035a)))) (q (q (q (w 0x2a1c08081c10782 0x640008311062a 0x1db438d8077013e 0x28c3c9843713ba) (w 0x26fc51a8545073e 0x35746fc85b50a92 0x1ca43e08085110e 0x269460287311396)) (q (w 0x544204802f12c6 0x46448b897b0252 0x270404180371152 0x6307806b006a) (w 0xa9c1c483db19c5 0x660948c1d06be 0x1c0a03bc0950111 0x14e402d84ed0046))) (q (q (w 0x1ce43d38c931aae 0x4a42f787cb0f82 0x245c01788d50092 0x25ec01b88a90232) (w 0x1a22024c0010c1e 0xe7c4df805b8d1a 0x27044bd802f06da 0x20e307806b006a)) (q (w 0x245c017854b0929 0x25ec01b88a90232 0xbc77240858c1e 0x183c4bd8119122e) (w 0x1b8a044c0371152 0x4041e081c50946 0x6418883150776 0x1bdc38087170ece))))))) (q (q (q (q (q (q (w 0x1d944068c9300ee 0x1f2c3e187390e5a 0x15144ee80a30be2 0x221c0bb81750112) (w 0x20c04289bf1c0a 0xbc4d288d50092 0x54408c89170812 0x27044bd80371152)) (q (w 0x5cc307806b006a 0xf8407340198002 0x167c2da88870492 0x270400081730032) (w 0x183c08c806b006a 0x1ad470740018102 0x218c2ac89bf0bd6 0x56c4d540198002))) (q (q (w 0x344da850f0f1a 0x1f1c4a740378c1e 0x24c413888a88093 0x165c5aa8173034a) (w 0x1d94757893080d7 0x1a2c3d789c116e2 0xdf44608c4b0586 0x245c0008863023a)) (q (w 0x2ac45440778232 0x5cc498830504e2 0xed42da88868107 0x6ac0d089c11152) (w 0x1f2414e8083006a 0x13942cb806b02e6 0xdc01785eb00ee 0x183c4bd811d06fa)))) (q (q (q (w 0x3b1c4df850f0c22 0x245c00088630032 0x72434440378232 0x143c01b859f0bde) (w 0x26fc1be8019005e 0x183c4bd811d1d8e 0x46448b800110c6 0x12ec5594019936a)) (q (w 0xde351894f096e 0xa3c2f7875d06c9 0x76448c82d702c6 0x18c459b4035806a) (w 0xdf401a89c105ce 0xdc454898b0d8e 0x4431897b0032 0xd60178119122e))) (q (q (w 0x24c448c88fb110d 0x295c07884c50ca2 0xd44df8f8d029a 0x17ac4da80371152) (w 0x25ec00c898b005e 0x46448b800110c6 0x1ad44df40198c1e 0x470788630ab2)) (q (w 0x601d85eb0032 0x1e2437883c118bd 0x17cc4f187cb0d16 0x27643e383d88033) (w 0xd601787830f0e 0xa9437f87450bc5 0x360c337406b9a92 0x258c00c8a33098a))))) (q (q (q (q (w 0x1de0008947005e 0x19b433284a90b31 0x1a340d089e3098a 0x27047c28abd1422) (w 0xf042cf828700ee 0xd5401a894718be 0x1de000802f0d8e 0x269c0ec86b91421)) (q (w 0xd462f83c112c6 0x44a3802f0d8e 0x26d201ac07706aa 0x644e04077913e) (w 0x1dc26289e30d1a 0x251c017859f006a 0xc641af40198002 0x149425e89fe806b))) (q (q (w 0x263c275818b00ef 0x21616e882a8107 0x32a2044cca3131d 0x3f2c01d40958792) (w 0x15dc45c801a813f 0x12b42c1818b0c2a 0x13ac3d58e170ac2 0x253c24c80c28037)) (q (w 0x3abc3b187c7069a 0x23244c2890d124e 0x296c651401b8036 0xdfc1f889e08147) (w 0x1243b140a59292 0x1265a18eaf096e 0x2d0c18c84c11769 0x33685383908187)))) (q (q (q (w 0x27943518f4d03e9 0x298410d853681cf 0xd72074c9d90ec2 0x46431340f1851e) (w 0x406380874881e7 0xc82083c40b06e1 0x1c0437b8279078a 0x1ce479a81f5024e)) (q (w 0x6140c387cb0f12 0x209426787f70be6 0x42e45a89111c82 0x4a45b080e7123d) (w 0x15c09480e6821b 0x1a8c4ab8c9e81cf 0x4460bd88c2821f 0x22653080e90111))) (q (q (w 0x35fa090ca61127a 0x13c327412798a6 0xd2099c015085e 0x2c09940358252) (w 0x2d8436989368267 0x3f1209acad1124e 0x3d4c43941398252 0x44209dc159121a)) (q (w 0x246c4458e930252 0x4ec2608b888223 0x1ce43d687b91a3e 0x1a3433b87f10fde) (w 0x21ca09dc4eb0222 0x16b47ee85470272 0x39a4555413d8b56 0x184c30487d1027a)))))) (q (q (q (q (q (w 0x44409d89f3022a 0x20c49a411189d6 0x56443940838252 0x4ee1e486f905a2) (w 0x24d2099c0110265 0x326209ec9030af6 0x42c48d41418b12 0x2b44482890314e6)) (q (w 0x22b45d5883e8217 0x23d47834145926a 0x52e0948b94828f 0x234a0a6c4330265) (w 0x2094064c4cf0192 0x7744a241539236 0x57e5348c9282b7 0x3a320b3c6cb1359))) (q (q (w 0x414c0b4ce8716ae 0x2d6a0b5ca9b0cae 0x252c48d89c70792 0x5c64b7858082df) (w 0x160442c41758a36 0x25540f585fb042a 0x14c25a417b927e 0x154c19b4053933a)) (q (w 0x1f1c2f785110852 0x1dfc3c383591396 0x76454d88f11ad2 0x63e49888b91256) (w 0x6242aa85530689 0x12d464083d507ae 0x24dc34685a515d2 0x24d448188b7031e)))) (q (q (q (w 0x24a449588b9123e 0x76420b8e768313 0x26fc48d84b51536 0x764439418f933a) (w 0x169c62981691efe 0x5a632b84b50b3e 0x5a448780d304c1 0x34e0c590531536)) (q (w 0x12d41bc803d0031 0x62c0698999122e 0x36042cf8b568033 0x76425a86571536) (w 0x644828941128e 0x1b040c4818b031e 0x1d8c03584148033 0xf141e182d90f0e))) (q (q (w 0xc641bc82d117ca 0x169447089b1123a 0xb4201ec18b096a 0x267c487806b8792) (w 0x12d201ec18b007a 0x25044a680d38b4a 0x62c00c8053007a 0x1d4200cc6c10312)) (q (w 0x4a43db858b097e 0x13ac0c586c10052 0x1415a80c72062 0x234a00cc1eb0032) (w 0xf63bf88271396 0x14e62988311011 0x7644be8e8d0c3e 0x3bca0b4d0531536))))) (q (q (q (q (w 0x1cec36686cf0fae 0xc54184830b13b2 0x234c6628abf0e66 0x2b440a488270132) (w 0x1604427851b17fe 0x52645c892b1246 0x52443a8fdd1161 0x22dc0b489370d1a)) (q (w 0x247c49a89311206 0x52636080191246 0x25ac4df81691235 0x1bc31283008313) (w 0xbbc56b8c8d091a 0x20c462986f313c2 0x27dc30f81691012 0x195c8298a9b12fa))) (q (q (w 0x17842c0886280df 0x258c48b8b1504e2 0x62601d818900de 0x16044fc8e930d61) (w 0x1de4433870b0f72 0x246c4e3816f0fc2 0x63e0c5896b1296 0x13bc40a87390259)) (q (w 0x21cc088813b1aea 0xde40ac88b5123a 0xe62088c18b070a 0x22d448e887301b6) (w 0x62c08a82d10822 0x2f941e48174825b 0x4b40ac831905a2 0x4460c7818b0222)))) (q (q (q (w 0x2b1c428858110ed 0x24ec482894d04e2 0x62c0c4818f0222 0x44600c86c10292) (w 0x25ac3608cff14d9 0x2c00880151246 0x13843008def0b3e 0x82400282b513fa)) (q (w 0x560f580190222 0x66494810d15a1 0x247200ac0150a1d 0x2b42069c90f01a6) (w 0x1afc7b1410d8ffa 0x23c43bf8a551d5e 0x16ea088c90d06f2 0x203439789cd13b6))) (q (q (w 0x49416884670a26 0xb6c5dc8ae90f02 0x1a348348a590792 0x24341bc81111322) (w 0x249c4c288c90d82 0x5ec7d64111931e 0x444287412d83d6 0x5449f898b025a)) (q (w 0x194436a86de802b 0x44634683c90cda 0x2f8c39886c9135d 0x17c2096c1391932) (w 0x1a9209cc4c70b62 0x40241ee80b70a3e 0x276a09dc8f906fe 0x20d40f88beb139a)))))))) (q (q (q (q (q (q (q (w 0x272c3e385f1103e 0x1e1c25d809d0132 0xf246058a170efe 0x5d630481ec8293) (w 0x1b7c3708ce11541 0x1cc44e5880d0efe 0x18d44eb87da82f7 0x240c35f80188313)) (q (w 0x23e408d40198d82 0x1fa0c7c0150237 0x2d409c871105c2 0x1c543e384f30752) (w 0x1e143c381870ee2 0x302c0a28a170efe 0xc642678d3d0792 0x246c41f8f1b138e))) (q (q (w 0x17c203fc1eb11ba 0x1f1c3cb80b50942 0x15542a989cd0e2a 0x11b409287850f0e) (w 0xde42c28abf082a 0x23844d888411c96 0x1f440ba40b5923a 0x1e4c13987a311be)) (q (w 0x185c4e784370f2e 0x4e45f581870b5e 0x1f1c0f98c7f0dbe 0x1e1c4e58817101a) (w 0x1a34605877f0f02 0x52205ac0b50792 0x390447b806b03de 0x15fc0f5807f016a)))) (q (q (q (w 0x13cc1ef407f802a 0xdbc3bc86ff0e16 0x2d61858309020e 0x52615f87010e99) (w 0x29645058191824a 0x5140c38185016a 0x3c6c4e383190612 0x26b446e891b107e)) (q (w 0x2bbc2f140b583d6 0x9820a2c7490d22 0x247418c83791ac6 0x29cc1c08ca88327) (w 0xf2436086bf0216 0x275c0a2410b8032 0xab4233826505ba 0x282c6548ae90c2a))) (q (q (w 0x42c18c837905b6 0x2d40c983c90d1a 0x1b0400c818f00fe 0x1ac0f78a588217) (w 0x42c72088f706f2 0x63c03f80b503d6 0x16ea03fc6c10032 0x1e042898467101a)) (q (w 0x32a457482db016b 0x1a3418c9069147e 0x243c39b80990792 0x264c4ce8833133e) (w 0x15fc00c818f00fe 0x35a203fc6c1002a 0x2c4c2858c531536 0x42e49186570396))))) (q (q (q (q (w 0xb6c2aa82ad0311 0x6263468ca915d2 0x72c0c7ca9b1ced 0x188c6cb41939236) (w 0xec54d8c8d13c2 0x165c0b9819305a2 0x314c379851f0782 0x2c4c28583dd167e)) (q (w 0x7ac0a788f90cae 0x132c22784c28327 0x1f4438089d7013a 0x1394240867d0c12) (w 0x6762cf85970b32 0x145417184cb139d 0x2a2c37089eb0be2 0x1f1c1d48139033a))) (q (q (w 0x1dc43cd8817101a 0x1e1c0b98187030a 0x302c032877f0f02 0x1b8a032c3c90632) (w 0x1fb440582e9033a 0x1dd43b88c6b0f3e 0xaac083836f0eee 0x61c0b983c90632)) (q (w 0xb740c8419d830a 0x6140ce8a0b14b2 0x6460328319030e 0x1e942d7860909e1) (w 0x47c38185f10fa6 0x301404d809d0976 0x1f1c3f681f303e2 0x5bc3bc87750e16)))) (q (q (q (w 0x23744d6857f0322 0x64648d8319138e 0x152c3e887a302e9 0x16bc0c189d7086e) (w 0x1f1c63f813917d6 0x1e1c40b880d13b2 0x24443bf87810f06 0x60c78341758d1a)) (q (w 0x2fac35f8ad114e6 0x204c40887c713b2 0xaac63582e90dbe 0x5d46708c0b167a) (w 0x22d448e83c90d1a 0x9820bac57f1222 0x10543bf8a55183a 0x5820c1c3790632))) (q (q (w 0x352452a87f90d7e 0xf0c63582ad054a 0x23841bc80b3078a 0x1c040a2419d9362) (w 0xea401282a505ba 0x29543b88a031d5e 0x6140ce8c5f0efe 0x23841bc8319030e)) (q (w 0x26c0a4419d9362 0x1c2c51e81f31366 0xa946a487630ebe 0xf0c08f812518d6) (w 0x6741688be5078a 0x2cc47089b10306 0x276a04dc3790632 0x4942aa86150e06)))))) (q (q (q (q (q (w 0x2ba40c3818504ca 0x282c52c8ca905b6 0x26c1e4868d00d6 0x6440ba831906f2) (w 0x1fc05980190326 0x2d204dc0150d82 0x32a416d8ae902f2 0xf24346806b20d2)) (q (w 0x26744cf890f0e6e 0x640c9809b1326 0x542bf86c100fe 0x4a452c40198a1e) (w 0x26e09480e880ff 0x43a059c6570b51 0x1afc568854b0252 0x25044a586c1120a))) (q (q (w 0x3c6c51f40198032 0x170c597888b138e 0x1bb205ac7730b8a 0x3a63b985bf0c72) (w 0x43e0e58c53031d 0x2b4c43385811115 0x2d408789c70fc2 0x24d448d81290632)) (q (w 0x2d656881eb0262 0x153c2dc80df1d4d 0x5dc04e84c10efe 0x317c2538ca915d2) (w 0x24ac08a88751336 0x24dc34681291172 0x30140b98596813b 0x26c161873309ca)))) (q (q (q (w 0x2742c08dfd109e 0x2760f58131126e 0x274478810b0079 0x2b4448188b70252) (w 0x1b0435f80b501d2 0x5400c81eb0262 0x2b94075816c807b 0xff424181b10cd2)) (q (w 0x13842cb81c704b6 0x1bcc2fe851f0a5a 0x23cc0598b3f18a6 0x27609884cd0cae) (w 0x21cc634807f1119 0xc24185817a80ff 0x390441281f31a7a 0x24742fe868d09c2))) (q (q (w 0x5e416888b50072 0xb4a03fc11500fe 0xc6452c8d630982 0x16040368ccf1d82) (w 0x3a401e809d00fe 0x4c435f8ad1016a 0x1b040f580150032 0x2b4c43b403d8a1e)) (q (w 0x15fc2e28a0f00ff 0x154406140b58bd6 0x4a44a58851199e 0x1fc4a640c3920a) (w 0x7ac098809d0b02 0x247c4828319016a 0x1afc56881290186 0x6400a86c1120a))))) (q (q (q (q (w 0x66287803d123e 0x167c0338d010085 0x3a1c54d8ec8807b 0x127c2a3407f98a6) (w 0x1b7c36782dd028a 0x103c1568c7f0752 0x10c0b083c90d1a 0x1dfc3fc803d00fe)) (q (w 0x1d7c52a8a3d101a 0xa439b8319183a 0x40c406382b50d82 0x264c4668005200a) (w 0x143c00c81eb043a 0x7ac3fa89fc807b 0x2762e280438412 0xf40f581310d2a))) (q (q (w 0x109201ec0150032 0x202c40987a70f8e 0x66c33586510dba 0x1b04014812900d2) (w 0x2534346863909be 0x24ec2cf84910b9e 0x25042a581eb13f6 0x360205ac005056a)) (q (w 0x30e6298e871536 0x78c077804b1a09 0x4142cb836305ea 0x82406180690336) (w 0x25044fd8a75000a 0x252c0f5836b016a 0x143c00a8019007a 0xf404e836a8097)))) (q (q (q (w 0x12c00a801903d6 0x266426480e68033 0x6435f8ad1122e 0x640f58e530d82) (w 0x12e4ee89e6807b 0xf600c803d128d 0x379c2e280870ee5 0x1dca021c1eb0086)) (q (w 0xf400a8de712c6 0x130429d40698032 0xc641bc899b0252 0xf044df8931122e) (w 0x2b44272851f173e 0x23e435f8e3f107a 0xf43608019002a 0x5e4443408780d2))) (q (q (w 0x26fc498891705a2 0x1b0400c8087022a 0x2765028410810f 0x2e7c71f851f1079) (w 0x270205ac8f90d7e 0xf0405a893114b2 0x1604667851b013a 0xf400a808700da)) (q (w 0x21e03486c10032 0x25bc2ca817300d5 0x248c2be896b1212 0x1a40438431085e) (w 0x143c360803d002a 0xf40218019128e 0x1b0c24d4015802a 0x5448a8015007b))))))) (q (q (q (q (q (q (w 0x6c41a883fc8087 0xdfc59987e30b22 0x23cc32b8cf50276 0x544974069829e) (w 0x19740f58068810f 0x25940ae804303b2 0x1f7c32b864920a6 0xd5c4dc4069802a)) (q (w 0x7ac829814f00d2 0x26d402180150fbe 0x1b0c48a4043802a 0x353c1bc854b15a2) (w 0xf244dc868d15d2 0x622034c92f1376 0x234448a806506f2 0xa5c01e83c91342))) (q (q (w 0x26ec4dc899700d2 0xf60218015125e 0x26d2021c0151371 0x160443040b5802a) (w 0x108c7f040c3910a 0x195c4fb87ff0de6 0x71c79f40e7859e 0x17f41fe851f094a)) (q (w 0x186c59f8c530166 0x27dc30f880901ce 0x2ce4509897d1bba 0x543ef865712ca) (w 0x2ce00a89bb007a 0x2d2061c95f0185 0x36541fe40b38166 0x2d621182b30ffe)))) (q (q (q (w 0x218205fc0bf0821 0x62c2dd40e7870a 0x96c4e781b905d6 0x17f436684e108ce) (w 0x17fc3b8880d13b2 0x167c2898617093e 0x150c3bf87810f06 0x25459e8ae9017e)) (q (w 0x1a342f581eb01ce 0x2aa408840e78792 0x79c132816481d3 0x203436f86e1093e) (w 0xf243468c0b0f02 0x134a082c3830702 0x2054085c73903d6 0x194430186df04aa))) (q (q (w 0x1a34088866d0a86 0x9a433c410f8792 0x127c1748c8b04ce 0x1fc440a86df0dc2) (w 0x41408784e10216 0x39c1e4868d03d6 0x5401e80b3010e 0x41602183830702)) (q (w 0x42e0a881b90185 0x3a456684e10a69 0x2ba43bf859f1396 0x39c0858105167a) (w 0x10c34680870792 0x2cc01e801503d6 0x10e23089ce807b 0xf600a803d1289))))) (q (q (q (q (w 0xdfc56483572019 0x1b7a059c1d90cae 0x1aea073c6190c2e 0x2452074c61b0fce) (w 0x2c846f9410586f2 0x278c3e5868b0f12 0x41433684c5193e 0x195c3fe8ad10a96)) (q (w 0xf435e89b5132e 0x11e43a0410f802a 0x1f9c07485e70cc6 0x26d4074c657202e) (w 0x26e401e8015021e 0x43e00a89bb002a 0xa6a088c17305f5 0x26240c5810f0db2))) (q (q (w 0x30a08fc087002a 0xafc13b831d1c4e 0x1bf4001874b0eae 0x99c06c805d01b6) (w 0x7c3b88791075a 0x2cf41cc90a10efe 0x47c4cb86bd020a 0x544dc89890316)) (q (w 0x21c08783c9007a 0x7e3fe849a8007 0x52c2a58111094d 0x41459e87fd15a2) (w 0x26e41e48997003e 0xf4043810f0006 0x93c1db401f802a 0x7d40b98acd1126)))) (q (q (q (w 0x2b444e5814b094e 0x41459e87fd0efe 0xf2400a89b90d7a 0xc0988087021e) (w 0x251400f81eb007a 0x83c0614003802a 0x5c4434401f842a 0x87400f8996807b)) (q (w 0x544a28003002a 0x268402589ba8007 0x195c32e8b32802b 0xa9c13180e4803f) (w 0x17fc7fe87728097 0x21e128889280bb 0xd7a02ec25900b9 0xc6475781850096))) (q (q (w 0x18fc4b988728097 0x7ac08c81f52086 0x12643c9880081b3 0x17bc273845f004e) (w 0x277c0b385390be6 0x108455782c481b7 0x2c3a072c36d06fa 0x95c16241058982)) (q (w 0xea42a883c1083e 0xc0c51e82bd020a 0x358c75780930ebe 0x5e4000899901ca) (w 0xc64094803b0aca 0x4644df8931122e 0x20940bc87f6820b 0x25cc68e8f9510e6)))))) (q (q (q (q (q (w 0xc9c439410f8232 0x38ac05289c5123a 0x54c597901d08b2 0x97c087863f0192) (w 0x7ac08c891b14e6 0xa9c06d40a58bd6 0x1d8453087c1006a 0x2ed439989cb13b2)) (q (w 0x32618c81291926 0x84011900306bd 0x18a483a88b28043 0x1594182830302e6) (w 0xec06480930252 0x25cc2fa85648047 0x4a40118e030a96 0x2b44082803b014a))) (q (q (w 0x255c2f940238bd6 0x240c5b086a30252 0x2b4408c85eb0046 0x29612b88e48047) (w 0x25c18683cf0109 0x29941c384ed096e 0x21346ff817913be 0x1c5418b80a50c7e)) (q (w 0x1ccc39a8a3d0e46 0x21cc06c81790e62 0x56472088250076 0x22d448d890f00ba) (w 0x102401c89091222 0x21656881eb0232 0xebc19c82df0e75 0x1d1c37d818700c2)))) (q (q (q (w 0x98c01382a70522 0x29840b380350a72 0x13b451e89d90ec2 0x277c5da87310e66) (w 0x9e18c81291926 0x12c3b187ad1c49 0x4a418c8021030e 0x8601381291766)) (q (w 0x9e70189731101 0x39421082511115 0x2647eb404b86da 0x2940258d631e36) (w 0x5e45b4802700ba 0x842a1856502e6 0x21409483190076 0x27645c3402195a2))) (q (q (w 0x277c5da87330cea 0x9e1be81291926 0xc1441386291e41 0x213c01380930132) (w 0x24a401d80a51bfa 0x8449189351206 0x8656881190046 0x20341e88fd50dbd)) (q (w 0x2ed43988f0f147a 0x1fac3ee402383ea 0x7d401187310fa6 0x1afc01040238632) (w 0x1a344c740218a1e 0x6a013c6791322 0x152c4b9885906fa 0x15947d289f30316))))) (q (q (q (q (w 0x6e09485eb0232 0x1a341be86810ef5 0x169c0b588728097 0x3dac25a80d30b3e) (w 0x17ac08c8917121a 0x17400d826080bb 0x5aa00dc03b0042 0x4d409e90090ce6)) (q (w 0x24c435f89230bd6 0x840f581190036 0x4b4041401b8a1e 0x98402ec18b0632) (w 0x8408c890f1306 0x95c40440858036 0x158437c884d123a 0x1b4439890909d6))) (q (q (w 0x24347b582610232 0x8408c80391236 0x10e43de4099810a 0x8c12880931716) (w 0x26442b2868d13e6 0x26144c5803b02d2 0x20c02e89551192 0x26404280210252)) (q (w 0x3f74461402384c2 0x2ffc427897313e6 0x240c493812909d6 0x24dc130868d0232) (w 0x24a4498803b02d2 0x8c49189351206 0x143c00d80210232 0x4a403b401b8d66)))) (q (q (q (w 0x18da010c18b09d6 0x8244a140238b5a 0xce416f88ec80bb 0xebc84e805f054e) (w 0x2a8c0fb8eaf16b6 0x184c39c87650e1a 0x328c71187af0f52 0xad40948543095e)) (q (w 0x62c0148319000a 0x287c67790ae80bf 0x84c106884f10ea 0x58444540778412) (w 0x3e1c7a783f30c62 0xaf468b8ecf03b2 0x28f45ad83a902f2 0x3abc19a875f100a))) (q (q (w 0x107c5c5836d0782 0x82418c803b1d3e 0xad408c80290252 0xea041c01b000a) (w 0x24a41f6853d00ba 0x17600d81eb0106 0xfcc17b8079110d 0xaf468b82ff1d9e)) (q (w 0x28f45ad83a902f2 0xf041b68eaf0ebe 0xec20f8b8b0842 0xa409482090632) (w 0x6c00282b50232 0x37bc27088268107 0x174041892300ee 0x266200dc01b0412))))))))) (q (q (q (q (q (q (q (q (w 0x6c287402f805e 0x600089988037 0x7ac566897310c1 0x20e08b805d8036) (w 0x394475c80ad0605 0x15341f788b31d9e 0x1ad41ce8ad10836 0x1744dd804b1372)) (q (w 0x7ac5668b33003e 0x1034041817301e6 0x21600d87df1dc6 0x262204cc3f706fd) (w 0x26e2064c18b0036 0x2641ce89bb0096 0x214566805d0f3a 0x3cc0f580830192))) (q (q (w 0xda041c01b0002 0x1ff4568805d0a9a 0x3e5443040378106 0x35241b6801b076e) (w 0xa3c1d787750ec2 0x24c1818305057a 0xbf408b870b03e6 0x17601b83190aca)) (q (w 0x19bc2c98e511e95 0x13142cf84e50cda 0x152c64f8f0720f2 0x6c0f581191372) (w 0x20e3fe8ad10cbe 0x50464f8f5b052d 0x298404189891372 0x30144e587c10e66)))) (q (q (q (w 0x17432f87fd15a2 0xde00d8001006e 0x320202ec2bd1055 0x2452041cd4f186a) (w 0xec00d8119006e 0x3b3a01bc01b132e 0x7ac0798b8b1a1a 0x6c000803b0412)) (q (w 0x16dc00f4037806e 0x20641bf842b016e 0x6c497401f8cae 0x43201bc037010b) (w 0x245204cc1190296 0x2de05281190a36 0x6c0b980871599 0x3260f580370262))) (q (q (w 0x2dc06485651229 0x4c400d8119010a 0x17205bc1eb006e 0x140c20f8c4d0782) (w 0x21e12885c5010e 0x40dc1b28ed31055 0x1ccc3b0803b10c2 0x2454069c9b903e2)) (q (w 0x2b4407489bb010e 0x32401d87fd0cbe 0x29405b8099010a 0x6c0f581190262) (w 0x33344624087806e 0x1ad46e081d103fa 0x16042c78569019e 0x44c28d8a771ae6))))) (q (q (q (q (w 0x27cc2b2409983d6 0x414c04c80850b02 0x6c01b80870fbe 0x26e40c58270816f) (w 0x32612884931312 0x3244dd8ad31109 0xdc04c80b7060e 0x21c00d87df20a6)) (q (w 0x262204cc0850632 0x264568801b0042 0x46448a8085010e 0x6c3ef81330036) (w 0xf0402e8d8c8043 0x2e2c210841f1d9e 0x95c12880d280bb 0x2b444dd812900ba))) (q (q (w 0x3cc32f87fd01d2 0x2144c4803b0316 0x8404380370036 0x8600d8119122a) (w 0x82401b85c10d89 0x6c08c8021000a 0x108403e8d3a80bb 0xec02f80f30bfe)) (q (w 0x174829892f1312 0x6c10480370fbe 0x164a02ec1190042 0xae46c684fb20ea) (w 0x2e2c76785e705ca 0x46407980630842 0xdc2e080a50036 0x17401d80210412)))) (q (q (q (w 0x17e03b882680bb 0xaf40c580931e61 0xac46c68fdf060a 0x107c76783c11d5a) (w 0x3cc02f84211716 0xad4094801b03d6 0x17408c8029000a 0xdc01082090796)) (q (w 0x26d400d895f0076 0x35bc3df401b8036 0x2e2c34e8ece8043 0xde36b89650842) (w 0x335c25182ed0085 0x202c0e185ef0be2 0x1dc4274872b0f8e 0x3fcc40386370ef2))) (q (q (w 0x16944978885206e 0x76401b40439312 0x17600d88a6806f 0x368c2028eeb009d) (w 0x3cc2108b8b083e 0x34d401d81191dc6 0x108202fc7df006e 0xec031c0f3073a)) (q (w 0x46402f86c500ef 0x3694027405f80ba 0x108420f8da315e6 0xec32180f30b8e) (w 0x1f7c829811900ba 0x26e41e0833c810b 0xa5c01d8063083e 0x414c49789bb1312)))))) (q (q (q (q (q (w 0x265c0428ad10fbe 0x35ac068405f80be 0x32dc6f940638402 0x2a6c01b8f8f1d1a) (w 0x18fc025403783b2 0xc9c43580b1108a 0x225c456854b115e 0x12e568801b0232)) (q (w 0x21617f86a7083d 0x86706854b0041 0x340d4848b1355 0x22ec0688742801b) (w 0x20c031859f1bb2 0x24d45b0868d0076 0x9ac7964063926e 0x21401d40878196))) (q (q (w 0x1d94386835f051e 0x165c2cf85ef0f96 0x694100811301de 0xc645688021010e) (w 0x2166b689008043 0xea043c54b064d 0x18c0108eeb010a 0x1afc359804b001a)) (q (w 0x418a010c05f006e 0x227c1b08e2b162e 0x97c2108b8b1d9e 0xdc01088a30076) (w 0x9a010c05f0036 0x1a1a013c3191f02 0xec435808312e6 0x35dc4568b0b158e)))) (q (q (q (w 0x6c44b88af1142 0x9f413f8ac28097 0x1afc02f406384f6 0x25cc6698cda8107) (w 0x9c3038a1d074a 0xf0419a87cb0fe2 0x10845c5841f06da 0x20c56881350076)) (q (w 0xdc01081190096 0x42c4568404b80be 0x27bc42d8a4717fe 0x220401d8c2512e6) (w 0x267c4ce868d158e 0x12c45189291306 0x6c01080370d66 0xea010c00100be))) (q (q (w 0x368c210404b8c3a 0x2e2c144405f8232 0x6c3c7408380be 0x2fec7c740858042) (w 0x7c82985b71be6 0x167c0a3401f8cae 0x23c6cf8651169a 0x215c05586690802)) (q (w 0xc1415c83c115e6 0x287c1b08bfd0562 0x17c0418421083e 0xec568864301e6) (w 0x1ff44cb89bb1372 0x21432f850f003e 0x2ea010c0010042 0x84042c1190036))))) (q (q (q (q (w 0x335a010c001029a 0xdf4024408f8b6a 0x35fc1f8837e8133 0x6c0ec88a71536) (w 0x1a1c1be8df4814b 0x211471088ad1616 0x924126881d0d66 0x6c02e80a50042)) (q (w 0xc9c2a58260816f 0x21ac02e8e21115a 0x2944578897016e 0x29602e86b30036) (w 0x33d4804865909c5 0x2cfc7dd8b32816f 0x195c05b87df0b6e 0x2ee01080a50482))) (q (q (w 0x24d42da868d063d 0x2212064c93710ea 0x26ec4dc89d1064e 0x29411b823d0192) (w 0x1c1a064c0bb0042 0x23c1be86511856 0x1f0c406888510c2 0x24bc4dd89b919b6)) (q (w 0x3243fe8ad11c1a 0x29411b8241047a 0x1ad4047c0bb0042 0x1f1c49c829e8193) (w 0x308415e83a90ef2 0xe7420d8b270782 0x24bc01d831901e6 0x90411e81190192)))) (q (q (q (w 0x2ec01080a5046e 0x23e047865f011e 0xc7c3e083190e1d 0x37cc2cf868b1f52) (w 0x3a347c7860718a6 0x76436b8a9b016e 0x143c0108241047a 0x26205dc0a5011e)) (q (w 0x26643489c7023a 0x3bc2064d0831115 0x18402484ed0e02 0x3a64171835f08a2) (w 0x1cfc1d4811d1896 0xf4c66b88dd10ce 0x26406485b5064e 0x1c343d3880d13b2))) (q (q (w 0x1f043e187c50eca 0x2b447068cdb0f96 0x8f414583190d7e 0x2ec01082370482) (w 0x1acc052808f0a1e 0xdfa024c001011e 0x266454d80b71f1e 0xcb44f48d0e811f)) (q (w 0x267459886bf15a2 0x23c4cf86b30a1e 0x8f4120885b132e 0x46401080491146) (w 0x30f44e340218036 0x13543364049926a 0x17412288090c3e 0x149c50a408f8cae))))))) (q (q (q (q (q (q (w 0x1eec0558cad0802 0x179c1588af3060a 0x37bc210841f09b6 0x17c04180f30c86) (w 0x29601d82450796 0x2ae4da86d700ba 0xea05dc29d0075 0x199c01d40c9852a)) (q (w 0x33e448803a8197 0xea068cd6d0075 0x3a8401d40d39b52 0x36e771803a81b3) (w 0xea072cf4b0075 0x217c01d4105851a 0x43e463803a821b 0xea088ce090075))) (q (q (w 0x3a7401d4117943a 0x496417803a823f 0xea096cd170075 0x3b3401d41319c56) (w 0x4d65ac803a8267 0xea09dce750075 0x367401d413d84be 0x516628803a8283)) (q (w 0xea0a4ccd30075 0xe3c01d414b936e 0x54e73f803a829f 0xea0acd0250075) (w 0x404c01d415d8b0e 0x59e160803a82cb 0xea0b4c6430075 0x15bc01d40098012)))) (q (q (q (w 0x5b64bb803a82d7 0xea0b8c1b30075 0xb5c01d417587c6 0x5e6213803a82ef) (w 0xea0bdc26f0075 0x259c01d41838c4e 0x37606e803a830b 0xea0c3ccfb0075)) (q (w 0xc401d41899ad6 0x3ce079803a8063 0xea050c0a10075 0x1bc01d40e381c6) (w 0x17e02f803a80df 0xea0c7c8570075 0x195401d40838106 0x2c008824a8077))) (q (q (w 0x4600282b48017 0x6d415883ef0209 0x63c2ba841f0842 0x5a407980c5028a) (w 0x405c362801e81e7 0x1410481190cae 0x3bc027401f8042 0x3bac32382010b3a)) (q (w 0x2bcc0c78b33032e 0x108420f82b106c2 0x33340b4805f0106 0x8400f805d0412) (w 0x7c0798058803f 0x1740108209132e 0x4010820900ee 0x2e42da8b2a803f))))) (q (q (q (q (w 0x35443588af102a 0x21141e080b1017a 0xc64104801d083e 0x387c83381ba80bf) (w 0xdb402f88ad073e 0x6c44b88a31d3e 0x17e00f850f0042 0x63c5c581351105)) (q (w 0x22ea03bc8eb0aea 0x42406888210a7e 0x20e10489290726 0x82400f80370a1d) (w 0x201436740b18042 0xf0470680b981aa 0x108420f8d6f06da 0x1401d848500c6))) (q (q (w 0x267c34689590106 0x1644ce850f0162 0x82400f805f00ee 0xb442d40638042) (w 0x260c5638bff1102 0x2c44cf868d00c6 0x143c0088059133a 0x82400f80770106)) (q (w 0x7c359802100be 0x8600d88a8803f 0x182a000c01f0001 0x21200fc6071f02) (w 0x1b946f940018002 0x314c1f8861f14fe 0x23c54d8d7f12fa 0x400d86d903b2)))) (q (q (q (w 0x201402285fe805b 0xf0426d80d51036 0x108420f8def06da 0x11600d88970002) (w 0x1afc4028b8700ad 0x21141e9837d01aa 0x114128825710d6 0xb44578b0b00ba)) (q (w 0x22b444b80010232 0x6c010878f0036 0x404780a48043 0x196c03c402d8042) (w 0x160409e8af2808b 0x4122841f0842 0x1afc22c813080bb 0x37bc26d805d074a))) (q (q (w 0x46424284211716 0xdc02ec001048a 0x40108245005a 0x107c1fd8f86806f) (w 0x91401b89b50096 0xb2010c0010042 0x8404080210a1e 0x8435980aa8043)) (q (w 0x5344b140218002 0x2454010c021005b 0x202402e40378232 0x225412289090072) (w 0x46401b80010036 0x46401089170042 0x229a000c0370d66 0x251200dc0010006)))))) (q (q (q (q (q (w 0x405940218002 0xd543628005029a 0x17b201bc9b90042 0x31c464f404b82e2) (w 0x1e1c3e3899700bb 0x15c32b802111e2 0xde1aa80370ffa 0x34438f8f150095)) (q (w 0x82411783a70292 0xdc010899700bf 0x6c0b4814d0002 0x18e4dd80379372) (w 0x1554468802501bd 0x35240308b1b0b62 0x1a4035809514b2 0x1dc452a83790632))) (q (q (w 0x2034073877f102e 0x1de1e490690f02 0x1e626780171071 0x27243d084b709e9) (w 0x3342d885af08c6 0x152c7838c9f1ee2 0x39c03b87fd00ae 0x1e9c40689d90f8e)) (q (w 0x1dfc3c087830f0e 0xd5403190690792 0xdc010892f06f2 0x12ac44d4037932e) (w 0x5a4005c05f0016 0x6c000802100bf 0x3c540574037806e 0x3440a48a4700c7)))) (q (q (q (w 0x265a03bc9590412 0xc3a01bc9b9006e 0x415411c820b0b02 0x1f7c05a90528107) (w 0x40a680e90106 0x22fa042c01b006e 0x23e06880dd025e 0x15a052c2e311d9)) (q (w 0x8e410585811b16 0x1c643eb40ab9276 0x1a6407086350206 0xd6c0aa82a90d2e) (w 0x2e1c3688537089a 0x3fec020811d06ca 0x2c61aa805710c2 0x1c8c058895f0415))) (q (q (w 0x1e0c52a87a713b2 0x42c4dd90690efe 0x2c61bc81b90472 0x26247f985ad007d) (w 0x22140a488e31072 0x3f415480a4807f 0x1841d480bf05b6 0xde418c868d1a92)) (q (w 0x39c3bf877114aa 0x29662f8781101a 0x1b4422684510fa9 0x2bdc7fd804106ca) (w 0xfc43080a50ffa 0x1dc452a8379110a 0x2034394877f0f4e 0x317c3c189d90f02))))) (q (q (q (q (w 0xfe05889bb12be 0x38404b830918c5 0x13041ad83870d32 0x1b4429b844d096e) (w 0x3fec020811d170e 0x20e405287fd15ee 0xde4468888510c2 0x27643bf87a714aa)) (q (w 0x1e1438a87830e46 0x317c3c0880d01ce 0xfc11f82431376 0x8449780b1156e) (w 0xfe01b801b010a 0x20e2020c07d12e9 0x5440a480c3044a 0x104442407d8412))) (q (q (w 0x218411582211072 0xfc010820900fa 0x26e44af80370036 0x18643098678806f) (w 0x209c5248184807f 0x36f423a823101a2 0x8240008929123e 0x273c3b88fd48083)) (q (w 0x195c80485f680fb 0xd2042c14d081a 0x1c2c3b08c931e52 0x19201ac7790eea) (w 0xea413289a1020e 0x4a452c83c9006a 0x2144dd86b500ae 0x229c1aa87df0632)))) (q (q (q (w 0x44978997128a 0xd6000808d006e 0x229c4c4818b0599 0x23401a892f132e) (w 0x8ec0a440358002 0xddc08e8a5880cb 0x23ec56f8884811b 0x192c3ca8651025e)) (q (w 0xea40b982bd0276 0xc640b487df16b6 0x541848f7c812f 0x4e46058b3d1e7a) (w 0x1de43b887c70efe 0x19441c84cf012e 0x23446889a110c2 0x251404289bb0792))) (q (q (w 0x53402b892f132e 0xdc1aa80010d6a 0x1e5200ac0350fbe 0x25e11980d11e2a) (w 0x2344bc807900ad 0x10c04b886106ee 0x265c4a289891376 0x54829892f0632)) (q (w 0xd40b487df0002 0x17c4a2401586aa 0x401a8015132e 0x414a00ac0370cbe) (w 0x1dc40ca4035810a 0x2b4a021c77f14aa 0x30c47188a70252 0x30a02fc861029a)))))))) (q (q (q (q (w 0x17c4c484eb0046 0x26ec35a8057011a 0x844978319006a 0x1f7c00a803706aa) (w 0x1702010c0370cbe 0x257c2494035829a 0xc642758023110a 0x17e49789bb1312)) (q (w 0x17a03cc1130401 0xd400887df20a6 0xdc00a80210412 0x23a00ac0370cbe) (w 0xd60ae80218466 0x3a9201bc239120d 0x3ac0da405f94b6 0xcfc4b689691aa2))) (q (q (w 0x28bc02e4085800a 0x23c2047c05700bb 0x254457865700ba 0x1afc02b405d8a96) (w 0x22b45a0805d012f 0x176451889906aa 0x19e0ec8067024d 0x22bc58583c90171)) (q (w 0x44050854b00ce 0x22b45a088a300ba 0x49a02ec89906aa 0x19e0ec85d91536) (w 0x144c2ad849f00f9 0x25405f8ae90efe 0x22bc58590690792 0x22b42c0884500ce)))) (q (q (q (w 0x9d477740678632 0x1c043a4874d0bc6 0x1dc4501802500fb 0x1dfc0c0817d14aa) (w 0xf1c407895d05a2 0x223c456806710d6 0x2cbc7ec40678632 0x14104873d09c2)) (q (w 0x16043508f388143 0x17403382090142 0x22b45a088971132 0x400a801906aa) (w 0x23c435f808e8033 0x292202ec3550cae 0x19e1198ae101a2 0x209c0338fa71be9))) (w 0x22dc49a8929002e 0xbc00106aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,136352328269855),(2,1761313),(4,1040430481244676231),(5,67706930164291751815684129),(6,8670956120620299018355),(7,14429937823),(8,704545),(9,98967590600851),(10,129208052826167),(11,41210611661454047844290325872927760416),(12,74962071659622245216444471),(13,136354878406814),(14,6509830169),(15,916146661986501892092209881143),(16,7084265882967151296576),(17,4612095891077415190557),(19,7505115550092362003010017387044919),(20,12214255649),(21,9335115480016474161266),(22,195),(23,15705309217),(24,129207717257351),(26,864778550166888512),(27,1013430325702025373),(28,14564114486),(29,120407261962379),(30,1135030811692597272),(31,203417369485362),(32,1008908581783158817),(33,11843327642267988459575),(34,1058472917636300967),(35,11409694859),(36,63145348291008883589319002928257589277),(37,554655777586367549588611579937),(38,9335047882586253582369),(39,94018043199622),(40,7084252369418885275673),(41,76473229073768615224189043),(42,8043645193032022056987),(43,14362787926),(44,9664471073),(45,309521584070576447957741535264),(46,626468692793245529502371995680),(47,2454456315757160154205651422355478),(48,1414163272303001611),(49,554655171942866125405507682337),(50,106663299457169),(52,5111781307899803830054944424599584),(53,309521584070432314625576140826),(54,1013409982253522998),(55,626472621950228695974889832563),(56,8634085138928023609435),(57,121510666264731),(58,1035928528602734689),(59,67706930164300000904609825),(60,87971601793047),(61,12282290311),(62,427446161654626045670800271418750681563142),(63,76473229100794612779556960),(64,1917042),(65,76473708734155475748380829),(66,4564081958900520214269187318095905),(67,309521584070576445207083221021),(68,8539508527287539113596986302324758),(69,12215115830),(70,309519769648685224554079191065),(74,309521584070535900715809177632),(75,15503638614),(76,343045835007408607208134679693736576213024),(77,1042382087327481035551121268767),(78,4746544395708120701562857948708886),(79,129207784652987),(81,284753715345052498620337020950),(83,8671010151721199214625),(84,8523359635189951357043),(85,68009161722789749437497367),(87,1008911880117420065),(90,42041865986181010095625835733025505436),(91,1139539913509437584),(93,15503515783),(95,37783211994006760236449824),(98,87971601793169),(99,8265006138415519318049),(100,11342766215),(101,15638257806),(103,842273196212314227),(104,87971601784967),(105,87420973473808),(106,15975398314778928021559),(108,986394983572783259),(109,129207784661131),(111,2028471242300489109506482273075206),(113,129205569806493),(114,128108541165738),(120,1396207697464320022),(124,9150287701274698194977),(125,15385102504420222361626),(127,123324084749819053097779250),(128,1328580582980009990),(131,777461104978174314382530895921),(134,1058452578013503648),(135,7158178967198515724422),(136,139103993348283),(138,1135012671697158205),(139,127008761364649),(141,76473708734154927670165619),(143,129205636923579),(144,69955653855569445169670854628402978838),(146,1135035764528660667),(150,15503540393),(153,986394983707140251),(157,87421510426759),(158,15772475565),(159,7158160953350030549130),(160,106115557187752),(163,309521583812322030925807845408),(165,71031550081317865295757426),(166,1925315),(167,136351992373368),(169,15772000422),(171,15771771019),(172,873801143523885190),(173,1927667097238200351),(174,87421711753355),(175,26296202859673312393682958),(176,7626810007714493832351594782195768),(177,1053962170041901149),(178,1053966571981406380),(179,126456388042925),(180,15771885707),(181,127005002817671),(182,87421711728779),(183,6369300612286909530330409959120922),(184,8265006123571307733025),(186,128655813992608),(187,128655344107686),(188,1950149900264267798),(189,8670987648568349089959),(191,129207784546474),(193,129208052793517),(194,87421711761553),(195,11141259399),(196,87971601760391),(198,14942272559708702466054),(215,1117019163707097185),(233,11611136139),(236,16979959863),(252,129758144512187),(254,4482947376886669760739649415938182),(261,1013428126678778013),(302,846825948315481241548315213846),(310,139104127008798),(318,873793445264703622),(322,851282596369686643),(329,9298023790046486437952),(343,557139214373805751035806064792),(349,15939103901042480971832),(356,129207784399021),(360,299616248522722925113529073690),(365,36574286156377732552253472),(376,9150566931048664883227),(393,1139539913509388492),(402,102816485367922),(404,842273747041992818),(405,102816350888050),(408,4543789635498434097596882393235481),(415,702645114417717281),(416,12953493683),(419,9335043393282626437235),(422,71284395073505132211378290059744043040),(447,16980467900),(458,1139520669908115613),(485,123708078555281),(494,116561924391106),(501,15638257834),(511,10671480967),(512,7158106903557298151558),(513,9150593972439249518625),(518,129207784661197),(538,990912328974688403),(548,1139534415615557826),(555,8560329705973458714759),(565,48060594305462168882036760),(569,1139534415212855456),(573,1670888794243072032),(583,128656552321162),(597,11409809553),(612,1117021365481447511),(614,139103322202272),(647,1892466),(651,134702188298408),(665,3579439765654531617179110517549393493321203744),(671,87971601817739),(688,299616249482075199291347124249),(698,10671497359),(704,123708078530713),(752,4746623647146921537925900705128480),(753,11438305414780385902632),(755,123709286916290),(758,873778601589293190),(772,2900067),(776,15705333875),(783,1139539912905294018),(798,16711811241),(799,963870386419859479),(815,2039922),(816,1008911880117485601),(824,1013430876666085536),(829,13651113095329869389874),(832,13909362977973501091862),(833,15235440754),(834,15235178610),(836,36574286124867380379582496),(847,98968060395688),(853,138554170466473),(855,1135035759427559515),(861,1013430876934668482),(862,1499250),(866,1117019165787865203),(884,129205166981262),(890,98967590625448),(892,37783396492986989851140125),(897,1841990940500246534),(901,3514655),(902,3547451),(905,15503335559),(924,3547423),(937,76170997470230225832083610),(940,106664037671058),(946,3547447),(952,3383611),(953,1013431426891710658),(965,1058470171877269642),(970,126453636219014),(982,3514711),(985,3383643),(991,1116972981198831736),(995,3514721),(998,4543650976844674457477683794411550),(999,2040035),(1004,1859767),(1007,15436898419),(1009,116562259886225),(1013,3416435),(1022,1761394),(1028,1139534415279964320),(1030,3416445),(1035,3383667),(1041,9335110967070192902259),(1048,76473229073771364003094643),(1059,6862891440529069260833),(1060,684627416971264024),(1061,1013430323420307610),(1065,864778000075456545),(1074,1139534413803233425),(1079,8670983144970533838963),(1086,1013426478082703529),(1106,9335065931624144855244),(1112,309521584070553915114050027549),(1115,9150449853955188408377),(1119,864771402066083904),(1137,1013430325702025369),(1141,127004935708817),(1143,106115490029721),(1144,96723400680084068257685536),(1148,1139547059865100403),(1151,70730241085215083955568755),(1170,5866771763054372855950),(1174,139103724642491),(1177,626472621359793256983292190835),(1193,86446866914381592246091807),(1198,284745856257174233466464870422),(1208,931005870987166365753912754266),(1210,123709823377553),(1214,1139547060267753587),(1215,337597330710339236539262759284722513477661),(1216,626468390340871114055342456947),(1229,299607786041985620508739362830),(1233,6899902032168378056819),(1236,9334894774494520754291),(1246,950359589014364275),(1249,15772115086),(1253,3383583),(1260,3449209),(1263,26599578134303431016497166),(1265,36574286124865180886564896),(1270,2892091),(1277,1008911880251637793),(1279,26297162157928485549760538),(1280,309520072249075010235386822685),(1287,8154325639884241059904),(1299,9731956871),(1305,9335043403179238064309),(1309,12802558334100885135386),(1310,3416379),(1313,29319845686888028321480733),(1314,1134987379708313724),(1315,1008886590141939808),(1317,9150593986729276547159),(1322,3383607),(1324,309519768837001462063827255318),(1326,16926990787607296603275286),(1327,1139531664017686696),(1345,720663361889706131),(1346,842261101920067731),(1347,106115422945453),(1350,129205167079578),(1357,139103993389225),(1361,3416411),(1365,12765664863547799822362),(1374,1135035759427330109),(1378,8265123215508995563547),(1379,37783396492986988307603485),(1384,14362820694),(1386,1135030266030686301),(1391,986375740105891990),(1408,9150598470542459920441),(1413,9298275992726473170974),(1416,983126),(1421,13651153631026661179442),(1425,1116976274834137143),(1430,129207784136843),(1431,15503794321),(1434,129207784038539),(1436,139103993348266),(1438,11806479192865622130720),(1442,1116999922856960055),(1450,990912328639144083),(1453,11585073225236054728730),(1456,9150593984536695742522),(1459,1135026963334570077),(1463,1013416029702013078),(1481,9150598488137598763160),(1486,1013412731167121555),(1488,15772115115),(1490,1053962723422060682),(1499,11806479192865420607517),(1507,860241),(1513,62871522074282909435568268),(1521,26296202859679909463449626),(1531,4612122915974116999197),(1535,36574286205931623916429337),(1538,10551929453568162258970),(1548,1058466323049701515),(1577,139103993299125),(1583,11806461178467179749408),(1585,3874140543242767532066),(1594,136905037275306),(1599,14020088512500852293692),(1608,1022573837773095336522956595222),(1609,10551929453568162258958),(1615,12987052816778589241376),(1616,1013430876934234265),(1620,309521584070535900715876286496),(1626,309521584070549423609117614102),(1631,837748702038335546),(1639,1116998272919207993),(1654,102816485294234),(1671,113643639274792352479641625),(1676,103366643761299),(1687,9298023808193931870364),(1689,873796744135131270),(1700,11437499272096421175334),(1716,837768498281513018),(1723,9298167939323516395550),(1728,864790096045736000),(1731,986399381686542483),(1733,7084369463005371957271),(1743,123159598211216),(1751,579422135007155613641502441606),(1779,15503990985),(1783,123709018357920),(1785,139104597401788),(1788,106390084357094681826557981),(1792,74051171000361621890990112),(1798,1117015867252736089),(1806,123708548317337),(1823,1053963273782313164),(1824,819734300642762767),(1835,1008911879848984609),(1839,824246703410618515),(1847,824246153520562329),(1849,12483747926),(1851,1116991675178483832),(1857,1058470170803527819),(1879,11437499272096421175318),(1881,1139513522210095258),(1882,810742502202212376),(1919,12550774955),(1923,12987052816778924843040),(1930,720663362091032723),(1939,1360014),(1942,1392806),(1948,864778000343892001),(1960,12550758539),(1971,981871590655615111),(1978,129205234262170),(1985,138554170474685),(1996,1392782),(1997,8670956114573656211590),(2012,9298275991627162722397),(2029,9150548933144977547322),(2043,1139532216458035389),(2044,7158178974346951868550),(2050,1008911880251736097),(2055,8043428983966091452445),(2060,86871284777103),(2065,1022419930287661190),(2074,139103993151675),(2078,9150449851754554531870),(2089,139103993348314),(2090,1139534415279677597),(2100,96718677800160054364004384),(2111,1359887),(2112,916113412467674390415538610231),(2118,126456052400296),(2130,9150301219222755262584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x249c0cb8185197d 0x2d8434489e30b4a 0x24d4494801700ae 0x5e0008355116e) (w 0x5c08a8a0110e9 0x22dc02e89370d1a 0xd544948935123e 0x37ca00bc001002a)) (q (w 0x314c1fc859f1c02 0x2a6c35f8d8100ae 0x362a033c35503b2 0x1d940068eaf0042) (w 0x1b3c2d28805127e 0x15c346854b0d12 0xd5403386bf129a 0x8401a8cce8043))) (q (q (w 0x178a010c94b06aa 0xf0415480610202 0x4ac0918d490da2 0x1d9438689d91be6) (w 0x1f043e2868b1922 0x167c2f786890f96 0x360402b8c530a96 0xd540ec8a9b0d7e)) (q (w 0x15a01ac8bd0632 0x1afc4a6829300b6 0x3da01ac355006a 0x193445f858d025e) (w 0x15415e813b001a 0xd3c1d583a902e6 0xdfc00083c1050a 0x167c2f787cb0e1a)))) (q (q (q (w 0x360402b8c530a96 0x76432b8a9b0d7e 0xc6400a83550002 0x25340438056801b) (w 0xd4667800d0d7e 0x252c4a0802110ee 0x5c000801506aa 0x7c189400d8032)) (q (w 0x173c2ee88171306 0x17403f877f00ae 0x861aa88f10d7e 0x5740688f151489) (w 0x152c04a80990466 0x14cc04a403586f2 0x15c01a899f20d2 0xc641aa80210d7e))) (q (q (w 0x48c03e402186f2 0xf1c4ae80610256 0x23344408a550ee2 0x1afc02e877f00ae) (w 0xde418c835511e2 0x9406b807c806b 0x3524757806104c6 0xb443bf8a550ee2)) (q (w 0xd408a802598be 0x400a83790042 0x3400c80170632 0x131423d801e8043) (w 0x1774411898f0626 0x314c1ca859f0b9e 0x76454d8e771622 0xd60218b3c803f))))) (q (q (q (q (w 0x1efa021c9c70792 0x57406890a51506 0x7c0218b230466 0x18438180fe803f) (w 0x4ac0918771102e 0xc64208895d0efe 0x28ec5554043878e 0x19408d898f05e2)) (q (w 0x314c2cf80431646 0x2a6c73b8b110666 0xf1c46e86d903b2 0x27b408340559116) (w 0x20fc2678a430be2 0x3ee401a8b2300ca 0x222c1e38055138e 0x844d6899d003e))) (q (q (w 0x6400a8017001a 0x5e0538940801b 0x12ac06287130801 0x5c00580771cae) (w 0x1982005c2090a7e 0x2c00bc0af00ca 0x6400a8001001a 0x1a345ff89268017)) (q (w 0x24dc427803700ae 0x8e404185810416 0x24d4005801906aa 0x7e4188c52801b) (w 0x2a6c30f80531ad1 0x2c00a81d912fa 0x328435f8fda8043 0x22c4654859f0a86)))) (q (q (q (w 0x21d40108115126e 0x24d448f88b7001a 0x6400a83550002 0x32d449f40218016) (w 0x252c055894d10a2 0x47402f4035999e 0x1e201ec03d1322 0xf40358a5902e6)) (q (w 0x23443340538472 0x15c01a8053138e 0x16041058ccf006e 0x14e1aa82390106) (w 0x154462980a3141d 0xd544288d8b1b02 0x3ad202ac1d90db2 0x2954757811d003e))) (q (q (w 0x2c0402a88f10efe 0x187c02b8809047e 0x7644be8a9b0d7e 0x343a00fc5eb06aa) (w 0x333c4288d8b0d02 0x2b1c02b893f11c6 0xd5443b894d0d7e 0x1541bc802480ab)) (q (w 0xc6400a801f022a 0x64005802100a6 0x2c04021401f8002 0x39dc02b88090666) (w 0x25f454d86bf0c3e 0x23741aa86d903b2 0x219c08e8b10804b 0x1ecc406804911c6)))))) (q (q (q (q (q (w 0x25743bf87810ee2 0x222c01283c70822 0x8400f894b00a6 0x5400080190016) (w 0x8c2758b108087 0x10c59188e3131e 0x252c4458025138e 0x8418c8053003e)) (q (w 0x2c00c8001002a 0x1941128826803f 0x247c006884710ea 0x3600f80190002) (w 0x20c2c080370069 0x8e266806e8043 0x13844758b2f17a5 0x4f4428809100a2))) (q (q (w 0x24fc471803b10de 0x8443b894d158e 0x1410483551296 0x62423540218022) (w 0x14fc089811d0402 0x1a348408970804b 0xd61aa8ccf007a 0x263c3e884510319)) (q (w 0xd40b782690c12 0x1fac3fc825d004e 0x1d7c52a87ad147a 0xdc0128eaf0ec6) (w 0x9e1aa8581199e 0xd644682251081 0xf7201dd00f10fd 0x2e4c4ba8b2f0b7e)))) (q (q (q (w 0x14104833f010a 0x420406a87f0807b 0x3e401a803b06f2 0x45401e88e300ca) (w 0x340118021004e 0x7c10480050022 0x541aa80190016 0x52002c14d0002)) (q (w 0x52002c0050a1e 0x31a002c0050d66 0x395a005c0010082 0x15d4104817100c6) (w 0x44c0788f26801b 0x5600289b48023 0x400680110409 0x89444340118412))) (q (q (w 0x229471f40199076 0x251a00fc5c311f2 0x24c2010c001000a 0xc4544023800a) (w 0x327a013c0050002 0x1d943e382bb178e 0x5dc1478d490ec6 0xde4011800503b2)) (q (w 0x144cc84c90042 0x26fc00a8355012e 0xd6002802f000a 0x262c02b80250145) (w 0x415415784730a86 0x258c1aa85810472 0x447185e0804b 0x141bc802512c6))))) (q (q (q (q (w 0x1400085e08077 0x47404e404186f2 0x110451983c110c6 0x7c4c0805702ca) (w 0xec02085c311f2 0x7641aa8379004a 0x9c00289630c22 0x26fc0108023006a)) (q (w 0x134338401f800a 0x9401e88650ae2 0x26fc4da880906f2 0x9c00f820912c6) (w 0x141aa8023006a 0x14040401f8042 0x54359801f004b 0x2d140328402803f))) (q (q (w 0x4600883791646 0x42013c5811e71 0xde44df40118002 0xee35f8014806b) (w 0x2fc24f854f01bd 0x1a3463f80951636 0x18401f8263137e 0x205c4068d4916b6)) (q (w 0x1e040958a550ee2 0x1459e8a590efe 0x15c01a83c90632 0x7c1aa89c10076) (w 0x860118021000a 0x7402c806510a1 0x7649d88991282 0x7e002801f1381)))) (q (q (q (w 0x80c3af817301f5 0xf244548011001a 0x824005801d003e 0x400180050042) (w 0x92005c0150a1e 0x8ac431400d8042 0x251c00c85811076 0x2c4b180010796)) (q (w 0x1acc0068209000a 0x50c0c44005802a 0xc36088948017 0xe00d80050002) (w 0x1adc006c0051229 0x241200ac0030023 0x6600280010d82 0xe00a86b30005))) (q (q (w 0x2b544a28069132d 0x81c0d29053002b 0x55c09f804f124a 0x1ec25587df0002) (w 0xc2ba8f27001a 0x21c442401b936a 0x24bc4dc89971376 0x4dc3618adf15a2)) (q (w 0x1d4523401d801a 0x34472f90a5003f 0x4dc0b682331cde 0x34000801d002a) (w 0xf243468330802b 0x24bc4dc89bb10c2 0x343618001128a 0x6c3ef80b7002a))))))) (q (q (q (q (q (q (w 0x22a006c9b50006 0xc3608015800a 0x65c425400d801a 0x644a2401b8472) (w 0x32a44dd40198002 0x2d41e383850aa2 0x24bc442886115a2 0x238c00086c3136a)) (q (w 0xc00680150036 0xc00a86c10032 0x7636089b88037 0x6e00180150036) (w 0x397c005853f0f29 0x8600680030472 0x179c2b881fd1941 0x4dc11f8e1d1bde))) (q (q (w 0x1b436080208047 0x39ca006c00d000a 0x414c4dd86f909d6 0x26d44978989110a) (w 0x6c00a86c10fbe 0x246a006c00d0006 0x36002800d003a 0x34c2c0822b1091)) (q (w 0x14fc2f6804b117e 0xa400580011cbe 0x561048003000a 0x540018001002d) (w 0xf2c011833e8003 0x2c00a80190002 0x3401482090006 0x1acc0084001800a)))) (q (q (q (w 0x22c00140018002 0x435e4003800a 0x1b044af40018006 0x600080051212) (w 0x44d18591068d 0x3d43758b548007 0xe00080031a32 0xefc06789bd1749)) (q (w 0x2002c00119da 0xc94000400b8646 0x461f28000801b 0x200acba10001) (w 0x6840004017835a 0x6e0d580008033 0x200ec1a70001 0x66400040218346))) (q (q (w 0x961dc80008047 0x2014c3bd0001 0xefc00040358776 0xf677f80008077) (w 0x201fcf510001 0xec400040418656 0x1261d980008087 0x2025ca850001)) (q (w 0x2d54000404d973a 0x1460678000809f 0x2029c78b0001 0x306400040558dd2) (w 0x16e6c3800080b3 0x202eceb30001 0x2a1c000405f81b2 0x18e811800080c3))))) (q (q (q (q (w 0x2032ce830001 0x3dd400040678652 0x1ae546800080d3 0x2036c2c90001) (w 0x43c000406f821a 0x1de0fc800080eb 0x203cc1110001 0x494000407d823e)) (q (w 0x20681a800080ff 0x2041c4350001 0x268c00040858266 0x22e4d48000810f) (w 0x2046c09f0001 0x1c4000408f8282 0x2460a5800080e3 0x204ac9c30001))) (q (q (w 0x33b400040978ea6 0x2760a780008133 0x204fc1590001 0x3c00040a182ce) (w 0x28e0548000801f 0x2052c1750001 0x5ec00040a7925a 0x2ae7fc80008153)) (q (w 0x2057c9530001 0x56c00040b181c6 0x123c7fb85988003 0x2ce01f801511f2) (w 0xea05ac0151369 0x25a012c025010a 0x1f8c06085c900de 0x406407a804f0cde)))) (q (q (q (w 0x17c027c095010e 0x1f7c03c80e5004a 0x19203cc0b50142 0x2447cd80590d06) (w 0x1a7c79687590192 0x1e4012800d0082 0x364da80b50142 0x19c79687df0151)) (q (w 0x9600a805f002a 0x2cc247805b11fd 0x26d2020c8f9007e 0x1efa006c00d004a) (w 0x2cb4029401f803e 0x16c028805280b7 0xac039806a80cb 0x195c04087df0d0a))) (q (q (w 0x192015c0151672 0x51c4dd40658fbe 0x19a45b380570ca2 0x2c43fe809d0782) (w 0x5404a807d01ca 0x2039c0650056 0x1ff402b80af0e16 0x6039891500ca)) (q (w 0x304342807500d5 0x3943378033011a 0x54796809500de 0x4453407380ca) (w 0x19432f8997001a 0x18c0484001801a 0x11c7cc8053144e 0x1cc000900513f6)))))) (q (q (q (q (q (w 0x26d4006801500ca 0x343ef808c8003 0x64da80010d7a 0x36000800f0d89) (w 0x252023c0651369 0x14e0b4809107fe 0x5402980210eb1 0x364da800d0002)) (q (w 0x6bc0a183ff040d 0x1ec02a89b480c7 0x74010801f07fe 0x34000899700c6) (w 0x17a46cf863c801b 0x1a7c10086eb03ae 0x1b403b80ed0b2e 0x10340438575137a))) (q (q (w 0x1ac03480990fbe 0x3400a8053012a 0x64da80010036 0x197a00fc06500a5) (w 0x26d4000800d00ca 0x36ba000c00d0d6e 0x16fc43e400d802a 0x5fc03680830026)) (q (w 0x3400280870132 0x1f7c00086c500a2 0x1c05a8086801b 0x1a0c06d4007801a) (w 0xcc796400d80b2 0x5404a800d0122 0x11c003c007136a 0x1a140468164801b)))) (q (q (q (w 0x26401d80a10ffa 0x1e003800d016a 0x3902006c0b500bd 0x101a009c1f3180a) (w 0x1d6484680230506 0xce00a818300fa 0x14600a805f000d 0x14401580730065)) (q (w 0x1d62003c9b5000e 0x9c429402b8046 0x13a013c2090796 0x540358b3901ca) (w 0x344da80a10fbe 0x36003865f008e 0xc6998b6f1a5d 0x1ac034803707fe))) (q (q (w 0x5a400f806d012a 0x1f3c3278c750cbe 0x54003800d0002 0xc00d805a8007) (w 0x26d4003800d0f9e 0x2ac3ef8b348007 0xc404a806b00ce 0x600a80030002)) (q (w 0x401287d900b5 0x3cb2000c9b50006 0x26434f40038c56 0xd0401a40078116) (w 0x29c35586f5011e 0x3600a803d0002 0x21dc4a087c11bf1 0x324c4cd89cb129a))))) (q (q (q (q (w 0x226458582da8037 0x3c9c049809d0036 0xf047c186310c52 0x24744bf88728037) (w 0x1afc47f401f9236 0x9600a803f0002 0x441e0801b003d 0xf400a86ab0dea)) (q (w 0x41fc4ef401b80ae 0xe433781290c52 0x179c3b986bb0a86 0x140402b801b1bce) (w 0x2cc272802509fa 0x22a401f8001174a 0x1bd200dc015001a 0xf402e86bf022e))) (q (q (w 0x27043578c7e803f 0x317c3c0880d1316 0x245c4df8031928e 0xd41e0801b0022) (w 0x7c35586f5001a 0xf400080150c22 0x245c55e80308023 0x7e31c84568037)) (q (w 0x2f8c3e58f071589 0x4a44a3837902f2 0xe5448b89bf04da 0x27c05d801f0892) (w 0x297c00586ef0b3e 0x45c02086f50a2e 0xf400086bf00ae 0xc4400680150c22)))) (q (q (q (w 0x262a006c0110086 0x4a40bc87f10cf6 0x270434688a9122e 0x15c4df80bb0622) (w 0x2c012809f0d7e 0xf400086ab0dea 0x2e00a800d0022 0x8240528027005d)) (q (w 0xea005c0150016 0x1140a94007800e 0x4b403580990d3e 0x3e0a006c00b0002) (w 0x4b4003802907d6 0x1e00680010016 0x143a005c37902bd 0x2003c001000e))) (q (q (w 0x7c4454400d8d7e 0x1a3436688050e72 0x18fc318809d1382 0x23bc03f8f2706da) (w 0x1bd449981730836 0x12401e86bf022e 0x5c04f80bb003e 0x400a8611000e)) (q (w 0x1b344368c628023 0xf5c5db84150a9e 0xde404d8c5f0d1a 0x251c4e089d90efe) (w 0x1ccc4e58917137e 0x24cc00888a90026 0x15c08b86f50666 0x2ec35f801f030e)))))))) (q (q (q (q (q (w 0x400c8017013e 0x1c024803d02e6 0x292a008c0150c22 0x1ccc0908aa31556) (w 0x4e60281290e62 0xe5404f80bb003d 0x4a00bc0010046 0x15c48b899902c6)) (q (w 0x18bc05680ca8027 0x218c147844b10ca 0x13ac2b08a5d13fe 0x26fc4c5812906f2) (w 0x15c01f8013122e 0x3d9c0b980a7128e 0x1afc08b86f5002e 0x54308803d0002))) (q (q (w 0x544548011000e 0x2704038898a8027 0x200a00bc0a504a2 0x38340b08ad5069a) (w 0x3d9c48b80ad04b2 0x18c43148f27002e 0x106c477807f06da 0x1c024803f014a)) (q (w 0xf400086ab0dea 0x4c0068057137e 0x22200bc0150022 0x301409487330992) (w 0x35dc3e64019922e 0x27043468019207a 0x15844314019937e 0x15c2c088a91316)))) (q (q (q (w 0x5c4a380190036 0x4c0068057137e 0x5400381730022 0x8c389809e8023) (w 0x294013900513f6 0x1c00080110412 0xde45fb4011802a 0x251c4e089990992)) (q (w 0x143a009c917137e 0x1a008c0010022 0x16a00ac01100be 0x1c00880150006) (w 0x30433740038002 0x567cc83eb014a 0x544a3800b1151 0x406448b800d00ae))) (q (q (w 0x1d641478093013a 0x1c0008f2d1f32 0x292001c0030022 0xac802400b80de) (w 0xc104800b004e 0x43608011000e 0x2001c0010d66 0x8f41d240078d66)) (q (w 0xf40b5827c801b 0xc010801d0002 0x2c00680608023 0xa1c00382810006) (w 0x3c09e80a28017 0x4c1198886801b 0x2ffc431804d0096 0x245c4e0898b0d1a))))) (q (w 0x22c02b800d000a 0x28c01e8f99013a 0x2413e800b001e 0xa040e98011000e) (w 0x3c00080a3050e 0x1b04000850f0006 0x2d0002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h88 h95 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z773 u95 95) u111 111),Z1549,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z275,Z3952,Z275,Z275⟩,(R u82 Z906 82),Z1852,(R u123 Z2941 123)⟩,⟨⟨(R Z483 u2 2),(R Z4033 u23 23),(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1178 u88 88) u119 119),Z2103,Z3325⟩,⟨⟨Z626,Z4123,Z626,Z626⟩,Z1407,Z2283,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3899,(R u1 Z100 1),(R u1 Z100 1)⟩,Z789,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z329,Z3971,Z329,Z329⟩,Z967,(R u34 Z1923 34),Z2997⟩,⟨⟨Z525,Z4051,Z525,Z525⟩,Z1262,(R u98 Z2152 98),Z3432⟩,⟨⟨Z654,(R Z4141 u51 51),Z654,Z654⟩,Z1440,Z2330,Z3697⟩⟩,⟨⟨⟨Z159,Z3917,Z159,Z159⟩,Z811,(R u98 Z1736 98),Z2697⟩,⟨⟨Z388,Z3990,Z388,Z388⟩,Z1051,(R u55 (R u39 Z1977 39) 55),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,(R u82 Z1316 82),(R Z2218 u111 111),Z3495⟩,⟨⟨Z694,(R Z4161 u53 53),Z694,Z694⟩,Z1500,Z2357,Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3934 u51 51),(R u1 Z211 1),(R u1 Z211 1)⟩,Z830,(R u34 Z1810 34),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z426 1),Z4015,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1082 18),(R u120 Z2057 120),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z601,(R Z4093 u53 53),Z601,Z601⟩,Z1369,Z2252,Z3575⟩,⟨Z719,Z1529,Z2377,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z777,Z1606,(R (R Z2511 u51 51) u53 53)⟩,⟨⟨Z288,Z3958,Z288,Z288⟩,(R u82 Z912 82),Z1887,(R Z2963 u125 125)⟩,⟨⟨Z489,Z4037,Z489,Z489⟩,Z1196,Z2115,Z3333⟩,⟨⟨Z633,(R Z4127 u51 51),Z633,Z633⟩,Z1420,(R (R Z2300 u47 47) u61 61),Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3903,(R u65 Z115 65),(R u65 Z115 65)⟩,Z793,(R u34 (R u1 Z1668 1) 34),(R u123 Z2629 123)⟩,⟨⟨Z340,(R Z3976 u53 53),Z340,Z340⟩,(R u18 Z974 18),(R u98 Z1937 98),Z3012⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,Z1274,(R u98 Z2160 98),Z3452⟩,⟨⟨Z659,Z4147,Z659,Z659⟩,(R (R Z1469 u31 31) u61 61),Z2335,Z3718⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,Z815,(R u98 (R Z1745 u66 66) 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z403 u88 88),Z3997,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1058,(R u39 Z2015 39),Z3087⟩,⟨⟨Z559,Z4076,Z559,Z559⟩,(R u82 Z1325 82),Z2228,Z3505⟩,⟨Z701,Z1504,Z2362,Z3763⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3939,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4019 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1089 18),Z2070,Z3222⟩,⟨⟨Z613,Z4099,Z613,Z613⟩,(R u123 Z1387 123),Z2256,Z3582⟩,⟨Z723,Z1534,Z2381,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,Z781,(R (R Z1629 u31 31) u64 64),Z2539⟩,⟨⟨(R Z298 u66 66),Z3962,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z940 u23 23) u51 51),Z1905,Z2969⟩,⟨⟨(R Z510 u66 66),Z4042,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,(R u34 Z2125 34),Z3372⟩,⟨⟨Z645,Z4132,Z645,Z645⟩,Z1426,Z2311,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3908,(R u65 Z125 65),(R u65 Z125 65)⟩,Z797,(R u98 (R u65 Z1694 65) 98),Z2647⟩,⟨⟨(R Z352 u103 103),(R Z3981 u23 23),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z998 82),(R u98 Z1948 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z541,(R Z4060 u53 53),Z541,Z541⟩,Z1286,Z2170,Z3462⟩,⟨⟨Z665,Z4151,Z665,Z665⟩,Z1478,Z2343,Z3730⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3925,(R Z190 u66 66),(R Z190 u66 66)⟩,Z819,(R u39 Z1764 39),Z2753⟩,⟨⟨(R u1 Z408 1),(R Z4005 u51 51),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1069,Z2026,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z565,Z4082,Z565,Z565⟩,(R u82 Z1332 82),Z2233,Z3546⟩,⟨Z705,Z1509,Z2367,Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3943 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4024 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1108 82),Z2086,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z617,Z4114,Z617,Z617⟩,Z1397,Z2262,Z3589⟩,⟨(R (R Z747 u31 31) u47 47),Z1539,(R (R Z2459 u47 47) u64 64),Z3841⟩⟩⟩,⟨⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z785,(R (R Z1653 u88 88) u95 95),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u39 Z309 39),Z3966,(R u39 Z309 39),(R u39 Z309 39)⟩,Z960,(R u34 Z1916 34),Z2978⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,Z1248,(R u34 Z2137 34),Z3413⟩,⟨⟨Z650,(R Z4136 u53 53),Z650,Z650⟩,Z1433,(R (R Z2326 u111 111) u125 125),Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3912 u51 51),(R u65 Z130 65),(R u65 Z130 65)⟩,Z807,(R u98 Z1730 98),(R u120 Z2679 120)⟩,⟨⟨Z379,Z3985,Z379,Z379⟩,(R u82 Z1011 82),(R u39 Z1965 39),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z545,Z4065,Z545,Z545⟩,(R u18 Z1299 18),(R (R Z2195 u47 47) u59 59),Z3467⟩,⟨⟨Z671,(R Z4156 u51 51),Z671,Z671⟩,(R (R Z1495 u95 95) u125 125),Z2349,Z3739⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3930,(R u1 Z200 1),(R u1 Z200 1)⟩,Z823,(R Z1794 u103 103),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z420 1),Z4011,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1075,(R u120 Z2053 120),Z3177⟩,⟨⟨Z593,Z4086,Z593,Z593⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3560⟩,⟨Z714,Z1516,Z2371,Z3795⟩⟩,⟨⟨⟨Z261,Z3947,Z261,Z261⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z459,(R (R Z4028 u23 23) u51 51),Z459,Z459⟩,(R u82 Z1121 82),Z2094,Z3318⟩,⟨⟨Z621,(R Z4118 u51 51),Z621,Z621⟩,Z1401,Z2269,Z3595⟩,⟨Z752,Z1545,Z2476,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3863,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z774 u95 95) u111 111),Z1550,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z281,Z3954,Z281,Z281⟩,(R u82 Z907 82),(R u39 Z1854 39),(R u123 Z2952 123)⟩,⟨⟨(R Z484 u2 2),Z4034,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2109,Z3327⟩,⟨⟨Z628,Z4124,Z628,Z628⟩,Z1412,Z2285,Z3616⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3900 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z790,Z1659,(R u123 Z2622 123)⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,Z970,(R u34 Z1924 34),Z2998⟩,⟨⟨Z528,Z4052,Z528,Z528⟩,Z1267,(R u98 Z2154 98),Z3434⟩,⟨⟨Z656,(R Z4142 u51 51),Z656,Z656⟩,Z1442,Z2331,Z3703⟩⟩,⟨⟨⟨Z172,Z3918,Z172,Z172⟩,Z812,(R u98 Z1737 98),Z2732⟩,⟨⟨Z392,Z3992,Z392,Z392⟩,Z1052,(R (R u39 Z1980 39) u47 47),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z555,Z4072,Z555,Z555⟩,(R u82 Z1319 82),Z2223,Z3496⟩,⟨⟨Z695,Z4165,Z695,Z695⟩,Z1501,Z2358,Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3935 u53 53),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1083 18),(R Z2059 u103 103),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z605,(R Z4094 u53 53),Z605,Z605⟩,(R u123 Z1371 123),Z2253,Z3578⟩,⟨Z720,Z1530,Z2378,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,Z778,Z1617,Z2525⟩,⟨⟨Z289,Z3959,Z289,Z289⟩,(R u82 Z914 82),Z1898,Z2965⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,Z1199,Z2117,Z3337⟩,⟨⟨Z634,(R Z4128 u53 53),Z634,Z634⟩,Z1421,(R (R Z2302 u47 47) u61 61),Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3904,(R u65 Z116 65),(R u65 Z116 65)⟩,Z794,(R u34 (R u1 Z1669 1) 34),(R u123 Z2635 123)⟩,⟨⟨Z343,Z3978,Z343,Z343⟩,(R u18 Z981 18),(R u98 Z1942 98),Z3013⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,Z1280,(R u98 Z2161 98),Z3456⟩,⟨⟨Z660,Z4148,Z660,Z660⟩,(R (R Z1470 u31 31) u61 61),Z2337,Z3719⟩⟩,⟨⟨⟨Z185,(R Z3922 u23 23),Z185,Z185⟩,Z816,Z1746,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z404 u88 88),Z3998,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1063,(R u39 Z2016 39),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z560,Z4077,Z560,Z560⟩,(R u82 Z1328 82),Z2229,Z3521⟩,⟨Z702,Z1506,Z2363,Z3764⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3940,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R u65 Z859 65) 82),Z1824,(R u120 (R (R Z2908 u88 88) u119 119) 120)⟩,⟨⟨(R u65 Z443 65),(R Z4020 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1094 18),Z2076,Z3223⟩,⟨⟨Z614,Z4100,Z614,Z614⟩,(R Z1388 u95 95),Z2257,Z3585⟩,⟨Z724,Z1535,Z2435,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,Z782,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z300,(R Z3963 u23 23),Z300,Z300⟩,Z948,(R u34 Z1906 34),Z2971⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,Z1236,(R u34 Z2128 34),Z3380⟩,⟨⟨Z646,Z4133,Z646,Z646⟩,Z1427,(R (R Z2323 u111 111) u125 125),Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,Z804,(R u98 (R u65 Z1695 65) 98),Z2667⟩,⟨⟨Z353,(R Z3982 u23 23),Z353,Z353⟩,(R u82 Z999 82),(R u98 Z1950 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z542,Z4062,Z542,Z542⟩,Z1288,Z2174,Z3463⟩,⟨⟨Z666,Z4152,Z666,Z666⟩,Z1481,Z2344,Z3733⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3926,(R Z191 u66 66),(R Z191 u66 66)⟩,Z820,Z1780,Z2773⟩,⟨⟨(R u1 Z411 1),(R Z4006 u51 51),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1070,Z2029,(R u123 Z3105 123)⟩,⟨⟨Z584,Z4083,Z584,Z584⟩,Z1337,Z2235,Z3547⟩,⟨Z706,Z1510,Z2368,Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3944,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z886 18),(R u98 Z1836 98),Z2912⟩,⟨⟨(R u65 Z450 65),(R Z4025 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1109 82),Z2088,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,Z1398,Z2265,Z3591⟩,⟨(R (R Z748 u31 31) u47 47),Z1540,(R (R Z2460 u47 47) u64 64),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3896,(R u1 Z89 1),(R u1 Z89 1)⟩,Z786,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R u39 Z315 39),Z3967,(R u39 Z315 39),(R u39 Z315 39)⟩,Z961,(R u34 Z1917 34),Z2989⟩,⟨⟨Z520,Z4048,Z520,Z520⟩,Z1251,(R u98 Z2145 98),Z3417⟩,⟨⟨Z651,Z4138,Z651,Z651⟩,Z1437,(R Z2327 u125 125),Z3680⟩⟩,⟨⟨⟨Z141,(R Z3913 u53 53),Z141,Z141⟩,Z808,(R u98 Z1731 98),(R u120 Z2680 120)⟩,⟨⟨Z380,Z3986,Z380,Z380⟩,(R u82 Z1012 82),(R u55 (R u39 Z1968 39) 55),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z547,Z4066,Z547,Z547⟩,(R u18 Z1302 18),(R (R Z2196 u47 47) u59 59),Z3488⟩,⟨⟨Z674,(R Z4157 u51 51),Z674,Z674⟩,(R (R Z1496 u95 95) u125 125),Z2351,Z3741⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3931,(R u1 Z205 1),(R u1 Z205 1)⟩,Z824,(R Z1795 u103 103),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z421 1),Z4012,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1076,(R u120 Z2054 120),Z3196⟩,⟨⟨Z594,Z4090,Z594,Z594⟩,(R (R Z1364 u31 31) u59 59),Z2243,Z3564⟩,⟨Z715,Z1520,Z2374,Z3799⟩⟩,⟨⟨⟨Z262,Z3948,Z262,Z262⟩,(R u82 Z901 82),(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z460,(R (R Z4029 u23 23) u53 53),Z460,Z460⟩,(R Z1126 u88 88),Z2096,Z3319⟩,⟨⟨Z622,(R Z4119 u53 53),Z622,Z622⟩,Z1403,Z2270,Z3596⟩,⟨Z755,Z1546,Z2479,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z775 u95 95) u111 111),Z1551,(R Z2487 u128 128)⟩,⟨⟨Z282,(R Z3955 u51 51),Z282,Z282⟩,(R u82 Z909 82),(R u39 Z1867 39),(R u123 Z2953 123)⟩,⟨⟨Z486,Z4035,Z486,Z486⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2112,Z3328⟩,⟨⟨Z630,Z4125,Z630,Z630⟩,Z1413,(R (R Z2297 u47 47) u61 61),Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,Z791,(R u34 (R u1 Z1663 1) 34),Z2624⟩,⟨⟨Z332,Z3974,Z332,Z332⟩,(R u18 Z971 18),(R u98 Z1932 98),Z3003⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,Z1268,(R u98 Z2157 98),Z3437⟩,⟨⟨Z657,(R Z4143 u53 53),Z657,Z657⟩,Z1444,Z2332,Z3706⟩⟩,⟨⟨⟨Z175,Z3919,Z175,Z175⟩,Z813,(R u98 Z1739 98),Z2733⟩,⟨⟨(R Z400 u88 88),Z3995,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1053,Z2011,(R u123 Z3068 123)⟩,⟨⟨Z556,(R Z4073 u51 51),Z556,Z556⟩,(R u82 Z1322 82),Z2224,Z3498⟩,⟨⟨Z697,Z4166,Z697,Z697⟩,Z1502,Z2359,Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3937,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),Z2804⟩,⟨⟨(R u65 Z437 65),(R Z4017 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1087 18),Z2064,Z3220⟩,⟨⟨Z607,Z4097,Z607,Z607⟩,Z1381,Z2254,Z3579⟩,⟨Z721,Z1532,Z2379,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,Z779,Z1618,Z2537⟩,⟨⟨Z293,Z3960,Z293,Z293⟩,(R u82 (R Z916 u66 66) 82),(R Z1900 u103 103),Z2966⟩,⟨⟨Z498,Z4040,Z498,Z498⟩,(R (R Z1204 u23 23) u56 56),(R u34 Z2119 34),Z3339⟩,⟨⟨Z637,Z4130,Z637,Z637⟩,Z1423,Z2307,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3905,(R u65 Z117 65),(R u65 Z117 65)⟩,Z795,(R u98 (R u65 Z1689 65) 98),(R u123 Z2640 123)⟩,⟨⟨(R Z348 u103 103),Z3979,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z983 18),(R u98 Z1943 98),Z3015⟩,⟨⟨Z536,Z4058,Z536,Z536⟩,Z1283,(R u98 Z2163 98),Z3458⟩,⟨⟨Z663,Z4149,Z663,Z663⟩,(R (R Z1471 u31 31) u61 61),Z2339,Z3722⟩⟩,⟨⟨⟨Z186,Z3923,Z186,Z186⟩,Z817,(R u39 Z1751 39),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z405 u88 88),Z3999,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1064,(R u39 Z2018 39),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z562,Z4078,Z562,Z562⟩,(R u82 Z1329 82),Z2230,Z3524⟩,⟨Z703,Z1507,Z2364,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3941,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4021 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1095 18),Z2080,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z615,Z4101,Z615,Z615⟩,Z1394,Z2258,Z3586⟩,⟨Z729,Z1536,(R (R Z2456 u47 47) u64 64),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,Z783,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z305,Z3964,Z305,Z305⟩,Z949,(R u34 Z1911 34),Z2972⟩,⟨⟨Z516,(R Z4044 u51 51),Z516,Z516⟩,Z1239,(R u34 Z2131 34),Z3395⟩,⟨⟨Z647,Z4134,Z647,Z647⟩,Z1428,(R Z2324 u111 111),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3910,(R u65 Z127 65),(R u65 Z127 65)⟩,Z805,(R u34 Z1719 34),(R (R Z2670 u51 51) u56 56)⟩,⟨⟨Z377,Z3983,Z377,Z377⟩,(R u82 Z1000 82),(R u55 (R u39 Z1961 39) 55),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z543,Z4063,Z543,Z543⟩,(R u18 Z1290 18),(R (R Z2191 u47 47) u59 59),Z3464⟩,⟨⟨Z669,(R (R Z4153 u51 51) u53 53),Z669,Z669⟩,Z1490,Z2345,Z3735⟩⟩,⟨⟨⟨Z194,Z3927,Z194,Z194⟩,Z821,Z1781,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u1 Z414 1),(R Z4007 u53 53),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1072,(R u120 Z2051 120),Z3111⟩,⟨⟨Z588,Z4084,Z588,Z588⟩,Z1341,Z2240,Z3553⟩,⟨Z707,Z1513,Z2369,Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3945,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z890 18),(R u98 Z1837 98),Z2922⟩,⟨⟨(R u65 Z452 65),(R Z4026 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1119 82),Z2089,(R Z3229 u128 128)⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,Z1399,Z2266,Z3593⟩,⟨(R (R Z749 u31 31) u47 47),Z1541,(R Z2461 u64 64),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3897,(R u1 Z91 1),(R u1 Z91 1)⟩,Z787,(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R u39 Z318 39),Z3968,(R u39 Z318 39),(R u39 Z318 39)⟩,Z962,(R u34 Z1918 34),Z2991⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,Z1259,(R u98 Z2148 98),Z3420⟩,⟨⟨Z652,Z4139,Z652,Z652⟩,Z1438,(R (R Z2328 u111 111) u125 125),Z3683⟩⟩,⟨⟨⟨Z146,Z3915,Z146,Z146⟩,Z809,(R u98 Z1732 98),(R u120 Z2691 120)⟩,⟨⟨Z383,Z3987,Z383,Z383⟩,Z1023,(R u55 (R u39 Z1970 39) 55),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,(R u18 Z1303 18),(R u123 Z2199 123),Z3489⟩,⟨⟨Z675,(R Z4159 u53 53),Z675,Z675⟩,(R (R Z1497 u95 95) u125 125),Z2354,Z3745⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3932,(R u1 Z206 1),(R u1 Z206 1)⟩,Z825,Z1799,Z2787⟩,⟨⟨(R u1 Z423 1),Z4013,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1077 18),Z2055,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z595,(R Z4091 u51 51),Z595,Z595⟩,(R (R Z1366 u31 31) u59 59),Z2247,Z3572⟩,⟨Z716,Z1527,Z2375,Z3800⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3950,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z902 82),(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z471,(R Z4031 u23 23),Z471,Z471⟩,Z1167,Z2097,Z3321⟩,⟨⟨Z624,Z4121,Z624,Z624⟩,Z1404,Z2273,Z3613⟩,⟨(R Z771 u95 95),Z1547,(R (R Z2482 u111 111) u128 128),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z776 u95 95) u111 111),Z1552,Z2488⟩,⟨⟨Z287,(R Z3956 u53 53),Z287,Z287⟩,(R u82 Z910 82),Z1886,Z2958⟩,⟨⟨Z488,Z4036,Z488,Z488⟩,(R (R Z1181 u95 95) u119 119),Z2114,Z3331⟩,⟨⟨Z632,Z4126,Z632,Z632⟩,Z1414,(R (R Z2299 u47 47) u61 61),Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,Z792,(R u34 (R u1 Z1666 1) 34),(R u123 Z2628 123)⟩,⟨⟨Z334,(R Z3975 u51 51),Z334,Z334⟩,(R u18 Z972 18),(R u98 Z1936 98),Z3010⟩,⟨⟨Z530,Z4055,Z530,Z530⟩,Z1273,(R u98 Z2158 98),Z3439⟩,⟨⟨Z658,(R Z4144 u53 53),Z658,Z658⟩,Z1447,Z2333,Z3716⟩⟩,⟨⟨⟨Z176,Z3920,Z176,Z176⟩,Z814,(R u98 Z1742 98),Z2736⟩,⟨⟨Z401,Z3996,Z401,Z401⟩,Z1057,(R u39 Z2013 39),Z3071⟩,⟨⟨Z557,(R Z4074 u53 53),Z557,Z557⟩,(R u82 Z1323 82),Z2226,Z3500⟩,⟨⟨Z700,Z4167,Z700,Z700⟩,Z1503,Z2361,Z3762⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3938,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4018 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1088 18),Z2067,Z3221⟩,⟨⟨Z612,Z4098,Z612,Z612⟩,(R u123 Z1382 123),Z2255,Z3581⟩,⟨Z722,Z1533,Z2380,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,Z780,(R (R Z1628 u31 31) u64 64),Z2538⟩,⟨⟨(R Z296 u66 66),Z3961,(R Z296 u66 66),(R Z296 u66 66)⟩,Z917,(R Z1901 u103 103),Z2968⟩,⟨⟨(R Z509 u66 66),Z4041,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1205 u23 23) u56 56),(R u34 Z2122 34),Z3341⟩,⟨⟨Z638,Z4131,Z638,Z638⟩,Z1425,Z2309,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,Z796,(R u98 (R u65 Z1692 65) 98),(R Z2643 u119 119)⟩,⟨⟨(R Z349 u103 103),Z3980,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z3016⟩,⟨⟨Z539,(R Z4059 u51 51),Z539,Z539⟩,Z1285,Z2166,Z3460⟩,⟨⟨Z664,Z4150,Z664,Z664⟩,(R (R Z1473 u31 31) u61 61),Z2341,Z3724⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,Z818,(R u39 Z1753 39),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z406,Z4000,Z406,Z406⟩,Z1065,(R u39 Z2020 39),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z564,Z4081,Z564,Z564⟩,(R u82 Z1331 82),Z2231,Z3525⟩,⟨Z704,Z1508,Z2365,Z3767⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3942,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4023 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1107 82),Z2083,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z616,Z4102,Z616,Z616⟩,Z1395,Z2261,Z3587⟩,⟨Z735,Z1538,(R (R Z2458 u47 47) u64 64),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3881,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z784,Z1644,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R u39 Z307 39),Z3965,(R u39 Z307 39),(R u39 Z307 39)⟩,Z950,(R u34 Z1912 34),Z2977⟩,⟨⟨Z518,(R Z4045 u53 53),Z518,Z518⟩,Z1242,(R u34 Z2135 34),Z3412⟩,⟨⟨Z648,(R Z4135 u51 51),Z648,Z648⟩,Z1432,(R (R Z2325 u111 111) u125 125),Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3911,(R u65 Z128 65),(R u65 Z128 65)⟩,Z806,(R u34 (R Z1729 u2 2) 34),(R u120 Z2678 120)⟩,⟨⟨Z378,Z3984,Z378,Z378⟩,(R u82 Z1010 82),(R u55 (R u39 Z1964 39) 55),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z544,Z4064,Z544,Z544⟩,(R u18 Z1297 18),(R (R Z2193 u47 47) u59 59),Z3465⟩,⟨⟨Z670,(R Z4155 u51 51),Z670,Z670⟩,(R Z1494 u95 95),Z2348,Z3737⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3929,(R u1 Z195 1),(R u1 Z195 1)⟩,Z822,Z1782,(R u120 Z2781 120)⟩,⟨⟨(R u1 Z417 1),(R Z4008 u53 53),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1074,Z2052,Z3112⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,(R Z1362 u31 31),Z2241,Z3559⟩,⟨Z713,Z1515,Z2370,Z3794⟩⟩,⟨⟨⟨Z249,Z3946,Z249,Z249⟩,(R u18 Z894 18),(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z455,(R Z4027 u23 23),Z455,Z455⟩,(R u82 Z1120 82),Z2091,Z3317⟩,⟨⟨Z620,Z4117,Z620,Z620⟩,Z1400,Z2267,Z3594⟩,⟨(R (R Z750 u31 31) u47 47),Z1542,Z2472,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3898,(R u1 Z99 1),(R u1 Z99 1)⟩,Z788,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z328,Z3970,Z328,Z328⟩,Z966,(R u34 Z1922 34),Z2992⟩,⟨⟨Z524,Z4050,Z524,Z524⟩,Z1260,(R u98 Z2151 98),Z3424⟩,⟨⟨Z653,Z4140,Z653,Z653⟩,Z1439,Z2329,Z3684⟩⟩,⟨⟨⟨Z158,Z3916,Z158,Z158⟩,Z810,(R u98 Z1735 98),(R u120 Z2692 120)⟩,⟨⟨Z386,Z3988,Z386,Z386⟩,(R (R Z1046 u23 23) u53 53),(R u55 (R u39 Z1974 39) 55),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z550,Z4069,Z550,Z550⟩,Z1311,(R u123 Z2204 123),Z3491⟩,⟨⟨Z693,(R Z4160 u53 53),Z693,Z693⟩,(R (R Z1499 u95 95) u125 125),Z2356,Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3933,(R u1 Z207 1),(R u1 Z207 1)⟩,Z829,(R u34 Z1800 34),Z2788⟩,⟨⟨(R u1 Z424 1),Z4014,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1081 18),(R u120 Z2056 120),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z599,(R Z4092 u51 51),Z599,Z599⟩,(R (R Z1367 u31 31) u59 59),Z2250,Z3574⟩,⟨Z718,Z1528,Z2376,Z3813⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3951,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z903 82),Z1850,(R u123 Z2940 123)⟩,⟨⟨Z472,(R Z4032 u23 23),Z472,Z472⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2102,Z3323⟩,⟨⟨Z625,Z4122,Z625,Z625⟩,Z1406,Z2276,Z3614⟩,⟨(R Z772 u111 111),Z1548,(R (R Z2484 u111 111) u128 128),Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
