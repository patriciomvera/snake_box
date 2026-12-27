import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2574681 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 53330676293657) (lf 106115221553312) (lf 136905372803241)) (node (node (lf 43432789811215) (lf 868387) (lf 43432789811215) (lf 43432789811215)) (lf 8486285992611741450374) (lf 5302181903) (lf 1693419988130267192)) (node (node (lf 117108525703317) (lf 13826023502) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688721) (lf 122609976533143) (lf 3522847)) (node (node (lf 87421711769747) (lf 16644874360) (lf 87421711769747) (lf 87421711769747)) (lf 828762948696850582) (lf 1008927826794610844) (lf 3260771))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (lf 123705863938193) (lf 1876169) (lf 1135037413527748780)) (node (node (lf 113810124972175) (lf 123156980039726) (lf 113810124972175) (lf 113810124972175)) (lf 15637881001) (lf 7584096333) (lf 942187)) (node (node (lf 118207768879251) (lf 16643981379) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 66526963769417) (lf 3162419)) (node (node (lf 121506572230805) (lf 138554706460786) (lf 121506572230805) (lf 121506572230805)) (lf 94300641405253634983526424) (lf 123709890961569) (lf 3342709))) (node (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (lf 1466531) (lf 127007486173319) (lf 132507124957360)) (node (node (lf 97317584773257) (lf 12214681654) (lf 97317584773257) (lf 97317584773257)) (lf 4094042157) (lf 5973385299) (lf 139104597410012)) (node (node (lf 7896026205551489900690) (lf 14362124374) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 102816619585683) (lf 123709622395033) (lf 3473729)) (node (lf 88521357615247) (lf 136901614182553) (lf 1892455) (lf 10939924496))) (node (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (lf 56628540153895) (lf 15638143177) (lf 2007157)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 131403519221931) (lf 16443416725) (lf 3178761)) (node (node (lf 6789122479188201341064) (lf 16912449626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170901) (lf 53332555816989) (lf 3457359)) (node (lf 35736342749213) (lf 35738222026781) (lf 1044962122311188646) (lf 133050571571216)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 106113677910173) (lf 1630403) (lf 8855486620552901755048)) (node (node (lf 43433863536651) (lf 16241279011) (lf 43433863536651) (lf 43433863536651)) (lf 3825541159) (lf 1071978770998051014) (lf 136905641238745)) (node (node (lf 17044108140563) (lf 1597530) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783085) (lf 999917878962077846) (lf 3260709)) (node (node (lf 102814874558603) (lf 131956831289446) (lf 102814874558603) (lf 102814874558603)) (lf 100617260679318) (lf 15101321375) (lf 3424615))) (node (node (node (lf 10134610055) (lf 15369207836) (lf 10134610055) (lf 10134610055)) (lf 123708011454617) (lf 1026937276964864194) (lf 16040911055)) (node (node (lf 113811198697611) (lf 133052584837166) (lf 113811198697611) (lf 113811198697611)) (lf 58827026571307) (lf 1728595) (lf 876603)) (node (node (lf 100615582834823) (lf 13825163342) (lf 100615582834823) (lf 100615582834823)) (lf 7084346957107568115856) (lf 136903762043093) (lf 3359031)) (node (lf 8117288054694580748428) (lf 106115288719529) (lf 123709823844512) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 123155906297886) (lf 110512261177481) (lf 110512261177481)) (lf 1384611) (lf 8486466154191170060422) (lf 7852679219)) (node (node (lf 792721505079378060) (lf 138550679928886) (lf 792721505079378060) (lf 792721505079378060)) (lf 11879686285) (lf 7852466261) (lf 3187075)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 8265118743802991411352) (lf 3178821)) (node (lf 87421577519247) (lf 9150418326558640242840) (lf 1612345848116068390) (lf 105562780467216))) (node (node (node (lf 11476885643) (lf 13825064995) (lf 11476885643) (lf 11476885643)) (lf 100617059377319) (lf 50033081294923) (lf 136905641320661)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 131403384971431) (lf 1540279456911474710) (lf 3211543)) (node (node (lf 7969822190145161576584) (lf 131956428636256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443154581) (lf 53332555767837) (lf 3424599)) (node (lf 53328528793625) (lf 68723839311917) (lf 66528037642343) (lf 86871619387416)))) (node (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (lf 123705863954585) (lf 696393) (lf 7181459499)) (node (node (lf 43433863667727) (lf 16912449571) (lf 43433863667727) (lf 43433863667727)) (lf 11879653543) (lf 1071978770998018190) (lf 136905574121688)) (node (node (lf 30238650327059) (lf 1876163) (lf 30238650327059) (lf 30238650327059)) (lf 97318524493969) (lf 66526426882133) (lf 3244331)) (node (node (lf 1286173) (lf 16107044970) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 1008928926440472734) (lf 3309929))) (node (node (node (lf 13355901063) (lf 133051376877596) (lf 13355901063) (lf 13355901063)) (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 1974385)) (node (node (lf 113811198828687) (lf 13087719478) (lf 113811198828687) (lf 113811198828687)) (lf 102816082665643) (lf 63227757748243) (lf 8389566525)) (node (node (lf 118208171532435) (lf 126457662455886) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 123709622509721) (lf 3522871)) (node (lf 990879889489035404) (lf 136901614297257) (lf 1089996469384528034) (lf 3219847))) (node (node (node (lf 900812294652559497) (lf 10604068894) (lf 900812294652559497) (lf 900812294652559497)) (lf 1482921) (lf 7047028807) (lf 134706483716275)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (lf 26941189316623) (lf 14564368595) (lf 3293443)) (node (node (lf 84122774184073) (lf 15033172058) (lf 84122774184073) (lf 84122774184073)) (lf 3825639475) (lf 6241869851) (lf 3342661)) (node (lf 720663361889681550) (lf 4094124075) (lf 128108608643239) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 737315) (lf 86321394720907) (lf 86321394720907)) (lf 127005875314855) (lf 761933) (lf 139104933028053)) (node (node (lf 14161240211) (lf 15369502784) (lf 14161240211) (lf 14161240211)) (lf 1071953480082866318) (lf 119311441748167) (lf 3244315)) (node (node (lf 17044376608779) (lf 15436914790) (lf 17044376608779) (lf 17044376608779)) (lf 11437233557518980268054) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 18143888220177) (lf 35738222010417) (lf 108807751488355205353373736) (lf 102264782405656)))) (node (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (lf 88521223381137) (lf 1679555) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 13087653934) (lf 87420906365063) (lf 87420906365063)) (lf 12416589993) (lf 7583948873) (lf 1024115)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849681) (lf 66526426882121) (lf 3440943)) (node (node (lf 85835946946058649289785356) (lf 133057014022256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524279136281) (lf 1585320401323098144) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 95668115193886) (lf 40133852274697) (lf 40133852274697)) (lf 417827) (lf 127008023060679) (lf 132507057856689)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 783720904639398026) (lf 133605092909203) (lf 139104597410012)) (node (node (lf 118209782210711) (lf 136353267253326) (lf 118209782210711) (lf 118209782210711)) (lf 102816619602099) (lf 136904298930389) (lf 3309885)) (node (lf 1288047087694594062) (lf 136901614280857) (lf 1876195) (lf 83572547584016))) (node (node (node (lf 2885902347) (lf 138549069316126) (lf 2885902347) (lf 2885902347)) (lf 1876149) (lf 7047159881) (lf 134156727894194)) (node (node (lf 5570224147) (lf 12483117114) (lf 5570224147) (lf 5570224147)) (lf 1360113478899384334) (lf 16443449557) (lf 3482023)) (node (node (lf 119309428007063) (lf 868442) (lf 119309428007063) (lf 119309428007063)) (lf 4094107701) (lf 1810525) (lf 3293511)) (node (lf 999886538786652302) (lf 12550815914) (lf 131407143526567) (lf 15369109520))) (node (node (node (lf 918828891648401546) (lf 1335397) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005338427527) (lf 15906611405) (lf 9298262528114529304756)) (node (node (lf 86321931657363) (lf 133053792796736) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622125) (lf 119311441649815) (lf 3408159)) (node (node (lf 50029859659795) (lf 16108003440) (lf 50029859659795) (lf 50029859659795)) (lf 1396146124410372118) (lf 123709890863261) (lf 3490145)) (node (lf 53328528777233) (lf 106115288670369) (lf 136904835915977) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201415704) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293649) (lf 581699) (lf 132506789159081)) (node (node (lf 43433863553039) (lf 1335402) (lf 43433863553039) (lf 43433863553039)) (lf 8486322021408760414342) (lf 1504245711217672206) (lf 1693419988130136120)) (node (node (lf 954862087250813074) (lf 14362001475) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446957) (lf 999917878962176198) (lf 3178789)) (node (node (lf 87421711769739) (lf 16912449637) (lf 87421711769739) (lf 87421711769739)) (lf 101167352135846) (lf 1135028616360984732) (lf 3309923))) (node (node (node (lf 10134560903) (lf 10469720092) (lf 10134560903) (lf 10134560903)) (lf 123708011454621) (lf 1745101) (lf 16175194343)) (node (node (lf 113811198713999) (lf 15369355310) (lf 113811198713999) (lf 113811198713999)) (lf 15637749897) (lf 6510190609) (lf 942171)) (node (node (lf 87421443301511) (lf 16644595832) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607913) (lf 53332287234073) (lf 3277107)) (node (node (lf 121506572230797) (lf 138555109113976) (lf 121506572230797) (lf 121506572230797)) (lf 106115288719541) (lf 123709958095064) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 113260301500446) (lf 110511187370119) (lf 110511187370119)) (lf 1859747) (lf 127008023044231) (lf 132506990739632)) (node (node (lf 6493974569610265067656) (lf 131953610063926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686315) (lf 6241820755) (lf 1958111)) (node (node (lf 7896026202252887867526) (lf 15369683030) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 133603213631667) (lf 136904298930329) (lf 3506497)) (node (lf 122606352326811) (lf 7084382990303170461848) (lf 57731273252903) (lf 95667175669776))) (node (node (node (lf 10403045515) (lf 12885426211) (lf 10403045515) (lf 10403045515)) (lf 30239724199943) (lf 14564270217) (lf 112434528969722038816768052)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3211529)) (node (node (lf 7969714099905612644488) (lf 15369764960) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443154611) (lf 51133398229021) (lf 3162451)) (node (lf 53328528793629) (lf 35738221977629) (lf 1071984270166769830) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (lf 123705863954589) (lf 1663171) (lf 9150634525732254580904)) (node (node (lf 25840603750407) (lf 16241680498) (lf 25840603750407) (lf 25840603750407)) (lf 3288670217) (lf 999912930287337614) (lf 136905641238713)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526737) (lf 999917328870719638) (lf 3309861)) (node (node (lf 102815008776339) (lf 133056342933606) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 14967038159) (lf 3457383))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 123708011454609) (lf 1630279) (lf 16040911023)) (node (node (lf 96217938911367) (lf 136351119769646) (lf 96217938911367) (lf 96217938911367)) (lf 58827831894059) (lf 50033618231379) (lf 745531)) (node (node (lf 118207768879239) (lf 123159127523406) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827497320616) (lf 119311441764505) (lf 3424567)) (node (lf 990879889489084564) (lf 106115288719513) (lf 1859683) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 10604027934) (lf 110512261243017) (lf 110512261243017)) (lf 1417379) (lf 1646665) (lf 64329148424243)) (node (node (lf 792721505079378056) (lf 105565599039546) (lf 792721505079378056) (lf 792721505079378056)) (lf 15906250925) (lf 7852499029) (lf 3195139)) (node (node (lf 84626873552489231146975240) (lf 133055269191766) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8929043885775664726162) (lf 9150562459341049888920) (lf 3195205)) (node (lf 122606218076311) (lf 9150449853405433495704) (lf 1612345298024710182) (lf 9664225296))) (node (node (node (lf 13624369291) (lf 13825761358) (lf 13624369291) (lf 13624369291)) (lf 96218610196615) (lf 58829979639883) (lf 136905641320629)) (node (node (lf 12013723795) (lf 12885639232) (lf 12013723795) (lf 12013723795)) (lf 131403384971407) (lf 1540279456911376406) (lf 3424537)) (node (node (lf 7969822190145161560200) (lf 133055940280416) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 68725987057741) (lf 3490135)) (node (lf 35736342749201) (lf 68723839311901) (lf 66527500755017) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 95667980976156) (lf 1335443) (lf 1335443)) (lf 106113677910161) (lf 827465) (lf 1941613)) (node (node (lf 87420906365067) (lf 16912769148) (lf 87420906365067) (lf 87420906365067)) (lf 12416524455) (lf 6510207053) (lf 136905574121656)) (node (node (lf 47830836371475) (lf 15436636262) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849705) (lf 53332287348809) (lf 3309867)) (node (node (lf 33537051025421) (lf 16241279082) (lf 33537051025421) (lf 33537051025421)) (lf 35737953558553) (lf 1843297) (lf 3342697))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 8265006124671624741008) (lf 98531217821732469624815622) (lf 7584161841)) (node (node (lf 7600770206283894702214) (lf 113261912113206) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96218878664843) (lf 102158438020455122562727954) (lf 8389369917)) (node (node (lf 118209782145171) (lf 13825294414) (lf 118209782145171) (lf 118209782145171)) (lf 30240126951443) (lf 136903762043081) (lf 3211577)) (node (lf 1302559) (lf 136901614297241) (lf 827491) (lf 3391869))) (node (node (node (lf 1138699) (lf 131951999451166) (lf 1138699) (lf 1138699)) (lf 1876137) (lf 4899528713) (lf 134706483585203)) (node (node (lf 5570207763) (lf 12482986042) (lf 5570207763) (lf 5570207763)) (lf 11142049619144025096206) (lf 14832804051) (lf 3326211)) (node (node (lf 101715094462613) (lf 827482) (lf 101715094462613) (lf 101715094462613)) (lf 4094074931) (lf 6107586587) (lf 3162439)) (node (lf 999887088878043286) (lf 4094124059) (lf 131407277777063) (lf 9664413712))) (node (node (node (lf 95117487743115) (lf 1335386) (lf 95117487743115) (lf 95117487743115)) (lf 127004935774343) (lf 893005) (lf 139104933028021)) (node (node (lf 14161436819) (lf 126456722931776) (lf 14161436819) (lf 14161436819)) (lf 1071953480082833550) (lf 119311441748119) (lf 3326235)) (node (node (lf 32437673631771) (lf 868453) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501828646) (lf 139103322218709) (lf 3318163)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 136905372803303) (lf 105563317338136)))) (node (node (node (node (lf 4764803079) (lf 10469531676) (lf 4764803079) (lf 4764803079)) (lf 106113677893785) (lf 1745091) (lf 139104127393965)) (node (node (lf 96216999387271) (lf 113261375242286) (lf 96216999387271) (lf 96216999387271)) (lf 11879653513) (lf 7584096335) (lf 1024107)) (node (node (lf 84023517546404981246148614) (lf 16107724912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 106114751766673) (lf 66526426882073) (lf 3457327)) (node (node (lf 88521223397525) (lf 136355548954736) (lf 88521223397525) (lf 88521223397525)) (lf 66524816023605) (lf 123710025212121) (lf 3482023))) (node (node (node (lf 9740205152083120300038) (lf 100066161770526) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 811043) (lf 118210990497927) (lf 132507124990184)) (node (node (lf 82208726765350394861289480) (lf 12214640694) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1417261) (lf 963886882651390098) (lf 16980541676)) (node (node (lf 118209782145159) (lf 138552290541646) (lf 118209782145159) (lf 118209782145159)) (lf 133602945179827) (lf 123709622493337) (lf 3350935)) (node (lf 1288047087694561294) (lf 106115288604825) (lf 1908965) (lf 85771570872336))) (node (node (node (lf 5033385995) (lf 11678277678) (lf 5033385995) (lf 5033385995)) (lf 1026919682631073954) (lf 14564270279) (lf 134156727763122)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 1360112928808026126) (lf 14564368533) (lf 3514795)) (node (node (lf 101715631349897) (lf 16107044954) (lf 101715631349897) (lf 101715631349897)) (lf 4094074901) (lf 53332555817045) (lf 3342663)) (node (lf 1318945) (lf 12550815898) (lf 127008828350631) (lf 126453501706256))) (node (node (node (lf 918828892453707914) (lf 1876131) (lf 918828892453707914) (lf 918828892453707914)) (lf 127005875298439) (lf 14832738445) (lf 9298276040562678857908)) (node (node (lf 99516071190675) (lf 136352327729216) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 122609976631495) (lf 3440927)) (node (node (lf 50029859659787) (lf 16241279077) (lf 50029859659787) (lf 50029859659787)) (lf 101717107957927) (lf 139103322218653) (lf 3514795)) (node (lf 53330676293661) (lf 12953518256) (lf 136904835915945) (lf 10201284632))))) (node (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 88521357631641) (lf 680003) (lf 136904835670185)) (node (node (lf 25840603750411) (lf 16107044899) (lf 25840603750411) (lf 25840603750411)) (lf 1384489) (lf 122609439662223) (lf 13872496542763149099064)) (node (node (lf 954862087519248530) (lf 14362894422) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446953) (lf 999917878962176150) (lf 3195173)) (node (node (lf 102815008792731) (lf 16913309820) (lf 102815008792731) (lf 102815008792731)) (lf 101167352135830) (lf 15101321431) (lf 3342691))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 106113677861009) (lf 1876173) (lf 16175194319)) (node (node (lf 96217938911371) (lf 11677810734) (lf 96217938911371) (lf 96217938911371)) (lf 8560118009301034123400) (lf 6510157841) (lf 942139)) (node (node (lf 100615985504407) (lf 16912449603) (lf 100615985504407) (lf 100615985504407)) (lf 132503030800529) (lf 66526963769369) (lf 3309875)) (node (lf 121506572181645) (lf 101717107974297) (lf 123709958095008) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 117658348077086) (lf 92919001391241) (lf 92919001391241)) (lf 368681) (lf 8486466157489772093634) (lf 1990771)) (node (node (lf 720655664502898824) (lf 133053121708086) (lf 720655664502898824) (lf 720655664502898824)) (lf 11611234445) (lf 7852433491) (lf 1949918)) (node (node (lf 7896026205551489900678) (lf 126458199326806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 133602945163411) (lf 136903761928345) (lf 3522881)) (node (lf 122606352326807) (lf 9150449853405433594024) (lf 1612345848116297798) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (lf 56628540203047) (lf 15638012041) (lf 112434676543674628493180980)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 131403519221903) (lf 1761367) (lf 3490065)) (node (node (lf 7969822190145161576596) (lf 126458870415456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622741) (lf 68725718605853) (lf 3342675)) (node (lf 18144022437905) (lf 68723839311925) (lf 1071983720075411622) (lf 138548129792016)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (lf 88521357598865) (lf 1728707) (lf 9150666052578913616040)) (node (node (lf 43432789794823) (lf 16643981347) (lf 43432789794823) (lf 43432789794823)) (lf 7046832169) (lf 1071970524325265550) (lf 136905641107641)) (node (node (lf 47830836387863) (lf 15033983072) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849709) (lf 1777753) (lf 3326245)) (node (node (lf 102815008776331) (lf 136354877866086) (lf 102815008776331) (lf 102815008776331)) (lf 35737953558581) (lf 14967038111) (lf 3539303))) (node (node (node (lf 13355835527) (lf 10469851164) (lf 13355835527) (lf 13355835527)) (lf 8264866511433774596240) (lf 56630687899719) (lf 16040714415)) (node (node (lf 113810124955783) (lf 105565330604086) (lf 113810124955783) (lf 113810124955783)) (lf 58827026554891) (lf 63228026216531) (lf 2072701)) (node (node (lf 118209782161559) (lf 13825253454) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 123709622509769) (lf 3473719)) (node (lf 990879889489084556) (lf 136902151184567) (lf 106994141370980030466244642) (lf 3539321))) (node (node (node (lf 900812294115631238) (lf 15369224222) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482915) (lf 598087) (lf 7718330419)) (node (node (lf 792721505079361672) (lf 13087752250) (lf 792721505079361672) (lf 792721505079361672)) (lf 15906218125) (lf 6241820693) (lf 3227907)) (node (node (lf 84628054252200188107210772) (lf 136353804124246) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8929061900174174208146) (lf 9150593986187708924056) (lf 3227973)) (node (lf 122606218076303) (lf 9150449853405299277976) (lf 131407277777123) (lf 13087408144))) (node (node (node (lf 13624500363) (lf 14362001443) (lf 13624500363) (lf 13624500363)) (lf 127005338443943) (lf 112163810721930) (lf 139104664576213)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 792729753094504590) (lf 1540278906820018198) (lf 3490073)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 31339772796967) (lf 53332555702301) (lf 3539287)) (node (lf 53328528793617) (lf 95509714816837451367415836) (lf 66527500754985) (lf 95667712540696)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (lf 123705863954577) (lf 11953940565911115726914) (lf 139104396091597)) (node (node (lf 96216999387275) (lf 100067235512366) (lf 96216999387275) (lf 96216999387275)) (lf 11342766217) (lf 7583948877) (lf 136905573990584)) (node (node (lf 30238650327047) (lf 868419) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783057) (lf 66526963769431) (lf 3326251)) (node (node (lf 51131384569883) (lf 16643981418) (lf 51131384569883) (lf 51131384569883)) (lf 66524816023607) (lf 6510321753) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 138548935098396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 319523) (lf 118211393167559) (lf 1657386792527921200)) (node (node (lf 7600842263877932630150) (lf 117659958689846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102815948431499) (lf 133605092925651) (lf 14020088509751603462204)) (node (node (lf 100615985488007) (lf 131955220676686) (lf 100615985488007) (lf 100615985488007)) (lf 63225878470707) (lf 119311441666201) (lf 3309881)) (node (lf 10551681742394114621454) (lf 106115288703129) (lf 860261) (lf 3416479))) (node (node (node (lf 1812062219) (lf 133051511095326) (lf 1812062219) (lf 1812062219)) (lf 1482925) (lf 860233) (lf 133605898215603)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 1360113478899417126) (lf 16443416787) (lf 3350935)) (node (node (lf 101715631349911) (lf 1876058) (lf 101715631349911) (lf 101715631349911)) (lf 3557187605) (lf 6107521051) (lf 3211591)) (node (lf 999887088878043278) (lf 3959775259) (lf 128108608413863) (lf 123154966773776))) (node (node (node (lf 95118293082253) (lf 15033172003) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360903) (lf 14832738507) (lf 9298276040563618513076)) (node (node (lf 29139004497941) (lf 12885770304) (lf 29139004497941) (lf 29139004497941)) (lf 1071952929991475342) (lf 122610110881991) (lf 3391773)) (node (node (lf 50029859676187) (lf 1876074) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828630) (lf 123709890928797) (lf 3375457)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 132506789404873) (lf 13087473688)))) (node (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (lf 123705863938201) (lf 1679561) (lf 1135039063399366860)) (node (node (lf 113809185431687) (lf 117659421818926) (lf 113809185431687) (lf 113809185431687)) (lf 15637815465) (lf 6510206993) (lf 1024091)) (node (node (lf 87421443301523) (lf 16241279043) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 66526963769429) (lf 3506479)) (node (node (lf 121506840682651) (lf 138554572243056) (lf 121506840682651) (lf 121506840682651)) (lf 66524816023593) (lf 123710025212065) (lf 3539313))) (node (node (node (lf 9740205152083657170950) (lf 102265185058846) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1368227) (lf 127008023109831) (lf 1085498367919587504)) (node (node (lf 97316511015053) (lf 15369420854) (lf 97316511015053) (lf 97316511015053)) (lf 3288703019) (lf 1089987672217763986) (lf 16980541660)) (node (node (lf 6715326495144419672198) (lf 14362034262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 102816485367955) (lf 136903762026649) (lf 3375425)) (node (lf 1288046537603203086) (lf 136902151184553) (lf 1941733) (lf 86871082516496))) (node (node (node (lf 9597722763) (lf 12214255651) (lf 9597722763) (lf 9597722763)) (lf 1368103) (lf 15638012103) (lf 1099011914909499570)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 97318524510375) (lf 16443482325) (lf 3547567)) (node (node (lf 119309428072601) (lf 16241279066) (lf 119309428072601) (lf 119309428072601)) (lf 7852236853) (lf 53332555817037) (lf 3359055)) (node (lf 18144022470681) (lf 12550750362) (lf 1071984270166999238) (lf 9664544784))) (node (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 6715398561535624495238) (lf 15906480269) (lf 2039929)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622097) (lf 122609976631447) (lf 3473695)) (node (node (lf 50031738740763) (lf 16242221170) (lf 50031738740763) (lf 50031738740763)) (lf 101717107957911) (lf 139103053717661) (lf 3539297)) (node (lf 35736342700049) (lf 12953518240) (lf 128108608430249) (lf 123155503644696))))) (node (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 88521357631633) (lf 811075) (lf 9150666052579048063176)) (node (node (lf 43432789794827) (lf 16107462768) (lf 43432789794827) (lf 43432789794827)) (lf 3288670247) (lf 131405532684431) (lf 1693419987324829752)) (node (node (lf 1237015) (lf 737347) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 972895731106496662) (lf 3227941)) (node (node (lf 102814874558611) (lf 15435907174) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 15101321423) (lf 3359079))) (node (node (node (lf 13355786375) (lf 10469810204) (lf 13355786375) (lf 13355786375)) (lf 123705863905425) (lf 1876181) (lf 16175194287)) (node (node (lf 113810124955787) (lf 131953073193006) (lf 113810124955787) (lf 113810124955787)) (lf 1400875) (lf 7584096273) (lf 876635)) (node (node (lf 118208171548823) (lf 117661569302606) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 123709622509781) (lf 3326259)) (node (lf 720662262378037388) (lf 136901614297269) (lf 123709958062240) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 10603937822) (lf 110511187435657) (lf 110511187435657)) (lf 10773348927599370633250) (lf 8486430125394151096454) (lf 7852679251)) (node (node (lf 792713258540826760) (lf 136351656640566) (lf 792713258540826760) (lf 792713258540826760)) (lf 15906218155) (lf 5704933397) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 14362165334) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 133603213598867) (lf 9150593986187843240136) (lf 3547567)) (node (lf 122606352326799) (lf 9150449853405433594008) (lf 1612345848116297766) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 1597603) (lf 13624270987) (lf 13624270987)) (lf 88859811084653856798556166) (lf 1044953874296258696) (lf 139104933028083)) (node (node (lf 14161191059) (lf 113262583201856) (lf 14161191059) (lf 14161191059)) (lf 96218744414351) (lf 1540279456911474758) (lf 3178773)) (node (node (lf 7969822186296669536392) (lf 15033253984) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443187381) (lf 68725987057749) (lf 3359063)) (node (lf 35736342749209) (lf 35738221912093) (lf 1908841) (lf 85772107743256)))) (node (node (node (node (lf 1335435) (lf 10469269532) (lf 1335435) (lf 1335435)) (lf 106113677910169) (lf 1859779) (lf 7315742819)) (node (node (lf 43433863536647) (lf 16644333688) (lf 43433863536647) (lf 43433863536647)) (lf 3825541129) (lf 1071978770998050958) (lf 136904835801273)) (node (node (lf 47832447000599) (lf 1597541) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 53332287348821) (lf 3211559)) (node (node (lf 711654513434574986) (lf 138553901154406) (lf 711654513434574986) (lf 711654513434574986)) (lf 31339772813337) (lf 14966972575) (lf 3211625))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 8265006124671624773784) (lf 56630687948871) (lf 1080995317645164718)) (node (node (lf 113811198697607) (lf 12214362166) (lf 113811198697607) (lf 113811198697607)) (lf 90068884532266470469812234) (lf 50033618214931) (lf 8389566557)) (node (node (lf 100615985488019) (lf 15369617486) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827363070096) (lf 136904298930391) (lf 3506487)) (node (lf 990878240020267148) (lf 101717107875993) (lf 1035953273856082082) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 126454441230366) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417385) (lf 5973286983) (lf 134706483716307)) (node (node (lf 1812111379) (lf 113262180548666) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 7852433429) (lf 3285391)) (node (node (lf 84628054252200188107210760) (lf 138552827412566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1482805) (lf 6241869907) (lf 3293509)) (node (lf 122606218043535) (lf 1531963) (lf 128108608643271) (lf 113259361976336))) (node (node (node (lf 1155085) (lf 14362632278) (lf 1155085) (lf 1155085)) (lf 100616656707719) (lf 1679437) (lf 139104664576181)) (node (node (lf 12013756563) (lf 12885729344) (lf 12013756563) (lf 12013756563)) (lf 1071953480082866342) (lf 122610110882003) (lf 3522841)) (node (node (lf 17044376608787) (lf 138553498501216) (lf 17044376608787) (lf 17044376608787)) (lf 31339772698647) (lf 68725987057693) (lf 3539291)) (node (lf 53330676293663) (lf 1581121) (lf 108807456308923179341512744) (lf 100065759117336)))) (node (node (node (node (lf 873787397950750854) (lf 102265050841116) (lf 873787397950750854) (lf 873787397950750854)) (lf 123708011454623) (lf 1646787) (lf 139104396091565)) (node (node (lf 113809185431691) (lf 105564793733166) (lf 113809185431691) (lf 113809185431691)) (lf 15637749927) (lf 6510207049) (lf 136904768684216)) (node (node (lf 47830836371463) (lf 1597546) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607919) (lf 53332287348761) (lf 3359023)) (node (node (lf 51131384569877) (lf 16912449642) (lf 51131384569877) (lf 51131384569877)) (lf 31339772715033) (lf 6510288929) (lf 3441009))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (lf 352291) (lf 113812943986823) (lf 132507192107185)) (node (node (lf 7600842271574514024582) (lf 12214550582) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 102816082649227) (lf 133604958691475) (lf 139104664527069)) (node (node (lf 118208171532423) (lf 133054732320846) (lf 118208171532423) (lf 118208171532423)) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3277117)) (node (lf 1288047087694594070) (lf 136902151184565) (lf 958565) (lf 3383707))) (node (node (node (lf 2885804043) (lf 136350046027806) (lf 2885804043) (lf 2885804043)) (lf 1876141) (lf 598025) (lf 134156727894226)) (node (node (lf 3422740499) (lf 15369453626) (lf 3422740499) (lf 3422740499)) (lf 1360113478899417102) (lf 14832836821) (lf 3449251)) (node (node (lf 119307817394327) (lf 15435874394) (lf 119307817394327) (lf 119307817394327)) (lf 7852171315) (lf 12765561280206010400794) (lf 3227975)) (node (lf 999887088878010510) (lf 102816351084699) (lf 131407143526599) (lf 9664503824))) (node (node (node (lf 112710479126669) (lf 15033720928) (lf 112710479126669) (lf 112710479126669)) (lf 127005875364007) (lf 15906480331) (lf 9150688575524852891828)) (node (node (lf 10182981059645553156114) (lf 131954281152576) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1450033) (lf 122610110881943) (lf 3359007)) (node (node (lf 50031738724379) (lf 16107044965) (lf 50031738724379) (lf 50031738724379)) (lf 1396146674501730326) (lf 139103322218701) (lf 3440993)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 132506789404841) (lf 113259898847256)))) (node (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 106113677893777) (lf 1745097) (lf 1080994217999302828)) (node (node (lf 96217938927759) (lf 11677679662) (lf 96217938927759) (lf 96217938927759)) (lf 12416524425) (lf 7583948817) (lf 1024059)) (node (node (lf 100615582834835) (lf 16241942642) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833297) (lf 53332287332377) (lf 3522863)) (node (node (lf 86322065875085) (lf 136355683172466) (lf 86322065875085) (lf 86322065875085)) (lf 66524816023577) (lf 123710025179297) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 105563719991326) (lf 84122371432583) (lf 84122371432583)) (lf 1400995) (lf 118211393151111) (lf 132507124990128)) (node (node (lf 97316510998665) (lf 126456051843126) (lf 97316510998665) (lf 97316510998665)) (lf 4094009387) (lf 1744981) (lf 16980476124)) (node (node (lf 7895918115861830975622) (lf 123159664394326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 133603213615283) (lf 136904298930377) (lf 3440961)) (node (lf 88521357615255) (lf 136902151184537) (lf 2007269) (lf 9663963152))) (node (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (lf 30239724216359) (lf 13490512009) (lf 133605831098546)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 97318524510351) (lf 14832803989) (lf 3383707)) (node (node (lf 119309428007049) (lf 16643981402) (lf 119309428007049) (lf 119309428007049)) (lf 12416622771) (lf 68725987057755) (lf 3440975)) (node (lf 18144022470673) (lf 102816283967642) (lf 1071984270166999206) (lf 131951059927056))) (node (node (node (lf 25840603766799) (lf 15436374118) (lf 25840603766799) (lf 25840603766799)) (lf 8486322024707362447522) (lf 1695823) (lf 1693419988130267224)) (node (node (lf 99516339658901) (lf 13825065027) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 118211661586583) (lf 3490079)) (node (node (lf 85232590957988797898440714) (lf 16643981413) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101717107859607) (lf 139103053652125) (lf 3162467)) (node (lf 53328528744465) (lf 12953452704) (lf 136905372803273) (lf 15369175064))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26963ea83011141 0x269e1808307112d 0x269c3e182ff0f91 0x26a603f82d6934f) (w 0x1bda3c3c7b70f0d 0x26b639e89ab8f6e 0x1ea438c49af836e 0x26ce3db873c9363)) (q (w 0x266c4b485251009 0x26de051848e936b 0x1d0a3a2c6dd0e89 0x26e637f83f70db6) (w 0x1e9a4ddc16d07b5 0x26fe39f89bd8f52 0x270e1fb89c18d02 0x1e5e3d387a90f2d))) (q (q (w 0x1c5a29ac5350851 0x26ac3d249c58f6e 0x1e9c3d48776938f 0x27262f4867e8f4f) (w 0x6ec4e5c9ab0ee9 0x273e3db87a4939b 0x1e924e8c7b70ee9 0x129c3ed49d38f0e)) (q (w 0x129c3de49d59312 0x1dcc38549d790a6 0x276620a82470e9e 0xe123c5c6d90f15) (w 0x1c5a4edc3890526 0x273c39449b39366 0x277621e8488939f 0x1f724efc2970c19)))) (q (q (q (w 0x18c24749e1894e 0x279636e870093c7 0xb52372c77b0dc9 0xa9c1ee49e784ca) (w 0x6e416b816d13d3 0x1bde36f86f70e2e 0x256a38bc4a70fc5 0x5b41ee49eb894e)) (q (w 0x27be17f83f693db 0x27c64ad8561105d 0x27ce38d879b0df9 0x27d61f983e11045) (w 0x234a4fbc12b0a11 0x6e24fcc6a70d52 0x7ac3ea49fb82fa 0xd1c00b49fd83de))) (q (q (w 0x1ebc39049ff8482 0x280609c81d88e43 0x19ea501c39506e5 0x10e41404a0586ce) (w 0x27cc0dc4a078066 0x6e2505c2db1413 0x1c6c36c86fd1376 0x7a408581ba941b)) (q (w 0xd261af8348941f 0x1a5a508c2c70d75 0x199c32d4a138a6e 0xfd44d681ba942b) (w 0x28661da825a942f 0x75a50dc5410b4d 0x21bc00b4a1d824e 0x1dec3bc4a1f920a))))) (q (q (q (q (w 0x1d82510c7430ef3 0xc8c20047618f36 0x1b5e36b872a8f37 0x2386469869d11c1) (w 0x21ce4848873002d 0x288e46981870312 0x21964728865002d 0x21de43b890d002d)) (q (w 0x21864668861002d 0x23362bb85730851 0x289635f82cb07fd 0x14d250cc3bb1431) (w 0x1b6438d45358a56 0x289e3a082d90e37 0x16f4514c5bf0d75 0x21ee43d80169457))) (q (q (w 0x1a0a516c7b70e51 0x28b439e4a2f937e 0x1cba519c3771463 0x1bfc1bb8a358db6) (w 0x16f42df86b8946f 0x1da63d487689473 0x28f62758a3b8df6 0x1e9451fc7b70ecd)) (q (w 0x290e36b86fa9483 0x291637f8a3506f1 0x5a523c0e9028d 0x1c7a42fc8b110be) (w 0x1da43af46dd8dba 0x1d7e18483fe8e3f 0x23a445a83951299 0x22d428a88c69493)))) (q (q (q (w 0x1ed43d94a4b9172 0x1b6e36d86fe8f67 0x25b237fc29704b5 0x293645c88ed072a) (w 0x91c39987b10e09 0x63405381d48e67 0x294651e81b4949f 0x1c2419b86cf0e45)) (q (w 0x250c437825a8d9f 0x294e3a4841490df 0x295611f824107b1 0x286652a8a2b1431) (w 0x224e4c2889304b5 0x26161da83bb1432 0x1b5612386d50e19 0x5c386c06305e9))) (q (q (w 0xf741ec80ef06f6 0x1d9c2754a558562 0x296608e81d294af 0x199c34a4a5b8316) (w 0x297e2c286c494bb 0x29861fd82c307b1 0x1a5c2df866b0dfd 0x196237fc23d0d2a)) (q (w 0x29962dc8a638b7e 0x299e1ed806907b1 0x21da534ca2107e9 0xe22535c8a1056e) (w 0x21ca536c23d0482 0x142a537c18d0316 0x762538c409081a 0xfea539c0b10b1e)))))) (q (q (q (q (q (w 0x199c32c4a75862e 0x29e62c386c494ef 0x26723aec7b70eb9 0x124253dc98f0be6) (w 0x199c3484a7d887a 0x2a063b086fc94ff 0x178a541c6150c7d 0x1caa542c26d0bee)) (q (w 0xc741ff472b9362 0x2a1e11483fc9363 0x10242244a898756 0x2a2e51e81ba8893) (w 0x27e446c86ab12b1 0x9dc31585e2951b 0x102420785e4951f 0x2a4e2f485c89523))) (q (q (w 0xe8254ac9b90375 0x1c341ee47338e66 0x5a386c6c3056e 0x5a42dc85b1132) (w 0x41244cca7114da 0x29b607184df0342 0x21ae480886b002d 0x254254bc3610209)) (q (w 0x195a54cc82502ea 0xbc254dc5b90b7e 0x27cc0dd4a9d856e 0x8f41404a9f85b2) (w 0x2a8614b86408503 0x1a4a551c33907b1 0xe12552c5bb0b7e 0x1902553c11f0682)))) (q (q (q (w 0x1b643cc4aa988c2 0x25bc2b289509557 0x11042484565904a 0x2abe2f38640955b) (w 0xf1e1e58251078d 0xf2e12782550791 0x1a02558c2fd07ed 0x10fc2484ab3955e)) (q (w 0x49c10281d2956b 0x93c12a83c4956f 0x2aee25387d29573 0x9944ab4abd92b6) (w 0xcc41ec4abf916e 0x129c4a44ac1854e 0x18862de86209587 0xf6a562c0310921))) (q (q (w 0x1cac16d4ac786be 0x2b2e3d786c69593 0x2b3612380030e06 0x1f4a154c2a9055a) (w 0x1a0a156ca6f0132 0xbdc31f4acf8a4a 0x2b4e26d810495a3 0xfd256ac4630099)) (q (w 0xa56bc2d71366 0xdd2363c6c90d8e 0x1242364c6df0e52 0x273c34346df8066) (w 0x1b7c17a4ad986ee 0xe4c1ca88088dbf 0x9fe11e827e95b7 0xb6a56ec32307f5))))) (q (q (q (q (w 0xe643414adf84ca 0x2b3e1cc8ace95c3 0x75a571c2650b95 0x28c45014ae5815a) (w 0xe541fb4ae787ee 0x2bae253893495d3 0x1d02576c5e90d0d 0x13742c046d98db2)) (q (w 0x1b6636c879895df 0x20123ccc6610d79 0x129c4294af1894e 0x2b0e56187d095e7) (w 0x2bd647283951245 0xdd257bc4d90ced 0x2bee1f98af99462 0xbc257ec5590f31))) (q (q (w 0xea41fd4aff8522 0x2c0e2fa863a9603 0x1afa582c26506e5 0x1ebc3b14b0789ba) (w 0x2c2608787fc8ec7 0x1f7a585c64111ed 0xbfc586c8a705fa 0x269c5864b0f859e)) (q (w 0x2c461cc88fa961b 0x27723c4c7a90f11 0xcc28549dd8c52 0x135c2144b13805e) (w 0xac019848a962b 0x23dc24f87c8962f 0x18fc14e860a9633 0x14b42144b1b8c76)))) (q (q (q (w 0x18943624b1d8a4e 0x2c8639582d4963f 0xf32591c53f0851 0x146c3414b25849e) (w 0x2ca619883de964f 0x1822595c35f0785 0x2cb634886950542 0x1222597c29d0d2d)) (q (w 0xa4c1404b318c4a 0xe2459ac3851667 0x1fd43f58016966f 0x95419683fe8fd7) (w 0x2b2c3a44b3984a2 0x16ba565c4150006 0x92400b4b3b8c56 0xb9617283fe8493))) (q (q (w 0xffc1fe82990791 0x2cfe04981d4967b 0x256a5a0c5ab0cb1 0xe225a1c7d3093e) (w 0xd0c1ef4b458686 0x2d261d483fc968f 0x169a5a5c49f1291 0x2c841bc4b4d88c2)) (q (w 0x24c10a81d49643 0x16be2dc85ae969f 0x12612980490851 0x27da534ca690b31) (w 0x137432b49f78a6a 0x16241088a5a96a3 0x2d5628b859896a7 0x2d5e30285330d21))))))) (q (q (q (q (q (q (w 0x2d6634882a10d29 0x225644a807f0f89 0x1924367c6cf048d 0x1aac4ad4b5b86ae) (w 0x2d7e353895a96bb 0x13a25b0c47b018d 0x16625b1c1b71476 0x2d9e0db8b659396)) (q (w 0x197a5b4c10d036d 0x290c0dd4b6b8686 0xfac1f94b6d86ea 0xd8c329867696df) (w 0x2dce51783f296e3 0x1b0c5bac5f30c81 0x2de60be81b696ef 0x10a25bdc21b07f9))) (q (q (w 0x2aba29dc5410a76 0xe7c1fb868705ee 0x2c8e29c8b2296fb 0x6da5bfc36307b1) (w 0x77c3f34b8182e6 0x10f42854b838f72 0x2bfc17a4b858b16 0x278a5c3c62d15ff)) (q (w 0x8340eb49e380d6 0x2e2e1a186589713 0x7425c6c49b1141 0x1daa5c7c093041a) (w 0x13ac51ac375146a 0x2e4e19883749723 0x13a25caca4306e9 0x1c043b381b70aa6)))) (q (q (q (w 0x1df43ba87470f6e 0x6ea3b3c1190e03 0x6da5cbc4e91476 0x100251ec119147a) (w 0x1b0c2464b998642 0x2e6e1a183d8891b 0xe1a3dbc7b714ad 0x166252bc26f075e)) (q (w 0x1d4420a47678ece 0x16644e887288ea3 0x1dae3bd876a8e53 0x2dba4e8c2270b4d) (w 0x1cc25cec77d0e8a 0xc428247318e8e 0x840b14b9f8a06 0xde2010c12303ae))) (q (q (w 0x111c2814ba18e62 0xbc1404ba3973e 0x6da5d2c383070a 0x11e42d14ba78232) (w 0x1dfc3d787489753 0x1dcc3cf4749882a 0x2eae20a86650e9e 0x13a22e2c5e90b89)) (q (w 0x2ebe3bb8bad8ed2 0x1a5a5d8c3a90705 0x2ece2fd85df0526 0x17923a6c74d0829) (w 0xf6a4efc5dd13be 0x1ae25dac0f101e6 0xa5c3044bb78cce 0x226c5c688a69773))))) (q (q (q (q (w 0x2eee33386ba971b 0x140c285812d0a99 0x1d3e3a78414977b 0x195c32f83630cf5) (w 0x2f0608c8374977f 0x1662271c10109c5 0x135c2d34b9d973a 0x6141ed4bc38b4a)) (q (w 0x2f1e15083fa978b 0x18ea5e4c43d0a05 0x18c0eb4bcb8be6 0x6e25e6c6c303a6) (w 0xe4c1fb4bcf8102 0xe14017838297a3 0x2f561d6869497a7 0x16ba54bc0e5152d))) (q (q (w 0x9041a645af8486 0x9f611e827c869b 0x19da25dc40d0975 0x16fc33c46778b7e) (w 0x16c612185b08cf3 0xd2a222c4090889 0x103425e434b8482 0xae611f82b8897b)) (q (w 0x111a141c23d0505 0x16fc33a44478812 0x28162df8a048ceb 0x11b233dc5bf0cf5) (w 0x16f430f446d8816 0x181e2dd86068c3f 0x1832304c5bb0c11 0x16f430e460d8b76)))) (q (q (q (w 0x182e2dd860a8c3b 0x27721a4c2410691 0xfbc58649dd8b16 0x2bde2df8af6961b) (w 0x2dc259dc2431675 0x8f45034b718b7e 0x17be2da85ee940f 0x10ca332c5b70cc9)) (q (w 0x8dc15744338806 0x17c62da85f0855f 0xcda331c5b70cc5 0x101425943378472) (w 0x99e11a82668967 0x16b2218c4030861 0x16245a745ad8476 0x295e0948a56969f))) (q (q (w 0x2d6a5ebc5870b4d 0x8dc1544b5b8b6e 0x29561258a548553 0xa368c6d10005) (w 0x1b2c00146d38da6 0xe36680028d97 0x91a366c703048d 0x1c1c12347038e0a)) (q (w 0x1c1e38482468e0b 0x1052123c70b048d 0x1ed437a44158e96 0x1bae3d486ea8deb) (w 0x1bba376c77b0dd9 0x1ebc3bf46ef8e8e 0x1c2e3d787528e13 0x1c0a365c7b10d95)))))) (q (q (q (q (q (w 0x1ec420a47038f62 0x1d1e3d18756882b 0x1c12001c7a30005 0x1e8c3a647058f46) (w 0x1d363ca87808e97 0x1d62383c7950e0d 0x1dcc36847538ee6 0x1d3e3b9874e8da3)) (q (w 0x1c52379c73b0de5 0x1cec39347158e76 0x1b4e39d86d28e4f 0x5a11ec23d002d) (w 0x90c00b424d849a 0x8fe11f80168487 0x5a120c241002d 0x21e400b424b8496))) (q (q (w 0x1d5e41b80168e77 0x5a3acc87f002d 0x221c00b47739116 0x1dfe40880168ef7) (w 0x5a3c0c88f002d 0x1f0400b47959106 0x26004825a802f 0x96a007c00f04b5)) (q (w 0x219c12d40138026 0x16cc20385ac84b7 0x16b6488887a880f 0x16c22d9c40f0b5d) (w 0x16e459d45b18b72 0x1ea626a8b708f47 0x1cea121c40f0485 0x244412d473b921e)))) (q (q (q (w 0x1d5e420875684b7 0x1dca3acc9130eb1 0x246c3bd4773923e 0x1dfe40e877e8ef7) (w 0x1e523c0c9230f01 0x1f3400b4795922e 0x1ebe11c8b5a802f 0x1ec628c85110e9d)) (q (w 0x1ed645286a7113d 0x1f0600780090481 0x18fa3e6c3e107e5 0xa40a1481188f2) (w 0x219e03482b8906f 0x21e600380ed166d 0xf6a43dc18f07b5 0x1b44392487f81e2))) (q (q (w 0x1c7e38f84829107 0x2c6a443c175174d 0x134c5a8488b8c2a 0x196426a865e911f) (w 0x120c54081b89223 0x1224033846c923f 0x18a436240678922 0x2a062eb86c48913)) (q (w 0x18ec32082cb0c41 0x45c08986d29637 0xfa436a4b3b8376 0x2d6e07684ba96a3) (w 0x16925b8c0f30975 0xae25ecc5790442 0x26fc3434bdb80ca 0xbdc2f389bf87ee))))) (q (q (q (q (w 0x1b125eec63f0c76 0x2442d4bdf8c46 0xf325f0c00f0026 0x2f8e5a2838504e2) (w 0xe125a0c3311681 0x2eb25f2c345025e 0xf6a5d6c6fb0a36 0x4345b14be78686)) (q (w 0x2fae25c850a97d3 0x2eb251dca3b0369 0x43c2744bad821a 0x2fbe015823c97db) (w 0x146c08681e5172d 0x2fc63cc8682972f 0x2fd651f8bf38f4a 0x17be381878f0bdd))) (q (q (w 0x29423c7c09903ad 0x1af2528c42f0102 0xea41964bf78ce2 0x21e6079887897f3) (w 0x142a5fdc33107b5 0x228c5f04bfd805a 0x163409385049147 0x15f42bf842897c3)) (q (w 0x138a600c6bf17ff 0xfca271c66d096a 0x17d42ee4c038402 0xf6a602c4390c46) (w 0xc9c1ff4c0786c6 0x302e21c85dc9813 0xe12606c3270c81 0x12d432b4c0f8676)))) (q (q (q (w 0x19bc32c4c118cda 0x13ac06c84b29827 0x1dc42b840d989ce 0xc9c20045718e96) (w 0x1dc621c85028e97 0x28861f98a210b31 0x30562f2845d0bbd 0x166260bc48109d5)) (q (w 0x194435d4baf975e 0x306e22185089833 0x3076337833f0cb1 0xe1260fc18907b9) (w 0xa1c36a4c2181de 0x309621784e69847 0x412613c3430705 0x3860b4816b01c2))) (q (q (w 0x306a614c6d50f41 0x10ec2844c2b826e 0x30be1d683fa985b 0x177c2ee803304f9) (w 0xe1c1af834c9863 0x4d413d8c338712 0x12c408984ec986b 0x30de2ff84288227)) (q (w 0x30e629985290851 0x306a605c5f91815 0x14f42144c3b8276 0xefc2004c3d8a8a) (w 0x31061df8696987f 0xd2a621c6730d79 0xf64622c3dd01de 0x31261a08388988f)))))))) (q (q (q (q (q (q (q (w 0xe1c26a85d50a0d 0xecc09686970d2a 0x313619c83da9897 0x1772627c2c30651) (w 0x12b46124c5189ea 0x31561a189ba98a7 0x6da62bc6130d75 0xcfc32d4c598216)) (q (w 0x1d242034c5b8cd6 0x317603a80c28e93 0x196262fc6170d75 0x2e925b8c65716e2) (w 0xb2c0634c618686 0x31961af83d898c7 0x1772633c29d0c11 0x752634c629087a))) (q (q (w 0xc7c31f4c6b8142 0x2fb628b8bec98db 0x2cea5fbcbf70851 0x166259dc1b902e2) (w 0x10543aa4c6f8f4e 0x31ce20f858098e3 0x17b62f682610b8d 0xff263ac1190375)) (q (w 0x11d458a4c77875a 0x31ee2f385e298f3 0x141263ec38b06e5 0x18ea63fc4b90266) (w 0x18942f989dd08ee 0x320e25c85049903 0x321620e84230a8d 0x321e20e843500cd)))) (q (q (q (w 0xf7a644c20907fd 0x134425e4c8b868e 0x3c40748b84991b 0x324630a86be991f) (w 0x324e2fd83c10d2d 0x187a64ac2bf0da9 0x18cc1fb4c978846 0x18ce4de873d0d0e)) (q (w 0x13a264cc9c7159d 0x1cc463e44ad895a 0x326e4ff83da98fb 0x19a64ec12f03a5) (w 0x1a5264fc41d08b6 0x14fc4664ca18ce6 0x2db2651c5a70b4a 0x19bc35e4ca58216))) (q (q (w 0x327e3128c9e994f 0x19e2654c2cb0d75 0x1832655c69309b2 0x8f2656c461053a) (w 0x16ba657c02f01da 0x14222d7c2f304f2 0x129c45c4cb1887e 0x32d634e88b69967)) (q (w 0x1f1265bc6a71181 0x127c4614cb9894e 0x32f629885089977 0x2e7265fc49f0f89) (w 0x32cc4614b9d8ade 0x330e24e87c49983 0x8fa1cfc39f118d 0x26cc16b4cc580d2))))) (q (q (q (q (w 0x331e28e89d89367 0x332617c82fb0d99 0x332e0bc817b0da1 0x15d62bc85750851) (w 0x333617c82fb048d 0x22f4009800f10bd 0x134432b4ccf8012 0x26c1794cd189b2)) (q (w 0x335618682f099a7 0xbd266bc4d10975 0x1b1266ccb870506 0x4345454cdb8b16) (w 0x337613685de9517 0x16240c2820b03a9 0x3386058849099bf 0x314a268c4d116b5))) (q (q (w 0xf6238fc42f0e3e 0x30a43324c53867e 0x22f645e8cce9853 0x333e19083bb0801) (w 0xffa671c3b507f9 0xd1c1ed4ce58636 0x22dc34e88c899cf 0xbfc2f489be99d3)) (q (w 0x1a1c4e985c8937f 0x6b407181b093a7 0x33b616586be99d7 0x84c3e282171965) (w 0x33be13682ee9967 0x33c61ee80ef07b1 0x6e265fccbf1185 0x1a7c3324cf382ea)))) (q (q (q (w 0xd5c392879f066e 0x33d631684908e4b 0xb6267bc1f91019 0x2bcc4244cf984ba) (w 0x18b44f14cfb8f7a 0x140c657850899fb 0x3ac014824099ff 0x340e186863e9a03)) (q (w 0xfda682c6dd05ad 0x32342844a339466 0x341e0758240991b 0x1414684c45b088d) (w 0x26f43404d0b8a16 0x343e24f87d49a1b 0xbd2688c2bf1599 0x2ad2689c23f047a))) (q (q (w 0x28ca55ac62d0162 0xa5c13e4a338726 0xfd268ac5dd0bca 0x2ab268bc3e103ee) (w 0x4c40e94aad8c52 0x346e21e85e49a33 0x944149834d0709 0x160268ecc330502)) (q (w 0x1af435d8d1f88f2 0xde41538b289a43 0x348e4e28a2d05aa 0x25c2692caa51301) (w 0x25c62dc85bb18d2 0xfea5e8c2ff17a1 0x11742844c69863a 0x28b41b94d2788c2)))))) (q (q (q (q (q (w 0xb46844d298e7a 0x30ca684c50b0a0a 0x1dea68ecd1d0056 0x287a695c017094e) (w 0x50a696c135025e 0x2722697c005001a 0x9944b24d318cc2 0x47409188729a67)) (q (w 0x34de30d86be9a6b 0x2e2a69cc45b0891 0x17fc31d4d3b8cce 0x34fe24f87c69a7b) (w 0x126c4734d41919e 0x2443de4d4391da 0x1fc3e74d458106 0x25426a2cd451086))) (q (q (w 0x24a26a3c96f0d3a 0x256a6a4c93b0d3a 0x23da6a5c99d0d3a 0x1a744754d4d8936) (w 0x34ce69988b89a9f 0x13a26a8c2ff1529 0x350c47b4d538232 0x20fc0f687c89a87)) (q (w 0x2c143da4d5591da 0x355e24d8d4a960b 0x35226acc69d1275 0x353c47e4d5b9aae) (w 0x357608c8b6c9a9f 0x357e42c869d108d 0x3586429849b1085 0x358e4a4849b124d)))) (q (q (q (w 0x35964738091107d 0x25f400780090ee5 0xc3c18480089acf 0xc3c18487c09ad3) (w 0x3c00488609ad7 0x2ac0eb486191ae 0x18ac1414d6d8246 0xbba6b7c2f105da)) (q (w 0x3c004823f047a 0x126c3bd4d7184b6 0x18c5f74d7390d6 0x1f1a5f7c2f105de) (w 0x4c4304d75893a 0x16fc2138b7090c3 0x2b962c78ae49aef 0x2fba6bcc18d07b9))) (q (q (w 0x4c6b84d7b99e2 0x35ee6bd83dc9ae3 0x21346b88d7d8562 0x134c25e4d7f9082) (w 0x2400787569b03 0x360e4268013109a 0x21926c2c49f0f79 0x129c4764d878026)) (q (w 0x240078d869b13 0x4a41c44d8791e2 0x189c6814d8b84ea 0x19644888a049a07) (w 0x363e05588649b1b 0x363a6c8c62705dd 0x2ac11f4d8f814a 0x364431382f30566))))) (q (q (q (q (w 0x127447342b3861a 0x75a6c8c7c911da 0x31bc3414d9382ba 0x62c0c6886498df) (w 0x365e24e87c89b2b 0xa4c1af837b0789 0x366e22080349b33 0x239a6c4cd890f91)) (q (w 0x199c1a54d9d9b2e 0xa6414982ee9b3f 0x368e106878e9b43 0x196c6d2c4d30975) (w 0x36a62c686bd1b4f 0x187a583cb070ced 0x1aec15c84790c4e 0xae26d5ca110d7a))) (q (q (w 0x1afc163861f0c4e 0x36b66d5842309ba 0x340a6d7c0ef0711 0xac41ee4d038c2e) (w 0x19d658386749b63 0x20d2575c49d15d5 0x21aa583c55f0ac2 0x21da6d9c017093a)) (q (w 0x36d646a818d0316 0x36de2c4821103ad 0x36e646d84a70f8d 0xcc0158d9319fd) (w 0x62c1eb823f0712 0x4942c68a7100d2 0x36ee3d186589b27 0x1fea6dec49b12b5)))) (q (q (q (w 0x182a6dfc95f0a4a 0x350446d4dc19a4e 0x370e31286409a83 0x34626e2c62b1a15) (w 0x5a68cc58d0316 0x371e055809f014a 0x323658980331919 0x7626e4c49b0fbd)) (q (w 0x12744864dcb8156 0x9d613a83889b9b 0x373e1db83bd0011 0x163404980991131) (w 0x1a2c3214dd18272 0x341c05a81d89ba7 0x375e24e87dc9bab 0x25826ecc49d0fa5))) (q (q (w 0x15be58388230ade 0xf72583c2c70d7d 0x6340ea8ddb80ca 0x377e31185b29bbb) (w 0x37740ea8d0107b5 0x5a456981609a03 0x3786091804115a7 0x187a6f1c4a70f71)) (q (w 0x379635e86bb08f2 0x4740e84de786ce 0x11ec03c4de98316 0x25a26f5c1a70356) (w 0x37b64958d0f9a1e 0x37265758dc90f9d 0x107c2c14ded9bda 0x15bc2b24583883a))))))) (q (q (q (q (q (q (w 0x37be2c185a48acb 0x196a6f8c3bd0801 0xff26f9cce701e2 0x2e7c09e4df59bce) (w 0x9ac6694df78a0a 0xa401782f29bf3 0x1a542308bb89bf7 0x1a41ed4bb98d26)) (q (w 0xbba6fec36316fe 0x37fe36182c70596 0x213442088cd1abd 0x380e2f486349c03) (w 0x169a702c04702c5 0x1a8c4234e078456 0x161465e4e0990aa 0x2c0e3118b02997b))) (q (q (w 0x18fc32186230c15 0x382e33986ba8c17 0x211c706c6a710a1 0x384635088549c1f) (w 0x1902709c49d0f79 0x1aac4234e158c02 0x11843064e17907a 0x20f2347c68f0542)) (q (w 0x10743064e198d56 0x26de2c389b69c37 0x215a245c48d0915 0x123628685150d2e) (w 0x31c10f806100f5 0x387620e845f0196 0xe0a70fc2290b4d 0x146c3f84e21875a)))) (q (q (q (w 0x146c3f748df91be 0x16242d34e23918e 0x1fac28d87809c4b 0x38a61d686969c4f) (w 0x38ae28a851b0ff9 0x38ac404851712d9 0x24fc29287f89c57 0x38be1d484009c5b)) (q (w 0x36be0978daf1939 0x38ae7158e2d1299 0x38b63fb8517124d 0x31a718c899143d) (w 0x126c4024e3388ca 0x38de18483fa9c6b 0x214a71cc06505dd 0x8447124e3b8936))) (q (q (w 0x38e671c82f29c4b 0x360a71ec53b0b4d 0xbca71fc323063a 0x38c2720c29d052e) (w 0x4e4500818d0316 0x163c3168ce09c87 0x1074236848e99c3 0x31660ee8c589c8b)) (q (w 0x373c00780130f29 0x373e1de83b712ea 0x2a72723c6a31325 0xcf41ed4a9d814a) (w 0xf7415b8d069c93 0x18ac3624e4b87b6 0x393e1df83fc9c9b 0x27f43de82031091))))) (q (q (q (q (w 0x39462bc8e3c93fb 0x1692729c0ff02d5 0x103c2d84e55842a 0x1e8e20787a28b63) (w 0x1342657c40d195d 0x3c46c044d189e6 0x2f2e3118bca89e7 0x2802696c1391a59)) (q (w 0x27f46aa4a018b1a 0x338e10d8ce293fb 0x31e2667c225199d 0x18b44db440b8816) (w 0x31e610d8e4e936f 0x2a125e4c58b1791 0x4c3e04a858c46 0x192632487248f83))) (q (q (w 0x368a392c62b19dd 0x18a468d4cef8246 0x9d609d82749a37 0x2ad2271c52b09c5) (w 0x1b0c6e2452b8b16 0x27de00589f6956b 0x30d25dfca9b177d 0x18b466c4c35800e)) (q (w 0x321e2c58c8699b3 0x37d253ec58b14f9 0x2a945dc4d5584aa 0x36061288de09773) (w 0x16ba625c5291895 0x189c36245af8f46 0x50400381449b47 0x51612d87c08283)))) (q (q (q (w 0x2ad2271c57d09c5 0xd1c6f9457d8c5a 0x29f63148a7c8f83 0x390a55ac0071b01) (w 0x2c2d74d818b1a 0x3716163861e8b5f 0x11b26f0c3cb07f5 0x235c4304df380d6)) (q (w 0x244433d865890c3 0x235e0148bfc8cf7 0x3407e81811bd5 0x2ff61d183fa81fb) (w 0x37ae49d849d0fc9 0x37d63dd849d103d 0x228a721cbfd1ae1 0x18f2727c3a90746))) (q (q (w 0x263a72bc5bb0b7a 0xe224c7c93b085e 0x361272cc12f068a 0x206272dc8490456) (w 0x30543064e5d83ea 0x127c3f14c158bbe 0x127449c4e5f9272 0x1f6c25389649cc3)) (q (w 0x396e24d8e5a9cc7 0x30860978c211939 0x210a64ec88f16e1 0x8241fe4e5b9cb6) (w 0x2bc05487569ccb 0x18b40578ac49ccf 0x344e0098d12958b 0xc3c12d8d69001e)))))) (q (q (q (q (q (w 0x4c3c04d698612 0x39a64c08009001e 0x287c696858d14e1 0x12b449f4d2d8016) (w 0x18fa735c96b12a2 0x13542824e6d8c2e 0x39c6074818e9cdf 0x30ba739c47d00f5)) (q (w 0x3a41ed4e75863a 0x219e43383da9cef 0x2c0273cc2551546 0x4b41c24e7b8646) (w 0x2ed415a818e9cfb 0x363273fc3db07b2 0x39fc32d4d8d8686 0x185c35f4e7f8686))) (q (q (w 0x19ec13885b29d03 0x3a161a18c271d07 0x317a743c6030c81 0xf62744c6170cea) (w 0x179c3214e8b858e 0x3a3e2c385a49d1b 0x3a466308291184d 0xf6216fc2df1ad1)) (q (w 0x90a749c2ed06f6 0x16e4004800f0026 0x3a5e19c81449d2b 0x3c74cc0130479) (w 0xb741fd4e9b84b6 0x1c1c39b4e9d9546 0x3a7e18783fa8e6f 0x1ac0c74ea1877a)))) (q (q (q (w 0x22d2751ccf107ba 0x17a43404ea59c46 0x3aa63168a789d4f 0x1b7a755c5db0915) (w 0x5bc3694ead815e 0xc641784eaf82e2 0x3a5a759c6271d63 0x272275ac31b0642)) (q (w 0xbc1c24eb78f4e 0xe1275cc343184e 0x3aee017826f1d2e 0x1aea75ec2551bcd) (w 0x13cc35e4ebf8cea 0x116c58a47a98f52 0x29c6282850b14e2 0x12b224ac4950ea1))) (q (q (w 0x325c33b4ec18a36 0x178a64bcde51d7e 0x3b0e2d987a30886 0xe1a762c19d031d) (w 0x122a763c02b0052 0xce433c4437886e 0x3a41c24ec98686 0x3b361658ebe9d97)) (q (w 0xc043de4ecf992e 0x3b4e09983849da3 0x38a276ac2770705 0x1902655c6011956) (w 0x3b661918ed78bee 0x100276dc42f1085 0x2b6276ec3bb0452 0x2b661cc851b021e))))) (q (q (q (q (w 0xae253cc62914f1 0x1a5276fc2c70c56 0x82c2d34ee18786 0x3c00987ea8417) (w 0x1ffe3ff80090ffe 0x4c00780090f29 0x9a41c34ee392ea 0xac46784ee5875e)) (q (w 0x4c004823e9dcf 0xea474a867a9dd3 0x162c4944eeb875a 0x3c004886a9ddb) (w 0x22ca497c92f0026 0x1a4a777c93104ca 0x208a778c6bb0c72 0x6e44fd8ef382e6))) (q (q (w 0x21843548ee29deb 0x3bc677883fa9def 0x3b8a618c5f31861 0x3be60098d670d42) (w 0x3bc42df86670ce6 0x3bc61fd831d15ba 0x3bee2dd85bd0c75 0x254277ec6670d25)) (q (w 0x3bca77fc92b08d6 0xf644304ef382fa 0x24771823f0d52 0x96c00781450026) (w 0xef41db85bd0c2e 0x1a846e74f019de2 0x3a541208a771ace 0x3bc41db83bd04b6)))) (q (q (q (w 0x373c51480089b9f 0x3c0477883bd076e 0x373c514800e9b9f 0x3bc41db83bd1e02) (w 0x373c51480129b9f 0x3bc41de83b71e02 0x1a9435088d89453 0x46408587f89b9f)) (q (w 0x3bc46e986ba9e07 0x28a67808a29063a 0x1dfc43b856110e5 0x374e00780130012) (w 0x3c009800910ed 0x6ac02f80789e03 0x5f440640798362 0x5d440b417782ee))) (q (q (w 0x1fbc08688b48357 0x42c4004f039e06 0x7a43ea4f0584ca 0x3c00b4f0783ca) (w 0x258e4b18f009e13 0x2a7a6b3c0131acd 0x9944c64f0184ca 0x4641bb4f0b918e)) (q (w 0xb5402b8d109e1b 0x84c1ff4d1185b2 0x171c3308b409e1f 0x1b5c3c486811406) (w 0x26b45d34b41937a 0xa40e94f1187ea 0xe4c0f383f29e27 0x484095823e9e2b))))))))) (q (q (q (q (q (q (q (q (w 0x37f473b823c9e2f 0xd9c1c18385005e 0x24454f4f1986c6 0x3c7635589509e37) (w 0x2a526a8c1e11aa1 0x1e8278fc2fd00fe 0x16ec34847278e4e 0x269c47b4f218b7e)) (q (w 0xa6419549a7961e 0x15e4482853a9e47 0x3c9629889431042 0x324062829b0655) (w 0x3c9e18a83fe8657 0xdec1774f298456 0x106c5df4f2b87b2 0x2e6a796c40f081a))) (q (q (w 0xf044974f2f856a 0xd0c32d4f318772 0xe4c57c8bd09e67 0x2f46075850495f3) (w 0x3ac279ac7a30571 0x84450d4eb1813e 0x2c9612a8b249e6f 0x276279cc6ab1279)) (q (w 0x9dc6ff49d9850a 0xb3416580c89e77 0x3cfe13582f29e7b 0x3d06055812303a1) (w 0x1d3a7a1c07f1089 0xf945a84f458ace 0x1d26250874896a3 0x3d1e0ea8183143d)))) (q (q (q (w 0x614680cd0103a5 0x3d2e351893c9e93 0xaba7a6cf491089 0x159c3a8405780ae) (w 0x15c16c45678ad6 0x15ac7a2405785aa 0x3d1604f8cde8ad7 0x29627a7c187143d)) (q (w 0x60c59f4a598302 0x6141048d008307 0x3d4e2f986929ea3 0x20847aacbd91c79) (w 0x7ac0f0893f0fa2 0x24144a181db03de 0x7427abc1e70ff2 0x12ea7acc11d0302))) (q (q (w 0x24fa488c65f1222 0xa441414f5b893a 0x3d7e10d83fe9ebb 0x21ba7b0c07d05e5) (w 0x3d7c671830f0612 0x3d9604f87d09ec7 0x1b1a7b3c5f50c81 0x3d6c3e84f69822a)) (q (w 0x19027b5c9271eb7 0x3ce44684f6d88ca 0x3dbe29d85a89e73 0x10a27b8c51d0ea1) (w 0x3dd630a8f739d0e 0x3dde2bd821d0b49 0x1af27bcc5ff0c81 0x1adc3484f7b8cce))))) (q (q (q (q (w 0x3df62ff8aa90c7e 0x17c27bfc3b5150d 0x11462e385cb08a2 0x10a27c0c5e71b85) (w 0x3e0e31f8aa908f2 0x370a1b7c36f0375 0x4447b44f85864e 0x1e4c20384509ed3)) (q (w 0x10a2228c6d50f0a 0x21436847858c2a 0x3c0c42246d18116 0x3e0e26b8f828f27) (w 0x30da7c3c9f305ad 0x186631f86410c32 0x41c4e28cf9070d 0x30de1fa8a170e7a))) (q (q (w 0x33e6192831f10dd 0x1aea7c4c0750191 0x134c5ad4f8b86ce 0xcec337865b070a) (w 0x3bf42308c6696b7 0x11845ff4c6794ba 0x3e3652e8efd1ef6 0x19927c7c33b1825)) (q (w 0x132634086870992 0x18d42ac8613176d 0x3bf428685e714d2 0x19cc6f24f9194ba) (w 0x30065818c009f27 0x6ec12e8107070d 0x3e5e11385a49f2b 0x268a79bc5891e6d)))) (q (q (q (w 0x25627ccc9950d36 0x3e7634e8f9b8d36 0x23f4464839507e5 0x3e8617e8a689f3f) (w 0x2572730c5151cc1 0x26827d1c69d0d32 0x26867d189610d46 0x2dca441c883066d)) (q (w 0x940b346af8d5e 0x2ba617e8ae89f47 0x5ec0bc81171599 0xfdc0dc81bb073a) (w 0xfa41f2874513ca 0x157c2cc8fa10efa 0x9741694fa180fe 0x41c1ee8387054e))) (q (q (w 0x27940dc81bb02da 0xadc60f42d38dba 0x3e9e16183dc9f4b 0x10ac2f143298652) (w 0x1f9434e87d29f53 0x3eb65218f0c9f57 0xe22795c2b11e55 0x4c004800f047a)) (q (w 0x16627d7ce9704b6 0x6541f94e619cc2 0x1de439e8ba70b32 0x6563978a2d0db6) (w 0x5fa051c0a30b21 0x198a378c0030de2 0x1e8423986b50d32 0xe3466686d50e9e)))))) (q (q (q (q (q (w 0xb6a239c2f90722 0xf72331c1bb13e6 0x2bc17946b5858e 0x3ec603f8a9e93e7) (w 0x1d924d6c9ad0371 0x374259817f0de6 0x100c20284ec82ff 0xb4417987b4880b)) (q (w 0x12ce17b807d04ba 0x1bce11c80db1105 0x256a441c07f0fa5 0x3e1c63a4fb38c6a) (w 0x1d427dbc2fd1f6b 0x3ee6289850f0946 0x3eee2cc84a50acd 0x3ef608c8b95174d))) (q (q (w 0x10c239bc73707d9 0x153c5b14c7198e2 0x258435389969f7f 0xbf403f8fb49f83) (w 0x3f0e7ce8fc09f6b 0x285a7e2c0a9170d 0x19a454b4fc780fe 0x26427e4c69502ce)) (q (w 0x10bc5714fcb8936 0x38561928e1495c7 0x2eba239c50f08e5 0x316c34a84a90a1a) (w 0xc4479f4baf8cd6 0x3f3e1888df89f9b 0xb6a7e8cb6518e9 0x1a45cd4fd380b2)))) (q (q (q (w 0x3f5e18f86189fab 0x361c03f8db1112d 0xe2c1dc83c11aba 0xee45d74897915a) (w 0x3f6e05782f49fb3 0x1eea7e3c2fd1f8d 0x1a8c42a4fdd82ea 0x220c28a8fd09fbf)) (q (w 0x2d944434fd192be 0x3f864cd882f0a2a 0x22dc2cc89cb19e5 0x272e5258815112a) (w 0x1f8a525c5150b31 0x39842cc8fe38a2a 0x2bae57587dc9cc3 0x3a7f2cfa707f5))) (q (q (w 0x5d45b34dfd9bfa 0x129c28a899a9fcf 0x12cc63a4fe98b32 0x3fb62518aca9fd7) (w 0x3fbe2cc851512bd 0x21627f8c19d07b5 0x15227f9c8550d32 0x1a5434984d708c2)) (q (w 0xac418582f08a93 0x3fde0878af89feb 0x1fa271ace350fed 0x1fba7fcc7ef1aba) (w 0x1fca1cfcadb073e 0x372256dcadb1622 0x43c3f44b118c82 0x202a7fdc4e51e06))))) (q (q (q (q (w 0x1bc2405c7fb0d3a 0x1a746ec40dd81ba 0x3ffe04881ba9ffb 0x3ba612d800f1dd1) (w 0x6746218f7b0695 0x220c7db5001830e 0x1ed442388b70fa6 0x284433389929f6f)) (q (w 0x9945868fb0a007 0x262c30088c50fc2 0xf04649869714ba 0x1a8c3539003028a) (w 0xee434a47e18f6a 0x318c0a2498b8ce6 0x25c02f8b5902b6 0x63c3338a5d1776))) (q (q (w 0x4004515834b0462 0x3f0c4c5858f01de 0x3ec635188c498c7 0x1f84802c119196d) (w 0x3415c47e19316 0x1afc1a582c7200f 0x181424650099ef6 0x39b4579448d8782)) (q (w 0x2ffc24681450586 0x40243f088410f7a 0x28ac1ee82a71f6e 0x262c0ed86c30432) (w 0x1a844ae448d8a1a 0x28443338af392b2 0x2a5c07581669f6f 0x2d6452e86710696)))) (q (q (q (w 0x402e4c580450782 0x400e35186a72005 0xf740a2900d9f6e 0x1a8c47c500f9456) (w 0x1f2444b8a5d2023 0x4004246883f11d6 0xcc42c781db0432 0x318c807448d8a1a)) (q (w 0x163c24682312016 0x12362868fc31316 0x348244bccb7116d 0x1a8c42a900f8cce) (w 0x225c51e88472027 0x14f404b848b0856 0x318c0c782311d46 0x5b41eb80ef2002))) (q (q (w 0x318e7e1858f03b6 0x354c2cc84c30ae1 0x1da43ba84a50946 0x220c63a86fb1356) (w 0x22dc4a989070fa6 0xf7451587e09d47 0x40563338b708fc3 0x2ffc20780150696)) (q (w 0xae280bc58b2012 0x9546218bff0022 0x1f842a2853d202e 0x86451583dd1d46) (w 0x1ab43da81db0322 0x262c80581448fc3 0x401e803834a9d47 0x401c6218d1f1c15))))))) (q (q (q (q (q (q (w 0x3a8c29e900f1c17 0x3ede4aa83dd1f6e 0x401e51590031d45 0x14f480790031c15) (w 0x382e7e183dd200e 0x16ca751cf211d45 0x40665b8900b8bf6 0x406e2b086a31061)) (q (w 0x1f841188e0b1f6d 0x163c2468c631f86 0x181480181448fc3 0x1d14558838b0d2e) (w 0x15645ff85990efa 0xf743da898b2012 0x2ffc62190168c0b 0x1ef430285450a7a))) (q (q (w 0x21340ed821907ba 0x15162c788471082 0xf74803853d2025 0x1f842a28231108e) (w 0x12347e1858f18c6 0x23e42ac8f7a8a8b 0x1da43ba84ad0b32 0x1fc63a86fb1356)) (q (w 0x4640ed82190f92 0x221c2b08b64895b 0x23ac25688190c0b 0x15140ed883f115a) (w 0x3f0c2c787b5091a 0x1f541538fb4891b 0x76c10c900107ba 0x25aa256c8b91f86)))) (q (q (q (w 0x1f8652e85458d46 0x143429e900f1cd5 0x1bec1c587690fc2 0x209454c88871f7a) (w 0x254445c8119095a 0xcc4246884911da 0x163c3da858b03b6 0xb1c15c448d9f86)) (q (w 0xf6453384ad8d7e 0x59a5b2cff10fc3 0x3ba2631c0450782 0x3a40718c63201a) (w 0xf6c1ec8a67031e 0x1434790898b0b1e 0x4c007818e9c17 0x1a8c35389929cd7))) (q (q (w 0x40068018ee89f6b 0x299c1ec900d0571 0x15162a28950a00f 0x12367e1848d200d) (w 0x1afc30986171f65 0x129c31f895a9f67 0x3ecc0ce86b70652 0xca63e986c3049e)) (q (w 0xca474b860113d5 0x220c17e82d30f3a 0x1ed40ed88eb0fa6 0x1a5c2f38695154a) (w 0x1e7635189988653 0xd0c10c8fb50651 0x143470483298766 0x3f0c2a2858f0686))))) (q (q (q (q (w 0x370a4ccc48d0686 0x185c3448e970522 0x15644ad86bf0d7a 0xb4c3be8599094e) (w 0x23ac3e9888305fa 0x55c1c38fb5154a 0xecc3da81db0652 0x1512194c3430432)) (q (w 0x3f0c4cc83290686 0x163c1a18e09091a 0xa5c12d4329891a 0x1afc11f8697058e) (w 0xf6453381571886 0xe141c18bd31fe2 0xecc5538fc30652 0xc7c7364329891a))) (q (q (w 0x3ed41a18af29333 0x3ed457949eb8686 0x1dce35187729f67 0x21ea803c9eb0919) (w 0xca4803900994ce 0x163c24683b3154e 0x2ffc64884288653 0x1a5434b86710bfe)) (q (w 0x324634e894e891b 0x24f2803c6a31295 0x14f4807500d9922 0x1a8c4a5901394ba) (w 0x18d280bc58b127a 0x1a9c4a346d98db2 0x407e2c5901d927a 0x408608d86cb0dd1)))) (q (q (q (w 0x208a194c329203d 0xdd444181950432 0x14541ca81191aba 0x211c4af88b711d6) (w 0x1544394501f83b6 0x14541ca8fbd06ea 0xafc16b47298232 0x1bf4811c7370e36)) (q (w 0x357463a8391071a 0x1f8c17e807f1f8e 0x464394897f111a 0x76c35388c1204b) (w 0xcc435687b5079e 0x129463850278322 0x98c13284ab0946 0x1da41bc84e909d6))) (q (q (w 0x46463a86fb0dae 0x1f24456851500fe 0x409c47788e311f6 0xcc43da847f03b6) (w 0x1a0c57e85988957 0x1d0c4de877915fb 0xe545748c718e7e 0x20ec42b87bd0a2a)) (q (w 0x76c10c84ab107e 0xca4198901f1f86 0x2652255c58f0f6a 0x1ca619886a70e52) (w 0xe741cd83e7048d 0xc940a2439b87ea 0x1ca465b5027863e 0x40a628a86048e53)))))) (q (q (q (q (q (w 0x40ae47d8819115a 0x3e0442947298e52 0xfdc4f7868705ee 0x1df43bb8745137a) (w 0x14541ca85610b32 0x20fc41d8857101a 0x76c80f84ab0e52 0xcc4194858f0f6a)) (q (w 0xb4c1c58ab08957 0x267a394c2fd0e8a 0x4044475499f8d46 0x12ae4f584aaa03f) (w 0x20bc46185611fc1 0x40b63618bdc9fc3 0xfda817cfe110a5 0x1b0c3a289e51fd6))) (q (q (w 0x1a1c2158c7a9fd7 0x3fac3b687ad09d6 0x3c3412e826512ae 0x46428a8395032a) (w 0x257c45b88eb1046 0x26520cac6c3108e 0x1a9c4164c7b8d4e 0x32dc28a86052063)) (q (w 0xbdc7c0902ea067 0x26f41fb89ef0d0e 0x16643be87770e8a 0x20ec40683950ac2) (w 0x163c63d85152066 0x40ac41f47778f6a 0x76c5b281950eee 0x3f0c194858f0f6a)))) (q (q (q (w 0x299c4394f818956 0x3eba815caa717a6 0x5547d7c3af074a 0x40be4aa8e8b2056) (w 0x1cf415389c505a9 0x97417f89ef07b2 0x554816838912b6 0x1454817902b0716)) (q (w 0x1ed40ed895f11d6 0x40ae7c084ab0652 0xe12816cf190d75 0x15847f34faf9f5e) (w 0x40be28a90311fcf 0x40ce7f38a670efd 0x47c8198a670ead 0x3a2c7d781070252))) (q (q (w 0x40ce28a858f0b7a 0x1afc330855918dd 0x1a9c77150358d76 0xe141c59034a06f) (w 0x40be28a902f020e 0x76c63d90331c1a 0x3e048158b650b1e 0xca67e183290956)) (q (w 0x2544255c6a712cd 0x3fb2194c32916cb 0x16640bd851d0a42 0x4444d587790372) (w 0x3c7c39e8743022a 0x40727c0c07f15d2 0xb6a194c58b0652 0xb1c6224fed941a))))) (q (q (q (q (w 0xae46784c4584aa 0x3794339834b001a 0x219c1ec502b988a 0x359e4be8d6690cf) (w 0x164281ccee30d42 0x40f6272903b8652 0x2d6477e853d2031 0x199c19f81450782)) (q (w 0x262c1a550198b7a 0x1854008800d187a 0x16f41ee902b0572 0x139435a90190d6a) (w 0x40fe31f8dc8a057 0x24ca820c3dd0586 0x3eca821c9290d4e 0x40ae81590459776))) (q (q (w 0xf6a823c6a3126d 0x40f40e18fc32056 0xb0c3388618a057 0x412636183dd18be) (w 0x37d673085611be9 0x26543ee8ae91181 0x37d43be87450d4e 0x37663da90431bb2)) (q (w 0x37d63f183950f89 0x8345b28dd91b39 0xca40ed8591040a 0xe0a6ced02b09ca) (w 0x240078dd9847a 0xa4414b8b109cc3 0x41246e44b118d86 0x1afc33885810832)))) (q (q (q (w 0x2c4474b86b51422 0x15141d98aa507ba 0x8341c283870686 0x40f410281c3038a) (w 0x36747e183290766 0xa5c3208c969623 0x3afc35a81450522 0xce41a186c31456)) (q (w 0x3afa815c387070a 0xf6c0a283430d6a 0x160451c503d9456 0x40f2212c425084e) (w 0x71481583af074a 0x139419485910386 0x2c465888d9d1f86 0x18226cec24f2079))) (q (q (w 0x1794161902b8c32 0x19e4329864f07b2 0x94013850709aa 0x59c232804d0016) (w 0x95c12782550d86 0x164429b86951426 0x4ac6d98876804f 0x61c0cd8591004e)) (q (w 0x9e0e182310312 0x4402380c12055 0xd2c0c78fc90cd2 0x95436183d919e2) (w 0x8640e18257049e 0x38cc22340c18d2a 0x1c5da80b70a0e 0x1a416182c5031e)))))))) (q (q (q (q (q (q (q (w 0x14dc10c81c30182 0x11ac48f40c19426 0x256c42989910122 0x141c21590430936) (w 0xf64678834b0ca6 0x70c0b6825503b6 0x26820cdc5370d2a 0x2ed428385cf0cbe)) (q (w 0x66c1eb8069031e 0x8640e180c10be6 0x3063da8a130a6e 0x66e07184e10209) (w 0x23dc235c3eb142d 0x2674429882f0122 0x410c71982f70936 0x19a468a8fd70c12))) (q (q (w 0x1ed4361834b0ca2 0x1a5412b824f04aa 0x44039806314ce 0x4ac0908501031e) (w 0x70c0ed80c1020e 0x1ce50985370432 0x2d92060cd591dd9 0x9c0e1859100e6)) (q (w 0x157c3e940278652 0x1b0c81f40738fca 0xf7416182c71a8e 0x3daa1a5c0270652) (w 0x2a5a334c2310b1a 0x31b46ab467989c2 0x16446a386c30182 0x33e431f491f841a)))) (q (q (q (w 0xd2c35a891e9ab3 0x1862013c329004e 0x2d440058751097e 0x1f9400b84970926) (w 0xbec3e587bf0fae 0xfdc55883f305ee 0xd2e12b86c30e7a 0xd2c4d581b91c25)) (q (w 0x6240c38dc91b2e 0xd2e3da8d4502da 0x1b0c1a586b52081 0x1ce24e80728697) (w 0x351c2c8834b0181 0xe2c19481db040a 0x2c441948669004e 0x252435a8d588697))) (q (q (w 0x26ac0dc849b02da 0x20840488b6f0e7a 0x23a4493894f108a 0x357a3dfc2550d86) (w 0xfac4ce47cb8122 0x18c0c747d7905e 0xb3467880c7123f 0xbdc3eb863f058e)) (q (w 0x1cf41f989ef07ee 0x6e46af4b518d86 0x353c0b68b511356 0x2b443eb4b518f96) (w 0x1cf41f989ef07ee 0x5d44ad47d78d86 0x1b0c6364ad1905e 0x2b440dc4c6d8d6a))))) (q (q (q (q (w 0x26ac24d8c6d10a6 0x2d4435a87cb0fae 0x76c3da87bf0182 0x1f2c6368d4c8f97) (w 0x76c3df80c116a2 0x26b45b747bf8f6a 0x24ac4128a990122 0x1efc4b7884911da)) (q (w 0x56c1a58219041a 0xca40ed80270716 0x37aa013c7b51622 0xca42c880c11ffa) (w 0xdbc16c434b840a 0x1d1436e89e51562 0xd2c6a3436f85fa 0xd2e58883290cd2))) (q (q (w 0x48407884470a0d 0xf6a334c18f000e 0x19a460387bf828a 0x18042ff85f31bfa) (w 0x3c8450986951aae 0x39ac3df46698a6e 0x19a41dc83c10f7f 0x164429b8f210182)) (q (w 0xd2c10c820d1a8e 0x3e02013c329004e 0x1f3c2af834b872a 0x24e447f8869125a) (w 0x24ec42188b311ce 0x1f92334c58d1dda 0x268c4b088c90696 0x3ff449289831122)))) (q (q (q (w 0x19a46cb80731abe 0x76c7b58d470b1a 0x4542498aca80e7 0x6e40dd816f02e2) (w 0x1cf428e85211356 0x244334cb6f173a 0x21144a68a491042 0x23a449388b5129e)) (q (w 0x1f2e481894110da 0x241c41183950cd1 0x1a744af895310e2 0x331a334ccb50122) (w 0xbec3f2c3e30926 0x3e7c24b859905f2 0x26ac39e877507ee 0x232441a839519e6))) (q (q (w 0x260c44889a312c2 0x357c0488669124a 0x1f2c2b280c11a9e 0x1cc10c820d1a8e) (w 0x2c4419481db004e 0x1a9c3ee40278f6a 0x1274334c7d300e7 0xafc14487368f97)) (q (w 0x1f2c82148b586b2 0x254c2b847cb8652 0x1f2e3e58b649277 0x3bb237bc6f70e79) (w 0x173c596496fa08e 0x223c25a850718be 0x10948078f7b083e 0x55479886670d22)))))) (q (q (q (q (q (w 0x14dc10c896f14ba 0x4840718c6292df 0xf641ed818f1dd2 0x14dc4c58ea314ce) (w 0x256c353899081c7 0x266636189988243 0x26645a8c49b0241 0x38e21280e3173b)) (q (w 0x25ba3cec79d12b5 0x83410c859101c6 0x1bdc1fb496f96ca 0x301e2498f708def) (w 0x6e424b85991d5e 0x1cf43a189ab0ef2 0x15b42b4875098c7 0x301e603859898db))) (q (q (w 0xfcc24b87e50b31 0x1cf43ba82f905f6 0x15841ca89ab0dee 0x22144bb899b0372) (w 0x230c48c8ad112b6 0x39b23f2c091105e 0x40c4411482f8d86 0x32d663d895e9233)) (q (w 0xae41ee8cf1031d 0x1b341f183f2998f 0x271c6794d5798c6 0x16dc2da89530d02) (w 0x355e3638d569ab3 0x365e48386a71229 0x36ce16d872b1405 0x31b26f5c237046a)))) (q (q (q (w 0x355c3698dfd892e 0x14c6ac8deb1b2e 0x2db40888115198e 0xbe417d88670662) (w 0x246465a83950dee 0x225c4cc87b50122 0x383c3da849b0fca 0x331e35388f48fcb)) (q (w 0x1f963f28d5791d6 0x1664249851d14a5 0x208c0bd85511ed2 0x125c40d8827101e) (w 0x1b4c6368c6294a7 0x33cc0b88871120e 0x35408a8a531ab2 0x1de40dc81bb092e))) (q (q (w 0xfcc39e87431356 0x1f945b24a53872a 0x864106896f2086 0xca40ed80270f96) (w 0x4047d18280804f 0xe1c14b85371896 0x4061d98a13025a 0x404764848d1b91)) (q (w 0x39f429b82310d2a 0x249c49589010b1a 0xecc5528b110652 0x404764496f804e) (w 0x39f429b82310d2a 0xecc5888f5b0b1a 0x18226acc96f004e 0x102450385d5091a))))) (q (q (q (q (w 0xa5c08084bd0a0e 0x284c1188343070e 0x163473e8537025a 0x2c444b78d591eb6) (w 0x9c1d98aa5154e 0x404106903a8203 0x175425e8506891b 0xfc1408c4b097b)) (q (w 0xe1c14b867902ce 0x4b450983430d2a 0x8642468e7d0a6e 0x9c1d98aa70202) (w 0x2c441948f6a8203 0x1df424b8c06891b 0xe2c1ce82d30daa 0x2441f183e70dee))) (q (q (w 0x271400f82d885a7 0xfd450b873d18c6 0x1d3a169c09105a6 0x175628e85210926) (w 0x1bdc1ce86d51bf9 0x25be04883e307ce 0x7c503c6d318d9 0xb6424b80d502e2)) (q (w 0x1cf44d589c50372 0x2444b783f5142e 0x1234106859092df 0x97416d448d8652) (w 0x2e6c5a28a0d054e 0x301e0968b118686 0x1a8c0dc8c5511f1 0x3eba47cc77d13ca)))) (q (q (q (w 0x301c4d04c4b9d16 0x16340608d5f0122 0xb0c5b08aee8183 0x2e6c35f86bb00fa) (w 0x312c7d7815b180e 0x1a8c49b83431cfa 0x1ed40ed8eed1086 0x864212812d0b1a)) (q (w 0x2a86550838682b7 0x2bbe7d78e97075e 0x256c21286c31332 0x208c16982f705fe) (w 0x3ed44a98871120e 0x256c7408aee85a7 0x208c4b782f705fe 0x1b0c4a98871120e))) (q (q (w 0x24460382d30ab2 0xb4c80d812d084a 0x15140488c07025a 0x1ed40488cb5180e) (w 0xd0c5ce8fae85a7 0x2a824b7c425025a 0x2bbe36183af064a 0x3a225cece971f5d)) (q (w 0x2bbc5ce8c4b84aa 0x21244b7849b10a6 0x304212815b05a6 0x4043da832903b6) (w 0x9c246812d0b1a 0x9e6ab87cb0432 0x1aac060c9f911b1 0x254435588d48203))))))) (q (q (q (q (q (q (w 0x1aac34f896082b7 0x9c54642d391c2 0xca635587d2804f 0x261a246c6a91265) (w 0x3c7a34fc99116ee 0x1f2e4af87d3072a 0x236628a83951441 0x23aa470c0df0f5d)) (q (w 0x1d424b7c8cb0d56 0xa2439949f98a1e 0xfdc16c83e307ce 0x1cce38e874307ea) (w 0x3e3429e840f16e1 0x28865528a5d0cce 0x3e82577c6ab12b9 0x1662631c51505fa))) (q (q (w 0xe1c6368107139a 0xe2c1ce825d0daa 0xfdc16c83e307ce 0x100c06c439d87ea) (w 0x332466687630e9e 0x2736148863c8ec7 0x90a6acc6ab1dd9 0xd0c75c891114ce)) (q (w 0x12944fc8fba9bfb 0x241c36a87370946 0xfd43ba893d12a6 0x27e60f789ab0e7a) (w 0x243c4c18f8d12f5 0x27e434e86a30e6e 0xafc1c58359154a 0x2ac41fa82350512)))) (q (q (q (w 0x1c6c39e82d905ae 0x6440f786fd1356 0x22da144c07f05fa 0xfb2487c93d0232) (w 0xd641d082450d3a 0xe861e781ef0dee 0x1ce41d089e915ad 0x21744578ccb0e6a)) (q (w 0x6440f78119022e 0x28844a543a182da 0xe8434e86a3129e 0x243c0dc82fd0cfa) (w 0x5241e782890376 0x1bda144c07f03de 0xbf403f82890716 0xa263da866903de))) (q (q (w 0xecc5538dfd15e5 0xbf40f78c368743 0x3ed41d043ed80fe 0xa241d98aa71bfa) (w 0x22dc48787ca8513 0xdb481243a183de 0xbf40f78119153e 0x7bc37b8cb700fe)) (q (w 0x1fc17e8191079e 0x292437b436d8d3a 0x7bc17e807f06da 0x3eca1b6c3a100e6) (w 0x1bdc1c58aa71bfa 0x1fc17e836d03de 0x2a9c6fe436d8f6a 0xa241b686688e6b))))) (q (q (q (q (w 0x20544d58cf28513 0x3c7c55881190e7a 0x25821b6c07f03de 0x7bc411890f08d6) (w 0x1d3c287859888d7 0x91c25184a518da 0xf8c1f383910daa 0x3f1c78f877d0e73)) (q (w 0x208c45b890f06de 0x7bc4a98871120e 0x10c427647cb80fe 0xc38284af0826) (w 0x14c15787110e8e 0xafc1ee8cf1031e 0x1c6c20282d7054e 0x8d413282630d4e))) (q (q (w 0x3f1c54f86fd0eda 0x31d41b78391071a 0xf3c0f781b30232 0x33ca001c07f05fa) (w 0x20541b7c7330db6 0xc0f788bb10ba 0xbf403f87cb06da 0x19f414487b50292)) (q (w 0x405c4a740038cd2 0x2ac41fa838b07d6 0x1fc67989ab0e7a 0x1f4449e882105fa) (w 0xa240f787b50006 0x3c7c3ba87388007 0x31d408c89ab1f8e 0x35143e7881f1166)))) (q (q (q (w 0x249c47f8869125a 0x272a209c1ef0366 0x3ee239cc8150ac2 0x20cc1f386050daa) (w 0x3f1c490897f111a 0x4641ca8391071a 0xd2a1b6c1ef06da 0x21b44a688210ac2)) (q (w 0x7bc1b689031282 0x1f8c81487ba8697 0xe8439c834b0fa2 0x7bc3da84130006) (w 0xa3c01e40038512 0x1b2c05d86e3094a 0x5bc0c98171022e 0x1b6c0dc81bb0dee))) (q (q (w 0x208c39983ed0dca 0x5244a98871120e 0x1fc17e836b03de 0xf61d9867d0f6a) (w 0x2224418897b06dd 0x52401e8dfd0d46 0x1ed403f82fd06d6 0xecc553867d03de)) (q (w 0x24f41b78820807b 0x19f401e894110da 0x1fc17e836b0292 0xe7201ec1ef0f6a) (w 0x1bf44d5871b0e7a 0x14542528c6d1676 0x241c411895f1fde 0xbf40f7895310e2)))))) (q (q (q (q (q (w 0x40ba05dc7b500fe 0x318c1a188352066 0x209c40788331062 0x1ed435181ef1036) (w 0x25fc4468732822f 0x33cc2cc86db0a2a 0x52405d81170ac2 0x1ca43be82fd06d6)) (q (w 0x2ee0f787b500fe 0x1cf43a7839b1561 0x26ac290851d0946 0x20842b08cf30b32) (w 0x2504436893d129a 0x1df401e80bb1206 0x1ed417e807f0e52 0x335c799403d83de))) (q (q (w 0x19a205dc66714ba 0xa240018591007a 0x3a2c77440038366 0x31140a2403d87b2) (w 0x177208bca2b007a 0x15a0c9c40f0812 0x1d1436e83f507d2 0x1c4c20385c70f1a)) (q (w 0x28c478642898f06 0xd2e0f789ef051f 0x28fc5d380dd1aa5 0x16643be877513ca) (w 0xdb67cd896081bb 0xd2c1c58a5d15e5 0x21406e850d06da 0x64443889070116)))) (q (q (q (w 0x22dc13281ef079e 0x317c80c436f8f6a 0x25743338bbb14ee 0x256c4ac85b30d42) (w 0xdbe1b685c106de 0x199c5dd8f3d1bc9 0x256431886a112ba 0x2f2c79e8e948737)) (q (w 0x324c1cd895b1862 0xdb44c5836f12ae 0x22c04280dd0a1a 0x7bc3da86c300fa) (w 0x241c4388191079e 0x2b041bc436f916e 0x1c6c37d86d705b6 0xe6e0f78c750dfa))) (q (q (w 0xb5c1c68c950ea1 0xbfc4f784a1142e 0xe2c54a439d83de 0x17cc5bb869705ee) (w 0x9944ab839d12b6 0x144c287839b04be 0x1cf43ba85990a1a 0x31d437e89ab0e36)) (q (w 0x254c0f787b506de 0x243c45b890710e2 0xde406d8d1086df 0x279439883f5174e) (w 0xbfc0f787450dba 0xe6e1a58391071a 0x1a64359817f1e21 0x130c21684711276))))) (q (q (q (q (w 0x1db42ca8d5309d6 0x254c0f782ff0736 0xe76132890710e2 0x17c44e2824500ad) (w 0x1e441fa82890e7a 0xe341998afa80af 0x1c543698057199a 0x1a6c2b386b30ad6)) (q (w 0x45a02bc2650d32 0x262c122c6bf1ef6 0x1434289805712c2 0x21c44a9867d079e) (w 0xa262ac88b7120e 0x1bc406d8ba10ed9 0x91206dca3d09d6 0x15c4b082459886))) (q (q (w 0x385414480db085a 0x22c042839d12b6 0x19f41e781ef0d86 0x241c43889530322) (w 0x15e45b82650ab2 0x1c243268611080d 0xe342f38cc90b8e 0x3c341bc82db1b86)) (q (w 0x1b5c3c4871b12b6 0x1bec37e82f705fe 0x99402b8c75153e 0x22dc438895303de) (w 0x30f41488a9080af 0x11464980770196 0x1afc79e81170656 0x1f41b68c431ef6)))) (q (q (q (w 0x18c44ab89550d86 0x1acc1c6902281b7 0x285c54a86fd04be 0xbfc06d8c75153e) (w 0x254c0c883cf03de 0x15c2ac88b710e2 0x1dc61e40db8f6a 0xee407f86970362)) (q (w 0x2ddc207831f1d2a 0x256c70a8c310be6 0x156402b895701b6 0x1b0c4aa890f06de) (w 0x1d242e340578f6a 0x36e132839b0f1a 0x45e4c18a2112f5 0xa264928a211239))) (q (q (w 0xcce4488a211111 0x143c34b85e701b5 0x1df42cc850d0a26 0x45c14483330736) (w 0xe2c34e86a70d46 0x32dc0f782650696 0x16545b140db8116 0x36c0f7854f0aa2)) (q (w 0x231451088c881b7 0x1a7435182650716 0x7bc06d8a9f152a 0x3e2206dd00505fe) (w 0x3f644494289863e 0x26744d08e150512 0x28844c943338d86 0x5b480083dc86df)))))))))) (q (q (q (q (q (w 0x3c3439786db174e 0x262c1b7838b0782 0xdbe35186a71e42 0xccc1b7850d0ecd) (w 0x224a199c1ef0d3a 0x385414486950cd6 0x3c344ce89a10716 0x1bec28686d706de)) (q (w 0x15442a78ba716c6 0x1b0c13283330abe 0x3ec2199c07d03de 0x310c464436f975e) (w 0xee41b785590abe 0x385414488bd06df 0x1b0c03e83331186 0x1142199c0db03de))) (q (q (w 0x8e41a8838b022e 0xde478682f905f6 0x1b5c33e8265153e 0x23040dd86fb0f12) (w 0xccc34e86a70d46 0x36e80280db03de 0x184c4f785e70db1 0x199c5dd838b0d22)) (q (w 0xcce17f89931442 0x1d9c1a8c5511f7d 0xccc1cec50d0737 0x1a7435386a3132e) (w 0xcce65b87b503de 0xf40a286171321 0x264c5108bbb0782 0xe741d0ca2b1316)))) (q (q (q (w 0x1a7435386a3132e 0xdbc74a439d83de 0x22fc70a8c310512 0x1f4199839d1186) (w 0x15c06d81ef0d86 0x45c39b40db8f6a 0xe341c88235057e 0x2a7c50b82d70716)) (q (w 0x6441e782ff13de 0x26ac39e86fd0e36 0x354a08bc1ef0376 0xe8428687670a9e) (w 0x1a743da8117132e 0x1bec3b486a30d4e 0x1a9c46081ef0376 0x15c802805701b6))) (q (q (w 0x36e19f886680af 0xb5202bc0572039 0x1b5c38d83791582 0x1cf208bc6fb0dfa) (w 0x91c1f383f51a46 0x2e9c0b6816f0da2 0xd2c1c68391022e 0xafe17f811903de)) (q (w 0x44c5b1844f0861 0x1b44809895d0962 0x258436a82470eb6 0xe2c1c683eb07ce) (w 0x1da439e89ef07ea 0x7bc5d386fb1356 0x21c44a981190116 0x44e17f8823120e))))) (q (q (q (w 0x1d045558f9106d9 0xe3412383e707ea 0x21c44a981ef0716 0x2fec1ba43339046) (w 0xccc4f7873d145a 0x97c17f811903de 0x1b440b68953057e 0x241c438882302de)) (q (w 0x3a8c70543338f6a 0xccc579436f8a1a 0xafc132825f0226 0x254c43889071046) (w 0x3440cc41138f6a 0x333406486d100de 0xde41c683f105ee 0x46403e8f0d022e))) (q (q (w 0x1bec36b86f90dea 0x16c2037c1ef174e 0xfac61889612026 0xfdc1fa89570716) (w 0x1cf403784b304ca 0x1ed43618ba71356 0x241c438895303de 0x3edc1ed406f9046)) (w 0x1bc0b6836d022f 0x1b0c089895b1c2a 0x6f804e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2497987029667466841893979108822399775045853215),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,67103352702715123545047175),(19,8265145753303577272473),(30,8744783614469786189992),(36,7822338328240803946633),(43,1526532446663261983893309104942213455137726741235408314399),(51,1071978770998067398),(55,839220499469800243599234294295778672602218897125480618917638355279887),(57,9664421904),(60,66498447125093785481150608),(81,67708074110142646372671631),(93,626472924476754922724868415634),(96,1523770),(108,846853145309220565352855535686),(109,1094477525936357548),(110,72592421954469943005174923240525698369972088825004038),(112,534854176828936409132123234440),(113,23112771388002176809401364779148551460041767264335),(126,54710239738186688332193936),(128,1523803),(139,344407132089081326336691102952190123319386),(144,1966192),(160,963870386419859607),(162,1026919683100868776),(173,15033909344),(187,711654509138894875),(191,282277532887434866873424109578),(193,8191075032089131884683),(201,130857454854339),(202,337597164110626762119371099839552406544416),(205,1103480875222524053),(213,6862891406993494630427),(261,1013431976445862045),(286,873790146729820294),(287,873792345753075846),(288,873796743799586950),(289,124804368777350),(290,9335174018563078275240),(291,14905419600110310195234),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(301,107214464712872),(307,10847144907794660253702),(314,968374537145409671),(318,819750800968704134),(319,1035927981531660455),(320,1035923583082487942),(321,1035927981128999046),(324,8892109854235006476430),(327,11843201539279130247199),(340,2170465435547780508135207559380998),(342,6899798441129872670736),(343,10994736881380184383498),(345,72844938756707060769087634),(348,95669055742090),(361,2064570),(367,71939498851661743459262635),(370,1076466425558990991),(404,9664159760),(405,594269253716565678909459382412),(411,11289920815357093109778),(420,837771247731761298),(421,2292152471876795027258955473928223),(422,1089973376486105234),(424,28110883009826141562462230),(439,344407132068848435846063342221398207766617),(461,240187873930778806523334483990),(463,1116992773347090489),(483,1116998273120780440),(485,1116994424628682904),(514,188022327369750),(515,194621209395299),(517,1026942225639629000),(522,14499591248083033849922),(530,139103590678684),(536,12027736546106405347334),(537,12027736550504451858438),(539,932356187030143111),(546,1035945575865450695),(547,1035941177416278150),(548,1035945575462789254),(565,41875022753537357439857747715166560270),(566,13691871370),(569,156329210782922658046323534126500896414882581244807974706989096994),(580,15503966415),(581,113813011087502),(582,13825065019),(586,123314603015258981706301506),(597,15033172059),(598,1139531663682134154),(601,130845172359183),(605,117661972979858),(606,4908920073965447274378494494294162),(612,931043344219167655751412285492),(616,14564352151),(625,9335146994218279608473),(633,133055739748507),(661,968387731083485319),(666,8412692696941886718105),(669,8412728726838417309849),(674,16242180192),(676,75264635291046463315312792),(690,138553498763357),(691,123315045737123898500644930),(695,138548934877277),(696,2515266406971510306941989988876316),(698,8412728729037172129949),(702,8818512056613516525702),(705,138553297805468),(726,125903880405126),(727,1022413884181561479),(728,1982691),(729,1884387),(738,13208413754460270772294),(746,122408203798460336674824258),(758,13208413748962376736809),(759,2271889873848535090615370251567138),(770,240187873930778806523334483997),(771,1117024664621465800),(772,1080992019110232232),(773,9150670557825929183400),(774,1117024664621220008),(780,616566986126428274669580058797),(782,138554573168844),(783,131957301805228),(784,138554371571884),(793,1042470036902331519248535846944),(804,1819518576525467666),(817,14206428078128464511811598),(818,13724936101522781667380),(820,1179664),(826,1117027414004564148),(827,1117027414004367540),(828,134702188167317),(829,9298276039463032750258),(839,131957033476281),(847,9187482948188800630886),(855,309521583258879161472656015392),(858,130304678666394),(867,14351864145614343323654),(868,1860017436120989718),(869,14499438098204019736582),(870,14315123789751604543522),(871,2312442300355490579888528234397714),(872,122406174417886809864421391),(873,15089733908562725388294),(874,15089887040847405711394),(875,3449143),(877,3514655),(878,3547439),(879,71939277553780504478728327),(885,3449113),(886,3514649),(887,3547417),(888,1825580289944514897476308764278790),(889,282270278373146871828672757766),(891,463009221803552495414615990286),(895,9187573042176412975271),(896,106691061284777037918363670),(897,14499591230488700059682),(898,14647165183078376472610),(899,14794739135668052885538),(901,3187015),(902,1004405532986228875),(907,1116971880479072353),(909,3481903),(911,284757342233196325944452268046),(912,3186995),(914,1040428282691272873),(915,3055923),(917,2548015),(920,3547447),(922,8966081492959786098841),(923,2515266397298923014271456770277404),(924,2765597333179099147058343545027151579610087455),(925,80273610948709),(930,3547457),(933,1085473625417711761),(934,3285347),(935,14942313105852063088706),(936,15052993570294320398402),(937,3318087),(939,711649014735487006),(940,1035908187906162790),(942,3383631),(943,106114617548960),(944,3481935),(945,255925197017516183474325656392508998290675364243300386),(947,240188176272918695816242397215),(948,3449175),(949,3514711),(952,8523395679932775022793),(953,1089951383434608731),(955,337597164414862911009849434657827630620704),(956,3514721),(957,1080944184179867760),(959,702641815480746012),(960,1116972981198831736),(962,76473450488747293545136322),(963,3383655),(964,3449191),(965,3481959),(967,8191075032088662122631),(969,7896026205551489368087),(970,80273610948714),(971,3088753),(972,16980344949),(973,1085473625417785504),(974,16242311280),(977,16040878255),(979,3088737),(980,9335169527059689398427),(983,4316799350066922192914),(984,122408203798455938494070850),(985,3416445),(986,1425454),(987,1860035030454681622),(991,68915671611059932532818076),(992,134156727574675),(998,11806208973589243494429),(1003,8356976749819139354042092212314144),(1008,1139531664554606766),(1010,23112760236263296750002522887937149546843710545952),(1013,684627416971264024),(1023,810742502202212376),(1029,16912678936),(1032,1085498366912733360),(1047,1139543211842601133),(1051,7896026202252887867535),(1069,783706608773414958),(1071,819735405792378934),(1072,837768498281513018),(1074,864771402066083904),(1075,102816284000428),(1077,927821796849270862),(1079,963869287847886934),(1081,80273610948698),(1083,1008886590141939808),(1084,1035943925054292115),(1085,6899884011172933025930),(1087,116011027546259),(1089,648567827518971919),(1091,86441553801710807428620317),(1093,626472622171621152806246392008),(1095,133605831188693),(1097,1135006073687965820),(1098,6715398548333900587023),(1099,1490998),(1100,67103315912804819283296390),(1105,810743601982406702),(1114,2515266397298923036788905084207132),(1118,819754099772031030),(1126,9335079445721964413122),(1131,999917328870269063),(1132,299610809352780439751368302624),(1135,9150422813659485626426),(1136,4316911943906366947368),(1148,7160166015588159230856585191612430),(1159,963870381855465495),(1160,1094498968627724434),(1164,1277980),(1167,711654513434574991),(1175,927840490828922958),(1181,307037240588872625725987373084),(1201,1008905284121591904),(1207,12886425664),(1208,125908511481958),(1218,7121285487298574753916),(1221,1139547609419391129),(1223,9298194954321929101383),(1228,1139543211842576529),(1231,136355683172443),(1232,2064626),(1234,8264925050529462878257),(1235,8855301942176215605295),(1236,11142049619144025038865),(1237,3383583),(1238,1445673074652561422),(1239,1445673074652561430),(1240,132504104575136),(1241,1445681871819456526),(1242,9150666047626010296409),(1243,1013423729169260689),(1244,1292568830941724704),(1245,12550815771),(1246,3449209),(1247,299615645461891771489036132384),(1248,1445722008624889912),(1249,36574286156377732283760672),(1250,3383599),(1251,3088671),(1252,13872496542763753201752),(1254,8892402629997260775591),(1255,3088695),(1256,1013431976445812881),(1257,36573843430029008950460454),(1258,1080990364070625377),(1259,1080950781651984414),(1260,3427974836415235819003942357270562),(1261,100617260703894),(1262,127008023109834),(1263,614090803816416130059610947782),(1264,79172421369953),(1265,1071978770997665931),(1266,3547423),(1267,11142297321521979711530),(1268,12550619179),(1269,12550856883),(1270,12550750235),(1271,11806425149669892284448),(1272,1080949679992873053),(1273,8781582520977380917383),(1274,96719821358681035907727392),(1275,68916963040788673358667911),(1277,10551947470165694996494),(1278,1008911880251637793),(1279,8965991420966902775942),(1280,968374535870169230),(1281,11437526296992653131814),(1282,1135043461982617785),(1283,16617317571321613030285861654378921990),(1284,1364608281359892494),(1285,14206428078128464511844366),(1286,11179569179656989171726),(1287,10551974489564368805902),(1288,139104596893867),(1289,1121523864993988761),(1290,1139547611231568050),(1291,19647258394216945615552526),(1292,9334921798841869369497),(1293,1013431975439237273),(1294,8191322730618527359118),(1295,963850593868234838),(1297,707150362641645626),(1298,1139531664957218976),(1299,1445681871819423758),(1300,139104932995265),(1301,2072805),(1302,3383607),(1303,1445722008624758840),(1305,19647073926779507122053142),(1306,1544765462205054998),(1307,1292563883072208918),(1308,16980418780),(1309,12654610566797003505678),(1310,26599578080272879938953242),(1311,3383639),(1312,3088727),(1313,2547999),(1314,1292563332980850710),(1315,7896026205551691227270),(1317,12987052816778924843040),(1318,9150593972441799458873),(1319,8191286716664982528139),(1320,2089306092920087586909012038434833),(1321,25922400329552147678393673348104314894),(1322,589318098502007870482451636358),(1323,100616656593031),(1324,8191075032089131950227),(1325,8191196629828960985235),(1326,1139547611231617208),(1327,15973753047),(1328,869297544769192109),(1329,133606032556210),(1330,16309330098),(1331,12550815883),(1332,29319845722916825407553568),(1333,67706745750898610778406958),(1334,121508115734677),(1335,842260551895662682),(1336,68916963067816319242567830),(1337,932341340804694166),(1338,132504104665263),(1339,1139547611231699122),(1340,15503990991),(1341,9298280537558256320614),(1342,127008023109774),(1343,1139547611231748312),(1344,127008828539079),(1345,1139543212849471664),(1346,1085494517078286505),(1347,123708011643033),(1348,123708011634841),(1349,26599578080260235488075790),(1350,186),(1351,1044962120432017583),(1352,130857387450534),(1353,13208413754460270542886),(1354,19647110820264355939139598),(1355,116560246309013),(1356,1008892084880662555),(1357,16309330130),(1358,8781492448984833450123),(1359,14508844000472858901004302),(1360,72846562110723442085273750),(1361,102816619602090),(1362,16711983288),(1363,842274297670213779),(1364,1085498366644265136),(1365,3481969),(1366,1040453573605965959),(1367,132507124498537),(1368,11806208971939372072977),(1369,113647919446372146884804664),(1370,55616823422433217888854151),(1371,8191322730068637335705),(1372,1116998273120780461),(1373,79172421296218),(1374,131951059804250),(1375,1035927975893524519),(1376,12549775403),(1377,1080981567977562198),(1378,999912928475013255),(1379,102816753819802),(1380,1400645325454360590),(1381,2028448957264014187361744988487686),(1382,2028404384168011861222355525255174),(1383,13872496542762679066649),(1384,1080949679992332315),(1385,455616342022563348727372857480),(1386,977373487780929670),(1387,19647258394225192691040270),(1388,4464580488031405129753),(1389,1116998270905163831),(1390,132504104665257),(1391,11142297321521912561678),(1392,13872496542762075086873),(1393,108202661326189092844003375),(1394,932333094467453063),(1395,299601136617913825975664427040),(1396,96718529974000387191210001),(1397,1080977169931124833),(1398,13872496541113814548536),(1399,16241279035),(1400,1080947479962386449),(1402,1116999922856960055),(1403,1117027414004408500),(1404,279794095952431733781381193750),(1406,931037304349329544275680493600),(1407,1071952929991499918),(1408,106115154444457),(1409,132506990731465),(1410,11437765008663691845682),(1411,139102986281131),(1412,8264825944947636494359),(1413,8781695119764224868416),(1414,1080959577744744497),(1415,1080943079768596527),(1416,601695383126945694277364342798),(1417,999917328870465671),(1418,8412710712439907877058),(1419,999912930287083655),(1420,1080969473349509184),(1421,1135039613222322380),(1422,8412728726839155589314),(1423,16175055055),(1424,16624574910307145563291670),(1425,9187505493132019597506),(1426,1116998273120706712),(1427,13872496542762007986201),(1428,102815746965555),(1429,7084382990303103352984),(1430,75264635363109006095352008),(1431,1121515066820534441),(1432,1085489569880162502),(1433,1035929630799093894),(1434,69519986937908557633470598),(1435,8486326530506415587462),(1436,8855306449626147848336),(1438,9150454355355659141272),(1439,8191075032088930558091),(1440,8539496118570289373311757392994342),(1441,131951059746895),(1442,1094477526070509718),(1443,1094477526070542490),(1444,106115154387104),(1445,1080981564085100561),(1446,1049462423135264928),(1447,1013397337668722827),(1448,16106922063),(1449,1013412731167121555),(1450,12986944727638752886809),(1451,1121530462063894697),(1452,136905573990569),(1453,76473524203658295884832949),(1454,16107044923),(1455,16107044971),(1456,8154384215269987958920),(1457,26599578134303431016529942),(1458,1835104),(1459,29319845722898681519357974),(1460,10551929440923711389721),(1461,1094498968359362743),(1462,16926990841650492131688462),(1463,11806479192865420607517),(1464,1099011914909532372),(1465,36574286084320138514333728),(1466,1121528814340202672),(1468,10551947470165694996502),(1469,106115221397657),(1470,7626978365444732549724533231452185),(1471,134702725243050),(1472,10551803340134145040406),(1473,5756068777307792465944),(1474,1040449725517127830),(1475,932341341543014542),(1476,8191070525190499868814),(1477,1099011914909311159),(1478,1080987069697081390),(1479,5866758253904959512715),(1480,26599578080273431238426646),(1481,1396214294534086678),(1482,1292563883072307222),(1483,36573216146123571549315086),(1484,869295894494970001),(1485,133603213631658),(1486,68915671624570731414888598),(1487,999917878962176135),(1489,569519521424225367597751271618),(1490,8486331036855090659496),(1491,10551929453568162258970),(1492,1067476821644869837),(1493,2515308503280075497729613917339700),(1494,10588976081698453446681),(1496,869295345343209638),(1497,9187550532427432263849),(1498,14161502355),(1499,1139547611231781084),(1500,9187577558973266985127),(1501,139104933011692),(1502,5030592245946530158944270576828599),(1503,9298276039463033012434),(1504,11437373169657520209951),(1505,123709958037664),(1506,102816283877533),(1507,128106058088617),(1508,1040450275608510671),(1509,136905372827879),(1510,1076448282543308939),(1511,10551893412126692425745),(1512,8191327264458147258515),(1513,101167352135815),(1514,1121530462130938039),(1515,123709555335328),(1516,1013431975707648145),(1517,95669055742095),(1518,596759038729228549665967243296),(1519,16175128798),(1520,972895731106177177),(1521,41210997066852412905024768521708699798),(1522,1094475876803010707),(1523,133603213631642),(1524,26599578134303431016529945),(1525,8966117537150907105427),(1526,12618009843415447429145),(1527,71938244396500788295458962),(1528,13873091075089707499576),(1529,15201256648396795215928),(1530,12655605966224877092920),(1531,76473745596115677668245698),(1532,594269556353898501132059508880),(1533,12550619187),(1534,106115154485424),(1535,9335079443521531822237),(1536,76473450484245344258900125),(1537,11806353092076122865689),(1538,1085494518957662409),(1539,4929157904428282890928863957999630),(1540,132504104468625),(1541,9187550532427432255689),(1542,1085498367650832529),(1543,1094475876803190934),(1544,1139544311555875029),(1545,1139544311555596466),(1546,74962256325246109491724454),(1547,12617969311018599497743),(1548,1139544312227061939),(1549,8523395679932774531207),(1550,1139544311555645621),(1551,102815746990219),(1552,8191183131674529751187),(1553,123616354638624696635285538),(1554,12618036865563303231567),(1555,1094477526137757862),(1556,2515308503280075497716417898545186),(1557,8523395679932774604935),(1558,8191327264457543041159),(1559,136902151168176),(1560,616566986126441793164238241960),(1561,8929061901822569136274),(1562,8929264565456209174663),(1564,9187505488733838868674),(1565,8523395679932774801543),(1566,9187505488733100589209),(1567,1121502421899804825),(1568,1121523865061171353),(1569,139104932823221),(1571,1089973926376145066),(1572,842273746773524627),(1573,1139547061408899245),(1574,102816619602074),(1575,7084346957107501006992),(1576,71939646596776410830545111),(1577,133603213615274),(1578,133603213631515),(1579,16980541549),(1580,10551785325185745502233),(1581,1121529911972421813),(1582,53199119357155448965939336),(1583,139104597450925),(1584,73450729886136926427529384),(1586,102816753819818),(1587,76473745663680668939780273),(1588,132504104665261),(1589,8191286701821508403345),(1590,123314123386407213708361757),(1591,36574286124867380446691360),(1592,97025631621564175435104288),(1593,1008927826257715356),(1594,10551929453568162258958),(1595,136902151168160),(1596,136902150955161),(1597,16643981403),(1598,1950160347168391206),(1599,8966117537701804040339),(1600,9187564043225576104141),(1601,8966117537701803770003),(1602,1117015867454570701),(1603,130856313807049),(1604,106114684543133),(1605,1094477525197996179),(1606,73148203409419531283742855),(1607,1040449725315375251),(1608,138552827142230),(1609,1121523315305160857),(1611,9335169527061635563692),(1612,10588976097642378879001),(1613,8965991420965225054342),(1614,1099011914909589718),(1615,1085489570551292105),(1616,1139547609419415733),(1617,76473745596118427655225504),(1618,16926990841650492131713038),(1619,139104530170037),(1620,139104596926637),(1621,5111783787408689352836095596200105),(1622,1117024664621359281),(1623,116009685147786),(1624,8191327264457945694343),(1625,7121262956105425625142),(1626,2031736),(1627,12214558774),(1628,819734304602726454),(1629,1080963971429089297),(1630,1013428126947156118),(1631,1080963975791370294),(1632,1080987068085485585),(1633,819734303528837174),(1634,873792346357121158),(1635,12885647424),(1637,122407096840658888262115334),(1638,122105197422654854925770786),(1639,106114214731921),(1640,133605831155925),(1641,8781442908838572466311),(1642,8892402596458196713614),(1644,69520872399639044158505094),(1645,15973671119),(1646,8781695141208057569449),(1647,1013412731167154318),(1648,113812742463647),(1649,106115020071065),(1650,106114483224721),(1651,133603213394067),(1652,16912924726),(1653,990879889489027212),(1654,139102986313901),(1655,999886538719502471),(1656,12550750355),(1657,10551947455322220896270),(1658,999912930018713742),(1659,5829873742162616893457),(1660,8892294512816187121750),(1661,1080987066475610142),(1662,999912928475046027),(1663,67103352950434546278785162),(1664,8191228169869826711706),(1665,139104395583661),(1666,1950085030084952078),(1667,873796744135131270),(1668,69521425950599287017750671),(1669,69521425950599287017750662),(1670,1896081971361939512),(1671,1080987065535692879),(1673,39549157744366023161490262293113553030),(1674,71939609680754869359984774),(1675,11806208973588706598929),(1676,968376734960574611),(1677,1040455773166624934),(1678,599232499111764944048062873743),(1679,1067476271821914268),(1680,1139544861177446556),(1682,15369437304),(1683,1049460773398061206),(1684,1445686270402904102),(1685,8855094760100280189025),(1686,7195054434899507363926),(1687,963870386017198219),(1688,13873054991866326212696),(1689,8486511180284925698087),(1690,716156463526002778),(1691,139102986543277),(1692,1035947225669755014),(1693,9335174031210079281335),(1694,1121528814340243657),(1695,837748703112060986),(1696,1080977172750008378),(1697,1080987069697228864),(1698,927828394320977935),(1699,16913268832),(1700,16913121358),(1701,16913399920),(1702,1080969470195392576),(1703,16913006656),(1704,279794095989311702333623812110),(1705,12617969311018801094687),(1706,1139542660073562272),(1707,1572928),(1708,122609975541819),(1709,138554572914785),(1710,26296202859679909463449614),(1711,16912728094),(1712,1080977170870575134),(1713,1080981572138311766),(1714,7600923336362504347663),(1715,1089970077414260850),(1716,71939498851661743459262606),(1717,564559297937638673671957897362),(1718,8191142586633432539271),(1719,55012618834602977764950150),(1720,71939498793112749145948328),(1721,8855364977177434046561),(1722,837748702038319162),(1723,133606032556246),(1724,102815747006603),(1725,8781523980229606236330),(1726,8781523980229606236333),(1727,589315982623528591054299447326),(1728,64986662710816038026526806),(1729,810742502202261534),(1730,711647913545687070),(1731,864790096045736000),(1732,1008911879311859776),(1733,824256600088977543),(1734,76171477315281164759933111),(1735,7084337941660231131200),(1736,1008919579114733632),(1737,532370741000900062143799582873),(1738,7084391984856363483200),(1739,67),(1740,1116998273120755879),(1741,69823103782471361639809159),(1742,76473708517959602951004314),(1743,76473745672655979001831570),(1744,1071958427885191337),(1745,16175055023),(1746,121510397894802),(1747,9003105604190109843602),(1748,76473561196230582505562258),(1749,1139544862183743626),(1750,1139542111659843722),(1751,8191178618729053544595),(1752,102816082665626),(1753,299601136580997818180438376462),(1754,8264857502583775559738),(1755,1013397337601654926),(1756,1080966174814773306),(1757,9003105614084372316335),(1758,131947905630287),(1759,1116976276981891161),(1760,74961998034795331998515350),(1762,131957301805227),(1763,788217355763310608),(1764,131955220938849),(1765,8191142586083341156487),(1766,123158389186577),(1767,1523827),(1768,7932924197847889485967),(1769,68917036670121387039621213),(1770,36890255539784608810526375036708798598),(1771,79171951534159),(1772,58639691477385238230941830),(1773,102814673133707),(1774,999901932352168075),(1775,16175194339),(1776,9150454355355390812312),(1777,684626315781611544),(1778,139104597442732),(1779,1139542659536691372),(1780,6899802946929194852494),(1781,36572404367797585227046926),(1782,131956429406352),(1783,9298172445125053251740),(1784,1121502421899878560),(1785,13691871387),(1786,9150404794861318774800),(1787,549710667370013839713662861458),(1788,8781442908838773792903),(1789,1071953480082710663),(1790,8966081492959786098834),(1791,1067475718978773158),(1792,1013431425616298014),(1793,13577348635934797389872),(1794,65289410570967669760229521),(1795,1013431976446140561),(1796,16241639454),(1797,42041886238873100078847130884956627033),(1798,10603946014),(1799,1294366),(1800,133051511037982),(1801,711647912471945246),(1802,1121528814339694737),(1803,12483543070),(1804,102265185329182),(1805,1117024664621260968),(1806,497712046973484638866670493838),(1807,1013431976446140569),(1808,1121502422369714342),(1809,9150404799260976144438),(1810,123709554942105),(1811,74959009283906837427200087),(1812,1121523865061171383),(1813,1117015867252736089),(1814,7896134288640320413774),(1815,869295345208991904),(1816,67102135172563114608607318),(1818,1080977170467921944),(1819,106115221545133),(1820,1071953480082833547),(1821,1080950778497720350),(1822,68917073752778312739192985),(1823,8892199937224012447774),(1824,1071984816164249742),(1825,589328374592826512667405811880),(1826,8781650092015966339210),(1827,16241213531),(1828,102816485163155),(1829,7158178969947227742342),(1830,15503966383),(1831,7121276478999942758446),(1832,564568668182836499153134264473),(1833,65288783476248604570755208),(1834,1013431976714297489),(1835,132507124932784),(1836,1094475325906346131),(1837,7600927841617707933726),(1838,7084252339176946802713),(1839,1117005966950203505),(1840,4624869765985163605556354891448466),(1841,1035951069262127206),(1842,106115221414045),(1843,7637740263321761865758),(1844,1116991675178483832),(1845,68915413320611903885770907),(1846,1139543212849234093),(1847,9039904513996642492566),(1848,711654513434615946),(1849,1067447680156934282),(1850,1121528811319910573),(1851,102816283811987),(1852,842273747780386990),(1853,132504104657065),(1854,968375087236792473),(1855,73753440956385949742514332),(1856,139104395952301),(1857,623996742166589643080634540199),(1858,623996742166607659678502912169),(1859,1085498365570318505),(1861,130304678707373),(1862,132506990280809),(1863,123709823770784),(1864,73450729886136926427553966),(1865,56524108186546687029100686),(1866,124806650757288),(1867,8412557571359201657000),(1868,564559297457987292910505246854),(1869,8412526040113757872262),(1870,58337570707452373950128295),(1871,106115221545129),(1872,136902151102633),(1874,9150548930945954291766),(1875,13872496542763753201720),(1876,15101190319),(1877,8523418192982236782734),(1878,8781650092014221738119),(1879,123615100178952994481725446),(1880,8892402596457995296913),(1881,1085463728873414798),(1882,68915893003520062491336849),(1883,13023946315373113827416),(1884,1094477526137757831),(1885,68915671629080378624761991),(1886,139104328556725),(1887,1139547061408858292),(1888,103367622207080622914215958),(1889,8560311685525890449543),(1890,8154186046991450128522),(1891,101167351849095),(1893,828762948696760467),(1894,9335169527057609007277),(1895,9335169527061635563697),(1896,5829819707764255350814),(1897,968375087236792467),(1898,1040432681274720431),(1899,1085498367583584425),(1900,1085498367583723689),(1901,7600770183740147687454),(1902,1013416030842986649),(1903,1076490618572988554),(1904,616567892008974100318041473176),(1905,98967590600810),(1906,824254950418882710),(1907,102816082665619),(1908,1026919682631098536),(1909,623995229164649726271867469996),(1910,122609975640142),(1911,8486430115490425069607),(1912,1139547611097211064),(1913,85765866643483),(1914,10552240204141474078734),(1915,102266662387880),(1916,1089996466230231208),(1917,16175186149),(1918,1139547611231748280),(1919,1008919573410086987),(1920,255032272593907155633241767950),(1921,963870386016215063),(1922,69518842685763405895426071),(1923,1008885483583037465),(1924,564555065922452710034360025104),(1925,9150620988537844391975),(1926,11437373169657520111647),(1927,106114684543121),(1929,8191075032088930541703),(1930,11806208974138932191257),(1931,7932973744041330139274),(1932,1103488573884522677),(1933,23878056036510077672480790),(1934,15033172027),(1935,19647110815760756311769105),(1936,16711983320),(1937,8855301948225745174700),(1938,8302030247994227081244),(1939,106114617442449),(1940,123708011569297),(1941,71937986182620551457398957),(1942,138555110088899),(1943,1094477526070567051),(1945,1099011913835569335),(1946,1076485117055426698),(1947,123708548309145),(1948,14362820694),(1949,8744797145060078903469),(1950,1067448230181216398),(1951,8781442908838773768327),(1952,6457081089160232771719),(1953,7895918079570966880271),(1954,8301877102517555536017),(1955,4503224818710384533219968612876374),(1956,8191228169869826711709),(1957,14362239062),(1958,549710062132237186417149263902),(1959,64684431138816591129526358),(1960,8191228173170173534365),(1961,1121530463808970936),(1962,564568668182714883271296229521),(1963,8191318186330660544543),(1964,5903674262249740066958),(1966,1035927981732978822),(1967,106114684526745),(1968,1071953480082833423),(1969,7896075754493575372886),(1970,7895994680903249608720),(1971,1085498367583789232),(1974,1085498365570318473),(1975,68917073743771113484451993),(1977,596759038434490535833037570217),(1978,5132046388762639221249806469300393),(1979,1139534415682314393),(1980,1121528814339956912),(1981,139104933011676),(1982,76473745654672369569570992),(1983,123708011618457),(1985,72846562308902719162171568),(1986,1085495067438227601),(1987,1292559484488859662),(1989,139104060121269),(1990,76473745663674069454094493),(1991,1139544311555612853),(1993,1139547611030003884),(1994,86444985328445285539766286),(1995,1013431976714248337),(1996,16913465464),(1997,1024090),(1998,125),(2002,102816082534539),(2003,102816216883354),(2004,1071984270166507591),(2005,16912613392),(2006,10588822942266880737311),(2009,242),(2010,1982555),(2014,26296202859679909463449626),(2015,230284353616495751679690620950),(2016,2064508),(2017,252),(2018,932341341543014539),(2021,131948509667407),(2022,8781438401939000901767),(2023,1071952929924194439),(2024,41208988776503494136579753749348876319),(2025,11142045110595588571147),(2026,1094477526070419595),(2029,8781582520427289559175),(2030,5756032719373581115408),(2031,133051510906910),(2032,41210936098294595000270728518506381343),(2033,9150233632238566301712),(2034,869297544769151130),(2035,29319808829410534100279318),(2036,871584749912597875665628561425),(2037,8782835505935229478751349927837727),(2038,463043373625888188816462962702),(2040,995398333932773533),(2041,138554706739230),(2042,8781492448434943303822),(2043,279800745413397015364444094489),(2044,3691789782859409328379071029248014),(2045,6715326495140123959319),(2047,10551893420373096783894),(2049,1139547606533627995),(2051,133055269003350),(2052,842270997457633426),(2053,136904835883177),(2054,16913186902),(2056,133053792608320),(2057,76473745663671869759520921),(2058,9335174031210079502548),(2060,5132066197314424998788351638470809),(2062,1753174),(2063,16241918016),(2064,1744450650320982378149293051691014),(2067,8892357563211104788625),(2070,9335115457474271305909),(2072,10469728284),(2074,76473265498816973340344352),(2075,98967590600795),(2076,133052987965608),(2078,76473708517959602950963354),(2081,1687630),(2082,16980582636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574681,get4 s2574681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c7e090131325 0x1a9c351873d13de 0x7bc5d389ab0d3a 0x6660ba90308227) (w 0x1d9a12fc7b50226 0xcc47e08e0b1f7e 0x1bec34e86d706f2 0xafe08c81ef174e)) (q (w 0x404c72341998332 0x1cf44cb83f70716 0x2e9c4d5869d0d4e 0x1a7441a433383de) (w 0x3a541dc8f530ce6 0x38546188bcb1e7a 0xccc0ba8ad11056 0x97c0cc84b304ca))) (q (q (w 0x1ed401386c300de 0xaba037c89700fa 0x25740c786a100a6 0x404c67883dd0e22) (w 0xe441f382a70e0a 0xb5c235838b071a 0x6cc17f89ef142e 0x21c44a983cf03de)) (q (w 0x144c23941999046 0x25842cc83eb16de 0x1be43d9856f08d6 0x31d44d587750e7a) (w 0x208c438895303de 0x16642ac8c4284bf 0x45c4cc836f1cd6 0x6644ad8e1504be)))) (q (q (q (w 0x1ed40d986c312aa 0x1cf437e871b0cfa 0x1da420289ab0eea 0x7bc08c8c750df6) (w 0xa9c4f68112822f 0x1bf438d82ff05ae 0x2ca2089c1ef18ea 0xafc1bc82a702da)) (q (w 0x1b5c08c87b505b6 0x31d437e871b0df6 0xbdc34f419983de 0x99441681750666) (w 0x45c35381130332 0x9c02b806f0f6a 0x15e80e88970006 0xdd4261864b02fd))) (q (q (w 0x28b46a98683174e 0x1cf43b687ad1356 0x7bc1a589ef1fd6 0x1be1ca85150232) (w 0x3ef2089c6b30d5d 0xcc426186a102fe 0x2fd44338d5312b2 0x256c144811312c2)) (q (w 0xe5406e855900de 0x21c4483895f0a2a 0x6441e781ef0f6a 0xe6c28a8c7a80df) (w 0x1f4045808500de 0x1be08c81ef0f6a 0x191c23883570ec5 0x2a5434184550986))))) (q (q (q (q (w 0x1a1c6a9859916da 0x21c44af8515072a 0x1da44de811912a6 0x31d44d587750df6) (w 0x153c2cc40dd83de 0x1a9c4ca85151aa6 0x26ac3b4877501ba 0x1ed40378c750df6)) (q (w 0xd442cc406f83de 0x1bc44b40dd8e02 0x407402b8003004e 0x1ed43bb819480df) (w 0x1bc80e81ef0366 0x15e0d9859100ae 0xd0c75c82431221 0xecc39a89a080df))) (q (q (w 0x3d2c4a5411380ae 0x44c05d8fb2822f 0x2ee02b83b3154e 0x4a404e827b1b35) (w 0x6247a7409d807e 0x90c04e85b28227 0x61c0c483431222 0x27ac1ed409d9f66)) (q (w 0x63a04ec09d02ff 0x299a0cac005000e 0x11406241999d2e 0x6e44d587d684bf) (w 0x122c58d807d0c3a 0x1744502842308da 0x3c45998f330bb6 0x3f540c7811f1892)))) (q (q (q (w 0x268439a838b1b1a 0x5b40f787b50d86 0x3afa144c1b3032a 0x10940cc82551e7a) (w 0x17c6fe825f012e 0x6cc553818f012e 0x1f4755405f8512 0x2c445998b6b08ea)) (q (w 0x47c62480f10b02 0x3a2c336818f0d7e 0x1ed41a18e7f14ce 0xe94735819503de) (w 0x6660d983af084a 0xd040c780970191 0x3afc7678e8b059a 0xe9473589990332))) (q (q (w 0xa24212805f075e 0x15c05d809d0366 0x15c0bf80270006 0x69a001c1b30b22) (w 0x59202bc3dd058a 0x1ac4637405f828e 0x3c2204bc3f10d66 0x51204ec0090026)) (q (w 0x11fc2c840bb86c6 0xe54681b30006 0x3a540078c310eb1 0x5fe36180090026) (w 0x15fc5ff8c3d1c09 0x1d412b80f919d6 0x97e03b81a88333 0x3982144c57f1a6d)))))) (q (q (q (q (q (w 0x9046ec42bf828a 0xa5614a83868667 0xfda1a5c51501b9 0x2ec35e435198e2) (w 0xdb62c590428177 0x29747d9436f8006 0x24437b838b071b 0xe6e0f789610a6e)) (q (w 0xaec36d8cf30e6d 0x19ac16c88930e3a 0x26744d082650c02 0xe4453d88911306) (w 0x1a5424d838d1192 0x1bdc1c583591426 0x24429b83cf03de 0x10cc132811a8577))) (q (q (w 0x1b4c365875b0dd2 0x29a4241844f0806 0x5e42a88555003e 0x1d740dc82d902f6) (w 0x1cf411b89ab138a 0xaec1fa8ad7142e 0x7bc0a48f9d0736 0x46e3da809109ca)) (q (w 0x3ba450881991b3d 0x2b444c58c931522 0x1b0c4d3899d1312 0x262c0bf41999e42) (w 0x190435a860114f6 0x66479086c30c7e 0x40820bfc16d05ee 0x7c0bf8265115e)))) (q (q (q (w 0xa9c16d825d046a 0x13940a483dd07b6 0x7e0b681070a6e 0x5fe5ac8c5f1179) (w 0x2ffa0ccc5370719 0x1b0c07182451efa 0xf0448485371e42 0x1f4c7cd89610332)) (q (w 0xbfc17b81b312b6 0xc1b7811b05fa 0x2b0416d40e38f6a 0x1bf436b871b06e6) (w 0x1a744cb42458df6 0x99434f42bb8d4e 0xd663da8091048a 0x5fe462866702fd))) (q (q (w 0x66480183c11dd1 0xd640dc816d07ba 0xfc415d898b02fe 0x24429b8f2103de) (w 0x1a9c3da82ff05ee 0x5e400f417f8d46 0x27140dd81b902f6 0xe2c1f9873d1356)) (q (w 0x26440bf82bb0332 0xbfc071869d0d4e 0xc0f780270236 0x7e3da836f0122) (w 0xd0c27084bd0501 0x5a40b28297004a 0xe145538a130d2a 0x7c09683b3070e))))) (q (q (q (q (w 0x32d400180270a6e 0x38e0f786f6803f 0x333208dc3950122 0x7bc1f280970baa) (w 0x46c483887112a6 0x3d9c3c28c00812f 0x3f4c378417f8d86 0x91439681b90e36)) (q (w 0x45408883cf1406 0x3eca0ccc39516da 0x9944ab817f09c6 0x64439b83530332) (w 0x6cc04b89610fca 0x255404883cf03de 0x2424483887112a6 0x256c17e87d305f2))) (q (q (w 0x46c17b82fb05fe 0x19f43da836d116e 0x1a1a04bc003003e 0x1d542f384150a3a) (w 0x10cc24989570bc6 0x120c12e82650856 0x1bc402c805b05b6 0x6ec24b80d5022a)) (q (w 0x27143ae89bd0372 0x64439e873f1356 0xe5404b8a5307e6 0x254c4388907116e) (w 0xf3c27281ef0d86 0xc00f836d0122 0xe5465b40598f6a 0x1ed404881ef0dee)))) (q (q (q (w 0x1bec4de8ab280b7 0x6443f240978d86 0x16dc1ae87370fba 0x2a440bf40d5879e) (w 0x1b0c72b84e3130e 0x97413289191f66 0xf6c15383311b66 0x33cc0dc816d07ba)) (q (w 0x6cc15d80d5012e 0xbf4048867d03de 0xfc434e86a71322 0xbdc17f82f905f6) (w 0xc1b6805900b6 0x37aa02dc01f0f6a 0x24402d80978472 0x1ed4001801f06da))) (q (q (w 0x10ca02dc059196e 0x1c4c3ad82af15be 0x5e40bd8ccb0da6 0x38c17c80970806) (w 0x125c2aa81150906 0x27143ae81b90376 0xfcc353873d1356 0x2441e781ef072a)) (q (w 0x139402c805b196e 0x1ed4001801f06da 0x1ed46038fb2803f 0xc1b6801f0122) (w 0x39f2001c1ef0f6a 0x2a3200fc3a50676 0x125c2b340038006 0x16e3618a8280b3))))))) (q (q (q (q (q (q (w 0xde2001c00316c9 0x3e1c0de40979592 0x38e2c7884681ab 0x544062411b9252) (w 0x5e60fd835082a3 0x36a480c86171b79 0x40620bdc6671776 0x199c5dd8da91e7a)) (q (w 0x1f47d9817f9bd2 0x305a0ccc0830fa6 0x41c1ba872f0ed6 0x6141ed81d10662) (w 0xe541a881fb1046 0x24f40cc895f0a2a 0x46c01387b5108e 0x5ea0ccc07d0006))) (q (q (w 0x262c5ac803d068e 0x2eec7bd8479187a 0x24245158fb30cce 0x8e65c782b882f7) (w 0xdd433081071422 0x1c644de86d70d06 0xf7419882a705ae 0x208c3e9818507b6)) (q (w 0xe541a881fb0406 0x24f40bd895f0a2a 0x46c45b8199108e 0x1eea08dc0030f6a) (w 0x37220bdc1fb0406 0x36a480c8c5f02fe 0x199c2c780271bd2 0x1ad480c417f9776)))) (q (q (q (w 0x2eec0bf81cd07b6 0x46c7068fb502ff 0xe540bc41998006 0x251c4ca882d0a2a) (w 0x9160c286a702f3 0x1840d381510fb9 0x410c3ca81790106 0x1f40e881230d4e)) (q (w 0x8e43ee40618b1e 0x198410181071422 0xe54341835106ea 0x1a9c4a389950a2a) (w 0xb5c38c89bd0dae 0x339c19882a700c2 0x383412283db07ba 0xc01387b50236))) (q (q (w 0x32dc08d8fb50332 0x126c46d40278236 0x3f0c0138a8c80c3 0x46e1a18e10804f) (w 0x90a0a8c17f1f65 0x24440bcc5b304f6 0x2d141ed8a670316 0x4960928fb30686)) (q (w 0x9c54680031c1e 0x5fe2c68e0e804f 0x274a013c003004e 0x6662178265155e) (w 0x3f0a11cc0031c1d 0x54611c8a8d02a2 0x9161ca85150d0d 0x6661ca86c30331))))) (q (q (q (q (w 0x5140cc8ed712ad 0x266428a8867067e 0x28ac361895f0fa6 0x3b5c4c342af9f66) (w 0x219c19f8ee30332 0x26543ee89990a2a 0x3ecc36182af0d4e 0x410c0908897203a)) (q (w 0xbf417f82f71f86 0x54454687b50b1e 0x172a0a8c239004e 0x5141ec4199885e) (w 0x49454642399dd2 0xc0a88d5f024b 0x214408d8866855f 0x1b0c41e88531cda))) (q (q (w 0xabc09282ff05ee 0xc3da802702a2 0x24e2001c00302fe 0x1dfa013c8b3072a) (w 0x46e00780090026 0x334065805d1ce5 0x17ec34941258c7e 0x4c3bd41518782)) (q (w 0x2a320bfc00f0012 0xe00182af879e 0x2d9215dc49b10d5 0x30641ec40038006) (w 0xebc14a816886a3 0xe0018d56852b 0x24421acc6ab1195 0x122a1b6c65f10fe)))) (q (q (q (w 0x10ac2a981bd00fa 0x1b6c3b584eb1aa6 0xc7c3e4436f8232 0x185c361849d0c7e) (w 0xe461988378871b 0x78c40c439b87b2 0x126c1c688f6873b 0x21921d0cd87071b)) (q (w 0xb0c77443e58312 0x373c57788dc87d3 0xfb61618c4687d7 0x28ac64b83230289) (w 0x514009891087e3 0x2440f18ef48807 0x3bda209c8471046 0xff41dd83b51362))) (q (q (w 0x234c2098928882b 0x375c3548d748827 0x10ce24688ce885b 0x1054112842d885a) (w 0x3f2c3548060882b 0x18600184150866 0x1eea20ac31b1b91 0x3792219c1e303da)) (q (w 0x26c420a444f84aa 0x1ab41fe83ff130a 0xc740a28866882b 0xc7406d84518646) (w 0xfec736898488ab 0x28ac35686c308aa 0x261c353895688d7 0x1236768885288e7)))))) (q (q (q (q (q (w 0x1054112846b1b91 0x18600180611f66 0x100a20ac1451221 0x13bc0b244038b1a) (w 0x33cc209446b89fa 0x100e74a84028827 0xed41fd825908a9 0x1860308fc28943)) (q (w 0x2d92251c6a911a9 0x4c15f406180c2 0x2d6c35e42bf84b6 0x95419644b18cde) (w 0x8943a544b384a2 0x10cc67b87bc897b 0x114419c88668867 0x11461fd8a2b063a))) (q (q (w 0x138e0b681b91ac1 0x104e77a8413102d 0x255a287c20f07fd 0xc6c6f645138d3a) (w 0x159e0f186048aab 0x22dc3e981ed1fa1 0x15be3558db88ad7 0x86c5bd89b11431)) (q (w 0x163c70680e28b2b 0xe2c0ed90348b8f 0x1efc1fd83ff0c2e 0x3ecc28a84a108aa) (w 0x16545148a2b196a 0xc54680610b1e 0x2d94030858b203a 0x1f141b787d288ab)))) (q (q (q (w 0x1a0c3d584a70f7a 0x48465a901d0a2a 0xf7435d8df30cc2 0xb0c165831b0512) (w 0x2dec7af838b1432 0xdbe2c7858b18f2 0x89419684b307d9 0xefc80983fd07f6)) (q (w 0x12863378de487db 0x159c416459584aa 0x2af22b3c6a71182 0x15aa2e5c3ff044a) (w 0xb2c18d86bf0ab2 0x1ed428a85670b96 0x1efc80e85c7196a 0xdbc1f68fb30b2a))) (q (q (w 0x28ac030858f0b16 0x2d9422a8a8d0006 0x3f7c071436f9f86 0x46446240e38b1e) (w 0x38c55d86a301ba 0x45c2c784330f3a 0x162c8098c410a1a 0x163c4eb43ed96f6)) (q (w 0x37428a87168acf 0x10cc39c8fe10232 0x2b0c2b3858b0b1e 0xc8c14e83ed157a) (w 0xeec5bd858b07f6 0x184001836f199e 0x15ae1dd8adc87db 0x3eaa1f6c3ed16c9))))) (q (q (q (q (w 0x333c2b58d4b094e 0x351c1f6800306de 0x404c7d9436f87da 0x19d45cd8a8c87db) (w 0xeac5bd86bb07da 0xcb416582c30966 0xff4112845507f6 0xfb6001836f0756)) (q (w 0x115619183ab07f5 0x15ae00183ed06de 0xe1a2b7c56f1579 0xa4471485cb82ae) (w 0xeac1fd83fd053a 0x267c083834a8ba3 0x37f41488abd070e 0x17442b78aa707f6))) (q (q (w 0x333c219858b0ace 0xfb42c783ab16f6 0x1842b5800306de 0xfb4667856b1586) (w 0xd2e00180610b16 0x1aac4b58c2711a9 0x269416c825d0d46 0x1bf438d845512d2)) (q (w 0x1f5403f81df19e6 0x21244a883ed199e 0xdbc1d58b7b104a 0x163c1a588a10006) (w 0x1af2001cfc300c2 0xd2e33980618a92 0xdbe0f781e90fe5 0xfb63fd86ab0fe1)))) (q (q (q (w 0x10ce5158e810175 0x11560f782010fd1 0x3dea2b3c185158d 0x201a2b5c6670a92) (w 0x2eca2e8c7fb0d46 0x3722eac6c318a2 0x23a406ec10d0a2e 0x23ac41f87f306de)) (q (w 0x162c2c982cf0006 0x45c06e8abc8be3 0xc2c5856b0b16 0x87c2e88593059e) (w 0xeb477883fd0ad6 0x162c2c982cf0006 0x19bc73d886e822f 0x252435f86bd0c2e))) (q (q (w 0x17462cc84a70ab2 0x27ec0dc8c5511a1 0x1fc2e8877d13ca 0x3a5420a45d18fa2) (w 0xc841d184158026 0x87c1ff83fd0636 0x11c4261893a8c03 0x26ac3ba8599094a)) (q (w 0x220c3e98b970376 0x21ca261c907021a 0x1816009800f0012 0xff418d83210746) (w 0x257c261821f07fe 0x130e0c880dd12aa 0x250c49e86010ba1 0x1ab4261893d200e)))))))) (q (q (q (q (q (q (q (w 0x164c16780031c56 0x1fec35388028987 0x164c16780030ba3 0x45e2c581170986) (w 0x130e1fd84b11c7d 0xea471f8e6d1b05 0x18044eb84c30746 0x45c2c5884d0d86)) (q (w 0x1ffa071c11701c6 0x7b40f487b90636 0xa641d185c7022f 0x38c0ed83ff07fa) (w 0x38e2c982cf0006 0xc8418d834b057d 0xd2e61783fd045a 0x130e4af8fe71065))) (q (q (w 0xf6c5338e710709 0xfec1fe822d1d6a 0x3ecc1a1803c8c03 0x164c21284c3206a) (w 0x1744086901c8987 0xe2c1d183a90986 0x10947158a8d0c02 0xeb41a544c38b26)) (q (w 0x162c16780030986 0x171c2c980e3084a 0x7a40f187e68697 0x1fa40fa880c8987) (w 0x38c1a584c38986 0x38e2c982cf0006 0xff41fd83270459 0x171e51582be8697)))) (q (q (q (w 0x39b20bfc97902fd 0x38c2f84611863a 0x17c618e882e81c7 0x410a30ec5930b21) (w 0x2664116463196a2 0x149449c464d9362 0x26d424d86758fee 0x1efc32686308d3f)) (q (w 0x164c21282cf0006 0x233a326c3a90746 0x126c4f846af9ab2 0x104c4d587750b32) (w 0x1ace35786b18122 0x16642ac8e811ba5 0x24420989ab0eea 0x164c21286b30d5e))) (q (q (w 0x265429288028827 0x19342098dbf0d4e 0x18742c982cf0006 0x21ca209c3a90746) (w 0x303a326c7950d4e 0x1a8c7f38937020e 0x1a7c358881f1dda 0x8b418d8321057e)) (q (w 0xd2c1fe83fb0c02 0x187421282cf0006 0x347a209c4130b26 0x2f5435e86bb0a52) (w 0xc6c19082bf0ce6 0x10941fe83fb045a 0xc30e8413075a 0x130c7078593059e))))) (q (q (q (q (w 0x104e2c982cf0006 0x37220bfc49b02fd 0x10cc294ca25043e 0x156435f803d1d2e) (w 0x6e44d587750b32 0x5b451590430122 0x6744d84433a07a 0x126c4da82391d02)) (q (w 0x28ac81e84330cea 0xe8c2c982cf0006 0x14a2219c3a9075a 0x3392294c5990ab2) (w 0x18442944601843e 0x35140dc89ab0eea 0x233c776817d0c02 0x37220bec6c3125e))) (q (q (w 0x255430245298c02 0x5f4294817e8c0b 0x17c477b417d8c3a 0x17c46e4417d82fa) (w 0x39a2294c60102ff 0x5f429487ff0a4a 0xe8c1d683a90866 0x104c2c982cf0006)) (q (w 0x27947ca82d882fb 0x14943dc44338dba 0x166433a849d0fc6 0x19bc22883ea8be3) (w 0x171c2f885590d7a 0xb3c001832d1452 0x87c3be817f0b26 0x3722228c3fb07fa)))) (q (q (q (w 0x351421984510646 0xff41fd821f05ee 0x45a0bec41302fa 0xff41ff83a30752) (w 0xb3c001817d03b6 0x14a46c141178b26 0x45c20983a30752 0xff410f8e1282fb)) (q (w 0x45c421841302fa 0x1b0c24d8b0a822f 0x104e14c82a102fb 0x2794219c9fb1195) (w 0x1664475877d11f2 0x1af447d85590a4a 0x104c1d08367074e 0xdbc6b287f311ce))) (q (q (w 0xc0718117107e 0x239a228c593059e 0x171e0718117071a 0x5b4626843311d5) (w 0x3c641f544338372 0x16642ac86bd0cde 0x328447d461191ca 0x1dd4308850d0a4a)) (q (w 0x35943f984331356 0x38c08b883f06de 0x11442c982cf0006 0xb6c4f488ca8867) (w 0xe1c475825d13f6 0x6ec0dc810702da 0x15c2308c6dd13ca 0x23d421484bf0d4e)))))) (q (q (q (q (q (w 0xc940be805b0c06 0x127424b88f70f92 0x1ab42cc84930936 0x23bc47188f111ce) (w 0xc41f836f11ca 0x297480f405b8b26 0x16c286852511f6 0x10cc6c386110efa)) (q (w 0x1fcc0c884510b8e 0x45c41f836f1aca 0x164c167800301c6 0x5f4151812480b7) (w 0x127447b87c9064a 0x10cc6c386c30936 0x239c02d822f071a 0xb3c00180e3022e))) (q (q (w 0x40dc302405b8b26 0x3c3a071c58f0a52 0x163c0bf41178636 0x100c77c4125822e) (w 0x164c0718425024a 0xe1419c83ea81c7 0xe8c25883fd038a 0xf62071c58d01c6)) (q (w 0x28ac74b81259dd2 0x8be2c78dc882ff 0x2a82201c2131731 0x8bc1918401038a) (w 0x38c1d484030d86 0x1fe40ff87d081c7 0x2763ec809c845f 0xe862c783a111cd)))) (q (q (q (w 0x23ac1d0856706b1 0xe821acc05b01c6 0x16021d0c05b01c6 0x36a432d8479096e) (w 0xd9c7c5835f0d7a 0x164c1ac90110742 0xd6602d80e311d6 0xe346c384b12021)) (q (w 0x1634475858f11ce 0xd6602d80e306b2 0x38c2c7841311cd 0x32a1c6c35900b6) (w 0xa8c1c381c5039e 0x1f24192817d052e 0x239c24d849d11ee 0x38c1ac838d0b1e))) (q (q (w 0x1fc0dd405b80b6 0x5f6236843681c7 0x16fc5c5869912f9 0x359a0e2c8931d2a) (w 0x1a7c2cc43598d32 0x7fc3f4438d8b26 0x7a43dc43a183da 0x1e6a1d0c3a10f7a)) (q (w 0x20c3e944038752 0x6141ee40839252 0x16e02d8fc28827 0x2f9a219c14514ed) (w 0x3ae41c2813f01d2 0x377c6c644378686 0x11465ef86c518c2 0x2c1a258c0291689))))) (q (q (q (q (w 0x2dac2cc8f350ab2 0x2fa44d584a90eea 0xf6c0b6806916d2 0x7a41a186c51736) (w 0x39e477444b78a2e 0x28a46258e9707b2 0x12dc7d944bf9456 0xfbc02d8a8d1f86)) (q (w 0x14a62ec865e896f 0x14a41c145c79c42 0x13442e98e288a53 0x18461d683851c42) (w 0x18761d181451dd5 0x19ce1288e831761 0x171a33ac3a31dd5 0xd0c1d68ba50c22))) (q (q (w 0x4ec6b145c78d8a 0x3cbc1ed80e90486 0x171c228867b1d2a 0x16ca308c3431cf2) (w 0xeb46c6869f8bb2 0x1abe1a18385168a 0x184433d84890b65 0x39e436286af0b8e)) (q (w 0x4ec12145c78686 0x13445b546118266 0x3a141c285b31c52 0xea45d88271052e) (w 0xb4c1a18e790b8e 0x12dc1f7805b059e 0xd661ac88928b8f 0x1ac6619827b1c61)))) (q (q (q (w 0x39e22e3c5c71341 0x1a3c2f043398672 0xad471884431836 0xf6c1ee834106f6) (w 0xea41288caa86f7 0x10f621e85088d1f 0x1ace30b831d0c85 0x1b660a28009166d)) (q (w 0x37046ef8f8f0d66 0x1b9636286231452 0x1afc374c19d0329 0x8fc15c89b10c2e) (w 0xf6c206887900d2 0x2a341a18b6b07b2 0xb3c36286231bbe 0x3a62378c3ef00b6))) (q (q (w 0x1bd6007825b0012 0xfae2e386f107d5 0xfac25fce7b097d 0xfae2e382cf0de2) (w 0x17341c384d10cad 0x199c77e8a5d0ba6 0x175c608854c89a3 0x174e282850b08b6)) (q (w 0x236a378cca91bc9 0x116c2a646f796ba 0x2ee237cc5050a16 0x11b458b47018cce) (w 0x10fc67f854d083a 0x39bc33b4705800a 0x2ed437c467795ee 0x249c480827b047a))))))) (q (q (q (q (q (q (w 0x6e40838091168a 0x16643be89e5036e 0x36b435f8bbb0ab2 0x16c36285931dbe) (w 0xf6c034816d07de 0x1e02384cb9b0686 0x14947158c7f1876 0x3b7c3848bbb0a1a)) (q (w 0x5242c982cf0c5e 0xfbc02d86c503d2 0x2e6c1a183db00d2 0xffc374823e8e13) (w 0x103443c86e98d7e 0xae45b582c70586 0x1a438486290b66 0x1b141a18b9b07b6))) (q (q (w 0x12dc1f7805b059e 0xfae2e38a8d07d6 0x12de33b8a710d79 0xe141c382911d2d) (w 0x1b622e3ca2b07f6 0xfac7d946d98752 0x3312384ce1707d7 0xf6c1ec838501d2)) (q (w 0x1c4642083431d72 0x1c4e1f587091fe6 0x214c24d84891085 0xb3c34c885508a2) (w 0x16c42c83ad0752 0xfac389870907de 0x21542d98d8c88a3 0x1c4c1d684510d32)))) (q (q (q (w 0x114638483eb10b2 0xfac38487111c11 0x12245ef8d608d33 0xb1c07886e88e23) (w 0x2e6c5b583db0586 0x3844374c3431e5e 0x360c42887110b66 0x114434c83a30752)) (q (w 0x16c1f588410e12 0x122471a43eb87de 0x1a66165832c88a3 0x1c2640b817511a5) (w 0xfb2388c22507f9 0x172c61f471387d6 0xeac52e8c670e02 0x14f429b8b708b97))) (q (q (w 0x297433385cb0b9a 0x10b229ec3ab1dfa 0x1c4c1d584bd0c4a 0x12f61f7805b0d8a) (w 0x1aa44c8871113c1 0x172e25e87130756 0x236c25387110f8d 0x12f438983ab0b96)) (q (w 0x2e045bc8822897b 0x3bc429e86c48b97 0xfac405453d8756 0x14a40078cae8b9b) (w 0x34943628a610672 0x309c1388343070a 0x17341d589a10a53 0xb3c1f7805b097a))))) (q (q (q (q (w 0x55c71486728d53 0x3a441c282970802 0xb3c1a18c2718c2 0x12f42e683ab0d52) (w 0x288c1ed46a99342 0xce42ec867a8e23 0x1c4e1a18c270d8a 0x19f42e683ab1342)) (q (w 0x16c25e82cf0d52 0x3cbc74a471587de 0x19cc73c823d0cf6 0x1c5e1a18c271e5a) (w 0x3182394c2b5183d 0x19f416783430ce6 0x17341d587150d52 0xb5a2e6c9a1097a))) (q (q (w 0x20a408d46a99412 0x304c5308ee88237 0x309c5cd8e910bb2 0xfec51586c50686) (w 0x1afc0ce83dc8e2b 0x12fc19686990586 0xff411683fb0e2a 0x12fc1918af0897f)) (q (w 0x16c2c982cf0f72 0x17341fd83eb07de 0x1c547d944bf897a 0x17341f7805b059e) (w 0x38a47674715897a 0x9441fe85c702ae 0xa44613829d049e 0xfec38a8323097e)))) (q (q (q (w 0x1ffa0abc5cd097a 0x89418d83210672 0xb3c1fd83fd02ae 0x1aa20abc4bd07d6) (w 0x11442d944bf8602 0x1fd436286e91bbe 0x1144350880688a3 0xeac1d487ff1006)) (q (w 0x16c2e681570746 0x55e25e83eb07de 0x18c05a8c8f1131 0x1c1408dae816b) (w 0x3cb4125861c8503 0xfae2d683a9075a 0x4e41408d1d03ad 0x11d623a8df288a3))) (q (q (w 0x66a25ec2cd1ce5 0x2c4733419b86d2 0x173616789a68b5b 0x34b230ec36b1ff5) (w 0x13946c046a18022 0x1cce3138eb08e2b 0x395239ac6231ecd 0x8147ac47398b12)) (q (w 0x1d263168fda8e8f 0x60a2eac5fb0ba9 0x3ac73b4183840e 0x3f612a80fc81d7) (w 0x36723a5c3bb150d 0x28a4347475584aa 0x1d662b986bc8d1f 0xf23adc2191ea9)))))) (q (q (q (q (q (w 0x7ac78f403d8b7a 0x186612b86188ebb 0x11423b1c6250c7d 0x163450e44518b1a) (w 0x543504767841e 0x3f610480fc8d43 0x3a723acc66d0eb1 0x395c7c147778746)) (q (w 0xf6c0df86ae8f07 0x8fa3c2c3430d8a 0x2682097c135025e 0xfbc02d82d30f0a) (w 0x3ae438b478582ae 0x3a44200471797ca 0x268438b867d0a52 0x55c1f7805b059e))) (q (q (w 0xffa200c78505a6 0xd0c33a8b9b0586 0xb4c3c284011342 0x70464687148803) (w 0x2b431745298272 0x1941a0837b1132 0xf7436283db17b6 0xdee500813909ca)) (q (w 0x1c563e985610f75 0x3b3a38bc2c71dd1 0x1a946b347858966 0x12cc5fe46a590c2) (w 0xe2434f89108f1b 0xd0c1ed81bf0316 0x1e44109856e8f23 0x3ecc1f7805b0d8a)))) (q (q (q (w 0x2c7c216479b82ae 0x16c36287910426 0x1e6c0ab8fb307de 0x1e6e16182b8885b) (w 0x1ece5cd83ff1bba 0x55c7d9842d0ade 0x15be16783ef00b6 0xff23e5c3211c5d)) (q (w 0x100c77b47d78746 0x1ecc3eb856f1362 0x16c0ab8fb3085a 0x3bda2b7c2cf07de) (w 0x1ecc2b781170f96 0x16c7d98157059e 0x10b621687d707de 0x11e41bd84f314e1))) (q (q (w 0x3afc2d886bd07f6 0x1e3409c86770f0a 0x1c14317437b9456 0x36b40c5889904f6) (w 0x2d145cd83db00d2 0x4e4362837b0686 0x83c10984e50d42 0x164c0ab8a8d06f7)) (q (w 0x10b41f7805b059e 0x1b642e344f38802 0x1b94625456f9456 0xce45ef856f049e) (w 0x13cc546856f9456 0x100421681570272 0x13ce16783ef00b6 0x171c1a085291fc9))))) (q (q (q (q (w 0x14a609c8387070a 0x375428584870d89 0x3407780f31402 0x1a84294834d000e) (w 0x4e41d6838509ca 0xd361098a290f1a 0xd3436284d10e01 0x13cc1d68a29070e)) (q (w 0x10041f7805b059e 0xd360ab842d0272 0xffc1658dd117f1 0x1f5c75f8d1907fa) (w 0x34741d48c20870f 0x121e09c81d708a2 0xeac37c84270025 0x308407881170f96))) (q (q (w 0x121c61a86b1016a 0x18c3eb84e5070e 0x2d609c81d303ae 0x18c6108ec71131) (w 0xe1e09c81d303ae 0x194c35d869907fd 0x226446b802b0712 0x74c0eb80631ba2)) (q (w 0x109e1c383a90272 0x109c25c85d30501 0xea409c80b50d8a 0x114205ac3870756) (w 0xa061c383a917be 0x15bc1408a2b0dc9 0xe1c1d48139016a 0x10b41a68387075a)))) (q (q (q (w 0x164c02d81570802 0x151402dc3ef059e 0x1c7a09cc217016b 0xa0649589511dfe) (w 0x4e4362879102b5 0x351a09cc05b042e 0x3b6c427434d80b6 0x1f8c28d87b8870f)) (q (w 0x100672d885287df 0x3412213c1391c11 0x123453c87ad1a8a 0xe2c6ef85b3164e) (w 0xae43308a610dd2 0xf6c15380691b56 0x212416783431736 0x211470b884100b6))) (q (q (w 0x8a43f4822b10ae 0x109c362805b1092 0x2c02213cfc30272 0xf6c38b82c707e2) (w 0xfc675f8a2b07ba 0x1ff434189c716d1 0x29841c583ab1c56 0x36ac0b682b90cc2)) (q (w 0xd0c5cd83db00d2 0x259c251893f12da 0x1b1421381db059e 0x109e02d8fc31f66) (w 0x3a4374869f0711 0x1a415c818f002a 0x10b61a18b9b07b6 0x114636282cf151a))))))))) (q (q (q (q (q (q (q (q (w 0x1142194c3290f8d 0x4e47d984270446 0x14f42b541399f86 0x4e41d680b5069a) (w 0x109e1d68436816b 0x2a3221bc40d0cad 0x4e45448fb3084e 0x152a05ac0b5042e)) (q (w 0x4e66f785a71786 0x902213c8df11a1 0xf741ec8cf10312 0x121e0f287ba88a3) (w 0x121a251cb830fd1 0xffa243c4a303ba 0x2684268c7d71d9e 0x26c481c44f3816a))) (q (q (w 0x2d427987d70806 0x2d22279c0b518ee 0xb0c33a4529816a 0xff416983431736) (w 0x14f627980b507fe 0x200a202c4051205 0x5fa2b5c9470a36 0x1f5c5cd83ff0586)) (q (w 0x13cc2948a8d0b8f 0x272205ac0b50a7a 0x2592279ce030f2e 0x24fc4b589670502) (w 0x14a60ba8a3a8503 0x14f613b862b1829 0xadc0c780e90701 0x19d61ec83db05ba)))) (q (q (q (w 0x19de4a2851b1001 0x1ed2350cf6d0099 0x1ddc61346b1816a 0x1ed43d18d8d0cf6) (w 0x2d416986c50686 0x77441246d99342 0x16cc19c867a8dcb 0xc043ed47018686)) (q (w 0x1c044d047059312 0x102420d8bbc8e03 0x1c7e24f87dc8837 0x2a8c33d47859266) (w 0x1b141a18c2705d2 0x1c042d989a11b1a 0x87c1118e628e03 0x1c0638082d28f1b))) (q (q (w 0x19ec74a8f2f07d5 0xce4389813b0266 0xd0c31586af0ce6 0x1c044d082d30d8a) (w 0x1dc421443eb8db2 0xdf43d484b68ce7 0xfec30d871707b2 0x325c75f8ecf049e)) (q (w 0x12de515833907e2 0x1e42357c3eb0d62 0x171c374821706f6 0xae45b5824f081a) (w 0x2e6c1ed80690b66 0xfac35786c50686 0x312c19c817e8d5f 0x15bc3c846d99cf6))))) (q (q (q (q (w 0x21e411f86e9026a 0x197c03482b9081a 0x2e6c2e385b307b6 0x39ec36c86c50686) (w 0x2a8a2b7c3eb0d5e 0x3a4a357cecf05c2 0x3afc1f887170382 0x28ac1fd8bfd0752)) (q (w 0x1ddc0df83808db3 0xc3c7678e9707b6 0x28ac36c83f90612 0x1e742798e5e8db3) (w 0x1c043c689888e03 0x67435f8613158a 0xbdc09f8e2b045a 0x3a43788661062a))) (q (q (w 0x4a46958a6a827f 0xc5436c82cf027e 0xe040748aa3056e 0x3b3c1ed83f90eee) (w 0x15bc18783091d2e 0x19d2074c3eb1456 0xc3c74b80e90446 0x1b6451583f90612)) (q (w 0x21da074c3eb0ade 0xa0209fc77b0576 0x38ac09f809b1b92 0x4fe031807d1dce) (w 0x4fc140c223031d 0x3a4c36280630c5a 0x5fc1f887171dce 0x2ff41d583a91d7e)))) (q (q (q (w 0x28ac36c80e907f6 0x3422074c56f07d6 0xf64749837d0f52 0xea475f83f10e2e) (w 0x18b435783fb17fa 0x134209fca2b0d8a 0xfac2b7813f01d2 0x189c6818e4281d3)) (q (w 0x5fa09fce7b062e 0x304c17482b11762 0x1b141a18b9b0b66 0x28ac2b7813f01d2) (w 0x56a074ca8d07d6 0x7c43de413f80b6 0x5fe24384a3101a 0x13ca1f8c57b0b49))) (q (q (w 0x121e33086bf0c26 0x2e32251c5291d81 0xfac24484b7016a 0x193c28544d181d2) (w 0x243437485d70c22 0x1ac41bd87b500b6 0xf6c03482b91b56 0x1b1426883431736)) (q (w 0x1ed21bdc3eb01d2 0xdee1bd813f827e 0xff476783a90b8d 0x4fc268c7d707fe) (w 0x128a09fc3eb06f6 0x1f0c44f810d0102 0x22a440987ed1072 0x2d444e88ab1136)))))) (q (q (q (q (q (w 0x1b142168489096e 0x85c0ed83eb01d2 0x4fc11582290446 0xdee10b8400816b) (w 0x256c77984bf0fa5 0x76c155837b0d4e 0x85c1158d450446 0xaac3c289908557)) (q (w 0x2d43da8a791a82 0x2d609f80e90456 0xfac05a84d11519 0x3a45ef80e91c9a) (w 0x3a61a08ed2816b 0x4fe1c182dd07b1 0x106a155c2b11dd1 0x4fa16ec417081a))) (q (q (w 0x9a471c413f9d2e 0xfae1a28ed286f7 0x4cc32d84d90df1 0x100625c8c7f068a) (w 0x106e1b78455107d 0x371a0ffc1ff0f91 0x1fc2216cd8f0406 0x2d12251c8cb0402)) (q (w 0x296a25bc343166a 0x4b471844bf841a 0x142e04f8b8889b3 0xd061a08b351891) (w 0xf92294c5b31221 0x20fc0f18819030e 0x2e6c7d943e59b2a 0x19d61a189108adf)))) (q (q (q (w 0x1abe0c581850efd 0x5820ffc1ff0fe5 0x20fa358c0f90432 0x12d432d439d873a) (w 0x136626c87ea896b 0x92412681490799 0x139416e84d90666 0x7ec0f7880c85bb)) (q (w 0x7bc4214333873a 0x2b540b0439d91ce 0x7bc3ab44d982ca 0xccc1f281870db3) (w 0x1b6636c88648dd3 0x1be60c5818d0f01 0x10a2380c23102c5 0x1dc664387139116))) (q (q (w 0xbba1bdc31306f5 0x1dde313831304d2 0x3a1a3c2c24107b5 0x1e46214878d8626) (w 0x1e5e22d845f02cd 0x126301804908cd 0x1e2301c2dd143d 0x3c432f40798466)) (q (w 0x8043dc423381de 0x7bc6c3479d8406 0x6340fd86ae8f53 0x62437443e587ca) (w 0x18943b846af8666 0x20640fc87c88dd3 0x121c35e417b82f6 0x1dc611183f0890f))))) (q (q (q (q (w 0xbcc17a82990555 0x1ece053848a8557 0x197a25ac66d0969 0xd161a287c38972) (w 0x1f9620684090a05 0x16c4121861117d5 0x184624f87d28b63 0x10a230ec61d0f25)) (q (w 0x14bc29689811246 0x1fb618e8ee88f27 0x2f5a3f8c4351199 0x29742c147ff963a) (w 0x1ee22c1c21d02aa 0x4dc3c7480783ee 0x7cc0fe87ba8f1f 0x4c60988c82901f))) (q (q (w 0x2b92403c8070fcd 0xb2403d48138246 0x2d6459586589037 0x137432e48278d2a) (w 0x6343bd465d89a6 0xadc66c482b8316 0x25e448d8428905f 0x20e60c68b4e9063)) (q (w 0x58c0b483650209 0x201e4078806907b 0x200a407cadb1159 0x3c0445648558732) (w 0x216641f8d6511e6 0x21760f581e10f75 0x2122430cd8510a5 0xe861d087fd1e0e)))) (q (q (q (w 0x23d21cec39d1255 0x23aa436c96703de 0x79c3fe487983de 0x35340f78e3a90ff) (w 0x21e643c88469107 0xe72444c86d10a1 0x784411439d9106 0x77441f4883908e)) (q (w 0x1f9a445c8190fe6 0x8ac1ff47e783ce 0x3c5408589ae911b 0x1ff40fe87d49123) (w 0x21e44a8479d8f3a 0xc9418f86049127 0x19ce54d86729133 0x2cb244dcd8911ed))) (q (q (w 0x163461548a19e42 0x1a442e786569153 0xef45978df09157 0x22ee4558502915f) (w 0x25423f3c1e10fcd 0x7ac3e748bd9b7a 0x27da462c8e71086 0x78442448cb8876)) (q (w 0xcce19988ed104a 0xe243288f3b0d75 0x3b9413b853d1d2a 0x1614001801f025a) (w 0x14f651b81b6803f 0x16ec54d84fb0bb9 0x21ca2ddc6c30b72 0x1e8426448d180e2))))))) (q (q (q (q (q (q (w 0x237620e8c7291af 0x208a46fc13b1859 0x209a471c8eb03f6 0x328c2c1865906fa) (w 0x23342fc8d270b66 0x199c3488f2114ba 0x1e740ff88ec8b07 0x1e76455850683ff)) (q (w 0x22ae3058bc70c85 0x14f247cc1df002d 0x14b446649038216 0x247635389748a5b) (w 0x2ffa490c39f07ed 0x1a9c48b49259456 0x1fac41c87b8926f 0x20323f5c1f303ee))) (q (q (w 0x222c3f387e903e6 0x20d40f088fc8fcf 0x222e0ba8c58906b 0x236a49dc3991205) (w 0x9943e248db9a7e 0xac40a249418fb6 0x2f446fb494b867e 0x25863118ed6929f)) (q (w 0x368a4b5cfa51935 0x252c1ed49798b0a 0x9e4669494b87ba 0x25fe2c68bde92f7) (w 0x260e13d813b1689 0x2f9c0348187047d 0x163455b49939736 0x16147264997830a)))) (q (q (q (w 0x267e0c38242933b 0x17924d0c6a71f95 0x269e315844304f2 0x27fc0c3823f07b1) (w 0x25ae7d2896b030f 0xf641ee818913fd 0xf6c0c4899e936b 0x61e0c48186933f)) (q (w 0x326a4e3c729001d 0x42c7ff4187830e 0x230c42988051397 0x1df44f289d38936) (w 0x27a610d83c893c3 0x3d424d0c9a10955 0xadc11f49f98b1a 0x28060ce83fe93f7))) (q (q (w 0x2d02502c2f71af5 0x135c5d14a09872a 0x13747994a1389a6 0x9944614a1789a6) (w 0x2d6477049899312 0x287626984dd18b6 0x235a510c0810f8d 0xf8c4de82610daa)) (q (w 0x224437d853d07ce 0x7841ca8c590216 0x235e2c28bde84c3 0x261a48ec91d12a9) (w 0x2ba40394a318d4e 0x6341ed4a3b8e7e 0x10ec35387951493 0xddc19881070a12))))) (q (q (q (q (w 0x99451d86d71406 0x4c666381311462 0x289e17e8a2715d1 0x20c4ab87d304ca) (w 0x2b6c65a813111d6 0x23342c28f37042a 0x76c7e1891d0a5a 0x200c0ba89028263)) (q (w 0x994353882d10a2 0x283416c49039462 0x1adc3218e0f05ee 0x280c2f383310cb2) (w 0x28ec13286d71412 0x240c4e88d451462 0x76c2d989790f6a 0x240e1ca85850b4e))) (q (q (w 0x1f4a51bca371ffd 0x42c3fd89d1144e 0x255c0488265146e 0x1ed41ca8903108e) (w 0x16142d381db12f2 0x410c0988d57196a 0x14b42c285a70f6a 0x2a344bc88d7123a)) (q (w 0x2be2098c8971f86 0x1fac0c688d797f6 0x23d440187951322 0x1fac46b4903905a) (w 0x23ac4ad87fb14de 0x22a448186a71046 0x41c72687b51e6e 0x1fae2c284390a12)))) (q (q (q (w 0x235e4168d511321 0x1a9c4118d5112b5 0x383c1ca809111ae 0x39343da87eb1aae) (w 0x161421c8509020e 0x14b433984b9196a 0x15cc2bb891d119a 0x2a342c281312086)) (q (w 0x1f723f5c8971f86 0x235e24f85a7042a 0x2642481c2150b4d 0x1a9c5a148d791ae) (w 0x161448188d7144f 0x235e7e1891d0a5a 0x98440189d10e3d 0x261c4c881750bd2))) (q (q (w 0x22044b9882d10a2 0x331c2c286450d4e 0xc1c54a471f996a 0x183c7014a3b8102) (w 0x12043c38aab0b8a 0x248454a873d0e82 0x253c32f4481872a 0x1ebc68686fa8b8b)) (q (w 0x183e0858ca50376 0xfcc0a586eb0e7d 0x1b3401d83e301ea 0x183c04686c70dc2) (w 0x28ec2408303060a 0x42c130816f02e2 0xe5443889530ff6 0x3d64af85e903c2)))))) (q (q (q (q (q (w 0x256c07a89d10c21 0x2564475884712ae 0x191446b871f1046 0x365c2c286ad055e) (w 0x112c29690430262 0x3f0c3f5891d119a 0x44436940f5912e 0x6dc3a88087011a)) (q (w 0x5d428e852119e6 0x25cc42889671356 0xfdc353873d1102 0x11e44088bdd05ee) (w 0x3b8a046c39508de 0x1f748138c5f1dae 0xcfc3538967093a 0x2342c084dd096a))) (q (q (w 0x40c46cb897f0c46 0xccc48e8cc7196a 0x3d45468fc312fe 0x22643e9408da086) (w 0x26f4264834f093a 0xfdc3a7873f0f3e 0xbdc2f385210a3a 0x11e4408863b17ba)) (q (w 0x4c64a9890708de 0x22640a5ce3913fd 0x141c3e980030886 0x41c24e8dbf0a0a) (w 0x280c1ba859904ba 0x1cf43a18a2d0ef2 0x257c1ca89510c46 0x18120b7c33f0662)))) (q (q (q (w 0xfdc17b8c5f1dae 0x12d426b833f02de 0x4c42c084d309ba 0x257c4758951072a) (w 0x25fc1999043011a 0x1ab432285590c46 0x23607a8a8d1f86 0x410c098c9a11179)) (q (w 0x225c04680f502df 0x5c67468a08811b 0x22406b851d1595 0xddc2f58599011e) (w 0x28243bc82d91406 0x1cfc3a189c5145a 0xe5413283f70e7a 0x24c64587948113))) (q (q (w 0x3345ed81c10132 0x1f74151824f16c2 0xbdc17e86430c16 0x11e423785590112) (w 0x25cc44087b508f6 0x1a9c4c388f5132a 0x20b40fd88f4811f 0x12ac04780d78d4e)) (q (w 0x24c6458784811f 0x2d841568bdb0132 0x182c3e982a3049e 0x22417b82fd0c86) (w 0x23ac4ab895103f6 0x254c438882312be 0x365c2378a8d011e 0x1c4c31387b52086))))) (q (q (q (q (w 0x160423c891d11ba 0x15647e185b31822 0x1bea047c08d01ea 0x22467982f702e2) (w 0x21444c3809104ca 0x1a9c4408973105a 0x5c66cb8cb50956 0xfcc16d83e30551)) (q (w 0x179c504873f0e32 0xbec08a81110c86 0x9940448a3705ee 0x255c4a883950122) (w 0x208c4ac895f108e 0x355c0b8895310e2 0x365c44b808f0666 0x1c4c31387b52086))) (q (q (w 0x11bc2ac891d11ba 0x16cc608858108f2 0x5bc07a8fc3011a 0x42c51b408981ea) (w 0x20340fb87bc811b 0x3d60938b88811f 0x383a0b8ca0507ed 0x1cf44e282d90122)) (q (w 0x1cd2130c39507ee 0x2f7c09842a385ee 0x2242bd82a9a086 0x2c143ed43039f86) (w 0x1df43a2873115d2 0xf6c10383310be2 0x15640c289971a02 0x61a1a7c3950f6a)))) (q (q (q (w 0x11c46580cd00e2 0x42c3ee88030432 0x98451b82f705fa 0x1ed4428898704ca) (w 0x3320c3c3951b46 0x11c25c88cb11a2 0x1f4c53887fb0432 0xbdc17e81070216)) (q (w 0x211c1328261146e 0xd3c0c386a712ae 0x15ec2bf839516ca 0x1ed47e18a2b17fe) (w 0x2248218cb51b46 0x15ec0b78a8d0606 0x61e44b8fc30112 0x3d245b281ef1c1d))) (q (q (w 0x15ec0c38a8d03b6 0x61e6ab8fc30112 0x241588dff06a1 0x3b0c2fa85fd0b2a) (w 0x28ac4b58279134e 0xa8c1308cb48607 0x1b0c2fa85e304ba 0xe32130c4390b1a)) (q (w 0x16341308b6513c2 0x1ed40019043112e 0x1e3400442618606 0x16cc60e86c31a06) (w 0x984821896b0262 0x15ec0c38a2b17fe 0x156454680891f86 0x236132808c8547)))))))) (q (q (q (q (q (q (w 0xd3e42889871006 0x255c423808d0ff5 0x410c44b834f0d4e 0xa8c3da8003073e) (w 0x16342bd855904c2 0x2a340c38a2b17fe 0x22130cfc30112 0x16cc7fa8c1d1f9a)) (q (w 0x1b0c4b583030136 0x21fc42442a39456 0x27f4151800308aa 0x2ffc2c6857b04c2) (w 0x22454681871456 0x37b2044cd571f86 0x1e8c60e8b3d0426 0xb943b341878d8a))) (q (q (w 0x61e3628187041e 0xf6c15b8195047d 0x98625c865307b2 0x35ac1fd815d07fd) (w 0x2e8c32f854d068e 0x3074690818704c2 0x39346d187a31426 0x22451588cd0d8a)) (q (w 0x37820aecfc3151a 0x8e20c3cde50de2 0x11e44558323063a 0x284c3178c1d0b02) (w 0x28ac46686c50b66 0x23340ae82a91f86 0x3f0c54680891456 0xa8e59c8b3c82bb)))) (q (q (q (w 0xf6a154c2171e6e 0x61c09e8653032a 0x142425c82a91c3e 0x10e47268bdf0ce6) (w 0x107458e8e07083e 0x3cdc59e42a99456 0x5d449d42e5842e 0x22cc77788430fee)) (q (w 0xd464948939103e 0x1a9c4608855069d 0xe6451b434f996a 0x255c3fd82650216) (w 0x383c1a788b712be 0x1ed40ed822906a2 0x107458e89790b4e 0xaa42d98c1d05ca))) (q (q (w 0x9842e2434f9456 0x39ac4a54261830e 0x984114874b0ebe 0x3074172834f0c5e) (w 0x237458e82a90b66 0x1b14515815d083a 0x5767e18089151a 0x9865b68f0506e5)) (q (w 0xaa625c86532011 0x4f42308b130bc1 0x194432985d3129e 0x2cf40ce8ce707b6) (w 0x15ec36281870cde 0x26d2172cbdf0872 0x232c1ff8a190586 0x15fc172821b16f6))))) (q (q (q (q (w 0xb965158bff13f2 0x1df439882611985 0x410c7078b650be2 0x9861fd838b1a8a) (w 0x171432986bb0c6e 0x16cc60e8b3d03b6 0x368c3da86c50662 0x5141918260869f)) (q (w 0x1ed41a784610d66 0x76c5158bff1b46 0x6741ed8331043e 0xb942d98c1d167a) (w 0x2a340ae857b13f2 0x37b42ac8fc30112 0x30742bd8b3d043e 0x2240ae82e50b66))) (q (q (w 0x1142130ca8d1f86 0x232c1ff8a190586 0x2ffc130821b16f6 0x224515815d0afe) (w 0x30320aecfc3151a 0x12d419f81450bee 0x8b41fc88110b02 0x9861a583cb1456)) (q (w 0xffc59e831701b5 0x1b0c1a583cb04c2 0x138a130c58d0b0a 0x27fc15583db00fa) (w 0x25ec1e482b70526 0x28ac18a83fb1af6 0x1ed2172cb3d03b6 0x1df44f282e513a6)))) (q (q (q (w 0x2d940ed822d071a 0x9842ca9043167a 0x3f0c54680890ab2 0x5742c685850d86) (w 0x3044389813084c3 0x28ac13085b32086 0x161446e86c31f86 0x35f450c413182ba)) (q (w 0xb9653a831704c3 0xd2e184830f0f7d 0x16541a5826107f5 0x28ac098800305ca) (w 0x1b0c7e18a8d0112 0x4c60ae858d0b0a 0x340c60e8e871ae1 0x1b0c18183170b66))) (q (q (w 0x28ac0988bff02ba 0x9867e18a8d0112 0x36e59e89b101b5 0xf22172c3230fd9) (w 0xcfc17283fb1d0e 0x36c0ce8ff107ba 0x2ffc0ae86c304c2 0x2a340448a2b0262)) (q (w 0x87c6f640db9f86 0x161406d8595167a 0x3f0c044813102ba 0xc3af8a1881b7) (w 0x4c406d821b16f6 0x16147e18089151a 0x14bc2c1408982ba 0x348426b8a1c81b7)))))) (q (q (q (q (w 0x36c3338a8d0263 0x34820aecfc30112 0x3f0c04486671426 0x3a54219426191ba) (w 0x22ec2698d208607 0x36c0ae853704c2 0x36e7e180890cce 0x4c62c286670261)) (q (w 0xac45dd82cb1af5 0x262c0018b590f7e 0x163421281310a6e 0x2a3406d86c30b0a) (w 0x36e7e180890cce 0x23340ca813d1a4d 0x4f2098c585042e 0x22ec3ce858d032a))) (q (q (w 0x237469088a109a6 0xf7467883ff0262 0xedc1df87170de2 0x30e452e869116b2) (w 0x28a435d8a2b08f2 0x2243338a8d01b6 0x6240d340db9f86 0x232c0a981550482)) (q (w 0x35ec00141319a4e 0x209c1a381310d86 0x37142d982cd14ee 0x17fc7c68de50de2) (w 0x28ac61c86910bf2 0x2ffc2bf857b0cce 0x28041ee41319456 0x4c41db87170de2)))) (q (q (q (w 0x3e345ab86910bfe 0x2eec5158bff1872 0x22433380db0afe 0x3312044cfc3151a) (w 0x14b45f38b9b11be 0xd145c585bf119a 0x4b45928de481b7 0x1764284864f184e)) (q (w 0x233429684390ce6 0x36c2dc85b31bbe 0x1b1450b8fc30aee 0x2c9206dca8d0112) (w 0xae40c78eb91b26 0x2f9c5cd806905ba 0x1b146d18ddf068a 0x4c67ea8be6825b))) (w 0x13944c181538c06 0x5560448a8d01b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,5132063721434457185073231388139673),(16,67103352702715123545047175),(19,9150512902143969075257),(30,1067455928105058472),(36,4888595568657619472939853511205009),(43,6899861494274374975636),(44,123315045737123898500702274),(45,106115153797167),(47,35893496777464856511355678580425244806),(48,76473745668175471400386712),(51,1071978770998067398),(55,73450139590326567721648266),(57,9664421904),(60,37222846517228018622968136861435986064),(65,927820694115704847),(68,8966113033551816966326),(70,255039526444008785631066185753),(71,5829873768003287654430),(75,16624574905800796888285198),(78,810742502202146832),(81,67708074110142646372671631),(90,136354341593271),(93,9335079442970366541992),(96,1523770),(106,14508844018486707319128078),(107,864776896872407073),(108,846853145309220565352855535686),(109,5030639288574975663057866386325696),(110,3579078225696647274521),(112,534854176828936409132123234440),(113,10551749296938616537105),(116,968376736571383955),(117,12550594707),(122,8191322730068368826510),(126,7121258451406152687760),(128,1523803),(137,7896048723000072126550),(139,106114483216529),(141,810742502202245148),(144,1966192),(146,8412557569709867106472),(150,41210997091620886388705497998507303068),(151,7158160953350030549130),(152,133603213631627),(156,623996741502682515503047737496),(159,564557181985426464443366473896),(160,963870386419859607),(162,1026919683100868776),(165,4929214851785857893864218459160710),(168,1121530463137374361),(169,41210997049530319483162011174656065622),(170,41210997066861481103194604735569592466),(171,869295344000442415),(173,15033909344),(183,16107962574),(184,6490960391267036498490452380942368),(187,711654509138894875),(188,1022417731935420554),(189,864776900026572833),(190,7637870891350187131015),(191,711654513233231905),(193,999886538987937931),(195,76473708774696118665003160),(201,130857454854339),(202,86871888846983),(204,13208332681419566997542),(205,134700644655253),(213,6862891406993494630427),(226,76170776086781144694358184),(255,1008911879848984609),(261,1013431976445862045),(279,7895891089862395871265),(281,133605830647955),(284,1026923531458674856),(286,873790146729820294),(287,873792345753075846),(288,873796743799586950),(289,124804368777350),(290,113643491624268673533354039),(291,14905419600110310195234),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(301,107214464712872),(303,66498483964537087903039633),(307,10847144907794660253702),(314,968374537145409671),(318,819750800968704134),(319,1035927981531660455),(320,68009198521701754792460426),(321,1035927981128999046),(324,139101979648157),(327,11843201539279130247199),(330,7969817691493806317718),(337,614090802155988457352766619792),(340,74055672537405790704877724),(341,589328374371474593181169139854),(342,6899798441129872670736),(343,59),(345,72844938756707060769087634),(348,95669055742090),(349,7600716159789227188321),(351,8412544060560386654376),(361,2064570),(367,71939498851661743459262635),(370,8892357570357997478059),(385,76473745663674068514472104),(404,12483428368),(405,594269253716565678909459382412),(409,1008911880251736097),(411,11289920815357093109778),(412,102816619602094),(416,69520134534379144305860742),(418,1094498968694874259),(420,837771247731761298),(422,1135030264353185839),(428,1135040159085330600),(438,1094498968627798194),(439,864774697848676383),(445,8892402600856377434251),(451,8486430102296889712670),(456,1396214294466838550),(461,11437823592292419944470),(462,72543814246069859320078369),(463,1116992773347090489),(464,1008893188151312417),(483,1116998273120780440),(485,1116994424628682904),(498,58035339139943329654644769),(500,1026919682966642856),(501,1094492919300546707),(502,12483493912),(503,9150269686874108518416),(504,1139534415682338973),(512,614091709994231467421266542739),(513,1085473625350676640),(514,188030850195478),(515,194621209395299),(517,1026942225639629000),(521,102815747006621),(522,8966144558197707735208),(525,864778000075071521),(530,139103590678684),(531,9150548933144977547322),(534,58034896418080613427060769),(536,12027736546106405347334),(539,134156727894211),(542,8523395679932774998166),(546,1035945575865450695),(547,1035941177416278150),(548,1035945575462789254),(551,139104597442741),(565,67405547493827958780666004),(566,13691871370),(569,1884262),(570,14832722075),(579,76472675203015411734609968),(580,15503966415),(581,113813011087502),(582,8855148803289835233310),(586,123314603015258981706301506),(592,1139544312495120556),(593,7084387477404552478753),(598,1139531663682134154),(600,8965959893569615552647),(601,1080963428250927248),(602,1139544310817661106),(603,73450729886136376067539078),(605,117661972979858),(606,130302598029450),(607,8191196629278802469009),(609,711654513232846881),(612,931043344219167655751412285492),(616,76473708756655881229623456),(620,455612715245090992391564951686),(633,36574286196933771584536624),(645,8191142586083274047633),(647,106114684543129),(649,15436062822),(660,1094501167650979986),(661,968387731083485319),(662,76472970819354333613318338),(666,8412692696941886718105),(669,8412728726838417309849),(670,16926990787607296603275286),(674,16242180192),(676,75264635291046463315312792),(682,8855446074959766888621),(690,138553498763357),(691,842274847291859101),(693,963853891262038105),(695,12550856874),(696,2515266406971510306941989988876316),(698,8412728729037172129949),(702,8818512056613516525702),(714,139104530333877),(726,932341339932188702),(727,1022413884181561479),(728,68614731585881716523352198),(729,1884387),(733,1094501718413795543),(739,76473524077542662844252320),(741,10552240204141474078742),(742,1080969473349263407),(744,1245208),(746,9187519004481060266153),(758,13208413748962376736809),(759,2271889873848535090615370251567138),(768,106114483200145),(770,98967590600794),(771,1117024664621465800),(772,1080992019110232232),(773,9150670557825929183400),(774,1117024664621220008),(780,75264524673627466696622253),(782,7896026205551489114135),(783,131957301805228),(784,138554371571884),(792,16107815009),(793,1042470036902331519248535846944),(804,1819518576525467666),(806,9799024774),(814,1094498969097773234),(817,14206428078128464511811598),(818,13724936101522781667380),(820,1179664),(826,8966135550998922846354),(827,8486466127797655748697),(828,134702188167317),(829,9298276039463032750258),(839,9187568552321285021865),(844,8855504605810728960144),(847,16040878247),(848,72846562074686396581355654),(850,1089973376486047912),(852,14508844018487257410519054),(855,58035339135439730027274273),(856,55616380669045303061651592),(858,130304678666394),(868,1860017436120989718),(869,14499438098204019736582),(870,14315123789751604543522),(871,2312442300355490579888528234397714),(872,122406174417886809864421391),(873,15089733908562725388294),(874,15089887040847405711394),(875,3449143),(876,58034269170230913495998497),(877,3514655),(878,3547439),(879,71939277553780504478728327),(882,8264843959342521901081),(884,5132063720829625326869245480001730),(885,3449113),(886,3514649),(887,3547417),(888,139104597442737),(889,282270278373146871828672757766),(890,1026919682631073959),(891,16107651184),(892,9150427321111833264248),(895,9187573042176412975271),(896,37222765357868766613652257921465188488),(897,14499591230488700059682),(898,8855473062466562695215),(899,14794739135668052885538),(900,837755296490446875),(901,3187015),(902,1004405532986228875),(904,6899884010621700358202),(905,5132063720829920483788770913091778),(906,702640713217318928),(907,1067478468093370536),(909,3481903),(912,3186995),(914,1040428282691272873),(915,3055923),(916,102815948316811),(917,2548015),(920,3547447),(921,1085463728873529489),(923,2515266397298923014271456770277404),(924,123709823377553),(925,80273610948709),(930,3547457),(931,716158662683549838),(932,932341341542989959),(934,3285347),(936,15052993570294320398402),(937,3318087),(938,9335169496821240537242),(939,711649014735487006),(940,139104530211029),(941,68917073752772812697968785),(942,2398328957001978265617),(943,106114617548960),(944,3481935),(945,132506990534832),(947,968380033428299918),(948,3449175),(949,3514711),(952,1139534415682609309),(953,1089951383434608731),(955,1085468127255675049),(956,3514721),(957,1080944184179867760),(959,702641815480746012),(960,1116972981198831736),(961,8892402621749917139120),(962,7158178958401818673286),(963,3383655),(964,3449191),(965,3481959),(967,8191322730618527293575),(968,596759038434490535833037562025),(969,8302012232500166361208),(970,80273610948714),(971,7416487435122425118868),(972,16980344949),(973,97318457401482),(977,16040878255),(979,3088737),(980,58035080944080237218766879),(984,122408203798455938494070850),(985,932356186828955787),(986,1425454),(987,1860035030454681622),(991,68915671611059932532818076),(992,134156727574675),(993,1094498968694833299),(997,869295344739156113),(998,11806208973589243494429),(1003,106115154485408),(1008,1139531664554606766),(1010,122060287959235),(1011,864778000343957537),(1016,626466576952150699860255367362),(1023,68917073721254765286408352),(1027,702645114417717281),(1029,16912678936),(1031,9150449851754151936057),(1032,1085498366912733360),(1033,932333094467477639),(1037,918831641232777354),(1045,8855279415932480438384),(1047,569514986882342018429739950214),(1048,1080980472493310064),(1050,9298023790048297885727),(1051,7896026202252887867535),(1052,1013412731167056011),(1054,534854175943384603354314457224),(1068,38219483530618670629929661365341126678),(1069,783706608773414958),(1070,702640711069343775),(1071,819735405792378934),(1072,1080950781651836958),(1074,864771402066083904),(1075,102816284000428),(1077,927821796849270862),(1078,1008911876761067551),(1079,963869287847886934),(1081,80273610948698),(1083,1008886590141939808),(1084,864777996384026657),(1085,6899884011172933025930),(1089,711654509071835169),(1091,86441553801710807428620317),(1092,1008911880251326497),(1093,10551947467966604615705),(1094,123708011577489),(1095,133605831188693),(1096,19647258425742143007178777),(1097,1008911880251195425),(1098,6715398548333900587023),(1099,1490998),(1101,1080987068757311552),(1105,810743601982406702),(1108,1040450275608092807),(1111,1121515067424448672),(1114,2515266397298923036788905084207132),(1122,7600923336367873310753),(1125,68916963040788673559994503),(1126,9335079445721964413122),(1132,299610809352780439751368302624),(1133,1080966174814625850),(1134,123160135016604),(1136,4316911943906366947368),(1137,864776896872398881),(1148,44131105699797611298676765),(1153,1013431976445862033),(1159,963870381855465495),(1160,1094498968627724434),(1164,1277980),(1166,229),(1167,711654513434574991),(1168,96723215973969593341706272),(1170,1139532215182966941),(1175,927840490828922958),(1179,1597531),(1184,8486322008206566809616),(1189,8966144543353965183130),(1200,132506654736553),(1201,1008905284121591904),(1205,8965991420966634496134),(1207,12886425664),(1208,125908511481958),(1212,132506252402863),(1217,8966158069546815512711),(1218,7121285487298574753916),(1220,8855473083357954695207),(1223,9298194954321929101383),(1225,8965991420967171367046),(1228,1139543211842576529),(1230,127008694263983),(1231,1022419931696963718),(1234,8264925050529462878257),(1235,1040455773166362759),(1236,11142049619144025038865),(1237,3383583),(1238,1445673074652561422),(1239,1445673074652561430),(1240,132504104575136),(1241,1445681871819456526),(1243,1013423729169260689),(1244,1292568830941724704),(1245,12550815771),(1246,3449209),(1247,299615645461891771489036132384),(1248,1445722008624889912),(1249,36574286156377732283760672),(1250,3383599),(1251,8412557569709195894923),(1252,13872496542763753201752),(1253,86441110935733452277014553),(1254,8892402629997260775591),(1255,3088695),(1256,1013431976445812881),(1258,1080990364070625377),(1259,1080950781651984414),(1260,3427974836415235819003942357270562),(1261,100617260703894),(1262,127008023109834),(1263,614090803816416130059610947782),(1265,1071978770997665931),(1266,3547423),(1267,11142297321521979711530),(1268,614076596982460083579682824349),(1269,12550856883),(1270,12550750235),(1271,11806425149669892284448),(1272,1080949679992873053),(1273,8781582520977380917383),(1274,96719821358681035907727392),(1275,68916963040788673358667911),(1277,7158178969948368552070),(1278,1008911880251637793),(1279,8965991420966902775942),(1281,11437526296992653131814),(1283,16617317571321613030285861654378921990),(1285,14206428078128464511844366),(1286,11179569179656989171726),(1287,10551974489564368805902),(1288,139104596893867),(1290,1139547611231568050),(1291,1094496219781619895),(1292,9334921798841869369497),(1293,1013431975439237273),(1295,963850593868234838),(1296,6862837357200896417807),(1297,707150362641645626),(1298,1139531664957218976),(1299,131951059886159),(1300,139104932995265),(1301,2072805),(1302,3383607),(1303,1445722008624758840),(1304,15435874395),(1305,19647073926779507122053142),(1306,1544765462205054998),(1307,195611453197918226425913270294),(1308,16980418780),(1309,279798327561762279809043578897),(1310,26599578080272879938953242),(1311,3383639),(1312,3088727),(1313,2547999),(1314,1292563332980850710),(1315,7896026205551691227270),(1316,102816283877515),(1317,12987052816778924843040),(1318,9150593972441799458873),(1319,8191286716664982528139),(1320,2089306092920087586909012038434833),(1322,589318098502007870482451636358),(1323,100616656593031),(1324,8191075032089131950227),(1325,8191196629828960985235),(1326,1139547611231617208),(1327,15973753047),(1328,869297544769192109),(1329,133606032556210),(1330,16309330098),(1331,12550815883),(1334,121508115734677),(1335,842260551895662682),(1337,932341340804694166),(1338,132504104665263),(1339,1139547611231699122),(1340,15503990991),(1342,127008023109774),(1343,1139547611231748312),(1344,127008828539079),(1346,1085494517078286505),(1347,123708011643033),(1349,26599578080260235488075790),(1350,186),(1351,1044962120432017583),(1352,130857387450534),(1353,13208413754460270542886),(1354,19647110820264355939139598),(1355,116560246309013),(1356,1008892084880662555),(1358,8781492448984833450123),(1359,14508844000472858901004302),(1362,16711983288),(1364,1085498366644265136),(1365,3481969),(1366,1040453573605965959),(1368,11806208971939372072977),(1370,55616823422433217888854151),(1372,1116998273120780461),(1375,1035927975893524519),(1376,12549775403),(1379,102816753819802),(1382,2028404384168011861222355525255174),(1383,13872496542762679066649),(1384,1080949679992332315),(1385,455616342022563348727372857480),(1387,19647258394225192691040270),(1388,4464580488031405129753),(1392,13872496542762075086873),(1393,108202661326189092844003375),(1395,299601136617913825975664427040),(1396,96718529974000387191210001),(1397,1080977169931124833),(1398,13872496541113814548536),(1402,1116999922856960055),(1404,279794095952431733781381193750),(1406,931037304349329544275680493600),(1407,1071952929991499918),(1409,132506990731465),(1412,8264825944947636494359),(1414,1080959577744744497),(1415,1080943079768596527),(1418,8412710712439907877058),(1420,1080969473349509184),(1422,8412728726839155589314),(1423,16175055055),(1424,16624574910307145563291670),(1425,9187505493132019597506),(1426,1116998273120706712),(1427,13872496542762007986201),(1432,1085489569880162502),(1436,8855306449626147848336),(1438,9150454355355659141272),(1439,8191075032088930558091),(1442,1094477526070509718),(1443,1094477526070542490),(1445,1080981564085100561),(1446,1049462423135264928),(1447,1013397337668722827),(1448,16106922063),(1449,1013412731167121555),(1450,12986944727638752886809),(1452,136905573990569),(1455,16107044971),(1456,8154384215269987958920),(1457,26599578134303431016529942),(1458,1835104),(1459,29319845722898681519357974),(1460,10551929440923711389721),(1461,1094498968359362743),(1462,16926990841650492131688462),(1464,1099011914909532372),(1465,36574286084320138514333728),(1466,1121528814340202672),(1468,10551947470165694996502),(1469,106115221397657),(1470,7626978365444732549724533231452185),(1471,134702725243050),(1474,1040449725517127830),(1475,932341341543014542),(1477,1099011914909311159),(1480,26599578080273431238426646),(1481,1396214294534086678),(1482,1292563883072307222),(1483,36573216146123571549315086),(1485,133603213631658),(1486,68915671624570731414888598),(1487,999917878962176135),(1489,569519521424225367597751271618),(1491,10551929453568162258970),(1492,1067476821644869837),(1493,2515308503280075497729613917339700),(1494,10588976081698453446681),(1499,1139547611231781084),(1501,139104933011692),(1503,9298276039463033012434),(1504,11437373169657520209951),(1506,102816283877533),(1508,1040450275608510671),(1510,1076448282543308939),(1511,10551893412126692425745),(1513,101167352135815),(1515,123709555335328),(1516,1013431975707648145),(1517,95669055742095),(1519,16175128798),(1520,972895731106177177),(1521,41210997066852412905024768521708699798),(1523,133603213631642),(1524,26599578134303431016529945),(1526,12618009843415447429145),(1527,71938244396500788295458962),(1528,13873091075089707499576),(1529,15201256648396795215928),(1531,76473745596115677668245698),(1535,9335079443521531822237),(1537,11806353092076122865689),(1538,1085494518957662409),(1540,132504104468625),(1541,9187550532427432255689),(1544,1139544311555875029),(1545,1139544311555596466),(1550,1139544311555645621),(1553,123616354638624696635285538),(1554,12618036865563303231567),(1555,1094477526137757862),(1556,2515308503280075497716417898545186),(1559,136902151168176),(1564,9187505488733838868674),(1566,9187505488733100589209),(1568,1121523865061171353),(1569,139104932823221),(1571,1089973926376145066),(1572,842273746773524627),(1573,1139547061408899245),(1575,7084346957107501006992),(1577,133603213615274),(1579,16980541549),(1580,10551785325185745502233),(1582,53199119357155448965939336),(1583,139104597450925),(1586,102816753819818),(1587,76473745663680668939780273),(1588,132504104665261),(1589,8191286701821508403345),(1590,123314123386407213708361757),(1591,36574286124867380446691360),(1594,10551929453568162258958),(1595,136902151168160),(1598,1950160347168391206),(1600,9187564043225576104141),(1602,1117015867454570701),(1604,106114684543133),(1605,1094477525197996179),(1608,138552827142230),(1611,9335169527061635563692),(1612,10588976097642378879001),(1613,8965991420965225054342),(1614,1099011914909589718),(1615,1085489570551292105),(1617,76473745596118427655225504),(1618,16926990841650492131713038),(1619,139104530170037),(1622,1117024664621359281),(1623,116009685147786),(1624,8191327264457945694343),(1625,7121262956105425625142),(1626,2031736),(1628,819734304602726454),(1629,1080963971429089297),(1630,1013428126947156118),(1631,1080963975791370294),(1632,1080987068085485585),(1635,12885647424),(1639,106114214731921),(1640,133605831155925),(1642,8892402596458196713614),(1644,69520872399639044158505094),(1645,15973671119),(1646,8781695141208057569449),(1647,1013412731167154318),(1648,113812742463647),(1649,106115020071065),(1650,106114483224721),(1651,133603213394067),(1652,16912924726),(1653,990879889489027212),(1654,139102986313901),(1655,999886538719502471),(1656,12550750355),(1657,10551947455322220896270),(1658,999912930018713742),(1660,8892294512816187121750),(1661,1080987066475610142),(1662,999912928475046027),(1665,139104395583661),(1667,873796744135131270),(1669,69521425950599287017750662),(1671,1080987065535692879),(1673,39549157744366023161490262293113553030),(1674,71939609680754869359984774),(1675,11806208973588706598929),(1676,968376734960574611),(1677,1040455773166624934),(1680,1139544861177446556),(1682,15369437304),(1683,1049460773398061206),(1684,1445686270402904102),(1687,963870386017198219),(1688,13873054991866326212696),(1689,8486511180284925698087),(1690,716156463526002778),(1691,139102986543277),(1692,1035947225669755014),(1693,9335174031210079281335),(1694,1121528814340243657),(1697,1080987069697228864),(1698,927828394320977935),(1699,16913268832),(1700,16913121358),(1703,16913006656),(1705,12617969311018801094687),(1706,1139542660073562272),(1707,1572928),(1709,138554572914785),(1710,26296202859679909463449614),(1711,16912728094),(1714,7600923336362504347663),(1715,1089970077414260850),(1716,71939498851661743459262606),(1718,8191142586633432539271),(1719,55012618834602977764950150),(1720,71939498793112749145948328),(1721,8855364977177434046561),(1723,133606032556246),(1724,102815747006603),(1725,8781523980229606236330),(1726,8781523980229606236333),(1727,589315982623528591054299447326),(1729,810742502202261534),(1733,824256600088977543),(1736,1008919579114733632),(1737,532370741000900062143799582873),(1739,67),(1740,1116998273120755879),(1744,1071958427885191337),(1745,16175055023),(1746,121510397894802),(1747,9003105604190109843602),(1749,1139544862183743626),(1752,102816082665626),(1754,8264857502583775559738),(1755,1013397337601654926),(1757,9003105614084372316335),(1759,1116976276981891161),(1762,131957301805227),(1763,788217355763310608),(1764,131955220938849),(1765,8191142586083341156487),(1766,123158389186577),(1773,102814673133707),(1774,999901932352168075),(1775,16175194339),(1776,9150454355355390812312),(1777,684626315781611544),(1778,139104597442732),(1779,1139542659536691372),(1782,131956429406352),(1786,9150404794861318774800),(1788,8781442908838773792903),(1789,1071953480082710663),(1792,1013431425616298014),(1799,1294366),(1803,12483543070),(1804,102265185329182),(1805,1117024664621260968),(1806,497712046973484638866670493838),(1808,1121502422369714342),(1809,9150404799260976144438),(1810,123709554942105),(1811,74959009283906837427200087),(1813,1117015867252736089),(1814,7896134288640320413774),(1819,106115221545133),(1822,68917073752778312739192985),(1824,1071984816164249742),(1826,8781650092015966339210),(1828,102816485163155),(1829,7158178969947227742342),(1830,15503966383),(1831,7121276478999942758446),(1832,564568668182836499153134264473),(1833,65288783476248604570755208),(1836,1094475325906346131),(1838,7084252339176946802713),(1842,106115221414045),(1844,1116991675178483832),(1848,711654513434615946),(1850,1121528811319910573),(1856,139104395952301),(1861,130304678707373),(1862,132506990280809),(1863,123709823770784),(1864,73450729886136926427553966),(1866,124806650757288),(1867,8412557571359201657000),(1869,8412526040113757872262),(1871,106115221545129),(1872,136902151102633),(1874,9150548930945954291766),(1875,13872496542763753201720),(1876,15101190319),(1878,8781650092014221738119),(1879,123615100178952994481725446),(1881,1085463728873414798),(1883,13023946315373113827416),(1884,1094477526137757831),(1885,68915671629080378624761991),(1886,139104328556725),(1887,1139547061408858292),(1890,8154186046991450128522),(1893,828762948696760467),(1894,9335169527057609007277),(1898,1040432681274720431),(1900,1085498367583723689),(1902,1013416030842986649),(1903,1076490618572988554),(1905,98967590600810),(1906,824254950418882710),(1907,102816082665619),(1908,1026919682631098536),(1911,8486430115490425069607),(1913,85765866643483),(1914,10552240204141474078734),(1917,16175186149),(1918,1139547611231748280),(1919,1008919573410086987),(1921,963870386016215063),(1925,9150620988537844391975),(1926,11437373169657520111647),(1927,106114684543121),(1929,8191075032088930541703),(1931,7932973744041330139274),(1933,23878056036510077672480790),(1934,15033172027),(1936,16711983320),(1937,8855301948225745174700),(1938,8302030247994227081244),(1939,106114617442449),(1940,123708011569297),(1941,71937986182620551457398957),(1942,138555110088899),(1945,1099011913835569335),(1946,1076485117055426698),(1948,14362820694),(1951,8781442908838773768327),(1952,6457081089160232771719),(1953,7895918079570966880271),(1954,8301877102517555536017),(1955,4503224818710384533219968612876374),(1956,8191228169869826711709),(1958,549710062132237186417149263902),(1963,8191318186330660544543),(1966,1035927981732978822),(1967,106114684526745),(1968,1071953480082833423),(1969,7896075754493575372886),(1970,7895994680903249608720),(1971,1085498367583789232),(1975,68917073743771113484451993),(1977,596759038434490535833037570217),(1978,5132046388762639221249806469300393),(1979,1139534415682314393),(1980,1121528814339956912),(1981,139104933011676),(1983,123708011618457),(1986,1085495067438227601),(1987,1292559484488859662),(1989,139104060121269),(1993,1139547611030003884),(1995,1013431976714248337),(1996,16913465464),(2002,102816082534539),(2003,102816216883354),(2004,1071984270166507591),(2006,10588822942266880737311),(2009,242),(2014,26296202859679909463449626),(2017,252),(2018,932341341543014539),(2023,1071952929924194439),(2030,5756032719373581115408),(2033,9150233632238566301712),(2036,871584749912597875665628561425),(2038,463043373625888188816462962702),(2040,995398333932773533),(2042,8781492448434943303822),(2043,279800745413397015364444094489),(2044,3691789782859409328379071029248014),(2047,10551893420373096783894),(2052,842270997457633426),(2053,136904835883177),(2054,16913186902),(2058,9335174031210079502548),(2062,1753174),(2070,9335115457474271305909),(2081,1687630),(2082,16980582636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574681 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x554317827502a5 0x4b4362834309ca 0x4b60448a8d01b6 0xd142d885d71a15) (w 0x3420084b9023e 0x1b1406d812d000e 0x3e2c3df40db8112 0x92a096c30d1daa)) (q (w 0x1efc53383cd07d6 0x17dc0968003205a 0x2044389863b1306 0x16143618a170686) (w 0x2f8a096c4790b1a 0x4cc0c741538686 0x40b40988c9b02a6 0x11e42c68983003e))) (q (q (w 0x7e50b85850b02 0xd145f38131031d 0x1604096801f0b66 0x16142c6842511ba) (w 0x2a3450b8fc301b6 0xc465401f8112 0x3ae421482b9164a 0x2e6c515813104ea)) (q (w 0x7c2bf857b1326 0x3f0c5468343142e 0x2d4044401f8112 0x153428340db803e) (w 0xeac2d985db025b 0x3a409983451892 0x348446e90090552 0x171a074ca170686)))) (q (q (q (w 0x3a47f884d10806 0x7c06d85850b1a 0x22454683431f86 0x260c0988242803f) (w 0x199c79984b91a76 0x2eea06dcd3b0b66 0x36c54640e988f2 0x7e7e18089003e)) (q (w 0x7c044c9371211 0x23e42e808e803f 0xe2413a8133047d 0x4ce15587b481b7) (w 0x10a40a9c40f086d 0x28e45db86670c2a 0x5763b584ea82ab 0x986781861d1075))) (q (q (w 0x2a2a028c0510069 0xa6420a42758122 0xb2c34886970cd6 0x3c847bc8d3d0bfe) (w 0x16e46ef88cd1646 0x54c2b9857716e2 0x17fc46642a98cce 0xaa42978f210d22)) (q (w 0x210a154c66702a6 0xb7649388b31aba 0x25144278d5d117d 0xd2e0158282868b) (w 0xd3e1de83b71ae1 0x6ae0db8b790355 0x1f421a8cfdd0fa5 0x2040dd438d9e86))))) (q (q (q (q (w 0x6a603881a8877b 0xfae28f85230ea1 0x345a200c5750b51 0x32c2201c173135a) (w 0x1822212c58b0276 0x189c66a44339a4e 0x112e7c381ba886f 0x188c5ba445180fe)) (q (w 0x61410381d288ab 0x10f62c5843c840f 0x4240a680cf036d 0x42605e81a6819f) (w 0x1882237ce510b49 0x1184066864300ea 0x82c2bd857508c6 0xfc2105cbd90e72))) (q (q (w 0x26f45f8446183b6 0x22d41fa447b8df6 0x1c6c39e82d907ee 0x6e435486fd1356) (w 0xcda240c2ff0122 0x3dba255c6650e4e 0x83c0e944d1844e 0x138e18089a889bb)) (q (w 0x3ccc3d183670555 0x2547fa451d96d6 0x1d240548240812b 0x14863db87a48a3f) (w 0x1792291c54b1751 0x2bfc007454b8c56 0x122a2c1c2b71b62 0x62c2c8447588ea)))) (q (q (q (w 0x1f404881328b63 0x5cc7de41338d86 0x10ac5c84173866a 0x18ec14e863e866b) (w 0x3c0048d128b8b 0x174e6328c468b8f 0x17c62f986230325 0x24122fac39f101d)) (q (w 0x5400b45ff8fca 0x233469046038022 0x6ac469460997fe 0xc346be41ab8b96) (w 0x28ca307c6270b97 0x2242308c10b03ce 0x57c200461d83ce 0x57e03a80cd008e))) (q (q (w 0x10062d4850d090d 0xbca013c02711cd 0x2da2243c6c31ad2 0x161c821462183ce) (w 0xd0c765806e8c9f 0x19ce1d48e9e80df 0x38dc339813f07f5 0x1642339c259027f)) (q (w 0x3d9442246b3950e 0x1fe2363c1e103ee 0x7c4474893f1efe 0x3d32370c1f703f2) (w 0x1c660ed89051eae 0x1c7e04d803f0195 0x1c7c50f81131c91 0x1ac2393c3191f4a)))))) (q (q (q (q (q (w 0x287c77480450542 0x35ec393860f1c96 0x19044a189051f4a 0xc6438f81130c4e) (w 0x2d4c11f46b183b6 0x24fc4228eb3153a 0x20840fd81e10d8e 0x241479388e90d62)) (q (w 0x76c18c871f0c4e 0x3d1442246b19e72 0x7cc0f3893f1042 0x302447446c78402) (w 0x1ac43fc81db0d8e 0x76c60446b19e72 0x21142c4820a8d8f 0x7cc0f3893f1042))) (q (q (w 0x76c4a189050402 0x1d6a105c6c711d2 0x12fc50f47278b12 0x1c9c0018cef0306) (w 0x219a0c1c943120a 0xa84437872786be 0x1b0c001815f0c82 0x24140c188451eae)) (q (w 0x3ce435881db1286 0x82c3fc86c711d2 0x1e0c5e68a1e8e6b 0x2d4c2d38cef02b2) (w 0x24fc42285890e72 0x1cd441081fb03c2 0x23a479c81db120a 0x56610587f90d8e)))) (q (q (q (w 0x2d4c6778839143d 0x1cd649f88450b12 0x23a479c81fb03c2 0x376c06447418d8e) (w 0x15d4268474b80e2 0x324065847d008e 0x44c3a580b68193 0xc06485870306)) (q (w 0x14ea3a7c9051286 0xa4066816908fa 0x18fc064874f007e 0x21147ab86c30006) (w 0x5643a088210306 0x250c482820b0ff2 0x23a479c86b103b6 0x166c0b140c98d8e))) (q (q (w 0xfc05e80290362 0x394c0d18ac682b3 0x82e03b853b09a2 0x3fc01f8159018a) (w 0x69c05f820a82b3 0x1fe407f81590226 0x24142c4884503ce 0x1b1c47481db1286)) (q (w 0x1c6479c80c919f2 0x2fe79c86c711d2 0x7bc3fc81831089 0x1ac405f893f0402) (w 0x2fe36388e91e72 0x20840f987410ff1 0x2fe36388e9017e 0x33943e587d710dd))))) (q (q (q (q (w 0x26406240c983b6 0x62c25e8463143e 0x1af41ed8ddd119a 0x250c09c86bb1206) (w 0xedc1b3835f076a 0x76c79c858907fa 0x6140844139920a 0xd941ff813919be)) (q (w 0x4260ed8f3907fa 0x4e649e83f11921 0x4e4327809101a9 0x2b1c0b68c65054e) (w 0x211413081dd1042 0xc5444e82f70212 0xff41da87f907fe 0x32606481db1e72))) (q (q (w 0x7a441085671089 0x1fe4064893f03ea 0x3ce40ed83fd076a 0x21bc19083fe8193) (w 0x3260ed8ce50192 0x7ec0f087350ff1 0x3244748f3903e6 0x2640758a1e81ab)) (q (w 0x162466f8b4f040e 0x26606a88211e72 0x4262cd825f0a75 0x134209cc57904bd) (w 0x3e409c8943120a 0x11c07581628273 0x42479c81390aea 0x79c3fc8a1f01f2)))) (q (q (q (w 0x250c0ed80d51042 0x2644228f57120a 0x69a07cc0c911d2 0x354410807103b6) (w 0xa6c6ed80c48273 0x4e407f886f0e96 0x76c07c80710e52 0x1fe406a88211e72)) (q (w 0x23a404c884503ce 0x6b441040718192 0x3c8a07cc1db01aa 0x3c940b483dd0586) (w 0x33404d802901f2 0x3ce405f81db018a 0x79c3fc8071007e 0x3244748099108a))) (q (q (w 0x69426840f981aa 0x250c48280f900ee 0x79c3fc80d51042 0x3244748099108a) (w 0x21bc14c80ca81f3 0x5ac0b18ac70052 0xfc07c80570212 0x3d5c0f387f900e2)) (q (w 0x250c4828099108a 0x3244748f3903b6 0x6c202bc0d51042 0x250c48284d100ee) (w 0x21140f387f903b6 0x208402b88e9030a 0x1c60648f3901aa 0x68c0b180290189))))))) (q (q (q (q (q (q (w 0xfc0ed80711e4a 0x61442281e70ff2 0x208402b811311d2 0x1c60648f3901aa) (w 0x178c4a284011921 0xbdc2a1894d195a 0x3342d4802d0056 0x1c40cf81a1018a)) (q (w 0x79c36187f9007e 0x614422893d1eae 0x25240ed80570226 0x3244748f39017e) (w 0x392a02bc0d51042 0x61404f81d10246 0x7bc3fc88450306 0x208402b893f0402))) (q (q (w 0x32479c88e901aa 0x3d1a02bc1db120a 0x7b442281db0e8e 0x7e44108f630006) (w 0x8bc3e8820311d2 0x3ce2038c057127e 0x287c031806507ba 0x3d8c0018a5900e2)) (q (w 0x7e441081ed108a 0x8bc3e8820311d2 0x1c60ed8057127e 0x48c26e81851e71) (w 0x21147b1800300e2 0x8bc0f688e91042 0x1f4449f820303f2 0x3c942d2407180ae)))) (q (q (q (w 0x169c0c8807103b6 0x2d2a04cc07103b6 0x2fe1dd886f063a 0x23a46718f5f16f6) (w 0x161c422892703d6 0x15c3e880990b12 0x3dfc05f409980e2 0x15c3e883ff07fa)) (q (w 0x204c0ed892700e2 0x7dc0ef88e9108a 0x1f440ed80991042 0x3c4c66f409980ae) (w 0x2d205fc589030a 0x2fc79c40c998ee 0x76c03881e5108a 0x2643fc81f11042))) (q (q (w 0x32204cc0570fa2 0x104c42240bf83b6 0xfa40f881e51042 0x250c1df83b70ff2) (w 0xa6479c80570fa2 0x3260ed83ff07fa 0x76c52d8d79143d 0xf7206acf390132)) (q (w 0x21140ef88210226 0x250c59e83e901aa 0x3ce404c80570fa2 0xffc1fe8299017e) (w 0x50a064c0c903b6 0x44c42281d301fa 0x1b843fc882103ca 0x76c1fe80c9076a))))) (q (q (q (q (w 0x3ce404c80570fa2 0xfa41ee40bf817e 0x2dec08982990193 0x338c7af8f391286) (w 0x77c0f288210ff2 0x1f4405f8589108a 0x26604c807100ae 0x2084422858908dd)) (q (w 0x7f40fb81eb0ff2 0x1f44038809911d2 0x250c48281db00ae 0x1c62af859880af) (w 0x18ca04cc73d13dd 0x41205fc6fb1356 0x173c34840d589be 0xac41848d7a81f3))) (q (q (w 0x426114800281fb 0xbfc4f780911365 0x4e607884ba8227 0xbba0a1c33f06d9) (w 0x29720acc2f10696 0x16240014183987a 0x6962a089d08347 0x174a0d3cf97119a)) (q (w 0x6b616182cb1776 0x3e4a0e8c2790e91 0x2dfc35d41f184aa 0x7e67b388cc83eb) (w 0x11ba0fdc28d0bdd 0x179c4e14207843a 0x82e31f863b05ee 0x1af432d87c11b49)))) (q (q (q (w 0xcfc117c66f043b 0x1f0419f8da684bf 0x197c11984ba85df 0x4e21f8c3db0697) (w 0x954433413989a6 0x243c0de4401867e 0x27d4475446f908e 0x231c57688be89bb)) (q (w 0x1cf43d28b7c89bf 0x36434e86648a83 0x1d9427384c50c8e 0x126424a40d98f42) (w 0xff414c83e8892b 0x2bfc141449987fe 0xd6c566428385ea 0x53414580190582))) (q (q (w 0x6ec0a783f7019e 0x17d41308a948033 0x124422d840a86b7 0x18b449a445b891e) (w 0x1f7c03f8081114e 0x123e10b822b10a6 0x325a273c1e10f99 0x641f945439d7a)) (q (w 0x157e2548be88033 0x2daa2b3c9af07e5 0x309c13b8caf0b66 0x220c4754575856e) (w 0x169e35588168af3 0x15e426e45a99046 0x3dfc3df44dd91a6 0xdbe1b788ec8b9f)))))) (q (q (q (q (q (w 0x123216ac2ff05a9 0x1b744f282d70376 0x1ee41cc87e2891b 0x1a0c32584e88ba7) (w 0x316437d89bd0ed2 0x17be28d810b1f7a 0x19ca01dc28b0075 0xc24795428b8746)) (q (w 0x2b5a319c6c31c6e 0xfd21e9c6a907a6 0xf4c1e883d5135a 0x17403d43d18122) (w 0xf4617f83d087a7 0x8247328ac70931 0x2b9a104c18507ba 0x191e19883d5872a))) (q (q (w 0x2dea077c0ef123d 0x79c652464b930a 0x118c58a46738726 0x22da231c16102ca) (w 0xfdc1c583930702 0xbf416b89c50e7a 0xab40e482a70056 0x1f41ed83d914de)) (q (w 0x20c5568956855b 0x1cf44e282d713ce 0xe0651f8bec8107 0x1a460f48dbf16cd) (w 0x2542105c3950415 0x1aa62bc88790af6 0xdda358c5870005 0x7ac07146c78726)))) (q (q (q (w 0x1b76186814481c7 0x9d621781e904e9 0x213c4b281e91001 0xdbe0f3836e8dc3) (w 0x1c6620d87fd1092 0x2002394c46d0915 0x213c4a2896501ba 0x15dc69b473592ae)) (q (w 0x27f40c481a88e83 0x328a0d4c1db0666 0x43449f47478b0e 0xa2c13482be821b) (w 0x21dc02d885a8517 0x2f4c1458a6701d6 0x3494145ca61070a 0x27ac33e83ad1c42))) (q (q (w 0xd361a687b4857f 0xa2e4f5828b0705 0x298412982590389 0xa2c2df85bd0d76) (w 0x1aec1ac41c593d6 0x16fc12b85bd1716 0x7141d483a30b72 0xe8c31981248517)) (q (w 0x16c72743598752 0x18ce1d483a312c6 0x12640e181571a8d 0xa2c1ec83a307b6) (w 0x198a3a5c1c513d6 0x176c03e8507021a 0x2d141a08b6104ba 0x153402780f10466))))) (q (q (q (q (w 0x4024738822d032a 0x19b47f888dd0b02 0x299c35d8ebf0d7e 0x76c16182c7054e) (w 0x70c42483ab0ffa 0xea41d183db0932 0xa2c1ac863307b2 0x1d2c15f81c513d6)) (q (w 0xf6424c81c302ae 0x27ac1d1828b07b6 0xa2c1ac87b5038a 0x7a086c9eb038a) (w 0x2a320abc6c319b6 0x6dc42b41c5821a 0xa4c5638ee88517 0xd0608784ea857f))) (q (q (w 0x163c36243598a2e 0x3aa40e286c48747 0x13e469c43ab8c5a 0x269454f884889f3) (w 0x199c37845db92d2 0x38dc0f8892e8c67 0x107423641f1875a 0x1fc1f7838c8e97)) (q (w 0x169464f88cc871b 0xfbe3128efb17ae 0x7c20e2c64f0389 0x4341d580b51d42) (w 0x3a442a241f1951a 0xeb4617892b0912 0x2a3408680b500b6 0x4fc1a681f10f6a)))) (q (q (q (w 0x43405a83ad154a 0x2a9409f41f1951a 0x193c54680b5075a 0x193c05a413f83e2) (w 0x27ac71041f183e2 0xeae4f58a8c869b 0x4fc1d58a6110cd 0x4fe54681f1075a)) (q (w 0x4fc51486251a91 0x1b142cf810c83e3 0x31dc1d686ff03e2 0x2a3409f8e75069a) (w 0x3a6c53a8338821b 0x39d475d810d0d1e 0x2a341d68aa5069a 0x71405a410d827e))) (q (q (w 0x1894821410d821a 0xc45a2413f8d8a 0xac25841c58066 0x7c674a8a628057) (w 0x8fc121840d16d5 0xd365cd80eb0673 0x8cc3d185d9096d 0x1c075838917ce)) (q (w 0x1a7c36243ab8686 0x6521d6c3430712 0x27dc6c986bf0afe 0x109434683cd0cf6) (w 0x2e6c38b862f0cea 0x1b141d581c504f6 0x16fc1c4829317ce 0xd0c1c2865906ce)))))))) (q (q (q (q (q (q (q (w 0x1094098823c884b 0x1b141d5813f021a 0xeb45b5840d0712 0xba45cd43ad8686) (w 0x1b141a18389075a 0xeb6314852885d3 0x1b141a187a306d9 0xba4098834d0276)) (q (w 0xeac1a183ac86db 0x26e431043ab8276 0x1fdc49382ff03ce 0xeac49a88e71086) (w 0x4d41c5836d0f6a 0xd3475c81290276 0xba45f3813102da 0x4fe086813f0d8a))) (q (q (w 0x2582174c9c113dd 0x954623436d8626 0xeb628a89c88757 0x10966e283ab0c3d) (w 0x292a258cd2913dd 0x27ac1c144b78ab2 0x1af2137c26f0762 0x90c4c18fc305de)) (q (w 0xd9c5c587c10b66 0xe12294cfb30262 0x219c29485458aea 0x14a612a8fb31736) (w 0x15d64a3856b09d1 0xac0f3855f0a39 0xd344a3856b10a2 0x36c4ca8803025e)))) (q (q (q (w 0xec41d788f5168a 0x151477183a904d2 0x14a448b89750562 0x2f9c0b68b9b0262) (w 0x2eec7e140db9f66 0x259a1d4cfb3079a 0xea402d84990502 0x3ac097834d0252)) (q (w 0x4c45f3891712ea 0x282a02dcfb31736 0x43424c809103b6 0x1d8c499410d854e) (w 0xb5416d89910122 0x24cc3b18990825f 0x283439e809113de 0x1f72097c12f138a))) (q (q (w 0x7ac401882d02be 0x76c43681e703c2 0xe2c48b8975025e 0x5b44ba810d11ea) (w 0x4c43cd82a717ce 0xb1c02d8b4504ba 0x1ed4433824f1736 0x4be7d9852901b6)) (q (w 0x364c2c680b50799 0x2eec13d85b31222 0x21440c58fc30672 0x14a402d8b45025e) (w 0x93c3da813117ce 0x2e6c06d8867058e 0xd341c2405b9f66 0x3ecc098805b1d72))))) (q (q (q (q (w 0x36e098834c80b7 0x4be7d98eb9070a 0x211c47585790acd 0x18e470d861e82bf) (w 0xbbc2d78a8f0d82 0x304c1d382b90b66 0x4bc12882550cde 0x3ecc01581c5000a)) (q (w 0xa640f882aa838b 0x16bc488427b85c2 0x4bc1bf82b904f6 0x3ecc0158007000a) (w 0x15bc09d8fc3038a 0x126476286be8057 0xac12b82c7164a 0x4a40038005025e))) (q (q (w 0x4ec7e181c5026a 0x16f438b402b8ade 0xac1378bbb0253 0x15bc7d98fc3038a) (w 0xae7d98be70276 0x36a09ac1f11dd1 0xf32015cfb30056 0x3fb206dcc1d14ee)) (q (w 0x1ac41e6413b8122 0x9545dd813f2086 0x1ed415c82c70276 0x1a4153884704ba) (w 0x2d141498fc31736 0x3ecc0158be7025e 0x304a09dc05b0d4e 0xac413b81350b66)))) (q (q (q (w 0x3ecc0158b450526 0x1afa0e2cfc3025e 0xae4163813b0d52 0x2e6c0e28be700d2) (w 0x3ecc02d86a71f86 0xae43da8255021a 0x25545cd8069038a 0x97402d86a7108e)) (q (w 0xac5f3816d168a 0x2d406d405b9f66 0x244453b8d930b1a 0x6340c58b9b02f2) (w 0x2f9c1498fc300b6 0x3ecc097802b168a 0x77c3e4402b951a 0x16e0478819107e))) (q (q (w 0x2222047c0d711c5 0x23c5e288790d4e 0x1e5205aca8d0b26 0xf44338ceb1f9e) (w 0x1d0403b86c314ce 0x200c3ee84d1034e 0x1af40f381eb0cde 0x2f142bd86bf10a2)) (q (w 0x25d454681db1f66 0x16240d3403d922e 0x7dc42888030fba 0xf441681e103e6) (w 0x2d944ba891711ea 0x69c3e9403d816a 0x16240f981f70ba2 0x255448485791046)))))) (q (q (q (q (q (w 0xc4438f40d791d6 0x1c5c2e887d310ce 0x7ac3378a23058e 0x1af41ed83d903ce) (w 0x2f142bd86bf108e 0x1a9c4aa88eb01ae 0x3ecc05a8b65007a 0xf654683cf03b6)) (q (w 0x1e6c24c83171aa9 0xffc51583db00d2 0x2a340ed803d07b2 0x149c3c9403d9f86) (w 0x35e313837a816b 0x100206dc6670cad 0x5241b7410d8c4e 0x4ee0ab8c9c825f))) (q (q (w 0x3d20bcc6231db1 0x81452c40f58b1a 0x7c63158cdc838b 0x232a137c5b91aed) (w 0x17c43074281883a 0xb862c383ee85b7 0x171a1a6c7e51745 0x188c0fc436f84b6)) (q (w 0xdee0f0840283f3 0x1c9a0fdc5b503f5 0x6cc1c6437f84aa 0x3760f480dc870b) (w 0x160a024c41f0091 0x19741f8438d831a 0x5260a48690874f 0x12021d4c6e10e69)))) (q (q (q (w 0xc427c43af87a2 0xa0621082808763 0xe321e8c1eb1475 0x2384341438d814a) (w 0xed400443ef89d2 0x198432d43b58776 0x15d440184a9164e 0xfc64ca84e51f66)) (q (w 0x100631680af1e7d 0x181a201c1231b95 0x3cd43624481883a 0x1e8c48844d194ee) (w 0x19bc14d813489f3 0x12a4215865b006a 0x1f2228ecbed06b2 0xc5c18c8f7b1242))) (q (q (w 0x16640908559093a 0x28fc3a287750936 0xac417b851d0eda 0x145c13c82f505e6) (w 0x2d9482185b30486 0x73444b81cb1222 0xf401585890b1e 0x13e42e8818d1f86)) (q (w 0x3ecc27283db0316 0x133c06884aa8a3b 0x2b840a6837506ae 0x1bbc28d810f0732) (w 0x28fc3d2876d0e62 0xbcc14e813481a3 0x2ac13c85e30cde 0x3ecc3ca89870cb6))))) (q (q (q (q (w 0x19bc20a44ab9f86 0x2ac32d85af053a 0x29bc13c85e50bc6 0x12ac353895512ae) (w 0x12a46709043085e 0x34427584e90856 0xac42688cb50a36 0x3f0c356803d0c8a)) (q (w 0x62c27c818d079e 0x225c0878fb309ca 0x1a9c3ca44ab8056 0x147425583d8899f) (w 0x332255c3db0ba2 0x1f7401b8b65042a 0x1de4574814f16aa 0x1eb43d587450dde))) (q (q (w 0xfec1f8854f1aae 0x146c1cc80d10aea 0xb1c5dd8cb50796 0xf643cd82b9058a) (w 0xf47d986450d4e 0xf3c2728fc30d5a 0x225c08784ab0f6a 0xfc60c685d10056)) (q (w 0x53c3e98037018d 0x1eb43a286ef15d2 0xab432d86610d06 0xfec2748d570952) (w 0xf2c28d839901a2 0xb141638bbb196a 0x3ecc322879b0572 0x1ed41e786ad007a)))) (q (q (q (w 0xac44b810f0956 0xfc47e1818d0ba2 0x29ba01bc3db07b2 0x1af2156c18b099e) (w 0x19841f8c65b0272 0x1a9c416856118de 0xe547e1803d1f66 0x12ae65a802b112e)) (q (w 0xfc67e183f11f65 0x15a42b684a513b1 0x31bc77483e707c6 0xfc4330866f16e6) (w 0x241c4a988230fa6 0xe54255895510e2 0x83c5b28d570a2a 0xab40558d6d1b6e))) (q (q (w 0x139401e850b07b6 0xac44b8037178a 0xac415b84d1196a 0x133a252cfb31f86) (w 0x129408e8d350246 0x2ad2252c037056e 0x2ac158813504f6 0x9ec33783f084f7)) (q (w 0x16bc7e18bc50386 0x16cc13c83d90156 0xf6c7d980071222 0x13941ec84a5006e) (w 0x9ec15683da84f7 0x410a13dc3d9056e 0x2ba4041849d015a 0x145425587d305fa))))))) (q (q (q (q (q (q (w 0x225c5e284e5007a 0xab467787b50056 0x9ec0d183db031a 0x3892041ccb5006e) (w 0x20c5b287410a76 0x634156800b10ce 0x2eec01b827b07b6 0x355a041cfc31f66)) (q (w 0x219c16380830a1e 0x9ec01b8fb314ca 0xb0c4334037854e 0x2a341ec803704f6) (w 0x20e2f48ad8806f 0x18cc1ff41a384ca 0x113a13dcfb31452 0x1264433866f062e))) (q (q (w 0xf6451583ff0586 0xfc67e18fb3151a 0x2d94227c51518dd 0x15642ce84a5996a) (w 0xf2c11484a48957 0xe2c2558e4d10ce 0xfc401e802b07f6 0x15642d986670cc2)) (q (w 0x3f0c7d984e5043a 0x1e6c79a82de87e3 0x3ca42d842df8586 0xb424282490166) (w 0xa8436284870bc6 0x4a476f88670526 0xfec1f886bf058e 0xdc20785b305be)))) (q (q (q (w 0xf641ed80691456 0x3ecc272821d0cde 0x19b41ed834b1f86 0x3ecc7e184e5043a) (w 0x8c40b5434b951a 0x10a407486bc87e3 0xf6a074c6670bf2 0x199c27286bd0272)) (q (w 0x32d47d98fc3151a 0x129450a8cb4894b 0x18f2252cfc31f66 0x3a0474a85f70626) (w 0xd4c0fd44ab8c2a 0x1a0434183f308b2 0xbe417f89bd0e7a 0x357437d89ab046a))) (q (q (w 0x2447ff8a37152a 0x170c21844cf8232 0x134406f84ec89a3 0x15400e86f289a3) (w 0x2e9c7868bc107c6 0x279439883f318ea 0x4268401d8e8a 0x1e8439084c9066e)) (q (w 0x91c36a86cd0ea6 0xfdc143835307ce 0x1cf47868bc107e6 0x46437d89ab0dae) (w 0xa1c1f744c9872a 0xfdc28c83e709a3 0x1eb439e84c907e6 0x3ef429e89ab0eda))))) (q (q (q (q (w 0xe540ba8887003a 0xa1c39b44f98232 0xb061fb83530582 0x2e9c4d5873d07e6) (w 0xd4e08c8fbd0a7a 0x191427c850b9376 0x3f0c356803d1f66 0x225c1ca8a8d079e)) (q (w 0x12941a58d570056 0x25cc44080371c1e 0x142a27cc6a7122a 0xf3c7e186ad007a) (w 0xd2c6ab8395151a 0x225c01b8e0f094a 0x25cc440850f8056 0x12bc2ab451d8d4e))) (q (q (w 0x1ec419b856308d2 0x1c1c12383ef0e46 0xfdc1f183e7050e 0x1dbc3d6873d07e6) (w 0x3ef429e89ab0eda 0x14740ba8887003a 0x22044b9891509f2 0xf47d986450d4e)) (q (w 0x355c1ca8a8d079e 0x383c08c84a50696 0x91e0158897006e 0x13b421784cf04cd) (w 0x199419b800101be 0x1e84391870f0a22 0x1b54383870307de 0x26ac39e83f7050e)))) (q (q (q (w 0x14f45d383e307ce 0x21c408c815f1f7a 0x1eb43b6819112a6 0xfbe1ca8907003a) (w 0x11a60b683db1519 0xf47d9864507de 0x2a341e78fc30d5a 0xd2c6ab802b112e)) (q (w 0x91c01b8e0f094a 0x3f0c356803d0a16 0x355c1ca8a8d079e 0xdc70784a50696) (w 0x254c438802b112e 0x21c428743ef848e 0xfda267c24712a6 0x132439e851909a2))) (q (q (w 0x14f45d383e71356 0x1eb4234815f1f7a 0x133c0c8801d0eda 0x21c4483895307de) (w 0xe547078119048e 0xf3c25288971aae 0xac01b834b151a 0x1ab401e8fb30c8a)) (q (w 0x26743da40379f86 0x7ec2cc89ef16ca 0x19942e084110996 0x1b5432c87a10b66) (w 0x1a1c341828d0cc2 0x1ab432287750f4a 0x3ecc01b901d1f86 0x40220afc03d07ee)))))) (q (q (q (q (q (w 0x16cc32f8a8d0972 0xdcc16882670b82 0x191438186cf0e1e 0x91e7d98037203a) (w 0x2a34206860f0c09 0x197c60986a716be 0x17042f685b3080e 0xa147d98fc30c8a)) (q (w 0x10346be836e85a3 0x3f0c32f8c13151a 0x4d21a5cfb314ca 0x7c1ec8d7d194e) (w 0xdc80e8fc3151a 0x18ac1a5840f1f66 0x1d34168847314fa 0x280c3da83370e46))) (q (q (w 0xa14143830505f6 0x44408a807d048e 0x28b43c381b70372 0xf9c17b815f1356) (w 0x19141f983f707c6 0x3ecc01b901d007a 0x281a0afc1b30322 0x166424b8561120e)) (q (w 0x1ed46dd8a5f16ca 0x29f482180870122 0x198432c81530b66 0x1a0c088811500fa) (w 0x26f43bc81b70372 0x1cf439f87431356 0xdc80e803d02be 0x1a9c4a940879f66)))) (q (q (q (w 0xabc44b808712e6 0x413340878056 0x7ec367870f13de 0xa341f183e70e06) (w 0xfcc1fb85b508b2 0x1b5c39e868106ea 0x14f437d89ab137a 0xbdc7b04001836e)) (q (w 0x10a42558b508223 0x1614001843916ca 0x141428385d10d86 0x7c00081070216) (w 0x16cc2e08bc92086 0x197c330866f081e 0x12d401e86450cb6 0xdc80e8a651f86))) (q (q (w 0xf3c01588971f66 0x6043850d151a 0x2a340d981912011 0xadc135823c810f) (w 0x340c17882f3026a 0x12e404341158c4e 0x3ecc01b901d0002 0x220435388708003)) (q (w 0xe5444b40018002 0x1ce433440878056 0x126c24f813596ca 0x1b143149043003e) (w 0x16342d98bdf0242 0x126c821415f9f66 0xdc0af901c83f7 0xc1c24d8134847b))))) (q (q (q (q (w 0x14ac1fb9043003e 0xba43d687b50e8a 0x4d67d985e90d02 0x3f0c35f861710cd) (w 0x368c374801f048f 0x12d401e81350242 0x19f47d98a651f86 0xdc80e858d010e)) (q (w 0x99e2398a8d1c1e 0xa1611f82ad07bd 0x2a3470782671492 0x97427f85e084cf) (w 0xa9c03282d503b2 0x22a4142818d07be 0x27144de86830a1a 0x27bc2f3873d0e7e))) (q (q (w 0x393409087b505d2 0x103425c826717be 0x8f432c865f0cc2 0x45468e0f0b1a) (w 0x3ecc01b901d007a 0x2f1448c4001810e 0x267c32f423d951a 0xf6a133ca8d1f66)) (q (w 0x99c25c87950312 0x2a347d98037203a 0x99e3168cda8313 0x1f7431383131bf1) (w 0x1a9c24d849d0242 0x1f72142c2672086 0x4846e2849f17b2 0xa145b289790b0a)))) (q (q (q (w 0x19bc00482672086 0x12b415886bf0d7a 0x3ecc01b901d14ca 0x6240028fc3151a) (w 0xf6400089190d4e 0x2fc0db4285951a 0x2cc408585250242 0xa045b2846d0ba2)) (q (w 0x15ec2bf8157087e 0x14142801f17fe 0xf435389170312 0xdc80e8a651f86) (w 0xac44b80871f66 0x448c823d1c1e 0x17440858148817f 0x2ffc2bd828116ca))) (q (q (w 0xdd20a4c9090ab2 0x26ac36b873d0582 0x18740db853d0df6 0x33d43f041898216) (w 0x143423d81b900fa 0x162c21f81490a12 0x246433e8fb314ca 0x254c0c485d10256)) (q (w 0x2a341e780bf10e2 0x444b823d1c1e 0xf47e186ad010e 0x5260158037203a) (w 0x6c418880ff07d1 0x58a061c2190186 0x30c0cf80770a6a 0x86401f83d907b6))))))))) (q (q (q (q (q (q (q (q (w 0x1f404887d30f6a 0x4ac48481b9179e 0x1a042f4812080ef 0x269c3308473022a) (w 0x3f0c2d786591826 0x2a347d98037203a 0x12745b240c3800e 0x26c65e87d301ff)) (q (w 0x4ac48480c3005a 0xfdc17b86fb137a 0x7c03b89ab0e7a 0x6242e881492086) (w 0x225c1e7887112a6 0x24647e180bf0d5a 0x2a34000823d1c1e 0xdc80e8fb314ca))) (q (q (w 0x1de043803d0056 0x1ed41d782470241 0x524821801f00ee 0x254c7d98037203a) (w 0x383c54680bf10e2 0x3f0c3568001047a 0x246405f8711007a 0x60008a8d079e)) (q (w 0x17445b28c9918b1 0xb1c76f898514be 0xb7c00f83fb0d7e 0x16cc330866f170a) (w 0x39c425c82330cb6 0x288c4398e0f1046 0x407453286ad14de 0xac44b8fb3006e)))) (q (q (q (w 0xf641ed8069079e 0x46ab8fc3151a 0x410c58f812080ef 0x2d943e9849d094e) (w 0x19bc24c82170426 0x3ecc2c686c51b56 0x19845678b64810f 0x2fe3618dab0ee2)) (q (w 0x2d940ab8799159d 0x26f405f8a5f0d8a 0x65408581b70df6 0x3ecc2e880871c1e) (w 0x86c24c408780d2 0x26c459c40bf99c6 0x33bc0558bdb0932 0x30e2c68767041e))) (q (q (w 0x1c04380bf2012 0x4074532803d00ee 0xac44b8fb3006e 0x46ab83db07b2) (w 0x65203bca8d1f86 0x2612043c0bf0186 0x7c1fd86bf058e 0x16cc3378b8505be)) (q (w 0x1e5425c82330cb6 0x29943568f17010e 0x1a47d98037203a 0x3f0c54683d907b6) (w 0x297c5b24087922e 0x26f435f8acf1dbe 0x19845c286fb003e 0x42c32d85b3036e))))) (q (q (q (q (w 0x383c25c80eb0466 0x407401e82ad0f2a 0xac44b8fb3006e 0x2a341ec83db00d2) (w 0x1a9c04385d11f86 0xf60008d5700ee 0x87c11180ff0fb9 0x2bac5b240bf832a)) (q (w 0x163410b82131b46 0x219c1339043017e 0x1dc35383db058e 0x2a341ec8499007a) (w 0x407453280011aae 0x298201ecfb3006e 0x19bc01e40bf8796 0x99c00f86bd0d7e))) (q (q (w 0x1a9c04380bf10ce 0x3ecc5468d5700ee 0xac01b901d1f86 0x3482000c0010cfa) (w 0x30e42978f7b0afe 0x103c2d980e914fe 0x465a8a770cce 0x40745328fc3096a)) (q (w 0x2a344dd8fb3006e 0x38dc6d1861e8003 0x1de46e860a807b 0x16f44be801f0d71) (w 0xd0c54640878b7e 0x2fe7d9802b8056 0x208a061ca2b0471 0x235207fc7d303be)))) (q (q (q (w 0x1b943fe41158946 0x3d746bd41498986 0x62615b86c30e1a 0x59c0b282250099) (w 0x6c66088fc2833f 0x7c414e8a910295 0x27342ef414b84da 0x3a0430a81450bee)) (q (w 0x162c31842198d86 0x301410c84288437 0x16ec0d881570436 0x102409642199f86) (w 0x161410c8417081a 0xd1c1a1813d0362 0x1a24283412d8b1a 0x10240c981530433))) (q (q (w 0x195a10dc6c3081a 0x194c34a42198432 0x3f41e1821909de 0x51436185dd1a2a) (w 0x4f410d85bb0baa 0x8662c683470686 0x86427d80db1f85 0x134380412d825a)) (q (w 0x271c33c80950433 0x177462089ff0a02 0x1614001858d0326 0x51429b86c31816) (w 0xfc210dc5bb0baa 0x271c04a8679009a 0x5140018e370d86 0x195c10d868b1ae6)))))) (q (q (q (q (q (w 0x302c1a3858d0b16 0x51416d85370d86 0x4b400185bb0baa 0x2a5c10c404d8b0a) (w 0x27fc07e89c7012a 0x514026840d09fa 0x1b0c2ea8c0b0a6e 0xc2dd81b10b1a)) (q (w 0x35f2026c585025a 0x11ac5df86bf0596 0x3f454b82311b32 0x444e3870d012a) (w 0x6c40ab858d0d86 0x8660a285850006 0x10247968e8113bd 0x51410c89ff082e))) (q (q (w 0x4b42dd81570d86 0x4b4001814b009a 0x1c92026c5850d86 0x343a096c1f1053a) (w 0x51410c82db012a 0x1b0c00182b7025a 0x21dc2c5892b0b76 0x2561a38585009a)) (q (w 0x3f4476839302e1 0x3bfc4b3414b921a 0x3454048842b0906 0x1d8439e814b0f6a) (w 0x5240db86fd1356 0x5144e382b51532 0x162c49585bb0d86 0x1ff4085834710ee)))) (q (q (q (w 0x21241a188b9012a 0x5262c2858d009a 0x3ffc0ed8b3d0351 0x55c2c2858d0f6a) (w 0x52c15b812c8297 0xe641ba872f0db6 0x42c0a485d512da 0x21dc04a87fd0206)) (q (w 0x134424892b1172 0x6c42c2858d0b16 0x1361a383430662 0x20941d08601025d) (w 0x1ff4085888b1ffe 0xfec47640959092 0xb641c5839305ee 0x1bf436b871b06e2))) (q (q (w 0x24408580950df6 0x254449588b90ffa 0x29147ff40959092 0x4be08581e90662) (w 0x207c0b68075035d 0x283c44581b71a8a 0x24a41c8872f0db6 0x16342c5810b025e)) (q (w 0x1b0c2f2825d02ae 0x17441a1889703d2 0x2541a381b10206 0x9742dd8273028a) (w 0x1ed436184430bca 0xd0c02689a70006 0x162c2c685850662 0x1afa026c58d1c1e))))) (q (q (q (q (w 0x1bd47e180759d16 0x13ec2ee85e5052e 0x55c361804d0cbe 0x6e2026ca8d0b76) (w 0x197a04acef50e12 0x2ca097c4b9068e 0x1f0a0a4c007001a 0xfea072c10301ca)) (q (w 0x55c7bd41038aaa 0x3594652414b9f86 0x1af20b8c8ad0fe6 0x20d4cfc302ae) (w 0x1e20d4c1a90ca6 0x93c30a84290092 0x111c20e861e8093 0x31c6f64079800a))) (q (q (w 0x10a423e858b0b0a 0x1e44ff843b005a 0x6c436184090c82 0x162c3228087009a) (w 0x6be7e18a8d0cbe 0x35146e48b6d1171 0x41c738821f19f6 0xae41ee41e983b6)) (q (w 0x162c2c2858d03d2 0x2cf43da838b151a 0x37ec320814b078e 0x197c19886c30256) (w 0x6bc2838a8d16d6 0x4cc36c8b6c83d3 0x1d5c435885f1432 0x16340f4813d10ee)))) (q (q (q (w 0x19147e180870b0a 0x197c198812f0b16 0x41c1c58a8d16d6 0x4f2099c1af0a0e) (w 0x4cc002870d0006 0xa7c35f81af0a0e 0x163414c82930542 0x4bc7e181570b0a)) (q (w 0x2a340d48b6b049e 0x2a34097864c8267 0x6260088188835f 0x1614001812b035e) (w 0x2a340d48b6b009a 0x124240861e8257 0x93c15c83dd1ce2 0xfec17982a50d7e))) (q (q (w 0x21c0ab85850d86 0x52c2c586451f86 0x3942808133009a 0xbc00580050362) (w 0x4ac09e80230052 0x2a3409781a916d6 0x1c4c0b740498b1a 0x6c42c286c308ce)) (q (w 0x52c2c58645010e 0x2c2808fc3009a 0x2dac095813d0046 0x12414e8a8d025e) (w 0x37b2011c58d0352 0x27fc0168f3f0622 0x1024127804980f2 0x1e4203cc6bf0d86))))))) (q (q (q (q (q (q (w 0x1e4072c4090c2a 0x55c2c286c30d7e 0x162c3228fc3010e 0x141c0268a8d0cbe) (w 0x1e60d881a90046 0x410a095c171107d 0x383c09ecca50122 0x17d42e8841b112e)) (q (w 0xc8c0b7417196ca 0x1e43da817107f6 0xcc42c2858d0b16 0x52c5468b6b0cbe) (w 0x12203cc1a90266 0x93c0ab86bf01ca 0x1e400186c3009a 0x8c28384090b0a))) (q (q (w 0x21c54681a90cbe 0x6c42c586451f86 0x63c0ca81888047 0x26c30a8dec8093) (w 0x10413580350a6a 0x161403cc1af0016 0x13d427b8645010e 0x162c0ab8fc30d7e)) (q (w 0x2dac02483dd056e 0x134097802309de 0x3a7a072ca8d0b1a 0x1e2097c24f130a) (w 0x21c2c280e51f4a 0x8c27a84f70c8a 0x2a340ab8fc30d7e 0xc4c55440798b16)))) (q (q (q (w 0x1e42a6841d0c3e 0x52c0d885850d86 0x3f0c35f8023049e 0x2aa430f407982ae) (w 0x3f0c35f824f0d86 0xc2a6841d02ae 0x16140a581b100f2 0x93c30f40e58046)) (q (w 0x4cc19181708267 0x1ed42a6841d01ca 0xcc435f80790006 0x8c277865f16d6) (w 0x6c40ab85850b1a 0x52c546858b1f86 0x1e61f483d88047 0x1e603c8ced0289))) (q (q (w 0xf243da83fb02e1 0x1e400083310686 0xb2c0ac40798006 0x1d415883430d7e) (w 0x52c01180790472 0x1347e18087151a 0x16342c586c30c8a 0x3f0a011c1570b0a)) (q (w 0x12641ec404d8d7a 0xc443618df880f3 0x39636185c4810f 0x219a099c23115a5) (w 0x1944433414b8662 0x194435e41718d7a 0x55c7e181898002 0x55c0c441a98046))))) (q (q (q (q (w 0xcfc00040238046 0x6a465382d30313 0xc4c36e415782ae 0x18b44df88a28353) (w 0x25c4478839903e6 0x61c033825304ae 0x14c458e80b50ba2 0x1034286852f09e2)) (q (w 0x24642bb8121112e 0x11ca05acfc30af6 0x6be12e82651a36 0x32d20d8c1db17ad) (w 0x12c41ea838b0d2a 0xcc46ab82ff0362 0x3bc23a41b18002 0x1ffc1ee8435042e))) (q (q (w 0x1aec5158dc5119a 0x195405a81af0362 0x7c0ab840d0ca6 0x419f857b0aee) (w 0x4840158897151a 0x17fc3f885028057 0x1e6457040b589ca 0xd0c44b8fc30f4a)) (q (w 0x6c65468fb30002 0x3ecc00086530099 0xc1c09a87da83d3 0x2c340908e4d0afa) (w 0x1d1435f83f70c2a 0x195c33086830f5a 0x297c6ab815f03d2 0x42c7078739042e)))) (q (q (q (w 0x6c45168375020e 0xcfc011833103b6 0x14c42e883990a1a 0x3ecc0008343112e) (w 0x14b42978cb5151a 0x16940448b1d1f86 0xcfc01180890a5a 0x2a347d980011f86)) (q (w 0x19c312802a826b 0x99c05a84350f6a 0x22400f8577119a 0x2a34000833f0046) (w 0x247409a8fc31f66 0x3f0c01181350b46 0x3ecc5468001067e 0x28c455f402b923a))) (q (q (w 0x194c35e406784ca 0x1ed40b68e4a816b 0x2f847078fff036e 0x1b6c3d28acf0ba2) (w 0x225c044872f145a 0x10d48218b9f0686 0x10e42d986570cc2 0x140c22e8a7f196a)) (q (w 0x3f0c0118505020e 0x3ecc5468001067e 0x18ba09ac02b16ca 0x1b1401e83fb0c6e) (w 0x225c1c583951aae 0x2a347d980010686 0x1e942cb8682807b 0xf41ba8a2d026a)))))) (q (q (q (q (q (w 0x195c65a86610d7e 0x10d422e85b314fe 0xd0c44b83310872 0x1414083802b16ca) (w 0x3f0c01181e90a06 0x3ecc5468001067e 0x304454085b282bf 0x7a4281815f0852)) (q (w 0xcfc7e180230112 0x24747d98a8d0002 0x7a631481fa82bf 0x225c31781af0f69) (w 0x2a347d980010686 0x1e2c549847283e3 0x1ed40d783790e5a 0x225c198834d04ce))) (q (q (w 0x10ac28281070686 0xcfc7e180230a06 0x8667d98a8d0002 0x48410c89dd03f5) (w 0x194c32884770c2a 0x3dec35e86bf196a 0x47e1815f083a 0x57e0158b651f66)) (q (w 0x23c0f78f491c1d 0x355c0448a8d03b6 0x16cc32a8bc8811f 0x86e28f82f483df) (w 0x27fc057843f19e9 0xd1c044821b056e 0x419f8fc30046 0x7a11ccfb3151a)))) (q (q (q (w 0x1b1211ecfb304ce 0x419f8fc30046 0x99e7d98247951a 0x142432984350c11) (w 0x2241bc81070a0a 0x225c19f80230662 0x304448e8a8d0686 0x40af801f03de)) (q (w 0x32d2139cfb31f86 0x1aec5dd86530432 0x40f7841d08f2 0x7c31281210c52) (w 0x8667e18fb302be 0x1aec0db8dc513d9 0x14243298e0f020e 0x160421a81350412))) (q (q (w 0x8c04482190852 0xac48e8a8d067e 0x3f0c00081ef1822 0x57c00f82670c4a) (w 0x9cc39786db1f66 0xe2c52e8cb4826b 0x4d46ab84b1072a 0xd0c44b83311f86)) (q (w 0x8f43da8a8d0002 0x7c13386250242 0x140a09acfb302be 0x10a437884350ca6) (w 0x76c047821907fe 0x2241338625026a 0x2474546833f0046 0x7bc608802b16ca))))) (q (q (q (q (w 0x3f0c000815f003e 0x18b411c41359f66 0x4d412e81af0f6a 0x225c0af801f03de) (w 0x2a347d980010686 0xac0fd8b64826b 0x2d943138b5082bf 0x225a0d7d0430056)) (q (w 0x3ecc000834300ce 0x57c0904067951a 0x6bc3da806717be 0x419f8fc30046) (w 0x6be1338fb3151a 0x18b431285b303e1 0x6be13381af0c52 0xbdc3d68c7d07f5))) (q (q (w 0x184c33084f31392 0x3dec35f86bd196a 0xd0c44b83311f86 0x7be5468fb30002) (w 0x9ec3788d311969 0x1e942cc81db07fe 0xdcc3978a2d0ef2 0x225c1988fc30716)) (q (w 0x2a347d980010686 0x7c609081ef0ab2 0x32d43308eb70b31 0xff463386f103b6) (w 0x7bc2ac81f107f6 0x11cc0908fb31f86 0x32d429b85d083df 0x23c25883950726)))) (q (q (q (w 0x3f0c01183311aae 0x41a18897067e 0xac5b28a8d1f66 0x1ed20f8c1af026a) (w 0x7c40af81fb8c5a 0x57c0f481ee82bf 0x14340158b650242 0x6c20afc1af026a)) (q (w 0xf42e88373145a 0x1afc65a86150a6a 0x225c19880891452 0x4d4286891d0686) (w 0x189400f8623035e 0xcfc7e1802302be 0xf67d98a8d0002 0x280c1ca8a2d17e5))) (q (q (w 0x32d4299815483d3 0x7c01e8d5703d2 0x57c6ef86251822 0xd0c44b8fc30662) (w 0x14345468fb30002 0x8c36281af026a 0x2a34000833f1f86 0x10ac0ae40239f66)) (q (w 0x12c070403d8e5e 0x22fc0878800826b 0x1f520aacc2509d2 0x5ec41288ed03ee) (w 0x48c055803482bb 0x80478e811482bf 0x166208ac96f07da 0xae45cd405980b2)))))))) (q (q (q (q (q (w 0x3ae44c9417b8262 0xc2c1888d82835f 0x7be17583dc83d3 0x2f5c7cb81a50815) (w 0xbd20d2c587136e 0xfc62e41f184f2 0x23e43bf42198136 0x2c00880151082)) (q (w 0x14ec09a88cc8473 0x15ec12882530776 0x137a11ec5770ae6 0xb2c82242739d4a) (w 0x22dc0b9884684f7 0x7e00f8fb282e7 0x1052140c2291449 0x9ec30c4135826a))) (q (q (w 0xa545f38b9d1896 0x6e4083890f02da 0x15ec36180950376 0x211c2cd859d0ae6) (w 0x24244aa85850b12 0x2a5c07d9008850b 0x3eca143c0e102d6 0x1adc30b860505de)) (q (w 0xa1c02584650c76 0xdec1fb88d30716 0x256c04086c305ee 0x208c4758579093e) (w 0x3eca146c8471252 0x18fc2d986b716e2 0x26ac39e828d03f2 0x20424f895b050a)))) (q (q (q (w 0x16742b985850d86 0x161c49488470b36 0x23342c4857b0af2 0xf4a0fcc90912aa) (w 0x18fc06580cd0c2e 0xf8414388d2851b 0xa5e1fb83f50716 0x26ac39e828d05ee)) (q (w 0x15dc2b986c3050a 0x23ac411859b0b3a 0x11c2c4857b0af2 0x255446681f90fa6) (w 0xa5c41142859212 0x1d5214bc57911d6 0x5a414a8b9d0766 0x6e4083890f02da))) (q (q (w 0x2564aa80950376 0x3b9c070838b09b9 0x1c7c03d824b04aa 0x32c066889f00ba) (w 0x1cf414b82f705fe 0xa144ad80951356 0x16742bb85730b0a 0x15e447588470b36)) (q (w 0x1f4c02385890af6 0x24244aa88cd03f2 0x18142ca8fb2812b 0x227c16483190622) (w 0x1f404880c50196 0x7e43e98047012a 0x24a44aa8909119a 0x16242ce8587108e))))) (q (q (w 0x5a41b28162812b 0xa162bd85a883f3 0x246214accc70129 0xa6400942978af6) (w 0x5a40fc883d0592 0x1f408380c50196 0x5d40f08cf3036e 0x16147d9826f052e)) (w 0x166c2ce85730af6 0xa5614a89ab012a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,239478555724302879372056982676053456799775627191435274),(14,589388002770738417019819339684221330645021),(15,14832820430),(16,67103352702715123545047175),(17,215),(19,9150512907648506642489),(21,1843415),(27,1458263),(29,9740205157030922625030),(30,1400728891425480726),(36,4665506386621402947154023678173330),(38,1999068),(40,4056972195766900522854823616430215),(43,14362001441),(44,8276094665860160089353458796740640),(45,864778000343892001),(47,35893496777464856511355678580425244806),(48,76473745668175471400386712),(51,15435423783),(55,73450139590326567721721994),(56,12987070831177367224352),(57,9664421904),(58,1139531664554606765),(59,614091105974052528373028421788),(60,8412584595156056293536),(65,36574175471421784959795225),(67,1004398935513636999),(68,195),(70,255039526444008785631066185753),(71,122058676379681),(74,76472860129882690423038042),(75,16624574905800796888285198),(76,15200626059232449781792),(78,810742502202146832),(81,67708074110142646372671631),(90,1139544311153189043),(93,9335079442970366541992),(95,183),(96,1523770),(97,1139513522142937256),(100,8412557569709799964826),(103,708186330525489717430808944659),(104,6957173539756478022558477596229657),(106,995394484165582994),(107,1085468127255666827),(108,123323051700608133906350132),(109,1139547611231699154),(110,436899197472727065),(112,534854176828936409132123234440),(113,10551830369978246414353),(114,132506990665897),(116,626472924476840515309997293762),(117,12550594707),(119,806231205188165775),(122,968361341327909006),(124,9187577554025263595719),(126,8781523983528879317165),(127,702640712747065375),(128,1523803),(129,8855446074959766945965),(132,1004408831453962393),(134,1094507216642728117),(136,1071952929722081295),(137,279798327561762288056119066655),(138,1008911882130751521),(139,106114483216529),(141,810742502202245148),(144,1966192),(146,8412557569709867106472),(148,130304208887976),(149,34231515564763417325846087163684708384),(150,1040455770481967273),(151,7121285481800815288444),(152,133603213631627),(153,304924905965468774488509382595634906923144),(154,2709850915033599454370510362291702334968004761),(156,121510397894811),(157,1099011914909606109),(158,510048223176418331996975259673),(159,1094496767792570446),(160,963870386419859607),(161,1094498968627798197),(162,1026919683100868776),(164,927828394523099279),(165,102816015548467),(168,1121530463137374361),(169,16376553667),(170,846820506821127387566534443087),(171,16309280983),(172,71939572589096243238879400),(173,15033909344),(174,1008911880117420065),(175,59848285179034902077702279),(183,16107962574),(184,76473524230683192385192108),(185,3691789771676956317024731282014237),(187,711654509138894875),(188,132506654875817),(189,1094477526070575276),(190,7637870891350187131015),(191,711654513233231905),(193,626472924476817982466171535513),(195,76473708774696118665003160),(196,16308986037),(201,130857454854339),(202,86871888846983),(204,13208332681419566997542),(205,134700644655253),(207,4381495708741934918596408827347078),(209,36574175471421784959868953),(210,68917073685208373128274065),(211,76472970819354881825120401),(212,8892357563211104788655),(213,10552375365456609140758),(214,76473745411448850015985837),(215,8965991420967238688925),(216,1855604000876593177),(226,999886538988003475),(232,1040445325121503367),(244,6641625099887354978334),(247,1076463127024058511),(248,8781690606818346254471),(250,1139540460647653546),(252,7969808679346279465096),(253,16040714286),(255,1008911879848984609),(259,8412728729586524987545),(260,1026926830463213725),(261,596759038729228565059130023968),(268,435807790716356108556700885127),(269,589322027769149009063056818322),(270,9335151513211137122482),(279,9335146993666779160754),(281,133605830647955),(284,878288799226003489),(286,626465670110090427011580559513),(287,873792345753075846),(288,873796743799586950),(289,124804368777350),(290,113643491624268673533354039),(291,16309403863),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(301,107214464712872),(303,1139544310750339253),(304,963870386419859479),(307,1949911),(311,16309330134),(313,7626800098753644282063944331755574),(314,255044967790932804961032200217),(317,139104932470957),(318,819750800968704134),(319,1035927981531660455),(320,9335065932172423962777),(321,71939572589095693147291782),(322,1139534415615442972),(323,4381525417489489002275014807068808),(324,139101979648157),(325,86447346399141259898994710),(326,5132046388761421501925171162914952),(327,11843201539279130247199),(330,68626527289166429258466593253092294687),(337,614090802155988457352766619792),(340,9335174031211086225629),(341,589328374371474593181169139854),(342,842260551895695494),(343,59),(345,72844938756707060769087634),(348,95669055742090),(349,7600716159789227188321),(351,68915671633577930871070874),(362,11142342363015744405542),(366,4340945741489597362302450498011150),(368,9335137992516180656288),(370,8892357570357997478059),(375,9003105604190109917365),(385,76473745663674068514472104),(404,12483428368),(405,594269253716565678909459382412),(409,1008911880251736097),(410,60147306544628731920924694),(412,73449143448125039587704966),(416,12617969311017995788313),(418,4665484102188652763256395961466894),(420,837771247731761298),(423,616566079062971041391935086764),(424,702640708787593232),(425,1382782329712339964563768907027334258929926170),(428,12618009843414642122777),(429,337595668729131504088866364965738403586062),(438,132506654728361),(439,71939498793112199188775054),(447,102816753819822),(448,15237447501882203758617),(450,614082942625356764696279244815),(451,8486430102296889712670),(454,71939498824640145560690827),(461,11437823592292419944470),(462,72543814246069859320078369),(463,1116992773347090489),(465,15973605535),(467,8966135554849025515698),(468,8486511197881273352294),(469,1089973926376087722),(470,113643491678320666228826199),(472,126458401448087),(474,8412584594056007590023),(478,10551893412126692392977),(485,1116994424628682904),(488,34155069282441684479819793),(490,36572404367797585294180384),(498,58035339139943329654644769),(500,1026919682966642856),(501,123314123386405014953541657),(502,12483493912),(512,932341891634372743),(513,8191142586083341181063),(514,188030850195478),(521,102815747006621),(522,8966144558197707735208),(530,8929305125891811532982),(531,9150548933144977547322),(534,58034896418080613427060769),(536,12027736546106405347334),(537,72544146395566073649102998),(539,1085463729074946190),(542,1040450275608486038),(546,1035945575865450695),(548,1035945575462789254),(549,14508844018487257410486286),(551,36574286124867380379582496),(552,14508844018487257410486289),(554,136905372786864),(557,71939498982288675325993102),(560,1139534415682314273),(561,4624936620792319960538468557439124),(566,13691871370),(567,86446092128651533319618574),(569,1884262),(570,995409330391179406),(579,68916999835184433292689550),(580,15503966415),(581,113813011087502),(582,8782877617357913024864466516492302),(583,72544367733961013483929615),(586,15053052125886106165314),(588,1026926829993549984),(592,1139544312495120556),(601,1080963428250927248),(603,12987503189936136970272),(605,117661972979858),(606,130302598029450),(607,8191196629278802469009),(620,455612715245090992391564951686),(625,11142342353119804121105),(627,11806208973589243486237),(649,15436062822),(656,1697905443869343766),(657,5030624433294504206967720870740120),(670,16926990787607296603275286),(672,1020135438932980290948186767385),(673,9335169527061635604652),(676,75264635291046463315312792),(677,1040455772025512102),(690,138553498763357),(695,12550856874),(696,2515266406971510306941989988876316),(700,864778000343449633),(723,102265051111452),(724,12483526684),(726,932341339932188702),(729,1884387),(741,8892402606904496742573),(742,1080969473349263407),(743,4624946520987829931184608439926937),(744,1245208),(745,9150269686871960772624),(749,326708294157513406181957256344753058005006),(759,20106906128769766346185588702034739225),(760,136905372786883),(762,1116998272919207993),(769,107212048482320),(773,9150670557825929183400),(774,1117024664621220008),(775,1085474175374975149),(776,2398324453952576544793),(783,131957301805228),(792,16107815009),(803,54103894832584708849975328),(804,1819518576525467666),(805,7121285480150742540412),(807,15101321294),(817,14206428078128464511811598),(820,1179664),(825,2398324455051618361358),(827,8486466127797655748697),(828,134702188167317),(844,8855504605810728960144),(848,72846562074686396581355654),(850,1089973376486047912),(855,58035339135439730027274273),(857,67405510577826762637688985),(858,130304678666394),(867,11437274089914821189654),(868,1860017436120989718),(869,14499438098204019736582),(872,122406174417886809864421391),(873,15089733908562725388294),(874,15089887040847405711394),(875,3449143),(876,58034269170230913495998497),(877,3514655),(879,71939277553780504478728327),(885,3449113),(886,3514649),(888,139104597442737),(891,16107651184),(892,9150427321111833264248),(898,8855473062466562695215),(901,3187015),(902,1004405532986228875),(906,702640713217318928),(908,1008911880251703329),(909,3481903),(916,932357286340444298),(917,2548015),(920,3547447),(921,1085463728873529489),(925,80273610948709),(928,139103322087597),(930,3547457),(931,76473745596118426648592544),(932,932341341542989959),(933,13624746122),(938,9335169496821240537242),(940,139104530211029),(942,2398328957001978265617),(943,106114617548960),(948,3449175),(949,3514711),(952,1139534415682609309),(953,1089951383434608731),(955,1085468127255675049),(956,3514721),(957,1080944184179867760),(960,1116972981198831736),(962,7158178958401818673286),(963,3383655),(964,3449191),(965,3481959),(967,8191322730618527293575),(971,7416487435122425118868),(973,97318457401482),(977,16040878255),(979,3088737),(980,58035080944080237218766879),(985,932356186828955787),(986,1425454),(991,68915671611059932532818076),(1011,864778000343957537),(1027,702645114417717281),(1029,16912678936),(1033,932333094467477639),(1037,918831641232777354),(1045,8855279415932480438384),(1047,569514986882342018429739950214),(1048,1080980472493310064),(1050,9298023790048297885727),(1051,7896026202252887867535),(1054,534854175943384603354314457224),(1068,38219483530618670629929661365341126678),(1071,819735405792378934),(1072,1080950781651836958),(1074,864771402066083904),(1075,102816284000428),(1081,80273610948698),(1083,1008886590141939808),(1085,6899884011172933025930),(1092,1008911880251326497),(1094,123708011577489),(1095,133605831188693),(1097,1008911880251195425),(1098,6715398548333900587023),(1099,1490998),(1101,1080987068757311552),(1111,1121515067424448672),(1122,7600923336367873310753),(1126,9335079445721964413122),(1132,299610809352780439751368302624),(1133,1080966174814625850),(1134,123160135016604),(1159,963870381855465495),(1160,1094498968627724434),(1164,1277980),(1166,229),(1170,1139532215182966941),(1179,1597531),(1184,8486322008206566809616),(1189,8966144543353965183130),(1200,132506654736553),(1205,8965991420966634496134),(1207,12886425664),(1218,7121285487298574753916),(1220,8855473083357954695207),(1223,9298194954321929101383),(1225,8965991420967171367046),(1228,1139543211842576529),(1237,3383583),(1240,132504104575136),(1246,3449209),(1250,3383599),(1251,8412557569709195894923),(1252,13872496542763753201752),(1253,86441110935733452277014553),(1255,3088695),(1258,1080990364070625377),(1259,1080950781651984414),(1261,100617260703894),(1265,1071978770997665931),(1266,3547423),(1267,11142297321521979711530),(1268,614076596982460083579682824349),(1269,12550856883),(1271,11806425149669892284448),(1272,1080949679992873053),(1273,8781582520977380917383),(1277,7158178969948368552070),(1278,1008911880251637793),(1279,8965991420966902775942),(1281,11437526296992653131814),(1287,10551974489564368805902),(1288,139104596893867),(1290,1139547611231568050),(1292,9334921798841869369497),(1293,1013431975439237273),(1296,6862837357200896417807),(1298,1139531664957218976),(1299,131951059886159),(1300,139104932995265),(1301,2072805),(1302,3383607),(1303,1445722008624758840),(1306,1544765462205054998),(1307,195611453197918226425913270294),(1308,16980418780),(1310,26599578080272879938953242),(1311,3383639),(1312,3088727),(1313,2547999),(1315,7896026205551691227270),(1317,12987052816778924843040),(1318,9150593972441799458873),(1319,8191286716664982528139),(1320,2089306092920087586909012038434833),(1322,589318098502007870482451636358),(1323,100616656593031),(1326,1139547611231617208),(1328,869297544769192109),(1334,121508115734677),(1337,932341340804694166),(1339,1139547611231699122),(1340,15503990991),(1343,1139547611231748312),(1346,1085494517078286505),(1349,26599578080260235488075790),(1350,186),(1352,130857387450534),(1354,19647110820264355939139598),(1355,116560246309013),(1359,14508844000472858901004302),(1364,1085498366644265136),(1365,3481969),(1368,11806208971939372072977),(1372,1116998273120780461),(1375,1035927975893524519),(1376,12549775403),(1379,102816753819802),(1384,1080949679992332315),(1385,455616342022563348727372857480),(1388,4464580488031405129753),(1392,13872496542762075086873),(1393,108202661326189092844003375),(1402,1116999922856960055),(1404,279794095952431733781381193750),(1406,931037304349329544275680493600),(1409,132506990731465),(1412,8264825944947636494359),(1415,1080943079768596527),(1420,1080969473349509184),(1423,16175055055),(1424,16624574910307145563291670),(1425,9187505493132019597506),(1427,13872496542762007986201),(1438,9150454355355659141272),(1439,8191075032088930558091),(1442,1094477526070509718),(1443,1094477526070542490),(1446,1049462423135264928),(1452,136905573990569),(1457,26599578134303431016529942),(1458,1835104),(1461,1094498968359362743),(1462,16926990841650492131688462),(1464,1099011914909532372),(1475,932341341543014542),(1481,1396214294534086678),(1482,1292563883072307222),(1483,36573216146123571549315086),(1485,133603213631658),(1491,10551929453568162258970),(1493,2515308503280075497729613917339700),(1494,10588976081698453446681),(1501,139104933011692),(1504,11437373169657520209951),(1508,1040450275608510671),(1515,123709555335328),(1517,95669055742095),(1519,16175128798),(1523,133603213631642),(1524,26599578134303431016529945),(1527,71938244396500788295458962),(1529,15201256648396795215928),(1531,76473745596115677668245698),(1537,11806353092076122865689),(1540,132504104468625),(1550,1139544311555645621),(1553,123616354638624696635285538),(1556,2515308503280075497716417898545186),(1564,9187505488733838868674),(1566,9187505488733100589209),(1569,139104932823221),(1571,1089973926376145066),(1575,7084346957107501006992),(1577,133603213615274),(1579,16980541549),(1580,10551785325185745502233),(1583,139104597450925),(1588,132504104665261),(1589,8191286701821508403345),(1590,123314123386407213708361757),(1594,10551929453568162258958),(1600,9187564043225576104141),(1602,1117015867454570701),(1604,106114684543133),(1605,1094477525197996179),(1611,9335169527061635563692),(1613,8965991420965225054342),(1618,16926990841650492131713038),(1619,139104530170037),(1625,7121262956105425625142),(1626,2031736),(1628,819734304602726454),(1629,1080963971429089297),(1631,1080963975791370294),(1632,1080987068085485585),(1635,12885647424),(1639,106114214731921),(1640,133605831155925),(1644,69520872399639044158505094),(1648,113812742463647),(1650,106114483224721),(1651,133603213394067),(1652,16912924726),(1655,999886538719502471),(1656,12550750355),(1657,10551947455322220896270),(1658,999912930018713742),(1661,1080987066475610142),(1662,999912928475046027),(1665,139104395583661),(1667,873796744135131270),(1676,968376734960574611),(1687,963870386017198219),(1689,8486511180284925698087),(1697,1080987069697228864),(1698,927828394320977935),(1699,16913268832),(1700,16913121358),(1703,16913006656),(1705,12617969311018801094687),(1707,1572928),(1709,138554572914785),(1710,26296202859679909463449614),(1711,16912728094),(1714,7600923336362504347663),(1715,1089970077414260850),(1718,8191142586633432539271),(1719,55012618834602977764950150),(1725,8781523980229606236330),(1726,8781523980229606236333),(1727,589315982623528591054299447326),(1729,810742502202261534),(1733,824256600088977543),(1736,1008919579114733632),(1739,67),(1744,1071958427885191337),(1745,16175055023),(1746,121510397894802),(1752,102816082665626),(1754,8264857502583775559738),(1763,788217355763310608),(1766,123158389186577),(1774,999901932352168075),(1775,16175194339),(1776,9150454355355390812312),(1777,684626315781611544),(1778,139104597442732),(1779,1139542659536691372),(1782,131956429406352),(1786,9150404794861318774800),(1788,8781442908838773792903),(1789,1071953480082710663),(1792,1013431425616298014),(1799,1294366),(1803,12483543070),(1804,102265185329182),(1806,497712046973484638866670493838),(1809,9150404799260976144438),(1811,74959009283906837427200087),(1813,1117015867252736089),(1814,7896134288640320413774),(1822,68917073752778312739192985),(1824,1071984816164249742),(1826,8781650092015966339210),(1830,15503966383),(1836,1094475325906346131),(1838,7084252339176946802713),(1844,1116991675178483832),(1848,711654513434615946),(1856,139104395952301),(1862,132506990280809),(1863,123709823770784),(1866,124806650757288),(1867,8412557571359201657000),(1875,13872496542763753201720),(1878,8781650092014221738119),(1879,123615100178952994481725446),(1887,1139547061408858292),(1894,9335169527057609007277),(1902,1013416030842986649),(1906,824254950418882710),(1907,102816082665619),(1908,1026919682631098536),(1911,8486430115490425069607),(1913,85765866643483),(1917,16175186149),(1918,1139547611231748280),(1921,963870386016215063),(1925,9150620988537844391975),(1926,11437373169657520111647),(1927,106114684543121),(1933,23878056036510077672480790),(1940,123708011569297),(1942,138555110088899),(1945,1099011913835569335),(1952,6457081089160232771719),(1956,8191228169869826711709),(1977,596759038434490535833037570217),(1978,5132046388762639221249806469300393),(1979,1139534415682314393),(1981,139104933011676),(1983,123708011618457),(1986,1085495067438227601),(1996,16913465464),(2002,102816082534539),(2003,102816216883354),(2004,1071984270166507591),(2006,10588822942266880737311),(2009,242),(2014,26296202859679909463449626),(2017,252),(2018,932341341543014539),(2033,9150233632238566301712),(2036,871584749912597875665628561425),(2042,8781492448434943303822),(2043,279800745413397015364444094489),(2044,3691789782859409328379071029248014),(2047,10551893420373096783894),(2052,842270997457633426),(2053,136904835883177),(2054,16913186902),(2058,9335174031210079502548),(2062,1753174),(2081,1687630),(2082,16980582636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574681 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5414bc5891c1d 0x3845cd8ab8852b 0x9541628bbb054b 0x33402e807b097a) (w 0xb0c15242c18196 0x4d2152c25504f6 0x402209ac7bf0532 0x7e419f82c581d6)) (q (w 0x3ecc16082a5026a 0x16742bb85730af6 0x38042c2884d0b36 0xb062c48e170b12) (w 0x3044f78d7d1149 0x78427386a70242 0x1ec1468d571232 0x15ec361805d017a))) (q (q (w 0x32202ec59d0aee 0x5d40bb8817158e 0xf6205ec29902da 0x2da064c3dd01de) (w 0x46c003800d0616 0x16a208dc1f9107a 0x169a146c3e90192 0xe941af8a4707b6)) (q (w 0xa6408d8029051a 0xa3632d8fb28237 0x355c168c1e107ed 0x17406682f70236) (w 0x15cc2bd85850b0e 0x2542c4859b0b3a 0x105c16082950e7a 0x51a169c38b0842)))) (q (q (q (w 0x34007883d074a 0xa64164881b000a 0x162416980c50196 0x15dc2b9857b0b0a) (w 0x3e210859b0b3a 0x2a5c07d84bb0519 0x3c0b580e106d2 0x16742b9857b0b0a)) (q (w 0xb8c066400f8b36 0xe0c008807b016e 0x95412c8147119a 0x38454b80fb0052) (w 0x161c2c4816b02d2 0x15dc2b9857b0b0a 0x239203dc59b0b3a 0x161c466811b05a2))) (q (q (w 0x16742b9857b0b0a 0x1cf404a85890b36 0x1ec1c582c1052a 0x23c205bc2f7001e) (w 0xbdc05b882905a2 0xb0414a873d0af6 0x2de007807b0716 0x2dc066893700b9)) (q (w 0x2542ce807b0716 0x3c16082950e7a 0x9bc351897c80bb 0x32c40d8011119a) (w 0x1614007805d018a 0x2542ce85770af6 0x95c77d832e801f 0xa1c46d405d84a6))))) (q (q (q (q (w 0xb441fa838b07c2 0x1ee67989ab0e7a 0x15cc03d808100e5 0x16c17b859b0b3a) (w 0x3c2c480950af6 0x3c3278b190c9e 0xf8414380c080e7 0x1cf416883f50716)) (q (w 0x233a03dccf31356 0xe2c1f082871442 0x26ac39e82d107ea 0xdbc0fc8107036e) (w 0x35143da8313061a 0x5d40398cc700f6 0x166c2ce85730b0e 0x15ec2c4805b012a))) (q (q (w 0x1b0c007805d05ee 0xe2c14385a680e7 0x41c0fc407b87ee 0xa141de82a5026a) (w 0x16742b989ab1f66 0x16142c4805b0b36 0x1b0c02e881d119a 0x161c40f800f0f76)) (q (w 0x1cf403d40b78af6 0x15cc0398819016e 0x16c04a859b0b3a 0x3c17b857b0b12) (w 0x360c0d683c480e7 0xb1414c835f06fa 0x20f41f48cf080f7 0xa1c14c807b03f2)))) (q (q (q (w 0x1b0c02e80731c2e 0x16742b9857b0b12 0xf6a02ec00f0b36 0x58c0fc8a9714da) (w 0x28b439e8ab080e7 0x20ec6fd83750f6a 0xb14198837d028e 0x1b0c039810701d6)) (q (w 0x16c143838b107e 0x15cc2c28e170f7a 0x1624007859b0b3a 0x1efa03dc05d0af6) (w 0x190430b837f0542 0x2ac458787d90c7e 0xe2c02d86c307ee 0x2f9c40a40b78f6a))) (q (q (w 0x208408c816d1f66 0x26ac67981bb0372 0x351466380b70e7a 0x16c2c285870f6a) (w 0xafa05bc57b0b12 0xa1c51580731ce2 0xbcc17882b1056e 0x1ec5468287016e)) (q (w 0x16742b986c300ba 0x162400780950b36 0xdf41ef405d8af6 0x18c0328a8d050e) (w 0x20f401481470166 0x161c007805d0292 0x16742b9857b0b0a 0x205a007c5890b36)))))) (q (q (q (q (q (w 0x233202ec17502ee 0x2332032c8e511e2 0x1ce2bd8829103a 0x1b0c77d89371199) (w 0x2ce080809480f7 0x95c13786a31acd 0x17a060c58504b2 0xce480a8143078a)) (q (w 0xf741ed8a970ee6 0x103c0088015031e 0x11401f80c1119a 0x16742b9857b0b0a) (w 0x25400780b30b36 0x127c418403f8b12 0x54480801700f6 0x15cc2c3800b0022))) (q (q (w 0x94c06040458aee 0x25401f8045119a 0x93412587be807f 0x3afc5368c9a808b) (w 0x2dc09484630d2e 0x3ac7738cf1189e 0x166c2ce85770f7e 0x1140238465012a)) (q (w 0x105c210804b0086 0x15ec00780b3007e 0x4e4146405f8b12 0x3ac0b283db06ce) (w 0x11402f80fb067a 0x166c2ce857b0b0a 0x108420b85890166 0x3c01f80430096)))) (q (q (q (w 0xd7c0a38462808b 0x9548048a971d2e 0x118c2b7814680bf 0x17c3df82b501aa) (w 0x167420b8043001a 0x12c2c285730aee 0x2cc01f84210af6 0x2da03dc589001e)) (q (w 0xecc52a8b9b1d9a 0x11c20b80950d86 0x15ec02587bf0086 0x1624059803f0842) (w 0x29fc1e24095801e 0xad403d80950756 0x114006805f0f7e 0x15dc2b9857b0b0a))) (q (q (w 0x1624059859b0b3a 0x11940258421082e 0xa5c007803f0086 0x4640338a9e801f) (w 0x35142f1889705ee 0x1d7c3da827d07fe 0x16742c385890d86 0x2e42c280bf203a)) (q (w 0x173c20a86a4807f 0x15ec2c28589007e 0x10c22f800f1efe 0xed40a3883c807f) (w 0x482009c0bf0026 0x4c4d8864f093e 0x162401f804587fa 0x166c2b9857b0b0a))))) (q (q (q (q (w 0x1674007823d1efe 0x1194022403f919a 0x15ec2c28589007e 0x8f47bf859b0ae6) (w 0xfe466859d001e 0x35743e3833100f1 0x1f4c3e28d450d56 0x4c3af8ce50f6a)) (q (w 0x2fc80e83fd0716 0x28dc13287da8027 0x1ed413e838b0bc6 0x27408c875f0d66) (w 0x10c22f87cf0f8a 0xfc0098465008e 0x15ec2c385890d86 0x40747bf859b0ae6))) (q (q (w 0x3c11e8585017e 0x234a009c8cd0b3a 0x255201fcef300ba 0x167411e80130182) (w 0x96a009c089001e 0x10e11c8ce5199e 0x10c11e80c31519 0x16740078f7f0026)) (q (w 0x20b2021c5890af6 0x3fa022c7dd03be 0x10c67280450d4e 0x3c2ce857b0026) (w 0x33944d888608027 0x2104421823d1b06 0x16240078f7f0026 0x2cf2007c59d0b0e)))) (q (q (q (w 0x2fc12a83ff04f6 0x10e4578b3c8027 0x3862022c0bf1b06 0xd7c1b38fb3043a) (w 0x116423804507fa 0x205c21381dd17d1 0x87425486ab07da 0x407405e8fb30cb6)) (q (w 0x166c0078013008a 0xffc12c85890af6 0xff41db836706be 0x6aa023c5850b3a) (w 0x196c10e84a9175a 0x5b42f7404ba03a 0x25740b988d307b6 0x257c3fd81dd0096))) (q (q (w 0xd9c0238823116e 0xff41c583b706be 0x11405f8261203a 0x16742cd800f0026) (w 0x1162c485850af6 0x2fc13780430829 0x166c0078013008a 0x4e7d985850b3a)) (q (w 0xfe0b68db1007d 0x211428d80d109d5 0x10e41d82610fd2 0x743d68b270ba1) (w 0x355c48c8897196a 0xd0c1e787e71b2e 0x2dc41d390150cc2 0x3ecc14b86450af6))))))) (q (q (q (q (q (q (w 0x15cc00780130b12 0xfc3da401d8b0a 0x17441988fbd027a 0x1ba01fc001112e) (w 0xfc022c7550262 0x29fa01fc7e7079a 0x742d9803f0bf2 0x224466859b0af6)) (q (w 0x4c2c48297082a 0x3ecc1378587001e 0x1142fa401d8b0a 0x407201fc38b14ba) (w 0x3c2cd803f003a 0x161413784150026 0x17e4466401d9f66 0x7600e8a8c807f))) (q (q (w 0x2d12022c66716b1 0x3ccc13884bb01da 0x12e1988000808f 0x379202ec8971f7a) (w 0x4aa02fc01d049e 0x219c6a2833106b6 0xbdc18983250f6a 0x11c2fa805f1ee6)) (q (w 0x1b0c0a98b710b66 0x1f9c2bb85730b0e 0x15ec00785890026 0x93c14b858504de) (w 0x3ecc00e8045151a 0x21c1a840478b36 0x44c3da82b70492 0xf741538d5707a2)))) (q (q (q (w 0x1740b68ad119ce 0x407413085f50112 0x9a41c4405d8fce 0x1741a1817b058a) (w 0x11c35b80e50c9e 0x15ec2c28589151a 0x93c14b8013001e 0x166c7d9801d008a)) (q (w 0x3ecc33782ee801f 0x3e546800f0b0a 0x1502009c6451f65 0xb2c6f0401d8a36) (w 0x3c35f80bf0502 0x3dec05f8b3c808f 0x1760078ca70446 0x49202fc0450605))) (q (q (w 0x3eca037ca390176 0x3c6218a3900be 0x3c34686bc80bf 0x3bf407485b280f3) (w 0x1614333901502a6 0x14e47d9800f1472 0xfea02fc05f00f2 0x1ed418784870526)) (q (w 0x21ea03cc07d0122 0x121c38683310292 0xfec1c5829316da 0x4bc187805d02fe) (w 0x28e42c386ad1e52 0x3ecc35e866f00de 0x4642c4800f151a 0x223203dc585203a))))) (q (q (q (q (w 0x19c78d40958642 0xa441fe85df03b6 0x1b0c17b8299053a 0x2762c2901d0232) (w 0x1740bf838b16d9 0xcc404e8edd07f6 0x1ec0b888670f6a 0x1bc04a8a3900f2)) (q (w 0x2a347d986bd0cde 0x407408c8589001e 0xc8c7b9405d8b0a 0x17470740798c2a) (w 0x32fa02ec64f0b12 0x1b0c02e88b100f2 0x2fc33686bf1472 0x1af4337806f012a))) (q (q (w 0x193c0078a8d1f66 0xd0c16289da80bb 0xb5c395837480f3 0x230404883950232) (w 0x2e5203dc99510a2 0x22dc487846f072a 0x383c04886a712be 0x27652181bc812b)) (q (w 0x2441ca81191782 0x2544ca88511182 0x7ac1a94095a03a 0x220446087dd072a) (w 0x289c4ca885112e6 0x4b418880490322 0x193c04a87b51af6 0x40742c483cf0d86)))) (q (q (q (w 0xf641988cf10b0a 0x410a024c3dd02da 0x3dcc0d487b5012a 0x19440b680490c2a) (w 0x1ab41ec83dd0662 0x2246ab866d0d7e 0x28e435e866f00de 0x1743618587001e)) (q (w 0x1614546805f1f66 0x127c33440498b12 0x1afa059c64f0242 0x1bc044866d1eea) (w 0x3c51c86bd0cde 0x2de5468fb30d86 0x2a3405ec3d70001 0x902062c0490183))) (q (q (w 0x211a065c2b7010e 0x89c35385f50226 0xbfc195807b03b6 0x407430f812108fa) (w 0x3362c487b50b0a 0x19bc0378325016d 0x3c5468fb30d7a 0x354066864e81ab)) (q (w 0x355c35f80cb17b6 0x1af4337806f0112 0xa9c02f805d001e 0xcc47d98ce70092) (w 0x32e54680c507b6 0x211c48786db01c5 0x1ec16b86a70e3a 0x1ee80e866905fa)))))) (q (q (q (q (q (w 0x1ec01388c505b9 0xc4c05b40279a8a 0x3ecc35e866f00de 0x1ed4059800f151a) (w 0xf6c19880cb004e 0x355c02482a7018a 0x2a3402f805d0b0e 0x37ea013c5890b0a)) (q (w 0x1e40d789930532 0x9c1a189db02f6 0x1af4337806f0112 0x3c2c486c31f66) (w 0x27ac03a4027951a 0x1260078a8d004e 0xb2c36180891af9 0x9c0078a8d0d7e))) (q (q (w 0x11c04a8d5680bb 0x16242128f7b0f6a 0x3a0432787410b0a 0x1ad40b680750662) (w 0x2a34013800f0d7e 0x1b9a007c04900ba 0xe407b84310e16 0x5340a784c706aa)) (q (w 0x2e5c37d80df0dd6 0x53a013c51b0376 0x9c37d801b0dd6 0x146c0858ca50376) (w 0xcfc24c40278732 0x3eca01cc3db07ba 0x7cc41240478312 0x225c7de8e0e8093)))) (q (q (q (w 0x3ef4424405da03a 0x5b402e405f9172 0xe2c198834907ba 0x33640198cf480bb) (w 0x1be2c780b105ea 0x152203ac1571f65 0x199c0c18a5d1646 0x1ee09f8fb280f3)) (q (w 0x2563ef807f10a5 0x1ef43dc80dd0fa9 0x215a059c7d10fa6 0x2f9a05bc80903ce) (w 0xd0c5b5891101e2 0x257c06e8856818b 0x32e4a6896d1012 0x33600280a9105d))) (q (q (w 0x23c442681e11051 0x37e00781a681ab 0x140a070c00f0b49 0x2a5c3cb40e381f2) (w 0x2b644b640e5883e 0x1e02074c8b90ffa 0x15ec07040a98152 0x31641cc8b9481c3)) (q (w 0xc0422840eb8216 0x3de1cc837681e3 0x38f207cc51b0681 0xfc53f40fb8452) (w 0x2ac64d403f9ef6 0x107429140ff8382 0x2f46bd41018c3e 0x44e05f8cba817b))))) (q (q (q (q (w 0x2a14545842f0689 0x329471187c50226 0xcc47fc8a2b069e 0xffc0ed8247203a) (w 0x44e05f83fb0716 0x1dac27585e3070d 0x20ec28d83750e5e 0xb747fc811310ae)) (q (w 0xa846fc89f3005a 0xf6c4a5833113fe 0xe2c03e82e7017a 0x35ec15b83ff03b6) (w 0x28ac07e834f203a 0x91c05f826107f6 0xf5c11780c2805b 0x2f651582bf0526))) (q (q (w 0x2f417980ff0059 0x3f46bd8247056e 0x215a016c3ff07f6 0x407421780438086) (w 0x388c52887c481ff 0xb7404d80ff194a 0x27fc1308ff9068a 0x5b40e080630662)) (q (w 0x1f417581ef07b2 0x76c32283cf203a 0x1112031c62b0c5a 0x1afc01a861f083a) (w 0xf5c11983a70492 0x2a2a04dcc1d0186 0x40747fc8ca51c46 0x1f1404088b281ff)))) (q (q (q (w 0x1f8c04089388227 0x123c75386768103 0x1e942758e2b0102 0x2f043978a2d0ed6) (w 0x76c80e80ff0226 0x387402180bf04c2 0x27fc01a842b088a 0x50404d83db0662)) (q (w 0x76c1c58645079e 0x1ab44c280bf07fe 0xa4c6f286670cc2 0xfec60e80c3053e) (w 0x85c7878dec806b 0x18c17682b7006a 0x379406186670526 0xfec1c586ad130a))) (q (q (w 0x3074313862d07fe 0xd605f862b0f46 0x10e7bd813901b5 0x172031c1390169) (w 0xf6402183cb041e 0xd41588ee707ba 0x76c1fd80bf0f46 0x2614016403587fe)) (q (w 0xfec356803501fa 0x170c4de8684805b 0x6d451e853d0df6 0x70448986611082) (w 0xbcc2a5821d00fa 0x76c1c580bd07ae 0x389c491840907fe 0x103406d800b0022)))))))) (q (q (q (q (q (q (q (w 0x1fd40878015081e 0x40741fd86ad130a 0x5b405f802d1162 0x36846298144806b) (w 0x3734480404387b2 0x21042d682171b8e 0xf6c03e8331194a 0x10c05e803505e6)) (q (w 0x28ac35689850fea 0xffc0ed83fb0716 0xb405f88b1002a 0xcc47de8840806b) (w 0x252c1ec820f02da 0xe2c12782b10796 0x10e05f88b103b6 0x198421785211391))) (q (q (w 0x54c48989011236 0x18ac3168627021e 0x261401a87f51c4e 0x22c406d89230086) (w 0x2c2068011002a 0xfec1ff802d081e 0x28ac35680bf203a 0xc2425080c2805b)) (q (w 0x3ecc0168317061e 0x256c07887d2805b 0x199c6f04035908e 0x10e05f8a110586) (w 0x383c65a80eb1231 0x199c02ec5d1112e 0x36c01f85b28103 0x28ac2d08081030e)))) (q (q (q (w 0xf64198816d017e 0x63c00887590976 0xf74678800f0ee2 0x2cf2040cfb30086) (w 0x2fc1fe83ff035a 0x1a646f0409b84aa 0x93c05f86bf1ef6 0x26c1158081016b)) (q (w 0x3ea040c02d1f66 0x15ec678818f0022 0x8a401c8a250932 0x3c7d982551456) (w 0xf2c63440bd8e82 0x2fc05e80811452 0x3ec00582ac8103 0x85c6ee80390136))) (q (q (w 0x28ac00787410102 0x844ff40819f66 0x19b42a385810832 0x29b41ec86bb11ba) (w 0xe424c83bf0596 0x28941fe83ff1bba 0x954515820f0412 0x20401680031f66)) (q (w 0x231c7de88568043 0x25b205ec05f089e 0x3ae42b87e303da 0x1f1434189cf1781) (w 0x272078c1ed0a2a 0x1f545e0811900fe 0x3ac67d80f11172 0x1aec1988661017a))))) (q (q (q (q (w 0xb2c0b6855907b2 0x289424c838b077e 0xffc4d8803919ca 0x954515901d07fa) (w 0x2fc3da80811f66 0x6e201cc021005a 0x3ef44f2809d912a 0x1a0c74089d70f5a)) (q (w 0x17c05e85150ab2 0x204016901d0096 0xe411281db0042 0x2f605f83bf0716) (w 0x1f54424807f1ab9 0x1afc2ac844f1172 0xf741ed82c70662 0x20480e80bd02da))) (q (q (w 0x76c010802d0f6a 0x2fc1c58039044a 0x275c7de809c817b 0x17c525877d13ca) (w 0x156419883dd02da 0x1af462f821d1422 0x3ecc80e80bd0cc2 0x8401680bf0102)) (q (w 0xe2c01c822503b6 0x138c5ef899a80bf 0xf6478682a71e16 0x1bf419886d70e36) (w 0x1fc0dd8b6d0df6 0x231c42b87e30232 0x40741c583bf00be 0x2fc3da80810006)))) (q (q (q (w 0x8940ed8021005a 0x3fa44b6405f8072 0x18a408140bd8fc6 0x22e408c83791a66) (w 0x1b5c3ba80bd1496 0x2f605f86fb1356 0x2fc05e8ba70139 0x15643628cfb0f6a)) (q (w 0xf7435f8bbb02da 0x31a419882c30596 0x89402f8a6107f6 0xc010803903b6) (w 0x2047d9802d203a 0x17441cc88968043 0x198465a8b65089e 0x1aec5dd85590073))) (q (q (w 0x31a418d82cb016a 0xb405f901d07f6 0x8404d81db0102 0x1764028405f9f66) (w 0x1b1446e82430bae 0x70c0c681c1037e 0x674678824f022e 0x13c063405187ba)) (q (w 0xfe446e819501de 0x6741168bbb059a 0x18c06d85b300a2 0x93c12a83c91ef6) (w 0x26c02f808107ba 0x3ecc010804307b2 0x199c6f24021817e 0x3ecc021ca290042)))))) (q (q (q (q (q (w 0x14605f82a2809f 0x17e2258ac116d9 0x1f8c4a080830fb5 0x18e04a807f0f72) (w 0x3c2c13283991001 0x17e0318a9f00be 0x214c42b81a3109d 0x3c32040c7e91076)) (q (w 0xfec13286d70716 0x6ec17b87050df6 0x2fc040806300be 0x18d43308c5680bf) (w 0x1bf44de8aab0cfe 0x6ec2f483010df6 0x231c3e288c3117e 0x20402f8e23112a))) (q (q (w 0x76c10b87b504c2 0x13c016901d00a2 0x2c7c4594051817e 0x1fbc45f8a8b085e) (w 0x13c80e8e23112a 0xb40ed8051001e 0x1b5c1cd4063817e 0x198c37d82a70107)) (q (w 0xdda04ac2650376 0x18942e98491007a 0x1f41c28d4500fe 0x329204dc265012a) (w 0x200403f83990296 0x18c04d898d0fb6 0x3c0278021203a 0xb43da81db00a2)))) (q (q (q (w 0x383c05f821704c2 0xdfc59e4051842e 0xb405f805107fa 0x379c59e4051809e) (w 0x1441158c0907fa 0x1460278021017e 0xd9c1af821d1f65 0x13c05f83fd167a)) (q (w 0x26e12f8fb280c7 0x25944b485e901d1 0x22da04ec96d1a66 0xde445b40b581ba) (w 0x6dc2748553157e 0x1dd44f28731147e 0x20404e85990efa 0x1e94341895e817b))) (q (q (w 0x2f047de8a2d0aa2 0x17c19083fb0716 0x1fba02fc0bf0102 0x1af4330805f016a) (w 0x38ac19880bd0ab2 0x26c061806303b6 0x984028809d0042 0x13c01687b50102)) (q (w 0x256a02fc0bf203a 0x19841d480cb075a 0x16642ac854f0d7a 0x1bec4d589bd0eea) (w 0xf6c0b681b716c6 0x38ac130808100be 0x1ed404e806303b6 0x40740278051005a))))) (q (q (q (q (w 0x29c64d405f817e 0x11dc24580ad0382 0x1afc64b861f0832 0xe46f240818042) (w 0x8404085590073 0x13c028809b03b6 0x17c03180bf203a 0x9942e983768103)) (q (w 0x84c05f8cb3094e 0x29c4f88598814f 0x1db451f87310eea 0x20421584eb13aa) (w 0x1ed404e81db1c56 0x40740278051005a 0x84c5158209017e 0x230a040c06300be))) (q (q (w 0x32e2053c805021e 0x2040538de3021e 0x14401687b5013a 0x84c05f901d009e) (w 0x84c6f6806300be 0x17e028806300be 0x1fdc040c6250745 0x17c3dc849d013b)) (q (w 0x18c05f82610426 0x127404088b2814f 0x43c056c7c5017e 0x84c80e805f014e) (w 0x29e03180bf04c2 0x40740538b091171 0x279a053c051017e 0x1b2c15386e30076)))) (q (q (q (w 0x5b402a807f07ba 0x204424853d012a 0x114c00d842f1256 0x53c27584e901a6) (w 0x1c6c376876b029a 0xe641bb872d0e5e 0x21d448588b90ffa 0x76c4b68d3312ca)) (q (w 0x38ac031805f0f6a 0x2fc80e8051009e 0x2ca00dc0a7005a 0x99456c85e71f0a) (w 0x4074028805f0f6a 0xdfc061403b805a 0xc9c7c283fb0542 0x1f8c01d87da80ab))) (q (q (w 0x13c010802d00aa 0x31b42cc403b80be 0x14f43978eaf0ef2 0x22c40f85eb06ee) (w 0x25410f8ad90732 0x24e447f8869125a 0x210c77787cf1262 0x18c3da81db0076)) (q (w 0x4074028804f1c56 0x6c053802d017e 0x22e04a8e0e8077 0x22e045807f1c1d) (w 0x263403f80271515 0x8b40c8808b109e 0x1ed40ed803b0172 0x1440278e2b00c6))))))) (q (q (q (q (q (q (w 0x9e053802d203a 0x2441cc814b16d9 0xee3da884f131a 0x1db44f289cb1c1d) (w 0x9c01d842f09d6 0x18c3da81db0042 0x4074028804f1c56 0x174a013c0a7005a)) (q (w 0x1db43988377093a 0xee132842f09d6 0x22e1cc80811271 0x1e940408afd1271) (w 0xddc3978a2d0ef2 0x76c132803b0116 0x13c715805f0f6a 0x29c016901d00a2))) (q (q (w 0x18c01382130036 0x20424e89308117 0x9c109808b0fb6 0x9e00d806300be) (w 0x29c109803b0139 0x1ed401388010036 0x13c715806300be 0xee016901d00a2)) (q (w 0x1fc3fb80550f71 0xec3f480950122 0x76c01080271002 0xb4031805f0f6a) (w 0x2d441d4027814e 0x6c80e87ef0077 0x2b2028c027017e 0x6c01380510426)))) (q (q (q (w 0x6e05f806300be 0x9e00d86290745 0x219c64b83631bc9 0x4074013803a80a3) (w 0x9e05f88b30fde 0x9c45c8a790035 0x230a013c0bf1166 0x22e424f800f17be)) (q (w 0x9c05f801b093a 0x30a01dc0bf0f8a 0xfec1bf805582f2 0x22e424d88c3064e) (w 0x9c01d80630456 0x6c010802d017e 0x1dac7d484ea804f 0x219c19883750e5e))) (q (q (w 0xf42f0403b8c46 0x150c198865106ea 0xec1c588671bca 0xfec1c582930542) (w 0x26c061403b8642 0x84c71582610076 0x13c00d80270456 0x2fc80e802d0042)) (q (w 0x8404d80548077 0x146c42b403d8036 0x210a02acff916da 0x112c4258853092a) (w 0x1541c583fb05ee 0x13b426084af0da6 0x17f42f0842b09d6 0x98c3b688cd080a))))) (q (q (q (q (w 0x44029825d046a 0xae404b848d006a 0x9c515901d054e 0x29e46a2826103b6) (w 0x2fc3da82170036 0x19b408086bf0076 0xf401680511bca 0x460278021001e)) (q (w 0x441ee816d00b9 0x1441b186510186 0xf402780211bca 0x2fc0168223042e) (w 0x8401688670662 0x129c38a85988023 0x6c3d38ae08037 0x32d409085d10cc2))) (q (q (w 0x33ec1048de516ca 0x76c01380211456 0x13c0088e2b0076 0x6c42e84027807a) (w 0x15640dd89ab0196 0x4074059803900fe 0x1ed478181b31c56 0x13c01e81db0042)) (q (w 0x44013802d017e 0xcb2008c0630076 0x2fc148827f17be 0xff4084822507f6) (w 0x4401680211432 0xff408486c4804f 0x4401680211432 0x59c0ca8146806b)))) (q (q (q (w 0x379430f8679190a 0x51c01484748073 0xb642cc8d328077 0x1bf44d5871b0eea) (w 0x143423a807d0372 0x18bc67d803b02ce 0x156453686510bc2 0x192c01c86bf0d76)) (q (w 0x76c17b87b50d5a 0xd4013816d041e 0x33c4196829b053a 0x2fc623804307b2) (w 0x8941fd802d0966 0x8450c83fd0452 0x1fc2ed40278022 0x22e469987d50232))) (q (q (w 0x1fc7f18a3c8073 0x129c4a0403b912a 0x1bf438d82d91312 0x33ec01c803b0372) (w 0xfec17b87b5017e 0x37b201cc3fd03b6 0x9c21580390c52 0x2fc80e8c470086)) (q (w 0xd40b6820f0452 0xb41fe82250966 0x840088a1907f6 0x9c034879a804f) (w 0x8450c83fb005a 0xf5c0fa40278022 0xc8c31b80c310ce 0x28641fd8035004e)))))) (q (q (q (q (q (w 0x9e008802d0042 0x351431489411641 0xd63e281190896 0xd422881191981) (w 0x1ed43628cfb017e 0xcc41ee82a705ee 0x135c0cf403587b6 0x142c088dd028e)) (q (w 0xd8435d86150f36 0xb9405d8363067a 0xf741ed80350646 0x8941078109004e) (w 0xfec1fe81db0452 0x84008864b1432 0x2fc80e8a2b005a 0x402c06d40118d5a))) (q (q (w 0x5d429e40219dfa 0xb632f8fb2804f 0x93c63489e91361 0xd651480bf04aa) (w 0xe625485ab0059 0x3eca01dc1931225 0x6943f1403d942a 0x78c0ef880912da)) (q (w 0x20cc4c081db03ba 0x74467e8780809f 0x278c756878080a3 0x20c37d40538c5a) (w 0x1be42c786de80ab 0x33d202ec8570b5a 0x18b46788bef05c6 0x17e1ee80331246)))) (q (q (q (w 0x1562c780550515 0x154028805f19b1 0x2fc463825d05c6 0xf746788bef02da) (w 0xbd2028c9230c5a 0x33c402887490152 0x322c7d940518c5a 0x2bc678878080ab)) (q (w 0x253202fcb871f8a 0x14402981190b16 0xc543f1405199e2 0x202405b81e511f6) (w 0x1e04017802502c2 0x1440ed804f1f4a 0x3a5c1af8361118e 0x2fbc02f89811cd2))) (q (q (w 0xf741ec821b0366 0x13e67889230c5a 0x7ac028856f118d 0x3f418588fb0fc6) (w 0x33c41ee8bef009e 0xf7402e89230c5a 0x3eca027ccf10c5a 0x1c000805193fe)) (q (w 0x1a742bc400d801a 0x2394029c0df106a 0xccc02d87e701aa 0x78440e805280bb) (w 0x16c3f380d500ba 0x37c6af40538666 0x16c3f380d51082 0x3f0a029c0530666))))) (q (q (q (q (w 0x4ec7bd405b801e 0xf0a02ecfc30cce 0x186c6be80790006 0x3a5435e86bb0596) (w 0x10c2dc840f0d86 0xcd2021c00f02ae 0xa4c2e885e3021e 0x17ec1e0850d0716)) (q (w 0x3f0c02180450042 0x17432a8651112e 0x407419880470d86 0x55c0008a8d0686) (w 0x10bc289898e8043 0x16cc02e40439a92 0x1ea40f440218042 0xa02ec30b0622))) (q (q (w 0xc2c1b7405f8146 0x1ee2031c6c30622 0x1fa2034c7bd03ce 0x1a603481fd03d6) (w 0x3eca03cc33b1f65 0x195c7d940818cd6 0x22e3338fb28107 0x3eca04ac66d1f65)) (q (w 0x223c7d94097868e 0x28e6688fb2813b 0x3eca053cce71f65 0x3cb47d940a994ee) (w 0x2ce7bd8fb2815b 0x3eca05ac9111f65 0x252c7d940b792d6 0x2ee64d8fb28173)))) (q (q (q (w 0x3eca05ecb471f65 0x36c7d940c3882a 0x32e53f8fb2818f 0x3eca069c2a91f65) (w 0x4347d940d58286 0x1160228fb281b7 0x3eca062c0c51f65 0xfc7d940e99cb2)) (q (w 0x860108fb2807f 0xf72075cdf50f91 0xec2077c0a713f6 0x72422d84750c52) (w 0x4446440f18b1e 0xc4404f82f281f7 0x3dda07ec26d0c56 0x82c65a40ff801e))) (q (q (w 0x3a342e441019aae 0xdcc39681038f16 0x259421780370662 0xdac526892b1a66) (w 0xc20981148213 0x27f431f830d07d2 0x3c4d8899902ba 0x95c12782550d86)) (q (w 0xca2086c1db0c2e 0x104c4b7815b0406 0x93c12a831d07d2 0x188c084411384ae) (w 0x1ed430b863f0c4a 0x3224047cda3011e 0x27f4086901d0226 0x4260ed89b102ba))))))))) (q (q (q (q (q (q (q (q (w 0x42418f808f2039 0x23e0ed89b1021a 0x4263058b4d0c85 0x1cc00581f70c05) (w 0x1962bb842900ca 0x355c039c1f30ba1 0xc7c0328a1b1232 0x26c4047857b0212)) (q (w 0x93c35f86bb012a 0x4340ed861704ae 0x1afc312801e80cb 0x196032861704ce) (w 0x194047c6172089 0x40741ca844e80cb 0x2560118b651aae 0x1afc2bd855900ca))) (q (q (w 0x32d430b86bb0cc2 0x1da01ac035011e 0x1afc63483c90452 0x28a430b824f04aa) (w 0xd41b589b1063a 0x1de04a8cb4806b 0x355a047c0d30165 0xbdc08140d3806a)) (q (w 0x280c1ea842f0e5a 0x1894198901d2086 0x32d408080010046 0x194069847300ce) (w 0x2c0c68187b50cc2 0x1afc35d8089119a 0xd430b904504ae 0x41142ac866100ee)))) (q (q (q (w 0x19401a86bf0d76 0x8c00840358c2e 0x126100804880cb 0x17440248e5d11d9) (w 0x414073802c8093 0xb627083690cf2 0x294055842d10ed 0x29607e8dec80ef)) (q (w 0x1b0c20b860d0075 0x2413c82b28077 0x2192005c0070016 0x5e00b88770406) (w 0x151a069c0ab03e1 0x38b449540e788aa 0x406520868681fb 0xa401880050e51))) (q (q (w 0x12ec21180bf028e 0x293a002c02301da 0x108c25d41038b1e 0x3b4697846d020b) (w 0x2a32084c023017e 0x1b4035810d87ba 0x424093810508da 0x4072035c0ed000a)) (q (w 0x41c21584ff09da 0xe546ab406d8952 0x2fdc0088375196a 0x225c7e18a8d0662) (w 0x369420681070002 0x3b425d841f0846 0x1b43b6873109fe 0x2036c91d017e))))) (q (q (q (q (w 0x1eca082c40d1a0e 0x1ae002806b00da 0x369425d84d50099 0x3b40358105026e) (w 0x24742144005800a 0x1ae48e88cc809b 0x30e2004c91d0011 0x247461e406d923a)) (q (w 0x41648e87be81db 0xaaa083c91d1dd1 0x247405c4109923a 0x44e48e89c68173) (w 0xe32061c91d0185 0x24741044115923a 0x46e48e8206822f 0x118a06fc91d01bd))) (q (q (w 0x24743a34125923a 0xfe48e803e824f 0x3c2031c91d00c5 0x247400540f1923a) (w 0x3de08780f68017 0x1b45e480050879 0x1d42c8406d9902 0x4ae13380108253)) (q (w 0x6ea096c31305e5 0x1d144f283f70222 0x18ac136812c8223 0x7e00f80b2825b) (w 0x1fcc3e481e5107d 0xc443da406980d2 0x1d42d980c4825f 0x10ac72085e28263)))) (q (q (q (w 0x28fc63a84eb00fa 0x1b0c3be877513ca 0x2eaa03ec11904da 0x4d66cb855d0ab6) (w 0x4de36b804b06e9 0x21f209cc0211c55 0x4ee11a823b0332 0x1bda09ec9cf0d05)) (q (w 0x20ac37b40a7814e 0x29e00380a7027f 0x4d2074c27701d1 0x1a0c2cc807106ae) (w 0x26ac22689bd0eea 0x2e9c51e8fbd0df6 0x4d66cb857080e3 0xfaa0a0cd970da1))) (q (q (w 0x365c00c41439b2e 0x1666cb80588033 0x1e3a06ac07501a9 0xf9435741458b1a) (w 0x52e316821a8293 0x10ca0a9c51704e9 0x8fa0abc0cb008a 0x28bc1fb41638112)) (q (w 0x18e03182f282cb 0x17404382190011 0x76c19989fd0db2 0x2cfc43b40098006) (w 0x1d41e78d191b6a 0x104a02ec15b028a 0x447e1414582c6 0xa4414e85e282b7)))))) (q (q (q (q (q (w 0x8c0ad8a8c82cf 0x1cc45c9828c82b7 0x1664227877d0cc2 0x5ce15887b482e3) (w 0x403209cc0750271 0x5de09c800f00ea 0x3c0bb851b1f31 0xcc401c41778272)) (q (w 0xe61328ae306f2 0x3c405802102ed 0x11c409a400f8272 0x1dd42548380826b) (w 0x2fca09cc59902e2 0x4e42ac83310d92 0x3f0c44b8001021e 0x1d480e800f196a))) (q (q (w 0x357a0b8c0bf073e 0x268a0bbc83f0022 0x257c47d869d0022 0x3ee07d88ac82f3) (w 0x5ee1988a3506b1 0x1592008c0111aad 0x4e40088d4f022e 0x5dc07d810f0732)) (q (w 0x5c40bc80dd0d3a 0x3c05f901d151a 0x56c475400f80ea 0x3e5b28171001e) (w 0x804008c15b1aad 0x174402d8b65001e 0x1860458060801f 0x62007c021001d)))) (q (q (q (w 0x6637686db0e7a 0x376088825d06ed 0x9dc1d280790705 0x47c0b14079801e) (w 0x3b9452b80d70eee 0x1cc406e40d7801e 0x4b42428a8481bb 0x37636180dc81f7)) (q (w 0x3a454882b30185 0x1b0c13b807901ae 0x1d404d407980ea 0x7440648d6e8137) (w 0x26c08282b1061a 0x2a3204dc0fb017e 0x172c0824047808e 0x3ec04d80ad008e))) (q (q (w 0x2a3400780030d86 0x8c426c409b8252 0x51c7fa86f10336 0x33c406482f10172) (w 0xf1408282b103a2 0x4a405f80750d86 0x2b60078003151a 0x1d4361805f00c5)) (q (w 0x6a02fc00f0006 0x225c65a851500fa 0x9b402f8e0f0242 0xc05f8075203a) (w 0x14c04d8047001e 0x6c0568fc28037 0x1c200dc09b008e 0x217c28a816d15ea))))) (q (q (q (q (w 0x35fc36c873b10e6 0x13c05c860f1dce 0x30c158830d03a2 0x1b0c07d80470226) (w 0x4c09480bf203a 0x1d40078003151a 0x1d2c245404f8036 0x2bc13c85e30c1a)) (q (w 0xec7d280b70882 0x17e2e086c304a2 0x30c15881d1016d 0x17c2e080750076) (w 0x11040b3840080bf 0x9b454880b70d86 0x4a400d804f00be 0x2a3400780030d86))) (q (q (w 0x2aa426d80e68037 0x71c0e7816902c2 0xc3439984370d42 0xf14061800b0562) (w 0x1e454680750d86 0x11c1b6800f0006 0x2e00d800f0006 0x34c125818b00a9)) (q (w 0x1d401d80c30562 0x29436181150b82 0x3c001800b008e 0x8400d858f151a) (w 0x6e2d980d48017 0x63a01dc2b10add 0x3340ac8fa71dce 0x1b0c06182b10076)))) (q (q (q (w 0x922027c01b00ea 0x5f42a340558112 0xb40b58c850146 0x8c409980050106) (w 0x2bc04380410532 0x4a403a82490802 0x224006800f0006 0x13c09880cd0b66)) (q (w 0x3c00181290036 0x90a016c00b151a 0x27ac6c580bd0316 0x13e0078075018a) (w 0xa0c17a802515a5 0x62c0e681cb0386 0x13c1e281591f4e 0x3c03a80c30562))) (q (q (w 0x96361801b022a 0x1b0c00d811500a9 0xc546800b004a 0x32027c02d001e) (w 0x111202fca8d002a 0x104084815f01ca 0x13c09180ab04d6 0x942d9805f016a)) (q (w 0x1b0c016858f0036 0x2a34007800300ea 0x492012c0210016 0xa2435f81a1033a) (w 0x52c0178fc3001e 0x2e41e280890496 0xb2c0898ee707b2 0x1b0c094803b02b2))))))) (q (q (q (q (q (q (w 0x6c03a80c30562 0xc546800b004a 0x1eb2016c021001e 0x14541ca89c901ba) (w 0x225c0088cb50232 0x198470784730242 0x3f0c03a901d0de2 0x2402a84010626)) (q (w 0x4c406680210036 0x2a340058129005a 0x2da004c00f0006 0x240038015802a) (w 0x3c0018a8d004a 0x867a0800e8013 0x45401080150289 0x6c0048205030a))) (q (q (w 0xc361800b004a 0x56c5b28a8d001e 0x267d68c748007 0x2f7c001c05b0005) (w 0x3e38a87d48017 0x16200ac22101c1 0xc362401b8286 0x1ed40018e4c8043)) (q (w 0x8d416a8884804b 0xbe0018488805b 0x118201dc00319e9 0xee434940418006) (w 0x19c4026404f8102 0x16600180e280ab 0x169202dc5f100d9 0xc6d1405f8006)))) (q (q (q (w 0x1b60018c6a80c7 0x762038c00303ad 0xc0e940758006 0x1f600181d480f3) (w 0x35b2040c003163d 0xc67740838006 0x26e0018e44810f 0x12fa051c0031435)) (q (w 0xc0e240a58006 0x2b6001811a8157 0x100a03dc00300f5 0xc7a440bd8006) (w 0xe0018156818b 0x1ed202fc06b00bd 0x9ac3da40af815e 0x27e04f87b48193))) (q (q (w 0x18ba058c0b10f69 0x1e8c3da40d3859e 0x35e67087b481ab 0x1ed2041c0830f69) (w 0x18c3da40dd94e6 0x2e605c87b480c7 0x1ed201dc03b0f69 0x52c3da40bd817a)) (q (w 0x38e6fc87b481c3 0x1ed2037c06f0f69 0x2dc3da40cd819a 0x3964fd87b4816f) (w 0x1ed2073c0ef0f69 0x4443da407780ee 0x15e011805681d3 0x1a52077c11d00f1))))) (q (q (q (q (w 0x1f202ac5f900aa 0x8c0ed8079106e 0x5740c080ee81f7 0x2b6056805281df) (w 0x10bc07c851b0201 0x4162ac80b28203 0x34ba084c2110105 0x15434b4111841a)) (q (w 0x3bc0ff405581da 0x1de04f81db00ee 0xa02dc05b003d 0x26c2244003800a) (w 0x2ca002c1fb0076 0x27e079809b9b4a 0x6a077c3310151 0x4142cc401b8926))) (q (q (w 0x26e04d80c681e7 0x2a32082c12b1519 0x634546405180a2 0x4560c28a8c8227) (w 0x2a3208bc3d91519 0x25c546411b82e6 0x4766788a8c812f 0x2a3208fc2af1b69)) (q (w 0x29454641238f0a 0x2e605c8a8c814b 0x2a3205dc0bb1519 0x1ec54640db81b6) (w 0x34615780d080f7 0x2a32092c2ad1519 0x3454640cd819a 0x3160628a8c801b)))) (q (q (q (w 0x2a32094c1491519 0x39454640b7816e 0x39e0738a8c81cb 0x2a32081c1031519) (w 0x4bc071406580ca 0xce019803a81c7 0x46412280e90f59 0xe5480e85e90192)) (q (w 0x8c23980e5020e 0x48444b80111c1e 0x46c0fd800d008e 0x38c05c403b996a) (w 0x41419989fd016e 0x2dc01d8b64816f 0x2d94318810d03f6 0x2de060803b9f86))) (q (q (w 0x14407080af0065 0x2dc0668117023a 0xe547de901c8067 0x225c70780230662) (w 0x2be65a80010022 0xee01d80b782da 0xcc01d815b0739 0x7ec010403396ca)) (q (w 0x8c006809a8077 0x356c01985b3001b 0xce0318b650076 0xca01dc6a71125) (w 0x30406e4033817e 0x35c03780050062 0x8c0fd80b1019a 0x3e2018c033000b)))))) (q (q (q (q (q (w 0x2f4073406f81a2 0x36409d8c228163 0x28fc3c383f71406 0xf8c2db87450e62) (w 0x2543be877507ce 0x41988a4b11b2 0x11cc2178011072a 0x127438a40958a2a)) (q (w 0x49448c8087012a 0x174405881150226 0x11cc65a842f00de 0x8c80e88972086) (w 0x19435680310026 0xc67e18b650066 0x20c05cc129023d 0x31403b804900fa))) (q (q (w 0xc47e181db00ca 0x3f0a018c0bf0066 0x1962d98033801a 0x1e9475340318062) (w 0x2f046f28a2d0cc2 0x225c80e8331072a 0x400884730242 0xc40158e0f196a)) (q (w 0x4340318fc30236 0x540344077816e 0x14c0208fc2802b 0x106018807702b6) (w 0x10401080d50065 0x230a002c0050083 0x4042e8406984e6 0x225c1ca85e90162)))) (q (q (q (w 0x4423990430242 0x104011901d196a 0x174203bc063000a 0xe542f481010212) (w 0x410c0928121112e 0xc465a801108e6 0x44c0028023203a 0x16031804100ee)) (q (w 0x12018c0731231 0x9405f85b30066 0x9614783f2800b 0x13b2019c3950011) (w 0xb443140398072 0xe6409e402d846e 0x48a020c0f70a36 0x1f2031c07d0126))) (q (q (w 0x1ce04980750222 0x1d677786c70fed 0x5a01cc42f0071 0x2840ae81ff0156) (w 0x40c03c807d0052 0x854036401783b6 0x22e40a987ee8053 0x23ca036cb6d068a)) (q (w 0x20fc45688e7011a 0x5402940778fe6 0x1fdc1c988b2802b 0xbfc09b88c280a7) (w 0x2447ff8a950df6 0x1b5400d4079800a 0x21643318775057a 0xe3c08582651356))))) (q (q (q (q (w 0x23cc03b8a0f072e 0x239c3f988fd1aca 0x218c47788ed115a 0x200200dc719107e) (w 0x1b5c00283930072 0x22fa01cc7890ed2 0xe445c87ef02a6 0xe60028fff0df6)) (q (w 0xde203ec00b1a85 0x6c13285f501de 0x1f42d988f300ee 0x272c08586fb0dae) (w 0x20fc45688e70fe6 0x2be200dc719000a 0x27bc46140778096 0xa644b0407d9782))) (q (q (w 0x1841c583c300fa 0x231a03ed01d000a 0x2f0431187ef0a82 0x1f42fa8e2b00f2) (w 0x26ac19886d70e7a 0x3ffc01b80470df6 0x24d2023d01d000a 0x1fdc45980770016)) (q (w 0x140118261008e 0x19ca023c01b0e32 0x33a401b880b0662 0x40740028d490122) (w 0x11e00d80470046 0xe401b833100d9 0x98480e80050122 0x28b404280188073)))) (q (q (q (w 0x3f403a80090e5e 0x1fdc4598eef00a6 0x98401c892d10d2 0x140238023203a) (w 0x26707801b0e32 0x1744048804b0ce5 0x448218897000a 0x2c1c3806e8033)) (q (w 0x1dc429808f10ae 0x1ab4015901d04c2 0x20ec3f480050026 0x546af401b9abe) (w 0x2400c883f0036 0x1c05d4009817e 0x7fc08a807301f6 0x43c03b40078092))) (q (q (w 0x6e3fe88b90033 0x126c3fb80191165 0x407400381210036 0x4400480050046) (w 0x28fc3ba80f28033 0x12a4022850d02aa 0x407403080c70786 0xdc021817a8037)) (q (w 0x33a44058393021e 0x8406d8ddf0036 0x440118007203a 0x6e00480190016) (w 0x115c0cb84cd0269 0x166460186a70d36 0x1de439e814f029a 0x1d43978a2d0dda)))))))) (q (q (q (q (q (w 0x14c49980fd021e 0x6c49687f71166 0x8c003901d000a 0x2400c800b0022) (w 0x351c25480c68037 0xddc397876b09da 0x25940878393085e 0x1ff449588b91a66)) (q (w 0x377c011901d0036 0x4400280210016 0x10bc037401b8032 0x11cc65a90430ba2) (w 0x4c356800b0073 0x407400388971f86 0x2400c801b0046 0x661988ff6800f))) (q (q (w 0xfc29f806b0165 0x8400280d30037 0x3f0a01fc0071f86 0x1e003803f011e) (w 0xdc09080190ba1 0x8c80e88970033 0xc201bc011000a 0x76c0088009018a)) (q (w 0x225a018c0370013 0x1ab4011901d0072 0x1c01880130016 0x1e05f80091f86) (w 0x23dc47981a311f5 0x1922004c7f3115a 0x131454a80cf0282 0x594427880109d2)))) (q (q (q (w 0xddc78582650cee 0x1bac016806906ea 0x27145168a3f137a 0x27bc39e873f1356) (w 0x17d4004826105fe 0xbc003402da03a 0x2a404f80c6805f 0x8c01785b30063)) (q (w 0x13141ae8c28806f 0x10417c82fb1aa6 0x1844012851b01a2 0x25dc442899b1312) (w 0xb442988c3100a 0xbc01b85f50012 0x8c80e86ad000a 0x4c003847f00f6))) (q (q (w 0x4c04080068027 0x4c00a87188027 0xbc03240139f86 0x8c00c901c802b) (w 0x32d200cc011000a 0x43c1ba8a2d003a 0x41988267203a 0x542fa85d10c4a)) (q (w 0x44003847f00f6 0x1ec44b40158032 0x56003801508fe 0xb840938a790011) (w 0x1ec00280c50092 0x76c009800708fe 0x266a7801500ae 0x6600b81150091))))) (q (q (q (q (w 0xa474780f100e1 0x3145eb88070142 0x5400c800903b6 0x1e0ad80070026) (w 0x250407580270f75 0x26400840098fa6 0x2f047de8a2d15a2 0x16401e901d0662)) (q (w 0x2494026809d09a6 0x154065838b0bf2 0x2cc822847901da 0x3f0c00280070116) (w 0xd40a880c28027 0x17cc027808b00b6 0x4e0098fc3000e 0x26c29b8003003d))) (q (q (w 0x1c05480c7012e 0x225c00980648007 0xe2d980028027 0x2fca009c0131c1d) (w 0x1cbc5168779096e 0x40741988bc10a2a 0x8c0008b65072a 0x225c0098011196a)) (q (w 0x4e05f8e0f1f86 0x4e009803b1111 0x4640ba875d0fa5 0x225c48c901d072a) (w 0x440158cb5015e 0x6c00380df000a 0x3fc00340158026 0x2403f80328033)))) (q (q (q (w 0x3480e8119196a 0x440158067112e 0x37c00c80150b66 0x3f0c0098007000a) (w 0x4c00380ad1c1e 0x18a40b74009817e 0x1dea005c00b0042 0x29c043813f00e6)) (q (w 0x5c40980b8801b 0x2c001401183b6 0x3d404982ba8007 0x21c106812100ba) (w 0x4e0038009014a 0x29404380730575 0x90c05a4015800e 0x21da00bc11300a2))) (q (w 0x3400b8073002a 0x1c04380a50026 0x814062400d8012 0x346f64013800e) (w 0x18c0898124801b 0x1c1068087014a 0x158012 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,178),(1,1139547611030356162),(2,1589294),(3,1589400),(4,13020692638),(5,1892576),(6,8855446074959834120374),(7,1008892088102395920),(8,8265073695708532645921),(9,13020422301),(10,13020692625),(15,139104932782286),(17,215),(24,139104932872406),(47,1139534414206222496),(51,15435423783),(64,1974479),(68,195),(74,313096999845667618741219447280234465067037),(81,123708548317337),(95,183),(98,106663366615197),(173,193),(174,1008911880117420065),(729,1884387),(742,1080969473349263407),(803,54103894832584708849975328),(1099,1490998),(1101,1080987068757311552),(1164,1277980),(1458,1835104),(1626,2031736),(1736,1008919579114733632),(2017,252),(2062,1753174),(2081,1687630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574681 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x32d40338647112d 0x173444d80018002 0x2c0028003002a 0x4400640039f86) (w 0xe00480070006 0x16cc7e1801f0061 0x3c04a400d8016 0x45b2891905fa)) (q (w 0x4c65a9043112e 0x8c80e8d910012 0x140058015001a 0x312000c0030102) (w 0x54000815d03b6 0x28c02f40018012 0x1c00480010422 0x2240ad80bf1f86))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574681 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3934,(R u1 Z9 1),(R u1 Z9 1)⟩,Z796,(R (R Z1657 u95 95) u128 128),Z2691⟩,⟨⟨Z309,(R Z4007 u117 117),Z309,Z309⟩,Z966,(R u40 Z1965 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z498,Z4080,Z498,Z498⟩,Z1192,Z2214,Z3467⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,(R Z1388 u95 95),(R Z2377 u109 109),Z3771⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,Z818,(R u98 Z1737 98),(R Z2804 u117 117)⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,(R u82 Z1011 82),(R u40 Z2025 40),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z542,Z4099,Z542,Z542⟩,Z1225,Z2240,Z3553⟩,⟨⟨Z704,Z4166,Z704,Z704⟩,Z1418,Z2474,Z3849⟩⟩,⟨⟨⟨Z175,Z3968,Z175,Z175⟩,(R u82 (R u65 Z864 65) 82),Z1791,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨Z396,(R Z4045 u117 117),Z396,Z396⟩,(R u18 Z1087 18),(R u34 Z2119 34),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z561,Z4116,Z561,Z561⟩,Z1273,Z2267,Z3617⟩,⟨Z752,Z1440,Z2594,Z3899⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3986,(R u65 Z226 65),(R u65 Z226 65)⟩,Z926,(R u98 Z1839 98),Z2965⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1159,(R u98 Z2163 98),Z3351⟩,⟨⟨Z612,(R Z4132 u109 109),Z612,Z612⟩,(R u82 Z1322 82),Z2333,Z3684⟩,⟨Z780,Z1503,(R Z2644 u123 123),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z806,(R u98 (R u65 Z1689 65) 98),Z2696⟩,⟨⟨Z316,Z4011,Z316,Z316⟩,(R u18 Z972 18),(R Z2005 u104 104),Z3111⟩,⟨⟨Z513,(R Z4084 u109 109),Z513,Z513⟩,Z1210,(R Z2221 u123 123),Z3493⟩,⟨⟨Z652,Z4154,Z652,Z652⟩,(R (R Z1393 u95 95) u123 123),(R u127 Z2418 127),Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,Z822,(R u98 (R Z1745 u66 66) 98),(R u127 Z2849 127)⟩,⟨⟨Z342,Z4031,Z342,Z342⟩,Z1027,Z2064,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z546,(R Z4104 u109 109),Z546,Z546⟩,Z1229,Z2252,Z3572⟩,⟨Z719,Z1425,(R (R Z2487 u104 104) u128 128),Z3861⟩⟩,⟨⟨⟨Z186,Z3972,Z186,Z186⟩,(R u82 Z901 82),Z1796,(R u61 Z2919 61)⟩,⟨⟨(R Z403 u104 104),Z4049,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1114 82),(R u34 Z2131 34),Z3318⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,Z1282,Z2271,Z3632⟩,⟨Z761,Z1444,(R (R Z2619 u55 55) u59 59),Z3903⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3993,(R u65 Z237 65),(R u65 Z237 65)⟩,Z948,Z1854,Z2994⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1168,(R (R Z2193 u47 47) u59 59),Z3424⟩,⟨⟨Z616,Z4137,Z616,Z616⟩,(R u82 Z1334 82),Z2342,Z3719⟩,⟨Z784,Z1515,Z2652,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3942,(R u65 Z30 65),(R u65 Z30 65)⟩,Z810,(R u34 Z1720 34),(R u61 Z2718 61)⟩,⟨⟨Z320,Z4015,Z320,Z320⟩,(R u82 Z997 82),(R Z2009 u104 104),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z524,Z4090,Z524,Z524⟩,Z1214,Z2226,Z3521⟩,⟨⟨Z671,(R Z4158 u117 117),Z671,Z671⟩,Z1399,(R Z2430 u109 109),Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,Z827,Z1769,Z2859⟩,⟨⟨Z346,Z4037,Z346,Z346⟩,Z1051,Z2080,(R u61 Z3184 61)⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,Z1235,Z2256,Z3579⟩,⟨(R Z723 u94 94),Z1429,(R Z2539 u117 117),Z3868⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3976 u117 117),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z907 82),(R u34 Z1802 34),Z2947⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1135,(R u98 Z2145 98),Z3325⟩,⟨⟨Z593,(R Z4124 u109 109),Z593,Z593⟩,(R u18 Z1290 18),(R u61 Z2286 61),Z3641⟩,⟨(R Z771 u95 95),(R u61 Z1456 61),Z2624,Z3907⟩⟩,⟨⟨⟨Z275,(R Z3997 u109 109),Z275,Z275⟩,Z952,(R u40 (R u34 Z1916 34) 40),Z3003⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1179 u95 95),Z2198,Z3445⟩,⟨⟨Z620,Z4142,Z620,Z620⟩,(R Z1362 u31 31),Z2354,Z3745⟩,⟨Z788,Z1617,Z2673,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3946,(R u1 Z89 1),(R u1 Z89 1)⟩,Z814,(R u98 Z1731 98),Z2795⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,(R u82 Z1007 82),(R u40 Z2017 40),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,Z1218,Z2231,Z3539⟩,⟨⟨Z692,Z4162,Z692,Z692⟩,Z1404,(R (R Z2458 u47 47) u64 64),Z3829⟩⟩,⟨⟨⟨Z159,Z3963,Z159,Z159⟩,(R u18 (R u1 Z838 1) 18),Z1780,Z2898⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,(R Z1072 u117 117),Z2106,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z557,Z4112,Z557,Z557⟩,Z1262,Z2261,Z3603⟩,⟨(R (R Z748 u31 31) u47 47),Z1436,(R u98 (R u82 Z2577 82) 98),Z3895⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3980,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z914 82),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),(R Z4060 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3335⟩,⟨⟨Z601,(R (R Z4128 u109 109) u117 117),Z601,Z601⟩,(R u18 Z1299 18),Z2329,Z3649⟩,⟨(R Z776 u95 95),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2633,Z3911⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4003,(R Z296 u66 66),(R Z296 u66 66)⟩,Z962,(R u98 Z1948 98),Z3016⟩,⟨⟨Z486,Z4076,Z486,Z486⟩,Z1184,Z2205,Z3462⟩,⟨⟨Z631,Z4146,Z631,Z631⟩,(R (R Z1367 u31 31) u59 59),Z2370,Z3762⟩,⟨Z792,Z1649,Z2681,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3935 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z797,(R u34 (R u1 Z1663 1) 34),Z2692⟩,⟨⟨Z310,(R Z4008 u117 117),Z310,Z310⟩,Z967,(R (R Z1984 u47 47) u55 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4081,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1197,(R Z2217 u123 123),Z3488⟩,⟨⟨Z646,Z4151,Z646,Z646⟩,(R (R Z1389 u95 95) u123 123),(R Z2380 u109 109),Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3951 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,Z819,(R u98 Z1739 98),(R u127 Z2837 127)⟩,⟨⟨Z336,Z4027,Z336,Z336⟩,(R u82 Z1012 82),(R u40 Z2026 40),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z543,Z4100,Z543,Z543⟩,Z1226,Z2241,Z3559⟩,⟨⟨Z706,Z4167,Z706,Z706⟩,Z1421,(R (R Z2482 u104 104) u128 128),Z3854⟩⟩,⟨⟨⟨Z176,Z3969,Z176,Z176⟩,(R u82 (R u65 Z866 65) 82),Z1792,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z400,Z4046,Z400,Z400⟩,(R u82 Z1103 82),(R u34 Z2122 34),(R u127 Z3260 127)⟩,⟨⟨Z562,Z4117,Z562,Z562⟩,Z1274,Z2268,Z3618⟩,⟨Z754,Z1441,Z2604,Z3900⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3987,(R u65 Z231 65),(R u65 Z231 65)⟩,Z934,(R u98 Z1840 98),Z2989⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1161,Z2166,Z3352⟩,⟨⟨Z613,Z4134,Z613,Z613⟩,(R u82 Z1323 82),Z2338,Z3697⟩,⟨Z781,Z1512,(R Z2645 u123 123),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,Z807,(R u98 (R u65 Z1692 65) 98),Z2697⟩,⟨⟨Z317,Z4012,Z317,Z317⟩,(R u18 Z982 18),(R Z2006 u104 104),Z3112⟩,⟨⟨Z518,Z4085,Z518,Z518⟩,Z1211,(R Z2222 u123 123),Z3495⟩,⟨⟨Z656,Z4155,Z656,Z656⟩,Z1394,(R u127 Z2425 127),Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,Z823,Z1746,(R u127 Z2850 127)⟩,⟨⟨Z343,Z4032,Z343,Z343⟩,Z1038,Z2065,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,Z1230,Z2253,Z3575⟩,⟨(R Z720 u94 94),Z1426,Z2488,Z3863⟩⟩,⟨⟨⟨Z187,Z3973,Z187,Z187⟩,(R u82 Z902 82),Z1799,Z2922⟩,⟨⟨(R Z404 u104 104),Z4050,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1115 82),(R u34 Z2134 34),Z3319⟩,⟨⟨Z586,Z4121,Z586,Z586⟩,Z1285,Z2273,Z3633⟩,⟨Z763,Z1445,(R (R Z2620 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3994,(R u65 Z238 65),(R u65 Z238 65)⟩,Z949,Z1866,Z2995⟩,⟨⟨(R u65 Z446 65),(R Z4069 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1171,(R (R Z2195 u47 47) u59 59),Z3434⟩,⟨⟨Z617,Z4138,Z617,Z617⟩,Z1341,Z2343,Z3722⟩,⟨Z785,Z1516,Z2655,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z811,(R u34 Z1721 34),Z2753⟩,⟨⟨Z328,Z4016,Z328,Z328⟩,(R u82 Z998 82),(R u40 Z2013 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z525,Z4092,Z525,Z525⟩,Z1215,Z2228,Z3524⟩,⟨⟨Z679,(R Z4159 u117 117),Z679,Z679⟩,Z1400,Z2435,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z828,Z1770,(R u40 Z2878 40)⟩,⟨⟨Z348,Z4038,Z348,Z348⟩,Z1052,Z2089,(R u61 Z3187 61)⟩,⟨⟨Z554,(R Z4109 u117 117),Z554,Z554⟩,Z1238,Z2257,Z3582⟩,⟨Z724,Z1430,(R u34 (R u18 Z2551 18) 34),Z3874⟩⟩,⟨⟨⟨Z194,Z3977,Z194,Z194⟩,(R u82 Z909 82),(R u34 Z1803 34),Z2948⟩,⟨⟨(R u1 Z415 1),(R Z4055 u109 109),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1150 u31 31),(R u98 Z2148 98),Z3327⟩,⟨⟨Z594,(R Z4125 u109 109),Z594,Z594⟩,(R u18 Z1293 18),(R u61 Z2295 61),Z3642⟩,⟨(R Z773 u95 95),(R u61 Z1457 61),Z2627,(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z276,(R Z3998 u109 109),Z276,Z276⟩,Z953,(R u40 (R u34 Z1917 34) 40),Z3004⟩,⟨⟨(R u65 Z452 65),Z4073,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1180 u95 95),Z2200,Z3449⟩,⟨⟨Z621,(R Z4143 u117 117),Z621,Z621⟩,(R (R Z1363 u31 31) u59 59),Z2367,Z3756⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),Z2678,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3947,(R u1 Z92 1),(R u1 Z92 1)⟩,Z815,(R u98 Z1732 98),Z2799⟩,⟨⟨Z332,Z4022,Z332,Z332⟩,(R u82 Z1008 82),(R u40 Z2019 40),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z536,Z4096,Z536,Z536⟩,Z1222,Z2233,Z3540⟩,⟨⟨Z698,Z4163,Z698,Z698⟩,Z1407,Z2462,Z3830⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3964,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R u1 Z840 1) 18),Z1781,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨Z374,Z4042,Z374,Z374⟩,Z1076,(R Z2112 u109 109),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z558,Z4113,Z558,Z558⟩,Z1265,Z2262,Z3613⟩,⟨(R (R Z749 u31 31) u47 47),Z1437,(R u98 (R u82 Z2583 82) 98),Z3896⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3982,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2158 98),Z3337⟩,⟨⟨Z608,(R Z4129 u109 109),Z608,Z608⟩,(R u18 Z1305 18),Z2330,Z3651⟩,⟨Z777,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2636,Z3912⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4004,(R Z298 u66 66),(R Z298 u66 66)⟩,Z963,(R u98 Z1949 98),Z3017⟩,⟨⟨Z488,Z4077,Z488,Z488⟩,Z1187,Z2207,Z3463⟩,⟨⟨Z633,Z4147,Z633,Z633⟩,Z1369,Z2371,Z3763⟩,⟨Z793,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2682,(R Z3930 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,Z804,(R u34 (R u1 Z1668 1) 34),Z2693⟩,⟨⟨Z314,Z4009,Z314,Z314⟩,Z970,Z2002,(R Z3095 u59 59)⟩,⟨⟨(R Z510 u66 66),Z4082,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1200,(R Z2219 u123 123),Z3489⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,(R (R Z1390 u95 95) u123 123),(R u127 Z2414 127),Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,Z820,(R u98 Z1740 98),(R u127 Z2840 127)⟩,⟨⟨Z340,(R Z4029 u117 117),Z340,Z340⟩,Z1021,(R u40 Z2029 40),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z544,Z4101,Z544,Z544⟩,Z1227,Z2242,Z3560⟩,⟨Z715,Z1423,(R (R Z2485 u104 104) u128 128),Z3858⟩⟩,⟨⟨⟨Z184,Z3970,Z184,Z184⟩,(R u18 Z890 18),Z1793,Z2912⟩,⟨⟨(R Z401 u104 104),Z4047,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1108 82),(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z563,Z4118,Z563,Z563⟩,Z1277,Z2269,Z3619⟩,⟨Z757,Z1442,(R (R Z2615 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3988,(R u65 Z232 65),(R u65 Z232 65)⟩,Z935,(R u98 Z1841 98),Z2990⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1165,Z2170,Z3397⟩,⟨⟨Z614,Z4135,Z614,Z614⟩,(R u82 Z1328 82),Z2339,Z3706⟩,⟨Z782,Z1513,(R Z2646 u123 123),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3940,(R u65 Z28 65),(R u65 Z28 65)⟩,Z808,(R u98 (R u65 Z1694 65) 98),Z2699⟩,⟨⟨Z318,Z4013,Z318,Z318⟩,(R u18 Z983 18),(R Z2007 u104 104),Z3113⟩,⟨⟨Z519,Z4086,Z519,Z519⟩,Z1212,Z2223,Z3496⟩,⟨⟨Z658,Z4156,Z658,Z658⟩,Z1395,(R u127 Z2427 127),Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3956 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z825,Z1754,(R u127 Z2852 127)⟩,⟨⟨Z344,Z4035,Z344,Z344⟩,Z1039,Z2076,Z3177⟩,⟨⟨Z548,Z4106,Z548,Z548⟩,Z1231,Z2254,Z3577⟩,⟨(R Z721 u94 94),Z1427,Z2513,Z3864⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3974,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z903 82),(R u40 (R u34 Z1800 34) 40),(R u61 Z2930 61)⟩,⟨⟨(R Z405 u104 104),Z4052,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1121 82),(R u34 Z2135 34),Z3321⟩,⟨⟨Z588,Z4122,Z588,Z588⟩,Z1286,Z2275,Z3635⟩,⟨Z765,Z1446,Z2621,Z3905⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3995,(R u65 Z239 65),(R u65 Z239 65)⟩,Z950,(R (R Z1903 u109 109) u117 117),Z2997⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1176 u95 95),(R (R Z2196 u47 47) u59 59),Z3437⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,Z1343,Z2344,Z3724⟩,⟨Z786,Z1525,Z2656,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z812,(R u34 (R Z1729 u2 2) 34),Z2793⟩,⟨⟨Z329,Z4017,Z329,Z329⟩,(R u82 Z999 82),(R u40 Z2014 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z529,(R Z4093 u117 117),Z529,Z529⟩,Z1216,Z2229,Z3525⟩,⟨⟨Z681,(R Z4160 u117 117),Z681,Z681⟩,Z1401,(R u40 Z2446 40),Z3823⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,(R u18 (R u1 Z833 1) 18),Z1777,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z349,Z4039,Z349,Z349⟩,Z1057,Z2093,(R Z3203 u64 64)⟩,⟨⟨Z555,Z4110,Z555,Z555⟩,Z1248,Z2258,Z3586⟩,⟨(R Z746 u47 47),Z1432,(R u34 (R u18 Z2557 18) 34),Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3978,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z910 82),(R u40 (R u34 Z1811 34) 40),Z2958⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3328⟩,⟨⟨Z597,(R Z4126 u109 109),Z597,Z597⟩,(R u18 Z1296 18),(R u61 Z2296 61),Z3644⟩,⟨(R Z774 u95 95),(R u61 Z1467 61),Z2630,Z3909⟩⟩,⟨⟨⟨Z287,Z3999,Z287,Z287⟩,Z960,(R u98 Z1936 98),Z3013⟩,⟨⟨Z471,(R Z4074 u117 117),Z471,Z471⟩,(R Z1181 u95 95),Z2201,Z3452⟩,⟨⟨Z622,(R Z4144 u117 117),Z622,Z622⟩,(R (R Z1364 u31 31) u59 59),Z2368,Z3758⟩,⟨Z790,(R (R Z1630 u31 31) u64 64),Z2679,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3948,(R u1 Z100 1),(R u1 Z100 1)⟩,Z816,(R u98 Z1735 98),(R Z2800 u117 117)⟩,⟨⟨Z333,Z4023,Z333,Z333⟩,(R u82 Z1009 82),(R u40 Z2020 40),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z539,Z4097,Z539,Z539⟩,Z1223,Z2235,Z3542⟩,⟨⟨Z701,Z4164,Z701,Z701⟩,Z1412,Z2465,Z3832⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3965,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 (R u65 Z859 65) 82),Z1789,(R Z2907 u128 128)⟩,⟨⟨Z382,Z4043,Z382,Z382⟩,(R u18 Z1077 18),(R Z2115 u109 109),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z559,(R Z4114 u109 109),Z559,Z559⟩,Z1267,Z2265,Z3614⟩,⟨(R (R Z750 u31 31) u47 47),Z1438,(R u98 (R u82 Z2586 82) 98),Z3897⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3983,(R u65 Z221 65),(R u65 Z221 65)⟩,Z917,(R u98 Z1828 98),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1156,(R u98 Z2160 98),Z3339⟩,⟨⟨Z610,(R Z4130 u109 109),Z610,Z610⟩,(R u18 Z1306 18),Z2331,Z3680⟩,⟨Z778,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2641 u123 123),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z300,Z4005,Z300,Z300⟩,Z964,(R u98 Z1950 98),Z3071⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,Z1190,Z2209,Z3464⟩,⟨⟨Z634,Z4148,Z634,Z634⟩,Z1370,Z2374,Z3764⟩,⟨Z794,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2683,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,(R u34 (R u1 Z1669 1) 34),Z2694⟩,⟨⟨Z315,Z4010,Z315,Z315⟩,(R u18 Z971 18),Z2003,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z512,(R Z4083 u109 109),Z512,Z512⟩,Z1202,(R Z2220 u123 123),Z3491⟩,⟨⟨Z650,(R Z4153 u117 117),Z650,Z650⟩,(R (R Z1392 u95 95) u123 123),(R u127 Z2416 127),Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3953,(R u65 Z118 65),(R u65 Z118 65)⟩,Z821,(R u98 Z1742 98),(R u127 Z2841 127)⟩,⟨⟨Z341,Z4030,Z341,Z341⟩,Z1023,(R u40 Z2031 40),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,Z1228,Z2250,Z3561⟩,⟨(R Z718 u94 94),Z1424,(R (R Z2486 u104 104) u128 128),Z3860⟩⟩,⟨⟨⟨Z185,(R Z3971 u109 109),Z185,Z185⟩,(R u18 (R Z900 u2 2) 18),Z1795,(R u61 Z2918 61)⟩,⟨⟨(R Z402 u104 104),Z4048,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1109 82),(R u34 Z2126 34),Z3317⟩,⟨⟨Z564,(R Z4119 u117 117),Z564,Z564⟩,Z1280,Z2270,Z3620⟩,⟨Z759,Z1443,(R (R Z2616 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3992,(R u65 Z233 65),(R u65 Z233 65)⟩,Z940,(R Z1850 u104 104),Z2992⟩,⟨⟨(R u65 Z441 65),Z4067,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1167,(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨⟨Z615,(R Z4136 u117 117),Z615,Z615⟩,(R u82 Z1329 82),Z2341,Z3716⟩,⟨Z783,Z1514,Z2647,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3941,(R u65 Z29 65),(R u65 Z29 65)⟩,Z809,(R u98 (R u65 Z1695 65) 98),(R u61 Z2705 61)⟩,⟨⟨Z319,Z4014,Z319,Z319⟩,(R u18 Z984 18),(R Z2008 u104 104),Z3117⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,Z1213,Z2224,Z3500⟩,⟨⟨(R Z666 u109 109),Z4157,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1397,(R u127 Z2428 127),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,Z826,Z1763,(R Z2855 u117 117)⟩,⟨⟨Z345,Z4036,Z345,Z345⟩,Z1048,Z2077,(R u61 Z3183 61)⟩,⟨⟨Z550,Z4107,Z550,Z550⟩,Z1234,Z2255,Z3578⟩,⟨(R Z722 u94 94),Z1428,(R Z2537 u117 117),Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3975,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z906 82),(R u34 Z1801 34),Z2946⟩,⟨⟨(R u1 Z411 1),Z4053,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,(R u34 Z2137 34),Z3324⟩,⟨⟨Z590,Z4123,Z590,Z590⟩,Z1288,(R u61 Z2282 61),Z3639⟩,⟨Z768,Z1447,Z2623,Z3906⟩⟩,⟨⟨⟨Z247,Z3996,Z247,Z247⟩,Z951,Z1905,Z2998⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1177 u95 95),Z2197,Z3439⟩,⟨⟨Z619,Z4140,Z619,Z619⟩,Z1349,Z2345,Z3741⟩,⟨Z787,Z1606,Z2670,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3945,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z813,(R u98 Z1730 98),Z2794⟩,⟨⟨Z330,Z4019,Z330,Z330⟩,(R u82 Z1000 82),(R u40 Z2016 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z530,(R Z4094 u117 117),Z530,Z530⟩,Z1217,Z2230,Z3536⟩,⟨⟨Z690,(R Z4161 u117 117),Z690,Z690⟩,Z1402,(R u40 Z2453 40),Z3828⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u18 (R u1 Z836 1) 18),Z1779,Z2889⟩,⟨⟨Z352,(R Z4040 u109 109),Z352,Z352⟩,Z1063,Z2100,Z3220⟩,⟨⟨Z556,Z4111,Z556,Z556⟩,Z1260,Z2259,Z3602⟩,⟨(R (R Z747 u31 31) u47 47),Z1433,(R u34 (R u18 Z2561 18) 34),Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3979,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z912 82),(R u40 (R u34 Z1812 34) 40),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4058,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3333⟩,⟨⟨Z598,(R Z4127 u109 109),Z598,Z598⟩,(R u18 Z1297 18),(R Z2298 u47 47),Z3645⟩,⟨(R Z775 u95 95),Z1490,Z2632,Z3910⟩⟩,⟨⟨⟨Z288,Z4000,Z288,Z288⟩,Z961,(R u98 Z1937 98),Z3015⟩,⟨⟨(R Z484 u2 2),Z4075,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1182,Z2203,Z3460⟩,⟨⟨Z628,Z4145,Z628,Z628⟩,(R (R Z1366 u31 31) u59 59),Z2369,Z3760⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),Z2680,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,Z817,(R u98 Z1736 98),(R Z2802 u117 117)⟩,⟨⟨Z334,(R Z4024 u109 109),Z334,Z334⟩,(R u82 Z1010 82),(R u40 Z2021 40),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z541,Z4098,Z541,Z541⟩,Z1224,Z2236,Z3543⟩,⟨⟨Z702,Z4165,Z702,Z702⟩,Z1413,Z2468,Z3848⟩⟩,⟨⟨⟨Z172,Z3966,Z172,Z172⟩,(R u82 (R u65 Z862 65) 82),Z1790,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z391,Z4044,Z391,Z391⟩,(R u18 Z1081 18),Z2117,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z560,Z4115,Z560,Z560⟩,Z1268,Z2266,Z3616⟩,⟨Z751,Z1439,(R u98 (R u82 Z2587 82) 98),Z3898⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3984,(R u65 Z225 65),(R u65 Z225 65)⟩,Z922,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1158,(R u98 Z2161 98),Z3341⟩,⟨⟨Z611,(R Z4131 u109 109),Z611,Z611⟩,(R u82 Z1316 82),Z2332,Z3683⟩,⟨Z779,(R (R Z1499 u95 95) u125 125),(R Z2642 u123 123),Z3914⟩⟩,⟨⟨⟨Z308,Z4006,Z308,Z308⟩,Z965,Z1958,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,Z1191,Z2211,Z3465⟩,⟨⟨Z643,Z4149,Z643,Z643⟩,Z1375,Z2375,Z3765⟩,⟨Z795,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2690,Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
