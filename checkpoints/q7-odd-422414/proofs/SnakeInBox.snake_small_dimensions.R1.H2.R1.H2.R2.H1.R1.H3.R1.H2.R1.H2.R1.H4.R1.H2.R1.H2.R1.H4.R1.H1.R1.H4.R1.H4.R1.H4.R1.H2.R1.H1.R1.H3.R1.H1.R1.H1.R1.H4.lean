import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2564976 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 1745101) (lf 117659958689846) (lf 17314168838)) (node (lf 7969822190145161576596) (lf 5973401625) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 129207784521898) (lf 127005875364007) (lf 127005875364007)) (node (lf 16308953267) (lf 3457327) (lf 16308953267) (lf 16308953267))) (node (node (lf 1215997189164187654) (lf 58829979607051) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 14698143899) (lf 1810525) (lf 14698143899) (lf 14698143899)) (node (lf 58827026571307) (lf 134706483716275) (lf 58827026571307) (lf 58827026571307)) (node (lf 11437260579666835947558) (lf 3162439) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 1728691) (lf 63228026216531) (lf 1728691) (lf 1728691)) (node (lf 86441664234464075638292494) (lf 6376054815) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 15906218155) (lf 2007229) (lf 15906218155) (lf 15906218155)) (node (lf 101717107974297) (lf 3162467) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10671562903) (lf 16443449557) (lf 10671562903) (lf 10671562903)) (node (lf 10805829789) (lf 127008828350631) (lf 10805829789) (lf 10805829789)) (node (lf 1450033) (lf 3547567) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 3187075) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4764917767) (lf 179226167271430) (lf 1753174) (lf 4764917767)) (node (lf 32437673631771) (lf 119311441666201) (lf 32437673631771) (lf 32437673631771)) (node (lf 1384489) (lf 15906726061) (lf 1384489) (lf 1384489)) (node (lf 7852204085) (lf 3309875) (lf 7852204085) (lf 7852204085))) (node (node (lf 11745353871) (lf 15772377291) (lf 11745353871) (lf 11745353871)) (node (lf 51129505521691) (lf 14832853205) (lf 51129505521691) (lf 51129505521691)) (node (lf 10994736881380184383498) (lf 133605831098546) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 101717107957927) (lf 3424599) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 99516339658901) (lf 133605361377491) (lf 99516339658901) (lf 99516339658901)) (node (lf 86441664369572064459407374) (lf 63229100089443) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 26941189349391) (lf 25636356158) (lf 26941189349391) (lf 26941189349391)) (node (lf 1531963) (lf 3457383) (lf 1531963) (lf 1531963))) (node (node (lf 118208171548823) (lf 48934106488855) (lf 118208171548823) (lf 118208171548823)) (node (lf 1417385) (lf 127008761233574) (lf 1417385) (lf 1417385)) (node (lf 11879702697) (lf 3277079) (lf 11879702697) (lf 11879702697)) (node (lf 12685107373) (lf 3383707) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 5033287691) (lf 127008023060679) (lf 1982578) (lf 5033287691)) (node (lf 50029859659787) (lf 12765570287955625001034) (lf 50029859659787) (lf 50029859659787)) (node (lf 11342766217) (lf 202317388120112) (lf 11342766217) (lf 11342766217)) (node (lf 12685090997) (lf 3522875) (lf 12685090997) (lf 12685090997))) (node (node (lf 1237141) (lf 13624729743) (lf 1237141) (lf 1237141)) (node (lf 6936696433977169445004) (lf 14832853149) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129205167055019) (lf 16443662549) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135846) (lf 3391835) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 30238650343447) (lf 1744981) (lf 30238650343447) (lf 30238650343447)) (node (lf 87971601760398) (lf 15705358563) (lf 87971601760398) (lf 87971601760398)) (node (lf 11142112670088899674126) (lf 3227907) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 11584834534455803985946) (lf 3375473) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 14429905047) (lf 12617996332616565440534) (lf 14429905047) (lf 14429905047)) (node (lf 1368103) (lf 1925227) (lf 1368103) (lf 1368103)) (node (lf 1378164161762459699) (lf 3473695) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 4228341815) (lf 3506559) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1171471) (lf 15638012103) (lf 1171471) (lf 1171471)) (node (lf 12550643867) (lf 120960977617098) (lf 12550643867) (lf 12550643867)) (node (lf 15637881001) (lf 63228563054643) (lf 15637881001) (lf 15637881001)) (node (lf 1499191) (lf 3195205) (lf 1499191) (lf 1499191))) (node (node (lf 1466519) (lf 13557612686) (lf 1466519) (lf 1466519)) (node (lf 8117414157133615890572) (lf 778327) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 3288703019) (lf 206715971371064) (lf 3288703019) (lf 3288703019)) (node (lf 1515577) (lf 3375457) (lf 1515577) (lf 1515577))) (node (node (lf 47830836371463) (lf 6241820693) (lf 47830836371463) (lf 47830836371463)) (node (lf 2214846493) (lf 1612345848116297798) (lf 2214846493) (lf 2214846493)) (node (lf 96768768688294) (lf 3350935) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643826842) (lf 3342709) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 119307817394325) (lf 118211594469526) (lf 119307817394325) (lf 119307817394325)) (node (lf 56628540137479) (lf 129207851638955) (lf 56628540137479) (lf 56628540137479)) (node (lf 12550840499) (lf 3309861) (lf 12550840499) (lf 12550840499)) (node (lf 4228309023) (lf 1294366) (lf 4228309023) (lf 4228309023))))) (node (node (node (node (lf 1543626759) (lf 14228750536) (lf 119858981978166) (lf 1543626759)) (node (lf 7969822190145161576584) (lf 729173) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 100067236446375) (lf 1941613) (lf 100067236446375) (lf 100067236446375)) (node (lf 16308986035) (lf 3506479) (lf 16308986035) (lf 16308986035))) (node (node (lf 11745353871) (lf 14698520779) (lf 11745353871) (lf 11745353871)) (node (lf 14698373275) (lf 6241869909) (lf 14698373275) (lf 14698373275)) (node (lf 32438747488267) (lf 134156727894226) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437260579666835947542) (lf 3211591) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 945853788618670228) (lf 120410953392339) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 86441664369572614550798358) (lf 761889) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685025453) (lf 1941693) (lf 12685025453) (lf 12685025453)) (node (lf 101717107875993) (lf 3342691) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 12282175639) (lf 14564368533) (lf 12282175639) (lf 12282175639)) (node (lf 10805829785) (lf 127558852821190) (lf 10805829785) (lf 10805829785)) (node (lf 3288719405) (lf 3383707) (lf 3288719405) (lf 3288719405)) (node (lf 103916399665309) (lf 3219847) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 11342651529) (lf 179227241013254) (lf 1785946) (lf 11342651529)) (node (lf 50029859676187) (lf 119311374647496) (lf 50029859676187) (lf 50029859676187)) (node (lf 3288670247) (lf 893033) (lf 3288670247) (lf 3288670247)) (node (lf 12416622771) (lf 3424567) (lf 12416622771) (lf 12416622771))) (node (node (lf 87970460827784) (lf 128657491853515) (lf 87970460827784) (lf 87970460827784)) (node (lf 51131384569883) (lf 121510733455517) (lf 51131384569883) (lf 51131384569883)) (node (lf 102816082665643) (lf 2007157) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107957911) (lf 3490135) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 117108525703317) (lf 14698602707) (lf 117108525703317) (lf 117108525703317)) (node (lf 88521357582479) (lf 194620672491619) (lf 88521357582479) (lf 88521357582479)) (node (lf 26941189316623) (lf 3162371) (lf 26941189316623) (lf 26941189316623)) (node (lf 32439015923739) (lf 3391851) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 118209782161559) (lf 12617996333166656897094) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482921) (lf 1908841) (lf 1482921) (lf 1482921)) (node (lf 1466419) (lf 3522841) (lf 1466419) (lf 1466419)) (node (lf 12685107357) (lf 3408255) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 2885902347) (lf 15503909063) (lf 119861129461846) (lf 2885902347)) (node (lf 50031738740763) (lf 12765570287955625000986) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637749927) (lf 1990771) (lf 15637749927) (lf 15637749927)) (node (lf 16443187381) (lf 3350935) (lf 16443187381) (lf 16443187381))) (node (node (lf 1269909) (lf 1654982) (lf 1269909) (lf 1269909)) (node (lf 8117288054694580748428) (lf 14832803997) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102266259734699) (lf 16443662517) (lf 102266259734699) (lf 102266259734699)) (node (lf 101167352135830) (lf 3490139) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 47830836387863) (lf 6241820755) (lf 47830836387863) (lf 47830836387863)) (node (lf 87421510402190) (lf 16242229475) (lf 87421510402190) (lf 87421510402190)) (node (lf 11142112670088899641358) (lf 3260675) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 11584834533905444192282) (lf 3482023) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 118209782210711) (lf 118761685926086) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239724216359) (lf 1630362445917470762) (lf 30239724216359) (lf 30239724216359)) (node (lf 1378164162030895155) (lf 3490079) (lf 1378164162030895155) (lf 1378164162030895155)) (node (lf 4228341807) (lf 3539327) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 25840603750411) (lf 15638143177) (lf 25840603750411) (lf 25840603750411)) (node (lf 14698127515) (lf 120960977617050) (lf 14698127515) (lf 14698127515)) (node (lf 15637749897) (lf 1666395641519685682) (lf 15637749897) (lf 15637749897)) (node (lf 31339772796967) (lf 3227973) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 1728663) (lf 1728595) (lf 1728663) (lf 1728663)) (node (lf 1302559) (lf 778271) (lf 1302559) (lf 1302559)) (node (lf 4094042157) (lf 206715166064696) (lf 4094042157) (lf 4094042157)) (node (lf 3825655861) (lf 3490145) (lf 3825655861) (lf 3825655861))) (node (node (lf 47832447049751) (lf 14564368595) (lf 47832447049751) (lf 47832447049751)) (node (lf 2214846489) (lf 1612345848116297766) (lf 2214846489) (lf 2214846489)) (node (lf 96768768688270) (lf 3449251) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643761306) (lf 3252619) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 119309428072601) (lf 1777753) (lf 119309428072601) (lf 119309428072601)) (node (lf 100617059377319) (lf 129758144512202) (lf 100617059377319) (lf 100617059377319)) (node (lf 16308936883) (lf 3326245) (lf 16308936883) (lf 16308936883)) (node (lf 4228243487) (lf 119857371365406) (lf 4228243487) (lf 4228243487))))) (node (node (node (node (lf 2617368583) (lf 1630279) (lf 126456051843126) (lf 2617368583)) (node (lf 7969822190145161560200) (lf 729113) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 126455515512999) (lf 7315742765) (lf 126455515512999) (lf 126455515512999)) (node (lf 3825639475) (lf 3522863) (lf 3825639475) (lf 3825639475))) (node (node (lf 1302671) (lf 15772262603) (lf 1302671) (lf 1302671)) (node (lf 981886983952629915) (lf 6241869853) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 58827831894059) (lf 134156727894194) (lf 58827831894059) (lf 58827831894059)) (node (lf 11437260579666835849238) (lf 3359063) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 10537345173) (lf 133605092925651) (lf 10537345173) (lf 10537345173)) (node (lf 86441664369572614550798350) (lf 1585318752055656480) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15906250925) (lf 1810621) (lf 15906250925) (lf 15906250925)) (node (lf 101717040857256) (lf 3359079) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 14429659287) (lf 1761367) (lf 14429659287) (lf 14429659287)) (node (lf 10805813401) (lf 127558852821158) (lf 10805813401) (lf 10805813401)) (node (lf 3288719401) (lf 3211535) (lf 3288719401) (lf 3288719401)) (node (lf 12685107381) (lf 3416479) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 13490135177) (lf 14430052551) (lf 1884262) (lf 13490135177)) (node (lf 50031738724379) (lf 51133398278171) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879653543) (lf 7315726385) (lf 11879653543) (lf 11879653543)) (node (lf 12685058227) (lf 3522871) (lf 12685058227) (lf 12685058227))) (node (node (lf 96767761825932) (lf 14832738507) (lf 96767761825932) (lf 96767761825932)) (node (lf 51131384602653) (lf 14832853197) (lf 51131384602653) (lf 51131384602653)) (node (lf 129204361732267) (lf 7852679253) (lf 129204361732267) (lf 129204361732267)) (node (lf 101717107859607) (lf 3539287) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 954862087519273109) (lf 16309215443) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 87971601793174) (lf 194621209395299) (lf 87971601793174) (lf 87971601793174)) (node (lf 25841409253391) (lf 3187075) (lf 25841409253391) (lf 25841409253391)) (node (lf 11584834534455804051498) (lf 3457387) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 12282224791) (lf 12617996333166656897046) (lf 12282224791) (lf 12282224791)) (node (lf 1482925) (lf 860263) (lf 1482925) (lf 1482925)) (node (lf 63225610018867) (lf 3408159) (lf 63225610018867) (lf 63225610018867)) (node (lf 12685058205) (lf 3441023) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 11611119757) (lf 126458200129735) (lf 11611119757) (lf 11611119757)) (node (lf 50031738707979) (lf 12765570287955624935450) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416589993) (lf 64329148555315) (lf 12416589993) (lf 12416589993)) (node (lf 12685058197) (lf 3547567) (lf 12685058197) (lf 12685058197))) (node (node (lf 1466517) (lf 1654926) (lf 1466517) (lf 1466517)) (node (lf 8117414157133615939732) (lf 14832738461) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128654538801323) (lf 206715971502168) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352037526) (lf 3244381) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 47832447000599) (lf 7852433491) (lf 47832447000599) (lf 47832447000599)) (node (lf 1318945) (lf 16242262243) (lf 1318945) (lf 1318945)) (node (lf 11142112669538808283150) (lf 3293443) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102816351084699) (lf 3424627) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1253401) (lf 118761685926038) (lf 1253401) (lf 1253401)) (node (lf 30239724199943) (lf 1630362445917274154) (lf 30239724199943) (lf 30239724199943)) (node (lf 12282405043) (lf 3522847) (lf 12282405043) (lf 12282405043)) (node (lf 4228341791) (lf 1245208) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 25840603750407) (lf 15638012041) (lf 25840603750407) (lf 25840603750407)) (node (lf 120409073885339) (lf 120960977551514) (lf 120409073885339) (lf 120409073885339)) (node (lf 1400875) (lf 1666395090623021106) (lf 1400875) (lf 1400875)) (node (lf 31339772796951) (lf 3293509) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 1466523) (lf 50033618231379) (lf 1466523) (lf 1466523)) (node (lf 18144022454295) (lf 6376087639) (lf 18144022454295) (lf 18144022454295)) (node (lf 11879686315) (lf 2007277) (lf 11879686315) (lf 11879686315)) (node (lf 3825655849) (lf 3514795) (lf 3825655849) (lf 3825655849))) (node (node (lf 47832446984199) (lf 16443416787) (lf 47832446984199) (lf 47832446984199)) (node (lf 2214830105) (lf 1612345848116068390) (lf 2214830105) (lf 2214830105)) (node (lf 96768768655502) (lf 3482023) (lf 96768768655502) (lf 96768768655502)) (node (lf 846779546229620890) (lf 3375481) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 6789122479188201341064) (lf 729175) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127005338443943) (lf 129758144512170) (lf 127005338443943) (lf 127005338443943)) (node (lf 12550856883) (lf 3309867) (lf 12550856883) (lf 12550856883)) (node (lf 2654292) (lf 1425454) (lf 2654292) (lf 2654292))))) (node (node (node (node (lf 4764852231) (lf 56630687883271) (lf 1523770) (lf 4764852231)) (node (lf 1269787) (lf 119311441764505) (lf 1269787) (lf 1269787)) (node (lf 126456052383911) (lf 15906726093) (lf 126456052383911) (lf 126456052383911)) (node (lf 4094074931) (lf 3162419) (lf 4094074931) (lf 4094074931))) (node (node (lf 1433743) (lf 129207314784459) (lf 1433743) (lf 1433743)) (node (lf 33537319477275) (lf 1567303803656110108) (lf 33537319477275) (lf 33537319477275)) (node (lf 58827026554891) (lf 134156727763122) (lf 58827026554891) (lf 58827026554891)) (node (lf 11437260579116744491030) (lf 3408215) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 14295441557) (lf 14430150867) (lf 14295441557) (lf 14295441557)) (node (lf 86441664369572614550765582) (lf 1859683) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1433647) (lf 15906611389) (lf 1433647) (lf 1433647)) (node (lf 101716906541208) (lf 3424615) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 100615985504407) (lf 48934106587159) (lf 100615985504407) (lf 100615985504407)) (node (lf 160532187676712) (lf 127558852591782) (lf 160532187676712) (lf 160532187676712)) (node (lf 11879702701) (lf 3244303) (lf 11879702701) (lf 11879702701)) (node (lf 103916399599773) (lf 3359103) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 1812062219) (lf 15503794375) (lf 1917034) (lf 1812062219)) (node (lf 32437673615371) (lf 51133398212635) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416524455) (lf 860209) (lf 12416524455) (lf 12416524455)) (node (lf 16443154611) (lf 3391803) (lf 16443154611) (lf 16443154611))) (node (node (lf 96767761809544) (lf 15906480331) (lf 96767761809544) (lf 96767761809544)) (node (lf 103914654638229) (lf 121510733389981) (lf 103914654638229) (lf 103914654638229)) (node (lf 129205167038635) (lf 1675403390463148084) (lf 129205167038635) (lf 129205167038635)) (node (lf 828762948696850582) (lf 3359067) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1237015) (lf 16309248211) (lf 1237015) (lf 1237015)) (node (lf 87971601793166) (lf 133606435250403) (lf 87971601793166) (lf 87971601793166)) (node (lf 11142112670088899674150) (lf 3195139) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11584834534455804051482) (lf 3285391) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 14429708439) (lf 12617996333166656798742) (lf 14429708439) (lf 14429708439)) (node (lf 12081004712) (lf 15638003880) (lf 12081004712) (lf 12081004712)) (node (lf 63225878470707) (lf 3440927) (lf 63225878470707) (lf 63225878470707)) (node (lf 12684992669) (lf 3473791) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 13758603405) (lf 14564270279) (lf 13758603405) (lf 13758603405)) (node (lf 10671595675) (lf 12765570287405265141786) (lf 10671595675) (lf 10671595675)) (node (lf 15637815465) (lf 64329148424243) (lf 15637815465) (lf 15637815465)) (node (lf 16443220149) (lf 3178821) (lf 16443220149) (lf 16443220149))) (node (node (lf 1269911) (lf 1622158) (lf 1269911) (lf 1269911)) (node (lf 8117414157133615939724) (lf 778331) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128655344107691) (lf 206715971502136) (lf 128655344107691) (lf 128655344107691)) (node (lf 100617260679318) (lf 3318163) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 30238650327047) (lf 7852499029) (lf 30238650327047) (lf 30238650327047)) (node (lf 18144022470681) (lf 1892455) (lf 18144022470681) (lf 18144022470681)) (node (lf 96218744414351) (lf 3326211) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366643826858) (lf 3309941) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 84628054252200188107210772) (lf 118761685827734) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 56628540203047) (lf 1630361895557480490) (lf 56628540203047) (lf 56628540203047)) (node (lf 133602945179827) (lf 3178789) (lf 133602945179827) (lf 133602945179827)) (node (lf 4228309039) (lf 1277980) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1215988393071165446) (lf 1663051) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12550660251) (lf 120410617757850) (lf 12550660251) (lf 12550660251)) (node (lf 32438747504683) (lf 134706483716307) (lf 32438747504683) (lf 32438747504683)) (node (lf 30239992635415) (lf 3342661) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 1728667) (lf 63227757764691) (lf 1728667) (lf 1728667)) (node (lf 17044242358287) (lf 6376087583) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992683) (lf 2007261) (lf 12684992683) (lf 12684992683)) (node (lf 3825655833) (lf 3539297) (lf 3825655833) (lf 3825655833))) (node (node (lf 10256777044238889312262) (lf 14832836821) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 88521357631641) (lf 1612345298024710182) (lf 88521357631641) (lf 88521357631641)) (node (lf 96218677297294) (lf 3514795) (lf 96218677297294) (lf 96218677297294)) (node (lf 102816283967642) (lf 3449251) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7969714099905612644488) (lf 5973401625) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 127005875314855) (lf 129758144315562) (lf 127005875314855) (lf 127005875314855)) (node (lf 133603213631667) (lf 3359023) (lf 133603213631667) (lf 133603213631667)) (node (lf 1679561) (lf 1490998) (lf 1679561) (lf 1679561))))))
set_option maxRecDepth 65536 in
private def p2564976 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83420ac24d04e5 0x9ca20bc2250406 0xb1c18f82d9040a 0x103c204841705f6) (w 0xf1220cc331067a 0xdc0ec43c587d2 0x107616782e28837 0x9e220ac21b0829)) (q (w 0xa24101441f80ca 0xbec11284170843 0xcc419e841f063e 0x107e1768334882f) (w 0xd7c211c3f10691 0x109e063842586e6 0x10a61b183e70691 0xfa41f3442b87ba))) (q (q (w 0xf72216c3490772 0x107c16c842f878a 0x10ac19c443185da 0xf261ae83c88867) (w 0x4b4082443585be 0x6dc0d9810f01de 0x4b40c08102886f 0xba4171811301de)) (q (w 0x10ac20f4439841e 0x10ee11482988857 0x6ca21ec2050465 0x84c119443f8372) (w 0x110e08982ee8883 0xdd2222c2250469 0x4c40af437586c2 0x112607b814e888f)))) (q (q (q (w 0xbea225c17f0365 0xcf41148299063e 0x5fc0eb433f867e 0x113e1028236889b) (w 0x11460688037019d 0x60c229c09f03b1 0x115e012823688ab 0xd2222cc019089d)) (q (w 0x116e1ff840703e2 0xec01f843703b2 0x116a21bc2fd0652 0x10dc22dc1810306) (w 0x107c1ee836307ce 0xccc1a0832b081a 0xcf419f840b056e 0x55221bc27d081e))) (q (q (w 0xd8c1fe837f03e6 0xf740968019080e 0xcd4077823703b2 0xbac08980f1007e) (w 0x10e417182e90652 0xcac13e8437041e 0xbf408e83330682 0xcf417d82250406)) (q (w 0xca21bfc331081e 0xd8c1f3824d08b6 0x1034142841f07ba 0x105420b82e307ea) (w 0x80c1bf8409041a 0xcf419582fb044a 0xcfc20582b70662 0x7cc1fe420d881e))))) (q (q (q (q (w 0x8dc0138349067b 0x8cc17c81d7080e 0xf74102836307ce 0xadc195841f0862) (w 0x7e41a44363858e 0xd6c1ff83f907da 0x9d41e3806b00d2 0xa14204841907ea)) (q (w 0xbb41b1827b04fa 0xb3c18f8321081a 0xcfc20582b7041a 0xfe2106c341081e) (w 0xc861ff831f83f2 0xfd413a806b00d2 0x9ec13e82850812 0xd8e050829a867f))) (q (q (w 0x5421bfc0930189 0xf841c34151824a 0xe1e073817106ee 0x31a1f3c07301a5) (w 0x10560fc80db00a2 0x101a20bc10105c9 0x7ac0ec441983d6 0x10de01480ce8863)) (q (w 0xe2a1ddc3bd0775 0xfa41d7438b86b6 0xf941c743af8772 0xfb61f683488873) (w 0xe02210c2870841 0xae4204435d86ba 0xea61ef83a88573 0x116e137836f86de)))) (q (q (q (w 0xfe21d2c3e90749 0xf4c1f743e983ea 0x54c1c0c3490702 0xe161b0838482a7) (w 0x80a22ec101036d 0x9f4200445f855a 0xd7e1af83728803 0x7f21b9c02902b5)) (q (w 0xd641bd4461872e 0x184066435981ce 0x9d2231c09f06f7 0x92c20544658496) (w 0x11a60fb83fc88cf 0x332235c02901a5 0x284066446d80de 0xec61f283b088df))) (q (q (w 0xb3c19443a7874e 0x11ce109823688e3 0xd6e1ad83c705b9 0xb9a22dc45b018d) (w 0x4040af44758202 0xfe40fd83fc88ef 0x11e617682dc83f7 0x11ee143824704e9)) (q (w 0x6ca1f8c3bd07e1 0x11fe031847d82fa 0xcea1eac3df07a9 0x6440ec448187ba) (w 0xf841a544838316 0x39c0008377090b 0x486090812706ef 0x2093c12502a9)))))) (q (q (q (q (q (w 0x4da1a5c34d0696 0xd841c8434d827a 0xe46114823486c3 0x117a1a3c34705f5) (w 0x28c14d42a98552 0xf361e983cc88bf 0xf4e09f814302b5 0xf2a243c10d02b5)) (q (w 0xb2417b43cb87ca 0x7361b081cc8913 0xff2245c229053d 0xfc14e448d8052) (w 0xf1a14cc299091f 0x43c0d943c787be 0x97c10143df820a 0x124e01482348923))) (q (q (w 0x34a233c2b708cd 0x102a24ac06f0142 0xaec1fc4497856e 0xfe224bc4970142) (w 0x125e24b82bb01a6 0x8c415c846704f1 0x3a40e34497892e 0x126e01f80cc8933)) (q (w 0xa7a24ec1d9080d 0xaec1fc80a108ce 0xae415b840b092e 0xaec03783f888cf) (w 0xb24207446788ce 0x119c15c4497881a 0x119e08781048573 0xe5a24fc3df036d)))) (q (q (q (w 0xe5e0fe8001090a 0x77a242c17f036d 0x89c14e44a182fe 0x8a411942ad855a) (w 0xa7c116829a8947 0x10b621682c4894b 0xc72253c3b107d5 0x30a0e5c2f70396)) (q (w 0x75a254c09303ea 0x11420c7c18f032e 0x84c13c419781c2 0x836106832688a3) (w 0xb12243c48702bd 0xbea1d7c293075e 0xeaa255c225060e 0xfc6137834907e2))) (q (q (w 0xd22212c4250951 0xe7c0fe43eb87d6 0xfbe1f78348873f 0xfc21d5c3bd0755) (w 0xfca1f8c05b03f2 0x12b61a481d306c2 0xfcc1c6c3950719 0x6fc257c3490346)) (q (w 0x62419744b180aa 0x12ce02d80c28313 0x6d216cc2ed05b1 0xe6c0fe44b5822a) (w 0xb8c22182e88737 0xe3c1f283ea8887 0x74a1f2c1d1071f 0xe740fe41d38126))))) (q (q (q (q (w 0xece1de83b2873b 0xa4a0e7c38f039d 0x9ca1c7c349094e 0xaec20a43bd8426) (w 0x1056032847a8577 0x12ca23dc2bf0951 0xadc1d741f983f2 0xd561aa8000875f)) (q (w 0x21abc3570001 0xd44000434f869e 0x61a9800086a3 0x7f2073c37901cd) (w 0xfcc1a441fd8732 0xd4e1ca836a8693 0xe821b5c3e10781 0xf8c1a7437987c2))) (q (q (w 0x7f61f181fc869f 0xe6a1a8c3db06a1 0xf3c000439587b6 0xd561db83548003) (w 0xd5a1ccc3b70739 0xb040fc43578726 0xe4e16083f083f3 0x77c0ec813f0269)) (q (w 0xe221cec03f0737 0x22c0fc43a186aa 0xc9412e8328876f 0xf0610f823484bb) (w 0x9e21e7c3570785 0xf6e109806f049a 0xf86211835f0185 0x14c14983a704d9)))) (q (q (q (w 0x3021d3c2410502 0xf3c16540c186de 0xdbe11d82748597 0xce05c8033016d) (w 0x2e615982b50405 0x9ca159c2c70639 0xbea139c2770076 0x62419d42b5859e)) (q (w 0xcc412283228313 0x6260c48334848b 0xc92198c21105cd 0xed415343cf8666) (w 0x86417242a7872a 0x2740ec439585d2 0xf8e01e81b2876b 0x9ca1cec0410739))) (q (q (w 0x13c1b742738422 0xfc60f480ee86df 0xaae15782ab0405 0x76a157c10305c9) (w 0x6da1f9c1d7007a 0x93c19444a782fa 0x12ce0bf81d88953 0x10f225bc2250465)) (q (w 0x504099443d843e 0x9ac004820a8267 0xec13b400984da 0x8ca0a0c3bd0426) (w 0x8a4220420b841e 0x8a4247843a877b 0x11e0238042891f 0x8da0fec1fd0745))))))) (q (q (q (q (q (q (w 0x8b424843a38032 0xb9e17582e6845b 0xa2a248c24d04e9 0x8e2100c1ff0402) (w 0xe641eb4239843e 0xe66150848e8517 0xf5e01f803708a1 0x12e6171821b0885)) (q (w 0x9aa25dc24104d9 0x60c0ec44bd8482 0x130603680cc897f 0xa4a261c06701a1) (w 0x4c40ef44c5811a 0x76c0c681de898f 0xebe15283ae8993 0x96e130825b0645))) (q (q (w 0x96a130c13103b5 0x184069425b859e 0x41c0af44cb8142 0xd340af44cd890e) (w 0x14c22d434d82ba 0x133e07e82e488b7 0x622268c029046d 0x10bc16e41898516)) (q (w 0x10be176828b8676 0x312269c0fd02b1 0x80a26ac08b057e 0x97c14d44d7841e) (w 0xf1c16d425f8406 0x11be037846e89b3 0x97a26dc2490651 0x9e413a84a5042e)))) (q (q (q (w 0x129608081b484bf 0xb8c17481130205 0xb8e16382f68207 0x4ce180813305f5) (w 0x40a26ec2110405 0x8ec18e44df8426 0xc6e0b7831a89c3 0x53a0fec1fd0411)) (q (w 0x5bc0d04209870a 0x86c10c827689c7 0x84610882768433 0x6d4272c0390361) (w 0x139e01d8326836b 0x8be17e822f0601 0x9b2234c46907fd 0x7341a444e980b6))) (q (q (w 0x13ae09580ee839b 0x13ac276c1e907e5 0x3bc0fd83e9080e 0x13be19081c10386) (w 0x412278c09f01a5 0x64424e44f38052 0xffc0e281f10316 0x62c0d481c4893b)) (q (w 0x7cc20344f5821e 0x13de08083fd013e 0xffc0f8809f080d 0xcf420344f789ee) (w 0x13e616782e4867b 0x3bc0f881c107fd 0x4b408a84fb880e 0x13f60af815d0262))))) (q (q (q (q (w 0x13ee098812d09f5 0x19c08384f70939 0x13fe27e810f09de 0x714280c19103ad) (w 0xffc0f8840709ea 0x13d627e810f09f6 0xcdc195803f064d 0xb6c1e283dd01a6)) (q (w 0xbf417682c705a6 0x404077840d028a 0x13fc27a81c10352 0x3c408784fb02b6) (w 0x8c27781b909fa 0x43c0ac414589de 0x27c0ed44f5822a 0x101c077812f03d2))) (q (q (w 0x11a40f981c10386 0x516277814507fa 0x7a4277817d08a5 0x7a60e081c301de) (w 0xcfc229c0e30935 0xb6c1e283dd0676 0xca219fc2ed0592 0xb4419f841108a6)) (q (w 0x6dc0788101081a 0x19c0a2840f0372 0xcfe0f983fd09de 0xcfc0d480290699) (w 0x7cc1fe84ef028a 0x13aa0a2c1e9080e 0x6a60af815d022a 0x7120f4c02308d1)))) (q (q (q (w 0x12720d4c1a9021e 0x7a40d480eb013e 0x7c4203846909de 0xd32075c14507fe) (w 0xe720a2c15f025a 0xbf20d4c1df025e 0x76a0e2c12d0612 0x14020f9c12b07a6)) (q (w 0x13dc24f43098316 0x6e4217840c867f 0x81413a827b01e2 0x6dc080803f04f2) (w 0x6dc19f8073007a 0x13ca19fc073007a 0x8c1f343d388a2 0xffa19fc33d067e))) (q (q (w 0x10be20383e783e2 0x10ba229c09708d9 0x27c236433f867e 0x27c037846a885f) (w 0x11aa24dc33f08db 0x1040ef449d813e 0x34c08783d289df 0xf4e039809f094e)) (q (w 0x6a4279c48301dd 0x129c087846902fa 0x11a41e98073013e 0x7620d4c33f0936) (w 0xca4208433f8072 0x126e098830087a7 0x11a4011809f019d 0xbb418844fb8642)))))) (q (q (q (q (q (w 0x13fe006807e89fb 0x1072179c12505e5 0x57210dc21b042e 0x107607e82e5022e) (w 0x10d6164843507dd 0x6ca040c0eb0101 0x6a403982750082 0x9ec1fa827f0812)) (q (w 0x14061f381f507f2 0x6cc07180350101 0x3ac13d83ff00ce 0x7d41fc81f10a02) (w 0x45c089815c806b 0x7fc115823480cf 0x44e16084e88103 0xdfa0f8c2bd0975))) (q (q (w 0xaf41d341ff857e 0xb06160845a8457 0x12f20fac1f503fd 0xd9c01041ff857a) (w 0x9041d7402186a2 0xd46150829a857b 0x3ba164c2c905b5 0x20410a4367825a)) (q (w 0x814268408189a2 0xf741e282dd042b 0x6e420682ed0676 0x6dc0d980f109ee) (w 0x72419e803d006a 0xfda01ac3e707d2 0x1b401a42dd81ba 0xf9a01ac3e907ce)))) (q (q (q (w 0xd423583e900da 0xd61f481c9067a 0xcee172839505dd 0xcf6175820508e9) (w 0xdfe03683e30981 0x6ca1d3c027046d 0x4140d741a98352 0xbb419b4105806e)) (q (w 0xebe09883f2866f 0x6c21e2c03703bd 0xa040f843e382fa 0xfa60f283f087cf) (w 0x6c222dc0710365 0x8ec1a844bb8202 0x68e0b781a286a3 0x12f618484f501dd))) (q (q (w 0xfca274c1e503b1 0x5d40d844f78256 0x138e01a84e28a03 0x97a104c2090691) (w 0xd40e7425f8492 0x60427381b2839f 0x139e01c84e68a07 0xc9a18dc2410635)) (q (w 0x3b424c450582fe 0x126615080b681db 0x12a219fc33f0199 0x19c19d45078306) (w 0x6ec1ac406785ca 0x139425242e5837a 0x40419d811906b3 0x2640ec433b882e))))) (q (q (q (q (w 0xdee04b837a882f 0xf02272c24f08bd 0xb8411b45098032 0x143601483908a17) (w 0x1312287c0570695 0x8a409944c5854a 0x144e16682da8a23 0x73601a81250399)) (q (w 0x145600e801b06a9 0x6c21acc10106b1 0x10a20c6c18d0322 0x6042544517806a) (w 0x146607d81b48953 0x5ca284c50905e9 0x5741fe41738742 0x64078814b0743))) (q (q (w 0x3c4223414b82c2 0x4ac0b3815a8a37 0x147e0df83f48a3b 0x14860b480fb02b9) (w 0x99e1d982670525 0x54a149c1e501dd 0x8140ff415381ee 0x108c13383e08a47)) (q (w 0xa341364267885a 0x108c21683e10756 0x99e04982668a4b 0x104e209805b0805) (w 0x2da293c2a3073d 0x144a05bc1ef002a 0x5f420b451386d6 0x5bc120831c882f)))) (q (q (q (w 0x58400c802c863b 0x14ae20c83f68a53 0xfda11fc23f072d 0x4940e9452d81b2) (w 0x14be15283f683a7 0x2460488221052d 0xb2209ec13d01dd 0x36c1fa453181ee)) (q (w 0x9fc029852481b7 0x7b60f680ee80a7 0x9da12bc2570311 0x110a292c2130972) (w 0x9ce10984b904e6 0xbb4221c4290901 0x39e0b180e68903 0x10b421583dd04ad))) (q (q (w 0x122212bc2ed0852 0x122610f842b824a 0xdea0d4c0730351 0xd40e8437b81be) (w 0x54601a815083a3 0x24215bc2b70989 0xe420d4091857e 0x41601e8104857f)) (q (w 0x12b20a9c1f702a5 0xd41f2441b806a 0xc8e167832287cb 0x74a0d1c0350345) (w 0x22c06041d3806a 0x12b60be81a88183 0x4ec0c3810b070d 0x5440e981d102aa)))))))) (q (q (q (q (q (q (q (w 0x10e41ae810b824a 0x4ee049836d06e2 0x11e2060c0c107cd 0x116a0a8c20501e2) (w 0x36c1fc41d182fa 0x5fc1ef848483a7 0xdb607084c086bb 0xdc60be8071093d)) (q (w 0x129a1c3c0eb08fd 0xf9e031847f08ce 0x118a071c0e308c5 0x1040db443981aa) (w 0x5f41ef84a688b7 0x5721efc1fb00da 0x11fe08a8463804e 0x77c27580fb0362))) (q (q (w 0xe401b81b189d2 0x8140ab8236893f 0x6e40e3828b0612 0x129c0d980f101f6) (w 0xa2e176849f02fa 0xc2607d847f035d 0x11fe0ef84e909d5 0x26420582bd07ed)) (q (w 0xaf623f80870146 0xaf2145c28b0819 0x7440d7840901f6 0x6be075806302fa) (w 0xa2a15ec1eb082d 0xe1c1fa41af835e 0x3641fc4387850a 0xe1c14581af0872)))) (q (q (q (w 0x6be20882bd07ee 0xa2e15f834109cd 0x71c01f83330a09 0xa2c225830908fe) (w 0x18c0d9430982fe 0x6bc0bf830901d6 0x6be01a840707be 0x1024029848b0815)) (q (w 0x1c401b803b0736 0xfd403683f902fa 0xe1e01280d28613 0xd1c14c43df813e) (w 0x28c1cd81d90452 0xf7c1fc80530816 0xb4c0be83710812 0x14e1fa830906ba))) (q (q (w 0xfdc04f81eb067d 0x14c06a80dd03a6 0x2641fb405387ea 0x37604f83f901b2) (w 0x14e0d783e700a5 0xa1416283570a4d 0xcfe03683868613 0xda402f852704cd)) (q (w 0x6c18483570002 0xee41af81f5003a 0x621284290846 0x87c114842b081d) (w 0xb1412b82a1053a 0xfac1e584290772 0xfd4035846480bf 0x9ec13e82850812))))) (q (q (q (q (w 0xfe4000840b00be 0x101c1fe8199067e 0x2dc0f680b480bf 0x36005800d0172) (w 0x3bc00a81ef0161 0x3403e81c10386 0x18c06c83f7008a 0x35426081d307f2)) (q (w 0x14c0d7840d00be 0x114072807c801b 0xfe404b83f680bf 0x103a000c001054a) (w 0x102c21d82990912 0x10b412b82a10002 0x61f583cb007e 0x9ec13e82750811))) (q (q (w 0xdc01f800100d7 0x103420383fd0332 0x17c00581048003 0x3541bf81d3014a) (w 0x14b41fc407d806e 0x2de050809b014b 0x2dc22181b900f9 0x401b803f00d6)) (q (w 0x14c006840d05da 0x1c42534001835e 0x14e0be81b0801b 0x3c40a2850101dd) (w 0x148411b820508f2 0xf1c24081b9004e 0x54422d407d87da 0x1024038806b04ee)))) (q (q (q (w 0xf1c03e827b04fa 0x6bc029840d07da 0x5f40ef40018002 0x1f6297840a80a7) (w 0x120205bc2b10535 0xfc035840d087e 0x6bc000803d006e 0x3ac07684f28003)) (q (w 0xf401f832880d7 0x4160af83fc81b3 0x12420a2c4c707f9 0x93c1b1415180de) (w 0x6c628f83fe835f 0xfdc1fa80d707f1 0x3dc1c0815481af 0x12bc1ff41ef8572))) (q (q (w 0xca2152c2b90362 0x1fa184c2750072 0x6da03fc04500ca 0xd5e080834780e2) (w 0x12fa1b1c0990965 0xae41c743698132 0x30e15c80c286e3 0x9aa063c2b9018d)) (q (w 0xae4162426b8572 0x31615c80c4858b 0xa52064c2b90191 0xae414842958572) (w 0x9be15c826e8523 0x9b2138c2b904e1 0xae414b426d8572 0xdfe15c8426852f)))))) (q (q (q (q (q (w 0x12ba1c0c2b90859 0xae4258438f8572 0xf9e15c842887bf 0xd2220bc2b90865) (w 0xae41f643498572 0xfae15c83ea87db 0xfba211c2b90845 0xae420d43ef8572)) (q (w 0xf8615c83e08837 0x22213c2b90a2d 0xae421a40098572 0x73e15c81ce8853) (w 0x8220e6c2b90399 0xae413342098572 0x54e15c815284cf 0x95a1f2c2b907c9))) (q (q (w 0xae422142578572 0x615c80008857 0x1092060c2b90181 0x22406242b98572) (w 0x10b608a8518884b 0x108a12cc259072d 0x10ce064839786be 0x101a21ac1250835)) (q (w 0x102a21cc035093a 0x40400041f183e2 0xf1221fc32103f6 0xf8c19043c582fa) (w 0x7ec07d8035080e 0x11fc20340fb8642 0xdc0fd80fb006a 0xd4203847d0072)))) (q (q (q (w 0x10fc0db40fb8642 0xd4203817d0642 0xf1420343e38642 0xf1619083e3006a) (w 0x101c07d848309d5 0xf8c01b81fb006a 0x35c0608410887f 0xfe420c828b07ee)) (q (w 0xafc00c804f07ea 0x6b41a380eb0812 0x101c19080fb0356 0x117a060c3e3006a) (w 0xafc060840b068a 0xd420383e30076 0x57408a843e8183 0x6b40fd83c50182))) (q (q (w 0x30607d832107c6 0x101c04081310999 0x11a413280c1006a 0xe9410a826e81d7) (w 0x9fc16283b901f7 0xa8406a83f50182 0x11a401d804f08be 0x101c03684fb00c2)) (q (w 0xf720d5c0c1006a 0xc9c195833901f6 0x11fa07dc4690182 0x3ec16a80eb083a) (w 0x131c1fa81b10502 0x101c060809f08d2 0x13ec06581ab006a 0x1b401c803b00c2))))) (q (q (q (q (w 0x13c0608035080e 0x32e0f980ee80c3 0x3ae06080610871 0x129c0d980ff00d5) (w 0x11a404f800102fa 0x30401a840701d6 0x13c4203406180c2 0x3ba035c0c1006a)) (q (w 0x6cc09f8191021e 0x5fc24284a10966 0x184256840881d7 0x3ee01a84070182) (w 0x184204806f0181 0x8c01c806a8323 0x8e07d84690182 0x7a2035c19101a5))) (q (q (w 0x18420480230352 0x27c060806b0182 0x8e01a84070182 0x14aa030c24106e1) (w 0xa5a035c0930116 0xeac138408b8482 0xbe08a802e8183 0xe4207dc3cd07dd)) (q (w 0x88c26b4191804a 0xa5a0d4c235046e 0xb6420641ab8632 0x8dc10b822c835b) (w 0x8c1f541e9846a 0x5ee0bd841083e7 0xfea07dc0fb05ed 0x7ee0ff826f0826)))) (q (q (q (w 0x13fa0ffc16f0835 0x434223421581ca 0x2c20adc13102b6 0xafc06942178132) (w 0x8b626c83ec8447 0xea41c0835104d9 0x7c4204427187da 0x108a145c41103e3)) (q (w 0x84c20442d98046 0xc6609882fc85ef 0x13ca190c39703e9 0xc7c2194339821e) (w 0x154137431f8176 0xdc068435184fe 0x6da1cbc029086e 0x5fc27385030672))) (q (q (w 0xfc25984a1027e 0xd04192413f8a0a 0xd0409f43a582fe 0x29406283f8878b) (w 0x640aa838306be 0xff41ae82e1046e 0x13dc22a8087023a 0xf14259844d06c6)) (q (w 0x3c409f819301de 0x5fc0db81b3021e 0xe9406c84b2821f 0xf1415f410f821e) (w 0x107a087c023021e 0x9f4162413f84fa 0x5fe05b80a482ab 0xafe1d683750191))))))) (q (q (q (q (q (q (w 0x36a170c1eb0769 0x25c1b640db80ea 0xd760fb8448812f 0xae21b1c0350849) (w 0xa404042b9806a 0x99e01a82668103 0x4ea0fdc26503f5 0xd4085413b806a)) (q (w 0x42e0fb81ee806b 0xd20f7c0230549 0x28412f40358126 0x99600c847283ef) (w 0x1262152c32b082d 0xa4614b8291010e 0x35e06a80b501ad 0xda214bc1bf082d))) (q (q (w 0x45c269436983d6 0x60c1944117899e 0x43425a4329849a 0x5ce0c28172821b) (w 0x17a1b6c3bb0845 0x108403f405f80ca 0x102413f827080ff 0x125402780d507ea)) (q (w 0x28423584370996 0x85a13fc0290046 0x4941f24217808a 0xe9601484cc8707) (w 0x101a1aec12506b9 0x6941dac0190a36 0xdd41c682bb08f6 0x6c401183490046)))) (q (q (q (w 0xfd41ff805101b6 0x6940d183b4878b 0x8c1ba838d0576 0xe6416241a380a2) (w 0xf1420581a3077e 0x36c0d883ff050a 0x8c1a441a387ea 0x1400d8258876b)) (q (w 0xe3415d8077034a 0xb141da837506a6 0x14406d82850046 0x8c0d183fd06da) (w 0x160d883ff07ea 0x9e203bc4b70841 0xbc42148205073a 0xffc01183fd01ee))) (q (q (w 0x9e411883008347 0x68c20781df0082 0xc4c169840d01a6 0x68c27784508347) (w 0xbe422041a388d6 0x42c20684df05aa 0x68c08e846b07fa 0x34c00c831307fe)) (q (w 0x8c609783388347 0x4d40a0807b01d9 0x340ab84670462 0x34c0d180cd03a2) (w 0x1cc075841100a6 0x93c050848a801b 0x1ee1be812880e7 0x3361a4837506c5))))) (q (q (q (q (w 0x122a069c1c101dd 0x122a075c24f0136 0x29406640ed849e 0xfdc07680a3080e) (w 0xfe4011801901d6 0x9a40d2407380e6 0xb341e182e50856 0xe341f783c905b6)) (q (w 0xbb429840cd8692 0x96c10d820281d7 0x4a6112813281db 0x14a099c3ab04d9) (w 0xdc24540538146 0x8c1f741358076 0x87408d82ee8347 0x70617b82368237))) (q (q (w 0x11ca0e8c06f03ed 0xf3428441f78052 0x69210dc3ef06fe 0x62c22e421d837e) (w 0x50e0a184bc8463 0x75a006c09f0019 0x4040ac84bb0286 0xafa0a1c13102fa)) (q (w 0x8c205828b0126 0xc9c140848b03af 0xfd40b380ef0326 0x1c403183f90812) (w 0x6401b806d0076 0x40423b815909ea 0x13c25d8143080e 0x4d422e425988ba)))) (q (q (q (w 0x9a6140840884b7 0x96c134847103ad 0xd1c0278143080e 0x1b41fc803b0202) (w 0x6422e806307ea 0xa8406b847a83af 0x24c1d6822b06ea 0xa041fc840b0516)) (q (w 0x96c208840907ea 0x3bc0c9818d0646 0xc40eb815d022a 0x1b401d803700c6) (w 0x40412c812d068e 0x11740278143080e 0x8c21540318976 0x81406d82c0806f))) (q (q (w 0x4640ae84750032 0xe40da81c7021a 0xc4080802302ea 0x11aa01dc40900ea) (w 0xec1fc8039007a 0xee20482810062 0xc40ba816701dd 0xd9a01ec3fd085a)) (q (w 0xd640ac818b0386 0x40401d83f5007a 0x114201dc3fd0062 0xc401d803908b6) (w 0xcea018c3fd0202 0xc61fe803105aa 0x34a01dc33d04dd 0x5dc1ab403d822a)))))) (q (q (q (q (q (w 0x59c0b480ef0062 0xeac01d407587fa 0x102414084230856 0x6e401e83f500ea) (w 0x5dc22e84bb009e 0x8c0b3816901de 0x118a01dc03107fa 0xee1fe803b0202)) (q (w 0xf621a80a70399 0x72a03ac08d07ed 0xa8c23040a7843e 0x35e26d841081a7) (w 0x36e26483f103b5 0x4c4264815b0195 0xbbc08c80848197 0x19413a40858236))) (q (q (w 0x4661248410821b 0x1042096c3330821 0xc9c2084143864a 0x56e167841082b3) (w 0xb520bac1830821 0x93c20841778626 0x62e12684108307 0xb4a0c0c1810821)) (q (w 0x834208418d8626 0x6d612284108327 0x10420e1c25d0821 0x12fc20841c7856a) (w 0x75e1e784108397 0x10420edc25f0821 0x139c208420d8a0e 0x91627284108457)))) (q (q (q (w 0x1042124c3230821 0x364208424d8952 0x93e184841081b3 0x10420a8c1510821) (w 0x13e420841af835e 0x43e087841084b3 0x104212dc3690821 0x3b4208425d8652)) (q (w 0x97e1ed841081db 0x1042039c0730821 0xc4c01841d183a2 0x2bc0ca804c8063) (w 0x9d4021807904c6 0x10bc0ba81cb0316 0x1174209404380de 0xbb4164404d809e))) (q (q (w 0x103c29883fe80f3 0x5bc21a40af881a 0x98e1528158832b 0x102a030c08d00c1) (w 0xb741fa407580ea 0x36401c81da811b 0x8c061403981ae 0xde412080088187)) (q (w 0x2540ff40d781a6 0x9a6014806683b7 0x9a40bb8029088d 0x27c06d402987fa) (w 0x55c149822281b7 0xa407e809f01b6 0x304211402987fa 0x8c1d1837e8183))))) (q (q (q (q (w 0x30601180c081b7 0x2d20abc0550439 0xcea10ec2ab0136 0x6040e1422382b6) (w 0x8c24b80fa8303 0x91c023427985e2 0x84c1c98408808f 0x3b41084247840a)) (q (w 0x8940e342118406 0x56c0da8211060e 0x4b60968248836b 0x71e0b5832b0285) (w 0xcc2108c0230459 0x8c1f342198432 0x8b60118380844b 0xaca0dac06f0369))) (q (q (w 0x354229428b8476 0x8c07b81568527 0xace0118416854b 0x53a15ac2150405) (w 0x8c063414f8046 0x31601180c4818f 0x692064c0230191 0x8c0d041a58046)) (q (w 0x69e01181a68343 0xe3a15dc02306fd 0x8c1ef42bf8046 0xb1601183ec8583) (w 0x1352164c02307c1 0x8c10442cf8046 0x95e01182568413 0x3ea169c02306e1)))) (q (q (q (w 0x8c13840fb8046 0xa5e011829684e3 0x86a16ac0230641 0x8c066421b8046) (w 0x1860118060819b 0x49a131c02304c5 0x8c0ab41278046 0x32e04f80ca8047)) (q (w 0xa6a074c0e9020d 0xd341fe41078232 0xb6418b813282af 0x6fc02a8297057e) (w 0x4ce04381fe80ab 0x3a609b80e90699 0x101a09bc2310949 0x80a118c40b0126))) (q (q (w 0x45409e404b8096 0x5fa08ac15d02be 0x4f6052824b0136 0x4f609e80d508dd) (w 0x1a406a802501a1 0x9ec0a040d1811a 0x34614980d082bb 0xb0c169823b0219)) (q (w 0x4f420583f90462 0x9c1fe410d81a2 0x474163822e827b 0x64102810b05be) (w 0xb141e38445096e 0x14a4093415f81ee 0x3dc0af840f06ba 0xed41c2800107fe))))))))) (q (q (q (q (q (q (q (q (w 0x103420380d507fa 0xa241438203002e 0x57e068810d014a 0x2c0b381ed0065) (w 0x9c015802d03d2 0x80c00b80d502be 0x4340528289050e 0xae06881d301a2)) (q (w 0x2ca016c2890429 0x80c05c801707ae 0x105403280d5005a 0x34405280450056) (w 0x2c2015c0d103a6 0x85a016c04903c6 0xac06a801503ce 0x17a00ac0a503a6))) (q (q (w 0xb4077800b005e 0x74c01580d50132 0x11a016c015014a 0x2c10180ef02f2) (w 0x2640328045042a 0xb400b842100fe 0x3540e980a5002a 0x354015842f0056)) (q (w 0x5607084528017 0xae066835b0589 0xb4a016c39707f9 0x9c2017c2c906de) (w 0x5bc0d34033810e 0x12609583fc808f 0x35a002c00507f1 0x17e16c822d0756)))) (q (q (q (w 0xff2032c2a10459 0xea40f8407f8936 0x11e02d80468163 0x95a059c1150949) (w 0x95c20240b984fa 0x34602d82c8819b 0x2ca06bc05b07fd 0x22a059c101026e)) (q (w 0x6423984090782 0x24c0f982d50762 0x3860ae84088127 0x8ca049c093080d) (w 0x14541c441018a46 0x4ec0fa410d82e2 0x3c400c8126822b 0xc7a095c2e9046e))) (q (q (w 0x102209bc2470746 0x4ee13d827d0282 0xae400c805b0381 0x102a0aec3ff05aa) (w 0x9f408040938126 0x22c10f800b0812 0x8c416c83ab0766 0x102c049800b0812)) (q (w 0x2ce05983fc8127 0x56c20782650229 0x40601d819904e6 0x6c1a580d304cd) (w 0x40420482d5003a 0x101c20580930076 0x406205840702ba 0x9641ca804b0109))))) (q (q (q (q (w 0xad2025c0ed02b6 0x3b40c08063008a 0x56c05282230252 0x16c09b406383a6) (w 0x9f4031808587fe 0x102411880930176 0x432031c1010016 0xd421a8383030e)) (q (w 0xd841c281990076 0x102c13e8085076a 0x18c0058409081e 0x24c0808231080e) (w 0x9f4032848e806b 0x18e01a83bd0812 0x8a410582ab091d 0x2ec03180a5006a))) (q (q (w 0x6a412882a680c7 0x2f40f0838280cb 0x814107826f043a 0xb641c283ab0256) (w 0x3540bb8031076a 0x312042c00b0812 0x16411f801b011e 0x4ac102826f04d6)) (q (w 0xc416c83ab04fa 0x29402280848063 0x5dc05d803103a6 0x9f41da8375070a) (w 0x3c41744031881e 0xc41ff8247008e 0x10241da827d071a 0xd40bb840704e6)))) (q (q (q (w 0x1c4228403180c6 0x21c08340478232 0x13c11682c90542 0x50408c827b08a2) (w 0xce01982c880b3 0x552038c05b04fa 0xa7c150809b014a 0x3ec1dd821f0532)) (q (w 0x60c12682c705b2 0xec09280470812 0x101c05d80350062 0x1022023c063081e) (w 0xc402c807180e2 0xc601a804707fe 0x4da042c2c701f5 0x16c01a817f010e))) (q (q (w 0xb641d581130476 0xffc005840904fa 0xc605d80470062 0x8c201ac23b014d) (w 0x102a023c087053a 0x8dc251801905aa 0xf1c0d68205011f 0x9c2884093858a)) (q (w 0x106a013c2310722 0x47420582310356 0xbec17e821f0452 0x26e16c83b3080e) (w 0x9c23c814b0189 0xc0c27e808f040a 0x101c0c680930136 0xd7c11283d1081a)))))) (q (q (q (q (q (w 0xc416283c705b2 0x2dc01a8046804f 0x8c404483f70562 0xb141ea8407010e) (w 0x9e201ac1f30796 0x55a023c0190472 0x8142038047024a 0xbb416d80f1035a)) (q (w 0x6416283c7081a 0x125c2078035018a 0xc401382d906be 0xd61cc8154804f) (w 0xb34017836b01a5 0x95c049840904f6 0x103420380270172 0xc417882310816))) (q (q (w 0x8ec048850e805f 0x4127846107fe 0x95c204827b0506 0xb4420680270172) (w 0x101c20582b9081e 0xc401782d90766 0x11e0398390805f 0xffa039c02f004e)) (q (w 0x9f4019805b049a 0x9c01780390812 0x9e039803105a2 0x44c11e82ed0311) (w 0x41ff805b0162 0xb6416283dd0756 0xc4206840b044a 0x9c005840904fa)))) (q (q (q (w 0x6407b8126805f 0xe9c11b840f07fa 0xe4c1c282050946 0x9f42068407076a) (w 0xffc017800b0812 0x9e01880270002 0x9d413b824309b9 0x9f412380da805f)) (q (w 0x3c417380368067 0x2611d800880e7 0x3b2017c421005d 0x1c23c40898402) (w 0xf1c02b80f90576 0x5b40904007858a 0xe2c15d81a7003a 0x5cc0d2408f858a))) (q (q (w 0x3c07b801d034e 0x4e41aa807a8123 0x2fc08581530026 0x244063401380ae) (w 0x1ee1ba838d0186 0xc00f834f06c9 0x174165831c803f 0x4404281c28123)) (q (w 0x49c00c801f0352 0x4941da8385033e 0x554070408582d6 0x24e16c83bb045a) (w 0x4ca04dc2a1035d 0xa0c23040a7823a 0x82c15440b784ae 0x124c28840bb891e))))) (q (q (q (q (w 0xa0402a40bd8452 0x30e09883fc80ab 0xff2063c0fd07f9 0x121c1fe40e182d2) (w 0x3e60a382ae81db 0x40a07ec4d107f9 0x51c26f4101828e 0x41e26983fc8207)) (q (w 0xff2086c46b07f9 0x14741fe40818102 0x4560a385108227 0xff208cc1470735) (w 0x9841fe4121875e 0x4a60e283fc824f 0xff2098c37307f9 0x9fc1fe41338632))) (q (q (w 0x32e06583fc826f 0xff208bc11707f9 0x9a41fe4139874a 0x13602683fc828f) (w 0xff2033c06707f9 0x11b41fe414b83ee 0x3a607483fc82a7 0x10220abc50d07f9)) (q (w 0xa2c21d415d8016 0x2a40e7415f822a 0x81403940a9815a 0x2b601383f880e7) (w 0x11e205ec18d0179 0x4c422b80f7040a 0xbf4181831102c2 0x13c0f7413185da)))) (q (q (q (w 0x586016810d01be 0x3dc085801f034d 0x21c04a807502c2 0xf1c098811d03fe) (w 0xed416283d1071a 0x1034205816f084e 0x2b40138199080e 0x7e05680bd031a)) (q (w 0x95c204827b02a1 0x103401680d50172 0x2dc1e3851280eb 0x2de17882ed058a) (w 0xe1408f8163029d 0x3dc17683b50056 0x1d407b80b702ba 0x2b400f82f1081a))) (q (q (w 0x71c0d0401f880e 0xf7419b84e30057 0xb1c1da838d044a 0xf1c17680f705b6) (w 0x48c0ed4075858a 0x2f609b83f8816f 0xfe2091c15707f1 0x9f402f41318296)) (q (w 0x7c16b81378816 0x7c03181230812 0x48e00f80630262 0x52e00f806307f1) (w 0x48c0a580d50059 0xd601a81368247 0x57a0a5c07d0125 0x13c07882190552))))))) (q (q (q (q (q (q (w 0xe340b782bf09c6 0x52c16283d5076a 0xbfa0a8c01f002a 0xc1c1568227014e) (w 0x5440d88069005e 0xd420480150296 0xb5c0cc84270772 0x7c031812307f2)) (q (w 0x2dc048402f880e 0x574005840b03e2 0x574178827d0322 0xb141ea82d90756) (w 0x48c1fc82d7080e 0xbe017801f00c6 0x17602e80f5034d 0x3bc096804103ad))) (q (q (w 0x56c0948147018e 0xbc00f806307f2 0xde400482488083 0xacc06983ab0656) (w 0x45420582d9045a 0x102413e815b05ae 0x18c1fc8041036a 0x53a004c01f005e)) (q (w 0x3c418782e5023e 0x37c0258189073e 0x8b415183dd070a 0x102c11283b50296) (w 0x9f40ad81150956 0xfe402081b50812 0x6c400f802f00c6 0x814080404b8332)))) (q (q (q (w 0x22031c04f04de 0xaa004c4070096 0xae1da82b3071a 0xdc07882eb04b1) (w 0x3e2015c15b0056 0x56c08d82590222 0x6c40318082806f 0xb6401583ab0372)) (q (w 0xdc0ae80d504fa 0x2c044804102b6 0xbc0cc801f0012 0x123407481388013) (w 0x7e05680090332 0x2bc1ae830d05e5 0x664206840f092e 0xf1c1da8385080e))) (q (q (w 0x240f983cb058a 0x4dc204402b803e 0xc416b80bd04e6 0xbe004802b02ee) (w 0x2a403080bd0815 0xb041fa837b07ee 0x101c0b7803107f2 0xbe015802f02ba)) (q (w 0x2ac09b802500c9 0x4ec049840900be 0xac0bb82d704e6 0x103c0e68195015a) (w 0xbc203816f0012 0xac402280b48057 0xd2c19684608063 0xc420580950636))))) (q (q (q (q (w 0xb141ea82c107ea 0x7841fb808702de 0x6540e6803d00ba 0xe34203840f02de) (w 0x354004802f076a 0xfda015c02b02ba 0x102c11d837b056e 0xa1401c824f07ea)) (q (w 0x2e412b840904f6 0xac20383f9081a 0x9c16c83b305a2 0xb41fc402f8012) (w 0x67412a826c805b 0x3c1ec8435065e 0x58c103837705ca 0x9f423c81bd0376))) (q (q (w 0x1d409f835d0216 0x8941ee840d01ee 0xb641d583b5070a 0xac09282c5078e) (w 0x103c203801f02ba 0x4c4007c009005e 0xd441fa401f804e 0x3f40a5820506f6)) (q (w 0xeac00f8409017a 0x2b4007802705b2 0x540e8814a803f 0x56056800f0056) (w 0x9ac18582530311 0x8dc10f820505ea 0x9f40aa8025046a 0x103c09280150812)))) (q (q (q (w 0xeac05684070056 0x8941ee82d90776 0x2400f81f30796 0x5406a802c802b) (w 0x940cb401f804e 0x214205402d87f2 0xecc1d582b704da 0xc3419a402f85b2)) (q (w 0xb1c195820905e6 0x98c1e981590336 0x7cc1e5822507ba 0xba01bc16b024a) (w 0xfdc01e80370476 0x103c0ae827d005a 0x3c0138407003e 0x2600480150056))) (q (q (w 0x6fc011807306a1 0xb641d583b5071a 0x2400083fe801f 0x7e00483fe802b) (w 0x123400f806d0165 0xb8a011c015015a 0x84c220812b043e 0xe4403e4027824a)) (q (w 0x540498025012e 0xcfa015c01f015a 0xb600f80ad0142 0x10241c283cb004d) (w 0x102c02f83b503e6 0xb5c0118407081e 0xb400a802b0276 0x8c04d80928047)))))) (q (q (q (q (q (w 0x52a011c015015a 0x8c056801f012e 0x130c0464015802a 0xffc06a8025012e) (w 0x2600480ad002a 0x2200ac2290175 0x634023401f8392 0x8e004822900fe)) (q (w 0x125c13c843d0359 0x9e0d183c9081e 0x412015c11d0046 0x103403c80f1027a) (w 0xb60d183c9081e 0x22015c0230056 0x794004402f82f2 0xe60978008806f))) (q (q (w 0x2201ec0c30011 0x28c004404182ea 0x11e04e8008808b 0x22025c1d50011) (w 0x264004405d813e 0x18e0ee800880c3 0x22032c1d90011 0x77c004406983d6)) (q (w 0x126024800880db 0x22039c17d0011 0xfcc0044075831e 0x1fe253800880f3) (w 0x22041c4830011 0x834004408589d2 0x23612280088113 0x22048c3e90011)))) (q (q (q (w 0x37400440938226 0x25e0718008812b 0x2204cc1190011 0x49c004409b8242) (w 0x27e0a28008813b 0x22050c1330011 0xb8400440a3821e 0x2a619c8008814f)) (q (w 0x22055c4ed0011 0x32c00440ad84ba 0x14e0298008815f 0x22006c00d0011) (w 0x96c00440b38992 0x2de0e58008816b 0x22021c0430011 0xa400440b982a6))) (q (q (w 0x2ee15e80088053 0x4a004c4310011 0x7c03d4013803e 0x1ee07680ee803f) (w 0xac01182d10111 0x2741a180a08047 0x474013402b831a 0xac016802b004f)) (q (w 0xa5400880208057 0xfdc003806b059e 0x102c1fc840d00fa 0xecc1da837507fe) (w 0x2dc003c06905b2 0xb605a80a48023 0xac01680230021 0x9e01e80268023))))) (q (q (q (q (w 0x102413e805b0199 0xf416882c9015a 0x9c008808707f2 0xe4c22c80c8804f) (w 0xffc1fc827d00b6 0xed41ba802702ba 0x1e2013c011010e 0x2540138023000e)) (q (w 0x35c15d40078022 0x1e00080068023 0x3bc013c13d0125 0x22624680ae8057) (w 0x8c04480b90101 0x441fc4007800e 0x18405240118032 0x31400182c88047))) (q (q (w 0xe82001c2d906be 0x3ba030c0c701c2 0x1240088061010a 0x5dc00382730812) (w 0x29c0524011813e 0x9f40fd40118022 0x113c16c83ab0812 0x1c1398011027a)) (q (w 0x102a008c09f02ee 0xb641af83ff076e 0x2340c5840907f2 0xd041a283f702b2) (w 0x4401680650012 0x4f4033400980da 0x1c01780ef018e 0xf40bb80090092)))) (q (q (q (w 0x41a004c0090082 0x2cc003802b01c2 0x17a004c0090023 0x102406884030802) (w 0xfe40bb827305ae 0x2401e8045010e 0xae0048023000e 0x13411080210189)) (q (w 0xc16480fb06be 0xb1c0c983f905b2 0x1141eb80d9007e 0x24025811d010e) (w 0x22001c0070056 0x1ea001c0030046 0xc0558037027a 0xdc03c40098136))) (q (q (w 0x1c0bb811701de 0x2600480030156 0x5ec03a850b0285 0x9c09e810500f6) (w 0xec00380090006 0x8ac0864003800e 0x12401480b70682 0x1740088003000e)) (q (w 0x16c05840038006 0x1e20483ff04fa 0x3dc085845908f1 0x474004c40d07fe) (w 0x4600181a30792 0x22009c0130189 0xaea004c1a30792 0xc0c27e40138026)))))))) (q (q (q (q (q (w 0xffc009814905fa 0xd7c1fc82f1081a 0x2411283d105b2 0x260088003031a) (w 0x10341ff80eb081d 0xc00481a30792 0x84418a813e8013 0x16c07b82ed034e)) (q (w 0x8941ee83f9081a 0x57400182c50716 0xc2004c00907fe 0x594104401180d2) (w 0x7e40e0401381e6 0x861da83750032 0x23c03181090121 0xe340d3816b023a))) (q (q (w 0x39c0a74023876a 0x14540c280230026 0xe141c681a7034a 0x6ec15f4013876a) (w 0x7400d837702da 0xc1400180f3017e 0xc009814d0436 0x2401080bf010e)) (q (w 0x40c0014013881e 0x5dc15d805b0812 0xffc1fc80090026 0x4c03b80048027) (w 0x1600481410426 0x4c16b8015026d 0x1600284090012 0x20c07f803901dd)))) (q (q (q (w 0x260d981b700da 0xc03980450131 0xb1c0b584e08027 0x26292800908a2) (w 0x102416c83bb0069 0x3140438009002b 0xaec1af83d5009e 0x1416b82d9058a)) (q (w 0x6423980148013 0x262004c2d70012 0x21c00ac00300e6 0x6e16c835f018a) (w 0x87c06080bf0115 0x90411b8235040a 0xb641d984090816 0x9cc00d80130032))) (q (q (w 0x4002800902ee 0x2a40d94005800a 0xe4022813500fe 0xfe2004c07300a6) (w 0x11c0084005800a 0x1e00580068023 0x354052801103a5 0x1c162400b800a)) (q (w 0x1c05d80a4800f 0x161fc800b000a 0x33a003c0090029 0x1bc1c34009804a) (w 0x25c1fa400b800a 0x10241ff800500aa 0x2e002805d0016 0x102416b8007026d))))) (q (q (q (q (w 0x2c002800d0002 0x22000c00500ba 0x406a800500ba 0xed2002c0a30003) (w 0x260288007803e 0xfd41ff805101b5 0x410980a307f2 0xffc004840c8017)) (q (w 0x28c00183f907ea 0xa0400740098002 0xffc005800d8812 0x241fa80010146) (w 0x412f400983a6 0x241ff83f5001a 0x10a005c0010146 0xe34152840900ba))) (q (q (w 0x405183ff076a 0x241fa840d0006 0x1c00140098016 0x402c40078002) (w 0x394148400b80e2 0xa34147801700d6 0x6411680c500fa 0x504239827b0842)) (q (w 0xb641af840b0012 0x102402d8032801b 0x2c0f983b1001a 0xa0c0fe400b87fe) (w 0x16c02b825708f2 0x3dc1628007078e 0x2c0018001081a 0xb400283f907fe)))) (w 0x25c00440018002 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2564976 : (runProg 5 (evenMask 217) (s2564976,get4 s2564976 0) p2564976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  intro h32 h40 h55 h59 h61 h73 h95 h96 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have u60 := (R (R (R Z4077 u32 32) u96 96) u124 124)
  have u39 := (R u56 (R u48 (R u40 Z2019 40) 48) 56)
  have u38 := (R u56 (R u48 (R u40 Z2025 40) 48) 56)
  have u36 := (R u56 (R u48 (R u40 Z2028 40) 48) 56)
  have u8 := (R u56 (R u48 (R u40 Z2031 40) 48) 56)
  have u72 := (R (R (R Z3903 u8 8) u32 32) u96 96)
  have u103 := (R (R (R Z4067 u32 32) u39 39) u96 96)
  have good : Claims4 f s2564976 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u98 Z1739 98),Z4039,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z614,(R u60 Z2233 60),Z614,Z614⟩,⟨Z961,(R (R Z2752 u119 119) u125 125),Z961,Z961⟩,⟨(R u73 Z1277 73),Z3540,(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z1872,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u73 Z657 73),Z2329,(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1027,Z2947,Z1027,Z1027⟩,⟨(R Z1363 u59 59),Z3642,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z2076,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨Z746,(R u63 Z2401 63),Z746,Z746⟩,⟨(R u82 Z1109 82),(R u128 (R u126 Z3216 126) 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1423,Z3765,Z1423,Z1423⟩⟩,⟨⟨(R u73 Z539 73),(R u98 Z2157 98),(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R u72 Z805 72),Z2636,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1182,Z3339,Z1182,Z1182⟩,⟨Z1500,Z3866,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1768 u33 33) u36 36) u39 39),(R (R Z4068 u32 32) u96 96),(R u1 Z103 1)⟩,⟨Z621,Z2258,Z621,Z621⟩,⟨Z970,(R u126 Z2788 126),Z970,Z970⟩,⟨(R u18 Z1303 18),Z3560,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u103 Z346 103),(R u103 Z1892 103),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z675,(R u126 Z2361 126),Z675,Z675⟩,⟨(R Z1048 u17 17),(R (R Z2964 u123 123) u125 125),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1369,Z3719,Z1369,Z1369⟩⟩,⟨⟨Z497,Z2102,Z497,Z497⟩,⟨Z750,Z2499,Z750,Z750⟩,⟨Z1132,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1132,Z1132⟩,⟨Z1447,Z3789,Z1447,Z1447⟩⟩,⟨⟨Z545,Z2179,Z545,Z545⟩,⟨(R u82 Z906 82),(R (R Z2646 u119 119) u123 123),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u72 Z1214 72),Z3427,(R u72 Z1214 72),(R u72 Z1214 72)⟩,⟨(R u126 Z1535 126),Z3881,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1780,(R (R Z4076 u32 32) u96 96),(R u1 Z207 1)⟩,⟨Z633,(R Z2297 u61 61),Z633,Z633⟩,⟨(R u82 Z999 82),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1325 82),Z3596,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u103 Z1997 103),(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,⟨Z718,(R u126 Z2365 126),Z718,Z718⟩,⟨Z1064,(R u126 Z2997 126),Z1064,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z3735,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z518,Z2117,Z518,Z518⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1153 u55 55),Z3321,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R Z1471 u61 61),Z3826,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u73 Z554 73),(R Z2196 u59 59),(R u73 Z554 73),(R u73 Z554 73)⟩,⟨Z917,Z2700,Z917,Z917⟩,⟨(R (R Z1259 u9 9) u17 17),Z3464,(R (R Z1259 u9 9) u17 17),(R (R Z1259 u9 9) u17 17)⟩,⟨(R u63 Z1566 63),Z3885,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨Z300,(R u98 Z1828 98),Z300,Z300⟩,⟨(R u73 Z650 73),(R (R Z2323 u111 111) u125 125),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨(R u82 Z1011 82),Z2932,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1341,Z3633,Z1341,Z1341⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R (R u103 Z2010 103) u111 111) u119 119),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨Z723,(R u63 (R u48 Z2388 48) 63),Z723,Z723⟩,⟨(R u18 Z1077 18),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1394,Z3758,Z1394,Z1394⟩⟩,⟨⟨Z530,(R u34 Z2135 34),Z530,Z530⟩,⟨(R u48 Z781 48),(R (R Z2615 u55 55) u59 59),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3328,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3849,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z604,(R (R Z2222 u111 111) u123 123),Z604,Z604⟩,⟨Z937,Z2745,Z937,Z937⟩,⟨(R u73 Z1267 73),Z3495,(R u73 Z1267 73),(R u73 Z1267 73)⟩,⟨(R u63 Z1572 63),(R (R Z3966 u32 32) u96 96),(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4040,(R u1 Z99 1)⟩,⟨Z616,(R u60 (R u48 Z2235 48) 60),Z616,Z616⟩,⟨(R (R Z964 u67 67) u81 81),Z2753,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u73 Z1280 73),Z3542,(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩,⟨⟨(R u72 Z334 72),(R u103 Z1880 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u73 Z663 73),(R u48 Z2330 48),(R u73 Z663 73),(R u73 Z663 73)⟩,⟨Z1037,(R (R Z2959 u123 123) u125 125),Z1037,Z1037⟩,⟨(R Z1364 u59 59),Z3644,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u73 Z455 73),Z2091,(R u73 Z455 73),(R u73 Z455 73)⟩,⟨Z747,(R u48 (R u40 Z2450 40) 48),Z747,Z747⟩,⟨(R u82 Z1113 82),(R u128 (R u126 Z3218 126) 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1428,Z3774,Z1428,Z1428⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z2158 98),(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R u72 Z808 72),(R (R Z2641 u119 119) u123 123),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u56 Z1186 56),Z3341,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1532,Z3868,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R Z1769 u33 33) u36 36) u39 39),(R (R Z4069 u32 32) u96 96),(R u72 Z184 72)⟩,⟨Z622,(R (R Z2270 u112 112) u124 124),Z622,Z622⟩,⟨(R u18 Z971 18),(R u56 (R u40 Z2871 40) 56),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u82 Z1316 82),Z3575,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R (R Z1903 u69 69) u97 97),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z681,Z2362,Z681,Z681⟩,⟨Z1051,Z2965,Z1051,Z1051⟩,⟨Z1370,Z3722,Z1370,Z1370⟩⟩,⟨⟨Z498,(R u73 Z2103 73),Z498,Z498⟩,⟨Z755,(R (R (R Z2511 u17 17) u33 33) u50 50),Z755,Z755⟩,⟨Z1135,Z3317,Z1135,Z1135⟩,⟨Z1464,Z3803,Z1464,Z1464⟩⟩,⟨⟨Z548,(R Z2191 u59 59),Z548,Z548⟩,⟨(R u82 Z907 82),Z2647,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1235,Z3439,Z1235,Z1235⟩,⟨(R u126 Z1536 126),Z3882,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u103 Z1789 103),Z4114,(R u1 Z211 1)⟩,⟨Z634,(R Z2299 u61 61),Z634,Z634⟩,⟨(R u82 Z1000 82),Z2912,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z3613,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,⟨Z719,(R u126 Z2374 126),Z719,Z719⟩,⟨(R (R Z1070 u69 69) u81 81),(R u126 Z2998 126),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3739,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z519,(R u34 Z2122 34),Z519,Z519⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1154 u55 55),Z3323,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R Z1473 u61 61),Z3830,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z557,(R (R Z2217 u111 111) u123 123),Z557,Z557⟩,⟨Z922,(R (R Z2722 u55 55) u61 61),Z922,Z922⟩,⟨(R (R Z1260 u9 9) u17 17),Z3465,(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩,⟨(R u63 Z1568 63),Z3886,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨Z314,(R u98 Z1839 98),Z314,Z314⟩,⟨(R u73 Z651 73),(R (R Z2325 u111 111) u125 125),(R u73 Z651 73),(R u73 Z651 73)⟩,⟨(R u82 Z1012 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1343,Z3635,Z1343,Z1343⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z2064,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨Z724,(R u63 (R u48 Z2392 48) 63),Z724,Z724⟩,⟨(R u18 Z1087 18),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u60 Z1398 60),Z3762,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩,⟨⟨Z531,(R u98 Z2145 98),Z531,Z531⟩,⟨(R u48 Z784 48),(R (R Z2616 u55 55) u59 59),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3333,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3854,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z610,Z2223,Z610,Z610⟩,⟨Z948,(R (R Z2747 u119 119) u125 125),Z948,Z948⟩,⟨(R u73 Z1271 73),Z3496,(R u73 Z1271 73),(R u73 Z1271 73)⟩,⟨(R u63 Z1573 63),Z3971,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1746,Z4044,(R u1 Z100 1)⟩,⟨Z617,(R u60 (R u48 Z2242 48) 60),Z617,Z617⟩,⟨(R (R Z966 u67 67) u81 81),(R u56 Z2757 56),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u18 Z1290 18),Z3543,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R u103 Z1881 103),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R Z668 u69 69),(R u48 Z2333 48),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1038,(R (R Z2960 u123 123) u125 125),Z1038,Z1038⟩,⟨(R Z1366 u59 59),Z3716,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u73 Z486 73),Z2093,(R u73 Z486 73),(R u73 Z486 73)⟩,⟨Z748,(R (R u48 Z2458 48) u64 64),Z748,Z748⟩,⟨(R u82 Z1115 82),(R u128 (R u126 Z3219 126) 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1442 u96 96) u124 124),Z3784,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨(R u73 Z542 73),Z2170,(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R u72 Z814 72),(R (R Z2642 u119 119) u123 123),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u56 Z1189 56),Z3384,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u126 Z1533 126),Z3875,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R u103 Z1777 103),(R (R Z4073 u32 32) u96 96),(R u72 Z185 72)⟩,⟨Z628,Z2283,Z628,Z628⟩,⟨(R u82 Z997 82),(R u56 Z2872 56),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),Z3579,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),(R u98 Z1936 98),(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z687,(R u126 Z2363 126),Z687,Z687⟩,⟨Z1053,(R u60 Z2968 60),Z1053,Z1053⟩,⟨Z1375,Z3724,Z1375,Z1375⟩⟩,⟨⟨(R Z511 u66 66),(R u73 Z2106 73),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1141,Z3318,Z1141,Z1141⟩,⟨(R Z1469 u61 61),Z3806,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u73 Z550 73),(R Z2193 u59 59),(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R u82 Z910 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1239,Z3462,Z1239,Z1239⟩,⟨(R u126 Z1545 126),Z3883,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z1796 u67 67) u97 97),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z638,(R Z2300 u61 61),Z638,Z638⟩,⟨(R u82 Z1007 82),Z2921,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1331 82),Z3620,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,⟨Z720,(R u126 Z2375 126),Z720,Z720⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3745,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z522,(R u34 Z2125 34),Z522,Z522⟩,⟨Z777,(R (R (R Z2539 u81 81) u97 97) u114 114),Z777,Z777⟩,⟨(R Z1155 u55 55),Z3325,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨Z1490,Z3837,Z1490,Z1490⟩⟩,⟨⟨Z565,(R (R Z2219 u111 111) u123 123),Z565,Z565⟩,⟨Z934,(R (R Z2724 u55 55) u61 61),Z934,Z934⟩,⟨(R u73 Z1264 73),Z3467,(R u73 Z1264 73),(R u73 Z1264 73)⟩,⟨(R u63 Z1569 63),(R (R Z3925 u32 32) u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨Z317,(R u98 Z1841 98),Z317,Z317⟩,⟨Z654,(R (R Z2326 u111 111) u125 125),Z654,Z654⟩,⟨Z1023,(R (R Z2938 u59 59) u61 61),Z1023,Z1023⟩,⟨Z1344,Z3639,Z1344,Z1344⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z2065,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨Z725,(R u63 Z2394 63),Z725,Z725⟩,⟨(R u82 Z1103 82),(R u128 (R u126 Z3214 126) 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 Z1403 60),Z3763,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨Z532,(R u98 Z2151 98),Z532,Z532⟩,⟨(R u48 Z790 48),(R (R Z2619 u55 55) u59 59),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3335,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1498 u125 125),Z3858,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z612,(R u60 (R u48 Z2229 48) 60),Z612,Z612⟩,⟨Z950,(R (R Z2748 u119 119) u125 125),Z950,Z950⟩,⟨(R u73 Z1273 73),Z3524,(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R (R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u38 38) u50 50),(R (R Z4019 u32 32) u96 96),(R (R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u38 38) u50 50),(R (R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u38 38) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1766,(R (R Z4050 u32 32) u96 96),(R u1 Z101 1)⟩,⟨Z618,Z2253,Z618,Z618⟩,⟨(R (R Z967 u67 67) u81 81),(R u126 Z2787 126),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1293 18),Z3553,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z1886,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z674,(R (R Z2354 u38 38) u62 62),Z674,Z674⟩,⟨Z1039,(R (R Z2961 u123 123) u125 125),Z1039,Z1039⟩,⟨(R Z1367 u59 59),Z3718,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u73 Z489 73),(R u73 Z2094 73),(R u73 Z489 73),(R u73 Z489 73)⟩,⟨Z749,Z2488,Z749,Z749⟩,⟨Z1129,(R u126 Z3223 126),Z1129,Z1129⟩,⟨(R (R Z1446 u96 96) u124 124),Z3787,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z544,Z2174,Z544,Z544⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2645 u119 119) u123 123),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u72 Z1211 72),Z3385,(R u72 Z1211 72),(R u72 Z1211 72)⟩,⟨Z1534,Z3880,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u103 Z1778 103),(R (R Z4074 u32 32) u96 96),(R u1 Z205 1)⟩,⟨Z632,Z2285,Z632,Z632⟩,⟨(R u82 Z998 82),(R u56 (R u40 Z2878 40) 56),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),Z3591,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),(R u98 Z1937 98),(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z709,Z2364,Z709,Z709⟩,⟨Z1058,(R (R Z2990 u50 50) u62 62),Z1058,Z1058⟩,⟨(R Z1388 u95 95),Z3733,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z512,(R u73 Z2109 73),Z512,Z512⟩,⟨(R (R Z774 u95 95) u111 111),Z2525,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1151 u55 55),Z3319,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R Z1470 u61 61),Z3823,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u73 Z551 73),(R Z2195 u59 59),(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1248,Z3463,Z1248,Z1248⟩,⟨(R u126 Z1546 126),Z3884,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),(R u98 Z1827 98),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u73 Z645 73),(R Z2302 u61 61),(R u73 Z645 73),(R u73 Z645 73)⟩,⟨(R u82 Z1009 82),Z2922,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),Z3632,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨Z721,(R u63 (R u48 Z2385 48) 63),Z721,Z721⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3756,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z529,(R u34 Z2134 34),Z529,Z529⟩,⟨Z778,Z2594,Z778,Z778⟩,⟨Z1167,Z3327,Z1167,Z1167⟩,⟨(R (R Z1495 u95 95) u125 125),Z3848,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z588,(R (R Z2221 u111 111) u123 123),Z588,Z588⟩,⟨Z935,(R (R Z2726 u55 55) u61 61),Z935,Z935⟩,⟨Z1265,Z3488,Z1265,Z1265⟩,⟨(R u63 Z1571 63),(R (R Z3946 u32 32) u96 96),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z1852,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u73 Z656 73),(R (R Z2328 u111 111) u125 125),(R u73 Z656 73),(R u73 Z656 73)⟩,⟨Z1025,Z2946,Z1025,Z1025⟩,⟨Z1355,Z3641,Z1355,Z1355⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z2067,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨Z735,(R u63 Z2398 63),Z735,Z735⟩,⟨(R u82 Z1107 82),(R u128 (R u126 Z3215 126) 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u60 Z1404 60),Z3764,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨(R Z536 u9 9),(R u98 Z2154 98),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z804,(R (R Z2620 u55 55) u59 59),Z804,Z804⟩,⟨(R (R Z1181 u95 95) u119 119),Z3337,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3861,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z613,(R u48 Z2230 48),Z613,Z613⟩,⟨Z952,(R (R Z2750 u119 119) u125 125),Z952,Z952⟩,⟨Z1274,Z3536,Z1274,Z1274⟩,⟨(R u98 Z1735 98),(R (R Z4035 u32 32) u96 96),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2564976 ok2564976)
