import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133051108442136) (lf 155655) (lf 155655)) (lf 129204227498123) (lf 15906480269) (lf 647215)) (node (node (lf 25840603750411) (lf 16107462768) (lf 25840603750411) (lf 25840603750411)) (lf 6863008549520194945170) (lf 1761367) (lf 136905574121688)) (node (node (lf 118209782145171) (lf 133053792796736) (lf 118209782145171) (lf 118209782145171)) (lf 9150449853405299277976) (lf 53332555816989) (lf 3522863)) (node (node (lf 12953313425) (lf 16241279077) (lf 12953313425) (lf 12953313425)) (lf 1679555) (lf 128108608643271) (lf 3309933))) (node (node (node (lf 1543626759) (lf 126454307012636) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 62128917192781) (lf 1085497268139327664)) (node (node (lf 1543675923) (lf 827438) (lf 1543675923) (lf 1543675923)) (lf 12685090997) (lf 53332287348821) (lf 139104597410012)) (node (node (lf 14564139161) (lf 16107724912) (lf 14564139161) (lf 14564139161)) (lf 35738222026781) (lf 139103322218653) (lf 3408193)) (node (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 127007083520135) (lf 132506789404841) (lf 3506553))) (node (node (node (lf 110512261111943) (lf 123155906297886) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446959) (lf 63228026200147) (lf 2007157)) (node (node (lf 14161240211) (lf 12214640694) (lf 14161240211) (lf 14161240211)) (lf 101167352135830) (lf 119311441666201) (lf 3260681)) (node (node (lf 102814874558603) (lf 16643981390) (lf 102814874558603) (lf 102814874558603)) (lf 139100906021045) (lf 1585320401323098192) (lf 3342667)) (node (lf 1876149) (lf 15638012103) (lf 130307900334251) (lf 9664053264))) (node (node (node (lf 11476885643) (lf 12886237248) (lf 11476885643) (lf 11476885643)) (lf 1080961228892078224) (lf 5973385299) (lf 139104933028021)) (node (node (lf 17044108140551) (lf 126456320278586) (lf 17044108140551) (lf 17044108140551)) (lf 106115288719529) (lf 1558296054712582170) (lf 3490077)) (node (node (lf 14832607389) (lf 133055537627226) (lf 14832607389) (lf 14832607389)) (lf 175926223011896) (lf 8929260084949279064226) (lf 3318163)) (node (lf 3825541129) (lf 1679437) (lf 139104396091597) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 5302214727) (lf 7584161873)) (node (node (lf 43433863667727) (lf 16644333688) (lf 43433863667727) (lf 43433863667727)) (lf 4094074931) (lf 1540279456911376406) (lf 1121530463204868280)) (node (node (lf 7895918115861830975622) (lf 1597518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1414163272303001626) (lf 68725987057741) (lf 3359031)) (node (node (lf 15100780697) (lf 16912449637) (lf 15100780697) (lf 15100780697)) (lf 1876169) (lf 127558852821190) (lf 3359091))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 26941189349391) (lf 132506252353741) (lf 1666395641519816754)) (node (node (lf 1812127763) (lf 16107044910) (lf 1812127763) (lf 1812127763)) (lf 9002857885867424759956) (lf 66526426882121) (lf 3162371)) (node (node (lf 17044376608779) (lf 16644595832) (lf 17044376608779) (lf 17044376608779)) (lf 68723839311925) (lf 8265136760400524181660) (lf 3547567)) (node (node (lf 1368227) (lf 138555109113976) (lf 1368227) (lf 1368227)) (lf 1646665) (lf 136905372803241) (lf 3375485))) (node (node (node (lf 1138699) (lf 128653464518686) (lf 1138699) (lf 1138699)) (lf 35737416572945) (lf 63228026183699) (lf 68727597867093)) (node (node (lf 29139004497941) (lf 131953610063926) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558581) (lf 136904298930377) (lf 3522833)) (node (node (lf 120409073901723) (lf 14362124374) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138589) (lf 1585320401323098192) (lf 3342675)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 129758144512170) (lf 9664225296))) (node (node (node (lf 15944059559947) (lf 1335374) (lf 15944059559947) (lf 15944059559947)) (lf 63225878470707) (lf 7852466261) (lf 9150688575524852891828)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 14832853147) (lf 3440927)) (node (node (lf 157232243359766) (lf 15369764960) (lf 157232243359766) (lf 157232243359766)) (lf 1597507) (lf 893029) (lf 3490145)) (node (lf 11342766217) (lf 7315529805) (lf 8855504637150434525356) (lf 100065759117336)))) (node (node (node (node (lf 1335435) (lf 105563585773596) (lf 1335435) (lf 1335435)) (lf 4094009357) (lf 12322785372643846045710) (lf 132507057856721)) (node (node (lf 44533509398537) (lf 12482723886) (lf 44533509398537) (lf 44533509398537)) (lf 7852204085) (lf 119311441748119) (lf 1711436585663037532)) (node (node (lf 10330573028832560988180) (lf 14631329882) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103916399648923) (lf 139103322218715) (lf 3359035)) (node (node (lf 12953264273) (lf 133056342933606) (lf 12953264273) (lf 12953264273)) (lf 1026937276964864194) (lf 127558852591782) (lf 3539315))) (node (node (node (lf 13355901063) (lf 100066161770526) (lf 13355901063) (lf 13355901063)) (lf 3288719375) (lf 132506252353681) (lf 134706483716275)) (node (node (lf 5570256915) (lf 102266795671606) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828630) (lf 66526963769417) (lf 3285391)) (node (node (lf 50031738724379) (lf 14630469710) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810909) (lf 1843419) (lf 3260741)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 9150634525732254580904) (lf 3506557))) (node (node (node (lf 1812062219) (lf 138549069316126) (lf 1812062219) (lf 1812062219)) (lf 132504104607917) (lf 133605361361107) (lf 112434676557187076642734132)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 66524279136281) (lf 8265118743802991411352) (lf 3375385)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 1843417) (lf 3490135)) (node (lf 127005875298439) (lf 58829979639883) (lf 1941613) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 14631067738) (lf 1171471) (lf 1171471)) (lf 102816619602099) (lf 14564368595) (lf 66528305946681)) (node (node (lf 47830836371463) (lf 117660629778496) (lf 47830836371463) (lf 47830836371463)) (lf 136901614280857) (lf 14698569931) (lf 3178789)) (node (node (lf 1302683) (lf 133055940280416) (lf 1302683) (lf 1302683)) (lf 811075) (lf 1941733) (lf 3309923)) (node (lf 12416524425) (lf 14027432139) (lf 925799) (lf 10201186328)))) (node (node (node (node (lf 873787397950750854) (lf 119857237147676) (lf 873787397950750854) (lf 873787397950750854)) (lf 12684992683) (lf 62127843434569) (lf 132506990739632)) (node (node (lf 14026940553) (lf 639022) (lf 14026940553) (lf 14026940553)) (lf 12416622771) (lf 14430134423) (lf 139104664527069)) (node (node (lf 14563877015) (lf 1876163) (lf 14563877015) (lf 14563877015)) (lf 103366643761306) (lf 121510733389981) (lf 3522875)) (node (node (lf 864778000343957648) (lf 133056611369066) (lf 864778000343957648) (lf 864778000343957648)) (lf 56630687948871) (lf 62129454243913) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 13087522846) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 1080987069898621072) (lf 134156727894194)) (node (node (lf 10403111059) (lf 12214452278) (lf 10403111059) (lf 10403111059)) (lf 101717107957911) (lf 123709622509769) (lf 3449251)) (node (node (lf 50031738740763) (lf 15435874382) (lf 50031738740763) (lf 50031738740763)) (lf 106115557187757) (lf 1794207) (lf 3211591)) (node (lf 1482921) (lf 7047028745) (lf 7315742795) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (lf 132503030800529) (lf 8043744303020015894674) (lf 139104664576213)) (node (node (lf 954862087519248530) (lf 119859250413626) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279021593) (lf 1794139) (lf 3244315)) (node (node (lf 10478164998020038606860) (lf 15369715802) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 9298010295745849426076) (lf 1859683) (lf 3440987)) (node (lf 3825541159) (lf 129206375243915) (lf 132507057873069) (lf 131951059927056))) (node (node (node (lf 43431850270727) (lf 15435874339) (lf 43431850270727) (lf 43431850270727)) (lf 102816619585683) (lf 16443449557) (lf 1693419987324829752)) (node (node (lf 100615582834823) (lf 15369502784) (lf 100615582834823) (lf 100615582834823)) (lf 136901614182553) (lf 1810525) (lf 3326245)) (node (node (lf 15100797085) (lf 15436914790) (lf 15100797085) (lf 15100797085)) (lf 1859779) (lf 7047274567) (lf 3309929)) (node (lf 1400875) (lf 14832771277) (lf 876623) (lf 15369175064))))) (node (node (node (node (node (lf 155659) (lf 136349643374616) (lf 155659) (lf 155659)) (lf 129205167022219) (lf 5436465227) (lf 1974385)) (node (node (lf 43432789794827) (lf 16241279011) (lf 43432789794827) (lf 43432789794827)) (lf 8929043885775664726162) (lf 48934106587159) (lf 136905574121656)) (node (node (lf 100615985488007) (lf 136352327729216) (lf 100615985488007) (lf 100615985488007)) (lf 1531963) (lf 68725718605853) (lf 3162419)) (node (node (lf 15101075615) (lf 16242221170) (lf 15101075615) (lf 15101075615)) (lf 1745091) (lf 128108608643239) (lf 3342701))) (node (node (node (lf 2617368583) (lf 128653330300956) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 53331750395921) (lf 1990771)) (node (node (lf 1812111379) (lf 1876014) (lf 1812111379) (lf 1812111379)) (lf 16443187381) (lf 53332287348809) (lf 139104597409980)) (node (node (lf 7969822186296669536392) (lf 16241279043) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311931) (lf 139103053717661) (lf 3440961)) (node (node (lf 352291) (lf 138554572243056) (lf 352291) (lf 352291)) (lf 127008023044231) (lf 136904835915977) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 10604027934) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688721) (lf 63228026216531) (lf 68727597867123)) (node (node (lf 14161436819) (lf 15369420854) (lf 14161436819) (lf 14161436819)) (lf 101167352037526) (lf 136903762043033) (lf 3244301)) (node (node (lf 120407060603019) (lf 16912449614) (lf 120407060603019) (lf 120407060603019)) (lf 103916399599773) (lf 193520556802136) (lf 3359055)) (node (lf 1026919682631073954) (lf 14564335817) (lf 130307900137643) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 1335363) (lf 13624369291) (lf 13624369291)) (lf 1080969475564863632) (lf 6241820755) (lf 136905641074869)) (node (node (lf 30238650343447) (lf 128655343566906) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719513) (lf 1558295504352788506) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 136354072559706) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 175926223011888) (lf 8929278099347788546210) (lf 3375457)) (node (lf 7046897705) (lf 5436448843) (lf 139104396091565) (lf 86871619387416)))) (node (node (node (node (lf 1335431) (lf 10469359644) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 43435743043599) (lf 7584161841)) (node (node (lf 86871083442314) (lf 16912449571) (lf 86871083442314) (lf 86871083442314)) (lf 3557187605) (lf 1540278906820018198) (lf 2072701)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 1414163272302936090) (lf 53332555702301) (lf 3424567)) (node (node (lf 12953297041) (lf 16913309820) (lf 12953297041) (lf 12953297041)) (lf 1745101) (lf 127558852821158) (lf 3391859))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 3288719403) (lf 132505178579089) (lf 1666395641519685682)) (node (node (lf 3422740499) (lf 16241279022) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 66526426882073) (lf 3187075)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 35738221912093) (lf 9298167940976811344028) (lf 3178821)) (node (lf 1400995) (lf 5436416071) (lf 132506789159081) (lf 3391869))) (node (node (node (lf 1006739467) (lf 131951999451166) (lf 1006739467) (lf 1006739467)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 68727597867061)) (node (node (lf 46731190542357) (lf 133053121708086) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558569) (lf 136904298930329) (lf 3178773)) (node (node (lf 120409073868947) (lf 15369683030) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472885) (lf 15101305049) (lf 3359063)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 129758144315562) (lf 13087408144))) (node (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 63225610002451) (lf 5973385237) (lf 9298262528114529304756)) (node (node (lf 30238650327059) (lf 138550948364346) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297241) (lf 121510733439179) (lf 3473695)) (node (node (lf 157232243359758) (lf 126458870415456) (lf 157232243359758) (lf 157232243359758)) (lf 581699) (lf 958565) (lf 3514795)) (node (lf 15637749927) (lf 5436448781) (lf 9298226494919463764140) (lf 102264782405656)))) (node (node (node (node (lf 1597579) (lf 10469531676) (lf 1597579) (lf 1597579)) (lf 7315365933) (lf 1712209) (lf 132507057856689)) (node (node (lf 10035389090457605750796) (lf 12885426222) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4094074901) (lf 14564384967) (lf 1711436585663037500)) (node (node (lf 10330573028832560988168) (lf 15033172035) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 102816351084699) (lf 139103053766869) (lf 3391803)) (node (node (lf 15100747921) (lf 136354877866086) (lf 15100747921) (lf 15100747921)) (lf 1630279) (lf 127008761233574) (lf 3309941))) (node (node (node (lf 13356032135) (lf 102265185058846) (lf 13356032135) (lf 13356032135)) (lf 3154468879) (lf 1080987069898653896) (lf 134706483585203)) (node (node (lf 5570453523) (lf 105565330604086) (lf 5570453523) (lf 5570453523)) (lf 1396146674501730326) (lf 66526963769369) (lf 3293443)) (node (node (lf 32437673615379) (lf 15033172046) (lf 32437673615379) (lf 32437673615379)) (lf 68723570745373) (lf 1843415) (lf 3293509)) (node (lf 1384611) (lf 7047094345) (lf 9150666052578913616040) (lf 3539325))) (node (node (node (lf 2885804043) (lf 376867) (lf 2885804043) (lf 2885804043)) (lf 132503030833297) (lf 133605361377491) (lf 139104933028083)) (node (node (lf 99516339658901) (lf 13087752250) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023605) (lf 9150593986187843240088) (lf 3424537)) (node (node (lf 51129237069845) (lf 138552827412566) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971869) (lf 1843409) (lf 3539287)) (node (lf 819747502366670982) (lf 50033081278475) (lf 110016382146554406048989228) (lf 123154966773776))) (node (node (node (lf 17043571204107) (lf 15033172003) (lf 17043571204107) (lf 17043571204107)) (lf 133602945179827) (lf 14832804051) (lf 1693419988130267224)) (node (node (lf 47832447049751) (lf 119859653066816) (lf 47832447049751) (lf 47832447049751)) (lf 106115288604825) (lf 14698569883) (lf 3195173)) (node (node (lf 1302679) (lf 136354475212896) (lf 1302679) (lf 1302679)) (lf 1630403) (lf 2007269) (lf 3178857)) (node (lf 15637881001) (lf 14832738507) (lf 925775) (lf 117657945423896)))) (node (node (node (node (lf 1006706695) (lf 123155772080156) (lf 1006706695) (lf 1006706695)) (lf 11611234445) (lf 62128917192783) (lf 1085497268139327664)) (node (node (lf 14027202705) (lf 14362001454) (lf 14027202705) (lf 14027202705)) (lf 12685058227) (lf 14430036119) (lf 139104664527037)) (node (node (lf 12416393365) (lf 15436636262) (lf 12416393365) (lf 12416393365)) (lf 846779546229620890) (lf 139103053766813) (lf 3277117)) (node (node (lf 1008893188419813520) (lf 136355146301546) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 98531217785703672605851654) (lf 108807456308923179341512744) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 10603839518) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622125) (lf 1728595) (lf 134156727763122)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 101717107859607) (lf 136904298930391) (lf 3514795)) (node (node (lf 85232590957988797898440714) (lf 15704342606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 106115557187741) (lf 1761439) (lf 3342663)) (node (lf 1876137) (lf 99135754527527676485877768) (lf 7181262891) (lf 86871082516496))) (node (node (node (lf 11476770955) (lf 12482723875) (lf 11476770955) (lf 11476770955)) (lf 132504104607889) (lf 8929188018558074372242) (lf 139104664576181)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 106115288719541) (lf 50033349713947) (lf 3326235)) (node (node (lf 10537361557) (lf 126458467762266) (lf 10537361557) (lf 10537361557)) (lf 9298023808193998979228) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 3825606697) (lf 129207314768011) (lf 139104127639757) (lf 133050571571216))) (node (node (node (lf 25840603766799) (lf 15436374118) (lf 25840603766799) (lf 25840603766799)) (lf 133603213631667) (lf 16443482325) (lf 136905641238745)) (node (node (lf 118207768879239) (lf 126456722931776) (lf 118207768879239) (lf 118207768879239)) (lf 7084382990303170461848) (lf 53332555817045) (lf 3309863)) (node (node (lf 10671562897) (lf 15705350250) (lf 10671562897) (lf 10671562897)) (lf 630857) (lf 57731273252903) (lf 3342697)) (node (lf 58827831894059) (lf 15906513101) (lf 876591) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548666662936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 837764100167843978) (lf 5436465223) (lf 7584194641)) (node (node (lf 25840603750407) (lf 16241680498) (lf 25840603750407) (lf 25840603750407)) (lf 8929061900174174208146) (lf 1540279456911474758) (lf 136905573990584)) (node (node (lf 118209782145159) (lf 138551351017536) (lf 118209782145159) (lf 118209782145159)) (lf 33539064487963) (lf 68725987057749) (lf 3277107)) (node (node (lf 10537345169) (lf 16643981413) (lf 10537345169) (lf 10537345169)) (lf 1679561) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 53331750363153) (lf 64329148424243)) (node (node (lf 3422724115) (lf 15435874350) (lf 3422724115) (lf 3422724115)) (lf 16443220149) (lf 66526963769431) (lf 139104597278908)) (node (node (lf 1269787) (lf 16241942642) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 139103053652125) (lf 3506497)) (node (node (lf 417827) (lf 136355683172466) (lf 417827) (lf 417827)) (lf 963880284776317062) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 900812294115631238) (lf 15369224222) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416605713) (lf 50033618214931) (lf 66528306159701)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 100617260679318) (lf 136904298930389) (lf 3375377)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 193520556802128) (lf 3162451)) (node (lf 1368103) (lf 15638077641) (lf 129207851638955) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 1597603) (lf 13624500363) (lf 13624500363)) (lf 1080969475564830864) (lf 7852433491) (lf 139104664330421)) (node (node (lf 47830836387863) (lf 131953878499386) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184567) (lf 14832853203) (lf 3359007)) (node (node (lf 1302559) (lf 138553095848026) (lf 1302559) (lf 1302559)) (lf 175926222979120) (lf 827491) (lf 3408225)) (node (lf 11879653543) (lf 6241755211) (lf 132507057627309) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 5302214671) (lf 7583965233)) (node (node (lf 86871083442310) (lf 16912769148) (lf 86871083442310) (lf 86871083442310)) (lf 7852171315) (lf 14564384979) (lf 68727329366077)) (node (node (lf 31337759285257) (lf 14362894422) (lf 31337759285257) (lf 31337759285257)) (lf 1414162721943142426) (lf 68725987057693) (lf 3506487)) (node (node (lf 15100780689) (lf 128658296356966) (lf 15100780689) (lf 15100780689)) (lf 1876173) (lf 1044962122311188646) (lf 3424627))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (lf 26941189316623) (lf 132506252353737) (lf 1666395090623021106)) (node (node (lf 5570224147) (lf 16643981358) (lf 5570224147) (lf 5570224147)) (lf 31339772796951) (lf 66526963769429) (lf 3227907)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311917) (lf 9298167940976811278492) (lf 3195205)) (node (lf 1466531) (lf 7047028807) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 1812045835) (lf 133051511095326) (lf 1812045835) (lf 1812045835)) (lf 62126769446929) (lf 102158438020455122562727954) (lf 112434528969722038816768052)) (node (node (lf 10182981059645284720658) (lf 136351656640566) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737953558553) (lf 136903761928345) (lf 3277077)) (node (node (lf 120409073868939) (lf 126458199326806) (lf 120409073868939) (lf 120409073868939)) (lf 106115557073053) (lf 1843421) (lf 3408215)) (node (lf 127005875314855) (lf 1663051) (lf 1062978719843958954) (lf 9664315408))) (node (node (node (lf 9887797121270329483274) (lf 14362632278) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 92484965266054652776169490) (lf 6241820693) (lf 9298276040562678857908)) (node (node (lf 47830836371475) (lf 13087801408) (lf 47830836371475) (lf 47830836371475)) (lf 106115288703129) (lf 121510733439131) (lf 3490079)) (node (node (lf 157232243326990) (lf 128657893703776) (lf 157232243326990) (lf 157232243326990)) (lf 614467) (lf 1876195) (lf 3539297)) (node (lf 12416589993) (lf 6241755149) (lf 9298240007367613317292) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 10469621788) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 53331750412365) (lf 132507057660081)) (node (node (lf 10035389090457605750792) (lf 548910) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7852236853) (lf 14564384919) (lf 1711436585662906428)) (node (node (lf 10268893321) (lf 15033983072) (lf 10268893321) (lf 10268893321)) (lf 103366643826858) (lf 121510733455517) (lf 3440955)) (node (node (lf 15101075609) (lf 138553901154406) (lf 15101075609) (lf 15101075609)) (lf 47834058006599) (lf 1908841) (lf 3342709))) (node (node (node (lf 7305658333200028598407) (lf 105563719991326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 1008921229187940496) (lf 133605898215603)) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (lf 1396146124410372118) (lf 136903762043093) (lf 3326211)) (node (node (lf 32437673615371) (lf 827470) (lf 32437673615371) (lf 32437673615371)) (lf 95509714816837451367415836) (lf 1843359) (lf 3342661)) (node (lf 1482915) (lf 5436416009) (lf 1925227) (lf 3383707))) (node (node (node (lf 5033287691) (lf 1335342) (lf 5033287691) (lf 5033287691)) (lf 106114751733905) (lf 133605092909203) (lf 136905641320661)) (node (node (lf 117108525703317) (lf 12482887738) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023593) (lf 9150593986187843141784) (lf 3490073)) (node (node (lf 51131384569883) (lf 123159932829786) (lf 51131384569883) (lf 51131384569883)) (lf 139100905906333) (lf 15101305049) (lf 3359067)) (node (lf 1035920284480454790) (lf 99740291179273090748661770) (lf 139104396091627) (lf 15369109520))) (node (node (node (lf 43431850270731) (lf 15033720928) (lf 43431850270731) (lf 43431850270731)) (lf 102816485367955) (lf 16443416787) (lf 1693419988130267192)) (node (node (lf 100615582834835) (lf 123158187999296) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184553) (lf 14698504347) (lf 3260709)) (node (node (lf 10671595673) (lf 138553498501216) (lf 10671595673) (lf 10671595673)) (lf 1663171) (lf 1892455) (lf 3211625)) (node (lf 15637749897) (lf 15906480331) (lf 925743) (lf 119856968712216)))) (node (node (node (node (lf 2617319431) (lf 10469810204) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 53331750412305) (lf 132506990543024)) (node (node (lf 7674638247921714299016) (lf 14630469678) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170901) (lf 972895731106496662) (lf 139104664395965)) (node (node (lf 14563877013) (lf 15705071722) (lf 14563877013) (lf 14563877013)) (lf 102816283967642) (lf 139103322218709) (lf 3350935)) (node (node (lf 1008911880251736216) (lf 138554169589866) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 127008023060679) (lf 136905372803303) (lf 3424633))) (node (node (node (lf 9740205152083120300038) (lf 117658348077086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 35737416622121) (lf 50033618231379) (lf 1099011914909499570)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (lf 100617327796375) (lf 123709622509721) (lf 3547567)) (node (node (lf 102814874558611) (lf 16107044942) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 123159933796510) (lf 3375433)) (node (lf 1482925) (lf 14027399367) (lf 13355929156955920744490) (lf 9663963152))) (node (node (node (lf 13624254603) (lf 12483584058) (lf 13624254603) (lf 13624254603)) (lf 864788446778294416) (lf 8929206032956583854226) (lf 134706483601589)) (node (node (lf 17044108140563) (lf 12483076154) (lf 17044108140563) (lf 17044108140563)) (lf 101717107974297) (lf 1558296054712647754) (lf 3375389)) (node (node (lf 12684861595) (lf 128657491050586) (lf 12684861595) (lf 12684861595)) (lf 1581121) (lf 133606435250403) (lf 3539291)) (node (lf 3288670217) (lf 981896882577490058) (lf 139104127639725) (lf 136349106503696))) (node (node (node (lf 43432789811215) (lf 15704809578) (lf 43432789811215) (lf 43432789811215)) (lf 133602945163411) (lf 14832803989) (lf 136905641238713)) (node (node (lf 118209782161559) (lf 128655746220096) (lf 118209782161559) (lf 118209782161559)) (lf 9150449853405433594024) (lf 53332555817037) (lf 3408175)) (node (node (lf 12953313433) (lf 16107044965) (lf 12953313433) (lf 12953313433)) (lf 11953940565911115726914) (lf 6913024071) (lf 3359083)) (node (lf 102815948431499) (lf 15906611405) (lf 843855) (lf 128653061865496))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 1053936882281627786) (lf 5436465167) (lf 7584194609)) (node (node (lf 43432789794823) (lf 16643981347) (lf 43432789794823) (lf 43432789794823)) (lf 1482805) (lf 1540279456911474710) (lf 136904768684216)) (node (node (lf 6715326495144419672198) (lf 639043) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1414163272303001642) (lf 53332555767837) (lf 3309875)) (node (node (lf 12953297049) (lf 16644874360) (lf 12953297049) (lf 12953297049)) (lf 1745097) (lf 127008828350631) (lf 3482023))) (node (node (node (lf 4764917767) (lf 133051376877596) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 62128917192721) (lf 1666395641519816786)) (node (node (lf 5570207763) (lf 15704342574) (lf 5570207763) (lf 5570207763)) (lf 16443154581) (lf 53332287348761) (lf 139104060407996)) (node (node (lf 17044376608787) (lf 16643981379) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 9298167940976811344076) (lf 3522881)) (node (node (lf 811043) (lf 138554706460786) (lf 811043) (lf 811043)) (lf 1035937878814244998) (lf 136905372803273) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 126454441230366) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446957) (lf 63227757748243) (lf 68727329415253)) (node (node (lf 15944596496403) (lf 128655075131446) (lf 15944596496403) (lf 15944596496403)) (lf 1515577) (lf 136903762026649) (lf 3457297)) (node (node (lf 102815008776331) (lf 123159664394326) (lf 102815008776331) (lf 102815008776331)) (lf 139100906021021) (lf 193520556769360) (lf 3277139)) (node (lf 30239724199943) (lf 15638143177) (lf 129758144512202) (lf 105562780467216))) (node (node (node (lf 7453250302387237781643) (lf 639011) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 5704933397) (lf 9298276040563618513076)) (node (node (lf 47830433718279) (lf 133053390143546) (lf 47830433718279) (lf 47830433718279)) (lf 101717107875993) (lf 14832853195) (lf 3408159)) (node (node (lf 1288046537603203086) (lf 15033213024) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 106115490054320) (lf 860261) (lf 3440993)) (node (lf 12416524455) (lf 6241787981) (lf 139104127393965) (lf 10200924184)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 5302181903) (lf 62129454063665)) (node (node (lf 44533509398543) (lf 12214255662) (lf 44533509398543) (lf 44533509398543)) (lf 4094107701) (lf 119311441748167) (lf 68727329235005)) (node (node (lf 10330573011789929414664) (lf 14630469699) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103916399648939) (lf 105181121517887267174711324) (lf 3522871)) (node (node (lf 15101075613) (lf 131956831289446) (lf 15101075613) (lf 15101075613)) (lf 1876181) (lf 1044962122311188646) (lf 3506547))) (node (node (node (lf 11208417415) (lf 10603577374) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 132505178546321) (lf 134706483716307)) (node (node (lf 3422773267) (lf 16912449582) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828646) (lf 53332287332377) (lf 3260675)) (node (node (lf 50029725442067) (lf 14362001486) (lf 50029725442067) (lf 50029725442067)) (lf 68723839311901) (lf 9298167940976408625308) (lf 3227973)) (node (lf 1859747) (lf 4899528713) (lf 8855486620552901755048) (lf 3441021))) (node (node (node (lf 2885787659) (lf 136350046027806) (lf 2885787659) (lf 2885787659)) (lf 106114751766673) (lf 133605092925651) (lf 112434676543674628493180980)) (node (node (lf 10182981059645553156114) (lf 138550679928886) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 66524816023607) (lf 9150593986187843240136) (lf 3326229)) (node (node (lf 8043492070650799079562) (lf 131955757547606) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 139101174472877) (lf 15101272273) (lf 3424599)) (node (lf 127004935774343) (lf 50033081294923) (lf 129207784521898) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 14630469667) (lf 918828891648401546) (lf 918828891648401546)) (lf 92487031319405306755432466) (lf 7852433429) (lf 2039929)) (node (node (lf 30238650327047) (lf 12885540928) (lf 30238650327047) (lf 30238650327047)) (lf 136902151184565) (lf 121510733373595) (lf 3522847)) (node (node (lf 1288046537603203086) (lf 131956428636256) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 680003) (lf 1908965) (lf 3162467)) (node (lf 15637815465) (lf 7315496973) (lf 925803) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 53331750412361) (lf 132506990739664)) (node (node (lf 11879456905) (lf 1597486) (lf 11879456905) (lf 11879456905)) (lf 7852171285) (lf 14430134471) (lf 1711436585126035516)) (node (node (lf 12416393367) (lf 1597541) (lf 12416393367) (lf 12416393367)) (lf 103366643826842) (lf 139103053766861) (lf 3506491)) (node (node (lf 15101075601) (lf 131957099724906) (lf 15101075601) (lf 15101075601)) (lf 56630151028807) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 10603749406) (lf 13745036271623) (lf 13745036271623)) (lf 11142049619144025096206) (lf 1080987069898653840) (lf 134156727894226)) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (lf 101717107957927) (lf 119311441764505) (lf 3350935)) (node (node (lf 50029859659787) (lf 1876046) (lf 50029859659787) (lf 50029859659787)) (lf 106115557187765) (lf 1794263) (lf 3162439)) (node (lf 1417385) (lf 5973286921) (lf 7315742819) (lf 83572547584016))) (node (node (node (lf 5033385995) (lf 12214255651) (lf 5033385995) (lf 5033385995)) (lf 132504104607913) (lf 133605361344659) (lf 136905641320629)) (node (node (lf 954848893111279762) (lf 117660227125306) (lf 954848893111279762) (lf 954848893111279762)) (lf 66524816023577) (lf 9150593986187708924056) (lf 3522841)) (node (node (lf 10478164998020038606868) (lf 14630559834) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 7084401006900703232156) (lf 15101305041) (lf 3391835)) (node (lf 1384489) (lf 129207314784459) (lf 132507057873101) (lf 128652524994576))) (node (node (node (lf 17043571204103) (lf 1335397) (lf 17043571204103) (lf 17043571204103)) (lf 133603213615283) (lf 14832836821) (lf 1693419988130136120)) (node (node (lf 118207768879251) (lf 12885729344) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184537) (lf 990912328639266970) (lf 3309861)) (node (node (lf 12953313437) (lf 15435874405) (lf 12953313437) (lf 12953313437)) (lf 1728707) (lf 7047274595) (lf 3228009)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 876647) (lf 123155503644696)))) (node (node (node (node (lf 4764803079) (lf 15369207836) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 62127843434513) (lf 132506722107568)) (node (node (lf 1204243) (lf 15033172014) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 1777753) (lf 139104127525053)) (node (node (lf 14563877001) (lf 16107044931) (lf 14563877001) (lf 14563877001)) (lf 1548349) (lf 139103322218701) (lf 3375425)) (node (node (lf 1008911880251736208) (lf 133057014022256) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 118210990497927) (lf 132506789404873) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 119857371365406) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622097) (lf 63227757764691) (lf 133605831098546)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (lf 101167352135846) (lf 136903762043081) (lf 3383707)) (node (node (lf 120407060603027) (lf 16241279054) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665309) (lf 1843297) (lf 3162443)) (node (lf 1876141) (lf 14564270279) (lf 130307900334283) (lf 10939924496))) (node (node (node (lf 10403045515) (lf 12885426211) (lf 10403045515) (lf 10403045515)) (lf 1080969475564863656) (lf 1744981) (lf 139104933028053)) (node (node (lf 47830433718291) (lf 15369453626) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297269) (lf 1558296054712647706) (lf 3391773)) (node (node (lf 14832345243) (lf 131956025983066) (lf 14832345243) (lf 14832345243)) (lf 1441187618913452080) (lf 8634112179769926238370) (lf 3244381)) (node (lf 7046832169) (lf 1053954476615417994) (lf 130307900154029) (lf 138548129792016))) (node (node (node (lf 43433863553039) (lf 16107044899) (lf 43433863553039) (lf 43433863553039)) (lf 133603213598867) (lf 16443416725) (lf 136905641107641)) (node (node (lf 100615985488019) (lf 131954281152576) (lf 100615985488019) (lf 100615985488019)) (lf 9150418326558640242840) (lf 68725987057755) (lf 3506479)) (node (node (lf 15100797081) (lf 16108003440) (lf 15100797081) (lf 15100797081)) (lf 1646787) (lf 6912794663) (lf 3244397)) (node (lf 129205167038635) (lf 14832738445) (lf 843823) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ae3e98243113d 0x90e121824d1125 0x90c3e082410f8d 0x26b62f989388487) (w 0x263a4d7c3c30721 0x17fc454498f935a 0x1b924c7c98f0be2 0x26b638f86e58f6a)) (q (w 0xd8a4d8c7b50e3d 0x12cc3ff49b3935a 0x5a24dac9a112de 0x2e418b49b78272) (w 0x1c9e35e87269373 0x1aec39249bb86ca 0xc5a4dec6ed06ca 0x1e7c3ce49bf824a))) (q (q (w 0x19d44e1c7231383 0xf0c26b49c586ca 0x27262ae8588938f 0xe424e5c5f112d5) (w 0x1e7c3b349cd8982 0x151c4e8c79d139f 0x1d8a4eac67713a7 0x27660b689d78dca)) (q (w 0x1d8a4edc7b50f31 0x275c2a349dd8f6a 0x27863da871093bf 0x1d8437b49e38ec6) (w 0x27961be81b10e66 0x25ba4f3c9df02d1 0x276c38449cb9396 0xdd41bc85c693b7)))) (q (q (q (w 0x27ae0f585b293d3 0x19da4f6c3f1135d 0x1af437749ef93a2 0x27ce13d831493e3) (w 0x20924fac24106c9 0xb024fbc95f0a02 0x109c2a349f981b6 0x23fc2f888fa93f7)) (q (w 0x27fe09c816a93fb 0x1fcc2808175102d 0x151425284b3128a 0x9fc00c49458a8e) (w 0x1e943814a01835a 0x280e151866c8e07 0x5b24dfc31f137d 0xa641404a0581c6))) (q (q (w 0x86410e86a2940f 0x282e4f0871e9413 0x185a506c6e902d9 0x130c3434a0f8baa) (w 0x284e329863a9423 0x28561b189ad02d9 0x1d9250bc2ed0385 0x151450cc7ab0f5a)) (q (w 0x28761a383169437 0x2436486886d0031 0x1c9450fc76b0ed1 0x1c2a511c5451443) (w 0x275c2a246b98d72 0x1c820b3c167144b 0xd8c513c7ab0f5a 0x4fc0a180189453))))) (q (q (q (q (w 0x50e3da8754827f 0x1eb43894a2b8ec6 0x2362517c6e7145b 0x4fe469885d027e) (w 0x21c648888710031 0x4fc0a2813d0282 0x28c60a187a8827f 0x62519ca2306c5)) (q (w 0x6251ac88d125a 0x62430c8ed10c2 0x6243ac875122a 0xe4242ec8d310ba) (w 0x285a28fc51f0a3a 0x12dc4e64a1785e6 0x28de5108362939b 0x19da51cc7b50e11))) (q (q (w 0x28e438f4a3b9386 0x28fe35d870c947b 0x29062b885730d41 0x1ba4521c79f0e9d) (w 0x1d2a523c489148b 0x292e3cc8a498f6a 0x62526c6b90dd1 0x1c0245bc8b710b2)) (q (w 0xb3c4a847018d7a 0xe42527c8f11176 0x12944664a518a2e 0x1d8a529c8bf1176) (w 0x15142448a559492 0x29663d687aa94af 0x1a12376c6bb0dd9 0x7ac0e14a5b8986)))) (q (q (q (w 0x1d2e4d8874a94bb 0x22fc47a82cf12e5 0x1aec3b4854494bf 0x216419c8a168d77) (w 0x1c123b4c8b11186 0x1ac637a826f0d62 0x21664a5886d0385 0xc52436c72b06f9)) (q (w 0x1a8a4a5c1ab035a 0x285c530c5710ae6 0x22340e1494b9296 0x17cc41d488d9316) (w 0x1adc37c4a179096 0x194c34246b78362 0xd9c10b83148df3 0x195c52e4a638672))) (q (q (w 0x6a434286870ae6 0x29962b9863894bb 0x299e18b80610629 0xc5a534c6530c71) (w 0x15742e44a6b84ce 0x1d0e3da874294db 0x1d34537c7ad0ead 0x26542ce89a294e3)) (q (w 0x29d622184de94e7 0x10b448489370a3d 0x29e6329868094ef 0x1c2e385879f1419) (w 0x29ee452859d1151 0x226c53eca4702d9 0x17c44904a7f905e 0x17f441d45f19236)))))) (q (q (q (q (q (w 0x17e44244a81908e 0xc844154a839076 0xcbc4574a858646 0x18044774a879016) (w 0x164a545c8931513 0x5b2546c37306f2 0x225c00c4a8f937a 0x17f44a64a9190aa)) (q (w 0x21a400c494d925e 0xa7406c48699212 0x206c09689549527 0x15b42b98636952b) (w 0x7560d481d4952f 0x16c254cc1eb0c3d 0x2a6e30e8619078a 0x2a7619b82710629))) (q (q (w 0x2a7e2b785730d05 0x3d607a82790581 0x2a861e183c70c3d 0x265e4cb85fb1151) (w 0x265c2fa85ef114d 0x18c2e58562932f 0x12944564aa38026 0x17ec4b64aa59136)) (q (w 0x2552553c89f12db 0x2aa640d89750a06 0x2aae10c82230b95 0xbfa3bec7b50ef9) (w 0xd92556c1b7037a 0x1e7c3c64aaf847e 0x1e263da87888f1b 0x972558c5d10c31)))) (q (q (q (w 0x289c1b04ab383da 0x17ae2b885ea956b 0x2ade14c82a1062d 0x1bc455cc7a50d51) (w 0x19da55dc1b1000a 0x12cc33b46458c8a 0x2afe321884e957b 0x18723c5c7ad0f15)) (q (w 0xb443fb4ac18472 0xaac4b98a5f02fa 0x2afe55f88509587 0x1aa635586a90009) (w 0xac22a4c4b30a91 0x19e2355c6bf0e12 0x200a35fc2b313b6 0xc2a4edc2cd059e))) (q (q (w 0xd641b34a0b9416 0x23a40fd88ac958b 0x223c1678892958f 0x1af635e87189593) (w 0x158238cc2d11579 0x1ea22b0c1af0ada 0x14343484abd93c2 0x18403185ce9597)) (q (w 0x2b3e1678364959b 0x14a2568c5d50b91 0xc7c3524ad388f6 0x17543504ad58c82) (w 0x23b4167892895af 0x29462898a5091db 0x1a8256cc29f0d49 0xc2256dc6a7054a))))) (q (q (q (q (w 0x11d422d4add84d2 0x2b86170836695bf 0x1a9a571c59f0c2d 0x1e943a24ae588f6) (w 0x1cfa573c72b0e8b 0x190c4a1473f8f4a 0x2bae19e86a495d3 0x90c454823f0fb1)) (q (w 0x2bb616889028487 0x16c2577c4770721 0x2bc630b861d03de 0xe42579c21f06ad) (w 0x6dc1804af58992 0x2be6239839095ef 0x1a0434382a30cd5 0x2bf6255867695f7))) (q (q (w 0x6dc1314aff8c86 0xa6417d426384ca 0x1a140f985ae84cb 0x190433a4b018d02) (w 0xb040f381d49607 0x1fbc3f28018960b 0x1455c872a8fcb 0xa94336472b86fa)) (q (w 0x6cc00c47ef8d3a 0x2ae621683908367 0x2c1e340857315f5 0xc72584c27b0589) (w 0x11e43504b0b84f6 0x1a74152835a961b 0x157e2b6855e961f 0x150a588c3bf0749)))) (q (q (q (w 0xe2c2964b13946e 0x79c0e1452b8a56 0xb0416282a103fe 0x14b613d8317063a) (w 0x1a0258ac47b0c6d 0x1a1258bc5ad097e 0x6c258cc68103e6 0xffc04e46b18d62)) (q (w 0x275c2a143ff87f2 0x5a258ec1691637 0x9ec31f4b1f81ca 0x2c8e3d686e69643) (w 0xe601c82d90225 0xb661e783d30e55 0xf3e1e283bd0b21 0xc2a1e9c55d0c6d))) (q (q (w 0x28be0958b1f145e 0xd82385c70b0561 0x18cc3344b25865e 0x28ec1b04b27853e) (w 0x5260a483169477 0x14ec45e84431175 0x95c30c4b298a72 0x2cb62ce861e9657)) (q (w 0x1224597ca550a8d 0x2c8e59187569663 0x2cce09c84e1136e 0x19e411c85950c3d) (w 0x2bd259ac2d706ca 0x10a455c4af5898a 0xf4409684e09573 0xa7c1528314966f))))))) (q (q (q (q (q (q (w 0x2cee4ef816a9673 0x291a59ec12b02d1 0x2cfe58f80e5094e 0x150a5a0c4ff09c1) (w 0x2d0e26f8a2b9456 0x1d6c313876b0f1d 0x1ad438e8740968b 0x18e23a0c00507aa)) (q (w 0x1a6c2f64b4784f6 0x6dc0f283190c3e 0x2d2614f81d30502 0x70c34385dd0cd9) (w 0xa7c5a481cd056e 0x11642c586370c7e 0x2c441c383c1077a 0x2d262ae85c9074a))) (q (q (w 0x70c5a5c5d90b65 0x2d2a5a6c65d0caa 0x9cc15b81c30d0a 0x2d3431b863908e2) (w 0x22a25a5c1eb0722 0x2d2c2cf8b4f8be6 0x16242c981eb03a6 0x157444b88a310aa)) (q (w 0x224c56483609697 0x14b418c833b063e 0x4e409688911016 0x1ed439087551682) (w 0x1a443d587a90f5a 0x196445688af09fe 0x227c1c886410caa 0xe7424d882f0c6e)))) (q (q (q (w 0x2d2429d84970a66 0x174444c889d1696 0xf341ed83d900c6 0x228c42a85cf0b92) (w 0x14b6007855d112e 0x18fc101865d0501 0x21542ae852d0c6e 0x28fc3a84b49801e)) (q (w 0x2d2e18b8890947f 0xac25a8c5fd1149 0x2d4e0b48a4d949a 0x2d5645285fd1131) (w 0x1d3e3a789cf0a85 0x5b24e7c57f0569 0x2d5e2438a45948a 0x291e0798a4702d1))) (q (q (w 0x2c2a5a4cb4916a9 0x16842c54b598406 0x17b45aec1cd16b7 0x80432e86590386) (w 0x21542ae852d0c6e 0x151a296c38b1146 0x14b45aa4b5f882e 0x3944f3452d9692)) (q (w 0x2d862ae8b549693 0x1eac3d687650a85 0x2d8e27f86910f57 0x173c500821d0409) (w 0x225c2968b610c7e 0x7ac5a64b6190aa 0x14dc1d285890b26 0x16fc31b83dd16aa))))) (q (q (q (q (w 0x228c42a852d16c2 0x202a296c38b112e 0xb9c1614b61868e 0x1cd41be4b658396) (w 0x2d9e09281688e6b 0x2d6a5b4c4f90a85 0x73e0e185ed039e 0x16245adc0330b15)) (q (w 0x19640e781b7169a 0xe2c2ae86370cba 0x228c42a852d16aa 0x150c4ee87088a5b) (w 0x289c34b47098562 0x289e209854493bb 0x2cc25a6ca190d21 0x1dac3a84b6b81d2))) (q (q (w 0x2db61018a008ea3 0x2dbe140800f0409 0x2dc63b687271649 0x224a387c7290e1d) (w 0x2dc42a14b738646 0x2dd6192830896e3 0x9725bbc51f0d49 0x1c3c15a4b798326)) (q (w 0x2df620d854496f7 0x2dfe2a289d702d5 0xafc160802f03a9 0xe442eb898e9703) (w 0x2e0e45188970a5a 0xcc0e68b6d16dd 0x19b42d285890b16 0x18fc2e7829f0386)))) (q (q (q (w 0x177c5c1855d0c6e 0x14b41c883f50bb6 0x14b644b88a310aa 0x5a250dca1b0d2d) (w 0x65c4494b6d81e6 0x64c3f34b6f8f82 0x1ccc3b087929707 0x121a327c37d0c9e)) (q (w 0xb8415f4b859486 0x162c0f38686970f 0x8142e74b898b4a 0x195c13986389717) (w 0x22a42f98898971b 0x1cbe397837c971f 0x13725c8c7630a85 0xcc1d24b939456))) (q (q (w 0x164a5cac5890b16 0x1a024f5c58913d6 0xf745c54b978b3a 0xe940e985929717) (w 0x9cc13b8b8b000e 0x15745ca85a10386 0x114422784750c72 0x2e3c2ec85d70722)) (q (w 0x14b444b88a310aa 0x1a82296cb550aba 0x2a1c4494b8b8ca6 0x2e6e0f585ae9733) (w 0x2e7632b82730c75 0x13825cfc6410d21 0x1ccc1be4ba18272 0x18fc14f866c8e67)))))) (q (q (q (q (q (w 0xb5c1b04ba38c6e 0x2e9e4e88672974b 0x1a8c27c86410a82 0x1bbc0b64ba98d4e) (w 0x1a12377c72901b6 0x2d844484bab8aa2 0x18725b0c139025a 0x2b9c1be4bad842e)) (q (w 0x1d6e3b5875a95cf 0x26c61b089b10ea9 0x1a825d7c0f30561 0x278c1844bb18a26) (w 0x171c03283dc93c7 0x270c1b04bb38b92 0x196428e86a0976b 0x13fc35088ae976f))) (q (q (w 0xc7c1b34bb989f2 0x2ef619d83169777 0xf725dfc51f0d41 0x2f061c580650a62) (w 0x2f0e18782190409 0x90a5e0c8971781 0xd8c58f859d1706 0x1ed43d6871f0dce)) (q (w 0xc8c18687110e26 0xd9c44888930272 0x19f40e1821703fe 0x226c5ca882f0b4a) (w 0x22bc5d185330a6a 0xf5c1f9889d0d4e 0x225c4518bc10722 0x18dc14f826703f2)))) (q (q (q (w 0x18fc2e380651786 0x14b45aa8a6d0aba 0x1654339430d90aa 0x22b444b8b95154a) (w 0x1c4e20985468e23 0x1e7c10b87670c3a 0x1c442d0879d0386 0xf7429b8b95154a)) (q (w 0x19414f88971146 0xe2c32a8b8f10aa 0x18fc31b8641113e 0x14b42ae85c714da) (w 0x1a523cec30d16aa 0x224c1918307157a 0x85c0ff83671122 0x21542d2867d0386))) (q (q (w 0x99c32081f91146 0x9f40e94abd853e 0xcc24980191712 0x2af42c4858b172a) (w 0x1a9c4578ba309fe 0x18fc0328bc30c6e 0xc3444f885514da 0xe441eb889d07e6)) (q (w 0x171c45188970f3a 0xc365aa852d0aba 0x28ea3cec59d0c2d 0x1f45b7485585ae) (w 0x1b9c34a816b150e 0x1d5c3da87ad0f52 0x202c09684df0eaa 0x1f40b54755915e))))) (q (q (q (q (w 0xb0401782be8eaf 0x2af603e87c08f6b 0x15825b7c2e50d09 0x2dc549456186f2) (w 0x157e0d7855e816f 0x74a142c1ad0509 0xddc22c41d38352 0x19a62b9866888b3)) (q (w 0x158a335c5730cd5 0xdcc1d24563835e 0xa0e0d68282874b 0x81222ec37708b9) (w 0x6ac10342058356 0xf761ba83dc840f 0xe9a22dc37708b5 0x15cc33343a786e6))) (q (q (w 0xa060d682808ccf 0x19b2501c5731405 0x15c42f4466d8ae6 0xf7e1ba83de8bd3) (w 0x16ba4f6c37513d9 0x15bc2d945af8ade 0x17b62b885ec8b67 0x281a2d8c56f0b61)) (q (w 0xd741214a07835a 0x2a4e1bb8ade8487 0x2c9a56fc3731621 0x11ec3f74b118ae6) (w 0x166e2b3859a8fdf 0x19421eac36d07a9 0x15ac32646518ad6 0x9be0d2826e8c9b)))) (q (q (q (w 0x174a136c1a504d9 0xdbc22645d38ad2 0x112e1b7844a889b 0xe6a0e4c1a10391) (w 0x69c2ad439b86d6 0x156e1718768834f 0x1d023b4c0f916c9 0x6bc551474186da)) (q (w 0xb661b682d89547 0x73a593c4a716d5 0x1acc00241cf8016 0x1ad635a80048d67) (w 0x12356c6ad0009 0x1bc40d840058d5e 0x1bc637981b08d5f 0x6c2379c6f50361))) (q (q (w 0x1cb41be41b18dee 0xdf6398837c8deb 0x1b7a1ddc73d0775 0x1e7c36946df8f5a) (w 0x1b1e3c386c68da7 0x1b8236ac76b0da9 0x1ca436446e18ed6 0x1b5e39486d68d93)) (q (w 0x1dba371c7290dc5 0x1e9439b46f78f4a 0x1bc63d386f08e53 0x1dda37ac7a70de9) (w 0x1e5c356472d8f2e 0x1cbe3cb872e8d5b 0x12360c7850d81 0x1e1437940058f0a)))))))) (q (q (q (q (q (q (q (w 0xdf63c2837c8de7 0x1cca359c7610d65 0x1c7436747318ec2 0x1b6e38e86da8d9f) (w 0x6235ac71d0d69 0x6d400c41a98352 0x6be0d78018836b 0x620d5c1ab0031)) (q (w 0x218c00c41ad835a 0x1cce43b80188e3b 0x6239bc82d0031 0x221400c473d90f6) (w 0x1dae44080188ec3 0x623b7c8890031 0x1efc00c477790fa 0x2e00581c28033))) (q (q (w 0x70a008c0110385 0x21940e14015802a 0x15941b881a68387 0xdc61bc855e834f) (w 0x2c422afc56d0ac5 0x15cc3f7456388ea 0x6be1bc81ae8f0b 0x1cca1b4c3690e39)) (q (w 0x24640e1471d922e 0x1cce41c87368387 0x1d8239bc91b0e79 0x24843b5473d924a) (w 0x1dae494876e8ec3 0x623b7c91d0eed 0xcf44a540198f96 0x1e1e0308aa28eef)))) (q (q (q (w 0x11620e7c571039d 0x1e5e06181ad0746 0xa8c35382190029 0x74c160867d1406) (w 0xe9431c859303d6 0x116400480bd0186 0x2e541ee838b07e6 0x171c03285330a62)) (q (w 0xc345aa855d14da 0x1e7e45188970a5a 0x187a3d2ca2d0611 0x17ac11081b70b62) (w 0x1e9e0988b748b63 0x6b23d6c2b9140d 0xd823dfc0110016 0x30c31c47cb8642))) (q (q (w 0xff430e47ef88b2 0x218e2f08bbe905b 0x53a432c061040d 0x81a43bc31700c2) (w 0x21ee18e83170432 0x5aa43ec72706c5 0x1acc38348819646 0x19dc5258486910b)) (q (w 0x1e963d286e69113 0x245e37489c10cf1 0x2c52492c12d16d9 0x11d431f494b88e6) (w 0x17e44534aa38c72 0x187c11085ea9623 0x17e444c4b158c2e 0x2d9659184e296ab))))) (q (q (q (q (w 0x5b407880ed0d69 0x1e7c5aa88a696d7 0x27764ee83628f3f 0x2aca5aac0bd08b1) (w 0x185c3438ab38442 0xd8a5bac59d165a 0x270c33c4b838472 0x8e42ca89c386ca)) (q (w 0x2a425dfc61d0c2e 0x2f0600880150016 0x99c5e1c43b0c75 0x2f1e0e28590978b) (w 0x2c2416081cd0601 0x2f2e0968b1e9793 0x6540c787e71016 0x9f407f82c0979b))) (q (q (w 0x1a0c2c182be81ff 0x174411c89dc979f 0x27762ce86170c3e 0x2e1637484ab1709) (w 0x2eea5e8c33d0d4d 0x2efc4cb4bbb858e 0xc8c0a2889097a7 0x2f5659283611016)) (q (w 0x1a525ebc6410c6d 0x112416c4bd994b2 0x2f7626f84e117b7 0x121a5efc5d10d21) (w 0x12ac07284df14e2 0x2f643734be18886 0x2226074888897b3 0x228c17782f51781)))) (q (q (q (w 0x2c7c59184de97c7 0x65441787e7025a 0x176430e4be58306 0x28a6514869497cf) (w 0x2fa63218503065e 0x2fae2e7821d0bd9 0x2f345c2c0e51709 0x1f9c0c1882f0886)) (q (w 0x3a42434bcd832a 0x2226168888897db 0x2fbe25580e516ad 0xb625f8c5d51765) (w 0x102424580f101da 0x1ba45378a4309c6 0x1f4096816b0dce 0x6243e0882f1016))) (q (q (w 0x12a43f3819302fe 0x12a642988a10956 0x290c27184090909 0x5ac37386e914de) (w 0x20bc405807d025a 0x64c0bf81890f82 0x394243417f8952 0x14d4524882f0327)) (q (w 0xb5c32186770f32 0xd8456a867697e7 0x1d4c52487270f32 0x39429a882e97eb) (w 0x2fcc4578bf5090e 0x12a40bf87e705ae 0x22642218bcd1126 0x174c398878082ff)))))) (q (q (q (q (q (w 0x226a3c0c2130953 0x153422f817f0a66 0x228c1c8879f1156 0x1f40b6417f912e) (w 0x2fce3ba859a979b 0x5fc4564bf58de2 0x2fde03e8bee82ff 0x5fe0bf85311139)) (q (w 0x1b944e0871f1669 0xa845e04bf98dd2 0x1a1435086a50bba 0x2fee451865f1632) (w 0x63c405850317c9 0x140c4ee8b5097cb 0x2ff6457880b150e 0x2292559cab30c2d))) (q (q (w 0x2ff40c685fd16ea 0x110c5c78be51126 0x22bc29985531136 0x5fc262854d17f6) (w 0x227444b88a30722 0x2c4444c879f1156 0x1a820bfc5311132 0x176430c4b758cbe)) (q (w 0x4b428184de971f 0x2fee15286a697cb 0x6243e08bf70fcd 0x140c3aa4bf7831a) (w 0x1d56405868b0c86 0x2b5c5fec2a50cd1 0x22a445385e10d4e 0x1d5445785f30bf2)))) (q (q (q (w 0x226c417844317ee 0xe2c2a685330a6a 0x22ac456889902fe 0x13725ffc89d0f3e) (w 0x165430b4b45968a 0x30063ac89c10ce6 0x2ff63508bfd0d4d 0x171a601c53b105d)) (q (w 0x2e0c30c4c0587e6 0x1c9450f8546980f 0x2f02605cc071813 0x104c6054bc19146) (w 0x224c5e085a10c2e 0x196c18f835106aa 0x13e42f08bb90d4e 0x112a5dcc5011016))) (q (q (w 0x196c5e04c0b95ce 0x2bc430b8ad70b42 0x17241f883f303fe 0x228c44b8bb30b8e) (w 0x96421a4c0d8a5a 0x303e2d086190c2e 0x1d9424284050a81 0x30463ac8a6f1486)) (q (w 0x10242a08a550909 0x304660884dd0806 0xe2c1aa8c0f1781 0x78c2cd4c0f8cca) (w 0x1a8c5b08c029827 0x1d8c3c486270c82 0x100c2e385410ab2 0x229c26e84df079a))))) (q (q (q (q (w 0x2cac5e04c158bf2 0x30662218c10982f 0x306e29185250721 0x2d844058c1d8d4e) (w 0x2d864518897025a 0x138460fc40d02d5 0x17e445385d516c2 0x1db44f885f31152)) (q (w 0x300c5b0c7630286 0x171c1e684dc9843 0x308e186855d0876 0x1874612c21f0d4d) (w 0xf641f883f3040a 0x2ecc60685c90b8e 0x22a4453855d0a5a 0x17f42f985f9114a))) (q (q (w 0x2c32606c899112e 0x94c5e04b0d88ee 0x1a42614c259184f 0x84c2e94c2b94b2) (w 0x2f722e9c6910d2a 0x16225eec16b0042 0x30be1ce8c2d8b3e 0x1a8c12e81bd0cd1)) (q (w 0x26c0f28161030e 0x186430b85910a52 0xe1c1ce859f17fa 0x14fc2a28c21070a) (w 0x2294552862309b2 0x22b425987e70bfa 0x17e445388af0baa 0x4b444084e09863)))) (q (q (q (w 0x6140bd880b105e 0x100c203841d0f82 0x1f9c2f988a91862 0x18a2440c8ad0966) (w 0x2f744db4c318ab2 0x307c5a04bdd8272 0xd0c1738bc0983f 0x9b418b82c1050e)) (q (w 0x202c35a80ef111e 0x4dc06d889104ce 0x2f743148125025a 0x50c3c4816b02da) (w 0x174c3d987a913e2 0x2d14224853b105e 0x1dfc3828771034e 0x1cbc1be87310e6a))) (q (q (w 0x22842018407082a 0x17f42fc8853112a 0x5d40be8b98968b 0x12741c984109733) (w 0x18ac06d843b09b6 0xc5c03e826702da 0x4b440581850f82 0x2f7460f8891024a)) (q (w 0x1a5418f8b99105e 0x1d0c0a1878914b2 0x1db43b1876513e2 0x1a2c3218b450a8a) (w 0x17cc42988a11102 0x2a9425684b1093e 0x136e45684b30fce 0x79401780fd03a5))))))) (q (q (q (q (q (q (w 0x30841ce83cf093a 0x229c2ea86190c2e 0x22062fe88a50bf2 0x2294440859f1841) (w 0x5f412e48818bfa 0x20bc0f7821702f6 0x2d8430e86170b96 0x12dc5fe83f907e6)) (q (w 0x225c44084c1139a 0x305421d86231146 0x22a42ea87630286 0x17e445384db0be6) (w 0x2af40b644b7915e 0x14ec06d842f105e 0xe742cf849d0c2e 0x175461085fd114a))) (q (q (w 0x27c42fc88a7115e 0x271c57144c18eda 0x12dc2608b0d09ae 0x1d8c0a18c150876) (w 0x22bc2ea84db0a7e 0x17e445385f31152 0x226c2a185fd114a 0x2fca25bc4db1832)) (q (w 0x19dc22081e30dea 0x50c4e084dd0ce6 0x1372260c7a90f5e 0x1dfc600872f0882) (w 0x130434885d30ba2 0x104c2018417082a 0x130632185f90bfa 0x1e0c2cd837b0ba5)))) (q (q (q (w 0x78c14786b70ef6 0x1a5433986770426 0x1d9c52c89c10d22 0x13043c1c5410eca) (w 0x225445084b70c86 0x17cc45488ad10a6 0x12de26d85f90bfa 0x1a843538387181d)) (q (w 0x229445385d517fa 0x22bc40585fd0bf2 0x12dc27c84ff0a02 0x14fc31185f31152) (w 0x13062ae8c2e896f 0x22ac29684db96a2 0x185a3d7c5f9114e 0x2292440c3c1077a))) (q (q (w 0x22bc2fe8c0d0982 0x17e44538b4f09b2 0x271e25b88ab154a 0x2af630e83c50c31) (w 0x48a5a2c32d0361 0x9dc31c8a03054e 0x164c1028bc10056 0xe8c07d82170b42)) (q (w 0x1154548861d0c2e 0xc341ec838b07e2 0x157426085c71766 0x1a2c2fe88a514da) (w 0x17e445387af138e 0x2a9424f84d9112e 0x12cc3f384b71156 0x224a4e3cb4f115a))))) (q (q (q (q (w 0x96c30f4b6186ca 0x22945158c229733 0x22ac4e387af0bfa 0x136c2f988a9096e) (w 0x12dc2f988a91156 0x15745d144db9622 0x14b41c38b510f5f 0x12dc45588a30baa)) (q (w 0x304421d85f31152 0x2c444e384db1136 0x17f42ae88a497bb 0x225c18683851766) (w 0x304421d88ab09b2 0x136c44d8bdd1622 0x171a26dc9c7096e 0x113c31b4bdd8aba))) (q (q (w 0x15745f84bf38cb2 0x22945dc85f9114e 0x22a445584d9112e 0x22bc25b89c70be6) (w 0x12de2fe84db09fe 0xb0a26dc65b0c71 0x39441749c7839a 0x2ee60c381770fce)) (q (w 0x185c30c8c290869 0x16545fe83870716 0x1a8432082a50ce6 0x6c25f8c8ad0d4e) (w 0xd94143832b05aa 0x9644498bc106c6 0x214c450823904b6 0x1224056844c8657)))) (q (q (q (w 0x167c4e440ad890a 0xfd41ef4c018a5a 0x303e1f38546981b 0xe442d088811391) (w 0xa9432c83d71782 0x1a845368bdd0432 0x228c44b85d50d4e 0x151c2038b6a9823)) (q (w 0x27c43b38539105e 0x2a443a98a430092 0x1cd421d8457090a 0xea41c983a11746) (w 0x228c2968c01070e 0x226c42988951142 0x229c608855d154a 0x2b9c056452d8bf2))) (q (q (w 0xc32573c405082e 0x228c44b839108a2 0x115c1d08a90982b 0xe1c2cf8ba31392) (w 0x2f7403283d7182a 0x22bc284852d14da 0x13e4451855d1822 0xcaa296c5f9114e)) (q (w 0x107430e87c104a6 0x1d7c28785470826 0x2254450872f0e62 0x1c9c50f8b5f181e) (w 0x17545f887a30f42 0x13e429f88ad115e 0x304c33b432b954a 0xab4136450f8ce6)))))) (q (q (q (q (q (w 0x96c449832306ca 0x9b23afc2890472 0xa241568bb916e6 0xc8c5ea8b4a855b) (w 0x62c4494b4b863e 0x111c13382ad1696 0x10743e084850912 0x151c286880b080a)) (q (w 0x296450f86290d26 0x1e843938a490f12 0x143c3d187990f36 0x1dd43b88707034e) (w 0x225445086f50e62 0x174432185090c06 0x16fc27b42ad8bf2 0x224438881451697))) (q (q (w 0x1a4c5dc88930646 0x1d943b38a591382 0x2a942a385d11136 0x226c24284890876) (w 0x105c1ca8b2f154a 0x226c27c82ad0752 0x22b44558643154a 0x14b4195850d1016)) (q (w 0x22942fc88a7113a 0x18a2156c4b70bfa 0x1c9c3c483630ebe 0x69c44987a30f32) (w 0x1dc4383825b0ce6 0x1f042ca8239088e 0x187424284890e62 0x101420b841d0c2e)))) (q (q (q (w 0x17e444a88a10826 0x143a383c6430a12 0x228437a877513a6 0x1d7e3218603112a) (w 0xb0438882671861 0x36c44d8bb91592 0x190c5528677058e 0x1d9c3c489c1115a)) (q (w 0x122455285470ec6 0x1c1c3af83a9072a 0x22ac2848aa51136 0xcac286880b115a) (w 0x17e4453889d0a5a 0xab425b85fd114a 0x1bd43ba850e855b 0x1c1e3898616872b))) (q (q (w 0x1d9c3cc8b5f0729 0x190c1568a431492 0x14b4455832b0a12 0x2a9445688951142) (w 0x229c2fe88a50c06 0xab625b889d0bf2 0x22bc2ea8c1117f9 0x229c156845f0a0a)) (q (w 0x22742fe88a50bf2 0x1622156c4f9096e 0x2d3a195c6270ab2 0x130418642ad855a) (w 0xf5c2e3452d88a6 0x14dc44e47138bae 0xab615684b70ebf 0xcb4349820f06c5))))) (q (q (q (q (w 0x1e6c52c85d28ee3 0x190c39783950efe 0x143c396877e8eeb 0x292452c87990ba6) (w 0x1dd421f84850e9a 0x17f42028417082a 0x190c3c186430bf2 0x309a21fc5f90bfa)) (q (w 0x283c30e87c10b42 0x287c2a08413083a 0x2fc45fe86650f42 0x10fc45785d515ae) (w 0x17f42fc88a5114e 0x22b442988951142 0x226c31188a90a7e 0x305a2e9c2ad0be6))) (q (q (w 0x87c58988930696 0x1ad2396c239063e 0x111c049807900ea 0x1dec35b832b00d6) (w 0x19dc287828703c6 0x2ea435186410cd2 0x1b243c489c10e5a 0x1f043b687630ece)) (q (w 0x8e4209842f0a82 0x220455e880b141e 0x294428d83a90b3e 0x229c45785d50a26) (w 0x17f42fc843f114a 0x225445088a3112e 0x12dc44e88ad10a6 0xab42f988a91136)))) (q (q (q (w 0x2b9a03ac5d30c46 0x105c2fe83951496 0x1adc3bd4079882a 0x143c109828f03c6) (w 0x1a4434a86730cee 0x1d345248a590f32 0x117c3d7843b090a 0x105c20285fd00f2)) (q (w 0x19243a78ae680f3 0x2284451841500f2 0x226c4568853112a 0x17e44538c11115e) (w 0x22ac15685f31152 0x22742fe88a500ea 0xea45fa4079896e 0x1c44109828f03c6))) (q (q (w 0x1a4434a86730cee 0x229445688531142 0x2f741eb8c14851f 0xcae4e48c010b3e) (w 0x1214147843b17ad 0x1d9c5248a591382 0x22bc2a087630eca 0x157444d8c1100f2)) (q (w 0x17e4453832b0726 0x1d445585fd114a 0x227415685f31152 0x1d3c2424079896e) (w 0x2202147c3930876 0xa3c3d7830d0baa 0x157419580791296 0x17f42fc88a5114e))))))))) (q (q (q (q (q (q (q (q (w 0x17cc454889b1146 0x227403a88ab055a 0x1d625b875f096e 0x1e61b08a210a85) (w 0x228c3d783870619 0x227429b8aa4851f 0x48a03ac075096e 0x1bec0e442ad816e)) (q (w 0x164c1e0858a8393 0x13dc09289e68657 0xea619e8318872b 0x2c4a0e4c6b30391) (w 0x14342a1443f8642 0x12de34c863688bf 0x15745ee83f31765 0x174e51281688a27))) (q (q (w 0x1bee1e183c7141d 0x1c4632d82770c71 0x1cb610181410631 0x5e60bc8bf7105d) (w 0x74c31c82a30581 0x176405e80c3002a 0x116430f81e50066 0x167c19589c91766)) (q (w 0x228c44b855d051e 0x2ffa147c387070a 0x5e43aa475f8a62 0x110c03a889f115a) (w 0x14c4417889d1136 0x227c45788ab0a6a 0xa3c58a417980ea 0x10b42988b510b3e)))) (q (q (q (w 0x227c0bc879f070a 0x7fc2f6417980ea 0x5e60bc8b4e851f 0xa3e2e7828f0b8d) (w 0xce43aac1ff0631 0x227c29981788eeb 0x167c58a417980ea 0x17845fe477b870a)) (q (w 0x2ecc2cf85608eff 0x229c5a785d5141e 0x1d7c1c285530bf2 0x227c0bc88970a62) (w 0x9ec15f475f80ea 0x229c2cf8a0e8f07 0x1e6e2fe85f9114a 0x1d7c3cf8179085a))) (q (q (w 0x1d65a78075113e 0x5e62f9879b1151 0x2ac23afc539105d 0x29641b186970472) (w 0x15143b687650e4e 0xe423cdc9dd0826 0x1e6a28cc5190a2a 0x169c507479b8b3a)) (q (w 0x22b6209841b1152 0xd9a3afc75f1139 0xcc0e949d385ca 0x1a124eec58b0b12) (w 0xb1c1b24ab1893e 0x7b461384349593 0x1a0a573c6190c2e 0x169c1c84b5f858e))))) (q (q (q (q (w 0x12fc25a839096e7 0x16441c98b3e9753 0xbe40f381250fce 0x17642df8bc109ee) (w 0xe2c23a8b9515ce 0x2bec3438663070e 0x228c44b859d172e 0x1d7c5a7889b113e)) (q (w 0x2cfe44e853700ea 0x2ece2c483bf1729 0x1a0c44987271591 0x151c23c825b0eda) (w 0x104c1e189ed086a 0x16fc30c86170472 0x227c03a88a307ae 0x131c1c84ac9893e))) (q (q (w 0x3943f38bb9899a 0x101c30b85d714fe 0x228c44b8413080a 0x167424f889b02ca) (w 0x1f9c0928b4897ab 0x127c23884c709ee 0x2f5e14f866a9693 0x223c17586830582)) (q (w 0x36c07280f30fce 0x10ec597848697e3 0x226c5a48bf1072a 0x2f542ce849f0a6e) (w 0x225c2ce8bb31592 0x2d3c29b8075113e 0x2d443af889d167e 0x10142038a7e872b)))) (q (q (q (w 0x2ea43f3889b01ca 0x146457d84cd093e 0x224c3cd8a870a2a 0x187c3e083fd04b6) (w 0x225c209841d0c2e 0x13e445781651146 0x2bea28ac0750b3a 0x14662ce8b9708f6)) (q (w 0x8e41638be316c1 0xe443208aa10d06 0x17441fe85d90d22 0x11dc27c88a3112e) (w 0x11dc1fc89ae94ff 0x26bc53f8616935f 0x1db43b2872714b2 0x145428c849f0a82))) (q (q (w 0x22bc45188970b3a 0x2bea28ac07509f2 0x2d4228cc3870b4e 0x175c30b45158a2a) (w 0x227c28a8b4e94ff 0xe5644e875f072a 0x87c28ac1ed1781 0x1a9c30c86610d0e)) (q (w 0x1d7e2ea8ad70b3a 0x1774543caab0d4d 0x1d43af8b4e9593 0x1db443e8892965f) (w 0x104c5e085471656 0x198418f8239043e 0x167435386190c2e 0x21f624f85d515ae)))))) (q (q (q (q (q (w 0x2cbe03a8b2f169e 0x2d4259fc2f70d0d 0x2cbe1ca889f165e 0xd945e082511125) (w 0xb1c55e823903da 0x198434c8b4f1693 0x29442d186810d0e 0x2d8603a88971146)) (q (w 0x228c44b89af02f1 0x2f545b08b5097ab 0x22b42a2876d0e4e 0xe5459784f914a2) (w 0x227403a88a3112e 0xc8c1b04395913e 0x2cbe1918362915b 0x2d8633082df0d05))) (q (q (w 0x1a9a1cac3951621 0x1a925eac5dd068a 0xa0a5f8c6610682 0x2fd618a8319017e) (w 0x2bea5fbc0e51661 0xe525ffc387078a 0x2b9a1cac89d0a62 0x1904331838b17be)) (q (w 0x16745cb8afb0d0e 0xb125efc8af1146 0x104c5964c0184f2 0x287c5e0854503da) (w 0xe2c57387b10bb2 0x2bec343866317be 0x22a42ce8b970a32 0x228c2fe85f3114a)))) (q (q (q (w 0x161424e4bdf913e 0x1a1c34282c308ea 0x1a12607c2eb01fa 0x9c418b4c1185be) (w 0xa943354c13867e 0x13fc5ef8074982b 0x2f7e44f8395115e 0x177460bc3550d4d)) (q (w 0x15145108b48983f 0x198420983f915ce 0x2e5c30b84f90d0e 0x227c2ea875f0b3a) (w 0x1d7e5ef8b4f00ea 0x2b9e2d282e90d0d 0x18645a4c1ed0d0d 0x2d425efc5d50b52))) (q (q (w 0x16745a8475f8ebe 0x14640bf838b15f6 0x2bee03a875f1146 0x5fe1c3838b02fd) (w 0x29ea57dcafb169d 0x1d453dc5fd0be6 0x2d3c55c8a0e9843 0x1d7c0bf8afb1842)) (q (w 0x1d7e58888971146 0x1caa087c0cf021d 0x24c01b83af009a 0x300a026c0950822) (w 0x1104224804d00fa 0x22544508b4109ba 0x228c5d483e110a6 0x226c26187e7112e))))) (q (q (q (q (w 0x1b2403a88ab1832 0x1d8c0a187430eda 0x127c1ca84ff0a82 0x11045ed404d8ebe) (w 0x228c4f685c6875f 0x191c05782d88823 0xb661d786270c5a 0x137c16c85590821)) (q (w 0x25401b803b075e 0x50c3c4804d081a 0x1f043b687630d92 0x104c21582390a82) (w 0x229c2eb86170c32 0x167442988a10bf2 0x228c5d485f31152 0x130c3f384b5112e))) (q (q (w 0x13fc24f8c191136 0x1d7c03a88ab072a 0x283c4d7887c809b 0x228c44b85f31152) (w 0x22bc610875f00ea 0x104c30f404d809a 0x1360268b1085b3 0x227a1cac03115bd)) (q (w 0x29fa026cb51009a 0x5fc5a783af9572 0x13444b88a315ea 0x2c44610875f00ea) (w 0x2ecc247830c809b 0x225c4e4855d077e 0x1046209861c861b 0x1a52220c6571821)))) (q (q (q (w 0x7fc18a4449956a 0xc8c448854184f6 0x224c5e08449063e 0x191e16382e505d2) (w 0x173a364cb8913b9 0x115c2788a910402 0x110415b8bc10c7e 0xc8c3cd42018d0e)) (q (w 0x1d7e11186a48e87 0xc5a429c0e302d1 0xc345a8487d84f6 0x13403a8b1114f6) (w 0x195c13b863a861b 0x190432b86469123 0x15745cb86870d92 0x17e445288a9114e))) (q (q (w 0x13fc61085fd0be6 0xc3444f8075009a 0xca41b04647915e 0x27741d082009143) (w 0x14b45ca8b890b16 0x22a445389c90aba 0x17cc2fc8a7b114a 0x1452100c8970bfa)) (q (w 0xe8630b861f0bb2 0x13432382011139 0x14a2100c30d00ea 0x194c5c586a3068e) (w 0x194c53d86808a2b 0x804026830d0a5b 0x178c351420180ea 0x191e3f78636861b))))))) (q (q (q (q (q (q (w 0x2c523f7c33906cd 0x1a0434386570742 0x17cc4548ab90b4e 0xe140bf88a3112e) (w 0x804026879f0992 0x1324296417f80ea 0x80403a804d0f3e 0x7bc2d7404d82fe)) (q (w 0x5fe2eb839080eb 0x1d0439d837b0735 0x9c02b80a90d6a 0x121c24284dd09be) (w 0x80610e82048153 0xdee3b285d11855 0xe86436873f07a9 0xf562d4859d03a9))) (q (q (w 0x1872296c5dd0d45 0x1cfe2ec873b84a6 0x1b223cfc4a717d9 0xe42451c68705d6) (w 0x2a2452ca5116ea 0xfa42a240a98886 0x19e43058364914f 0x22a650c86948c17)) (q (w 0x150a455c6430d29 0xe1c29449d193a2 0x91c12586b693db 0x29ee31282b09433) (w 0x193253fc0f302d9 0x2bba3c9c7310f26 0x195431b4ab587e6 0x1bec586839095df)))) (q (q (q (w 0x26ec3b64afb8baa 0x2c460f6861e9377 0xa022d8c3f50b61 0x16c45784b4f8536) (w 0x2d462d08b2a8b63 0x19e257cc3f315f1 0x50c0544b7593a2 0x2a62a187631492)) (q (w 0x9b2026c04d1131 0x16744514bdb8e0a 0x12942a348a38aba 0x300e0f2859097db) (w 0x1dfa5d3cba70a8d 0xbe4343477f8716 0xe2c2f44c118b4a 0x308e22184869843))) (q (q (w 0x28ea242c4430909 0x110c5ab4c278c86 0x3940b64b5781ca 0x30ae33086849853) (w 0x1a02617c6610d49 0x1c2a618c6a1135e 0x196c3524c3381c6 0x30de17a8686986b)) (q (w 0x1a0c61cc4790cd5 0xfde1fb806e9877 0x173261ec13109bd 0x15744f54c3f8c62) (w 0xbc05e81a893d7 0x28a63218a289883 0xc62621c5f31171 0x17e445c4c458406))))) (q (q (q (q (w 0x180445c4c47918e 0x223e300888e9893 0x2c4a625c50d16e1 0x2322626c32f0a1a) (w 0xb5c4664c439886 0x314603081aa989f 0x1a5a629c55d0b9d 0x107445c4c55864a)) (q (w 0x22e42fe88c498af 0x1aa436580cc98b3 0x12cc16b8078819b 0x4cc09a86b480f3) (w 0x228616988a098b7 0xca41b082910d29 0xc8c5058b2e8523 0x10fe280843e98bb))) (q (q (w 0x317e11d823d0361 0x230c00a8011116d 0x31860a28318916f 0x22da631c88f1171) (w 0x11c431b48b78016 0x13fc60c4c6588f2 0x319e2ae8c649833 0x150a634c32300f1)) (q (w 0x190c4544c6b89fe 0x31b61a986a49153 0x2bd253ec0e514f9 0x1042262c4c5075e) (w 0x11c45aa44118ba2 0x31be13b831496ab 0x173c2e483f507b9 0x134c1c384d498e3)))) (q (q (q (w 0x135646188b689a7 0x22de5ee855d17d5 0x18e2461c3c70721 0xc525f5c2770cae) (w 0x187205fc319017e 0x4b40b54c73843e 0x31de134862898eb 0x1afa63cc29f0505)) (q (w 0x16242c98595038a 0x31f61f8843498f7 0x6b2505ca0b06c5 0xa7c1404c7f8176) (w 0x74a640c63f0c6e 0x320e2c4859303d6 0x8062e782010b8d 0x1a9435183fd0a51))) (q (q (w 0x321e134862a990b 0xaba644ca9f130d 0x9443f74c8b84d2 0x1ab4361806c991b) (w 0x1b0e34e8c1480db 0x2cba60ac2230bd9 0x16742c54b2f847e 0x6dc0f28ac4991f)) (q (w 0xafc08181d50372 0xcb44f241038582 0x5fe550817e958b 0x187a648c58503a9) (w 0x1ac55d4ab39566 0x31c0ab406980d2 0x194c5a3406b825e 0x324e2d38616825f)))))) (q (q (q (q (q (w 0x281c0e088c30d05 0xc3c14048c38502 0x1a8c1f9829b0b9a 0x173264ac5db0d42) (w 0x1a8435184eb061e 0xc3c27286a489d7 0x1a0c50384f10b9e 0xe445d483c70c8e)) (q (w 0x18dc0618c9506ee 0x173663286530c72 0x191c28a84bd05f5 0xa0435184eb067a) (w 0x7040dd85711912 0x32543378c650b9a 0x194c31c86370186 0x17741a286a2897b))) (q (q (w 0x281c14c856f0f7e 0x12f43428b190d02 0x18e431b83770186 0xfd42e744bd8ca6) (w 0x2243dd43f58b92 0x1ec3e644eb80fe 0x121a275c4eb1076 0x2b7c64145cd81e6)) (q (w 0x205256fc205000e 0x325646a883b0256 0x325e4b785f31265 0x16943df827715bd) (w 0x173c5d985710bbe 0x191c2788bdd116e 0x30c1bb84bd091a 0x263c63286390c6e)))) (q (q (q (w 0x2a840f686828bbf 0x15c43df83910b5a 0x171c2e78beb03fe 0x191c38984f11186) (w 0xddc63285df091a 0x177e31c86370186 0xf72461c5d90b91 0x173c56fc31900c6)) (q (w 0xe4422885c90446 0xa643df81ff07ea 0x30c3428a071632 0x1a042b783770c72) (w 0x1c2a5f5c6370bbe 0x13c43234c9981e6 0x114c56f44f18c6e 0x88c5f5838709e2))) (q (q (w 0x7fc1fa85cf0b92 0x1a1414c87bf140e 0x177c340856f1632 0x18e431b83770186) (w 0x172460a831889e3 0x2c39e45df87ea 0x217256fc9830022 0x217646f80110016)) (q (w 0x21725f5c4431685 0x70c0d5485d802a 0x2c0088732982b 0x326e4228015108a) (w 0x1a9c351847b0cd1 0x4400a8860993b 0x280a430c8f90016 0x17aa501c6391546))))) (q (q (q (q (w 0x327e30c861f07f6 0xbf24e8c9d10ced 0xbf60f38299056e 0x164a650c32b0749) (w 0x15742c54ca38aba 0x329e1508314994b 0x2fd2654c3930b25 0x2b943344cab868a)) (q (w 0x1d7e3af86a095cb 0x329a656c5dd0b91 0x2b943334ca78532 0x1074213893c8ccf) (w 0x13fc280882a95cb 0x20a425987e0995f 0x258c25987f49963 0x32d655c861e9967))) (q (q (w 0x151a65bc5d50c31 0x7f418c4cb9883a 0x206428689649977 0x2ba449f4cbd995e) (w 0x1f7c32187da997f 0x330632986a28fb7 0x17a23a7c74f1845 0x19045e145e987fa)) (q (w 0x330e31d89009787 0x1a92554ccbd1551 0x14a22f4c6a30bd2 0x306c1fc851f14a2) (w 0x17642e54cbd88f6 0x331e0e88a80998b 0x1a0c34283c71735 0xe1c5cd86869993)))) (q (q (q (w 0x332e664866b08f2 0x10de21b83850871 0x186221cc38b0869 0x18418b4ccd83da) (w 0x333e14f82a51672 0x334612982591935 0x3182669c6310ac1 0xcf41b34c61868e)) (q (w 0xdfc55c877a99ab 0x79464d477b870e 0x335e30b861f0bc6 0x2fee2ea8bfb15ad) (w 0x32f63518cbd0d4d 0x20ba66cc59d0c31 0x20ea417c83b0c02 0x12945d34cdb8c02))) (q (q (w 0x19841a086a2974f 0x337e2fb884699bb 0x14a423b8ce1972e 0x54429f884909b2) (w 0x338c28f884099c7 0x294460d883f100e 0x211441c861f0b4e 0x17545f883fd0cc2)) (q (w 0x26bc6704ce399ba 0x150a670c8451072 0xb1c17788351376 0x19843408683093e) (w 0x219465349bb89f2 0x147c2648689156e 0x8e430989bb1082 0x17544248ce119c6)))))))) (q (q (q (q (q (q (q (w 0x20e43308bf119ba 0x1a6466644c9908a 0x33362d48b190d0e 0x21144d785a91621) (w 0x1a6430b4ce19072 0x33344d78ce10d06 0x33362d488451072 0x32dc670c5f71091)) (q (w 0x339617a8cd499c7 0x151a0ccc3470331 0xd843928a1f05b2 0xbd40f6831f106a) (w 0x16a434186a5058e 0x287c38342d9893e 0xc7c60347078e4a 0x17545414c078d4e))) (q (q (w 0x339c3838c0699cf 0x1c1e2d48ccd093e 0x1c1c41a825719a9 0xb6666682d90cfe) (w 0x1a9c5e88cd10331 0x132c21485e10c42 0x20e416c884115ea 0x66666685a9108a)) (q (w 0x79c2af858b1501 0x2c64343865305b3 0x326c2d4819917be 0x337a0ccc8390992) (w 0xb6434344c98b16 0x194c2d4883917be 0x211c0f68ce285b3 0x16a416c8b970d12)))) (q (q (q (w 0x132e330868085b3 0x32c1d884a71815 0x15142a1826907d6 0x30f4035815902ae) (w 0x50c36f8a1f0612 0x1c7c390872513c2 0x201c190813106c2 0x13e45288c1b107e)) (q (w 0x20c45bb88410d4a 0xbc416f88350fc6 0x20e416382a105de 0x19844218837108a) (w 0x1754351406b8b4e 0x1c1e56b8ce08c43 0x1984265806b0d09 0x66441982d91936))) (q (q (w 0x20e44318af480d7 0x19ec38342d9908a 0x10fa265c59d108e 0x1a8c1a588351582) (w 0x20fc40383910bc2 0x294460d89af08ee 0x326c16c88410996 0x20e42d485a70cf6)) (q (w 0x127c0cc8833108a 0x1a7c30b419980d6 0x187c11c89ba85b3 0x26bc2f08af51082) (w 0xb643518839108a 0x20e442289af0cc2 0xb646668c9a85b3 0x1a0a16cc19900d6))))) (q (q (q (q (w 0x335c26444cb9622 0x212426586530abe 0x151a264c839141e 0xc7c55c8841146e) (w 0x211441c8cbd161a 0x20d41e18413093e 0x132411c82570c2a 0x1c9c5af83608997)) (q (w 0x1a0a30ac5470eda 0xc7c30a883505ea 0xe44420865f0d4a 0x132c30c85e115ea) (w 0x104c24f88451072 0x1ac64d84c90786 0x1a0a035c2d90332 0x1ac33086a50542))) (q (q (w 0x1382035c19905b2 0x10bc1c8419987a2 0xf1c1df89c885b3 0x132e03282048993) (w 0x18561d2800908b1 0xe42383c4ab1111 0x1fba41bc5d70b3e 0xce418c484385ca)) (q (w 0x211e552889e908b 0x218e47484ab0fd5 0x222646684ab0fd1 0x1fda4ddc2e50d0d) (w 0x25ca51bc4a50956 0x2a9651b8803094e 0x2b064a384b30fe5 0xa7c31980c30509)))) (q (q (q (w 0x2a945608950961b 0x1fc4253892e96bf 0x301e14f82be96ef 0xb0c15f80bb0509) (w 0x10ec3ad8c3c850b 0x95c1288c9a9817 0x1a0c23c817e999b 0x327a0bfc687193e)) (q (w 0x1a1c5af4cd18b52 0x94426a4cd7893e 0x19041544cdf84ae 0xc2434a80c504ce) (w 0x1b7c5168a5902ae 0xc8451940c5864a 0x338e1c584d099c3 0xde42af4ce7870a))) (q (q (w 0x31061bb8c408abf 0x1b0a248c49116a9 0x1741fb46c388f6 0xfde2b78b9a80bb) (w 0x2ad251bca371581 0xddc57c4ab586ea 0x2be632c8bb09583 0x1efa0bcc60102f1)) (q (w 0x15b43c347bf802a 0x1e5e1bb87968f0f 0x20da28cc3890a31 0x2a5c5d148378ae2) (w 0x1e4e2b5879296ab 0xe825cdc4a717ed 0x2a7c66443a186da 0x2ec60db8cd09747)))))) (q (q (q (q (q (w 0x2325fbc4b5181d 0xf72045c08b000e 0x2362e385c900ca 0x21723dfc1c30f7d) (w 0x19b431c485d91be 0x2d6c1d2466d9546 0x10d25adc9c90aba 0x2ab41b34c0f87f6)) (q (w 0x250c20e87de9993 0x1ee420e881499a3 0x33ae16d836699d3 0x10d2676c3f107b9) (w 0x15c40464ce399c6 0x15b4678c38d19df 0x15bc2b8861899e7 0x250c1cc899499eb))) (q (q (w 0x172426585c699ef 0x33e62ce86828997 0x24ca67dc2a50d05 0xb0220fc7d3083e) (w 0x17b267ec683053e 0x1daa67fc5c907ea 0x261c0058011002a 0x164e65085929a03)) (q (w 0x2432650c5610b91 0x251a486c00d0a76 0x25c64b889551846 0x53a681c3d109c5) (w 0x28c434a4d058172 0xf240234a3197ca 0x210e1288842808f 0x2a74683c865062d)))) (q (q (q (w 0x2f42684c337037a 0x95c5704d0b8baa 0x343607e82c095c3 0x280a54cc5531531) (w 0x178c3534d0f84f6 0x19b40e683709a23 0x189a689c27b0f06 0x199c1864d158886)) (q (w 0x87418a4d178bc6 0x4b42818be09a33 0x260c321898a9a37 0x190c56f4d1d930e) (w 0x4400a876b146a 0x6ba68ecd1d0016 0x15b40058011002a 0x348613887be9a3f))) (q (q (w 0x1c6a691c0150351 0x18c0a746f38de6 0x308a38dc0bf0632 0x165c33a4d2581ca) (w 0xdd41c0828e8b2f 0x324034428f86f2 0x1a60ac8157018e 0xc7469083430631)) (q (w 0x93c12a8d20818f 0x1e0c01782c09a4f 0x34841604d2984f6 0x308a695c02f0396) (w 0x30843344d2d8956 0x308615185e9193a 0x1a1a277c4ef0e35 0x19aa1e2c3c50786))))) (q (q (q (q (w 0xb02697c27b04e2 0x7346904d318202 0x422699c2c10586 0x26ec1618119092a) (w 0x274c69081ef03ca 0x2f0c34a4d35862e 0x22a42a14bc389be 0x30ee61d89ba9153)) (q (w 0x16845404d378b52 0x17442098a1a9a73 0x95c69c86190c3e 0xcdc64d831f142e) (w 0x2144420850d0672 0x286e19d8807067a 0x1a0c69ccc390d0d 0x34f617a85a51a77))) (q (q (w 0xb4425580e90d7d 0x34fe13482b08d7f 0x79c15d802f03a5 0x125424d86870b22) (w 0xba468f42bb8b3a 0xd0418b449b85be 0x4400a87e49a83 0x1f963fc800b0ff2)) (q (w 0x7841db84a113c9 0x151c2a283ed0422 0x24c04a836306ca 0x1b94363871f0ec6) (w 0x2c3b740938dd6 0x7864bd80150022 0x84600a800b0355 0x24c21dbcd1f0cd9)))) (q (q (q (w 0x2c43443ed8a6e 0x1b1e49b80150022 0x2472375c25706cd 0x17ec4c647f98bf6) (w 0x4ac40c4d438bfe 0x351e0b589ff1a8b 0x1a0a6a4c5fb03c1 0x184e1b386a30c26)) (q (w 0x35226a5c59d13b9 0x35265e081ab15a2 0x70c00a80110016 0x184c2b986611a3e) (w 0x184e1b382510dd6 0x440058d1f1a91 0x70c3378c89002a 0x1bae309834b069e))) (q (q (w 0x16a4341869b1655 0x1a0a309c6eb0c26 0x4e46a246eb8ca6 0x7842fd8be29a8b) (w 0xbd417785d50bc6 0xf445994be38c26 0x352619e83149667 0x1a8a6a6c5ff0e6d)) (q (w 0x17fc4bc4d4f867a 0xbbc6a6800b1aa3 0x426a6c61305ea 0xbbc17a8d4d1aa2) (w 0x354400a4d4d8c26 0x184c17782f51a9a 0xbd468f82e51a96 0xbbc5e0861305de))))))) (q (q (q (q (q (q (w 0xc325e0c61305ea 0x94430986190cfa 0x184e5f18bc1069e 0x1fce07980e30fe5) (w 0x4400a800b10e9 0x4c409c88069783 0x3536096880e97c7 0x1fcc3f480e51175)) (q (w 0x2f064b48bc08fe7 0x4400a800b0e6d 0x5456f4d5192f2 0x355603d89fe9aa7) (w 0x27665be808913b1 0x31fa6abc0f30565 0x7fc6564c7f81f2 0x100620085ec995b))) (q (q (w 0x6aa6acc2e5057d 0x30da6adc0f701f6 0x18044994d5d8b4a 0x6a26b0c89f1abf) (w 0xbc1528ccf1372 0xa7c15182bf0582 0x358e044816c805f 0x359611f807b151d)) (q (w 0x227a643c443190d 0x1904558489f8bfe 0x1a02558c6950a86 0x24ea6b3c5730ade) (w 0x35ae3008d698bf6 0x2d526b6c1ed04bd 0x35be1bc83770706 0x28c619785031461)))) (q (q (q (w 0x35c617882f90d8d 0x2bda6b9c27b0c75 0x1b940b44af7837a 0x35de28287309aeb) (w 0x35e628485050e69 0x24ba6bbc5091aed 0x226e44d8d7b8c02 0xb0a453c8a70d21)) (q (w 0x31fa6bec1d101f2 0x1ad46bc4c7f87b6 0x360628688169aff 0x12a26c1c08902d5) (w 0x4ac40b4d85884a 0x3626218861c9b0f 0x362e31f8aa308b1 0x2f0e52c8a6f1785))) (q (q (w 0x1caa6c6c2cd0561 0x2840108d8f8762 0x1a541f5804b08de 0x5ac0b485430a8a) (w 0x287c3d4815902ae 0x1c5c4f086e10dda 0xc94095850d0612 0x1ea62d08cb68043)) (q (w 0x29426c8c55d0655 0x11943284d93957a 0x2b6614d8ad88ca3 0x1a92670c50119c1) (w 0x289c30e4d958ca6 0x1db435e8adc944f 0x366632086209b2f 0x366e2e884130f39))))) (q (q (q (q (w 0xe42208c4110d2d 0x367630e8aa107fa 0x1a526cfc64118ed 0x1bdc0d34da189fe) (w 0x19443164da38d5e 0x1bdc3ca81a70c52 0x12f2328c6af0d6e 0xf3c5714da58aba)) (q (w 0x21404086b29b4f 0x36ae2ea861c9b53 0x36726d6c7f31079 0x280c1604d9d88ee) (w 0x85c11085ca9b5f 0x187c2f28b729b63 0x10ac16c45e58c3a 0x2162215c5e505b3))) (q (q (w 0x332a2f2c25904a6 0x1a8a5b9cba3053e 0x1d25d1c2a30542 0x1d637c86eb078e) (w 0x1bac6ca83c71835 0x9cc26d4db38df2 0x10bc57144db8aba 0x167c217861e9b6b)) (q (w 0x30766da8c1c885f 0xbac2d184cd0d0d 0xa6c15082be9b6f 0x36ee04489fe9b73) (w 0x1b20bfc17f0c31 0x3841f7804f042a 0x564185869701ba 0x1b8c35e8a59167a)))) (q (q (q (w 0xc943b6876513e2 0x16745c0404f8256 0x190c415406d85ca 0x31344a140e1904e) (w 0x2a2c300823f102a 0x17e44a04215809a 0xb3c1b043ef9336 0x23bc2fc88fc8dc7)) (q (w 0x36fe167880c9b7b 0x12944a08601108d 0x250a6e0c481042a 0x18044a04dc38c02) (w 0x2216442826e9b8b 0x371e4d484ff12c5 0x14f2015c02b0245 0x10744a04dc98902))) (q (q (w 0x1b943b185471b97 0x3736466884f14fe 0x6c26e7c4ff1635 0xd8c16482cb048a) (w 0x924049424586c2 0x91419683290d6e 0x1c7c2a28d791aee 0x24e53f86e50ec6)) (q (w 0x8fc56742459b96 0x151c20e883a959f 0x1c943728a1f14fe 0x10744ef4dd18e3e) (w 0x2b3c41a88ef14fe 0x31244efc4eb1ba2 0x213c03d8dcc9ba7 0xb2c5624dd59ba6)))))) (q (q (q (q (q (w 0x2a3c50a84230592 0x1ec049c0f30126 0x240c4d4884f047e 0x294c4938985110e) (w 0x375425284a30942 0x37040ba8481009a 0x374e6e9804c958b 0x213c6e6807d1281)) (q (w 0x71411b4dcd9ba6 0x36c18c82c303f2 0x5ac0b6831f024a 0x1c9c38089f106c6) (w 0x9c2ff839a8e03 0x190c34780ad142a 0x16543a387390ce6 0x1dba013c37d0dea))) (q (q (w 0x9a056c7370bee 0x2b9430f8935120e 0x1414209841d084a 0x1e8c2a185470a12) (w 0x8fc38087530eda 0x132013c4d9009a 0x9c4174dd38c02 0x375e275804c804f)) (q (w 0x9e5458dc9004e 0x1346ecc23f0e01 0x107403e85470eda 0x9c481884f1282) (w 0x1db46688546804f 0x1ec11f8ddb8e02 0x9c4828851009a 0x8846508d42804f)))) (q (q (q (w 0xb0c12e81d1042e 0x13469480f90ed2 0x228416a8b449943 0x1b9438f836506c6) (w 0x3284438804916d6 0x21bc4b18d791aee 0x8e407a8957121e 0x85c063404989fe)) (q (w 0x15f431442d584ba 0x36c32184890a1e 0xafc161893f04ce 0x1de416a81e50f06) (w 0x24dc49a89071aee 0x109402481451282 0x1e8c2a18547083a 0x1c043a9876d0f22))) (q (q (w 0x180c026823900f6 0x9c0268cdb04c6 0x214403d8dda8093 0x9c02682390092) (w 0x371402640279516 0x2b1401384a50093 0x150a16acdc102ea 0x1a3e33b83610d1e)) (q (w 0x1b944e0871f0ec6 0x1e643474b458dd2 0x1c3451c8a1f0e3e 0x1ee45548b708d1f) (w 0x1ee63ef81750a72 0x309c51d864b04dd 0xc5c002831f0e0a 0x1440118267015e))))) (q (q (q (w 0x2db46ab82b1024a 0x1ee43dd80f314fe 0x1f0c1678b450d1e 0x1f7c3de87c90606) (w 0x1f02382c4a50f8e 0xb543dec7cd0c02 0x2614493824485ab 0x1c143ee4245910e)) (q (w 0x24f23e0cac50e0b 0x1654209841d1566 0x287c33c89fb0a8e 0xd9439187251382) (w 0x1f26163804d047e 0x2c00881a90589 0x27ee69081c3002a 0x58a3e4c4a50f91))) (q (q (w 0x2ace0638a3b8436 0x1c7c372816b024a 0x13411f807b06ca 0x261c4278d010686) (w 0x261e0cf82c70f92 0x23ca559c3431565 0x4940a2816b1b9e 0x1294026807b1566)) (w 0x20d4482890310c2 0x261e0cf898711f2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,2535548817783202240660741470543901),(19,1544941101287881746687641841963223439157163187732247928849),(21,65288783413194361027068039),(23,1103488573884522677),(28,84629271881429188815798289),(35,1049431082355728518),(36,2031736),(38,46),(39,58654720843010786032086032033536745488),(46,111611974123661),(52,3166841946425577600608726120151796729356886022),(53,9335174030106943537182),(54,75264524651099022461124776),(58,76473745663680668939780273),(60,4464548965583463874585),(69,10604380303),(70,1062978719844090060),(73,93545240256115679259052763934626025971156250458726414),(84,156547503123621811077211596800599509188642),(86,1053968766440915078),(91,116560246309013),(95,103366643761299),(98,8458230325794783856397525666996250),(99,68915671624569631903293594),(102,1703885830509216127492984450138118),(112,9298248970029465772060),(122,842274297670213779),(127,1094475876803010707),(129,5111736730875826035725387250786460),(135,46528578015425499687696590346813325320),(151,9335174031210079281335),(159,707150362641645626),(161,3383643),(164,986391685037965471),(179,29319845686869334409003022),(188,139102181204047),(191,5111783787106126014170596113776812),(201,12617969311018800898073),(204,12765628834750780792858),(211,194620672491619),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,14905419600110310195234),(217,873791246241448070),(218,873797843311214726),(225,107214464712872),(228,2068969201561778894192116961984518),(231,623993417178057513059625566343),(233,100066833784966),(234,126455112851590),(240,1053941280395296874),(256,1058470170803519626),(258,102266125508746),(259,128654404575370),(264,68915929865476964667949194),(266,9298023790046486396945),(289,131951059542065),(290,337580879607134434168796747733644685221902),(305,131954281685136),(306,7084382990303103352984),(310,11289668611578937106450),(311,11289920815357093109778),(320,837769598330101906),(321,1089971177462849682),(322,8929061902373466046630),(327,1135039063264878779),(328,14020966716625669070901),(342,534854176828931903333271257224),(349,1121528813870309527),(362,41875712459461728549837956693455806551),(364,8892357580805304238225),(382,1116998273120755879),(390,1139544862318100653),(405,127008761258150),(436,80273610948675),(440,15705358563),(445,1589900968979234908),(446,14794739153262386675778),(458,119311374540951),(461,12027736546106405347334),(464,262473514573395310948597170186),(466,117661167575174),(467,126457260597382),(468,1139516821147566234),(471,596758131887771846590951170242),(475,76171477315255875388407976),(477,124523196739434889154707464),(482,136903225057464),(487,127007620407462),(489,1099011915513651410),(490,1121528814004134022),(494,119860459298954),(495,128656552321162),(502,14429143118),(503,16644915320),(506,129207784546474),(507,1080992019110232231),(511,8154384215269987958920),(512,1135039063398908045),(520,114856844986735559669588028),(527,1008885488952279121),(533,616566985757421325704538464401),(535,1085494517279621265),(539,131956429430928),(540,1008923428546740368),(543,29319808829428677921341469),(544,1121529912375042229),(548,4612208486566060326968),(549,12470512451469814947858),(550,12470512453668838203410),(556,981902380739747986),(557,1089988771796639890),(558,1089990970819895442),(559,1585335794821431325),(578,12618090910408166268998),(584,119861331779735),(589,1121521114201645228),(596,2271899778577775247328590166507564),(603,9335147006313780453586),(606,9335174031210683580598),(608,8966203116541158547657),(610,616566986015765833424005963970),(612,1094503917571219657),(613,1062978719843827884),(617,1117015867454570648),(618,819754099772031030),(621,9335147005214604058805),(629,86871082655759),(631,547230857286301562250231775387),(632,9187577560622870315190),(647,931039717331005828323848421448),(649,73450951463264434129682626),(650,5132066197314388150353245138157755),(652,9298280542513911234761),(655,9335079445721964413122),(661,1135030266232520860),(662,1139544861915447469),(672,8966176069101918019757),(676,12987052816778924785689),(685,7121294494496553648182),(687,16242262243),(688,16242229475),(689,136355885244595),(713,1040455773099180166),(715,13872496542763753201720),(717,13282160193960348811304),(727,1080992019110232232),(728,5111781311226121239412233716981960),(729,1117024664621220008),(742,12617969311018801094687),(745,3579082725447916797974),(751,76171182131347188388020378),(754,8892294512816187121750),(756,9335151511563211866284),(757,1135037413930401964),(758,1135039063399170220),(760,16108011715),(773,113650833504979999760326712),(777,139104932995265),(778,8043744303020015943879),(784,1139544862318485692),(802,13872496542212319518776),(803,9003105606939157643476),(806,13724918087124272185396),(807,2515308503280075497729613917339700),(808,4125806661722910743014263376384913609589063714),(819,9150688575525389566132),(820,1117027414004367540),(821,1135041812513849524),(822,9298276039463032750258),(839,93998594706044732853198904),(852,14351864145614343323654),(853,1860017436120989718),(854,14647012050793696149510),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,235851754471504),(862,3547451),(863,4464580488031405129753),(864,3285257),(865,134706416558269),(867,98967590600782),(868,9187523510829668040886),(871,3350805),(873,3449113),(874,3514649),(875,3547417),(877,3350811),(879,3416349),(880,3514653),(881,1441218405574606903),(882,3383583),(885,1139547611231748280),(886,3514655),(887,238054401105934),(888,14499591230488700059682),(889,11695686131284848214050),(890,14499591248083033849922),(891,3187043),(892,1139547611231617208),(893,1139543212648243401),(896,8782746403573205529156259024199694),(897,3186995),(898,343045836467910480280198754256495129059344),(899,4464634531228745654297),(900,29319845722911877269700630),(901,2066283061724846407694),(903,3547447),(904,1139544311555645621),(905,1085496717980950733),(908,13872496542762679066649),(909,65893947393870761792094364),(910,80273610948709),(915,3547457),(916,3187015),(917,2028448957264014187361744988487686),(918,1058449279075721355),(919,14647165200672710262850),(920,14942313105852063088706),(921,711649014735487006),(922,15052993570294320398402),(923,1035908187906162790),(925,1085497266528428177),(926,1089951383434608754),(927,1085496716772614289),(928,262466865186225991416331452422),(929,616566985867709923647262564411),(930,3187027),(933,2810177),(935,34760196396652087829258262),(936,3514711),(938,1058449279075852442),(939,1288072926217846801),(941,3514715),(943,139104597278893),(944,1080944184179867760),(948,100616656593031),(949,1116972981198831736),(951,1053922586415644778),(952,14020966716627279683629),(954,1058452027854921882),(955,9334921798841869369497),(957,76171219020334487710736585),(958,3383659),(959,9335169527061703000269),(960,2271899778577775247328590166507581),(961,1094477526137757862),(962,136355885326525),(963,1090000867430719627),(964,3383667),(965,3416435),(966,3449203),(969,297140974714950986839901093940),(971,69823509818040105039192202),(973,616566985867709923647262564412),(974,1121528814205984976),(975,12618009843415447429145),(978,1292566082363998234),(979,11585118278274758623261),(980,9335137998015349260457),(981,209463475404888),(982,837771247530205330),(983,623996742166823858302160109778),(986,101167352135815),(988,41875225520687247189095264342052896784),(990,1179664),(991,1026919683100868776),(992,41875712459461728549828949494201065559),(996,475424893217950484276009508881),(997,1441187618846343197),(1005,9298248963432396005392),(1010,810742502202212376),(1015,869297544769175725),(1017,963870386016215063),(1020,15705071663),(1046,1085489020191482032),(1047,1294366),(1051,72846525446946367144100034),(1057,9187564022332975931565),(1058,869297544030929050),(1059,1117015867252219950),(1065,1288059732078313497),(1066,4464634531777360658457),(1068,963869287847886934),(1070,837768498281513018),(1072,864790096045736000),(1073,9150422813659485626426),(1074,128654404575387),(1076,80273610948686),(1078,14315123807345938333762),(1080,981864992377716826),(1082,1008886590141939808),(1083,539798683541831705747122258066),(1085,1053945129088532618),(1086,1094478076094898330),(1088,132506990485703),(1090,2312358120432819174024336059219974),(1092,9150404799260976144438),(1094,1135006073687965820),(1095,12214460470),(1096,1121529911972421813),(1101,1753174),(1103,15033229408),(1104,1441220608355999797),(1105,75264598474127207284015257),(1106,626472924218563573681246240962),(1107,114860939934231394727460941),(1108,37783396492990289057349692),(1109,14020088512500852293692),(1110,1441220604597854264),(1115,76171292834334579537576138),(1121,1085496717980573866),(1142,1116999922856960055),(1158,878289348310679638),(1163,1292599620488855608),(1170,10551947485560401289245),(1186,106393515870361244291309648),(1189,133605831188693),(1190,15436791894),(1206,128657893621807),(1208,846824135148410040490903928854),(1219,12656157501752884952486437767013308113529646182243440876249105),(1223,1966310),(1227,1966314),(1237,1008885488952279089),(1238,2629919),(1239,1026942225639678146),(1240,190769629986872),(1241,157784281153584),(1242,9150666047626010296409),(1243,1288079525166702614),(1244,846779546229465235),(1245,1121523865061171383),(1246,157784281120816),(1247,102816283074587),(1248,3449209),(1249,4464580488581832179760),(1250,4464634540573453647920),(1251,1040432681274646678),(1252,1094503917638443206),(1253,131956832206944),(1254,8412692696941886718105),(1255,11437445235497895346198),(1256,4464634536726975152184),(1257,1121502422705299632),(1258,4464634536726706651192),(1259,2892063),(1260,34155733486838173420216342),(1261,1116976274834137143),(1262,1044962122311057576),(1263,31904676876118662812915929715222896657),(1264,3383611),(1265,1589803657770450970),(1266,2028448957264014187371642338213922),(1267,3579064711049407315990),(1268,15839617219),(1269,614091710584585833374241325254),(1270,8265136760399987286172),(1271,1589837196700614712),(1272,3547423),(1273,1094478076094898346),(1274,1441214007528063023),(1275,8855419025868775497821),(1276,101167352135703),(1277,68915671624575129729958038),(1278,131956831944768),(1279,1288079525166702606),(1280,8965991420966902775942),(1281,9298276039463032791218),(1282,1288059732078305294),(1283,837771247731761298),(1284,139104596893867),(1285,2398346977998698528794),(1286,230899522387982),(1287,1139543212648366288),(1288,1121523864993988761),(1289,1139547611231568050),(1290,2398346971950243561486),(1291,16107421726),(1292,123616834470152191827386402),(1293,8265010643666361106462),(1294,1139513522008596634),(1295,3514721),(1296,2892097),(1297,176478126571600),(1298,157786428899408),(1299,12987593325155904659548),(1300,37783396492987538466111536),(1301,190771777732696),(1302,3416379),(1303,26296350451642499535708185),(1304,37783211917454912755327005),(1305,3579082725450198777904),(1306,1134987379708313724),(1307,1008923974476701785),(1308,3383607),(1309,66497856833793073716871316),(1310,2629943),(1311,2810167),(1312,16980418780),(1313,3449175),(1314,188568324718606),(1315,3247018808627060531226),(1316,3383639),(1317,3088727),(1318,1292563883072307222),(1319,9150548936445525671993),(1320,9335079443522806939842),(1321,9150593984536427307062),(1322,2892119),(1323,29319845722928921377816598),(1324,3416445),(1325,1121530462063755417),(1326,9187573042176412975271),(1327,9150593972441799458873),(1328,16980418748),(1329,869297544769192109),(1330,133606032556210),(1331,103366643826827),(1332,1139547611231699122),(1333,103366643630131),(1334,1094504467595583658),(1335,3416411),(1336,2842967),(1337,9298280537558256320614),(1338,12765664863547799822362),(1339,9335137992517120303182),(1340,1139547611231748312),(1341,93696068076206599713513494),(1342,3247018808625449869326),(1343,1288077325875011598),(1344,15436333086),(1345,15704768542),(1346,1134992872366907451),(1347,9335115480016474423469),(1348,12885426223),(1349,1572928),(1350,15503745190),(1351,2398328957551734079502),(1352,80273610948654),(1353,1103514963975757970),(1354,8265123215508995563547),(1355,16309330130),(1356,1085491217066959015),(1357,74962293209726508034556072),(1358,869297544702107818),(1359,16711983288),(1360,132505715417264),(1361,133605831123122),(1362,1117015863091470423),(1363,15705309280),(1364,1135030266030686301),(1365,129206173802669),(1366,1116994424628682904),(1367,1441187618644942865),(1368,940940824516322376055488479292),(1369,4624934139773900778510925570457748),(1370,1026942225639629000),(1371,102816753819802),(1372,8892357587952331268290),(1373,2028404384168011861222355525255174),(1374,132506990485680),(1375,9298275992726473170974),(1376,1026942225236975816),(1377,9150593954294085918775),(1379,1116994970223206443),(1380,1139539913106604205),(1381,14020088509751603503133),(1382,129207784136843),(1383,11806461178466844139537),(1384,1139543212648317098),(1385,9039913523944877555868),(1386,139102985822269),(1387,1139544862318485724),(1388,139102986346675),(1389,139104060407989),(1390,11585073225236054728730),(1391,8929034874177625145458),(1392,1085473625686335657),(1393,1085497268072218825),(1394,131947905556497),(1395,1121523315305275561),(1396,1134973634403524686),(1397,1139544860908855483),(1398,9150449786876590481433),(1399,1121529913046376658),(1400,74962293209726508034818248),(1401,7084401006900703273116),(1402,9187505493132019597506),(1403,1116998273120706712),(1404,1139544312226996437),(1405,76473450479740094625972418),(1406,13872496542762007986201),(1407,113643639274792352479641625),(1408,75264635363109006095352008),(1409,1693488158186733624),(1410,8486326530505945825414),(1411,9298280542513307254996),(1412,1094477526070509718),(1413,1094477526070542490),(1414,134704335896755),(1415,9039899997201130422428),(1416,1085495067505270953),(1417,3579082729848245289008),(1418,9298244509318241714380),(1419,1121530462063894697),(1420,136905573990569),(1421,157786428899416),(1422,3579082729845963309078),(1423,1288077324264357913),(1424,1094498968359362743),(1425,2842911),(1426,1441220604597829661),(1427,3579060207452397428761),(1428,819742551074037814),(1429,1085497268139204777),(1430,1121528813870252208),(1431,11806479192865622056977),(1432,3579064714900986707990),(1433,32342160285471893740576790),(1434,931027632500442595834974445593),(1435,104576031414278396255133725),(1436,134702725243050),(1437,3579064711049407315982),(1438,1288061931101593622),(1439,1121523865061171353),(1440,12765709902292852490266),(1441,3579082731499056414746),(1442,86745039788356957804961848),(1443,1099011914909311159),(1444,1121523865061040297),(1445,71637525804319498481320090),(1446,1589839395724034140),(1447,851282596369686674),(1448,1085497268072095913),(1449,2066283061724846440470),(1450,9298276039463033012434),(1451,34759975017706601956188174),(1452,8966176068551893532811),(1453,8966176093294126874824),(1454,1085494518957400233),(1455,1117015867252736089),(1456,1139547610493149365),(1457,4612208495364301086808),(1458,1292583126337929242),(1459,157240564899862),(1460,193528878342232),(1462,1288077325875011610),(1463,1121530462130938039),(1465,5111783787408652626005323712716967),(1466,4464580493531446706232),(1467,963853889651286094),(1468,8301899621616076521625),(1469,1950088878576943126),(1470,1585329197751697487),(1471,3579082725447916797966),(1472,1035929081647349928),(1473,175933739245628),(1474,10588976081698453446681),(1475,869295345343209638),(1476,1121523315976634537),(1477,1139547611231781084),(1478,1121529913046130869),(1479,1085496718383251629),(1480,226505905635416),(1481,3579082731499056414794),(1482,8560329705974331408578),(1483,1121530463808970968),(1484,1085495067505336465),(1485,3579060207452397232153),(1486,1121529911972389045),(1487,1711502556964683868),(1488,12765561280205473407007),(1489,139104060121269),(1490,1441218405574606873),(1491,4464634540575601385552),(1492,9187505488733838868674),(1493,136905574064312),(1494,1085497266528428203),(1495,11437373169657520209951),(1496,9298280541963685331113),(1497,8560329705974532849858),(1498,207262304403512),(1499,1139544312227045589),(1500,9187505488733100589209),(1501,106114683740217),(1502,869297544366366874),(1503,72846488431799447537066040),(1504,1008905284121591904),(1505,1032515441575152628765896966170),(1506,134156726722611),(1507,127558852591655),(1508,41210997066852412905024768521708699798),(1509,10551947485558790660121),(1510,1288072926217814033),(1511,75264635322574957228515506),(1512,1139540462862344379),(1513,71335257370304866230476856),(1514,1139539913106481325),(1515,1135041812513849523),(1516,1292601820317450300),(1517,14757656497436332810258),(1518,1094504467595583690),(1519,9335174030111171870889),(1520,299616249518986732073845473305),(1521,711654509138894875),(1522,12765709898993713274909),(1523,1085496716772638893),(1524,37783396492986988710199325),(1525,34760196396652087829258266),(1526,1585333595798167632),(1527,4464503924087350042638),(1528,1139547609687875765),(1529,1139544311555875029),(1530,8929070911221921120426),(1531,9187518998433074962585),(1532,86749319824808420141703193),(1533,1139543212648267957),(1534,9335169527061367455956),(1535,76171514204266814009647305),(1536,842273746773524627),(1537,1044962120431968425),(1538,1062978719844114637),(1539,1103483076057931942),(1540,176478126538832),(1541,15828256725347812728861),(1542,130307833028746),(1543,1067476271016509584),(1544,1121523315305160857),(1545,842273747780214938),(1546,54408008332827574003646598),(1547,1139540462862180509),(1548,37783175050993312446734415),(1549,9335079443521531822237),(1550,5132046388157954950503711359869073),(1551,1139539913106366621),(1552,5132063722038993922395282962063532),(1553,12618090910408166268950),(1554,1139540462862213293),(1555,37783396492985339442855992),(1556,1288077324264349710),(1557,1139547609419415733),(1558,1085494518957547718),(1559,1139547609687883957),(1560,626472924513747514806054297794),(1561,2066283061724846432270),(1562,1139544311153000629),(1563,1121523865061171369),(1564,1135041812513890484),(1565,623997044361371742119478616244),(1566,12765561280206010277917),(1567,74055672631994578025996458),(1568,116009685147786),(1569,16107618358),(1570,1058449279075696779),(1571,15704965174),(1572,12214255663),(1573,4612122915974116999197),(1574,4612122915974116933661),(1575,9150404751430072582169),(1576,873792346357121158),(1577,1094503917571096746),(1578,14020088505352482938909),(1579,819708463931637777),(1580,15436529718),(1581,123615100291544634567647238),(1582,4611978784841981575194),(1583,122105197422654854925770786),(1584,1139531114798727325),(1585,1490998),(1586,133605831155925),(1587,1094503917571219669),(1588,37783396411922745173434393),(1589,1585335794821455960),(1590,1139544860908757149),(1591,1094478076094881962),(1592,1058470171877130378),(1593,1085497266528559277),(1594,1288079523287638030),(1595,13651113095330338922551),(1596,1103514961828012178),(1597,571996609764109550677930729494),(1598,1008921229120831632),(1599,581898014643004523021019062423),(1600,8966135548799832473746),(1601,1040455772025569414),(1602,76473561110659443088392348),(1603,111829918476942290041921591),(1604,15369437304),(1605,11437499272096421175334),(1606,1085473625619234989),(1607,1121528813870399654),(1608,1049448125859946630),(1609,1121528814205796553),(1610,837756402579128347),(1611,16107962464),(1612,3209985700644520189966),(1613,810742502202261534),(1614,9335169527061367193780),(1615,9298244509318241452204),(1617,1094503917571063974),(1618,1094503917638443174),(1619,102816753819818),(1620,127008760971335),(1621,76473487157030168680571050),(1622,1139539913509134509),(1623,1134992874514653275),(1624,9150287705671201398812),(1625,9150566928848098377817),(1626,72846340947976033335263408),(1627,1139543212648366256),(1628,1585320401054588945),(1629,846779545893945483),(1630,76473265980763713637466300),(1631,1135040155125456974),(1632,1139547611231781052),(1633,9002956969457071571008),(1634,1085496716369961130),(1635,824250551634026526),(1636,74960522106096258035064984),(1637,5111783787408652626005323712725159),(1638,8892199937224012447774),(1639,134702725243019),(1640,1134986279256858705),(1641,134705611301043),(1642,1139516821147680944),(1643,8560298174177856389209),(1644,1121528814205984944),(1645,10603585566),(1646,1139547610761617589),(1647,8892199938323725557814),(1648,29319808793399880902377501),(1649,67707852749232456374354064),(1650,9335174003719671251113),(1651,1008925627905581208),(1652,702640713217220636),(1653,869298094457921712),(1654,119860794843274),(1655,1058471821681836236),(1656,129207986045146),(1657,15772459226),(1658,16175112368),(1659,1135033558256771143),(1660,1121530463808970936),(1661,1121523863249158325),(1662,9187523484988258820246),(1663,9298240006267967209642),(1664,1116991675178483832),(1665,12765628834200420999194),(1666,8043492070650799120522),(1667,8633923006042299793579),(1668,8633945524040772264114),(1669,9335137998014611202235),(1670,968375087236792473),(1671,76171477315281164759933111),(1672,1139543211641372845),(1673,5111781311830583955540573393682601),(1674,13651113095330339184727),(1675,76473708765689468830515373),(1676,1067456478330634413),(1677,309521584070549423607439925273),(1678,76171477310752275358351477),(1679,124806650757288),(1680,8412557571359201657000),(1681,564559297457987292910505246854),(1682,103367400738063698075312153),(1683,68915893003520062491336849),(1684,1094477526137757831),(1685,68915671629080378624761991),(1686,103367622207080622914215958),(1687,9298262511619103187123),(1688,968375087236792467),(1689,69823878640316744065187990),(1690,2776753146807133431361649503148278932275609734),(1691,5111783787408689352836095596200105),(1692,76171514217785310546690228),(1693,9298280542513306992820),(1694,76171514204268461733347497),(1695,11437499272096421175318),(1696,1139513522210095258),(1697,15705358383),(1698,981870484633411611),(1699,10552519480646496935950),(1700,1139516821147631786),(1701,9187564043226314096808),(1702,6862891406993494630427),(1703,1139544861982597307),(1704,1035926881885814886),(1705,8929251051358054056050),(1706,10551947470166701629457),(1707,11437373169657520111647),(1708,1121502422369714342),(1709,7932973744041330139274),(1710,1121523315305357481),(1711,15033172015),(1712,1835104),(1713,1288072927291629590),(1714,2398328957001978265617),(1715,16711983320),(1716,15704113199),(1717,1916975),(1718,1080969476101775532),(1719,138555110088899),(1720,1121498023584800846),(1721,1099011913835569335),(1722,227051231723542),(1723,122408351372412926619615298),(1724,123315045737123898500644930),(1725,14362001455),(1726,1040432681274515591),(1727,20771215915288153484462596383238602758),(1728,7895909093815544946774),(1729,1288072927291629594),(1730,152464613262206036424844822986513319297041),(1731,7895909072372517560347),(1732,1085497267669303441),(1733,8966135553199758000274),(1734,11437274089915626496022),(1735,16617155289764583561958757454873444358),(1736,1094503917571088550),(1737,626470506366924345523415040176),(1738,1139547611231649980),(1739,13023919262985399754778),(1740,1139543212648005749),(1741,1121528813869441105),(1742,72846193342493847952310448),(1743,13651694059682269716535),(1744,14020088509750865256508),(1745,262474119626695491017844785186),(1746,9335174031210683621558),(1747,1085497268072161446),(1748,122406174417886809864421391),(1749,1139543212648169648),(1750,7896026205551489368087),(1751,76171477315281164491440278),(1752,129206173704365),(1753,626472924476817976968210743453),(1754,1085497268072161425),(1755,1121523314298642585),(1756,103916131229862),(1757,10551947481162623344671),(1758,15705047104),(1759,6715317470896962609180),(1761,16912449583),(1762,16643981359),(1763,9298276025712023183453),(1764,123159933337687),(1765,1116958684795772945),(1766,5030513005692654463329077811666961),(1768,794805261370153629236947197966),(1769,79),(1770,41209962542634225363591805433175990289),(1771,10604380175),(1772,8782746403573205529155708194529294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343c20e8d1d13a9 0x340468f86c7094a 0x12946e54ac5858e 0x8525b5c5430a8a) (w 0x1c9c5578903094a 0x2aa40268b6b0eda 0xb1c4c381750a72 0x1f0416e82e70236)) (q (w 0x5146e4421585aa 0x1ee40cf8ab3130f 0x1f743e389fb094a 0xb9c16e82150faa) (w 0xb1c08b811b0f82 0x5541b0421585aa 0x287c38f8b6d0a86 0x5563868a390dda))) (q (q (w 0xc5c18e821906b5 0x8e430f89a285ab 0x19e41b285950c1e 0x1b9420989c10e3e) (w 0x183e0b489e70dd2 0x29fc244840f11dd 0x1db43b189f11492 0x129428680f30a86)) (q (w 0x241448188111166 0x4a435947b9906a 0x5b40b580f101da 0x6c44f888b90112) (w 0x8f411d82d30eda 0x14346268c4b0a86 0x230442b88b5101a 0x1b6409d47c1894a)))) (q (q (q (w 0x8d40b647c78d5a 0x3cc5a2868f1aae 0x8d625287c1059e 0x20c440382cf1895) (w 0x2a3a347c4a5046a 0xa1c4a18c5f0112 0x71c13386b305aa 0xac40928129024e)) (q (w 0x3cc0aa860f1aae 0x222c4158851059e 0x1a3c4958989119e 0x49c6d447c1894a) (w 0x317c4f88a7f16da 0x312c2a182c90eda 0x250242bc50d189a 0x1a5a45aca7f0112))) (q (q (w 0xb2462f873107d2 0x1d8c1b18545164a 0x1b9c3728a590e3e 0x215c25184a1116a) (w 0x2334427850d065e 0x261444389a91052 0x1ee402687c1124e 0x1cc610a817b030a)) (q (w 0x2052460c0db16cd 0x2d9e02689278c02 0x18ec44189811575 0x214093843b06de) (w 0x5b40b484870102 0xb5418b80db054a 0x311439e4b718582 0x1cf60db876906b6))))) (q (q (q (q (w 0x160c29e8c7f0585 0x172c54d861906f2 0x34842ec81ff1186 0x260c4cf89990e7a) (w 0x1cf607a827b04e2 0x3e439982031091 0x1cf4160831d16e2 0x317a39ec0f50902)) (q (w 0x220c4c089230d66 0x36c07682c104f6 0x5ac0b48081010a 0x53469487329107) (w 0x4944418dc9109a 0x296445585fb0e7a 0x1d8c3b289f11492 0x8f411d82d30eda))) (q (q (w 0x312c2a182390482 0x2d9c286832f189a 0x8ee252804d01ea 0xc6211ec43b1ae5) (w 0x1cf611182d3843a 0xd6c55583db0a79 0x1321adc2030632 0x8ee11d88839b86)) (q (w 0x80c491c5fb1335 0xb0418e80f90352 0x2dc649480f5057e 0xb0c0e885ff1325) (w 0xd6c4914c4581f2 0x2dc41388c450ed6 0x8ec02680f50902 0x1b9a1adc18502f6)))) (q (q (q (w 0x5340b489631786 0x34a416081a901b6 0x494494827b0f06 0x1c7c5c1809c9247) (w 0x1b94209805f00b2 0x3e40b485d30ed6 0x5ec42780db022a 0x17dc4cd4b71824a)) (q (w 0x13d44c985610b9e 0x1dae3b5814f03a2 0x27c41b1823102d5 0x110c5f2875d0e4e) (w 0xc4c3b5814d12c6 0x26945b882c10586 0xcbc1ad81251246 0x26a4414884f0a1a))) (q (q (w 0x5ec0c2804d0476 0x10ec661423b81ea 0xa9418f84871156 0xb0416a831701b6) (w 0x15dc6d14313920a 0xccc19885b703c6 0x2b2c33b86290ce6 0x9ec48086431156)) (q (w 0x1e2442f88f704ce 0x27043b28a590ec6 0x78e28685430ece 0x78c16088c10625) (w 0x1d8c524876d13e2 0x12942a1876514b2 0x240c48288110a1a 0x1cc411d88350627)))))) (q (q (q (q (q (w 0xcc610a817b030a 0x1294625868f1015 0x7fc5e94333858e 0xc7c2098319043a) (w 0x209c0708c2713aa 0xd6e62582d504f6 0x15640fc80550b79 0x280c4f988230d66)) (q (w 0x3842a081b104f6 0x19dc18f868d03be 0xd841b288a10cf2 0x1d9c393877d1382) (w 0x204c163876d0ec6 0x1561048809103a 0x205404184171afd 0x3b402a85430a8e))) (q (q (w 0x4940b4816b01e2 0xb9c16e89fb06b6 0x202440f88070666 0x312c5a28813103a) (w 0x23ca02ac4a5058e 0x35cc21d84f317ca 0x19dc32086431202 0x1d8c3b381431382)) (q (w 0x78c16e854305aa 0x20d440887b90a1a 0x15625282c700aa 0x99c0f1cab705a9) (w 0x55430782b1024a 0x241425282c701e6 0x17ec4ce41559056 0xc640ff8333809a)))) (q (q (q (w 0x1db43938361063e 0x94c39e861c86b7 0x104c4a1841b1346 0xd6e482835b0a8e) (w 0x77c0d88da9115d 0xd940b58679064e 0x1c9c4f889c106c2 0x2624495876d0ece)) (q (w 0x5aa0efc2091116 0x187c0418595122e 0x1cd44d186b504a6 0x104c4a184170836) (w 0x150c2a385070a16 0x183c07880ed03be 0xb744fd835b024a 0x21440aa88cf05ce))) (q (q (w 0x24144c5888b1056 0x129402a892b1312 0x22d44234055858e 0x26820aac481119a) (w 0x1a5c2e886050e76 0xb7468081df8826 0x287c2a2815505ce 0x1c8439286e514b2)) (q (w 0x14341978c4b0e3e 0x26a4414884f164a 0xb1c08b80551206 0x8540c2817b0662) (w 0x85603d804c82ab 0x3582193c9ad02d5 0x12c066415582aa 0x5640ab864b0c92))))) (q (q (q (q (w 0x1c8436f832f0892 0x8c4026404b964a 0x2c4c198ca7f019b 0xd6e342849f18c6) (w 0x105e26a85a91191 0x127c30686870662 0x287c1b185430a8a 0x1a543d987b10e4e)) (q (w 0x1d221adc35b0c82 0x2c4226813b0db6 0xe6c05789ce8a0f 0x21b436d87290276) (w 0x296434985690e6a 0x1e4c06683630e42 0x128c1b5840f004a 0x14428385cd0916))) (q (q (w 0x3cc1648a7f16da 0x142428284ff18c6 0x19bc51c8a4906b6 0x142e62b87c28a0f) (w 0x29fc04784070f99 0x105a285c5470a16 0x93619887c3049a 0xd8c285849f0d0e)) (q (w 0xcc6283871f0ec6 0x1d8c3738a591561 0x21fc0d844178dca 0x15a4107861d1aee) (w 0x1e4c283c6930ba2 0x104c306836f0756 0x8e42a385cd0912 0x15de07985050a12)))) (q (q (q (w 0xdae1b5836f0915 0x6c443c859d10fd 0xdac2548d770bee 0x1a4c2b4820f0c0e) (w 0x128c34286870c82 0x3cc1648577093e 0x105c284850518c6 0x1c7c3b1836303b6)) (q (w 0x1ba43728a591486 0x6c633783310dce 0x1ab40d281a10569 0x94223813b0db2) (w 0x17341b5848900a2 0x318c0798a7f16da 0xd8a198ca391492 0xcc438f87630a16))) (q (q (w 0x111c057862a8663 0x15a439786d90276 0xd8c3908a590d26 0x2db41b58051019a) (w 0x1e2463180f314fe 0x9341b1413b9492 0x1a1c320813b0e3e 0xcc424f84a30d0a)) (q (w 0xd6c284850509fe 0x15fc1cd413b8362 0x21b415a87290052 0xeac283856b0c4a) (w 0x1224209860d080a 0x141428485470b9a 0x936079836b0472 0x1adc2db81a50c51))))))) (q (q (q (q (q (q (w 0x83c3038d790952 0x1a1432086930ad2 0xdac126849f0946 0x318c0ed80f30592) (w 0x1d8c284850506c6 0x296435c8a430e3e 0x1ba437284170f16 0x4ee0d8813b0dce)) (q (w 0x68401180af0f8d 0x355c158836b00a2 0x318c0798a7f16da 0x28e4524835b09fe) (w 0x4ec1b0871f0dca 0x6c6116804c8277 0x8b60d280af1109 0x4ea126c23f0099))) (q (q (w 0xc5c18f833f0686 0x187a198c1510606 0x352c6a144478b52 0x14263188507932e) (w 0x47406a86850cd6 0x7fc10d804d02c6 0x4ec0db83430632 0x61419881510606)) (q (w 0x116c27b853c8277 0x58c342805d098e 0x34c13b829f04ea 0x4ec0de833f01a7) (w 0x5d40c283310902 0x16a44c7413b82aa 0x116e3438c1104eb 0x13dc39c89570de1)))) (q (q (q (w 0x15fc21d805d0736 0x58c20283ab0052 0x47424484870a8e 0xad40d0845b093e) (w 0x1b9435c8a430ec6 0x3cc0c28a7f0dd2 0x5d40c28dd703ae 0xa654f87bf04ce)) (q (w 0x1b9402ec49f1721 0x14f2285ca7f08b6 0x1204014857789b2 0x24a014c15502ea) (w 0x141427f87d112ae 0x150c2a381a10756 0x1d8c15a836b0912 0x1ba437286b91486))) (q (q (w 0xa2049c0f314fe 0x6140aa848101a6 0xc7c194832d02ea 0x1a1428482828053) (w 0x1340b1811d01a2 0x6f40db81ff0436 0x5540c283310052 0xa609d831f0632)) (q (w 0x318a069c1ff188d 0x9343e840298052 0x1c7c20b836309fe 0x10946bc413b8dca) (w 0x127c198c5430a8e 0x2c0eb845b0d6e 0x4fc3e8895710de 0xeae0a28a9f0606))))) (q (q (q (q (w 0x116c56f8d1f1b15 0x150c26f849f0886 0x49424083ab09fe 0x350a1d5c145027a) (w 0x7fc026899719b2 0xca41d5821d042e 0x51418a813b065a 0x1b943b186e714de)) (q (w 0x2db43748a4306d6 0x13209dc0f3024a 0x229c39a422f845e 0xeae25184a11af2) (w 0x1e5419884a10c9a 0x14263e889570d6e 0x1e4c348856913c9 0x15141f184a30942))) (q (q (w 0x142427f8b410a86 0xb241178363065a 0xac431181a103b2 0x4ec1338283056a) (w 0x29bc0a2813d0cde 0x1c7c35c86e714b2 0x290c1b586e50ec6 0x3cc0928b6d0dd2)) (q (w 0x1c401a813e8277 0x122404984ff0726 0x127c08c811f0a86 0xad434281c5045e) (w 0x6141818267053e 0x290c35c80f3028a 0x2db437287630dd2 0x9241b24093824a)))) (q (q (q (w 0xeac19841d98596 0x255c43781d90d6e 0x181425442498fa2 0x128c25085690b72) (w 0x150c2a2869107c6 0x1dc412484ff1682 0x61404982a90c82 0x29bc0ae815b028a)) (q (w 0x1d8c38f86e714b2 0x1ba4521836b0dca 0xa1c079812516da 0x24e0ae81850276) (w 0x1a4421e85b90951 0x29bc52c8b4109be 0x1b9c2118425084e 0x4ee27f81690ba6))) (q (q (w 0x105a124c5ff0099 0x13fc0b4813b065a 0xa40498c628277 0x7fc541402982aa) (w 0xf8e0ba89868127 0x20ba213c5fb0099 0x2db2014c1750052 0x150a284c0f3149a)) (q (w 0x5a42dbc4df0906 0x1c943728143143e 0x13fc12683650e3e 0x99c28487c3117a) (w 0x34c26a45b9824a 0x355c117836481a7 0x1ba437286b90e3e 0x16e418a80d316da)))))) (q (q (q (q (q (w 0x8be0a2815d024a 0x135438f80f30d55 0x16e618f834306c2 0x16c3df838d00dd) (w 0x16e418c81630436 0x15dc3e3421b84ce 0x8c5b68051015e 0x292453f8d5706d6)) (q (w 0x1c7c07986e51472 0x16e41b084d5034a 0x86c18b831f0686 0x5441818481045e) (w 0x287c2db82b0815f 0x1c7c3928a390286 0xc54126826706ca 0x51441f84ff0126))) (q (q (w 0xc62117c343024a 0x326c1a1822f1476 0x46c05787bb1062 0xa416382f105f2) (w 0xa60c2817502aa 0x29ca057c6f30669 0x151c24f86870be6 0x29fc37287630bfa)) (q (w 0x5544a18cd100fa 0x5d442881850fbe 0xc5a117c029119e 0x46c10d888d0686) (w 0x8bc16382f105f2 0x554014885107c6 0x256a014c175030a 0xb0c02681d10bfe)))) (q (q (q (w 0x46e07a887101f2 0x108c4c087930275 0x10f422184830946 0x137c2a1854506da) (w 0x29bc3b183291682 0x19bc37386e5082e 0x8540b5421b89fe 0x86c08d422f824a)) (q (w 0x8bc13d812505d6 0x190409d411b8f7a 0x6409f83690e3a 0x36c08c80f90d0a) (w 0x5040a2811b0582 0x3d40c28303024a 0x2acc690411b85d6 0x46408e82c303d6))) (q (q (w 0xbac54f86850d06 0x1da4559800a823b 0xc6402d81628277 0x90c2758a1480b7) (w 0x16a416180db009a 0xc7c1a18d2103d6 0x1a1c09d81ad00b6 0x34bc61c838301aa)) (q (w 0x5d413d8271023a 0xbac07a8a9f030a 0x7ac0088c148437 0xd0c08c80f90d0e) (w 0xc5c16082bf067e 0x2a7c08d821b063a 0xa40aa82eb01ea 0x3e466382c28237))))) (q (q (q (q (w 0x86e07a81410e66 0x326c117c5a504e9 0x4ec399805b0686 0x34bc61c80d50d0e) (w 0x5d413d8271023a 0x93617580f5153e 0x326c13ac1eb0d0d 0xafc19f83430232)) (q (w 0x86c12683170582 0xa417581750236 0x17fc4ca411b82aa 0x3e4161804d03a2) (w 0xbac07a8141146a 0x93603d8a148437 0xb0c12180db009a 0xd0c69081eb0b52))) (q (q (w 0x4ec51a805b063e 0x34bc61c80d50d0e 0x2a7c13d8271023a 0x6143ef82eb01ea) (w 0x223202dc17510a2 0xcfc1a1811904ea 0x16c18b82c1057e 0xa4175811b0436)) (q (w 0xcbc40a402982aa 0x46e20b835a80b7 0x96408ec5a902fd 0x1a142548b9e8277) (w 0x12842f985f9082a 0x207440a849f0946 0xcbc196836b0a86 0x105c52c8a430ec6)))) (q (q (q (w 0x174c37386e90dca 0x2d9a10dc0f316da 0x1adc1d542758a1a 0x105c348832d0ad2) (w 0x1a1432086e714b2 0x1b943b18543093e 0x1ae416582b0865b 0x208a196c6e9065a)) (q (w 0x1aba19ac1ff084e 0x190422482cb0592 0x21424f86a90d0a 0x29fc104804d10ae) (w 0x2dea19fc32f082e 0x150c589876d0362 0x99c14f8685093e 0xd6e044804c8363))) (q (q (w 0xca4196836994fe 0x2024409826701e6 0xdb420b836886db 0x24d419f4369902a) (w 0x134044890710ce 0x105c08d833f94fe 0xda41978129024e 0x21c3e343698436)) (q (w 0xb2419640838106 0x27c041816d0e16 0xc0c16a828304ce 0x21e404881301e6) (w 0x2c43b18a490b99 0x29fc24f80830a86 0x99c14f832d0d0a 0x295a041c28701e6)))))))) (q (q (q (q (q (q (q (w 0x29fc203840f093e 0xc7c15284170d0a 0x20540438083062e 0x3cc18188131012) (w 0x105c19f40838436 0x3345894087865e 0xc5c1528685093e 0x29fc043811b0362)) (q (w 0xcbc0948127082e 0x20e079821b0106 0x17cc462879b1191 0x1434043c8b90bfa) (w 0x13c204fc80d065e 0xc62066c6330c6a 0x207c18f87bf066a 0x28e438f8b2506c2))) (q (q (w 0x46e13380f30562 0x24f2043c32f010d 0x17fc2fa89390f36 0x374c197804d0363) (w 0x18040d8421b96ce 0x24f42ce89388363 0xcd60d8804c865b 0x143440385391031)) (q (w 0x87c66c433f995e 0xd6c4a1436d8446 0x2c6c53f43ab9932 0xcbc286833487c7) (w 0x464342433596ce 0xb5418b82c1054a 0xcd4441443d85d6 0xa654581550052)))) (q (q (q (w 0x35820aac23f0499 0x17459f40298052 0x143453f859d0dca 0x205445c8939127a) (w 0x370c30085ff0bea 0x6440c3804d09d6 0x1760be882f02fa 0x2daa126c4a50a85)) (q (w 0x250c3e687630a1a 0x29fc30086e5102a 0x12862758c490907 0x150c254c4a50fb9) (w 0x17bc49e44d596d6 0x33a45f645778bf2 0x33445f645b79052 0x13542db850d1352))) (q (q (w 0x61c250804c8b73 0x20bc02e817d0322 0x95c08e405d82fa 0x1f3420d87d8823b) (w 0x16a469044a195ca 0x17be59f85bd9086 0x2112302c5f50099 0x42303c7ef042e)) (q (w 0x127c2f7460f999e 0x17be2a285430942 0x464315c1eb0585 0x1a543208b6f0d06) (w 0x34843b48d35063e 0x2a7c07a817d0c0e 0x375c0b5463585c6 0x27c452c8635024a))))) (q (q (q (q (w 0x6442f7876d0eca 0x17be1718a9f02fa 0x17ba31ac5f31049 0x9d6441818704ea) (w 0x7ac3078dd310d1 0x46407c8b3f16de 0x9d416082bf14c6 0x1741718a9f01ea)) (q (w 0x17fc49c42758052 0x183e02685ef8c02 0x36c09286071a66 0x85610a816d02d6) (w 0x24dc5ca85fd12f1 0x15b41c4856f1232 0x192410a87bc8c93 0x12042dc876d13e2))) (q (q (w 0x2d646898d1e842b 0xafc6b78d8b0352 0x27c46eb816c8c97 0xb0406d85b90eda) (w 0x19de0968b1c8c9b 0x6440c382750429 0x9d6014805d05c6 0x1a361388ccd142d)) (q (w 0xc5c18a80f918a1 0x20e41b3868d0582 0x3d40be82751436 0x3584014805d05c6) (w 0x9d62f9896e8053 0x265c6a1863119f1 0x134283855f0a0e 0x318a283c1b703fe)))) (q (q (q (w 0x134285c07b0a16 0x141c54f82770f7e 0x127c1f18c628d57 0x142c3df829f0d0a) (w 0x7221f1ca9f00f6 0x1cc05881a10afe 0x17341b5848900ee 0x76453f8b6d056a)) (q (w 0x1c9c4f8870f1492 0x150c079876d0ec6 0x2f5a039c49f18c6 0xf8c039868508f6) (w 0x13e428382670d56 0x57c18c8a8b0f7a 0x1ce014819f02c2 0x128c52982451205))) (q (q (w 0x13403d8dd5094a 0x373203bc0730902 0x108c39540b194a6 0x129416787088343) (w 0x241446789a901e6 0x99c03980770393 0x1cc382802909f2 0x20c13b836880e7)) (q (w 0x22ca03bc1851516 0x61403b8083813e 0x14ac27484d909f2 0x220c0148073030a) (w 0x1343478dc480ef 0x72403981850f72 0xa427c826700ee 0x1ee411a804c80e7)))))) (q (q (q (q (q (w 0x1ce039882e80ef 0x14aa04fc9df0099 0xc5a0e4c1750a72 0x2a2a0ecc16102be) (w 0x1c41ff82391626 0x150c3b689f114fe 0x14bc441808309f2 0x1a1424f8477023e)) (q (w 0xc5c587831f033e 0x14ac27482d5037a 0xa40e4807303b2 0x1de03b804880e3) (w 0x1dc4d487c10099 0x1cc0ec80710f72 0x1122038c0290392 0x86c4278abf059e))) (q (q (w 0x213442888351062 0xc7c587863b00e2 0x13a416a8317037a 0x1cc0ec852b09ca) (w 0x1c601481c909f2 0x1efc10e861d0485 0x104c11c808f0faa 0x287c38f854506ca)) (q (w 0x3264158870d1472 0xc64069826701e6 0x67c545816102be 0xb1c01481c909f2) (w 0x1ce03882f905e2 0x46c64c835b11dd 0x21c406407784ce 0x233a03bc0771166)))) (q (q (q (w 0x14ac27480770756 0x13e41338073030a 0xbe417882c70052 0x13a4295407380e2) (w 0xbc403981d905aa 0x12a2039c0710052 0x287c026854300f6 0x3cc64c82b10e1a)) (q (w 0x1dc05887c280ef 0x72427c8481030a 0x1cc13382c70052 0xd6c64c407780e2) (w 0x67c02a88cd1282 0xa40e4826700ee 0x1cc0388117058e 0x14ac27481e280e7))) (q (q (w 0x129404f407783b2 0x24c64d82f9109e 0x6140af83190f76 0x86c427408382c2) (w 0x20c4038c4b094a 0x1cc42888351062 0x1c416380770532 0x1c601481c909f2)) (q (w 0x23f2039c47b1a5d 0x1ef42fd807b1bb2 0x7fc02685430eda 0x46416181eb1a42) (w 0x32243428683093e 0x1cc27c866f05d6 0x58418c818500e2 0x1352041c02902be))))) (q (q (q (q (w 0x1ec11f87010eda 0x1ef2043c4a50fba 0x1c401481c9004e 0x21c4814027830a) (w 0x13427c8027094a 0x9e0148071030a 0x9c468081ff07dd 0x150c3ed89ee810f)) (q (w 0x13e404384a50f92 0x57c0b08319030a 0x9c17382c70052 0x21e038808304f6) (w 0x21c43081ff1b79 0x57c0b0831904e2 0x20c01382e70052 0xcd4545402780e2))) (q (q (w 0xc4a041c0271106 0x67c03880878476 0x20c01481c9004e 0x287c0ef8544811f) (w 0x2c94390872514b2 0x240c4d48829065e 0x45c17380551a02 0x9c427c808f058e)) (q (w 0x724013819f00e2 0x21a013c0830052 0x14ac0cf84e9087a 0x72401381d900ee) (w 0x20ba013c0710052 0x9e01380290392 0x16f41618d3307ed 0x1a0c54f8119099a)))) (q (q (q (w 0xd9a02ac2e30d0a 0x15410a8a1b0d1a 0x181c0c881c900e6 0xa40c3852b09d2) (w 0x156013805d05c6 0x193452e86c30d09 0xafc18b81191436 0x13a430380550582)) (q (w 0x64402e852b05c6 0xa40e48027030e 0x8bc34340279ac2 0x13fc20e89308053) (w 0x2dda02ac5430a8e 0xf1c268405d8c02 0x1c6342868308ee 0x187a039cd6b0099))) (q (q (w 0x35aa03bc5a904b2 0x17d449e408383fe 0x23e02680878c02 0x1fa2049ca211289) (w 0x1fb204fc9db189e 0x2dd2058c9db15da 0x3a43f140d389fe 0x1fc208bc4810fe6)) (q (w 0x7fc461411b8c02 0x7262ce8686823f 0x13fc2fd85ff0151 0x241c4338931127e) (w 0x78e0728d6283bf 0x13430081df1285 0x70c008821083bf 0x198417886848423))))))) (q (q (q (q (q (q (w 0x58c2ed806e842b 0x87400780d1040e 0x1be6ca86a70506 0x2c6a068c6530c8d) (w 0x53a0b1c9250a02 0x4210dc0150022 0x2aba11aca67068a 0x8fc3938701058e)) (q (w 0x1f642ea87d68477 0x212c2ea88488487 0x27ea122c5f50bf6 0x346216ac2e705ba) (w 0xbc3514313868a 0xb5416043358682 0xd6e280867685ab 0x1a9c32084f913a1))) (q (q (w 0x12c40d043698d46 0x150c2a28137095a 0x3ac3728a1f02d6 0x359438f872501de) (w 0x1caa0d0c07b159e 0x3ac25684b10842 0x5a42a185450102 0x1c943728a1f18ea)) (q (w 0x4b428089f50e3e 0x1c7c0778d7486d7 0xdae09689f506d6 0x5145f8806f062d) (w 0x67c630851b068e 0x185c04d8cb680df 0x21c49c859d0baa 0xeae3008d6b0bfe)))) (q (q (q (w 0xc5a1f1cd070629 0x18621fbc6a709d2 0x354a1ffc5a904b2 0x8442e4443d9306) (w 0xd143aa44499a3e 0x14f41d5806e8947 0x1be02680270902 0x24f2169c34505a5)) (q (w 0x18046b585f50baa 0x35aa266c04d0953 0x369449c45078946 0x142e3008d6b0bfe) (w 0x14ae280849f0151 0x205449f893d17be 0x1efc48388671262 0x35ac2fa85ff0bf6))) (q (q (w 0x16f624086490c02 0x133466e85070a16 0x142c02645db809a 0x24fc295845a8a17) (w 0x219c49888151ae2 0x17fc2fd8211120e 0x116e24086490c02 0x116a295c4131b55)) (q (w 0x350418e83450a16 0x13401385db062e 0x1bc0b8853902ea 0x3442037c04d1abe) (w 0x141c026450b868a 0x135428085b68a0f 0x10746048ace89ab 0x258c45e87d1094a))))) (q (q (q (q (w 0x1f7416787c28b6f 0x13545108ace8bb7 0x22e44a089310f9a 0x2bc42d08b948c9b) (w 0x18c41c2838107f2 0xa7c33485290f7e 0xc5c35386a308f6 0x8fc2ed466994c2)) (q (w 0x19a418f836306c2 0x16dc26a876d0e4e 0x1204266808f0c9a 0x357c2838a8b009a) (w 0x14f40ba817102f6 0x1bc02680270902 0x1942e1820689ab 0x1a9c2b182d309ee))) (q (q (w 0xd1c0a286a5062e 0x1b1a283cc610a36 0xd141a0809b0f52 0xb3c2528369177e) (w 0x17fc45c89411272 0x133404386011ad6 0x81a04dca8b009a 0xc5453385d50626)) (q (w 0x1c7c1b0831f07ee 0x99c12086e512de 0x3cc3858a8f14fe 0x24cc45f8a5f0112) (w 0x67c04d884111ea 0x1bc26a85390a0e 0x3032037c04d004e 0x2a4c27b80650b86)))) (q (q (q (w 0x5143528d950d4e 0x26e630851b068e 0xafa120c3db0b95 0xc4e00580110352) (w 0x3d404d83ab033d 0x120429e806f05d6 0x116a04dc027009a 0x13418c8d6b0946)) (q (w 0x16f222dc27104f6 0x9ec026845b068a 0xb040268d5f04e2 0x5d429c817102e6) (w 0x1bc01382eb0136 0x116e2548c9c8137 0xb04138827b009a 0x17fc699893889ab))) (q (q (w 0x13541a286490c02 0x327226ac04d0902 0xc5c3df827b05a6 0x14a452042d394c2) (w 0xb4a1c7c38d071e 0xb9c16e89fb068a 0x5c40b9838f09aa 0x9c240853d02ea)) (q (w 0x1a9a169c09b00de 0x135627482dd8952 0xc5c13d827108b5 0x1ea222dc04d09aa) (w 0x21c363893904b2 0x13563008d6b0bfe 0x116c2b1c3450682 0x141c0cf8027009a)))))) (q (q (q (q (q (w 0xb4c29c80270136 0x20c18a406f80de 0x127423a866b0c66 0x48c1e48045005a) (w 0x1a1450881b7037a 0x59a016c53d0986 0x6443484ff083a 0x28d409f88750e66)) (q (w 0x14f401680db01f6 0xd0c0a0813d02b6 0xc0c0cf84eb028a 0x36200cc171024a) (w 0xe1c0218123016a 0x2d423f80d8805b 0x205419781b08087 0x173a04dc94311de))) (q (q (w 0x2fc38d82830c62 0x160424e40d9862a 0x26404b861d0b5e 0x6dc0de802d0246) (w 0x53c06080f7030a 0x2aac11180630b92 0x10c0b881ff01b2 0x1a1403981bd030a)) (q (w 0x5c429e84c31422 0x5aa016c04d0032 0xcbc2868089082e 0x24bc4a9883d102e) (w 0xb429b894711e2 0x4940b88019030a 0xcb200cc04d00de 0x1f42016c5f50bfe)))) (q (q (q (w 0xc62021c7df09fe 0x6402683430106 0x107411f8a328033 0x1f3c40b8aa9065e) (w 0x251c478892f12a6 0x18e0cf853b0a72 0x66026806f0032 0x1db2041c47f016d)) (q (w 0x180404d40998dde 0x2de0c2804d0137 0x2241978bd918e9 0x23d44aa89331036) (w 0x190405b89751082 0x14f455484c30d0a 0x2de0bd8185009a 0x35ea06cc5e50c39))) (q (q (w 0x6405b80fb8a6e 0x151200cc04d00de 0x287c32086911b36 0x1c9449c8b9714b2) (w 0x2abc2ff893d0e42 0x23bc3e684ff0bea 0x2aba05bc3ed1286 0x2da09fc41d1446)) (q (w 0x2de026853d1ba6 0x357c05b85371135 0xb1c026806f02ea 0x4fa05bc0190242) (w 0x23c449787cf1552 0x67c29d8539128e 0xb1c026806f016e 0x1cf406c40b78032))))) (q (q (q (q (w 0x2df40928413129e 0x1b9450f816b0a8a 0x224592871f0e4a 0x254c41e88170a1a) (w 0x3660de88f1125e 0x48604e805f029d 0x14dc04dcaa90135 0x2c9206cc04d01b2)) (q (w 0x14dc54a8089064e 0x210447a89331036 0x5ec06c894712ea 0x6416380b7030a) (w 0xb200cc04d00de 0x134508802d8c02 0xc540ae831c816f 0xbc417c87bf0422))) (q (q (w 0x14f42618d67016e 0x1bc07d81750032 0x1340378063009a 0x18e1d3849c8033) (w 0x53c00480f70182 0x357c07d809a816f 0x1340378019030a 0x26e16781a08033)) (q (w 0x219c49a87cd09fe 0x22e44778941120e 0x14ec1f689431076 0x3666bd8d5f0c02) (w 0x4a407784150e55 0x5ac0b68545024e 0x12b425886e5143e 0x1434625871f0e4a)))) (q (q (q (w 0x293c40b8089164a 0x22ec4a9883d12a2 0x252443588f1125e 0x3ac02540ef9216) (w 0x1b940b58169010a 0xb3c0968b250e3e 0x25044838867102a 0x250c41d88b911de)) (q (w 0x14dc554860107da 0x6140bd8d6101de 0x1bc085801901b2 0x1bc6bd4019809a) (w 0x128c12e404b809a 0x1a9c66c8bdf02be 0x17fc25480871272 0x13406cc3471ad6))) (q (q (w 0x130c29d819f0c02 0x3ae00c804d0096 0x1f3404d84f905b9 0x25044838867126a) (w 0xfb441d88b911de 0xd1c283853d0c02 0x2b3a04dc04d033e 0x1f3c4a8841d0126)) (q (w 0x14e4478892f1176 0x1bc075809b0a76 0x1346af8019009a 0x24e41298cd88127) (w 0x17fc254808709aa 0x3ae26182150137 0x3be108821b0639 0x3ae6bd860101d5))))))))) (q (q (q (q (q (q (q (q (w 0x48a07bcd930d4d 0x2ce415380971ab6 0x327430e8ba3199e 0x36d424f8513197a) (w 0x24e41b486a70d46 0x14dc6b585ff0952 0x14dc1c789091282 0x24f42b181851266)) (q (w 0x24d440a82cf06d6 0x23bc4a0890710ce 0xfb4499883b1172 0x226c300817b030a) (w 0x13400c809301d6 0xac0ea401980de 0x7ac2618bf701aa 0xbac50880fd0586))) (q (q (w 0xac06c8d2e8057 0x3434261819f0d0a 0xbac037892f0a76 0xae6e9804d0032) (w 0x2fdc2c2845d0939 0x20c091803f03aa 0x9ec34282c303d6 0x343426180fd1422)) (q (w 0xac0c2804b0a6e 0xae00c82eb01ea 0xfe13d855d1b5d 0x189c19480b304d9) (w 0x24fc3218a290c52 0x17ec49c81a7007e 0xaac1818d6b0bfe 0x1bdc38189431282)))) (q (q (q (w 0x12b4258842310da 0x1db43c880550a8a 0x250c11f84ff0476 0x24d43e683ed1076) (w 0x13ac29b8941120e 0x13407e86010a76 0x327202ac04d1abe 0x24e419a86a70a26)) (q (w 0x24246b585ff0952 0x1804026853700df 0xac00c8055068e 0x134025853b033e) (w 0x27c463a40559516 0x22ac11880838f66 0x24e401f893f17d2 0x250c1978d6b0bfe))) (q (q (w 0x25041f6883b102a 0x180429b8aa90a76 0xd1426a403f81fa 0x2424254806f066a) (w 0xb52037c537009a 0x180403740939a42 0x12c015804d007e 0x2a2c02a81850032)) (q (w 0xc8c07981548033 0xfe17c80288057 0x1c7c185822b06c5 0x12e37386e5145a) (w 0x23543e6802b1285 0xae44d86011172 0x1d0a02ac60111a9 0x250c49c8175067e))))) (q (q (q (q (w 0x18042ff80871076 0xac02a8d5f00df 0x3cc18f8154812f 0x12a445c87cd0d4e) (w 0x14f40cf851b0c02 0x25c44d816501ab 0x2054670893081b3 0x5d429c823f0826)) (q (w 0x20bc3e689390f3a 0x18042ff84a9010e 0x25c06c805501d7 0x1346af8019009a) (w 0x205428681b0812f 0x15454286011286 0x357c0c2804d0756 0x25e00c8097009a))) (q (q (w 0x226c0b280d50055 0x12946e88ace8057 0x13ac42787bb1082 0x357c300864c81ab) (w 0x35606a81750a72 0x8fc406843f1179 0x1f0c52981750a72 0x35445f88b11062)) (q (w 0x6444d804d0056 0x12c59e402b812e 0x20541908815192a 0x312407980550c02) (w 0x6140bd8cdb1136 0x2a2c00c804d0056 0x25e02a804c8057 0x27e459e40d58032)))) (q (q (q (w 0x1efa06cc41704ce 0x17841eb81cd150e 0xb0467e866b0a2e 0x4642638bb90586) (w 0x167467c868716b6 0x21c48489391b6e 0x2a7c3008d6b0bfe 0x59429e812785d6)) (q (w 0x3aa094c02b009a 0x1804037883b02f6 0x24c4098881480df 0x354094806e81d7) (w 0x32da037cd61009a 0x132c12e82bf0b06 0x199c0dc81bd053e 0x73414240d58d46))) (q (q (w 0xd541a984490253 0x8cc62e40d581aa 0x4e402589ff0462 0x316c198413f8646) (w 0x3c43728a1f02d6 0x2cbc0aa871f0e4a 0x157406a41558646 0x307c36384cb05ce)) (q (w 0x250c254851b17f6 0x67c27587cd02aa 0xac02a81650a7a 0x241c0438d6b0c92) (w 0x17fc49c893510ce 0x1343008941094a 0xae00c889b00de 0x5ac11882331415)))))) (q (q (q (q (q (w 0x205464a83210096 0x594300802b030a 0xae00c804d00aa 0x55649e8dab1275) (w 0x56e2b585670ce5 0xae026802b1abd 0x24c43e6823f087d 0x5d429c817b102a)) (q (w 0x250441d88d5094a 0x6444d804d0c02 0x1346af802b00de 0x4641ea86868057) (w 0xbac16082bf0f6a 0xae0158a8a80df 0x172c6d58abd18f9 0x1e2c63b41198baa))) (q (q (w 0x15643738641127e 0x352c4ff8b971146 0xfc45c83ed1272 0x18046b585ff010e) (w 0xfe29d84eb0986 0x7ac24e80331921 0x284434282c3161a 0xfc07e82eb1a1a)) (q (w 0x27fa01fc04d0986 0xfb43e68acf135a 0x14ec27588b91282 0xb1c06a41678c02) (w 0x1c7c3538aaf0a26 0x250c372831f0952 0x4e409f89ff0096 0x24241f687cd1272)))) (q (q (q (w 0x35ac2ff8087126e 0x14ec27585370c02 0x13402a803f02ce 0xac29d819f0032) (w 0xd8c114830a807f 0x363a06ac7250e2e 0x150c23580a107d6 0x55c0ac89b70a8a)) (q (w 0x35437086ed143e 0x3ac40a83210a02 0x241c433893507da 0x14dc04280890102) (w 0x35630083ec8143 0x351c40a83210095 0x4e430085370142 0x64026805501aa))) (q (q (w 0x357c01f81850056 0x14ec0268cdb009a 0x6ba00cca8b0056 0x9ec6948d8b14ce) (w 0x1a541f487808057 0xdcc2c4403f8d22 0x6bc6c5405586f2 0x53a050c27b1a52)) (q (w 0x3ba06ac0070012 0x7340fb40ef8f7e 0x21c49c82590b42 0x52c43441598bfe) (w 0xd0c65d414b829a 0x5d614f87be82cf 0x5ee55e8c7d0c39 0xdd41c0852f09ed))))) (q (q (q (q (w 0x265a0c2c3770706 0x2e3a0cfc98f0aba 0x179c35341a184a6 0xc4a0d3c3550a4a) (w 0x13e45fd41b18f7e 0x86e563899a842b 0xf7424e8007074d 0x8ae2d0861e8453)) (q (w 0x8ee30e873d1a41 0x24e04982e71a65 0x3302136c27b05a9 0x271a141c5dd06aa) (w 0x1ed40d542d385ce 0x172a16ac31514ce 0x69c0ff85dd07ba 0x79c2c541a78a6e))) (q (q (w 0x144c35342dd83e6 0x20ec29c893085cf 0x20c429c88bc85e3 0x2424173893885f3) (w 0xb9e30085ff0952 0x1cda136c54104d9 0x31c2189c013002e 0x14e410880111a3e)) (q (w 0xc9e6df8828863b 0xcb645c82cf1281 0xcbe1aa835310b9 0x1d8209dca9f0275) (w 0xd0e008800b002a 0xda62e482190995 0x18dc31c80c3140d 0x4c1ba82008187)))) (q (q (q (w 0xfcc353436b86f2 0xe9e04683690b8e 0x16742ea8c31141d 0xf5632b86828757) (w 0x1a9a1ebc1c51951 0xfae2e3836909ce 0xe9a20ac501166d 0x85c10843a787d6)) (q (w 0x1eea22dc1ef07d7 0x345a22ec83b083a 0x4ac0b5446b869e 0x11fe0448c7488eb) (w 0x128e41d8d550f99 0x2124411808908e9 0x351a256c8e31276 0x2364498883f0112))) (q (q (w 0x23942cb88e88963 0xd2c68f44c791c2 0x289463a452f869e 0x1efc6c545638a02) (w 0xa6c15286388acf 0x165e63a84b08b0b 0x16be47589ff10a1 0x15bc2dbc4351629)) (q (w 0xeda2dec389071a 0x14dc42c43b78f7e 0x540d845db81de 0xab468641b18386) (w 0x4540fb42ad81fa 0x4560e682d30b42 0x6c46dc85830b09 0x20ca0fbccf5193e))))))) (q (q (q (q (q (q (w 0xb0a2f0c8d50112 0x17cc47245e583ca 0xda62b883688bcf 0x1dfc030862f09ed) (w 0x294421a820515ae 0xd9c55e85c50432 0x184c1b581191b56 0x17162ea83a70ada)) (q (w 0x18a62ec817b1555 0x1a8a317c597101d 0x1574297893f1b3e 0x17541d38b510ab2) (w 0x82c6c2464d91aa 0x15142a1846907d2 0x143434a86970616 0x1d8c3268943064a))) (q (q (w 0x1b94516878b14b2 0x1f3449c816b0dce 0x22e441d8815192a 0x21c46a8907126a) (w 0x16d430085f50bfe 0x644275818700e6 0x357c00c804d02fa 0x15c4265420b809a)) (q (w 0xc7668f831d07d3 0x11a635183f315a5 0x33543bb81ff0231 0x2d442f741198322) (w 0xfb404186968c9b 0x17443008943102a 0x13ac29e8aa90c9a 0x286c18f819101f6)))) (q (q (q (w 0x61c1b383370bb6 0x33d43f7802702fa 0x314c54d40838232 0x17645fa871b0c9b) (w 0x33d4077833903fe 0x13d43268bf48ccf 0x21643ba81ff0bb2 0x193629b8cf5004e)) (q (w 0x286c5e084830bb5 0x199c32683390ab6 0x20c17b82f305da 0x5f427581870232) (w 0x20e0c8830319ea 0x16742d380b7062d 0x130c19b829f199e 0x14f40778a5b1422))) (q (q (w 0x35ea05bca9f030e 0x184c05b8537004e 0x20c12b825102fa 0x4660b58cda816f) (w 0x1db42a142f393e2 0x114091849f05e6 0x14a40a783851372 0xc5c1fb812501aa)) (q (w 0x333c33282a7053e 0x298422484f91ac2 0xcf42ea86a70d46 0x95c128817d09d6) (w 0x82c0c381910106 0x11600c8073009a 0xa9e68f8cf101dd 0x112a1fbc9d70b71))))) (q (q (q (q (w 0x21b400186430e8a 0x150c23083a1007e 0x29643b18b4109be 0x109437386e514de) (w 0x158c63a812d0846 0x250c40a87cd07da 0x180448389351282 0x2aa46af84eb19b6)) (q (w 0x11401380fb0a7a 0x180c2da8187016e 0x1cc105819102fa 0x842001c019009a) (w 0xfe68f8c7119e2 0xbb4022c6010d8d 0x20c12b82510006 0x82c00c804d00e6))) (q (q (w 0x20e2868b7c8007 0x21a05bc5b9125d 0xe9a001c04d0006 0x6c207dc5d50a5e) (w 0x1efa105ccf50c52 0x82c10f8d1f06d2 0xfdc0b6420b8536 0x13ac300883b125e)) (q (w 0x1340c3806f1abe 0x343416080db01f6 0x5f417181910416 0x21c00c80730006) (w 0x5d4351406f809a 0x20ca07dc5d5071e 0x151467485970f4e 0x1bb450f84b10b5e)))) (q (q (q (w 0x13ac37e86ff145a 0x250c01088148417 0x241c49a883b05db 0x8dc30081a311aa) (w 0x351a105c4eb0416 0x25d440d83250f4a 0x82c46d8841152a 0x3ea105c4eb1552)) (q (w 0x11a435340fb84a2 0x3ec13082211b62 0xb0c13381c50416 0x13429e80fd1a1a) (w 0x6440c3807302fa 0xb8c03783670472 0x1bfa07dc0190006 0x71411b84130d76))) (q (q (w 0x158415f81f915c6 0x358432d829f0b96 0x347c27c84e714a2 0xe9c35386a30ada) (w 0xdac11c804d0baa 0x1b9a105c36704a2 0x32540b6850d018a 0x20ec3638943102a)) (q (w 0x36c6af860111aa 0xd9c12881870582 0x64427580fb0416 0xb8c0be806f009a) (w 0x31600c80730006 0x1d8c3008127016d 0x13ac66d816d0dca 0x1e9205bc5370322)))))) (q (q (q (q (q (w 0x206c192816d0256 0x2dc46d884112ea 0x13ac17182c301b6 0x1c4a05bc2670322) (w 0x33e45b78bb90ac2 0x361c46b412785c6 0xa7c139812686d3 0x49e1718a9f0f7e)) (q (w 0x287c0b585b906d1 0x24d417643a18dda 0x18040d188d5120e 0x336c1d086ff046e) (w 0x49c6af826709d6 0x82c06280b7038a 0x8e40c3836b04a2 0x1bc0c884eb06ce))) (q (q (w 0x1cc001817d05c6 0x3ec29b804d0032 0x2e02037c04d010e 0x14dc5ca85c9061e) (w 0xa9c1c4856f0ae2 0xce40d88d1f0386 0x1c6c6d840b7866e 0x343413882a703fe)) (q (w 0x180454840c58a7a 0x1ed418b8a670296 0x2164530802681f7 0x36c2093c2711a42) (w 0x3ec093877509ea 0x2dc1b380c50a6e 0x1bc07a818702fa 0x6400182e300e6)))) (q (q (q (w 0xd6465b808680df 0xb0c0f281eb030e 0xb8c039853d01fa 0x1bc0be81b70372) (w 0x2de00c8003009a 0x3161ba83db0365 0x64417185c5010d 0x13405b818706b2)) (q (w 0x6dc00c80730006 0x21a05bc06f0372 0x1bc05b812784ae 0xd9a05bc019009a) (w 0x13405b8127824e 0x64001806f05c6 0x31f41c382ac816f 0xfd430f8375139a))) (q (q (w 0xd9c1878cff0b9e 0x7ac0f4856119aa 0xb0c169827b03ca 0x6ec0db80fd1a1a) (w 0x3f617181870322 0x95c01381151299 0x9e19e80fd05c6 0x80c120840100cd)) (q (w 0x9c14781b3029a 0x14f406281b7067a 0x1da417180f501fa 0x19e12b808e804f) (w 0x22c05b802706ce 0xb8c037819102fa 0xe00c80730006 0x66010832501b1))))) (q (q (q (q (w 0x25f448f882511ca 0x62013c9a310fe 0x25944ab886f121e 0xd9a00cc8d91032) (w 0x1c4352406f84a2 0x1fac6dd87e2816f 0x159a06cc7f10fea 0x21c207ac0151a3e)) (q (w 0x3f600a80110016 0x4564b1835b1051 0xc5c5338d050581 0x52e1b3819b1a4e) (w 0x5361b3825b0335 0xd0a0d1c76316d1 0xda46c141b392fe 0xb044dc80fa83d3))) (q (q (w 0x250207dc3671a4e 0xb9a105c7f10966 0xd3c1288d1701ee 0x242449b8d6b0d8e) (w 0x180449c8b510c26 0x3de04384a90bfe 0x3dc16d834b0299 0x8de29f8003010e)) (q (w 0x23a207ec95901f9 0x12cc3db42418966 0x1514105841d0fba 0x275c6aa42a78a86) (w 0x1f3446a82a71262 0x307419a84f90a36 0x24dc4848bfb0c26 0x21c25480f71272)))) (q (q (q (w 0xc2ff86011ad6 0x336c11b83510a7e 0x8446a442379516 0x13e4054893e855b) (w 0x2ddc4978bfb09b6 0x24e4433890705e2 0x17ec6b5808701ee 0x179207bc5ff0c02)) (q (w 0xb4e170836702e6 0x3da176c3930b21 0x14fc00181650a76 0xaa07bc2371512) (w 0xae29d853901fe 0x8de629821d17b9 0x150c20e818b0085 0x250a021c4d90a8e))) (q (q (w 0x1d8c2a1834389fe 0x62c46a84a30dca 0x12cc4d443698c02 0x1804105436b900a) (w 0x14fc00183690743 0x1784317436985ca 0x355402743a79066 0x205441d894310ce)) (q (w 0x2f8c5a1860106de 0x1db44f880d9074e 0x14fc55480030a86 0x9043f5404f89b2) (w 0x14fc00183a08483 0xda4027c04f06df 0xfb4497436985ca 0x21421edc6010743)))))))) (q (q (q (q (q (w 0x5b21f6c80503c6 0x1fc4072818b09d6 0x1db44f8860105e2 0x9445f38d6a87ef) (w 0x1804363818b0942 0xf6c1fb85470826 0xda416d853f0006 0x2d7c29b8cb287ef)) (q (w 0x7a441e44018a7e 0x7a61d084b10a6e 0x2aa429b8d8112a5 0x27c40f444238a7e) (w 0x112e21185430eda 0x11863f88c95163d 0xbc2234c0e51679 0x27c4241c60108c2))) (q (q (w 0xc200844b0eda 0x78c3f0444b8a7e 0xc1f6850d067e 0x14344a144b18a7e) (w 0x139e30084db902a 0xfdc22584f58a86 0x14fc00183690802 0x128c46a436985ca)) (q (w 0xfde3b689f10c02 0x151c2a184ff19a1 0xa9a2adc3f70a37 0x156c1b583f709fe) (w 0x6c22adc53f0006 0x2a7c128806d053e 0x21c036cb6f1376 0xfdc2b3c51b093e)))) (q (q (q (w 0x30a43f843f78ab6 0x13ac1ed860105e2 0x165e3b683db93e2 0x27c40b680e50235) (w 0x14fc00183da8b8b 0x14dc3e743db8eda 0x17261d0841d0fa2 0xe6c32180010899)) (q (w 0x1ce43a385ff0a1e 0x3941be84890ef2 0x2fbc2128d770dea 0x250449a87f1120e) (w 0x1d4c3d186010f9a 0x14fc00184010b8a 0x1414250860307ce 0x334422e818b0b92))) (q (q (w 0xc20082a70a8e 0x11760c584eb0a7e 0x1b44a7853712bd 0x17242a385f5093e) (w 0x401b810e8a1f 0x1b4c2ff84890736 0x1b3c394816d0dd2 0xcc4212886d01ca)) (q (w 0x1f3449a87f1120e 0x14140d882870c02 0xf9c2508cd104a2 0x1d4c54f85470a86) (w 0x17429f80030b8a 0x6240853f0006 0x1eec41d84a71971 0x117428780010fc6))))) (q (q (w 0x54429f800309d6 0xd9c0c583f707b6 0x1434412400186d2 0xcfc5be410f9346) (w 0xa1e428883b1096 0x21a00ccaa90031 0xc1b48001029a 0x12842a340018a7e)) (q (w 0x49e1708126829b 0x10743ea40018002 0x51460981b10d8e 0x14fc2e484810a7a) (w 0x663 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,623980117407441606268238438447),(1,1835161),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,343046002621474325974568174193895853998111),(16,2535548817783202240660741470543901),(19,343046002945913650865980711722617129369631),(20,136903694680233),(21,8965964399369474465951),(22,16712015919),(23,1103488573884522677),(28,84629271881429188815798289),(31,8670951598329846628490),(33,871585957104693766092795609167),(34,98967590600751),(35,1049431082355728518),(36,2031736),(37,10588723865274370351130),(38,46),(39,623996740063548215487485403183),(42,15571148995),(45,702630266581557309),(46,963853889651286063),(49,69521204589670402100478086),(51,12953460905),(52,3166841946425577600608726120151796729356886022),(53,9335174030106943537182),(54,616566985314613894045500842152),(55,1085473625686343853),(56,75264635291046463315312792),(57,234),(58,76473745663680668939780273),(59,1121528812326428817),(60,4464548965583463874585),(65,12987070839973862826013),(67,1966127),(69,10604380303),(70,1062978719844090060),(71,240),(73,69823878640316193571020950),(75,1523770),(76,194073935994894),(77,9335173996570026295343),(79,1116992773347090489),(80,601704753445912548736354107530),(84,156547503123621811077211596800599509188642),(86,1053968766440915078),(87,2515266397298923014271456770277404),(88,1116998270905163831),(91,626472924513693461712236642456),(95,103366643761299),(97,9003105606937009922230),(98,8670956114573656211590),(99,68915671624569631903293594),(102,9187573052623585460403),(104,76473745663672971553325268),(105,37783396443450693089165368),(106,981871590655615111),(108,86446239720618525666435096),(112,9298248970029465772060),(117,981870485908709403),(119,564566551271195428713596698780),(122,73450656238788712510881960),(123,1139511317548761135),(125,564566853724047298299835113617),(126,981883686357368922),(127,1094475876803010707),(129,5111736730875826035725387250786460),(135,9298239962829606887517),(138,614084151698642249924871446550),(139,6715326495140123959319),(140,1288116358000885774),(141,10200932376),(142,5111783787105978287095069350920361),(143,1085496717980688557),(144,36225682062139169238487847251502792840),(147,869298094457823279),(148,73148535320217816925634729),(151,9335174031210079281335),(157,623997044324307112237611688081),(159,4612095881731566329887),(161,3383643),(164,986391685037965471),(165,310374741437821051600680690716158238883992),(166,1585399019894218840),(170,9334989346784066486350),(172,55617339971791980478447663),(173,206716307021912),(177,29319808829440772280672285),(179,842268248611438731),(186,1103507265045233832),(188,139102181204047),(189,8892393616198990168208),(191,5111783787106126014170596113776812),(194,9298167939875755753626),(201,12617969311018800898073),(204,12765628834750780792858),(207,16309420259),(208,1085496718383227025),(209,226514227175512),(211,76473229028716674622398602),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,8412544060560386654376),(217,1080962878159519856),(218,873797843311214726),(225,107214464712872),(228,1121528813870317752),(231,623993417178057513059625566343),(233,100066833784966),(234,126455112851590),(236,121508585685149),(239,9298249004112715382871),(240,1053941280395296874),(241,10551929466763308425241),(244,86445059002895915016699951),(251,343045006045318078231598968338264335155368),(256,1058470170803519626),(258,102266125508746),(259,128654404575370),(261,1116976276981882958),(264,1026919682631098536),(266,1139543212647948381),(269,1117021362931564587),(276,4665494015986939928317479913848982),(277,1085494517749383337),(278,282270278373146871828672757766),(279,16712016041),(282,76472970648195005167239307),(283,1094503917571096749),(285,4888625278009009232078075929624730),(286,1099011912292032595),(288,9150422813660022513722),(289,9335119933581074186256),(290,1139541008456212510),(292,103),(294,1585333595798208599),(305,131954281685136),(306,7084382990303103352984),(310,601709891897159250223108923542),(311,11289920815357093109778),(314,131956428505167),(320,837769598330101906),(321,9335174031210683146397),(322,8929061902373466046630),(323,106394770366051299445448734),(327,1135039063264878779),(328,14020966716625669070901),(339,12987624804171660402780),(342,626466575771405937512113602728),(349,1121528813870309527),(361,869298094457823391),(362,58639839069355527435075730),(364,8892357580805304238225),(366,127008761127081),(371,9335147005213731684399),(374,127558852329543),(376,6040436766),(377,1950145503224348686),(380,100061598367774),(382,1116998273120755879),(390,1139544862318100653),(393,126456924520550),(398,8670807483141770772639),(403,9150404801458388541468),(405,127008761258150),(406,1116992768381034553),(407,9334903783892463099962),(408,254561786412871883358165154404291754803281),(409,16913350780),(410,9335115457474271305909),(415,9297861643417470869534),(417,1134960438653182030),(429,3579078226246335963158),(437,9298275989428407902297),(438,1121528813870096557),(439,136345952133167),(440,15705358563),(445,1589900968979234908),(446,14794739153262386675778),(455,1139536614840287388),(458,119311374540951),(461,12027736546106405347334),(464,6040502350),(466,117661167575174),(467,86446239720618525934960687),(468,1139516821147566234),(469,626472924513770034453660074178),(471,596758131887771846590951170242),(475,76171477315282263801692328),(477,124523196739434889154707464),(482,136903225057464),(487,127007620407462),(489,1099011915513651410),(490,1121529913448792245),(491,127008760193063),(494,119860459298954),(495,128656552321162),(497,1053945679448522924),(500,1058471821681574060),(501,1026919682966642856),(502,708177870627728981491444211759),(503,16644915320),(506,129207784546474),(511,1121528814205477009),(512,1116976276981891161),(520,114856844986735559669588028),(522,104576031436796394391986205),(523,86749614864629408065093692),(527,1008885488952279121),(529,1134992874514653270),(531,107),(533,616566985757421325704538464401),(535,1085494517279621265),(539,131956429430928),(540,1008923428546740368),(542,1089970077414260850),(543,29319808829428677921341469),(544,1121529912375042229),(547,1121528812326486185),(548,8707921674059747000488),(549,7160314586829103207868867189358639),(550,12470512453668838203410),(556,981902380739747986),(557,1049464069583937707),(559,1585335794821431325),(560,708157923351723369901733822495),(564,10551929455767118389273),(565,76473708765689469166059693),(570,1288061931101593614),(575,10551947481161817907229),(577,708157923351723369901935222831),(578,12618090910408166268998),(584,119861331779735),(589,1121521114201645228),(593,86444025922141657565192239),(596,16980484143),(598,86446830016428884641005615),(600,5801393116182503268736609792155695),(603,9335147006313780453586),(606,9335174031210683580598),(608,8966203116541158547657),(610,616566986015765833424005963970),(611,931005871798895159290219675704),(612,1094503917571219657),(613,1062978719843827884),(614,2072813),(617,1117015867454570648),(618,1139509673315147823),(621,1134992874514653262),(627,1134992874514653231),(629,86871082655759),(631,547230857286301562250231775387),(632,9187577560622870315190),(634,12987642820766038949935),(643,1139547059864952989),(644,3209985700644520189978),(645,1139543211641364653),(647,3925270108250200742437618822979173688856461359),(649,73450951463264434129682626),(650,5132066197314388150353245138157755),(652,9298280542513911234761),(653,12987642814168969207896),(655,9335079445721964413122),(661,1139543212647907409),(662,1139544861915447469),(663,1139535513248047272),(672,8966176069101918019757),(676,12987052816778924785689),(685,623996740063548208890415636527),(687,16242262243),(688,16242229475),(689,3579078221848289452046),(691,3925274200943382308357718158284615867681169455),(699,1966187),(706,133605830926517),(713,1040455773099180166),(715,13024112968352616103983),(717,13282160193960348811304),(727,86447494099215536037257230),(728,5111781311226121239412233716981960),(729,1117024664621220008),(731,623994626214584624725548925072),(732,106394770402078996147478615),(734,9298244509318040518800),(740,648571678695800913),(742,12617969311018801094687),(745,3579082725447916797974),(749,564557181837802967308845678678),(751,76171182131347188388020378),(752,837756396002205711),(755,131953878229050),(756,9335151511563211866284),(757,1135037413930401964),(758,1135039063399170220),(759,1884207),(760,16108011715),(770,113),(771,869297544769151130),(773,113650833504979999760326712),(775,230),(777,139104932995265),(778,8043744303020015943879),(784,1139544862318485692),(789,1049439880529387670),(794,131951864963100),(802,13872496542212319518776),(803,9003105606939157643476),(804,1876182),(805,188591443240198350519612312467654552942377415793066118),(807,2515308503280075497729613917339700),(808,4125806661722910743014263376384913609589063714),(822,9298276039463032750258),(852,14351864145614343323654),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(858,15089733908562725388294),(860,3449143),(862,3547451),(863,4464580488031405129753),(864,3285257),(867,98967590600782),(868,9187523510829668040886),(873,3449113),(874,3514649),(875,3547417),(881,1441218405574606903),(882,3383583),(885,1139547611231748280),(886,3514655),(892,1139547611231617208),(893,1139543212648243401),(897,3186995),(899,4464634531228745654297),(901,2066283061724846407694),(903,3547447),(904,1139544311555645621),(905,1085496717980950733),(908,13872496542762679066649),(909,65893947393870761792094364),(915,3547457),(916,3187015),(917,2028448957264014187361744988487686),(918,1058449279075721355),(921,711649014735487006),(922,15052993570294320398402),(923,1035908187906162790),(926,130304678666394),(927,1085496716772614289),(928,262466865186225991416331452422),(929,616566985867709923647262564411),(933,2810177),(935,34760196396652087829258262),(936,3514711),(939,1288072926217846801),(941,3514715),(943,139104597278893),(951,1053922586415644778),(954,1058452027854921882),(957,76171219020334487710736585),(961,1094477526137757862),(962,136355885326525),(963,1090000867430719627),(964,3383667),(965,3416435),(966,3449203),(971,69823509818040105039192202),(973,616566985867709923647262564412),(974,1121528814205984976),(975,12618009843415447429145),(979,11585118278274758623261),(980,9335137998015349260457),(981,209463475404888),(982,837771247530205330),(983,623996742166823858302160109778),(986,101167352135815),(991,1026919683100868776),(995,1825580289944514897476308764278790),(997,1441187618846343197),(1010,810742502202212376),(1017,963870386016215063),(1020,15705071663),(1046,1085489020191482032),(1047,1294366),(1051,72846525446946367144100034),(1057,9187564022332975931565),(1058,869297544030929050),(1065,1288059732078313497),(1066,4464634531777360658457),(1068,963869287847886934),(1070,837768498281513018),(1073,9150422813659485626426),(1074,128654404575387),(1076,80273610948686),(1078,14315123807345938333762),(1080,981864992377716826),(1083,539798683541831705747122258066),(1085,1053945129088532618),(1086,1094478076094898330),(1088,132506990485703),(1089,2064508),(1092,9150404799260976144438),(1094,1135006073687965820),(1095,12214460470),(1096,1121529911972421813),(1101,1753174),(1103,15033229408),(1106,626472924218563573681246240962),(1108,37783396492990289057349692),(1110,1441220604597854264),(1115,76171292834334579537576138),(1121,1085496717980573866),(1142,1116999922856960055),(1158,878289348310679638),(1170,10551947485560401289245),(1171,10469367836),(1189,133605831188693),(1190,15436791894),(1206,128657893621807),(1208,846824135148410040490903928854),(1223,1966310),(1227,1966314),(1237,1008885488952279089),(1239,1026942225639678146),(1240,190769629986872),(1241,157784281153584),(1242,9150666047626010296409),(1243,1288079525166702614),(1244,846779546229465235),(1245,1121523865061171383),(1246,157784281120816),(1247,102816283074587),(1248,3449209),(1249,4464580488581832179760),(1250,4464634540573453647920),(1252,1094503917638443206),(1253,131956832206944),(1254,8412692696941886718105),(1256,4464634536726975152184),(1257,1121502422705299632),(1258,4464634536726706651192),(1260,34155733486838173420216342),(1262,1044962122311057576),(1264,3383611),(1265,1589803657770450970),(1267,3579064711049407315990),(1268,15839617219),(1269,614091710584585833374241325254),(1270,8265136760399987286172),(1272,3547423),(1273,1094478076094898346),(1275,8855419025868775497821),(1277,68915671624575129729958038),(1278,131956831944768),(1279,1288079525166702606),(1280,8965991420966902775942),(1282,1288059732078305294),(1284,139104596893867),(1285,2398346977998698528794),(1286,230899522387982),(1287,1139543212648366288),(1289,1139547611231568050),(1292,123616834470152191827386402),(1293,8265010643666361106462),(1294,1139513522008596634),(1295,3514721),(1298,157786428899408),(1299,12987593325155904659548),(1301,190771777732696),(1302,3416379),(1303,26296350451642499535708185),(1304,37783211917454912755327005),(1307,1008923974476701785),(1308,3383607),(1310,2629943),(1311,2810167),(1312,16980418780),(1313,3449175),(1314,188568324718606),(1315,3247018808627060531226),(1316,3383639),(1317,3088727),(1318,1292563883072307222),(1320,9335079443522806939842),(1322,2892119),(1324,3416445),(1326,9187573042176412975271),(1327,9150593972441799458873),(1328,16980418748),(1329,869297544769192109),(1330,133606032556210),(1331,103366643826827),(1332,1139547611231699122),(1333,103366643630131),(1334,1094504467595583658),(1335,3416411),(1336,2842967),(1338,12765664863547799822362),(1339,9335137992517120303182),(1340,1139547611231748312),(1341,93696068076206599713513494),(1342,3247018808625449869326),(1343,1288077325875011598),(1344,15436333086),(1348,12885426223),(1349,1572928),(1350,15503745190),(1355,16309330130),(1356,1085491217066959015),(1357,74962293209726508034556072),(1358,869297544702107818),(1359,16711983288),(1360,132505715417264),(1361,133605831123122),(1362,1117015863091470423),(1363,15705309280),(1364,1135030266030686301),(1365,129206173802669),(1366,1116994424628682904),(1367,1441187618644942865),(1370,1026942225639629000),(1371,102816753819802),(1372,8892357587952331268290),(1373,2028404384168011861222355525255174),(1374,132506990485680),(1376,1026942225236975816),(1377,9150593954294085918775),(1378,343045835717443992575537432237261290397713),(1380,1139539913106604205),(1382,129207784136843),(1384,1139543212648317098),(1386,139102985822269),(1387,1139544862318485724),(1388,139102986346675),(1389,139104060407989),(1390,11585073225236054728730),(1392,1085473625686335657),(1393,1085497268072218825),(1395,1121523315305275561),(1396,1134973634403524686),(1397,1139544860908855483),(1399,1121529913046376658),(1400,74962293209726508034818248),(1401,7084401006900703273116),(1402,9187505493132019597506),(1403,1116998273120706712),(1404,1139544312226996437),(1405,76473450479740094625972418),(1406,13872496542762007986201),(1407,113643639274792352479641625),(1408,75264635363109006095352008),(1409,1693488158186733624),(1410,8486326530505945825414),(1411,9298280542513307254996),(1412,1094477526070509718),(1413,1094477526070542490),(1414,134704335896755),(1416,1085495067505270953),(1419,1121530462063894697),(1420,136905573990569),(1423,1288077324264357913),(1424,1094498968359362743),(1425,2842911),(1427,3579060207452397428761),(1428,819742551074037814),(1429,1085497268139204777),(1430,1121528813870252208),(1432,3579064714900986707990),(1433,32342160285471893740576790),(1434,931027632500442595834974445593),(1436,134702725243050),(1437,3579064711049407315982),(1438,1288061931101593622),(1441,3579082731499056414746),(1443,1099011914909311159),(1444,1121523865061040297),(1445,71637525804319498481320090),(1446,1589839395724034140),(1447,851282596369686674),(1448,1085497268072095913),(1449,2066283061724846440470),(1450,9298276039463033012434),(1451,34759975017706601956188174),(1453,8966176093294126874824),(1454,1085494518957400233),(1455,1117015867252736089),(1456,1139547610493149365),(1457,4612208495364301086808),(1458,1292583126337929242),(1462,1288077325875011610),(1463,1121530462130938039),(1465,5111783787408652626005323712716967),(1467,963853889651286094),(1468,8301899621616076521625),(1470,1585329197751697487),(1471,3579082725447916797966),(1472,1035929081647349928),(1474,10588976081698453446681),(1475,869295345343209638),(1476,1121523315976634537),(1477,1139547611231781084),(1478,1121529913046130869),(1480,226505905635416),(1481,3579082731499056414794),(1482,8560329705974331408578),(1483,1121530463808970968),(1484,1085495067505336465),(1485,3579060207452397232153),(1486,1121529911972389045),(1488,12765561280205473407007),(1489,139104060121269),(1490,1441218405574606873),(1491,4464634540575601385552),(1492,9187505488733838868674),(1493,136905574064312),(1494,1085497266528428203),(1495,11437373169657520209951),(1496,9298280541963685331113),(1497,8560329705974532849858),(1498,207262304403512),(1499,1139544312227045589),(1501,106114683740217),(1502,869297544366366874),(1503,72846488431799447537066040),(1504,1008905284121591904),(1505,1032515441575152628765896966170),(1506,134156726722611),(1507,127558852591655),(1508,41210997066852412905024768521708699798),(1509,10551947485558790660121),(1510,1288072926217814033),(1511,75264635322574957228515506),(1512,1139540462862344379),(1514,1139539913106481325),(1517,14757656497436332810258),(1518,1094504467595583690),(1519,9335174030111171870889),(1520,299616249518986732073845473305),(1521,711654509138894875),(1522,12765709898993713274909),(1524,37783396492986988710199325),(1525,34760196396652087829258266),(1527,4464503924087350042638),(1528,1139547609687875765),(1529,1139544311555875029),(1530,8929070911221921120426),(1532,86749319824808420141703193),(1533,1139543212648267957),(1534,9335169527061367455956),(1535,76171514204266814009647305),(1536,842273746773524627),(1537,1044962120431968425),(1538,1062978719844114637),(1539,1103483076057931942),(1540,176478126538832),(1541,15828256725347812728861),(1543,1067476271016509584),(1545,842273747780214938),(1547,1139540462862180509),(1548,37783175050993312446734415),(1549,9335079443521531822237),(1550,5132046388157954950503711359869073),(1551,1139539913106366621),(1552,5132063722038993922395282962063532),(1553,12618090910408166268950),(1554,1139540462862213293),(1555,37783396492985339442855992),(1557,1139547609419415733),(1558,1085494518957547718),(1559,1139547609687883957),(1560,626472924513747514806054297794),(1561,2066283061724846432270),(1562,1139544311153000629),(1563,1121523865061171369),(1564,1135041812513890484),(1565,623997044361371742119478616244),(1566,12765561280206010277917),(1567,74055672631994578025996458),(1568,116009685147786),(1569,16107618358),(1571,15704965174),(1572,12214255663),(1573,4612122915974116999197),(1577,1094503917571096746),(1578,14020088505352482938909),(1580,15436529718),(1585,1490998),(1586,133605831155925),(1587,1094503917571219669),(1588,37783396411922745173434393),(1589,1585335794821455960),(1590,1139544860908757149),(1591,1094478076094881962),(1592,1058470171877130378),(1593,1085497266528559277),(1594,1288079523287638030),(1596,1103514961828012178),(1597,571996609764109550677930729494),(1600,8966135548799832473746),(1601,1040455772025569414),(1602,76473561110659443088392348),(1603,111829918476942290041921591),(1604,15369437304),(1605,11437499272096421175334),(1606,1085473625619234989),(1607,1121528813870399654),(1609,1121528814205796553),(1610,837756402579128347),(1611,16107962464),(1613,810742502202261534),(1614,9335169527061367193780),(1617,1094503917571063974),(1618,1094503917638443174),(1619,102816753819818),(1621,76473487157030168680571050),(1622,1139539913509134509),(1623,1134992874514653275),(1624,9150287705671201398812),(1626,72846340947976033335263408),(1627,1139543212648366256),(1630,76473265980763713637466300),(1631,1135040155125456974),(1632,1139547611231781052),(1634,1085496716369961130),(1636,74960522106096258035064984),(1637,5111783787408652626005323712725159),(1640,1134986279256858705),(1641,134705611301043),(1642,1139516821147680944),(1643,8560298174177856389209),(1644,1121528814205984944),(1645,10603585566),(1647,8892199938323725557814),(1649,67707852749232456374354064),(1650,9335174003719671251113),(1651,1008925627905581208),(1653,869298094457921712),(1654,119860794843274),(1655,1058471821681836236),(1657,15772459226),(1658,16175112368),(1659,1135033558256771143),(1660,1121530463808970936),(1661,1121523863249158325),(1662,9187523484988258820246),(1665,12765628834200420999194),(1668,8633945524040772264114),(1669,9335137998014611202235),(1674,13651113095330339184727),(1675,76473708765689468830515373),(1677,309521584070549423607439925273),(1679,124806650757288),(1680,8412557571359201657000),(1681,564559297457987292910505246854),(1682,103367400738063698075312153),(1684,1094477526137757831),(1685,68915671629080378624761991),(1686,103367622207080622914215958),(1688,968375087236792467),(1689,69823878640316744065187990),(1691,5111783787408689352836095596200105),(1692,76171514217785310546690228),(1693,9298280542513306992820),(1694,76171514204268461733347497),(1695,11437499272096421175318),(1697,15705358383),(1698,981870484633411611),(1699,10552519480646496935950),(1700,1139516821147631786),(1701,9187564043226314096808),(1702,6862891406993494630427),(1703,1139544861982597307),(1704,1035926881885814886),(1707,11437373169657520111647),(1708,1121502422369714342),(1710,1121523315305357481),(1711,15033172015),(1712,1835104),(1713,1288072927291629590),(1714,2398328957001978265617),(1715,16711983320),(1716,15704113199),(1717,1916975),(1718,1080969476101775532),(1721,1099011913835569335),(1725,14362001455),(1726,1040432681274515591),(1732,1085497267669303441),(1733,8966135553199758000274),(1734,11437274089915626496022),(1736,1094503917571088550),(1737,626470506366924345523415040176),(1738,1139547611231649980),(1739,13023919262985399754778),(1740,1139543212648005749),(1742,72846193342493847952310448),(1744,14020088509750865256508),(1746,9335174031210683621558),(1747,1085497268072161446),(1749,1139543212648169648),(1750,7896026205551489368087),(1751,76171477315281164491440278),(1752,129206173704365),(1753,626472924476817976968210743453),(1754,1085497268072161425),(1756,103916131229862),(1757,10551947481162623344671),(1758,15705047104),(1761,16912449583),(1762,16643981359),(1763,9298276025712023183453),(1764,123159933337687),(1769,79)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c24f806d0801 0x143a036c2510662 0x181c20081451b92 0x66c0368261029a) (w 0x25fa036c53f0006 0x2aa426d80fb0836 0x62c29f85470a86 0x52a198c36704b6)) (q (w 0x127c2008d6701f6 0xc036818b0662 0x1b61b380010a7e 0x3ee15384ff06d5) (w 0x14fc001851b0ace 0x24dc5be897e854f 0x62c12d8caf0296 0xc03684d9054e))) (q (q (w 0x1b61b380010a7e 0x52e40284a712a5 0x27ea11dccf50475 0x8ec1288ac50faa) (w 0x14f40a283170572 0x5342e484810b72 0x104c17282db0a7e 0x96c0d9423b8a8e)) (q (w 0x62c27342a7849e 0xc20085430476 0x1b417280010a7e 0x3ee07d851a8477) (w 0x32bc27f80431285 0x11c09040438a86 0x87411280d5017e 0x33d430e80ef0e7a)))) (q (q (q (w 0x26d415384131732 0x82c6578b7d0a8a 0x136407d80430316 0x429f80030476) (w 0x10e03682e505b6 0x11e1b3825b010d 0x1b6609812505e5 0x1b404382510089)) (q (w 0xc02384eb0336 0x2162023c53f06ce 0x1f94363853703c6 0x35aa036c0fd1936) (w 0x49408c40fb8eea 0xb6c4f8804501f6 0x4021876d008e 0xe8207ec18b09d6))) (q (q (w 0x5a404487f101ca 0x49466d811982d6 0x14fc001806d01f6 0x1db402382db13e2) (w 0x249a036c0010086 0x7fc66240fb98ea 0x13841e68d6b010e 0x3ec0448815025a)) (q (w 0x1b40228cdb195e 0x1d8c0a189f101fa 0x10c3b6804705b6 0xf7a000c1270002) (w 0x2e42f684f70996 0x1c41c58471001e 0x1254268853d0212 0x1a0c2c18cf90b46))))) (q (q (q (q (w 0xb045c087b516de 0x6f414d82a51b72 0x2ddc26d85428087 0x1f8404187fe808f) (w 0x253c2118b7c80db 0x1b60a5806d094e 0x14dc041c601008d 0x6207dc53f0006)) (q (w 0x289a00cc0fb0a7e 0x644288287067e 0x27c424181e88033 0x14fc00180190eda) (w 0x4111821f069a 0x21405586b48033 0x8459e87350102 0x205420b84af13fe))) (q (q (w 0x1fc4433890711aa 0x2df42108943126a 0xec430e8287004e 0xc2a185450826) (w 0x12b2010ccaf0a7e 0x13840fd83cd1556 0x50c1d38be30616 0x1db43b189f10d7a)) (q (w 0x6426c8caf0042 0x6c41a6821f0446 0x14fc0018a9f0086 0x13d200cc001063e) (w 0x14fc00180218802 0x32bc1b78542804f 0x26dc66d4027804e 0x112c4f884d9074e)))) (q (q (q (w 0xb0406d80270eda 0x9e00083490536 0x14fc001844b0041 0x86022834d009e) (w 0x660008019004e 0x143425988a91305 0x15cc40f8c89168e 0x6c444687e51a3e)) (q (w 0x6419b833b0672 0x418f853f0006 0x8419c80448033 0x400c82db05ca) (w 0x8612b84468033 0x9e2a3814d0826 0x10e27b80c51ad5 0x7e40fd83f512b9))) (q (q (w 0x236448883071752 0x9f40b080430a7a 0x1a0c61d8b0d0c62 0x7ac0e582671376) (w 0x49406d82c30582 0x14fc001811902da 0xb840dd81b9063e 0x10e0c584eb0676)) (q (w 0x20e4022c11d010d 0x1db44f886bd0086 0xb840dd81b7004e 0x9e00c818b0002) (w 0x10e24f822f1375 0x18aa013c019004e 0xb845b78683092a 0x29646d085ae809f)))))) (q (q (q (q (q (w 0x2063b6876513e2 0x190404080430a35 0x9c26c853d009e 0xc7c29f818b09d6) (w 0x9e000833b0032 0x16fc31b86410d25 0x121c21d84f70b62 0x1b9c3748a591486)) (q (w 0x172466880db02da 0x62c161828509d6 0x7ac2d085ab02ba 0x95c30e861f0ba2) (w 0xb840dd81b9063e 0x104c000833b0032 0x10042a184f90a8e 0x53429f8003004e))) (q (q (w 0xc01384010316 0x14fc00185970a7e 0x24c2021ccdb0316 0x156c02180818c02) (w 0x62c000833b004e 0x104c010810e804f 0x11c2a185470836 0x108c25884da8087)) (q (w 0x254c1f68942808f 0x4940c28044810b 0x10c3b689f10232 0x286c17081bb0006) (w 0x6dc0dc802706b2 0x14dc000853f0032 0x22404c82c28087 0x2ddc0f585a900da)))) (q (q (q (w 0xc29b804319ae 0x9c1ac8a1b05c2 0x14fc00c81b70372 0x9ec5b940438002) (w 0x36c16182c11a66 0x244408e895f13b2 0x6ec02189311552 0x9c1ac8a1b05c2)) (q (w 0x14fc00c81b70372 0x10544ce40438002 0x105c537882b1286 0x2052022ccaf0dce) (w 0x5b40b48089025a 0xc4466985df008a 0xb0c15f80db061e 0x35744dd802103d6))) (q (q (w 0x150c2a2849f0826 0xd6450d82e1063e 0x32bc00081b70372 0x136429e804f004e) (w 0x8600c853f0086 0xde41bb8b211875 0x6dc0dc811d0b52 0x250a022c2e10376)) (q (w 0x1a54036c82b08fe 0x1db43b289f114b2 0x14f402786410042 0xc7c02184d9195e) (w 0x6e401383591436 0x429f8019036e 0x14dc01380828043 0x562021c53f0006))))) (q (q (q (q (w 0x174459581f50c02 0xc7c0cd82e10d2e 0x214023876514b2 0x10c3b689f10a6e) (w 0xc0008019004e 0xdaa021c0870a7e 0x1d8c2a185450822 0x11e37386e514b2)) (q (w 0x36c08a835b01c1 0x2cac0f582c30f06 0xb8434a86970ba2 0x2aa42a1876514b2) (w 0x286c040806d0a7e 0x11c0db81b906b2 0x10c554801904ae 0x418f8021004e))) (q (q (w 0x32c2027c53f0006 0x13c200820b08fe 0xc7c0018257008e 0x6dc0dc83591436) (w 0x2aa401080010032 0x6013853f0086 0x1514105841b1369 0x21a00cc53f0a86)) (q (w 0x860bb80018002 0x9cc67c81df1299 0x94416081b1053e 0x14ec29c89d302e6) (w 0x10d2013c2e5153e 0xd6410f861d0302 0x40c268829b0716 0x2dbc3418cf9078e)))) (q (q (q (w 0x1a5434b86410ba2 0x40a021c31f05ca 0xf344ce89a718a6 0x664221826703f2) (w 0x30f4184830b09c2 0x254c41589430262 0x9c18f804311d6 0x1af40a18a590102)) (q (w 0x150c3b687630eca 0x84554853b0006 0x429c82e50a7e 0x10e25387fa804f) (w 0x14ec001805d004d 0xb02013c0010a7e 0x9c4218d2102e6 0x9e00082e5153e))) (q (q (w 0x16f2023c1df1af5 0xb0413983b7063a 0xd9c0b9818104a2 0xe1c1c585b6809f) (w 0x160c0fb845904b6 0xa94081855d0c76 0x6f414d8db90b0a 0x17607f853b0a72)) (q (w 0x86454d8a6d1ad5 0xd640df821f0446 0x2d7c023804f00ba 0x8429d8003004e) (w 0x13e00085390a7e 0x362c19b856d0021 0x9ec01580a114c6 0x13c29d853901fe))))))) (q (q (q (q (q (q (w 0x9c0018b5f008e 0x429c853b0a7e 0x13e32483b68057 0x24e42ec817b046d) (w 0x6042ff86011ad6 0x14fc0018b5f008e 0x429c82510a76 0x11c01582db009e)) (q (w 0x9c29f800316be 0x21c00085390a76 0x5c43038d32804f 0x9ec665402b82e6) (w 0x5cc01582c30582 0xb840dd81b9008a 0x2840a3864a8057 0x11c07f827b1a52))) (q (q (w 0xb4c1ac802b16be 0x9c0dc81b705c2 0x14e429f80030042 0x3dc54580010a76) (w 0x860a28c128003 0x1342013c66309a1 0x1bac37c8c650b5a 0x1161ae80008057)) (q (w 0x11aa023c07b16ad 0x22464a404f837a 0x259202ec16d02d2 0x6ba036c8eb0272) (w 0x24c2041c101020a 0x4a2042c8d50946 0x9c468440898372 0xb840dc8d368133)))) (q (q (q (w 0x1be1a7806e8143 0x440e1800b1a45 0x3161a7852c8157 0x982070c5fb0ff9) (w 0x4b446c40f78442 0xfa43df40fb901e 0x3f65c082731a3e 0x3fe59e89b71031)) (q (w 0x253a081c15f0751 0x45a087c7ff094e 0x5040b341158556 0x4661a3832e822f) (w 0x2432090c3890ef5 0x184c02741278026 0x4a61c683ae809f 0x26e20a3c2df19f9))) (q (q (w 0x6e469e414d8176 0x26e300809a82b3 0x28208bc117034d 0x33d454d40a18c26) (w 0x5861c48bfe82bb 0x35aa0b3c1bd1a2d 0x6dc09d417b85ce 0x6160df842a8277)) (q (w 0x2dca0ccc4ef0631 0x184c08e41a7953e 0x5fe67a817e823b 0x4a2093c017024d) (w 0xf0c0b041298702 0x77e67a8d9c82c3 0x4720c2c2530309 0xe1c21c411d8376))))) (q (q (q (q (w 0x7d610e821083d3 0x25720fbc7bf0559 0x1144b642258bf6 0x8ee1bb8636846f) (w 0x4400a81a90b25 0x347c00ac1c30016 0x2084098895a8353 0x160028bda8387)) (q (w 0x1ffc42584691049 0xa1652c8c5484c3 0x250a143c89f12d5 0x2392153c9950bfa) (w 0x25ba130c94f04c2 0xab60c081831356 0x30f2169c4ff12b5 0x27840a18309178a))) (q (q (w 0xbce6a1804c85cf 0x347c2b887bf0c71 0x33aa187c0c50d46 0x118441d43118696) (w 0xcbe13c8d30863b 0x2c22198c3931735 0x368219fc27b160a 0x1d3a1a4c4ff0f56)) (q (w 0x113c31d434d8a02 0x1c9c4e0860a86bb 0x270a1b4c76d0ece 0xda42a3860d0c12) (w 0xdae1cc893e86d3 0xdbe4ad85ff1139 0x308c244836b1321 0x23842fe88d486d7)))) (q (q (q (w 0xe9e1918348871b 0xebe47d85fd11dd 0x149a1d8c69f1b25 0x17f44a043b79296) (w 0x19641ae43db9326 0x9f422a863e86bb 0x45608a8dac84fb 0xf7e1f983fd0b8d)) (q (w 0x18e21f4c1c51b21 0x9963428b1904ca 0x2ec21f6c59d1765 0x352c2ce858b03ca) (w 0xddc00b8c8087ef 0x1754046440186f2 0x23542fc88e28823 0x2c605888b2882b))) (q (q (w 0x1dbc4348b3310e1 0x105e06d81050e66 0x33ba20dc13909bd 0x195c5cb44218ada) (w 0x15741fe83b68847 0x28943ab43b78a26 0xfe4416441d883a 0x1cc1db860e884b)) (q (w 0x35a402643b78a66 0xfe41fe8af08857 0x2405d8062886b 0x111e22a82808873) (w 0x112e4af85f31261 0x2c0205dc0bb0f59 0x160431b445d9ace 0xbbc22344698d02)))))) (q (q (q (q (q (w 0x2dbc34286370c72 0x11ae5158ba0888f 0x11fe4aa8dbb1081 0x15b40dd856f13b9) (w 0x125629980028907 0x14a2250c5d51579 0x144c2ae83fd17e6 0x12b61db82870947)) (q (w 0xa1c49984c104e9 0x14cc4b484ad1836 0x27b213ac073076e 0x99c4f144ad870a) (w 0x32f41ae8545063e 0x10d457885290826 0x14fc25684f90baa 0x14fc2518be3131e))) (q (q (w 0xe3c29d836f076e 0x12be29f83b70946 0x1d8c0a1841b0895 0x1efc14e81230032) (w 0xbf41e4843b0932 0x27241e9863903d6 0xe742ee86990656 0x144c2ae882f0982)) (q (w 0x148c1c8853b09f2 0x9d425785250842 0x347a091c3b700e6 0x48c30742758cb6) (w 0xa76175819c8247 0x2ee24c80bb1425 0x3214150800305f5 0x30c2c0849d08e6)))) (q (q (q (w 0x11a424e40c38a66 0x1a0414e80c285fb 0x1be405d86531632 0x30e29d85330606) (w 0xa643df821f0849 0x2fcc31c8529190a 0x12b4061837108ba 0x194c58c8d670df2)) (q (w 0x169c4cb40c38a66 0x1a046b380c31836 0x30e1db81230ca6 0x2aac1f98ac10451) (w 0x17546608ba30892 0x1be425684a308ba 0x14cc3298b191ace 0x169c2d1898e8453))) (q (q (w 0x2ec06182291836 0x194c37c8d670d02 0x30e1db83030246 0x7040dd8573061d) (w 0xd2c21c82808247 0x14a465e847306ba 0x128c2ea843515e2 0xe3c061830300e6)) (q (w 0x6ee29984ad076e 0x7064cb84a3131d 0x6ee0dd83b70a66 0x1a8c12b825104e9) (w 0x8a62ea84a1011a 0x144c2ae843b096d 0x50c417898f0836 0x13e464b80190ec6))))) (q (q (q (q (w 0x14ec2998187076e 0xd442108c1b0452 0x8a422583b70a4a 0xd4403984211836) (w 0x30c1db81bb0a4a 0x61e65e8af08033 0x6ee29982370099 0x36442785491081)) (q (w 0xc0c3768a1f01fe 0x8de5f1830881b3 0x1c5c11b804512a9 0xb0c06d804d01b2) (w 0x32dc0c882e103d6 0x96c18f852f04ce 0x104c0f48cbd06ba 0x17545788529011a))) (q (q (w 0x13e40dd84a3086a 0x12b41db838f0a76 0x30c1db81c10a66 0x13200cc0190a66) (w 0x641a880d982f6 0x306a00cc3b70186 0xd4429284210452 0x11cc05d849c81b7)) (q (w 0xff42d185810722 0x14bc0628cc106e2 0x2c6422382ef1a3e 0x194c37c8d670d02) (w 0xedc18180c30032 0x2ee25c851e8033 0x30e25684a30869 0x263a0bdc42115f5)))) (q (q (q (w 0x6ee26b81918992 0x1cc25180c3131d 0x14a42468a97076e 0x70600c854b08ee) (w 0x2a9c37d84c91395 0x36f404f83648453 0x16440f28d1f04e6 0x88431b863b06e2)) (q (w 0x77c30b82390d32 0xf1c4cb8a97135e 0x127c2a1876d0e4e 0x306c29289cd0452) (w 0x152c2468a970382 0x13e41db80190926 0x8a437d81ba8453 0x273460d854b08ee))) (q (q (w 0x2a5c1db81c10a4a 0x10aa0ddc019091a 0x298460d89af02f2 0x7041db81bb06a2) (w 0x64460d41798032 0x14941a8817b0246 0x641db81790382 0x87c0ef41238376)) (q (w 0xdc4534829b06ae 0x194c64283030f3a 0x14a41fe83f9076e 0x6409184bb08ee) (w 0x8dc5e284de82f3 0x50c3b686bd17c6 0x5e44cb417b8ec6 0x64609882e682f3)))))))) (q (q (q (q (q (q (q (w 0xedc0bc8613132d 0x26c447c41798246 0xf4418f835109ba 0x25ec530843b058e) (w 0x256449b8a97153e 0xedc27c81791836 0x5e600c8123097e 0xc2c31d8c0b0e2d)) (q (w 0x2aac5e081f90536 0x194c50785a90b96 0xeea0ddc131063e 0x1cd420c83970b32) (w 0xd8c1b08a19021a 0x32406581bb12de 0xb9c38f86dd02ae 0x206c4b588f50262))) (q (q (w 0x244c43989330fee 0x194c25d849f12ce 0x2052064c31f0986 0x5ea065c0eb05ce) (w 0x127c06485430a76 0x1a2064c31f0ca6 0x107c03f8095006e 0x259c0c082ad0fa6)) (q (w 0x25bc49988731226 0x8dc5e2841a806f 0x11fc3738a2d14de 0x24cc02680371082) (w 0x64436e86c50262 0x1fdc5e081d71036 0xde32980c50c26 0x2e4406581910c69)))) (q (q (q (w 0x324309834b006e 0x130c32984bb093e 0xff41f9836f063e 0x14a464283e107f2) (w 0x12ec23b84f90946 0x6409183b70ca6 0x108460d403782f2 0x12fc0bc80370a4a)) (q (w 0x661db80190246 0xe041c185330a51 0xe0c2998526806f 0x127c23540698702) (w 0xdcc1bb8417093a 0x49c41c80170026 0x24741e889150902 0x14842e389091222))) (q (q (w 0x18dc01b80690d32 0xde41bb83750802 0x6627c83030032 0x20ea01bc05b1285) (w 0x21ea02dc81517ca 0x414584407f9402 0x4f40d5409583a2 0x3264f9887d00c2)) (q (w 0x2c22065c0190829 0x3ae6b981cd0932 0x9ec24d81cd057d 0x50409e8868821b) (w 0x11cc23d8d728247 0x237c06185e6824f 0x30e00c83b711aa 0xa6c35185d50bcd))))) (q (q (q (q (w 0xd7423b84390502 0x30c294847308f6 0x23541db84ad0946 0x30e00c80cb0a66) (w 0x4f646a84c10bcd 0x287c2a180030481 0x128411c83650e4a 0xfa4263414191b6)) (q (w 0x2bc1448295055e 0xd941b082470496 0x1d9c393870f1382 0x5044728b7d0eda) (w 0xb3c06181511836 0xedc34584f911a2 0x237446a885b11be 0x236c47488b10196))) (q (q (w 0xe32057c0190a66 0x32c061c3b70946 0x179a0a0c0190a66 0x2bc0a0c14101b6) (w 0x32c00c88d5076e 0x2bc6d2838c815f 0x2be1db80190196 0x55e1db85330945)) (q (w 0x14cc29d80030339 0x2bc1a380d882f3 0x352206cc3b702f2 0x18cc0bdc33d10ee) (w 0x17540c3419188aa 0x534031418794c2 0x5ec26b80d508aa 0x18e19e835d062e)))) (q (q (q (w 0x67612a824f01dd 0x17c1fe84330139 0x1c6c0a780590b96 0x166256833d0752) (w 0x17e31885c11a9d 0x2765f983df0a51 0x67466a81f100b1 0x18c402f819b061e)) (q (w 0x2984031827704fe 0x274256853b067a 0x55c0c380030a66 0x2bc06c833d095a) (w 0x1660398533076e 0x18e38885c11745 0x12641e581eb0069 0x23434c8637091a))) (q (q (w 0xea421b808b00be 0xe7c020815f0316 0x76413b8a010f7e 0x306c292853b0a66) (w 0xcf439680db14c2 0x3640398059022e 0x1d201ac3b7015e 0x354083404183da)) (q (w 0x117423982fd0a76 0x2fc29984ad190a 0xbbc17b81f50752 0xff45d486f91632) (w 0x184c19e8d4f14c2 0xd432980af02f2 0xc1324059876e 0x2ea434085a306e2)))))) (q (q (q (q (q (w 0x17e329834714c2 0x347c13b815f0635 0x17c25e85dd0b82 0x194c2928521162e) (w 0x17e1a38a611836 0x17c17781f50205 0x298460d8db3162e 0x148c29083470a2a)) (q (w 0xd432980590a4a 0x235201ac3b7015e 0x1844f940598bf2 0x1a74075405f90fa) (w 0x18613d8a67046a 0x53a03ac27b1791 0x18403f80750202 0x14ec04a8495066a))) (q (q (w 0x14cc29483fd071e 0x17c0a74061824e 0x9f45a3878510fa 0xedc29d806106e2) (w 0x2bda030c0350196 0x17c69482070006 0x14841a380c913e6 0xd41db80cb00c2)) (q (w 0x6429980c300c3 0xe3400c813c80eb 0x6446f80751836 0x150203ac061076e) (w 0x72c19f407f868a 0x80c2ed80831612 0xff41f985cb066a 0xe3c04e84a30a52)))) (q (q (q (w 0xd403f81270902 0x20e29d8533076e 0x9b40e580630601 0x27cc0828d291612) (w 0x14941a384210192 0xedc03080750106 0x5044714061806a 0xedc00c88d500b2)) (q (w 0x135c24e405980c2 0x300417183710b0e 0x644197810104fa 0x9ec64284ad02f6) (w 0x14ec0ec833d024e 0x9ec1db80610a66 0x20a030c03500b2 0x16413d806103b2))) (q (q (w 0x110442e4059806a 0xa0c60d8ba9162e 0x18646f86530a4a 0x104c39f849b01f9) (w 0xffc02685e10ac6 0x27440788d90baa 0x18429984a311b6 0x20cc1db803500b2)) (q (w 0xd5a031c0190a76 0x12346428aab173a 0x18c22e8477156a 0x20cc096841d0f8a) (w 0x14ec46d84ad0946 0x32c030880f0a66 0x13e446f88d911aa 0x16432980350032))))) (q (q (q (q (w 0x43468f4061876e 0x6bc02f8341068a 0x35cc22a812f012a 0x1244160405f8ca6) (w 0xdc403f849b0df2 0x4bc13d8d7300be 0x114026405f8ca6 0x1845b780bb11b6)) (q (w 0x164329805f11be 0x6600c83b7006a 0xdd42fc85c71239 0x18dc34c803586f2) (w 0xde41bb890900d2 0x32fc4a040198032 0x10342018b7e80b3 0x5ac203854480bf))) (q (q (w 0x1d740a189f10ec6 0x34e202fc05f09c2 0x336467c859d0bc6 0x18e2d48c3680c3) (w 0x1222034c3790475 0x45441840758ea2 0x15b455c407f8fe6 0x1844046408386f2)) (q (w 0x110c02d408b8852 0x16e49789431262 0x2560b489b71a99 0x33e204ec2a305f5) (w 0x422057c2df180e 0x1caa05dc007001e 0x31ca05fc46d0146 0x197c5cb40c38bc6)))) (q (q (q (w 0x1e741108b2c8193 0x3566048aae8197 0x37408880a302d1 0x190c5258afc8147) (w 0x190411e40d99a5a 0x37600088f481b7 0x290c15a83d70915 0xf1426840eb8d72)) (q (w 0x18640f680030d0e 0x4ac28440fd8b52 0xa84352410184d2 0x41633086850207) (w 0x2d22035c06b109d 0x16a430b86190a9e 0x4366538bf4820f 0x4560968b651249))) (q (q (w 0x15208bc3c70d05 0x27c05841278b3a 0x2c64f4891c813f 0x4ae3ce85731571) (w 0x1674097c0551729 0x5062f18c16827b 0x29e45c48bdf0abd 0x324095414f8b52)) (q (w 0x13e4353412b972e 0x2abc3928a1f0a8a 0x104c3e689331132 0x32c0c2836d0256) (w 0x32447786c70bc6 0x19840a7859d00aa 0x3260e482c7172e 0x2b2058c5f70161))))))) (q (q (q (q (q (q (w 0x206a056c0b10baa 0x2c647a88db0f96 0x25607f809511b1 0x3fe2ea89e91979) (w 0x4ae2e383f10119 0x3240abc5ef1131 0x2e541de85888193 0x5ee19688ee82f3)) (q (w 0x20520c2c4ab0325 0x21c44c41878312 0xd844df8b1e8317 0x137a0c8c72713e2) (w 0xe54343419389f2 0xa8467d419d8586 0x6be17783d48357 0x13420ddcb4d18d5))) (q (q (w 0x27434341c18006 0x654001409d8d02 0x304279845883b3 0x161418b863f1546) (w 0x14d400141df84ee 0x7e65d18c9c83e3 0x147c28e859f1969 0x8e42ca89c48453)) (q (w 0x72211ac61d0c2e 0x43211bccf91872 0x1754432423b8b82 0x8f65d18ca7156e) (w 0x11cc27680c108b1 0x231c2218d028483 0x91e46588bd1172 0x173469f8671190d)))) (q (q (q (w 0x290c3ae870f01e6 0x92e22187590f1a 0x99638f87991669 0x6c10682931575) (w 0xd94051811103ba 0x312106c16d0226 0xd82062c5dd187e 0x110c5c2420d841a)) (q (w 0x23a416788d084db 0x213452388ca84eb 0x6dc2f1815c84fb 0xf60ee803c82bb) (w 0x3a42448a3f1a7d 0x32213fc4ab03bb 0x28f4456428395f6 0x103c24442899a7e))) (q (q (w 0x36ac0f78a0e8527 0xa7623b8c84852b 0x2b639b80ad0be1 0xc4a156c5ff112d) (w 0x6b415e82ad151a 0x184c4c741ad84f2 0x2f54285899684f3 0x16442ce808e855b)) (q (w 0x6b401882bd0c1e 0x157c64782f2835b 0x722157c2bd04f6 0x172c2b083d915f6) (w 0xabc1018ad10baa 0x2a7c0d6801304f6 0x230c17942af8572 0x16a43df81fd0ac2))))) (q (q (q (q (w 0x9c415782371a76 0x6b415c8a9f04f6 0x7f656882f2835b 0x42211bc10f12dd) (w 0x23a157c0030a6e 0x16a469d41ad835a 0x180449b42b985d2 0xb0c69981a685c3)) (q (w 0x9ec3df82e90572 0x357a0d3c1ad04e2 0xa3a022c04d008a 0x80c0a681b5024e) (w 0x75454e83370132 0xb943378c890362 0x6629b801883ab 0x209a101c74f12bd))) (q (q (w 0x9c613382730f4e 0xa3e0f38ab70421 0x134215cc1271241 0x2cb423c8aa11572) (w 0xb8e67a8cf90392 0xb9e25380e90911 0x2f843738bc3127d 0x140c4a087f108c2)) (q (w 0x20545d58195063e 0x33ac14d82a51286 0x24bc16d8311031e 0x14c449881390a66) (w 0xa6e29a883b11aa 0x1b9a152c5530089 0x17440ca8461050a 0x250c28182a50c3a)))) (q (q (q (w 0x24c446a85351076 0x2054299892f0a62 0x1a9a142c045031e 0xd3c0ae85e30452) (w 0x24dc48482850c26 0x17ec0aa4285808a 0x1342a9818f06b2 0xa6c14286c715c2)) (q (w 0x2fea0aac0450c06 0x2f0a142c0450a9a 0xc94281893f04e2 0x29bc142894300b6) (w 0x17ec373893b145a 0x13ac0c7881508ea 0x96c12b804d0d8e 0x24c409c815504a2))) (q (q (w 0x14c4299883b11aa 0x5560c580450a6a 0x35640d6c1ad0585 0x1544022427185ca) (w 0x210c13882e514ba 0x75214dc1550316 0x34ac160829b0142 0x184c1388843034e)) (q (w 0x62c0aa82e5153e 0x1b1c14280988143 0x62c19e804f15c2 0x53416a409982aa) (w 0x348416d83370582 0x55449b89090d8e 0x205468d87f0829b 0x14cc497818f03b2)))))) (q (q (q (q (q (w 0x20ec0508941127e 0x250c29889310a6a 0x2e1a04cc0450132 0x1872050c2571532) (w 0xce42a989f3043a 0x114050814d04a2 0x55404c827b0316 0xa3c68f8a64808b)) (q (w 0x79c13d8b0b0432 0x2bf43f640998542 0x270438f83611206 0x21f2050c6e90dca) (w 0x9ec16082c50132 0x5360de8caa8133 0xba40aac1ad057d 0x14c4157418f8396))) (q (q (w 0x15c40fa41a78a72 0x115c2298108835b 0x4a61c581288213 0x3220e5c6530c6d) (w 0x3405640c98c26 0x2b602a8bb2801b 0x4720eaca611979 0x49c1d5411d85ea)) (q (w 0x1760b2805c83eb 0x8f202ac05502f1 0xb4413f4179837a 0x9c63098282847b) (w 0x3207ec10701f9 0x6dc08e400d8026 0x1860de80608027 0x5aa083c12707d9)))) (q (q (q (w 0x47603d823f1366 0x8fe3e3805114fd 0xc5c57582410c75 0x12944e8427f867a) (w 0xa1620989d48507 0x2baa147c57b0735 0x4c440d429b8c82 0x1166e980448543)) (q (w 0x30d2152c4cd0d41 0x29840fb42af8696 0x33cc00841f7867a 0x13fc3fa4011807e) (w 0x151c2a284a70296 0x2b643df403f8902 0xb446d788b88297 0x82c5aa89d10932))) (q (q (w 0x195c32e829f1282 0x157400187f10c82 0x2fec4a184ff0bde 0x64039804d010e) (w 0x374c49985371262 0x20dc26540198a66 0x125c22782771392 0x6f400c83d30c72)) (q (w 0x15740438dd31212 0x66039804d0bde 0xfd4363812b1759 0x27241c885a1106e) (w 0x242429b8497089e 0x13042ae8dd3126e 0x13404380730bde 0x116c30b42bf8032))))) (q (q (q (q (w 0xfd42eb812b0c3a 0x13fc10581ba8257 0xe442e889430caa 0x1904095808d0822) (w 0x130400c82bf0c6e 0x1342f780870aba 0x24cc49b80730006 0x14dc6e989091262)) (q (w 0x2b3418c40198a66 0x4e446a41bb98e2 0x5aa15fc83b1262 0x22c207dcd4701f6) (w 0x4ac208427584ea 0x36541118b8a8257 0x18740f786168447 0xb1632d8c6c8583))) (q (q (w 0x1dca16ac3431261 0xe4c03a42db8e52 0x2bd434340758e1a 0x195c5c684f085cb) (w 0xa4410786ae85ef 0xd8c1b081db0d2e 0x83e221870683b7 0x24fa17ecb231795)) (q (w 0x138463a8443081a 0x50c372812d09be 0x4b45f1880e8603 0x2c62184cd4511b2) (w 0x3244a0430f8ca6 0x122c24f84090316 0x110c6118d2d09c6 0xc4e6e989308623)))) (q (q (q (w 0x394188431b8622 0x1ba452186e714de 0xc46299889b163e 0x1a9a192cdd30fe1) (w 0xcbe2a6832d899a 0x3b402985bb0e81 0xc2c27183e501e2 0x50c180809501f6)) (q (w 0x205443386e513c2 0x14e498893f0886 0x12a40258d890109 0x1340c585310a6a) (w 0x14c38f83630472 0x14c418485331136 0xcbc18f8dd30a6a 0x1ca025ca8b012e))) (q (q (w 0x187430c80830116 0x1a9c56d8bb715e6 0x14c4025808f099a 0x12ac132404b8a9a) (w 0x14d4025882e80a7 0x22e29a882e8097 0x3322076cab90581 0x1a9c02281950442)) (q (w 0x187c04740f18a9a 0x3d41b3855303e6 0x14cc298865301e2 0x153402582af1482) (w 0x290407880f500ce 0x194c2a682af0a62 0x132a078c04b0a66 0x3b44c789970aba))))))))) (q (q (q (q (q (q (q (q (w 0x3c41a7869b01ea 0x14c42998a410cb2 0x12c15780450802 0x95c11540ed8a9a) (w 0x7ec51787f081e3 0x175449d8195009a 0x374c40a818b11aa 0x3b435086a5063e)) (q (w 0x12c299889b0a9a 0xb444a040ed8116 0x22e43f886130202 0x20540c588d5127e) (w 0x12c02285331136 0x2b7207dc0ed0116 0x1b9c5168d3f1776 0x2332080c6e90d72))) (q (q (w 0x11408088bd1a5a 0x2f1a0fdc6e91486 0xdac6ab83930b42 0x269425582d104fa) (w 0x290c0fd89611196 0x11459e86e90d72 0x138c205816e84fb 0x110c0fd824b047a)) (q (w 0x20644138829101a 0x2520b7c04504fa 0x1fa440081018202 0x22c184889b02de) (w 0x11403f853101da 0x65407d85330a6a 0x4520b7c04b0c26 0x110c5ab8a470816)))) (q (q (q (w 0x239c40788631162 0x184c0b787eb11b2 0xc2402285331136 0x14c407685350116) (w 0x5be025819501f6 0x1fac46c831111cd 0x3b4298808b0612 0x8f602581950a6a)) (q (w 0x1544125cd5d131d 0x7ec2f9826084fb 0x14c4184889b04fa 0x14d4022819500fe) (w 0x17cc4cf41fb8a66 0x7ec08087e884c3 0x3ec0b7823d04c2 0x12c022819500fe))) (q (q (w 0x14c429a808b0612 0x12c033853301da 0x4060ca804a80cf 0x5be08085f901f5) (w 0x3ac24583991319 0x9a422186e91486 0x1ff44cc895d10a6 0x14c4045830902de)) (q (w 0x12c022807f1136 0x40407d85330a6a 0x91a075c0ed0abe 0x1fa445e880d05fa) (w 0x114299889b01d6 0x14c404583090096 0x3ae08080ed0a6a 0x222456481050021))))) (q (q (q (q (w 0x138c24383cd093e 0x1b9c3748a6f1486 0x22f44068bcb0886 0x321a0b7c7e91196) (w 0x1e2c5168add15aa 0x1a9c2ea826083f7 0xd2c1a7843c847b 0x7ee37381fb047a)) (q (w 0x258c2ee86610021 0xc7c16886a70d4a 0x1fd44b08add1a7e 0x1534075816f03f6) (w 0x19c07683091136 0x1ba435c86e7145a 0x11403f80fb012a 0x12c04581010a66))) (q (q (w 0x238a075c5350a62 0xf341e8885d1592 0x23a424f8115020a 0x22c46968c230886) (w 0x1fac46c88e7101e 0x2543748a4301d6 0x3b4045889b0a9a 0x11403f80670a62)) (q (w 0x3ec29985350096 0x374c49f404b8202 0x226c298831b00cf 0x290c3738a6f0a66) (w 0x374c15f40958dd2 0x14c429a809501d7 0x2f340c687d0812b 0x14d429882bf0272)))) (q (q (q (w 0x25604a81690096 0x122a076c9b70fe9 0x29bc52184e30812 0x110c07686e70dd2) (w 0x1fc43fa88010272 0x14cc44d8531012a 0x2540728324812b 0x14d441785331136)) (q (w 0x4ac0418294812b 0x14c41528659011e 0x153402582c51482 0x307c4cb408380e6) (w 0xb1404180f50282 0x29042988533012a 0x62404b804b0a9a 0x17e40f0404b8096))) (q (q (w 0xc52008c6c70022 0x3bc0a582110232 0x132041c3031482 0x4b421887cd023a) (w 0x20c47788150582 0x2b6c5e8831f068e 0x24c441d84cd0d4e 0x153429885350316)) (q (w 0x6ea041cdd30096 0x20a04ac3150c62 0x12e2a6804b055a 0x33c1cd87290d95) (w 0x44c233828b0076 0x1ba405986d30222 0xee255816d17de 0x1ba400f86d30225)))))) (q (q (q (q (q (w 0x38c619816d0076 0x35f201dc2d10956 0xa8c081408385d6 0x122420285468167) (w 0x1b943b186e91486 0x308c5388c3c81db 0x188c28c40ef8886 0x28e453d848681f7)) (q (w 0xfec59641019492 0xed405f410399b2 0x36ac14a825c820b 0x17546028410822b) (w 0x47619b8c6e8233 0x4743df804119c9 0xe42020c65304fe 0x283a08ecc670992))) (q (q (w 0x34544a4414b81fe 0x15ac2b289571302 0x200c692884e82df 0x6364a889a512c6) (w 0x2c7a0ddc1ff132d 0x1b6402885100da 0x362c06080bd0131 0x215204cc27b1642)) (q (w 0x347c64740bd946e 0x2c4434340c18156 0x10c4b541e18b52 0x7ee2538b928087) (w 0x3a4108c53b1135 0x34e25980d2847b 0x2932123c59d05e5 0x986071885305a2)))) (q (q (q (w 0x2ef213ec5310005 0xb6c2cd428b828a 0x34c0e383ad051e 0xb4401c82e70566) (w 0x1c3c36b84a501d2 0x9343b18a490eda 0x12cc06a403989fe 0x309408a40d385ae)) (q (w 0x2b5a06ac5d51b56 0x128407f41158762 0x2af40ea861c81ff 0x32c2ce8054838f) (w 0x3fe07f8daa851f 0x224a14ac1ef1805 0xab654482a5808a 0x4c440842af808a))) (q (q (w 0x8fe11f81688583 0xb6e3f885f30ffd 0xbae24f809d1549 0xc1a17ecca300cd) (w 0x89e1348c8b044e 0x2baa180cc210bd1 0x532120c2410c66 0x536022804f0376)) (q (w 0x282410b86531991 0x33220ddc33d008a 0x1145e88d9501ee 0x312184c1b7067a) (w 0xc240af89970332 0x6ec4228315032e 0x3232062c14d067a 0x6540628613155a))))) (q (q (q (q (w 0xc062c183008a 0x57c0b8819a8333 0x3354037824f0612 0x6640dd8845018a) (w 0x67c0e5406f829a 0x6f417f86130482 0xc540378845036e 0xcf40a681990376)) (q (w 0x1704020406f808a 0x33042f48da5097a 0xcf453080450ca6 0x1c2020c61300de) (w 0xcf40228d4f0476 0x316020855f0096 0xa546ae83bf0381 0x198423d81f719ca))) (q (q (w 0x1bc2b0804b018a 0xa544c740c58082 0x1a1c2aa84d1077e 0x7bc0f6847b0c26) (w 0x198403781f719ca 0x7b40f78682829b 0x1bc0a681f719ca 0x3dc0cb80708333)) (q (w 0x6640dc829919aa 0x666309814d1a9e 0x2d623e80b501ad 0x66a06bc2ef0551) (w 0x7bc12a86890aaa 0x35c0fb8ce503da 0x66418b815f016a 0x536037833d029a)))) (q (q (q (w 0x7b40f784770d11 0x60c0fb8c8519ca 0xc5c0a480b501ae 0xa7205ac33d02ee) (w 0x7bc0c186890a72 0x5dc0fb8ce503da 0x60407b40d7867a 0x35c0dc829919aa)) (q (w 0x2d63098d4f016a 0x81c29c8c050a51 0x35e23d8c79001e 0x60c06b8171062d) (w 0x2d4330869917ea 0x114062814d02ee 0x2d6020806f067a 0xf8c2e0858b04f1))) (q (q (w 0x1040228bf517a2 0x33940f281ef067a 0x1bc05a8bf103ee 0x17042c5898e818b) (w 0x31463c800f040e 0x2fd467281ef03ca 0x2bac5e88bf103ee 0x1143098041016a)) (q (w 0x9fa020c06f067a 0x232205ac65b04ee 0x29f2062c7ff01d2 0xa6a06bc07b0076) (w 0x11445c40f789f2 0x534022888e829b 0x1d441768488829b 0xf8c13382b10e1a))))))) (q (q (q (q (q (q (w 0x1d42c7415f8f52 0xc0413386310562 0x1d616383e30bd2 0xc5c0928b6d0489) (w 0x27c438782b104ce 0x16341c984890ea6 0x329408681f90b82 0x79c0f9815f00ea)) (q (w 0xcf412a8367058e 0xd9a03ac045009a 0x7dc047825b02f2 0x6045af807f00ea) (w 0x1bc19e889b032e 0x53430780450082 0x83c07b874e80eb 0x1ac420883f01ef))) (q (q (w 0x90c6a7406b8fc6 0x2d5c2fd864100f6 0x35c3e8410d841e 0x11c4b140d7821a) (w 0x2912023c0d70fba 0x1fd43db8c2300f6 0x1ec300804680f7 0x1340a8850700d6)) (q (w 0x15d4037889b0336 0x180c03a814d0c1e 0x11e033804116be 0x1ae41480f71031) (w 0x190408081a315d5 0x13e4685895c80eb 0xb4403a89d10bf6 0xd3444e834d12c6)))) (q (q (q (w 0x1fd2035c17700d6 0x5dc03587e1069a 0x4940c98d0a80d7 0xac4133831707c6) (w 0x1d34221870f14de 0x2b0c4b889550ea6 0x1bc19e889b00d6 0x19c0208b5f029a)) (q (w 0x11c29c80b5008e 0x79c0af4047816a 0x95c2d08367058e 0xcf444d804703ee) (w 0x2d7c307814d00de 0x1ea407040478082 0x3843f3406b84ae 0x4945f587f480eb))) (q (q (w 0x13e414f83170292 0x19c03a8d0b0c42 0x1f9c03581f7016a 0x11c03f80e90fee) (w 0x1bc19e889b16be 0x53430780450082 0x3a44b840418096 0x27dc10140478fee)) (q (w 0x23a035c96f018a 0x5d2020c1d90082 0x6bc2af406f8ae6 0x1d6022859d07ee) (w 0x327203dc63f00cd 0xefc2c840b58c46 0x2ea461540c58b46 0x38600c806681af))))) (q (q (q (q (w 0x3de06584230181 0x27c4524829314fd 0x436079876d0ec6 0x235206ec0dd0549) (w 0x18044a18931027e 0x14c4025804d027f 0x47c2d080f48293 0x5362ae801903be)) (q (w 0x329402a81e50455 0x23c08f814d01ea 0x33cc00c814903be 0x20bc307855d0a62) (w 0xce400cca8b00e6 0x14c40ff80950a6a 0x52629981a8812b 0x4f466c85d90abd))) (q (q (w 0x61406d8afc82bf 0x9ec0c887530f46 0xb5c06c80db80ce 0x19741e9417181ca) (w 0x101c59841758f5e 0x129c076816d081e 0x29b403340ed81ca 0x60e0f887f082f3)) (q (w 0x157417b4191847a 0x16416a89d08327 0x16426d89d08333 0x68e13980668337) (w 0x19a0d4c65700cd 0x18dc03341bb8cb6 0x72e31d80668383 0x19a0efc63d00cd)))) (q (q (q (w 0x188c2af41f38aba 0x7e6329806683ef 0x19a0ffc44f00cd 0x1154033420388a2) (w 0x8ee32a8066840f 0x158211ec6230f0d 0x188c58342418c46 0x9165ce80668487)) (q (w 0x2ff2127c7af00cd 0x272403342558c46 0x9de551806684e7 0x19a13ccaf900cd) (w 0x188c0b0427b97ba 0x9fe323806682c3 0x19a14dc44100cd 0x3194033429d93d6))) (q (q (w 0xaa62788066854b 0x19a176c8b700cd 0x2d6c03342ff8cda 0x59e31181668603) (w 0x562184ccc100cd 0x224403341598c46 0xc465c680668617 0x19a18dcd8b00cd)) (q (w 0x36bc033432f98a6 0x67e0cf8066866b 0x13a19bc3d300cd 0xac033404f8c46) (w 0x22631180888057 0x19a19cc40100cd 0x188c02c40cd819a 0x186311806080b3)))))) (q (q (q (q (q (w 0x19a07ac0f500cd 0x1a403340d181a2 0xcf6652806680d3 0x19a0d7c1af00cd) (w 0x2bbc03341098212 0x88e1118066867f 0x19a162c2c500cd 0xc3c03342f785ee)) (q (w 0x47608e8066861f 0x6320b7c62302dd 0x264033418d8c46 0x11e31180468133) (w 0x19a07bc0f700cd 0x64033414d829a 0x25604a80668033 0x19a0afc62302bd))) (q (q (w 0x64c033417582ea 0x64e311819880cf 0x265a0ccc6230335 0x2954242419b848e) (w 0x91e28084a5049a 0x2c7a0cbc1970fb1 0xb3c545424d84da 0x226c6e28d5f0506)) (q (w 0x13435186410a6e 0x178c55e8251043e 0x6fc528851109f2 0x77c1a28b4e84db) (w 0x5c1bb8379061a 0x104476828283bf 0x226c0ef86410672 0x9b4494891501c2)))) (q (q (q (w 0x77e15584f90a22 0x77c353821f02b9 0x2e9c1f7415d8bc6 0x165429b889b154e) (w 0x30c30c84131572 0x190419c815d02f2 0x142c3af821f0432 0x6fc15581df0d4e)) (q (w 0x186a0aec5e304f2 0x87c45285a71862 0x7e4184851700d2 0x178c0df815d0446) (w 0x5c15c800c82bb 0x1804064400d8c06 0x169c30b89af009a 0x178c0df800d14a2))) (q (q (w 0x86412081fc801b 0x178c00686a706da 0x89c1af400d82ba 0x1c9c026821b059e) (w 0x9a435e83070e1e 0xb3c581875e802f 0x1fe43d1899b0762 0x6fc0268017084e)) (q (w 0x18642ca8345063e 0x340b3821f0bc6 0x5740278dbd02ba 0x340b38345082a) (w 0x9f4050401782ba 0xc7c41780f300ba 0x4543208355068a 0x6fc00b85e313d2))))) (q (q (q (q (w 0x1340068167043e 0x226c29c815d009e 0x134300817a802f 0x3429b80170556) (w 0x59a006c15d009e 0xd1405a401786aa 0x6dc6a5405d837a 0x90408c82f28143)) (q (w 0x178c18480cb016b 0x3ce0a0800d06aa 0xd542f180b50611 0x74c0038cec816b) (w 0x306c0fb8da71b62 0x2d40938cd90142 0x6fc0db82ab01e6 0xd542f18309001a))) (q (q (w 0x220461640b58282 0x5e05a801681e7 0xfac02681790bdd 0x6dc0de807301fe) (w 0x178c1aa8017037e 0x18742ab8528802f 0x1a8c23d81c70702 0xd3c12885e30d4e)) (q (w 0xbca05ac017001a 0x90412488e1195a 0x18642da819a822b 0xb3c11c86511326) (w 0x1f2c1b182c90596 0x1c544f0878d0e3e 0x21e44bb832115ba 0x9240e1882111f6)))) (q (q (q (w 0x5c2f182090d16 0x454134800d016a 0x57616088f2822b 0x52c353842d0959) (w 0x16743ce836d03ee 0x2862f181bf0142 0x13e4114854511b5 0x287c33a86410d42)) (q (w 0xd8439187251382 0x23a413a88d311a2 0x25520e1c6190b2a 0x287c56e85450542) (w 0x71e38f872513c2 0x20442a281311b2d 0x71c1b080b111e6 0xb3c09889628163))) (q (q (w 0x1af456e815d064e 0x2c452f85450eda 0xd453b40b18556 0x70c27c80b10452) (w 0xc7c10f80c30826 0x5c050805d02ce 0x178c05a8115001a 0x19d201ac2ab037e)) (q (w 0x5ec4a088ef176a 0x1d7c3208dd300bb 0x87c30c8595006a 0x4540508167063e) (w 0x5c00685e30556 0x3cc1c8400d816a 0x7cc38985d504f2 0xe242b7812e802f)))))))) (q (q (q (q (q (q (w 0x219c48380a8806b 0x1ac2f980a19262 0x17cc5bb406b8aee 0x325c44d806b021e) (w 0x14ec022857500d7 0x14e40bb8aa902fa 0x180405040b18a6a 0x1d466b8d610b6a)) (q (w 0x2aa4058859d009a 0x226c29c85350aea 0xbbc0be81770a76 0x19841a580b680eb) (w 0x14ec17780750143 0x6ca03ac17d0a6a 0x184c04740b18be6 0x442548b50816b))) (q (q (w 0x14e4047804f009a 0x64427c80ee809f 0x205449888d51172 0x21c6b5860117f6) (w 0x14ec44d8539009a 0x10405a8b5f009e 0x5dc29d80450a6a 0x1024123404f82fa)) (q (w 0x233440687e903f6 0xbe459488b9117e 0x2aa429d889b02ca 0x1aa05ac5390a6a) (w 0x9440af406b9552 0x2de0ac80c101f6 0x14e429d804500d5 0xf0c607406b8a6a)))) (q (q (q (w 0x32c05b82510c32 0x56403580c10b3a 0x14d429d857500ea 0x120c0be818102ee) (w 0x2502035c045009e 0x1fc44a187cd0072 0x18042fa89311266 0x13c026806b016a)) (q (w 0x15d40bb818102fa 0x11444d85350a72 0x190c38340398a76 0x1ae0cc8940809f) (w 0x24c44a08059041d 0x46c62480758c02 0x7dc02a40b59136 0x1562ce80ff165a))) (q (q (w 0x33d402a836d0181 0x2de6e9818280ab 0xe4201ac56d0069 0x30e26781270206) (w 0xbac0f4814f0485 0x226c5af859d165a 0x7a402a824281df 0x7242ce8b2d05be)) (q (w 0x2ddc499405595ce 0x15411b85f301e7 0x14ac16a411596be 0x1f344a080a901a6) (w 0x24c443389070fe2 0x21c30084271ad6 0x1546af80dd0aea 0x8440268115010e))))) (q (q (q (q (w 0xe40f885390a76 0x17cc08740558a6a 0x2aba069c0ef01e6 0x6441668c230e96) (w 0x23bc3f888b90f9a 0x357c06986011262 0x14ec02a889b009a 0x14d401c81f10a72)) (q (w 0x2cb40f480c280ab 0xd404780c39542 0x7c429d805509a6 0x3f406040558a6a) (w 0x12a40f4814104aa 0xb5406a8bfb102a 0x241c05484f90a02 0x109c3008d6b10ce))) (q (q (w 0xbc2069c0350aea 0x357c06980d58c02 0x3be29d8d7a81a7 0x3bc069860101e5) (w 0x14e429d816504c6 0x15429a803903e2 0x19840fa4055809a 0x1d3a069cd6b0136)) (q (w 0x24cc5bb80d305aa 0xd407480d50c02 0x59408d804d1136 0x1540f885390a6a) (w 0x3124047804d0a76 0x13e43a740d3809a 0x1354498893315b6 0x3407486010952)))) (q (q (q (w 0x2d7c026889b1892 0x34c05a80b7010e 0x14e429a853b009a 0x1352006c05503e2) (w 0x75456d881506aa 0x2a45df84f90a02 0x24cc4a08db505ae 0x24c443389071212)) (q (w 0x21c21386010952 0x25ca054cb5f0aea 0xb5c14140b59b8e 0x24cc4a0805905aa) (w 0x2a66bd80a90c02 0x2de093825305c5 0x2a4043842f02bd 0x37429d81f100aa))) (q (q (w 0x14e429a8039001a 0x34c129808681a7 0x55404440d380aa 0x22612f8d6d03ca) (w 0x9640608173028d 0x2a401a80890b3a 0x7c402a800d01ba 0x14e429d85350072)) (q (w 0x126c09e408981a6 0x35609382e3085e 0xba416f849b0029 0x3540434015806a) (w 0x14ec05480d30112 0x37402a81f10a72 0x46c29a8039001a 0x3ea006c1f1009a)))))) (q (q (q (q (q (w 0x13201ac13d020e 0xb34144403985c2 0x22601c839080ab 0x93a054c03915e9) (w 0xe400540d38072 0x35601c8ba88017 0x1312077c03915f5 0xe414e40fb8072)) (q (w 0x43e01c8cb4820f 0x34aa063c039018d 0xe460e41158072 0x4c601c81b08237) (w 0xb62049c0390125 0xe407a413d8072 0x50601c83ea81eb 0x2aa0a7c03904e1))) (q (q (w 0xe417240ab8072 0x4ae01c812a82bb 0x52a08ec0390239 0xe4060414b8072) (w 0x53601c814c8183 0x5d20a4c0390291 0xe407f41678072 0x3de01c80f681ff)) (q (w 0x5a06bc03901ad 0xe406140178072 0x44408281128073 0x329c34440c387ce) (w 0x4540aa41059672 0x225208ac1bd05be 0x3fa0aac9070c02 0xd943718239063e)))) (q (q (q (w 0x10447a40ff859e 0x254140417392ea 0x8020bac29f00de 0x41c1ee814d829a) (w 0x5d413f83870716 0x7ac0f980e10636 0x2417e81d104e6 0x5d418d4107800e)) (q (w 0x7cc08382a90a66 0x744004827303d6 0x7cc641410785fa 0x14d400c4107820e) (w 0x41c0bbc04502eb 0x5742ee80d2820f 0x5e40e682b700de 0x7cc1fa80890656))) (q (q (w 0x12c36480d282f7 0x3c18d845902f6 0xf041ce83dd04fe 0xfd408e832f0112) (w 0x5ee083837303e6 0x9dc19f81770199 0xc02066c1f302f6 0x5de2f681b70b66)) (q (w 0x7fc1ee80070749 0xe1c08383f5065e 0xe920bec1f302f6 0x5e446181cf01c2) (w 0x5ec1c3810707ea 0x3340be816703e6 0x5f4070817682fb 0x5ec1c383f502f2))))) (q (q (w 0x33602580cd03e6 0xc020bbc48f0c29 0x70406985330cf6 0x12c08381f302ee) (w 0x19f4161828082ef 0x1ec00480330062 0x18541d28301012a 0x2e2429980f504fe)) (q (w 0x5dc08381f305ee 0xe8c10381b48013 0x34c3cb861505fe 0x7cc04683850012) (w 0x194025810706e6 0x18c0cd04f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100611824025647),(1,1835161),(2,1338782651207984607975840436797446),(4,616565172479430928194745204850),(5,98967590600839),(6,15503450227),(8,119858848432296),(9,1121528811387101353),(10,9187518997881440100524),(11,76473450479741744027549810),(12,123707944321138),(16,986391135013740701),(19,616568194535689516738900566168),(20,136903694680233),(21,5132066192176010650078611258933362),(22,16712015919),(23,1103488573884522677),(24,71335294367432988409102450),(26,76171514199764864320847987),(27,1134992873239355453),(28,616566985868155845989258100880),(29,164713615011443249617939259378048704847886),(30,9740205157030922625030),(31,106394770266968805148909648),(32,139102583791803),(33,8486511163792654278743),(34,1581239),(35,56829040619362911808916063675453464631),(36,2031736),(37,2072801),(38,46),(39,37783396492984790827851801),(41,124528251687765581784162329),(42,37783174906860529969733654),(44,1135043453391888462),(45,856730677555863145197710762062),(46,74960485185550224135405628),(47,3579082731498452017178),(48,75264524642086874934255731),(49,1121528812863496361),(51,1121525515335147634),(52,16376160370),(53,623996738956549883844738269240),(54,708177872841491411419981119575),(55,134702188298408),(56,75264635291046463315312792),(57,234),(58,623996741243946143484949684249),(59,1121528812326428817),(60,4464548965583463874585),(63,963870386419859479),(64,14630469679),(65,1121523313090437255),(66,86446239720618525129818159),(67,1966127),(68,116561924391106),(69,1843230),(70,1062978719844090060),(71,240),(73,8523238035800989048982),(75,1523770),(76,8338910223695779127410),(77,1139547607003177007),(78,75264192533143952200892568),(79,1116998272919207993),(80,626472923775778651222440321176),(81,86448526675474818955157523),(84,1121520016837673154),(85,98967590600871),(86,1044962122311344342),(87,9187564043223428407462),(88,1080962878159519823),(89,139102986379445),(90,9298276029017134923869),(91,616566985868110791848290877585),(93,963857191877664907),(94,554661820739554943554306932761),(95,16617236399593237087901235419493253126),(96,9187564043223227007144),(97,25577393817150391245302906748612830453105021763590),(98,1121523315372531878),(99,6899906535768945041562),(100,1139547611097399374),(101,1121528813870252205),(102,8671010169867101094002),(104,76473745587107379573063794),(105,76171477279255118197964914),(106,1121515618656944322),(107,76473745537560085748187317),(108,309521584070549423609117614102),(109,3793263718511453111298992850067481),(110,123158188712000),(112,1761394),(117,119859250970651),(118,436896997912600601),(119,9335137998014409965762),(120,1085494517749522601),(121,1008923974476439630),(123,75264524642104469267742834),(125,75264524660127665011499202),(126,75264524664621368161738921),(127,96723400707168341942870071),(128,1022573837773095336522956595222),(129,1121528813870227632),(130,9187523502580713300138),(131,8671010169867101323378),(132,66196473861552366888730738),(134,13023797680640209903647),(135,8892375602350840627376),(138,1121499123834855559),(139,1121530462198112440),(140,9335137998015014084826),(141,626470506366937841476809498769),(142,8671010165468115255410),(143,1085496717980688557),(144,9298244509318174744777),(145,842259452384034894),(147,136905372786883),(148,1085496718383653069),(149,9335137998015014060212),(151,1044962122311319752),(152,828762948831117480),(157,76171514199744520536793233),(158,1085484072456175761),(159,9298140900127324626975),(160,98967926169768),(161,3383643),(163,1121523862846480534),(164,1040455221061714088),(165,9335137998015416565948),(166,4888642616726969107148069498077298),(167,76473745654670719161221198),(170,67),(171,1884238),(172,9298280536463375671411),(173,206716307021912),(174,9187523507529656582328),(175,616566985868110800644585398387),(176,1135044009322422387),(177,29319808829440772280672285),(179,76171477279255118063509618),(183,1666451723256750181),(184,3793263719720637203357147699863577),(185,8265105218154795892800),(186,15101067378),(191,623997044324478254521815269548),(194,12618117929806504124441),(195,123705326419996),(197,1966158),(198,6937198168602709920719459677266008),(199,1121499123834757255),(201,5111781304270628294481474390442040),(203,1080987618579972112),(205,16712024297),(206,75264192524140601371189414),(207,16107987058),(208,1085496718383227025),(209,100617462112370),(211,120406657876102),(212,136905640812658),(213,136904768463029),(214,130304208887976),(215,1121523863517569138),(221,139104664068210),(228,1121528813870317752),(229,134154512908402),(236,1581209),(237,7870515857365382719099762832277538),(238,284752808613717738307371589657),(240,1121528812863619241),(241,10551929466763308425241),(249,129208120270962),(251,15705333875),(252,139104933027954),(257,120410819158130),(258,102266125508746),(261,1116976276981882958),(262,29233222134314316329596799643072931737703702249482),(263,36574286205931623916429337),(266,1139543212647948381),(274,128657490919471),(277,1085494517749383337),(278,282270278373146871828672757766),(279,16712016041),(282,72846488431799449416114232),(283,8855446079355061403737),(285,136905641074802),(286,1062974317032202355),(287,3189129079498663883898924197566310465832894470),(288,15436898419),(289,9298280537014675341427),(290,1121511768218574962),(293,1121528263107682473),(294,36574249204354882658844697),(304,4464359791307088150553),(306,124528251687765581851271193),(311,11289920815357093109778),(318,1794201),(319,9003029041347177382002),(321,4464634536726975143992),(322,7711284022143689097272),(323,15436873824),(324,37783174906860530037088278),(325,986394433817034909),(327,9187564043226314358957),(328,14020966716625669070901),(329,12617969311018599497743),(330,127006882013353),(333,1121515066753458290),(338,124259378307186),(339,16913318012),(342,12886401088),(343,1499200),(348,136904701403248),(349,1121528813870309527),(351,981886983951990811),(354,1139531664151781490),(361,8486484127351483146333),(362,1135026959375114318),(365,16107372568),(366,127008761127081),(369,616566985868110797346587410584),(371,12618009843414642122777),(374,76171182131349938308202610),(376,6040436766),(377,1917158),(384,8671014676764995158130),(389,1121511768487010418),(391,1139547609419292786),(392,1121520564311597170),(393,1785946),(397,8338910223695174844530),(398,86445059002895919177457742),(402,1245208),(405,127008761258150),(406,16980345020),(408,7342241038334381252633),(409,16913350780),(410,76171477238696330990370930),(411,1099007517198532722),(412,107214867447922),(414,1058473471284396146),(420,4612208489316584456252),(429,3579078226246335963158),(436,4464621025927824416824),(439,15436824666),(445,1589900968979234908),(446,14794739153262386675778),(464,6040502350),(466,117661167575174),(467,37783211944481459865657403),(471,15436611648),(482,136903225057464),(487,127007620407462),(493,16644882552),(522,15704997946),(535,1085494517279621265),(543,29319808829428677921341469),(549,16107913306),(550,12470512453668838203410),(559,1585335794821431325),(578,12618090910408166268998),(596,16980484143),(614,2072813),(618,1139509673315147823),(629,86871082655759),(745,3579082725447916797974),(757,1135037413930401964),(758,1135039063399170220),(759,1884207),(770,113),(775,230),(777,139104932995265),(778,8043744303020015943879),(784,1139544862318485692),(802,13872496542212319518776),(807,2515308503280075497729613917339700),(852,14351864145614343323654),(856,2312442300355490579888528234397714),(858,15089733908562725388294),(860,3449143),(863,4464580488031405129753),(864,3285257),(867,98967590600782),(874,3514649),(875,3547417),(882,3383583),(886,3514655),(893,1139543212648243401),(897,3186995),(901,2066283061724846407694),(903,3547447),(908,13872496542762679066649),(915,3547457),(929,616566985867709923647262564411),(935,34760196396652087829258262),(936,3514711),(941,3514715),(964,3383667),(973,616566985867709923647262564412),(974,1121528814205984976),(975,12618009843415447429145),(995,1825580289944514897476308764278790),(1047,1294366),(1078,14315123807345938333762),(1089,2064508),(1101,1753174),(1110,1441220604597854264),(1190,15436791894),(1223,1966310),(1227,1966314),(1243,1288079525166702614),(1246,157784281120816),(1256,4464634536726975152184),(1258,4464634536726706651192),(1262,1044962122311057576),(1267,3579064711049407315990),(1268,15839617219),(1272,3547423),(1278,131956831944768),(1282,1288059732078305294),(1285,2398346977998698528794),(1286,230899522387982),(1294,1139513522008596634),(1295,3514721),(1304,37783211917454912755327005),(1313,3449175),(1315,3247018808627060531226),(1316,3383639),(1324,3416445),(1333,103366643630131),(1338,12765664863547799822362),(1342,3247018808625449869326),(1344,15436333086),(1349,1572928),(1360,132505715417264),(1363,15705309280),(1371,102816753819802),(1393,1085497268072218825),(1396,1134973634403524686),(1406,13872496542762007986201),(1407,113643639274792352479641625),(1420,136905573990569),(1423,1288077324264357913),(1427,3579060207452397428761),(1430,1121528813870252208),(1432,3579064714900986707990),(1437,3579064711049407315982),(1441,3579082731499056414746),(1445,71637525804319498481320090),(1449,2066283061724846440470),(1451,34759975017706601956188174),(1454,1085494518957400233),(1456,1139547610493149365),(1457,4612208495364301086808),(1462,1288077325875011610),(1468,8301899621616076521625),(1476,1121523315976634537),(1481,3579082731499056414794),(1483,1121530463808970968),(1485,3579060207452397232153),(1490,1441218405574606873),(1495,11437373169657520209951),(1503,72846488431799447537066040),(1511,75264635322574957228515506),(1524,37783396492986988710199325),(1528,1139547609687875765),(1532,86749319824808420141703193),(1533,1139543212648267957),(1545,842273747780214938),(1548,37783175050993312446734415),(1551,1139539913106366621),(1553,12618090910408166268950),(1555,37783396492985339442855992),(1559,1139547609687883957),(1561,2066283061724846432270),(1568,116009685147786),(1569,16107618358),(1571,15704965174),(1573,4612122915974116999197),(1580,15436529718),(1585,1490998),(1588,37783396411922745173434393),(1589,1585335794821455960),(1597,571996609764109550677930729494),(1607,1121528813870399654),(1609,1121528814205796553),(1611,16107962464),(1627,1139543212648366256),(1644,1121528814205984944),(1647,8892199938323725557814),(1649,67707852749232456374354064),(1651,1008925627905581208),(1654,119860794843274),(1659,1135033558256771143),(1660,1121530463808970936),(1695,11437499272096421175318),(1701,9187564043226314096808),(1704,1035926881885814886),(1712,1835104),(1713,1288072927291629590),(1714,2398328957001978265617),(1717,1916975),(1725,14362001455),(1726,1040432681274515591),(1734,11437274089915626496022),(1740,1139543212648005749),(1749,1139543212648169648),(1752,129206173704365),(1754,1085497268072161425),(1758,15705047104),(1761,16912449583),(1769,79)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7cc018838b0119 0xc04003814c8063 0xe1c08380e1074a 0x170c025838b05da) (w 0x1e0f980cd0062 0x7cc0dc81a313b9 0x34c07086148067 0x1c02581070012)) (q (w 0x26400782048013 0x79403789dd0636 0xe74176810f04fe 0x7cc1c2832b0782) (w 0x170c025810706e6 0x1c0668031043a 0x63c00540078012 0x2e070853c8013))) (q (q (w 0xcf2007c9bd02d5 0x3ec0f040318b4a 0x2e22032c5a90aa6 0x38403dc1f3015a) (w 0xdbc112808d8b52 0x256302895f113a 0x1cc043808d0bdd 0x14d40ca8018811b)) (q (w 0x6742c840198006 0x2b62d282e9039a 0x1cc066c0070c1d 0x4c1c184d081a7) (w 0x4e12b80631542 0x17b44f4811d131d 0x34c0098ce7036e 0x4c12580e10032)))) (q (q (q (w 0x18e070801901a6 0xbd4031819f0055 0x38400c80d30026 0x34c00989968057) (w 0xae01580e10032 0x18e07082a501a1 0x7e403480ef033d 0x38400c80d319ce)) (q (w 0x18e187806300e6 0x339c068c11d0c1d 0x1a4070801901a6 0x265a034c0730cfe) (w 0xdfc1e18c9301a2 0x8ec34884d10ba2 0x3460708ce70c82 0x2964068822f0d05))) (q (q (w 0x127c27f8c6b0eca 0x25400c80d300d2 0xf0c6498c9681a3 0x1a0c2f5823b09a2) (w 0x245414385a5023a 0x1a467381b701a2 0x38400c80d300c6 0x3be30289a281a3)) (q (w 0x8ec26883c31926 0x169408e86830bd6 0x24b40708ce7036e 0x34c031806901a2) (w 0x18c06882a70032 0x1a4174802880d3 0x7841fd80fc8053 0x23fc1d388e481a3))))) (q (q (q (q (w 0x3bc302823712de 0x2d8c14340f581c2 0x3cc2fe8042820f 0xf3c153889b020e) (w 0x3f404481e70ba2 0x16a40f080d10d0e 0x1904070833901ea 0x33da021cb190476)) (q (w 0x17ac0f38b270062 0x78406886870826 0x8ec0db80e10b52 0x38444d80ef1632) (w 0x3f40f04031919e 0x8ec070803101de 0x7cc5c440319632 0x25d4018880481a3))) (q (q (w 0x34c03180690052 0x69435840318032 0xb343cf82b1088a 0x27f2077c32901d2) (w 0x310c4cb80ef01a2 0x1db43b1870f1492 0x31ac1a485690426 0x19040eb84a716c6)) (q (w 0xc0c070889b1632 0xdec01f40d185b6 0x3440f0841301fa 0x2c6411d864109fe) (w 0xa402180e11136 0x34c015806300d2 0x358404a80310032 0x13ec327401981a6)))) (q (q (q (w 0x2fea014c15509fa 0x454004402b8232 0x59c0dd83368013 0xfe00682868063) (w 0x4aa021c4a70a8d 0x3b43ff402b8056 0xa22031c96f129e 0x18c49e406981c6)) (q (w 0x1c4cb40639096 0x55435a4095931e 0x3860aa837c81a3 0x1aa2077c15510d9) (w 0x5543e340f582aa 0x41e0aa822c81fb 0x83205fc155017d 0x554002410f82aa))) (q (q (w 0x4560aa823e800b 0x337a061c1550185 0x11406e4119808a 0x11e023894681bb) (w 0x30a08ec3310b21 0x3d4077412b85a2 0x3be158864504d6 0x2a2a0a6c04b1105)) (q (w 0x1140aac04d027e 0x14d441785310096 0x35ac2ec823482cf 0x18044a0818b15d2) (w 0x35f416385530096 0x59c04180f90126 0x32c0044083855e 0x20ec3f881711282)))))) (q (q (q (q (q (w 0x20c6e186010316 0x59c2a985350096 0x2042998d7b055e 0x1ca004c04d0a62) (w 0x262988009000e 0x24c43f881711281 0x2a2c6b18943125e 0x242f74081808a)) (q (w 0x7c08a4009809a 0x1d4408980a30912 0x2ebc38686d50dda 0x6c07e408381c6) (w 0x24e02881130146 0xed400d84fd017d 0x44c08885430a8e 0x14438686d5143e))) (q (q (w 0x38c61982b116a6 0x6c09b80c280a3 0x5a450285430a8e 0x1b543768a1f0226) (w 0x18945a1401b81c6 0x384137813709fa 0x1b2c366870301ea 0x74052846f019e)) (q (w 0xa3408981110772 0xecc07781068147 0x151c09b802309fa 0x1db40b48a050a86) (w 0x28c36886d70dca 0x1c6433c82b3051a 0x14400d87a10e1a 0xf200dc4b301c6)))) (q (q (q (w 0x1fc2011c3b50122 0x275201ec94105a2 0x14ec417409180b2 0x30bc29280d68147) (w 0x3545cb40a586a6 0x1840bf40bf8206 0x2c04781270b3a 0x1a2c299853b0a6e)) (q (w 0x3540e440618c1e 0x35e04781270206 0x904153802b131d 0x2c03080d705e6) (w 0x186299853b0a6e 0x35e2ce8cb71105 0x323c16e85e30155 0x1a4406b81f70666))) (q (q (w 0xa8c2a2876514b2 0x2fc20985d10c82 0x183c0938b2d19b2 0x14cc29d800b00c2) (w 0x292030c08f0a6e 0x242416a88150166 0xb4a052c4f90a6e 0x2ae16a82a70bfa)) (q (w 0x242416a8103029d 0x18046b580870bde 0x18629b8061009a 0x150c2e0849f0209) (w 0x1b9420987630c2e 0x22e407181690ba6 0x35ac00881471a96 0x2ce02685ef0b3a))))) (q (q (q (q (w 0x7b414a84930391 0xc6411e8cec817f 0x8846d8811f0196 0x2fc0598217043e) (w 0x35ac2f787f10576 0x2c02f804d0006 0x28c299853b0a6e 0xc62059c08f00c2)) (q (w 0x250a05fc217043e 0xd1c477860f0f36 0x35e40a831f0676 0x183c0e484930b21) (w 0x3860f681e503de 0xc5c0378cf90c1d 0x3840088ab701ae 0x18405f8537011e))) (q (q (w 0x2cc092812d1ba6 0x14dc075406f8146 0x4f404240b38a76 0x175c3b6879d13e2) (w 0x127c25a80d50a86 0x21609385370a76 0x4fc008825111dd 0x7245cb80c90546)) (q (w 0x17c0268d6b010a 0x38405185370166 0x183c0378061011e 0x1be29b831280bf) (w 0x29440a8c1f0021 0x14dc3008d6b05aa 0x17c280804d09f2 0x18404780e100de)))) (q (q (q (w 0x358202fc5331ac2 0xc7c50540618a66 0x205411984eb0236 0xb5c21f84a9001e) (w 0x24242f78087027e 0x3e1818601057e 0x22e4037c26904c1 0x250415f800f01ba)) (q (w 0x18043f8820b0742 0x120411c804d0006 0x14cc29d85370016 0xc0c030805f0146) (w 0x8c42098b3a810b 0x409f800f1b56 0x250415f806f1172 0x21c3f8820b0742))) (q (q (w 0x13400186011ad6 0x120404283030016 0x28c299853b0a6e 0x64a007c06100be) (w 0xb5c4e8831f1b32 0x35ac3f8820b00f2 0x14dc005804d0006 0x250403085330a76)) (q (w 0x374c02288ef00be 0xd6c00d400b811e 0x1fc4105803d01c6 0x250400588b90006) (w 0x14cc6e9893510ce 0x3c030805f0146 0xcb2005c5370626 0x374c16a8815068e))))))) (q (q (q (q (q (q (w 0x2c27c83130a02 0x14dc030800f012e 0x23cc09c88d08017 0x18740d680c6801f) (w 0x72a00dcc130456 0x10a02fc2a30532 0x29f2030c413143e 0x4340218405080e)) (q (w 0x25e3b1845e810b 0x2f403c821500b1 0x1e64a087f11266 0x28e2ea8db50295) (w 0x1ac191802111a9 0x1e418f80a31286 0x14c400580f31266 0x863f8894105ae))) (q (q (w 0x7cc0e881090669 0xcf401980170062 0x5e13e89090042 0x7cc11580590509) (w 0x13543638b5d04b2 0x35943e681a1002e 0x35ac2f7894105ae 0x2c0798165010e)) (q (w 0x24cc000827d0fe2 0x13e45a540178a62 0x22409e874315c6 0xbc33180b911aa) (w 0x2ec0d38c4119ce 0x51c0e4868303a2 0x24240008015015e 0x21c0d085ef0016)))) (q (q (q (w 0x14c4499827d1ad6 0x20c0a28a6a8003 0xa2462588d5102a 0x24cc26c8867059a) (w 0x2c49780e50a62 0x96c17783668043 0x445c80211516 0x17bc03381ab006a)) (q (w 0x5944a180871ad6 0x9f43f8853101e6 0x104c08e40018016 0x1b1c09d807703ce) (w 0x2c49789090002 0x35ac04381a10bde 0x9f43f885311266 0x104c04883008003))) (q (q (w 0x1b1c12c822b085e 0x24bc4a084a50342 0x25c01d402f8016 0x1f340b68a7d0dca) (w 0x22e401e802f09d6 0x15d46b58087002e 0x250425281651286 0x39429889330216)) (q (w 0x23ba00bc00b125e 0x1d406c811905ae 0x14f42a980070c3e 0x35ac04380171262) (w 0x24bc07281651286 0x1fc200bc9410016 0x250400b8be9030e 0x3c4032804d11de))))) (q (q (q (q (w 0x242436380730c1e 0x14d441d804b1286 0x88411c85311262 0x62c2a986170c3e) (w 0x6e40228b78802f 0x1d6c0c4805a805f 0x27742ac86270f1e 0x110c29a804b005e)) (q (w 0x2c49785311262 0x154c30b861f0442 0xbe00b81b90316 0x7dc1798121025d) (w 0xaba018c04b0016 0x13c06c88b905ae 0x17bc01787f101ca 0x250c4a08059009a))) (q (q (w 0x110c29a883b0096 0x2c49785311262 0x5741518680805f 0xc4094802f0152) (w 0x5e0c58909002e 0xbe34086630485 0x235435c82690569 0x11418a8a0d1172)) (q (w 0x13ac12e85c1038a 0x17bc0008035018a 0x6f40dc800b009a 0x58430b802f0356) (w 0xbc407280338a72 0x250c3f88b631262 0x5c005892f1266 0x185c2e8802f093e)))) (q (q (q (w 0x2c44d403b82c2 0x13cc55b8684807b 0x3ca02dc30b0352 0xc92032c00b1ba6) (w 0x1de01e80490956 0x62c00b859d02ad 0x1de03b80651ba6 0xb6017802d0099)) (q (w 0x1dc032853101a5 0x1960f1804c805f 0xf6a03bc00b0a79 0x1b5c0874079801a) (w 0x1db409a872713e2 0x183a048c04313ce 0x213a04bc077001a 0x2efa051c94101da))) (q (q (w 0x1ca052c2d7099a 0x1c9c5d2831f0c42 0x10c4ea876d0c82 0x28c16b80a50826) (w 0x1b0436640a58a72 0x29c067801f0046 0x44408984870912 0x1b5c524850506ca)) (q (w 0x27444ea83290e4e 0x309c62587a30f32 0x2944418aff0c86 0x7e29c80a305ae) (w 0x7c0728dd305e1 0x2c16b836900c6 0x25c29c80a309b2 0x3746b0802f007a)))))) (q (q (q (q (q (w 0x99c04f8050803f 0x4944748a1d0082 0x20a405a8b6d136e 0x1d4c0b1874f13e2) (w 0x1e40c6884f01d2 0x258c4c28887119a 0x2c00f889b005e 0x23cc007824c8047)) (q (w 0xb446e98192801f 0xbcc4c78c590056 0x8c03b800d0482 0x5ca011c01f005e) (w 0x1c7c36889f1021e 0x4dc080875311b6 0xb44023804f0272 0x110c126820f00fe))) (q (q (w 0xfc4208973117e 0x8c439896712aa 0x2c00f889b005e 0x213c04289408047) (w 0xb446314047919a 0x8c29c8047009f 0xbc005801f1136 0x22c404288d480a3)) (q (w 0x10c061854280f3 0x4d436a8a1f004a 0x24d4433870d0e16 0x77469f826900de) (w 0x1fc03c8c63010a 0x226c0118539008e 0x144017800b003e 0x2efc03087248087)))) (q (q (q (w 0x18603985d501fe 0x220c613831f0041 0x3b403188b900c2 0x8c29c804706d2) (w 0xbc005801f1136 0x99c041406180a2 0x10403581510516 0x318c042886711de)) (q (w 0xbc021830300c2 0x1364005801f1136 0x14e441780510046 0x36a00fcd610046) (w 0x7cc307402385ae 0x1cc047802b0083 0x250c16a8c688087 0x10e0218dd311aa))) (q (q (w 0x10c04c804100e5 0x7c005804901ba 0x10e05189508083 0x113423184650505) (w 0x122401280d10e92 0x292409a8133030a 0x2fe40298b1f02da 0x235449e80910826)) (q (w 0x3b4011893510ce 0xb5c1b4803d01ca 0x14e406e882f0086 0xbc005804109b2) (w 0x31ea012cd61003e 0x15fc35f404183e6 0x7409540438af2 0x1d8c08982b30a86))))) (q (q (q (q (w 0x292409a86d70e1e 0xb9c5238b9b0ea6 0x13e012804e803b 0x2bf414b83b50051) (w 0x44c2a18c6b02b6 0x1b5c3b187990222 0xb9c59887531492 0x104307402981d2)) (q (w 0x226c07480290726 0x13c63183130016 0x9400f802f0092 0x22e2014cd6100e6) (w 0x20bc005889b01da 0x10c49c40498a72 0x10616883930082 0x44404981530a85))) (q (q (w 0x29244f886d70ec6 0x291c53e801d0ea6 0x1ca00ec2d105ce 0x24d4433801d0082) (w 0x20bc0238049010a 0x136444d801f005e 0x2c014853900fe 0x19200ecd61004a)) (q (w 0x213c4a0875313e2 0x3c41a401f831a 0xb5c156809e801f 0x308c57f8964804b) (w 0x2362014c7530f46 0xd84036832301b2 0x20441d400f801e 0x12c298800b0c02)))) (q (q (q (w 0x27c4007804d0a6a 0x12c01280290e4e 0x14c429a803d003e 0x114005802f003a) (w 0x7e072882e801f 0xf429a8c63001e 0xa4c15f400f803a 0x8c58f816d1492)) (q (w 0x2544178bf904ca 0xbc62c8045075e 0x14c400385350aa6 0x3c00383db003e) (w 0x7401e85350a62 0x14c403a804c800f 0x7401e80070096 0x1cc00e8531019a))) (q (q (w 0x2adc0384007864a 0x2c5f8866109d2 0x2f3a007c531000e 0x4c40d483110346) (w 0x22200ec00b002a 0x339c3418203078e 0xa6c0d4824505be 0x2c00e8d511236)) (q (w 0x338a00fc531000e 0x32c05b81c9078a 0x45a011c0070016 0x11c427984d1156e) (w 0x2c0d4805b0616 0x1ea012c531000e 0x1da014c00b0b4a 0x1bec0a5404182ca)))))))) (q (q (q (q (q (w 0x99c6c68c628087 0x290c243843b0396 0x1c0d4802f0d72 0x33e401381c8808b) (w 0x66c0188996804f 0x21c2ce80168063 0x104003804d0c02 0x154407b40478c1e)) (q (w 0x183c04a85530032 0x10600380470082 0x236a010c02111dd 0x8404288f500aa) (w 0x2740218c631106 0x1c017859d0356 0x226c07280410a62 0xca010c1b90016))) (q (q (w 0x51c013817f057a 0x84057801516c2 0x226c0728531037a 0x18044848d6b0016) (w 0x10402680870b3a 0x35943e64015800e 0x167401181a1058e 0x26c4414021800e)) (q (w 0xb346b280690f9a 0x8406080ad1172 0x35ac04388d5002a 0x3940268a8b0c02) (w 0x14c4003800b1136 0x97401c40158082 0x1804043859d0002 0x6f4007802d009a)))) (q (q (q (w 0x14c4003800b0372 0x1f3404d8000801f 0x2b445c82cd1aca 0x167407280210182) (w 0x18046b58087125e 0x54007804d1516 0x10429880070016 0xb1444140018c1e)) (q (w 0x1ba427288ad063a 0x3b4166805f0e46 0x2a9c6238683008a 0x7c0cd8dbd082a) (w 0x6e40de81a900ce 0x1042988165000e 0x226c07285750002 0x84363400f8016))) (q (q (w 0x18046b5808d010e 0x394007804d1516 0x14c4003800b1136 0xa3a007c0010082) (w 0x23404386c703e6 0x9402686011ad6 0x104003800b001e 0x20ba000c60f0002)) (q (w 0x256a006c001001a 0x76a007c5fd1832 0x18b407a8005060a 0x37c073857d00ae) (w 0x12145c98a750f3e 0xbc449c84431846 0xa440b7800f10ce 0x29240a1878914b2))))) (q (q (q (q (w 0x1db43b187650e4e 0xac05582a70a86 0x263c29a8539007e 0x2a044a682f3075e) (w 0x341208001005e 0x7cc03940058016 0x2c147808e801b 0x14e40068019003a)) (q (w 0x2a82007c007105e 0x1c8c26883650472 0xb3402f804508e2 0x311c04e868301d2) (w 0x19c0cd8dbd132e 0x14d401e800b0352 0x1c41785390032 0x560008005001e))) (q (q (w 0x4417d8023011d 0x14e400c800f002a 0x4003882f0a6a 0x282000c60f000a) (w 0x16003800b05de 0x3e0d780670335 0x36005800d051d 0xa7c02686010075)) (q (w 0x9c17181f70c82 0x49c2ce803519f2 0x1400382ef0016 0x2c2002c001011e) (w 0x23a008c6c70182 0x4e00580070026 0x32c128816102bd 0x56047800b0c26)))) (q (q (q (w 0x1c00280130022 0xa403940058002 0x44006808e8027 0x1c002800f0026) (w 0x722002c60f0002 0x65a006c59d01f6 0x62c2258b5700fa 0x444d802f001a)) (q (w 0xae404580310016 0x1c00285310c0a 0xbbc00a81488017 0x12c00381590016) (w 0x34c3078001000a 0x619280050a62 0x160a680038006 0x31c60981410035))) (q (q (w 0x16451888150246 0x180400b85a10b3a 0x14c40268a8b02aa 0xf4221804b0aa6) (w 0x23c0018009000a 0x1740c48036800b 0x5c2ca859d00b2 0x12c0008dd311de)) (q (w 0x183c04780050006 0x20bc00185310626 0x2002c0030a6a 0x5d4002800183b2) (w 0x10006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  intro h55 h59 h80 h87 h95 h103 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3937,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1059,(R u98 Z1950 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z314,Z4010,Z314,Z314⟩,Z1282,Z2170,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z554,Z4076,Z554,Z554⟩,Z1446,Z2333,Z3543⟩,⟨⟨(R u80 Z811 80),Z4147,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u98 Z1731 98),Z2623,Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3955,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),Z2025,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4026 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1325 82),Z2224,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u80 Z610 80),Z4096,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1503,Z2371,Z3615⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4163,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1782,Z2680,Z3863⟩⟩,⟨⟨⟨Z177,Z3972,Z177,Z177⟩,Z1191,Z2070,Z2965⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1390 u95 95) u123 123),Z2258,Z3355⟩,⟨⟨Z652,(R Z4112 u103 103),Z652,Z652⟩,Z1533,(R (R Z2456 u47 47) u64 64),Z3670⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2733,(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3988,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1231 u87 87),(R u34 Z2119 34),Z3004⟩,⟨⟨Z517,Z4059,Z517,Z517⟩,Z1425,(R (R Z2300 u47 47) u61 61),Z3456⟩,⟨⟨(R u80 Z713 80),Z4130,(R u80 Z713 80),(R u80 Z713 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2538,Z3756⟩,⟨(R u18 Z984 18),Z1905,Z2793,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u55 Z1970 55),(R u55 Z2865 55)⟩,⟨⟨Z320,Z4014,Z320,Z320⟩,(R u18 Z1293 18),(R (R Z2195 u47 47) u59 59),(R Z3123 u128 128)⟩,⟨⟨Z560,(R Z4080 u103 103),Z560,Z560⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3572⟩,⟨⟨(R u80 Z816 80),Z4151,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1132,Z2051,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),(R Z4030 u87 87),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1337,Z2231,Z3317⟩,⟨⟨Z620,Z4100,Z620,Z620⟩,Z1513,Z2377,Z3620⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4167,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1799,Z2691,Z3873⟩⟩,⟨⟨⟨Z194,Z3976,Z194,Z194⟩,Z1199,Z2083,Z2977⟩,⟨⟨Z471,Z4046,Z471,Z471⟩,Z1395,Z2266,Z3399⟩,⟨⟨Z660,Z4116,Z660,Z660⟩,Z1538,(R (R Z2461 u16 16) u64 64),Z3706⟩,⟨Z940,(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨Z249,(R Z3994 u103 103),Z249,Z249⟩,Z1248,(R u34 Z2131 34),Z3015⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,Z1429,(R u111 Z2306 111),Z3463⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4134,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1659,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),Z2802,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3946,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1093 18),(R Z1980 u47 47),Z2897⟩,⟨⟨Z372,(R Z4018 u87 87),Z372,Z372⟩,(R u18 Z1303 18),Z2200,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z588 u16 16),Z4084,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1479,Z2358,Z3589⟩,⟨⟨(R u80 Z820 80),Z4155,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u98 (R Z1745 u66 66) 98),(R (R Z2645 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u55 Z1139 55),Z2057,Z2947⟩,⟨⟨(R u1 Z424 1),Z4034,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3324⟩,⟨⟨Z628,(R Z4104 u103 103),Z628,Z628⟩,Z1519,(R u127 (R u111 Z2411 111) 127),Z3637⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2697,Z3878⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3980,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1223,Z2096,Z2991⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,Z1404,Z2271,Z3432⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,Z1542,(R u111 (R u80 Z2468 80) 111),Z3722⟩,⟨Z963,Z1866,Z2753,Z3908⟩⟩,⟨⟨⟨Z300,Z3998,Z300,Z300⟩,Z1262,(R u98 Z2145 98),Z3087⟩,⟨⟨Z530,Z4068,Z530,Z530⟩,Z1436,(R u111 Z2313 111),Z3488⟩,⟨⟨(R u111 (R u80 Z754 80) 111),Z4138,(R u111 (R u80 Z754 80) 111),(R u111 (R u80 Z754 80) 111)⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R u63 (R u55 Z2811 55) 63),(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3951,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1107 82),Z2017,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u80 Z397 80),(R (R Z4022 u87 87) u103 103),(R u80 Z397 80),(R u80 Z397 80)⟩,(R u82 Z1316 82),(R u111 Z2209 111),Z3220⟩,⟨⟨(R u80 Z598 80),Z4090,(R u80 Z598 80),(R u80 Z598 80)⟩,(R (R Z1497 u95 95) u125 125),Z2364,Z3596⟩,⟨⟨(R u80 Z824 80),Z4159,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1763,Z2653,Z3858⟩⟩,⟨⟨⟨Z158,Z3968,Z158,Z158⟩,Z1182,(R Z2062 u103 103),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4038 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1370,Z2254,Z3333⟩,⟨⟨Z634,(R Z4108 u103 103),Z634,Z634⟩,Z1528,(R u127 (R u111 Z2424 111) 127),Z3644⟩,⟨(R u82 Z907 82),(R u34 Z1815 34),(R u55 Z2703 55),Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3984,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1227,Z2112,Z2997⟩,⟨⟨(R Z510 u66 66),Z4055,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1414,Z2276,Z3445⟩,⟨⟨(R Z695 u16 16),Z4126,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1551,Z2488,Z3737⟩,⟨(R u18 Z972 18),Z1888,Z2783,Z3914⟩⟩,⟨⟨⟨Z307,Z4005,Z307,Z307⟩,Z1273,(R u98 Z2157 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z546,Z4072,Z546,Z546⟩,Z1440,Z2329,Z3496⟩,⟨⟨(R u80 Z807 80),Z4142,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u98 (R u65 Z1695 65) 98),(R u55 Z2600 55),Z3799⟩,⟨Z1023,(R u98 Z1942 98),(R u63 (R u55 Z2820 55) 63),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3938,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1069,(R u55 Z1961 55),Z2859⟩,⟨⟨Z315,Z4011,Z315,Z315⟩,Z1285,Z2174,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z555,Z4077,Z555,Z555⟩,Z1447,Z2339,Z3553⟩,⟨⟨(R u80 Z813 80),Z4148,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u98 Z1732 98),Z2624,Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3956,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2026,Z2912⟩,⟨⟨(R u1 Z411 1),(R Z4027 u87 87),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1329 82),Z2228,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z615,Z4097,Z615,Z615⟩,Z1504,Z2374,Z3616⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4164,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1792,Z2681,Z3864⟩⟩,⟨⟨⟨Z185,Z3973,Z185,Z185⟩,Z1192,Z2076,Z2966⟩,⟨⟨(R u65 Z452 65),Z4043,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1392 u95 95) u123 123),Z2259,Z3375⟩,⟨⟨Z653,(R Z4113 u103 103),Z653,Z653⟩,Z1534,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3680⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),Z2736,Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3991,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1232 u87 87),(R u34 Z2122 34),Z3007⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,Z1426,(R (R Z2302 u47 47) u61 61),Z3458⟩,⟨⟨Z722,Z4131,Z722,Z722⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2539,Z3758⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2794,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3943 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),Z1971,(R u55 Z2866 55)⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4015,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,(R u18 Z1296 18),(R (R Z2196 u47 47) u59 59),Z3177⟩,⟨⟨Z565,Z4081,Z565,Z565⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3575⟩,⟨⟨(R u80 Z817 80),Z4152,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u55 Z1133 55),Z2053,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z4031 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1341,Z2233,Z3318⟩,⟨⟨Z621,Z4101,Z621,Z621⟩,Z1514,Z2378,Z3632⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),Z2692,Z3874⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3977,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1200,Z2088,Z2978⟩,⟨⟨Z472,Z4047,Z472,Z472⟩,Z1399,Z2268,Z3412⟩,⟨⟨Z663,Z4117,Z663,Z663⟩,Z1539,(R u111 Z2462 111),Z3716⟩,⟨Z951,Z1850,(R (R Z2750 u119 119) u125 125),Z3905⟩⟩,⟨⟨⟨Z261,Z3995,Z261,Z261⟩,Z1251,(R u34 Z2132 34),Z3016⟩,⟨⟨Z524,Z4064,Z524,Z524⟩,Z1430,Z2307,Z3464⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4135,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u82 Z1000 82),(R u34 Z1918 34),Z2804,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3947,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1094 18),Z2011,Z2898⟩,⟨⟨(R Z377 u16 16),(R Z4019 u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1305 18),(R u111 Z2201 111),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z590 u16 16),Z4085,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1490,Z2361,Z3591⟩,⟨⟨(R u80 Z821 80),Z4156,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1746,(R (R Z2646 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3965,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u55 Z1145 55),(R Z2058 u103 103),Z2948⟩,⟨⟨(R u1 Z426 1),Z4035,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3325⟩,⟨⟨Z630,(R Z4105 u103 103),Z630,Z630⟩,Z1520,(R u127 (R u111 Z2414 111) 127),Z3639⟩,⟨(R u82 Z901 82),(R u34 Z1811 34),Z2699,Z3879⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3981 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1224,Z2102,Z2992⟩,⟨⟨Z497,Z4052,Z497,Z497⟩,Z1407,Z2272,Z3434⟩,⟨⟨Z678,Z4123,Z678,Z678⟩,Z1545,(R u111 (R u80 Z2470 80) 111),Z3724⟩,⟨(R Z964 u87 87),Z1867,Z2776,Z3909⟩⟩,⟨⟨⟨Z302,Z3999,Z302,Z302⟩,Z1265,(R u98 Z2148 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z531,Z4069,Z531,Z531⟩,Z1437,(R u111 Z2315 111),Z3489⟩,⟨⟨(R u111 (R u80 Z757 80) 111),Z4139,(R u111 (R u80 Z757 80) 111),(R u111 (R u80 Z757 80) 111)⟩,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u63 (R u55 Z2814 55) 63),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3952,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1108 82),Z2019,(R Z2908 u119 119)⟩,⟨⟨(R u80 Z399 80),(R Z4023 u87 87),(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1319 82),(R u111 Z2214 111),Z3221⟩,⟨⟨(R u80 Z603 80),Z4092,(R u80 Z603 80),(R u80 Z603 80)⟩,(R Z1498 u125 125),Z2365,Z3602⟩,⟨⟨(R u80 Z825 80),Z4160,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1769,Z2670,Z3859⟩⟩,⟨⟨⟨Z159,(R Z3969 u103 103),Z159,Z159⟩,Z1184,Z2064,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4039,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1375,Z2255,Z3337⟩,⟨⟨Z643,(R Z4109 u103 103),Z643,Z643⟩,Z1529,(R u127 (R u111 Z2427 111) 127),Z3651⟩,⟨(R u82 Z909 82),Z1824,(R u55 Z2716 55),Z3897⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3985,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1228,Z2114,Z2998⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,Z1421,Z2294,Z3449⟩,⟨⟨(R u80 Z698 80),Z4127,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1552,Z2511,Z3739⟩,⟨(R u18 Z981 18),Z1898,Z2787,Z3915⟩⟩,⟨⟨⟨Z308,Z4006,Z308,Z308⟩,Z1274,(R u98 Z2160 98),Z3111⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,Z1441,Z2330,Z3505⟩,⟨⟨(R u80 Z808 80),Z4144,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u34 Z1719 34),Z2604,Z3800⟩,⟨Z1038,(R u98 Z1943 98),(R u63 (R u55 Z2821 55) 63),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3939,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1070 u87 87),(R u55 Z1964 55),(R u55 Z2862 55)⟩,⟨⟨Z317,Z4012,Z317,Z317⟩,Z1286,(R (R Z2191 u47 47) u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,Z1453,Z2341,Z3559⟩,⟨⟨(R u80 Z814 80),Z4149,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u98 Z1735 98),Z2630,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3957,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2029,Z2922⟩,⟨⟨(R u1 Z414 1),(R Z4028 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1332 82),Z2229,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,Z1510,Z2375,Z3618⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4165,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R Z1794 u103 103),Z2682,Z3866⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3974,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1196,Z2077,Z2968⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,(R (R Z1393 u95 95) u123 123),Z2261,Z3392⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,Z1535,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3697⟩,⟨Z917,(R u98 Z1837 98),Z2745,Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3992,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1233 u87 87),(R u34 Z2125 34),Z3010⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,Z1427,(R u111 Z2303 111),Z3460⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2795,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1087 18),(R u55 Z1974 55),(R u55 Z2869 55)⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4016,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u18 Z1297 18),(R u111 Z2197 111),Z3195⟩,⟨⟨Z579,Z4082,Z579,Z579⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3578⟩,⟨⟨(R u80 Z818 80),Z4153,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u98 Z1740 98),(R Z2643 u119 119),Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3962,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1135,Z2054,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),(R Z4032 u87 87),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1344,Z2235,Z3321⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,Z1515,Z2379,Z3633⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2693,Z3875⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3978,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1202,Z2089,Z2989⟩,⟨⟨(R Z483 u2 2),Z4048,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1400,Z2269,Z3417⟩,⟨⟨Z664,Z4118,Z664,Z664⟩,Z1540,(R u111 (R u80 Z2465 80) 111),Z3718⟩,⟨Z952,Z1852,(R Z2751 u125 125),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3996,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1256,(R u34 Z2135 34),Z3017⟩,⟨⟨Z525,Z4066,Z525,Z525⟩,Z1432,Z2309,Z3465⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4136,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨(R u82 Z1007 82),(R u34 Z1923 34),Z2805,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3949 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),Z2013,Z2901⟩,⟨⟨(R Z378 u16 16),(R Z4020 u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1306 18),(R u111 Z2203 111),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u80 Z596 80),Z4086,(R u80 Z596 80),(R u80 Z596 80)⟩,(R (R Z1495 u95 95) u125 125),Z2362,Z3593⟩,⟨⟨(R u80 Z822 80),Z4157,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1751,Z2647,Z3849⟩⟩,⟨⟨⟨Z139,Z3966,Z139,Z139⟩,(R u55 Z1148 55),(R Z2059 u103 103),Z2958⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1367 u31 31) u59 59),Z2252,Z3327⟩,⟨⟨Z632,(R Z4106 u103 103),Z632,Z632⟩,Z1525,(R u127 (R u111 Z2418 111) 127),Z3641⟩,⟨(R u82 Z903 82),(R u34 Z1812 34),Z2700,Z3881⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3982 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1225,Z2106,Z2994⟩,⟨⟨Z498,(R Z4053 u103 103),Z498,Z498⟩,Z1412,Z2274,Z3437⟩,⟨⟨Z681,Z4124,Z681,Z681⟩,Z1546,(R u80 Z2474 80),Z3733⟩,⟨(R Z966 u87 87),Z1875,Z2781,Z3911⟩⟩,⟨⟨⟨Z304,Z4000,Z304,Z304⟩,Z1267,(R u98 Z2151 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z541,Z4070,Z541,Z541⟩,Z1438,(R u111 Z2317 111),Z3493⟩,⟨⟨(R u80 Z804 80),Z4140,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u98 (R u65 Z1692 65) 98),Z2594,Z3794⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R u63 (R u55 Z2815 55) 63),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3953,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),Z2020,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z402,(R Z4024 u87 87),Z402,Z402⟩,(R u82 Z1322 82),(R Z2220 u123 123),Z3222⟩,⟨⟨(R u80 Z604 80),Z4094,(R u80 Z604 80),(R u80 Z604 80)⟩,(R (R Z1499 u95 95) u125 125),Z2367,Z3613⟩,⟨⟨(R u80 Z826 80),Z4161,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1780,Z2678,Z3860⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3970,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1187,Z2065,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1381,Z2256,Z3339⟩,⟨⟨Z650,(R Z4110 u103 103),Z650,Z650⟩,Z1530,(R u111 (R Z2430 u103 103) 111),Z3652⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R Z2725 u61 61),Z3898⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3986,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1229 u87 87),Z2115,Z3001⟩,⟨⟨Z513,Z4057,Z513,Z513⟩,Z1423,(R (R Z2297 u47 47) u61 61),Z3451⟩,⟨⟨(R u80 Z700 80),Z4128,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1606,Z2525,Z3741⟩,⟨(R u18 Z982 18),(R Z1900 u103 103),Z2788,Z3916⟩⟩,⟨⟨⟨Z309,Z4008,Z309,Z309⟩,Z1277,(R u98 Z2161 98),Z3112⟩,⟨⟨Z548,Z4074,Z548,Z548⟩,Z1442,Z2331,Z3538⟩,⟨⟨(R u80 Z809 80),Z4145,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u34 (R Z1729 u2 2) 34),(R u55 Z2606 55),Z3801⟩,⟨Z1057,(R u98 Z1948 98),(R u63 (R u55 Z2823 55) 63),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u87 87),(R u55 Z1968 55),(R u55 Z2863 55)⟩,⟨⟨Z318,Z4013,Z318,Z318⟩,Z1288,(R (R Z2193 u47 47) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z559,(R Z4079 u103 103),Z559,Z559⟩,(R (R Z1469 u31 31) u61 61),Z2342,Z3560⟩,⟨⟨(R u80 Z815 80),Z4150,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u98 Z1736 98),Z2636,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,Z2031,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z415 1),(R Z4029 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1334 82),Z2230,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z619,Z4099,Z619,Z619⟩,Z1512,Z2376,Z3619⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4166,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R Z1795 u103 103),Z2690,Z3868⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3975,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1197,Z2080,Z2971⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,Z1394,Z2265,Z3395⟩,⟨⟨Z658,Z4115,Z658,Z658⟩,Z1536,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3703⟩,⟨Z934,(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3903⟩⟩,⟨⟨⟨Z244,(R Z3993 u103 103),Z244,Z244⟩,Z1235,(R u34 Z2126 34),Z3013⟩,⟨⟨Z521,Z4062,Z521,Z521⟩,Z1428,(R u111 Z2304 111),Z3462⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4133,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z2799,(R Z3922 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R u55 Z1977 55),Z2878⟩,⟨⟨Z363,(R Z4017 u87 87),Z363,Z363⟩,(R u18 Z1299 18),Z2198,Z3196⟩,⟨⟨(R Z587 u16 16),Z4083,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1478,Z2354,Z3579⟩,⟨⟨(R u80 Z819 80),Z4154,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u98 Z1742 98),(R Z2644 u123 123),Z3840⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3963 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u55 Z1136 55),Z2056,Z2946⟩,⟨⟨(R u1 Z423 1),(R Z4033 u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1363 u31 31) u59 59),Z2236,Z3323⟩,⟨⟨Z625,(R Z4103 u103 103),Z625,Z625⟩,Z1516,Z2381,Z3635⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1803 34),Z2696,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3979,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1222,Z2093,Z2990⟩,⟨⟨(R Z484 u2 2),Z4049,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1401,Z2270,Z3420⟩,⟨⟨Z666,Z4120,Z666,Z666⟩,Z1541,(R u111 Z2466 111),Z3719⟩,⟨Z953,Z1854,(R (R Z2752 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3997,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1260,(R u34 Z2137 34),Z3071⟩,⟨⟨Z529,(R Z4067 u103 103),Z529,Z529⟩,Z1433,Z2311,Z3467⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4137,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R u82 Z1009 82),(R u34 Z1924 34),(R u63 (R u55 Z2808 55) 63),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1103 82),Z2016,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u80 Z396 80),(R Z4021 u87 87),(R u80 Z396 80),(R u80 Z396 80)⟩,(R u18 Z1308 18),(R u111 Z2207 111),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u80 Z597 80),Z4089,(R u80 Z597 80),(R u80 Z597 80)⟩,(R (R Z1496 u95 95) u125 125),Z2363,Z3595⟩,⟨⟨(R u80 Z823 80),Z4158,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1752,Z2652,Z3854⟩⟩,⟨⟨⟨Z146,Z3967,Z146,Z146⟩,(R Z1150 u31 31),(R Z2061 u103 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4037,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1369,Z2253,Z3328⟩,⟨⟨Z633,(R Z4107 u103 103),Z633,Z633⟩,Z1527,(R u127 (R u111 Z2420 111) 127),Z3642⟩,⟨(R u82 Z906 82),(R u34 Z1814 34),(R u55 Z2701 55),Z3895⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3983,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1226,Z2109,Z2995⟩,⟨⟨(R Z507 u66 66),Z4054,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1413,Z2275,Z3439⟩,⟨⟨(R Z694 u16 16),Z4125,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1547,(R u80 Z2476 80),Z3735⟩,⟨Z970,Z1886,Z2782,Z3913⟩⟩,⟨⟨⟨Z305,Z4003,Z305,Z305⟩,Z1268,(R u98 Z2154 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z542,Z4071,Z542,Z542⟩,Z1439,(R Z2327 u125 125),Z3495⟩,⟨⟨(R u80 Z806 80),Z4141,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u98 (R u65 Z1694 65) 98),(R u55 Z2595 55),Z3795⟩,⟨Z1021,(R u98 Z1938 98),(R u63 (R u55 Z2817 55) 63),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3954,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1113 82),Z2021,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,(R Z4025 u87 87),Z406,Z406⟩,(R u82 Z1323 82),Z2223,Z3223⟩,⟨⟨(R u80 Z609 80),Z4095,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1500,Z2369,Z3614⟩,⟨⟨(R u80 Z827 80),Z4162,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1781,Z2679,Z3861⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,Z1190,Z2067,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4041,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1389 u95 95) u123 123),Z2257,Z3341⟩,⟨⟨Z651,(R Z4111 u103 103),Z651,Z651⟩,Z1532,Z2435,Z3661⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2732,Z3899⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3987,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1230 u87 87),Z2117,Z3003⟩,⟨⟨Z516,Z4058,Z516,Z516⟩,Z1424,(R (R Z2299 u47 47) u61 61),Z3452⟩,⟨⟨(R u80 Z701 80),Z4129,(R u80 Z701 80),(R u80 Z701 80)⟩,(R (R Z1628 u31 31) u64 64),Z2537,Z3745⟩,⟨(R u18 Z983 18),(R Z1901 u103 103),Z2789,Z3917⟩⟩,⟨⟨⟨Z310,Z4009,Z310,Z310⟩,Z1280,(R u98 Z2163 98),Z3113⟩,⟨⟨Z550,Z4075,Z550,Z550⟩,Z1444,Z2332,Z3542⟩,⟨⟨(R u80 Z810 80),Z4146,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u98 Z1730 98),(R u55 Z2613 55),Z3813⟩,⟨Z1058,(R u98 Z1949 98),(R u63 (R u55 Z2824 55) 63),Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
