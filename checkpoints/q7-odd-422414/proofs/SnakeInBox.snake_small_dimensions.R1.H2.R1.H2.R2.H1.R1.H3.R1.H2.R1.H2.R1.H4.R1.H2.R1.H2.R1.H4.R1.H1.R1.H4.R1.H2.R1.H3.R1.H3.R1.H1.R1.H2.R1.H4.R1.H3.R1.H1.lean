import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68723570860085) (lf 139104597410012) (lf 141838208024582)) (node (lf 1237015) (lf 1974477) (lf 3219847) (lf 1237015)) (node (lf 1288047087694561294) (lf 1558296054712647706) (lf 1966192) (lf 1288047087694561294)) (node (lf 15906349229) (lf 1062978719843958954) (lf 15906349229) (lf 15906349229))) (node (node (lf 92919001325703) (lf 630857) (lf 3522847) (lf 92919001325703)) (node (lf 118208171532423) (lf 133604958691475) (lf 102264782405656) (lf 118208171532423)) (node (lf 88521223381137) (lf 139103053766861) (lf 131957099724906) (lf 88521223381137)) (node (lf 133602945179827) (lf 925799) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7453250302387237781643) (lf 1646791) (lf 3522875) (lf 7453250302387237781643)) (node (lf 50031738724379) (lf 14832803989) (lf 102265185058846) (lf 50031738724379)) (node (lf 819750800968704134) (lf 16242262243) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1396146674501828646) (lf 134156727894194) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 11745222791) (lf 15772246155) (lf 3440993) (lf 11745222791)) (node (lf 120409073868947) (lf 118211594469526) (lf 119858981978166) (lf 120409073868947)) (node (lf 129205167038635) (lf 136905372803273) (lf 129205167038635) (lf 129205167038635)) (node (lf 136901614297269) (lf 1135043461982617780) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 9799024774) (lf 139100906021037) (lf 1139544861982818492) (lf 9799024774)) (node (lf 30238650327047) (lf 1974417) (lf 3506557) (lf 30238650327047)) (node (lf 10671579287) (lf 121510733439131) (lf 126458199326806) (lf 10671579287)) (node (lf 3154436111) (lf 13429734148749316948012) (lf 3154436111) (lf 3154436111))) (node (node (lf 2885804043) (lf 14228750536) (lf 3244331) (lf 2885804043)) (node (lf 7896026202252887867526) (lf 133605361344659) (lf 136349643374616) (lf 7896026202252887867526)) (node (lf 1417385) (lf 139103053652125) (lf 138554572243056) (lf 1417385)) (node (lf 133603213598867) (lf 843823) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 918828891648401546) (lf 1908937) (lf 3342667) (lf 918828891648401546)) (node (lf 87421711769747) (lf 1540279456911474758) (lf 126454441230366) (lf 87421711769747)) (node (lf 11879653543) (lf 128108608643271) (lf 11879653543) (lf 11879653543)) (node (lf 12416639155) (lf 68727597867123) (lf 12416639155) (lf 12416639155))) (node (node (lf 6493974569610265067656) (lf 1679563) (lf 3162467) (lf 6493974569610265067656)) (node (lf 8043618172539944263818) (lf 66526426882073) (lf 138550679928886) (lf 8043618172539944263818)) (node (lf 1053944578930204810) (lf 1117020816129196200) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 136901614182553) (lf 1693419987324829752) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 10134610055) (lf 851282596235411612) (lf 3449251) (lf 10134610055)) (node (lf 87421443301511) (lf 1728595) (lf 86871082516496) (lf 87421443301511)) (node (lf 2214846493) (lf 120960977551514) (lf 126458467762266) (lf 2214846493)) (node (lf 792729753094504590) (lf 139104127639757) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 10403029131) (lf 15503794375) (lf 3424567) (lf 10403029131)) (node (lf 7969714099905612644488) (lf 1089990970954113170) (lf 102265050841116) (lf 7969714099905612644488)) (node (lf 1368103) (lf 23623073824) (lf 1368103) (lf 1368103)) (node (lf 12685058227) (lf 16175145137) (lf 12685058227) (lf 12685058227))) (node (node (lf 87420906365067) (lf 15638012041) (lf 3539287) (lf 87420906365067)) (node (lf 120407060603027) (lf 119311441748167) (lf 138549069316126) (lf 120407060603027)) (node (lf 11879653513) (lf 127558852591782) (lf 11879653513) (lf 11879653513)) (node (lf 12282290327) (lf 139104664576213) (lf 12282290327) (lf 12282290327))) (node (node (lf 12013723795) (lf 1941709) (lf 3424627) (lf 12013723795)) (node (lf 103914386186381) (lf 136903762043081) (lf 126456320278586) (lf 103914386186381)) (node (lf 7315365933) (lf 130307900334283) (lf 7315365933) (lf 7315365933)) (node (lf 1414163272303001626) (lf 136905573990584) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 13355901063) (lf 1499311) (lf 3359007) (lf 13355901063)) (node (lf 118207768879239) (lf 133605092925651) (lf 128652524994576) (lf 118207768879239)) (node (lf 2214830097) (lf 6241869853) (lf 138553095848026) (lf 2214830097)) (node (lf 797232803100295312) (lf 139104396091565) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 13624270987) (lf 14430036103) (lf 3359035) (lf 13624270987)) (node (lf 7969822190145161560200) (lf 14295916693) (lf 131951865233436) (lf 7969822190145161560200)) (node (lf 127004935774343) (lf 194620672491619) (lf 127004935774343) (lf 127004935774343)) (node (lf 16443187381) (lf 1666395641519816754) (lf 16443187381) (lf 16443187381))) (node (node (lf 11745239183) (lf 15772262603) (lf 3490139) (lf 11745239183)) (node (lf 102815008776339) (lf 118761685926086) (lf 131953073193006) (lf 102815008776339)) (node (lf 15637749897) (lf 132506789404873) (lf 15637749897) (lf 15637749897)) (node (lf 66524279136297) (lf 139104664330421) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 14161436819) (lf 1663175) (lf 3375481) (lf 14161436819)) (node (lf 8117414157133615890572) (lf 136903761928345) (lf 1753174) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 129758144512202) (lf 12685025453) (lf 12685025453)) (node (lf 103916399648939) (lf 1711436585663037500) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1138823) (lf 68723570860077) (lf 139104597409980) (lf 1138823)) (node (lf 30238650343447) (lf 1679505) (lf 3375485) (lf 30238650343447)) (node (lf 1288046537603203086) (lf 1558296054712582170) (lf 1982578) (lf 1288046537603203086)) (node (lf 15906218125) (lf 129207784521898) (lf 15906218125) (lf 15906218125))) (node (node (lf 92919001391241) (lf 1679561) (lf 3178789) (lf 92919001391241)) (node (lf 118209782145159) (lf 133605361377491) (lf 1245208) (lf 118209782145159)) (node (lf 88521290514576) (lf 121510733389981) (lf 136355146301546) (lf 88521290514576)) (node (lf 133603213615283) (lf 925743) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 42333143965709) (lf 14564270279) (lf 3350935) (lf 42333143965709)) (node (lf 32437673615379) (lf 16443416725) (lf 1294366) (lf 32437673615379)) (node (lf 1035927981128999046) (lf 1892455) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1396146674501828630) (lf 134156727763122) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 6420178585566483398790) (lf 1053962173263995018) (lf 3490145) (lf 6420178585566483398790)) (node (lf 120409073868939) (lf 1777753) (lf 126456051843126) (lf 120409073868939)) (node (lf 129204361715851) (lf 136905372803241) (lf 129204361715851) (lf 129204361715851)) (node (lf 101717107875993) (lf 66528305946681) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 2617368583) (lf 139100906021021) (lf 3162371) (lf 2617368583)) (node (lf 47832447049751) (lf 16174915729) (lf 3383707) (lf 47832447049751)) (node (lf 10671546511) (lf 120960977617098) (lf 131955757547606) (lf 10671546511)) (node (lf 11879702699) (lf 139104396091627) (lf 11879702699) (lf 11879702699))) (node (node (lf 5033385995) (lf 1630279) (lf 3326251) (lf 5033385995)) (node (lf 7896026205551422750854) (lf 981902380739747986) (lf 138548666662936) (lf 7896026205551422750854)) (node (lf 1482921) (lf 995415378645057692) (lf 138555109113976) (lf 1482921)) (node (lf 837769598330101906) (lf 1974385) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 1171471) (lf 1646729) (lf 3359063) (lf 1171471)) (node (lf 87421711769739) (lf 1540279456911474710) (lf 128653464518686) (lf 87421711769739)) (node (lf 12416524455) (lf 127008828350631) (lf 12416524455) (lf 12416524455)) (node (lf 101717107957911) (lf 139104933028083) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1812127763) (lf 14832738507) (lf 3342701) (lf 1812127763)) (node (lf 8043618172539877081226) (lf 8120901657) (lf 1523770) (lf 8043618172539877081226)) (node (lf 4094009387) (lf 1117024664621220008) (lf 4094009387) (lf 4094009387)) (node (lf 833265998702641304) (lf 136905641238745) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 11208351879) (lf 1532087) (lf 3514795) (lf 11208351879)) (node (lf 100615985504407) (lf 63228026216531) (lf 102264245534736) (lf 100615985504407)) (node (lf 2214846489) (lf 120410617757850) (lf 128657491050586) (lf 2214846489)) (node (lf 97318524526737) (lf 139104127639725) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 13624254603) (lf 127008023060679) (lf 3506487) (lf 13624254603)) (node (lf 7969822190145161576596) (lf 14564368595) (lf 1277980) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 23623041056) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443154611) (lf 132506990739632) (lf 16443154611) (lf 16443154611))) (node (node (lf 9731956875) (lf 1663051) (lf 3359067) (lf 9731956875)) (node (lf 102814874558603) (lf 119311441748119) (lf 1425454) (lf 102814874558603)) (node (lf 15637815465) (lf 127008761233574) (lf 15637815465) (lf 15637815465)) (node (lf 828762948696850582) (lf 139104664576181) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 14161207443) (lf 1679501) (lf 3506547) (lf 14161207443)) (node (lf 8117288054694580748428) (lf 119311441666201) (lf 128655343566906) (lf 8117288054694580748428)) (node (lf 11879686315) (lf 130307900334251) (lf 11879686315) (lf 11879686315)) (node (lf 1414163272302936090) (lf 136904768684216) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 13356032135) (lf 1499295) (lf 3408159) (lf 13356032135)) (node (lf 118209782161559) (lf 118211795902611) (lf 138548129792016) (lf 118209782161559)) (node (lf 2214797329) (lf 8389369885) (lf 128658296356966) (lf 2214797329)) (node (lf 1080961228892078224) (lf 1080994218401956012) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 11476885643) (lf 15503777927) (lf 3391803) (lf 11476885643)) (node (lf 1269787) (lf 14832836821) (lf 136349911810076) (lf 1269787)) (node (lf 127005875364007) (lf 133606435250403) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443220149) (lf 1666395641519685682) (lf 16443220149) (lf 16443220149))) (node (node (lf 10671480971) (lf 129207314784459) (lf 3539291) (lf 10671480971)) (node (lf 120407194820755) (lf 118761685926038) (lf 102266795671606) (lf 120407194820755)) (node (lf 1400875) (lf 132506789404841) (lf 1400875) (lf 1400875)) (node (lf 66524279136281) (lf 1135043461982863540) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 7748434236364146507923) (lf 1630351) (lf 3424633) (lf 7748434236364146507923)) (node (lf 1302559) (lf 1117012018962530504) (lf 1785946) (lf 1302559)) (node (lf 11879686285) (lf 129758144512170) (lf 11879686285) (lf 11879686285)) (node (lf 12550824107) (lf 1711436585662906428) (lf 12550824107) (lf 12550824107))))) (node (node (node (node (lf 1204359) (lf 68723570860061) (lf 139104597278908) (lf 1204359)) (node (lf 47830836387863) (lf 1974473) (lf 3391869) (lf 47830836387863)) (node (lf 10805829783) (lf 1558295504352788506) (lf 2031736) (lf 10805829783)) (node (lf 8707709976289488486540) (lf 1941613) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 900812294115631238) (lf 1745097) (lf 3195173) (lf 900812294115631238)) (node (lf 6715326495144419672198) (lf 120410953375891) (lf 117657945423896) (lf 6715326495144419672198)) (node (lf 88521290481808) (lf 139103053766813) (lf 138554169589866) (lf 88521290481808)) (node (lf 133602810945683) (lf 876647) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 86321394720907) (lf 15638012103) (lf 3547567) (lf 86321394720907)) (node (lf 32437673615371) (lf 9003002018649834406036) (lf 117658348077086) (lf 32437673615371)) (node (lf 1035927981531652230) (lf 6913024071) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1396146674501730326) (lf 133605831098546) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 11879456909) (lf 6241755211) (lf 3514795) (lf 11879456909)) (node (lf 6862900449933387776138) (lf 8120901719) (lf 128655075131446) (lf 6862900449933387776138)) (node (lf 129205167022219) (lf 132506789159081) (lf 129205167022219) (lf 129205167022219)) (node (lf 136901614297241) (lf 1693419988130267224) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 4764917767) (lf 139100905971869) (lf 3187075) (lf 4764917767)) (node (lf 87421443301523) (lf 16174882961) (lf 83572547584016) (lf 87421443301523)) (node (lf 720663361889681550) (lf 990912328639266970) (lf 136353804124246) (lf 720663361889681550)) (node (lf 11745452199) (lf 132507057873101) (lf 11745452199) (lf 11745452199))) (node (node (lf 5033517067) (lf 1468229558448218118) (lf 3359031) (lf 5033517067)) (node (lf 1253401) (lf 1089988771796639890) (lf 86871887822876) (lf 1253401)) (node (lf 1482925) (lf 1135028616360984732) (lf 1482925) (lf 1482925)) (node (lf 1089973376620331187) (lf 16175177961) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 17043571204103) (lf 15638143177) (lf 3424599) (lf 17043571204103)) (node (lf 120407194837147) (lf 1540279456911376406) (lf 131951999451166) (lf 120407194837147)) (node (lf 15637749927) (lf 127558852821190) (lf 15637749927) (lf 15637749927)) (node (lf 12416639143) (lf 136905641320661) (lf 12416639143) (lf 12416639143))) (node (node (lf 14161191059) (lf 15906480331) (lf 3359091) (lf 14161191059)) (node (lf 85837127663781805736280076) (lf 136903762043093) (lf 117660227125306) (lf 85837127663781805736280076)) (node (lf 3020251149) (lf 1925227) (lf 3020251149) (lf 3020251149)) (node (lf 1116994424628740264) (lf 136905574121688) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 13355835527) (lf 1532079) (lf 3547567) (lf 13355835527)) (node (lf 118208171548823) (lf 63228026183699) (lf 1179664) (lf 118208171548823)) (node (lf 2214846481) (lf 1810525) (lf 131956025983066) (lf 2214846481)) (node (lf 132503030849709) (lf 130307900154029) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10403045515) (lf 118210990497927) (lf 3522871) (lf 10403045515)) (node (lf 7969822186296669536392) (lf 14832804051) (lf 119857237147676) (lf 7969822186296669536392)) (node (lf 127005338443943) (lf 193520221224992) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685090997) (lf 1990771) (lf 12685090997) (lf 12685090997))) (node (node (lf 9731956871) (lf 1486246156249423882) (lf 3391835) (lf 9731956871)) (node (lf 120407060603019) (lf 119311441649815) (lf 126455514972206) (lf 120407060603019)) (node (lf 12416524425) (lf 1908841) (lf 12416524425) (lf 12416524425)) (node (lf 1515577) (lf 139104933028053) (lf 1515577) (lf 1515577))) (node (node (lf 12013756563) (lf 15906611405) (lf 3539315) (lf 12013756563)) (node (lf 8117414157133615939732) (lf 136903762043033) (lf 131953878499386) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 130307900137643) (lf 12684992683) (lf 12684992683)) (node (lf 1414162721943142426) (lf 2072701) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 7305658333200028598407) (lf 1433759) (lf 3440927) (lf 7305658333200028598407)) (node (lf 118208171532435) (lf 133605361361107) (lf 86871619387416) (lf 118208171532435)) (node (lf 88521357631641) (lf 139103053766869) (lf 131956831289446) (lf 88521357631641)) (node (lf 1466419) (lf 1135039063399170220) (lf 1466419) (lf 1466419))) (node (node (lf 13624369291) (lf 127008023044231) (lf 3440955) (lf 13624369291)) (node (lf 32437673631771) (lf 16443449557) (lf 138548935098396) (lf 32437673631771)) (node (lf 127005338427527) (lf 15705358563) (lf 127005338427527) (lf 127005338427527)) (node (lf 9002857885867424759956) (lf 1666395090623021106) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 11745222795) (lf 15772377291) (lf 3375457) (lf 11745222795)) (node (lf 102815008776331) (lf 972895731106496662) (lf 1490998) (lf 102815008776331)) (node (lf 10994736874783114616842) (lf 136904835915977) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 11511308765289616048152) (lf 1117027414004367540) (lf 11511308765289616048152) (lf 11511308765289616048152))) (node (node (lf 86321931657363) (lf 13624729743) (lf 3449251) (lf 86321931657363)) (node (lf 1288047087694594070) (lf 977398781112287384) (lf 1884262) (lf 1288047087694594070)) (node (lf 15906250925) (lf 1062978719843958954) (lf 15906250925) (lf 15906250925)) (node (lf 12550824091) (lf 1711436585126035516) (lf 12550824091) (lf 12550824091))))) (node (node (node (node (lf 1204363) (lf 139100906021045) (lf 139104060407996) (lf 1204363)) (node (lf 47832447000599) (lf 1646737) (lf 3416479) (lf 47832447000599)) (node (lf 87421577519247) (lf 121510733439179) (lf 2064508) (lf 87421577519247)) (node (lf 1433647) (lf 68727060930667) (lf 1433647) (lf 1433647))) (node (node (lf 2885787659) (lf 1745101) (lf 3227941) (lf 2885787659)) (node (lf 7895918115861830975622) (lf 133605092909203) (lf 119856968712216) (lf 7895918115861830975622)) (node (lf 160532187676712) (lf 139103053717661) (lf 136355548954736) (lf 160532187676712)) (node (lf 133602945163411) (lf 876591) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 95118293082253) (lf 1777865) (lf 3342663) (lf 95118293082253)) (node (lf 50031738740763) (lf 1761367) (lf 119857371365406) (lf 50031738740763)) (node (lf 3825541159) (lf 6913024039) (lf 3825541159) (lf 3825541159)) (node (lf 1396146124410372118) (lf 2007157) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 11879587985) (lf 7315497035) (lf 3539297) (lf 11879587985)) (node (lf 8043618172539944263826) (lf 5973401625) (lf 131953610063926) (lf 8043618172539944263826)) (node (lf 837765199746654346) (lf 1080992019110232232) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 136901614280857) (lf 1693419988130136120) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 11208302727) (lf 139100905906333) (lf 3326211) (lf 11208302727)) (node (lf 118207768879251) (lf 131955087179920) (lf 85771570872336) (lf 118207768879251)) (node (lf 1318945) (lf 120960977617050) (lf 138552827412566) (lf 1318945)) (node (lf 11745452175) (lf 132507057873069) (lf 11745452175) (lf 11745452175))) (node (node (lf 9597722763) (lf 14430052551) (lf 3408183) (lf 9597722763)) (node (lf 6789122479188201341064) (lf 1089990970819895442) (lf 100066027552796) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 193520221224992) (lf 12081004712) (lf 12081004712)) (node (lf 12416622771) (lf 16175177905) (lf 12416622771) (lf 12416622771))) (node (node (lf 25840603766799) (lf 14564270217) (lf 3490135) (lf 25840603766799)) (node (lf 102814874558611) (lf 1540278906820018198) (lf 136350046027806) (lf 102814874558611)) (node (lf 12416589993) (lf 127558852821158) (lf 12416589993) (lf 12416589993)) (node (lf 12282388631) (lf 136905641320629) (lf 12282388631) (lf 12282388631))) (node (node (lf 10403111059) (lf 1810637) (lf 3391859) (lf 10403111059)) (node (lf 103914386186389) (lf 119311441764505) (lf 119859250413626) (lf 103914386186389)) (node (lf 7315234859) (lf 7315742763) (lf 7315234859) (lf 7315234859)) (node (lf 1414163272303001642) (lf 136905574121656) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 11208417415) (lf 1532063) (lf 3391773) (lf 11208417415)) (node (lf 100615582834823) (lf 120410953392339) (lf 119856431841296) (lf 100615582834823)) (node (lf 2214830105) (lf 8389369947) (lf 136354072559706) (lf 2214830105)) (node (lf 97318524493969) (lf 139104396091597) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11476787339) (lf 15503909063) (lf 3211577) (lf 11476787339)) (node (lf 7969822190145161576584) (lf 16443416787) (lf 128653330300956) (lf 7969822190145161576584)) (node (lf 127005875314855) (lf 1859683) (lf 127005875314855) (lf 127005875314855)) (node (lf 12416622741) (lf 1666395641519816786) (lf 12416622741) (lf 12416622741))) (node (node (lf 10671497359) (lf 14698520779) (lf 3440987) (lf 10671497359)) (node (lf 120409073885339) (lf 118211661586583) (lf 128654538260526) (lf 120409073885339)) (node (lf 15637881001) (lf 136905372803303) (lf 15637881001) (lf 15637881001)) (node (lf 66524279136309) (lf 139104933028021) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 14161240211) (lf 15906480269) (lf 3252619) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 136903762026649) (lf 138550948364346) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 129207851638955) (lf 15906218155) (lf 15906218155)) (node (lf 12685107379) (lf 1711436585663037532) (lf 12685107379) (lf 12685107379)))) (node (node (node (lf 84122371432583) (lf 102266796621982) (lf 3490079) (lf 84122371432583)) (node (lf 118209782145171) (lf 120410819158163) (lf 100065759117336) (lf 118209782145171)) (node (lf 88521357631633) (lf 121510733455517) (lf 138553901154406) (lf 88521357631633)) (node (lf 63225878470707) (lf 925803) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13624500363) (lf 1035945575462789254) (lf 3506491) (lf 13624500363)) (node (lf 50029859676187) (lf 16443482325) (lf 100066161770526) (lf 50029859676187)) (node (lf 127005875298439) (lf 16242229475) (lf 127005875298439) (lf 127005875298439)) (node (lf 1499191) (lf 134156727894226) (lf 1499191) (lf 1499191))) (node (node (lf 10671480967) (lf 14698504331) (lf 3408225) (lf 10671480967)) (node (lf 120407194820747) (lf 118761685827734) (lf 117659958689846) (lf 120407194820747)) (node (lf 129204361732267) (lf 136904835915945) (lf 129204361732267) (lf 129204361732267)) (node (lf 101717107974297) (lf 1135041812513849524) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 117108525703317) (lf 13557612686) (lf 3187075) (lf 117108525703317)) (node (lf 1288047087694594062) (lf 1558296054712647754) (lf 1917034) (lf 1288047087694594062)) (node (lf 12684992653) (lf 129758144315562) (lf 12684992653) (lf 12684992653)) (node (lf 1548349) (lf 139104127525053) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9fa296c2470451 0xe8c26a452f8482 0xea426c44d58a3a 0x106226ac4d50742) (w 0x31c07e44198916 0x14ce01b80628a63 0xd3229ac47d08f5 0xbcc11445378676)) (q (w 0x14ee23e84608a73 0x14f6199847b88f6 0x40429fc41908b9 0x11e624584788a83) (w 0x10b221cc48b0871 0x974185447988f2 0x1516134852c8a87 0x151e14182870451))) (q (q (w 0x14c2210c4150841 0xe8427a45498116 0xe8427e454b89e2 0xb7a2a7c5010a9b) (w 0xe9428e45518132 0x31c07f451d873e 0x15562a2827e8aa7 0x2227ac39f09e9)) (q (w 0x91c16f45578352 0x20c08045598482 0x6bc0d5455b8226 0x157e15985448abb) (w 0xf0a2b0c2f507e5 0xe2c1bc45638796 0x141c10584ea8acb 0x1214243845e8417)))) (q (q (q (w 0x78e0f180ae8acf 0x10c22b4c46508c5 0x14fc19844118822 0x114e24584528863) (w 0x104c21f456b88ba 0x10ee243843a8adb 0x15b422c456f8836 0x14e617785388adb)) (q (w 0x39e074800701cd 0x10ca074c48b0859 0x11f4226442d8826 0xb342b9c41d0ae3) (w 0x112e245844a8aeb 0x8a22bbc4110839 0x112c22e45798642 0x121624384848af7))) (q (q (w 0xfc220fc413083d 0x1204212457d85ea 0xcc2212c127086e 0x22209c41308c6) (w 0xcec1bd443780b6 0x15fe1e583ec8903 0x142628583570a11 0x132a2c0c25f0615)) (q (w 0xdf22c1c4cd073e 0x161612c815f072a 0xa6e177829b05b5 0xda61d9824906d1) (w 0x161e1d283a10a41 0x136629083a709b1 0x13641d1839f09ad 0xf41bf834089af))))) (q (q (q (q (w 0x5d40c0837e89b3 0x1626138839c8a43 0x162e1128227051d 0x10f4238c47d08e1) (w 0x11f61348262887b 0x7b2236c48b08d9 0x10ba245c129025a 0xcd2217c46f090e)) (q (w 0xbac1f3433588f6 0x133e1e484ce88f7 0x92237c48708dd 0x133c268424f849e) (w 0x10342058000899f 0x1036120823e8817 0xfa22c6c3c90775 0x9fa2c7c1c508f2))) (q (q (w 0xa14114440d881a 0x105620a84408b23 0x11ea220c3c907f5 0x10e4241447b83b6) (w 0xec01e83828b27 0x165e12e827e8b2b 0x166601b80390705 0x10022cdc38b06f5)) (q (w 0xc742bc459d8716 0x10022cfc30b0af3 0x7c22d0c4070376 0xadc15645a3833e) (w 0x169e15f84068b4b 0x10122d4c25d0625 0xe1c1fe45ab87aa 0x16b60ed8504870f)))) (q (q (q (w 0x9fa2d7c2a30625 0x81425945b1846e 0xb6c15d82288b67 0x16de13785b58ab2) (w 0x66a2dcc05f086d 0x157c16f419b825a 0x16ee11c82e08abf 0xf7a2dec2b50451)) (q (w 0xf7e1f683f30372 0xfb41f8815706cd 0x16fe15e840086cf 0x4342e0c03d04fd) (w 0xa8c16d45c380b6 0x154629c85508b8b 0xc3c2e3c2bf077d 0x55c1f845c9853a))) (q (q (w 0x90c16d45cb87da 0x15cc16545cd85c2 0x174629f832e8b9f 0x174e189826b061d) (w 0xcfa2eac08501f9 0x121c20d45d78696 0x92412083508bb3 0x177619d83be8bb7)) (q (w 0x10022efc56f03e5 0x15ec19945e18302 0x11522f1c2cd0af7 0x9c41be44558bb2) (w 0xdf612385450452 0x3fc2a2c53f0665 0x179605e80fc8bb3 0xc0a2f3c23705c1)))))) (q (q (q (q (q (w 0x5540124303862e 0x103c221844882ab 0xde22f4c00104aa 0x17b612c85eb8722) (w 0x70a216c42d089d 0x17c607e85ef8aee 0x1136226853b065d 0xb2c29dc5730201)) (q (w 0x17d62a280fc8be7 0xd3a2bac57501f9 0x17d22fbc13706b6 0xeb41f645f9810a) (w 0x113e232844e8bf7 0x17f60d5800702cd 0x10d22ffc2610011 0x4413f4435888a))) (q (q (w 0x18062dd8239088b 0x118c232848907f9 0x122610281f088c7 0x8a2301c08b01f9) (w 0x15c4165460584e2 0x52c1f9460788c2 0xd3a304c35f069e 0xd4a09bc35f026e)) (q (w 0xd5c1f6460b8476 0x183e1e584008c1b 0xc2a308c3c707f5 0x6cc1f0461384b6) (w 0x116230ac3bf078a 0x38c189445988ca 0x185e04581c288cb 0xb6230cc31d0801)))) (q (q (q (w 0x23c14d461b846e 0x620780008537 0x49a207c423024d 0x121c20b4127884e) (w 0x108e23f8468882f 0x10aa093c477024d 0x110c00044278886 0x10ae01d84d88003)) (q (w 0x1572221c0c10911 0xad42e341cb8396 0xf0415b83c488d3 0x11fe22a830488ef) (w 0xe6e20281810735 0xaaa243c3cd0c19 0x1e4155448980e6 0x67414883c289b3))) (q (q (w 0x18760bb839c8b8f 0xb2a30fc3790706 0x4c0044621810e 0xcdc1e383b68c47) (w 0x189e04282ca8c4b 0xc42314c345076d 0x99c2f4462b84ba 0xf541cd840084cf)) (q (w 0x18b61ea84008737 0xf7230fc25d0c3d 0x11c422b462f8376 0x18ce00a82e08c63) (w 0x18be200862f080d 0xd3a31ac26906f1 0xca411446378262 0xaec2df4329864e))))) (q (q (q (q (w 0xaba31cc62f0b7f 0x18ee16f82d900e6 0xeca31ec2330699 0x25416f463f8492) (w 0x190e19d86148c83 0xefa322c33b06f1 0xf02323c3d10532 0x34400443d387a6)) (q (w 0xe3412d83788c93 0x19362b3832e8c97 0x9141a7464f87f6 0x181c197424586a6) (w 0x194611e82de8c0f 0x22329c43101f9 0xab2047c099011e 0xeda32ac31100ee))) (q (q (w 0x90431d4657866e 0xe5c3174659844a 0x10fc18d84128cb7 0xc8c18f82288cbb) (w 0xe0c13a861c863f 0x10a40ae427586f2 0x118c1984127824e 0x502191c31b040a)) (q (w 0xe5c200401b8036 0xd3c00d834c8853 0x183415b83de8037 0x73400d446386ae) (w 0x7361a7860907e6 0x8a230ec38d06f1 0xd3232fc2f105da 0xd7431e466186ba)))) (q (q (q (w 0xbe417b82288c7b 0x198e15f83de85f3 0x14b2332c3570c1a 0x1994333c2bb04de) (w 0x8941b083de8cd3 0x195632a830a87bf 0xc3a335c3910451 0xd5c0e6466d81a2)) (q (w 0xf5c0f083ee8cdf 0x17ae12d85ea8ce3 0xe4c339c20f080d 0xecc0a783f28ceb) (w 0x66233bc38b06c6 0x83c097419982e6 0x19ee2bc860e8cf3 0x1d40e481fd0355))) (q (q (w 0x9bc11441c9835e 0x19fe0f283f08cfb 0x100a0e6c33b0399 0xe5c30746818732) (w 0xa742bc86838452 0xefc26c83c08d0b 0x1a1e11b834c89b3 0x1002344c2b30a85)) (q (w 0x95c32a468b8cce 0x1a3e12c82288d1b 0x17a422382210459 0x34015806b0002) (w 0xb2c16482ff0602 0x360bb81668003 0xae11283d506cd 0x8a2035c05304fd))))))) (q (q (q (q (q (q (w 0x14c0044221856e 0x842223c055045b 0xadc2a145e9836a 0xb9c3104691857e) (w 0xe6e1cd82288c43 0x17ea346c2270d19 0x8a2349c2290d22 0xc42316c5790c5a)) (q (w 0xa4c0004695863e 0x91c2df82fa8003 0xaec34446978716 0x187612c861c8d13) (w 0xcaa2b3c56707f5 0x22c0804699844a 0x1a7600981408d37 0xa6434fc3cd077d))) (q (q (w 0xaa407083128d43 0x164614085908d47 0x8a20e6c3570399 0x16fe1c582470b7e) (w 0xbee111822705f5 0x16f2352c1b10355 0x114c00045bd84d6 0x6197845d0896)) (q (w 0xf92353c2e50665 0x8ec13f43e58a7a 0x15a62b483328a7b 0x182a354c0810be9) (w 0xaa433646ab827e 0x1ab611d83508cdb 0xacc15746af827e 0xb7c039861a8d63)))) (q (q (q (w 0x5241a846b3846e 0x1dc03785e68d6b 0xdec13081668d6f 0x113c23946b986f2) (w 0x196e113865a8d77 0x1af61af81e907e5 0x4ba330c2310cc1 0x164426a46bf829a)) (q (w 0x1b0e14982ca8d83 0x432320c5390c81 0xa4c16446c58192 0xfc2363c22b0593) (w 0x199c1f646c987ae 0x30418046cb8802 0x1b3e03980088d9b 0x8e416f46d1802e))) (q (q (w 0x1b560b1837e8da7 0x139a36bc33b0705 0x8141fe46d98746 0x1b7615985548db7) (w 0x16ee2dd823905be 0x138a36fc39f09c9 0xe9c27244e38752 0xede1e483b68dc3)) (q (w 0x1b8e15e82b3077d 0x1b8a1dbc337076d 0x173c29846e58676 0x17413f45cf8526) (w 0x1ba615982aa8dcf 0x1012375c27106fd 0xed42eb46ed8362 0xfe61b783f88baf))))) (q (q (q (q (w 0xc2a2b3c3c90acd 0x1012377c31100ee 0x4d41a746f1841a 0x122615984888de7) (w 0xcbc2b5c56b05fd 0x1bde12682288deb 0x3cc07a817f0091 0x1be605f80fe8093)) (q (w 0xc3a37dc1190959 0xd418646fd8af2 0x1bfe12f827f0cce 0x642331c66307d9) (w 0x84409481790286 0xb6436882de8e03 0xd54098858e8e07 0xda22c7c34d06a6))) (q (q (w 0xc3a382c129032a 0xb7a383c2290576 0x1c400446b18d62 0xc4415a867c8e13) (w 0x6cc0d5467d8626 0xf12385c3c5077e 0x6cc1e2470d8546 0xf12387c2a3077e)) (q (w 0x1c3e151870f0356 0x5022e9c5d30e0d 0x1c1e1a68353029a 0x2ca388c0cb0219) (w 0x341bc47138572 0x9341a8400d8706 0xb6c2e685d28e2b 0x174e11b83528b9b)))) (q (q (q (w 0x1c5e13f82410cf9 0xeea38cc2370e0d 0x67c1dd471b887a 0x1c76137828e8777) (w 0x179a38fc19f0381 0x157e11b85b10abe 0x1c8615982d10aa9 0xd4a05ac1510169)) (q (w 0xb7a0a8c013002a 0x9f400642338466 0xab415a831084fb 0x1c054446588ca) (w 0xad415647238006 0x1c9e1ab834e8e4b 0x7ec1bd8393025d 0xfc42e5855d035e))) (q (q (w 0xc1c32f84d88e53 0x7ec0fb8383080a 0x1cae1e583bf0782 0x1bde2ae86f707dd) (w 0xefc03c87290e56 0x6aa394c3cb0782 0x9ac0d8838103f2 0x7e61c884010806)) (q (w 0x4bc1c982090805 0xfc42e5855d035e 0x9ac371872884d7 0xf041df807903f2) (w 0x7ec1be41f98796 0xf041df80790dee 0x9b41c141fb8dc6 0x9c431a426b86f6)))))) (q (q (q (q (q (w 0x22c16541fb83f6 0x130c08a849484db 0xe0618d832e86fb 0x133231ac38f06f5) (w 0x142627385090c06 0x70237bc3a30a01 0xe8c27385090aee 0x2411d83530262)) (q (w 0x14261a1819d04c2 0x145426680bf0971 0x2c408785090746 0x8ec1a986d1001e) (w 0x7ac07b82610012 0x85c10a81fd09a6 0x1a84234829d0572 0x18d40ea83670452))) (q (q (w 0x60c0c0838304d6 0x4bc2ae816106f6 0xfb42e583f1035e 0xf041df807903f6) (w 0x157410a84d481ef 0xd741e083bf00f2 0x15740b0863501ee 0x172c1f881af025e)) (q (w 0xefc03c81fb07da 0xad415740f78782 0xcd41f341af8612 0x36406e800883d7) (w 0x37611d801c81b3 0xd3a0fdc33b06a5 0xad415543358676 0xf762d383dc8973)))) (q (q (q (w 0x57c284c39306f5 0xf6e1ee83da8aef 0xf7618b83190979 0xeca25ec3190961) (w 0xc6c28c45a78716 0x1b0a1eec3dd096a 0x15e4195444d889a 0x1a8615f832904de)) (q (w 0xd32394c15f0c69 0x101a1b2c3650482 0xeca350c4030d42 0xf4072472b86ae) (w 0xf5c10384028e5b 0x1cbe1d284ca840f 0x172c398c3d50b21 0x1cd61eb83ec8e67))) (q (q (w 0x8a239bc3d70801 0xc5c2634739851a 0x93412185368e77 0x1cf61af834e849b) (w 0x10220e8c1d105bd 0xdaa39fc329041e 0xb9c25442498492 0xbac25244a985ca)) (q (w 0x1122286c4a90a1a 0x9a43754449884e 0x10141ec82288dd7 0x1d06096858904e2) (w 0x6ba244c2d30911 0xf4430c41af80ee 0x196617886588c33 0xf8623b83e10781))))) (q (q (q (q (w 0x392319c0110c65 0x1c5a072c003000a 0x5dc0b4474384ba 0x12ca0b4c375007e) (w 0x6ec1f74117822e 0xc130840c8377 0xe641ed868086eb 0x14f6030853c8d03)) (q (w 0x100a3a2c2610705 0x159c19743db87b6 0x70e0cf81c28acf 0x7d22f0c5e10809) (w 0xc2c05d82910e36 0xe9c28d471b8622 0x2f425a47478752 0x1d2e1ab801a8e93))) (q (q (w 0xfba3a6c4710839 0x31c3a4474f8796 0x22c04184a48e93 0x30406384ac894b) (w 0x1d4605f84b0895b 0x1284260808509d9 0x127c04284de8983 0xa8c2e6449f894a)) (q (w 0x137e04581c4894b 0xf4a2e6c70905b5 0x58428447538346 0x9de13b839c8a13) (w 0xeea3aac0990011 0x13c07f43bb8526 0x4f43054757818e 0x18ae06b862a8c17)))) (q (q (q (w 0x1bba3acc12b0355 0x31420546ef84ba 0xfbe1ab83ee818b 0xcec205c1350e79) (w 0x96612c837e8e7b 0xe361c6825b06fd 0xaaa3adc3cd0b21 0xe0a3aec3c508ee)) (q (w 0x19740f8475f82c6 0x194a32ec205017a 0x169a3b0c0c7062e 0x18fc2bc45a786b6) (w 0x1d961e584048ec7 0x168a38ec52f0e39 0x7023b3c467082a 0x312099c1d90266))) (q (q (w 0x108c19c40c38186 0x1cc436540c5881e 0xcec0fc41c18716 0xce6193859083f3) (w 0x1312211c3d10809 0xec38b44c5893e 0x34365c3830b32 0x5f41bf476984ba)) (q (w 0xa2c39c417d82e6 0x92e12580b08e73 0x174618b85d10ead 0x146e28e85870a35) (w 0x147629583170a2d 0x134a2c3c39f0a29 0xea426947578dc2 0x1db61d384d28ed7)))))))) (q (q (q (q (q (q (q (w 0x17be04585ef0c05 0xdfa1fdc31707f5 0x5e43954395872a 0xe7c280476f8302) (w 0x1dce3b684fe8ee3 0xd42012c2510049 0xe9c27f435f86be 0x113618b844c8eeb)) (q (w 0x12722d6c5ad0945 0x1dde163849f010e 0x134a0b0c1610c69 0x79c1f846358432) (w 0xe4412c477987ae 0x19ac347837884b3 0x13341c584ca8cd7 0x125a266c3a3074e))) (q (q (w 0x1342347c49b062e 0x10f41dd473b8e76 0xd5c1f9443d8b46 0x1df604086528ef7) (w 0x25c02a813f01b9 0x1407540dd803e 0xcec26b477f8006 0xaec058478189aa)) (q (w 0xaec16080b08f07 0x1e1603f80b28577 0xef23c3c07f01f1 0x6123c4c19f0526) (w 0x1e42ae4047808e 0x4ba0c2c3bf0782 0x82c25941e983d2 0x1e2e1d484fc8417)))) (q (q (q (w 0x12ca0eec42503b9 0xc6425944258222 0x1b1e17186c68f1b 0xd5c1f982f70b21) (w 0x34c00441e583ca 0x5ce0b9812e81a7 0xbde18c84310df1 0x123e0888115091d)) (q (w 0x123e24786fb0921 0xe1a37cc1110bc9 0x4542e843878906 0x1bee08984a28ba3) (w 0x5de36b81770c89 0x143a25dc31b0975 0x14aa255c4ab05ce 0x46c24e44bb8976))) (q (q (w 0x44c2464115822a 0x1ae2089c1150922 0x31c28c41158716 0x31c249448d89ee) (w 0x40407e804f092e 0x124e130806a8923 0x18ea124c2490d0d 0x125e11b861b056e)) (q (w 0xe0a24ec23705bd 0x8dc2aa416582ca 0x12f625e84ee8a1f 0x12d62f285310969) (w 0x13b625082e709d9 0x1dda0c1c18304ed 0x4b43404277837e 0x1976088865c8a57))))) (q (q (q (q (w 0x1ac217bc11105ed 0x13c2319c633002a 0x144a278c4f3074a 0x1262340c511074a) (w 0x171c3664499809e 0x1ac621c845303e2 0x1a1c2e9814d0491 0x1b36151830a8493)) (q (w 0x1dde10280bd03e1 0x142e29382e50a15 0x1252293c6fb0985 0x19341fd411b8236) (w 0x35434a43fb862e 0x12cc06780d28c9b 0x33e06c84c30222 0xc4414883150c0d))) (q (q (w 0x46c25140d38626 0x44621284c281b3 0x13ea08dc7450a35 0xc9418744258f1a) (w 0x2cc12780ae8c0f 0x1d161d284fe849f 0x13f23c6c74709a5 0x5d4295478f8e8a)) (q (w 0x154a3c8c1150b36 0xea431a455388fe 0x166c0ba81148f27 0xffe1ff8762822b) (w 0x12ca0d9c1b30dd9 0x159a376c5070636 0x1cbc2644763840a 0xf401a840c8e5f)))) (q (q (q (w 0x1d403b83c48f2b 0x12cc08c849480ef 0x1e5e12e867c8233 0x165c006823b067d) (w 0x18ca006c00304ba 0xa9c1e24633800a 0x38c2324799834e 0x1acc0044465800e)) (q (w 0x119612f84648d67 0x9d213bc2770989 0x9d623486150b7a 0x432262c6df09cd) (w 0x9c41bc44e780b6 0x161e2c385128c2b 0x13fa2d6c5ad09b9 0x4416f479b8ee2))) (q (q (w 0x31c180479d802a 0x115629884550f3f 0xefa0e5c0710395 0x134a3d0c3ed0692) (w 0x62c26947a3843a 0x8d611a85508317 0xb6c38580710789 0x7460e885da8aa3)) (q (w 0xcaa34cc2230d31 0x12b40f8432b84de 0x1e942e383008f4b 0x114c2338415095a) (w 0x13d427945c788ba 0xd7e09a835e89eb 0x11023d2c38b0d41 0x12fa220c1f10b26)))))) (q (q (q (q (q (w 0x4ba13bc49f04ee 0xb3a1e7c4d9079e 0x14c43a8449f8ae6 0x4431944bf81fa) (w 0x164e02280f289b3 0x882051c0a30da5 0x8861f983f106c2 0x29a1b0c0bd01fd)) (q (w 0x179a319c003000e 0xf5430642a5854a 0x1d461c7872a8da7 0x3e2032c06501f1) (w 0x60e1ce81830302 0x16fa3d3c4210201 0x1b0c27d47a98502 0x11f623e827e8f57))) (q (q (w 0xd4a3d6c3c90a0d 0x2f42f7413b8276 0x67c2f747af833e 0x1ece22782c88f63) (w 0x82e06380bf0415 0x10123dac2930609 0x1aec16747b7836a 0x1ee62b786028d77)) (q (w 0x1eee251808709b9 0x5be0b8816f03e5 0x19ca0b8c19f038d 0x19dc1a046738732) (w 0xd8e1b1857f0c12 0xe6439f83d50e71 0xeb439a812e8c13 0x154e06385528cef)))) (q (q (q (w 0x1012369c6d30b21 0x1ca43a247358af2 0x117435884d3067e 0xbdc19884eb009e) (w 0x12cc24a82090416 0x130c09784fd09f6 0xf540ff837d07ea 0xa0414285910c5a)) (q (w 0x19da105c6d30512 0x19e410543f58732 0xf541f6420b87ea 0xa143508591075a) (w 0x164419485aa87eb 0x82c1fa45ab850a 0x12fc277420b8e66 0xf5c0da83f087eb))) (q (q (w 0xfd625a83f4897f 0xf5c1fa85fb040d 0x81e19884670842 0x81c04085b704ed) (w 0xfc415a81e703c2 0x12fc2d58735080a 0x82c1eb84c30b22 0x786144837d050a)) (q (w 0xc5409783990801 0x10141f881b50b96 0x7860f083150e62 0x874103c78b09a5) (w 0x12d636981e10417 0x6f2174c2e90c4d 0x11240ae41bd841a 0x5ac016826504aa))))) (q (q (q (q (w 0x7d40f8879f060a 0x11d4239841508b2 0x134a0b5c0c7077a 0x9961d18255842a) (w 0x86010809703c5 0x3ca0f1c317065d 0x6240e2444980fa 0x6ee0da81ba8313)) (q (w 0x18aa25fc34907d9 0xf8c1dd45ab863e 0x10d4045826d0386 0x115c238857108b6) (w 0xaa4311426d8526 0xf8e33e83130bb6 0x18c1e182bf0a8d 0xc2400480db00ea))) (q (q (w 0xf0a22bc27f07c6 0x8a407282bf03fa 0x17c00985db063e 0x9fc1f1830908ae) (w 0xa143c043e384de 0xc01a87070cfa 0xdfa1f1c27f07c6 0x1b6c0f9838502b6)) (q (w 0x1cb418741f3840a 0xe8428844578616 0x12141fc81ee88e3 0xe641b443f98876) (w 0x15bc3bb43698252 0xb3421681c28b97 0x16fc25a45fb810e 0x189e24f80fc8c47)))) (q (q (q (w 0x1672315c2610ebd 0xa142c885790d22 0x19e612e86ca8cef 0x1a6a032c06700c9) (w 0x13e2358c08b093e 0xadc15746cb8f56 0x15060258540855f 0x1dec15e824705f9)) (q (w 0x21c16642fd87de 0xc3ca46d385ce 0x1ca6134827e8db7 0x13fa2e5c5cb0bc9) (w 0xc84346472d873e 0x8941ea87348d1b 0x1cfe172832e8e67 0x1d1611282970df9))) (q (q (w 0x196a37dc0ad0df5 0x88c11a465b8642 0x8d611285468447 0x18120f5c2e503d5) (w 0xe433e46058a5e 0x72c1e14039806a 0x12ac18b84a68397 0xb1c199833105ce)) (q (w 0x12ae1e687a0858f 0x13823afc1b3025d 0x3e2270c4a70106 0xc607580e70062) (w 0x39e15381a90789 0x3ae3b281810c1d 0xc4a018c03101e9 0x113207cc3110e4a))))))) (q (q (q (q (q (q (w 0x97c326418185ce 0xc142b681f48353 0xb3a2b6c293033e 0x141a307c1c7085a) (w 0x193618a83170b3a 0x1352392c21b06f9 0x64c1be4765843a 0x64c0cb812e8f2b)) (q (w 0x65e1d482548327 0x6de05b81b70161 0x13bc05f84ad0961 0x15cc17440bf8e92) (w 0x6e60dc87b685d3 0x1caa1efc3b507bd 0x89c2c844ad84e2 0xf0c0e483f08963))) (q (q (w 0x19f41e6829d0d12 0x72612e82850b22 0xb6a2b9c33b00ed 0x173233ec29905de) (w 0x173614c84770dc6 0xfc2193c3270845 0x1a242964185830a 0x14b610a84ea8847)) (q (w 0x14b2371c4670665 0x1b8c04184350386 0x16b426e850505d6 0xcca296c4a30df6) (w 0x156a371c6fb05d6 0x119c21084350312 0x20c29684d30dc6 0x16b426e85050946)))) (q (q (q (w 0xaa406d85a88313 0x18426940db8b72 0x540fd84fd0752 0xd432440138026) (w 0x14b600985a9002b 0x242adc05d0ed5 0x14b6009852d0552 0x156c00482a90b51)) (q (w 0x7cc283455b8026 0x1cfc1718505096a 0x121422e854f065e 0xd8420d84190876) (w 0x9742a183150222 0x2415480e109d6 0x12cc2ad80bb006a 0x130c009804b0a5a))) (q (q (w 0x16a20f9c34301b6 0x166400482a90ae6 0x4c0f984fd0676 0x13e415185a883e7) (w 0x814327452d83e6 0x4442bc83150a0e 0xf1c17182470a86 0x1bc27583c30b8a)) (q (w 0x2425980e100ea 0x4c2968035002a 0x7cc27c82a301b6 0x11ec3ad8504802b) (w 0x107429a83c70946 0x13ec27580c70206 0x153c261804b002a 0x27c1e184dd032e))))) (q (q (q (q (w 0x20404e808f0e12 0x4c00482a709fa 0xa9c13d82e0813f 0x17404f80130012) (w 0x1d2a009c4fd0ed6 0x27e393872b0292 0x1e7a012c1590049 0x1b9a06dc29304da)) (q (w 0x1d0c27d40e184c2 0x3f4298804b0176 0xeea081c08b0d36 0x93411441498792) (w 0x40c27541978dca 0x7ce18f85428207 0x392126c2190ee5 0x8943a1829d03e6))) (q (q (w 0x77c0bf812e81cb 0x2bc01080f30062 0x25c00f812100fe 0xb9c2fc40218efe) (w 0xc626184a30a4e 0x48403f87830041 0x31c0188097003e 0x8626184eb09f6)) (q (w 0xc404bc0dd0f15 0x93407284fb018e 0x130c02a84f90a8e 0x134c10984eb0436) (w 0x2f401840dd8432 0x13e404b84c30966 0x86426984eb0436 0x343ba40318426)))) (q (q (q (w 0x86c02a84f90042 0x84c06e821909a6 0x8600485470062 0xf94290852b0f59) (w 0x14141bf82e502ce 0x14041ab83ad0e4a 0x86426984f90746 0xcec28186af06aa)) (q (w 0x13f411d813f06a6 0x84c00480210f26 0xa4c39285528063 0xc4129825d09f6) (w 0x13ac27c833b0a06 0x864269804f0426 0xd4c10d84c3092a 0x1e4c27e823b027e))) (q (q (w 0x134c3ba80090042 0xacc05840218432 0x15617282c88063 0xc204bc04f0935) (w 0x178410840318572 0x98436a40dd880a 0x1cc03785a8827f 0x1e5c12381d080df)) (q (w 0x9742d88237006a 0x66e095819a82ff 0x566128815906d5 0x14606580510219) (w 0x1c2a0e8c0570abd 0x16ea0efc70705ae 0x174c38c869d002e 0x846394822883e7)))))) (q (q (q (q (q (w 0xf3416d81cb07e1 0x20c29841cb8532 0x14608f805084a3 0xb62108c2370421) (w 0xd242a8426d897e 0x1c4170447b85b2 0x126e1df83c30692 0xb6423d834901cd)) (q (w 0xbfa23dc49b07d6 0x6843ae42ff88b2 0x3f402680c28343 0xb941c0404d8202) (w 0x1ddc2b783608703 0xe24213846a86c3 0x9c021836f02ba 0x121407683fd02da))) (q (q (w 0x18413f4027882e 0x1ad2021c25d0472 0xa4c0b540ed82a6 0x57606084b282a7) (w 0xf0a0b6c3a30c69 0x140a11cc2bf056a 0x1c3428141fb83f6 0xe261e2850286df)) (q (w 0x140a1e2c63f0d41 0x55c05c44178ac6 0x1da20abc15906d6 0x120428141598c56) (w 0xa8e151850286d7 0x140a0d1c1a30a05 0xf0428141a5834a 0xefe1df85028783)))) (q (q (q (w 0x140a1e1c3c30a05 0x155c281433b8676 0xd061da8340884f 0x140a1e5c3cb0a05) (w 0xa6428143d187a2 0xa7614e85028533 0xab2150c2a10a05 0xed415842ad876a)) (q (w 0xaa615485028563 0x6b2153c2a70a05 0xf3428141ad876a 0x69e0d38502879b) (w 0x140a215c3b50855 0xed42d2446b8b5e 0xcfe1da833e8903 0x140a24dc5c90a05))) (q (q (w 0xed431744bf8c86 0x14b61da863a8a43 0x140a243c4870a05 0x14dc28145518c8e) (w 0x11a623485028a6f 0x140a23bc4770a05 0xed433245538c32 0x7360e685028aaf)) (q (w 0x19522adc6450a05 0x1a142814563876a 0x169635185028adf 0x19622d7c3b50c71) (w 0x1b9428145c5876a 0x17e633685028b93 0x140a30cc70f0a05 0xed433140f781ee))))) (q (q (q (q (w 0x6be1da81ae8c5f 0x14aa1f0c3e10a05 0xf4c281452b876a 0xf6e1da83da87a7) (w 0x140a31cc74f0a05 0x19ec281463b8e16 0x129625285028c87 0x140a322c7530a05)) (q (w 0x7e428146478eba 0x192636b850283f3 0x140a327c73d0a05 0x5dc28146558f02) (w 0x17762ee850282ef 0x140a24bc3b5092d 0x9d428146598f32 0x198e1da879084eb))) (q (q (w 0x136232dc3b50cb5 0xed400644d9876a 0x11961da8464801b 0x140a03bc0770a05) (w 0x171c28146658d9a 0x118e1da84628b8f 0x140a1e7c3cf0a05 0x1a0c281457f8afe)) (q (w 0xcd619a85028cdb 0x1a321f1c3e30a05 0xed4157467b876a 0x12ae2558502855f) (w 0x3e2341c69f0a05 0x3ac28140f9876a 0x7260e4850281d7 0x140a073c0e70a05)))) (q (q (q (w 0xed43344327864e 0x6860d08502876b 0x140a2b9c5730a05 0x542814197832e) (w 0x77e0ef8502802b 0x140a0e5c1cb0a05 0x19f428145cd8b9a 0x6160c285028cd3)) (q (w 0x140a072c0e50a05 0x4c281447b88f6 0x8e611c85028027 0xba62ea829305d1) (w 0x89c12d83210ac5 0xc2c15985628643 0x1d603a83c28a07 0x6aa0f6c1b503d9))) (q (q (w 0x6ce0d9840503ee 0x7de1cc85530b21 0x12d22a9c17906d1 0xfac25a45d58cce) (w 0x17840bc83b38766 0xfae1cc85d5080e 0x7dc1f585530a55 0x19f610e81108aa7)) (q (w 0x1adc2d187b909f1 0x130c37e84570176 0xadc269867d043a 0xffc11483a70bc2) (w 0x8240ff865b09fe 0xe642a9863f041e 0x7dc1f5852b02f2 0xfac295820909d6))))))))) (q (q (q (q (q (q (q (q (w 0x70a0fbc67703ee 0x4620e1c3bb085e 0x83c29543bb8512 0xf6a1ffc3bb07d7) (w 0x16421edc12d0412 0xffc1cc840307a2 0xffc10783ba87ff 0x10be144837c87ff)) (q (w 0x1e8a146c28d0c11 0xce41dd4553874e 0x154e2a984fe8673 0xa341be83390cea) (w 0x1022146c3ff0776 0xeee1cc83398e62 0x4a439581950e95 0x175410783ba87ff))) (q (q (w 0xc9c2c843bb87d6 0x952193c20f0776 0x1a2c25a43bb8e8e 0x134c0ca87050766) (w 0x65627e83990752 0x101a0aec15d09f5 0x1dbc1a087a50d32 0x1d9a1d9c39907fe)) (q (w 0x13ec25983310182 0x14ac0ff84eb062a 0x7dc19383b307b6 0x6fc1cc828d032a) (w 0x57421e84fa8183 0x17841e3849709f2 0x7fc27580c10b5e 0x6541d9852b07b6)))) (q (q (q (w 0xc9c0fb8399037e 0x3ae2ea80ea8183 0xcc410e83d10b8d 0x13fc212876d0b22) (w 0xc9c14681f709f6 0xda41e2817506d6 0x30407580c10732 0x100c15f832a8183)) (q (w 0x101c19381f701d7 0x3061cc80c102f2 0x824075c0eb080d 0xc9c0fb839909d6) (w 0x7fc07540c18182 0xe640fb83270182 0x2cc0aa82ba8183 0x90c38a40eb8582))) (q (q (w 0x45e08b84a282bb 0xdbc03b80710949 0x79c09740778c32 0x5e6209847282eb) (w 0xdf20cac5b30a0d 0x15ac19841f7845a 0x1cc223827e8413 0xa3632484d6845b)) (q (w 0xb4c05185330d82 0xaee2c8822d0432 0x14b426a817f09ad 0x164410c80630576) (w 0x5fe11682d30146 0x1db428982f7096d 0x16741ee83308577 0x49414780f30576))))) (q (q (q (q (w 0x204080841908ba 0x12c261822d0136 0xae414b8227044a 0x1b9c0bf82b5056e) (w 0x123a04dc02f006a 0xbc04d810f01e6 0xad415c822d006a 0x864031402f82fe)) (q (w 0x8b416980a3005e 0x31c23f402f84fe 0x26e2ff874680c7 0x26c35982610ee9) (w 0xbc16980a300e6 0x18e0318530805f 0x13aa017c02f0c69 0x9fa04dc4fb00c6))) (q (q (w 0xa7411440a384c6 0x165c39483410bb6 0x82092c01106a6 0x9fa0bfc02f00e6) (w 0x8b6001825f03ee 0xdf402285c101e5 0x444087800303ee 0xcc01e80f2851f)) (q (w 0xaac15c828e8067 0x26a079c22d0972 0x3cc148808104a6 0xbc0bf82130986) (w 0x1db4279422d80e6 0xaee3738772851f 0x9fc29986490f15 0x134c001806b0576)))) (q (q (q (w 0x5fc158822d0dce 0x135a035c073005e 0x97c373829d0b22 0x17ca116c17f00d6) (w 0x9fc291804b05ca 0x1204159867f0eda 0xa44040822d055a 0x1b9c261863301e6)) (q (w 0x5fc03584f904be 0x1952079c02f00e6 0xe401a828501f2 0x1b9c079859702b2) (w 0x5fc035825f0426 0x14ea017c073005e 0xa4438b82cf0096 0xc2427c825f0456))) (q (q (w 0x44412081a880d7 0x444313406b80d6 0x1ac18880bb01aa 0x13e412f822b0522) (w 0x134c3b6849880d7 0x130c040806a81e7 0x164a035c02f05ae 0x84c1fa41598242)) (q (w 0x5fe07e80bb02b2 0xec0d4c6490499 0x43c088803302b2 0xb3c228842102fe) (w 0x12e4115829109f2 0x89411f82b10572 0x127c248417f8556 0xa4410c84f909a6)))))) (q (q (q (q (q (w 0x5fc109837d0456 0x29c261808100d6 0xbc16b80730032 0x1cc01780190012) (w 0x442cb878e805f 0x1cc01780ab0032 0x29e0ca84ea80d7 0xb940bfc57b0595)) (q (w 0x1aa116c523032b 0x2ac00c8017024a 0x122035c02f00e6 0x1452024c227056a) (w 0xaaa156c06308e2 0xaee039806b0b16 0xafe19882e50a39 0x6420cac1950a09))) (q (q (w 0xfb40c283b106ee 0x85413f837d032a 0x4400c80170102 0x1ba415582b7040e) (w 0x5c0fd829109f2 0x6403582bb0562 0x656039802f0156 0xcc215dc2e50de9)) (q (w 0xc05142c18d1e 0x822051c0110032 0x4400c827f04a6 0x2ac0ca80a28413) (w 0x1ac1558227005e 0x7ec2a740a380e6 0xaac1138263002e 0x4400c827f0006)))) (q (q (q (w 0xbc05580a30512 0x1ae039806b0562 0x28e03582990a8d 0x16642c8805d0ca9) (w 0x26403982990012 0x17fc13f419580d6 0xb5c0398099032a 0xc5c104419580d6)) (q (w 0x5c0fd84d4859f 0x29414c82d70b22 0x1ac039802f032a 0x130c156854a85ef) (w 0x164412982f7042a 0x5c00881fb04fe 0x28c0ca80a50226 0x1cc14880810532))) (q (q (w 0x28e03582d7005e 0x82205fc0bf0ca5 0x141a0cac4c70e76 0x162c2ce84fb059e) (w 0xbc14880a50226 0x14b415a8073055e 0x1ac16982d70146 0x117432683308413)) (q (w 0xab602781010832 0x984198854104fd 0x134c15680090d1e 0xb0217bc2af042a) (w 0x124420c845d055a 0x38400442ad855e 0xab617b82ad09a6 0x183438383b70a2d))))) (q (q (q (q (w 0x106c1d4846f0a22 0x9fc269804b0202 0x2428c826101c2 0x162c1578291055a) (w 0x133c32b42ad8a5a 0x1324236860d0e0e 0x162c19883a908ba 0x1cec00480e109a6)) (q (w 0xabc2968291055a 0xab42ce858a855b 0x204104809906fa 0xad403982af005e) (w 0xb4c16b80a30a5a 0x1cc3aa420980d6 0x99427b42ad80d6 0x20403182cf0a52))) (q (q (w 0xa24148819509f6 0x4413f82530412 0x1cc01782ad014a 0x10020cac06b05ae) (w 0xae01585d306e2 0xac0c4c1890985 0x44144827f032a 0xabc01782ad014a)) (q (w 0x28c29682b500e6 0x82403582d305ae 0xab4293402b8da2 0xb5c10484930056) (w 0x404266402b80d6 0x123c19884670842 0x5040948589064a 0xc441bf85db062a)))) (q (q (q (w 0xdc01c833f09a6 0x97433c80e1006a 0x151c00485970096 0xa5c2cb80110b22) (w 0x1cc040802b0546 0xae03582d7005e 0xe636885d30a35 0x164401582a30682)) (q (w 0x135a051c06b052e 0xb5c2c880a30dce 0x28e015806b052e 0xd04051825f0071) (w 0x164403582a30056 0x26a01cc06b052e 0x1b9c10a825306fa 0x26e14483410e32))) (q (q (w 0x28e27880630d01 0x854373825306fa 0x1c0c144809b028a 0x12f403185868137) (w 0x1c640a240bf817e 0x2fa080c017042a 0xf40ac81010222 0x162c029827f04a6)) (q (w 0x1c0c00b80a50136 0x130c01782910102 0xae4015834100e6 0xb4c16b852d056a) (w 0x442017c03900d6 0x94c051810f0066 0xa44040878d0dce 0x14b415a82b90986))))))) (q (q (q (q (q (q (w 0x174c01c82d305ae 0xac1a0806b005e 0x98c2228008807b 0x14b41138073007a) (w 0x1ac01c82d305ae 0xbc2e983bb0056 0xbe015806b0682 0x1644015821509ad)) (q (w 0xf6017806b0532 0x94c2c3806309e9 0xa642c882910dce 0xe4040803d09ae) (w 0xa642c884c30056 0xf603582d7005e 0xa6401e854706f9 0x11f2017c06b005e))) (q (q (w 0xac16b80090022 0x1cc035802f0072 0xbe14480d88057 0x12e201cc21b0055) (w 0x874383403d860e 0x18e10e871880a7 0x20427c850d02fd 0x8842d6406b8522)) (q (w 0x18343c7409b83aa 0xbac2c7878e8147 0xd0404d80a30a0a 0x1ca42c882b70532) (w 0x16e404082d305ae 0x1374251802b00e6 0x15ec310409b8072 0x137404d84f905ce)))) (q (q (q (w 0x26e01c82910946 0x112c16582e70945 0xadc2ce82c708ba 0x20427c803d0556) (w 0x26c12e80730522 0x28c05080088147 0xac039809b04c2 0xac05086ce8137)) (q (w 0xd0410e86548147 0x28401c851b00c6 0x26c05182610056 0x1ca4092826280c7) (w 0x64015805f002e 0x1cc01c80a90e46 0x28e04d851b00c6 0x29611382570555))) (q (q (w 0x89415b836700d5 0x1b7415882ab03f6 0x17c00c80a304ba 0x26c03180a9002e) (w 0x18e01c802b00e6 0x18c04880730bfd 0xc6415d406b8056 0x1db428984b70a46)) (q (w 0xcf430684d68137 0x414019809b030a 0xae415b8217043a 0x122415882ab04c6) (w 0xe427c82530522 0x18c04a80a5007a 0xf603580730056 0x24401e825f0011))))) (q (q (q (q (w 0xf6015807300c6 0xac084810b0e2d 0x1ae01e871680c7 0x1ac008c011086d) (w 0x9fa035c02b00e6 0x1ac0158107007a 0x26c00c80088137 0xac039806b01be)) (q (w 0x1db4243822c80d7 0xa44040821d09ae 0xac427c84890056 0x1ac1558225047e) (w 0x26e00c82d700e6 0x4ac00d83ad0e81 0x11dc0b281ab0d4a 0xcec2ad800902c6))) (q (q (w 0x26c051c2250c92 0xac41558225047e 0x1cc16b80190972 0x1ae035803d0072) (w 0x1ac039801104fd 0x98a008c02b007a 0x4941a982b10676 0x9fc05086d100e6)) (q (w 0x1b3c02f80190e52 0xa243b240198056 0xac008809101b2 0xca00cc6cf0032) (w 0xa1c2a385bd0572 0xb5c13f80d9022e 0x4408780390e46 0xf6015801900b6)))) (q (q (q (w 0x87408c828909ad 0x43c13f82610066 0x28c2a9403380b6 0xae4019823f04f2) (w 0xac415584b9044a 0x25400c800300e6 0xe4008802b007a 0x4412f80628023)) (q (w 0xbbc2aa40118032 0x4424e401985aa 0xce32f802b8c36 0xa0429c40398502) (w 0x18e18a8652807b 0x1ae19d861d032d 0x1642039c6890b21 0xaa04dc311056a))) (q (q (w 0x1ea4015407380e6 0x296142831e8147 0x2a618a877d0b6d 0x16ea05fc13903f5) (w 0x1ac0e6406180c2 0x406142869480d7 0x1a0a082c6670055 0x90411441078542)) (q (w 0x13fc1c385068213 0x42e0f884390a02 0x49630f825d0c29 0x3f20a2c05f0b75) (w 0x193c26941598bbe 0x61619d83e082ff 0x65611481970465 0x19440a885c90a1d)))))) (q (q (q (q (q (w 0x9a42ad41518676 0xcec2a881950722 0xa9c2e684be839b 0xb6a0f8c33b000e) (w 0x65c0ca82098532 0xfc138855a832b 0x9ac0a881f10012 0x157a01fc33b032a)) (q (w 0x17f20f8c33b0b32 0x6940c681410252 0x196423d8389066a 0x7c400482a701ce) (w 0x6541358151007e 0x1b1201fc1cd0676 0x83c02340e7823e 0x47e18d8762808f))) (q (q (w 0x54400b823d03f5 0x564013841a802f 0x121430883c2804f 0x17942e5841b033a) (w 0x1cfa094c2050116 0x11e41f341518a7e 0x9f402941598c2e 0x27604e803e832b)) (q (w 0xde20e6c08b0be9 0x134a0f8c4d70caa 0x1644102c2190dee 0xa742c8420f853a) (w 0x89612f83130443 0x81a116c25f0e2d 0x8b401b805d051a 0x14ba103c25f044a)))) (q (q (q (w 0x896103803504be 0x86c003826f08ad 0x81c06a8213041e 0xdd40e785b48467) (w 0x8a42348239067a 0x115c11280350466 0x81c107800701aa 0xec0d4821b0426)) (q (w 0xa3a0d4c25f040e 0xacc37f41cf8432 0x81e11b802b0b22 0x141c27583230965) (w 0x354215848f070a 0xcfc103846501f2 0xa2412686790436 0x8140d4825f000e))) (q (q (w 0x442ac8578840f 0x1c07c83130622 0x83e10381a904be 0x15e4117824705b1) (w 0x164437b41af835e 0x97c0d7830b052e 0x83c26982070352 0xd2c3b48772835f)) (q (w 0x3740d881b503a6 0x158c15b80d5080a 0xc2c00886db04fe 0x6a410981af040e) (w 0x6a6107803504be 0xd40d4852f0af1 0x864103825f041e 0x168438084068353))))) (q (q (q (q (w 0x167c2bc82970c0a 0xec06a82150a5e 0xc12f85b10352 0x2a42c041af80ba) (w 0x46c3978591052e 0x44405d833f0cf2 0x17412f85b10076 0x64208dc0d501be)) (q (w 0x4b40a1839d075e 0xdfc11c81ab0256 0x1dc137833d065a 0x3540d7811b0cca) (w 0x85400380030076 0x6a402e825f0b62 0x1de02e825f0e2e 0x131208dc4a90ae9))) (q (q (w 0xfc40ea84f50f62 0x50e27c84810566 0x13d4262819f0215 0x1c0a18581062a) (w 0x38c06a80a70176 0x160433384aa8217 0x42c2c14143853a 0x180a085c0df0286)) (q (w 0x13140d7c08b093e 0x9bc18582910b06 0x8ac297810b0452 0x10340d484f90dce) (w 0x97c001805d00ee 0x35406f81110176 0xc2c28184628217 0x42c2c88143076a)))) (q (q (q (w 0x17403b840d0dce 0x782085c25f0006 0x190a0a1c56f0a06 0x50c1cd82710cf6) (w 0x14bc085859f0af2 0x37c03b825f00ba 0x46e13b811a8217 0xae401881550165)) (q (w 0x130c08d81438566 0x178a08dc12309f2 0x3ac0aac2770952 0x48c08d85810cce) (w 0x8ac29782890b22 0x2ec12f805d0dce 0x44400180070156 0x1dc27c810b01be))) (q (q (w 0x142a075c0d50352 0x46e27c85e30e5a 0x130c280808b0dbd 0x42c07584f90236) (w 0x1dc12f86e70456 0x35406f81110352 0x19c059815481d7 0x37415c81b50336)) (q (w 0xe742cf8579080a 0x1a441d7817d07da 0x9c430281910846 0xdfc32483490bae) (w 0x14bc08880eb0cf2 0x103427c86e70456 0x35401d825f00ba 0x1c06f80ab01c6)))))))) (q (q (q (q (q (q (q (w 0x1c5c03b81a90006 0xd8202ec25f00ba 0x132c25b819f01e6 0x1db429284e509e6) (w 0x1c00181f680cf 0x1d1a001c22d00b6 0xc44082833f0cf2 0x174269825f08d6)) (q (w 0x2ae02e878c80ef 0xf8c11586b10dc1 0x12c02e84d30156 0x6a427c8003045a) (w 0xa4403b800701f2 0x130c12f83130622 0xc4a001c22d00b6 0x1a6a04dc25f0136))) (q (q (w 0x26c26a40ab8862 0x3e400180370c92 0x1741168077000e 0x2a4261400384be) (w 0x4b42c48289091e 0xa8c18e82390356 0xdd419f86050cca 0x97c003867906fe)) (q (w 0x35401d80bb0352 0xc06f80e3006a 0xde02e84d30e8e 0xc06f80d50221) (w 0xc06f84c280ef 0x18142c881f08137 0xc01a825f00ba 0x149409484b68153)))) (q (q (q (w 0x13ca059c3a709ca 0x160418a80b3074e 0x134c054829d0b3e 0x14bc07180d500ba) (w 0x6a401a85b109f2 0x97c324809b00ee 0x2a601b80030076 0x167c14881af0ead)) (q (w 0x8ac29780bb00ba 0x13e404d807704fe 0xd412f80370b62 0x19a059c0030352) (w 0x17405984d70512 0x1dc06f80e301aa 0x19e0d480030152 0x6bc14880630a85))) (q (q (w 0x9fc11580bb0116 0x16c427c809b00ee 0xc01a825f00ce 0x19dc36c4035806e) (w 0x12bc26d832309d2 0x19c1bf8385006a 0xec06a80e300ee 0x6a402e84d30006)) (q (w 0x1bbc004400384be 0xa8c18740358006 0xee2ca810c806f 0x176101816f07f9) (w 0x149a031c5690865 0x1402033c0ad043a 0x134c1d180778512 0x19e05680d900ce))))) (q (q (q (q (w 0x26e28083a30f45 0x86c0ca40a986fa 0x199c07a40ad842e 0xd5c01281ed0162) (w 0x504127827b06a2 0x1ec0248590804b 0x96012812b035a 0xcec3c482930d75)) (q (w 0x18dc3074049866e 0xde40cf8293075a 0x1ee11580490c76 0xeb4057848b0d71) (w 0xd4c1a6800f06ae 0x1e2431887b4801f 0x13e405d84fb04a6 0x514086800d04fe))) (q (q (w 0x36275810f00be 0x32403e80250219 0xcec19b800d0012 0x43c2e1821d09ba) (w 0x1c9410b811906fa 0x9ec086400d86fa 0x43c1be81190192 0x242dc8710804b)) (q (w 0x43c006823b004a 0xea006c11906fa 0x2b4086402580b6 0x8ec01280090192) (w 0x3a01dc10f043a 0x87410b859100fe 0x34392803b00a6 0x3608c837d021e)))) (q (q (q (w 0x85c13f807b09d5 0xc02d826109f6 0x2427c80810022 0x24c046809509ba) (w 0x82c2a9800d0122 0x19c251837d0152 0x3e19d863a801b 0xee00682890135)) (q (w 0x1241c140538986 0x13ec02080cf09d6 0x11400182610116 0x8dc00484f902c6) (w 0x444006822b0476 0x54c27c40418076 0x26419b819f008b 0x7ec00e835309d6))) (q (q (w 0x13ec00f813d042a 0x10407085970012 0x128c029816d09ba 0xe8c269836d00ce) (w 0x111c00682890a02 0xf640de401d801a 0x4d4097875f0372 0x64c10680648083)) (q (w 0x1042a640498222 0x44433a852700fe 0xf441b984008083 0x14e0ce819f08ee) (w 0x174c282805509f1 0x113c1d084fd0816 0x7bc3a1843f09f6 0x9fc034822b01e2)))))) (q (q (q (q (q (w 0x5a40ff802308ee 0x1004202812f06e6 0x149c02c810f0de2 0x6340ad81110cea) (w 0x85410e84eb00a6 0x13e2029c21909ba 0x20404781d50386 0x4bc01180b10172)) (q (w 0xaf434883d909f6 0x1fc08783c707a2 0xefa011c1110a4e 0xdcc0d98079035a) (w 0x8c378840100a6 0x13ac10c84dd02c6 0x8740888675042a 0x8c02081908047))) (q (q (w 0x151c194807f0092 0x87428085270222 0x8e143828900b2 0x67c0ed80830be1) (w 0x13ec06384ea8083 0x26400f81b68093 0x15603f822880a7 0x6a02dc2ed0395)) (q (w 0xbd43bc405f8676 0x4cc06283b880cb 0x157c00c802a80f7 0x1d615380748033) (w 0x23618086310b19 0x512034c27300d1 0x2861be80938142 0x24c050801f0a4d)))) (q (q (q (w 0xe7c1bf84fe8143 0x53c0b9827104d2 0x8a40348053016e 0x1ce4280879d0446) (w 0x28404c80b100fe 0x43c1be81110a4e 0xbbc2a340538126 0x24c293837d00a6)) (q (w 0xea40e884fc80a7 0x25408c821d09a6 0x19c2514069822e 0x39c0044067812a) (w 0x14c02b806700a2 0x324224405180d2 0x19e06584e680af 0x134c1d4810509f9))) (q (q (w 0x50c114407f843a 0x43c32082db045e 0x24e29c809500a6 0x24c004827300ad) (w 0x36404a807f00ce 0x14c087806900a2 0x14e0c884d280a3 0x153a02bc14703b9)) (q (w 0xa0c14485390056 0x146028852706fa 0x137202cc05909a5 0x64c26940678432) (w 0xb7c39082e080d3 0x1cfc100805680ff 0x11742d1805d038e 0x106421d84850822))))) (q (q (q (q (w 0x180c2f7841b083a 0x71a02bc19f0116 0x1064074869b0016 0x1d340a4400b8116) (w 0xd7c269405d8a92 0x6bc1a2816a8127 0x13ec02482e8812b 0x28606385f48133)) (q (w 0xf2400086290591 0x11b422583170526 0x13da054c1e308ba 0x1152057c4ef089a) (w 0x13aa058c293062e 0x2ce27d80850b9e 0x1c7a05bc5710d95 0x2e61aa83e908f2))) (q (q (w 0x2a2062c08b02e1 0x22c2e740a985ca 0x28617280a08193 0x4ba065c1510a91) (w 0x13e2067c6730b42 0x356040808b007e 0x33c2d3814f0169 0x109404085210586)) (q (w 0x42e783150c9a 0x141404c84a305ca 0x28c27c869709d6 0x61a1836d0716) (w 0xb8c04cc0c70bb1 0xa2407940b58056 0x8dc09d80b5019f 0xb940678098816b)))) (q (q (q (w 0x13e410c876d0a46 0x41a081cf016a 0x4bc33385a08133 0x13741ad80c1075a) (w 0x2d61a0802b0d0e 0x1374064c2e50191 0x13ac05a84f90a0a 0x1762000c0990002)) (q (w 0x125204bc289012e 0x141c2e880998512 0x2d601582e30c6a 0x2a410c809709a5) (w 0x2d427c80c705ca 0x13ac282824d06da 0xf425140978002 0xf601584dd0082))) (q (q (w 0x13e426e805d0a0d 0x13ac0638505007a 0x1e92000c001012e 0xf4a01ec285022a) (w 0x1174353405d834a 0x141404bc5490832 0x5dc09740b589ba 0xcec00382610342)) (q (w 0x8c41ac8536800f 0x240d384770452 0x18740cb802b000e 0x1e19d85f70d56) (w 0x932042c0850945 0x179a003c001000e 0xb8c2c882990d52 0x427580c70056))))))) (q (q (q (q (q (q (w 0x13e405a84ea8003 0x2e2000c0070002 0x174c34382e30262 0x427d40078056) (w 0x407d842e8003 0x2d602585d88003 0xb9405cc02b09f1 0xb8c05a40cf85c6)) (q (w 0x13e405ac02b0032 0x137402084a30192 0x13ac02484fb02da 0x32600082048083) (w 0x141c1cf802309fd 0xe8c269837d062e 0x13e406484dd01b6 0x1414280804100a2))) (q (q (w 0x407d84fb09d6 0x92405084f88047 0x13ec011833b01aa 0x1374000850509d6) (w 0x4280872d0192 0x91402a81568083 0x1560cb833b066a 0xcec2bb805d025d)) (q (w 0xdac13a818280bb 0x4d402e818d046a 0x134c03e828300aa 0x149c1be83a3003a) (w 0x3ec088810f0676 0x10400085010046 0x600085010e5a 0xd4357835507c9)))) (q (q (q (w 0xc7c0538566803b 0x761e4801d062a 0x34c011c0bb0be9 0x10627c82e50116) (w 0x13e428382e50039 0x81403982850cee 0x2d200ec0010a0a 0xac17987970176)) (q (w 0x13740c4804100ab 0x97428280fb003a 0x15cc004401d8002 0x543b487170a7a) (w 0x974001801d0676 0x15cc007401d8002 0x10619d849b053a 0x158c008801f0061))) (q (q (w 0xa1c18f8543006a 0x144087800104ba 0x741be81110a4e 0xc7c01a401f81f6) (w 0x9743b482870a7a 0x4441be801f0676 0x7600e800101f6 0x344303829f0b21)) (q (w 0xa9404785ac803f 0x13742828003000e 0xb9405e85f4800f 0x2c06140318116) (w 0x67c197805708ba 0x12542a2804c8017 0x2c18a80f50242 0xb940ff8203081e))))) (q (q (q (q (w 0x75c0ec80d10116 0xc4259807d03b6 0xfe422f86a68017 0x16b2026c3c9033e) (w 0x56426e85050016 0x7c28383c9009a 0x13e417280310966 0x1db43058009000e)) (q (w 0xd0412684dd033e 0x141427580010006 0x3ec217801d09fe 0x1e00e84ff0ee2) (w 0x20401582e30045 0x2c33380368017 0x2e01582a30bce 0x7e18780bb0399))) (q (q (w 0x2a011c01d0499 0x12ca005c001000e 0x119c21086f9014a 0x88400f83150e7e) (w 0x2c27c82e50116 0x13ac003839f0a02 0x137400e84ff0a0a 0x1da000c0010046)) (q (w 0x13fc000837d073e 0xb72000c01d01f6 0xc14040829104f2 0x10fc20f845901fa) (w 0x31c2b681f509f2 0x16fc129859b02b6 0x67c19f85650c3a 0x198c12e84fb00ce)))) (q (q (q (w 0x419f878f0aca 0x42a7850709d6 0x97408084b2800f 0x13ac05d8049017a) (w 0x2e000878f0a9e 0xfdc044802904cd 0x3f407f81f50606 0x108420a84590906)) (q (w 0xc5c23a847308da 0xb40ec8126803f 0x114c38f81f50606 0x119c22e8435082a) (w 0x67c22082030402 0xee41a38331062e 0x67c0468295003e 0x13ac18b821909ba))) (q (q (w 0xea426983a50792 0x120c1fb401f89fa 0x1c6c0fa83150872 0xe1410c84dd033e) (w 0x9741c1837902b6 0xcfc005801f09f6 0x141400383c909d6 0x13f41d484d30f1e)) (q (w 0x15442c840078002 0x824114400b867a 0x1fc140822f0b7e 0x184269400b8016) (w 0x8e12d859e803f 0x194a014c6690b21 0x2ec069402d8116 0xbac2fa403181fa)))))) (q (q (q (q (q (w 0x2c040808f0946 0x1414024813f0026 0x13f41d484d30716 0x13e2005c0070002) (w 0x86426e800b012e 0x141427583a909a6 0x141c27d800109fa 0x20c01484a28017)) (q (w 0x13e2009c7610102 0x86426e80130196 0x13ac18b83a909a6 0x141400584fb09fa) (w 0x42a780070002 0x22005c0010f1e 0x394348840d00ea 0x543a1825d0006))) (q (q (w 0xa440d784dc8027 0x1bbc2a184f90042 0x16442a3871d0cca 0x165c05d822b0026) (w 0x3ec001825d0e86 0x2c0008007002a 0x153a003c0010f1e 0x3ec0008007085e)) (q (w 0x1e1ea82288003 0x17a2005c2f107bd 0xb141c983f101de 0xf543998745052e) (w 0x18f42bc82290c5a 0x8c32f40138bd6 0xf1c148826d05e2 0xcdc1a083b9077a)))) (q (q (q (w 0x17ac32f8012802b 0x8609c812e8027 0x842011c53f0061 0x8a014c02b05da) (w 0x8e12e86a705ca 0xc61ac836500bd 0xe2201bc2fb032d 0x3a026c0110e12)) (q (w 0x1e9a008c01100e2 0xccc063846709c2 0x118c2a140578bb2 0x17625883b50846) (w 0x44202fc4350189 0x1b41254061864a 0x91c14385a90226 0x1bc087831f01a2))) (q (q (w 0xc619d803080cf 0xcec020864b0451 0x1c618a80aa80db 0x134a014c5c50051) (w 0x4f4269407582be 0x1f60c3853280ef 0x87a03fc18702cd 0x63c2694089830e)) (q (w 0x25e2c284d2811b 0x19ba00dc1870035 0x61c38340a1830e 0x2ae0c3874a814b) (w 0x134a01ec1870079 0x61c0cc40b58816 0x3162bb84d28187 0x134a064c62b09a5))))) (q (q (q (q (w 0x61c04f40cb8de6 0x34e0c381f2813f 0x134a06ac18703bd 0x182c26940438086) (w 0x1ae0c3806a81b7 0x2b206ec79509a5 0x61c01840ad830e 0x37e29e84d28063)) (q (w 0xfc2070c05109f1 0xcea003c35d000e 0x2e2071c3370f12 0x130a05cc2e305ce) (w 0x3963d180018002 0xa2400640e78f16 0x3a608184c2801b 0x1d0c188804b00e1))) (q (q (w 0x180c05d807184ba 0x3be2f6862281d7 0x1a4a02dc05b0b21 0x974211837907be) (w 0xb6a078c33f01de 0x10c14b800900de 0x23c00f40438006 0x1d8200fc29b0012)) (q (w 0x130c27d84a30106 0x2c1148043003e 0x3bc283865f01de 0x39c2a7828109d6) (w 0x252005c33f0192 0x147c28c848d0526 0x13ea00fc19f09a2 0x130c04580438162)))) (q (q (q (w 0x13e4078801f00df 0x3bc1b682810016 0x13ac073854f067e 0x2e3c587a30f16) (w 0x13e426180490059 0xc5c073854f00b6 0x39c2a781c90f46 0x188c0e4850709f6)) (q (w 0x39c2a7800b0502 0x1e8c1be400b8f16 0x153a016c289003f 0x3a2005c00b001a) (w 0xd408284f90f46 0x16e005825d01be 0x1bba047c7a30985 0x74261406780ce))) (q (q (w 0x1bdc04ac7a30016 0x10d4236807a8163 0x804101846708ba 0x13ec1e483fb03c6) (w 0xdb405180730a0e 0x11ca039c19f0686 0x19dc27d87890ad2 0x33c275803d066e)) (q (w 0x334080407b8016 0x47c27d84b304ba 0x13e403d85070152 0x2541b680cf00e6) (w 0x130c28284eb0162 0x2c4006800b003a 0xfc04e80d4801b 0x29200bc33b002e)))))))))) (w 0x20404882cd0456 0xe7 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644522142),(1,1794187),(3,76473745618639723924390072),(5,129208052826167),(6,1117021912687337527),(7,71032915243979706371031154),(8,71032915135891116089598066),(9,626472924181683600182006702266),(10,7505118026275152148489828236681266),(11,581901641863149195329455145007),(12,127008022667406),(13,8560329705972183662639),(14,1117021915707818015),(15,9664053281),(16,1040430481513177223),(17,71032472121247134612971542),(18,8670987616130876752011),(19,26217079568659766978847567880934142224057002803217),(20,9187519000082476286067),(21,15503917271),(22,16173613089),(23,16174481441),(24,72846451641938078321229871),(25,136904701567180),(26,129207382007942),(27,9150643533480527052914),(28,136905372786903),(29,1302561),(30,9335137998015013797935),(31,1058472920454709362),(32,71032915284526946693070962),(33,539779640303431739576246591510),(34,4340720413430643299674063815163935),(35,76473265746556739791331473),(36,119859249930267),(38,1017896538175750258),(40,1761313),(41,792727004046802990),(42,71032915284528043988877343),(43,539796868861424813096120344590),(44,9731956782),(45,86446867058551206147637280),(46,76171514199767063679688819),(47,130870463116266168224366623),(48,1139532216457740321),(49,20871577632),(50,1139547609352282265),(51,8670956089833839288353),(52,98967925956654),(53,9187564045425672339503),(54,596758131850837812301245366386),(55,539789614310504557925670248480),(56,71032472269865923859709983),(57,56829182616027506851043782725544370223),(58,129204227498030),(59,127004801294382),(62,6309498121124226056239),(63,837764100167647279),(66,83568722436119),(68,102266796490799),(70,11476787246),(71,376862),(73,1121523314097201198),(74,1117021912686845998),(75,1058470171004739630),(76,1974288),(77,1966239),(79,75264524664630714949877807),(80,9187564043226314375215),(82,8523413684433464639535),(83,138550948626493),(85,75264524642109965081051183),(86,581901642268855946319240413231),(87,5111707018196643132216373019934742),(88,1117024664755322935),(89,539798076422185381663951020057),(90,1121523315976249390),(91,15533140412437671641110),(92,15502876697),(95,8671010155020405497970),(96,139104395567159),(97,797231153564221487),(98,1139539913509019694),(100,129207784005678),(101,1044962122310950958),(105,8523413693779313754159),(108,10201727009),(109,127008760717358),(110,797232252403957793),(111,127007150104622),(112,704545),(113,916146661986501892092209881143),(114,16644522030),(117,86446867058496780321947679),(118,127006882013353),(123,9187577556224219463794),(131,1121520566324584562),(132,14228750535),(136,10604478497),(140,10470162465),(146,1135039063265132763),(155,1121523315976364201),(174,127008157278374),(176,1085496717980688557),(178,1058470170803527819),(181,2332739577330310856679650824142879),(186,1121498023584923801),(188,24898142240),(191,9187537021624724111406),(192,37783175023969511900651542),(194,76171477279255116050219122),(196,1116992773750456435),(197,11879669806),(209,102816485367922),(221,136904768463029),(224,1139547611097555176),(228,1121528814138777714),(240,1139547611097399454),(241,1585335794418778144),(242,1121528813870047385),(244,1121498024121827481),(245,4464634533977860276256),(252,9335174026812368273522),(253,1058472919313989746),(258,1966263),(290,127008761258150),(296,86441553675610017862246425),(298,1531950),(300,139103993176234),(337,120410953375858),(340,120410684416114),(351,106394770402113077316870176),(380,136903761952921),(382,9187564043225508806808),(383,1932094823784398922),(399,121510733349021),(400,9335110967620351402099),(412,9335174030111239012540),(413,129208120270962),(416,15705333875),(433,9335174030110903435433),(446,10604380193),(448,12987070844371237863453),(454,1085496717511073962),(458,1058458625931321514),(474,9298280541963484373107),(480,134155586650226),(485,139104933027954),(486,136905641074802),(487,616562451916671906465533198450),(489,1139534962686836850),(503,1121530463808970936),(511,75264524664630714949877933),(522,3547451),(523,1139547609016713330),(524,3383583),(528,3547423),(529,129207314882764),(531,842271545871089778),(532,1139544862318362829),(534,2810167),(535,16174530593),(545,11585118278274758623261),(549,3383639),(551,3514711),(561,76171514199764863649734771),(567,3416435),(571,124259109585010),(589,1017933926604423282),(598,1121528813870227632),(600,1974477),(605,1135043456009175133),(607,76171477279255118197964914),(608,7896044219949998620695),(620,981902925864427635),(623,11437373169657520111647),(625,126456051449903),(630,963872585039945786),(644,1139539913509134509),(659,10604445729),(662,8043753311868605218931),(666,3449209),(667,1058473471284658290),(668,119311441690777),(679,1966310),(683,76171514199764863985320051),(686,837771247731761298),(688,1121523864993988761),(689,8117553798412569755763),(694,284753715308100463677694885914),(696,3449175),(697,1058472916428152946),(702,1121530462063755417),(703,1139547610493419634),(708,138554573168812),(712,1974484),(715,129207314727054),(722,986399381619105906),(725,1058466322378612893),(726,136351656902713),(745,127008761372838),(750,1099007517198532722),(758,139103993348301),(759,26296202859679909463449626),(760,16926990841650492131721238),(761,26599578134303431016497166),(764,990912325082046578),(765,284752808613717738307371589657),(768,118211594502279),(771,1139531116342124698),(774,1121530463808970968),(775,26297162157928486757777430),(777,1058466873409683661),(779,11437373169657520209951),(782,132506923581645),(785,1139547611097555148),(786,1666466567536140370),(791,9298280537015010918515),(794,1499182),(796,1139547610493157490),(802,1139534963089514610),(803,8338910223695174844530),(805,1085496717980950733),(814,562982392370028573),(815,136903762043084),(816,136904701657289),(819,1810649),(821,1139539913509339336),(822,76473745654662473360932978),(824,1139547610493149365),(826,1139539913106366621),(827,139104396075227),(835,127558852821207),(845,10551929453568162258958),(854,127558852329607),(862,1121523315305160857),(863,128105185640615),(865,12618090910408166268950),(867,12618550336945597931607),(868,1139547609419415733),(873,1540278906014588953),(885,15772262570),(886,16912711773),(888,1139544860908757149),(891,1966127),(892,1288061931101593622),(905,65289853522526062886723734),(910,1080985420160958606),(911,11437499272096421175334),(915,1121528813870399654),(922,1139544860841803964),(923,1139547610761887925),(925,1135026963468754974),(936,9187564045425672847533),(940,837769598262911122),(944,4612095878431219376150),(951,1121528813870096557),(954,1916975),(956,1139547609419391129),(957,1121528813870317752),(962,65289853400915678606860438),(963,66498779238544706291048588),(965,1884207),(967,1917158),(973,1966314),(975,12765561280206010277919),(977,1302574),(983,284752505349182113926925770781),(985,15827824379233628250182),(989,100065759387671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x25419d803d0ded 0x61201ec00b001a 0xaa400d812b0356 0x10403684bf06b2) (w 0x7426187a30676 0x6c03c87588083 0xf1c1aa85dd0782 0xb9419d81eb07d2)) (q (w 0x12cc08e87848037 0x164423b819d0886 0x6c0ea85ad00e6 0x118420a844b0a6a) (w 0xc5c0f1846708ba 0x13ac28384fb05ca 0x5c01b84f90676 0x10400e84c30f46))) (q (q (w 0x6fc005800d0162 0x71200bc505007a 0x1574389401b885a 0x3e19d8477001e) (w 0x142b980ad0219 0x9619d810f004a 0x44012800f005d 0x43c19d859108ee)) (q (w 0xdc00e84c30f46 0x34058801700a2 0x1bc2006c1bf0016 0x13e43d784b3064a) (w 0xf5c275800b0026 0x194251400f801a 0x17bc2f884f90106 0x67c006800f0092)))) (q (q (q (w 0x2cc251400f89d6 0xcc17c842309f2 0x75436482e30bda 0x2d4062812f001e) (w 0x16a007c00b001a 0x181a008c4750842 0x1ebc2f784b30176 0xef400a829109f2)) (q (w 0x67c005800d0022 0xaa009c33709d6 0x13e404184a305ea 0x4c02485ef0be2) (w 0x13ac0cf800d0016 0xc8421183f08027 0x441dc8015078e 0x13ac0cf800b001a))) (q (q (w 0xd242964011866e 0xbd42be856107aa 0x117405c8332802b 0x5425182510832) (w 0x4427d804509f6 0x3c19b801303aa 0xdb427584c3033e 0x6fc006800b0112)) (q (w 0x4617c8778801f 0xfca009c2310451 0x100a003c2f9000e 0xf5c10680110722) (w 0x24c36386bc8023 0x3e04d800e802b 0x3400783570381 0xec044400f8016))))) (q (q (q (q (w 0x444008812e802f 0x1e8c05a80c50a4e 0x740df8016803b 0x76007800b001a) (w 0x184003867503d1 0x9600880510642 0x4bc1c98075008d 0x38c239844f002a)) (q (w 0x44034802509f6 0x13ac1be85270222 0x384005800d0f46 0x38c27d4011801e) (w 0x4200ac00b09d6 0x3c0df801d002e 0x3402e8125001f 0xdfa008c00b001e))) (q (q (w 0x5e001825d00fe 0xd42cb83490c5d 0x108c1bf80df011a 0x3c008839d04ba) (w 0xe7400b800b001a 0x155c1854011801e 0x174008401d88c6 0x46005800d001e)) (q (w 0x37c01a808d0e39 0x4412d837f0506 0x5c00785890016 0x3b200bc00f0b12) (w 0x30c309856305a2 0xa2c1da801d0316 0x96c00b838d095a 0x2c0068011044e)))) (q (q (q (w 0x1bc2834011801e 0x763d1801789f2 0x962b680c70985 0x5ac239873b05fd) (w 0x56c1bd833701c6 0xdb427d8293004a 0x94c27587a3033e 0x13e40058011001e)) (q (w 0xa4c0b584c2804b 0x13ac0cf87a309f6 0x13e40128379066e 0x2c006836d0066) (w 0x96007839d0022 0x5c014808d0dd5 0x94275800d0016 0x15a00bc00f0022))) (q (q (w 0xa417182f50096 0x3400581bf0056 0x7c3d180168053 0x5e37b80250506) (w 0xbe43bd86bd02e9 0x128c3dd8180803f 0x13e400f850709f6 0x3c0df80390962)) (q (w 0x2c00680170022 0x12c400f802e8023 0x3400580170022 0x197406884b28023) (w 0x141c047819f00e2 0x37c004800f09d6 0x13e4001800b04ba 0x2c12e83950066)))))) (q (q (q (q (q (w 0x5e0088075001a 0x5c3d180290985 0x3c275801d09d6 0x5e200bc6f7002e) (w 0x141c27d8015062e 0xe3c01c83ff09f2 0x340df801700ba 0x56008800f0016)) (q (w 0x37c08880670011 0xc00a86f70f46 0x3c006805d04ba 0x4c402f40178016) (w 0x1643cf805308b6 0xa4c1be80dd0986 0x141c27d87a3062e 0x54070800f09d6))) (q (q (w 0x5e0088075002e 0xed406c87870231 0x1dbc2c8828902f6 0x3400b86f70ea2) (w 0x43c008800f0016 0x25c114400f802a 0x13401f8107079e 0x5fc06d80c90012)) (q (w 0x1bdc19d8661024a 0x2c007800d03f2 0xf340844011837e 0xd5c07b85370c3a) (w 0x34007833b0022 0x1e6c005c1bf0016 0x13fc1d380e4801b 0x197c17e400f8016)))) (q (q (q (w 0xe5c1b1814b000e 0xd5c1a7809f0156 0x1c7c0ea83ee800f 0xd3c097813107ae) (w 0xd5c0608341016a 0x56005878e8023 0x1284043801b0da5 0x10cc3d984a6802f)) (q (w 0x13e400b80110bf6 0x199c39b83970cbe 0x90c0ea81e70e6a 0x6ec30683ef05c6) (w 0x4c4115812f07ae 0xd3c003834d0196 0x30400581bf0682 0x1e006800f06ae))) (q (q (w 0x57415986670cd9 0x137c0ce8131082e 0x18e40ea857f0c2e 0x18c01c84f906ae) (w 0x15fc17187a30986 0x3400a8357000e 0x460058775001e 0x10a2003c0070029)) (q (w 0x1e8c29340178cce 0x15fc00b801f0eea 0x541ab80070796 0x2c060800f0022) (w 0x9e41864007801a 0x12cc068860f0522 0x4c4004822b076a 0x36c1a6865d0006))))) (q (q (q (q (w 0xd040cf806f0e4e 0x130c045850706ae 0x1ab2008c03909f2 0xc7c2fc401780ee) (w 0x6e0018009050a 0x12cc37c80bd004d 0x13ec00d80a70dda 0x125404580110ec2)) (q (w 0x1c27585070986 0x13e414483ab0016 0x3c1ab80170072 0x1e3d18015001a) (w 0x1dd4003802d0019 0x18d4003c4dd0016 0x1c10d80008017 0x36044800a8003))) (q (q (w 0x1e2c005400f840a 0x5625886228023 0x4bc1cc876f0671 0x199c00a8341026e) (w 0x5e1ab81e10ce2 0x4400b805d0ee9 0x4006800f0016 0x130427680ae8037)) (q (w 0x214021401d89f2 0x13e40f2801d0a0e 0x3c00880170072 0x3600d8001001a) (w 0x2c006806b0ee9 0x130c00780010022 0x4217800e8003 0x141a000c0070436)))) (q (q (q (w 0x2003c5050702 0x109c000400b8346 0x3e06b8000801b 0x2008c2130001) (w 0x85c000401784aa 0x760fe80008037 0x200fc5a50001 0x59400040258c8a)) (q (w 0xa62d58000804f 0x2016c5090001 0x1e2c00b400182c2 0xce3ba8016805f) (w 0x5401ac6f7002d 0xa0c03e40158066 0x14e402a84d904b2 0x130c00b81890032))) (q (q (w 0xbc0158033002a 0xde17285048033 0x17cc01dc04f0131 0x19dc27d8293006e) (w 0x540198017006a 0x130c00c84f90116 0x14e40c4401589ba 0xd401580390502)) (q (w 0x18943064019805e 0xa4c36182e30142 0x22c00b805d09f6 0x10742b8841b08de) (w 0x1c259402b8d36 0x106422e82850052 0x1e27c802b0d36 0x2dc20c845d057d))))))) (q (q (q (q (w 0x13e434d841d0116 0x6427c802b000e 0xec0178015006a 0xcc2003c035002e) (w 0x34a00ac0230976 0x662e98687029a 0x137426180070065 0x98401340078022)) (q (w 0xd421780068047 0x8405240078036 0xb43358231048a 0x5c19d83d308ee) (w 0x2fa010c0070022 0xb4006812f0476 0xcec01080250046 0xcec0924021800e))) (q (q (w 0x9e1518600804b 0x4a014c0070391 0x5c00680a508ee 0x1afa006c0070022) (w 0x191c29b81fb0016 0x1600680050476 0x52004c0270011 0x2e007841908ba)) (q (w 0x3624d801d08ed 0x3e00380210049 0x5c32580310451 0x3c003833b001a) (w 0x3e2a7800d8022 0xc00440138052 0xe003825d003e 0x22c038800b01d5)))) (q (q (w 0x130c00184f90cee 0x5c2718013001e 0x12001c011001a 0x400c861d0046) (w 0xc00380170676 0x6008802f006a 0x41be82890069 0x1b0066)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h48 h55 h59 h61 h95 h96 h97 h103 h104
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u112 := (R u48 Z2435 48)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1507,(R (R Z3224 u125 125) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z512,(R u104 (R u103 Z2040 103) 104),Z3868,Z512⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2299 u47 47) u61 61),(R (R Z4075 u32 32) u96 96),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1120 82),(R Z2751 u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z175,(R u34 Z1719 34),Z3467,Z175⟩,⟨Z556,Z2100,Z3924,Z556⟩,⟨Z814,Z2363,Z4158,Z814⟩,⟨Z1265,(R u63 (R u55 Z2811 55) 63),Z1265,Z1265⟩⟩,⟨⟨Z244,(R u104 (R u98 Z1826 98) 104),Z3596,Z244⟩,⟨Z628,(R u98 Z2161 98),Z3965,Z628⟩,⟨(R Z964 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2960 u123 123) u125 125),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u103 Z345 103),(R u103 Z1894 103),Z3760,(R u103 Z345 103)⟩,⟨Z663,(R (R Z2222 u111 111) u123 123),Z4040,Z663⟩,⟨Z1058,Z2690,Z1058,Z1058⟩,⟨Z1424,(R Z3017 u114 114),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1535,(R Z3229 u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z529,(R u104 (R u103 Z2047 103) 104),Z3878,Z529⟩,⟨(R u95 Z762 95),Z2309,Z4118,(R u95 Z762 95)⟩,⟨(R u55 Z1148 55),(R Z2776 u50 50),(R u55 Z1148 55),(R u55 Z1148 55)⟩⟩,⟨⟨(R u1 Z206 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3521,(R u1 Z206 1)⟩,⟨Z562,Z2109,Z3938,Z562⟩,⟨(R u82 Z906 82),Z2375,Z4164,(R u82 Z906 82)⟩,⟨Z1280,(R u63 (R u55 Z2824 55) 63),Z1280,Z1280⟩⟩,⟨⟨(R Z296 u66 66),(R u104 (R u98 Z1837 98) 104),Z3670,(R Z296 u66 66)⟩,⟨Z645,(R (R Z2191 u47 47) u59 59),Z3975,Z645⟩,⟨(R u82 Z997 82),Z2623,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u95 Z1368 95),Z2966,(R u95 Z1368 95),(R u95 Z1368 95)⟩⟩,⟨⟨Z400,(R u104 (R u98 Z1932 98) 104),Z3765,Z400⟩,⟨Z668,Z2233,Z4049,Z668⟩,⟨(R Z1074 u81 81),(R Z2697 u114 114),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1440,(R (R Z3096 u59 59) u64 64),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1547 u96 96),Z3333,(R u65 Z125 65)⟩,⟨Z543,Z2064,Z3897,Z543⟩,⟨(R u48 Z781 48),(R (R Z2326 u111 111) u125 125),Z4127,(R u48 Z781 48)⟩,⟨(R Z1178 u119 119),Z2787,(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u103 Z1778 103),Z3575,(R u65 Z225 65)⟩,⟨Z613,(R Z2116 u97 97),Z3945,Z613⟩,⟨Z917,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z917,Z917⟩,⟨(R u82 Z1319 82),(R u104 Z2904 104),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z328,(R u98 Z1841 98),Z3724,Z328⟩,⟨Z651,Z2198,Z3980,Z651⟩,⟨(R u82 Z1008 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u95 Z1384 95),Z2997,(R u95 Z1384 95),(R u95 Z1384 95)⟩⟩,⟨⟨(R u65 Z446 65),(R u104 (R u98 Z1943 98) 104),Z3837,(R u65 Z446 65)⟩,⟨Z705,Z2257,Z4059,Z705⟩,⟨(R u18 Z1094 18),Z2732,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 (R u95 Z1597 95) 127),Z3460,(R u65 Z129 65)⟩,⟨Z547,Z2093,Z3913,Z547⟩,⟨(R u48 Z792 48),(R u48 Z2333 48),Z4132,(R u48 Z792 48)⟩,⟨(R Z1229 u96 96),Z2794,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u103 Z1790 103),Z3589,(R u65 Z233 65)⟩,⟨Z617,(R u98 Z2152 98),Z3957,Z617⟩,⟨Z953,(R (R (R Z2511 u17 17) u33 33) u50 50),Z953,Z953⟩,⟨(R u82 Z1329 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u103 Z336 103),(R u103 Z1881 103),Z3739,(R u103 Z336 103)⟩,⟨Z656,(R (R Z2217 u111 111) u123 123),Z4030,Z656⟩,⟨(R u82 Z1012 82),Z2679,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1403,Z3010,Z1403,Z1403⟩⟩,⟨⟨(R u65 Z452 65),(R u104 (R u103 Z1985 103) 104),Z3858,(R u65 Z452 65)⟩,⟨Z723,Z2269,(R (R Z4068 u32 32) u96 96),Z723⟩,⟨(R u82 Z1113 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1478,(R (R Z3199 u61 61) u64 64),Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1509,(R (R Z3225 u125 125) u128 128),(R u65 Z24 65)⟩,⟨Z518,(R u104 (R u103 Z2041 103) 104),Z3873,Z518⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2300 u47 47) u61 61),(R (R Z4076 u32 32) u96 96),(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1121 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z184,(R u98 Z1735 98),Z3488,Z184⟩,⟨Z558,Z2102,(R (R Z3925 u32 32) u96 96),Z558⟩,⟨(R (R Z827 u96 96) u112 112),Z2364,Z4160,(R (R Z827 u96 96) u112 112)⟩,⟨Z1268,(R u63 (R u55 Z2815 55) 63),Z1268,Z1268⟩⟩,⟨⟨Z262,(R u98 Z1827 98),Z3613,Z262⟩,⟨Z630,(R u98 Z2163 98),(R (R Z3966 u32 32) u96 96),Z630⟩,⟨(R Z967 u81 81),Z2594,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2961 u123 123) u125 125),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z347,(R Z1903 u97 97),Z3762,Z347⟩,⟨Z664,Z2223,Z4044,Z664⟩,⟨Z1065,Z2691,Z1065,Z1065⟩,⟨Z1428,Z3087,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1536,Z3317,(R u1 Z100 1)⟩,⟨Z531,(R u104 Z2053 104),Z3881,Z531⟩,⟨(R u95 Z767 95),(R (R Z2323 u111 111) u125 125),Z4120,(R u95 Z767 95)⟩,⟨(R u95 Z1157 95),Z2781,(R u95 Z1157 95),(R u95 Z1157 95)⟩⟩,⟨⟨(R u1 Z212 1),Z1746,Z3525,(R u1 Z212 1)⟩,⟨Z564,(R Z2112 u97 97),Z3939,Z564⟩,⟨(R u82 Z907 82),(R Z2377 u112 112),Z4167,(R u82 Z907 82)⟩,⟨(R Z1282 u81 81),Z2859,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z300,(R u104 (R u98 Z1838 98) 104),Z3716,Z300⟩,⟨Z646,(R (R Z2193 u47 47) u59 59),Z3976,Z646⟩,⟨(R u82 Z998 82),Z2636,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1370,Z2992,Z1370,Z1370⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1936 98),Z3817,(R u1 Z417 1)⟩,⟨Z670,(R u48 Z2242 48),(R (R Z4050 u32 32) u96 96),Z670⟩,⟨(R u18 Z1081 18),(R Z2699 u114 114),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1441 u96 96),Z3111,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u95 Z1592 95) 127),Z3337,(R u65 Z126 65)⟩,⟨Z544,Z2076,Z3902,Z544⟩,⟨(R u48 Z784 48),(R (R Z2328 u111 111) u125 125),Z4128,(R u48 Z784 48)⟩,⟨Z1211,Z2788,Z1211,Z1211⟩⟩,⟨⟨(R u65 Z227 65),Z1780,Z3578,(R u65 Z227 65)⟩,⟨Z614,(R u98 Z2145 98),(R (R Z3946 u32 32) u96 96),Z614⟩,⟨Z922,(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z922,Z922⟩,⟨(R u82 Z1323 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u103 Z330 103),Z1852,Z3733,(R u103 Z330 103)⟩,⟨Z652,Z2200,(R (R Z4019 u32 32) u96 96),Z652⟩,⟨(R u82 Z1009 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1391 u123 123),Z2998,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u104 (R u98 Z1944 98) 104),Z3840,(R u65 Z447 65)⟩,⟨Z719,Z2258,Z4060,Z719⟩,⟨(R u82 Z1103 82),Z2733,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3122 u123 123) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u95 Z1598 95) 127),Z3462,(R u65 Z130 65)⟩,⟨Z548,Z2094,Z3917,Z548⟩,⟨(R u48 Z795 48),(R u48 Z2345 48),Z4153,(R u48 Z795 48)⟩,⟨(R Z1234 u96 96),(R Z2802 u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u103 Z1791 103),Z3591,(R u65 Z237 65)⟩,⟨Z618,(R u98 Z2154 98),Z3959,Z618⟩,⟨Z961,Z2525,Z961,Z961⟩,⟨(R u82 Z1332 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u103 Z341 103),Z1886,Z3741,(R u103 Z341 103)⟩,⟨Z657,(R (R Z2219 u111 111) u123 123),Z4034,Z657⟩,⟨Z1023,Z2680,Z1023,Z1023⟩,⟨Z1404,(R Z3013 u114 114),Z1404,Z1404⟩⟩,⟨⟨Z455,(R u104 (R u103 Z1991 103) 104),Z3860,Z455⟩,⟨Z724,(R Z2270 u112 112),(R (R Z4069 u32 32) u96 96),Z724⟩,⟨(R u82 Z1114 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u95 Z1484 95),(R (R Z3200 u61 61) u64 64),(R u95 Z1484 95),(R u95 Z1484 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1510,(R (R Z3226 u125 125) u128 128),(R u65 Z25 65)⟩,⟨Z519,(R u104 (R u103 Z2043 103) 104),Z3874,Z519⟩,⟨(R u95 Z756 95),(R (R Z2302 u47 47) u61 61),(R (R Z4077 u32 32) u96 96),(R u95 Z756 95)⟩,⟨Z1126,Z2753,Z1126,Z1126⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1736 98),Z3489,(R Z190 u66 66)⟩,⟨Z559,Z2103,Z3929,Z559⟩,⟨(R (R Z828 u96 96) u112 112),Z2365,Z4161,(R (R Z828 u96 96) u112 112)⟩,⟨Z1271,(R u63 (R u55 Z2817 55) 63),Z1271,Z1271⟩⟩,⟨⟨Z275,(R u98 Z1828 98),Z3620,Z275⟩,⟨Z632,Z2166,Z3970,Z632⟩,⟨(R Z969 u81 81),(R u55 Z2606 55),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2964 u123 123) u125 125),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u104 Z395 104),(R u34 Z1910 34),Z3763,(R u104 Z395 104)⟩,⟨Z665,(R u48 Z2229 48),Z4045,Z665⟩,⟨Z1069,Z2692,Z1069,Z1069⟩,⟨Z1430,(R (R Z3092 u59 59) u64 64),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1545,Z3318,(R u1 Z103 1)⟩,⟨Z539,(R u104 Z2056 104),Z3895,Z539⟩,⟨(R Z772 u111 111),(R Z2324 u111 111),Z4122,(R Z772 u111 111)⟩,⟨(R u95 Z1166 95),Z2782,(R u95 Z1166 95),(R u95 Z1166 95)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1769 u33 33) u39 39),Z3572,(R u1 Z213 1)⟩,⟨Z565,(R Z2114 u97 97),Z3940,Z565⟩,⟨(R u82 Z910 82),(R Z2381 u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1283 u81 81),(R u104 Z2897 104),(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨Z305,(R u98 Z1839 98),Z3719,Z305⟩,⟨Z648,(R (R Z2195 u47 47) u59 59),Z3977,Z648⟩,⟨(R u82 Z1000 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u95 Z1372 95),Z2994,(R u95 Z1372 95),(R u95 Z1372 95)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1937 98),Z3833,(R u65 Z441 65)⟩,⟨Z695,Z2252,Z4054,Z695⟩,⟨(R u18 Z1082 18),Z2700,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z1442 u96 96),(R (R Z3118 u123 123) u128 128),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u95 Z1594 95) 127),Z3339,(R u65 Z127 65)⟩,⟨Z545,Z2083,(R (R Z3903 u32 32) u96 96),Z545⟩,⟨(R u48 Z786 48),Z2329,Z4129,(R u48 Z786 48)⟩,⟨Z1212,Z2789,Z1212,Z1212⟩⟩,⟨⟨(R u65 Z231 65),Z1781,Z3579,(R u65 Z231 65)⟩,⟨Z615,(R u98 Z2148 98),Z3951,Z615⟩,⟨Z950,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z950,Z950⟩,⟨(R u82 Z1325 82),Z2912,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1875 u33 33) u39 39),Z3735,(R u103 Z333 103)⟩,⟨Z653,Z2205,Z4028,Z653⟩,⟨(R u82 Z1010 82),Z2647,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1394,Z3003,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1948 98),Z3841,(R u65 Z449 65)⟩,⟨Z720,Z2259,Z4061,Z720⟩,⟨(R u82 Z1107 82),Z2736,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3177,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z139,(R u127 (R u95 Z1599 95) 127),Z3463,Z139⟩,⟨Z551,Z2096,Z3919,Z551⟩,⟨Z804,Z2361,Z4154,Z804⟩,⟨Z1235,(R Z2805 u114 114),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z238 65),Z1792,Z3593,(R u65 Z238 65)⟩,⟨Z621,(R u98 Z2157 98),Z3960,Z621⟩,⟨Z962,(R (R (R Z2537 u81 81) u97 97) u114 114),Z962,Z962⟩,⟨Z1337,(R (R Z2938 u59 59) u61 61),Z1337,Z1337⟩⟩,⟨⟨(R u103 Z342 103),(R u103 Z1892 103),Z3758,(R u103 Z342 103)⟩,⟨Z658,(R Z2220 u123 123),(R (R Z4035 u32 32) u96 96),Z658⟩,⟨(R Z1046 u17 17),Z2681,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1420 u32 32),(R Z3015 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩⟩,⟨⟨Z486,(R u103 Z1997 103),Z3861,Z486⟩,⟨(R (R Z747 u31 31) u47 47),(R Z2271 u112 112),(R (R Z4073 u32 32) u96 96),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R Z2749 u119 119),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u95 Z1485 95),(R (R Z3201 u61 61) u64 64),(R u95 Z1485 95),(R u95 Z1485 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1533,(R (R Z3227 u125 125) u128 128),(R u65 Z28 65)⟩,⟨Z522,(R u104 (R u103 Z2044 103) 104),Z3875,Z522⟩,⟨Z761,Z2307,(R (R Z4078 u32 32) u96 96),Z761⟩,⟨Z1129,Z2755,Z1129,Z1129⟩⟩,⟨⟨(R u1 Z200 1),(R u98 Z1739 98),Z3491,(R u1 Z200 1)⟩,⟨Z560,Z2106,Z3930,Z560⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2374,Z4163,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1277,(R u63 (R u55 Z2821 55) 63),Z1277,Z1277⟩⟩,⟨⟨Z287,(R u104 (R u98 Z1836 98) 104),Z3651,Z287⟩,⟨Z634,Z2170,Z3971,Z634⟩,⟨(R u18 Z972 18),(R u55 Z2607 55),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2965,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u104 Z399 104),(R u34 Z1911 34),Z3764,(R u104 Z399 104)⟩,⟨Z667,(R u48 Z2230 48),Z4046,Z667⟩,⟨(R Z1070 u81 81),(R Z2696 u114 114),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1436,(R (R Z3094 u59 59) u64 64),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1546,Z3327,(R u65 Z117 65)⟩,⟨Z542,(R (R u104 Z2063 104) u112 112),Z3896,Z542⟩,⟨Z777,(R (R Z2325 u111 111) u125 125),Z4123,Z777⟩,⟨(R u95 Z1169 95),Z2783,(R u95 Z1169 95),(R u95 Z1169 95)⟩⟩,⟨⟨(R u65 Z221 65),(R u103 Z1777 103),Z3574,(R u65 Z221 65)⟩,⟨Z612,(R Z2115 u97 97),Z3944,Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1316 82),(R u104 Z2901 104),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z308,(R u98 Z1840 98),Z3722,Z308⟩,⟨Z650,(R (R Z2196 u47 47) u59 59),Z3979,Z650⟩,⟨(R u82 Z1007 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u95 Z1379 95),Z2995,(R u95 Z1379 95),(R u95 Z1379 95)⟩⟩,⟨⟨(R u65 Z443 65),(R u104 (R u98 Z1942 98) 104),Z3835,(R u65 Z443 65)⟩,⟨Z703,Z2253,Z4055,Z703⟩,⟨(R u18 Z1083 18),(R u55 Z2704 55),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3119 u123 123) u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u95 Z1595 95) 127),Z3452,(R u65 Z128 65)⟩,⟨Z546,Z2091,Z3908,Z546⟩,⟨(R u48 Z790 48),(R u48 Z2332 48),Z4131,(R u48 Z790 48)⟩,⟨Z1214,Z2793,Z1214,Z1214⟩⟩,⟨⟨(R u65 Z232 65),(R u103 Z1789 103),Z3582,(R u65 Z232 65)⟩,⟨Z616,(R u98 Z2151 98),Z3956,Z616⟩,⟨Z952,Z2488,Z952,Z952⟩,⟨(R u82 Z1328 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u103 Z335 103),(R u103 Z1880 103),Z3737,(R u103 Z335 103)⟩,⟨Z654,Z2211,Z4029,Z654⟩,⟨(R u82 Z1011 82),Z2678,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1398,Z3004,Z1398,Z1398⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1950 98),Z3854,(R u65 Z450 65)⟩,⟨Z722,Z2265,Z4064,Z722⟩,⟨(R u82 Z1109 82),Z2745,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u95 Z1474 95),(R (R Z3198 u61 61) u64 64),(R u95 Z1474 95),(R u95 Z1474 95)⟩⟩⟩,⟨⟨⟨Z172,(R (R u95 Z1600 95) u96 96),Z3465,Z172⟩,⟨Z554,Z2097,Z3923,Z554⟩,⟨Z805,Z2362,Z4157,Z805⟩,⟨Z1248,(R u63 (R u55 Z2808 55) 63),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z239 65),(R Z1796 u97 97),Z3595,(R u65 Z239 65)⟩,⟨Z622,(R u98 Z2160 98),Z3964,Z622⟩,⟨Z963,(R (R (R Z2538 u81 81) u97 97) u114 114),Z963,Z963⟩,⟨Z1341,(R (R Z2959 u123 123) u125 125),Z1341,Z1341⟩⟩,⟨⟨(R u103 Z344 103),(R u103 Z1893 103),Z3759,(R u103 Z344 103)⟩,⟨Z659,(R (R Z2221 u111 111) u123 123),Z4039,Z659⟩,⟨Z1053,Z2682,Z1053,Z1053⟩,⟨Z1423,(R Z3016 u114 114),Z1423,Z1423⟩⟩,⟨⟨Z498,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3866,Z498⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2297 u47 47) u61 61),(R (R Z4074 u32 32) u96 96),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1119 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1500,Z3223,Z1500,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
