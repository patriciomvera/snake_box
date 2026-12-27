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
private def s2563851 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879702699) (lf 121510733389981) (lf 3219847)) (node (lf 1204243) (lf 3825639449) (lf 68727060930667) (lf 12482723875)) (node (lf 87421711769739) (lf 1630279) (lf 136904835801273) (lf 133055269191766)) (node (lf 1417385) (lf 133605092909203) (lf 3391803) (lf 1417385))) (node (node (lf 11208417415) (lf 132503030849709) (lf 827491) (lf 15369109520)) (node (lf 1237015) (lf 1414163272302936090) (lf 925743) (lf 16912769148)) (node (lf 8117288054694580748428) (lf 1908937) (lf 1139544861982818492) (lf 16108003440)) (node (lf 6715398561535624495238) (lf 119311441748167) (lf 3211591) (lf 6715398561535624495238))) (node (node (lf 5033517067) (lf 8929061901273753084066) (lf 1044962122311188646) (lf 133051108442136)) (node (lf 118208171548823) (lf 8389107757) (lf 1666395641519816754) (lf 117659958689846)) (node (lf 2214846493) (lf 7315497035) (lf 3490073) (lf 133057014022256)) (node (lf 58827831877675) (lf 8120901657) (lf 3490139) (lf 58827831877675))) (node (node (lf 25840603750411) (lf 16443220149) (lf 1925227) (lf 100066161770526)) (node (lf 7969822190145161576596) (lf 4094042145) (lf 112434528969722038816768052) (lf 128655343566906)) (node (lf 88521357598865) (lf 1974477) (lf 3309863) (lf 88521357598865)) (node (lf 7315267629) (lf 120960977617098) (lf 3244399) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 138553297830044) (lf 3506557)) (node (lf 14161191059) (lf 101717107974297) (lf 139104396091627) (lf 14362632278)) (node (lf 120409073885339) (lf 127008023060679) (lf 136904768684216) (lf 15369715802)) (node (lf 1876141) (lf 133055269986450) (lf 3350935) (lf 1876141))) (node (node (lf 9740205152083657170950) (lf 1466419) (lf 1908965) (lf 133050571571216)) (node (lf 47832447000599) (lf 12685107355) (lf 1648379043383132206) (lf 117659421818926)) (node (lf 1302559) (lf 58829979607051) (lf 3260675) (lf 16644874360)) (node (lf 7046766631) (lf 972895731106496662) (lf 3293523) (lf 7046766631))) (node (node (lf 13624270987) (lf 1482805) (lf 66528037642343) (lf 100066027552796)) (node (lf 118208171532435) (lf 139100906021021) (lf 134706483716275) (lf 126456051843126)) (node (lf 2214846481) (lf 15906480331) (lf 3359007) (lf 138554706460786)) (node (lf 129205167038635) (lf 136903762043033) (lf 3408225) (lf 129205167038635))) (node (node (lf 87420906365063) (lf 1396146674501828630) (lf 7181459531) (lf 119857371365406)) (node (lf 1269787) (lf 175925887369248) (lf 136905641320629) (lf 138550948364346)) (node (lf 352291) (lf 1974417) (lf 3211569) (lf 352291)) (node (lf 12685025453) (lf 120410617757850) (lf 3391859) (lf 12685025453)))) (node (node (node (lf 1006706695) (lf 3288719377) (lf 23623041056) (lf 86871082516496)) (node (lf 12013756563) (lf 136901614297241) (lf 130307900154029) (lf 15436374118)) (node (lf 120407194820747) (lf 127008023044231) (lf 1711436585662906428) (lf 133055537627226)) (node (lf 30239724199943) (lf 6241853525) (lf 3506497) (lf 30239724199943))) (node (node (lf 900812294115631238) (lf 92484965266054652776169490) (lf 7047274535) (lf 95667712540696)) (node (lf 30238650327047) (lf 846779546229620890) (lf 7584161841) (lf 126455514972206)) (node (lf 87421577519247) (lf 129207314784459) (lf 3449251) (lf 131956831289446)) (node (lf 12416524455) (lf 1777753) (lf 3424599) (lf 12416524455))) (node (node (lf 42333143965709) (lf 4094074901) (lf 132506789404841) (lf 126454307012636)) (node (lf 118209782145159) (lf 1532087) (lf 134156727894194) (lf 136351656640566)) (node (lf 2214830097) (lf 1679501) (lf 3522847) (lf 2214830097)) (node (lf 6862972516324592599178) (lf 1794139) (lf 3539297) (lf 6862972516324592599178))) (node (node (lf 10671480971) (lf 12282290327) (lf 130307900137643) (lf 131951999451166)) (node (lf 32437673615379) (lf 680003) (lf 1135041812513980596) (lf 15704342595)) (node (lf 1400995) (lf 1728595) (lf 3309875) (lf 1400995)) (node (lf 1433647) (lf 8389369947) (lf 3277173) (lf 1433647)))) (node (node (node (lf 4764917767) (lf 3288670225) (lf 133606435250403) (lf 102264245534736)) (node (lf 10182981059645284720658) (lf 1531963) (lf 9298226494919463764140) (lf 16107462768)) (node (lf 6862900449933387776138) (lf 1646791) (lf 139104597410012) (lf 15436914790)) (node (lf 127005875314855) (lf 1540279456911474758) (lf 3260741) (lf 127005875314855))) (node (node (lf 2885804043) (lf 133602810945683) (lf 128108608643239) (lf 119856968712216)) (node (lf 87421443301523) (lf 4094124061) (lf 132506990739632) (lf 136351119769646)) (node (lf 720663361889681550) (lf 129207314768011) (lf 3383707) (lf 131957099724906)) (node (lf 15637881001) (lf 5973401625) (lf 3359067) (lf 15637881001))) (node (node (lf 1171471) (lf 16443154611) (lf 136905372803241) (lf 136349911810076)) (node (lf 7896026205551422750854) (lf 1499295) (lf 68727597867123) (lf 119859250413626)) (node (lf 270361) (lf 1663175) (lf 3260709) (lf 270361)) (node (lf 4094009387) (lf 1558295504352788506) (lf 3342691) (lf 4094009387))) (node (node (lf 11745353871) (lf 3825655849) (lf 129758144315562) (lf 11677319203)) (node (lf 50031738740763) (lf 1679561) (lf 1693419988130267192) (lf 15369683030)) (node (lf 10773348927599370633250) (lf 102157552558725185994768402) (lf 3424567) (lf 10773348927599370633250)) (node (lf 3288719375) (lf 8389369933) (lf 3375481) (lf 3288719375))))) (node (node (node (node (lf 1138823) (lf 11879702695) (lf 139103053766813) (lf 3375485)) (node (lf 1812111379) (lf 8120639541) (lf 68727060930637) (lf 12483584058)) (node (lf 120407194837147) (lf 12027736542807803314182) (lf 136905574121688) (lf 136353804124246)) (node (lf 1482921) (lf 133605361344659) (lf 3440955) (lf 1482921))) (node (node (lf 13355901063) (lf 132503030849705) (lf 893029) (lf 126453501706256)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 876647) (lf 100067235512366)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 3162371) (lf 16241279077)) (node (lf 8486322021408760414342) (lf 119311441748119) (lf 3342663) (lf 8486322021408760414342))) (node (node (lf 13624254603) (lf 8929043885775664726162) (lf 127558852591782) (lf 136349643374616)) (node (lf 100615582834823) (lf 8389107741) (lf 1666395641519685682) (lf 119858981978166)) (node (lf 18144022437905) (lf 7315628109) (lf 3522841) (lf 136355548954736)) (node (lf 58827831861259) (lf 103972048106303450790821912) (lf 3539291) (lf 58827831861259))) (node (node (lf 25840603750407) (lf 9002857885867424759956) (lf 7315742819) (lf 102265185058846)) (node (lf 7969822186296669536392) (lf 1441184869865881632) (lf 112434676543674628493180980) (lf 131953878499386)) (node (lf 88521223381137) (lf 1679505) (lf 3244331) (lf 88521223381137)) (node (lf 11879686315) (lf 990912328639266970) (lf 3285391) (lf 11879686315)))) (node (node (node (lf 1335435) (lf 1450033) (lf 23623073880) (lf 3383707)) (node (lf 10403111059) (lf 136901614297269) (lf 132507057873101) (lf 14630469667)) (node (lf 102815008776339) (lf 15503909063) (lf 2072701) (lf 126458467762266)) (node (lf 1876149) (lf 133055538421906) (lf 3375425) (lf 1876149))) (node (node (lf 84122371432583) (lf 32439284441139) (lf 1941733) (lf 136349106503696)) (node (lf 30238650327059) (lf 103916399648939) (lf 1974385) (lf 119858445107246)) (node (lf 1288047087694594070) (lf 12175328511995280900106) (lf 3293443) (lf 16912449637)) (node (lf 3825606697) (lf 118761685926038) (lf 3342675) (lf 3825606697))) (node (node (lf 11476885643) (lf 3825639475) (lf 66528037642313) (lf 102265050841116)) (node (lf 118209782145171) (lf 139100905971869) (lf 134706483585203) (lf 128655075131446)) (node (lf 2214846481) (lf 13758980237) (lf 3408159) (lf 138555109113976)) (node (lf 129204227498123) (lf 136903761928345) (lf 3440993) (lf 129204227498123))) (node (node (lf 9731956871) (lf 1396146674501730326) (lf 7181459499) (lf 15369224222)) (node (lf 32437673631771) (lf 175925618933792) (lf 139104664576181) (lf 14362001475)) (node (lf 417827) (lf 16174915729) (lf 3244337) (lf 417827)) (node (lf 15906250925) (lf 1810525) (lf 3424627) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 7583703087) (lf 193520221224992) (lf 10939924496)) (node (lf 14161240211) (lf 136901614280857) (lf 139104396091597) (lf 15704342563)) (node (lf 120409073901723) (lf 1646665) (lf 1711436585126035516) (lf 136354072559706)) (node (lf 56628540203047) (lf 7852466261) (lf 3522881) (lf 56628540203047))) (node (node (lf 1138699) (lf 92487031301390908245950482) (lf 6913024071) (lf 100065759117336)) (node (lf 47830836371463) (lf 1548349) (lf 1657386792527921200) (lf 128654538260526)) (node (lf 10671579287) (lf 15772377291) (lf 3482023) (lf 133056342933606)) (node (lf 15637749927) (lf 5973401685) (lf 3490135) (lf 15637749927))) (node (node (lf 86321394720907) (lf 12416622771) (lf 136904835915977) (lf 128653330300956)) (node (lf 6715326495144419672198) (lf 1532079) (lf 134156727763122) (lf 138550679928886)) (node (lf 270365) (lf 15906611405) (lf 3178789) (lf 270365)) (node (lf 8633913990596238000266) (lf 1558296054712647754) (lf 3162467) (lf 8633913990596238000266))) (node (node (lf 11745222795) (lf 828762948696850582) (lf 129758144512202) (lf 133051511095326)) (node (lf 50029859659795) (lf 811075) (lf 1135043461982748852) (lf 16107044931)) (node (lf 1466531) (lf 63228026200147) (lf 3326259) (lf 1466531)) (node (lf 26941189349415) (lf 6241869853) (lf 3309941) (lf 26941189349415)))) (node (node (node (lf 10134610055) (lf 7583703081) (lf 1053968771944571042) (lf 9664225296)) (node (lf 86321931657363) (lf 33539064487963) (lf 9298240007367613317292) (lf 16241680498)) (node (lf 85837127663781805736280084) (lf 14564270279) (lf 139104597409980) (lf 15704342629)) (node (lf 127005875364007) (lf 1540279456911474710) (lf 3293509) (lf 127005875364007))) (node (node (lf 5033287691) (lf 133602945163411) (lf 127558852821190) (lf 126454038577176)) (node (lf 100615582834835) (lf 8389107771) (lf 1990771) (lf 138550143057966)) (node (lf 1318945) (lf 1053962173263995018) (lf 3326217) (lf 133056611369066)) (node (lf 15637749897) (lf 66526426882073) (lf 3391835) (lf 15637749897))) (node (node (lf 17043571204107) (lf 12685090997) (lf 136904835670185) (lf 138548935098396)) (node (lf 1253401) (lf 1433759) (lf 66528306159669) (lf 12483076154)) (node (lf 270353) (lf 1663119) (lf 3309861) (lf 270353)) (node (lf 3020251149) (lf 121510733439179) (lf 3244397) (lf 3020251149))) (node (node (lf 6420178585566483398790) (lf 3825655833) (lf 1062978719843958954) (lf 11678277678)) (node (lf 50031738707987) (lf 1876169) (lf 1693419988130136120) (lf 126458199326806)) (node (lf 1384611) (lf 102158438020455122562727954) (lf 3506487) (lf 1384611)) (node (lf 3154468879) (lf 6241755165) (lf 3424633) (lf 3154468879))))) (node (node (node (node (lf 1204359) (lf 11745452199) (lf 139103053652125) (lf 3391869)) (node (lf 1812127763) (lf 8120639529) (lf 68727060930605) (lf 1335363)) (node (lf 120407060603027) (lf 14430052551) (lf 136905574121656) (lf 138552827412566)) (node (lf 1876137) (lf 133055538446547) (lf 3506491) (lf 1876137))) (node (node (lf 13356032135) (lf 132503030849681) (lf 958565) (lf 128652524994576)) (node (lf 30238650343447) (lf 12685107379) (lf 876591) (lf 102266258800686)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 3187075) (lf 16242221170)) (node (lf 1384489) (lf 118211661586583) (lf 3162443) (lf 1384489))) (node (node (lf 10403045515) (lf 8929061900174174208146) (lf 127008761233574) (lf 86871887822876)) (node (lf 118207768879239) (lf 139100906021045) (lf 1666395090623021106) (lf 12214640694)) (node (lf 2214846489) (lf 1679563) (lf 3391773) (lf 138554572243056)) (node (lf 90068884478223274941366282) (lf 136903762043081) (lf 3318163) (lf 90068884478223274941366282))) (node (node (lf 87420906365067) (lf 1499191) (lf 7315742795) (lf 10603749406)) (node (lf 7969822190145161576584) (lf 175925887434800) (lf 112434676557187076642734132) (lf 133053390143546)) (node (lf 88521290481808) (lf 1974473) (lf 3309867) (lf 88521290481808)) (node (lf 12684992683) (lf 120960977617050) (lf 3457393) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 3288719405) (lf 193520221224992) (lf 83572547584016)) (node (lf 12013723795) (lf 101717107875993) (lf 139104127639757) (lf 14631067738)) (node (lf 120407194820755) (lf 14430036103) (lf 1711436585663037532) (lf 128657491050586)) (node (lf 1026919682631073954) (lf 1089990970954113170) (lf 3408193) (lf 1026919682631073954))) (node (node (lf 92919001391241) (lf 32439284424723) (lf 2007269) (lf 86871619387416)) (node (lf 47830836371475) (lf 12550824107) (lf 7584194665) (lf 11677769774)) (node (lf 1288047087694594062) (lf 14698520779) (lf 3326211) (lf 16913309820)) (node (lf 3288670217) (lf 118761685827734) (lf 3359063) (lf 3288670217))) (node (node (lf 13624369291) (lf 7852171315) (lf 136905372803303) (lf 117658213859356)) (node (lf 118208171532423) (lf 139100905906333) (lf 133605898215603) (lf 131953610063926)) (node (lf 270367) (lf 1810637) (lf 3440927) (lf 270367)) (node (lf 129205167055019) (lf 119311374549144) (lf 3490145) (lf 129205167055019))) (node (node (lf 10671497359) (lf 1396146124410372118) (lf 7181262891) (lf 126454441230366)) (node (lf 50029859676187) (lf 581699) (lf 139104933028021) (lf 14630469699)) (node (lf 811043) (lf 16174882961) (lf 3162419) (lf 811043)) (node (lf 15906349229) (lf 6241869909) (lf 3506547) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 3288702993) (lf 1859683) (lf 95667175669776)) (node (lf 14161436819) (lf 136901614182553) (lf 139104396091565) (lf 15704809578)) (node (lf 120409073868947) (lf 7047028807) (lf 139104664527069) (lf 138553095848026)) (node (lf 88859811084653856798556166) (lf 1761367) (lf 3547567) (lf 88859811084653856798556166))) (node (node (lf 1006739467) (lf 133602945179827) (lf 6913024039) (lf 102264782405656)) (node (lf 47832447049751) (lf 4094124085) (lf 16175177961) (lf 131953073193006)) (node (lf 10671579279) (lf 14698504331) (lf 3514795) (lf 136354877866086)) (node (lf 12416589993) (lf 5973401673) (lf 3539287) (lf 12416589993))) (node (node (lf 95118293082253) (lf 12685058227) (lf 136904835915945) (lf 131951865233436)) (node (lf 7895918115861830975622) (lf 1532063) (lf 133605831098546) (lf 12482797626)) (node (lf 2214797329) (lf 14832738445) (lf 3195173) (lf 2214797329)) (node (lf 1417261) (lf 1558296054712647706) (lf 3195235) (lf 1417261))) (node (node (lf 10671480967) (lf 1515577) (lf 129758144512170) (lf 136350046027806)) (node (lf 32437673615371) (lf 630857) (lf 2039929) (lf 119861129461846)) (node (lf 1859747) (lf 63228026216531) (lf 3359031) (lf 1859747)) (node (lf 3288719403) (lf 8389369941) (lf 3342709) (lf 3288719403)))) (node (node (node (lf 11208351879) (lf 7583703057) (lf 1089997568963535010) (lf 117657408552976)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 925803) (lf 16643981347)) (node (lf 85837127663781805736280076) (lf 15638012103) (lf 139104597278908) (lf 15705350250)) (node (lf 127005338427527) (lf 1540279456911376406) (lf 3342661) (lf 127005338427527))) (node (node (lf 2885902347) (lf 133603213598867) (lf 127558852821158) (lf 128653061865496)) (node (lf 118207768879251) (lf 68723570860061) (lf 64329148424243) (lf 102266795671606)) (node (lf 18144022470681) (lf 1679437) (lf 3522833) (lf 136355146301546)) (node (lf 1400875) (lf 8120901717) (lf 3440987) (lf 1400875))) (node (node (lf 17043571204103) (lf 16443187381) (lf 8855486620552901755048) (lf 10940039198)) (node (lf 84628054252200188107210772) (lf 102266796621982) (lf 68727329415253) (lf 15369453626)) (node (lf 88521357631641) (lf 13624729743) (lf 3326245) (lf 88521357631641)) (node (lf 4094042157) (lf 121510733439131) (lf 3309933) (lf 4094042157))) (node (node (lf 10035244966473436872712) (lf 8120639543) (lf 129207784521898) (lf 12214255651)) (node (lf 50031738707979) (lf 1876173) (lf 1693419987324829752) (lf 128657222615126)) (node (lf 1417379) (lf 133605361377491) (lf 3522871) (lf 1417379)) (node (lf 3154436111) (lf 8389369885) (lf 3449251) (lf 3154436111))))) (node (node (node (node (lf 1335431) (lf 11745452175) (lf 121510666272924) (lf 3416479)) (node (lf 12013707411) (lf 8120639513) (lf 110016382146554406048989228) (lf 14362001443)) (node (lf 120407060603019) (lf 15503794375) (lf 136905573990584) (lf 14630559834)) (node (lf 1482925) (lf 119861130453138) (lf 3522875) (lf 1482925))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 1876195) (lf 131951059927056)) (node (lf 47830836387863) (lf 12685107371) (lf 843823) (lf 11677491246)) (node (lf 8117414155484147122316) (lf 1663051) (lf 3195139) (lf 16643981413)) (node (lf 3288670247) (lf 118761685926086) (lf 3342667) (lf 3288670247))) (node (node (lf 11476787339) (lf 8929061901273685835922) (lf 1908841) (lf 95667980976156)) (node (lf 118209782161559) (lf 139100906021037) (lf 134706483716307) (lf 15369420854)) (node (lf 2214846489) (lf 14832738507) (lf 3490077) (lf 136355683172466)) (node (lf 129204361732267) (lf 119311441666201) (lf 3375457) (lf 129204361732267))) (node (node (lf 9731956875) (lf 1396146674501828646) (lf 7315742763) (lf 117658348077086)) (node (lf 7969822190145161560200) (lf 175925887434784) (lf 139104933028083) (lf 136351925076026)) (node (lf 319523) (lf 1646737) (lf 3326251) (lf 319523)) (node (lf 15906218155) (lf 120960977551514) (lf 3359091) (lf 15906218155)))) (node (node (node (lf 89070240874630) (lf 3288719401) (lf 23623073824) (lf 85771570872336)) (node (lf 14161207443) (lf 136901614297257) (lf 139104127639725) (lf 15435874339)) (node (lf 102815008776331) (lf 15503777927) (lf 1711436585663037500) (lf 131956025983066)) (node (lf 1368103) (lf 7852433491) (lf 3440961) (lf 1368103))) (node (node (lf 110511187435657) (lf 63225878470707) (lf 1892455) (lf 10939990040)) (node (lf 47832446984211) (lf 12550758555) (lf 7584194609) (lf 15369355310)) (node (lf 1288047087694561294) (lf 15772262603) (lf 3350935) (lf 128658296356966)) (node (lf 11879653543) (lf 118211594469526) (lf 3408215) (lf 11879653543))) (node (node (lf 13624500363) (lf 7852204085) (lf 132506789404873) (lf 119857237147676)) (node (lf 118209782210711) (lf 851282596235411612) (lf 134156727894226) (lf 133053121708086)) (node (lf 2214830097) (lf 1941709) (lf 3490079) (lf 2214830097)) (node (lf 129204361715851) (lf 136354006106264) (lf 3514795) (lf 129204361715851))) (node (node (lf 11745239183) (lf 12416639143) (lf 130307900334283) (lf 128653464518686)) (node (lf 50031738724379) (lf 614467) (lf 1117027414004498612) (lf 15435874371)) (node (lf 1368227) (lf 131955087179920) (lf 3277107) (lf 1368227)) (node (lf 15906218125) (lf 6241869901) (lf 3539315) (lf 15906218125)))) (node (node (node (lf 2617434119) (lf 7583703085) (lf 106993846205060452603936802) (lf 100065222246416)) (node (lf 7748434236364146507923) (lf 833265998702641304) (lf 8855504637150434525356) (lf 16107044899)) (node (lf 120409073868939) (lf 7047159881) (lf 139104664527037) (lf 15435874405)) (node (lf 127005338443943) (lf 47834326425623) (lf 3178821) (lf 127005338443943))) (node (node (lf 2885787659) (lf 133603213615283) (lf 128108608643271) (lf 117657945423896)) (node (lf 47832446984199) (lf 4094124077) (lf 16175177905) (lf 133052584837166)) (node (lf 10671546511) (lf 15772246155) (lf 3547567) (lf 138553901154406)) (node (lf 15637815465) (lf 8120901719) (lf 3293529) (lf 15637815465))) (node (node (lf 918828891648401546) (lf 12148170901) (lf 136905372803273) (lf 133051376877596)) (node (lf 7896026202252887867526) (lf 1499311) (lf 2007157) (lf 117660227125306)) (node (lf 2214797329) (lf 15906480269) (lf 3227941) (lf 2214797329)) (node (lf 3288703019) (lf 1558296054712582170) (lf 3309923) (lf 3288703019))) (node (node (lf 11745222791) (lf 3825655861) (lf 1062978719843958954) (lf 138549069316126)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 1693419988130267224) (lf 14362124374)) (node (lf 368681) (lf 63227757748243) (lf 3408183) (lf 368681)) (node (lf 3288719399) (lf 6241820701) (lf 3252619) (lf 3288719399)))) (node (node (node (lf 13355835527) (lf 91882494582086001678942224) (lf 1089999767986790562) (lf 119856431841296)) (node (lf 98966248267922) (lf 1414163272303001626) (lf 925799) (lf 16644333688)) (node (lf 6936696433977169445004) (lf 1777865) (lf 139104060407996) (lf 16107044965)) (node (lf 127005875298439) (lf 1540278906820018198) (lf 3162439) (lf 127005875298439))) (node (node (lf 5033385995) (lf 6863008549520194945170) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 87421443301511) (lf 8389107765) (lf 1666395641519816786) (lf 12214362166)) (node (lf 2214846493) (lf 6241755211) (lf 3178773) (lf 138554169589866)) (node (lf 32438747504683) (lf 8120901705) (lf 3473755) (lf 32438747504683))) (node (node (lf 25840603766799) (lf 12685058197) (lf 9150666052578913616040) (lf 95668115193886)) (node (lf 84628054252200188107210760) (lf 4094107697) (lf 68727597867061) (lf 126456320278586)) (node (lf 88521357631633) (lf 13557612686) (lf 3162407) (lf 88521357631633)) (node (lf 3288702989) (lf 121510733373595) (lf 3211631) (lf 3288702989))) (node (node (lf 97317584773261) (lf 66524279136281) (lf 1941613) (lf 12215148598)) (node (lf 87421711769747) (lf 15302492360) (lf 136905641238745) (lf 131955757547606)) (node (lf 1482915) (lf 120410953375891) (lf 3359035) (lf 1482915)) (node (lf 97318524510375) (lf 139103053766861) (lf 3187075) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18523a6c37d074d 0xbfa3a7c21d0426 0xc641af4751863e 0x1cc425086b08ea7) (w 0x127c25386b48eab 0x182c2a447558eaa 0x4ac3abc58b0a93 0x1d6e1e0863a8eb3)) (q (w 0x18fa3aec75705d1 0x4aa3afc7430782 0x11c03d476181f2 0x164e29b85928ec7) (w 0x1d6c39a476585d6 0xbac29a85908eb7 0x17f42fd47678a9e 0xf3a3b5c58f0ed3))) (q (q (w 0x106421d476d863e 0x1dc61e382fe8edf 0x172a3b9c5490bf1 0x17ee2fd87758bfa) (w 0x1de627d87778822 0x19b23bdc14d0821 0x3e436f477d893e 0x15242e3477f8e16)) (q (w 0x171a3c1c12f0f03 0x182c2bf47858c16 0x156a3c4c5c70f0f 0xbdc0bc859b0b8a) (w 0x1e3624f86fa8f17 0x1e323c7c33307c1 0x6cc22f47918832 0x1e561a287508f27)))) (q (q (q (w 0x1e5e1b1836705fd 0x1d0c3ccc49f0e69 0x154629b85508f37 0x1e7638783f30ca9) (w 0x1d823cfc30106bd 0xae432a47a1816a 0x1b7c24f86e28f47 0x1e9e06283ac8f4b)) (q (w 0x1ea624e84a30e61 0x5343d5c0f90259 0x1ebe3ca835e8f5b 0x3a3d8c49d0dc5) (w 0x15b23d9c173047a 0x5e411985530bfe 0x1ed613e82668adb 0xeb2172c2bb05c9))) (q (q (w 0x4ba3dbc319063e 0x8fa3dcc147014a 0x1e1c2c547bb84a6 0xaec173829d0f7b) (w 0x66c21e47bf829a 0x1f0e27384d28f83 0x1f161748757025d 0x1f1e30286070b91)) (q (w 0x17323e4c5390c05 0x1f362c887cb8b9e 0x14c42bc47cf881e 0x103a2bcc26b0a63) (w 0x181c2c647d18f02 0x182c2dc47d38c0a 0x16123ebc5c70fab 0x181c2c047d98a6a))))) (q (q (q (q (w 0x17023edc54b0b03 0x1a3400747d98fb2 0x1f763e782e88d1b 0xf9a341c683001d) (w 0xba23efc3ff065a 0x182c2ba47e18f9a 0x1f963b584fa8fc7 0x162a3f3c59305d1)) (q (w 0x1fae13587e98fc6 0x15ea3f6c229053d 0x153c13587ef8a6a 0x10ac21685188fe3) (w 0x1fd62fe85b08fe7 0x1fe61ce87f78a9a 0x15322d6c60b0b59 0x19fc00747fb8a62))) (q (q (w 0x1b0413e87028cff 0x1ffe1ff82fe8ffb 0x200636083b70da1 0x1812401c5ad0b8d) (w 0x14d42a746058c0e 0x14d42e6840e8a9f 0x1be4344818c8a6b 0x165e2cb82f68d13)) (q (w 0x2016215842d0a35 0x1a8639686a10319 0x14be0bc852f0ab9 0x141a2aec08f07c9) (w 0x10b4268472d89ce 0x73423c4807884e 0x202e27384d09013 0x16ea406c41908e9)))) (q (q (q (w 0x20462d7880f8c0e 0x1bea409c4e70a05 0xf8240ac6ff089a 0x12743374817866a) (w 0xdd438548198ce2 0xaec15c865a9037 0x1b7c15c8650903b 0x195c15c86e4903f)) (q (w 0x191c16186ba9043 0x20963b3812e9047 0x133a413c67b001d 0x11da414c427085a) (w 0x11de19781c70922 0x20ae251849f0e71 0x20b6214842d0a09 0xd7c18f834506dd))) (q (q (w 0x14ce29985e4905f 0x179639c84a50d69 0x1794250849d0d65 0x1aa41db86b88bcb) (w 0x7940f684789063 0x10ac1a7849a9067 0x20de10882ea906b 0xcea2f5c5fd0bd5)) (q (w 0x182c2f3433b868a 0x20e623f84b88bfb 0x20ee28887d305cd 0x20f62f486070aed) (w 0xd7a3e4c7c90bcd 0x17ec209483f861a 0x126621584988827 0x148a2fdc7bd053d)))))) (q (q (q (q (q (w 0x5e400085530bfe 0x210e22384f89083 0x19d2422c3c109f5 0x181c2f4484789b2) (w 0x14e42f384c08bd3 0x212e13e873c9093 0x2423c8470ced 0x9a2291c5250a46)) (q (w 0x190a292c5390aea 0xa82426c27b04fa 0x9f4351484f8f7a 0x214e1b282fe90a3) (w 0x144229bc5370b0d 0x9fc422458789b2 0x5d4213841c908b 0x21563c38602883b))) (q (q (w 0x215e025804d08f9 0x11f242cc33306bd 0x11d242dc0470092 0x135c260485d8912) (w 0x218626b851890bf 0x218e26b82b30a39 0x1312432c4890a31 0x1ffc1f04867845e)) (q (w 0x21ae3f4826890d3 0x2f41d4486d85ce 0x98428c43a98ee2 0x8bc14f486f8a3e) (w 0x16962ff85a490e3 0x21ce03a8079104d 0x10fa43ac33307d1 0x8443134877888e)))) (q (q (q (w 0x7c410988798d6a 0x21e63a7887890f7 0xfa243ec3050759 0xc2c1af487f86fa) (w 0x8401283ae9103 0x22163db82fe9107 0x1e541d64887869a 0x222e18683ae9113)) (q (w 0x12fa446c31b05fd 0xd7a2f3c5390bce 0x974278488f80ea 0x13ea448c5030a12) (w 0x1e41af43bb8776 0x18be317800e9127 0x14e629c86030a25 0x2256115822d1081))) (q (q (w 0x22420bdc17b001d 0x147a44bc503085a 0x9ec31848998566 0x109c20d489b8d46) (w 0x1f863f0840c8837 0xf9a44ec37d0755 0x141a44fc3ff0662 0xeaa450c5030372)) (q (w 0xe6a451c3af0636 0x1e0420648a58fee 0xf8407483eb0256 0xf92453c37d10fe) (w 0x4aa454c3e9068e 0x181c2a548ab814e 0x22be3ed812c915b 0x22c619083190885))))) (q (q (q (q (w 0xa82459c419099d 0x1fec09748b58fb6 0x1f9417348b784d2 0xf4c29c85b88fcb) (w 0x200e40184108a73 0x10422ddc8ad0b75 0x22b609687818f02 0x1fe245cc0eb0255)) (q (w 0x1fe645580a70772 0xf5a45dc30b075d 0x1f5c20648bd87e2 0x169a460c3d5117f) (w 0x4195852d0b12 0x231624684729187 0xb8428948c7865e 0x1fbc2d942e1881e))) (q (q (w 0x232611482688fdf 0x4ac3fdc7fb04d1 0x16c43ba840c9197 0x1dd63fb812e8b63) (w 0x1e0409548cd8736 0x664228843c919f 0x234e05388ce91a3 0xfcc35d82c90c8d)) (q (w 0x167417b48d587e2 0x235e24487548b3b 0x144a2bac7850ae9 0x1c41af47858fa6) (w 0x236e2e3840e91b3 0x197c16a82bb0d49 0x16ce2e785b291bb 0xeaa2bec5950af9)))) (q (q (q (w 0xd7a46fc3a70046 0x2386445830d0036 0x17342e786090a25 0x182615e829e8b9b) (w 0x238e30a806d0cbd 0xf543ebc7d7081d 0x239e05a812a91cb 0x17ca474c34f05fd)) (q (w 0xbdc271859b0b8a 0x172c3fa839a8be7 0x10f40d8850891d7 0x66421e48ed88aa) (w 0x8d426848ef88aa 0x123417f48f189d2 0x23d635788e891e7 0x182c47bc5c70815))) (q (q (w 0x2541c345b98b72 0xc3c22248f989a2 0x10ec3c9844491f7 0x23f622685028f27) (w 0xa7247fc0f911b9 0x139c28c49018576 0x241616a86a49207 0x1442483c1b308b9)) (q (w 0x135c286490989ae 0x243607c83d69217 0xf822cdc59b05ed 0x964279490f8662) (w 0xbfa488c4cf09aa 0x2456357891386c2 0x56c47149178eaa 0x240435248e3829a))))))) (q (q (q (q (q (q (w 0x246611481bd055a 0xfa248dc5cf0b81 0xb5432f491d822e 0x2d4134491f8d4a) (w 0x3b4077891e9243 0x24961b482269247 0xb9a3c4c789053d 0x249e27e876b8ed6)) (q (w 0x742494c5190d75 0x22f2495c2ab03ca 0x180c2e0851111fe 0x15fc2c2860b0b9e) (w 0xfc415689190d4a 0x170618583a68aff 0x1aea305c8550a21 0xd1c355851f0afe))) (q (q (w 0x135c35782ff0662 0x13c4958327099e 0x203420c84d508e6 0x15fe33d88f5122e) (w 0x106a33dc9230c8d 0x5cc122441b82ea 0x6860b781a0848b 0x13c2277c42d09dd)) (q (w 0x5d420f44f1885a 0x90e0b98242883f 0x74a0e8c17103a1 0x5bc0d141d382e2) (w 0x91e0b982468347 0x8fa120c1730481 0x10b4279423f82e6 0x125e215849689e7)))) (q (q (q (w 0x117a22ec42908b9 0x10ac24d445f8852 0x1eee0b987ba8937 0x71242ac07110e5) (w 0x109427141c582d2 0xcae177832a89c7 0x1382272c42509c9 0x5ac11944e1884a)) (q (w 0x8c60b582308467 0xdea243c423090d 0xbc41bc437b85e2 0x6560b3819486f3) (w 0x105a181c2ed0605 0x5ac2b6441782da 0x21ce17788c28adb 0x2295c52b0001))) (q (q (w 0x149c000452d8a5a 0x629480008a4f 0x5e2294c55302f1 0x155c0bc45538aaa) (w 0x155e2ac81788aab 0xbda0bcc55b02f1 0x178425442f78b32 0x12a62ef84a88ab3)) (q (w 0x15022a2c6070a89 0x173c2a345418b9e 0x14f62ca853c8a8f 0x174a2a1c5950a85) (w 0x17fc2cf455b8bfe 0x157e2ff855e8b2b 0x149a2ccc6010ba9 0x18042a945278c02))))) (q (q (q (q (w 0x15562fb85548aa7 0x155a000c5e30001 0x178c17b45578bc6 0x167e2e285a885ef) (w 0x14aa2d4c5c50b6d 0x17142cd452b8b8a 0x14ee2c4853a8b37 0x15ca2b3c5890acd)) (q (w 0x162429645738b12 0x5be0b7800e8a5b 0x3a0bfc17f001d 0x5c4007417582ea) (w 0x5ce0b9800e82e3 0x3a0bec17d001d 0x197400745898d0a 0x1716348800e8b6f))) (q (q (w 0x3a2e7c69b001d 0x1a7c00745d38d32 0x177e34a800e8bab 0x632007c613001d) (w 0x2c0c64007800e 0x36006818c8017 0x63621082f3082d 0x1fe220bc427083d)) (q (w 0x128c359441f828e 0x178e2c0829e8bc3 0x5ca2fbc0ef0c11 0xb9a2ffc00b000e) (w 0x16ec09646018572 0x182625186b08c0f 0x9a22f1c5e30a95 0x4b432f46138afa)))) (q (q (q (w 0x1a162dd83d88cbb 0x1a4628e81ed092d 0x176234ac08f070d 0x1c41346998a5a) (w 0x134a34dc00b001a 0x164096469f86e2 0x32c06888268ff3 0x3a41b883e49187)) (q (w 0x245e2dd83d491ff 0x232a48cc75705cd 0x4ac32f4923845e 0xb26164851c9257) (w 0x11f4496c1e70935 0xe6a498c473125f 0x740b749338152 0x105426b84be926b))) (q (q (w 0x121c2cd85dc926f 0x1a6634c818c8bbb 0x24e61cc8433097d 0x209a49dc78f0bc9) (w 0x1341d588df0116 0x1e2a49ec3e107ca 0x1462242c4850906 0x3a41f346918d22)) (q (w 0x24c61998930927f 0x250613a84d70a0d 0x24a626b84d91251 0x146428f826109dd) (w 0x1a6e357869a84c3 0x147a4a1c1530fc1 0x1a8a46ac3eb11aa 0x251616c86a5045e)))))) (q (q (q (q (q (w 0x147c4a3c40505fd 0x252e20a84c49293 0xf4a4a6c37107a5 0xdc4239894f864e) (w 0xe2a4a8c57f0832 0x254e1d683a7011e 0x176c24349558612 0xc24227843a890f)) (q (w 0x255e1b883d48bb7 0x12e24acc3090875 0x3041d6495b8642 0x1e9e18887a692bb) (w 0x11ca4afc4191221 0x66422149618832 0x2596184844292c7 0xf9a4b3c3190edd))) (q (q (w 0x1abc17f49698672 0xdfc083882692d7 0x24f24b6c3e107ce 0x1f1c206493d86fa) (w 0x10324b7c5110f8f 0x257a4b8c2e70f9a 0x15840ca49738d5e 0x79c17c849a92eb)) (q (w 0x10644b0847d11ea 0x111418e843c92ef 0xaa6154851e92f3 0x250a475c8eb0819) (w 0xc441d649438572 0x25f63e8812a92f7 0x25fe1f380930711 0x25324c0c43b0d61)))) (q (q (q (w 0x25364bb8973064e 0x16b44b9c3710731 0x261618c89529307 0x9824c3c18d097d) (w 0xb1c34d49898926 0x16141fe85349317 0x144c1058838931b 0x17242c9860505d2)) (q (w 0xb9a41cc40f0ba2 0x263e28388dd04ea 0x2242200c40105fd 0x54c323840108a6) (w 0xd4c49649918d5e 0x712496c47308fa 0x20e22b1c5550ac6 0xae414f4839889a))) (q (q (w 0xb6435286a3045e 0x82c3ee499385aa 0xa7c47f84c4932b 0xb6435286a3045e) (w 0x23fe32f88dd05aa 0xaf44cbc5cd081d 0x940d0499987fa 0x251616a89449337)) (q (w 0x266e21e899b0875 0x23b24cec3b10821 0xb6421d899b0636 0xf141d6499f88a6) (w 0xec428349a18612 0x1424137899a9347 0x11ca4d2c43d11da 0xf1417f49a78916))))) (q (q (q (q (w 0x26ae02581d09353 0x26b6239847d0922 0x25624d7c4530875 0xecc205495988a6) (w 0xf2c17f49b187ea 0x26d622688909367 0x26d44dbc34d0ea1 0xabe15789aa936b)) (q (w 0xaec288894105cd 0xf824a0c2d10d4a 0x20cc28f497f92fe 0xabc23e49ab891e) (w 0xaec17342af9356 0x26ee08283e49373 0x23124dec2bb05d1 0xb1c28f48c58662))) (q (q (w 0xabc1f349bf891e 0x227c24682a8855f 0x224619088908553 0x23ca44fc74f1379) (w 0x135c20a8519133e 0x1abc4a284c3098a 0x123c166851e933f 0x12e40da85089383)) (q (w 0x1a6a0dac48908b2 0x78c11349c389da 0xb2c166869a83c7 0x284067892a938b) (w 0x271e15d87e09257 0xfac1f989c10c8d 0x272e15b85289393 0x266a4e6c9c50a41)))) (q (q (q (w 0xe0c26a49cf91da 0x23d43ff890293a3 0x271432349d38d5e 0x27561f583f30a3a) (w 0x4aa4ebc7cd0821 0xd241f049d9814a 0xffc48149db86a6 0x277e0ac841093bb)) (q (w 0x276e1be89db1351 0x277a4f0c34d05fd 0x277e14886310772 0x276e4d489db13b9) (w 0x146a47bc3f111ed 0x96c4c549dd892a 0x23e647c84ce9317 0x7424f1c41912b1))) (q (q (w 0xb4444d49e5808e 0x1d3c44f82eb0d4a 0x18542e881570b26 0xd841b1840b0d6a) (w 0x1abc4d483c90c62 0xcf417f46a58762 0xfc44dc8730e9f 0xf4c1ea8019010a)) (q (w 0x16b43ea83990736 0xdd44f3c40b0b8e 0x19e435786a50d52 0x118419186b70762) (w 0xd7c3fc88fe8d4b 0x10542a885370bfa 0x17442e383a101d2 0x102c3c783e708e6)))))))) (q (q (q (q (q (q (q (w 0x18c44db834f02b2 0xec435789a90792 0x25fa3fcc3330d6e 0x1aac19987f9136e) (w 0x1aec35786a50ff3 0x179422686b08d4b 0x1a9447fc6b30946 0x227c48287628d4b)) (q (w 0x164c1af801d08f2 0x1744185844302ae 0x102c35a87550c2a 0x18c41a7836106c6) (w 0x1abc4d483c9065e 0xc7c4f3489f8762 0x1abc44f86a906ea 0x118435b83b10cf2))) (q (q (w 0x3a409a865c913f 0x16b41cc837107d2 0x10342e885c70aa2 0x227c3fc490580b2) (w 0xc2c21d47f98d5e 0x245618f8914913f 0x1aec35287f90bca 0x11c15381d08d4b)) (q (w 0x1ebc4d5851f08f2 0xd3c3aa85e50616 0x26a44db8361068a 0x19ea153c6a50d5e) (w 0x1f5422a83d5138a 0x219428e85c70eaa 0x13fc47f89b70816 0x226a33dc3b10d5e)))) (q (q (q (w 0x128c4c047f988c2 0x2143fc86b3082e 0xf541808019007e 0x1f541cc839b07a6) (w 0xc7c20585c70b5a 0xa9c35483750cf6 0xec435b86790d5e 0x215432e42a78d4a)) (q (w 0x15443d7865d80b2 0xdfc1d0840d0ba2 0x18c41f080e902b2 0xf241ff832d0fbe) (w 0x19ee1d886af1352 0xbfc3fcc32d12fd 0x226e1e588558ffe 0x226c4c0c31f0799))) (q (q (w 0x1abc15386ab0cf6 0xcbc17f42a78d4a 0x168c17a83028cf7 0xbd6042852d10e6) (w 0xf4c1ea8019007e 0x1f54352c39b0732 0x226e20585c70b5a 0x15a24f3c1e703a1)) (q (w 0x1ac22a9c21f0aa6 0x105c47f84a3113e 0xc2c4a945698d66 0x25164a2865e93d3) (w 0x27ae0358067104d 0x1d524f6c3d113d1 0x261435789ed1226 0xcaa4f6c2a707a2))))) (q (q (q (q (w 0x11ca2d2c5970b4a 0x93427249ef883a 0x247a4f8c4bf098a 0x277c351822f029a) (w 0x12fc26284d70a0e 0x120c17084b2923f 0xb86223844d0d6a 0x12a4241890b0a05)) (q (w 0x175c2cc859b05c2 0x17ac301891f031a 0x16fc2de87d50a66 0x26c421786a70d5a) (w 0xb8620583b5081e 0x17c42eb818d13e1 0xbd2241c2f70b36 0xfc1cc839b0032))) (q (q (w 0x12ce3a785a485eb 0xfc17a83b50766 0x16b43ea83d307aa 0x1a9c35686af0b8e) (w 0x14ce21783750cf2 0xf4c1ea803f0965 0x26c420582e1076a 0x1abc35d88910a66)) (q (w 0x1adc1ba86a70d5a 0x140c49b89a485c3 0x120c19e82ff08a6 0xf5417a83b50766) (w 0x16b43ea85fd07a6 0x19e435386ad0d5e 0x10bc230837509ea 0x238c1af44b38a16)))) (q (q (q (w 0x169419e82ff060e 0xf4c1ea8327007e 0x118435386ad0d5e 0x269419082fe807f) (w 0x120c48f833d082a 0xecc01f85bd0bd6 0x171c207840b076a 0x10bc170850b0966)) (q (w 0x13d435386ad0d5e 0x27b435486b706ea 0x244a01fc461054e 0xcf635782e186ca) (w 0xfe01f84b38eaa 0xee40ac85b10731 0x273c18082910c62 0x128c28486b10876))) (q (q (w 0xfc359841711fe 0x1adc4f686a906ea 0x1e0c207403f854e 0x4dc30a865f0296) (w 0xccc1af805913d6 0xeb42b485338142 0x1aa42e0830b06fe 0x1abc3ff897e8b37)) (q (w 0x239c4c9865e8b4b 0xfa420080e90c8e 0x16fe19986af0f1e 0x24222ebc3b91265) (w 0x17442c9898f11ba 0x1e7a3a7c5c90c0a 0x4bc3c1c39f00b2 0x16fc1b8874f016a)))))) (q (q (q (q (q (w 0x164c19989410d46 0x16b42e885370aa2 0x16fe2e486050b8e 0x16fc3a7c99112fd) (w 0xe5435786bb1122 0x1aac35b859b0666 0x6822dfc2a7007e 0x142400e81b104de)) (q (w 0xc1c458845306be 0x16fc3a7840e84df 0xe54199826f0b4a 0xa9c01f86ab0b36) (w 0x142414889ce84df 0x269422988548b37 0x23fc4d245bf882e 0x9be153826f082e))) (q (q (w 0x1abc3a7c89105fd 0xc842814855869e 0xabc3ff88918a2a 0x1abc199847310aa) (w 0x15a635586a90ad2 0x16923a7c34f0e9d 0x11cc3a782af1122 0x178420e86af0666)) (q (w 0x1ac420e8569072a 0xa9c01f86ab04de 0x9be097865e807f 0xf9a153c0e90cb9) (w 0x17c44f845698802 0xe6400c83028b4b 0x12b4286474f8736 0x9ba256c4d909ee)))) (q (q (q (w 0x9be02c80a1026e 0x143617f848d04c1 0x1aea352c3750d49 0x18143b484ad0a1a) (w 0x26dc20585c90b96 0x1ae435783b1063e 0x226a42ac6b50d6e 0x27a4354883106ea)) (q (w 0x19e4353842f10aa 0x1adc3558461007e 0xc7c48948558eaa 0x24544c289129123) (w 0x17f449c489b8d5e 0xdd426c88f70b5a 0x17f42cc898691bb 0x136446e88f70952))) (q (q (w 0x27ba254c3750956 0xf4c17a8327085e 0x56c2d687d51182 0xda420586150b8e) (w 0xdd425486bb0912 0x215444d86a91062 0x1ae433c86a70d56 0xbd623086b7007e)) (q (w 0xdc42e384150bcd 0x26dc49d840b0f26 0xec43aa830b063e 0x1ae435b84d90d5e) (w 0xeb41bf85328953 0x1d542ccc30b0b82 0x26dc28644a98952 0x23c29945e7863e))))) (q (q (q (q (w 0x1ffc18287b7074e 0x179c2cc841d055e 0xccc35784a90d76 0x18143b484ac855f) (w 0x12a620585c90b96 0x1432256c6b50d6e 0x197a299c6af0ffe 0xe5c1f4812f026a)) (q (w 0xa209ac05906e2 0x1f429d8287050a 0xc0c10e85a305d6 0x241409a839b0032) (w 0xd7c30a805902b6 0x14cc189830706ce 0x164c2a8853d0b5a 0x10bc20585d10b8e))) (q (q (w 0x12b435d86a90d6a 0xfc35c83331062 0xbd401f82af0eaa 0x12c41754029867a) (w 0xcbc4d3407d89fa 0xf9c1bf82a6826b 0x1e7a157c3330f1e 0x3a404983990cba)) (q (w 0xccc3c783e706e2 0xc2c489879285eb 0x105c44f8321007e 0x25121cbc6af0052) (w 0x684132823101f2 0x6cc00e84db0ae2 0xd7c25f84c50a56 0xca404284450876)))) (q (q (q (w 0xc0400c832708d2 0xe641cd83d307aa 0x171c2d687d50bfa 0x1a9c35583750816) (w 0x1aea00cc6b30cf2 0x13dc26c89290ffe 0x2163578447096a 0x100435d88230b0d)) (q (w 0xf82118c6af0ffe 0xe641b8823106b2 0xd94042843b0602 0x16b430287690bca) (w 0x102c2e385c90b96 0xe5c35488310032 0xa420b803f0d72 0xc843c940198d6e))) (q (q (w 0x1acc00c8608807f 0x86c29740198052 0x12f41344029842e 0xca605a812e8463) (w 0xe5e1b8846b0989 0x259a234c8f512a1 0xf4c1b8857f08a6 0x25dc19383330d56)) (q (w 0x171c3ea80190eaa 0x1abc18382fe895b 0x1794256840a89b7 0xcbc4b044ad8d72) (w 0x1abc4f188f505fe 0x114c4e988f88a67 0x1aa41cc83010ede 0x106445983710a66))))))) (q (q (q (q (q (q (w 0x171c2d6875509ce 0x9bc3d7453b8816 0xc2c35785c11176 0x56c3cb861484df) (w 0x14ec2f2453d8d5e 0x12b600c86b9095a 0x1abc20c803f0edd 0x14ee2f2803f8616)) (q (w 0x15c600c84ad09ea 0xcd432f8159114d 0x31c46180cf0c62 0x16e44a640cf8142) (w 0xccc4bb45998bca 0x166435585a38bca 0x1d5400c84ad09ea 0x1dbc18384688b33))) (q (q (w 0x23e426b84f7088e 0x171c2e587d50ed2 0x1794205841907a2 0xc1c190876e8817) (w 0x11a620c88c512d6 0x102c35585b98bca 0x642cc84ad0ae2 0x114c17f440b8eaa)) (q (w 0xcbc26d876f095b 0x1ae435785e512ee 0xe0406583aa89b7 0x6426d87548ae3) (w 0x14cc23488f889b7 0x136c3aa84e70832 0x11a62f286b90032 0x1d5427a853b1061)))) (q (q (q (w 0xcf423480190816 0x102e3b285d08033 0xaec28984670539 0x16b43ea86a488d3) (w 0xf5226dc40d0b8e 0xedc208453b8c0e 0x179e3bb84f68b33 0x17441af8551055d)) (q (w 0xccc4b68411061a 0x1aac1fe864707d6 0x181e2f2801907e2 0x25ec20e89ad1261) (w 0x424186835f0036 0x179419983e712da 0x191c1f586070762 0x1aec1f886ab07fa))) (q (q (w 0xc3c1af46078032 0x1976199897e8c2b 0x1aac1f586070bca 0x181e35d801907e2) (w 0x171c2a885ad05e9 0x641f584110ba2 0x19e63e5841085eb 0x21b2303c33d0c0d)) (q (w 0x23ea352c2bb045e 0xe0c4dd479f833e 0x67c18784429047 0x21b6196885290ab) (w 0x168a17ac2f50bc1 0xfc435586af05c2 0x181c25980190d76 0x168e1c5826e8967))))) (q (q (q (q (w 0x181e1ad838b11c1 0x168e2e885510b45 0x1ebc1b1899f00f5 0x27a413789a906e2) (w 0x9be18586b70d5e 0xc2c1d6808f0b81 0x1aec18f850c8d77 0x168c002800904de)) (q (w 0x17442e385510bfa 0x1aa400c83eb0d5e 0x9be2f284110966 0x12e42d1c1af0885) (w 0x122428f89c508a2 0x105c2ed89129137 0xfac357826f1136 0x1aac1f986470966))) (q (q (w 0x9be354830b0032 0x176e049808b1175 0x11cc23a833703a1 0x12244e488d51137) (w 0x10743aa85e1114f 0x12cc355826f0d62 0xec44f4426f8032 0x230e45387549167)) (q (w 0x1aac45988dd883a 0x22cc30448e18032 0x1aa413788e10d66 0xc8c3c9426f8966) (w 0x112c2f347938876 0x23544f284788897 0x1abc1af88f31392 0x179c1a282fe8bcf)))) (q (q (q (w 0x1abc27a84830626 0x12cc28586a70d5a 0x118400c83ed07de 0x16543a74483885e) (w 0x1abc28645958b2e 0x165418984b307d6 0xfbc1f6842f0b5a 0x120c35686a70032)) (q (w 0x9bc1ba85c70bfa 0x120e20886b70d56 0x143618088030731 0x1adc13783750906) (w 0x16cc2f644838d56 0x12cc24188dc8bcf 0x10ea241c6ab0032 0x2732286c44d0a1a))) (q (q (w 0x111421d8199096a 0x13f427b84d710a2 0xe642ca8301062a 0x171c2e585ad0ed2) (w 0x10bc35386ad0822 0xbfa0ccc50d0d72 0x6642f244b5889e 0xfb41f784b307d6)) (q (w 0xdd400c83f30c8e 0x105c35586b704de 0x120c35986090906 0x120e14a85088333) (w 0x270c4ea44f788aa 0x11342f246099392 0x13dc30484170b36 0x230c259459b8032)))))) (q (q (q (q (q (w 0x1ac420e85e10032 0x20c41dc86310b36 0x9bc1ca81990762 0x25ea0ccc4b30d56) (w 0x152400d85c7133a 0xd7c02282af104e 0x1e3c199837f07ce 0x9be185801907d6)) (q (w 0x220c074892b0341 0xd7a157c3e51176 0xbfc19687df054e 0xc2c35782af06fe) (w 0x209c022835e854f 0xbfc010832d0fbe 0x10441d886bb075a 0xc8415385490b8e))) (q (q (w 0x105c44f84450366 0xfac357830b04de 0x9be25981990032 0x66400c83eb0cb9) (w 0xc1c4d742a784de 0x17922cdc2ff055f 0x1ddc0424609854e 0x1ae435b843b089e)) (q (w 0xdc41f0832d0b36 0x641f582a7082e 0xd640cc86090d5e 0xfac0cc837107c2) (w 0x21421d46098032 0xc0428683650d72 0x16b43b483990bca 0x66420885c70b96)))) (q (q (q (w 0xa9c20b826f0d52 0x20c2042c6090d6e 0xa9c04283b10b7e 0x66425986af04de) (w 0xccc46b8472810b 0x21420e84b30332 0x21604286b10bc2 0x1a6a01fc533007d)) (q (w 0x25e412c843b0366 0x15fc26a84cf060e 0xabc47a41998832 0x1652137c4191206) (w 0x23d443042a79006 0x1ae415383130896 0x1aa40cc837104de 0x106445386b5007e))) (q (q (w 0xfac35386ad085e 0x644e483ed07de 0x66625980850d56 0x219426383650afd) (w 0x1d52153c3eb114e 0x21435582a70332 0x17920ccc0190966 0x20c20ccc199067a)) (q (w 0x6642f2826f007e 0x641f584b3010a 0xb843aa403f867a 0xfe357803f0333) (w 0x209c06688cf0cbd 0x3a445d85db0142 0x4ac3b9884484df 0x284067865f0d46))))) (q (q (q (q (w 0xc1441383af019a 0x13541e784d70122 0x18c4137841b099e 0x1ae419680e90ee2) (w 0xf8440b83e50f1e 0x24f41be83b113b6 0x21400c83eb0d5e 0x12ca067c03f0966)) (q (w 0xb8401f80850b72 0xbd401f426f8d5e 0x33c354826f0d62 0x262c0f682ce807f) (w 0x18c428e89c50526 0x139c48188a10a0e 0x1aa41d888310772 0x12cc04280cf007e))) (q (q (w 0x6629e801907d6 0x257201fc3750735 0x3fc09c40858ee2 0x9be1ba8398819f) (w 0x9ba153c4d90fc9 0xe041d342f58602 0x1f64150433d860a 0x12ce27685068897)) (q (w 0x143628c89b70a05 0x15a299c0a5116d 0x3bc1ea434b8696 0x84047816e8a7b) (w 0x165618683ac8aff 0x271a2dcc49f0d91 0xa1c36845bf87e2 0xfc43e789bc8bc3)))) (q (q (q (w 0x191e20c847c8c13 0xeb232ec4a10d99 0x26f234dc30d0f5e 0x127436546ab8f0a) (w 0x1abe25086a28d5b 0x1ac61e0828712e1 0x14b2359c4a50d95 0xb9a35ac0f101ea)) (q (w 0x144235cc283057e 0x93e15f82e7049e 0x836106820f0a51 0x83e15d884f1379) (w 0xafe07980f70a55 0xb9a3a7c3f31285 0x1b22140c2b50502 0x19fa3b9c6cb0946))) (q (q (w 0x1c363800d0016 0x1e1636388908eef 0x1b3425082db0d45 0x21cc1ec48038f0a) (w 0x1643d7481786ea 0x20242a886bd0f56 0x52c20886a30ba2 0xd8c36686170942)) (q (w 0xbfc3ca8361069e 0x198418f83b10d8e 0x1dc35747959006 0x24c1b0867f0d9a) (w 0xf9c3d782ff008a 0x26dc18f83330f1e 0x1e5436146af8d8e 0x22943b046af8d5e))))))))) (q (q (q (q (q (q (q (q (w 0x1e14366479586ea 0x1abc3c2c6cb093a 0x11b623682a28d5f 0x11e2401c07306bd) (w 0x171c3bd4809869e 0x9bc33088278b5a 0x127c1b086cc9063 0x20c436148518d92)) (q (w 0x2584367897f05b6 0x128435189b7069e 0xc2c36083610d9a 0xec4363832f10a2) (w 0x1b1c17f86af0602 0x119c28746af863e 0xf82428c2a11063 0x26da430c3e70126))) (q (q (w 0xb2c28e48738d8e 0x1abe35787849107 0xa9a3c2c1970879 0x1b1c3bb42a78576) (w 0x258420c892e8eef 0x229619182fe9123 0x229e33f87b313a1 0x22ce11b84e909a1)) (q (w 0x1912461c0ed0259 0x8bc260415182a2 0x12fc41e826a91ab 0x140c28484d704ea) (w 0x7a40d1820891af 0xeb20d1c2cf0302 0xba20f4c3a70afe 0x1fac175484f909e)))) (q (q (q (w 0x237604681728fd7 0x8fa470c9e107cd 0x238e26a84cf04b2 0x1352479c37d09a9) (w 0x23d61be84cf04b2 0xdf447a823f09a9 0x23de45482fe91eb 0x6823f5c27b0fd5)) (q (w 0x23fe21d84450366 0x53e15c814f05d1 0x11ca482c09b01c1 0x23da484c47d13ce) (w 0x32431748f79146 0xc2c222462f8c6e 0xd7c18c88e09217 0x245618482fe9227))) (q (q (w 0x11f248fc30b11fd 0xdc426249298666 0x24be11784c29257 0xdba109c2130fd5) (w 0x8bc1334933869a 0x10a444f8718926f 0x22244404939884e 0xe843d748898616)) (q (w 0xbcc21088409277 0x25061858442927b 0x250e191831d0759 0x251600e801f0889) (w 0x24224a6c3090759 0x8444de435d86ba 0x25761c4891c92a3 0x10f24b3c8b106dd))))) (q (q (q (q (w 0x123c2ff496b889a 0x94c21482ad08ea 0x141c45085030f76 0xf6c4d488f892db) (w 0x11d423e851d0856 0x133c26882ad054a 0x229428242a589ce 0xa9411f87bb0316)) (q (w 0x1344267809512da 0xaac11f42a589ce 0x146c1a3825508f6 0x254152848d0a32) (w 0xa9627384d1099e 0xaae23a834908f9 0x1c62156c0b50735 0x11ee17f8721093e))) (q (q (w 0x1b8c33880eb0ca9 0x229605a88b68f77 0x1c9400580070b9d 0x2c0038682916f) (w 0x16da341c00d0dba 0x3433580070016 0xd3c24c496d8cd6 0x104c27d44998972)) (q (w 0x9e18780268827 0x10f24bbc4190889 0x123c23a49878832 0xfcc325498b838e) (w 0x264624484b8931f 0x125a2d8c5b1007d 0x135c34f499386a6 0x146c4c9851c8d3f)))) (q (q (q (w 0xd343ff84069327 0xc8c4834407928e 0x1072483c5050a0e 0x101c28f499f8992) (w 0x269622684b8880f 0x146a4d3c4a30cdd 0x129433749ad8912 0x26c61b682fe935f)) (q (w 0x117a3b2c20b0ec9 0x140628081b90646 0x19a24ddc4a10cbd 0xc6c3b749c387e2) (w 0xd3c4b049c58646 0x19ac17f832f138f 0x115421e49c9860e 0x273e2508670939b))) (q (q (w 0x274e1c183390b6d 0x224225ac48b0969 0x13ac25a845f05f2 0x8d426884e913ab) (w 0x72c4b088ff12da 0x19ac001804f039e 0x1dbc20c84450366 0x6742db41cb9392)) (q (w 0x133c26881d1012a 0x74211ac4e91166 0x25411b85b7033a 0x275411bc4cf09a2) (w 0x79c238896d046a 0x106422281b30cd6 0x11c60e589c90ede 0x22ce0cd82d103a1)))))) (q (q (q (q (q (w 0x275625082e10ce1 0x278e32f89df8cd6 0x13e24f2c3f107a5 0x27942de876904fa) (w 0x278c0ce89d30cd2 0x19dc1b888b30cc2 0x19d426b84eb1222 0x19ac0c38235046e)) (q (w 0x1dbc2238419088a 0x258419381cb1392 0x71c4f141cb88e2 0x11140d981cb12da) (w 0x72e4e4876f0832 0x197c0ce83370b6d 0x111424486710942 0x72c23a847d1392))) (q (q (w 0xb4c11f42358832 0x13444dd81870336 0x19c44e4844509e6 0x8d4155849b030e) (w 0x12b420c81cb08ea 0xaac4e4876f0cd6 0x19ac25a84190396 0x72c23a89c90ede)) (q (w 0x19ac25a419b8832 0x72c23a89c90ede 0x12b448842358832 0x25411c896d091e) (w 0x1dbc22281b30cd6 0x72c15584751392 0x13ca0cdc19b0832 0x126a11bc96d091e)))) (q (q (q (w 0x114c11b818709d6 0x8d40cd84d105fe 0x6cc0e584750556 0x10644e4876f088a) (w 0x9c41d6419b8cd6 0x8d6190845e8397 0x8de1db83b90c85 0x18b2138c3c10c6d)) (q (w 0x25412243c18782 0x1c0a238c2590996 0x15a11bc23704e2 0x66c339427186ae) (w 0x4f609e89d8895b 0x10b421483cd0a05 0x159c2d344b585f6 0x5340ad86108997))) (q (q (w 0x169e246851e8acf 0x101a32fc3451011 0x1f72404c31f11d2 0xd2a3eec2b902a6) (w 0x1bc4f5434b8086 0x17fe00685fe9167 0x24420b6c16d1279 0x20b448349119052)) (q (w 0x12162118484920f 0x1ac249ec3c51309 0xffc15446b182b2 0x1a0e36e86828553) (w 0x462279c4f309a1 0xf924ddc003000a 0xccc48949c987d6 0x10a421584b893a7))))) (q (q (q (q (w 0x10f44bc845e93b3 0x11d4155849a88bf 0x2c00685d493c7 0x1c124f2c729000e) (w 0x11ca4f3c70109b2 0xdd425f44b7896e 0x277627789dc93d3 0x1c005800d02e9)) (q (w 0x340b749eb884e 0x1176190845c93db 0x237a30ac0770c29 0xcdc23e48df86fa) (w 0x247619c891c93df 0x142243bc30110ed 0x13024f9c321063e 0xdc44e449f58bd2))) (q (q (w 0x1f263e4858693ef 0x1a7e1ea869f0a21 0x27e6339819b0cdd 0x27aa4fdc22f04d1) (w 0x18ba145c28b051e 0x177a147c395019a 0x1c74006800b000e 0x3400381708c5f)) (q (w 0x129c252872e93fb 0x2806075864e93ff 0x1412501c44d1335 0x3e45004a0589ce) (w 0x2d405286369403 0x3bc07c8644940f 0x18cc05386c09413 0x1c2e24a07940e)))) (q (q (q (w 0x282e38c800b001a 0x23da45bc00d116d 0xc8c3a648f786fa 0xc7c3a6431d863a) (w 0xc7417f4a0d8632 0x9aa18ec37d1152 0x3ac09e4a0f816a 0x9ec0a282e69423)) (q (w 0xa7c01e81c49427 0xd540914a15853a 0xdd44974355823e 0x13842b985f4925f) (w 0x268a126c24d0466 0x10a428144e189ae 0x2411f4573885a 0x112e22583d69347))) (q (q (w 0x285e3608a071245 0x286637e849d0dfd 0x49250dc9c1092a 0x1be41704a1d87d6) (w 0xfe41fa859c943f 0x23ee0ce88fa87eb 0x652231c4630a1d 0x24dc00b8a1502ee)) (q (w 0x1e1c3f189fb045e 0x2856050812a82ef 0x2352510c1bd0545 0x1bea46ac70113ce) (w 0x157c0ca4a238832 0x157e00b81958a52 0x103a406c1c71019 0xccc4304a2587e2))))))) (q (q (q (q (q (q (w 0x28a629683f4944f 0x1bea515c18709e5 0x128c37e4a2d8946 0x14d629a8584945f) (w 0xaec1f880f90542 0x3d42914a31829a 0x28d622685049467 0xa8407c89130de9)) (q (w 0x1ff4173858b0f0e 0x1dea51bc14d0df2 0x1ff451cc5070762 0xa742c287cb0f7e) (w 0x20542824a3b8576 0x1efc3fe849d0946 0x9ac00a812e947b 0x1e1c15086b50162))) (q (q (w 0x162c1fa85490fc6 0x1f94173883b077e 0x1bdc37587030ffa 0x53415d86c10d0e) (w 0x27360cb89cc947f 0x1e4437f4a418832 0xbfc1a782e108e6 0x1bd419982070ea6)) (q (w 0x1bf40de86f91462 0x121e2aa84869463 0x14440f084af07f2 0x28ec17484d70a1e) (w 0x9e413b858b0c06 0xa743df878704ea 0x5345188701045e 0xaec36086870dee)))) (q (q (q (w 0x1bd2518c667037a 0x3e437f8a3710da 0x1e1c150849d01d2 0x1ff4173858b040e) (w 0x5340de82bb0df2 0x26940f3849890db 0x28de21786ff102a 0xc7c1e682930d11)) (q (w 0x28d447e82230442 0x21b424e86ff146e 0x106c33384610a16 0x1b5c51884d108c2) (w 0x88c1108688879b 0x28b424e86ff146e 0x6f42858a3f09d2 0x28c41e684d708c2))) (q (q (w 0x118a1e6c6d70cce 0x142c38188d513ce 0x10f2231c6c10576 0x1bec40a8a3703fe) (w 0x1274230850b0946 0x1e1c2f5860308c6 0x105c117829d0b06 0x28c423083cd0e02)) (q (w 0x1b5c15d86c1037a 0x1bd407c88bc83ff 0x278a1e6c3270666 0x287c37f87911456) (w 0x287c37f44638a16 0x21b637d849f0f23 0x122c45ec32f08f1 0x1064155859a943f))))) (q (q (q (q (w 0x1bf437c846310da 0x161448d83cc88c7 0xccc37a80f9053e 0x8bc15d841d08fa) (w 0x1ad42ec459b8e02 0xa7c46a8017031a 0x1e1c2fe87b513f6 0x142c34386eb0fc6)) (q (w 0x21b6380822f0576 0xc5c1a184af0bb9 0x161c28781e10722 0x180c17284fb09f2) (w 0x279c436858b0bf2 0x1bdc37587030ffa 0x1b0438082bb0a16 0x15842b281768687))) (q (q (w 0x5c055803d0a56 0x1e1c13389fb053e 0x1efc173858b0fc6 0x1bac11782bb029a) (w 0x166c21787010d0e 0xcc423c41778dfa 0x26cc37a83918916 0x113441c850907e2)) (q (w 0x24ac1f4448b8df2 0x3e423e86f5082a 0x17f414f83cd01d2 0x143a1e6c7870faa) (w 0xba4257877b09c2 0xf342c585c70c06 0xaec0a6848b0dfe 0x5dc13a827b0c6e)))) (q (q (q (w 0x1bf42cd842f0686 0x5de3608701045e 0xd0e0f884630cce 0xd0e1a1849d0f21) (w 0x13142d584dd06f1 0x11ac07c86b50982 0xa7414f80ab0162 0x1f8c3c385fd13f6)) (q (w 0x8bc15d82e70b16 0x61c101849886f3 0x205451a843d09e2 0x5341bc82750ffa) (w 0x1a1c375849d0dfe 0x105c36087010a16 0xde6516842f08c2 0x7fe36b81ff0685))) (q (q (w 0x7fa1a1c38709a9 0x73c23e41ff85b6 0x1814407869e879b 0x3e429a829e88c7) (w 0x11e226ec3f10917 0x11fc37e84e18666 0x14d615d851308d2 0x48c093807f0695)) (q (w 0x8fc0c3825504ae 0x14d41f5882307ce 0x3a42c686050402 0x3ac32680f90dea) (w 0xba42c58787053e 0x8a415d820b029a 0x199a03fc6d703fe 0x6f40bb825786f2)))))) (q (q (q (q (q (w 0x162c3c3829d00fe 0x7c4105814d05d2 0x1b5c15d81ff0452 0xefc514407f8cce) (w 0x11a427e80ab0162 0x1e1c302876904d2 0x162c2c6858f0fc6 0x205438187fd05ce)) (q (w 0x1bac2558499088e 0x142c36086870dee 0x9a637e84a30576 0xd2e075898d053d) (w 0x21ac50943798c9a 0x1b0431b8a0704f6 0x12661b2840088d3 0x6f423e84cd0f1e))) (q (q (w 0x1be412c82531476 0x21d229ac3330452 0x14d411f8095020a 0x28f229ac1ff0dae) (w 0x96412982690386 0x9a637e8229030e 0x9a411f84991045 0x137437a86f90a6a)) (q (w 0x7fc114814d0576 0x271c44842698dae 0x127c37e86fb0666 0x142c13486ff093a) (w 0x53415d84dd0dea 0x1fc36b81ff0452 0x53415d83790cce 0x1b5c0ff82290cce)))) (q (q (q (w 0x5dc0de8a3a80ff 0x90412b825904a6 0x7fc11481f100fe 0x148a03fc6670dae) (w 0x6f410441778162 0x1fe16d807e83ff 0x25f2129c2bd0695 0x261c37d425787e2)) (q (w 0x1bfc24e849f0dfa 0x9a611181b7035e 0xd2e16582cd0d11 0x26421bcc4590dfd) (w 0x1f3c175449988a2 0x147c4ad894689bb 0x123c4064535892a 0x127424f86fd0df6))) (q (q (w 0x158637c85350dfe 0x1ff42b2c4d71085 0x240c28c84b90e06 0x1f544ab84d28b0f) (w 0x1bd417580f90b16 0x98c1f5840304ea 0x1a24275809d0a3a 0x9a41a5820b0442)) (q (w 0x65c20c897884c7 0xd34432459b8df6 0x1134283841b1366 0x1ff450284e71016) (w 0xd2a2d5c6f904ea 0x180e38285dd84d2 0x135c27388450e05 0x1bd420186030a3a))))) (q (q (q (q (w 0x163c2a487690ec2 0x9ec38282eb0b16 0x9a434446038416 0x147c28e81eb09d6) (w 0x180c36041eb8bba 0x162c2a4813c8bbb 0x193415c80eb05c6 0x9ec333820b0bba)) (q (w 0x162c50942e38d82 0xae4075813d0a92 0x1064405845e827b 0x127424f86fd0df6) (w 0x80c13482630dfe 0x199c03f87050dae 0xbfc1b2849684c7 0x1464268834908de))) (q (q (w 0x1e1437d42698df2 0x13e437f84470892 0x145c26387030b0e 0xf9413484d709ce) (w 0x3a407c86f507ce 0x1bfc4c88a2e84d3 0x65c0d986fb093e 0xa8402c81fe8893)) (q (w 0x7fe3c38549025a 0x3e413484030de9 0x162c2c7876903fe 0xd2c22482cd05ce) (w 0x1bfc22a878c84d3 0x9d43fe85ab140a 0x1bf2134c34b04d2 0x10f437d84a30666)))) (q (q (q (w 0x1bd41f383e5098e 0x111c0ff80e901f2 0x1c0c34484f90892 0x147426b84e709d6) (w 0x125e1f5840e88bf 0x16443b487cb08be 0x1584173858b0b1e 0x14741e5894688bf)) (q (w 0x9d43fe84e70a0e 0x9a637c826908be 0x1bf425188b10df5 0x1be4249848905fe) (w 0x166c2d382fe88bf 0x1bfc24e849f0dfa 0x13ac344844908be 0x131e37c851d0a3e))) (q (q (w 0x127424f859b0df9 0x1454344895b0dfe 0xdc4472451589d6 0x1bd407c851509a6) (w 0x131c1f58403128e 0x1be413482b30ac2 0x3e41f386f484d3 0x98c134451581d2)) (q (w 0x1fc38286670dae 0x1b04301866684c7 0x13c19981d284d3 0x145402c86f50412) (w 0x15240ff87b90ec2 0xd2c50984490b16 0x1c1436b82b3059a 0x1b0431b8a0700fe)))))))) (q (q (q (q (q (q (q (w 0x131e2b084c683a7 0x9a403f870503a6 0x1fc31b8667140e 0x1f0c11b41d38dae) (w 0x171c1ea840d06e2 0x1d842a58549101e 0xfac20186f501f2 0x1b5c1318a0703a6)) (q (w 0x74e03f87050cce 0x1bf211bc3f30a79 0x98e24e849f1446 0x46a134c4d10f22) (w 0x14fc2cb809907f6 0x2c411580390a46 0x4b414f82a10156 0x15243c385451172))) (q (q (w 0xefc1de858b0b1a 0x1c0c3fe87e505ce 0x1bac13484d709ce 0xae436086870dee) (w 0x1c1432680db01d6 0x199c0e986d700fe 0x193409e86368133 0x1b5c0e980990cce)) (q (w 0xe3c27240998d82 0xacc28e87048237 0x10c40d4855e827b 0x1ff427c87b513f6) (w 0x8bc34386f70e06 0xad415b86c10e02 0x12744e086fc8353 0x10f40db88150d12)))) (q (q (q (w 0x10540c784350df6 0xa8c01c812c83a7 0x2ac058816d01ea 0x24dc136827904d3) (w 0x13040d484ed03a6 0x17f43b4813d09ae 0x163c2a487e30f0e 0x1c0411787050b16)) (q (w 0x4f615a82b70d82 0x13040e9826904d9 0x15243f187870bfa 0x14220e9c701045e) (w 0x2862134c1b7133a 0x1a22110c2211382 0x74c2e3822104d2 0x9e428e84d709da))) (q (q (w 0x4f417582750ffa 0x82c38281f10d82 0x4f615a82b70566 0xe5c37e41d38cce) (w 0x145437a833307ca 0x88614e80e901f2 0x162c3c385fd053e 0x199c0e9820b05d2)) (q (w 0x74e3608701045e 0xd2c28b84590971 0xec427b868884d3 0x1bf437d877b1382) (w 0x7fa1cbc49d093e 0x8bc3c385fd0442 0xe5c1bc41ff8e02 0xb9c13a87fd0a0a))))) (q (q (q (q (w 0x11240ff858b0b8e 0x1b04441851d0696 0xdc41f286f483ff 0xa7c26180e901f2) (w 0x117a110c7870bfa 0x147c29a86890892 0x13b41cb86ff04d2 0x162c2e382e70ffa)) (q (w 0x1be40ff84d70442 0x1c04117807f0e0a 0x21220ffc6d70d82 0x13e42ec85f9031a) (w 0x1ff417584b10052 0x127434386f70e06 0x127c0c64221893e 0x117c2ad86ff093a))) (q (q (w 0x1a240d284490a52 0x1da426081a909da 0x162c2c787e30bfa 0x8bc0f886870dee) (w 0xad415b86c10e02 0x69c0ca41a989ae 0x8bc3da89fb002e 0x145200bc2b5056e)) (q (w 0x111c151843b06b2 0x17e426084f908d6 0x15dc3f185810bd2 0x105c25186fb002e) (w 0xbac37f84890dfa 0x1bdc38187fd0442 0x1b04380822f0d0e 0x147426b851f056a)))) (q (q (q (w 0x26cc27b40178566 0x127c37e86fb0b4e 0x112422f86ff093a 0x6a400b84ed0d12) (w 0xacc28e851f1436 0x7c436b86f903fe 0x142200bc07f0e0a 0xa5424984591366)) (q (w 0x1b5c0e98016832b 0x5e04c866700fe 0x16c37e849d043d 0x15540b684750ad6) (w 0x147c16781d503ca 0x5b620a86870dee 0x1be40ca84950d11 0x69e2ec818c832b))) (q (q (w 0x1bfc24e849f0052 0x13b4260816d032a 0x2ac0588a3909ae 0x9d43fe827904ee) (w 0xb9c17488b9025a 0x1c140f886870dee 0x160c2f587cb00fe 0x16142a787870b16)) (q (w 0x1b04380822f053e 0x1b5c32682b901d6 0x264333801702db 0x19340f581d2802f) (w 0x162c3c3829f01d6 0x199c382820b05d2 0x208c165823e8353 0xa7c07c86f5098e)))))) (q (q (q (q (q (w 0x1ff4173858b0f0e 0x8a403f87050dae 0x1bfc13184ce83a7 0xb2c11f8195012a) (w 0x74c27389030a3a 0x65603f870503fe 0x9d43fe84e71471 0x1e1c3e5858b05ce)) (q (w 0x5b4075829f0b0a 0x1b5c0d481950c9a 0x8a4333807f0e0a 0x58c138416d802e) (w 0x96409181270a42 0x240488087030e 0x9c20cac2470482 0x48c093816303de))) (q (q (w 0x238c0048091010e 0x147428f84c908e2 0xacc15c864d032a 0x1c1436b801702da) (w 0x264380401780fe 0x1b0436b8229045e 0x5b623486668133 0x65607585e31421)) (q (w 0x199c50382e30279 0x5b415c864d0c6e 0xacc2638704827b 0x4f40b682b90c9a) (w 0x1b5c03f8099002e 0x285c07483e4827b 0x15ec2a787610dea 0x17a426b84c306e2)))) (q (q (q (w 0x1b0450389fb0aee 0x4f4380851d0dae 0x18dc13d816d0566 0x1fc38286c1002e) (w 0x1bd200bc0990cce 0xfac33384030916 0x5b607585fa827b 0x2ac05880350a45)) (q (w 0x14a407588b9025a 0x151c2a7811d03be 0x9e413b829f0b0a 0x1bdc37582e905ce) (w 0x3ac1f586c10d0e 0x199c09e864d02da 0xa8c3ec890c806b 0x2c429180390076))) (q (q (w 0x3e4095812d0156 0x10341b983c28077 0x152440785c707aa 0x1cb4380803b0a96) (w 0xf2c29481790b52 0x9d43fe827d04f2 0x1b0434386f70dd6 0x36e07c831301b6)) (q (w 0x86c30e836d0dfd 0x1bac01d85290432 0xbac3e886870dee 0x251c37a87cf01b6) (w 0xae415a864d0806 0x1b0437c8035056e 0x25f201ac3eb0cce 0x100c37a803b81f2))))) (q (q (q (q (w 0xae40ca40db87d6 0x18dc50380db0c9a 0x1b5c04c8017006a 0x199c03f87050d82) (w 0x5e16d8667029a 0x219201ac0e91441 0x139c28e407f89ae 0x162c3c388708133)) (q (w 0x4f63a9893281b7 0x5da0b6c0f11465 0x156c0c640ab8156 0x128417086fe82ef) (w 0x6a635481958df2 0x46c2624017802e 0x156c2fa818d0982 0xa9208dc5290a5e))) (q (q (w 0x25411f41d38832 0x7ae503866683bf 0x7be1f880f908c5 0x11f442d804b1225) (w 0x87e199890903ff 0x7be07c87ed03dd 0x1aa2110c36b1361 0x251a11fc01705ae)) (q (w 0x1cb450280990646 0x6560ca823e848f 0x13e427e839309c5 0x98e1b68948847f) (w 0xa4422983cb0a11 0x1ea4415872e84d3 0xa9613e82e684e3 0x1c4a171c27d0c91)))) (q (q (q (w 0x177a191c74b07e2 0x19521a5c5c50946 0x19521b6c653093a 0x128c39e4373893e) (w 0xe5e3ab812c86f3 0xbb617682f1073d 0x621dec49d0e1d 0x86417543c38d66)) (q (w 0x129c00c43cb84f2 0x19c40cd877c886b 0x129400c419b9032 0x2d43fd88e68893) (w 0x162c05a852488bf 0x11a61f8851088c7 0x11e2235c05f0f89 0x16b415644718922))) (q (q (w 0x11ae108846a8917 0x110a018c3250061 0x1784319432588aa 0x2a43164491909a) (w 0x62260c395140e 0x2c4fe44c385ae 0x13b41498506898f 0x139624688bc89c7)) (q (w 0x19ba288c67b08e5 0x128425286710912 0x145e41487248a2b 0x185a290c725116d) (w 0x2262292c62b04fa 0xce423c453587d6 0x151e4e186768a7f 0x157e32a82c30e89))))))) (q (q (q (q (q (q (w 0x162c15081f505d1 0x7d62a585490b02 0x15861db827d12e1 0x83a2b5c9f90cd9) (w 0x7d43d581f903f6 0x213a107c2bb01f2 0x4b40fdc1f903f6 0xae40fa458783ea)) (q (w 0x16a622685088b37 0x16ae37a80b50d85 0x53417587e9141d 0x15340fb85788bb3) (w 0x25f22bcc12f104a 0x67c01345dd8142 0x9e01580c300d6 0x17922f0c0550249))) (q (q (w 0x1af22f1c7550832 0xb342f045f981f2 0x27416581228bc3 0x166e2cd812c813b) (w 0x17ee0a9815b0c1d 0x180e13e83b709f9 0x2792171c2e30cb1 0x174a30ec77704fa)) (q (w 0x18de0058007001a 0x193611783750989 0x1a5c38f86f30f15 0x1a1e3f385ee8cf7) (w 0x3ee07d80fd0a55 0xd0a07ec3b105e9 0x230a17ac5ff001a 0x183a34fc3f30fa2)))) (q (q (q (w 0xd0a307c1410296 0x54430846a98bfe 0x50445c41518c1e 0x5340ac862c8c1f) (w 0x344f586a88d83 0x2c003868c8d53 0x1c8431b468d801a 0x1a36384868c8c6f)) (q (w 0x55e0a581570c59 0x55c30881470c19 0x1bd6199890882af 0x1bee07480591225) (w 0x226a2ffc5ff1015 0x3e438a46fd8912 0x1e4c1d647038dd2 0x32c06881748e5f))) (q (q (w 0xc2c49c872e8ef7 0x1e1611a889e8e5f 0xeb2397c42f0e5d 0x1c4f6478b8616) (w 0xc6c1e740078016 0x241a005c3ab075e 0xc2c3d7431b89ce 0x1e364c786d8879f)) (q (w 0x1bfa3c8c17108f9 0x1b5a3c9c63f0772 0xa3a3d4c6350772 0x10a418e428f8182) (w 0x130613284c0863b 0x121a3d7c18713b9 0x52423544878846 0x94e0a0825288d7))))) (q (q (q (q (w 0x1a7a0b5c16b1129 0x79c26341418282 0xbb617686ea83cf 0x1cda34fc3b70dad) (w 0x1c1236bc73f0946 0x128c36f4705876e 0x128c38647b98dc2 0x17c31247cf8e16)) (q (w 0x242c0d987848fcf 0xdf41f041b3913e 0x1fa6075829e8f0b 0x6f414e47ed857a) (w 0x1a241db89e48ff7 0x1d0c1db86fe8ffb 0x1a7e34f86e6901b 0x20565048a010cd1))) (q (q (w 0x278a0a5c14b0821 0x127c2e2482982e2 0x1bc424248438ba6 0x1f1c23444858d26) (w 0x24b443047c787e2 0x41c2b448458666 0xdc41f588ea9093 0x32426c3e907ce)) (q (w 0x251c2f081230596 0x3604d802d005e 0x1f2016c9ef04e1 0x17442e585930ed2) (w 0x534322407d8822 0x100c1f2412382a6 0x21ae0a6866c8bc3 0x1d52436c14d0b6d)))) (q (q (q (w 0x8ec4e8489585ae 0x22de4ff80189133 0x129c36f48bd85ae 0x129c38c82e09187) (w 0x217427948d58032 0x5d40b8817f02e6 0xb5c46a889489e7 0x239634287aa91ab)) (q (w 0x19b2475c4a70b89 0x1d942e84907934e 0x24404984d48ecb 0x56c0ac860c9257) (w 0x24b647580188c1b 0x2382499c14d0cd5 0xc3c20e49498666 0xc19988591212))) (q (q (w 0x141c5888a92af 0x181e00286069117 0x1334221850104e5 0xe0426a44cd9216) (w 0x244ae49718476 0x26361a4897e92bb 0x1aec0f481751215 0xcd44ae41e98616)) (q (w 0x7ae26081ea8d77 0x1212260c6ad0d99 0x1c409c44818902 0x5d40be8828890b) (w 0x20a608889688d5b 0x174a3a6c9150e99 0x174a085c10b021e 0x1c8417f410f80e2)))))) (q (q (q (q (q (w 0x25761a78472922b 0x1c3234cc2f30d31 0xaec22543bd877a 0x18f424e863e8897) (w 0x7c00d83ac92d3 0xf5607c83d4803f 0x1c722ddc7610b76 0x56c3124991893a)) (q (w 0x26c60a68668934f 0x130a4e1c14d0cdd 0x2943ac49c7841e 0x172420749d19426) (w 0x7be2c081ee93bb 0x1f5e0a687d71219 0x11e24f2c2db0031 0x80400c49e783a2))) (q (q (w 0x53445f890c93db 0x614214899a917f 0x23426a490d884e 0x22c24f7c3ab11c6) (w 0x1fc409541cb8396 0x256e244895a8fe3 0x22e211fc5f5047d 0x1ce22fac2b91232)) (q (w 0x27f62508919894a 0x1b82508ca09053d 0x65c19247b18f62 0xc960a98654832f) (w 0x101a50bc14d0cc1 0x27ac2ff4a198912 0x1640c782088bff 0xbac097826b0416)))) (q (q (q (w 0x8262c985510afa 0x7ae50381eb0cc1 0xbd647c84e905e9 0x14f2274c7f7073d) (w 0x17c097453d8fb2 0x19c4d481e88fef 0x7a247cc88106c6 0x26e43a44a07803e)) (q (w 0x9742784a1b8b26 0xa5a278c8fd0b52 0xe5c0a7425d84ba 0x58c482429781d6) (w 0x3460688594872f 0x4b2093c089024d 0xdfc45d459581d6 0x374041812a91fb))) (q (q (w 0x12843a040838146 0xb6c35b83690147 0x534339815b0c52 0x288605186b6920b) (w 0x288e02981010241 0x1cea514c551025d 0x1dc2e74a2b894a 0x28be2fe84c4945b)) (q (w 0x171a19dc33b06bd 0x96c28e4a2f945e 0xe7a518c4ed0a0e 0x3e422f45e78bce) (w 0x49c1f24a33845e 0xfac1e94127820a 0x27d64fa85ae946b 0x6251bc22f04d9))))) (q (q (q (q (w 0x6d420b4a398f82 0x6d622c881311da 0xb8222cc0f911c9 0x2764170442d885a) (w 0xda42b382e90416 0x103c2e885930566 0xb82472c3690ace 0xb82472c8e5100a)) (q (w 0x239647283eb0fe6 0xfac159815b1329 0x1fcc402862113b2 0x1faa476c36905c2) (w 0x27423f5c0a5028a 0x132c0e24995828a 0x10419f81c58656 0xa7c1ea83d903b2))) (q (q (w 0x17b429b891b0546 0x10607c84c50bde 0x620ecc1451155 0xb54333432b85a6) (w 0x1032265c14d032a 0x1d9c096466787e2 0x274604d81208ecf 0x142200bc2d3002d)) (q (w 0x1cb212ec50304ba 0x13b44c945039366 0x5c0d44993830e 0x144c23283d6802f) (w 0x22c41c189348353 0x1ea232c8e107d2 0x23fc0ba810d0f2e 0x11961af890d08ca)))) (q (q (w 0x7449ac8b105fd 0x24341a6835f08ca 0x23841b285e288cb 0x1194001804511fe) (w 0x1672232c35f121a 0x1b322cec3b3076a 0x128c36545b98b72 0x7741288840921b)) (q (w 0x20c06e81ad0022 0x4609780df05d6 0x18da041c13f0c01 0x18da06ec2c5058e) (w 0x6fc289051a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073959),(5,1117010919181975702),(6,5132014178744612506526785484234889),(7,657604719695413264),(8,239478555724302879372056972772533142516733427998441482),(11,14362787926),(12,1425454),(15,118761685377159),(19,1040432129505370247),(20,15089945614031377539106),(22,1080990369574109323),(24,1049431081818857606),(26,1414224301640867890),(29,3394610769566388969494),(31,12618090910408166268950),(32,2332739577330310856679650824142879),(62,544997683224838176),(63,1139543212648267893),(65,1441184320109928477),(66,8412683683694915084441),(76,1139547611231649980),(78,76472675473257231524511897),(81,133057014022191),(85,117570471175457090184601610),(103,5903674262249538740366),(104,118761685704839),(109,11843327642267988451354),(110,9335133469124001595504),(111,8855270421928506237040),(125,122407096840672632358789126),(126,12618550336945597931607),(133,8855279415932480438384),(135,8855153307995283177584),(141,4125806661722910743014263376384913609589063714),(145,10604478497),(147,8117553784115227156620),(154,132506923581645),(158,1080985420160958606),(160,50029859676174),(165,193519952322577),(167,1441184319573041169),(168,86871888756769),(171,86871620321313),(181,2028404386284037923462673126735878),(182,117570471193471488694116358),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,213862125977699),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(198,194620672491619),(202,14362820694),(203,1121523314097250473),(204,15436906670),(205,133606770196510),(208,819750800968704134),(209,38219138714800128892264596842663231622),(211,224307486441571),(212,940939006552453628518105317402),(217,1117024664487215319),(218,9335174030110903435433),(226,32039338462682140754927626),(229,8523368657784315363511),(232,837765199746654346),(233,9335174031210683621558),(236,1288077324264357913),(239,950361788171845811),(241,797232803033186448),(243,1067478468093370536),(244,1040450275607920774),(245,963870386419859479),(247,126039482375444899532595231),(250,10588701346725672255514),(253,2213875027063832002575),(255,8670996659618042167435),(260,1072108970797892674968132771862),(262,14315123789751940145186),(263,4612095878432226017311),(265,34154183757651457591156758),(271,8670996659618042036398),(272,16175104145),(280,93696068076206599713513494),(281,11289920813158069854226),(282,136355549880488),(283,1558295504352665629),(287,1010272715659251607974130942004),(288,1089973376620331187),(289,1089971177462849682),(290,1089973376486105234),(291,76473745663674069051441309),(294,36272091640008663909163026),(295,14020966716625668972576),(297,562982392370028573),(299,4612095863587745251350),(302,9187523502580377649304),(304,1139547061408858332),(305,76473450484243692306800785),(308,1121523314298642585),(311,12618090910408166268998),(312,16108044518),(320,1441184319908610073),(325,1121521114201645228),(327,968361341193633816),(331,17833426870879088896253966),(338,1441218405239021600),(339,37783396492985339040170016),(340,1139539913039519931),(341,129207784546474),(342,12617969311018801094687),(343,136904701657289),(351,122407096840658888262115334),(356,1139544860908806301),(368,1974500),(369,1116992773615460380),(370,1441220604195176496),(374,188030850195478),(378,616567590220394196610598666408),(379,14794739153262386675778),(385,1468229558448218118),(397,76473745663680668939780263),(398,1094502817254269082),(401,1135043460169924701),(402,131951865233441),(404,10551929453568162258958),(405,1531950),(413,1053962172860842122),(414,1094493471136882835),(417,8966135553199758000274),(421,1053968766440915078),(426,7564011834922329391252),(430,71032730726999372837544074),(438,131957100085276),(441,131951865159708),(444,136355146301543),(445,12470512453668838203410),(456,1085496717511073962),(459,65288783368158364753354897),(468,68916704763853643288092819),(477,13872496542762007986201),(478,131957100593242),(480,711652312129151006),(481,128655075688502),(485,1441182120080048145),(486,1058470170803429515),(487,1040456872812535950),(490,12765561280206010277919),(506,15053106169082238533698),(512,1026942225773822109),(515,1139540463399272636),(517,194067560792096),(521,4464634533977927385120),(523,16242262243),(525,15705358563),(526,16242229475),(527,391851652568793113),(534,2007281),(538,1425511),(548,1425515),(549,37782326473734976247775258),(556,27506087995559712257204238),(558,131957033582760),(559,26296202859679909463449626),(561,11843201539279130345503),(562,601708682713224838397793058990),(564,1711436585662898236),(565,270241818246037521),(566,11585037204685372932122),(568,1058458625931321514),(571,1058470171004756141),(573,131956832043208),(576,579393721486876025016562384936),(577,1121523865060974745),(578,720663361889681547),(579,277331515939561726010775109666),(581,15237406969485557424159),(584,136351656902713),(587,23624130592),(588,9335137998015349260457),(589,1135039063399170220),(596,4612231017211802386520),(598,1058472916629209118),(601,1139547609419415733),(602,136904567341208),(603,1085496717980811441),(608,131957100298294),(609,1499182),(611,1026919682631098536),(613,14362001441),(614,40380168722265586348964987512863113366),(621,19109802627393729415829663466138124320),(622,50581293367328),(624,129758144454826),(625,1139547609419391129),(626,139103993176234),(628,1292580927314640918),(631,136355885498548),(632,9298280542513911357656),(633,74962367019223544285446278),(635,1121523315305160857),(640,131957033476281),(641,76473745663674070125183129),(646,9335174031760506552548),(648,1062978719978373320),(650,1139541008456212510),(651,15369650290),(656,1089970077414260850),(657,14351864145614343323654),(658,1116992772810154000),(659,14499438098204019736582),(660,14315123789751604543522),(661,14942159955973048975366),(662,15089733908562725388294),(663,15089887040847405711394),(664,3449143),(665,16926990841650492131713038),(666,139104059367485),(667,3547451),(668,37782916774058281973399612),(669,27808651527870649867649038),(670,11621863147636018077725),(671,1062978719373934731),(672,3514649),(673,3547417),(674,3416349),(675,1135026963468754974),(676,3383583),(679,3514655),(680,3547423),(681,2271877479334687806636249575604240),(682,14647165183078376472610),(683,14794739135668052885538),(684,1783487032204247086),(685,3187043),(686,990912324880752787),(687,1135039057962598461),(688,4464526444836212367392),(689,2150183021712667094620374800023562),(690,1693488165703065656),(691,10604380193),(692,8412701696994047139994),(693,711631420401696798),(694,282280554095039643588122443794),(696,1094493471136735379),(697,16711983320),(698,2892087),(700,16926990828139693249576974),(702,3547447),(703,116009685147786),(704,3416379),(707,2213875027063832043546),(708,80273610948675),(713,3547457),(714,10551803340134145040398),(715,14315123807345938333762),(716,193522167373856),(717,17833389977390941477224462),(718,15052993573043837698114),(719,3318099),(721,1044962120431968425),(722,990463861641951598581708914770),(723,1139539913106628796),(724,1121528813870317752),(725,8043744286519219970071),(726,3383639),(728,34760011924706101771370518),(729,3514711),(731,711649014735487006),(732,131956831862838),(733,27808651527885493341773846),(735,4612095894375950057504),(736,127008090284242),(738,1035908187906162790),(742,1589839395187032124),(743,1089951383434608754),(745,1080944184179867760),(746,1116972981198831736),(747,1540278906819895321),(748,3209985700644386029599),(749,127008022683795),(750,680094123415560218),(751,1053922586415644778),(752,1139531116342124698),(753,133606770761902),(754,16108044462),(755,1670883296013762582),(756,3416435),(757,3449203),(761,2515308503280075497729613917339700),(762,2176968019871126495254),(763,11585118278274758623261),(764,6863008500583537827867),(765,10470162465),(766,3383667),(767,76473745663674068514472104),(768,1441184320109936669),(769,1693419987324821559),(770,3416445),(771,1089990971020664967),(772,562999985160192032),(773,1418702609883824188),(774,10201727009),(775,1288061931101593622),(777,1950089428668399638),(778,127007150432391),(782,9150404814659709632569),(791,1053941280395296874),(795,1080962878159519856),(803,1094503917571096746),(806,111829881506892948957519927),(814,131953609588783),(815,15772262570),(819,1585335794418778144),(828,28790423584),(829,594245071879327059109264850984),(831,819735405792378934),(833,837768498281513018),(834,1292583126337929242),(835,203963433877536),(836,963869287847886934),(838,981883686357368922),(840,9335151511563212128460),(842,119861130453143),(844,32040297801453765893636102),(845,1026938922607952007),(847,1117010367815032890),(848,1135006073687965820),(850,37783174879837282938126358),(852,73450656238788712510881960),(853,37782916774041237999452192),(854,9298240006262598221958),(855,14564114486),(856,66526627987481),(857,128655074705455),(858,123615100291544634567647238),(860,1441220608355901472),(861,1089991520709730443),(864,10604445729),(875,138554170458236),(890,8670987648568281907338),(893,1026941125119926287),(894,76473450479738993033724076),(897,9298140900131283918875),(898,1135024762164027481),(918,1139547611231617208),(919,9150666051479267893398),(934,73450766964291902237237452),(935,409875948562153501),(936,15302598860),(937,13557637262),(938,16108011694),(939,2629919),(940,1445673074652561430),(941,1117019161626460249),(942,157783945510944),(943,1117024659184681049),(944,10551947470165694996502),(945,6420237140058287759494),(946,194075681030176),(947,2066251526631850197006),(948,3449209),(949,207261968826400),(950,16644776088),(951,1094503917638443206),(952,1026940026482163865),(953,128658296979510),(954,1544752266454679566),(955,819754099772031030),(956,544999332492279840),(957,1022435325195247754),(958,126454441320478),(959,8486484160886587252763),(960,19260964896),(961,12618482721376321060879),(962,1094495670428688586),(963,3383611),(964,1589803657770450970),(965,127008090284182),(966,981886983817895994),(967,129207382008018),(968,8670987639219748421766),(969,1080981568514555993),(970,284753715345052498618726211606),(971,1867921),(972,136354877866097),(973,136355549855864),(974,1080983767806247005),(975,127008761110663),(976,86441553801713007995387935),(977,1080949679992578107),(978,131956831895610),(979,1040450275608043655),(980,963872585039945786),(981,10551947470165694996494),(982,1288079525166702606),(983,9335169527061702738093),(984,131957100331066),(985,1094477525801844870),(986,1396182408629731366),(987,14430052502),(988,128658297012282),(989,8855274911783164182555),(990,2629947),(991,4611951761595084128287),(992,1044962122311065775),(993,1139547611231568050),(994,2213825479221526577166),(995,4612208486017848016928),(996,13688047119174080364604),(997,3514721),(998,2892097),(999,128658297274458),(1000,19260997664),(1001,3121473),(1002,3383643),(1003,414381198463688735),(1004,2842939),(1005,2580767),(1006,50581494693917),(1007,139102919434394),(1008,414379548256632864),(1009,3383607),(1010,4464634531777025081376),(1011,8633724803119682150415),(1012,11584825526706189361181),(1013,247724370334834713),(1014,11585118260681968443421),(1015,2810167),(1016,16926990787607296603275286),(1017,16980418780),(1018,3449175),(1019,10551749296938616537105),(1020,1089992070801309901),(1021,1414224295265525810),(1022,9150548929847785488473),(1023,1139536064883155144),(1024,1117010367546597430),(1025,111063963394187),(1026,16980418748),(1027,16309330098),(1028,139103523512508),(1029,1139547611231699122),(1030,1117024663345430617),(1031,3416411),(1032,2842967),(1033,1139547611231748312),(1034,981871590654828571),(1035,470969905621178990970151087914569603039238),(1036,131957100101662),(1037,8486484121853924925523),(1038,138548934582331),(1039,1035930179346415677),(1040,1089973374874959933),(1041,1094495670428213395),(1042,2066251526631850164238),(1043,23019061279),(1044,1058466873409265803),(1045,16108044391),(1046,16711983288),(1047,1080983220869267598),(1048,14020088509751536091179),(1049,129206173802669),(1050,138554573168812),(1051,1441182670238515217),(1052,75264524642054433703165984),(1053,4612208486565724749856),(1054,3039543),(1055,118211057139847),(1057,1080990364205138054),(1058,9298240006267967594643),(1059,9298275992726473170974),(1060,8412701696994047139979),(1061,1117021357562339383),(1062,66196141802109452939427862),(1063,2213875027614258954266),(1064,940929335145937252125610827802),(1065,16175104204),(1066,127558852468871),(1067,129207784136843),(1068,129207314727054),(1069,129207784038539),(1070,1139543212648317098),(1071,1666466560019808306),(1072,120960977551507),(1073,139102985822269),(1074,1139544862318485724),(1075,13651108582383788974135),(1076,9335079442422691348680),(1077,126454441230369),(1078,711649014735487009),(1079,139104060407989),(1080,11585073225236054728730),(1081,121510598983734),(1082,129207314825370),(1083,1040455769877454919),(1084,131953073455153),(1085,131951059410991),(1086,118761685852310),(1087,1094495120404332698),(1088,127008023068814),(1089,1139544860908757149),(1090,125358755643542),(1091,125359158386838),(1092,1040456872677785742),(1093,1089990971020722311),(1094,125358889861319),(1095,111063963263111),(1096,76171292834334579537576138),(1097,111063963394207),(1098,16108011703),(1099,1135044011537268952),(1100,1094498968963309715),(1101,8707921672960638042284),(1102,1094495120471548054),(1103,127558852821207),(1104,136905573990569),(1105,118211594494102),(1106,26296202859679909463449614),(1107,601707171482019217629267410998),(1108,120410617782426),(1109,10551929440923711389721),(1110,396334361475235854),(1111,1418651476888338446),(1112,15503794342),(1113,80274080784430),(1114,1292566082363932698),(1115,15705358510),(1116,10551803340134145040406),(1117,127008023134358),(1118,15705358519),(1119,3394610785512126373919),(1120,3394610785512663023642),(1121,126456319918127),(1122,1139539913509396685),(1123,139103993348301),(1124,1396214294534086678),(1125,16926990841650492131721238),(1126,26599578134303431016497166),(1127,396334361475235862),(1128,1085494518957400233),(1129,3247018787734728949785),(1130,1884343),(1131,5050894460773731803735194545209366),(1132,111063963263115),(1133,27649605664),(1134,98416425255046),(1135,1094495120471548039),(1136,1026941125121343642),(1137,8966135548799832473746),(1138,16980517022),(1139,10551929453568162258970),(1140,15906668744),(1141,1035908187906162735),(1142,2072817),(1143,1121523315976364201),(1144,1121529913046130869),(1145,1094498968963571890),(1146,73450582456316567458594962),(1147,8966144560948835467414),(1148,75264155693711646035943558),(1149,127008761045127),(1150,1040451924875460755),(1151,8523413684433464967302),(1152,1414199006430904362),(1153,1139547611231781084),(1154,16241279009),(1155,128658296782878),(1156,8670987639222433071242),(1157,127008761372838),(1158,128655075106870),(1159,1058466873409683661),(1160,1135043461848514770),(1161,1026941125120966798),(1162,131955087179888),(1163,1292583676697788442),(1164,131957099724847),(1165,3514715),(1166,1058466323049701515),(1167,8523413693779313803398),(1168,11437373169657520209951),(1169,284744042757759830836367278102),(1170,1085464828653699240),(1171,4464580488581496635424),(1172,129207784661162),(1173,133605830647955),(1174,1035923581605855366),(1175,111829918476942290041921591),(1176,9298240006267967594700),(1177,15369224225),(1178,127008895500454),(1179,11437499272096421175334),(1180,15369691238),(1181,1026940026482221198),(1182,1121529362753708233),(1183,120960977551387),(1184,127558852731046),(1185,128107534688406),(1186,127008760782983),(1187,1139536064882999453),(1188,1058471271456112794),(1189,1666456664415027250),(1190,1040450275608436886),(1191,1558357077675171922),(1192,11806479189566281744401),(1193,1089990971088363718),(1194,8929264583050610270409),(1195,73148683042790293212610695),(1196,1121523315976626377),(1197,1139543212648112304),(1198,129207784546506),(1199,76171477315286115515400402),(1200,1094504467595583690),(1201,1044962120432017577),(1202,1044962121573015718),(1203,1080990917853495440),(1204,131957100052504),(1205,1121528813870399654),(1206,810742502202261534),(1207,4612208486567603830816),(1208,1094498968694874259),(1209,1540347076943732806),(1210,14905428604010761609222),(1211,1094503917571063974),(1212,127008761258150),(1213,1040450275608019079),(1214,414348759984717846),(1215,1089992070801309898),(1216,14564376728),(1217,1860102650487038022),(1218,1089990971088363721),(1219,1094503917638443174),(1220,9335169527061703000269),(1221,1139539913509036205),(1222,8929291605748087439565),(1223,837755298839748666),(1224,15705350257),(1225,9335174029561348718773),(1226,270246216292581401),(1227,563009333223718944),(1228,563009331008897053),(1229,8560329705972183711912),(1230,23624097824),(1231,134705611301043),(1232,1121523315238314134),(1233,837769598330101899),(1234,1121528814205984944),(1235,128652524994593),(1236,1121521666105204940),(1237,1139539913106604205),(1238,1139544862318485692),(1239,128653464035358),(1240,119857371365409),(1241,1121521666105114777),(1242,76171514204273961842016477),(1243,15302631641),(1244,1441220604195176480),(1245,837756402579759239),(1246,1441220604195110944),(1247,1139539913106481325),(1248,1139539913106366621),(1249,128653464518689),(1250,1094503917571219657),(1251,6752071330962855952415),(1252,120410617364573),(1253,117269494126185788209430562),(1254,1121523315976298665),(1255,131951998918686),(1256,66496823744058005826723980),(1257,1058471271455735950),(1258,125354929152030),(1259,21542666272),(1260,16175112368),(1261,76473745663674071132086487),(1262,27918041120),(1263,10603585566),(1264,15302631624),(1265,9298240006267967209642),(1266,1302574),(1267,71335294236807155785498762),(1268,13651113095330339184727),(1269,124806650757288),(1270,11879669806),(1271,73450582442805770187129014),(1272,921139219441970303187357958226),(1273,16711753912),(1274,1544798451580813362),(1275,120406858768467),(1276,1040418382992457758),(1277,11437499272096421175318),(1278,16108044335),(1279,15705358383),(1280,981870484633411611),(1281,75264524642109965081100456),(1282,1139547611231748280),(1283,1040450275607961738),(1284,711654509138894875),(1285,1035926881885814886),(1286,133605361377481),(1287,11437373169657520111647),(1288,94906506713487256108621874),(1289,1441184869798633497),(1290,1288112508703596570),(1291,100066161770529),(1292,9335137998015148130492),(1293,130875518222230543722283040),(1294,6936696433977169379421),(1295,132506923409578),(1296,133057014513778),(1297,66496823753066854013345931),(1298,193522435842080),(1299,129207382007955),(1300,1950076232918024206),(1301,133056611369007),(1302,8929012341884159344754),(1303,1589833896957722674),(1304,1139547609688113333),(1305,284753715308032908034016804895),(1306,1558366973212639306),(1307,11437499272096353927190),(1308,1044962122311065646),(1312,9187573052624927580329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a008c01105cd 0x127c38541ad8eb2 0xe742d5866883bb 0x9f4373425184de) (w 0x19cc482832884df 0x3e437142898d9e 0x20c414e428d8e1e 0x1fb2162c5810c0a)) (q (w 0x1fbc4fd42c78fb6 0x1d6616d8a20873b 0x1d6424484f504c1 0x20c618c89e084c3) (w 0x100c32088210d61 0xfac1d689530182 0x1c9416a82611062 0x164c41b86288d63))) (q (q (w 0xedc20685d10442 0x9841f586b10e02 0xb6c00c89050e4a 0x1d6416c86cf04fa) (w 0x98616d80191456 0x1c4408183330ad1 0x1c941fe83f10cae 0x195e482840e8207)) (q (w 0x195c081c3650205 0x164425287cb0e76 0x241413087491372 0xb5437282db0032) (w 0x1d6416c86cf04fa 0xb6c515801884c3 0x17444328a1a8caf 0x26dc3bc841109ae)))) (q (q (q (w 0x1b9448283b10e4a 0xb64367827d05aa 0x98632b82610eb2 0x1ccc39d81031071) (w 0x1d2415d84a7094a 0x1b9416d8019120a 0x23b4130874705aa 0x147c0f284748207)) (q (w 0x6408180a283cb 0xf1c1d6410385b6 0x2d405287010c82 0xb5c367803b0142) (w 0x127c35b8733060e 0x251c20187110942 0x1c9441082bb0e92 0x1b940818673120a))) (q (q (w 0x2224380403b87d6 0x1eac3d080a100b2 0x19cc48287250ec2 0x26dc50342618206) (w 0x195e18588811006 0x1c0447386fb0511 0x98438883330cae 0x1ccc2a482d70d9e)) (q (w 0x127c2c586b70e76 0xec17484a1093a 0x40c33989050e4a 0x13a4095403b8dca) (w 0x3a41b883010513 0x195e1f383e106be 0x1ac6199849d0e75 0xb5c36780b50cae))))) (q (q (q (q (w 0x40e0818673120a 0x40c32bc4a10031 0x1ac443041038076 0x1adc03980770b9e) (w 0x40e01d81030942 0x218444088031459 0x1cec39983330616 0x128424e849f0d6e)) (q (w 0x40e01d81030e02 0x26cc27184f70a41 0x19043a385a71382 0x9ec13e82b31042) (w 0x26f417582e90e92 0x1b3c13085490b16 0x1adc39d873305ae 0x1c94250849d093e))) (q (q (w 0x40c38886e5120a 0x1c943cb403b8076 0xee01d821d0c52 0xb82081c3370799) (w 0xec3a082618e4a 0x7fe19981fe8077 0x38a1e6c08b0ab9 0xccc3a945218112)) (q (w 0x15e0b180568abb 0x173e13d80a51049 0x14ce13d81450a65 0x1fda314c88d0a11) (w 0x13a419446418292 0x1f4c2344673816a 0xa4425a46b185d2 0x73423a44b5905a)))) (q (q (q (w 0x16a64c085a8839b 0x22e2367c34506bd 0x12f423442c7858e 0x181414f83d587aa) (w 0x3e42a58581101e 0xeba234c3f10f56 0x12f618583810196 0x120a372c3ff0ff1)) (q (w 0xedc206445b88b6 0x79e21581e68907 0x122a37dc5e10245 0x139c267448b86e2) (w 0x1c461ff89888e03 0x2632392c15f1445 0x5142e7473386a6 0x101e40284068b9f))) (q (q (w 0xa5a0b4c1690ac5 0xe541284297827e 0xe5626688ba84a3 0xe52266c2fb0f2d) (w 0x1d7409643958616 0x104a2b1c05f0422 0x9f4330473b876e 0x1d1e3a988e88e83)) (q (w 0x28723a4c77d0ce1 0x1d661ec83d301d2 0x126022804911c1 0x1d7631c80a50d85) (w 0x19a433186090ced 0x1df64d181d08c13 0x1f4e1c0823d09a9 0x19d23fbc14d0ce1)))))) (q (q (q (q (q (w 0x9bc35e48218e82 0x1b3413e874284df 0x2640f68902904b 0x20c613e89b883db) (w 0x184241cc2bb1329 0x18263048671043a 0x207432582c30dd1 0xe261c483e88587)) (q (w 0x1482308c2bb0d55 0xccc19b83870afe 0x11cc0f3847c8a43 0x1aae19a884883cf) (w 0x8bc1ec87d90545 0x1fbc1cf481d86ea 0xb642b347ef84da 0x212624f87369083))) (q (q (w 0xb6c3aa48658e8a 0xd661ac84b6911b 0x12de36480b50cd9 0x1f0a364c3c90755) (w 0x14a245cc0930122 0x6ac289824f03c2 0x5a2127c2e905ce 0xa7c14e803d03ae)) (q (w 0x191415c8a1091d3 0x260625084c2920b 0x21c24c4c2d70891 0xdcc40f498d8fb2) (w 0xb5c36643738572 0x3b4504864a903f 0x4aa076ca010db2 0x139c450464b922e)))) (q (q (q (w 0x21c4431892e9143 0x18e2431c5e90b02 0x21c090463984f6 0x1b0a043c2450122) (w 0x88c24c45f98bf2 0x19c409f86548447 0x245e0a6820e8933 0x26920f2c48f03c9)) (q (w 0x96c2ff49a3869e 0x26439688a10ae6 0x17fe20c892a84b7 0xa82396c8051011) (w 0x1dc00c460b8c16 0x96e0f6825a9013 0x25ac4d281af1405 0xc60dd8030835f))) (q (q (w 0x52631381490ce1 0xc2c0ddc3371005 0x136449748a183d2 0x26964e282fe925f) (w 0x14c04f825f0249 0x3e41ec40538012 0x27fa092c375013f 0x1bda12fc4170f3e)) (q (w 0x1084383872313d2 0x7c43aa43d9884a 0x189c02f86708843 0x1c8e253863a8def) (w 0x11724e2c2d70bc9 0x267c0e885050302 0x2714484847912c2 0xc1a282e1069e))))) (q (q (q (q (w 0x20b413982d705a2 0x242222ec2910186 0x1284371499f865e 0x74432f825e93c3) (w 0x1422e8245030e 0x30c13980030032 0x97e168829105ae 0x1e7c17f84570ea9)) (q (w 0x141c12c82450992 0x1412f89b30a12 0xb5c0618273105a 0xbfa12cc2d10522) (w 0xa4436784b513e6 0x9612c8025003a 0x1b7c12cc44d10a9 0x97e25084a70dc6))) (q (q (w 0x115e33888d30c7d 0x9643cf82d70bc5 0x9643fc836e88bb 0x25244dd840100d6) (w 0xb44187885900ea 0x105c42a842908a6 0x21a1b7c79f08ba 0xd4413981d1030e)) (q (w 0x14041e481650cbe 0x10041b7897b05fe 0x1d403b801b1376 0x21644a482d100d6) (w 0x67c001845d082e 0x964229879f061e 0x222a043c8550852 0xc3bd897b072a)))) (q (q (q (w 0x115a1b7c79f033e 0xe563388793051a 0x65222bc2d90d81 0x1b0400c84a1072a) (w 0xb4416c82d7004a 0x21e12c808706de 0x9664dc87570ec1 0x129c336820f0e15)) (q (w 0x104413a876486df 0xf2441689d908ae 0xd8406883b11352 0x6541dc8722872b) (w 0x23b44a8873688bb 0xda412f84a70c46 0x117420885d10b26 0x9416b801908ae))) (q (q (w 0x2254043839505a2 0x24cc3cb4025810e 0x279a043c84105b2 0x22c43a425f9066) (w 0xc7c0e54395811e 0x220418580451292 0x129c32841cb8666 0x115e2578996863f)) (q (w 0x19608080650271 0x238a22ec06d1111 0x26e2257c8ff074a 0x87431244b58f9a) (w 0x1c4f5896a8993 0x140636782fe800f 0x5d41c080c91175 0x109c1e7807500e2))))))) (q (q (q (q (q (q (w 0x1960af80648a0f 0x140618589390a01 0x1b7e13a85931371 0x1c8e1d3843713dd) (w 0x134c21b808d075d 0x10dc3e944cf899e 0x133c27f83a70e46 0x13fe48d83d2899f)) (q (w 0x1d0a391c49d0e79 0x1740b64757893a 0xea3b2c12f0256 0x3a42b1403b85a6) (w 0x1adc13080a28f9b 0x1f6c2ca403b8076 0x1440e240a38fda 0xa841eb81db006e))) (q (q (w 0x15142c0880f023a 0x1464ad8a18806f 0xccc186807706bd 0x7164eb89bc823b) (w 0x1020dbc1b70b45 0xda431f41db86ea 0x98616d86310942 0x112a186c9770075)) (q (w 0xfbc2cb444b87e2 0x984360454587da 0x14c39242618c1a 0x7cc14e40538202) (w 0xea0f9c22f126e 0x7bc01d459791e6 0x18fc05486cc83df 0x135626a803a8153)))) (q (q (q (w 0x168e43183eb0b75 0x1cd2318c7c30075 0x18140d4437986f2 0x78424341a9901e) (w 0x3e415d829e83c3 0x8bc13b88e8890f 0x40c10f41ab8356 0x1c9615e86768d6f)) (q (w 0xea1e0c3c10ce9 0x12ec122437d86fa 0x8e611c803a848b 0xea275c4eb0075) (w 0x134c01d44d189a2 0x106620c803a89a7 0x105a3d9c7b30075 0x12ec12144178976))) (q (q (w 0x139e273803a8487 0xe321c2c4bb0709 0xe0c01d438d8976 0xe061c0803a8707) (w 0xea120c4bb0481 0x8ec01d423d847a 0x1f0e43f803a8477 0x225a20ec4bb0839)) (q (w 0x244401d47ed8976 0x20ce481803a8ff3 0x254a420c95f0075 0x1dbc01d48638976) (w 0x21fe4b0803a8edf 0xea445c4bb12a9 0x12ec4bf489793b6 0x15c62b8803a91a7))))) (q (q (q (q (w 0xea479c4bb1309 0x12ec49e433d867a 0x208e411803a9207 0xea47ac8f50075) (w 0x229c01d48919122 0x13be25d84ee914f 0xea405c80b0075 0x12ec3d748df91be)) (q (w 0x2446502803a8f5f 0xea471c8e30075 0x283401d431d863a 0x23de47b803a927b) (w 0xea04cc0990075 0x23c401d4247848e 0xd0e1a1803a91e3 0xea0e9c1d30075))) (q (q (w 0x290401d46478c8e 0x66e0cd803a92a3 0xea2f1c5e30075 0x25c401d431b8636) (w 0x226644c803a92a7 0x1c42399c4bb0e65 0x12ec30347118976 0x13ce279803a8c0f)) (q (w 0x1aea4aac4bb12ad 0x24ac01d46bb8976 0x255e4f7803a9257 0xea3c2c7850075) (w 0x12ec278474d8e9a 0x1aa6354803a89e3 0xea17ac2f50075 0x204c01d47018e02)))) (q (q (q (w 0x140e281803a9027 0xea4afc9870075 0x12ec372446588ca 0xe2e25d838a8dcb) (w 0xea403c8070075 0x12ec1c444bd897a 0x7b60f6803a8713 0xea45cc8b90075)) (q (w 0x12ec4da47d38fa6 0x17fe2ff803a92c3 0xea4b5c9a50075 0x12ec1ec45078a0e) (w 0x12be257803a87b3 0xea12dc25b0075 0x133c01d44bb913a 0x133e3d186e28077))) (q (q (w 0x9c40f3832f08f5 0x14f629e85f688f7 0x17de2c587e313f5 0x234a3d1c3b70e25) (w 0x197244ec33107fe 0x1b1c16d86a30442 0x8860ad8617142e 0x7aa4b8c09109a5)) (q (w 0x1a8a4bbc0a10f16 0x1a8e36684a105a6 0x159a4bfc18905c1 0x1dac27c498586d2) (w 0x56413044f984fa 0x9860a9865082b3 0x1dae363893d0ffd 0x165c495808d11ed)))))) (q (q (q (q (q (w 0x24743b948f591ea 0x26a446f874d0cfe 0x165c11e837d1152 0x102211ec6c711ea) (w 0x8f40848409869a 0x1b1c47a837d0ff2 0x22142a88a148e9b 0x1d3420683ff0ba2)) (q (w 0x229c33088df0762 0x23d411081170226 0x1fe23a6c3eb0d8e 0x8f61be823d0ed6) (w 0x8f611e80e90e99 0x229c3a6c6af11bd 0x23d411e83e5022e 0x12ea11ec37d0d8e))) (q (q (w 0x1d3433f808b0d5e 0xdf43c283e5009a 0x19823a6c873009b 0x3a433f811112fa) (w 0x170420d8875072a 0xfac11e837d0442 0x12ec05088df009a 0x954120404d8e9a)) (q (w 0x24dc41e864c847b 0x1d363e4892e872b 0x8da007c15b001d 0x195436684cf131a) (w 0x115c39f476b8dc6 0x127c50547c9893a 0x6241ec7c10ff3 0x128c253871d039a)))) (q (q (q (w 0x282c439c42b084e 0x9d4416861c910b 0x19ae16d866a8c3b 0x1c8424e89310e39) (w 0xb3a17ec2fd084e 0x112438e42cf8806 0x22163e08884905b 0x1a244b6818f141d)) (q (w 0x227c16a87e3087a 0xbac439858b0e32 0x82c112862102b6 0x6240c581850852) (w 0x99430e89d9084e 0x18760c4818b030a 0x109c30e88850d8d 0x62c0c481850852))) (q (q (w 0x1c741ac843a8c3b 0x21cc22489d90e32 0xd6630e8429084e 0x1c2422580f90cd5) (w 0x79c0de83270666 0x109c251871d08ea 0x112e0c581850856 0x62c40381df0a2d)) (q (w 0x1ff422589388a2f 0x1f2c20883b10ae6 0x18840ad89bd0b22 0x1a844ec820b044a) (w 0x1b740c58189030a 0x24944ec422586b2 0x8961128189030a 0x62421386fd1059))))) (q (q (q (q (w 0x109c100885c8897 0x80c21e420193b2 0x80438e84a30e32 0x276421484270896) (w 0x28e2100c359044a 0x109c0c5847b0942 0x1c84214818505f6 0x20f2112c5170402)) (q (w 0x6240c284270316 0xbee10087210852 0xd6613e83b700f9 0x62c40282cf0fe5) (w 0x127c49c42cf8312 0x112e37c82010e42 0xb6c2d880b512d9 0x15cc3f983b107d6))) (q (q (w 0x62c0c283590e52 0x11ee10087210312 0x1b1c23d82db1265 0xb3c384822505f6) (w 0x80439086570896 0x8043fc8720859f 0xbee0c4818b030a 0x112e10086570e41)) (q (w 0xdd43f780b50cd5 0xbf438489390d12 0x112c3e086c7045e 0x10f421d818f0602) (w 0x1b741008429084e 0x62c0c48185059e 0x61611282fb085e 0x10ac21381cd1321)))) (q (q (q (w 0x195c0c282010e42 0x21b20c2c2010e42 0x620c4c56700ce 0x62e0c282d713aa) (w 0x23aa0e6c18505c1 0xd7c03388b303d2 0x8061d180d1011e 0x17920ccc1850331)) (q (w 0x1d8c0cc82258c8e 0x80416b83a301a2 0x1792167c18505c2 0xb3c43187550396) (w 0x34417082d700f6 0x72e0c282010746 0x112438681410ca5 0x72e0e5835e8283))) (q (q (w 0x1712100c0f90d09 0xb3e25389ff066e 0x1c340b287590281 0x152c159880f0892) (w 0x7c4320805f08d6 0x50422486248283 0x7a419a83370086 0xc9c1b881f1059e)) (q (w 0xe8c06880c70396 0x10e050808f0316 0x130a063c2010ec1 0xda44e240438086) (w 0x10e0e583370086 0x7a416b82cf0031 0xe8c06881cb0086 0x216445e4043811e)))))))) (q (q (q (q (q (q (q (w 0x10c04780d50036 0x5c4494834a81a3 0x23c06880c302ea 0x24d2061c0430d2a) (w 0x3460c2801b0d9e 0x23c061844502ea 0x112437040c38afe 0x23c021838681ab)) (q (w 0x200c17085e48283 0x6140618141066a 0xd941c485e282cb 0x216435b8049008a) (w 0xcd4168880302ca 0x23c02180c30282 0x1643ba4043830a 0xc041b88913073e))) (q (q (w 0x6141ee8195066a 0x48c18c86aa8187 0xa22061c1850186 0xf9c07481070246) (w 0xcd418083710186 0x11243f340c3832a 0xb4406141418032 0x10c1d2818b0142)) (q (w 0x59619380c68187 0xe1a0c5c87905d1 0x10c1d2808f0186 0x5ec1c686a88187) (w 0x30c0bf817d074a 0x61404780430046 0x80622485de8397 0x1bd4100428993a6)))) (q (q (q (w 0x72c0ba82d105ae 0x23c02180230186 0x216417082708087 0x23c06c801b0046) (w 0x8406881850086 0x10c04780d90046 0x72e0ee870e8187 0x30c1c341dd818e)) (q (w 0x209c1cd40c3811e 0xbee0c28796859f 0x5c40ba835b08f9 0x73403985e285fb) (w 0x23fa17ec2fd10b6 0xbf21adc8a10832 0xbf606180c5011e 0xd7c19b82e11085))) (q (q (w 0x23c062835b05fa 0x30c1d283a30086 0xc343aa40c5830a 0x34c1d282e10042) (w 0x30c0478043018a 0x7743d242fd830a 0xc9c17e82d30336 0x6c186835f05c2)) (q (w 0x31406981570042 0x23c1b880a105f6 0x61406183a50086 0x30c1d183a510c6) (w 0x15440978514818b 0x100c0a8840f0ba2 0xfac0d08181106a 0x641f384791162))))) (q (q (q (q (w 0x1140238049083a 0x16419981ff0376 0x11f2024c18510b2 0x1e5c024817102ea) (w 0x2164199801b05c2 0x23c05080c506fa 0x61406183a50086 0x15fc48582708087)) (q (w 0x10c1be84170093 0x3160c280c305c2 0xb8406288030bc9 0x61402180c3074a) (w 0x31419a8048818b 0x30c1be8043082e 0x1402024c18505c2 0x10bc2bf8a071162))) (q (q (w 0xb8440c40c58746 0x1af2069c1850086 0x17920a8c6c3018e 0x55e0e6804305a6) (w 0xc9c1de80c70f61 0x17940e683711006 0x10c02480a102ae 0x30c1d281cd01a6)) (q (w 0x55e17d856681a7 0x6c19d40d381a6 0x12402183a50696 0x23c06180d3018a) (w 0x23fa024c2d90087 0xb6c48f40c385b6 0x34e16d892c818b 0x171400c81930425)))) (q (q (q (w 0x7a414782db0cfe 0x12404780a10ba6 0x64e1d18043019a 0x31420b82db0bc5) (w 0x10c066804904e2 0x3160e68193066e 0x35c011802101a1 0x9c4062808f0092)) (q (w 0xccc1c340d7839a 0x31604780c501ae 0x5f40bd817f0d51 0x23c1998337071a) (w 0x10c06280c1017e 0x3041c340d7830a 0x64e0478043018a 0x64c19a82db0401))) (q (q (w 0x23c06280bf01ae 0x4dc48940c58086 0x35e0c280430266 0x64e0c280c51225) (w 0x79c0ddc4490c5d 0x5f40bd817f02ea 0x64c00d807900e2 0x64e0628043011e)) (q (w 0x1241af801b11fd 0x4c4062835e83bb 0x6ea098c1930086 0x5f40bd817f043e) (w 0x4c401182db02ea 0x23c0c981130222 0xe1a089c1850086 0x44e089808f074a)))))) (q (q (q (q (q (w 0xd7c00d807102e9 0x44c449808f03ba 0x23aa00dc043018a 0x44c4498019011e) (w 0x6e00d8043018a 0x10c062811311b1 0x4c4447801a8263 0x6e08980c50086)) (q (w 0x31602182db0869 0xa240ba838d0685 0x171448f8133026e 0x10c16d8049018a) (w 0x614047817511ba 0x8c2bf80d0818b 0xda44464023818a 0x10c00d80bf0c1a))) (q (q (w 0x6a011c0c50046 0xb6c2f2401b82b2 0x1a52062c369017f 0x6e021801b0182) (w 0x8c00d833501ad 0x8e19888d28037 0x1dc2021c18505fd 0x61444340d1830a)) (q (w 0x44e0c287fe81af 0x2102098c1850751 0x6144294133830a 0x5fe0c289a882f7) (w 0x225a0c9c1850ea1 0x6144db41bb830a 0x7a60c2840083bb 0x26ca100c1850a19)))) (q (q (q (w 0x6140424213830a 0xa260c28946810b 0x2222147c1850d35 0x61447042e1830a) (w 0xbfe0c2891285fb 0x24ea19dc18510d1 0x61447b434b830a 0x91e0c2824686b7)) (q (w 0x1442131c18504c5 0x614263438d830a 0xea60c283ce8747 0x25221e7c1850ad1) (w 0x61447c43dd830a 0xbd60c282f48803 0x7fa213c1850a05 0x61431441ff830a))) (q (q (w 0x10ae0c287468853 0x258221ac18513a5 0x6144b54445830a 0x1460c280508897) (w 0x1172003c185000d 0x61410f445d830a 0x360c2800c843f 0x17d20c2c18511e9)) (q (w 0x15aa09fc13f016a 0x11ae00c8449094e 0xbb637580b505d9 0x11ee2e0801b0f15) (w 0xb6c33244a382fe 0xa6e14d8920898f 0x140e13d8a1303b2 0x25f2286c2d30da9))))) (q (q (q (q (w 0xacc028451187d6 0x9f417582a50416 0xa2403f84f88417 0x1444ad84470566) (w 0x219a03fc4890972 0x27a179c2f105e6 0x7a204fc2f105de 0xbbe1be878f06ca)) (q (w 0x35e1f585dd01ad 0x11f204fc09f098d 0xd619982fd006a 0xcea178c419043d) (w 0x111e1be8333127a 0x73437984a10d4d 0x1bcc24f86ee8973 0x20441764517839a))) (q (q (w 0x23437688bb013e 0x203c04f456990ea 0xe0c17686ed0b5e 0x135204fc4b90702) (w 0xb6c332809f0ad2 0x40c47d85890bfe 0x145c25c82f30832 0x1bcc24e86f10bda)) (q (w 0x27e25c850d039a 0x16cc25c82ed098d 0xea423d42ed813e 0x131e28b82ed05e7) (w 0x1bc332814b0c35 0x1f2c25c84c700f2 0xbb423d83b1013e 0xb5c353409f8a2e)))) (q (q (q (w 0x12e615c87e885db 0x12409580e910e9 0x73437940498142 0x77423d44c78942) (w 0x1afc26382ec8a1b 0xc64021409f813e 0xc1c197804285db 0x131e1a780428633)) (q (w 0x145e498833312b9 0x15a61f388610231 0x1f0a2b5c075051d 0x22d409545738666) (w 0x16264a880188aff 0x13722d7c7570e79 0xfb42f944dd82b6 0x23f22d8c09f07de))) (q (q (w 0x55441b45c18196 0x15962b284d082ab 0x1716021844b1299 0x10644bd89450751) (w 0x12341a2887e8bbb 0xe0409943458b8a 0x1d0c41886e28267 0x21fa2f9c7450d9a)) (q (w 0x4cc0b8804f069e 0x10642e282ab0bba 0x106442d82e0809f 0x6840c0877c8267) (w 0x13544af8239040a 0xe043e989530076 0x1774027813302e2 0xd1420c85c50556))))))) (q (q (q (q (q (q (w 0x5c05082e08077 0x162c3f18a0f04d6 0x1640fe81f905d6 0x104443d840a809f) (w 0x5c3c583b105f6 0x15e436680a1016a 0x108441286cd009e 0x33e0af80ce809f)) (q (w 0x1942099c4d709a1 0x68639b866d04a6 0xc32102c94312c9 0x862ee80210622) (w 0x8e623d83c90365 0x2652129c8fd04e1 0x2092155c671099e 0x239c04186ff0d92))) (q (q (w 0x16143c3854f0b16 0xaac31f84990972 0x19c4049808b01d2 0x8bc0828655021a) (w 0x20e36681150dc6 0x16521a2c8e70dfd 0x19c407481f503f6 0x7ee26786550dc6)) (q (w 0x4140868499022a 0x164457434f8032 0x11cc0de842b0546 0xccc24c840b88fa) (w 0x19c408280e904e2 0x454371822f021a 0x134620e88950d9a 0x106c0c9834d0f1d)))) (q (q (q (w 0x24404585970976 0x239c37f85978126 0x9c43c783eb0fa2 0x225436684d10246) (w 0x434338809301d2 0x133c15244d1820a 0x41408a88b90e86 0x21422e2c2d70d9a)) (q (w 0x162c2e28745057a 0x152c2a485810c0a 0x1bfc26b86cd11ce 0x179412984d305ae) (w 0x22c07485ff0e72 0x43433880930122 0x41432a81150dc6 0xb5c041408b89a2))) (q (q (w 0x41424c808b069e 0x51c2094083821a 0xec41e2874304fe 0x135c021833d07d6) (w 0x234338863f09a6 0x22a41ad80c9017a 0x22e1c1808307ca 0x140a048c875017d)) (q (w 0x17442be85510b26 0x24c04886708127 0xfac31f8793081a 0x1b8c1c1808307ca) (w 0x24e366808b0dfe 0x5840ae84cf0315 0xe0c0418090821b 0xf941f587d08123))))) (q (q (q (q (w 0x39a08ac3830106 0x17443a2802f0dbe 0x17840f4809b02c6 0x45447387bb081e) (w 0x19c410986e307d6 0x22a41f2808b0dfe 0x93a08ac3830106 0x17843b287450576)) (q (w 0x1eec2c985510c0a 0x103c4be85d10b92 0x1b8c1f5871f0d2e 0x454313809f0ce2) (w 0x24c0488671016a 0x1bfc1c1808307ca 0x1fda049c6cd0116 0x1d12048c0930122))) (q (q (w 0x158426782bb0bc2 0xf941f58671029a 0x1bfc37183830106 0x133a049c7430116) (w 0x17cc2b081158bc2 0x120c2e885930d9a 0xf941f5824f8e86 0x22c37f83830106)) (q (w 0x178419280910d9a 0x1792045c3830106 0x22c16d85e3108a 0x9c2045c09304ca) (w 0x244045409390ea 0xb5c2f1408b8d9a 0x178a045c08b1132 0x143d984d505a6)))) (q (q (q (w 0x22e00483830116 0x24632a8499058d 0x1400488dd04a5 0x94e04a808310ea) (w 0x24e04180950125 0x19c2163c8751389 0x53412740918122 0x1b8c04881e9055e)) (q (w 0x19c405a83e507d6 0x24637f82c70d9a 0x1bec3dd88250359 0x1d142f08993022a) (w 0xb6c33880b50122 0x8f412089190032 0x8a404982c70d9a 0x2540418875082e))) (q (q (w 0x24612986ff0116 0x189a049c3050261 0x2561b3840f02b6 0x11e415e85370ff5) (w 0x195439987450bde 0xf3c0218113098a 0x2437a8095082a 0xdc41f5808b0dc6)) (q (w 0x28ba04ac08307b6 0x14341b88095082a 0x179451388750dea 0x1b8c11780830012) (w 0x10fc39840958116 0xc420a8433031e 0x14c407184c504da 0x153418083b10bd2)))))) (q (q (q (q (q (w 0xca433988cd0a96 0x22c0028149016a 0xdfc37f808906e2 0xc604782db0ce2) (w 0x18fc0a187931199 0x52445240898dfe 0x189c044803104ea 0xb6c33880b506e2)) (q (w 0xc617d837f0dfe 0x1102044c3db05fd 0xc0c3f78321031e 0xcb40218313060e) (w 0x20ac2d0808907ce 0x10d4293841704e2 0xc402c805d00b6 0x1a5c04082fb0c4e))) (q (q (w 0x19c405a83710116 0xdfc37f808305b6 0x1b8a018c81f013e 0xb5c366822f05a6) (w 0x1792018c08b0062 0x24002807b086a 0xbec16a80310106 0x1b3404a87548113)) (q (w 0x1ec044803105b2 0x2400285e5086a 0xc617d80310106 0x20c01888750bc9) (w 0xf3204ac2db0113 0x9c441282af03d2 0x160c29880e393f6 0x20c0188875082e)))) (q (q (q (w 0x28404586e304ca 0x105c2bb80e2822b 0x994041803110ea 0x38e050808b0dc6) (w 0xaec23389c90a25 0x21d439c85e10e8a 0xa7407186050dc6 0xaec045822f022a)) (q (w 0x20c01885e10e8a 0x51435240e38dc6 0x18fc08ac27b014a 0x22c07180970136) (w 0x24404a86710dc6 0x20c01885e10e8a 0x38e3dd82aa8123 0x161411c854f0689))) (q (q (w 0x38c31f84b904e2 0x24432a84990f76 0x105c11780950ce2 0x22c041803110ea) (w 0xb4c044881f0dc6 0x20c01888750bca 0x183c3ed84b88063 0x2262fb86008107)) (q (w 0x57432a80ef0ed5 0xd54109408b8532 0x26c04b80e1047a 0x1e740a9840e8123) (w 0x23fa04ac0310caa 0x129c398841906ba 0x6400480050bca 0x432071c2d5012f))))) (q (q (q (q (w 0x38c16a81390276 0x17442c980b905b6 0x4e41ae80c281c7 0x1b8c326808b082a) (w 0x129439c875505aa 0x1c3c004800506ea 0x1bfc36680b90062 0x4e2045c5fd0032)) (q (w 0xb5404a815d012e 0x4e204ac0b901c6 0x242061c16100da 0x20dc13a8825070a) (w 0x162c0a7865502b6 0x4e437180970116 0x189c00c803105aa 0x24605c80c310f2))) (q (q (w 0x1e7446d808b0129 0xc4048813b02ba 0x1e2c3aa408b85b6 0xd5c28c40918172) (w 0x1e7404d815d0242 0x103426b874507d6 0x1da43e584fb0cce 0x56c41b858f0b22)) (q (w 0x3441e48743104a 0x30c31380910762 0x1c3c04582db0032 0x22e16c80b90062) (w 0x22c07f80310f39 0x8bc1ba853c8123 0x1c3c3aa85e50bfe 0x223204ac6e30062)))) (q (q (q (w 0x25e04586ff0bb6 0x1d0c45c83750ed5 0x133c04a85610e8a 0x3a4018870f05b6) (w 0x3fc32a80050216 0x3fc19280970d9a 0x22e04582d90122 0x2422048c0c90075)) (q (w 0x23fc00482d50632 0x17942f182d9000a 0x184a04ac2db0eaa 0x175c11785b504f6) (w 0xb5436680a90dc6 0xdd4045863f05b2 0xc438780950dfe 0x164c13d8154812f))) (q (q (w 0x247c1b8894a8173 0x189a061c7551176 0x30c22e85ef0172 0x8bc16d80190eaa) (w 0xb6436682d50dc6 0x1404a80970192 0x20e2002c08b0c7e 0x1b8a045c6e3051a)) (q (w 0x1d9a04ac2bb05a2 0x19c400c88790dee 0x1b8c1468922812f 0x30e0d4854a8173) (w 0x5343f285e30265 0x10c017852081c7 0x267c26a89090896 0x9cc00485e30bca))))))))) (q (q (q (q (q (q (q (q (w 0x38c13a80bb0476 0x1d0c11d84bd101a 0x158c31382d1112a 0x19c40a682d70032) (w 0xec48c402f800a 0x202c21c891081c7 0x245c3a240ef8636 0xb5c371801901de)) (q (w 0x1c3c148827305a2 0x8ec00286710062 0x2543a2410b8176 0x58c37b88ac812b) (w 0x38c406872d01c2 0x53416b88950032 0x25405d80050ce2 0x42c01782b30136))) (q (q (w 0x47c2f1892a8177 0x53404b816300aa 0xacc04d80050ce2 0x37c13a810b005e) (w 0x133a02ac2d70176 0x42c017805505a2 0x14dc126829e805f 0x1f1c46085d1071e)) (q (w 0x1d1404a83f10cce 0x13d416886e30c62 0x994018870f0102 0x14338814d0476) (w 0x2c2b883b10702 0x2e01783810196 0x107c27e83150b61 0x1c7c3a182870776)))) (q (q (q (w 0x199c206854d0ed2 0x1bfc0ec85490b8e 0x3bc1394055829a 0x7b4405808f0516) (w 0x1b8c14080550c62 0x199c1f5874505a2 0x15242c585c7081a 0x2c37f879303b2)) (q (w 0x8ec0a6802f0c7e 0x1433880310e1e 0x8a41b886308017 0xec4371829f055a) (w 0x26412d82c90566 0x1e741f8874509ce 0x152c2c0870f07d6 0x239c4be854d0fea))) (q (q (w 0x534017c6ff016a 0x19c400586cd0062 0x2d44674055800a 0x203404ac6cd029a) (w 0x19c437f80550177 0x1cc202ac00b000a 0x8a413384310a02 0x13ec27e84d709a6)) (q (w 0x17442e5857d0ed2 0x1e0409680590822 0x233c1c080a11146 0x1b3400286710e86) (w 0x2c41280550016 0x32e0028671029a 0x1d7c06fc0bd0755 0x1541c080cb0762))))) (q (q (q (q (w 0x1d140a382568197 0x23405e86310c7e 0x1c3c1d883ab0142 0x1541c080050ce2) (w 0x2652046c0cb0062 0xfac3a280990566 0x15242e3840d0cce 0x38e0a380a50256)) (q (w 0x38c31f83c901bd 0x1541c080cb011a 0xc4387800b0d9a 0x2005c0050ce2) (w 0x27c2954001813e 0x23604f852c80ab 0x148a065c09f05ed 0x27c29340e3813e))) (q (q (w 0x42e04f82be81df 0x1ad2086c09f09b5 0x27c1fa411f813e 0x2ae04f80aa8243) (w 0x5b2098c09f02d5 0x27c07d4133813e 0x4604f801081f7 0x151209cc09f0b39)) (q (w 0x11ec3aa409f813e 0x17942f184728287 0x19c40278018828b 0xe042e9850700e6) (w 0x51e39782e11176 0x6520a4c0730ba5 0x4a4076414f8532 0x54e1c588ba81db)))) (q (q (q (w 0x60c0dc824504e5 0x1d540cf8855046a 0xb44018802505ae 0x7e442741558e1e) (w 0x1264267858682bb 0x6433880e9020e 0x1b8c16b82d90712 0x5542e9833505a2)) (q (w 0x620aac70f0062 0xb4425082d703f6 0x6416c81070246 0x166a0b0c1cd05ae) (w 0x11ac18f88c301d6 0xbfa0b5c0190246 0x22443aa416d866a 0x100c0b680730bca))) (q (q (w 0xbe419a83e7039a 0x1cc112816a833f 0x5b41688059008e 0xb6419a81cd033e) (w 0xb5c1a9814482d7 0xf9c0e6816b0086 0x3520b0c161066a 0x4444e740d585ae)) (q (w 0x158c250862682d7 0x5520b5c16b01d2 0x17940fa88810092 0x1b8c33884a70e62) (w 0x58419a83d10942 0x44402280e9039a 0x48c16182d70032 0xa5c31340498222)))))) (q (q (q (q (q (w 0x273c25086e30caa 0x1c4039801910f6 0x5b40e6805900ce 0x241c440498092) (w 0x1240838161066a 0x19c28683e680cf 0x12408382d70eaa 0x662024c1cd066a)) (q (w 0xf9c0b086bb0a1a 0x19e0248117066a 0x45c033807305fd 0x44a024c3350092) (w 0xfa41f3801b0f6e 0x58419a80090712 0xacc0b540678092 0x10ac0e682fb080e))) (q (q (w 0xb6419a81230ea6 0x11408380190092 0x147a024c2d700ce 0x44c215886f0346) (w 0x12c08382d30ea6 0xc19a88810092 0x734016406780e6 0xcd4440804b083a)) (q (w 0x10243c2402d80e6 0xcd40838067005a 0xb6039833505fe 0x19e173821d0a49) (w 0x55605a84e911cd 0xf841b888190982 0xc043a98043069a 0xb402480171006)))) (q (q (q (w 0x48c074833500e6 0xb60e681070222 0xb40b0c42b08f1 0xb6025833500e6) (w 0x5ae40c80b50981 0xcd4039802d05fd 0x8bc0a080a2805b 0x1b2c370866f0ca6)) (q (w 0x622039c4490e7e 0x5b403880090006 0x10740ff89fe8007 0xcd43e183e70a1a) (w 0x22da051c02d0032 0x19cc3594189805a 0x640c484650602 0xc0b68059005a))) (q (q (w 0x241c48049002e 0xfa41f383710146 0x1c4016846b066a 0x28c004838902da) (w 0x1f441944003866a 0x11c323819880e3 0x28c00483890006 0xe19a802d02da)) (q (w 0x114025833502c1 0xb400c89ff0006 0x4440838122808f 0x145439240a38006) (w 0x5862f7853710e2 0xdc419d89990ced 0x105423f8161098a 0x8bc33781ff08f2))))) (q (q (q (q (w 0x3a40168019094a 0x198405187530096 0x191402283350092 0x45c0888663020e) (w 0x444016846b0006 0x7340a2404b8006 0x11419a802d0856 0x5541e141458006)) (q (w 0x3a4016833b06e2 0x28c1af83010ea6 0x11c44080170096 0xc0248045066a) (w 0x17941b4807282c3 0x45c083802d02c2 0xc0a280a30222 0x14443c740738092))) (q (q (w 0x3a405a815506e2 0x12c051835f0602 0x1cc0248881002e 0x11c0018045066a) (w 0xc0e6865c8007 0xe024802d0032 0x5d40018a270f21 0x19da016c8610006)) (q (w 0xdf41f24045829a 0x1262508744808f 0x12e13e823109f5 0xf614e803d053d) (w 0x138c31b845b0085 0x26c01585d280e7 0x28e0b180e101ca 0x2e206dc0db05d1)))) (q (q (q (w 0x11b2072c27b014a 0xdd42a580c70b02 0x8e400b80b511ce 0x8bc1328739082e) (w 0x2841708194820f 0x8bc05c845f022f 0x1ca0a2c28d0dc6 0x262c0de84e50426)) (q (w 0xf240514073883a 0x239c09581950142 0x1cc15185850a9e 0xaec26787450206) (w 0x107414686e3045e 0x209413a80e50c7e 0xd8c021416184ca 0x239c0ca890302db))) (q (q (w 0x58443885850a9e 0x994412828d0dc6 0x9c20b0c7311056 0x39431f84170472) (w 0x8bc146845f032a 0xb840b041898dc6 0x65402c82150c4e 0xb9c09580a111ce)) (q (w 0x7e400c87870b16 0x21c42c2854f025a 0x58614686e301b6 0x154c0ccc05b0155) (w 0x9e413b81610a52 0x4b409582e703f2 0x16143c3854f0b16 0x1a5c38f887101b6))))))) (q (q (q (q (q (q (w 0x189a0b0c28d0dc6 0xf24019805b0146 0x4ac0ca80a10156 0xce34b812d11ce) (w 0x10bc31f80730ea9 0x16042f482a30236 0x9f429480330a96 0x1c7c13a8279104a)) (q (w 0xa3411782650d2e 0xadc15a80e50c7e 0x58415d8745099e 0x1032019c6e308c2) (w 0x16b43e5839b13ee 0x15ea039c58b0b22 0x12844f240a38cf2 0x2ae2b3815b0c4e))) (q (q (w 0x106432683750bcd 0x73405540e5882a 0x67e20c88e28157 0x198a055c2fb0155) (w 0x27ac0f341a3829a 0x6e60e7853e8353 0x151a0e7c76d08f5 0x232a0ecc3eb0a3e)) (q (w 0x7b6117827f014a 0x7ee43887bd0549 0xc320ffc6070041 0xe044b84215874a) (w 0x56e0ad8622844b 0x55e0ab80cd0ad5 0x8c61bf810507c5 0x64253845d04c1)))) (q (q (q (w 0x56406085fb05b6 0x8ee1d8847a846b 0x34a0acc0c102b1 0x564032845d019e) (w 0x34e11a815700da 0x121207fc0ff13a1 0x14340ad41018202 0x56616d8019094e)) (q (w 0x2140adc3050085 0x3c1a880fe810b 0x3040ac8101010a 0x4ec11a80d30c1a) (w 0x127c3fb400f82ae 0x34423d808590d6 0x1b042b3836306d2 0x1bc00c400f801e))) (q (q (w 0x6416b822081a7 0x40612182b081ff 0xb640ba891f11d5 0x20ca09dc2db0032) (w 0x3341474157891a 0x33a034c13b00d2 0x1a603480c900da 0x3040af81dd00a5)) (q (w 0x1a41b4814300ca 0xd2c1d7405385b6 0x3144e14065875a 0x4e42084069934e) (w 0x54136406d87f2 0x2d42a487e30652 0x15f446484d28183 0x103439d85d109ae))))) (q (q (q (q (w 0x147415982a4818b 0x1de42e884d70b26 0x28c4fd40c98822 0xb5c4bb40a380d2) (w 0x33e2298112819b 0x6209dc25b1026 0xe7401f4143832e 0x57e25a866682b3)) (q (w 0x66a0cbc0f9119d 0x12c1cd4095812a 0x12e3b485310fea 0x9ec45580f70021) (w 0x1b6c2c985510a86 0x1e542da86bd0d02 0x4207bc0a7007e 0x3d42a0854f0b16))) (q (q (w 0x27ec465857b0fc6 0x1b0c36c827b045e 0x29c07b868b0e0e 0x27ec16f81aa8023) (w 0x6ae07488ac81ef 0x36c2c580c1023d 0xaec1178029137a 0x1c9c04f864a8443)) (q (w 0xed405a837501f2 0x53c40087a3076e 0x8d61f5864a829f 0x15f429b80f71379) (w 0x2d451b40f78b26 0x90601885d2847b 0x90e1db87991019 0x19d4410807d0ce1)))) (q (q (q (w 0x9362d1854a848b 0x2432127c0b50f29 0x94e48384b7016a 0x95e076898f0c95) (w 0x171a130c3f312f9 0x20c2062c0c50916 0x127439f426793ae 0x173424142738e8a)) (q (w 0x19e03382e884ff 0x89a133c3b704cd 0x26b413184ef0306 0x14624487af00a2) (w 0x1b443a582bb10e1 0x89e15d81fa8307 0x63c01d821512ad 0x233c3f883b10e0a))) (q (q (w 0xec0ca42158832 0x852131c0a1016a 0x9f407c826304b2 0xac04780d8842b) (w 0x652015c0e701c2 0x14d40fa408f8476 0x36607c87ab0a76 0x502070c0f91159)) (q (w 0x22c4144414186d2 0x1fc028851f0406 0x29432140518912 0x1fe1d888cf01a2) (w 0x45a0fac3b7049d 0x1d843d0811780b2 0x60c2c2854f0f56 0x258a0c1c0f90da2)))))) (q (q (q (q (q (w 0x854369420388a2 0x11ec34f42158e96 0x2604371423b8762 0xcdc3bd4281839a) (w 0x1d0a145c2e11102 0x1d8c272428f9302 0x7fe23d81ff01a2 0xbca14cc80d01c1)) (q (w 0xa1c31f829903fe 0x642f2809700be 0x3e4094862705ae 0x25e14581b280bf) (w 0x271c3a282fb00bd 0xedc23d819480bf 0x260402f41ff8762 0x17e14081cd051e))) (q (q (w 0x73402f89810e1d 0x156410c855480bf 0x16423086270ece 0x62415b82b500de) (w 0x20940fd8019028a 0x1c7c146804f0e86 0x10bc36686e30d2e 0x1f20a2c05f039a)) (q (w 0x62611d86e704de 0x15443d581990ec1 0x8bc294811b0bde 0x232c08b87668333) (w 0xad40cc827908be 0x10bc10e80db056e 0x53a08bc22f01f2 0xdd4127804102ee)))) (q (q (q (w 0x53e368822f032a 0xd8c0a7807f08f5 0x60c28581170c56 0x10bc393869d0da2) (w 0x62407c84a1093a 0x205a03fc05f028a 0x16c05683ef0faa 0x1e5408685c700ba)) (q (w 0x654400859901c2 0x149433e86af08f6 0x62407c842f04fa 0x23e047807c829f) (w 0x52a0bbc61706b2 0x2841708195076e 0x1642a487cb0ec2 0xbac3b3858b0b22))) (q (q (w 0x3e40a78177043a 0x127403f82fb0312 0x23a03fc05f028a 0x1b0c047c35904fa) (w 0x73403f87130e1e 0x21fa02fc14d00be 0x174c19b885b0856 0x271400584190f3e)) (q (w 0x17c0e68981051a 0x1be03782f280ff 0x1fc0e681890dc5 0x65c01d880c828b) (w 0x1b3447182630036 0x106403f81cd0016 0x53e0a280f900be 0x4e205ec0bd0075))))) (q (q (q (q (w 0xfbc20882b70a5e 0x1a74393840f00ce 0x58c00680e682ef 0xae410a82e30136) (w 0x124413a85ff0576 0x58c01584d4801b 0xa7c17182290136 0xd8c225800d04c2)) (q (w 0x124405e819502ee 0x4a413a827904ee 0x162c2a5858101f2 0x17543b085490b8e) (w 0x128400c88fb0206 0x51403f86d104c6 0xae02f8419029e 0x8744bc816d0c55))) (q (q (w 0xac3f882eb031e 0x98c3b085490b16 0x17c03f84190da2 0xae0a7814501f2) (w 0x164c07189cb00cd 0x104445685d100b6 0x16e33e86c50c2e 0x85c2cc856d0f11)) (q (w 0x1d3c1cb864880cf 0x2cc02d800d00ce 0x200435781970142 0x19fc05e8081032a) (w 0x124414182850d8a 0x3e403f827504fa 0x23ec015814f028a 0x3602f84190206)))) (q (q (q (w 0x159202dc80100f9 0x1534114895f0ed2 0x1fc43d0845f031e 0x3e420c805b04c6) (w 0x3432b4067832a 0x53c01581b300ce 0x17c0e68419028a 0x7343d8400d80fe)) (q (w 0x1dc0a3402b801a 0x1bc0cb882f0142 0x6423d830b0762 0x2ec0ca4067809e) (w 0x1fc02f81cd00ce 0x1302015c02b01f2 0xec403e806784fa 0xd6402d406f88f6))) (q (q (w 0x1c8c037819500ce 0x3403f81cd0056 0xae03b8148801b 0x10640d983590329) (w 0x1b0c1de87130e1e 0x17c0e6807f001a 0x484207400d829a 0x48202fc08d00b7)) (q (w 0x1f2c2cc4067811a 0x1640d5406f8b22 0xec41e383dd00ff 0x2360e7847b012e) (w 0x255204bc1cd051d 0xc4120838900fe 0xedc25080030666 0x6404b808d032a)))))))) (q (q (q (q (q (q (w 0x1fe00681cd05ae 0x7a42ae805900e1 0x65405a80830cb2 0x185401683eb0a1a) (w 0x1b443a1822f0cae 0x12a046c3330dce 0x1642ae404b816a 0x100c32485950226)) (q (w 0x1af436684a90da6 0x17442e585510096 0x14340ca83b70906 0x1284027404b87d6) (w 0xb430a8019012f 0x73404683330096 0x21d2025c00d00fe 0x23ec0b883830bfe))) (q (q (w 0x12c20c8647043e 0x12e00683330006 0x234a03fc0e9119d 0x34199836703d2) (w 0x12c2b38123001e 0x7a4016408d8252 0x87c1b386150137 0x159c04684190666)) (q (w 0x12c00681290246 0x1c6c34980668097 0x242c2e0816e80cf 0x1cf2046c79f0006) (w 0x17442cc40bb9312 0x4bc0598132817b 0x38e10681f9025a 0x100c09380570139)))) (q (q (q (w 0x1ebc329862f020a 0x38c17482b30572 0x1c4405e85930aa2 0x105c3cf85df11a2) (w 0x38c4de40578006 0x1cfc05e85930aa2 0x64224863d00ae 0x654143828305ae)) (q (w 0x38a02bc417011a 0x154417382eb056a 0xb5c00c80bd0b26 0x2340ca80d500ae) (w 0x1c6a02bc0bb082e 0x2624349409d9312 0x15e4e2809d00ae 0x30402a89750479))) (q (q (w 0x36c2c580f50fc6 0x165204ec22f05d2 0x5e402a860f0026 0x162c0e081c30a92) (w 0x4e07582e9109e 0x1b2c1db80b50145 0x15424e824080ab 0x65447d85af04fa)) (q (w 0x13040d987b10bca 0x12c20b8057039a 0x1560a6800d0006 0xdf4046877b1175) (w 0xdec46640578006 0x14bc02e859f0272 0xfdc2a9813102f2 0x7040e1801307f6))))) (q (q (q (q (w 0x8b411587d104f2 0x183c09f857f094a 0x2d407582b90106 0x12c0e685ae8027) (w 0x15440a0812e811b 0xd9408940a38ba2 0x113c42a85de8177 0x1f7c1f280430706)) (q (w 0xc1c10140bd8006 0x125427580430c5e 0x30628f851d0926 0x3a406082b30b0d) (w 0x6422480bb017a 0x154407140bb85ae 0x25bc3f085d109be 0x2f615d83b70906))) (q (q (w 0x712051c0a30b31 0x18f401386250422 0x208c2ef80a3014e 0x2f41f583fd0ca6) (w 0x112438d86930e7e 0x35405d82d70032 0x654001804b076e 0x23402a800d00ae)) (q (w 0x9c02589c4804f 0xec403f4027810e 0x11a02bc0a108f6 0xdf445d805703ba) (w 0x314241407f88f6 0x9aa043c0b5076e 0xfac0c7840d0aea 0x15c18e80471282)))) (q (q (q (w 0xec413e88bb0142 0x11e23d804d06fa 0x9c0e6804b0981 0x99c064827280af) (w 0x9f404383eb0f62 0x11c0ca83b700ae 0x15404680270096 0x360a681cd001a)) (q (w 0x1b64076878d07ad 0x11e4798042804f 0x1560e6800d0f49 0x231c31f80d1008d) (w 0x72c07c81ed083a 0x1f41d8804680af 0x9f40fa819500ae 0x72c3aa82d70b72))) (q (q (w 0x1543cd841d118e 0x1372023c1cd001a 0x20344b94057843a 0x20fc19d8301032a) (w 0xac2e9855d10b2 0x21e19980030062 0x15742da85370069 0xd6018802b010e)) (q (w 0xb41bf80930225 0x1d6c0ca811d1086 0xd424f807d06b2 0xb5c2dc822f04fa) (w 0x23143cd87a50eaa 0x11c1998003083a 0x73413881cd001a 0x4cc2944035801a)))))) (q (q (q (q (q (w 0x18141ea8486808f 0x162c2c687870faa 0x4d40bd407d8576 0x5a2046c00d083a) (w 0xe40eb86b9050a 0x182c03e883b0d8a 0xfc423486b1044e 0x83c15d84d901f2)) (q (w 0x24e00688948073 0x1e6c04980390395 0x1e944328517001a 0x118401a800d083a) (w 0xd436b8039811a 0xe41bc4035801a 0xb14033408d801a 0x3d407883170162))) (q (q (w 0xa9c352883b0b1a 0x9f4418822709f2 0x136445e8773045e 0x1ee401a82bb011a) (w 0x16e201ac00d0072 0xec4456403985ae 0x143a00fc059003e 0x892033c4250846)) (q (w 0x1e6a046c83b09ae 0xdc4ee4093839a 0x185c32482b907e6 0x194272815a806f) (w 0x4b41508059037a 0x162c05085490f0e 0x8fa051c2e7035a 0x1a3c39880290962)))) (q (q (q (w 0xf2c33d40b18e2e 0xfb41f78627077e 0x127c20782fb0822 0x162c2e382eb0162) (w 0x9f42a685490ed2 0x10c14485a68163 0x28402c8065060a 0x9c4058812b025a)) (q (w 0xacc15a82b706e6 0x9f407c82710146 0xd6404a40a38b72 0x4a405181950486) (w 0x342dc80350126 0x7340e5805501f2 0x1d1204ac00d11aa 0x25439b849f039a))) (q (q (w 0x3a40394095801a 0x21c1ac803880e7 0x6542cc85c70b5a 0x7343aa8271088e) (w 0xd404a800d0126 0x21e2cb81188073 0xc09482ef0ae6 0xa9414d88e68147)) (q (w 0x15f416b86d304fa 0x16642e885930aa2 0x1d1400c80a3032a 0x1cdc36b849f094e) (w 0x3404980950072 0x277201cc055006a 0xe415d809383de 0xc8c389803500aa))))) (q (q (q (q (w 0x24a04ac0390a16 0x9f4361809387e2 0xefc02d40a38576 0x174218811f124e) (w 0x1f8c2a4812f04d6 0x19c2c887cb0b16 0xaec4dc858d0c0a 0x34443e804280b7)) (q (w 0x187c02d80a10eba 0x1a2c385836106d2 0x26e42c681ef0d86 0x56a02dc2bb0146) (w 0x1640de8065143e 0x6b409682a10142 0x162c2a4878700b6 0xb5c15d80a31372))) (q (q (w 0xe41b78019012a 0xd4094800d00aa 0x20c40f7858c80b7 0x1f3c45e877300cb) (w 0xd4006805b06f2 0x16e02a80390576 0x9fc45f834103c1 0x1b0c33e83f10b7e)) (q (w 0xaec142827d0506 0x99c3614067876e 0xb5c1db806702be 0xdbc00c8461012a) (w 0x4a400680550072 0x19e02d81950956 0xfc445e85610ee5 0x65403383790f9e)))) (q (q (q (w 0xe415d800d00b6 0x1942dc405b80aa 0xdbc00c82bb05ae 0x72c09480550072) (w 0xd4006805b0f36 0xe0c03b85d480b7 0x1960018875086a 0xc09482ef010d)) (q (w 0x144c297806c80cf 0x11e44de847f03ae 0x6f4302858b0b8e 0x152c2a4827904ee) (w 0x2d447381ad0afe 0xb5c3688067032a 0xccc00c806501d2 0x1a7439a8379094e))) (q (q (w 0x6b2032c2bb0e4e 0x16421a406780e6 0x9f41f5808c80e7 0x474026878509e6) (w 0x13619980030ae6 0x1de09580e91099 0x75c00080f50541 0x2cc119856d0ade)) (q (w 0x26f44748077015a 0x17442c985510a6e 0x1b1433e88010b32 0xaec142827d0506) (w 0xc33308c2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,185597100149249937766102264186088742914500093081288735),(1,1794187),(2,131952066846832),(3,9187564043223227007144),(5,1080944732324888602),(6,136354945515551),(7,1761313),(8,4422025862301046253849942012715033),(9,1271294940597079006938285885404485231847923741),(11,14362787926),(12,1425454),(13,1728663),(15,7932744040661003788314),(16,1058472920454586482),(17,8670960626972396986483),(18,16711606407),(19,104580127014836858540998687),(20,15089945614031377539106),(21,1080960127635415152),(22,1058466873409618054),(23,41377089686916921811170006811160076314),(24,131956093378672),(25,39881606779602410751957290976339558431),(26,1116994969887047711),(27,30243101316563776975130216719710421018),(28,1116994970491027487),(29,1058472920454709362),(30,1414163272303001611),(31,12618090910408166268950),(32,2332739577330310856679650824142879),(33,1671368),(34,138549069316129),(35,2028387053007461865898507810070534),(36,138554572242991),(37,1117021915707818015),(38,2765620475870023810483540715731564009005482016),(39,74962256072979097403523103),(40,344406966280501673537914587288527568298016),(41,118208171581585),(42,136351924568095),(43,62128581443601),(45,1117012566837821471),(47,7139717695721011308950481501503494),(50,337600155644440459143092870421594042007583),(51,6511195727108971237884906900283414),(52,15704342561),(54,123323420671525002588905504),(55,176479737143328),(56,3394592752968856231950),(57,129207314366479),(62,97020909228056959447949343),(63,8523382168577357643807),(65,265739867886166038),(66,131956831666209),(68,34758794281953104350126102),(69,594277112176903336191318024217),(71,8523233498112540991520),(72,8671010164365583343730),(73,37783138130466522886570015),(75,9150666024529219026975),(76,1139547609687883890),(77,8670956114025980862598),(78,10505680474749223881622529739658394045558305316882),(79,1747451637243011144),(84,8855256894083166822423),(85,33),(92,39881261899389527615064919489227513878),(95,16108044447),(97,86745039725303814443991066),(99,27506087995559712257204246),(101,1805998431794724936),(102,8523368635791196749847),(103,9335174025712856965339),(105,9731956782),(107,995413717296603162),(108,5132033964928503244747527738875918),(109,34758831188952051725107226),(110,9335133469124001595504),(111,972895731106128019),(112,3357703770620087754766),(114,4766938253766190357717882698653718),(119,1769933346462318598),(123,71947000857817277339193358803594903574),(125,14942272559708702466054),(126,12618550336945597931607),(127,3624255521),(128,465521978768795551508016021619),(129,129207784300683),(131,2676407966503674647104954763182489186366382106),(133,14942272545964605792262),(134,2332739578539273610330769465819168),(135,8855153307995283177584),(137,139103053766856),(138,4612203964823819771929),(139,1416165072811983492244894759123113149406381563602517876753),(141,4125806661722910743014263376384913609589063714),(142,1058466323385147527),(143,15089702383366206349318),(144,1837537374155546696),(146,104576326557677776622018591),(154,132506923581645),(156,1837523629521952844),(157,9335174024612539990130),(158,1080985420160958606),(159,3209999211993493659677),(160,1085496164733935631),(161,1121523314097201198),(165,193519952322577),(168,4422025862299828705672540457263126),(169,8523377664980147126387),(170,26297162157928485549760538),(171,9335174026811630264434),(172,284753715345052498620337020950),(174,18136064221712409725976591),(176,4868318102952823195200553453092895),(178,61356343022191452939870230),(181,8855491097759551512599),(182,1638545),(185,98416089710726),(186,124804368777350),(188,14905419600110310195234),(190,95117554827398),(191,136903762043084),(194,8338914727845095194738),(197,11806997166751857737760),(198,194620672491619),(201,1777868),(202,14362820694),(205,131951999467550),(207,71032915243979706371031154),(208,76170812849650054277324850),(209,102265185058849),(211,224307486441571),(212,1058456975187476648),(214,2213861508018545573910),(215,75264524664630714949877934),(218,9335174030110903435433),(219,127006882013353),(220,1062978719373975691),(221,9335174018015335997554),(226,562998335892750368),(229,131956832157786),(230,241),(232,837765199746654346),(233,9335174026812368273522),(236,8707845090874372104222),(237,2332739577330310879197648960995359),(239,950361788171845811),(241,797232803033186448),(242,1139539913509404845),(243,1058470170803470504),(244,121510733349021),(245,963870386419859479),(249,6369444173129812637842476311650351),(253,36574249064727902658232346),(255,127006076248153),(256,1139547611298889960),(258,1040449724912812182),(260,1072108970797892674968132771862),(261,96723400707168341942788128),(262,14315123789751940145186),(263,4612095878432226017311),(265,136903761952921),(271,1058470171944370350),(272,4560672553392917500983468556426638774195453983),(273,9335137998015349252265),(280,8117553798961654112403),(282,66796509210442440751923222),(283,1558295504352665629),(284,1080990919330291865),(286,93695994163116321102151711),(288,1080984316354281584),(290,74962256073004388922425374),(291,9335174000970690699378),(294,3200501320853966764643850474150350518963355670),(295,284753715345052498620269723679),(296,846816880043695580120248672326),(297,8634112154476527411223),(299,4422025854442142955601773635821590),(300,37782289436121743336136726),(301,1139547609688113266),(302,9187523502580377649304),(303,71335294236808805858263178),(308,1121523314298642585),(312,16108044518),(313,138554573144188),(324,139103053611165),(326,8855419042361449373723),(331,2176931990524217401358),(338,1441218405239021600),(339,37783396492985339040170016),(340,1139539913039519931),(343,136904701657289),(359,396364601467592726),(368,127008022642830),(370,1441220604195176496),(374,1671367),(376,8671010166566418759794),(377,15503909006),(378,75263971181234360897831026),(381,145),(382,120410080870554),(385,1468229558448218118),(404,10551929453568162258958),(405,1531950),(413,1139531116342493384),(417,8338910223695174844530),(438,131957100085276),(452,8080637785666051260531),(454,129758144512200),(456,1085496717511073962),(458,284755831075917288663650066470),(465,98967590625448),(468,127008157393038),(478,131957100593242),(480,1116979579207753758),(487,986399382491603098),(492,1666451723256750181),(512,9187518998432336453766),(517,581900130225687301397571428378),(523,15705333875),(524,129208120270962),(525,15705358563),(526,15436898419),(527,391851652568793113),(528,16108011567),(531,9335174009766783688818),(532,1121523864255914168),(533,15906455694),(534,2007281),(538,129207314366606),(546,9298280541963484373107),(547,1139539913039601778),(555,4612194975766842581024),(556,27506087995559712257204238),(558,1040449722094108817),(559,26296202859679909463449626),(561,11843201539279130345503),(568,1058458625931321514),(571,1058470171004756141),(573,15503917271),(576,579393721486876025016562384936),(579,11585118278274758623263),(587,23624130592),(589,1135039063399170220),(593,136904701567180),(598,1058472916629209118),(599,38386042735230309766337391595998986354),(601,1139547609419415733),(605,986407080079573106),(608,131957100298294),(609,1499182),(611,1941704),(612,1053921485226065969),(613,14362001441),(614,1646737),(615,1080966175620202557),(618,124258908258418),(624,129758144454826),(625,1139547609419391129),(626,139103993176234),(627,139104933027954),(632,9298280541963484332147),(635,1121523315305160857),(639,1932094823784398922),(640,1040449724845506662),(646,15503958231),(648,995313111915511830),(651,1135039063265132763),(664,3449143),(665,247725469376651278),(667,3547451),(668,37782916774058281973399612),(669,27808651527870649867649038),(675,1135026963468754974),(676,3383583),(679,3514655),(680,3547423),(683,14794739135668052885538),(685,3187043),(686,129207314751630),(687,1135039057962598461),(691,10604380193),(692,66499000662538279307149450),(697,1058466323384975474),(700,16926990828139693249576974),(702,3547447),(704,3416379),(708,9187537021624724111406),(713,3547457),(715,8486488680432690946162),(716,193522167373856),(722,990463861641951598581708914770),(724,9187564043225508806808),(725,8043744286519219970071),(726,3383639),(727,136355549888632),(729,3514711),(731,711649014735487006),(732,131956831862838),(733,27808651527885493341773846),(743,247724369865023502),(745,1080944184179867760),(747,1540278906819895321),(748,3209985700644386029599),(751,1053922586415644778),(754,16108044462),(756,3416435),(757,3449203),(764,8043618185727237677083),(766,3383667),(768,1441184320109936669),(769,1693419987324821559),(771,981902925864427635),(772,623994323392626708838778929182),(776,4612172457768638611488),(778,127007150432391),(791,1053941280395296874),(792,1139547609016713330),(795,1080962878159519856),(796,981868287690743863),(805,27808651527870649867649046),(806,111829881506892948957519927),(814,131953609588783),(815,15772262570),(828,28790423584),(833,837768498281513018),(835,203963433877536),(838,981883686357368922),(840,9335151511563212128460),(844,32040297801453765893636102),(849,131953946181686),(850,37783174879837282938126358),(854,9298240006262598221958),(855,14564114486),(857,128655074705455),(871,13758939278),(882,1139531116610953331),(891,8855148803294063091727),(896,1139547610090717298),(897,9298140900131283918875),(928,819742001720664094),(932,131956831666206),(934,2535600816705977789725482202652727),(938,16108011694),(942,8043600154838469697559),(945,6420237140058287759494),(948,3449209),(951,1058473471284658290),(953,128658296979510),(955,819754099772031030),(959,8486484160886587252763),(961,12618482721376321060879),(962,990912328974811250),(963,3383611),(969,1080981568514555993),(970,284753715345052498618726211606),(973,136355549855864),(976,86441553801713007995387935),(978,131956831895610),(979,1040450275608043655),(980,963872585039945786),(981,10551947470165694996494),(982,1288079525166702606),(984,131957100331066),(986,1396182408629731366),(991,4611951761595084128287),(994,2213825479221526577166),(996,76170960220905473531322400),(997,3514721),(998,5718760904668274221073),(1000,19260997664),(1002,3383643),(1003,414381198463688735),(1004,2842939),(1005,2580767),(1006,50581494693917),(1009,3383607),(1013,247724370334834713),(1014,1135044010866049139),(1018,3449175),(1019,131951999451169),(1028,9597673518),(1029,1139547610090455154),(1030,1117024663345430617),(1031,3416411),(1034,981871590654828571),(1036,131957100101662),(1037,8486484121853924925523),(1038,284753715308100463677694885914),(1044,1058466873409265803),(1048,11806479223651947700256),(1049,1139547610761887858),(1050,138554573168812),(1053,4612208486565724749856),(1057,1080990364205138054),(1059,9298275992726473170974),(1060,138553901154417),(1061,1117021357562339383),(1067,129207784136843),(1068,129207314727054),(1071,1666466560019808306),(1074,138554573111420),(1079,139104060407989),(1080,11585073225236054728730),(1083,1040455769877454919),(1085,131951059410991),(1089,1139544860908757149),(1093,8523377665534265466995),(1094,16108011679),(1101,8707921672960638042284),(1102,9335110967620351402099),(1106,26296202859679909463449614),(1110,396334361475235854),(1112,15503794342),(1118,15705358519),(1122,1139539913509396685),(1123,139103993348301),(1127,396334361475235862),(1129,990912328907702387),(1131,5050894460773731803735194545209366),(1133,27649605664),(1134,98416425255046),(1138,16980517022),(1139,10551929453568162258970),(1142,2072817),(1143,1121523315976364201),(1144,1121520564311597170),(1149,127008761045127),(1152,1414199006430904362),(1153,1121516168412733555),(1154,94906506713487256041439262),(1157,127008761372838),(1159,1058466873409683661),(1160,1139547610493157490),(1162,131955087179888),(1163,562999985160183839),(1165,3514715),(1167,8523413693779313803398),(1168,11437373169657520209951),(1172,129207784661162),(1183,120960977551387),(1189,1666456664415027250),(1191,1558357077675171922),(1194,71032472414028946530689139),(1196,1121523315976626377),(1203,1080990917853495440),(1204,131957100052504),(1206,810742502202261534),(1211,8523368639639487447063),(1214,414348759984717846),(1215,1974445),(1217,1860102650487038022),(1218,16174530593),(1221,1139539913509036205),(1225,9335174029561348718773),(1226,270246216292581401),(1229,8560329705972183711912),(1230,23624097824),(1231,8670987640871700512906),(1232,1121523315238314134),(1233,1121528813870227632),(1237,1139539913106604205),(1239,128653464035358),(1240,119857371365409),(1244,1441220604195176480),(1246,1441220604195110944),(1247,1139539913106481325),(1248,1139539913106366621),(1254,1121523315976298665),(1255,131951998918686),(1263,10603585566),(1264,131953878057007),(1265,9298240006267967209642),(1266,1302574),(1269,124806650757288),(1270,11879669806),(1272,921139219441970303187357958226),(1274,1544798451580813362),(1276,1040418382992457758),(1277,11437499272096421175318),(1278,16108044335),(1281,75264524642109965081100456),(1298,193522435842080),(1300,1950076232918024206),(1304,1139547609688113333),(1305,284753715308032908034016804895),(1306,1558366973212639306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x654000806f1371 0xaec0f882d7009a 0x15401c805b00ca 0xbf2000c00d006a) (w 0xda41b286230f9a 0x400c84a70666 0x15401c805b0576 0x94c0334001801a)) (q (w 0x20c413e8195076e 0x106c45e8773030a 0x3409480650002 0x16c02a80390576) (w 0x165c3564001806a 0x16640ca8573023a 0x16e441885910f96 0xe4285805505ae))) (q (q (w 0x1e6c1388755006a 0x16c00680010006 0xa2428f4001829a 0xbaa01ac2b3099e) (w 0x96a01cc2790436 0x4ea026c15702fe 0x92c14f40558376 0x4e42a580290b02)) (q (w 0x16e467812b035a 0x2840c7837111ad 0xc244d08443074e 0x2564021406588a6) (w 0x12743494077918a 0x2361e484ba810f 0x1643ae87ab0c69 0x65423d82e10792)))) (q (q (q (w 0x25605080b5014a 0x1352051c42f0a01 0x8a00dc01b11ba 0xbf41a680e9003e) (w 0x255400e88b1122a 0xccc10f803102ea 0xc00c85e50942 0x17443ae8a28803f)) (q (w 0x8e456841101f2 0xccc20e822f0815 0x2c62ae8042815b 0x1932038c3eb00e1) (w 0x1ba2059c0b70d32 0x1e1205dc6d9144a 0xe2205ec32d069a 0x30600481110672))) (q (q (w 0x215a062c37f01bd 0xf841f383711296 0x31606285b70672 0x174a064c9030145) (w 0x1e9c06240d191f6 0x202c0ef8700818b 0x37e0e3801881ab 0x1ea071c19d0031)) (q (w 0x7c43b1407b83e2 0x3b60f881d081cf 0x62088c1f105b9 0x1e400c4123840e) (w 0x49e23b801880f3 0x247a094c1f11335 0x7c4501412d83e2 0x4ce0f8889a8263))))) (q (q (q (q (w 0x255209cc1f1043d 0x82400c413b83e2 0x51e4e68018828b 0x620a4c1f103c5) (w 0x40c00c414f9316 0x56e0f881ae8207 0x267a0afc1f1095d 0x47400c416383e2)) (q (w 0x5a60f8818a823b 0x620b7c8fb0031 0x7c412f41718372 0x336066801882ef) (w 0xbc20bdc2230031 0xac00c418383e2 0x7e0f8801e8057 0x620a0c1f10281))) (q (q (w 0x185400c40d181a2 0x61600784ca8033 0x10620c4c4530085 0x5a0c5c4150c9a) (w 0x65e1d883b908f6 0x5e20ccc0010e91 0x7340cc40fb81f6 0x20ec3a681848333)) (q (w 0x19dc15d86690a8e 0x6664468198830b 0x171c19d83011305 0xccc2cc855d10b2) (w 0x6620cec075076e 0x48c23e4199839a 0x10c48183330aba 0x1dfa0d5c41d118e)))) (q (q (q (w 0x117c45280e900e6 0x2b4201893e80e7 0x93409540ad8666 0x2b43bf870b1036) (w 0x6ac00b80b50ca2 0x2e20d7c2650332 0x127c32a80ad0066 0x8bc05a8083035e)) (q (w 0x6640d580170f4a 0x3e406b40ad84ca 0x1e94223804d0396 0x10aa026c199015a) (w 0x100c01688331012 0xacc04c40d78666 0x1dfc2dd81ad07d6 0x18c41b880d70396))) (q (q (w 0x4fc03986510452 0x26605a87a50332 0x18ea06bc34d02ad 0x26413a827b084e) (w 0x64c12d40998332 0xbe146802e82af 0x4fc32a81570806 0x35c13280170f4a)) (q (w 0x109c31f413f8332 0x127c09f827504f6 0x13400b80d70132 0x6641328749015a) (w 0x13621089e5010a 0x239c00a8167008d 0xf3a00ac329047a 0xc140e580e90666)))))) (q (q (q (q (q (w 0x1e1c1d6848710e2 0x18ec2c580a10792 0x4544dc86a5002e 0x68439b80730576) (w 0x8bc026819904ca 0x6f449440478e92 0x1d1415d87bf02c2 0x10740268047093e)) (q (w 0x11e3a487a5045e 0x36a039c3330135 0x72c3bf83f108ae 0xcc42482bb093e) (w 0x1343a480470a2e 0x10844f287a5083a 0x18ea019c88d010a 0x2d40528017011a))) (q (q (w 0x1442023c2650142 0xccc2b9878501d2 0xf9c02c8070810b 0x1b2038c333086a) (w 0x9dc4de84570052 0x15240d6858b0b8e 0x5c03880e90256 0x1a3c38b8047010a)) (q (w 0xa615d8265093e 0xc04487837102a9 0x5c074811903d2 0x10d42ae88590162) (w 0xc4421802b023a 0x9940cc80030052 0x13443280330336 0xa404981ca8053)))) (q (q (q (w 0x1e940cd88650576 0x1c3a014c033009a 0xa2019c4a1041e 0xa621089e50842) (w 0xa40a6888d0e91 0x239c07480708053 0x1e843ed8486808f 0xc9c23f8538809b)) (q (w 0xa2042c47d08ea 0x27942b34029839a 0x24e23182e6811b 0x279433a83b70489) (w 0x27941224099802e 0x26204dc47b0762 0x26c13280290096 0x266014804b04ca))) (q (q (w 0x26e33a88470309 0x25b204cc0ab0131 0x25fc0bd80510596 0xfac06240518cea) (w 0x20ec1d883c10bfa 0x20c415d82a70b16 0x14433b88470136 0x8bc13286750e82)) (q (w 0x19dc037820a80a3 0x10a037c3b7054e 0x63c0de82050722 0x1f8c3c387b5053a) (w 0x7ec2c580a1102a 0x191415c86010112 0x1d04037801700a2 0x261411782650cea))))) (q (q (q (q (w 0x264014804b0cc6 0x1be4f0805193ca 0xbac2c881ff0cf1 0x28422e409990f6) (w 0x26402986550112 0x9f4014804b139e 0x14e028806f0942 0x62c301818f10ed)) (q (w 0x17f43b487b50732 0x162c2c787e30b5a 0x6340fb83948113 0xbac15a820d0ab6) (w 0x11841ba8089054a 0x22613e822f085e 0x1c3c060819d0ba5 0x203415387450112))) (q (q (w 0x1c7c0028053002e 0x99413e84a10d2e 0xa40258051139e 0x12843a1405380de) (w 0x146055805100a6 0xb92029c3330711 0x164c2be853703e6 0x734028406f8576)) (q (w 0x22603a813a80a3 0x17bc3c3803d0165 0x1a94037858b015e 0xf615d822f1372) (w 0x1be05b819104d9 0x8401d809102bd 0xe1c0cf40218832 0x128400281390123)))) (q (q (q (w 0x12c25680210832 0x144256826513ca 0x12e0e680290096 0xa7414f81bf01f5) (w 0x236c3f1878700de 0x11ea028c27904ee 0xccc0d4406f8792 0x26e10984e28133)) (q (w 0x64c51880cf04b9 0x53c0a380990136 0x12c01488c50222 0x231c25140a184ca) (w 0x2be014804b015b 0x2c63418a330d19 0x12c059c8c70135 0x1ea40088634816f))) (q (q (w 0xe408d4011802e 0x162c383868b0073 0x1f8c15b80f90bd2 0x27ec049845f0aee) (w 0x92405b8011045e 0x5c05a80b90162 0x10bc2308265015e 0x12c0a3850b09ea)) (q (w 0x562058c14f0052 0x5c31681eb0772 0x19a446380ad0136 0x284058866312da) (w 0xa4088814f028e 0x12ca050c2650096 0x231402580990326 0xa4088814f028e))))))) (q (q (q (q (q (q (w 0x592058c2650096 0x1a0c34681a906ea 0x18e412780108173 0x2e425980b70762) (w 0x9940578017016a 0x53c014804b028e 0x2cc31640af84ea 0x9ec05880af12da)) (q (w 0x51c0a780a104ea 0x99402580290222 0x5fc03280428143 0x50a032c0290096) (w 0x26ac0ba89eb0622 0x5c443785690462 0x19424683ff0662 0x99402580290222))) (q (q (w 0x37c27040af882a 0x12c04d8099091e 0x64c0c4825c8133 0x284057889d0132) (w 0x99402580290222 0x50c18380428133 0x284057889d0132 0x99402580290222)) (q (w 0x5fc44580428133 0x1234286886e815f 0xa402580b1815e 0x37c27280ae8167) (w 0x2de014804b015f 0xa405cc30b0285 0x2dc4f540c58096 0x10aa059c0b3018a)))) (q (q (q (w 0xacc02c851b08de 0x220a05bc093114a 0xdd404d8257080a 0x13b400b86d90022) (w 0x193c1448882818b 0x14141d88453049e 0x20c05b82750966 0x2d427680c5045e)) (q (w 0x28404c80b3002e 0x99402580290222 0xdd451a89c0818b 0x2da013c6d9004e) (w 0x17bc013822f10be 0x2d420a81450b86 0x123c23c8327002e 0x26405080b301be))) (q (q (w 0x12fa05bc2650222 0x17ac4f8803f0726 0xdd42de85f10fea 0x1b6c36c80270aae) (w 0x9e0ea850b0d02 0x33e10981890a11 0x33c31c8375018d 0x9e413b802709ca)) (q (w 0x11e419380b704ea 0x105427a848f01be 0x2640598017016a 0x12c01481110142) (w 0xec4167402784ca 0x1b64008837509ee 0x5c05a80290096 0x17a408d401184ca))))) (q (q (q (q (w 0x1c1c34582b7056a 0x27ec07280930aee 0x10bc2308011045e 0x5c05a850b09ea) (w 0xc040d282650166 0x2de014804b0286 0x44128822f13e9 0x141428484d70762)) (q (w 0x50c18080b704ea 0x31401389eb08aa 0xa408880b3002e 0x28420a82650096) (w 0x2bc4f540118132 0x146a013c0b10172 0x13b4165809b091a 0x50c07e84f6815f))) (q (q (w 0x2ce4a784788163 0x123c06f82cd03b2 0x18b405780b113d6 0x16cc48d89050bae) (w 0xdd42f785ed0a6e 0x8bc01380170316 0x26400886630cd2 0x12c01481110142)) (q (w 0x13b4100401184ca 0x25fc244817b000e 0x9940888011089a 0x5da003c0290096) (w 0xffc198851f1052 0x10540324011891a 0x9e014804b00ee 0x128400280890ba5)))) (q (q (q (w 0x4401380c100cb 0x10a2008c00713ca 0x115421e843b0362 0x2a413d8158804f) (w 0x1c3c04d863f0f26 0x9c25086e30c6e 0xa40258133091a 0x622013c265002e)) (q (w 0x7940f38129068e 0x2b401381870302 0xa400389e504ca 0x54a013c0110096) (w 0x128400280c9026e 0x1de025802913ca 0x2bc4f5899d09ed 0x175c11b863f0caa))) (q (q (w 0x17b42d9891b0f96 0x1b8c38783750c9a 0x1dc00b84150942 0x9c025802913ca) (w 0x22613280070022 0x8dc32a84971381 0x19342f6891b0f96 0x1284371870f06ea)) (q (w 0x105403b80170112 0x27941328011004e 0x10b41004007800e 0x12c003844d0912) (w 0x145c003c0ab0052 0x68c0234011839a 0x3b423c40278cc6 0x1f42023c0030666)))))) (q (q (q (q (q (w 0x1fb2013c0270346 0x11e40918859086e 0x4424d83330326 0x11c014804b000e) (w 0x460e680070936 0x6401681230279 0x44198847906c6 0x11c00388350052)) (q (w 0x6da023c007106a 0x52448788d30742 0xdac22284f113da 0xcc402383911346) (w 0x1c014804b0022 0x171c0558a248023 0xfc41ba83d30faa 0x11e00386e90db2))) (q (q (w 0x19dc38a87031039 0x226512866880ef 0x239c14682170029 0x26e44de82790112) (w 0x14c42f5858b07b2 0x160c3c3854f0f96 0x1dc15d829d0b0a 0x5c023822f000e)) (q (w 0xe8c12489e504ca 0x12c4f18147037a 0x560088029000e 0x1de33b81db0e29) (w 0x1b41bb84570139 0x17442f78221098a 0x24c07b827704f2 0x1c1c334868b0b56)))) (q (q (q (w 0x8bc13280170e1e 0x115c34340898576 0x1341f8818b0ce2 0x5c21784610112) (w 0xaec20a822f04ca 0x99400b846100ee 0x279404cc415045e 0x11c0148007002a)) (q (w 0x441328017064e 0xf4c3ec829c802b 0x207407c85470576 0x13fa050c375045e) (w 0x62c02085ed0a8e 0x2840de8475082a 0x11844d8804506ea 0x11c00a89e5045e))) (q (q (w 0xa40088007064e 0xca200ac265002e 0x171c2a885ad0f06 0x10605a840f0ba2) (w 0xfc402089e50cc5 0x1b641ba80070dd2 0x12c01484a3002e 0x27940d1404584ca)) (q (w 0x14dc4804045808a 0x2644d8818b0bde 0x11411789e500ee 0x11cc23c8415037a) (w 0x9942518017002a 0x44014804b08c2 0x42a00ac0070936 0x2544be812f00ba))))) (q (q (q (q (w 0xb044f281790cc6 0x9e42c9855105d2 0x15c10e85d104ee 0x1b6430c83f10176) (w 0x1a0436d86e30dd2 0x116025802904ca 0x25606481230cbd 0x25404c883508e5)) (q (w 0x114197804b0052 0x1c008801506c6 0xf2402c8022812b 0x99423d80c90762) (w 0x69a011c04b0052 0x1c5434580890442 0x99400b870f0e0e 0x2344f280948113))) (q (q (w 0x19c200ac01506c6 0x12843a2870f041e 0xf2046c00713c2 0xfc415d822f00a2) (w 0x32403a810e807b 0x1d14387803d002e 0x128434b871f000a 0x1184132808d13c2)) (q (w 0x1c0258029085e 0x14625087f6807b 0x5401ec0ab0079 0x196a008c1cd0022) (w 0x1c405a81050106 0xaec22b40158cee 0x9c11780150c22 0xb400b803107d6)))) (q (q (q (w 0x11fc25189e502fa 0xccc23c84710032 0x12c01482650006 0x5600880df000e) (w 0x27941b180230c11 0x1c02580290946 0xc9c0204023802a 0x198c00b8375008e)) (q (w 0xfc41b189e50946 0x99437486d9008a 0x54003804b0052 0x27a011c023004f) (w 0x2d42ad864b076a 0xdd40c680f9049e 0x1cac38a80770cee 0x9dc0444041845e))) (q (q (w 0x5c117804d0126 0x212023c2bb04ca 0x11c334854706ea 0x37c21780410576) (w 0x26413280170022 0x54011802708c2 0x1e4f28029000e 0xa4003801f0079)) (q (w 0x4403289ce8023 0x734003803d0006 0x5b402240078156 0xabc13281d30a2e) (w 0xa400384190096 0x10a008c6e30942 0x6c01d82f5024e 0x145c2c4816f0206)))))))) (q (q (q (q (q (q (q (w 0x12200ac419055e 0x145c00880150066 0x994025841903a6 0xa4003846113f2) (w 0x128400280908023 0x74c28b80150042 0x994014804b0832 0x10a002c011000e)) (q (w 0x244004c00902c6 0x74c28b82af002a 0xa4003800f0832 0x16002804b04ca) (w 0x11343b7813505d9 0x12c0038419000a 0x1e13880058052 0x2062007c6e50085))) (q (q (w 0x1c006801193ca 0x14cc4b4400d800a 0x28c02c80791032 0x6e20b82af0472) (w 0xadc2f4858b0071 0x24c2bb87e3056a 0x189200fc22f1242 0x1b941de811706c6)) (q (w 0x6c40c84f50a16 0x1c3d8822f001a 0x1424e86930e36 0x9ec067863c8043) (w 0x1a4c00f82750042 0x142c217849d0e36 0x3400d801709ea 0x99400387b1045e)))) (q (q (q (w 0x1e4a00fc0051032 0xef4146824f020e 0xabc40c801f001e 0x3400d8017082e) (w 0x1400387b1045e 0x2062006c9e504ca 0x34007c9e5029a 0x1b43e4400d800a)) (q (w 0x88404085d1013a 0x127438d85df01ee 0x24c13c8277010e 0x34200fc22f0576) (w 0xc00f80030062 0x5c0b5804d077a 0x2064000816f0036 0x1c217841704ca))) (q (q (w 0x1ec4117800d04e6 0x1400789e5000a 0x264a006c00513fa 0x99440580d504aa) (w 0x128a00dc00d000a 0x1e400fc30b0d9e 0x8e00287b08043 0x1c002808f0b5d)) (q (w 0xa64f28670804f 0x1401389fd0002 0xa241b18690804f 0xd242154033899a) (w 0x9c24e80688073 0x2fc3384027800a 0x9e0008005004e 0x1f2c12d83b10295))))) (q (q (q (q (w 0xbac02b859107d6 0xb34165862e8077 0x9d4488824708aa 0x127431284c90076) (w 0x6c20d84e70066 0xba2019c00d000a 0x1f442c583fb00b6 0x5c05a88e70a92)) (q (w 0xae44ca863d00de 0xdb438d869301d6 0x8c1328033093a 0x9c002801b0836) (w 0xaa008c0050022 0x11ec1d4828d0016 0x2e4f2867100aa 0xac41980390d21))) (q (q (w 0xae27380310806 0x2794338800b005d 0x1400d841b0022 0x1952017c00d004e) (w 0xbc1e8802b0026 0x1ce438f86970046 0x2794338800b002e 0x1400d841b0022)) (q (w 0x3c132800d004e 0x9cc00289fd000a 0x9641de400b800a 0x2f4337827b014a) (w 0x1bc25180210c7a 0xca402e805e8023 0xbec2a487cb0c4a 0x162c2c880f101ea)))) (q (q (q (w 0x21c15d89b9035a 0x4400b80b50e36 0x9c003800b093a 0x994002800d0046) (w 0x152408f88e68027 0x18442c5805d0242 0x132431289bd0f8a 0x4c13c848105f6)) (q (w 0x21c15d83b50766 0x4400b80b50e36 0x9c003800b093a 0x994002800d0046) (w 0xaec03389b88037 0xbec26481c48043 0x6c13b80128057 0x4400b802b076a))) (q (q (w 0x9c003800b093a 0x994002800d0046 0xff422b87dc8023 0x27944fc40138576) (w 0x1c006849d0022 0xbec19689668023 0xc2e9801901c6 0xfc4061401b8062)) (q (w 0x6c1de828d0f42 0x9c132806f002e 0x8c00582bb000e 0x6e00280110e72) (w 0x65c010807f002d 0x18fc13d80a50116 0x8c00682650036 0xa4008800b000e)))))) (q (q (q (q (q (w 0x1e00289fd0022 0x1400389fd001d 0x5fc2d44005839a 0x124c0da81b1019e) (w 0x113421e815b0262 0x2e00285b8800f 0x400284c30cc1 0x130c005400d93ca)) (q (w 0x192400986d28017 0xb42ae80730226 0x26f4369400f8666 0x174432485930806) (w 0x185c207821d052e 0xfac007805901a6 0x1b341998019005a 0x33411a400f8982))) (q (q (w 0x1dda008c2931462 0xabc0a782891462 0x2c43bb4013828e 0xfac4bb87f51382) (w 0x4943eb81510b7a 0x1b0c1ba86610d7a 0x14357847b002e 0x1ddc14a86328033)) (q (w 0x10dc4e0841f0a12 0xc9c1af813d0602 0xbec01b80130032 0x1b3424e85f9002e) (w 0x3c23d86c30982 0x2c35786bd0cc2 0x12ca00cc005001a 0x10542d240118022)))) (q (q (q (w 0xcfc00985e90196 0xdc2a583b50766 0x1eb4070853b08b2 0x4400c805901a6) (w 0x17e436284f50a16 0x1274260801706ea 0x3c357847b0d86 0x2c00686bd0cc2)) (q (w 0x26f2008c0050d9a 0xaec1f8845700fa 0x3c36180110da6 0x1435e86cd0cc2) (w 0x3e4f284c30016 0x3c26081d30029 0x130c002800d0016 0x2e0e6800501fe))) (q (q (w 0x277c005400d8842 0x128400540018002 0x1600286cd001f 0x2008c9e10015) (w 0x60e6800505b2 0x1ea009c1110015 0xb4089855d06ce 0x39a00ac0030666)) (q (w 0x32419784e50802 0x33a00cc0150946 0x29c3ca401b8522 0x362010c7930c7e) (w 0x12340de803502ba 0x84134801b09ca 0x19c4387828d06ea 0x640ca8011001e))))) (q (q (q (q (w 0x4c012800b002a 0x90200ac00d0002 0x9400580030942 0x1c3a00dc0010026) (w 0x2c0078745122e 0x273c008801b002a 0x5cc1a1400f8016 0x79c19783370946)) (q (w 0x23bc15788f10012 0x3400784190306 0x400980250016 0x27f400589cf029a) (w 0x12000c1cd0016 0x60e6800105b2 0x42400040058392 0x2e16880008013))) (q (q (w 0x2006c32b0001 0xaa4000400f85aa 0x4e4df80008023 0x200ac6a30001) (w 0x404000401b81ba 0x734210800c8003 0x173c0fb826a8043 0x27f2011c0a504f6)) (q (w 0x32012c00d0282 0x74096402793fa 0x2d400b82f31216 0x1c252884b0af2) (w 0x840068025004e 0x1acc00689af082e 0x277c0064007801a 0x41ef8478803b)))) (q (q (q (w 0x18dc0028013091e 0x84c04d84f70036 0x4430340018062 0x3400f84a30032) (w 0x644e80008023 0x4c24783eb0165 0x138c27b8637000a 0x1c3c1ba803f0762)) (q (w 0x1284011863f0002 0x153440785310fea 0x2d400683290a96 0x9d42ec4001802e) (w 0x7e43f5863f019e 0x128437b836303fa 0x4400b88ed0002 0x740108007001a))) (q (q (w 0x1604b800c8003 0x60e6801d0002 0x400688e50cb9 0x1e024800c8003) (w 0x18fc2e7836310f5 0x46006806f0946 0x157c1af806b02d1 0x14c0ba8009061e)) (q (w 0xccc00185170062 0x24512870e8013 0xca42a4858b0b8e 0x12840278011002e) (w 0x344fe8007001a 0x216418781748013 0xe00185170062 0xc0c1cf85ad11b5))))))) (q (q (q (w 0x16841f8810d076a 0x18c03080f301de 0xdd405a8697001a 0xfc432540118e1e) (w 0xc38783750022 0x13c00f8017016a 0x10bc00684610942 0x40048059000e)) (q (w 0x73400689fd0042 0x44e7800c8003 0x2c0e68015039a 0xe028800c8003) (w 0x261400040078002 0xe32000c00f000e 0x420c82af098e 0x12b4002800d0842))) (q (w 0x2c00684210002 0xda40018001839a 0x9a000c0010ace 0x78001039a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h32 h48 h55 h59 h61 h95 h96 h97 h103 h104 h106
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1157 95),Z2364,Z3868⟩,⟨Z406,(R u32 Z1406 32),Z2755,Z3985⟩,⟨Z646,Z1746,Z3117,Z4121⟩,⟨(R u82 Z906 82),Z2106,Z3591,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1212,(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2815 55) 63),Z4016⟩,⟨Z719,(R u104 (R u98 Z1837 98) 104),(R Z3229 u128 128),Z4146⟩,⟨Z964,Z2198,Z3644,Z964⟩⟩,⟨⟨(R u1 Z213 1),Z1283,(R Z2644 u123 123),Z3937⟩,⟨Z545,(R u32 Z1515 32),(R (R Z2934 u59 59) u61 61),Z4039⟩,⟨(R u48 Z781 48),(R u34 Z1911 34),Z3437,Z4162⟩,⟨Z1032,(R u48 Z2242 48),Z3739,Z1032⟩⟩,⟨⟨Z314,(R u82 Z1332 82),Z2700,Z3964⟩,⟨Z614,(R u32 Z1620 32),Z2989,Z4060⟩,⟨Z808,(R u104 (R u103 Z2040 103) 104),Z3505,Z808⟩,⟨(R u18 Z1089 18),(R (R Z2323 u111 111) u125 125),Z3821,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1178 u119 119),(R (R Z2381 u106 106) u112 112),Z3878⟩,⟨(R u65 Z441 65),Z1423,Z2781,Z3996⟩,⟨Z654,Z1780,(R (R Z3122 u123 123) u128 128),Z4126⟩,⟨(R u82 Z912 82),(R (R Z2114 u97 97) u106 106),Z3613,(R u82 Z912 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1235,(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨Z522,(R u95 Z1476 95),(R u55 (R Z2829 u39 39) 55),Z4023⟩,⟨Z724,Z1872,Z3323,Z4150⟩,⟨(R u18 Z974 18),(R Z2218 u111 111),Z3704,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1288,Z2652,Z3944⟩,⟨Z551,Z1536,Z2947,Z4044⟩,⟨(R u32 Z785 32),(R u98 Z1937 98),Z3460,Z4166⟩,⟨Z1058,Z2259,Z3759,Z1058⟩⟩,⟨⟨Z331,(R (R Z1364 u31 31) u59 59),(R u55 Z2712 55),Z3971⟩,⟨Z618,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2995,Z4064⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 (R u103 Z2047 103) 104),Z3546,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3835,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z1190 32),(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z3897⟩,⟨(R u65 Z449 65),Z1430,Z2789,Z4006⟩,⟨Z659,Z1792,(R (R Z3200 u61 61) u64 64),Z4130⟩,⟨Z934,(R u34 Z2128 34),Z3618,Z934⟩⟩,⟨⟨(R Z190 u66 66),Z1256,(R u55 Z2601 55),Z3922⟩,⟨Z529,(R Z1498 u125 125),(R u55 Z2866 55),Z4028⟩,⟨Z761,Z1886,Z3333,Z4154⟩,⟨(R u82 Z998 82),Z2223,Z3719,(R u82 Z998 82)⟩⟩,⟨⟨Z262,(R u18 Z1305 18),Z2680,Z3955⟩,⟨Z558,(R u127 (R u95 Z1592 95) 127),(R (R Z2960 u123 123) u125 125),Z4048⟩,⟨(R u48 Z792 48),(R u104 (R u98 Z1944 98) 104),Z3467,(R u48 Z792 48)⟩,⟨Z1070,Z2276,Z3764,Z1070⟩⟩,⟨⟨(R u103 Z341 103),(R u95 Z1384 95),Z2736,Z3977⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),(R Z3016 u106 106),Z4093⟩,⟨(R u82 (R u65 Z862 65) 82),Z2064,Z3560,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R u48 Z2332 48),Z3847,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1199 32),Z2525,Z3902⟩,⟨(R Z483 u2 2),Z1447,Z2804,Z4010⟩,⟨Z665,(R u104 (R u98 Z1826 98) 104),(R (R Z3224 u125 125) u128 128),Z4142⟩,⟨Z952,(R (R Z2191 u47 47) u59 59),Z3637,Z952⟩⟩,⟨⟨(R u1 Z206 1),Z1271,Z2624,Z3930⟩,⟨Z539,(R u32 Z1503 32),(R (R Z2907 u119 119) u128 128),Z4032⟩,⟨(R Z772 u111 111),Z1898,Z3341,Z4158⟩,⟨(R u82 Z1011 82),(R u48 Z2230 48),Z3733,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2691,Z3959⟩,⟨Z564,(R u127 (R u95 Z1598 95) 127),Z2966,Z4055⟩,⟨(R u48 (R u32 Z796 32) 48),(R u104 (R u103 Z1985 103) 104),Z3493,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u18 Z1081 18),(R (R Z2302 u47 47) u61 61),Z3774,(R u18 Z1081 18)⟩⟩,⟨⟨(R u103 Z346 103),(R u32 Z1399 32),(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨Z634,(R u98 Z1735 98),(R (R Z3093 u59 59) u64 64),Z4117⟩,⟨(R u18 (R Z900 u2 2) 18),Z2086,Z3575,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u55 Z1139 55),(R u48 Z2343 48),Z3858,(R u55 Z1139 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1160 95),Z2365,Z3873⟩,⟨(R u1 Z411 1),(R u32 Z1407 32),Z2767,Z3986⟩,⟨Z648,(R Z1769 u39 39),(R (R Z3118 u123 123) u128 128),Z4122⟩,⟨(R u82 Z907 82),Z2109,Z3593,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R u63 (R u55 Z2817 55) 63),Z4017⟩,⟨Z720,(R u98 Z1839 98),Z3317,Z4147⟩,⟨Z967,Z2200,Z3651,Z967⟩⟩,⟨⟨(R u65 Z227 65),Z1285,(R (R Z2645 u119 119) u123 123),Z3938⟩,⟨Z546,(R u32 Z1516 32),(R (R Z2935 u59 59) u61 61),Z4040⟩,⟨Z782,(R u34 Z1922 34),Z3439,Z4163⟩,⟨Z1043,Z2247,Z3741,Z1043⟩⟩,⟨⟨Z317,Z1337,(R u55 Z2701 55),Z3965⟩,⟨Z615,(R u32 (R Z1627 u31 31) 32),Z2990,Z4061⟩,⟨Z814,(R u104 (R u103 Z2041 103) 104),Z3521,Z814⟩,⟨(R u82 Z1103 82),(R Z2324 u111 111),Z3823,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1182,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3881⟩,⟨(R u65 Z443 65),Z1424,Z2782,Z3997⟩,⟨Z656,(R u103 Z1789 103),Z3177,Z4127⟩,⟨(R u82 Z914 82),(R (R Z2115 u97 97) u106 106),Z3614,(R u82 Z914 82)⟩⟩,⟨⟨Z172,Z1236,(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨Z524,Z1478,Z2859,Z4024⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1875 u39 39),Z3325,Z4151⟩,⟨(R u18 Z981 18),(R (R Z2219 u111 111) u123 123),Z3706,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1290 18),Z2664,Z3945⟩,⟨Z554,Z1545,Z2948,Z4045⟩,⟨(R u48 Z786 48),(R u98 Z1938 98),Z3462,Z4167⟩,⟨Z1059,Z2269,Z3760,Z1059⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1366 u31 31) u59 59),(R u55 Z2713 55),Z3974⟩,⟨Z621,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2998,Z4081⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 Z2053 104),Z3547,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2329,Z3837,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1191 32),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3899⟩,⟨(R u65 Z450 65),Z1436,Z2793,Z4007⟩,⟨Z660,Z1799,(R (R Z3201 u61 61) u64 64),Z4131⟩,⟨Z935,(R u34 Z2131 34),Z3619,Z935⟩⟩,⟨⟨Z194,Z1259,(R u55 Z2606 55),Z3923⟩,⟨Z530,Z1500,(R (R Z2885 u40 40) u64 64),Z4029⟩,⟨(R u95 Z762 95),(R u103 Z1892 103),Z3335,Z4155⟩,⟨(R u82 Z1000 82),(R u48 Z2224 48),Z3722,(R u82 Z1000 82)⟩⟩,⟨⟨Z275,(R u82 Z1316 82),Z2681,Z3956⟩,⟨Z559,(R u127 (R u95 Z1594 95) 127),(R (R Z2961 u123 123) u125 125),Z4049⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1948 98),Z3488,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1074,(R (R Z2297 u47 47) u61 61),Z3765,Z1074⟩⟩,⟨⟨(R u103 Z342 103),(R Z1391 u123 123),(R (R Z2747 u119 119) u125 125),Z3978⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),(R Z3017 u106 106),Z4095⟩,⟨(R u82 (R u65 Z864 65) 82),Z2070,Z3561,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1130,(R u48 Z2333 48),Z3848,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1200 32),(R Z2537 u97 97),Z3904⟩,⟨Z486,Z1453,Z2805,Z4012⟩,⟨Z694,(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128),Z4143⟩,⟨Z961,(R (R Z2193 u47 47) u59 59),Z3639,Z961⟩⟩,⟨⟨(R u1 Z207 1),Z1277,(R (R Z2641 u119 119) u123 123),Z3934⟩,⟨Z541,(R u32 Z1504 32),Z2912,Z4033⟩,⟨Z777,(R Z1903 u97 97),Z3359,Z4159⟩,⟨(R u82 Z1012 82),Z2233,Z3735,(R u82 Z1012 82)⟩⟩,⟨⟨Z302,(R u82 Z1325 82),Z2693,Z3960⟩,⟨Z565,(R u127 (R u95 Z1599 95) 127),Z2969,Z4057⟩,⟨(R u48 (R u32 Z797 32) 48),(R u104 (R u103 Z1988 103) 104),Z3495,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u18 Z1082 18),Z2307,Z3813,(R u18 Z1082 18)⟩⟩,⟨⟨Z347,(R u32 Z1400 32),(R Z2751 u125 125),Z3982⟩,⟨Z637,(R u98 Z1737 98),(R (R Z3094 u59 59) u64 64),Z4118⟩,⟨(R u82 Z901 82),Z2089,Z3578,(R u82 Z901 82)⟩,⟨(R u55 Z1145 55),(R u48 Z2344 48),Z3860,(R u55 Z1145 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1166 95),Z2375,Z3874⟩,⟨(R u1 Z417 1),(R u32 Z1412 32),Z2768,Z3991⟩,⟨Z651,(R u103 Z1777 103),(R (R Z3119 u123 123) u128 128),Z4123⟩,⟨(R u82 Z909 82),(R (R Z2111 u97 97) u106 106),Z3595,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1218,(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨Z518,(R u95 Z1474 95),(R u63 (R u55 Z2821 55) 63),Z4018⟩,⟨Z721,(R u98 Z1841 98),Z3318,Z4148⟩,⟨Z970,Z2211,Z3661,Z970⟩⟩,⟨⟨(R u65 Z231 65),Z1286,(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨Z547,Z1533,(R (R Z2938 u59 59) u61 61),Z4042⟩,⟨(R u32 Z783 32),(R u104 (R u98 Z1932 98) 104),Z3452,Z4164⟩,⟨Z1046,Z2257,Z3756,Z1046⟩⟩,⟨⟨Z328,Z1341,(R u55 Z2703 55),Z3967⟩,⟨Z616,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2991,Z4062⟩,⟨(R (R Z828 u96 96) u112 112),(R u104 (R u103 Z2043 103) 104),Z3524,(R (R Z828 u96 96) u112 112)⟩,⟨(R u82 Z1107 82),(R (R Z2325 u111 111) u125 125),Z3829,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1184 32),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3895⟩,⟨(R u65 Z446 65),Z1428,Z2787,Z3998⟩,⟨Z657,(R u103 Z1790 103),(R (R Z3198 u61 61) u64 64),Z4128⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2116 u97 97),Z3615,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z184,Z1247,(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨Z525,(R u95 Z1484 95),(R u55 Z2860 55),Z4026⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z1880 103),Z3327,Z4152⟩,⟨(R u18 Z982 18),(R (R Z2221 u111 111) u123 123),Z3716,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),Z2678,Z3950⟩,⟨Z556,Z1546,Z2958,Z4046⟩,⟨(R u48 (R u32 Z787 32) 48),(R u104 (R u98 Z1942 98) 104),Z3463,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1064,(R (R Z2271 u106 106) u112 112),Z3762,Z1064⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z1367 u31 31) u59 59),(R u55 Z2716 55),Z3975⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),Z3004,Z4083⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 Z2056 104),Z3553,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),(R u48 Z2330 48),Z3840,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1196 32),Z2488,Z3900⟩,⟨(R u65 Z452 65),Z1440,Z2794,Z4008⟩,⟨Z663,(R u34 Z1802 34),Z3220,Z4132⟩,⟨Z940,Z2170,Z3620,Z940⟩⟩,⟨⟨(R u1 Z195 1),Z1265,(R u55 Z2607 55),Z3924⟩,⟨Z531,(R u32 Z1501 32),(R u104 Z2897 104),Z4030⟩,⟨(R u95 Z764 95),(R u103 Z1893 103),Z3337,Z4156⟩,⟨(R u82 Z1007 82),(R u48 Z2228 48),Z3724,(R u82 Z1007 82)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),Z2682,Z3957⟩,⟨Z560,(R u127 (R u95 Z1595 95) 127),(R (R Z2964 u123 123) u125 125),Z4051⟩,⟨(R u32 Z794 32),(R u98 Z1949 98),Z3489,(R u32 Z794 32)⟩,⟨Z1076,(R (R Z2299 u47 47) u61 61),Z3767,Z1076⟩⟩,⟨⟨(R u103 Z344 103),Z1394,(R (R Z2748 u119 119) u125 125),Z3979⟩,⟨Z632,(R u34 Z1719 34),Z3071,Z4114⟩,⟨(R u82 (R u65 Z866 65) 82),Z2076,Z3572,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u55 Z1133 55),(R u48 Z2341 48),Z3849,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1202 32),(R Z2538 u97 97),Z3907⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2808 55) 63),Z4013⟩,⟨Z695,(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),Z4144⟩,⟨Z962,(R (R Z2195 u47 47) u59 59),Z3641,Z962⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R (R Z2642 u119 119) u123 123),Z3935⟩,⟨Z542,Z1510,Z2922,Z4034⟩,⟨Z778,Z1905,Z3399,Z4160⟩,⟨Z1023,(R u48 Z2235 48),Z3737,Z1023⟩⟩,⟨⟨Z305,(R u82 Z1329 82),Z2696,Z3962⟩,⟨Z588,(R (R u95 Z1600 95) u96 96),Z2971,Z4058⟩,⟨Z804,(R u103 Z1997 103),Z3496,Z804⟩,⟨(R u18 Z1087 18),Z2309,Z3816,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z378 u40 40),(R u32 Z1401 32),(R (R Z2752 u119 119) u125 125),Z3983⟩,⟨Z638,(R u98 Z1740 98),(R (R Z3096 u59 59) u64 64),Z4119⟩,⟨(R u82 Z902 82),Z2102,Z3579,(R u82 Z902 82)⟩,⟨(R u55 Z1148 55),(R u48 Z2345 48),Z3861,(R u55 Z1148 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z1169 95),(R (R Z2377 u106 106) u112 112),Z3875⟩,⟨(R u65 Z440 65),(R u32 Z1413 32),Z2776,Z3995⟩,⟨Z653,(R u103 Z1778 103),(R (R Z3120 u123 123) u128 128),Z4125⟩,⟨(R u82 Z910 82),(R (R Z2112 u97 97) u106 106),Z3596,(R u82 Z910 82)⟩⟩,⟨⟨Z139,(R Z1229 u96 96),(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z519,(R u95 Z1475 95),(R u63 (R u55 Z2824 55) 63),Z4020⟩,⟨Z722,Z1852,Z3319,Z4149⟩,⟨(R u18 Z971 18),(R (R Z2217 u111 111) u123 123),Z3670,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1287,Z2647,Z3943⟩,⟨Z548,Z1535,Z2946,Z4043⟩,⟨(R u48 Z784 48),(R u98 Z1936 98),Z3456,Z4165⟩,⟨Z1053,Z2258,Z3758,Z1053⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1363 u31 31) u59 59),(R u55 Z2704 55),Z3970⟩,⟨Z617,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2992,Z4063⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 (R u103 Z2044 103) 104),Z3525,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),(R (R Z2326 u111 111) u125 125),Z3833,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1187 32),(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3896⟩,⟨(R u65 Z447 65),Z1429,Z2788,Z4005⟩,⟨Z658,(R u103 Z1791 103),(R (R Z3199 u61 61) u64 64),Z4129⟩,⟨Z917,(R u34 Z2125 34),Z3616,Z917⟩⟩,⟨⟨Z185,Z1248,Z2594,Z3921⟩,⟨Z528,(R u95 Z1487 95),(R u55 Z2863 55),Z4027⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 Z1881 103),Z3328,Z4153⟩,⟨(R u82 Z997 82),(R (R Z2222 u111 111) u123 123),Z3718,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),Z2679,Z3951⟩,⟨Z557,(R Z1547 u96 96),(R (R Z2959 u123 123) u125 125),Z4047⟩,⟨(R u32 Z791 32),(R u104 (R u98 Z1943 98) 104),Z3465,(R u32 Z791 32)⟩,⟨Z1065,(R (R Z2275 u106 106) u112 112),Z3763,Z1065⟩⟩,⟨⟨(R u103 Z336 103),(R u95 Z1372 95),Z2732,Z3976⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R Z3015 u106 106),Z4091⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u104 Z2063 104) u112 112),Z3559,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1121 82),(R u48 Z2331 48),Z3841,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1197 32),Z2511,Z3901⟩,⟨Z455,(R Z1441 u96 96),Z2802,Z4009⟩,⟨Z664,(R u34 Z1813 34),Z3221,Z4141⟩,⟨Z950,Z2185,Z3632,Z950⟩⟩,⟨⟨(R u1 Z200 1),Z1268,Z2623,Z3929⟩,⟨Z532,(R u32 Z1502 32),(R u104 Z2901 104),Z4031⟩,⟨(R u95 Z767 95),(R u103 Z1894 103),Z3339,Z4157⟩,⟨(R u82 Z1009 82),(R u48 Z2229 48),Z3730,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1322 82),Z2690,Z3958⟩,⟨Z562,(R u127 (R u95 Z1597 95) 127),Z2965,Z4054⟩,⟨(R u48 Z795 48),(R u98 Z1950 98),Z3491,(R u48 Z795 48)⟩,⟨(R u18 Z1077 18),(R (R Z2300 u47 47) u61 61),Z3773,(R u18 Z1077 18)⟩⟩,⟨⟨(R u103 Z345 103),(R u32 Z1395 32),(R Z2749 u119 119),Z3980⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),(R (R Z3092 u59 59) u64 64),Z4116⟩,⟨(R u18 Z890 18),Z2080,Z3574,(R u18 Z890 18)⟩,⟨(R u55 Z1136 55),(R u48 Z2342 48),Z3854,(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1205,(R Z2539 u97 97),Z3908⟩,⟨(R (R Z509 u66 66) u106 106),(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2811 55) 63),Z4014⟩,⟨Z718,(R u104 (R u98 Z1836 98) 104),(R (R Z3227 u125 125) u128 128),Z4145⟩,⟨Z963,(R (R Z2196 u47 47) u59 59),Z3642,Z963⟩⟩,⟨⟨(R u1 Z212 1),Z1282,(R Z2643 u119 119),Z3936⟩,⟨Z543,(R u32 Z1513 32),(R (R Z2933 u59 59) u61 61),Z4036⟩,⟨(R u32 Z780 32),(R u34 Z1910 34),Z3412,Z4161⟩,⟨Z1025,(R u48 Z2240 48),Z3738,Z1025⟩⟩,⟨⟨Z308,(R u82 Z1331 82),Z2699,Z3963⟩,⟨Z590,(R u32 Z1617 32),Z2978,Z4059⟩,⟨Z805,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3498,Z805⟩,⟨(R u18 Z1088 18),Z2311,Z3820,(R u18 Z1088 18)⟩⟩,⟨⟨Z393,Z1404,Z2753,Z3984⟩,⟨Z645,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106),Z3111,Z4120⟩,⟨(R u82 Z903 82),Z2103,Z3589,(R u82 Z903 82)⟩,⟨Z1156,Z2363,Z3866,Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
