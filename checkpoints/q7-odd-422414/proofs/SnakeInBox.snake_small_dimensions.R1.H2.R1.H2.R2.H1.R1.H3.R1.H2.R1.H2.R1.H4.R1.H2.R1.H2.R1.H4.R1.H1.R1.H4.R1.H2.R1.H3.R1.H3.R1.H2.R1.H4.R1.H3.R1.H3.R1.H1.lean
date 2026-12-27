import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 117660227125306) (lf 286727) (lf 286727)) (lf 8560118009301034123400) (lf 5436465225) (lf 3227913)) (node (lf 10035389081661512712200) (lf 133603213615283) (lf 118761685827734) (lf 3350935)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 133606435250403) (lf 3441003)) (node (lf 2214846481) (lf 7047028745) (lf 130307833233612) (lf 10469269532))) (node (node (node (lf 110511187435657) (lf 117661569302606) (lf 110511187435657) (lf 110511187435657)) (lf 15772016811) (lf 63228026200147) (lf 3211543)) (node (lf 5570224147) (lf 12685058197) (lf 977398781112287384) (lf 3260743)) (node (lf 102815008792731) (lf 103916399665309) (lf 7047274567) (lf 3162487)) (node (lf 88521290514576) (lf 58829979623499) (lf 134706483716275) (lf 100066161770526))) (node (node (node (lf 1207006484530167821) (lf 15369715802) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 15906250925) (lf 6241820755) (lf 3227941)) (node (lf 47832447000599) (lf 101167352135830) (lf 120410617757850) (lf 3359063)) (node (lf 121508719730843) (lf 696393) (lf 7047274569) (lf 83572547584016)) (node (lf 1876149) (lf 1679437) (lf 843863) (lf 13825064995))) (node (node (node (lf 43433863667727) (lf 133056611369066) (lf 43433863667727) (lf 43433863667727)) (lf 96218677297294) (lf 16443416725) (lf 3506479)) (node (lf 48932092846089) (lf 12416622745) (lf 995415378645057692) (lf 3440993)) (node (lf 88521357615247) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 86871619387416)) (node (lf 1384489) (lf 14832738445) (lf 1711436585126035516) (lf 128654538260526)))) (node (node (node (node (lf 2617319431) (lf 126456320278586) (lf 2617319431) (lf 2617319431)) (lf 58827831894059) (lf 663629) (lf 3195149)) (node (lf 114910844559497) (lf 133053390684339) (lf 5973401673) (lf 3473729)) (node (lf 1269787) (lf 4094124085) (lf 1876069) (lf 3244397)) (node (lf 2214830097) (lf 15638012103) (lf 24696946792) (lf 10469531676))) (node (node (node (lf 1171597) (lf 126457662455886) (lf 1171597) (lf 1171597)) (lf 4094009387) (lf 63228026183699) (lf 3522841)) (node (lf 46730922074131) (lf 3825655859) (lf 50033349713947) (lf 3162443)) (node (lf 120409073885339) (lf 21475328056) (lf 6912794663) (lf 3309943)) (node (lf 352291) (lf 12175328519691929477186) (lf 134156727894194) (lf 117658348077086))) (node (node (node (lf 11611119757) (lf 14630748250) (lf 11611119757) (lf 11611119757)) (lf 8707709976289488486540) (lf 7852466261) (lf 3162407)) (node (lf 84023517546404981246148614) (lf 1515577) (lf 8389369947) (lf 3178841)) (node (lf 6936696433977169445004) (lf 1876169) (lf 15638257865) (lf 100065222246416)) (node (lf 56628003282983) (lf 6241787981) (lf 2007273) (lf 15704342563))) (node (node (lf 13892722831) (lf 97318457409680) (lf 5973401671) (lf 3309875)) (node (lf 84628054252200188107210760) (lf 33539064487963) (lf 6241787937) (lf 3539297)) (node (lf 87971601793166) (lf 127008023109831) (lf 129758144512202) (lf 102264782405656)) (node (lf 3825541129) (lf 43435743043599) (lf 3195139) (lf 12214362166)))) (node (node (node (node (lf 4764852231) (lf 13825065027) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 114912858284177) (lf 3211535)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 12691760790363645214744) (lf 3178821)) (node (lf 50031738724379) (lf 68723570860085) (lf 958565) (lf 3375473)) (node (lf 2214797329) (lf 14027399305) (lf 7852679267) (lf 10469810204))) (node (node (node (lf 1269903) (lf 119861129461846) (lf 1269903) (lf 1269903)) (lf 7315365933) (lf 133605361361107) (lf 3359007)) (node (lf 117108525703317) (lf 3691405335) (lf 1558295504352788506) (lf 3359055)) (node (lf 14698373275) (lf 581699) (lf 128108608413863) (lf 3219847)) (node (lf 368681) (lf 129207314784459) (lf 68727329415253) (lf 126454441230366))) (node (node (node (lf 1171471) (lf 15705350250) (lf 1171471) (lf 1171471)) (lf 166029410222094) (lf 14564368595) (lf 3195179)) (node (lf 118209782210711) (lf 3825639449) (lf 6241820701) (lf 3391835)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 1925227) (lf 117657408552976)) (node (lf 100617059377319) (lf 14027432139) (lf 1908953) (lf 102266258800686))) (node (node (lf 11745353871) (lf 32439284441139) (lf 5839052823) (lf 3359035)) (node (lf 101715094462613) (lf 1414163272302936090) (lf 193520221159456) (lf 3342691)) (node (lf 18144022470681) (lf 1646665) (lf 1941613) (lf 119856968712216)) (node (lf 12416524455) (lf 1504245711217672206) (lf 3326211) (lf 12214640694)))) (node (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 114912656949392) (lf 3522833)) (node (lf 1543675923) (lf 12148170901) (lf 119311441666201) (lf 3293509)) (node (lf 50031738707987) (lf 4094009373) (lf 2007269) (lf 3506545)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 7718330451) (lf 133051376877596))) (node (node (node (lf 1663131) (lf 128657222615126) (lf 1663131) (lf 1663131)) (lf 11611234445) (lf 133055538430163) (lf 3490079)) (node (lf 17044108140563) (lf 101717107957911) (lf 120960977617098) (lf 3539279)) (node (lf 51131384569883) (lf 598083) (lf 1044962122311188646) (lf 3473789)) (node (lf 1482921) (lf 14698537163) (lf 1103514964915290292) (lf 11677319203))) (node (node (node (lf 43432789811215) (lf 1876092) (lf 43432789811215) (lf 43432789811215)) (lf 96218744414351) (lf 14832836821) (lf 3359023)) (node (lf 117659959279767) (lf 12416639157) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 17044242358287) (lf 43435608825863) (lf 58830516477995) (lf 128652524994576)) (node (lf 100067236446375) (lf 14832771277) (lf 68726792364093) (lf 119858445107246))) (node (node (lf 927837191354318991) (lf 92487031301390908245950482) (lf 119311441649815) (lf 3522875)) (node (lf 119307817394327) (lf 103916399583387) (lf 63229100089443) (lf 3309929)) (node (lf 18144022437905) (lf 5973352521) (lf 8389501005) (lf 128653061865496)) (node (lf 11879653513) (lf 114363102445710) (lf 3547567) (lf 133053121708086))))) (node (node (node (node (node (lf 548871) (lf 119859250413626) (lf 548871) (lf 548871)) (lf 1400875) (lf 663631) (lf 3293449)) (node (lf 88520417992841) (lf 133603213631667) (lf 118211594469526) (lf 3375425)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 128658297356515) (lf 3457387)) (node (lf 270367) (lf 99135754527527676485877768) (lf 130307833233580) (lf 95667980976156))) (node (node (node (lf 109961364504713) (lf 119860592590926) (lf 109961364504713) (lf 109961364504713)) (lf 15772115115) (lf 50033483997203) (lf 3277079)) (node (lf 3422773267) (lf 16443220149) (lf 1794139) (lf 3293511)) (node (lf 120407194837147) (lf 103916399599773) (lf 7047274535) (lf 3211639)) (node (lf 88521290481808) (lf 58829979639883) (lf 134706483585203) (lf 102265185058846))) (node (node (node (lf 10537279629) (lf 126458467762266) (lf 10537279629) (lf 10537279629)) (lf 12684992653) (lf 7852433491) (lf 3260709)) (node (lf 47830836371475) (lf 828762948696850582) (lf 1810525) (lf 3424599)) (node (lf 121508719763613) (lf 11953940565911115726914) (lf 7047274537) (lf 85771570872336)) (node (lf 125356406571176) (lf 5436448843) (lf 843831) (lf 14362001443))) (node (node (node (lf 9961593097067841052678) (lf 15704490090) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 97318524526737) (lf 9003002018649834406036) (lf 3522863)) (node (lf 84626873552489231146975240) (lf 12416524441) (lf 121510666338460) (lf 3473761)) (node (lf 720663361889681550) (lf 118211393167559) (lf 130307900334283) (lf 10200834072)) (node (lf 3825541159) (lf 15906480269) (lf 14020088509751603462204) (lf 133052584837166)))) (node (node (node (node (lf 4764803079) (lf 128655343566906) (lf 4764803079) (lf 4764803079)) (lf 10994520702001000833058) (lf 663625) (lf 3244301)) (node (lf 114910844690577) (lf 1482805) (lf 5973401625) (lf 3506497)) (node (lf 17044376608787) (lf 4094124077) (lf 827491) (lf 3309933)) (node (lf 2214830097) (lf 13490512009) (lf 24696946768) (lf 113260167282716))) (node (node (node (lf 1269901) (lf 128656685744206) (lf 1269901) (lf 1269901)) (lf 3020251149) (lf 102158438002440724053245970) (lf 3244315)) (node (lf 46732801155093) (lf 3825655847) (lf 1558296054712647754) (lf 3195211)) (node (lf 12550660251) (lf 175925887434784) (lf 13208337187768711561254) (lf 3342711)) (node (lf 417827) (lf 120410416455883) (lf 134156727763122) (lf 119857371365406))) (node (node (node (lf 13758603405) (lf 15435874405) (lf 13758603405) (lf 13758603405)) (lf 1433647) (lf 7852499029) (lf 3211559)) (node (lf 100615985504407) (lf 3825655861) (lf 6241869853) (lf 3211609)) (node (lf 8117288054694580748428) (lf 1745101) (lf 15638257833) (lf 102264245534736)) (node (lf 56628540203047) (lf 7315529805) (lf 2007257) (lf 16241279011))) (node (node (lf 96217938927759) (lf 97318457376912) (lf 5973401623) (lf 3326259)) (node (lf 84628054252200188107194376) (lf 33539064422427) (lf 5973352481) (lf 3162467)) (node (lf 87971601760398) (lf 117661570236615) (lf 129758144512170) (lf 10201096216)) (node (lf 7046897705) (lf 1504246261309063238) (lf 3227907) (lf 113261912113206)))) (node (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 11745468587) (lf 114912791199944) (lf 3293455)) (node (lf 7674638256168252850316) (lf 7852236853) (lf 14564384981) (lf 3195205)) (node (lf 32437673615379) (lf 68723570860077) (lf 1876195) (lf 3408241)) (node (lf 270361) (lf 15638143177) (lf 7852679251) (lf 15369207836))) (node (node (node (lf 1400975) (lf 14362124374) (lf 1400975) (lf 1400975)) (lf 7315234829) (lf 133605361377491) (lf 3408159)) (node (lf 116560313385109) (lf 3691307031) (lf 121510733439179) (lf 3408207)) (node (lf 981886983952629915) (lf 614467) (lf 127008828350631) (lf 3375485)) (node (lf 434217) (lf 14698520779) (lf 13724904574675183108148) (lf 128653464518686))) (node (node (node (lf 25839664226311) (lf 16241279077) (lf 25839664226311) (lf 25839664226311)) (lf 1360112928808026126) (lf 14832804051) (lf 3244331)) (node (lf 100066162573463) (lf 3825541145) (lf 8389369933) (lf 3473755)) (node (lf 8117414157133615890572) (lf 1630279) (lf 59930565173323) (lf 119856431841296)) (node (lf 127005338443943) (lf 14832738507) (lf 1908921) (lf 11677491246))) (node (node (lf 13892837519) (lf 63225878454323) (lf 12617969311018801217558) (lf 3391803)) (node (lf 119307280507029) (lf 1414162721943142426) (lf 193519952724000) (lf 3359079)) (node (lf 18144022470673) (lf 5973286983) (lf 8389501035) (lf 10201374744)) (node (lf 11342766217) (lf 114363102478534) (lf 3350935) (lf 15369420854)))) (node (node (node (node (lf 9740205152083120300038) (lf 15704342595) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15772000427) (lf 1728595) (lf 3277077)) (node (lf 1812111379) (lf 16443154611) (lf 14564384921) (lf 3342661)) (node (lf 10404224882845128286226) (lf 8389107757) (lf 1892455) (lf 3539313)) (node (lf 88521357598865) (lf 1663051) (lf 7718330419) (lf 10469998620))) (node (node (node (lf 1663147) (lf 133055269191766) (lf 1663147) (lf 1663147)) (lf 15906218155) (lf 133055538446547) (lf 3522847)) (node (lf 17044108140551) (lf 101717107859607) (lf 990912328639266970) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 630851) (lf 127558852591782) (lf 3506557)) (node (lf 1876137) (lf 15772278987) (lf 942183) (lf 12214255651))) (node (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 16443449557) (lf 3408175)) (node (lf 1253401) (lf 101717107875993) (lf 121510733455517) (lf 3318163)) (node (lf 1288047087694594070) (lf 56630687948871) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 126455515512999) (lf 15906513101) (lf 1711436585663037532) (lf 11677769774))) (node (node (lf 1187857) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3277117)) (node (lf 101715094462601) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 2214846489) (lf 7047094345) (lf 8389500973) (lf 133051108442136)) (node (lf 15637815465) (lf 113813011087502) (lf 3383707) (lf 12214829110))))) (node (node (node (node (node (lf 1161964990027153414) (lf 12483076154) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 32438747504683) (lf 5436465169) (lf 3326217)) (node (lf 97317584773263) (lf 102266796671155) (lf 1777753) (lf 3408193)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 133056343867619) (lf 3506539)) (node (lf 2214830105) (lf 14027399367) (lf 130307430383788) (lf 100066027552796))) (node (node (node (lf 109962438246537) (lf 13825253454) (lf 109962438246537) (lf 109962438246537)) (lf 1053944579064430763) (lf 63228026216531) (lf 3375385)) (node (lf 5570256915) (lf 9002857885867424759956) (lf 51133398278171) (lf 3342663)) (node (lf 12550643867) (lf 103916332548268) (lf 6913024071) (lf 3252619)) (node (lf 88521156264080) (lf 12175256455500821782594) (lf 133605898215603) (lf 10603749406))) (node (node (node (lf 11611021453) (lf 128657491050586) (lf 11611021453) (lf 11611021453)) (lf 15906349229) (lf 5704933397) (lf 3309861)) (node (lf 30238650327047) (lf 101167352037526) (lf 6241869909) (lf 3473751)) (node (lf 121508719730837) (lf 1679561) (lf 7047028777) (lf 86871082516496)) (node (lf 1368103) (lf 6241755211) (lf 712759) (lf 14630469667))) (node (node (node (lf 10671497359) (lf 16241361010) (lf 10671497359) (lf 10671497359)) (lf 97318524493969) (lf 1761367) (lf 3162419)) (node (lf 84628054144109948558278664) (lf 833265998702641304) (lf 121510666272924) (lf 3490145)) (node (lf 720663361889681550) (lf 127007486189767) (lf 130307900334251) (lf 95667712540696)) (node (lf 2751782921) (lf 8707854109071898132620) (lf 3162371) (lf 11677958190)))) (node (node (node (node (lf 1543626759) (lf 133053390143546) (lf 1543626759) (lf 1543626759)) (lf 10994736874783114616866) (lf 663569) (lf 3293453)) (node (lf 6493974569610265067656) (lf 7852171315) (lf 5973385241) (lf 3522881)) (node (lf 32437673631771) (lf 4094124061) (lf 860261) (lf 3342701)) (node (lf 270365) (lf 14564335817) (lf 24696914000) (lf 117658213859356))) (node (node (node (lf 1400973) (lf 133054732320846) (lf 1400973) (lf 1400973)) (lf 7315234859) (lf 120410953392339) (lf 3277083)) (node (lf 10182981059645553156114) (lf 3825655831) (lf 1558296054712647706) (lf 3244363)) (node (lf 14698143899) (lf 21475328032) (lf 128108608643271) (lf 3449251)) (node (lf 811043) (lf 129206509478091) (lf 133605831098546) (lf 10604027934))) (node (node (node (lf 95118293082253) (lf 15436914790) (lf 95118293082253) (lf 95118293082253)) (lf 166029410254886) (lf 6241820693) (lf 3309863)) (node (lf 118208171548823) (lf 3825655849) (lf 68725718605853) (lf 3277145)) (node (lf 8117414157133615939732) (lf 1876173) (lf 15638012073) (lf 9664225296)) (node (lf 56628003266567) (lf 5436448781) (lf 2007225) (lf 1015843))) (node (node (lf 113810124972175) (lf 97318323159184) (lf 5839151175) (lf 3359031)) (node (lf 88520954929301) (lf 1414163272303001642) (lf 193520221225040) (lf 3195235)) (node (lf 87421510402190) (lf 126457663258823) (lf 129758144315562) (lf 113259898847256)) (node (lf 7046766601) (lf 1504246261309063182) (lf 3260675) (lf 117659958689846)))) (node (node (node (node (lf 4764917767) (lf 14630469699) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 114912791199888) (lf 3457297)) (node (lf 7674638256168252850312) (lf 12416622771) (lf 119311441764505) (lf 3227973)) (node (lf 50029859659795) (lf 68723570860061) (lf 1908965) (lf 3457393)) (node (lf 270353) (lf 14564270217) (lf 7852679219) (lf 126454307012636))) (node (node (node (lf 1663119) (lf 15369683030) (lf 1663119) (lf 1663119)) (lf 11879686315) (lf 119861130461395) (lf 3440927)) (node (lf 116560313417877) (lf 11437233557518980268054) (lf 121510733439131) (lf 3457359)) (node (lf 1286173) (lf 680003) (lf 127558852821190) (lf 3391869)) (node (lf 10773348927599370633250) (lf 15772262603) (lf 16443662549) (lf 133051511095326))) (node (node (node (lf 43431850270727) (lf 16242221170) (lf 43431850270727) (lf 43431850270727)) (lf 97318524510375) (lf 16443416787) (lf 3309867)) (node (lf 117658348617879) (lf 11511025036863824265240) (lf 6241755165) (lf 3490139)) (node (lf 1302559) (lf 47834058006599) (lf 59930565173291) (lf 15369109520)) (node (lf 127005875314855) (lf 15906480331) (lf 1777849) (lf 113261375242286))) (node (node (lf 13892968591) (lf 63225878470707) (lf 119311441748167) (lf 3473723)) (node (lf 88520954929289) (lf 103916399648939) (lf 1585317652275527712) (lf 3178857)) (node (lf 2214846493) (lf 7047028807) (lf 7315742797) (lf 15369175064)) (node (lf 15637749927) (lf 936862535504150670) (lf 3482023) (lf 126456051843126)))) (node (node (node (node (lf 9740205152083657170950) (lf 16241279043) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12550791339) (lf 50033618231379) (lf 3326229)) (node (lf 1812127763) (lf 12685090997) (lf 14564368537) (lf 3162439)) (node (lf 10404369013426366930962) (lf 8389107741) (lf 7047274595) (lf 3309941)) (node (lf 88521223381137) (lf 50033081294923) (lf 7718199347) (lf 10603487262))) (node (node (node (lf 909820593553129612) (lf 14362312790) (lf 909820593553129612) (lf 909820593553129612)) (lf 12685025453) (lf 1744981) (lf 3178789)) (node (lf 30238650343447) (lf 100617327796375) (lf 120960977617050) (lf 3277139)) (node (lf 85837127663781805736280076) (lf 696387) (lf 127008761233574) (lf 3539325)) (node (lf 1482925) (lf 15772377291) (lf 942167) (lf 12482723875))) (node (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688270) (lf 16443482325) (lf 3440943)) (node (lf 48929945346057) (lf 12416639145) (lf 121510733389981) (lf 3375457)) (node (lf 1288047087694594062) (lf 98530627489893313900199942) (lf 1630362445917470762) (lf 9664692240)) (node (lf 126456052383911) (lf 14027432077) (lf 1711436585663037500) (lf 15369355310))) (node (node (lf 10035389081661512728588) (lf 102816619602099) (lf 118761685926086) (lf 3309885)) (node (lf 119307280507017) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 2214846489) (lf 7047159881) (lf 110016824868412175078228012) (lf 10201563160)) (node (lf 12416524425) (lf 1712209) (lf 3178761) (lf 12482797626))))) (node (node (node (node (node (lf 1543577607) (lf 15369453626) (lf 1543577607) (lf 1543577607)) (lf 58827026571307) (lf 5436465169) (lf 3178765)) (node (lf 114910844559501) (lf 133053122248883) (lf 5973401685) (lf 3440961)) (node (lf 7969822190145161560200) (lf 1548349) (lf 133056612303075) (lf 3539307)) (node (lf 2214830105) (lf 14564270279) (lf 202317388120144) (lf 102265050841116))) (node (node (node (lf 109962438312073) (lf 15369617486) (lf 109962438312073) (lf 109962438312073)) (lf 1417261) (lf 50033618214931) (lf 3424537)) (node (lf 5570453523) (lf 1499191) (lf 51133398212635) (lf 3424585)) (node (lf 14698127515) (lf 103915929829532) (lf 6913024039) (lf 3277175)) (node (lf 319523) (lf 12175328513094859710530) (lf 134156727894226) (lf 113260301500446))) (node (node (node (lf 13758505101) (lf 133055537627226) (lf 13758505101) (lf 13758505101)) (lf 15906218125) (lf 6241853525) (lf 3326245)) (node (lf 47832447049751) (lf 100617260679318) (lf 6241869901) (lf 3539287)) (node (lf 121508719730829) (lf 1745097) (lf 13282128667113555558440) (lf 95667175669776)) (node (lf 30239724216359) (lf 7315497035) (lf 1684408939645157430) (lf 15435874339))) (node (node (lf 11745239183) (lf 97318457409704) (lf 5973401683) (lf 3277107)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 121510263619740) (lf 3514795)) (node (lf 87971601793174) (lf 127008023060679) (lf 129207851638955) (lf 100065759117336)) (node (lf 7046766631) (lf 1695823) (lf 3187075) (lf 102266795671606)))) (node (node (node (node (lf 2617368583) (lf 12483264570) (lf 2617368583) (lf 2617368583)) (lf 10994736881380184383522) (lf 114912858316945) (lf 3326221)) (node (lf 7674566190327676371080) (lf 4094107701) (lf 5973286937) (lf 3547567)) (node (lf 50029859676187) (lf 8389107771) (lf 893029) (lf 3285391)) (node (lf 2214797329) (lf 15638077641) (lf 1990771) (lf 119857237147676))) (node (node (node (lf 1663117) (lf 13825441870) (lf 1663117) (lf 1663117)) (lf 4094009357) (lf 133605092925651) (lf 3490077)) (node (lf 99516339658901) (lf 3691405351) (lf 1558296054712582170) (lf 3342667)) (node (lf 120409073901723) (lf 21475295264) (lf 128108608643239) (lf 3187075)) (node (lf 368675) (lf 13893214411) (lf 2007157) (lf 15369224222))) (node (node (node (lf 112710479126669) (lf 15704342629) (lf 112710479126669) (lf 112710479126669)) (lf 166029410254862) (lf 7852433429) (lf 3162411)) (node (lf 118209782161559) (lf 3825655833) (lf 8389369941) (lf 3359067)) (node (lf 8117414157133615939724) (lf 1876181) (lf 1049465172316979368) (lf 113259361976336)) (node (lf 88859811120682653817520134) (lf 7315628109) (lf 16443449529) (lf 100067235512366))) (node (node (lf 113811198713999) (lf 1466419) (lf 5839151127) (lf 3211577)) (node (lf 84122774184073) (lf 1414163272303001626) (lf 193520221224992) (lf 3309923)) (node (lf 1318945) (lf 126458200129735) (lf 129207784521898) (lf 117657945423896)) (node (lf 11879653543) (lf 1504246261309030414) (lf 3293443) (lf 119858981978166)))) (node (node (node (node (lf 40133852209159) (lf 1876035) (lf 40133852209159) (lf 40133852209159)) (lf 12550774955) (lf 114912791167120) (lf 3490065)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 14564384969) (lf 3260741)) (node (lf 50031738740763) (lf 8389107765) (lf 1941733) (lf 3482023)) (node (lf 88521357631641) (lf 15638012041) (lf 64329148424243) (lf 128653330300956))) (node (node (node (lf 1400987) (lf 126458199326806) (lf 1400987) (lf 1400987)) (lf 12684992683) (lf 133055269994707) (lf 3473695)) (node (lf 1237015) (lf 101717107957927) (lf 121510733373595) (lf 3490127)) (node (lf 51129237069837) (lf 811075) (lf 127558852821158) (lf 3416479)) (node (lf 1417385) (lf 129207314800843) (lf 16443662517) (lf 10604216350))) (node (node (node (lf 25840603766799) (lf 1015909) (lf 25840603766799) (lf 25840603766799)) (lf 97318524477583) (lf 14295916693) (lf 3326251)) (node (lf 117659959230615) (lf 101717107974297) (lf 8389369885) (lf 3539291)) (node (lf 18144022454287) (lf 56630151028807) (lf 59930564976683) (lf 126453501706256)) (node (lf 127005875364007) (lf 13758980237) (lf 134155989614776) (lf 117659421818926))) (node (node (lf 113811198828687) (lf 63225878437907) (lf 119311441748119) (lf 3506491)) (node (lf 101715631349911) (lf 103916399648923) (lf 1859683) (lf 3211625)) (node (lf 2214846493) (lf 4899528713) (lf 7315742765) (lf 126454038577176)) (node (lf 12416589993) (lf 114363102478478) (lf 3514795) (lf 128655075131446)))) (node (node (node (node (lf 92919001391241) (lf 1015875) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 47834460741651) (lf 3162391)) (node (lf 3422740499) (lf 12416622741) (lf 14564270233) (lf 3211591)) (node (lf 10671595675) (lf 95509714816837451367415836) (lf 57731273482279) (lf 3342709)) (node (lf 88521290514584) (lf 58829174317131) (lf 134706483716307) (lf 95668115193886))) (node (node (node (lf 1155085) (lf 14630559834) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 5973385299) (lf 3195173)) (node (lf 47830836387863) (lf 101167352135846) (lf 120960977551514) (lf 3342675)) (node (lf 121506840682651) (lf 630857) (lf 1908841) (lf 3383707)) (node (lf 1876141) (lf 1053962173398221003) (lf 942135) (lf 548899))) (node (node (node (lf 43432789794823) (lf 15436054630) (lf 43432789794823) (lf 43432789794823)) (lf 96768768655502) (lf 14832803989) (lf 3457327)) (node (lf 48932092846103) (lf 12416639129) (lf 121510666338508) (lf 3408225)) (node (lf 1288047087694561294) (lf 98531217785703672605851654) (lf 1630362445917274154) (lf 85772107743256)) (node (lf 126456052433063) (lf 15906611405) (lf 1711436585662906428) (lf 126455514972206))) (node (node (lf 10035389081661512728584) (lf 133602945179827) (lf 118761685926038) (lf 3326269)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 2214846481) (lf 5973286921) (lf 130307900154029) (lf 86871887822876)) (node (lf 15637749897) (lf 5436465229) (lf 3211529) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f2433c43308f9 0x100c1f548698a1e 0x21b61c6835090d7 0x21be1fd838507ed) (w 0x1bca438c057049d 0x1cfc31846f38e7e 0x56c43ac68310e7 0x21e639f868290ef)) (q (w 0x56a43dc8750659 0xcc1fb487d822e 0x220620783f690ff 0x17e4346488380de) (w 0x1a2a443c32f110b 0x222631c832f0bee 0x15b2445c5010a69 0x12641a8488d8066))) (q (q (w 0x223e39f86588933 0x1b72448c18309e5 0x22560af889390e6 0x19c244bc8931121) (w 0x10343ab48998e7e 0x227620687449137 0x6d434c86db0c89 0x7c4160489f8686)) (q (w 0x228e43c86589143 0xb02452c3b70971 0xf4443648a78592 0xd42455c3f91153) (w 0x1c42456c363075e 0xd41fc48af8e7e 0x103c20883509163 0x22d61f283509167)))) (q (q (q (w 0x22de1fd886f06dd 0x1c2245cc5f90c75 0xd0c2be86950e4a 0x185e37386168afb) (w 0x87c13048bb8e32 0x22fe14182c0917b 0x230625c859f0ad1 0x18da461c88f0e21)) (q (w 0xb02462c65f0e2e 0x170440448c7816e 0x10340c884f29193 0x233608b815c9197) (w 0x22ac1fd48cf8306 0x2346104824e9157 0x210a469c79f0f46 0x199246ac83106d2))) (q (q (w 0x6d413c863d0e5e 0x235e068816c8ccb 0x120246cc30f0651 0x57246dc385071a) (w 0x2f40af48dd918a 0xa5414248df82fa 0x238e44c868291c3 0xedc3cb48e585da)) (q (w 0x942473c78f0f16 0x57c31b85f50cbe 0x23ae22888a891d3 0x57a476c1d70a6d) (w 0x13c2477c32d10ea 0x1cdc36f48f1912a 0x3340b548f38e6a 0x1f5c066816691eb))))) (q (q (q (q (w 0x3343f648f78f3e 0x208247cc1670196 0x59c0b480cd00ee 0x23f603b816891f7) (w 0x20f247fc5fb0e65 0x1b92480c7fb0b8a 0x241634589038dce 0x2426196890789e2)) (q (w 0x1e3235ac7170d69 0x942485c7850b8a 0x196634185fb0cb2 0x1ac41f7490d865a) (w 0x1ada487c6dd0bf6 0x244e33089118dce 0x13c248ac25107de 0x1cdc34249179126))) (q (q (w 0x1a2c19649198e6a 0x247637285f71237 0x1b7448fc73f0d9d 0x248e2fb86769243) (w 0x18cc492c7370ce5 0x248e49186d4924f 0x24a609281271005 0x1fba495c91f0e65)) (q (w 0x1a6a496c8310b8a 0x24be32383430be6 0x1ea2498c36907e5 0x125424c49338b7a) (w 0x24d62fa865e8933 0xbba336c73f0cd9 0x1cb4361493784de 0x1b0639f86c08d87)))) (q (q (q (w 0x1c6a49cc8af0c61 0x1a3449dc58d0bf2 0x1e842e287a88d1b 0x24fe2fc8662927b) (w 0xb1a4a0c21304b9 0x1b0436e494383ae 0x251e39b8734928b 0x18fa31cc5f70c71)) (q (w 0x25260da866f0e62 0xb024a5c07702d9 0x1cc0b4494d85be 0x9724a8c12b129f) (w 0x25443f5495380ee 0x255e41a81c292ab 0x70a4acc6910685 0x17cc323495b90b2))) (q (q (w 0xee425f45f3836a 0x257603881688c8f 0x144c4afc5190b51 0xc0401b82fe92c3) (w 0x2596019830492c7 0x1b724b3c12b02d2 0x25ae1288969911e 0x4ac4b6c07102d9)) (q (w 0x25c610f856c92df 0x15aa47fc8ff0d61 0x1cfc35849738a02 0x1b424bbc6dd12eb) (w 0xda41fc49798e6e 0x25f61b183f892f7 0x18da4bfc3ef0f4d 0x260e1f789818d6a)))))) (q (q (q (q (q (w 0xa8422f81450169 0x261e4c1815e930b 0x18dc35b815f12fd 0x197c33085f50bee) (w 0xfe401a83f28bef 0x1ade1dc84b88cbf 0x9824bfc1d70a75 0x262e01d898983ae)) (q (w 0x1d41fc83f706de 0xc3c186879a931b 0x20241868794931f 0x1e64186880c9323) (w 0x1e0c18e87e49327 0x265e444815e932b 0x2d24a4c94905a9 0x14642d349998532))) (q (q (w 0x87412e499b8a26 0x20ea4cfc075133b 0x1c524d0c5c10b76 0x26962c689a38bea) (w 0x269e01c856d0a0d 0x26a611b82450ad9 0x26ae28b83db0b09 0xd1c4d6c34b0831)) (q (w 0x26c639f86fc935f 0x26ce18a820905e1 0x23232cc659065d 0x1bf24dac02d0066) (w 0x1bf62ae8589115e 0x26de066819702cd 0x26e614a829d0601 0xbba4ddc6830655)))) (q (q (q (w 0x17924dec32b11c6 0x1431e89bf8e5e 0x270e10389c1836a 0x271612788a30659) (w 0x17962f385e50009 0x9322f3c9470e25 0x196a4e3c675126a 0x19ce33989c98e6e)) (q (w 0xbc24e5c45309cd 0x17e433c48e391c6 0x141628985048bf3 0x15ba33cc8990e65) (w 0x15aa4e6c0370072 0x177410189cf8ae2 0x274e1db83fa93a3 0x275601980350add))) (q (q (w 0x1a22358c8af0d61 0x80c13045f58bea 0x275e10f825c915f 0xcbc2fac5f50e29) (w 0x2766028824e8e2b 0x9724edc7170e05 0x9724eec237047a 0xdc13049df83de)) (q (w 0x9d613a82ee93c3 0x1bfa4f1c2090abd 0x230c12749e58e6e 0x1bfe4e486fe9187) (w 0x1aee348872f0d75 0x1a44354c72f0d51 0x17824e4c343074a 0xe1c1b649e78ae6))))) (q (q (q (q (w 0x12024f4c48308fe 0x10cc26049eb86c6 0x27be2b9858a93db 0xfea450c8a103b5) (w 0x11641a849f186d2 0xf6446d847f13e7 0x27de03b83f693eb 0x9b24fcc03704b9)) (q (w 0x23ac24049fb837a 0x27f6229835091d7 0x9a613581b704d1 0x982135c1b705c9) (w 0x230c2c549ff8442 0x280e03b83fa9403 0x76a331c93b0cc5 0x2284163493b83e2))) (q (q (w 0x17ec39985e09143 0x144df86908bf7 0x1940b449bf8686 0x281e14182c6940b) (w 0x140a504c2830609 0xe1c1b545038a26 0x283648e84ee9417 0x138e271834b09c9)) (q (w 0xfea272c40d09e5 0x1b9c38c4a0f8072 0x284e219847e9423 0x12f450ac45d0b4d) (w 0xedc1f94a178862 0x286e02b87489433 0x28761ec83e10121 0x287e0ad889309dd)))) (q (q (q (w 0x27b425c81090986 0xf4c25e4a218866 0x2fc0ad4a238982 0x289e14185ac944b) (w 0x18ca514c5330a09 0xe744df4a2b8e6e 0xe3c1c2853a873b 0x249e49382f0945b)) (q (w 0x28be25e80390971 0xc02518c31d0655 0x17ec3674a33825e 0x11e423145fb8956) (w 0x25dc2764a3588f6 0x156a51bc40307da 0xe2c0134a398ae6 0x13ba0fec1fd1477))) (q (q (w 0xc3c3fd4a3d88d6 0x1b4651586d0947f 0x28ae08b84af10fa 0x1076213841d137d) (w 0x29061d1810f095d 0x12ac38187170da5 0xa6c15182fe8e07 0x291644984f29487)) (q (w 0x4340ad4a4782ba 0x292e01380969493 0x12ba526c3690905 0x277c1304a4f8992) (w 0xe401883f693bf 0x294e49084ee94a3 0x66c0b54a55895a 0x1b9252cc06d14af))))))) (q (q (q (q (q (q (w 0xeac4404a119422 0x297614185a894b7 0x297e2a0840b0b0d 0xcba530c12102d1) (w 0x1c44341858903d6 0x6d4224892e94c7 0x1ee43e98a6309de 0x102c20486dd0fb6)) (q (w 0x1e7c0368a60925f 0x176a530c16f0306 0x24be39987e5125e 0xc5c2f182910655) (w 0x5a22f1c7330d06 0x178c4974a638246 0x178e36e87e509e2 0x58a497c4330fb1))) (q (q (w 0xfaa532c0650336 0x29a62798a6792ee 0x1f3a535c1950e8d 0x29be3ef8a6d8b86) (w 0x161a538ca4502b5 0x47c3c14a738806 0x5f40c38a758f3e 0x29e6021803c94ef)) (q (w 0x76a53dc2231411 0x17043eb4a7d83de 0x2a062e087de94ff 0xd0a541c1830f3d) (w 0x6dc2a7469b8d36 0x11fc15c85d70b0a 0xd2c2da84930b56 0x2a1e2d082be950b)))) (q (q (q (w 0x175a542c7dd1509 0xa1447081b90a9e 0x2a2e48c85e09513 0x57a546c07307f5) (w 0x2a145374a8f80a2 0x1782542c7df14fe 0xc541778a918cf2 0x42413781310fa2)) (q (w 0x56a549c1270f06 0xeec1b64a959126 0xb7c2eb4a9788fa 0x2a043eb4a998eca) (w 0x161c50884ec9503 0x2a7617f87d09537 0x140454fc5b50b4d 0xdb423e4a85950a))) (q (q (w 0x2a8e036879e9543 0x572552c36f07e5 0x10340c084f11126 0x1a43cf8747022e) (w 0x1f441fb805100e6 0x5f408b8a709127 0x2dc06887650f3e 0x11f424184850936)) (q (w 0x100c1b68aa78fa2 0xa0c4498a7f0faa 0x2aa626487df14de 0x224e4498a5114f5) (w 0x1f54555c4030b15 0x1cdc3898a6d1126 0x16ac2d785db0e6a 0xf6c1ea85711552))))) (q (q (q (q (w 0xd443f284c90fbe 0xafa554c7dd150a 0x12e43ec4aad83b6 0xd441ef83d51552) (w 0xa12554c7dd150a 0x152c29b81d50446 0x16b42b7829b0386 0x15fc55485010b4e)) (q (w 0x1f74542835107aa 0xc3c54882ec950b 0x15bc3e882031523 0x15c413785a50506) (w 0x24842784aa9950a 0x45c0c184ad155f 0x34454184f09563 0x1cd439b84350dbe))) (q (q (w 0x16bc2e685db0582 0x2a72541c4c90946 0x2a6254ec307061e 0x161c24281930a7e) (w 0x1b7c38984ed09e2 0x2a742f087350e6e 0x2aa454185a90aca 0x29bc44987d50806)) (q (w 0xd2c1ed87e50992 0x29fa39aca850ae2 0x1cd439bc351085e 0x1cd63ef8a850fba) (w 0x1cda449c3030fa1 0x2a143ee873507aa 0x10cc53f47358fbe 0x1f7c54287350fb2)))) (q (q (q (w 0x1bac39786908e6b 0xadc47046918686 0x88c2d785a90bae 0x1b9c23a873b0bb6) (w 0x14fc37285350a6e 0x1f542018a9b09da 0x15bc3f289310992 0xd443ec83d507b6)) (q (w 0x15c43ee842f0866 0xade39a8501150a 0x15ba375c4550869 0x1cde2fd823b0736) (w 0x1f441a5830f0b0a 0x1bac2d48283086a 0x15c43ee84a30992 0x1f5c2e287cf0836))) (q (q (w 0x15bc01b84be94df 0xd441ea83df1507 0x1f9254cc5010862 0xadc54c87d914de) (w 0x1cd42808a850fba 0x1b9c38c858a856f 0x2aa62788a6f8dca 0x1d94066803302d5)) (q (w 0x5bc0c181930f3e 0x24c43ea84031552 0xd441ea83db0ade 0x15c43ee87d7085e) (w 0x132439a8501150a 0x70c18787369567 0xa0c13f854b0fa2 0xb7c37585a90bae)))))) (q (q (q (q (q (w 0x171424587cf0eca 0x128c2648ab308ca 0x2a1420d85710fba 0x1bae24287350a02) (w 0x2a6239bc5c50f9d 0x1cd639a8a850fba 0x1f6415b86eb0fc9 0x75429b42b78e6a)) (q (w 0x9fc2d446eb8a96 0x1a541a147358b6e 0x161c2f385da8d2b 0x2a661b58534950b) (w 0x1e7a559c53f0b0d 0x3440848a7714e2 0x2a9c2418a7b016e 0x126c3b2848506da))) (q (q (w 0x1f7c2e187cf1542 0x2a9e18782ec94ef 0x78433280a70959 0x70c189831105d2) (w 0x16ac2d785b70bbe 0x1cec3678aa704de 0x1b74373873f0cee 0x1ee426484ed0dca)) (q (w 0x170c2c787dd0fb6 0x1f441fb83fd0fca 0x80c111821b0066 0xba63ef83ad0ada) (w 0x1324189c6dd09e1 0x21f431887e50e7e 0x1f441fb817d07fa 0x88c019879f0eca)))) (q (q (q (w 0xeb42b680d1019e 0x121423f8a6d016e 0xba63ef82b705d2 0x29da318c39b0ad9) (w 0xd4417487d50806 0x2dc51042e98fba 0xdb409684830f3e 0x1d940c38aa1090a)) (q (w 0x1e0c5288aa10936 0xec425c84dd07b2 0xd4417487d91446 0x22341fb42e98fba) (w 0x173e2e782c08dcb 0xba63ef82e914fd 0x177a446c1f50a9d 0x9fc2d54a218b5e))) (q (q (w 0x16bc2ed4a778b6e 0x2ad608b84ae954f 0x169a34cc6990685 0x29d447b4ab789ee) (w 0x11940b78183031a 0x2dc31d815e94eb 0x25dc278463b8d1e 0x1aec1a1497787da)) (q (w 0x2ae648784f28d77 0x13240be873f0625 0x45c17987e50ce2 0x33c1fe879f0eca) (w 0x1f4454483f701a2 0x15b411180330406 0x124c23f8aa1152e 0x1b52189c26f0fba))))) (q (q (q (q (w 0xc4c54046718dce 0xba42da85ab056e 0x1b5609884c08627 0x2a5c2b680370981) (w 0xc4c3ec8a7f0926 0xba617487df056e 0x118a189c8790d9d 0xec2b444638162)) (q (w 0xafa39fc56b0d9f 0x4242564879838a 0x2a261b4847c9503 0x1b3e4b985010d9d) (w 0xfba174c2b705d2 0xb3c1974a9786a6 0x1644c1815c9577 0x2af60f980269307))) (q (q (w 0x153a2dcc5190b71 0x145c2c2454f8a2a 0x160628b85808b0b 0x8322c1c5170b05) (w 0xcc41b0420d8352 0xea619983a886c3 0xe921d3c333074d 0x6a410743a58666)) (q (w 0x151e2868546841f 0x9ea2d9c5110b65 0x6ac13c427b8356 0x10ae19a842a84f3) (w 0x73a105c1a90415 0xcc41af41cf834e 0xd76198835c86bf 0x13ea27ec1ad09f9)))) (q (q (q (w 0x6b427f44fb835a 0x13fe03889fe835b 0x270a0d5c1ab0cc9 0xccc1ce46658352) (w 0x107619a841c873b 0x122f7c5ef0009 0x17a400245f18be2 0x17ae2f580048bd3)) (q (w 0x6d2002c5ed0009 0x18fc0da45ed8c7a 0x18fe32081b48c7b 0x6d2320c6430369) (w 0x1a4c1a141b58c8a 0xd0e34b83428c87 0x171a1c1c6a70705 0x1c8c2e346458e4e))) (q (q (w 0x1a5e39485c68d27 0x171a353c72b0b8d 0x1cb431345c78e42 0xe0e39683828c4f) (w 0x18ba30ac7170c29 0x1a3c30c462f8dce 0x18a634786288c33 0x187a347c72f0d39)) (q (w 0x1cbc324461f8e5e 0x193e397864e8c93 0x1bb22e3c72f0b8d 0x1cc4304469d8e62) (w 0x194639886508c13 0x17a2355c7310d55 0x1cc431e45e98e62 0x190e39886428c7b)))))))) (q (q (q (q (q (q (q (w 0x17aa300c7250c01 0x1c9431f45eb8e4a 0x1a5639286948c7f 0x12350c70f0d41) (w 0x1c3c32040058e1e 0xd0e38783428c83 0x1832301c6db0c05 0x1b6c309460d8db6)) (q (w 0x1a8e36d86a28c27 0x1a622f7c6db0bdd 0x1a0430246998db6 0x183e340860e8c0b) (w 0x195a30ec6810c39 0x1a0433546578d02 0x19fe340867e8cd7 0x13f22f8c6810be1))) (q (q (w 0xcdc27d44fd866e 0x6b619b81ac89f7 0x13ea27ec50b09f9 0x142c0d644fb8a16) (w 0x141e2898506835b 0x1b3a285c037134d 0x25e43594681856e 0x1b9e15c88e08db7)) (q (w 0xc9a376c30d0655 0x17d42c5470f846e 0xb12390c32d0e2f 0xeac5524723838a) (w 0x1c9e2298a148e4b 0x1ca62d484550b59 0xfc4395c98102b9 0x1cbe36884b08e5b)))) (q (q (q (w 0xcb2398c31b0be5 0x24ac25749a7932a 0xc5426681110bc2 0xc3c2fa832c9387) (w 0x2a962178a88942b 0x2ada55fc4cd1481 0x276c51c4ab78836 0x2b0e4d1858a9583)) (q (w 0x16b2562c3690cbd 0x17c43784ac789ee 0xc1c2f04ac989fa 0x2b3614189629597) (w 0x9bc567c41b0b55 0x14fc0e2853a95a3 0x1cae39583ec95a7 0x101c3954ad580b2))) (q (q (w 0x106c5634ad780b2 0x1440ae4ac784de 0x14bc15f4ad990e6 0x229e13788a695b7) (w 0x1e0c18781290fa1 0xe72518ca310656 0x1b6c255439d8852 0x2b761a983ea8db7)) (q (w 0xfaa56fc92b0959 0x15cc1d185db11fe 0x15cc1d185fa91ff 0x2b8e18984ac95c3) (w 0x12b2572c5bd0fad 0x16ec3ef4ae78da2 0x44456f85de95d3 0x56c43a832a95bf))))) (q (q (q (q (w 0x161c35883ea95d7 0x2bbe0ad879e95db 0x161256ecadd08f9 0x2bce2b78af18476) (w 0x2dc2404af58ad2 0x231e13788c695ef 0x12fa57cc6990df1 0x10b45174afb876e)) (q (w 0x2bfe4a385dc95fb 0x12fa580c5730b0d 0xe6c25c4b038212 0x2bd61db8af4960b) (w 0xcba583c41b08fd 0x1334256468d8d1a 0x2cc0a94b09821e 0x2c363ee81c29617))) (q (q (w 0x10aa587c18d1419 0x441b046bb8d76 0x2c4e48184ec9623 0x12aa58ac0cd08fd) (w 0x140420d85690736 0x221435c4b1785d2 0xfac34f8b109633 0xcaa58dc64307da)) (q (w 0x251c2ed4b1d8326 0x2c862b985da963f 0x11f253aca750ec9 0x12ac591c3530836) (w 0x10e423e4b2590d6 0x2ca620d84ac964f 0x64c53a4b2b8212 0x2cb61b3853494eb)))) (q (q (q (w 0x1202597c42f08fd 0x2c441f54b3186ce 0x2945644b1187da 0x12bc255855b0022) (w 0x247c4d883eb07da 0xe8c27686dd12ea 0x10ac1a08b109593 0x142f486bd0d3e)) (q (w 0x12ac0088341814a 0x247c1f583ed095e 0x1af627686dd12ea 0x1202599c5010ad1) (w 0xf141f54b35819e 0x1b6426c4b378792 0x49c25f44d98d2a 0x2ce61d483ea8db3))) (q (q (w 0x156a59dc433145d 0x1bea59ec3cf078a 0x49c27346fb8be6 0x23cc2774b3f93da) (w 0x11f25a1c5df1683 0xba41b3888b0726 0xd141a38b3e968b 0x2cfe21982e9077a)) (q (w 0x12fa5a3c12713d9 0x2d2e0988b49877a 0x2d36028839b07d9 0xadc11d83450b09) (w 0x2d3e2808b330ade 0x2d4629e83890a6d 0xa1a587c30d161d 0x2d4e1828303052e)))))) (q (q (q (q (q (w 0xc0a5aac91702b5 0x2d661118b57824a 0x12f42d58109126d 0x2d762b987e096b7) (w 0x1f425afc5790b0d 0x2dc5834b6194f6 0x2d8e14182be960f 0x12b25b2c0b5020d)) (q (w 0x2b9c0ad4b07960e 0x137426d835095cf 0x1d1c0918a0496cf 0x1e7c0c681950f06) (w 0xf7c5784b6982de 0x1f8a578c5690ade 0x48c5a44b6b8b7a 0x2db627884d70f06))) (q (q (w 0x4b425f8b4d11ad 0x1b744ba85bf0f9e 0x1f8c201879f16da 0x6925a6ca750fca) (w 0x125c24d8b6700ca 0x1441f783530902 0x3443ee816711ae 0x25d42df87cf025a)) (q (w 0x1f8c20184f10dba 0x1f5c5a684c30f3e 0x6443a34b4d96d6 0x23dc0b4876500ca) (w 0x2d3247bc16f0f3e 0x1aa44ac4b4d96d2 0x2d343ec4b699672 0x2be657c8546969b)))) (q (q (q (w 0xfb45b6c6b10b15 0x12fc0b6839b00a2 0x26542f04b6f8246 0x135c27886df128e) (w 0x3445b78b718f06 0x16f42df87d70f9e 0x1f943f084030ae6 0x17825b7c79f0fb2)) (q (w 0x135c18a84f111e6 0x2d345b787e291e7 0x16f453a87d696df 0x14da5b7c7e316de) (w 0xa541444b7383b2 0x13ca5bac2c7058a 0x268c4f74b77890a 0x2dee27886e316f3))) (q (q (w 0x4b447b4b7d8986 0x1e7c20185bd16fa 0x12025bfc7e50fc2 0x2dba5c0c367092e) (w 0x1f643f18b4d16fe 0x12040288a96969b 0x124c1a84a9782da 0x152429a4b6f892e)) (q (w 0x2cb62a48b2c96ff 0x2cb41a883b11505 0x15c44794a838fba 0x1e0c098850b0fa2) (w 0x2a0c1de84bf0db2 0x100c3ec87dd15fa 0x1f8c0c185bd0fae 0x13b2285c7e5169a))))) (q (q (q (q (w 0x2a62541c4cf090e 0xd425c1c535070e 0x2ba25c2c49f093a 0x21b2285c7e30a16) (w 0x2b72436c45907b2 0x224a56ec39b0966 0x26a454e830f1526 0xf7c2b285850bc2)) (q (w 0x2bc426187e50ae2 0xbb42ca85de8acb 0x80c11187d1061e 0x1f5c56e85650ada) (w 0x17e44ba89470b7a 0x13c437486dd0dbe 0x130c3f287e30306 0x5f44d345658806))) (q (q (w 0x2dbc24d84dd0eca 0x16f437487d7110a 0x1f742b2848509da 0x142c20184c30fc6) (w 0x12e2285c7d9169a 0x3740af4565886e 0xc3c195489380fe 0x2a4e1d986d8934f)) (q (w 0x2cb41a8818316e2 0x15cc2de87d715fa 0x1f943f187dd0806 0x2bf6187832c953b) (w 0xd4c23a8b0514d1 0x141c54e4b05890a 0x1f643f18ae90fc2 0x2df254ec50b169a)))) (q (q (q (w 0x1f943f084030306 0x142e5a6850b153a 0x14d2143c28705fd 0x2cac54b4a9d8a7e) (w 0x1f42595c0d108fe 0x2d36187899516b2 0x17841838b591329 0x2c1c0ad4b718fca)) (q (w 0x11f41a9886a960f 0x2e1e20d84a916fb 0x15c45c4c2230ad9 0xe6c08b87d116e2) (w 0x1e7c5838b870956 0x251c2df87cf1656 0x1b7c45c8975123e 0x29d427886e90dba))) (q (q (w 0x1f8c5b587d70806 0x2dae28587e50992 0x2caa5b8c2a30b71 0x412595c975123e) (w 0x248c2564b87803e 0x28542c64b8b85e2 0x2e364d88a38942b 0x161c54287110b22)) (q (w 0x1f8c29f84030ae6 0x142c26487e10746 0x27942c8855a950b 0xd4c47f886b0d66) (w 0x100c2b987df0a6a 0x1f942648a850b76 0x1f841d185070fc6 0xe7247fc50b16d6))))))) (q (q (q (q (q (q (w 0xa3c056439d8842 0x43c0ab80e901ca 0x3a605b80d10f3e 0x55e05b80d115dd) (w 0x186c4ac837701d1 0x142f284830bbe 0x106c2c984210852 0x293c25583530022)) (q (w 0x247c4a383eb07da 0x1b7436f862912ea 0x1f4c3ed84ed0dd2 0x16f43eb84c90f72) (w 0x12143f185bf0f9e 0xd642a2838281d3 0x17ac34a863f002e 0x15ec188820d0ca6))) (q (q (w 0x12a42ed85df05e6 0x164c21084290b3a 0xe8c3dc87d30fb6 0xc461878a0c802f) (w 0x12b4084811711ee 0x1f745b783c1002e 0x16f43eb849b0eca 0x1ba42fc86e10fc6)) (q (w 0x1b7c4a386dd123e 0x121428584c909da 0x14cc2b4401791fe 0x55c2b882c50906) (w 0x106c2c984a90bb6 0x16fc3e785bd0fae 0x15c456541578736 0x424111856d0606)))) (q (q (q (w 0x64c3e88157095a 0x1ba445c85d5002e 0x1b7c4a386dd123e 0x1f841cd848509da) (w 0x132420180e90746 0x2dbc1e0849b0eca 0x1f743f185bd0fae 0x12c200bc50b11fe)) (q (w 0x5c3f240e98836 0xba200bc7e315d2 0x14041c38b8308ea 0x173c2d441579116) (w 0xdde48f84aa86b3 0x13b42b486dd0736 0x175416084030b4a 0x170c3e784850992))) (q (q (w 0xba423b841b056e 0x1f7c2e087d7092e 0xf9c00b85d102ae 0x1f5c24b82e9125e) (w 0x17440ab87df0b82 0x1cfa0abc01707ce 0xba62808549056e 0x2c1c084811716c1)) (q (w 0x247c1c1cb2b0f3e 0x13c437486dd1172 0x55c00b840314ea 0x170c3e787e50992) (w 0x29fc00b82e90fbe 0xba600b82e90fbe 0x1086141821905fd 0x12a6183830f0fa2))))) (q (q (q (q (w 0xe0e48f8383002d 0x1f7c44583670d01 0x22e41c187cf0b86 0x29d427886e90dba) (w 0x1c442c54383802e 0x21ac39f89750ae2 0x14045a783530736 0x1f5c2e087df1116)) (q (w 0x132417484030706 0x55e3f28157002e 0x2d3a174cb3f1675 0x1f5c2e087df077a) (w 0x5c0ab87d905d2 0x100c2b98a9a82af 0x1f4c20186bc8707 0x142e00b858f0f72))) (q (q (w 0x13b428e8b8d0db9 0xc421c1c4030706 0xe0c28545458326 0x12143f083a308ca) (w 0x15cc56443838992 0x1f5c2e084c90806 0x1ee43e987e50706 0x55c3f080170b1e)) (q (w 0x11b42554383890a 0x1b744ba891f10d6 0x2c92236c40309da 0x1b74285c975123e) (w 0x100c53a84f10b9f 0x1f9426487e10746 0x119c36d886a8c37 0x186c3eb846d08d2)))) (q (q (q (w 0x1f841d187e50992 0x13b21c1c1570706 0x1f84201857314de 0x11b60ab87e5090a) (w 0x2c1453880b70905 0x100c25e8109090a 0x1d94091879f02fa 0x186e219849b097a)) (q (w 0xd54340c69109f9 0xd562b98aed1472 0x1a4609188910f3d 0x240c1aa839b097e) (w 0x161c38887191362 0x163c3e987db0a7e 0x170426984cf090a 0x135c3c1861b0fae))) (q (q (w 0xe0c3ec846d0986 0x1f842b98403002e 0x49c0a546bd82ae 0x1b8648187048db7) (w 0x12e41cd8a390d22 0x1a4624287e1097a 0x1d943dcc19309e5 0xd44382849f1206)) (q (w 0x12fc1cd83b31472 0x13dc3488451024e 0x1f7420186bd1706 0x1f7c24287e107ce) (w 0x1e0c30d87d70b82 0x1f6423684c309ae 0x1f9400b81570706 0x27b4093899488db)))))) (q (q (q (q (q (w 0x25d44a38add0bc2 0x29d427886dd0dbe 0x130c3f284030ae6 0xf641a8461b9676) (w 0x186e30d87e08d23 0xc3c25c84c30bc1 0xa0c51c87d10736 0x17242d385ab09ee)) (q (w 0x251c38889b1002e 0x15cc20185870e26 0x122c3dc46bd8a7e 0x16a23dcc2df0eca) (w 0x130c58148f795b6 0x1f4418785e105de 0x172447b826f0506 0xf041aa839b0f72))) (q (q (w 0x2a0c35e843106a2 0x17e44d88903128e 0x1c6c38887190e26 0x152420185730b0e) (w 0x1f4c3ed87dd0a7e 0xd563ef80170b1e 0x1f4435ec2830601 0xcac5188307061e)) (q (w 0x1d943748193110a 0x5c16482df0f72 0x23de56187388f73 0x100c51784c30bb6) (w 0x23fe2d787e10ae6 0x23de2b9840311ed 0xc1c18789630fa1 0x23fc2d188f70bba)))) (q (q (q (w 0x15cc3dc85d70b5e 0x17143e783550806 0x5c30d87d70b82 0x1f6423687e10fca) (w 0x2c0200bc1570706 0xa042d541578806 0x10d42d343558b6e 0x11b61418aac8707)) (q (w 0xfba30dc5011659 0x5f455147b98d72 0x126c1d6876507ee 0x5a247bc7dd16de) (w 0x2ba247fc06d0332 0x1f745b783ad1262 0x29fe1b485349463 0x5c3ea8ae515d2))) (q (q (w 0x2a6e0368168950b 0x1f422b2c3ab0ac9 0x1d942b685450446 0x126c51883ad07b6) (w 0x2a143eb850716de 0x5c3ea87dd0b7a 0x17443f284850fc6 0x28c603483fa8a8b)) (q (w 0x1a4542c3bb07f5 0xda459389af1547 0x1aa41d34ac98946 0x1444784acb92b2) (w 0xfcc1fd819307fa 0x3441dc87650f3e 0xda424080b7019e 0x16fc3eb87df0f9e))))) (q (q (q (q (w 0x5c3ea85bd0b76 0x117422a88a491e3 0x15961a5856495b7 0x2aca458c8b11261) (w 0x1b8c2b98a7f1346 0x2b2427887e10a0e 0x2ba43ec8ac507fa 0x151400b87d514ea)) (q (w 0x175a559c7e30fca 0x2acc5724ac98592 0x15143f188f10fc6 0x23c615183008a8b) (w 0x2c9a559cb67097d 0x15ba56ec34706c6 0x57a572c3bb10fe 0x294425f4ae9816e))) (q (q (w 0x186c15b8b1695db 0x177c1838b4c856f 0x11dc2eb4aef8fca 0xb0415f81f51607) (w 0x2c16141846d0b56 0x22145828afd0fa1 0xcac2548b0c960b 0x2c1416482d905ba)) (q (w 0x1f3c254caef0b5e 0x1f6415b87df0b86 0x22142a287e505d2 0x251c36e891f0dd2) (w 0xadc49742e98dbe 0x29d417442b7968a 0x24be1dd8b4e85d3 0x1f5c53ac5c10fbe)))) (q (q (q (w 0x151400b87d505d2 0x7c0ed82c485d3 0x2c1e16f80cf020a 0x2c363ef85c30f9e) (w 0x2c3258bc39b07ed 0x64c47b8765158a 0x13bc0b780170faa 0x13b4206874707fa)) (q (w 0x140457248f785d2 0x23dc3eb85c10fbe 0x151417484ed07fa 0x12aa174c0170faa) (w 0x2b1247bca39156e 0x1b8c4d1858b07fa 0x1cc0b64ab78ae6 0x1e7c592c0d1161b))) (q (q (w 0x1f4452a8109022e 0x106c21982830fb2 0x170c2d385a90f9e 0x16bc55b87df0a06) (w 0x15cc36f89470bb6 0x1a41fb4b2b8fc2 0x23dc5a2c39b167f 0x1f4409486bc91ef)) (q (w 0x23dc3ec830f132a 0x1f3c1fe840d0e8e 0x2cac3eb85c50b16 0x26c448f80170faa) (w 0x16bc37189a30dba 0x251c2f083070bb6 0x1f943f085730dbe 0x265453087d091ef))))))))) (q (q (q (q (q (q (q (q (w 0x162c2068747061e 0x15cc36f89470bc2 0x23dc3f286e31346 0x1f463f080170faa) (w 0x1c7634c871d0b65 0x1d9424d816f160d 0x2b143ef8a6d0326 0x296247bc0170faa)) (q (w 0x64c3cf87650196 0x1f5439b89958306 0x1d1c47b87d7002e 0x13bc27683fd081a) (w 0xba62a282e90fa2 0x104424d8aa506a1 0x2b143a38765081e 0x1cde3ee81950326))) (q (q (w 0x1f823b2c3d313e5 0x1b7448f8ab7056e 0xa4c204871c856f 0x15cc2f085db0b16) (w 0x1f4c3ed8a750fc2 0x1f942c780170faa 0x1b7c4a386e31346 0xadc3eb8489090e)) (q (w 0xade00b87d50fca 0x2b141fe873709e1 0x1f464ca8a6a8e6f 0x1c0c51c48f789e2) (w 0x1a6437784fd168a 0xff420684090e8e 0x163c3e987db11ee 0x178c18d85e08e07)))) (q (q (q (w 0x1f944ed89b10e72 0x178c1d28a388bc7 0x256437786a909fa 0x1f4427884090d32) (w 0x171423387cf0e06 0x146c2c787d30fb6 0x1cdc3eb84870912 0x1f942b980170faa)) (q (w 0x1f5415b892f0fc2 0xb2419742b7802e 0x221425487e48bc7 0x1f5c36f89470dd2) (w 0x170c3e787d10b82 0x12a600b87d50fbe 0x1f9425489ef0fc1 0xcaa254c6e31346))) (q (q (w 0x2c1438e82c90526 0x1f4c3ed85af0892 0x170c3e788850b1e 0x1c0e3ef85c10fae) (w 0x1c0c2ed8aef16b9 0x1f4425483790812 0x1ba43f280170faa 0x170c3e786df128e)) (q (w 0x112438e44a98fbe 0x15cc55342938526 0xba415b84a88e07 0x4c453d44a98a8a) (w 0x1f6e1c483f28e6f 0x1a43f0c3bb07ed 0xff4206874711ef 0x2a7a497c7d109e2))))) (q (q (q (q (w 0x22b41fc4995885e 0x10343a3806907ee 0x1f743e884f107fa 0x178414985da8e8f) (w 0x140c4ca87468527 0x17043e787d7125e 0xadc25487df0b86 0xba42a280170faa)) (q (w 0xba61d68880856f 0xe0a254c3ad07e5 0x221c37445459442 0x1f4601c81688e8f) (w 0xd8c32f47dd87f6 0x220614b82848fbf 0x2a3a456c3d313f9 0x156a497c3fb1172))) (q (q (w 0x2a4c1a843a5874a 0x130c093864693fb 0x13243ec84d70f06 0x5c3ea82b70fca) (w 0xade2288438802f 0x2dfa3c1c03107f5 0x7bc0ec47d586ca 0x1f961ed83508fb3)) (q (w 0x1394510ca110b19 0x47c47f4a61881a 0x248e49182f094d7 0x219a259c4b308f9) (w 0x9bc15f4a6d86c6 0x103453784e494eb 0x2a3e51084f294df 0x12b2549c0cb02d5)))) (q (q (q (w 0x14fc2c64aa58222 0x2ade327820e954f 0x194577c11f02d1 0x1d243c287a1160b) (w 0x5bc0ca818d0306 0xc1c18187e6960f 0x2d1626487fa9657 0xc0c1838b4d941a)) (q (w 0x2d762648310969f 0x1e142b98b590fed 0x162c183831d0fce 0xff43fd832d15fa) (w 0x268c374888507ee 0x28fc5a64b618dc6 0xee43f78b4f0fce 0xc0a51fc03b0072))) (q (q (w 0x2d842794b4d843a 0x1cc51f83f707fa 0x2d3e442832c947f 0x1faa5b0c30d1239) (w 0xff45288b6b8806 0x1fbc2658b6109e2 0x4ac09687850fce 0x15b43fb4b61823e)) (q (w 0x2caa5bfc5710ae6 0x1c5c595c32d15fa 0x1c5e58387fb16fe 0x24fc5958203049d) (w 0x12fc3f74b7f910a 0x13ca5c1c4c30992 0x1ba45c6c3ef08d2 0x101438b4b8f8d72)))))) (q (q (q (q (q (w 0x1c5e01a80330062 0x1c5e38b80730fd5 0x1c5e38b80650e91 0x2e4618e84d71419) (w 0x1fd25c9c31d0f09 0x2e0c2784b958b76 0x2dfe5838b7f0dd2 0x120c24283531571)) (q (w 0x87c1824b8388fe 0x2e664838afc972f 0x2c1c5b04b9b8992 0x2e76280856e96c3) (w 0x2bf25cfc3150bc1 0x27bc3fb4a8b9516 0x2e8e18182231743 0x1aea5d2c2230609))) (q (q (w 0x2942cc840b0812 0x28e44f7843f08ce 0x26c44d18a4f0956 0x13243418689123e) (w 0x28fc3f787fb1656 0x1fc43f4803b0772 0x1c5c5b0816902de 0x28fe38b83f70736)) (q (w 0x1c5c51f87e10fed 0x2cae26b8908947f 0x2d840b4816f1211 0x191c3f74ba78e2e) (w 0x2ea65b084c30992 0xc1c1878ba30fcd 0x13c437189a3174e 0x2d840b4816f1752)))) (q (q (q (w 0x1fec51f83fd0e2e 0x2e8e2fa89ee947f 0xef43fb8ba9865a 0x130c26487ef097e) (w 0x2d840b4816f174e 0x28fc3f584030e2e 0x16c5bf4ba78ff6 0xec10e84050f9e)) (q (w 0x1f9c0cc83030e92 0x1fec18e830f0f0a 0x28fc3f58ba7060e 0x1c5e38b8b6102d2) (w 0x28fe19183210385 0x177a5b0c1130be1 0x2dfe18b832b0522 0x2e9e18788e315f9))) (q (q (w 0x17ba5d5c06f04b9 0x132c5874bad822a 0xc24168832a961f 0x2ec61d68882975f) (w 0x2ece18182970609 0x1f625dac7f30385 0x13dc54e47d984ae 0x116c22885a6953b)) (q (w 0x2ede10f830288b7 0x116a5dcc1951735 0x1d41fd445b8a02 0x2ef622884349777) (w 0x2efe4ef81dd04c1 0x14da514c58f1451 0x1dc1fc4bc183a6 0x2f1649084aa9787))))) (q (q (q (q (w 0x23c04981f91475 0x2f1e0fa81dc9477 0x2bce599850115e5 0x2f2614085b70b51) (w 0x5725e5c1d304b5 0xd941a84bcd821e 0x2f46183832c979f 0x279a0c5c18b0efd)) (q (w 0x26ce18a89b30cf2 0x9425e9c1c504a1 0x82446146638cc6 0x238c19648c393de) (w 0x2f5e14b832697ab 0x114c3484bd9847a 0xa125edc4c1097e 0x2f762d685a70536))) (q (q (w 0x16b2475c8eb07f1 0xa6c2d64bdf8866 0x27025f0c4330b4e 0xa142d64be38452) (w 0x2d4a5f2c43317c2 0x2e8c57e4b53843a 0x2fa60eb82c497cf 0x280a5f5c3d90975)) (q (w 0x7c401d81dd06d2 0x280e03b825f04ba 0xfdc1b4803b177d 0x1cc3ee4bed87f2) (w 0x14f40fa81d88fbb 0x64c3b84bef8a6a 0xc340c4832c97e3 0x2fce1ef85848313)))) (q (q (q (w 0x14f2339c67305d9 0xe145ed4bf586d2 0xd425fbc3fb07ee 0xda45f74bf986ce) (w 0x2ff614482c097f7 0x2dd40ed81b903e2 0x7340e489c097ff 0x27bc50884f4839b)) (q (w 0x270626b89b289eb 0x1062600c64f0bd9 0x29fc4264c0387b2 0x2932602c5130a2a) (w 0x23ae1b489f111d6 0xfda451c8a30499 0xda429d4c07875e 0x302e2a785d69813))) (q (q (w 0x303611d82470079 0x2712607c2450b09 0x236c3ef4c11860e 0x10dc22984be91b7) (w 0xff458b4c138daa 0x305626184be962f 0x29d24ecc20313b1 0x17e412682ed038a)) (q (w 0x114c21b4a75927e 0x13041ef89ca982f 0xfda60cc56d097e 0xe241b74c1b87a6) (w 0x15ac1ea856e983b 0x16c030874487ab 0x1e9c02b874e983f 0x170c4144c21983e))))))) (q (q (q (q (q (q (w 0xd6c1f74c238fd6 0x3096203858c86b7 0x309e3d485c10f61 0x1704614c5c30fd9) (w 0x20dc2e287f49857 0x64c55d4c2b9856 0x1e9c086878a985b 0x135c2774c2f8ffe)) (q (w 0x30ce05e89969863 0x1e8461ac5c30f61 0x30e62e187fa986f 0x100c1f64c3b90be) (w 0x30fe2e08828987b 0xf542b58c0f0605 0xe341c785d6981f 0x15c45b6886a9883))) (q (q (w 0x100c2b7856b0736 0x82c2f7865496db 0x311642a81c29887 0xc12623c8070385) (w 0xc412e4c49825e 0x313609583029897 0x70a627cc4b0605 0x1ac41f64c518f5e)) (q (w 0x31565a8836a98a7 0xbfa62bc5010a6d 0x7c412d4c59853a 0x114c21a4c5b83ee) (w 0x8444ee830298bb 0x316614a8c5898bf 0x318626484cb0f35 0x13f2631c9e102d9)))) (q (q (q (w 0xfaa632c5f30de2 0xe8c1f64c678746 0x31ae097830298d3 0x31843c784d71091) (w 0x5a4019830298c3 0x14fc29b4c6d8256 0x2b3e2d78ace98df 0xd261a485151531)) (q (w 0x11fa54cc5730f65 0xef436c4c7181a6 0x1eac63ac77f18e7 0x31de26184c909ae) (w 0x261bf80090039 0x8ac00486030369 0x105a115c07d00fe 0x13c220ac415068a))) (q (q (w 0xcc12f44178806 0x31e60fb81f118b6 0xfbc1bf800b0039 0x2e202807f09e6) (w 0x1ed463dc5bf0f41 0x31fe2dd87b098fb 0x12f2640c3a3095d 0x8242ae4c838252)) (q (w 0x321e26487aa990b 0x32261c983871115 0x2ccc28083db15c9 0x322e1dd8af30776) (w 0x14da646c3bb0add 0x5443bf4c8f8a96 0x16144e18247048a 0x10d24e1c7b70ae2))))) (q (q (q (q (w 0x244c1284c91877a 0x307c20383ee9927 0xb1260fc0910e8a 0xd4c5b64c958ba6) (w 0x322c280821b0f4e 0x88c54887a296db 0x15c41ea8c770406 0x9bc5b6873f0b0a)) (q (w 0x932548c7b70a02 0x7bc0f98c1f1226 0xb462889ab0f3e 0x1e9c101823b0442) (w 0xd9c648479f838a 0x1ebc2b783d506a2 0x140454887290b5a 0x322c1a9879e96db))) (q (q (w 0x14dc01d8b3313aa 0x2db410d8c510a96 0x140454885a90b6e 0x2fbc39a8c508f3f) (w 0x14f40fa82210436 0x2a463cf888b0a02 0x15241a889951279 0x2a441ea879f1116)) (q (w 0x270a5b6c7af0a02 0x2db414187a30072 0x169c21884570f56 0xd442da87270e52) (w 0x1e7c44587af0a92 0x15bc1cd83d50ad6 0xfda3cfc5011522 0x1bc1fb49c3876e)))) (q (q (q (w 0xa6c2d182889523 0x307e1c7854e96db 0x208263bc3a310c5 0x2a82645c76d0916) (w 0x1de2648c47d0712 0x122c3bd4c978916 0x326e03888d69933 0xafa64ec03304b5)) (q (w 0x1d45f64c9f8512 0x327664e825e97db 0x1ec4650c79f0f69 0x7ec0fa825e9947) (w 0x329609588d683eb 0x3182653c0711339 0x73a654c4c3097a 0x1bdc32486430006))) (q (q (w 0x14340f385470dea 0x32b61c580249957 0x32be0c181950e89 0x1faa658c0af020d) (w 0x100c2794cb380c2 0xc340c68908996b 0x32e623b8bbc996f 0x223265dc45d16e1)) (q (w 0x794004488d8a2a 0x1aee19a86ba8013 0x2b2a38ec5110e39 0x6a46214acb8666) (w 0x2e460c68b909887 0x732392c3450e49 0x125c56e41cd834e 0x32f6118889e95bb)))))) (q (q (q (q (q (w 0x2f1a65fc3b717ed 0x10143ae4bc78a62 0x145c39f4cc1905e 0x331620d89e89987) (w 0x1202663c2970581 0x251c4f34cc986da 0x15cc2ae4ccb8dbe 0x333e01d88b6999b)) (q (w 0x1412668c0371895 0x32c0b34cd38b4a 0x1bee37d854699ab 0x161266bc27f0a0d) (w 0x14f266cc56b07aa 0xeec45b4c5598aa 0x141c2d284c099b7 0x337e2b8856c99bb))) (q (q (w 0x1582670c3a30961 0x33c1604ce38746 0x11b40f78b6299cb 0x22ee45d807e99cf) (w 0x70a674c5130385 0x11542dc4ceb84fa 0x1d6c203882c99db 0x33c6320867a99df)) (q (w 0x1f6e2a7838f0fb5 0x169a679c21f189d 0x42c2f84cf58866 0x332e665841699ef) (w 0x2ec2f84cf989ae 0x33f609484be99f7 0x27ba67fc3bd0da9 0x33aa2f3c9e70bce)))) (q (q (q (w 0x340618283030646 0x340e190827d05f9 0x27ca682c28305fd 0x27ce23f8483070e) (w 0x341e141827d0b71 0x3426182803113b9 0xbfa681c1251a05 0x15c42c44d099a12)) (q (w 0x3364120856a9a17 0x343e13e82be9a1b 0x33aa688c1d7057d 0x344e16082c503aa) (w 0x2b3e2568acf0bbd 0x34563da879f0f65 0x33a268bc0d117d1 0x297268cc2d905ba))) (q (q (w 0xec4f648f191e2 0x11c40af4d1b806e 0x268c2908c249a3b 0x233408b86371306) (w 0x70a4c1c059080e 0x4343c74d1f904e 0x16c4164d21822e 0x34962e1885c9a47)) (q (w 0x349e06380bd0edd 0x34a608881170efd 0x2002695c10f0f0d 0x34b63b487a3017e) (w 0x349c3b380bf0fd9 0x1fdc63487ea9a4f 0x93c46288cc9a5f 0x34ce42681c29a63))))) (q (q (q (q (w 0x244e127891307d9 0x34c269ac39b0abd 0x27cc25e4d3780ae 0x219a69cc4331446) (w 0x219a1c9c3890726 0x324269dc385071a 0x1c9c433852d0772 0x27b41c983510eca)) (q (w 0xe4e21984bd1446 0x225620b80611129 0x93269ec06107e1 0x334c1824d3f97c6) (w 0x1b5409882230ade 0x35062e68a5c99a7 0xcaa6a1c2030499 0x17726a2c2cf02f6))) (q (q (w 0x1bc42d785f30af6 0x351e27b81ad0b52 0x16126a4c20d05d9 0x79c2a343e387c6) (w 0x1844744d4b8a46 0x52402784de9a9b 0x15c4cb4d4f829a 0x16cc335871e9aa3)) (q (w 0x20ea146c28d04f2 0x218a2d9c5bf0b8a 0x15cc642466b91b2 0x23c0fc82668e3f) (w 0xb8c68f41f98126 0xa0c2d54d5385c2 0x91c12080929aab 0x3566261814e9aaf)))) (q (q (q (w 0x271a6adc2091a6d 0x200418782ed0a4e 0x20e24e3c26f0506 0x13dc2b885530ad2) (w 0x2cfc3a845538736 0x100c2068d5d9042 0x223c388858b07fa 0x173415f81c5049a)) (q (w 0x20f427b89c70b52 0x20e22a9c5530736 0x13dc10185590ade 0x154c61445598736) (w 0x1c9457a45538ab2 0x15661fe84031042 0x1c96065806502d5 0x20c24e3c4cf0d31))) (q (q (w 0xc5c3984d5f876e 0x87c6868c4e8e63 0x3586183830f1002 0x1d443c6806b15dd) (w 0x60c0ca818d0f52 0x1c943a84aef82de 0x5bc0c181950f52 0x2d7e2048b5e8e4b)) (q (w 0x33646868245189d 0x34d2627c21f0ad6 0x9741fb8d358406 0x31b43d44d6380de) (w 0xcbc183816f0306 0x16242fa8d658652 0x23646b288009acf 0x1e340908a049acb)))))))) (q (q (q (q (q (q (q (w 0x132421e85449ad3 0x156420588310d32 0x1474377858d16be 0xc3c2dd883b035a) (w 0x146c27b88331026 0x1a144a38839107a 0x9322a2c6891346 0x147c2bd8d6b841e)) (q (w 0x1fb228fc58d0b16 0x12ac2e1841b144e 0x147c2ac88310992 0x154c0d686f10cae) (w 0x313c3eb89a10b1e 0x247c4d185451002 0x13dc3418689111e 0x6b641c883d0a36))) (q (q (w 0x64c3b787251851 0x357a28fc83d15fa 0xec6694545949e 0x154e23681b719b2) (w 0x289c2a985b50869 0x170c4d087ed14ba 0xb2428f8801189e 0x146c27b81ad1aca)) (q (w 0x279a0d6c839107a 0xc3c57e84e989d2 0x1c444f787330d06 0x98c13289568a3f) (w 0x1c943b745539ac6 0x2b3440045598326 0x15641968afd060e 0x1fb42c4871b110a)))) (q (q (q (w 0x20f42b985c30a3a 0x6b60d684f91076 0x13e626984cf0d35 0xbb4113820319b1) (w 0xef42b745599a92 0x271e26989c68e4b 0x1774614c5710e7d 0x23e608f88f89abf)) (q (w 0x358e4ab82150ad5 0x351c2ee81e10ae2 0x16a413885af0b6e 0x9bc2cd883b0d26) (w 0x13dc3e188330ab2 0x1bc432b869d1072 0x1a0c44c81ad09f6 0x9c63eb8685128e))) (q (q (w 0x166c2c889d105d9 0x251c341889909ee 0x6f466c45598d0a 0x9bc17682850406) (w 0x350c2b549d18b52 0x177429b8571038a 0xa9c4e885af0b92 0x9c42ac883b0d26)) (q (w 0x1a144478899128e 0x20e441b84f70d06 0x20040d684fb0d3a 0x1566339824c84e3) (w 0xb3415585f3040a 0x1e3447c82a90596 0x6343b787d70f52 0x5bc0c98aef0306))))) (q (q (q (q (w 0xc3c1388d6515fa 0x1bc43e188331002 0x255a102c1ad09f6 0x35ac10c81c5191e) (w 0x13dc2b8857b0ad6 0x1bc432b8839106e 0x9c617381ad09f6 0x19ce2c5840b138d)) (q (w 0x6343d48d690ea1 0x351e0b78183032a 0xc746b4cb590f19 0x35be1968d6d860e) (w 0x9f443c4d719a8e 0x15ec1388d6b05b2 0x16fc2c887ed0bba 0x6b427d86f10cae))) (q (q (w 0x20e462787d705ce 0x19cc2f0487989ee 0x21e441d8bc904e2 0x20cc4098c4f0fae) (w 0x13ec377883909ee 0x174c6874673835a 0x359c29b87ed04e2 0x78c0f381c5038e)) (q (w 0xc6c3eb85f31ad6 0x268c3398c4f062e 0x1a14344888f128e 0x8141738d710d06) (w 0x20dc27b87c31066 0x13ec37886571072 0x163c64f41c7835a 0x9c60eb8c9c840b)))) (q (q (q (w 0x1dbc3d488f90f19 0x102c0f586fa89f7 0x20cc6b289ef0b12 0x73a339c5730f86) (w 0x1dbe126824f001e 0x133c2c8840b0d01 0x279c2ee89ef09a6 0x1a1434489471346)) (q (w 0x204c5778681865a 0x71c2b981ad1066 0x16441488c6490f3 0x161c1be84f28523) (w 0xc3c43c48f98816 0x17c43534c659002 0x3c2cd82af0146 0x234412682ed05e2))) (q (q (w 0x204c28f888f1132 0x82418781ad0f86 0x200463287d7038e 0x1fb45e485b28147) (w 0x20843a888ed0aa6 0xff4201840d0a7e 0x26c44d189ef0b12 0x20dc27b86830d12)) (q (w 0x1fb22a9c573035a 0xa4441d82cd14ba 0x1f0c41985af0b22 0xc0a148c1ad09ee) (w 0x20c409484bf1a6a 0xa442ed84c30992 0x1c4438989b1128e 0x154c148cd650ce6)))))) (q (q (q (q (q (w 0xc5c18e831b0f1a 0x15cc0d68879060e 0xafa2a9c0a3038e 0x1a022cdcceb0ba6) (w 0x80c5ab46818ae6 0x23e437d81e7049a 0x223c4d189030b12 0x20cc34186890d16)) (q (w 0xa442b981ad0f86 0xc5c18e831b0f1a 0x204c6a38681060e 0x71c2b981ad1066) (w 0x28e2a987d70146 0x9bc17682031919 0x64c27d41ad8b52 0x71e0b78183031a))) (q (q (w 0x1622051c0a31079 0x75c29b853f1852 0xafc0e889568523 0x9bc2d485cd0b6e) (w 0x13ee101821505da 0x177441085af0359 0x1441cd8571187a 0x343412e856f0ad6)) (q (w 0xa4441b89a109f6 0x22644ba89471346 0xcb434186850d12 0x20f46278d611002) (w 0x22bc2ae41ad95de 0x1c4462a89b100ea 0x23b40eb853f0b12 0x133c20189c88523)))) (q (q (q (w 0x297c27dc4c909a6 0x268c51c89e713de 0x1a1434489b1128e 0x15cc1878afd0a3e) (w 0x1a0610e8d088aa7 0x350415f81d112ae 0x20044d08bc90506 0x15cc14888370aa6)) (q (w 0x20f457781ad1072 0x6b605188331026 0x14dc2b881d31ac5 0x16bc2e485b70bba) (w 0x170c2d9883713a2 0x1a0c3428899128e 0x313c6b08801065a 0xa46577883d0fda))) (q (q (w 0x279c4f788f909f5 0x13ee4a389a31206 0x1a14344868b1472 0xc3c28f8afd1362) (w 0x15cc05188331026 0x13ec3454553907a 0x15cc19686850d12 0xc0c092878c89f7)) (q (w 0x21e627d8307063a 0x204c51c855d0406 0x2bbc457c0a31066 0x1bea4abc8010ae6) (w 0x162416682cb0636 0x1c446b2832d11f2 0x1c144d888851206 0x20cc28d89570e0e))))) (q (q (q (q (w 0x255e2b98aef0f86 0x154c4ab85c3106d 0x20f457782911072 0x1aea0d6c1ad0fda) (w 0x177c2218593014a 0x20c42648a4f0956 0x102c2018821076e 0x1a0c48f839b1066)) (q (w 0x20da148c685128e 0x71429f85230a6e 0x29421f89be92af 0x13bc4188a4f0956) (w 0xa4441085d9076e 0x255c2c6840b0806 0x240c126824f001e 0x1a2c447891f1346))) (q (q (w 0x20cc40986830d12 0x15ac10185790f86 0x27262b885690736 0x1dbc0e28b631341) (w 0x297e153888f049a 0x176c22185930e39 0xa4426484ab062e 0x270c2b788310736)) (q (w 0x944410820300a2 0xff42048403049a 0x16242c588f912ae 0x247c4a389a31206) (w 0x1a14344868b111e 0x20c2632c8130d06 0xe6c0848129149e 0x297a646c56f181e)))) (q (q (q (w 0x9340f185ed0c92 0x223c48f8c8d0406 0x297e16487c31066 0x1a642ed844909dd) (w 0x7ac20481b5138e 0x1ccc47c85890b16 0x1e3452f86dd0e22 0xc5c18e831b1002)) (q (w 0x31946b2832d15fa 0x20cc40981c71852 0x112615387d70f86 0x112252fc039181d) (w 0x351c4004449835a 0xabc6b282ed1392 0x15ac101824d0556 0x272644c888f0ae2))) (q (q (w 0x6dc0e28d4319b1 0x2002632cb730a6e 0x22141968d4713a2 0x14fc2e485890e36) (w 0x223c44c89c918ca 0x170c41b85b30fae 0x10c0a449c98fda 0xa1414b8299023e)) (q (w 0x1e346af85af0b52 0x60c0c687510f52 0xcb40b78d47032a 0x16cc4e486830e66) (w 0x35a440049c98fda 0x2724183830f063a 0x4a457d49c99072 0x20e422489c893a3))))))) (q (q (q (q (q (q (w 0x15cc4574449835a 0xa9c0e385531002 0x26841018d04915f 0xc6c4ab86fb049a) (w 0x23e40f58307062e 0x1c446b2832d0b12 0x26c4442893f1206 0x200445787070e0a)) (q (w 0x1f0c41981c70aa6 0x6b43eb82a70ae6 0x351c43c48af8892 0x157440088798406) (w 0x20cc4098a390e3e 0xcb24abc5730146 0xb2c6a386730636 0x1c4428f8d651002))) (q (q (w 0x255c38389b1110a 0x112445787ed0b86 0x1dba0d6c1ad0fae 0x19262f684498c92) (w 0x56a0d6c1ad1079 0x1d445e48af816e 0x26242b383f692af 0xff4206875100de)) (q (w 0x20c44e8878c9393 0x274626184c909ae 0xb1c05680b701c5 0x9cc13b81eb03da) (w 0x35242a3849104de 0x195437c861d0d96 0x133c4e384f90c86 0x15e42bd837d09ae)))) (q (q (q (w 0x28542c584f309e2 0x268c3438627061e 0x2bf434589030d12 0x100c4e48820815b) (w 0x9042a5859a81c7 0xe6c1a9897112fe 0x20840288c3d07de 0x87c4ab88bd04b6)) (q (w 0x2bbc07180ad1002 0x20ec4d0850503ae 0x226441a88331026 0x2b63eb883912ea) (w 0x15b42eb82151a31 0x2da441083b71182 0x15e424284c3099e 0x14fc2a085210ae2))) (q (q (w 0x162c27984f11062 0x20cc4098b9b142a 0x240c34489a3106e 0x14045778afd0d16) (w 0x2a443a840e39072 0x100c20682911042 0x38c139c3fd0812 0x20e4577830f15fa)) (q (w 0x27445b4882081c7 0x14842bc84c9099e 0x16342c584f10a82 0x166e41c88331026) (w 0x1a2c4d1890304e6 0x3414183832d0d12 0x2bbc0718801043e 0x25d40568501106e))))) (q (q (q (q (w 0x20da056c7d71072 0x38e2e185b30a02 0xea41db8b111041 0x1ab434782030ada) (w 0x32ac34a8959049a 0x15c42bc837d099e 0x162c27984f11062 0x20cc4098b9b142a)) (q (w 0x268c41c8975111e 0x2bf434589030d12 0xa446ae4273838e 0xff42048403081a) (w 0xc3c57e82730c3b 0x71c4d087ed015a 0x35aa139c83901c6 0x133c4e38cab0caa))) (q (q (w 0x13c42bc857b06fa 0x240c2c6858b09e6 0x35c4344868b1346 0x20e444788331026) (w 0x27123a8c801038e 0x15b41fb820300a2 0x208420483fd0522 0x27641fb48c18806)) (q (w 0x4242a249578ada 0x15161cd85670606 0x223c460830712ae 0xff407181c7123e) (w 0x9422b3c4031042 0xfdc2d880511956 0x15c42b185890bb6 0x1a244a389a30ace)))) (q (q (q (w 0x2684071888f0d0a 0x2744205840907fa 0x35bc41d84031042 0x71c13988010ea2) (w 0x38c3f680ad1342 0xedc2b642739072 0x9345b482031042 0x14842b88579099e)) (q (w 0x13c441885230a82 0x204c5cd8a150b16 0x20e44ba888f1066 0x1a2c48186891346) (w 0xc3c57e861d15fa 0x71c41b87ed015a 0x20e407182730a02 0x268c481859a8ac7))) (q (q (w 0x258a2b3c6890d16 0x166e141832d060e 0x255c14883070a89 0x274427782930ae2) (w 0x102420584031042 0x159c4a3890307fa 0x20042cd86850d16 0x140441b81c70ac6)) (q (w 0x204c05682730b1e 0x247c4ba888f1066 0x20f441c80e30fda 0x2bbc2a940ad835a) (w 0x20f4051871f0fae 0x21e42ae42739002 0x20cc4098a390ae6 0x2b4139883d0146)))))) (q (q (q (q (q (w 0x35b440040a39362 0x20f40e38afd065a 0x1a0c0d6883901c6 0xc6c33940ad8146) (w 0x20046a3832d062e 0x1c44341883d0a3e 0x2b42a885030a36 0x5a2051c1ad0146)) (q (w 0xf3c2be40ad80d6 0x6b6110825c81c7 0x19c4ce41c793aa 0xa46033894084e7) (w 0x97228fc4c909e1 0x1a941b0454580ea 0xef466945538be2 0x159e57f86848ac7))) (q (q (w 0x323a2bec3b907ed 0x1ca421a459b83a6 0x155c25745ad8b5a 0x25e4567461d8bc2) (w 0x1b7420b4673928e 0x147e206851e8d4b 0x26fa38fc05f0bc9 0x113c04c800d06f2)) (q (w 0x13bc27885df079a 0x4f409d815d02b6 0x18bc31c89030e66 0x135c17786771132) (w 0x2d5204cc315021a 0x1a0a09dc1170992 0x132c552413d95b2 0x113e08682ee879b)))) (q (q (q (w 0xbba317c4cb196d 0xfda394c32b0552 0xbb23a8c86f1806 0x223c44c824d055e) (w 0xaa41558558855f 0xc3c157868311b2 0x156608985e4855f 0x151a3ebc05d0bdd)) (q (w 0x8c42c5858906f6 0x20ce69387a88fdb 0x19ca43cc8c5049d 0x3152460c4c9022e) (w 0xdc5fb49418a02 0x23024abc56f13aa 0x1912460c117126e 0x1b2c24849c98686))) (q (q (w 0x9042b646cb8c86 0x13ec2af49d1846a 0x1a0c4d882090ae6 0xbb227dc30f065a) (w 0x10041f549d98412 0x1abc34d83a906ae 0x21f446382ee9523 0xcb434188731132)) (q (w 0x100c2c648c7822e 0x2b661d18912959f 0x1562577c19d029d 0xa7415f4afb8026) (w 0x1844664aff852e 0x319626686729807 0x327a4f1c3a313c5 0x14742c44c8d83a2))))) (w 0x334e2918250991f 0x2ed2684c05b049d 0x687c3210646 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(4,1188999232510689289),(5,58492806812863091455796269329919647758),(11,1425454),(76,2535548808413768843689140559274013),(81,1753174),(86,788217906391629969),(113,2515288693821595332952751874785324),(116,1558361475654434842),(157,37782289530698984778358806),(158,1445734097615052826),(171,1657393389530579023),(196,175925820104721),(197,711654505246343185),(213,282280554095039643588122443794),(214,129204428857486),(218,14905419600110310195234),(227,129207784308911),(230,255045873673483133110347685906),(231,10847144912192706764806),(250,128104850071694),(252,62870562861605474578579596),(254,109413823348873),(258,6863017558368784269427),(261,1342104577880981547),(262,1342130966160048171),(263,1342130966965354539),(277,24846642993039092099223435417743442141459050012686),(308,11879694480),(309,833265998702682264),(312,127005875372207),(313,102816149790865),(314,11585073225236054728730),(316,11289920813158069854226),(317,11289920815357093109778),(323,8929070911221921120426),(326,4317051569788667977746),(328,96768768712849),(329,63140865383266934065693321275441217602),(343,562982392705703978),(347,133055538471123),(372,1058459725644046478),(392,563000536862253088),(393,2842945),(416,3724379633863331451581623626217549261437100038),(417,14794739153262386675778),(420,1040457423172321486),(426,133604757168309),(428,8966135552647921811606),(429,12322888959833724805134),(430,12027664488512367419398),(431,12027736546106405347334),(432,12027736550504451858438),(443,1860037229746470986),(449,9003105606939157643476),(457,8966167083895043580058),(462,2332724719933924086383570313297926),(466,896368328807712184897381187660),(467,1486246156383649867),(468,1486246157188956235),(486,1558295504352665629),(490,129207784546474),(497,15906209933),(522,14027440272),(523,193520221151264),(526,247615514129579597174357114886),(528,8966176069101918019757),(533,12470512451469814947858),(548,117579178250340059769552936),(551,11584825526706189361181),(557,1094503917571219669),(561,73752592536779443454320793),(566,73450729886136926427529384),(588,1026940026482163865),(596,1058460275534569670),(601,8154447287659701821638),(620,2515266406971510306941989988876316),(625,14832844956),(626,193519952330769),(628,14020088504801988935713),(634,4612167954170957660192),(636,15053106169082238533698),(637,37782879916585186134188064),(638,194621209362531),(639,129204361674911),(641,15705358563),(642,16242229475),(643,16242262243),(645,124829560836974808341798986),(655,1585335794418319377),(674,113811266068650),(675,1621353597059530792),(679,128108541313192),(681,252565762575990229080561827846),(684,117570471193471488694116358),(689,129208053096635),(690,8929215044004330725581),(691,1445724207648178236),(702,120410483581070),(704,15906717900),(705,15906717868),(706,15906472108),(717,127008761045161),(726,1094498968896454834),(729,16242098231),(732,134706416484532),(739,1751962934055714870),(743,106695673542755370721206346),(753,21476352032),(754,1751936541212688390),(755,563008783468068924),(756,1769950939722170374),(757,1787965338231652358),(758,14315123789751604543522),(759,1823994135250616326),(760,1842008533760098310),(761,15089887040847405711394),(762,3023169),(763,750253929316182053738829234190),(764,3547451),(765,37782916774058281973399612),(768,3252489),(769,3318025),(770,3350793),(772,3219725),(774,3318029),(775,3350797),(777,3318031),(778,3481873),(779,3514641),(780,3547409),(781,1094503917571203273),(782,7708172341677700124820318760296474),(783,3186967),(787,3449113),(788,3547417),(791,50033148256285),(792,129758144053323),(796,3514655),(797,1950141653927059470),(798,14499591230488700059682),(799,14647165183078376472610),(800,14794739135668052885538),(801,14499591248083033849922),(802,1801502529956790326),(803,120960977592474),(804,50180425894264476946815888659252052002),(807,3186987),(808,3219755),(811,3350827),(812,252227420206399502),(815,13960339654),(817,468418344866070542),(818,2170465435547780508135207559380998),(821,1441280530733031480),(822,3383607),(824,3514715),(825,1032515441575152628765896966170),(828,3121467),(831,3350845),(832,102816284008621),(838,57179973812256),(839,3187015),(840,1026942225304133832),(841,1765473732937826358),(842,14647165200672710262850),(843,1819516928466272310),(844,14942313105852063088706),(845,15052993570294320398402),(846,3219811),(848,3285319),(849,3318087),(850,226505569984544),(851,1837531326975754294),(852,3187019),(853,3219787),(856,3023183),(858,3481935),(859,120960977617103),(861,282280555275775397087943393298),(862,1094478076094898330),(864,3383639),(865,3449175),(869,247614909629780805311978291224),(871,133606502392039),(872,2842911),(874,120410617757883),(876,120960977551517),(877,8117553768722064375948),(880,2974049),(882,1062978718636040394),(883,102266997989527),(885,127008761110697),(886,1441184320109936669),(889,3383655),(893,259998239548003133278107533346),(894,486447590608224298),(895,2973999),(897,1711502556964675676),(903,103915929821340),(906,24763629600),(907,12215115830),(910,35365286459720864111280180),(911,117570950840342602533978127),(912,59378997100576),(913,101167351906343),(914,129207784661162),(915,133605831188693),(916,96725650394697040501407770),(917,24181431311140196295327758),(918,23879015370781403396653070),(919,1292583126337929242),(920,15089999657227509891106),(922,133605830877365),(923,1094503916765667511),(927,15839617250),(931,23689887776),(936,995409330659524750),(946,1026942225639629000),(951,91284746525816695866867752),(961,113813011087515),(975,1094503917570736158),(988,1945599024791339022),(1000,111611168940174),(1002,127008761307337),(1003,122406174417886809864421391),(1004,100067437764751),(1005,1049465170907709608),(1006,113812742340767),(1007,118211460325577),(1008,129206576603278),(1010,1067478470241165512),(1014,13578424990195270393896),(1049,7896026205551489368087),(1075,1094495120471548102),(1076,13429788191944845393964),(1077,183623744045126),(1078,125359158403281),(1079,113813011112078),(1080,1360112928807968785),(1081,3383583),(1082,2629919),(1083,1445673074652561430),(1084,157783073046542),(1085,19260735520),(1086,10551947470165694996502),(1087,114363102478507),(1088,103916332564659),(1089,932357836364963985),(1090,3547457),(1091,29058596896),(1092,19260702752),(1093,1094503917638443206),(1094,128108541313191),(1095,3383599),(1096,193519952723999),(1097,5801442612927300097727983840796686),(1098,3394556719773790756886),(1099,157785824821279),(1100,3383611),(1101,126453501706321),(1102,86871082934302),(1103,2028448957264014187371642338213922),(1104,1035928531555958934),(1105,176474770718758),(1106,1058466873409683663),(1107,100615380738099),(1108,1026940026280878283),(1109,8412692695292820635790),(1110,1026942225236975816),(1111,1288112508703596570),(1112,1040449725382910150),(1113,1026937277300465809),(1114,584376615431939793531317059724),(1115,1035945575932575886),(1116,3547423),(1117,13614057431961165742088),(1118,1058448728514674830),(1119,1094477526137757846),(1120,1032536902406527517464153514015),(1121,4612167947571941466126),(1122,2482463),(1123,55617339620464475131609119),(1124,126456320155706),(1125,193519952273425),(1126,10551947470165694996494),(1127,1288079525166702606),(1128,1360145915297783822),(1129,91280762353413126405472270),(1130,8043712770668483002454),(1131,968374535870169230),(1132,175930249535544),(1133,118211393167510),(1134,1364608281359892494),(1135,1288059732078305294),(1136,102266998014131),(1137,1445688469694529562),(1138,1445688469694595114),(1139,7490080713748104462364),(1140,1734165097308804530190),(1141,8523422700980246069390),(1142,1044962122311065775),(1143,270233571908829198),(1144,73450582312183786861117594),(1145,4612172451171568713757),(1146,968361891486441614),(1147,129206576603281),(1148,1657518184167186464),(1149,52896408282400626865520718),(1150,932341340871843994),(1151,932332544577454225),(1152,14362787964),(1153,3514721),(1154,2892097),(1155,176477790928928),(1156,50582904078368),(1157,117659959263260),(1158,270241818715881486),(1159,1589814654229069838),(1160,3514703),(1161,2951834876849175216142),(1162,2951834874650151927822),(1163,157786093256736),(1164,3121473),(1165,28723085344),(1166,23689920544),(1167,3383643),(1168,2892123),(1169,1562782060006162458),(1170,3416379),(1171,1292566082363932698),(1172,86322065391674),(1173,3121499),(1174,119861130215514),(1175,130873857835166102444040214),(1176,1040449725382910154),(1177,117658348314654),(1178,3481903),(1179,1414228693312036890),(1180,3023135),(1181,126456253759655),(1182,117659959279646),(1183,3547439),(1184,8966176092743230144678),(1185,1040432131183337622),(1186,2892119),(1187,3416445),(1188,247605237042488134778759692312),(1189,932341340804694166),(1190,100617260572822),(1191,113810192195738),(1192,113812004143263),(1193,932341891634380959),(1194,6899902026671154905142),(1195,8670996659618042208458),(1196,14315123807345938333762),(1197,98967590600828),(1198,96218006151322),(1199,133606032556210),(1200,16309330098),(1201,12617998514),(1202,102816283836559),(1203,102816283885727),(1204,2892079),(1205,194066956730382),(1206,96217939001494),(1207,102816082550934),(1208,1062978718233223343),(1209,1094504467595583658),(1210,3383631),(1211,3394561240968422752270),(1212,3416411),(1213,1040449725382910094),(1214,968388282987126926),(1215,1044962120432017583),(1216,2744607),(1217,31133197518314924690104337),(1218,14832607381),(1219,24181431293125797785813006),(1220,1040432130981970062),(1221,1040443126635159694),(1222,7896143326083057901743),(1223,10469482555),(1224,1035930179346415677),(1225,1089973374874959933),(1226,133605831139541),(1227,252219173399347214),(1228,116560246309013),(1229,16309330130),(1230,102816149790862),(1231,113812004274351),(1232,16242098279),(1233,3481969),(1234,28522119248),(1235,1441220604195176480),(1236,129206173802669),(1237,15906513068),(1238,117112015749264),(1239,14295900304),(1240,3383659),(1241,37782879880552540019073050),(1242,792727553399988360),(1243,968361341596418201),(1244,102816753819802),(1245,226503422312480),(1246,2213875032012842336282),(1247,247613398103517356855681761286),(1248,4612167936026263920666),(1249,1058466322915647630),(1250,270241818984316942),(1251,14942425704639981224002),(1252,2312447264810623354596628451835958),(1253,121510196510876),(1254,15772434587),(1255,129207784259693),(1256,129206173704365),(1257,1058466322848465038),(1258,15772434575),(1259,1058448728581857422),(1260,11585037196439035723823),(1261,3481963),(1262,103915594293390),(1263,96218677321870),(1264,96218408771726),(1265,109411771653779054783848495),(1266,3416427),(1267,1711436585058926652),(1268,1035946125889749142),(1269,972895730905194646),(1270,1094495120404332698),(1271,202318528995408),(1272,1040449725315760270),(1273,8412710711340798935190),(1274,8412710711340798976150),(1275,936862535503962271),(1276,96768768565390),(1277,99517681959056),(1278,8412706209940329005213),(1279,129204361674894),(1280,486432743375585294),(1281,64987400589598832329089183),(1282,87971601793169),(1283,1094477526070509718),(1284,1094477526070542490),(1285,119311374598343),(1286,50583440949280),(1287,113812742299790),(1288,3023201),(1289,1094495120471548054),(1290,563007133395148832),(1291,1094498968963555482),(1292,1058466322915647686),(1293,6715263390866586460175),(1294,8154384215269987958920),(1295,3394597243924032733206),(1296,23690281040),(1297,120410617782426),(1298,10551929440923711389721),(1299,1094498968359362743),(1300,124807925784691),(1301,27808651491856696322809878),(1302,127007620407462),(1303,14765744338),(1304,113813011087505),(1305,986391685037965471),(1306,73752592532275843088703636),(1307,414379549531914254),(1308,1630371791766306890),(1309,62871485144761566481203340),(1310,1585317652208025623),(1311,1026924631440031901),(1312,104576031414278396255133725),(1313,134702725243050),(1314,157785824821280),(1315,3246987262537337356302),(1316,10551803340134145040406),(1317,515043509127709532471063355532),(1318,1040449725517127830),(1319,1558314196654440474),(1320,13960339611),(1321,190771442155552),(1322,3394610785512663023642),(1323,716156463458951310),(1324,932332544308986001),(1325,986402131606118542),(1326,1099011914909311159),(1327,1058470170870636714),(1328,57180510486545),(1329,986376289995956366),(1330,716157013416132753),(1331,1589814654229102662),(1332,3246987288378746650656),(1333,113810125070481),(1334,8966104026902922125513),(1335,59379533742097),(1336,3246987262537337356310),(1337,202317388120143),(1338,130873009199294454394380330),(1339,133604757135541),(1340,7453250304037310570638),(1341,1094503914618151066),(1342,126455716888743),(1343,1044962122311327951),(1344,1558330689396105298),(1345,1585335794150318160),(1346,129206509420686),(1347,9039999095634050605222),(1348,1040450275608510671),(1349,4612172457768705810464),(1350,113813011087519),(1351,57180510879776),(1352,67797402372312751034125638329254379586),(1353,824246703410585742),(1354,1589788262728417302),(1355,827009236169709322316370542671),(1356,1053929182612791326),(1357,932333094467485841),(1358,127006881423459),(1359,133605831123154),(1360,8486475169637500305608),(1361,129206509420689),(1362,12765561280206010277917),(1363,24697970768),(1364,59379802570784),(1365,24696946767),(1366,8486331036855090659496),(1367,190771442090016),(1368,3394610782213994143775),(1369,8412701696994047139994),(1370,12765561280205473407007),(1371,1751958533056069675),(1372,3246987288378477903886),(1373,175925551693849),(1374,109962371203209),(1375,104576695564619044209549341),(1376,1914098568290648138),(1377,28522152016),(1378,127008023118031),(1379,133597307232307),(1380,134155989614649),(1381,32040223946947669793529928),(1382,133603280773303),(1383,24696913999),(1384,134156726722611),(1385,127006881423399),(1386,24181431311140196295327761),(1387,2914918847612801204241),(1388,32342123342444149615181838),(1389,1103511116020621519),(1390,1089990971021189321),(1391,309520072064724675183499501597),(1392,37782879880570134554337340),(1393,1445706064028385306),(1394,129207784571087),(1395,27808651527870649867649046),(1396,1288112508703596558),(1397,2213861508018545573910),(1398,990912328505090250),(1399,66497856761726133561598092),(1400,129207784677578),(1401,1094503917571113162),(1402,1058470171944542412),(1403,118761685827607),(1404,259998239548057189669654773800),(1405,963137300016940955029874106391),(1406,175930249535520),(1407,103916131229862),(1408,1657393389530579024),(1409,9003056061295472607383),(1410,87971601817745),(1411,12214255649),(1412,12765709898993713274909),(1413,544757697290793403921059741836),(1414,113810125045910),(1415,50033685127197),(1416,827042477460455760500823244872),(1417,235851418894416),(1418,972895731106177177),(1419,113808983597131),(1420,2744641),(1421,454634191891773956306766173656031850725442),(1422,175925887434777),(1423,1878069771875745884),(1424,1711436585663029340),(1425,118761684885575),(1426,968387731620356250),(1427,8929206035155875692742),(1428,1558361475721682970),(1429,562993937913217053),(1430,127008761372873),(1431,1094493471136981142),(1432,1040450275608436886),(1433,1094504467595583690),(1434,972895730301067417),(1435,1504253408134668358),(1436,827043686533867342118183862342),(1437,133605428519127),(1438,1630361895557636173),(1439,114363102478481),(1440,209463139827744),(1441,4612208486567603830816),(1442,100061799997494),(1443,1094495120404332701),(1444,129207382007962),(1445,129207382007995),(1446,103366643802266),(1447,29058629664),(1448,127008761258150),(1449,1089973926376104090),(1450,3394561215127013769238),(1451,103366643761309),(1452,129205234262173),(1453,777500098112323837167787278395),(1454,562999987106439200),(1455,202318528970829),(1456,123615100291544634567647238),(1457,1094477526137757862),(1458,534854176828936409132123234440),(1459,1026942225773822109),(1460,454634856505781752285016908601761049657410),(1461,113261912137782),(1462,134704335896755),(1463,125358889951436),(1464,134706416484541),(1465,8560329705972183711912),(1466,1089973376687325334),(1467,193528609767456),(1468,233654610387024),(1469,563008783468068896),(1470,12323397936969086001226),(1471,14020966716625668972576),(1472,127008023060630),(1473,64987511112381206024683534),(1474,125358889861273),(1475,65288783422205408773849233),(1476,129758144315579),(1477,27808651527886044909617178),(1478,106397794942985758702829582),(1479,15938378736838400802830),(1480,8389328925),(1481,819740902477504566),(1482,126456051949622),(1483,1058448728716075162),(1484,563000536325382176),(1485,562999986569568288),(1486,1094503917571096746),(1487,14020088505352482938909),(1488,13577857580626982076470),(1489,176480005742672),(1490,129205167079578),(1491,562982391833165850),(1492,563008782662598688),(1493,932341891634380945),(1494,122407096840658888262115334),(1495,1441184319908610073),(1496,1058459725644292241),(1497,102816485294234),(1498,819754099772031030),(1499,1058449279075868826),(1500,562999986569568273),(1501,113813011087535),(1502,119861331804371),(1503,1035927981598785678),(1504,1044962122311000233),(1505,936862535235526815),(1506,1589821252104241226),(1507,128106460790951),(1508,133605830910133),(1509,1040428282691272873),(1510,10551947455322220896270),(1511,8523422699330979070151),(1512,21476384800),(1513,166037463359502),(1514,270248416054083610),(1515,103915862720668),(1516,103915862761628),(1517,8412701700842472407194),(1518,1094498968359354550),(1519,1094498968963571890),(1520,1094498968963571893),(1521,2028404386888390116774549011972102),(1522,8966135553749580988598),(1523,563008782662590496),(1524,1040432681274695830),(1525,8080619775119255486618),(1526,968388282986971311),(1527,1040455772025569454),(1528,119856968712225),(1529,15906611372),(1530,1040455773166624934),(1531,8412701699742960402574),(1532,8523422700980582056135),(1533,8523413693780991590574),(1534,8929061902373466046614),(1535,8929260061856581927062),(1536,11031603344631304355874),(1537,86441553765684210439553055),(1538,125908511481958),(1539,114363102503054),(1540,1044962121573064870),(1541,9003047054645235482792),(1542,1067464173972308110),(1543,1058470169796755610),(1544,851206170915110926),(1545,8929210537655118815386),(1546,120410080493661),(1547,133055739773139),(1548,8670956114023967588506),(1549,995409880751382670),(1550,128108541427911),(1551,128108541386920),(1552,927828394320977935),(1553,126457663111246),(1554,202317119479825),(1555,126458199785502),(1556,15772434541),(1557,15436791990),(1558,21475287065),(1559,7600896314770914394139),(1560,1585335794216992797),(1561,2066283051829241782286),(1562,126454440845342),(1563,126456052301854),(1564,12214829159),(1565,15436529788),(1566,183623744045070),(1567,126457662333006),(1568,134154445988024),(1569,19949416053143706691321862),(1570,1089970077414260850),(1571,837768498281513018),(1572,986391134678106271),(1573,96768768688283),(1574,103366643761311),(1575,129207784399023),(1576,810742502202261534),(1577,1661872248267030542),(1578,1040455773099507878),(1579,1094503917638443174),(1580,102816753819818),(1581,101716571013289),(1582,121510666354899),(1583,842269349196808334),(1584,14631010397),(1585,788221204926480526),(1586,1032515441575152628214060523546),(1587,12322906976431257542726),(1588,12322906976431257542670),(1589,986391685037899935),(1590,103366643679391),(1591,127008760971369),(1592,7969961829223346978968),(1593,129207382007965),(1594,8670960626968637456412),(1595,1053910488633172043),(1596,12416573609),(1597,100066162270238),(1598,133053122068510),(1599,126454441336862),(1600,12765628834750780792858),(1601,990912328639144093),(1602,13355929156955920621615),(1603,981871588574732318),(1604,1094503917571219657),(1605,963883580156223566),(1606,73146875104243433854066857),(1607,202317388111971),(1608,8597218685024632193230),(1609,184171352080398),(1610,128105386918038),(1611,1053925882802675799),(1612,1089954680358510679),(1613,968374536943952026),(1614,11812593830),(1615,8929061902373466046630),(1616,1058472916629209118),(1617,1058432781501906974),(1618,968376736504078478),(1619,102816149790879),(1620,115459191160925),(1621,31738066279019207557824551),(1622,109412682432649),(1623,10604380193),(1624,65288783476248604570755208),(1625,7600878243190485016591),(1626,193519952715808),(1627,50582904070173),(1628,119861331779735),(1629,134706416558269),(1630,18112759891526742782501747786997104674),(1631,8670996655768945770638),(1632,113259362353233),(1633,15772459234),(1634,1035946125620854867),(1635,851281496925184150),(1636,8486475169637231820950),(1637,4612167954170353516576),(1638,1630371791766306858),(1639,1035945575932321934),(1640,11812593819),(1641,1360144818738946062),(1642,824246703410593945),(1643,1053967119656853683),(1644,129207784276138),(1645,1058472370632253582),(1646,8634098664021563957402),(1647,129206173646957),(1648,12765628834200420999194),(1649,13355924648408021327914),(1650,968375087236792473),(1651,73450729886136926427553966),(1652,124806650757288),(1653,8412557571359201657000),(1654,134706416476340),(1655,1089984369185931345),(1656,11695686131284848214050),(1657,1058449279075877039),(1658,1099011914909573335),(1659,123615100178952994481725446),(1660,4612167947022252638237),(1661,123615100178952994213257234),(1662,990912328102273181),(1663,129207314825403),(1664,68915671624569631903293594),(1665,842273747780321437),(1666,1094478076094898346),(1667,1103498469489172659),(1668,1360130521329647633),(1669,24698003560),(1670,129207784317098),(1671,6973711533059362496566),(1672,1040432681274720431),(1673,69823878640316744065187990),(1674,1040418382992457758),(1675,8523364137141049614495),(1676,124806986391724),(1677,133605361377451),(1678,10551929462364255281166),(1679,927840490828922958),(1680,981870484633411611),(1681,8929151935873978343439),(1682,133056342933559),(1683,963870386016215063),(1684,711654509138894875),(1685,6862891406993494630427),(1686,7896044219949998620695),(1687,827014676003959742973000204302),(1688,27505239323725785829990414),(1689,1035926881885814886),(1691,27505239323725785829990417),(1692,8966144560948835467414),(1693,1094495120404390089),(1694,12322780866295170981919),(1695,411077715929231053555740716837871848407046),(1696,1094498966815842487),(1698,1441184869798633497),(1701,197919140020263),(1702,2914797253721464234006),(1703,539805937133561809179447034001),(1704,2066247023032222793745),(1705,927843239607869518),(1706,1099011913835569335),(1707,8744693534779314937998),(1708,6936696433977169379421),(1709,32342123247850964247633937),(1717,91284894117785883076034598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ea69ac21d16ad 0x1c3c1824d4386a6 0x102438e470f8602 0x57c46282528e3b) (w 0x351e02b88e8918b 0x2a526a4c25f002d 0x2a5652a84ef08de 0x2a54233846b15cd)) (q (w 0x25d468e83ee952b 0x2b9e37486dd1172 0x13cc2358469130d 0x33c418f498795ce) (w 0x33c603a89de95cf 0x23ba68ec4c90bbd 0x15fc2b64d5d80ae 0x357e18e878a8aff))) (q (q (w 0x1e626b0cc5f002d 0xe5c0124d638b7a 0x1034201874e872f 0x287e0878a1e9acb) (w 0x2eb26b3c54b0a75 0x11746834d6980ba 0x35be2e287669adb 0xd4256cc05b15b1)) (q (w 0x98c12e4d718a9a 0x1e826bac2111ae7 0x7146a14cb39966 0x349c06087609aef) (w 0xb4c0da40c188ca 0x35ee030815e9af3 0x35f613281d104bd 0x40e00f82e30205)))) (q (q (q (w 0x287a6bfc5f50b11 0x16c4e24a1f8996 0x360e56186369b03 0x1ed26c2c3bd0ad9) (w 0x284420b4d8798fe 0x28445394d899556 0x288420b4d8b882e 0xe8c5274d8d8806)) (q (w 0x1d7426487529b1f 0x321e64387b69b23 0x9426c9c4c302a1 0x3656341888f0566) (w 0x1d5a6cbc747082d 0x24226ccc7490b86 0x134434d4d9b863a 0x130c2784d9d89aa))) (q (q (w 0x368645c8bcc9b3f 0xd6a54ac1171529 0x210a1adc1cb1926 0x75464f4c938b82) (w 0x1806300860a9b47 0xcbc0e282c90589 0x170c404460b84a2 0x2e2ff800a9b4b)) (q (w 0x7a62f281e90bd9 0x1faa6d3c41d08e5 0x132c3cc4da98b8a 0x45c3f34dab908e) (w 0x36be5c281069b5b 0x52a6d8c03907c9 0x2a526d9c4db0162 0xab46a64db58992))))) (q (q (q (q (w 0x36544cb4db78556 0x2e1a6cacdb7065e 0x18840644b8785b6 0x6a40d382528c43) (w 0x249434187289b73 0x3392394c63310e6 0x23a6ddc2d704fe 0x7c429b4dbd8086)) (q (w 0x36c66d8814e9b7f 0x2942f5862b0235 0x17ae18984aa8237 0x18ae0c681950e85) (w 0x328e2e185bf1945 0xe76257839d0959 0x20aa6e0c4c910bd 0x241420b4dc38ae6))) (q (q (w 0x1e2c1908d1e9b8b 0x20dc2de885c9b8f 0x358c3c648379342 0x299608f8a649ac7) (w 0x372624e80b10201 0x36f26e5c18d0f15 0x7cc0ed4dcd8042 0x218c26488449b9f)) (q (w 0xc94121814a9ba3 0x2e14023808c9ba7 0x5dc50f40fd81fa 0x29062658a40943f) (w 0x70a6eac92b0bb5 0x16fc5ca4dd7846a 0x2e5469287f8972b 0x36866d086d69a4b)))) (q (q (q (w 0x2b5a520ca4102ee 0x1d0a56bc3a3021e 0x1d726ecc1770302 0x376e3a587591186) (w 0x1d126d0cda1157d 0x1e8a0c5cdd90316 0x1eda6ecc7ff00c2 0x216a461c7a31186)) (q (w 0x5dc5244ddd8b76 0x328e65187a09bbf 0x28026f0c1c50401 0x1d82500c2030ae2) (w 0x1dda6f1c1830326 0x29123bbc7670b86 0x18644494a458806 0x1d540e148939172))) (q (q (w 0x2e7411d8b328eab 0x1e2c26b882e9bcb 0x1df4245883c9bcf 0x37ae00d80e49bd3) (w 0x217a418cc931061 0x1d4a649c83d0b82 0x29da6f6c82300b6 0x370c4174def977a)) (q (w 0x20bc6e185e09be3 0x53c22f80b29be7 0x16945784df58292 0xf26fbc4bf0982) (w 0x14cc2414df987a6 0x203c08b88489bf7 0x7f41ca84809bfb 0x45c3a54dff804e)))))) (q (q (q (q (q (w 0x57c0ad80570ea6 0xd442078c069c03 0x381609384ba9c07 0x218a703c08b07c9) (w 0x368a704c80f0412 0x16ec4164da38372 0x26ac2b64e0b9052 0x383e1b484809c1b)) (q (w 0x217a708cddd10c1 0x88c2b74e138b76 0x385e1b488aa9c2b 0xfba70cc4791415) (w 0x24fc4ba82510a52 0x27ba70dc71b0e22 0x21f43c74e1d881a 0x7ec29b4e1f9492))) (q (q (w 0x23741274e2183aa 0x216c2e0883891bb 0x389620687429c47 0x253a713cc971071) (w 0x17043c6494f823e 0x122c4004e298f2a 0x122c3c648018ed2 0x4b40b4478d8ebe)) (q (w 0xf6c6ab4e2b80ca 0x1f426abc5830b02 0x3440b547d180ca 0x1cc4754e2d80ca) (w 0x4b44cd8d389c5f 0xe44013499b8866 0x5aa1c8c08d0126 0x38ce0b38e318062)))) (q (q (q (w 0x348c3ad4e3581a2 0x38de0958b0c9a47 0xe4a123c24707c5 0x98c14843938a2a) (w 0x30615380c08523 0x23c21f1c1991609 0xa7466348f184fa 0x1bee28686fa960b)) (q (w 0x3572071c50f01c5 0x5fc6a84cc782fe 0x2b5e0b98ad69aa3 0x1fb204cc1770131) (w 0x5e444947ed8362 0x8ae0d4822a9127 0x3f26aec5010b4d 0x58465240fd81f2))) (q (q (w 0x8ee11d81c282c3 0x1eac3a981790ee1 0x15c0b98bcc82f3 0x1edc3ae88490f36) (w 0x5c60b88a4882e7 0x336a5e6c24519b1 0x1644164e3980ea 0x2bde1a98af69c77)) (q (w 0x227e2a18541113d 0xbc271ec40d1b21 0x2b445524e3f8406 0x2a9644c891f05de) (w 0x12e2568c1b91919 0xc542274c8d8866 0x390608f8166889f 0x390e31b893511a1))))) (q (q (q (q (w 0x1eca722c12505f9 0x248464048d391a6 0x391e08884cb082e 0x390e0308e431805) (w 0x392615f825505fd 0x3592725c2110385 0x1f82726c3fd0fc2 0x3272706c3bb1c1a)) (q (w 0x19c0d64e4f83a2 0x244021819e835b 0x64c3b44095812a 0xfdc12089aa9ca3) (w 0xeec03a825d0ada 0x240c65a4e538442 0x2bbe0218aee9cab 0x295a17ec30705f9))) (q (q (w 0x1a466d406b80d6 0x395e0938ab294af 0x304272cc41107e9 0x304618283010406) (w 0x396e09581250efd 0x1d7a451c8a30659 0x2b2a72ec11f0196 0x110e25784ad0886)) (q (w 0x522392c2210e49 0x60c3bf4e5f833a 0x60c3d34e61831a 0x39960c187b09cc7) (w 0x2452733c021011d 0x54248ac5210a46 0xc2444f4e698532 0x268c196858d0616)))) (q (q (q (w 0x247c59489e8913f 0x105c5aa86dd016e 0x227c31b4e6b8806 0x54244fc8730d06) (w 0x65c66a4e6d88c2 0xd1c2288cc89cdf 0x21fa738c9e90872 0x34340e3487f8076)) (q (w 0xec60941c78442 0xe2c1b64d0d8606 0x39d618682f09ce7 0x39de01c8031116d) (w 0x39e60ca81930e81 0x5aa73dc1931cb9 0x4947304e7d80da 0x3a0639384de9cff))) (q (q (w 0xbba741c1830f5d 0x1a2c33b832b114e 0xedc5ed8a18914f 0x82447181889d0b) (w 0x9840fb8e4a8313 0x144c66148e384be 0x3a1e0968b0c9987 0x542744c21d0609)) (q (w 0x4c46094e8b8166 0x191e09686469827 0x3a361d98131097d 0x1f82576c3b915d9) (w 0x2f9c4014e8f80e6 0x1e2c22787fe9d23 0xdc25d444f8f4e 0x3a562b887209d27))))))) (q (q (q (q (q (q (w 0x20ca74bc3b91825 0x155412640c18182 0x20ce1dd89308aab 0x1aa58fc573163d) (w 0x4b45a4406b819a 0x2fe65fc88669693 0x2efa74cc5730abd 0xe1423e4e9b843a)) (q (w 0x21845f3880c9d3b 0x3a86167868c9d3f 0xbba751c31d0bcd 0x91c2b64ea58212) (w 0x41414f80b4848f 0x262400b4ea781fe 0x21247048ad89d53 0x2b66431875d105e))) (q (q (w 0x1fec3fb89b30f09 0x20bc64088489367 0xf4c1df4eab90c6 0x36966d287e69d5b) (w 0x12b4757c9e71089 0x3ac64a389791d56 0x45c2564eb38d0a 0x3ade02c875c9d6b)) (q (w 0x1b4643e86d11d69 0x3322629cc5313dd 0x170c4214eb981a2 0x8241574ebb8fde) (w 0x3afe0b784f09d7b 0x216a760c19509e1 0x1db2761c7f70b86 0x147c167874f00d6)))) (q (q (q (w 0x5c44289030656 0x37cc27d873d0e76 0x20ac41187eb061e 0x1d3a762c8251022) (w 0x221457e4ec7832a 0xc3c6f9873d1d93 0x24ae49589e69d97 0x1eca766c1830f55)) (q (w 0x24644d34ecf8306 0x3b4e0bd875e9da3 0x5bc720c0cd1c81 0x3b5e0c987769dab) (w 0x240c27783e31d8d 0x20bc1878df30e76 0x3b6e1878eae9db3 0x100c589cb130e75))) (q (q (w 0x398c7654edd9db6 0x3b243744edf905e 0x100c58989e69d93 0x24842764b13861e) (w 0xc445898ece9dc3 0x35de6bb82509627 0x6540668a650e95 0x2f443b4ee39ca2)) (q (w 0x170c3f748779a8a 0x19ce49b86729a8b 0x24de1a2834709bd 0x12aa772c1971c81) (w 0x8244ec8561158e 0x26c448f88990746 0x5bc7208e78958f 0x47c66a4e4187c6))))) (q (q (q (q (w 0x330456c4ee7832e 0x3b043ae4ad985ce 0xf7c7404cc19982 0x19ca367c6cf0a02) (w 0x19ce34186851132 0x3ad2740c061002d 0x37ca491c1171246 0xd4c6334ec1861e)) (q (w 0x106c399847d12ea 0x3ba62018ae113ce 0x5a2775c6df082d 0x2b1c3994eed8066) (w 0x123c3b64ac793ce 0x10fc1d08b150d76 0x12b425780a70836 0x20942c7846505de))) (q (q (w 0x5bc47d876c814f 0x10fe4d38b1d0743 0x1c5c76282cf0741 0x2214232843f1936) (w 0x179a1d0cec10e7a 0xe8400b84fb09d6 0x17e448f80a70212 0x3b0476c873d0e66)) (q (w 0x29e41288111056 0x2f721d0c92b1901 0x11fc51c80d109ee 0x2b84399841b1362) (w 0x10fe17383a313ce 0x2e6c0c98ed50ef1 0x29e053843f0806 0x19cc57e443f861e)))) (q (q (q (w 0x1ecc08b8183095f 0x55c1a98a9c89d7 0x26c44d18c670ab6 0x100c399873912ea) (w 0x19ce1d189e70ae6 0x3b7c275cee909d5 0x138c367830f087e 0x3754640443f8986)) (q (w 0x5bc5cd46bb8ae6 0x3bb40848b8a91f7 0x15b4101840311f6 0xf7c20d84c3014e) (w 0x2a8422984df07a6 0x138c49b8eb91846 0x12ba053c30f087e 0x1e9c731830f022e))) (q (q (w 0xb7c67244af8986 0x23ec6f18b9a91f7 0x16944918ca30806 0xf4c2b685690406) (w 0x106c22984df07be 0x10fc26184eb1542 0xc3c05384af126e 0x10fe49288c0814f)) (q (w 0x179c42244af8c66 0x208c26186cf0806 0x3322275c0a7061e 0x2e647668bf1019a) (w 0x100c49b84eb0986 0x2ad2053c0a71046 0x1fea275c183155e 0x221464d832f059e)))))) (q (q (q (q (q (w 0x1df456c86e9002e 0x5bc0cb81991d7e 0xe8c27587b7023e 0x2124417840310c6) (w 0x594066877c9183 0x330420b80650326 0x47c460850b0dba 0x218c1d184eb0f6e)) (q (w 0x130c27186cf0806 0x23060538849105e 0x248e42f8eb91871 0x106c4918ab10f6d) (w 0x130c49b8aa10806 0x2304053882f1092 0x23060ba8ed2814f 0x1db476081931681))) (q (q (w 0x100c0c98b9a9247 0x24ae1878ac70ef2 0x1ba444282cf1639 0x19cc3bc840309da) (w 0x5c2ea8d170e2e 0x2c4c76e830f1256 0x130c367849b1246 0x3b5a491c0a7090a)) (q (w 0x28340b78e791c5a 0x126c24284c3061e 0x15b2491c0a71246 0x4fc0b5492b8442) (w 0xc4209fc0d111ae 0x3312188c4c3090a 0x378c1884a9d816e 0xc46053849b1246)))) (q (q (q (w 0x1bda491c57313c5 0x100c41146098c12 0x2ac61018d3693c7 0x2ad2563c3a31471) (w 0x10aa529c18314a6 0x1afc16780e7088a 0x120c2f887fb016e 0x1441a9801111ae)) (q (w 0x1edc20d8a3710d6 0x42408b81190956 0x11944318eab0746 0x20bc40f87cd0b1e) (w 0x25d437486291092 0x64c27786dd123e 0x130c242849b0efa 0x144669858c8857))) (q (q (w 0x4fe495813f002e 0x4fc3db81171cd5 0x1d9427188490806 0x268c374893f126e) (w 0x1fec0c984ef0dc6 0x126c3be882f0b86 0x1b3c42f84850986 0x116426f83df0856)) (q (w 0x29e18880a710b2 0x4fe3d3817f0e9d 0x144c0dd851516e5 0x10ae18688a68623) (w 0x111641183cd0f15 0x5a2e7c5cf082d 0x100c3d346bf84e2 0x28de11080169257))))) (q (q (q (q (w 0x2a92352c91f0d49 0x6143bf4aa58222 0x20ba460c8c10ec2 0x24641964ab59abe) (w 0x2c4e6e185da95b3 0x392a58ec0710079 0x15408d4b418502 0x247c1f684ab1902)) (q (w 0x101427886dd12ea 0x4844ae40558746 0x1e7402a87448237 0xc0202ac7b30f4a) (w 0x1e8a5a0c3031682 0xd625c5c1831dc6 0x2e6675c828301a2 0xd6261cc183186d))) (q (q (w 0x4844db43599972 0x1b4c4ed8ac6998b 0x26c438889ee9993 0x195c1054cd38806) (w 0x28e42af84fd0de2 0x19cc2b9831b19a6 0x1ffc405880f0746 0x34d2105c24b0a36)) (q (w 0x37ca08dc11b0286 0x398c69a830715b2 0x130c2c7820b0236 0x16bc47185d68caf) (w 0x251c0af8d1d00a2 0x105c37486df1172 0x173c1d188630f66 0x7c08345cf8a26)))) (q (q (q (w 0x32bc6f188e385c6 0xc8c0a18ce90b9e 0x14cc2968307028a 0x11fc23e80b71a6a) (w 0x46e08d84c306aa 0x34d42e7c1411d11 0x46c32b4ce58b4a 0x130c2c7820b19ca)) (q (w 0x195e3a384ee8237 0x1db40c98d17859e 0x48458e4d378fd6 0x1446b28b82963b) (w 0x34c6f1803d04ca 0x2c740a081c31796 0x34dc69a832305ea 0x2dbc2e583e10b56))) (q (q (w 0x144c08d84850936 0x163c1058ce506aa 0x17345b1411b8986 0x339408d8d5503ae) (w 0x46e261858f0416 0x20bc4158dc30ab9 0x33960e98d66963b 0xc8c6aac59b0385)) (q (w 0x2f2426f834d1a6a 0x130c105811b0e4e 0x138c75680a70b1e 0x203c6698ac68237) (w 0x30b2105c7ff1016 0xb8c383876d110a 0x168410185d7163a 0x13dc09289630606)))))))) (q (q (q (q (q (q (q (w 0x85c5ab4c2d99d2 0xd543f58c2d1abf 0x30b6566847d0a5a 0xb8c6fa816f1b2d) (w 0xb42d085d70592 0xd54674812512c6 0x14b46168b57042e 0x138c27b820b08fa)) (q (w 0x1de25abc4c3014e 0x26c467187f71576 0x13bc37486dd110a 0xc0c6fa820302de) (w 0x30b624284f7024a 0x36226b3c40307dd 0x30b469b4dd59532 0x12141aa84c3159a))) (q (q (w 0x144c5b783e10936 0x138c27b820b16ae 0x4941804b57814e 0x1a144a38292985b) (w 0x34dc7318abb091e 0x20bc6e187eb0eda 0x30b2725c8251022 0x13dc1058b570b4a)) (q (w 0x398a5abc0a709c6 0x22146b2832d07c6 0x20ac6f9873d0bce 0x22141944c2d905e) (w 0xd4c1648d670d72 0x16942d0847d0bae 0x5a40288033060a 0x7e461089c49acf)))) (q (q (q (w 0xc141ec82030066 0x31c422985a509be 0x378c00b80a70416 0x30846084e6b89ee) (w 0x41c2d0801f195e 0x359c73582e30bae 0x82c616854b002e 0x359e26184f7014e)) (q (w 0xa0c68c81d5057d 0x13dc1058d671cd7 0xaac1944d67814e 0x24fc4ba82511a5e) (w 0x13b437486dd110a 0x5a402883e31aca 0x34be6f18a0c8653 0x121424d83070652))) (q (q (w 0x51c0a083071ace 0x39ac00b8143028a 0x2d5c191832119d2 0x29c27184f70416) (w 0x142a0a3c11b0986 0x36243888e510936 0xe8c201857313de 0x82e3ff880b101e)) (q (w 0x5bc6b289071575 0x331463681990eda 0x1ccc2d78b128653 0x354c4d8854b0bae) (w 0x80c10b8b1d0386 0x279a285c82f0606 0x7843984b1395b2 0x13f410b86f10386))))) (q (q (q (q (w 0x163c09283030a16 0x20bc3e088250a36 0xca47258e631626 0x20bc5e4858f0fd6) (w 0x30b2194cacd1056 0xca62618329060e 0xcbc12682c91bc1 0x3afc3748885127e)) (q (w 0x85c0e1854b1aca 0x5bc13480230406 0x331463681990606 0x175a285c0170242) (w 0x152c63885a31b7e 0x32bc6a680548de3 0x7cc23f8a1d016e 0x14dc2d181c503de))) (q (q (w 0x152c37882e30bae 0xc0c01982170386 0x4d426181250602 0x2f242858bc9069a) (w 0xf04261820b0652 0x82c5668017069a 0x39e448440558986 0xc0666283e31aca)) (q (w 0x7e43ac8ee90eb9 0x142e10180331b02 0xf437888e300f1 0x32bc28545a3860a) (w 0x168c01981f90a17 0xc0400b8bc90386 0x70a180c323060e 0xc8c5e483010dd6)))) (q (q (q (w 0x1540a081450286 0xf641e0834d0652 0x156261820b07c2 0xa3c11882ab0c91) (w 0x365c6c4832d0a1a 0x24fc12681a71b1a 0x78427786e9110a 0x80c10b816f0386)) (q (w 0x146c09283031bea 0x121400b8d371792 0xd34261849b159a 0x177c660414587c2) (w 0x196c33089471206 0x16bc29c81c504a2 0xf8c0e185a70a96 0x59c02884791972))) (q (q (w 0x34bc00b8bc902d2 0x289a180c49b090a 0xc02194c28306b2 0xc1c0a083230286) (w 0xd341058055028a 0x46c0a3872709be 0x138c05384c3126e 0x240c20b40559d5a)) (q (w 0x3b346628bf08237 0x200c42285731b12 0x130c02a88231092 0x82a02ac4e3014e) (w 0x148473241418986 0x1b74633858709e2 0x15cc20189a30d6a 0xe8c25586d3123e)))))) (q (q (q (q (q (w 0x51e2b98d88828b 0x331461d8ec31dae 0x13bc58f86de8417 0x169c55085af090a) (w 0x30ec76181450836 0x308c281820b1872 0x29c27181410986 0x2b320a2c055126e)) (q (w 0x30b2105c2830b9e 0x50c04b83050a16 0x373c0db8125060e 0x2d8c673846d159a) (w 0x5c14184c31a82 0x2e6419485030416 0x29c2718141028a 0x137c1f083d9126e))) (q (q (w 0x50602a85030e4e 0x36246a28b991d99 0x200c41184c3126e 0x21242b98843014e) (w 0x1542818141108a 0x114c22c8aa080ab 0xd341a784de8283 0x1b3c0538da4828b)) (q (w 0xf4c1ef8b8900aa 0x154367814109be 0x3764127420b926e 0x80c75c8a370603) (w 0x9342918a8e8653 0xca42428221002e 0x105c20186e9127e 0x130c3ff88091716)))) (q (q (q (w 0x80c10584e3014e 0x137c1e983df0ada 0x24dc02a86cf0282 0xf7c1e9856d0446) (w 0x1b3c49b814109be 0x1644cb405580aa 0x82e3138686814f 0x522194c7170f41)) (q (w 0x50421c434d824a 0x26f20a0c0551542 0x2fa416382c904de 0x3043d0435983ae) (w 0xc5440440c19a4e 0x21f469543e18f2a 0x1640af445982b6 0x14e611886fa8a17))) (q (q (w 0x57a2d1c58d0b16 0xeac49845cf80ae 0x1bc603489f08d9f 0x2fbc5e18c3318f9) (w 0x1440c982cf0a0e 0x385c454877b075a 0x2154249849b16de 0xa9c69285b306d2)) (q (w 0xc1c5a6880c9153 0x221445c832d10fa 0x120405b858d0e36 0x29fc29f8bef0072) (w 0x197c1fe88470a0e 0x16cc1b488a90776 0x1e62471c2a71a4a 0x238c0b781750296))))) (q (q (q (q (w 0x2154456802f0072 0xda4593845715ba 0xa9c69288a91512 0x5bc75048e38b66) (w 0x1ed4066895d0ef6 0x120432f83fd11c6 0x14fc1b48bef0072 0x22a41dd850714fe)) (q (w 0xee42d982a71a4a 0x10e40698a4c9153 0x2c9a471c4930936 0x1cc03488e3135a) (w 0x22a44f8893106d2 0x16cc56e82a71a4a 0x2a3c569825091c7 0x237c3da80770fc6))) (q (q (w 0x232c374893f1172 0x1dec207875b0322 0x2154242849b16de 0x14449883fd06d2) (w 0xa9c69288a913e2 0x71447448df8b66 0x3a1451681811213 0x1f8c5fd8c7d0a0e)) (q (w 0x1cc01888e30eb6 0x120405b86f11776 0x24c44f8805111be 0x16cc42a83691152) (w 0x3652454c2a71a4a 0x42c38f48df80c2 0xb2c0ad815f0bda 0xab44de471f855a)))) (q (q (q (w 0x1ca452482b18562 0x20343cc8993021a 0x26b657b83ee91c7 0x6743ad8059014e) (w 0x240c27884d70f32 0x126c341868b12ea 0x100c432816f0b66 0x5bc19788a9105a)) (q (w 0x135c48b871e937b 0x18f4005471f859a 0xc6c30a86b50dba 0x142c477863710e6) (w 0xc74595400b80b2 0x1d6c0ce8a1d8f32 0xab416582cd0016 0x36c3e58853137a))) (q (q (w 0x20b4201886502de 0x65c50e42cb9152 0x219420182cb0f6a 0xb2e454882d02de) (w 0x203418e8cc50f31 0x2da24decafd065a 0x15e426784c906fa 0x16342c584f109e6)) (q (w 0x25d44d1890313de 0x26f434186890d16 0x12041a9881d10a6 0x100c2d9849b019a) (w 0x27f24dec8a9105a 0x13243cc8847085a 0x1d1c27884c309ae 0x100c1b388550592))))))) (q (q (q (q (q (q (w 0x20b41538d250b66 0x98c64e49fd9152 0x7fc5e381c3004a 0x33b44fe81050bae) (w 0x12041b382cb10aa 0x126c23f88df002e 0x26f463e8d250b66 0x27f6454882d054e)) (q (w 0x2bc150896311c5 0x27f417081010532 0x31f416585b30936 0xcaa471c2a7137a) (w 0x27f6454882d1b8a 0xc3c3cc8e451019 0x1b6a50ec307063a 0x13243cc88470092))) (q (q (w 0xd3236dc4c309ae 0xc3c3cc880d0092 0x1b6c4fe8307063a 0xb8417180f10386) (w 0x238c16588550592 0x1e6469a880c81e3 0xd36183831d061e 0x2a36dc3211699)) (q (w 0x10c4fe875b059a 0x214c0a681490986 0x2dc16580db0f96 0x31f446f8017069a) (w 0x238c454882d137a 0x10c0a5400b854e 0x15240128b6715a7 0x211c00582a30bae)))) (q (q (q (w 0x215436d880d0276 0x5c20188e3016e 0x26f463e8d2511be 0x6e4454882d054e) (w 0xb2c65880af0516 0x2e2d9849b01e2 0x49c5aa84c9108d 0x26f463e800b0212)) (q (w 0xa9c20188e3016e 0x2b0a005c8a9105a 0x105c38f86e30af6 0x207442984d713fa) (w 0x22a441684030f96 0x1c7e48e841681e3 0x31f446f8017069a 0xa9c454882d137a))) (q (q (w 0x98c13281c293fb 0x52c077808d1587 0x23ba57bc04300ce 0x2bdc3ad8b1f80b2) (w 0x130c2648847024e 0x3c43cc800b13fa 0x2dc46f8017069a 0x22a4416885511c6)) (q (w 0xa9c4de8c7d0596 0x334719400b90ca 0xb2e16585b301e3 0x2c165818318f9) (w 0x123c34d400b854e 0xb3c61942cb891a 0x20345b082ca869b 0x15c41e3886112e2))))) (q (q (q (q (w 0x2074429858b13de 0x13cc38d839b0f96 0x2214439890302b6 0x2f419786830d16) (w 0x237c00b82cf0806 0x21946f1834d00be 0x22a4416800b0ef6 0x221a2d9c2a718fa)) (q (w 0x134c58d48e3859e 0x13cc20b848d091e 0x16cc47186b90dd2 0x214c4328de30806) (w 0x20b42e285c3103a 0x16ce005877b1152 0x48c588839b097d 0x190c3cc88470d3e))) (q (q (w 0x130c26b84d30992 0x13cc20b848d091e 0x170c40e88530dd2 0x16cc005877b0b8a) (w 0x16ce454882d0806 0x22140058abb0ef5 0x298a2d9c5b31153 0x13243cc88470332)) (q (w 0x16cc43248e389ae 0x16cc45486b88b67 0x22a64b484f28b67 0x2c3bd81930b65) (w 0x78c14789488017 0x944196832f0462 0x268c49a86830b12 0x1dea2d9c63710e6)))) (q (q (q (w 0xb2416f868d031e 0x198a4b4c00b0ff2 0x2fa40e287e31a46 0x2c3fc8969058a) (w 0x9424b4ccef0eb6 0x7140eb87e31a46 0xfba4dec00b0ff2 0x20b469189fd9a86)) (q (w 0x268c612853f137a 0x1a0c344888f12ea 0x298e3ad8cef105a 0x53a57bc1c51145) (w 0x1a41fc4b1b824a 0x2d5e4d6815e9657 0x5a5c4c87312ea 0x8842834b8b993a))) (q (q (w 0x1844bd882c9733 0x1324432497b80a2 0x14e25e3cb551787 0x162c2c6828f03d6) (w 0x22144d1832f065a 0x2f0c27886e90dc6 0x14e620681810f96 0x13c41e781ed15f1)) (q (w 0x1b742c5858d00fe 0x18dc43989a30c2a 0x2be6206818102be 0x28b420c83b917d5) (w 0x20dc2be89af086e 0x75c4c480371c76 0x2be40288057002e 0x214c3ad8539108e)))))) (q (q (q (q (q (w 0x20dc00587f9103a 0x26245cc8c548a73 0x20b4030801703ae 0x2be641b800b0ff2) (w 0x1e6473084d716a9 0x2fdc084812710ca 0x15f41fe87b510aa 0xc8c6224b998772)) (q (w 0x41c0a4801f0642 0x1e640ce80430162 0x2d541a88109021e 0x21541fe840f0822) (w 0x15cc18385fa97d7 0x21fc1cd88610606 0x2fac1fb87e114a2 0x21940c18a95101a))) (q (q (w 0x119c5cc88471786 0x14e400587f905be 0x122464c848708d6 0x12143da84650b82) (w 0x203457e88648fc3 0xafc131826519d6 0x1fe416f81d704e2 0x168a5f8c8550016)) (q (w 0x79c655828f0812 0x1f8c47485b3065e 0x268c341832d17e2 0x214c0af863710e6) (w 0x16ce00581830f96 0x16cc02887e115f1 0x12242e087b50a72 0x20dc23584870916)))) (q (q (q (w 0x162a29ccc9908ca 0x1b7438884f1079e 0x27406445b38812 0x57c128815d0026) (w 0x175c081854e8fc3 0xd8c1a8845508ae 0x15c030875b105a 0x16cc439888f0fc2)) (q (w 0x171c1a1851b0782 0x120436486cd0c3e 0xb7c067849108fe 0x2074429885501b6) (w 0x60c29c883b090a 0x40e3da800b0ff2 0x70c0e282dd0589 0xd0e1018217049a))) (q (q (w 0xb144468ced0bad 0x8f40cf808c8923 0x187e1818d010486 0x211c3cc84cb0959) (w 0x187c0848131024a 0x124416e81fd0386 0x92c450827d0686 0x2c3fc80570eb6)) (q (w 0x144475891f111e 0xd8c23f841b10aa 0x1ed4030882d0902 0x21544758bff03fb) (w 0x18441680510496 0x1b2600587f90f6a 0x148c366ca1510c9 0x102401e8203049a))))) (q (q (q (q (w 0x256435380430772 0x15645b08799108e 0x2074429817110fa 0x1d6c02e80510f96) (w 0x424030882d00ae 0x2c0c180b702b6 0x2174293855c82e3 0x93443086f10aea)) (q (w 0x1f8610182230076 0x2be619683070605 0x21925f8c71b110a 0x1f845f8858b0af2) (w 0x11ec72c47e18812 0x211c1dc86d51566 0x179467b81150f32 0x20343f089590d36))) (q (q (w 0x2dc0ad810902e2 0x21cc44789b10d92 0x1f2c40e885310aa 0x174028877b0306) (w 0x18441680570eb6 0x21920b8c83b0f6a 0xcb434d82d30e62 0x214c34185b3065e)) (q (w 0x2692364c7cb103a 0x25643448d4b0812 0x37c2f2832f0dea 0x57c12880b90176) (w 0x1b24439888f02e2 0x207442981030ef6 0x60c29c84850f96 0x1841f741038f6a)))) (q (q (q (w 0xffc26384f08fc3 0x2fc6206807e934b 0xb0423f829b19d9 0x16cc65e858a985b) (w 0x21cc16882d31346 0x57c4cb88ef0c6e 0x30b42eb4c338306 0x1fc07084f2985b)) (q (w 0x21cc05386150dba 0x1d6c677882d0c6e 0x144033807502be 0x2cdc2928b3c814f) (w 0x1ad436e84f1113e 0x18cc31b887313ca 0x29ca070c403091a 0x1c441f585218a42))) (q (q (w 0x157c38289b11222 0x2d8434d8575073e 0x3840af815b00be 0x386246848f0806) (w 0x21945ed813b108d 0x20b443f886f07fa 0x2074429885501c2 0xdc101885d0f96)) (q (w 0x2f6c42340e18076 0x21bc1fe8a71022e 0xec01b885510fe 0x2034110886101c2) (w 0x378c053825d043a 0x3443da80cf0ef6 0x1fe413880b7106e 0xc3c432439f8016))))))))) (q (q (q (q (q (q (q (q (w 0x199c13c82ed0a4b 0x17e40af805f000a 0x29c437481131172 0xe7c41684031122) (w 0x2184622828b01c2 0x8741108213101a 0x32740e8825d0406 0x378c05387cb103a)) (q (w 0x3443da80cf0ef6 0x2c3fc8271106e 0xf4420940e1816e 0x9e626189e68227) (w 0x1e6444c81510e66 0xdc187809905da 0x21944308203005a 0xa5c14c81c704ba))) (q (q (w 0x2074429880d0512 0xb0413785050f96 0x2c3fc827101c2 0x3a8c3cc42ed933a) (w 0x12fc4308d010986 0x21547388865181e 0x20dc282800b0ff2 0x1c9474f8864873f)) (q (w 0xe7c4068983108e 0xd43ad8cef105a 0xcc03380750062 0x9c442e850505da) (w 0x1fe407082c503a2 0x30f2176c1830016 0x27e44a5439f9302 0x4b464d466780ee)))) (q (q (q (w 0xbb43da86671ce2 0x1fe4138883701c2 0xff431740e18016 0x39c408f8a510f32) (w 0x235c406812d108e 0x2fa412b8837194a 0x95e00587f9058a 0x27dc136808b02d1)) (q (w 0xdc01d859b18aa 0x13fc1308507046a 0x34441b81d700e2 0x38400587f904ae) (w 0x2240458dae84af 0x354136898d1106 0x141c4f8829916a2 0x88401d8da30512))) (q (q (w 0x262415f8235043a 0x2c3fc885503ae 0xbb603a825701c2 0x11e427fc7db0bad) (w 0x2b4414483fb0536 0xafc130821d0076 0x21c136462f80ea 0x21e01e83f7047e)) (q (w 0xc1450e88c71019 0x21c1dc884710ca 0x1d412b87b50306 0x95400587f903a2) (w 0x130c35b408781c2 0x11ec5e38b55108e 0xe452883fb07fa 0x18bc15e80870212))))) (q (q (q (q (w 0x1fe403a82ed106e 0x95c3da81830016 0x33bc44b4087816e 0x2624028806702be) (w 0x75c62a85070442 0x1fe441d88370a72 0x8fe3da81830016 0x23b429f84030d99)) (q (w 0x874110880d0a0e 0x1ed40c180a71312 0x8fc067877b105a 0x1fe412b80b7010e) (w 0x2bf440640a78016 0xa6c38d8e49110a 0x218420189ef0537 0x71c5b888650b72))) (q (q (w 0x11ec64883470bae 0x2c3fc847906da 0x20b43da818301c2 0x95c05b8087047e) (w 0xa6a176c0a70a0a 0x115467689ef16e2 0x71c23e886510c2 0x38400587f90bae)) (q (w 0x2dc11f87b50306 0xbb4053850504ae 0xa6e043882d0806 0x180c176c09b1bd5) (w 0x8c42a081b50bde 0x163414782d300be 0xcbc0af850b0b16 0x22e431489a3065a)))) (q (q (q (w 0x224437486e3110a 0x16e6201818314e2 0x1e6436d86cd1019 0xcb40ad81390212) (w 0x98c44288b9188a 0x16346c6875b0e36 0x30cc29f81fb00b2 0x1214246848f0536)) (q (w 0x207442984030b72 0x1ed40c180e10f96 0x8fc067877b105a 0x1fe412b80b7010e) (w 0x21e053885d0016 0x10c4f381271b25 0x231c3cc8947108e 0x2bf418780990d0a))) (q (q (w 0x20340e3886510c2 0x9f414b829904da 0x1f2c40e8853037a 0x95c3da818301c2) (w 0x2fa428282c503a2 0x1fe404382c104de 0x121461640a78016 0x240c2c684f30a7e)) (q (w 0x8fe344868b1346 0x34d4432831d0f31 0xcb411e82c10512 0x98c3ad840d047e) (w 0xb140e880a7188a 0x1fe40438be9106e 0x1ed40c180e10016 0x4340ae408784ae)))))) (q (q (q (q (q (w 0x38605c85f0814f 0xb7416c82131889 0x8fe043800b0ff2 0x1d6c41682631755) (w 0x95e264851f082e 0x162c74f85711b09 0x211c148875b081a 0x1a2c4d1890304ae)) (q (w 0xb2440689a70d12 0x64c16e82d9188a 0x2c3fc82df0ef6 0xa2611f8865010e) (w 0x1d6a14bc1291a01 0x218441689c300de 0x279c20b83fd081a 0x1e6418e84d709e2))) (q (q (w 0x240c12b8847052e 0xcbc342868b128e 0x64c432823f0512 0xb7416f8c450ef6) (w 0x215404382c905b2 0x2b42043c00b0ff2 0x378c4cb423f83ee 0x2dc06880cf0f6a)) (q (w 0x57a12bc00b0ff2 0xa6602b828990f2 0x141a14dc08704d1 0x368c2dcce210446) (w 0x34441b826705ba 0x8d4043800b0ff2 0x8d404382668c5f 0x93c29485f68ccf)))) (q (q (q (w 0x20b40308d4d0806 0x14a63da80870fc6 0x2f1c6fa810f0f31 0xfdc42383fd0116) (w 0xb401d852917ee 0x215442e8837019e 0x80c05b800b0ff2 0xbd417d85b90f6a)) (q (w 0x6e40fb8c9f057e 0x2c3fc829b0cce 0x144144429b8c5e 0x1f8c31787b50536) (w 0xa6e10180b7010e 0x2dc04382890fc5 0x15042c645298406 0x240c36e871902e2))) (q (q (w 0x5c604387e30b82 0x5c4279848f0205 0x11e41a8843d02e3 0x21bc1fd83fd081e) (w 0x33c01d877b10fe 0x1fe442a885d106e 0x20b402b875b0016 0x1ed404387e300c2)) (q (w 0x17de01d89f08b73 0x45c5e18beb1019 0x2e641fe884714e2 0x35416f80fd10fe) (w 0x14e43da80b710aa 0x2c3fc85f71076 0x1843ad882d0b72 0x1ed4019852900ae))))) (q (q (q (q (w 0x3f614d80870fc6 0x78c16883190c91 0x1e64197832d049a 0x2c3e5885311fe) (w 0x211a18cc0870fc6 0x17a440684271d2e 0x1dbc324864b0616 0xcb412681e305a2)) (q (w 0xc643ad832f00a6 0x221449f86c108e6 0xd4c27986e90dba 0x214c43f83fb07fa) (w 0x1f8c00587cb103a 0xdc0198203010e 0x14e4d0883b0076 0x6643cc8b9110c9))) (q (q (w 0x88c68c8da30722 0x348c62a85070436 0x2dc04387e300a6 0x20dc01680330536) (w 0x20ec0658c990ef6 0x2c3fc80fd01a2 0xa6e454824e80a7 0x21c3f1882d0806)) (q (w 0x24fc12743198406 0x21fc1fe829a884f 0x20ec64c80530632 0x1fe407e80d10196) (w 0x80c04387e30016 0x1ba449f824c80a7 0x3f643f83fd09e6 0xa6e10180870fc6)))) (q (q (q (w 0x20b41268e550cc1 0x32c41d8c990536 0x80c04387e301a2 0x2c3fc8053038a) (w 0x20ec29c80fc8537 0x18441685b90bee 0x7143da88c500a2 0x2dc04387e300a6)) (q (w 0x1dea029c29b0406 0x60c0c987b50196 0x192207ec00b0ff2 0xa6e14782d30462) (w 0xcb2029c0fd00a5 0x221449f832f0536 0x15f41f18daa8537 0xff42018065105a))) (q (q (w 0x139427984ef0eb6 0x18c309864c8633 0x29bc555800f0ede 0x24fc14d824d049e) (w 0xa6e442832f05a6 0x14a61838c4d1325 0xcfc00c80410101 0x66530840d0df6)) (q (w 0x4d400c83e30eb5 0x8a40da860d0a52 0xcb414782d30536 0x221430c89a3065e) (w 0x214c18c86e90dc6 0x3f404387e30f96 0x32643bd89a100a6 0x1ed406580d11076))))))) (q (q (q (q (q (q (w 0x35ea00cc00b0ff2 0x294239429b948a 0x168c0da83750fae 0x2a3c2c581eb0462) (w 0x107c2394319851e 0x1a8c34c87d706be 0x369c423435f80ba 0x10241fc857d06a6)) (q (w 0x14402e83190816 0xcbc196815b02be 0x221445c86c11346 0x214c37486dd0dc6) (w 0xa6c41687cb103a 0x3f400c81550a72 0x107e04387e3016e 0x29622080a5137d))) (q (q (w 0x1106416835307f1 0x14a608a857d108d 0xbac2dcc1e30499 0x13e43f6831f036a) (w 0x17c43eb867b0dee 0x4e429480050bd2 0x268c197832d051e 0x1b1c3628885127e)) (q (w 0x174052844108e6 0x214c0ad815f00a2 0xa6c41687cb103a 0x13bc04387e3016e) (w 0x107c27984090816 0x3f400c81550a72 0x211c50f831e814b 0x1764434857d0412)))) (q (q (q (w 0x7ac0f18589049a 0x1be438587ed036a 0x214c028835f0cfa 0xa6c41687cb103a) (w 0x102420584ef016e 0x55429c841f09e6 0x268c31a86c30032 0xcbc1478637126a)) (q (w 0x2944398683065a 0xd7e07e80870fc6 0x36744348209063d 0x19ec3848589138e) (w 0x18fc37d81b50be6 0xa240f182290c82 0xcb4147835f11d2 0x21cc4d18683065e))) (q (q (w 0x102c20480a50c6e 0x214c20f84f309de 0x3f405b87cb103a 0x1f8c00c81550a72) (w 0xc640af40a5810e 0x1b044d1832f065a 0x1b7437188851172 0xff42798a710dd2)) (q (w 0x20ec4d08539014a 0x1f8c3e5881d10a6 0x55407e80b7010e 0x2eb45e340a58032) (w 0x27c41dc88470d2e 0x2dc3e5881d0a36 0x144005846501fa 0x64030882d00ba))))) (q (q (q (q (w 0x5c218cc0870fc6 0x10f418c885d16de 0xff4208840f06a2 0x1dec0aa80fd10aa) (w 0x2c3fc80a5019e 0x21c3f18061105a 0x123408141718032 0x40e04387e3091e)) (q (w 0x8a4175810b15cd 0x9344f7828f1a7e 0x24fc4d1832f065a 0x1b8c2918543110a) (w 0x13cc5388a8f0dd2 0x180c17687d68217 0xc0c40642eb80ba 0x42417581b50616))) (q (q (w 0x56c14782d3060e 0x22e4314832f065a 0x1f2c40e8853110a 0x3f405b80870fc6) (w 0x1dec081807b00a6 0x2c3fc80a5019e 0x1572029c01902aa 0x81c2bb82ed991e)) (q (w 0x214c4e388648633 0x26c4df435f903a 0x82c073441f889a 0xb446bc420b865e) (w 0x214c1af841f0416 0x17405b87cb103a 0x40c02986e909de 0x33c3bd80870fc6)))) (q (q (q (w 0x55400587f9014a 0x392105c0fd0032 0x1f5c34c801b0152 0xb4416981b50c06) (w 0x21cc3138683065e 0xc64105815b0c6a 0x102402987070e36 0x214c081810b0816)) (q (w 0x3f405b87cb103a 0x33c3bd807b02aa 0x5c447b886100ba 0x20b400587f9014a) (w 0x6404387e300c2 0x1f8c0b8897b10ba 0x14e0528019010e 0x21920b8c48d1391))) (q (q (w 0x21cc36e84ef099e 0x6405b805302be 0x8a4144420b81fa 0xb4416981b511de) (w 0x1f8c3e5885304ae 0x294067877b010e 0x2dc029800b0ff2 0x1a6212bc01901fa)) (q (w 0xf2410582570816 0x207442984f309de 0x14c0af88730dba 0x40c00c80fd016e) (w 0x1fe405280cf0ef6 0x14e00c81550016 0x139420681030455 0xa3c14c815510a6)))))) (q (q (q (q (q (w 0x354447481e3198e 0x21cc36e86370c2a 0x14c3ad805702be 0x3f405b80870fc6) (w 0x1c0f440198032 0x4c0f18be2800f 0x574128824f013a 0xa3c45c893f02be)) (q (w 0x19bc05c82d480a7 0x214c2f6863d0bca 0x29600587cb103a 0x1fe411487230499) (w 0x6404387e30016 0x3674262811c81fb 0x142f8862d0d36 0x27400985f0823b))) (q (q (w 0x223c6bd815d04a2 0x1ae20f4c06110e6 0x1f84197832d00a6 0x12045c483530d06) (w 0x643e5881d10a6 0x18429c883b090a 0x82e3da80870fc6 0x2c3fc80731949)) (q (w 0x2bf4434422b906e 0x1c2419f82578412 0x18fc37d8649101a 0xa3c0f582311a26) (w 0x24fc197832d0592 0x298453786e9110a 0x1f2c429885509ca 0x1f8c00c800b0ff2)))) (q (q (q (w 0x211a16ac51b010e 0x20344328e871772 0x14e464c82df1a26 0x6400587f910aa) (w 0xf26707883a86bf 0x6416a848506be 0x645fe435f881a 0xb7c71b800b0ff2)) (q (w 0x2c3fc85391932 0xfc040441f8032 0x168c10183810492 0xa3c0f583070c92) (w 0x18644d1832f065a 0x1b8c2b88885127e 0x13945308a6f0dd2 0xf22040c227081a))) (q (q (w 0x6f40408485083e 0x2c3e5885306be 0x1d6c28d87e30032 0x168a1afc08704d2) (w 0xdf40f5888f0e22 0x1f2c1628969137a 0x146c00c800b0ff2 0xcb4197828f0592)) (q (w 0x1d6c206835f14c6 0xb521afc0870fc6 0x1d6c134835f0102 0x1f8c00587cb10a6) (w 0x2192040c51b010e 0xb9c6b582d58ae6 0x203439180870fc6 0xcfc327870d04ae))))) (q (q (q (q (w 0x19242d185ed0be6 0xb2414781eb0462 0x268c197832d0b16 0x1ba43718885127e) (w 0x1f2c4298a8f09e6 0x1f8c00c800b0ff2 0xb544304257810e 0x7ac37d42d591ee)) (q (w 0x3f416a8589067f 0x2043e582c9051e 0x100c416840b07fa 0x211a16ac51b04ae) (w 0x944028857d1786 0x20b41fe81e706bf 0x13bc28d82570806 0x1f8c197868b1206))) (q (q (w 0xc5c43241e7810e 0x102c3e581e70df6 0x21921e4c51b04ae 0x112437a441f8bb2) (w 0x79c1e485470452 0x240c277841f0b12 0x2c16a832f0d16 0x95c20580870fc6)) (q (w 0x7141af41e78a36 0xcbc27782c9058a 0x1c6c38c88851206 0x21c3f1801903ce) (w 0x95c201882d07fa 0x79e00587f90a36 0x344c0f582270df5 0x107c164828f0b12)))) (q (q (q (w 0x1a0c38884ef065e 0x79c330888f1206 0x2c3fc87cb10aa 0x146c12b840b0032) (w 0x7ae2dc864883cf 0x79e0f385251019 0x21942648aed108d 0x20b40f38a0d0986)) (q (w 0x146c12b83fd0806 0x36241e38b1083cf 0x5c436484d512ea 0x1e643bd848f091a) (w 0x1a8471981990336 0x207442984650c8a 0x82c040851b0032 0x5c6005840303ce))) (q (q (w 0x32640cd8e3119a9 0x100c10581711076 0x20400c800b0ff2 0x296464c417183ce) (w 0x20b4707883b0a72 0x2040f3848502e2 0x9f45ff40818032 0x5c623f84911142)) (q (w 0x1dec081822b17fd 0x12041b1817105be 0x6400587f9090a 0x79e0408837010e) (w 0xd0c0ae81090c3d 0x8ac3da81fd00d2 0x31146ff885517fe 0x223c43982d905ba)))))))) (q (q (q (q (q (q (w 0x240c272875b0d06 0x5c4164832f0d16 0x20441b848106c6 0x1f8c00587f90032) (w 0x25aa0fec1e7010e 0x232c53080570a46 0xcbc029832c8417 0x18e40ad4053910a)) (q (w 0x17b405286610ab2 0x214c104830b049a 0x21c3f187cb103a 0x95e175815a8457) (w 0x13cc0da80a50816 0x18e448187110632 0x198444789e50c4e 0x2074429865b0cba))) (q (q (w 0x21740f3820b0f96 0x21c3f1805d0102 0x2b9a16ac2d305a2 0x56c277813909f2) (w 0x189431488730dd2 0x1a6c00d80a901ca 0x294301810b0816 0x3f469f85f3036a)) (q (w 0xb140e2822b05aa 0xcb416482d105a6 0x1f2c40e8853065e 0xf0400c800b0ff2) (w 0x1d6c174886100ba 0x21740f3877b0416 0x7f45b780870fc6 0x20441b805110aa)))) (q (q (q (w 0x6d405282568153 0x207442982d105a6 0x21740f3820b0f96 0x21c3f1805d0102) (w 0x6c05580ea81cb 0x17c40da85ff0d36 0x6e02e87d70bd2 0x2e4073809b02b5)) (q (w 0x14ac2aa85888137 0x1a7c2a181c906ba 0x39404d85e90036 0x240c18c84f30816) (w 0x1bcc4d886271346 0x1a243458873111e 0x218405486830d0e 0x82c02e875b05d2))) (q (q (w 0x1f8c3e5881d10a6 0xf9c42e85c1010e 0x2dbc1e0877b03ce 0x20441b885503fa) (w 0x4b4423401b80a2 0x1d6c0cc87990996 0x26e0f384ef09ca 0x235c0b5816117fd)) (q (w 0x1fe4028801b0f6a 0x20dc04380190016 0x24fc305401b8102 0x26c0b540a9910a) (w 0x20441b806d11ae 0x2a437484e50eb6 0x21c3f180190036 0x26e0f3800b0ff2))))) (q (q (q (q (w 0x107c055c5230b11 0x24d43418251065a 0x1f8c0ae863710e6 0x396040885d010e) (w 0x71447480bb0149 0xb2416882d3058a 0x1c1c18c877b065e 0x2dbc174886110ba)) (q (w 0x13943ad885503fa 0x26c3da8081106e 0x2a438d81e70dd2 0x1fe404387e30032) (w 0x472052c01b0016 0x57c46880bb0172 0x2943418873111e 0x214c174886101ca))) (q (q (w 0xf043bd87cb103a 0x20dc42a81fd16de 0x102c277871b0102 0x1ba4272875b09e6) (w 0x1f8c00c801b0152 0x79c00587f9010e 0x1d6c034809b0f6a 0x6c05486e909ca)) (q (w 0x1f8c00c800b0ff2 0x5c200dc1e7010e 0x126c16f848106c6 0x21c00587f90036) (w 0x6e04088370032 0x30b41c4888d1929 0x126c16f809b8902 0x123447180e2814b)))) (q (q (q (w 0x14469187b50aae 0x21ac3f08aab09e6 0x268c4818659049a 0x148c113888f12ea) (w 0x1a0c344868b0a82 0xcbc6cb868d188a 0x26c16482d905ba 0x1f8c40e848106a6)) (q (w 0x6c416840310ba 0x20441b80a50ef6 0x2c3fc80870032 0x14c37484f28137) (w 0x214c3da810300c2 0x100c3f187cb103a 0x2943bd801b105a 0x21c00c8081106e))) (q (q (w 0x264a052c00b0ff2 0x235c0b5819902c2 0x2a419680511a46 0x121427986e9110a) (w 0x20b420180a50136 0x1fe404088370036 0x6404387e30016 0x1e64532875a8017)) (q (w 0x6340ca87b50ef6 0x6400581830326 0x52c43681068017 0x6e0958ba48033) (w 0x36f2040c3db0ad9 0x47c0a5408780d2 0x22e40af409b8086 0x396167832a814b)))))) (q (q (w 0xcb2073c4031571 0xe1c50c40eb863a 0x14c38d40fd871a 0x42e09784be8207) (w 0xfba08ec4c90955 0x332455f41398d62 0x5c6183827882c3 0x14f20f3c30713cd)) (w 0x22c20c41fd83ae 0x417 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979736741134342),(3,2028404385679464301660220191555593),(4,1188999232510689289),(5,1982578),(11,1425454),(12,37887237359087562859652910133361606792),(13,129205167079583),(41,1072086299601811589398001868814),(42,1094496220117393614),(53,968370137823649937),(64,1058460825156141226),(67,7674777867757506666632),(74,62870636585526976587088008),(76,309515235402071392051897032733),(77,8117288055794293702801),(81,1753174),(82,1950076232918024206),(83,10551803340134145040398),(84,15975704609030806962190),(85,202317388111911),(86,788217906391629969),(96,963870386419859479),(112,123615100178952994213257222),(113,307042076882487431396084695084),(114,1441184869798641689),(115,396360202615783438),(116,1558361475654434842),(117,175930249314333),(120,118208238706841),(126,1058466323519627465),(129,913629974573282914210913968142),(133,990912328102273183),(137,114912791191752),(141,235851418820640),(142,1558314196654506058),(156,1661872248266997774),(157,37782289530698984778358806),(158,1445734097615052826),(159,927828394321231905),(160,69521389070625237620080840),(162,15369740506),(163,563008783468060704),(171,1657393389530579023),(176,37782879907591732116840477),(184,1711489367120257131),(185,86446239594516636052193327),(188,8043492068451037167649),(196,32340979549718394054066193),(197,86871888756769),(213,282280554095039643588122443794),(214,129204428857489),(218,14905419600110310195234),(227,15772434607),(230,255045873673483133110347685906),(231,10847144912192706764806),(243,1711471770639097948),(244,1022662088029662529962111139871),(245,50180425894265383714990095573509816354),(250,128104850071694),(252,62870562861605474578579596),(254,1040455772025577647),(258,6863017558368784269427),(261,941364485729689761),(262,1342130966160048171),(263,1342130966965354539),(285,1067478468093370536),(287,8929061901823307538601),(291,129206173646989),(308,11879694480),(309,833265998702682264),(312,127005875372207),(313,102816149790865),(314,11585073225236054728730),(317,11289920815357093109778),(323,8929070911221921120426),(324,1734183111707314012174),(326,4317051569788667977746),(328,11745468561),(329,63140865383266934065693321275441217602),(331,68916852234211894783967389),(332,1734183111707314012177),(333,3246982767184114343958),(343,562982392705703978),(344,2213875031461878513687),(347,133055538471123),(357,15052993573043099418649),(372,1058459725644046478),(374,13578434000696147501098),(382,842270998262923325),(384,91281500277219267027787818),(392,127008962429102),(393,2842945),(404,12214255646),(415,31738066224965565326655522),(416,3724379633863331451581623626217549261437100038),(420,1040457423172321486),(422,247715573772001294),(426,133604757168309),(428,571983612963129055019895357466),(429,31133049948876931300974606),(432,12027736550504451858438),(443,1860037229746470986),(449,9003105606939157643476),(456,53198934889711963091353740),(457,1094502817254269082),(459,128104380104841),(462,57491443542417847953778846112267059206),(463,157785220792334),(464,37782879880570134352855066),(466,896368328807712184897381187660),(467,1486246156383649867),(468,1486246157188956235),(486,1558295504352665629),(490,129207784546474),(496,8486340029207381065789),(497,10671595665),(522,14027440272),(523,193520221151264),(526,247615514129579597174357114886),(528,8966176069101918019757),(531,238047421874190),(533,129361814882668681235767322),(543,126039482375444899532595231),(545,57491484122094753617131021208209915930),(546,104580127104908851625443387),(551,777488611213829415970521333810),(556,86445058993852977741291542),(557,1094503917571219669),(561,73752592536779443454320793),(566,73450729886136926427529384),(588,1026940026482163865),(596,1058460275534569670),(599,86749393237969451354644511),(601,8154447287659701821638),(620,2515266406971510306941989988876316),(625,14832844956),(626,193519952330769),(628,14020088504801988935713),(629,3394610781114079862815),(634,4612167954170957660192),(636,15053106169082238533698),(637,37782879916585186134188064),(638,194621209362531),(639,73752961471657618573820072),(641,15705358563),(642,16242229475),(643,16242262243),(645,10551893412126692392977),(655,1585335794418319377),(656,1657384043413102663),(674,113811266068650),(675,1621353597059530792),(679,128108541313192),(681,252565762575990229080561827846),(684,117570471193471488694116358),(689,129208053096635),(690,8929215044004330725581),(691,1445724207648178236),(702,120410483581070),(703,1058458625931321514),(704,15906717900),(705,15906717868),(706,15906472108),(717,127008761045161),(726,1094498968896454834),(729,27649482784),(739,1751962934055714870),(743,10551749296938616537105),(753,21476352032),(755,563008783468068924),(756,1769950939722170374),(757,1445706064028385354),(758,14315123789751604543522),(759,1823994135250616326),(760,1842008533760098310),(761,15089887040847405711394),(762,3023169),(764,3547451),(765,37782916774058281973399612),(768,2203913),(770,3350793),(772,2957581),(775,3350797),(778,3481873),(779,3514641),(780,3547409),(781,1094503917571203273),(782,7708172341677700124820318760296474),(784,118477903405421912725274630),(789,10470162465),(792,129758144053323),(796,3514655),(797,1950141653927059470),(799,14647165183078376472610),(801,14499591248083033849922),(803,120960977592479),(804,50180425894264476946815888659252052002),(807,3186987),(808,3219755),(811,50583440916512),(812,252227420206399502),(815,13960339654),(817,468418344866070542),(818,2170465435547780508135207559380998),(821,1441280530733031480),(822,3383607),(824,3514715),(825,69820078250699005998260284),(828,3121467),(831,3350845),(832,102816284008621),(838,57179973812256),(839,3187015),(840,1026942225304133832),(841,1765473732937826358),(842,14647165200672710262850),(844,14942313105852063088706),(845,15052993570294320398402),(846,3219811),(850,190771442081824),(851,1837531326975754294),(852,3187019),(853,3219787),(858,3481935),(861,37783211989518006096617498),(862,1094478076094898330),(863,127005875372078),(864,3383639),(865,3449175),(869,247614909629780805311978291224),(871,8523382168583667310797),(872,27808651527885493341773846),(874,120410617757883),(876,120960977551517),(880,2974049),(882,1062978718636040394),(883,102266997989527),(885,127008761110697),(886,1441184320109936669),(888,1040449725315760273),(894,486447590608224298),(895,2973999),(897,1711502556964675676),(903,842272098311438490),(906,24763629600),(907,12215115830),(910,35365286459723612890349620),(911,50582836969504),(912,59378997100576),(914,129207784661167),(915,133605831188693),(916,10588701346726209126426),(917,24181431311140196295327758),(918,23879015370781403396653070),(919,1292583126337929242),(920,15089999657227509891106),(922,133605830877365),(923,1094503916765667511),(927,15839617250),(931,23689887776),(936,995409330659524750),(938,810742502202146832),(946,1026942225639629000),(955,126456052252696),(961,113813011087515),(966,963856092365529116),(975,1094503917570736158),(988,1945599024791339022),(1000,111611168940177),(1002,127008761307337),(1003,122406174417886809864421391),(1004,100067437764751),(1005,1049465170907709608),(1006,113812742340767),(1007,118211460325577),(1008,12322785372643577421855),(1010,1067478470241165512),(1014,1657522581810946093),(1024,963872585039945786),(1048,126458468679770),(1049,1058472920455184591),(1051,16242229462),(1075,1094495120471548102),(1077,183623744045126),(1078,125359158403281),(1079,113813011112078),(1080,1360112928807968785),(1081,3383583),(1082,2629919),(1083,2213857004418918203417),(1085,19260735520),(1086,10551947470165694996502),(1087,13960339627),(1088,103916332564659),(1089,932357836364963985),(1090,3547457),(1091,29058596896),(1092,19260702752),(1093,1094503917638443206),(1094,128108541313191),(1095,3383599),(1096,193519952723999),(1097,130869503854033742759862286),(1098,3394556719773790756886),(1100,3383611),(1101,126453501706321),(1102,86871082934302),(1104,1035928531555958934),(1105,270241818984366112),(1106,1058466873409683663),(1107,129361814882669232803545114),(1109,8412692695292820635790),(1110,1026942225236975816),(1111,1288112508703596570),(1112,1040449725382910150),(1113,1026937277300465809),(1114,584376615431939793531317059724),(1115,1035945575932575886),(1116,3547423),(1117,13614057431961165742088),(1118,1058448728514674830),(1119,1094477526137757846),(1120,86871888822305),(1121,56220880265136692590264334),(1122,14206428078128464511811598),(1123,55617339620464475131609119),(1124,126456320155706),(1126,10551947470165694996494),(1127,1288079525166702606),(1128,1360145915297783822),(1129,91282533294896197566447630),(1130,8043712770668483002454),(1131,968374535870169230),(1132,175930249535544),(1133,118211393167510),(1134,1734183111707314044942),(1135,355814610286411807),(1136,102266998014131),(1138,1445688469694595114),(1139,7490080713748104462364),(1140,1734165097308804530190),(1141,8523422700980246069390),(1142,1044962122311065775),(1143,270233571908829198),(1144,8966135536155247419546),(1145,4612172451171568713757),(1146,968361891486441614),(1147,129206576603281),(1148,1657518184167186464),(1149,118209782366361),(1150,932341340871843994),(1151,932332544577454225),(1152,14362787964),(1153,3514721),(1154,2892097),(1155,176477790928928),(1156,6161424207395743252494),(1157,117659959263260),(1158,270241818715881486),(1159,1589814654229069838),(1160,3514703),(1161,2951834876849175216142),(1162,3874280170226392096782),(1163,157786093256736),(1164,3121473),(1165,28723085344),(1166,23689920544),(1167,3383643),(1168,2892123),(1169,109412398843077560908603439),(1170,3416379),(1171,1292566082363932698),(1172,86322065391674),(1173,113260301525022),(1174,119861130215514),(1175,130873857835166102444040214),(1176,1040449725382910154),(1177,117658348314654),(1178,3481903),(1179,14832845001),(1180,3023135),(1181,126456253759655),(1182,117659959279646),(1183,3547439),(1184,8966176092743230144678),(1185,1040432131183337622),(1186,2892119),(1187,3416445),(1188,247605237042488134778759692312),(1189,932341340804694166),(1190,100617260572822),(1191,113810192195741),(1192,113812004143263),(1193,932341891634380959),(1194,6899902026671154905142),(1195,8670996659618042208458),(1196,14315123807345938333762),(1197,98967590600828),(1198,96218006151322),(1199,133606032556210),(1200,16309330098),(1201,12617998514),(1202,102816283836559),(1203,102816283885727),(1205,194066956730382),(1206,96217939001494),(1207,102816082550934),(1208,1062978718233223343),(1209,1094504467595583658),(1210,3383631),(1211,3394561240968422752270),(1212,3416411),(1214,968388282987126926),(1215,1044962120432017583),(1216,2744607),(1218,14832607381),(1219,3210093800228508655630),(1220,1040432130981970062),(1221,1040443126635159694),(1222,7896143326083057901743),(1223,10469482555),(1224,1035930179346415677),(1226,133605831139541),(1227,252219173399347214),(1228,116560246309013),(1229,1094495120403980438),(1231,113812004274351),(1233,3481969),(1234,1585317101915709472),(1235,1441220604195176480),(1236,129206173802669),(1237,15906513068),(1238,100953275899579284265820174),(1239,14295900304),(1240,3383659),(1241,579410950266148948882554740762),(1242,792727553399988360),(1243,968361341596418201),(1244,102816753819802),(1245,226503422312480),(1248,4612167936026263920666),(1250,270241818984316942),(1251,14942425704639981224002),(1253,121510196510876),(1254,15772434587),(1255,129207784259693),(1256,129206173704365),(1257,1058466322848465038),(1258,15772434575),(1259,1058448728581857422),(1260,11585037196439035723823),(1261,3481963),(1262,103915594293390),(1263,96218677321870),(1264,96218408771726),(1265,119860592590929),(1266,3416427),(1267,1711436585058926652),(1268,1035946125889749142),(1269,972895730905194646),(1270,1094495120404332698),(1271,202318528995408),(1272,1040449725315760270),(1273,8412710711340798935190),(1274,8412710711340798976150),(1277,99517681959056),(1278,100953866267494516076961806),(1279,129204361674894),(1280,1067447125300076558),(1281,64987400589598832329089183),(1282,87971601793169),(1283,1094477526070509718),(1284,1094477526070542490),(1285,119311374598343),(1286,50583440949280),(1287,113812742299790),(1288,3023201),(1289,1094495120471548054),(1290,563007133395148832),(1291,1094498968963555482),(1292,1058466322915647686),(1293,6715263390866586460175),(1296,23690281040),(1297,120410617782426),(1298,10551929440923711389721),(1299,1094498968359362743),(1300,124807925784691),(1301,27808651491856696322809878),(1302,127007620407462),(1303,14765744338),(1304,113813011087505),(1305,986391685037965471),(1306,73752592532275843088703636),(1307,15771983918),(1308,1630371791766306890),(1309,62871485144761566481203340),(1310,1585317652208025623),(1311,1026924631440031901),(1312,3948013102772724670478),(1313,134702725243050),(1315,3246987262537337356302),(1316,10551803340134145040406),(1317,515043509127709532471063355532),(1318,1040449725517127830),(1319,1558314196654440474),(1320,13960339611),(1321,3394610785512126373919),(1322,3394610785512663023642),(1323,1058472370632253585),(1325,986402131606118542),(1326,1099011914909311159),(1327,1058470170870636714),(1328,57180510486545),(1331,1589814654229102662),(1332,3246987288378746650656),(1333,113810125070481),(1334,8966104026902922125513),(1335,59379533742097),(1336,3246987262537337356310),(1338,130873009199294454394380330),(1339,133604757135541),(1340,7453250304037310570638),(1341,1094503914618151066),(1342,126455716888743),(1343,1044962122311327951),(1344,1558330689396105298),(1345,1585335794150318160),(1346,129206509420686),(1347,9039999095634050605222),(1348,1040450275608510671),(1349,4612172457768705810464),(1350,113813011087519),(1351,57180510879776),(1352,67797402372312751034125638329254379586),(1353,824246703410585742),(1354,3394610784961363705887),(1355,827009236169709322316370542671),(1356,1053929182612791326),(1357,932333094467485841),(1358,1035946125620305943),(1359,133605831123154),(1360,8486475169637500305608),(1361,129206509420689),(1362,1022612225890252600466699935773),(1363,24697970768),(1364,59379802570784),(1365,24696946767),(1366,8486331036855090659496),(1367,190771442090016),(1368,51684936361685031042932753),(1369,8412701696994047139994),(1370,113260167282749),(1371,1751958533056069675),(1372,3246987288378477903886),(1373,175925551693849),(1374,109962371203209),(1376,1914098568290648138),(1377,1026919682966675601),(1378,127008023118031),(1379,13356005718149586182223),(1380,134155989614649),(1381,32040223946947669793529928),(1382,133603280773303),(1383,24696913999),(1385,8117288054694580748433),(1386,24181431311140196295327761),(1387,3948013102772724670481),(1388,25568968736),(1389,1103511116020621519),(1390,1089990971021189321),(1391,309520072064724675183499501597),(1392,37782879880570134554337340),(1393,1445706064028385306),(1394,129207784571087),(1396,1288112508703596558),(1397,2213861508018545573910),(1399,8117414155484147163281),(1400,129207784677578),(1401,1094503917571113162),(1402,1058470171944542412),(1403,752134126274166816),(1404,1441254696505524256),(1405,963137300016940955029874106391),(1406,175930249535520),(1407,103916131229862),(1408,1657393389530579024),(1409,9003056061295472607383),(1410,103916131229846),(1411,12214255649),(1412,12765709898993713274909),(1413,544757697290793403921059741836),(1414,113810125045910),(1415,50033685127197),(1416,827042477460455760500823244872),(1417,563008783467905056),(1418,972895731106177177),(1419,113808983597131),(1420,2744641),(1421,8117414171977224265868),(1422,13356496664934795034666),(1423,2914855797218017984529),(1424,1711436585663029340),(1425,118761684885575),(1426,968387731620356250),(1427,8929206035155875692742),(1428,1558361475721682970),(1429,114363102445713),(1430,127008761372873),(1431,1094493471136981142),(1432,1040450275608436886),(1433,1094504467595583690),(1434,972895730301067417),(1436,827043686533867342118183862342),(1437,133605428519127),(1439,114363102478481),(1440,73450656103665879947215002),(1441,4612208486567603830816),(1442,100061799997494),(1443,1094495120404332701),(1444,129207382007967),(1445,129207382007995),(1446,103366643802266),(1447,29058629664),(1449,1089973926376104090),(1450,3394561215127013769238),(1451,6775032974612055878588697816588302),(1452,129205234262173),(1453,777500098112323837167787278395),(1454,562999987106439200),(1455,202318528970829),(1456,123615100291544634567647238),(1457,1094477526137757862),(1458,534854176828936409132123234440),(1459,1026942225773822109),(1460,454634856505781752285016908601761049657410),(1461,113261912137782),(1462,134704335896755),(1463,125358889951436),(1465,8560329705972183711912),(1466,1089973376687325334),(1467,193528609767456),(1468,233654610387024),(1469,563008783468068896),(1470,12323397936969086001226),(1471,14020966716625668972576),(1472,127008023060630),(1473,64987511112381206024683534),(1474,125358889861273),(1475,65288746528717261354746001),(1477,11812519982),(1478,106397794942985758702829582),(1479,15938378736838400802830),(1480,8389328925),(1481,819740902477504566),(1482,15436529779),(1483,1058448728716075162),(1485,562999986569568288),(1486,1094503917571096746),(1487,14020088505352482938909),(1488,13577857580626982076470),(1489,176480005742672),(1491,562982391833165850),(1492,563008782662598688),(1494,122407096840658888262115334),(1495,1441184319908610073),(1496,1058459725644292241),(1497,102816485294234),(1498,819754099772031030),(1499,1058449279075868826),(1500,562999986569568273),(1501,113813011087535),(1502,119861331804371),(1503,1035927981598785678),(1504,1044962122311000233),(1506,1589821252104241226),(1508,133605830910133),(1509,1040428282691272873),(1510,1067482319471222954),(1511,8523422699330979070151),(1512,21476384800),(1513,166037463359502),(1514,270248416054083610),(1515,103915862720668),(1516,103915862761628),(1517,8412701700842472407194),(1518,1094498968359354550),(1519,1094498968963571890),(1520,1094498968963571893),(1522,8966135553749580988598),(1523,563008782662590496),(1524,1040432681274695830),(1526,968388282986971311),(1527,1040455772025569454),(1528,1224996691971784712),(1529,15906611372),(1530,1040455773166624934),(1531,8412701699742960402574),(1532,601708682971479263127449272524),(1533,8523413693780991590574),(1535,8929260061856581927062),(1536,11031603344631304355874),(1537,86441553765684210439553055),(1538,125908511481958),(1539,114363102503054),(1540,1044962121573064870),(1541,9003047054645235482792),(1542,1067464173972308110),(1543,1058470169796755610),(1544,6899884008966593970190),(1545,1089991520709853371),(1546,120410080493661),(1547,133055739773139),(1548,8670956114023967588506),(1549,995409880751382670),(1550,128108541427911),(1551,128108541386920),(1552,927828394320977935),(1553,126457663111246),(1554,202317119479825),(1555,126458199785502),(1556,15772434541),(1557,15436791990),(1558,73148572348830995663216790),(1559,7600896314770914394139),(1560,1585335794216992797),(1562,126454440845342),(1563,126456052301854),(1565,15436529788),(1566,183623744045070),(1567,126457662333006),(1568,134154445988024),(1569,19949416053143706691321862),(1571,837768498281513018),(1572,986391134678106271),(1573,96768768688283),(1574,103366643761311),(1575,129207784399023),(1576,810742502202261534),(1577,4612167947573283864590),(1578,1040455773099507878),(1579,1094503917638443174),(1580,102816753819818),(1581,101716571013289),(1582,121510666354899),(1583,842269349196808334),(1584,14631010397),(1585,788221204926480526),(1586,1032515441575152628214060523546),(1587,12322906976431257542726),(1588,12322906976431257542670),(1589,986391685037899935),(1590,103366643679391),(1591,127008760971369),(1592,7969961829223346978968),(1593,129207382007965),(1594,8670960626968637456412),(1595,1053910488633172043),(1596,12416573609),(1597,100066162270238),(1599,126454441336862),(1600,12765628834750780792858),(1601,990912328639144093),(1602,13355929156955920621615),(1603,119857371389982),(1604,1094503917571219657),(1605,963883580156223566),(1606,1094495670428688586),(1609,15436791932),(1610,128105386918038),(1611,1053925882802675799),(1613,968374536943952026),(1614,11812593830),(1616,1058472916629209118),(1617,129204831371294),(1618,968376736504078478),(1619,102816149790879),(1620,115459191160925),(1621,31738066279019207557824551),(1622,109412682432649),(1623,10604380193),(1625,7600878300365559554063),(1626,193519952715808),(1627,50582904070173),(1628,119861331779735),(1629,134706416558269),(1631,8670996655768945770638),(1633,1925349),(1634,968376734893449369),(1635,270241818246037521),(1637,4612167954170353516576),(1638,1630371791766306858),(1639,1035945575932321934),(1640,11812593819),(1641,199569749925967),(1642,824246703410593945),(1643,1053967119656853683),(1644,129207784276138),(1645,1058472370632253582),(1646,8634098664021563957402),(1647,129206173646957),(1648,12765628834200420999194),(1649,13355924648408021327914),(1650,127006881996969),(1652,124806650757288),(1653,8412557571359201657000),(1654,134706416476340),(1656,113811198918825),(1657,1058449279075877039),(1658,1099011914909573335),(1660,4612167947022252638237),(1661,123615100178952994213257234),(1662,990912328102273181),(1663,129207314825403),(1664,68915671624569631903293594),(1665,842273747780321437),(1666,1094478076094898346),(1667,1103498469489172659),(1668,1360130521329647633),(1669,24698003560),(1670,8929210537654179291290),(1671,6973711533059362496566),(1672,1040432681274720431),(1673,69823878640316744065187990),(1674,1040418382992457758),(1675,414379547920957465),(1676,124806986391724),(1677,133605361377451),(1678,1711436585662898236),(1679,927840490828922958),(1680,981870484633411611),(1682,16242229430),(1684,711654509138894875),(1686,7896044219949998620695),(1688,27505239323725785829990414),(1689,1035926881885814886),(1690,103366643802269),(1692,8966144560948835467414),(1693,1094495120404390089),(1694,12322780866295170981919),(1696,1094498966815842487),(1699,1734165097308804530193),(1700,96768164479022),(1701,197919140020263),(1702,2914797253721464234006),(1703,539805937133561809179447034001),(1704,252227419736555537),(1706,8523422707025748287660),(1707,1067481765285863566),(1708,6936696433977169379421),(1709,32342123247850964247633937),(1710,1099011915513651410),(1711,103366643785885),(1712,842268248410013742),(1713,133055269535772),(1714,13825605713),(1716,1002758937318736161087940681743),(1717,91284894117785883076034598),(1718,1103503417291497651),(1719,100065759387672),(1720,1049464071731642537),(1721,788225053955334286),(1722,842269349196734606),(1723,11142878382632477253646),(1725,10551893420373096783894),(1726,824254950418817166),(1727,21542830184),(1729,19261128784),(1730,129758144454826),(1731,133056343293982),(1732,59379802562592),(1733,486445940535320608),(1734,57180779307040),(1735,12765709907790410670106),(1736,119856431865872),(1739,50582836936736),(1740,126456052187152),(1741,563000536325160989),(1743,193528878202912),(1744,309517351944682983435171766286),(1746,126456320933946),(1748,113261912186958),(1750,6863008500583537827867),(1752,584374197137547170308611612812),(1753,66196547657538609962229900),(1754,4612095893826194112543),(1755,2914842299064593416223),(1756,166029410197518),(1757,1094492919233421465),(1758,7674566196924947480712),(1760,126450683060315),(1761,1053955570891857998),(1763,62266653421680964301078556),(1764,7859141725703172726934),(1765,113260167282721),(1766,62871558931740610635374734),(1767,126455515504777),(1768,128657491050589),(1769,544750745893543643508466991252),(1770,70727990181583635196674078),(1771,1026919682966642856),(1772,7600896314764337471503),(1773,70729023284813556634222606),(1774,128658296430698),(1775,1288061931101593622),(1777,10604445729),(1778,1094503917571096749),(1779,113260167405646),(1780,117657945735257),(1782,8043708236831480209423),(1783,8966099523852983263413),(1784,128656685768782),(1785,14020579451587936239676),(1786,56826155070416369027842188),(1787,8966176086145354850458),(1788,8154384211972057055372),(1789,8523418197380820164758),(1790,981886981669904411),(1792,708167595791243854139286085654),(1793,8412670174545434517646),(1794,990912328639266973),(1795,584374197026853189020225249420),(1796,1053944575707963435),(1797,133056343687246),(1798,1058459723429658766),(1799,1040450275608486038),(1800,133056612319338),(1801,15436054643),(1802,129207784521915),(1803,69823878775441777262977166),(1804,119310837670039),(1805,13614161041145035350030),(1806,202318528995345),(1807,86446239585456102966550550),(1809,128658297241706),(1810,85771571306524),(1811,1053959970750283865),(1812,126458199769116),(1813,120407261962385),(1814,968374535937319057),(1815,8523422700980246143126),(1816,87971601801366),(1818,118209782218911),(1820,1058472370632253615),(1822,119856431865937),(1823,1414224295265525786),(1824,118208171581473),(1825,32342123337929554871451679),(1827,3948013102774603743261),(1830,129202281103441),(1831,100617126535337),(1832,102264782405665),(1833,15772278959),(1834,235851150385184),(1835,1026941125121343645),(1837,102814739316764),(1838,6752224488540732620824),(1839,56825306493165181198278796),(1840,10604478497),(1841,113260301500449),(1842,126454441230369),(1843,62871558931738411075223692),(1844,66497856869826268782346380),(1846,74054823978158554413744268),(1847,824246153520562329),(1848,8929260079450915717270),(1849,126457663250569),(1850,1414162721406165018),(1851,126458200187035),(1852,10201727009),(1853,6752224488540732661788),(1854,932333094467453073),(1855,102814941667361),(1856,95662813470735),(1857,15369224225),(1858,71032804604059206840533146),(1859,120410416078998),(1860,102816284008602),(1861,544757697290793402271590973580),(1862,120960977576123),(1863,129206576603295),(1864,65893319920801493308538912),(1865,990912328639266987),(1866,130297497092128),(1867,1089991520709894331),(1868,1630371791766110250),(1869,1035930730847658126),(1870,972895731106586825),(1874,1414215499172503602),(1875,65289816399338940839149704),(1876,1040432130646196270),(1879,114856586921469712085499964),(1880,1032512722968162813316231036954),(1881,794828235425369800535599185946),(1882,12765561280206010277919),(1883,648586521364127759),(1885,126458468417626),(1886,563008781253271599),(1889,128658296979562),(1891,113259361976353),(1892,194072191393824),(1893,70729761069014711246741536),(1894,119857371365409),(1895,128653464518689),(1896,1715940181464776736),(1899,126456052252705),(1901,114856586921469712085499963),(1904,190771442155600),(1906,118208171581593),(1907,100615985537177),(1909,228704593240096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b1a115cbd904b9 0x90c04b42578dc2 0x1d46674279847a 0xe6c3ed42d5844a) (w 0x21fc03a803c85d7 0x252a18cc3b914a2 0xec60943438212 0x8c411682f086bb)) (q (w 0x8961ae822486bf 0xd7608b872f1199 0x15f21c3c5bb1a65 0x16ec40443c980e6) (w 0x387c22c8802883f 0x110655289ba887b 0x35ca224c17b10ed 0x5ec512444d842a))) (q (q (w 0x1246237815a88b3 0x130226ac3a318a5 0x13242774525876e 0x14ae444815c8a53) (w 0x14e641c85c50fed 0x24fc19782ab0499 0x6f4133453d910a 0x4245a042678372)) (q (w 0xcb4156830702b6 0x155644288b9065e 0x9840fd805113f9 0x105a2bec1d31796) (w 0xeac5e745a38992 0x16e645983f707f2 0x2fc22f2c40d09e1 0x1b41fc45f78012)))) (q (q (q (w 0x182e2de80a28c07 0x24fc12881c51459 0x28a306c4f10dd2 0x122434d46138b8a) (w 0xec1fd461f890e 0x189e24584f28c4b 0x1f427986150dc5 0x984033826c8c53)) (q (w 0x18be10e862d993a 0x106231ac4331a49 0x16ec005438d871a 0x17d62fa8aaa8c7b) (w 0x19061dd82210add 0x15c2068d8302b9 0x192e1db89568c8b 0x244a2fac5f50659))) (q (q (w 0x7bc45e465d8406 0x3132333c21f04ba 0x5fc2e7466f8446 0x19ee61e882e8b9f) (w 0x19f625f89cb0981 0x1d5a343c17f163d 0x1a5e31e8e0b163e 0x361a34fcaa1106d)) (q (w 0xa0c5a683070d2e 0x32bc03a8031016e 0x161234bc07100ce 0x175c2b68d070696) (w 0x33942a585071c32 0xa0c0db86970b36 0x1d401a821d0572 0x327411e862e8d2f))))) (q (q (q (q (w 0xc434b82bd169a 0x1a5e61287448c5f 0x3472350c5bd0015 0x28a351c32d1232) (w 0x16f441046b18d42 0x1a5e34b87a68d6f 0x352040c3d10101 0x3402362cb6f170a)) (q (w 0x39b468346c9824a 0xc7458946cd9ada 0x34414186b08db7 0x1bce13080168dc3) (w 0x1e5237ac4550871 0x384442187b11482 0x11dc36a46fb8c7a 0x23ba384c1311a1a))) (q (q (w 0x20ba385c7a7156a 0x1bea386c78b01d6 0x1e9a37dc7b100c2 0x21ec6bd47239b1a) (w 0x1c8e64387228eb7 0x208c26488951c15 0x1dbe391875b105e 0x22e44a385df02e5)) (q (w 0x1c2c1f886b90d66 0x67c1cd82791842 0x141c06789a9004e 0x14ec29b835306d6) (w 0x31845eb81b70d3e 0xc1c15e80b70506 0x35ec4c08d3c82e7 0x1edc35187aa84f3)))) (q (q (q (w 0x20bc35188228ef7 0x141c31882788f6b 0x2a8423e86eb06a6 0x1dec3da86a10146) (w 0x5cc1918d010b0a 0x1b8405b830705ee 0x17242e585190b5e 0xd2c51783470826)) (q (w 0x35b413e8ced1a0e 0x39343f041738506 0x14dc1a98a3b0a0e 0x33c550847d033e) (w 0x18dc35086b50146 0x1dea318c0b702b6 0x1dee3bf87b7063a 0x1dec3188ab50f69))) (q (q (w 0x424018802b024a 0x18c40b983028c63 0xd2c2098d6d145e 0x9f46768d07068e) (w 0x1b842d785cb0b92 0x1a7a0b9c283057a 0x85c28381c30dd6 0x172c28c81730446)) (q (w 0x9f46768d07068e 0x49456941738506 0x18c60b78e61195e 0xaf410e862f04c1) (w 0x14fc2a5876e8c5f 0xd2c68086c50bae 0xc0c18380b7069e 0x1dbc2a58d00869f)))))) (q (q (q (q (q (w 0xc0c183853f0a2a 0x31443ad8d1e8d3f 0x52c04180850402 0x14ec41b80cf0166) (w 0xd3c34f85d71c32 0x1e400b80b7097e 0x20e1818323060e 0x2162eb84851419)) (q (w 0xc0c18380b70d3e 0x14546b88d00869f 0x304c26d84770bae 0x130c1a784dd0daa) (w 0xc401a80170106 0x67c52540838052 0x304c1a283d9019e 0x37ca1a7c4e30cfa))) (q (q (w 0x21cc4a386dd082e 0x1dbe391815f0c66 0x31843b7853f0109 0x6dc4d4834f097e) (w 0x5cc0418bd917ae 0xae405b827d0506 0xd40288017057a 0x1b8431780790052)) (q (w 0x20e0188303060e 0x2c40798d070bad 0x124c2eb40858572 0x21406a80b308c2) (w 0x21637082b904fa 0x104c1a58b27106d 0x7ec1b68097069f 0x34042a6854b03fe)))) (q (q (q (w 0x18c404285150ba2 0xc401a8283097e 0x5bc31780790052 0x1e637080831cc2) (w 0x2acc083814101a9 0x34042a6854b03fe 0xc0c4c285150ba2 0x20dc0678de28edf)) (q (w 0x1dbc2eb8e190a76 0x5bc73080791976 0xd401883030106 0x1b8415e82b90506) (w 0x20bc264882280f3 0x12f4643875b0107 0xc1c6f18a0d0986 0x382a3adc4850606))) (q (q (w 0x4944e6863d0df6 0x33c23b875b0262 0x14ec41b8505016e 0x18c237dc0171c32) (w 0x35b4683817308c2 0x5ce370862f002e 0x10c0ff81fb0119 0x398465781251a02)) (q (w 0x20da230c51502de 0xecc6418351085a 0x15342a58ab316ce 0x145400b8d010d3e) (w 0x35941f6469f88c2 0x30843858b4f0d72 0x44e1c781128e17 0x24c04880f5033d))))) (q (q (q (q (w 0xf41cd870b0226 0x1a7c5ec8bd70486 0x2dc1418303060e 0x1e4230862f002e) (w 0x105c38640f58dc2 0x56c43986830dba 0x4c40928c610e46 0x14fc23080f50212)) (q (w 0x1e603c86e1016e 0xa0c03c86fb0bad 0x18bc37082bd0572 0xa24628407982e6) (w 0x9a461080230402 0x375207ac017195e 0x44e3d387b7190e 0x44e089829b1c15))) (q (q (w 0x44c0b78d4f1cc1 0x125c24980b301ea 0x12143848837019e 0x5c05b85d70a6e) (w 0x23465740f58a0e 0x2f6c1a7411382de 0xec01680330122 0x1c6c34b434f86da)) (q (w 0xd3c61084270512 0x152c0ff81fb0226 0x14542e881c30a9a 0xb401d80f50a7e) (w 0xbd417d82170446 0x5cc03c82030066 0x9f4141862f002e 0x1b8415e82b9016e)))) (q (q (q (w 0x38445bd885e80f3 0x370446a40f58c7a 0x307423280f50c7a 0x70c1fd83fd0a96) (w 0x88c01d887f17ee 0xa0c01982fb042e 0x44e28a807904fa 0x3d40b9cbf50145)) (q (w 0x28a17dc5070d42 0x1a84708834f86d2 0x217a213c7591656 0x2cac31e86a1069e) (w 0x10342138b130eba 0xff45288303060e 0x5cc42f434f85f6 0x31820b9c63d0d42))) (q (q (w 0x3842213c131024a 0x28c2c48bf50ae6 0xcb434486a11346 0x109c18183070a0e) (w 0x14fc283834f02e6 0xc41228302869f 0x14b42a583fb0386 0xeec2b68e150a0a)) (q (w 0xa0c28a8113069e 0x44e03c82bd04fa 0x141429d83690d61 0xaf414183bb1c2a) (w 0x10621a7c11300f2 0xfdc01e804b0086 0x2b74011469790de 0x9a441b8201019e))))))) (q (q (q (q (q (q (w 0x8e680869700d2 0x1a431e889b05f5 0x2f5c6308243007a 0x18bc03c82b90046) (w 0xa0c1a785070a6e 0x8e17b82bd0226 0x1b546098ced1605 0x90e2648b128403)) (q (w 0x8c17bc84110a2 0x44c15c827d0402 0x1e41a7850702e6 0x8e1838283057a) (w 0x177c2ee85731ba1 0x1b142eb85af15b2 0x8c1dc83af05ee 0x5cc08982b9060e))) (q (q (w 0x1b8403c834f0a0e 0xbea011c283057a 0x5ce528842707fa 0x175c3668c6101e9) (w 0x22dc10083fd08f2 0xb401d887f07f6 0xae413e83030066 0x5cc08985070a6e)) (q (w 0xa0c15e8079069e 0x3d417a802281eb 0x51443685d68047 0x2141dc86311976) (w 0xc8c230869703f2 0x18bc15c828305ea 0x1e4034812502de 0x8c7308caf0086)))) (q (q (q (w 0x89426f40858dc2 0x21fc1ec80cf08be 0x53c6fa8149042e 0x10c042830316b2) (w 0x5bc7308caf024a 0x9f4141862f0046 0x141a011c0790dc2 0x1e65fa89f10776)) (q (w 0x2163d88cc70ead 0xe4207ac9cd181d 0x87c2b54113808a 0x43c2488b08828b) (w 0x2a620b9c91f10e6 0x251c2f081730f3e 0x133435086830d0a 0xc1c56687868403))) (q (q (w 0x2bda112c32d15fa 0x28241838aff0406 0x42414186bd0e1e 0x1a0c4398a25087a) (w 0x1d7c3bf80bf044a 0x1a842e288c10f0a 0xc74100427d8946 0x170434181730f62)) (q (w 0xe40a8417381d6 0x35741c1845708a6 0xc8c56642018a02 0x21cc45742f58d42) (w 0x89416f86830582 0x424340801704fa 0x5cc17a877f0e1e 0x8963508283037a))))) (q (q (q (q (w 0x5a13ec263002d 0x42445c8b410b9e 0x147c2068b550dd2 0x119406c42f58992) (w 0x6fc0db82f485ef 0x15cc35683a685eb 0x119c14986950956 0x105c204840b090e)) (q (w 0x1ba439e84f109de 0x1fc43f485bd0dae 0x137a17dc4c90b8a 0x37240a788b31836) (w 0x6d41698767033a 0x1f5c3f582c9051e 0x5c44a832f065a 0x42408a80511682))) (q (q (w 0x221445c815b02be 0xbd43a4804d05f6 0x6fc0db86a10946 0x1eec3f487a1044e) (w 0x1e1417b83230fe2 0x171411284c902e6 0x2d040298016809b 0x2954374810902b2)) (q (w 0x134235846f147a 0x6fc0db86a10992 0x1fc43dd87e90f42 0x171411287850646) (w 0xdec19f404d82e6 0x15cc4f782258b12 0x78c31f8653041e 0xcb414488e9062e)))) (q (q (q (w 0x1a0c31b89a3065e 0x355217ac15f10e6 0x79c5a642f79792 0x28f408486df128e) (w 0xbec45c815f02ba 0xbdc28087f70992 0x1fcc2328c2b0d42 0x14c17d41e78b8a)) (q (w 0x1fc43dd87e90f42 0x1e840f380170b8a 0xc1c69a41e78b8a 0x33343838885065a) (w 0x13dc13087f70406 0x1a8417b81d30cce 0x119461580510fe6 0x30c0ad41d38b8a))) (q (q (w 0x19240da8665175a 0x22e419683170636 0x170417d8885127e 0x17143f887bb0fd2) (w 0x14041118cd88187 0x5c02e80c30a72 0x30ac35081e103a6 0xa044b140c388ca)) (q (w 0x79c0618bb51a1e 0x1a842e287a10f0a 0x74e68c8b628187 0x16b20f3c50303ae) (w 0x49471442f78506 0x11940f38501172e 0x29ea0f3c6a10506 0x11942808e29024a)))))) (q (q (q (q (q (w 0xc1c57b42fb8d42 0xb6c0e1434f8406 0x2d8c5038aff01aa 0x5c2328a09069e) (w 0xb6e350828312c6 0x2c1453b8cb90bad 0x14bc0e1829d1486 0xb6c17c81d303aa)) (q (w 0x79c17d89630a06 0xbdc28986a10506 0x70a0e9c4650d42 0x30a0f3c1f11372) (w 0x5cc251804d03a6 0x16dc6f785d6809b 0x34640ea852f19d2 0x74e13f82be8187))) (q (q (w 0x54c0a4886d14a1 0x35402580f901e6 0x386436282db900e 0xbee2a588070a76) (w 0xb1417d8a870bad 0x74c19281c30a96 0x30e0618d19100e 0x74e2e282bf0fcd)) (q (w 0xfec4d8839b1471 0x16243ff80510e22 0x20143de889505ea 0x1d43ff42fb8ae6) (w 0x9c411a8d8d1312 0x2dc26482fb002e 0x175c29f8c950a5a 0x202c27b85c50fce)))) (q (q (q (w 0x1a842d082270a02 0x2d3a17dc5c11012 0xb6c1c8c6e9060e 0x386436284c909de) (w 0x201c23285d10a76 0xb1424285c11012 0x17143f381d305f6 0x200432b41d38f46)) (q (w 0xb6e16f82c90992 0x17143f380c303a6 0x5cc3c386a10946 0x119402685c11012) (w 0x1f9c23282da83a7 0x2dea16dc04d0b8a 0x14426483f907fa 0x20143de85c105ea))) (q (q (w 0x1a43a542fb802e 0x175c24e88ab14de 0x34b423582c10b42 0x1f9c23282fb016e) (w 0x15cc40387a30b8a 0x202435085011016 0x14c38342fb8b82 0x1e8c3ff8dd9158e)) (q (w 0xbec40287fd0f7a 0x1a84280880b09ee 0xb6c00b85c11012 0x74c0eb852f0a66) (w 0x1a8423280c3044e 0x20242e287e70946 0x1340b987870b82 0x162c4e7880a8187))))) (q (q (q (q (w 0x13bc37189a309ea 0x11cc0ac8a5483a7 0x74c204840b083a 0xcbc0f5805d0406) (w 0x221449f80530d82 0x283437486dd062e 0x1ff43de84c909de 0x5c29a8353100a)) (q (w 0x1f9c2e0880911da 0x1e8c24281d38b8a 0x1d2c2da8e0285b7 0xb7c02880570bae) (w 0x74c235880105ea 0x1e8c476801705b6 0x1f9c40388050f7a 0x1f5423286a10b8a))) (q (q (w 0x168a0e9c5c11012 0x1ffc6ec80530dd2 0x20143fe87bd0f46 0x1bac1138c4685b7) (w 0x23b400b82db03a6 0x1f9c39a85c11012 0x16220e9c6a10b8a 0x1ef43d18dd90206)) (q (w 0x1c72081c8050ffa 0x13c42ed84870912 0xcb418b84c90a52 0x1c4c4428903128e) (w 0x16f42c4871b0e32 0x16d410042db8ffa 0xeb411c823706a2 0x15cc4058de50ad6)))) (q (q (q (w 0x119416d88070ae2 0x152c62385490a7e 0x1cd42e0880903a6 0x1a8425185c50fce) (w 0x8e60eb8c548403 0x202c69e839b1bc9 0xbd42b986b908e2 0x5c6ec810300a6)) (q (w 0x89c10087ff0472 0x74c29f854b188e 0x1ff440280c30e6a 0x20243c387a30f7a) (w 0x1714232804d0fce 0x1360b985c10d42 0x30e2e08db50f61 0x38e4081c2211311))) (q (q (w 0x39da0b9c07701a2 0x29420e9c0371312 0x70a100ccd10116 0x30c42f42279c9e) (w 0xfe2061c5c11062 0x1eda16dc3fb07a2 0xbd6704875d0532 0xbee75a85971a39)) (q (w 0xb121d3c5311119 0xec5fb441d8046 0x1186191878a88bf 0x24ec16c86810385) (w 0x11be0f888270506 0x322c5668b9108c1 0x297441785330902 0x17542e682df0386)))))))) (q (q (q (q (q (q (q (w 0x11bc0f8882705b2 0x1bfc58e44618576 0x5d4589446f849a 0x4ac41187a7099a) (w 0x80c18284918262 0x20ac6e3882f08de 0x12443c5446f860e 0x85c1918305105e)) (q (w 0x20ac566830708de 0xa0c52e84f70a02 0x75c00b81d5038a 0x372c09887b488df) (w 0x85c1838323060a 0x16bc2db81c3159a 0xa0c41381d508de 0x1246341832c88df))) (q (q (w 0x5d427ac87b02b5 0x494095878b0f4e 0x2dc14183050212 0x26d40b4813e82eb) (w 0x29f4451816f0066 0xbe410e80171b9e 0x71418381750406 0x11bc14184610582)) (q (w 0x347a09fc28312c6 0xa740ba823705ba 0x281c5b18963060e 0x297209fc283027e) (w 0x2d8c11b85cd1a32 0x31943db4175959a 0x56c72d87ab05f3 0xcbc341868510e6)))) (q (q (q (w 0x42456683070262 0xa0c182812b016e 0x4ac7308b630592 0xa0c0ba8305024a) (w 0xcb417c868482eb 0x21cc0ad8e5b0f56 0xc1c1418e610922 0x4ac0928109159a)) (q (w 0x289a17cc0b70262 0xfec45b850308f6 0x23c428c81c288c3 0x11840ea85330b52) (w 0x8dc019803b07f6 0x5d417c8a0914f6 0x257a0bacacd0506 0x282411b81e719d2))) (q (q (w 0x79e14e81f10506 0x14cc67486811275 0xe401883fb1a82 0xb040f8829d03ce) (w 0xa0c5668175058e 0x79c35e413f827e 0x5d614182c1058e 0x8ea0f3c41d057d)) (q (w 0x10cc06a423b8a2e 0x10cc6fd8502858f 0x66404d42f997be 0xd360bd834c8137) (w 0x74a089c1b70225 0x144422141d38062 0x110e2648672883b 0x15c230c87b02b9))))) (q (q (q (q (w 0x14de2428cb488df 0x57a2cbc1311d11 0x1f941fb439f873e 0x4246ac462f90de) (w 0xe9a31fc4b10956 0x3adc3db43898712 0x19262b988f2874f 0x135c25f89290f0d)) (q (w 0xefa329c4a30986 0xc408943bf87a2 0x28c06188c887a3 0xc401a8bda8caf) (w 0x1a0637385aa8ce7 0x1dc234bc48b14d1 0x13c42458de90992 0x2cba34fc46509e6))) (q (q (w 0x12bc46746a181a2 0x2f43f744af861e 0xac0a946bd8ee2 0x374c0a641338266) (w 0x2f040fd8bca8d9b 0x1bee6ba80168dc3 0x1d4a352c6a50959 0x1bfe3a5875d1736)) (q (w 0x1eac3d18b9b0f6d 0x1c2e08b8ce08e13 0x3aca1ccc3991169 0x2122386c32f131e) (w 0x20bc33d871d98ee 0x5bc0a78e608cf7 0x2cc0d181528e47 0x1d6e15689a682a7)))) (q (q (q (w 0x6b237fcd650dfd 0x278c65b476f84c6 0x1e1c18e880e8ef7 0x4cc0a6479f931e) (w 0x53603a82608267 0x16342c484031be1 0x12fc60b84c08f6b 0x1f8e1878a8a8f97)) (q (w 0x1f960eb82210299 0x8ee2b4823b0add 0x2d1a3fcc3b91cad 0xdc2b6480d877a) (w 0x175c2a781b70b0a 0x14041a8867d08ba 0xedc578851316ce 0xf7c1ec86e48a9f))) (q (q (w 0x15fa2a7c3b70a9e 0xef46464215842a 0x20761318cae8aff 0x13e2316c2210c59) (w 0x100627784f30802 0xbbc08483bd13d9 0x169c2d5850304de 0x2cec26185df0b5e)) (q (w 0x20864a389250866 0x32d450a837d09f1 0x1a0c20181e9082e 0xc3c196868b1206) (w 0x98c1328c50905b 0x178433c82f09077 0x19e62df87ee85e3 0x1e143a48ad70fed)))))) (q (q (q (q (q (w 0x214e31e8842908f 0x3fe082829f01fd 0x200c0878d290f0d 0x35f400b410f9a42) (w 0x2176167877090ab 0x1fba430c03507c9 0x101c2c548659b5a 0x21de4f6805490d3)) (q (w 0xf0e1e183cb0ab5 0x15c086840d148d 0xf2c5c887b68797 0x57c57d86068797) (w 0x24fc45c804104a2 0x15ec2bc8629148e 0x139453780570dd2 0x1dfc3cd87890f02))) (q (q (w 0x1ec0c583cb1c4a 0x1b7426b85e48797 0x156e02b80a710e6 0xd7c268837d01c5) (w 0x19142f2858d11a2 0x1b742ad881f081a 0x21cc49289a3126a 0x43405386330c6e)) (q (w 0x103465b40a780ae 0x29e05387b709ae 0x2400985590bf9 0x9440af815d17e2) (w 0x24fc45c86191126 0x352c486435f80ae 0xdf42ec89c70df2 0x1c6c2f2858d0b16)))) (q (q (q (w 0x1e0402b835f0dd2 0x1dfc3cd87890f22 0x62c1e580a71c4a 0x3745f840a780f6) (w 0x11ac1be86170d96 0x94447486630cc2 0x224c2fb435f80ae 0x352c2c6871b0c32)) (q (w 0x13e44e386050df2 0xdfc45d858c8797 0x14c374437f86fa 0x1e443c483cb0bca) (w 0xf2e02b837f0f02 0x16cc2f284cf06bd 0x944330888f1206 0x15c3c887890796))) (q (q (w 0x93c55b860686bf 0x15cc2bc893f0082 0x29bc31486e90af6 0x1e6c02b835f09ca) (w 0xd7e03d8e250efe 0x11fa1e5c523067d 0x3942268c42f092a 0x1d7a2adc32f11b2)) (q (w 0x130c2f245f7831a 0x10a42a945fd9206 0xfac2558011084a 0xe8c4ba891f18d2) (w 0x15a4500856e884b 0x7fe0ff83968853 0xda41cbc3bb1775 0x17462e885348adf))))) (q (q (q (q (w 0x116e22d8c8906a1 0x14a302c1170961 0x11643bc460780ae 0x1e5222cc8390f66) (w 0x1ac2314c85f063a 0x79a43cc3e7027e 0xb240f3487b8ba6 0x202427d885e9113)) (q (w 0x388c2e088191096 0x21d443e48978146 0x10cc31e4875934e 0x1b961dd86e4913f) (w 0xf2454c0751d35 0x29441d7804710fe 0xc1c48648b580d2 0x25bc01980170606))) (q (q (w 0x5b40b3805102de 0x8c0f3812b038a 0x230631e87949177 0x22e45f48e8102b9) (w 0x105c05186e91ce2 0x1e2c09884270b7a 0x22ec730877f0046 0x232608482830f32)) (q (w 0x18f4465c3690f29 0xe42de83fb0146 0xa0c3cc88c90062 0x184475878a9193) (w 0xc1c4868d6300a2 0x344c00b82170606 0x8c0e2879317d2 0x39843bf81e71192)))) (q (q (q (w 0xa0c46082831176 0x3984502862a9177 0x87400b834f02de 0x22ec4b181e7060a) (w 0x100c528878a869f 0x109c5aa88c187fa 0x4240958e7f1cb6 0x22ec16080b7069e)) (q (w 0x5bc7188e60869f 0xbbc44c8683065a 0x1e1c3cf82c104de 0x13ba45dc109069e) (w 0x344096878d18c2 0x240c0ad877f0196 0xcb4341868b10e6 0x2dc084834f0f3e))) (q (q (w 0x39ec73048c99176 0x17da45dc8bb1192 0x5bc730819319aa 0x235603880169193) (w 0x5b40e28051121a 0xd3c3cf80cb058a 0x2e7246cc8bb1192 0x1e5c1018c61077a)) (q (w 0x228c5068d631c52 0x1e6c3c4879109f6 0x5c0eb8e2891c7 0x238e46481c511c6) (w 0xa440e1827f0d61 0x238c15f87931afa 0x19446b88d90f1a 0xd3c3cf87871176))))))) (q (q (q (q (q (q (w 0x14043238c5491e3 0x38a43cb84c318c2 0x5c27d8a0d0d62 0x235c3c688e311e2) (w 0x1e6c3c4879100ca 0x23241a787870f3e 0x1e3a323c8d91176 0xd43c68a0d182a)) (q (w 0x38940b48e351736 0x1e6c46c8647034a 0x23241a787870f3e 0x30643c746479176) (w 0x38945f38b9b0f2e 0x20b400b46b18f36 0x1ac403480670f16 0x1e043c880350066))) (q (q (w 0x1e3a358c79b0f12 0xf4023867d118e 0x191c3bf86b10f3e 0xd3c3c388bb1192) (w 0x140c39a863c808f 0x9bc472467d8f2a 0x70c33e8d11065a 0x1e4c6be82910442)) (q (w 0x191c3bf86b10f3e 0xd3c3c388bb1192 0x2fdc3c7467d8406 0x5c41688c70f16) (w 0x1e443c980470cfa 0x1e7c3cd87890f02 0x2324323877f0d62 0x11e1a787871176)))) (q (q (q (w 0x13ec41688c711cd 0x1e6c3c487810f22 0x23241a787870f3e 0x19f6323877f1176) (w 0x1e3c714843314ed 0x70c3ca88c70c7a 0x5c6be82911312 0x1e4c023803b0cfa)) (q (w 0x191c3bf86b10f3e 0xd3c3c388bb1192 0xef42fe84be808f 0x2bf43cb878f0d16) (w 0x1d0c7128be7118e 0x1e1c3cf879b008e 0x1dfc45d88c9069e 0x2f5c5db40478c8e))) (q (q (w 0x232c051434f972e 0x389459585c50b86 0x17f6023878507fa 0x5bc7308a9b0c55) (w 0x5c053835e8c8f 0x2eec315874300e6 0x1e541b486f113e2 0x1e142e280a30b86)) (q (w 0x106c1bb467d808e 0x2dbc2788a890dba 0xebc323878f18c2 0x19f41cd80390772) (w 0x17142e180a30f2a 0x11c3c287930bfa 0x293c1a084aa86ef 0xecc5b788668683))))) (q (q (q (q (w 0x1e3c63083408bfb 0x30f41a980110bfa 0x1e4c4ba891f07d6 0x100c3cd87890f02) (w 0x32a2008c39b0f32 0x18aa1a0cc610866 0x17f60b78e610fa2 0x4436e8341082e)) (q (w 0x170c1bb878b0072 0x16fc3cc85c50146 0x23d21a0c0470f0a 0x64c31585f700ca) (w 0x1ac60b78e610cfb 0xdc6408b9d0f2d 0x38ac0b4878f0212 0x2aec3af478d80ca))) (q (q (w 0x16fc3cc878d0336 0x22141a085c30f2a 0x105c36e891f0dd2 0x1e142e280a30d62) (w 0x1e361bb878b008e 0x9ce13982650aa9 0x5c139879f0659 0x1e4c3c6877f11be)) (q (w 0x1ba444285bf0f32 0x171405186b1082e 0xddc3c580470f0a 0x15c4599879684e7) (w 0x9cc3a188691c3a 0x1e6c20b86e31346 0x16fc3cc83770f16 0x1ac41a085c30f2a)))) (q (q (q (w 0x11c3c285c50146 0x130c6468c6084e7 0x28c3cc834104e6 0x11c3c285c50b7e) (w 0x1ac416f890a808f 0x9ce02381930bee 0x38921a0c5e3008d 0x13c43c583fd167e)) (q (w 0xd043458903082e 0x279c3cb437784e6 0x3984715862a8aab 0x1e361bb8c6102de) (w 0x28c13a8c8d0f31 0x188c165861f0192 0x3404f80050be2 0x5740ad82ef1122))) (q (q (w 0x1a2c43988991206 0x1e7c3c383410d06 0x4b409888c10efe 0x134c3c487810f22) (w 0x318425f81090f36 0x163c683770986 0xb2444340c98072 0x4f462f4275808e)) (q (w 0x80c74c413d865e 0xc9c1a783030f2e 0xe6c164879b027a 0x26e413a8707000a) (w 0x3263bf80470192 0x57403083b90f15 0x5c197868310e6 0x1b5c527878f0192)))))) (q (q (q (q (q (w 0xb243cd877f04ea 0x326002839b008e 0xee406b80110f15 0x1e142e285bf0b86) (w 0x5a40b6802301ee 0x460978005008e 0x239c0368e1d0e85 0xe6c0288c3d0f16)) (q (w 0x1e3c097870f0022 0x25d448f89a3149e 0xe6c3cd86830d12 0x460648341000a) (w 0x11c00880391371 0x3dc1354011800a 0x5a40b683270046 0x1401d80350606))) (q (q (w 0x4408489b90e1e 0x1e52011c04704e6 0x170c051878b1812 0x1e140ec85c511be) (w 0x6dc011877f0ba6 0xc0c1938c5f002e 0x42401a89b90076 0x11c00282730022)) (q (w 0xb7c0cf811280db 0x5c1af874300da 0xc0c193823d18be 0xb9c002803b006a) (w 0x9cc00881091372 0x1e52008c023008e 0x31842aa40238b76 0x11e3cd83b90776)))) (q (q (q (w 0x28e40ab851d1621 0xef44ac87970d1e 0x134c267837308d2 0x105c4358cb518c2) (w 0x240c023878b0806 0x25d44d889471346 0x1a0c34286890d16 0x443cf85fd0682)) (q (w 0x1e443cd80050736 0x6e44fd40058f12 0xcbc4828cb48023 0x1b65e6856a808f) (w 0x17742ca844b0519 0xbbc04f857313ce 0x1a0c3428899128e 0x2bf2064cafd061e))) (q (q (w 0x3240ad88730d06 0x1ca4158815a8193 0x592064c30f0192 0x44e08f80f780ca) (w 0x4f65f7847b17b9 0x9420abc5cb1ab9 0x9ce2c6826b9a96 0xd4213ac30f0e51)) (q (w 0x126c58a428d85b6 0x5dc0c387b10eee 0xa9c2e280a30b86 0xd0641086de8563) (w 0x10bc550434f87c2 0x2a821afc3470926 0xc3c07243779d3a 0x112e374888501cb))))) (q (q (q (q (w 0x130c26e834f09d9 0x2dbc1d8885f191a 0x20a4201884d090a 0x10cc5ee85030b86) (w 0x28c2df800b05ce 0x139a1a7c2a70b8a 0x15fc5508345101a 0xb9c5ee8503069e)) (q (w 0xa9c2e280a30866 0x29421a7c5bf0016 0x2294292855587b2 0x2f74536850306a2) (w 0x30c22fec433109a 0x1e541f082b10682 0xeac42f8c8d16ce 0x17f4242849716de))) (q (q (w 0x10cc42682e7069e 0x2c15385c50146 0x22921a0c5c30b7e 0x16ac28186e70a9e) (w 0x16d41af89951426 0xb9c1a083470926 0x2c2e280a30866 0x133456f43418b7e)) (q (w 0xd3e173879507c2 0x105c08489b71dad 0x1cec48f8903095a 0x28c18785df0e66) (w 0xd0475d84c90b8a 0x399420b454f854e 0x1ec475a891f0dba 0x16bc2a745fd8992)))) (q (q (q (w 0x217c4148ebb0bfa 0x153e15385c30682 0x36640c8844b082d 0x2c543bb80b30136) (w 0x3aec264835f1052 0x170c1a0805510be 0x28c2a7841b0b6e 0x16fc00582a70b8a)) (q (w 0x1ec4732813a8137 0x106c23f80b70136 0xd0442f8ebb0a9e 0xa9c20185c50146) (w 0x46a04dc5c31052 0x177c20d873b0562 0x26c3ca83e1069e 0x132441482e70b5e))) (q (q (w 0xa9c1a0885f1d76 0x63420b409b8b86 0x1e541f08aa50dba 0xb9c2df800b0b86) (w 0xa9c1a08ebb0992 0x33408987568323 0x5bc7328ed7032a 0x28c42f809b0322)) (q (w 0x170c41482a70b8a 0xd045cd8eba8137 0x100c04d8191854e 0x26e2e1882910be) (w 0x221424d80e50eed 0x3aec26484ed0dd2 0x20a420184850682 0xa9c2e280a30136))))))))) (q (q (q (q (q (q (q (q (w 0x126c76b40e58b86 0xac615385c50146 0x26c15880e51875 0x1d6c43e409b854e) (w 0x45c21f82750d0a 0x16fc00587b11cca 0xc3c15383411d76 0x2c32072c5c310be)) (q (w 0xbac2eb434f823e 0xa1447085fb0372 0x15cc5ee85a90836 0x26c2648ec30a06) (w 0x2c1a08ebb05ce 0x217c153830f0b7e 0x6e427f42eb8b86 0x226a1f0c28511c2))) (q (q (w 0x1e542c3810911fe 0x247c55289a3095a 0x13242f087330e72 0xd0404d80e51d76) (w 0xa9c18785bf0016 0xb6a276c5c310be 0x2c3227fc47b00e6 0x15c42b684ff006e)) (q (w 0x1f6c2a6835109da 0x170c42680e50a7e 0x16ac217841b05d6 0x28c173809b07c2) (w 0x16fc00582a70b8a 0x11060c6844089db 0x1e541a7847b1519 0x13b42eb82c90882)))) (q (q (q (w 0x3aec26483e10b56 0xb9c1a0809b01ca 0x171405185bf0016 0x170c42f82a7061e) (w 0xbae04d82eb0776 0x1dda1a7c0bd10f9 0x126c15884ef0896 0x28c26482eb090a)) (q (w 0xa9c1a08ebb0b8a 0x301a158c5c310be 0x1f7c1a842eb80e6 0x171405180e505d6) (w 0x16d404d85c3109a 0x3962df800b0562 0x217c07283fd0321 0x22cc6cc81950b86))) (q (q (w 0x26c2e1884d01ca 0x2c15382b10b6a 0x338c58e409b8b7e 0x16c3ac40e58412) (w 0x3966f680e51056 0xb3c17781110ebd 0x17e419582a910ba 0x13bc4c786e9110a)) (q (w 0x126c242811198c2 0x385a0c8c5c50146 0x288a158c51300e6 0x39a2175c433025a) (w 0x16aa1a0c2851102 0x47c1a084770b96 0xbac0c880550096 0x124c158851316de))))) (q (q (q (q (w 0x28c2df800b0136 0xf8615382e70b8a 0x94446882ab0cd5 0x221449f89b101ca) (w 0x359427986e90dba 0x3940cc811281cb 0x121408f896d002e 0xbac0c8850109ee)) (q (w 0x124c158851316de 0x2c2e280a30136 0x1de2072c3e10b7e 0xcbc167877d17ce) (w 0x13cc37488850227 0x1dc70b41919aca 0x11d42e842eb980a 0xf8c0c8415782ae))) (q (q (w 0x2f9417581570222 0xb9c2df800b0b86 0x124c24d84850136 0x39415385c50146) (w 0x12141f181108323 0x2f942e280a30936 0x16fc00582e701ca 0x44615385c50146)) (q (w 0x1ba444281570225 0x2fec0888d6509e6 0x16fc00580e50322 0x28c24d84850136) (w 0x71a072c2a70b8a 0x301414641118a02 0x100c5f3411386d2 0x55c04187e282af)))) (q (q (q (w 0x172429a41918ae6 0xd040b685a908f6 0x391c002804b023e 0x20bc42c884906a2) (w 0x44c02a8bdd0322 0x170c596899500e2 0x28c173809b17ca 0x16fc00582a70b8a)) (q (w 0x21142018b9a8323 0x44c0c8882b10c6 0x2cb408885c300e2 0x2c4ca809b17ca) (w 0xa9c2e280a30b7e 0x10bc089419185ce 0x1a042eb428d9512 0xf94132841485d7))) (q (q (w 0x16d42db83510386 0xb402a858305d6 0x98468d82130076 0xd9c299852d193a) (w 0x144c23f847d1512 0x14cc23d8c6287c3 0x3b6c424444b80e2 0x1a0c3428aa5128e)) (q (w 0x3184002830d0dda 0xb4501887702a2 0x10cc12a80370076 0xa7c14e853b0592) (w 0x112c24080cd05ca 0xf842cf85d718f2 0x644173811100e2 0xa9c2e280a30136)))))) (q (q (q (q (q (w 0x95607285bf0016 0x2fb44c784410ef5 0x10cc63082c90116 0x97413683e3000a) (w 0x33417281bd04aa 0x175c63c844b0902 0xb9c03883e10b3e 0x26c07281910222)) (q (w 0x171405185bf0016 0x424386429f854e 0x318414f80ad0fba 0x95412e826d07c6) (w 0xb2463c82e5037a 0x167c219841b0bae 0xf842258481019a 0x644173811100e2))) (q (q (w 0x16fc00580e50136 0x2b615385c50146 0x160c1368e0702d1 0x84c01b803b005a) (w 0xd4464e826100aa 0x33942a4852f051a 0x10cc217844b015a 0x644289807107c2)) (q (w 0x26c17385c30222 0x28c2df800b01ca 0x9fc2d640ad8b8a 0x64651084f08223) (w 0x17fa12ac96b0bc9 0x130c4bb425d8bd2 0xa7e26084bd0736 0xe6c36e8d9f0971)))) (q (q (q (w 0x4240ae872b10e6 0x274003429f853e 0x57403f8b7f0636 0x251c197832d02be) (w 0x1b7c44288b90c32 0x15c26484f10dd2 0xb8617082a4800f 0xb821f0c21f1485)) (q (w 0xa544a142e1815e 0x11060658be8852b 0x293a070c0e10595 0x14ea189cafd0626) (w 0xc0a225c1fb03de 0xe6c10184bf02e2 0x5c62b98a390aba 0x1ae223ac26f1a21))) (q (q (w 0x2a5c0b784ed8152 0x142a27fc0d102ce 0x2562285c059135a 0x12aa2a6c4c5098e) (w 0x153e359897908ce 0x39e42fb83e31bc5 0xd441b186028abb 0x2dbc5fc45879166)) (q (w 0x2a2e4c4dd09b6 0x10fc00545fb97be 0x1d2402c87ea887f 0x1e5c10482988bfb) (w 0x19722ffc7870e86 0x15ae2b4856b0736 0x37ca301c13f0c79 0x9fc41d461f956a))))) (q (q (q (q (w 0x5a311cd1104e2 0x63c5f3463d80ce 0x1d843db87450f46 0x21240bc8e908cbb) (w 0x1d140bd874082f3 0x63c0bf876082f7 0xc3c177417b82f6 0xc84674417f822e)) (q (w 0x19e0338a78831f 0x38120bbc1770c91 0x1ec2335c3b916ce 0x61c0bb855d00d6) (w 0x216c33587950c92 0x1b54404885f1ca6 0x21bc1fe88b3085a 0x1a442688b707ee))) (q (q (w 0x9bc04c41878772 0x4b428285ab0f62 0x216c65f8af515b6 0x212c40c87c71382) (w 0x217c36a88090696 0x1a41dc884d085a 0x5c1dc8069116e 0x22cc1fb4187830e)) (q (w 0xee44268795030e 0x2a324c82900d2 0x10cc005468192e6 0x9fe13f800a8867) (w 0x2a140c2810015 0x16a400545b78b6e 0x169e2d3800a8b53 0x2a2d5c5ab0015)))) (q (q (q (w 0x163c28345018a02 0x16862d0800a8a0f 0x2a2d2c5a50015 0x163c21c459f8b3e) (w 0x10be217800a8873 0x10da218c4310015 0x163c21d44378b1e 0xa0e141800a8877)) (q (w 0x2a2dac5b50015 0x163c28246e793da 0x1bb6513800a8a0b 0x2a386ca170015) (w 0x281c005472994f6 0x1d0653b800a8e73 0x2a3a1c58f164d 0x1c9c005475f9116))) (q (q (w 0x1dee4ca800a8e4f 0x2a30dc61b0015 0x2d6c005478190ce 0xe0e1c1800a8f1b) (w 0x2a236c46d0015 0x163c56e479194da 0x1e665f2800a8f2f 0x2a3e8c58f17fd)) (q (w 0x163c5ba47dd97c2 0x2086579800a8fbf 0x2d4a416cbc90015 0x33d4005483b8b1e) (w 0x219e52e800a90bb 0x2a440cd050015 0xd54005488796c6 0x222e5ee800a86ab))))))) (q (q (q (q (q (q (w 0x2a44dcd1b0015 0x108400548bb917e 0x22fe509800a8843 0x2a1c9c3930015) (w 0x34e400548c19a76 0x1cd639a800a9193 0x2a2d6c5ad0015 0x36ec00548cb973a)) (q (w 0x20de2c7883691b3 0x382a470cde50015 0x37dc00548e38b1e 0x239e4cd800a91cb) (w 0x3a5a478c58f1ce1 0x15400548f58b1e 0x23fe646800a80ab 0x2a485cacd0015))) (q (q (w 0x2fe400549199682 0x24ee504800a9253 0x30b211fc58f047d 0x163c14349578b1e) (w 0x257e62b800a850f 0x2a2b2c58f0ac9 0x5d4005413f827e 0xade2c782b682eb)) (q (w 0x2a17cc2f90015 0xb1c00546a18d42 0x1e62c78078858f 0x1bd24b0c9610015) (w 0x2a7c00546f58b1e 0x1f2e2c787ca92d3 0x2a2bfc57f0015 0x163c429487790ee)))) (q (q (q (w 0x2036406800a8b1f 0x2a257c4af0015 0x44400548539676 0x116e22d800a8223) (w 0x2a09ec13d0015 0xa3400542eb85d6 0x1cde39b800a851b 0x2a268c4d10015)) (q (w 0xbdc005435f86be 0x25064a0800a85ef 0x2a2e4c5c90015 0x824126400b8c46) (w 0x319a311c803108a 0x362c4ba842506ea 0x1fec27885730dba 0x1eec3f587ef0fee))) (q (q (w 0x10962dd85bf0fd2 0x9b24b5c4850bad 0xc8c1f18ca713be 0x874038812b0606) (w 0xc0c18280710456 0x25b2115c12b043a 0x614002496f823e 0x17e471f41858bee)) (q (w 0x27c401d89528bef 0x27c4305497380ee 0x75c311801692ef 0x8942c54623838a) (w 0x15760c9855c844b 0x1fea4bdc5bf0fcd 0x26063c284851722 0x53c1eb8b6f086d))))) (q (q (q (q (w 0x11444c081290fe6 0x52c1eb8b6e886f 0x114421b83210166 0x4a43f98cfd1906) (w 0x125c5b344379302 0x26043f9860b086e 0x182a21bc60b0936 0x33cc3fb44518936)) (q (w 0x181c00b80111c3a 0x1fa43dd87f10e92 0x13c58d49838ff6 0x268c37489811306) (w 0x1fec5b785290dc6 0x1fcc24284370fde 0x35942fe807c9307 0xf7402789310e92))) (q (q (w 0x260c585803f07ae 0x1ba430c8b951302 0x124c3f98b6f0a52 0x28c0be84850ff6) (w 0x10dc3f787670b7a 0xe461c88528807f 0x5c1018061049d 0x100c21289710ada)) (q (w 0xf7c1e989310fd6 0x2dbc1c8803f10da 0x14a43748b95127e 0x16f405187fb0992) (w 0x1fbc228876702fa 0x1e8424287f3086e 0x5f611e8324807f 0x2eda192c26f0b55)))) (q (q (q (w 0x47c0b243919a1e 0x21cc4ba850a82cb 0x10962808c4e87af 0xcb221bc2130a89) (w 0x1fcc5b7450b9afe 0x13c22a2c4331446 0x1fac583840314ce 0x15143c0879106a6)) (q (w 0x288c1a884c30736 0x10cc38684bd0dce 0x12f22a2c7f30a06 0x17f621987990262) (w 0x2dbc4948cff0a89 0x1fcc3cc84331446 0x1c3609887988a8b 0x17f438687270a89))) (q (q (w 0xbbc2d783248a8b 0x2c1c3f383151686 0x27cc26e87850ff6 0x1c5c3d0815b016e) (w 0x17e445c84330212 0x2c1c3f984ef0dd2 0xc9642984c3090a 0x10cc1928a2316dd)) (q (w 0xf4c5b743258fe6 0xc9436a88530fe6 0x2d543d043258866 0x424528812d07fa) (w 0x2c1c54485030a4a 0x214c26185450866 0x17f619288bf016e 0x18cc4a38b9f0ff5)))))) (q (q (q (q (q (w 0x1e142b68a490ae2 0x203444d87e70f42 0x2c1c25b8cff025a 0x22fc05b88530986) (w 0x1b9a25bc433064a 0x1cea25bc4b7077a 0x130c58385df0236 0x1e1418a85fd0fd6)) (q (w 0x140c1b387fb16ce 0x1fcc19287810a8a 0x16bc175431590a6 0x22fc21987e7062a) (w 0x1e042a285030a5a 0x1f3a18ac4b7064a 0xe6c01a827904c2 0x1c5c3d086d51136))) (q (q (w 0x12dc2818533062a 0xd4c2a28433160e 0xc9445f80b70f02 0x28a18ac5fd0fd6) (w 0xc963f985bd16de 0x141a25bcbfb1729 0x22cc25b83690952 0xfba2a2cb950696)) (q (w 0x14ea2fec9751aee 0x112c547853f03b2 0x14ea225cb070806 0x23455e8a8f0a7e) (w 0x2c1c0288cb30332 0x2a3a386c40307ce 0x2c1c24287918a7e 0x1c345e9853a90a7)))) (q (q (q (w 0x24fc3e783450896 0xf745838cb50dd2 0x32cc0cc81648897 0xd4c70c83ef00a2) (w 0x260420a88530896 0x126c5ca87cf064a 0x100c1f385bd0146 0x2c1c65a86dd12ea)) (q (w 0x2af429d4165890a 0x25a225ca3b011e 0xd4c29d87d9157a 0x112e225805101ce) (w 0x6643d08cb300a5 0x1fc402788530896 0xf9c1a287e90f76 0x2c1c65a86e90806))) (q (q (w 0x1824139444b890a 0x1fc1c0857b0082 0x2984537805b00fa 0x268c0b2844b0e92) (w 0x1ba4371893f0c32 0x2c1c2428403196a 0xc941e08981026a 0x28c24d87fb0f9e)) (q (w 0x30220b2cb950b7a 0x1ba429f893f17a6 0x1443a484e514c2 0x2c1c2428e170a8a) (w 0x1f3c192834b0fe6 0x9ce2de80a3172a 0x59613981650fd5 0x1b8c4d184031741))))) (q (q (q (q (w 0x9ce58387eb196a 0x87c2be81250721 0x32d436e897504e6 0x2c1c3f58b950806) (w 0x385c5ca42738ff6 0x12840d1827300de 0xd144c087f3090a 0x11440b283250696)) (q (w 0x8a4106403f807e 0x32042ce82ef05e6 0x17bc32a8b451d6a 0x1b7405c85f9123e) (w 0x100c65a8a710dd2 0x14470b87eb00be 0x1fcc58387e90f76 0x1d9c5ca81170696))) (q (q (w 0xfc3f3860b0936 0x1214192824b0f42 0x1bc70b420d82ca 0x100c20687eb0e92) (w 0x45c5ca820d148e 0xd2c3f98b07090a 0x1f9c3d08165064a 0x2daa0b2c60b007e)) (q (w 0x2bf2106c3fd0d9e 0x1ba444287fb160e 0xc94305820d09e6 0x1fbc5ca8485160e) (w 0x1c5c01f87e702ca 0x5960fa81c2807f 0x70a0fac5130691 0x7d60fa82dd05b2)))) (q (q (q (w 0x1eba106c22d041d 0x15ac0288061194a 0x145c2898145002e 0x1fcc4768386845b) (w 0x6ec28a85130b7e 0x2582139c1c1037e 0x1d52192c1c1050a 0x654741855d00d6)) (q (w 0x1ae0df81c10376 0x269c27782c912d5 0x1cf439d88851206 0x2104264806b13ce) (w 0x34cc2e0883510ba 0xc3c28a85190a26 0x6fc0e081bb12b6 0x9cc6618851100e))) (q (q (w 0x1ac476832480d7 0x1ae28a851304e6 0x3a0c3c983e30ea9 0x5c27d818d032a) (w 0x256c661885100d6 0x6ec40b8509100e 0x1e4a035c1bf0382 0x6347418775198a)) (q (w 0x255a192c06b0326 0xd2606782df0936 0xb244ad8ba3065d 0x6ec28a85190bae) (w 0x21621c0c1bf0382 0x32d437189a313de 0x21441928381090a 0x29fc4138403045a)))))))) (q (q (q (q (q (q (w 0x16f42dd8835109a 0x145428c851310ce 0x13240a3422d80d6 0x170c188884c828f) (w 0x1e4a116c22d0fe6 0x110c183831d1a6a 0x29fc420882712b6 0x170c41a884d10ba)) (q (w 0x214443387f30b8a 0x144c116814504e6 0x6ec28b85150a32 0x1ae03581bf0382) (w 0x32ba0a2c40d0b15 0x227438441bb80d2 0x227c2dd813f037f 0x1ec43a2819507ce))) (q (q (w 0xc3c17a41c1984e 0x34543d18209138a 0x654499813f1942 0x5c02880b70e8a) (w 0x130c0e28254845b 0x1d0c74284bf145a 0x6540188051135e 0xd4498874506d2)) (q (w 0xf9c1168477002e 0x9ce03580750382 0x29fc0e2853f0cc5 0x9cc283431197ea) (w 0xd449883fd0622 0x1d400b81c1045a 0x1c22139c05107ce 0xff41398433027e)))) (q (q (q (w 0x6540e0822d1262 0x1d41f380350e8a 0x4fc47a843a8383 0x2c4d7422d87ce) (w 0x10d41a3898d05be 0x1c6a005cc270876 0x15cc187858914ea 0xb7c2eb87b70a7e)) (q (w 0x2c68a80170412 0x2ef421a843b08aa 0x2e11687a3184e 0x262400581d308bd) (w 0x3540358c2700ea 0xfec45981c084e7 0x10c41dc83118cbe 0x1ac49980d50016))) (q (q (w 0x2fdc0848bd4864b 0x5c10483b90382 0xc347308d1504e6 0xc941b287f90efe) (w 0x1e8c0058933184e 0x70603580d5045a 0x10c40e080690b71 0x24cc06a8c270016)) (q (w 0x321c0c8400b80d6 0x1e415d85d70a7e 0x2b141fe841900d2 0x33c6f185bb0f62) (w 0xd2c216842f08aa 0x7060058477068e 0x2caa139cbc509e1 0xe0603583259166))))) (q (q (q (q (w 0x24ec1c0889d0cb9 0xec01c84390f66 0x70406783b90776 0xfd21c3c00b08f6) (w 0xc421c8c0691166 0x2c23d81c1070e 0x15cc107400b80d6 0x17b4291864f0b12)) (q (w 0x69c57e88051012 0x15b42918d0a8383 0x8a40e082f510be 0x23a4144828f03c6) (w 0x268c197832d0066 0x57c43986830c6e 0x33c05b8de300a2 0x70600b83e7027e))) (q (q (w 0x268c0f1caa71811 0x57c4748637038a 0x7045628de307fa 0x5c02880cf016e) (w 0x7060058a3100ea 0x1ac5628a2d17b5 0x192c1048ddc8623 0x1ac28285bb1012)) (q (w 0xc444cb8889070f 0x32bc4748289038a 0x5c0e080310e86 0x28c423b80b700ea) (w 0x28c44d780510016 0x1cba0e0c3fb07e6 0x1d2c7008311822e 0xee430183c18ea6)))) (q (q (q (w 0xfd61cd83e70eae 0x37742dd88d11011 0xdc41e5858c8897 0xff4225842f06a2) (w 0x79c1dd806b0352 0xb2414c8d47038a 0x24d44d18d51051e 0x18dc30a807d045e)) (q (w 0x331c1fe80570b9e 0xa32117c41b07ea 0xa6628d8079145a 0xaf46a383050781) (w 0xec01c8299038a 0xe6c20d822f0772 0x70416d83f902f6 0x2dc0058477019e))) (q (q (w 0xc46188887c845f 0x10bc39a84df02a5 0x1b5c45c843d0b76 0x68c31f43cb82f6) (w 0xfd620d84b1021e 0xc441fa83cb1011 0x5e21e5c17b0836 0x211442185bb027e)) (q (w 0x5e61fe80cf07ce 0x16ec4ee87350385 0x5ec18883cb1012 0x175a0bdc06b0836) (w 0x5e40bd813f0dea 0x33c460f802f05b6 0x98415d850307f2 0xee41dd803b1312)))))) (q (q (w 0x33c117801708ee 0x2dc00581c10736 0x5e60e0803507ce 0xc1420f83110b1d) (w 0x10bc6f182b9016e 0x106c1fc88b30532 0xe6c06784770016 0xee40bc80690576)) (q (w 0xec03581c10072 0xc44404417b8382 0xa642dd81e71086 0x10bc23b841b016e) (w 0x45f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1277980),(3,20771215900428943782677788263136354321),(4,1188999232510689289),(5,7785458344844214853662),(8,12148154512),(11,1425454),(12,37887237359087562859652910133361606792),(13,129205167079583),(17,126454307119132),(31,119309226369078),(35,48383813681184),(38,5829734127279257632800),(41,1072086299601811589398001868814),(42,995415378846400626),(51,7453272829182474403985),(53,229),(54,129207784415402),(60,8523364149784292212851),(64,129206643695786),(65,119860592615502),(66,69519064447542895225200662),(67,7674777867757506666632),(74,62870636585526976587088008),(76,309515235402071392051897032733),(77,15435522103),(81,1753174),(82,1950076232918024206),(83,711654506991312913),(84,15975704609030806962190),(85,202317388111911),(86,788217349924118560),(96,963870386419859479),(97,69521278372114502424944672),(100,4612167936025257304090),(112,2028461336664185536118772591681542),(113,307042076882487431396084695084),(114,977368534273679392),(115,396360202615783438),(116,1558361475654434842),(117,175930249314333),(120,118208238706841),(122,129207784399018),(123,720663361889681553),(126,1058466323519627465),(127,7969808679346279465096),(129,1058472918307430542),(133,990912328102273183),(135,8043618172539943247899),(136,8338910223695510675570),(137,69823399137573463825432678),(141,235851418820640),(142,1558314196654506058),(153,544759510679549847462653173908),(156,1661872248266997774),(157,37782289530698984778358806),(158,571996610391591634844800704626),(159,102816619053134),(160,69521389070625237620080840),(162,24696946705),(163,563008783400951840),(166,113811198918822),(169,4462655056206179555914122150412428),(171,563008782595481632),(176,37782879907591732116840477),(178,8597209658031483486350),(184,940943845724080294949532033122),(185,8670902060383414247575),(186,842273745968218226),(187,4612167947571941335069),(188,532377995367542049753481273488),(189,532377995367542050854670680215),(190,103916332548273),(191,11585118278274758623263),(194,10470228001),(195,569518614619144127645485342746),(196,32340979549718394054066193),(197,86871888756769),(199,8375673092609590755485),(200,57180779315232),(213,282280554095039643588122443794),(214,129204428857489),(218,14905419600110310195234),(221,113810057846817),(223,8043618172539137949726),(224,532377995367560072400005742743),(227,15772434607),(230,255045873673483133110347685906),(231,10847144912192706764806),(233,963884131993116827),(241,13577844087975545454672),(243,102816686727334),(244,1022662088029662529962111139871),(245,50180425894265383714990095573509816354),(250,8523359645636184432812),(252,62870562861605474578579596),(254,1040455772025577647),(255,15637545097),(256,932341340938920081),(258,6863017558368784269427),(261,941364485729689761),(262,1342132619454136363),(263,1342130966965354539),(266,1058458625931337901),(274,111225160360664306899320866),(275,8412539555311223431340),(277,12550791327),(278,963886332627083447),(279,163146608055894290817658789226249368436897170124439583),(284,8523413693231168676015),(285,1058470170803470504),(287,6863013051470286495859),(289,563008783400796192),(291,129206173646989),(298,3394412599637912461326),(299,13023964324822814253135),(302,1193490187418746886),(307,12148154542),(308,11879694480),(309,13283015877887535734798),(312,127005875372207),(313,3394610782213994266656),(314,10588994080701988208666),(316,23879015370789649801011222),(317,11289920815357093109778),(318,97318390079534),(319,100617462112370),(320,102816485367922),(321,102816619585650),(323,6936818044912748806259),(324,1734183111707314012174),(326,571993588077137183757495582822),(328,11745468561),(329,63140865383266934065693321275441217602),(330,8523229028602338467990),(331,68916852234211894783967389),(332,69823436044573510108233870),(333,3246982767184114343958),(335,66196436616743308373516302),(343,562982392705703978),(344,69823841881953629843873951),(347,119861331779699),(355,8080624250677779161202),(357,15052993573043099418649),(362,70730646913613845308473515),(365,113813212414094),(368,9002857884217955819673),(372,1058459725644046478),(373,73753035258635561605455986),(374,13578434000696147501098),(376,37782916774041237999403034),(378,579412159265989762720848936982),(379,8338910223695779127410),(380,70730241089731879131857010),(381,63145347823026137274167280543772074015),(382,842270998262923325),(384,91281500277219267027787818),(392,27506087995559712257204246),(393,4612095886679368531994),(394,986406528108871734),(396,986402681496395916),(402,1026937277166174353),(404,12214255646),(415,31738066224965565326655522),(416,66497783087353573571510412),(417,932341340804661275),(420,1044953323332116595),(422,30238650343438),(423,86441553675610017862246425),(426,115461271756914),(428,571983612963129055019895357466),(429,31133049948876931300974606),(430,27506087995559712257204238),(431,1035946126091075698),(432,12027736550504451858438),(443,8486475169637500330190),(447,3283880773224811864078),(448,116562125701265),(449,9003029041347177382002),(451,69521315234092847494193195),(452,15637995687),(454,119311039037584),(456,8412670174545569169553),(457,1049459124130234482),(459,129206509420719),(460,321265106610177820609422879338280969666696),(462,57491443542417847953778846112267059206),(463,2914918847612801171470),(464,37782879880570134352855066),(466,896368328807712184897381187660),(467,711647914283884559),(468,1486246157188956235),(479,1053962173599563979),(480,36225235769876753771149025336174493712),(481,1630361895557537869),(484,120410483581087),(486,1558295504352665629),(488,6494033124652630605969),(490,129207784546474),(491,1022603762376443580140264611857),(496,1103511113872875695),(497,10671595665),(512,1010265462141132818458998226976),(522,14027440272),(523,193520221151264),(526,7018003432872599576237763172302874),(527,126456320385082),(528,8670816494190054449266),(530,1058472918575865970),(531,12550627421),(532,8670987639215318491150),(533,129361814882668681235767322),(535,118211795902578),(536,120410819158130),(537,120410953375858),(539,113811266068653),(540,119860996235379),(541,119861130453107),(542,86446239720617418101612566),(543,126035128894303908177338399),(544,8523224525002308313241),(545,8522958770837213798460),(546,104580127104908851625443387),(548,270246216292581401),(550,1058442131310518414),(551,777488611213829415970521333810),(556,86446830142529673938944026),(557,8671010171516301705330),(560,270233571908861966),(561,73752592536779443454320793),(566,69520134538887693346340978),(567,2213820975621899239441),(570,1040432681274695731),(584,27649343520),(588,1026940026482163865),(596,1058460275534569670),(599,4612199478816646881294),(601,8154447287659701821638),(603,8338896709048270700659),(616,968391028141899890),(618,4612167953620664967182),(620,2515266406971510306941989988876316),(625,14832844956),(626,193519952330769),(628,14020088504801988935713),(629,3394610781114079862815),(630,12360142770583734845454),(634,270233571908861974),(636,15053106169082238533698),(637,37782879916585186134188064),(638,194621209362531),(639,4381532843919876530673865663569934),(640,129208120270962),(641,15705358563),(642,15436898419),(643,15705333875),(645,59380607713312),(655,1585335794418319377),(656,1657384043413102663),(658,1058466323049865370),(660,1585335794418778144),(661,252219173399379982),(667,193528609759264),(668,128657223237738),(670,1950088878375649312),(675,1621353597059530792),(678,14315123812294747291714),(679,12359732910584870133834),(681,252565762575990229080561827846),(682,121509928083611),(684,117570471193471488694116358),(685,1441254145541513272),(686,1245217),(689,129208053096635),(690,8117553798412234236019),(691,1445724207648178236),(695,1058472920455176367),(703,1058466873409724530),(704,15906717900),(705,15906717868),(706,15906472108),(707,68916704772862492212977809),(711,126458467868762),(715,120409074057391),(717,127008761045161),(719,134705409843314),(720,134705409581170),(721,1585335794418704416),(722,124808731189362),(723,134155586912370),(724,134155586650226),(725,134154512908402),(726,1017933376915914866),(729,27649482784),(730,16443416690),(731,16443154546),(732,69823878784447326914224270),(739,1751962934055714870),(740,69823878793458374996631666),(744,127008761389254),(753,21476352032),(754,193520220766225),(755,563008783468068924),(756,1769950939722170374),(757,1445706064028385354),(759,1823994135250616326),(760,1842008533760098310),(761,15089887040847405711394),(762,59378929991712),(763,1950152650922614810),(764,3547451),(765,1017933926738837618),(766,1022629754909434637270288556046),(767,4746544408102524879616462192607254),(768,2203913),(770,12765556771658043711519),(771,1072086299601811589398001868817),(773,1753203),(774,571991471939926044158351114254),(775,3350797),(777,1753143),(779,3514641),(780,3547409),(781,1058472920455127154),(782,7708172341677700124820318760296474),(783,14020579451592231321678),(784,118477903405421912725274630),(785,747786514412194790885234630746),(786,113812742430862),(787,1585314902959194137),(788,126454307012669),(789,10470162465),(790,1058442131243597990),(791,8744783628215493673102),(792,990894732963119137),(794,1035948325248590006),(796,3514655),(797,1950141653927059470),(798,9731956782),(800,129207784562863),(801,14499591248083033849922),(802,3984708406698016194577),(803,113809923719201),(804,69521315004386725637767194),(805,1058471271926030543),(808,3219755),(809,8080583733672483201082),(811,8486484176285388226592),(812,252227420206399502),(814,56220880467833864220966942),(815,13960339654),(817,468418344866070542),(818,2170465435547780508135207559380998),(819,1058448728514699406),(821,8412701701392563765405),(822,3383607),(823,129205234262175),(824,3514715),(825,1026941125591105679),(828,119858982183002),(829,12323479003411378044942),(830,968361891486466081),(831,3350845),(832,1062978720179241074),(835,355817357991657489),(838,57179973812256),(839,3187015),(840,1026942225304133832),(841,1765473732937826358),(842,14647165200672710262850),(843,26297088411495035268497433),(844,14942313105852063088706),(845,15052993570294320398402),(846,3219811),(847,12987489696179013943328),(848,7969961830872681537650),(849,563013731203121184),(850,3394610782213926813722),(851,1837531326975754294),(852,3187019),(853,3219787),(856,14429683745),(858,3481935),(859,117661569540174),(861,37783211989518006096617498),(862,8043600154838469697559),(863,127005875372078),(864,3383639),(865,3449175),(866,1026940025743589527),(868,8412557571358597644445),(869,247614909629780805311978291224),(870,66497783078335928956305556),(871,8523382168583667310797),(872,27808651527885493341773846),(874,120410617757883),(876,120960977551517),(877,563008783467675677),(880,1040455770481967273),(882,129758144364751),(883,986406529451376754),(885,127008761110697),(886,1017928977057505394),(888,1040449725315760273),(889,93469629595694),(893,842268247806033966),(894,486447590608224298),(895,8043708259924848148496),(897,1711502556964675676),(900,8043618172534842982430),(901,104576031409769848825667615),(903,842272098311438490),(906,24763629600),(907,12215115830),(910,1053962167894270027),(911,50582836969504),(912,59378997100576),(913,8117414156033902870561),(914,129207784661167),(915,124259646742642),(916,1058448729051447410),(917,24181431311140196295327758),(918,23879015370781403396653070),(920,15089999657227509891106),(922,124257096343666),(923,1058466321506164850),(924,842273746773524594),(927,15839617250),(928,115461003321458),(929,8043753311868605218931),(931,23689887776),(936,995409330659524750),(941,11806479189566818615319),(943,1058473471284658290),(946,1026942225639629000),(951,129204361732241),(955,126456052252696),(957,124259244089458),(960,986407080079966322),(961,113813011087515),(966,777500097263769101223275757627),(968,128099010871328),(971,981902930159935603),(972,8338914727845095194738),(975,12483526717),(986,202325844672616),(988,1945599024791339022),(997,986405979695562867),(1000,8486340044054076768371),(1002,127008761307337),(1003,122406174417886809864421391),(1005,1049465170907709608),(1006,1017933926738862194),(1007,837770147146154099),(1008,12322785372643577421855),(1009,563009333223710752),(1010,1058472919918108847),(1014,1657522581810946093),(1020,1026941125456887965),(1024,963872585039945786),(1030,1058466323385000050),(1038,797233352923136033),(1040,1058472919716937842),(1046,124257364779122),(1048,126458468679770),(1049,1058472920455184591),(1051,15436791923),(1053,842273197621723251),(1059,579410950266383153657041829919),(1066,824251650273296430),(1072,8707854109071897649292),(1074,8043618185727237677083),(1076,202317387915281),(1077,183623744045126),(1078,125359158403281),(1079,113813011112078),(1080,1360112928807968785),(1081,3383583),(1082,37782289436121743336136726),(1083,8154429267762761384050),(1084,117661637238967),(1085,128105655492774),(1086,10551947470165694996502),(1087,13960339627),(1088,846779546565165170),(1089,932357836364963985),(1090,3547457),(1091,842274297670320242),(1093,1017928976990388338),(1094,128108541313191),(1095,3383599),(1096,193519952723999),(1097,130869503854033742759862286),(1098,3394556719773790756886),(1099,8634112172070592176160),(1100,3383611),(1101,120410953048178),(1104,1035928531555958934),(1105,270241818984366112),(1106,1058466873409683663),(1107,129361814882669232803545114),(1108,1035941726299537583),(1109,8412692695292820635790),(1110,1026942225236975816),(1111,1288112508703596570),(1112,1040449725382910150),(1113,1026937277300465809),(1114,114363102503057),(1115,1035945575932575886),(1116,3547423),(1117,842274297670189170),(1118,1058448728514674830),(1119,986407080079573106),(1120,986406529921523826),(1121,56220880265136692590264334),(1122,14206428078128464511811598),(1123,55617339620464475131609119),(1124,8412701704137785655410),(1125,1058472919582457970),(1126,10551947470165694996494),(1127,1288079525166702606),(1128,1360145915297783822),(1129,91282533294896197566447630),(1130,10671480878),(1131,968374535870169230),(1132,968374537346556018),(1133,118211393167510),(1134,1734183111707314044942),(1135,355814610286411807),(1136,1058472919582482546),(1137,126457662562382),(1138,8670956114024571551858),(1139,986406526565662834),(1140,1734165097308804530190),(1141,8523422700980246069390),(1142,1044962122311065775),(1143,270233571908829198),(1144,8486484176836486152307),(1145,4612172451171568713757),(1146,986405980031377523),(1147,129206576603281),(1148,1657518184167186464),(1149,118209782366361),(1150,932341340871843994),(1151,990912328974811250),(1152,14362787964),(1153,3514721),(1154,2892097),(1155,176477790928928),(1156,6161424207395743252494),(1157,103366643867762),(1158,270241818715881486),(1159,1589814654229069838),(1160,3514703),(1161,2951834876849175216142),(1162,3874280170226392096782),(1163,157786093256736),(1164,68915708536074926610923634),(1165,28723085344),(1166,23689920544),(1167,3383643),(1168,2892123),(1169,109412398843077560908603439),(1170,3416379),(1171,1292566082363932698),(1172,571997215002210520882378014834),(1173,113260301525022),(1174,119861130215514),(1175,130873857835166102444040214),(1176,1040449725382910154),(1177,117658348314654),(1178,3481903),(1179,14832845001),(1180,3023135),(1181,842273747041992818),(1182,117659959279646),(1183,3547439),(1184,8671010163818981802098),(1185,1040432131183337622),(1186,2892119),(1187,3416445),(1188,247605237042488134778759692312),(1189,932341340804694166),(1190,100617260572822),(1191,113810192195741),(1192,113812004143263),(1193,932341891634380959),(1194,6899902026671154905142),(1195,70125667499463421895819379),(1196,14315123807345938333762),(1197,98967590600828),(1198,96218006151322),(1199,1058473471284396146),(1201,12617998514),(1202,102816283836559),(1203,102816283885727),(1204,124259109847154),(1205,134155989352537),(1206,96217939001494),(1207,96217939026070),(1209,8523364149784963571871),(1210,3383631),(1211,1040445326933213299),(1212,3416411),(1213,102266796138554),(1214,968388282987126926),(1215,1044962120432017583),(1218,14832607381),(1219,3210093800228508655630),(1220,1040432130981970062),(1221,1040443126635159694),(1222,7896143326083057901743),(1224,1035930179346415677),(1227,252219173399347214),(1228,116560246309013),(1231,113812004274351),(1233,3481969),(1234,1585317101915709472),(1235,1441220604195176480),(1237,15906513068),(1239,14295900304),(1240,3383659),(1241,579410950266148948882554740762),(1242,792727553399988360),(1250,270241818984316942),(1251,14942425704639981224002),(1254,15772434587),(1256,129206173704365),(1257,1058466322848465038),(1258,15772434575),(1259,1058448728581857422),(1260,11585037196439035723823),(1261,3481963),(1263,96218677321870),(1264,96218408771726),(1265,119860592590929),(1266,3416427),(1267,1711436585058926652),(1268,1035946125889749142),(1269,972895730905194646),(1271,202318528995408),(1272,1040449725315760270),(1273,8412710711340798935190),(1274,8412710711340798976150),(1279,129204361674894),(1282,87971601793169),(1285,119311374598343),(1286,50583440949280),(1287,113812742299790),(1288,3023201),(1290,563007133395148832),(1292,1058466322915647686),(1293,6715263390866586460175),(1297,120410617782426),(1300,124807925784691),(1301,27808651491856696322809878),(1302,127007620407462),(1303,14765744338),(1304,113813011087505),(1305,986391685037965471),(1306,73752592532275843088703636),(1307,15771983918),(1308,1630371791766306890),(1311,1026924631440031901),(1315,3246987262537337356302),(1318,1040449725517127830),(1319,1558314196654440474),(1320,13960339611),(1321,3394610785512126373919),(1323,1058472370632253585),(1325,986402131606118542),(1327,1058470170870636714),(1332,3246987288378746650656),(1333,113810125070481),(1335,59379533742097),(1336,3246987262537337356310),(1343,1044962122311327951),(1344,1558330689396105298),(1345,1585335794150318160),(1346,129206509420686),(1348,1040450275608510671),(1350,113813011087519),(1351,57180510879776),(1352,67797402372312751034125638329254379586),(1353,824246703410585742),(1354,3394610784961363705887),(1355,827009236169709322316370542671),(1356,1053929182612791326),(1358,1035946125620305943),(1361,129206509420689),(1363,24697970768),(1364,59379802570784),(1365,24696946767),(1366,8486331036855090659496),(1367,190771442090016),(1368,51684936361685031042932753),(1369,8412701696994047139994),(1370,113260167282749),(1372,3246987288378477903886),(1373,175925551693849),(1376,1914098568290648138),(1377,1026919682966675601),(1378,127008023118031),(1379,13356005718149586182223),(1380,134155989614649),(1381,32040223946947669793529928),(1383,24696913999),(1385,8117288054694580748433),(1386,24181431311140196295327761),(1392,37782879880570134554337340),(1393,1445706064028385306),(1394,129207784571087),(1396,1288112508703596558),(1397,2213861508018545573910),(1399,8117414155484147163281),(1404,1441254696505524256),(1406,175930249535520),(1407,103916131229862),(1408,1657393389530579024),(1411,12214255649),(1414,113810125045910),(1415,50033685127197),(1417,563008783467905056),(1419,113808983597131),(1420,2744641),(1424,1711436585663029340),(1425,118761684885575),(1426,968387731620356250),(1428,1558361475721682970),(1430,127008761372873),(1432,1040450275608436886),(1434,972895730301067417),(1436,827043686533867342118183862342),(1444,129207382007967),(1445,129207382007995),(1450,3394561215127013769238),(1451,6775032974612055878588697816588302),(1452,129205234262173),(1454,562999987106439200),(1455,202318528970829),(1456,123615100291544634567647238),(1458,534854176828936409132123234440),(1459,1026942225773822109),(1460,454634856505781752285016908601761049657410),(1461,113261912137782),(1462,134704335896755),(1463,125358889951436),(1465,8560329705972183711912),(1467,193528609767456),(1468,233654610387024),(1470,12323397936969086001226),(1471,14020966716625668972576),(1472,127008023060630),(1473,64987511112381206024683534),(1474,125358889861273),(1475,65288746528717261354746001),(1477,11812519982),(1478,106397794942985758702829582),(1479,15938378736838400802830),(1481,819740902477504566),(1482,15436529779),(1483,1058448728716075162),(1485,562999986569568288),(1491,562982391833165850),(1492,563008782662598688),(1494,122407096840658888262115334),(1495,1441184319908610073),(1496,1058459725644292241),(1497,102816485294234),(1499,1058449279075868826),(1500,562999986569568273),(1501,113813011087535),(1502,119861331804371),(1503,1035927981598785678),(1512,21476384800),(1514,270248416054083610),(1516,103915862761628),(1517,8412701700842472407194),(1523,563008782662590496),(1524,1040432681274695830),(1527,1040455772025569454),(1529,15906611372),(1530,1040455773166624934),(1531,8412701699742960402574),(1533,8523413693780991590574),(1536,11031603344631304355874),(1537,86441553765684210439553055),(1541,9003047054645235482792),(1542,1067464173972308110),(1544,6899884008966593970190),(1551,128108541386920),(1552,927828394320977935),(1553,126457663111246),(1555,126458199785502),(1556,15772434541),(1557,15436791990),(1559,7600896314770914394139),(1562,126454440845342),(1563,126456052301854),(1565,15436529788),(1566,183623744045070),(1567,126457662333006),(1568,134154445988024),(1569,19949416053143706691321862),(1571,837768498281513018),(1572,986391134678106271),(1573,96768768688283),(1578,1040455773099507878),(1580,102816753819818),(1581,101716571013289),(1582,121510666354899),(1583,842269349196808334),(1584,14631010397),(1587,12322906976431257542726),(1588,12322906976431257542670),(1589,986391685037899935),(1590,103366643679391),(1591,127008760971369),(1592,7969961829223346978968),(1593,129207382007965),(1594,8670960626968637456412),(1597,100066162270238),(1599,126454441336862),(1602,13355929156955920621615),(1603,119857371389982),(1609,15436791932),(1611,1053925882802675799),(1613,968374536943952026),(1614,11812593830),(1616,1058472916629209118),(1617,129204831371294),(1618,968376736504078478),(1621,31738066279019207557824551),(1622,109412682432649),(1623,10604380193),(1625,7600878300365559554063),(1626,193519952715808),(1627,50582904070173),(1634,968376734893449369),(1635,270241818246037521),(1637,4612167954170353516576),(1640,11812593819),(1641,199569749925967),(1642,824246703410593945),(1643,1053967119656853683),(1645,1058472370632253582),(1646,8634098664021563957402),(1647,129206173646957),(1650,127006881996969),(1652,124806650757288),(1653,8412557571359201657000),(1656,113811198918825),(1660,4612167947022252638237),(1661,123615100178952994213257234),(1663,129207314825403),(1664,68915671624569631903293594),(1665,842273747780321437),(1668,1360130521329647633),(1672,1040432681274720431),(1674,1040418382992457758),(1675,414379547920957465),(1676,124806986391724),(1688,27505239323725785829990414),(1689,1035926881885814886),(1690,103366643802269),(1694,12322780866295170981919),(1700,96768164479022),(1701,197919140020263),(1702,2914797253721464234006),(1704,252227419736555537),(1707,1067481765285863566),(1709,32342123247850964247633937),(1711,103366643785885),(1712,842268248410013742),(1714,13825605713),(1716,1002758937318736161087940681743),(1717,91284894117785883076034598),(1719,100065759387672),(1725,10551893420373096783894),(1726,824254950418817166),(1729,19261128784),(1730,129758144454826),(1732,59379802562592),(1733,486445940535320608),(1734,57180779307040),(1735,12765709907790410670106),(1736,119856431865872),(1739,50582836936736),(1740,126456052187152),(1741,563000536325160989),(1743,193528878202912),(1744,309517351944682983435171766286),(1746,126456320933946),(1748,113261912186958),(1752,584374197137547170308611612812),(1753,66196547657538609962229900),(1754,4612095893826194112543),(1755,2914842299064593416223),(1756,166029410197518),(1758,7674566196924947480712),(1761,1053955570891857998),(1764,7859141725703172726934),(1766,62871558931740610635374734),(1768,128657491050589),(1771,1026919682966642856),(1772,7600896314764337471503),(1773,70729023284813556634222606),(1774,128658296430698),(1775,1288061931101593622),(1777,10604445729),(1779,113260167405646),(1780,117657945735257),(1784,128656685768782),(1785,14020579451587936239676),(1788,8154384211972057055372),(1790,981886981669904411),(1792,708167595791243854139286085654),(1796,1053944575707963435),(1798,1058459723429658766),(1799,1040450275608486038),(1801,15436054643),(1805,13614161041145035350030),(1806,202318528995345),(1809,128658297241706),(1811,1053959970750283865),(1814,968374535937319057),(1815,8523422700980246143126),(1818,118209782218911),(1820,1058472370632253615),(1822,119856431865937),(1824,118208171581473),(1825,32342123337929554871451679),(1833,15772278959),(1834,235851150385184),(1838,6752224488540732620824),(1839,56825306493165181198278796),(1840,10604478497),(1841,113260301500449),(1842,126454441230369),(1843,62871558931738411075223692),(1847,824246153520562329),(1849,126457663250569),(1850,1414162721406165018),(1851,126458200187035),(1852,10201727009),(1854,932333094467453073),(1855,102814941667361),(1856,95662813470735),(1859,120410416078998),(1861,544757697290793402271590973580),(1862,120960977576123),(1863,129206576603295),(1865,990912328639266987),(1866,130297497092128),(1874,1414215499172503602),(1875,65289816399338940839149704),(1876,1040432130646196270),(1879,114856586921469712085499964),(1880,1032512722968162813316231036954),(1882,12765561280206010277919),(1885,126458468417626),(1886,563008781253271599),(1889,128658296979562),(1891,113259361976353),(1892,194072191393824),(1893,70729761069014711246741536),(1894,119857371365409),(1895,128653464518689),(1896,1715940181464776736),(1904,190771442155600),(1906,118208171581593),(1907,100615985537177),(1909,228704593240096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37f21e5c88d0bad 0x188c0ad84ab0992 0x1c4449f88b9123e 0x14fc182858d0e36) (w 0x8bc15e83cb14fe 0xff423b841b016e 0x378c217850708aa 0x2c1fc88b30822)) (q (w 0x1a40bd839b019e 0xec1dd83b902f2 0x5e603581c10072 0x5ee1dc81bb07f5) (w 0x32bc0218a0f0295 0x706730816f0376 0x8be01780390295 0x317421a84570381))) (q (q (w 0xaf42d6417b82f6 0xaee15d85d68383 0x26241308cf1183e 0x11541a38bbd131a) (w 0xd401d8179086a 0x1e3c1048e748797 0x25e425888451006 0x10f40878633124a)) (q (w 0xc1c66383c087eb 0xfd41178151033a 0xbc01c83cb002e 0x106c05b839b0776) (w 0x317400580d502f6 0x5e4116843508ae 0x2164c880848783 0x5e421a89af0cbd)))) (q (q (q (w 0x13c21e0c3c11462 0xe421e5c65f07fa 0x24bc374439180d6 0x1e0c25f84c30796) (w 0x2c0bd80b70772 0xbd20bcc3c102f2 0x2d9c0bdc5ff01d6 0x20221e0c06b06ca)) (q (w 0xf021e5c85f15fa 0x170434183cb1196 0xcc0af801710e6 0xee4028806900ea) (w 0x12d41dc8bf70146 0x21c65743c180d6 0x39843fc83850716 0xf0603583c102de))) (q (q (w 0x5ea042c6490109 0x170404285b91196 0x39840ad88730d06 0xc401b8127002e) (w 0xf0425f810903a6 0x28c1dc83e70862 0x8b405185bd00d6 0x5e423d800b016e)) (q (w 0x5ee0ce8ad2810b 0x4240bd813f0879 0x4fa1e0c3e702b6 0x2a9c2eb43cb87ce) (w 0xfd652883fd05be 0x200c137879f05dd 0x318429684ad0b5a 0x5ec08782df0bae))))) (q (q (q (q (w 0xf0449c83cb07ea 0x115422b841b0306 0x10ec21a834706de 0xf021facbbd18ba) (w 0x1b5c45c83c18306 0x10ec21a845707ea 0x18e41e043f598ba 0x115c62e83f50cee)) (q (w 0x12421e0c4350876 0x1241248873060e 0x6840e185811c02 0x444572801704d2) (w 0x152c4c6887f020e 0x175c4d781ff0a5a 0xf0465783cb05be 0xd2c22b845506de))) (q (q (w 0x2ef421a843b068e 0x35400580b7010a 0x2e035817908f6 0x3644278404981b2) (w 0x10bc23d8324810b 0x57a0bcc06b0092 0x14045f741ff9b06 0x265c61b42498ade)) (q (w 0xd4462082c9195e 0x27542b6859f07b6 0x10bc32f80330776 0x2dc03580510492) (w 0x1240bc847b0016 0x5e6024847b150a 0x1d0c4d78ac51729 0x11dc23d81790016)))) (q (q (q (w 0x16fc3fd41798092 0x11ec55181788493 0x6dc4d541798092 0x14142b68a2d03b2) (w 0x192c1cb80330ce6 0x1ac50c89d3076e 0x11ec00581790866 0x2fd45ca41798092)) (q (w 0x2c5dd84b684d3 0x124219850708f6 0x30da192c3b902f2 0xc14384436f8016) (w 0xe3c53f85a5195e 0x27c4089803b0072 0x10bc45983fd0a36 0x7c42eb439780d6))) (q (q (w 0x279a1e0c1d90a5e 0x321c3db88c305fa 0x14fc2c68713128e 0x16942cf83c10a76) (w 0x1d4019801717f6 0xc941cb80510062 0xff40bc87b30016 0xdbc23d84771162)) (q (w 0xdbe0058c7b0092 0xe5e4248311101d 0x16fc3f783110fcd 0x20ec5fd81de8797) (w 0x77c73083ca83bf 0xfec1cd803902f6 0x34c32f89af00d2 0xdbc005841b016e)))))) (q (q (q (q (q (w 0x114c22b81790a0e 0x12423b847b0e86 0x8bc73041df864a 0x77c13443cb82de) (w 0x5e4024800b0a0e 0x7bc00881c283bf 0x1d44cf8c5f0532 0x9a603588b1024a)) (q (w 0x167c1e089650531 0x22c41348bfb0b4a 0x34c092817b04d3 0x12423b847b03be) (w 0x10340ff43c18016 0x5c02b8c3b0ae6 0xf046cc88a91d86 0x5e405b812502f6))) (q (q (w 0x7fe00580d306de 0x318443986dd0bc9 0x5c6cc805702be 0x169418243c19152) (w 0xa3401d838f14fe 0xfd6458851b07f6 0x2fec47785a505f9 0xfd402880750066)) (q (w 0xbf40188a0e85fb 0x2dc0ff83810782 0x10bc1b7832508ee 0x2c024847b03be) (w 0x2d4150896283ff 0x9a205ac42f1332 0x331c6cc4269824a 0xc0a150c017060e)))) (q (q (q (w 0x22a4150814f005a 0x21a134c12504d2 0x3bc05a82691166 0x11dc05b81ff01da) (w 0x77c217836f08f6 0x1ac00580d30092 0x67473388ac816b 0x22cc03483910086)) (q (w 0xf6426f40ed80d6 0x1a420ffc42f07f2 0x9a603588b1145a 0x71413485e51b31) (w 0x5c43986dd11d2 0x7fc028807502be 0x3b6261842f01da 0x13841d783d907e5))) (q (q (w 0xc9405b80b501da 0x11ec0ef842f06de 0x2d600580d30092 0x3b66d286d11d75) (w 0x12ac00b839b1775 0x1b7445c891f1c02 0x37f20ffc4f10dd2 0x13c45aa86e316f2)) (q (w 0xff445981ff108a 0x10bc20d80ed1162 0x2f9c42440ed80d6 0x2d442281ff9006) (w 0x78a134c179064a 0x27c40288251038a 0x2eec00b84c91876 0x18dc1cd89a3126a))))) (q (q (q (q (w 0x203a0f1c87d0622 0x106c13481e30992 0xdbc0ef80b501da 0x12423d8179064a) (w 0x30ea0f1c0b70016 0xff45628ebb0992 0x77c05a80ed03c6 0x11ec0bc832506de)) (q (w 0x2d605b800b0092 0xebc0178e6706a1 0x1ac45980690722 0x5e604d8da481db) (w 0x2d40b780ed195d 0x10bc23d800b01a6 0x1c5a024c04903be 0x16fc38b40b58b8a))) (q (q (w 0x12406880a283bf 0x10dc0eb82d483c7 0x9a603b895304be 0x1ac21a83b917ed) (w 0xd2c105898c8543 0x5a413482a1068e 0x1dc0b9822d03a6 0x1a7a0b9c04901a2)) (q (w 0xff4196868b1206 0x8b40f1879f030a 0x22cc21880cb01a2 0x16f4035804907c6) (w 0x4b4150426983c6 0x34413489af086a 0x9a602480730092 0xa86279894508e5)))) (q (q (q (w 0x1dac3b984fb0ef9 0xb562458e271002 0xbf63b5877309f5 0x13bc6308bd102a1) (w 0x1b1c36088850dba 0x115c0b782d508e6 0x10d462e8169005e 0xf2452883f706a6)) (q (w 0x32c20d80b707f2 0x8b4039801703c6 0x1241348e8f01a2 0xd4c150417382e6) (w 0x25cc105895c83c7 0x82e53f8bfb071e 0x7660ec81f11881 0x277c00882e51881))) (q (q (w 0xa342c381d912e6 0x82c283859f085e 0x1cc28d8ac50532 0x284428f41d980d6) (w 0x366461d81f193de 0xfe403583fd1166 0x3b0c75d8b95085e 0xe41d7803b03b2)) (q (w 0x11ec03983b90776 0x35c0b9804908ee 0x2d405141d982e6 0x7640668173016b) (w 0x18d461541d98092 0x12423d80b48417 0x1240ec8a8d02e6 0x22b422b822e83b3))))))) (q (q (q (q (q (q (w 0x39e40c284110b0e 0x11ec1fd83f905b6 0x7640b7817301ae 0x8b6035804900e6) (w 0x12411680cd0c25 0x1260b981d9160e 0x30ec0ecc40d03e1 0x7c67618ebb1b32)) (q (w 0x1ac23c84951155 0x1f9c09d87fa845b 0x8be3d08b070fde 0x152123c02d048d) (w 0x37e40a742698872 0x1374134404b8096 0x1ac1a842698696 0xa660358498851b))) (q (q (w 0x22aa150c06b13e9 0x1ac0e142d580d6 0xb960358b6e8387 0x2d9a192c06b10d9) (w 0x1ac5c2435180d6 0xe0603588ea86df 0x2fda1c7c06b17b5 0x1ac3b2439180d6)) (q (w 0xf260358cea8783 0x27ca1fac06b1a01 0x1ac464441180d6 0x10f60358e2e8877) (w 0x2462225c06b1565 0x1ac494445180d6 0x66035801888ab 0x28fa14bc06b052d)))) (q (q (q (w 0x1ac6eb445f80d6 0x11e603588b288ef 0x1b2224ac06b0c95 0x1ac113449980d6) (w 0x12860358672844f 0x18ba25ac06b0d89 0x1ac1cc44b780d6 0x138603587f88733)) (q (w 0x116a284c06b0b71 0x1ac2e4445b80d6 0x1456035866a8a27 0x59228bc06b1585) (w 0x2bc0a4406b80d6 0x179430386e882cb 0x1f2440d84bf0986 0x10228cc181109e))) (q (q (w 0x18e403e815d026e 0x198413540418c2e 0x190c30786f70082 0x143c2bb85750d36) (w 0xdfc223858b0b1a 0x27412e8008826f 0x57403f81a70026 0x1864449825102be)) (q (w 0x4dc38d893f1172 0x73a09bc4e509e2 0x17bc32685230566 0x69c009809d03ca) (w 0x57c0ae807f0b1a 0x22e430c89a304a2 0x4dc37486e3127e 0x104300801c8027))))) (q (q (q (q (w 0x163411981ed01ba 0x57c27284f10b16 0x240c388807d00fe 0x198444786170c72) (w 0x243008040803b 0x57c27284f101ba 0x32aa004c6391206 0x1634291832f0556)) (q (w 0xce419d868b0e32 0x2403f4041867a 0x21c410380410c2e 0xc19c801d04a2) (w 0xe02880130676 0x80c1048af90ff9 0x1a0c0ae81090ac2 0x198444789e50c72))) (q (q (w 0x2619b83330cb6 0x162415985231955 0x26c445c871102be 0x207c2b98a390e0e) (w 0xcdc199800904a2 0x2619e83390676 0x4e54480491c1d 0x1714409401d85ca)) (q (w 0xcd419986048083 0xcd4199811c80fb 0xa8405b8b5480ff 0x12c41a187a481bb) (w 0x47619a833300fa 0x1e9209bc5c31031 0x5bc63681cf8306 0x81c18b822483cb)))) (q (q (q (w 0x14f4388832d065e 0x15cc38389b1110a 0x1efc19b83331472 0x79440f81ed8b86) (w 0x1ccc27489ee83cb 0x28e40f689b10e22 0xccc0f28307103e 0x88c1ea41e5866e)) (q (w 0x204c30d877b051a 0x4dc40d85010b8a 0x4de3e981e50b7e 0x4dc3fe8ebd103d) (w 0x80c1ea41e58fa6 0x207c3bd82af051a 0x79440d861b0a02 0x1f4c15381790b7e))) (q (q (w 0x10602081370ffa 0x2fea09bc5010929 0x14042e841e58a02 0x204440d801306d2) (w 0x1ad44ed886b1472 0xcc440f807f0da6 0x204c2df83370666 0x7b62e188190b8a)) (q (w 0x8ce28084250f31 0x4c0378a5b05c9 0x21ac70e88110e9a 0x1c144d889110e22) (w 0x207c119881b1472 0xccc19881ed102a 0x204c2df82a7066e 0x1042e188190b8a)))))) (q (q (q (q (q (w 0x8241868bd48083 0x49c73087fd0f12 0x206c084812d0262 0x39f472e8e6e83db) (w 0x73c3a687890ed6 0x38740b7818d0326 0x26c44428711065a 0xccc1878a390e0e)) (q (w 0x207c02087e9066e 0x4fc3fe81371036 0x206402087e91022 0x207a09bc8130b82) (w 0x279419b81939472 0xcc4199886b0d66 0x97621889688467 0x1cd4135c3bd0475))) (q (q (w 0x206c150c5010dd6 0x170440c81370466 0x4de02087e91026 0x1d0428086eb04d5) (w 0x8ce02087e90866 0x1e943fe8ddf0f11 0x2dc0688737101a 0x1043f4843313d2)) (q (w 0x64e0c9881a84d7 0xf9c09b833704d6 0x1acc4f286b91172 0x9ae198833310d6) (w 0xcdc13582330325 0x21ac35989e5026e 0x372119c3310666 0x294406ec4c307fa)))) (q (q (q (w 0x42409687a50306 0x4dc21988a50a4a 0x1f4a135c2331022 0x398406e831903da) (w 0x4b401581270f4a 0xee451786e70212 0x10cc119881104d6 0x34447340dd826e)) (q (w 0x7b62618a2e826f 0x8ce03f84c9155d 0x9ae19a833304e5 0x9ce03f84c91dc1) (w 0xcc4201855d0d2d 0x8ca157c76b0666 0x4fc40f84030aba 0xa0c06e881511f6))) (q (q (w 0x9ca119c0410fd2 0x21ac20184c90a9e 0xccc198813f103e 0x1043f480dd102a) (w 0x1902119c2331026 0x73c1ae42738a02 0x84c0e143438f4a 0x1bac39a80751312)) (q (w 0x25aa212c0410fd2 0x9fc2d0847300d6 0x2fa468886c3016e 0x84c2b08d190e02) (w 0xcc403a89890406 0x206419a83370666 0x109402087e90b82 0x170440c82731036))))) (q (q (q (q (w 0x15cc40f42739026 0x1c441268cab0b12 0x158438389b1127e 0xcec19b83330412) (w 0x8cc3fe833d0672 0xeec11d433b8082 0xcf628087350dd6 0x9cc3e9833b1036)) (q (w 0x1fa440985c11032 0x207a139c8110082 0xff423c874d1772 0x1ff406e881507ee) (w 0xd0a19dc8110466 0xcd4199805100e6 0x8cc3fe80dd102a 0x2dc18843439022))) (q (q (w 0x1a8423f87a5039e 0xcd4199842f0926 0x8cc3fe80410fd2 0xcea0e7c0dd102a) (w 0x73c40883430776 0x235c3d241cf84e6 0x19c4258807d0212 0x8242b083430e0a)) (q (w 0xcdc19981cf1036 0x205411987fd066a 0x1043f4827301ba 0x19c42158788839f) (w 0x4744b7810902de 0x1ff40688c9b02d6 0x204406e88150466 0x47602087e904e6)))) (q (q (q (w 0x394c19b83330325 0x1e9403e86d313b6 0x205411987fd023a 0x73c3e9881101ba) (w 0x20440e787d300ea 0x64e3128988823b 0x1f436986b510d5 0x37440a83330662)) (q (w 0x1f608e82330ffa 0xabc0cb80cb02c5 0x4243c488d71026 0x1acc4bc84b1079a) (w 0xcd4199833110d6 0x37440a82330ffa 0x1fa403e87a5023a 0x1fc40f407d8082))) (q (q (w 0x1441f886b312f2 0x37440a811d00fa 0x1f4a03ec3330662 0x29a42428c9b09fe) (w 0x5bc0cc874d080a 0xcc446b816700a2 0x1043f480d10666 0x121427240dd823e)) (q (w 0x1ba42dd88190026 0x204403b87d30152 0x235c028807d01ba 0x59c0cc874d02de) (w 0x1043f480d1023e 0x4762de881281bb 0x1f206ec07d01ba 0x14465241638b7a)))))))) (q (q (q (q (q (q (q (w 0xcc443586b90152 0x1043f480d10666 0xcb20e7c22b0fa6 0x1ff4186886b1632) (w 0xccc1988811039e 0x1e240c681631026 0x16ec40c843d01ba 0x58c40980d100fa)) (q (w 0x206206ec0410fd2 0x4720c6c07d0b76 0xd7405b80510702 0x1f419a83330622) (w 0x63406e87a50306 0x24c407e84a0839f 0x16f4409801313e2 0x20541db818d00fa))) (q (q (w 0x112a07ec7fd039e 0x20543c48b81077a 0xd744098109021a 0x1842de80b70e5a) (w 0x1ff407e881104f2 0x1f419a83330662 0x63406e87a50306 0x34f403084ec81fb)) (q (w 0x1e940c183330662 0x73e02087e901ba 0x8ce00983251261 0x1fa425f827390f2) (w 0x204409883b70082 0xabe07e818d039e 0xc3600982b71499 0x204408e818d00fa)))) (q (q (q (w 0x47603e82af039e 0x22e44198d7b1021 0x16f436b83fd1026 0x1f4264807f04d6) (w 0x63406e87a50306 0x9e203fc11d016e 0x1e940c183330662 0x1fc40f41cf81ba)) (q (w 0xedc13988a480ff 0x20440b9807f102a 0x3f408e80b7039e 0x1fe0c680410fd2) (w 0x197c29f83fd151d 0x4c1b48a7f090a 0x1e940c181631026 0x1fc283818d01ba))) (q (q (w 0x60c00440fd80fa 0x204403080dd0f4a 0x1e9403f881b01fa 0x1c442c6400981ba) (w 0x2044435840312ea 0xcc42de881306d2 0x23b429f81fd0666 0x1fa403e85510a0e)) (q (w 0x63400487d30082 0x1d41f8881080ff 0xcc4110898900a2 0x1ae402087e90666) (w 0x206c0c680090fa6 0xcc443540fd80fe 0xcfc567411d8666 0xcb4185832f0516))))) (q (q (q (q (w 0x97c3fe823f08ee 0x1efc0288989117a 0x146c3d281830672 0x3f4442807f1036) (w 0x75c08e89750e22 0x37400487d3031a 0x1fe03e80410fd2 0x2dc08ec5e317d1)) (q (w 0x1e940c1807f02be 0x1f4c02087e901ba 0x22e4442818d0012 0x60c08e407f81fa) (w 0x243e980dd0f4a 0x221402087e9031a 0x14403c411d81fa 0x2dc0b1815f1026))) (q (q (w 0x22e403f8811023a 0x243e981d701fa 0x3743d2818300fa 0x260c680410fd2) (w 0x33ea020c4e7145d 0x114203cc0090172 0xdd42a9407d831e 0x39c523809d002a)) (q (w 0x2420180610536 0x1fe2e18b06802b 0x77204ec42d0519 0x70a06ec8bd0cce) (w 0x87c3338c5f1766 0x4760cc8e2c81fb 0x58e26f84530821 0x257a0b9c92702b5)))) (q (q (q (w 0x1714583418d8a96 0x6543a385e4831f 0xa3422d8b308333 0x87e217847e839f) (w 0x10a20e7c45b039e 0x70a11fcd651842 0x9ae28086eb0e6a 0x7cc0b68091047d)) (q (w 0x27340e1818d03de 0x142a0c6c50113aa 0x5b41a08e610f3e 0x16dc5b985a90a7e) (w 0xf6c135818d0372 0x21dc2b480170ae2 0x88410d82230702 0x27344ea802d076a))) (q (q (w 0x63628081cf07aa 0x240af8d6902b5 0x7be35c8b8c839f 0xe320f9c47911ed) (w 0xfec1f9847d00d2 0x9ae24d8012847f 0x88c465850114bd 0x3d611180f484e7)) (q (w 0x269a145c24b1141 0x5a14dc4c9120e 0x2433242af9a22 0xc9600485f08623) (w 0x1a52198c00909b1 0x2434c43338012 0xcde0048958866b 0x190a19cc0090d35)))))) (q (q (q (q (q (w 0x242f4433b8012 0xa4e00482928683 0x2eb21a1c00916d1 0x245b0435d8012) (w 0xede0048c42871b 0x271a0e6c0090399 0x2427c43cd8012 0xfc600484fa87b7)) (q (w 0x2a4204cc0090131 0x243eb44058012 0x10ae0048558884b 0x14a071c00901c5) (w 0x2416540538012 0x7a600481e88597 0x100221ec0090d95 0x2400344018012))) (q (q (w 0x114e004854c800f 0x24ea004c00901c1 0xa9c0bc40e1824a 0x43e0aa810e82f3) (w 0x39fa22dc1551cc1 0x60432244738256 0x30e06180a28303 0x4b474380490981)) (q (w 0x62442d44a18772 0x192466d89910eae 0x4241f388090f2a 0x74c00b8031024e) (w 0x56c54c82f48313 0x21cc48184f308d6 0xcb439086830d16 0xff43cf80a3002e)))) (q (q (q (w 0x62446583f70a12 0x42405183b90b82 0x49c7308031006e 0xf9c09f84a10862) (w 0x37320c4c43303a6 0x32bc6f181bb08f2 0xbd60b78e6109c2 0x1832258c3b90721)) (q (w 0x225c1b283f307fa 0xfce00b83e7027e 0xfcc41088e51141 0x1b9c258805100ea) (w 0x10c417a84c30016 0x12841dc84bf0982 0x14643ac400b868a 0x38244478b1311a6))) (q (q (w 0x1a419689c50d06 0xee425f84c300a2 0xf7c3728391002e 0x1384146898d0f3e) (w 0xf9c09f800b071e 0x130421882f50dce 0x2e25083b9097e 0x2c01883b910dd)) (q (w 0x203c589880a85eb 0x6242aa8a2e871f 0x27441e843f38016 0x33c0cf8e0d0ea2) (w 0x1c9c2818cdb0822 0xc401b83f3051a 0x49c51782f50772 0x67e250800b0312))))) (q (q (q (q (w 0xf4617788990921 0x130c7308109071e 0x9bc01b88cb0f3e 0xf64146845d0b56) (w 0xee4018819f07ee 0x4fc0938a2f05ea 0x2c0c484a107ce 0x24cc4f883868017)) (q (w 0x2c1dc87a317aa 0x62609680310212 0x1d2c5ea8977070d 0x42400583b908de) (w 0x6263cf81890062 0x67e6ee8be710bd 0x394c1fe841f0b76 0x62400b89890632))) (q (q (w 0xac01880370016 0x8c2dd81868057 0x220c4c4886f051a 0xdc084800b0772) (w 0x2e9c42f40238062 0x28c4f883871012 0x4241dc85bd0b76 0x8c00b800b0062)) (q (w 0x8e0968e610056 0x28c015c233097d 0xee44e285bd070e 0x14403a80170016) (w 0x12c43cf80230c8e 0x1d41c840238046 0x61e01181270772 0x14541a28363047d)))) (q (q (q (w 0x1243e841898772 0x2c41b800b0312 0xac305800a8313 0x8c09381870312) (w 0x2c4c70940238772 0x6ec18183071bba 0x130c25083910066 0x2c47a82330ac6)) (q (w 0x8c09883b9097e 0x27c401b8bbe8017 0x8e00580750772 0x2c4f88b950dcd) (w 0x8e03a83b90046 0x30422c815b0cb9 0x172c2e68873020a 0x62c3cf832d0d06))) (q (q (w 0x4414285a90342 0x11e41ec80250aca 0xfdc1fe886f051a 0x36409881270212) (w 0x33444ef800b025a 0xdc1308533092a 0x1d401188b71776 0x56c49e40258772)) (q (w 0xcb434188730182 0xac1b780fe8057 0x22428b8e610f3e 0x941a589af0402) (w 0x364098810907ee 0x3344093800b025a 0x8e1dc80750046 0x1fdc3f38be70ff5))))))) (q (q (q (q (q (q (w 0x1e140bb87fa804b 0xe42015c7f70fce 0x8e1dc80750046 0x2263db80eb0efd) (w 0x2c1a06cc5e50e91 0x1cc0dd40eb8b7e 0x8cc5ca40ff8962 0x2c1dc86e7097e)) (q (w 0xe206800282ef 0x29e3a480a70fcd 0x17143a480030fed 0x12c40348023002e) (w 0x5dc00580a301fe 0x2c2588073127a 0x232c105400382ee 0x5dc26087cb0006))) (q (q (w 0x2c1dc84b10066 0x14140bc83148007 0xc4005849519b6 0x30aa07fc0030262) (w 0x140c0bbcb950f32 0xc098800b01fe 0x28bc26189b281ff 0x142405341878862)) (q (w 0x5c2e287e7030e 0x4c409381090046 0xc44f880a3025a 0xdc1dc88cb0016) (w 0x28c2de80ff0006 0xc01880ff13e2 0x170405140038772 0x8e0c187b68017)))) (q (q (q (w 0x1632053c4330979 0x112a07fce1b122a 0x4242954187824e 0x18414182c91822) (w 0x24220c4c80f027e 0x62445d8887016e 0x5c407813f00c2 0x62e141801a8313)) (q (w 0x1444eb8e81027d 0x21cc0c587b702ba 0x8f4084832b0d06 0x864210893b060e) (w 0x62617381888317 0xc1c49d810909e9 0xb0448580b7043a 0x3a2105c1890506))) (q (q (w 0xbe44f488490e3a 0x247c39c8943107a 0x2bac34180b7017e 0x24ec18381090656) (w 0x1df4108818b05fe 0xb6416f82dd12b6 0xa0c1f3820b0592 0x1c3a074c13f0312)) (q (w 0xa0c48583230256 0x1edc16c82dd12b6 0x228c00b418981d2 0x4ac1828203043a) (w 0x221c48581c5060e 0xa0c07487b70312 0x5bc141896681d3 0x3a607481830f6e))))) (q (q (q (q (w 0x1e7a0c4c3350df1 0x9b20c5c12b023e 0x19e11089d100ce 0x222a105c2cb0a51) (w 0x60c3d142118a02 0xb8c1b781068433 0x8fe674823a820f 0x9b605782d70549)) (q (w 0x362a152c403053d 0x245c46642d78ae6 0x8846c242e38992 0x1c46068bf285eb) (w 0x2d2417a83bd025a 0xa3c1be833e80e3 0x1b74196832f196a 0xa545f442f98d06))) (q (q (w 0x57c06f832e852b 0xbe217fc8851172 0xcb42c6858b0462 0xd8443980010d06) (w 0xcdc253868f02ba 0xfbc1f689a509e2 0xbfc35c86e90e36 0x6201848f091a)) (q (w 0x1c6c63380e30b15 0x21f418f40e38d72 0xcb419782d101be 0x8c607188851172) (w 0x4542c6893902b5 0x6c403c83250a8e 0x1bdc1b08231035e 0xb2c19d868f0cfe)))) (q (q (q (w 0x132426584c708a6 0x17c201848f091a 0x24841ce41af8002 0x2ec00441b189e2) (w 0xbfe02986e88463 0x4a18cc3410c41 0xa32116c381045a 0xecc225431f86ce)) (q (w 0x120415b8482866b 0x6560ca8756856f 0x11da1b0c5c31cc9 0xdbe12f826103ee) (w 0x2e021c3c6d91cc1 0x16fc7328b07019e 0xc09388770b76 0xe1c7308de306a2))) (q (q (w 0x53c057817c870f 0x12cc1c8c04302f6 0x84047808d070a 0xecc6d98299051a) (w 0x378c0b78043006a 0xe1c0938caf1cc2 0x3ac21d43879cc2 0x23a1cec0cd1cde)) (q (w 0x140c4608455072a 0x203426d84dd06a2 0x2c1c2df80a70f32 0x39e471680650086) (w 0xe561c3816f073a 0x61431580cd01ed 0x4b41c3816f072a 0x11e41fb40f7870e)))))) (q (q (q (q (q (w 0xe560b7867c870f 0xe521cec4850025 0x321c25543959c82 0xe8c35989790e16) (w 0xd2c20943b398ce 0x3b3c1dcc18d0872 0x3b3410c83fd0766 0xdb41a98e6301ee)) (q (w 0xe546f180cf070a 0x126c23f43f38836 0xe546f180cf07e6 0x104624d8de287e7) (w 0x2c1c23d85bf0421 0xfce1c2836d07e6 0xdb41f983b908fd 0xe5407b8411070a))) (q (q (w 0x363c25289e6870b 0xecc3598979128e 0xc3c1c28ecf18ce 0x3b3410c83fd0046) (w 0xd4c1ca8e6301ee 0xee61ca8410870b 0x16fc1f9c42f08f9 0x321c5708d148827)) (q (w 0x5e4011830f0306 0x398c07b8ecd0e86 0x8646f18b35160e 0xe541dc847d0836) (w 0x2cd45838413070a 0xe546f183850772 0x33c04d8b068307 0x4c23c821909a2)))) (q (q (q (w 0x32bc6f1840f0532 0x39942dd8183072a 0x32bc20782990026 0x26e1ca81831bc6) (w 0x10bc0c1c5b50b55 0xee6024847c870b 0x24a209c06f002d 0x4cc0bd817d0062)) (q (w 0x33c03f417b8086 0x23c018839080ff 0x1202210c043012e 0x39940dd836d00fe) (w 0x398421080210936 0x5bc04d8caf1bc6 0x99c0bd407f872a 0x12040ee80ef04c2))) (q (q (w 0x294401b836d166a 0x8403f80930722 0x126c07b8421003e 0x32bc73080431bc6) (w 0x1fe1ca816f0136 0x7c22e80fb1815 0x22d4043828d02c6 0x3dc03f89370282)) (q (w 0x378c24d8caf1cc2 0x1fe1ca816f0136 0xb7c4ab83890fbd 0x2c1c043c0cf166a) (w 0x4c02a80fb8b7e 0xfca0a0c07f01ee 0x355c1f24163946a 0xa740808163051a))))) (q (q (q (q (w 0x8411e81c30546 0x23c04988cb003e 0xf2c0998031006e 0x3dc04d816f0296) (w 0x32bc730804300fe 0x3de07d8141072a 0x26c0b780ef0841 0x398407b8141195e)) (q (w 0x7dc08240ef872a 0x24a07dc01f012e 0x70c0be824510c2 0x12041b3828d01f6) (w 0x1fc04d816f01de 0x2bc0a08caf0086 0xe5473080f70162 0xa341208db080ff))) (q (q (w 0x24c00f80210386 0x1fc3918031011e 0x50407b80af0162 0x5bc7308caf0086) (w 0x1fe24d809b072a 0x378a04dc2450b05 0x36f203fc39500fe 0xd4401088c1006a)) (q (w 0x5bc09480a70dce 0x1fc6578e611bc6 0x2c1c13983608043 0x1fc73081250e52) (w 0xe641b38e6481df 0x7ec14c828d0b86 0x2c1c0b7809707ca 0x7c31880b101c2)))) (q (q (q (w 0x1c8c19183210386 0x8401e81bb00aa 0x1fc7308043024a 0x135204bccaf1bc6) (w 0x3b342c1809707fa 0x398c02880ef1d9e 0x15439180230646 0x494010803d0376)) (q (w 0x398403f8caf0086 0x2bc1908148812f 0x321c2f38022815f 0x244c3918061060e) (w 0x11e473180550746 0x7dc1fe80190162 0x70c00f89b5011e 0x85c10e8033002e))) (q (q (w 0x3b3c0108ecd0406 0x32bc02180af01de 0x1fc6f18e61024a 0x2c400c40f782de) (w 0x2341df81f708f2 0xa3200cc01f011e 0x15405880ed06c6 0xc8c0a781490096)) (q (w 0x25c01a80190386 0x10c07780af01ee 0x1fc0b78021024a 0x666578e611bc6) (w 0x398403f83231abd 0x3ac0678b86803f 0x70c00c8caf0822 0x378c7308125015e))))))))) (q (q (q (q (q (q (q (q (w 0x10c00f816f00fe 0x39e200cce61195e 0x1ac4662801f87c6 0x229a00cc07f0032) (w 0x36d40264021816e 0x236333801680ff 0xcb2047cce5002d 0x3f400b40978616)) (q (w 0x1f41918450815f 0x1fe0aa807e80fb 0x1d22075c239002d 0xdbc5f440ed83b2) (w 0x3de16f844081df 0x2ae207dc5c11cc9 0x3ba07ec46b08e2 0x202a077c1d7052a))) (q (q (w 0x2dc1ac41019b1e 0x5fc1648474820b 0x21f4319892510ea 0x41608b830f020a) (w 0x2dc063818d0145 0x444470823e8283 0x64a088c5010776 0x291a0a4c36900ea)) (q (w 0x4c051414b80a2 0x100c17c858c82c7 0x1a0c196830b02f7 0x21f431b88731346) (w 0x14407741938a36 0xe8c721872b002e 0x3bc00b41bb822e 0x7de2d28b8283bb)))) (q (q (q (w 0x7ee02880b701dd 0x162210bc1eb065d 0x34a11fc50d0a1e 0x8b60378381045a) (w 0x10c06a8aff02c9 0x26240778517006e 0x59603781d704be 0x9061ff84d309e1)) (q (w 0x17cc14ac2cb0801 0x5ea14ec24105a2 0x6f4316417b8e22 0xe6c35c8c3c8547) (w 0x5546ec842900a6 0xbe620187bd100a 0x25e341809702f5 0x2720a5c3fd0295))) (q (q (w 0x27609384bd066a 0x26220bdc47b0fbd 0x1446ec80171136 0x1ffc0aa8433053e) (w 0x5c0308052866b 0xe0603082a486c3 0x932062c0c502bd 0x1bc2844389834e)) (q (w 0x251c17d817e80df 0x1a0c3428899123e 0x159c195417f861e 0x11e44be828c85f7) (w 0xe5603080fe8723 0xe6620b84c30afd 0xefe288850f0bb9 0xa321e5c0b713d1))))) (q (q (q (q (w 0x70a1ffc29913d6 0xb04162827f03a2 0x4ec58b8a2a8803 0x36e402944118992) (w 0x16fc5b54421927e 0x17c0d781b08853 0xcb2000c48f0002 0x20c0bfc30f02fe)) (q (w 0x100c0d7c7ff105e 0xcfc19741b193c6 0x1ef428d858d06fa 0x39a19fc32d0636) (w 0x141c1a9810300a2 0xcfc55388ed12fe 0x268c4a38b7f06c2 0x1ba437186df110a))) (q (q (w 0x200c40784c909e2 0x3a0219fc8050f7a 0x291a171c2e3020a 0x1df20fdca7103f6) (w 0x7ec2428001010e 0x146c08288570f9a 0x25a000c11708ca 0x300c5cd88730f9a)) (q (w 0x628d8001002e 0xe3403c805f02bd 0x4144578358820b 0x1f1404387710596) (w 0xf6a043c485107e 0x7a43f08a1506ea 0x13c41208087002e 0x21cc4ba89031122)))) (q (q (q (w 0xc3c19686830d16 0x43e2883f1092 0x6bc4114001867e 0x21c000860a810f) (w 0x247c59440018362 0x2dc01f86dd08fe 0x4ec2df80a309e2 0x19e408b8db50992)) (q (w 0x21e214897b0492 0x100c3ff40018002 0xcb421f8684835f 0x92641781b1861e) (w 0xcfe4f181af0806 0x363400b853f11d9 0x83c40583010a02 0x26c41968ac70636))) (q (q (w 0x1b7427e8885127e 0x13c434e86510dd2 0x1ffc264804d0d26 0xa9c28d8155101e) (w 0x215c2478452841f 0x4ec5388b550efa 0xc0608b80b7019e 0x6340dd82e310c5)) (q (w 0xa9c28d85c70602 0x7ec74041bb88ca 0x64c051846b01fa 0x2e6c41787cd0376) (w 0x2ce207ec20f022e 0xcec1b9837d1602 0x10ac0ad41938d56 0x1224235805f066e)))))) (q (q (q (q (q (w 0x133c0c9869303de 0x240c44884f10482 0x221443989751346 0xcb434186890d16) (w 0x20fc4118849061e 0xcfc07e88030f8a 0x3f6000851b054e 0x5041568ed11be5)) (q (w 0xc3c08b827510fa 0x6bc2018083105e 0xcba0c9cb6b13c6 0x1fb419641bb859a) (w 0x2dfc1ae86f9036a 0x31602f80c483df 0x7bc080814116a9 0x268c4a381bb018a))) (q (q (w 0x1b7c44288b9123e 0x13c437486dd0dc6 0x203c3ff87e70992 0x31628d88050f7a) (w 0xe84051818d0fed 0x2dc1878db50992 0x55411787fb0fd6 0xab409d4101822e)) (q (w 0x8841ea41ef8536 0x140430d877b051a 0xe5c59183ea83f7 0x1ad400b81fb0e3a) (w 0x29c431b848511be 0x83e0f7811710fa 0x120420d83530765 0x218c3be849b08fe)))) (q (q (q (w 0x83c05b8141017a 0x7bc48081ef02aa 0x31408081ef105e 0x2ea442240c58326) (w 0xc3c46f801703f6 0x212449687ef1006 0x40c980c51046 0x10fc36f400181fa)) (q (w 0x1b3408740c589e2 0xdc41b640fd8212 0x24240843d0203 0x8648180208283) (w 0x132420184170276 0x45c709813b861e 0x1c2a0c9c8e3083e 0x21cc48f887d153a))) (q (q (w 0x163c000819283df 0x22e45ab41938002 0x7ee36e89750dd2 0xb642eb853f1b19) (w 0x11346be8c470b6e 0xf5c0fd874b00a2 0x1002107c4170dba 0x57c1cd80b7042a)) (q (w 0x19c087421587da 0x22bc20040678212 0x35f40d683b500ce 0x14402c874b089a) (w 0x83c17285d5042a 0x1ba436e88b912ea 0x19e40784c9082e 0x1ffc0aa8dd901fd))))) (q (q (q (q (w 0x5c0338656821f 0x20243ff81af021e 0x15c4290406782aa 0x268c35a856d07de) (w 0x233c39586370736 0xfa4071410f822e 0xe5c247848d1172 0x1df443e8a7116aa)) (q (w 0x236418580b70836 0x33a446384010e82 0xe9c2268d7d1a32 0x8840e3810f00a2) (w 0x38e42f811702aa 0x38c18784c90189 0x25a062c2490806 0x24d46dc840301fe))) (q (q (w 0x300c030863710e6 0x31606280170492 0x38e0518db51925 0x64c0008067018a) (w 0x13c428e825680cf 0x202c40784c905ae 0x31640487ff035e 0x43e28b8291044d)) (q (w 0x18dc20d86b516f9 0x5020d6c87d072e 0x32d424281ad016e 0x215c23281ef0dba) (w 0x1314263805f0f9a 0x1c7420184eb0e56 0x45c09d811710c6 0x20c765413b818a)))) (q (q (q (w 0x38c062813b105e 0x19e0008067018a 0x2852062cec9082d 0x16dc16c85d70a7e) (w 0xfbc1ab833281c7 0x18dc1d486b50d5a 0x70a09dc15f073e 0x4ec028844d1afa)) (q (w 0x20fc343875301c6 0x1dc2071c30f0aa2 0x169465a894d0462 0x2dc0ac8b8303f6) (w 0x4ee41f87c501c6 0x22e44ba81050809 0x32d43b886e90dba 0x1f1409d84850936))) (q (q (w 0xd0a082c551107e 0x229c1a989110202 0x210c07180b70902 0x134c1878551107e) (w 0x212441180c5099e 0x32d40108a7081c7 0x210c08280e3090a 0x133c269830f13c6)) (q (w 0x71c4248823018a 0x5c40181550186 0x210c4f18823072a 0x21144f181fe8043) (w 0x40c980670042 0x3baa033c0870043 0x30ec18784c9087e 0x19c75d8da51846))))))) (q (q (q (q (q (q (w 0x18b2000c0210002 0x33941de8c9d13a2 0x194a010c1d702f6 0x1ba41f684f10736) (w 0x8400b80530d72 0x863de8805054a 0x1446ec8103002d 0x1ffc0aa880f0042)) (q (w 0x4e2010c001035e 0x23b40fe8aa706a6 0x27bc029871a80cf 0x20140338017010f) (w 0x130c25d40c58f7a 0x14fc0bd803705ae 0x23b40fe89891316 0x1446ec801703ae))) (q (q (w 0x202c283880f018a 0x6bc3ff81550042 0x3aa010c60b0002 0x3163ff850105f2) (w 0x34444a182df058d 0x55403382a50b4a 0x33742db826c80cf 0x43c183879f18aa)) (q (w 0x1d2c39080d5006e 0x16407789891316 0x5540eb806700a2 0x202c40785730ffe) (w 0x19e0d78335018a 0x19c00b8dd9010d 0xcd4062880b101e 0x20143de81af0042)))) (q (q (q (w 0x2472010c00102aa 0x130c1a884170f3e 0x174c151820480cf 0x108438d40878a96) (w 0x18450a858d10ae 0x5c0eb8086818b 0x21e29f8403018a 0x5ec071c051053d)) (q (w 0x3ae0eb897f0206 0xea422386a9066d 0x22442788373078a 0x1ae437487e107da) (w 0x184062850d0842 0x21c20180eb002e 0x42a880210946 0x1ae431d847e810f))) (q (q (w 0x100c07383ef090a 0x26244c58e9281cf 0x5ec03380e700a2 0x141c0eb81fd06a6) (w 0x100c06240e78a92 0x429f80e7002e 0x14d2073c0870042 0x108435c87e106a6)) (q (w 0x18420180c50a1a 0x39c28388ed002e 0x21e3058021010e 0x39e2ef8595089d) (w 0x30ba075c4c306a2 0x102c54740ef98e6 0xc6400485df07b6 0x342ca8277064a))))) (q (q (q (q (w 0x3bc0ae815b05de 0x14fc2a48b5f01d6 0x1f0441282a702aa 0x1a0c44c887308ca) (w 0x1a244d18685128e 0x26417830f065a 0x2e042d782bb0a75 0x3ac2ef849706ce)) (q (w 0x39a006c82f0986 0x240068c731bce 0x1a0c3428899128e 0x554417830f065a) (w 0x268c29f87b48013 0xcb400b868911da 0x20ac417830f07e2 0x182c41280090a0e))) (q (q (w 0x260108001010e 0xd141a3849708a9 0x10cc0338a2e801b 0x35940714067801a) (w 0x8e413189890b4a 0x344413f81c308ee 0x21e2a585d304e2 0x21e043836b12fd)) (q (w 0x3142868421171d 0x38e00b80610806 0x2403380a3010e 0x105a043c0010042) (w 0x3442073c403121e 0x8d409381f519ba 0x1444c5898904be 0x75c26184e701ce)))) (q (q (q (w 0x250c16f80d481cf 0x39c51785a51a22 0x554476897f06a6 0x38c2a48347068a) (w 0x19c05182a1010e 0x19e00080210012 0x1bbc35684fd0749 0x134c26783cd0666)) (q (w 0x268c4818df311f2 0x1a2434589b1128e 0x370c19686830d0a 0x20ac412882f061e) (w 0x8400482a100ce 0x2600084a30a36 0x107c2828725033d 0x2420185bb0002))) (q (q (w 0x105c1e283a88043 0x1ba44688c3d0d5e 0x1084447897503d2 0x8400b8061012e) (w 0x128c2dd884b0f8e 0x238c0008009083e 0xe2c04a40218012 0xa343c083770a2e)) (q (w 0x10ec51180cf096a 0x19e219874106be 0x21e21981ed16a9 0x1d2c03381090796) (w 0x10cc152805100b2 0x20240d785c10146 0x1d04087405982aa 0x10cc14f8d650866)))))) (q (q (q (q (q (w 0x982033c0210002 0x140c2fd889b057a 0x10ec51184e7101a 0x144219835f097a) (w 0x2dc2018086812b 0x254084843313d2 0x4004802100ce 0x38e74a82f480cf)) (q (w 0xc3c0718ba910b5 0x28c2e084031926 0x84004805900ce 0xd4c3c040598002) (w 0x38e219838080cf 0x28c0308403130d 0x8402c801701c6 0x251c6f940598002))) (q (q (w 0x130c0af8633101a 0x30bc21d80a7016e 0xc3c23081550212 0x20aa071c7ff105e) (w 0x25400b83f1101a 0x1ffc4128109185e 0xf2c0ad4095905e 0x38c04a891b0c72)) (q (w 0x554219882f061e 0x164414800b0ffe 0x2600080090042 0x25a005c50502ed) (w 0x28a44ff402187ae 0x141c152847d00a2 0xbd43b7858480b3 0x1ba408685f6812b)))) (q (q (q (w 0xf7c20b87850ada 0x38e3f584c304d2 0x1e14479857105e9 0xec407184bf024e) (w 0x1fec1878059012a 0xfc5b580210e92 0x146c3f387eb0f76 0x133c65540218a0e)) (q (w 0x24342bc841706fa 0x3142fa81fb002a 0x56187846500c2 0x1c9401583510139) (w 0x5400b8021165a 0x1eec01f87fb16d6 0x146c00087eb0fce 0x2c30585bf0012))) (q (q (w 0x21a005c0090002 0x16d422a8a230212 0x1e0405b852d05d6 0x1e6400ac433117e) (w 0x2f40848a708043 0xb943b4802b9446 0x6bc01084850936 0x1122010c3150866)) (q (w 0x1df202cca230212 0x121424d82e50056 0x29c2015c433002a 0x1ba408488850eb6) (w 0x12141728cb51446 0x10cc201802b002a 0x288c2fc8ea4802b 0xbec22a873d0552))))) (q (q (q (q (w 0xbac2d785b50bba 0x10cc45f87810a5a 0x1643b6402b861e 0x370c015849b05ca) (w 0x8400a882f061e 0x10cc18a87990a02 0x5600580090002 0x1404010cba90a71)) (q (w 0x2dac3f387fb061e 0xc3c392802080b3 0x32cc00b87e70ff6 0x1fac5b580a3130e) (w 0x28c2e2805902aa 0x2c0048001002a 0x8618a8c2a802b 0x166279852913c5))) (q (q (w 0x106c3fd84c90d49 0x1204216831e810f 0x124c089409588fe 0x29204ec51b0026) (w 0x13cc08b86e90d7a 0xa4c29440a5948e 0x102c20489470dba 0xffa062c63310e6)) (q (w 0xa341b182990772 0x18c1a0861081c7 0x39e28f885e80c7 0x200c3a5851f101d) (w 0xeac1ec88fe81d7 0x16f40b140ef8d9e 0x1d2a081c03f0203 0x436401810583b2)))) (q (q (q (w 0x272087ce550e09 0x1440b441138f2e 0x4ee0e880168273 0x5a0a0c25b002d) (w 0x75c00b4155843a 0x5ee12c801682c7 0x5a03ac075002d 0x99400b407780ee)) (q (w 0x67e10980168327 0x5a0d6c24b03b5 0x92c23641af93be 0x75e5d8801683a3) (w 0x5a0edc24b0fa1 0x92c5fd41ed9076 0x7d6625801683df 0x5a0fecc5b002d))) (q (q (w 0x23b400b41ff9296 0x83e1258aac840b 0x234a0fcc24b03f1 0x2eec00b42138496) (w 0x8767298016842b 0x5a110c95d002d 0x38e400b422f9936 0x71e0e380168463)) (q (w 0x5a11ccd35002d 0x2edc00b42498b36 0x9665cb801684af 0x5a12dc8fd002d) (w 0x92c133425f8c82 0x98e2cb801684c3 0x5a100c201002d 0x89c00b41d383a6)))))))) (q (q (q (q (q (q (w 0x9963f28016844f 0x5a0a6c14d002d 0x1b8400b42678c5a 0x9b61f0801684d3) (w 0x5a09ec24b0279 0x22a400b40ad815a 0x8ae115801684e3 0x5a13ac96d002d)) (q (w 0x145c00b406b80d6 0xa4621b801684ef 0x5a14cc96f002d 0x92c0f2429b93c2) (w 0x1f603e801683cb 0x5a06ec0dd002d 0x1c400b40f781ee 0x92e1b7801680e3))) (q (q (w 0x5a14fc81d002d 0x8b400b42a39316 0x5260a48016845b 0x5a037c06f002d) (w 0x64051401782ca 0xa960398cda82cb 0x512154cce918a9 0x134407141458ae2)) (q (w 0xb1e1f187568577 0x1042166c5c502c9 0x35a16bc4af00a2 0x4f40c640d78336) (w 0x2c3d1413d8a02 0xbbe296847c85c7 0x89217ac21905c5 0x140412f42f98ae2)))) (q (q (q (w 0x4f609e861284bf 0x16fc17dc501038d 0x5e42df813d02f2 0x161439f413d854e) (w 0xa1421a81bd0696 0x140400182110b5a 0x84657e87b6837b 0x8920d4c1a90711)) (q (w 0xd32112c5730636 0xb543b4828580a2 0x4c1b4849b0926 0x36942e280a3002a) (w 0xb6c00e42d5854e 0xc6603b830186d2 0x1e1c18fc123014d 0x110c26184d71006))) (q (q (w 0x22142ad43339996 0x1da443482cf0e36 0x1e7c1f18ee50e96 0x1e8c18c87ff0666) (w 0x203c2b985bf05aa 0x1714051813d1016 0x7ba18cc2a71b4a 0x74009834b0562)) (q (w 0x132418f880283df 0x17d46c4879f0986 0x369405181ef0ffe 0x15cc16a87a30b8a) (w 0x202c2df82a7101e 0xfb2158c319027a 0x21a402d84070aae 0xb3415842d59a12))))) (q (q (q (q (w 0xc660f786128563 0x136c24e843108c5 0x1444cb431f8b6a 0x1df416d82cf017a) (w 0x54135801d06d2 0xe6c52943338f6e 0x103471e89310ea6 0x121402880a507fa)) (q (w 0x4c07782db045a 0x54135801d06d2 0x171405181790b7e 0x29615880ad054e) (w 0x74077822d037d 0x171405181790b7e 0x8b615880ad054e 0xe6c242810f1471))) (q (q (w 0x1e6447f84f70056 0x1e9c66584c3190e 0x29468a8a99045a 0x16fc09e8333061e) (w 0x28c15880ad02f2 0xb6a015c2a70b8a 0xda43be87b7050a 0xa9c13581ef003a)) (q (w 0x9340c48d4a814b 0x15d4447837d088e 0x2aac04b8cb5082e 0x1c6c052882f0f6a) (w 0x215c704853d0dd2 0x4f415888630f9a 0x28c01581790a36 0xd3c42240ad8b8a)))) (q (q (q (w 0x743bc87b301de 0x43e153826b03de 0x133c6e880670685 0x9040728b9b06fa) (w 0x34542018cb5082e 0x43c00a882b0f6a 0x21cc4ba89a31206 0x1a0c344868b109e)) (q (w 0x28c0568afd1d7a 0xac15885bf0b8a 0x1422015c179027a 0xb340154067863e) (w 0x1d7438e8ad48057 0x1d72056c7b7105e 0xa32072c86305aa 0xac38b410f86ca))) (q (q (w 0x210c26487e2827b 0x202442f85730006 0x8740bccddd0b76 0x75c15d87668313) (w 0x269c29480d901be 0x10fc05b86850dbe 0xc543f782d70992 0xc3c3d081891856)) (q (w 0x36601587e70ff6 0x1fdc0bb88650191 0x1fec3d080d90a06 0x412064c02b0fce) (w 0xa4411340d984ee 0x203c06c8802820b 0x32dc3cd40d99016 0x2c4071417798c2)))))) (q (q (q (w 0x130c0a781510346 0xe401783af09d6 0x2db42eb41d78736 0x126c162847f111a) (w 0x89e47d82df019e 0x26bc20c83dd02a6 0x75c43783f70ea2 0x21243ae840d02ee)) (q (w 0x211470e875282a7 0xf1c1bc841c82ef 0x2e6c35187e313ce 0x132408b831316ba) (w 0x247c4a389a302ee 0xc3c34186850d12 0x6fc1f3815315fa 0x4140be827701b2))) (w 0x87428180030e6a 0xc32b80c90312 0x36609e80c980ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,981897980946939935),(1,1794255),(2,1277980),(3,2535548815970329966020869820243985),(4,927843790100889631),(5,927843785537486879),(6,1040451924875878514),(8,12148154512),(9,127008090284239),(10,1040444776102756383),(11,4685766519349013404740321694326830),(12,1761313),(13,129205167079583),(14,127008023109836),(15,87421711745057),(16,1035948323033202742),(17,10604216353),(18,8633913996087688347680),(21,1523767),(31,119309226369078),(32,986404880721215644),(35,48383813681184),(36,14161666199),(37,61964384996721368115658894),(38,5829734127279257632800),(41,130869909533786226404089870),(42,995415378846400626),(44,12987489725868378095648),(49,23575307996200166655909894),(51,571994494476128783730333565042),(53,1049437680767713326),(54,129207784415402),(55,8523382166934332252206),(56,129207314407470),(58,13892706350),(59,113810124955694),(60,1841990941372784663),(62,68613440102104832433602606),(63,562999987039109151),(64,129206643695786),(65,119860592615502),(66,12987489691780497276944),(67,63777552009385519666692122),(68,1441238752646397982),(70,1058448728111824942),(71,127006881947694),(74,8523382169133892862102),(75,15200576527333331320864),(76,37782621477511771707400221),(77,15906717885),(78,1040449725315743886),(81,1753174),(82,8523364149781472927791),(83,990912328974418034),(84,15975704609030806962190),(85,202317388111911),(86,4746623651377128834870728966012954),(87,1058448727105191982),(90,14362787999),(96,963870386419859479),(97,8486484176283508367392),(98,5821361075716221562888985021915168),(100,8486434621294444396576),(107,7896026207201227104401),(108,8486434621296055009312),(110,8671005645374336647214),(112,842273747042017394),(113,968390482010407065),(114,911224825362865045868376612911),(115,12987543711887019737105),(116,102816619135090),(117,12987489714874536640544),(118,55011438017767639200743456),(119,8523382168583600185458),(120,118208238706841),(122,15772434619),(123,1040432129908088878),(125,126454441107489),(126,544759510605735849569378623515),(127,463914747386257422),(128,127008090218611),(129,1040445325590814774),(130,932345740260671534),(131,7527032778381721763976),(133,990912328102273183),(134,65893320006379782973898784),(135,1040448076048335047),(136,581901641973955774306785230962),(137,8523377664983972298867),(141,235851418820640),(142,968374535870193809),(153,544759510679549847462653173908),(155,986406528176349298),(156,87971601793039),(157,100616656707630),(158,12483739807),(159,102816619053134),(160,96768433111086),(162,24698003473),(163,563008783400951840),(164,1040449725315604526),(165,7711383085937965916186),(166,113810863341614),(170,12550758446),(171,563008782595481632),(176,37782879907591732116840477),(177,127005875298350),(178,704545),(184,940943845724080294949532033122),(185,18136064199188913963876374),(186,842273745968218226),(187,13577857600419466813530),(188,8634112168222302036000),(189,94019452526638),(190,103916332548273),(191,37783175028475312363274271),(192,486414600359854097),(193,117112082677874),(194,10470228001),(195,120410080870557),(196,8486434621291558715424),(197,10671579197),(198,1058472920454709362),(199,12214525985),(200,57180779315232),(201,97318121644078),(202,126453501706273),(204,6174474257),(207,11611234350),(212,20267261987),(213,282280554095039643588122443794),(214,126455112851503),(215,93469830922286),(216,4612199478816646889503),(218,14905419600110310195234),(221,175925551767584),(222,71032915262005650021335154),(223,8043618172539137949726),(224,68312352552513622515048562),(225,12081004712),(227,15772434478),(230,31133529438104465258635282),(231,1002817873374779577945752330262),(232,69520134538887692943245359),(233,963884131992952878),(236,563008783400566801),(237,8486340044052465868847),(238,1040432129304018990),(239,12215115891),(241,60147306544643027249659926),(242,71032915266509249379713071),(243,102816686727334),(244,124836680667672968069120031),(245,50180425894265383714990095573509816354),(246,842273196212117550),(247,8523364149785366093871),(248,8634112174269347790880),(249,129206845038737),(250,96768433020974),(251,4604639348350786864185344386138126),(252,62870489020577737673375791),(253,874050957662197947152369704974),(254,101716235460654),(255,932332544376094766),(256,932333643954790446),(258,1044962122311065646),(261,1010265462141132820108064063513),(262,1342132619454136363),(263,8486331036855090610223),(264,1441238746136838174),(265,91282533294887394024341518),(266,113813011087406),(267,435611610084695497710066313401322562666528),(268,102265185058849),(270,15772278830),(271,972895731307430002),(272,87971601793070),(274,911161651793965471962231111714),(275,8486470657789924925593),(277,12550660142),(279,968374535870169134),(280,1058472370632253486),(281,1040453024387555530),(284,103366643654702),(285,1058470170803470504),(287,3014757),(288,1585335793613381664),(289,563008783400796192),(291,15772237965),(292,127008760995886),(293,833264898251276334),(298,3394412599637912461326),(299,1058449279075696686),(300,1058448728715903022),(301,932333094467485742),(302,124259512524914),(303,1058472919917543470),(304,12148154415),(305,120409074057262),(306,1058472919918108718),(307,1058440481707704366),(308,1040455770146414638),(309,127008023109785),(310,1103511113872875566),(312,1035941726299537454),(313,129208119943282),(314,87421510402094),(315,98967925956654),(316,23879015370789649801011222),(317,11289920815357093109778),(318,97318390079534),(319,100617462112370),(320,102816485367922),(321,102816619585650),(323,6936818044912748806259),(324,1734183111707314012174),(325,1035928531555762223),(326,14228750536),(328,113811266052142),(329,7707625168855826912316079257256008),(330,1010265462141132813510994296857),(331,8080516178031825715357),(332,87421711728686),(333,91269868142638),(334,58488567363348641111710952743778910233),(335,797232252403957793),(336,1058472920723415154),(337,1040443126634889262),(338,1058472370632253599),(340,69823362217048873356296358),(343,1040432681274720302),(347,981902929555538035),(349,7933032308978427805810),(355,1035915336006549520),(357,1837523629521862681),(362,111233499189733038693408785),(368,9002857884217955819673),(369,7600896314768162766880),(370,14564384972),(372,1058459725644046478),(373,73753035258635561605455986),(374,13578434000696147501098),(375,8597223194671640666322),(376,37782916774041237999403034),(378,927843788423847994),(379,8338910223695779127410),(380,111229919620635323963637794),(381,129208119345198),(382,45943793313291934902779928),(383,106691393141493642909966350),(384,127008023109774),(390,8523377664983972364403),(392,264949393471234821048244518918),(394,986406528108871734),(396,8523328107242907426863),(402,224852409729030),(404,12214255646),(408,307039356319764441765379637276),(412,1837523629186318408),(414,1058472919918108786),(417,55497419007053436558229603100800909382),(420,1044953323332116595),(422,30238650343438),(424,121510733349021),(426,115461271756914),(429,31133049948876931300974606),(430,14942272545964605792262),(431,1035946126091075698),(447,3283880773224811864078),(448,8080619703640395087903),(449,9003029041347177382002),(450,118211795632242),(451,954876934013198478),(455,8633913946608322953248),(456,7933054828629254611086),(457,1049459124130234482),(460,106394143082208534408585248),(462,127008023109721),(463,2914918847612801171470),(475,2140029502325308669958),(479,208915598712892),(480,121510599155912),(481,1630361895557537869),(484,842273747646120104),(488,270248416590954522),(497,10671595665),(504,4612167958567057743904),(505,972895731307823218),(506,6899906535768945041562),(521,113809185431598),(522,14027440272),(523,193520221151264),(526,7018003432872599576237763172302874),(527,126456320385082),(528,15975330753635879739406),(530,14942074387581001416719),(531,12550627421),(535,118211795902578),(536,120410819158130),(537,120410953375858),(541,986406526230118514),(543,126035128894303908177338399),(546,104580127104908851625443387),(557,10469253151),(559,103916399558813),(569,12550627361),(571,98967926169768),(572,116562259992721),(586,129207784661199),(588,842273747042107549),(596,1058460275534569670),(603,1067469673812541582),(616,968391028141899890),(618,4612167953620664967182),(625,14832844956),(626,193519952330769),(640,129208120270962),(641,15705358563),(642,15436898419),(643,15705333875),(645,59380607713312),(649,8523391177982414659698),(660,1585335794418778144),(661,252219173399379982),(667,193528609759264),(668,128657223237738),(675,1621353597059530792),(689,129208053096635),(703,1058466873409724530),(705,15906717868),(720,134705409581170),(721,1585335794418704416),(722,124808731189362),(723,134155586912370),(725,134154512908402),(729,27649482784),(730,16443416690),(731,16443154546),(757,1445706064028385354),(761,15089887040847405711394),(762,59378929991712),(764,3547451),(766,1022629754909434637270288556046),(773,1753203),(777,1753143),(782,7708172341677700124820318760296474),(783,14020579451592231321678),(787,1585314902959194137),(788,126454307012669),(789,10470162465),(796,3514655),(798,9731956782),(811,8486484176285388226592),(812,252227420206399502),(815,13960339654),(817,468418344866070542),(822,3383607),(823,129205234262175),(824,3514715),(829,12323479003411378044942),(832,1062978720179241074),(838,57179973812256),(849,563013731203121184),(851,1837531326975754294),(859,117661569540174),(861,37783211989518006096617498),(862,8043600154838469697559),(863,127005875372078),(874,120410617757883),(876,120960977551517),(877,563008783467675677),(882,129758144364751),(883,986406529451376754),(885,127008761110697),(886,1017928977057505394),(888,1040449725315760273),(889,93469629595694),(893,842268247806033966),(894,486447590608224298),(895,8043708259924848148496),(897,1711502556964675676),(906,24763629600),(907,12215115830),(911,50582836969504),(912,59378997100576),(913,8117414156033902870561),(920,15089999657227509891106),(922,124257096343666),(927,15839617250),(928,115461003321458),(936,995409330659524750),(943,1058473471284658290),(955,126456052252696),(957,124259244089458),(960,986407080079966322),(966,777500097263769101223275757627),(968,128099010871328),(975,12483526717),(986,202325844672616),(988,1945599024791339022),(1002,127008761307337),(1005,1049465170907709608),(1006,1017933926738862194),(1007,837770147146154099),(1046,124257364779122),(1048,126458468679770),(1051,15436791923),(1059,579410950266383153657041829919),(1066,824251650273296430),(1079,113813011112078),(1080,1360112928807968785),(1081,3383583),(1083,8154429267762761384050),(1085,128105655492774),(1086,10551947470165694996502),(1087,13960339627),(1088,846779546565165170),(1090,3547457),(1091,842274297670320242),(1095,3383599),(1096,193519952723999),(1098,3394556719773790756886),(1100,3383611),(1105,270241818984366112),(1107,129361814882669232803545114),(1114,114363102503057),(1115,1035945575932575886),(1116,3547423),(1122,14206428078128464511811598),(1123,55617339620464475131609119),(1126,10551947470165694996494),(1130,10671480878),(1131,968374535870169230),(1133,118211393167510),(1134,1734183111707314044942),(1135,355814610286411807),(1137,126457662562382),(1139,986406526565662834),(1140,1734165097308804530190),(1143,270233571908829198),(1144,8486484176836486152307),(1147,129206576603281),(1148,1657518184167186464),(1149,118209782366361),(1152,14362787964),(1153,3514721),(1154,2892097),(1157,103366643867762),(1158,270241818715881486),(1167,3383643),(1169,109412398843077560908603439),(1170,3416379),(1173,113260301525022),(1174,119861130215514),(1177,117658348314654),(1178,3481903),(1181,842273747041992818),(1182,117659959279646),(1183,3547439),(1184,8671010163818981802098),(1187,3416445),(1188,247605237042488134778759692312),(1190,100617260572822),(1191,113810192195741),(1192,113812004143263),(1194,6899902026671154905142),(1195,70125667499463421895819379),(1201,12617998514),(1210,3383631),(1212,3416411),(1218,14832607381),(1227,252219173399347214),(1233,3481969),(1239,14295900304),(1240,3383659),(1250,270241818984316942),(1254,15772434587),(1258,15772434575),(1260,11585037196439035723823),(1266,3416427),(1267,1711436585058926652),(1268,1035946125889749142),(1271,202318528995408),(1282,87971601793169),(1285,119311374598343),(1286,50583440949280),(1288,3023201),(1290,563007133395148832),(1293,6715263390866586460175),(1297,120410617782426),(1303,14765744338),(1305,986391685037965471),(1307,15771983918),(1308,1630371791766306890),(1319,1558314196654440474),(1320,13960339611),(1323,1058472370632253585),(1333,113810125070481),(1335,59379533742097),(1336,3246987262537337356310),(1344,1558330689396105298),(1345,1585335794150318160),(1351,57180510879776),(1353,824246703410585742),(1354,3394610784961363705887),(1355,827009236169709322316370542671),(1356,1053929182612791326),(1364,59379802570784),(1365,24696946767),(1368,51684936361685031042932753),(1370,113260167282749),(1373,175925551693849),(1376,1914098568290648138),(1379,13356005718149586182223),(1380,134155989614649),(1381,32040223946947669793529928),(1393,1445706064028385306),(1396,1288112508703596558),(1399,8117414155484147163281),(1406,175930249535520),(1411,12214255649),(1414,113810125045910),(1415,50033685127197),(1417,563008783467905056),(1424,1711436585663029340),(1426,968387731620356250),(1430,127008761372873),(1444,129207382007967),(1445,129207382007995),(1450,3394561215127013769238),(1452,129205234262173),(1454,562999987106439200),(1458,534854176828936409132123234440),(1461,113261912137782),(1467,193528609767456),(1472,127008023060630),(1477,11812519982),(1481,819740902477504566),(1482,15436529779),(1485,562999986569568288),(1491,562982391833165850),(1495,1441184319908610073),(1497,102816485294234),(1502,119861331804371),(1514,270248416054083610),(1516,103915862761628),(1529,15906611372),(1530,1040455773166624934),(1536,11031603344631304355874),(1553,126457663111246),(1555,126458199785502),(1556,15772434541),(1557,15436791990),(1562,126454440845342),(1563,126456052301854),(1565,15436529788),(1566,183623744045070),(1567,126457662333006),(1572,986391134678106271),(1578,1040455773099507878),(1580,102816753819818),(1584,14631010397),(1588,12322906976431257542670),(1589,986391685037899935),(1591,127008760971369),(1592,7969961829223346978968),(1594,8670960626968637456412),(1597,100066162270238),(1599,126454441336862),(1602,13355929156955920621615),(1603,119857371389982),(1609,15436791932),(1611,1053925882802675799),(1616,1058472916629209118),(1617,129204831371294),(1621,31738066279019207557824551),(1622,109412682432649),(1623,10604380193),(1625,7600878300365559554063),(1626,193519952715808),(1635,270241818246037521),(1637,4612167954170353516576),(1641,199569749925967),(1642,824246703410593945),(1643,1053967119656853683),(1647,129206173646957),(1652,124806650757288),(1660,4612167947022252638237),(1663,129207314825403),(1665,842273747780321437),(1675,414379547920957465),(1676,124806986391724),(1688,27505239323725785829990414),(1689,1035926881885814886),(1700,96768164479022),(1701,197919140020263),(1702,2914797253721464234006),(1704,252227419736555537),(1709,32342123247850964247633937),(1712,842268248410013742),(1714,13825605713),(1717,91284894117785883076034598),(1719,100065759387672),(1725,10551893420373096783894),(1732,59379802562592),(1739,50582836936736),(1740,126456052187152),(1741,563000536325160989),(1743,193528878202912),(1744,309517351944682983435171766286),(1748,113261912186958),(1755,2914842299064593416223),(1764,7859141725703172726934),(1768,128657491050589),(1773,70729023284813556634222606),(1774,128658296430698),(1777,10604445729),(1779,113260167405646),(1780,117657945735257),(1784,128656685768782),(1790,981886981669904411),(1796,1053944575707963435),(1809,128658297241706),(1818,118209782218911),(1839,56825306493165181198278796),(1840,10604478497),(1841,113260301500449),(1847,824246153520562329),(1849,126457663250569),(1851,126458200187035),(1852,10201727009),(1854,932333094467453073),(1861,544757697290793402271590973580),(1862,120960977576123),(1863,129206576603295),(1875,65289816399338940839149704),(1876,1040432130646196270),(1879,114856586921469712085499964),(1880,1032512722968162813316231036954),(1882,12765561280206010277919),(1885,126458468417626),(1889,128658296979562),(1891,113259361976353),(1894,119857371365409),(1895,128653464518689),(1906,118208171581593),(1907,100615985537177),(1909,228704593240096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c10082270349 0x34446b816b0532 0x137c745415380ee 0xaf42d581a50b6a) (w 0x9dc37980490196 0xbc1d781ff02fa 0x39dc11081050076 0x140c39a8153116e)) (q (w 0x1dc06c8003043a 0x40a017c1890192 0x36601780c98056 0x4162838bf50c15) (w 0x414017826501b1 0x36601780d902c6 0x1e341cd8ac10ce9 0x2643c283510972))) (q (q (w 0x9742d584f704de 0x1eec1a385b50862 0x103401240998fe2 0x1ba012c02b0e92) (w 0x28c03f87ef0132 0xc3c01284130602 0x97c3fb87e70ff6 0xca4015802f01b2)) (q (w 0x13440140258056 0x1e7c0b9406f901e 0x3cc07c80fd02a2 0x6fc3a885a105d6) (w 0x9dc0be806b0492 0xb7c157827f0386 0x67c0e9802d01aa 0xa8c05b80490406)))) (q (q (q (w 0x1bc0ee8ea91a92 0x58c00181490146 0x1d406c802f004a 0x2cc0be815080ff) (w 0x26bc0088751034a 0x96c43f802d0116 0xa6c3798d490546 0x58c03f807701ee)) (q (w 0x8c2008c02f004a 0x882012c0110032 0x16f40b2402f9cee 0x640b7802e80ef) (w 0x70c14f8290805f 0x104c42a80770e6a 0x940178503195e 0x960158011160e))) (q (q (w 0x5bc65780171cc1 0x5e0158b070032 0x5c46a829b04b5 0x5bc583802502c6) (w 0x20da008c02b0022 0x3440ed40178032 0xbe001830c804b 0x2ebc0f5407f81a2)) (q (w 0x6140658e7c8117 0x5bc4a7816f0c56 0xc5421f87ee8133 0xc3c57e8c2b0d0a) (w 0x2c1c3f38b950ff6 0x6f2059c02b0f42 0x2cc08180d583ca 0x1fea059c02b0022))))) (q (q (q (q (w 0x2cc3fb83f10056 0xac58387f10fce 0x13240bf40b38022 0x12542dd884310be) (w 0x36620f8c7f0a0a 0x1dec4ea84b70e7d 0x14fc17540f38776 0x10bc0c8847f01ef)) (q (w 0xfdc14683fd0b6a 0x3aa07cc2e510de 0x14403484210dd2 0x1d2a07ec011100a) (w 0x3e41fe840f000e 0x1ef41dd80fd07ee 0x200c2648011100a 0x17040518003101e))) (q (q (w 0x40e06c88090f46 0x416172821f0721 0x16d42178a1501ee 0xfdc14683fd0832) (w 0x1d4a07bc2e510de 0xcc034856d028a 0x2bf434489a301ee 0x17ca0a2c3bb1092)) (q (w 0xb2c184830b03c2 0x1df453888c70fb6 0x89c05b82b905d6 0xe142da842f020a) (w 0xa341fe8419098e 0xb9443783f701f2 0x3e642b87cd022e 0x15b43ae85710301)))) (q (q (q (w 0x4407c803300d2 0xc0a281170776 0x30c00181450362 0x36405981030006) (w 0x1edc03480f681f3 0x30c1dd80f9037e 0x30e08180d90006 0x12dc3ae8ab10ad9)) (q (w 0x3de1d6834b05d2 0x24d42b880ab04a1 0x80c38d86370ada 0x1446988421119a) (w 0x217c42b884901ee 0x21c2055c3ad0f6e 0x12dc3a9856d0406 0x3de1d6834b05d2))) (q (q (w 0x148c2b685710a15 0x1444e2890d0406 0xeb421f884301ee 0x1a0c4478685061e) (w 0x1a417440f795fa 0x4405580f7037e 0x30c06c81030006 0x28c07e81128157)) (q (w 0xc05587a30b7a 0xc1c0a7879e8187 0xc418680b711de 0x1bc411983dd0346) (w 0x14400e83ad0952 0x28c135811306d2 0x36600180ab0b7a 0x1edc499839d16b9)))))) (q (q (q (q (q (w 0xc06180d90f56 0x2cc055833d0156 0x32bc00c8a568157 0x36603b80aa8187) (w 0x36428086eb0221 0x6405980c30006 0xfc442f40ab8156 0x36605581788187)) (q (w 0x1bf207bc1cd0499 0x3e612685230a4e 0x251c07ec29309dd 0x1c4c20584091206) (w 0x40e2c481910e32 0x247c0e780a10959 0x1741ae842510e6 0x1ccc2d980fc8143))) (q (q (w 0x28412840fd8dba 0x15040da80fd111e 0xc5c08185230a86 0x13241c781058636) (w 0x2024401880f0ae6 0x443de88051016 0x102448f841c8223 0x45c34186a30816)) (q (w 0x211457e830f1736 0xe1a089c8631ba2 0x33c26882bb075e 0x13142118eb4828b) (w 0x102c319833912f2 0xb2c05c8a8f02b6 0x7242f981450efa 0x93407b85750a46)))) (q (q (q (w 0x14442b87cd01f2 0x356c3ae820911ba 0x6ac0f081ac81ef 0x2dc04f82c90586) (w 0xbcc43e832f04de 0x223c49286390d06 0xc2c07b865b0cc2 0x215c4248bd50612)) (q (w 0x44104802b1bfa 0x1444351883e813f 0x4404f83f1061e 0x27c42580c2813f) (w 0x441f386570226 0x2ac06c80030222 0xfc43db409f8166 0x30e3d187ad0f66))) (q (q (w 0x27e00880ab013e 0xba06cc28f0449 0x198431c815f016e 0x2740e2805104a2) (w 0x16f43ea80a317ea 0x2ac04f80110a0e 0x4340348300805f 0xc037880f0146)) (q (w 0x1be04f80ab1016 0xc0432f84850295 0xfc204ec3690026 0x3de08b8dfd107e) (w 0xfec1fe80bf03c5 0xe45288de90efa 0x115c0998151033a 0x10c051841b086a))))) (q (q (q (q (w 0xfe445a810e817f 0x4460c1810f88f2 0x226449a8683042d 0x44413782f30cea) (w 0x2a543ae84c3017e 0xc1c3cf83090616 0x2124051805100ae 0x23745ea87cd10ae)) (q (w 0x82407b8ba7013a 0x146c1f3802b0226 0xbc03780030022 0x2ac06180ab013e) (w 0x1be03b802f8022 0xfea04ec0fb02c9 0x397c2d380390a5a 0x372405885d70092))) (q (q (w 0x10c08785b5093a 0xb7c657816f00d2 0x10e059802f1bc6 0x8242b984c905e1) (w 0x45c02183070093 0x27401180031d9a 0x4410c8ecf00de 0x27e017845b0156)) (q (w 0x18a058c019184d 0x24fc109824d001e 0x279c024873d0232 0x10c0118c87060e) (w 0x1bc0018ecd0162 0xf9c7308caf00f6 0x1ecc104879d005e 0x27c3d180110156)))) (q (q (q (w 0x440128836801f 0x3a012cb95001e 0x124c25b402f827a 0x169401b856d08fe) (w 0x2c341dd807301e6 0xbc15280d10516 0x96012800f0022 0x1fc43fb83f10ff5)) (q (w 0x94008802b0fce 0x62c264838e806f 0xc05188d71006 0x202440785c100e6) (w 0x10e0128037001e 0x4240c5826f07a1 0x1cc06888d70516 0x4401b8043001e))) (q (q (w 0x20c41878242806f 0xc01b8e231926 0x352012c0250086 0xde01280110192) (w 0x942de807f0145 0xdc19e8037001e 0x1e7c1c74037804a 0x200c08684c907c6)) (q (w 0xc007880f1016 0x4240c58bd48087 0x24fc045832e8093 0x29bc3748577110a) (w 0x1e6c1f1875d09ca 0x32c6f4877d161e 0x38244318049161a 0xac3e688571092))))))) (q (q (q (q (q (q (w 0x3c02180110006 0x121c56584aa8093 0x2d74205840908ce 0xfc44228dd11736) (w 0x1a1448f8947077e 0x1241878afd0d06 0xc00883e70086 0x3c03983010146)) (q (w 0xbc01b80250a36 0xac04c8b068023 0x1e82007c00f0022 0x2e007802b0016) (w 0x1e8400080150041 0x842000c00f0056 0x309c1cc86e9110a 0x328400787a70f46))) (q (q (w 0x445cd87aa8023 0x1e8c3d387b70806 0x135c63a40118012 0x1eac48184170986) (w 0x1edc57e8b9b0d16 0x2c00487a70806 0x200ac00f05ea 0x4600780150022)) (q (w 0x1edc54c830f0e41 0x1e9c20182e3002b 0x2c00780110012 0x400780088017) (w 0x100c00a40018016 0x4400087a30f4e 0xac38b8001801e 0x34409682748013)))) (q (q (q (w 0x3443ef816311e2 0x4004860b001e 0x2d246b28d9e8017 0x4609688d700ca) (w 0x111c1e785d90661 0x13c42c5837f026a 0x376c0d2890d09e6 0x1f7c03281c51aca)) (q (w 0xd2411f81670946 0x1ba400887b50a7e 0x235c02880a90e36 0x3c00080d1025a) (w 0x1ee2008c00b0012 0x11143ff40158152 0x240c23f84170836 0x1a0c3458485123e))) (q (q (w 0x31843cf832d141a 0x540414021801e 0xd4c46b805104aa 0x359437f81c5023e) (w 0x8408e87df056e 0x3c00580d10022 0x2e30580010012 0x4606880510151)) (q (w 0x27a2012c8d503b9 0x2a04117402f8866 0xde06889e90836 0x132420b86dd123e) (w 0x3c3ff880f1006 0xdc20b88228087 0x318445386711206 0x8bc14c818b0212))))) (q (q (q (q (w 0xbc02180d1001e 0x2c00480d1001e 0x2406880250002 0x2e6c42140378002) (w 0x2024414840300e2 0x3c05185c11926 0x20a2021c001006e 0x388c649880902ae)) (q (w 0xdc051800f0b82 0x282c04740438086 0x168423b806b05d6 0x3464157827f0b4a) (w 0x23545c58ea9033e 0x10c0b1802518aa 0x400780370012 0x2e6c3fd40258016))) (q (q (w 0x1f9c5b583150fde 0xba01bc00f0056 0x20ba017c00f01a2 0x3c3ff88231736) (w 0x1ba407388428087 0x10c02d80a901fe 0x8408e8d650dfe 0x401b80d1005e)) (q (w 0xbe00780250016 0xd0a021c00f187d 0x32d4541848908d2 0x17d434585791206) (w 0x25c1878afd12ea 0x1f1c42583f11736 0x100c2e08c931012 0x9401780a30086)))) (q (q (q (w 0xde0058036805f 0x10e41583f1105d 0x12600787ff104a 0x19ec0758b9b02ed) (w 0x2a435c86e90e36 0x8408e86ff00b6 0x4dc0c680490806 0x94000803701a2)) (q (w 0x86005802f001e 0x2bf41cd84670bd5 0x20bc041823b16ba 0xa8437587351046) (w 0x1ffc41280430a02 0x28c005802f001e 0xde00480250042 0x200c2648c291b11))) (q (q (w 0x10e40785010542 0x200c0918e6f0ed1 0x240c264879f0c4e 0x15cc38c8d890bea) (w 0x203c021880b13de 0x6a404b40438806 0x12635c8975127e 0xd4c23487910ebd)) (q (w 0x1cd411d839b07d6 0x18e20185010dd6 0x54028812d02d9 0xdc000840308d2) (w 0x9401080a30012 0x2bf4704824c80d7 0xb14442893f038a 0x11c65a82c90dd2)))))) (q (q (q (q (q (w 0x124031806b00df 0xdc28d80010086 0xbc01080a30012 0x325a035c00b004a) (w 0x1c62458de905fa 0x2bf407283e30f3d 0x221449f89a3065a 0x1c465a86e90dc6)) (q (w 0x10c02480630196 0x2401b851b0002 0x9401780210146 0x66c37f40738016) (w 0x54028805b02d6 0x18c201846900e2 0x146c00080430092 0x840518009006e))) (q (q (w 0x2c012800f005e 0x1cc037807300d6 0xdc021804900c6 0x146c01080a30012) (w 0x2c0008025005e 0xa840e089408003 0xc454940098a02 0x5603b80008017)) (q (w 0xf8c0c2800b19a9 0x274000400b82de 0x9665780008043 0x64c154826719ad) (w 0x1afc1578c55053e 0x8400c800f02c6 0x2c1c6f182df004a 0x1c8a017c02b0002)))) (q (q (q (w 0xed46e4806d09be 0x244e680450436 0x75439a81c30476 0x3c4a082a10a02) (w 0x5416f801902de 0x940108de31cc2 0x260158001160e 0x1c1c2fc830f13b1)) (q (w 0x3b3c01184f7190a 0xafc62a826f0432 0xbc16f800f0032 0x8c0048ecf0ae6) (w 0xac5838de30042 0x1c0c2eb40158002 0x12fc2a4849f0986 0x3b341cd8127030e))) (q (q (w 0x27944a389230abe 0x540e2824d0cb6 0x2476782090ae6 0xb7c0078e630432) (w 0x847308023005e 0x40158b071bc6 0x18ac7738e788013 0x240158b070016)) (q (w 0x90414a40018002 0x2e17380008013 0x2007c2710001 0xa0400040158ac6) (w 0x8e19080008043 0x2012c2230001 0x4a4000402b8262 0xde0978000805f))))) (q (q (q (q (w 0x2021c12b0001 0x4840004045824a 0x16e18180008093 0x9ea031c3050001) (w 0xa0c000406b8016 0x1c60aa800080df 0x2039c3230001 0x1bb4000407b92aa)) (q (w 0x22e4b1800080ff 0x204bcb4b0001 0x744000409996b2 0x2ae36a8000813f) (w 0x2058c82d0001 0x2c1db40b383da 0x30e6358000817f 0x2064cd610001))) (q (q (w 0xf2400040d598b2 0x39e1fa800081cb 0x2075ccff0001 0x221c00040f39102) (w 0x3ee0058d6a81ef 0x2086c3550001 0x1bec000410f9a06 0x44e74680008223)) (q (w 0x208bc2390001 0x24ec00041199216 0x47e1438000823b 0x2090c2570001) (w 0x964000401b8036 0x49614b80008247 0x2085c10b0001 0x234000412788be)))) (q (q (q (w 0x136005804c811b 0x2094c4990001 0x4fc000412b8cde 0x4be1318000825b) (w 0x2098c1e70001 0x109c000413382ea 0x4de5198000826b 0x209ec26d0001)) (q (w 0x21ec000413f8456 0x52617b8000828b 0x20a5c1710001 0x3124000414f9766) (w 0x54e239800082a3 0x2005c00b0419 0x1f4000415592a2 0x386070800080fb))) (q (q (w 0x206ec0dd0001 0x9cc00040af815e 0x3d607a800082af 0x1b62000c0e90001) (w 0x70a074c39b0986 0x3260648167835e 0x1e040e1838b020d 0xb9414680730286)) (q (w 0x288c06989850082 0x10cc02d843b014e 0x140c3ee825d0056 0x30ac0388b95002a) (w 0x5ae00c8c2a820f 0x4ee16e813b0261 0x16c1838cf910bd 0x238c6ee87950056)))))))) (q (q (q (q (q (q (q (w 0x4ec09280150b76 0x5608380710006 0x41c00a806f025d 0x8a405f4015813a) (w 0x42402880ae817f 0x48a057c15b02be 0x2dc084815903ee 0x57402880dc820f)) (q (w 0x1ba445c80af020e 0x3aec20184c909e2 0x71c6158c231876 0x2be00a800f172a) (w 0x157c02f8115017d 0x247c4d88c69149e 0x13c466586dd12ea 0x100c2b983a30992))) (q (q (w 0x308c7618c3b1d76 0x540078c37015e 0x74c031400f82d6 0x104c08880e500e2) (w 0x18a4589405f8276 0x2be42f8071021e 0x1d5a05fc4130221 0x2bc69980bf03b2)) (q (w 0x3774421885f0992 0x14140e3813b0b76 0x6402f8cae815f 0x70c16c813080bf) (w 0x37609d819f02f6 0x54007805f015d 0x247c2cc84aa80bf 0x105c66986dd158e)))) (q (q (q (w 0x210c42f83a30992 0x542dd88e31bba 0x5c28281c700be 0xc1c630871e802f) (w 0x4b451b80f301c2 0x31847588eea80bf 0x3cc0708109060e 0x1fc20d8071023a)) (q (w 0xf9c00a805f0a06 0x17e0078017025a 0x39840a4804500f9 0x4ec00b805f0032) (w 0x612007c015001e 0x4fc0074015803e 0x5e0a780c8801f 0x1faa00fc0310119))) (q (q (w 0x17e3fb87fb1996 0x34a03ec5910d75 0x1d1203fc30d04d6 0x1edc3d987ab03b2) (w 0x36840288110811b 0x1fbc3c287eb108e 0x31ec0e187f70ff6 0x1fc30540af8b7e)) (q (w 0x1fe059800f0056 0x7c674823d03e9 0x1c405981c7023e 0x9a402280ae803f) (w 0x1fc007801f0a0e 0x7e03880b30056 0x28c2eb808705dd 0x16f401f87ef0fd6))))) (q (q (q (q (w 0x71c09e80d50b7e 0x1f40b040878212 0x1fbc3c287eb099a 0x16fc63d87f70ff6) (w 0xac00f8045010e 0x3c059810900fe 0x104c0b3401f80e2 0x1dc00f407d817e)) (q (w 0x2404026892c803f 0xb9443b83e480ff 0x7f42d085d71416 0x160c124808f0a96) (w 0xd402d8073024e 0x1d431e84150052 0x21e007801700c6 0x11f414685a51659))) (q (q (w 0x23e172800f07e6 0x14cc1b3877b0519 0x3c43b83e5011e 0x17e2e2805e811f) (w 0x2be05184bf0986 0x28c0578c6100bd 0x2f641228141011e 0xa420a8087064e)) (q (w 0xbec03a863d006a 0x5c02d830700c6 0x5e00f800f00e2 0x45a02fc03102cd) (w 0xc4180407380e6 0x2d940608b5480eb 0x32b41c185cb0b9a 0x8541fe89af0a66)))) (q (q (q (w 0xe45288135011a 0x68403a814d0056 0x1f402f81b700e6 0x424007801f05f6) (w 0x2b2039c071002e 0x359401581351b36 0x17c0fa810904fa 0x3c17d8045000a)) (q (w 0x7c0398071002e 0x5e0c78164800b 0x1fc0514005800a 0x14038814e80bf) (w 0x3ac4342832c80e7 0x1bcc183853307f6 0xe4018808b026a 0x2c400780710056))) (q (q (w 0x434084841b0042 0x7c17d800500e6 0x8c1704039801e 0x16dc01c8e611bc6) (w 0x1600f80050042 0x48c09080e717b1 0x141c0a28204803f 0x47409d8141003e)) (q (w 0x4c416c824b01ba 0xc4002800f02c6 0x58c09882d90496 0x1609f800f000a) (w 0xcb41148c0101f5 0x17f2007c1bb049a 0x1a34341853f111e 0x942b6401f865e)))))) (q (q (q (q (q (w 0xe6c66f4021877a 0x130c36c87848047 0x30f420b84d70736 0x44a018c6e90d72) (w 0x2540fd84f10986 0x35ec05b85bd0146 0xfc5b580311172 0x1c8201cc0050fd6)) (q (w 0x7ec2d14071863a 0x1fbc2de80a316d6 0x1fac3fd803f0072 0x1e845ca80051966) (w 0x16fc01f81010b7e 0x9145f94039972a 0xac012802100b6 0x318408d4021812e))) (q (q (w 0x9412881290cc2 0xb2409881c503aa 0x140308403003e 0xc1c04c8ab480e7) (w 0x12ac01185e080eb 0x1a142c9891f128e 0x1d419686a30d06 0x1cc41788230106)) (q (w 0x7540984023804a 0x84011407385ba 0x24142d140238072 0x8409487ab0112) (w 0xe403987b7004a 0x3d2011c0230f4e 0x8e01180758a0a 0x14fc481853712ad)))) (q (q (q (w 0x23a43318661016e 0xb2409881c504a2 0x7e0308403003e 0x1f648680d90cb1) (w 0x176a00fc01f0c15 0x102465585b1099e 0x1ed42c588f900fa 0x1084374871b0e7a)) (q (w 0x12fc01d812880ff 0x16442ed84c31bce 0x20ac417802b0296 0x164c08a84ac810f) (w 0x20c1658b21064a 0x1db4043882300b2 0x162c29f84090692 0x1c1c38d873d0f6a))) (q (q (w 0x17403986d70dd2 0xa9c4128df100fe 0x146c3e0882f1056 0x7ac101812880bb) (w 0xcbc18b8ab50636 0x174442893f065a 0x2094039851b054e 0x1adc002882f0f82)) (q (w 0x8c0028039003e 0x217c2b9807e803f 0x37742dd87c71096 0x7c47182a700c2) (w 0x7e01180050072 0xd2406785310901 0x2ba4054405d8936 0x80c0f5407f9172))))) (q (q (q (q (w 0x221449f8125065e 0x321c18b831b0efe 0x36242fa80710e36 0x1cc3db857313de) (w 0x1eb43ce82a71256 0xe401187b30f4e 0x31fc28d8005003e 0xec031401f803e)) (q (w 0xcc04040238982 0xda4180801d0cbe 0x16f40518075003e 0xc3405b88e880c7) (w 0x140018bf5038a 0x714637858880e3 0x20e43e1807d0ae6 0x1fc38d8071107a))) (q (q (w 0x141c2dd85bd000a 0x14418080a280e3 0x7c03185bd00e2 0xff455440398072) (w 0x18a4022805b10fe 0x15cc2648b13060e 0x210c0318ddd10be 0xe400f85bb0006)) (q (w 0xc04034808c8073 0x7c03180390006 0xe463f80391266 0xe616f8130803f) (w 0x77c00fc077003d 0x1a626b86da80c7 0x1940b680d702d1 0x17602e803880e3)))) (q (q (q (w 0xcc02e80e70349 0x1cc46b8e3500ca 0x18c00f85bd0146 0x1ba45bb8a9680bb) (w 0x34446b80110d72 0x17447188370806 0x10c031801f000a 0xfc0094011803e)) (q (w 0x442de85bf0146 0x2c94305403f972a 0x10c01f8011003e 0x30a008c077003e) (w 0xcb412783070406 0x5200fc885127e 0x55200ac16f19aa 0x34c0c6403f82de))) (q (q (w 0x2dc084813280bb 0x4b40028d7b02ba 0x4b400280610022 0x171465940638022) (w 0x19606080a3132e 0xa3c4d182f90d01 0x18dc0d382030452 0x35ec6a6828911de)) (q (w 0x1428d801100c2 0x1db416787ea80eb 0x14032807500ef 0x4402e80c11942) (w 0x7a4004405d9bc6 0x1a0c6118c3b0eee 0x30dc197868b1206 0x223c4d181a9047e))))))) (q (q (q (q (q (q (w 0x17419786830d12 0x3fa004cde3000a 0x36dc032c7f516d6 0x1d603b800500c2) (w 0x1d43b082cf0f41 0x266f1805d0012 0x140408c802500d9 0x80c070405d8022)) (q (w 0x6dc0e2832704a6 0x27c07b81190372 0x462036c0050022 0xb241958075860e) (w 0x21cc49a868300da 0x4b403080630c6e 0x1de02e80050022 0x44096848b008d))) (q (q (w 0x130c2bf8c8680fb 0x4b403e87a91b2e 0x228a03ec7610022 0xc9c070807f8406) (w 0x6e40db81c5060e 0xb2404f80f70232 0x446f1807700fa 0x26004805d000a)) (q (w 0xc545b584d50fdd 0x4446f87f70ff6 0x10ea03bc00500c2 0xa4c02c407d81a6) (w 0x424204807d0106 0x240c0ad89ef11f2 0x1a2c43989471346 0x2aec34186850d12)))) (q (q (q (w 0x20946f180111be2 0x2f4004882b105e 0x2403b87eb0eda 0x81c14e40599bc6) (w 0x265c14486dd05a6 0x1fac3b3815f10e6 0x17143dd87f11966 0x28c06089010a72)) (q (w 0x378c002800900b2 0x2a6438a8aaa80b3 0x1e9c6f180090f6e 0x1643b087a1059e) (w 0xb240e280f680b3 0x44002832f04a2 0x18dc49a88730d06 0x44096806100c6))) (q (q (w 0x1de00280591bc6 0x4b454c80750be9 0x1dc00880010022 0x2602c80091bc6) (w 0x1c202cc01102ad 0x1d60c28e790092 0x3aea03bc43301d5 0x1a2c4818c3b0b46)) (q (w 0x640958307065a 0x44004807700b2 0x30aa03ec0591846 0x365a03ec07d00b2) (w 0x130c1e085b51592 0x29c1c98a23051a 0xdc21986e7001a 0x212006c0190022))))) (q (q (q (q (w 0x268c48183e305aa 0x3744630888f12ea 0x365c34186890d16 0x2062018019065e) (w 0x1a9c2b987310be9 0x1eec3f887f70ff6 0x6423282cf05a6 0x51c3b840858022)) (q (w 0x204042877d0ef2 0x146c00c8005001a 0x187a006c00900fa 0x27bc6b283e31bce) (w 0x1a1434489471346 0x1fac417882b1576 0x1f4004800d0eda 0x50c0b4400d8032))) (q (q (w 0xec01a80410186 0x10cc37380a71446 0xb3c3bb4041806e 0x1c5c0208c230102) (w 0x14004800d06be 0x1fea006c01100fa 0xb3c4d187f713de 0x122c31380470dc6)) (q (w 0x1d46d48d6f0806 0x1f4004800d0146 0x1061638628801b 0x6e413080270121) (w 0x139c193834507b2 0x5a42188143034a 0xcc01680230216 0x54409b82370076)))) (q (q (q (w 0x1bc0048005006e 0x365a011c011001a 0xb0402482c918c2 0x4b403780d10266) (w 0x2ef42eb40278022 0x70c29785b70e82 0x52468c807301ee 0x6c08e8503046e)) (q (w 0x9c0a481190086 0x44006806f0012 0x12400a401b8046 0x34004801b030a) (w 0x3617f85288013 0xd343b987630ee2 0x740778005014a 0x121418080510022))) (q (q (w 0x343fd40158026 0x543dd87f10fde 0x3bc1f3812d000a 0xc040288011003a) (w 0x345a006c013090a 0x343b087a1190e 0x7400980ef090a 0x4400483e7025a)) (q (w 0x27bc5088890801b 0x5600180088027 0xf9c096800d00be 0x31c2006c0110012) (w 0xba41728391085e 0x354402887570037 0x142e182cf069a 0x441f3812d0eee)))))) (q (q (q (q (q (w 0x1d24028801a803b 0x4b40028d51132e 0x82a011c01107ce 0x21cc39886e90b66) (w 0x9e0af88ef00a6 0x14028801b1435 0x6e00883e7025a 0x1fc401182d3004e)) (q (w 0x1ddc75d801d0f76 0x441f3812d1876 0x2c127401d800a 0xd7444785890caa) (w 0x196429586830a46 0x37c294400b865e 0x14c374871b0016 0x1eec3f887f50036))) (q (q (w 0x30ec3bb80bb017a 0xf9c096801d0d7a 0x440048551002a 0x4b46518005001a) (w 0x2e008800907ce 0x151c15a81b300d5 0x19a437c837b1a96 0x73c4f78589022a)) (q (w 0x21cc33689a302b6 0x2aec3e386830d12 0x4405e85c3059e 0x2c4a00dc573000a) (w 0x6d451c8317094e 0x1624103851d0a86 0x268c0ad81cf01f2 0x1a24439888f1362)))) (q (q (q (w 0x3f200ec5730d06 0x9c08180a10a82 0xb4418d81b50992 0x74197832d05a6) (w 0x1eec2b980050022 0x133c30e401d8fe2 0xc4419c8159062e 0x150c03c83c30cb2)) (q (w 0x16242a0851d0a46 0x251c4d180f913de 0x1a24447891f1362 0x15cc19786830d0a) (w 0xbb2011c0b90176 0x196c44789e50e22 0xb4c168831101f2 0x7405d80b90046))) (q (q (w 0x6c3dd87f10fea 0x30ec3bb8ebb0ae6 0x241f3812d1d86 0x2c61b80050022) (w 0x241f3812d1856 0x378c00a800d0022 0x1c5c18c80048017 0x241f3812d0016)) (q (w 0xff4372400d8022 0x240c2f084f10ae2 0x1a143458041128e 0x13241678abb0332) (w 0x3aec61d87770b86 0xf9c09687170006 0x44006800b0012 0x13240208b128037))))) (q (q (q (q (w 0x6c7618c3b03b2 0xf9c09680151d76 0x3400880090016 0x2e4c589401d8b86) (w 0x30ec0f884c914d6 0x5475d801b1d86 0x2400583e7025a 0x5c00e800d0022)) (q (w 0x4400483e7025a 0x56c0628b548013 0xff4747400b8992 0x1446f8c22801b) (w 0x1fac6598064802b 0x5661b8005002a 0x6e47482ab132d 0xf41fe810916a9))) (q (q (w 0x941dd824711ee 0x14402b8d99003b 0x3662011c0050036 0x6641d68051070e) (w 0xacc15d84d10cb2 0x1401180b7055a 0x8e61580110012 0x72418b831b1291)) (q (w 0x1447488ef132e 0x286a013c00901b6 0x140138051003a 0x763fa87f10f76) (w 0x7cc6cc840d000d 0x1fc400e80b709a2 0x5426480230f76 0x146158c3b1d76)))) (q (q (q (w 0x16400880210012 0x38419340079946 0x83c01281b9036e 0x2400282df0232) (w 0x1c02e801100de 0x38200ac017000f 0x398400a8011004a 0x144c0534007800e)) (q (w 0x28a00ac02f0022 0x7605b80c70876 0x20ba010c3810009 0x20ac55a8de71626) (w 0x4413584330042 0xe7a010c6130012 0x8e030889501d2 0x8601080150c25))) (q (q (w 0x28bc05583d309cd 0x96008825d0866 0x9e01085031856 0xe6c07182791845) (w 0x1e043738a2306a6 0x14004849b0866 0x30ac008850304ba 0x44013802f003a)) (q (w 0x19a00ec0070042 0x331c477874900a2 0x860048011000a 0x1402880671435) (w 0x362013c0090022 0x9c4cb84210e36 0x1eec01187eb0042 0x1a43c2851b0fe2))))))))) (q (q (q (q (q (w 0xc5b54021800a 0x1fec010846b0026 0x4418a80a30fee 0x4400e83151856) (w 0x237c4174003800e 0x1e2c034882a8027 0x24135801311be 0xc003805f000a)) (q (w 0x1d3c1838aee803b 0x208c41581d91626 0x4c46f8083008a 0x44004826b00aa) (w 0x74003805f000a 0x8d402540138006 0x14408481f90126 0x14008801b0016))) (q (q (w 0x2e0278009033a 0xcbc20d815915c5 0xacc156847f0cb2 0x11e4183800b016e) (w 0x212c3ca8b1301c6 0x15cc03484c91846 0x7c461d88df0b86 0x126c3bd8ec31d76)) (q (w 0x140c00280110012 0x1c001801300be 0x17c13587ea8017 0x1fec26485731b12) (w 0x1c3fb87ef0012 0x15cc0828b128027 0x1eec00887fb0992 0x1fd400287ef0fe2)))) (q (q (q (w 0xc00587f70026 0x321c6c44003800e 0x1dfc13580150f4e 0x1edc54c8069127a) (w 0x1c00187b30012 0xe00187a1186a 0x2314101802b0239 0x253401c80b7038a)) (q (w 0x14030806f0012 0x28a005c011025a 0x49c6308eaf009a 0x46403681d5060e) (w 0x2416f803911f6 0x18cc4a3806100de 0x4b40318637126a 0x44000800b000a))) (q (q (w 0x12003c0070006 0x2e18381c500fe 0x474015804d0f55 0x4643d480010016) (w 0x1bc004803911f6 0x600180070022 0x1cc04e4003802e 0x462003c0010006)) (q (w 0xc0008e61024e 0x239a000c0070022 0xe0048011019a 0x1714480803100f5) (w 0xdc0b48051003e 0x1e12003c0050146 0x171429c890100d2 0x2400381970017))))) (q (q (q (q (w 0x402c80030146 0x407880088007 0x4e0218a04800f 0x14e448080ed1259) (w 0x1c05180130b8a 0x1e02c80010006 0xcc1f2809b00b5 0xa340b680350052)) (q (w 0x3345c084d10086 0x5600080090022 0x105400a800b0145 0x1c0cb84e30336) (w 0xc00080590012 0xc0f780b48007 0x1c2001c001000a 0x5c00140078086))) (q (q (w 0x12047398ea68007 0x334772849b06be 0x1c004819b0022 0x4004819b02aa) (w 0x1c5c0e5800e800f 0xcb40d48629051e 0x1434442893f065e 0x1427881910dd2)) (q (w 0x318400480011dca 0x40048ee500ee 0x2e00180110aa2 0xc0038d651856) (w 0x4006800a800f 0x1e0018c2b000e 0x4004819b0025 0x3b9401281f08017)))) (q (q (w 0x461585030012 0x1e00580070006 0x1c00c815300e1 0x12409c400b8002) (w 0x18ac7638d6506b6 0x2c1c01f800b032a 0x14003816f02ca 0x4ca001c0030002)) (q (w 0x400180cb0086 0x90022 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h24 h32 h48 h56 h59 h69 h96 h97 h124 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4054,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1021,(R u48 Z2016 48),Z3353⟩,⟨(R Z379 u24 24),Z1268,(R (R Z2221 u111 111) u123 123),Z3613⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),Z2525,Z3805⟩,⟨(R u48 Z786 48),(R u34 Z1815 34),(R (R Z2800 u120 120) u126 126),Z3941⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u69 Z1065 69),Z2070,Z3424⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),(R Z2271 u112 112),Z3647⟩,⟨Z647,Z1532,(R u59 Z2602 59),Z3850⟩,⟨(R (R Z827 u96 96) u112 112),Z1860,Z2947,Z3964⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4126,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u82 Z1115 82),(R u34 Z2122 34),Z3491⟩,⟨Z522,(R (R Z1390 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z707,(R u34 Z1720 34),(R u56 Z2653 56),Z3895⟩,⟨(R u82 Z914 82),Z1905,(R u63 (R u59 Z3035 59) 63),Z3993⟩⟩,⟨⟨⟨Z320,Z4159,Z320,Z320⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3542⟩,⟨Z585,(R u124 Z1436 124),(R Z2377 u112 112),Z3760⟩,⟨Z752,Z1770,(R (R Z2726 u55 55) u61 61),Z3919⟩,⟨Z970,(R u98 Z1949 98),(R (R Z3201 u61 61) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4059,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u56 (R u48 Z2025 48) 56),Z3373⟩,⟨Z398,(R (R Z1286 u73 73) u81 81),(R u48 Z2228 48),Z3617⟩,⟨Z618,(R u32 Z1501 32),Z2541,Z3813⟩,⟨(R u32 Z791 32),(R u98 Z1828 98),(R (R u56 (R (R Z2881 u24 24) u55 55) 56) u64 64),Z3947⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4108,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u18 Z1081 18),Z2083,Z3439⟩,⟨Z463,(R u59 Z1345 59),Z2294,Z3661⟩,⟨Z654,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R u59 Z2614 59),Z3856⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u5 5),(R (R Z2960 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨(R u69 Z281 69),(R Z4132 u126 126),(R u69 Z281 69),(R u69 Z281 69)⟩,Z1126,(R u34 Z2131 34),Z3498⟩,⟨Z536,Z1394,(R u48 Z2332 48),Z3725⟩,⟨Z718,(R u98 Z1737 98),(R u124 Z2681 124),Z3901⟩,⟨Z924,(R u34 Z1916 34),(R u128 (R u124 Z3108 124) 128),Z4007⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1232 u96 96) u120 120),(R u59 Z2178 59),Z3560⟩,⟨Z590,Z1453,(R u48 Z2450 48),Z3764⟩,⟨(R (R Z774 u95 95) u111 111),Z1789,(R (R Z2747 u119 119) u125 125),Z3924⟩,⟨(R u18 Z984 18),Z1971,Z3319,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4079,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,Z2044,Z3384⟩,⟨Z402,(R u18 Z1303 18),(R Z2247 u60 60),Z3632⟩,⟨Z628,Z1507,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u48 Z795 48),(R u98 Z1838 98),(R u59 Z2914 59),Z3953⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4114,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u18 Z1094 18),Z2096,Z3460⟩,⟨Z498,(R u59 Z1357 59),(R (R Z2302 u47 47) u61 61),Z3680⟩,⟨(R u69 Z664 69),(R u34 (R u1 Z1663 1) 34),Z2630,Z3868⟩,⟨(R u18 Z890 18),Z1886,Z2971,Z3975⟩⟩,⟨⟨⟨Z300,Z4144,Z300,Z300⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R u98 Z2145 98),Z3519⟩,⟨Z557,(R u32 Z1406 32),(R u48 Z2342 48),Z3735⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z3907⟩,⟨Z948,(R u98 Z1932 98),(R u128 (R u124 Z3114 124) 128),Z4018⟩⟩,⟨⟨(R u69 Z340 69),Z1236,(R u59 Z2190 59),Z3589⟩,⟨Z594,(R (R Z1471 u31 31) u61 61),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3774⟩,⟨Z778,Z1799,Z2753,Z3930⟩,⟨(R u82 Z998 82),(R (R Z1984 u47 47) u55 55),Z3327,Z4042⟩⟩⟩,⟨⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1058,(R (R Z2063 u112 112) u120 120),Z3399⟩,⟨(R u1 Z408 1),(R u82 Z1322 82),Z2258,Z3639⟩,⟨Z637,(R u32 Z1514 32),(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z805,Z1850,(R u59 Z2926 59),Z3958⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4119,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u82 Z1108 82),(R (R Z2115 u73 73) u97 97),Z3465⟩,⟨Z513,Z1370,(R (R Z2323 u111 111) u125 125),Z3688⟩,⟨Z681,(R u34 Z1714 34),(R Z2644 u123 123),Z3877⟩,⟨(R u82 Z907 82),(R u69 Z1893 69),(R Z3016 u126 126),Z3981⟩⟩,⟨⟨⟨Z309,(R Z4152 u126 126),Z309,Z309⟩,Z1167,(R u98 Z2154 98),Z3536⟩,⟨(R (R Z564 u67 67) u73 73),(R u124 Z1424 124),Z2354,Z3745⟩,⟨Z735,Z1753,Z2719,Z3913⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1942 98),Z3197,Z4024⟩⟩,⟨⟨(R Z351 u67 67),Z1259,Z2205,Z3596⟩,⟨Z598,Z1481,Z2499,Z3799⟩,⟨Z782,(R u34 Z1810 34),(R u56 Z2767 56),Z3935⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),Z3339,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4055,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1023,(R u56 (R u48 Z2019 48) 56),Z3357⟩,⟨Z384,Z1274,(R (R Z2222 u111 111) u123 123),Z3614⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3806⟩,⟨(R u48 (R u32 Z787 32) 48),Z1824,(R (R Z2801 u120 120) u126 126),Z3943⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4104,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u69 Z1069 69),Z2071,Z3427⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),Z2276,Z3649⟩,⟨Z648,Z1534,(R u59 Z2603 59),Z3852⟩,⟨(R (R Z828 u96 96) u112 112),Z1866,Z2948,Z3965⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4127,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1119 82),(R u34 Z2125 34),Z3493⟩,⟨Z525,(R Z1391 u123 123),Z2329,Z3719⟩,⟨Z713,(R u34 (R Z1729 u2 2) 34),(R u56 Z2654 56),Z3896⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1906 34),(R u63 (R u59 Z3036 59) 63),Z3995⟩⟩,⟨⟨⟨(R Z322 u5 5),(R Z4161 u126 126),(R Z322 u5 5),(R Z322 u5 5)⟩,Z1211,Z2166,Z3543⟩,⟨Z586,(R u124 Z1440 124),(R (R Z2378 u112 112) u126 126),Z3761⟩,⟨(R Z771 u95 95),Z1777,Z2732,Z3920⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),(R Z3203 u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4060,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1044 u5 5),(R u56 (R u48 Z2028 48) 56),Z3375⟩,⟨Z399,Z1288,(R u48 Z2230 48),Z3618⟩,⟨Z619,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R u48 Z792 48),(R u98 Z1829 98),(R (R u56 (R (R Z2883 u24 24) u55 55) 56) u64 64),Z3949⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4109,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u18 Z1082 18),Z2088,Z3445⟩,⟨Z475,(R u59 Z1350 59),(R (R Z2297 u47 47) u61 61),Z3663⟩,⟨(R u69 Z658 69),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2617 u55 55),Z3857⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R (R Z2961 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4141,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1129,(R u34 Z2134 34),Z3500⟩,⟨Z544,(R u32 Z1395 32),(R u48 Z2333 48),Z3726⟩,⟨Z719,(R u98 Z1739 98),(R u124 Z2682 124),Z3902⟩,⟨Z935,(R u34 Z1917 34),(R u128 (R u124 Z3109 124) 128),Z4011⟩⟩,⟨⟨Z334,(R (R Z1233 u96 96) u120 120),(R u59 Z2180 59),Z3561⟩,⟨Z591,Z1455,(R u48 Z2453 48),Z3765⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1794 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),Z3926⟩,⟨(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),Z3321,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4081,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u69 Z1052 69),(R (R Z2058 u112 112) u120 120),Z3388⟩,⟨Z403,(R u18 Z1306 18),(R u124 Z2252 124),Z3633⟩,⟨Z630,Z1509,(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1839 98),(R u59 Z2915 59),Z3954⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4116,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u18 Z1095 18),Z2102,Z3462⟩,⟨(R (R Z509 u66 66) u73 73),(R u59 Z1361 59),Z2307,Z3682⟩,⟨(R Z667 u73 73),(R u34 (R u1 Z1666 1) 34),Z2636,Z3873⟩,⟨(R u18 Z891 18),(R u69 Z1887 69),(R Z2989 u60 60),Z3976⟩⟩,⟨⟨⟨Z306,Z4147,Z306,Z306⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3521⟩,⟨(R (R Z559 u67 67) u73 73),(R u32 Z1411 32),(R u48 Z2343 48),Z3738⟩,⟨Z723,Z1746,Z2706,Z3908⟩,⟨Z950,(R u98 Z1936 98),(R u128 (R u124 Z3115 124) 128),Z4020⟩⟩,⟨⟨(R u69 Z341 69),Z1242,(R Z2192 u47 47),Z3591⟩,⟨Z595,(R (R Z1473 u31 31) u61 61),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3784⟩,⟨Z779,(R u34 Z1801 34),(R u56 Z2755 56),Z3932⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),Z3328,Z4043⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4093,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u69 Z1059 69),Z2064,Z3417⟩,⟨(R u1 Z411 1),(R u82 Z1323 82),(R u124 Z2259 124),Z3641⟩,⟨(R Z639 u5 5),(R u32 Z1515 32),Z2594,Z3832⟩,⟨Z808,Z1852,(R u59 Z2927 59),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4121,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u82 Z1109 82),(R (R Z2116 u73 73) u97 97),Z3467⟩,⟨Z517,Z1375,(R Z2324 u111 111),Z3697⟩,⟨Z694,(R u34 Z1715 34),(R (R Z2645 u119 119) u123 123),Z3878⟩,⟨(R u82 Z909 82),(R u69 Z1894 69),(R u63 (R u59 Z3029 59) 63),Z3983⟩⟩,⟨⟨⟨Z310,Z4153,Z310,Z310⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3538⟩,⟨Z565,Z1428,Z2362,Z3756⟩,⟨(R (R Z747 u31 31) u47 47),Z1763,(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64),Z4026⟩⟩,⟨⟨Z353,Z1260,Z2211,Z3602⟩,⟨Z599,Z1490,Z2511,Z3800⟩,⟨(R u32 Z783 32),(R u34 Z1811 34),(R u56 Z2768 56),Z3937⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3341,(R Z4049 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4057,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1025,(R u48 Z2020 48),Z3359⟩,⟨Z387,(R (R Z1282 u73 73) u81 81),Z2223,Z3615⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3808⟩,⟨(R u32 Z789 32),(R u98 Z1826 98),(R (R Z2805 u120 120) u126 126),Z3944⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4106,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R Z1071 u81 81),Z2076,Z3432⟩,⟨(R u1 Z424 1),Z1337,Z2283,Z3651⟩,⟨(R u69 Z652 69),(R (R Z1548 u96 96) u126 126),(R u59 Z2608 59),Z3854⟩,⟨(R (R Z829 u96 96) u112 112),(R Z1874 u5 5),Z2958,Z3967⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4128,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1120 82),(R u34 Z2126 34),Z3495⟩,⟨Z529,(R (R Z1392 u95 95) u123 123),(R u48 Z2330 48),Z3721⟩,⟨Z716,(R u98 Z1735 98),(R u56 Z2666 56),Z3897⟩,⟨Z917,(R u34 Z1910 34),(R u63 (R u59 Z3037 59) 63),Z3997⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4166 u126 126),(R u69 Z328 69),(R u69 Z328 69)⟩,Z1214,Z2170,Z3553⟩,⟨Z587,(R Z1441 u96 96),(R (R Z2379 u112 112) u126 126),Z3762⟩,⟨(R Z772 u111 111),Z1778,Z2733,Z3922⟩,⟨(R u18 Z973 18),Z1955,Z3317,(R Z4033 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1046 u5 5),(R u56 (R u48 Z2031 48) 56),Z3378⟩,⟨Z400,(R u18 Z1297 18),(R u48 Z2236 48),Z3619⟩,⟨Z621,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1836 98),(R (R u56 (R (R Z2884 u24 24) u55 55) 56) u64 64),Z3950⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4111,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u18 Z1083 18),Z2091,Z3446⟩,⟨(R Z484 u2 2),(R u59 Z1351 59),(R (R Z2299 u47 47) u61 61),Z3665⟩,⟨(R u69 Z659 69),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),Z2623,Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R (R Z2964 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u34 Z2135 34),Z3505⟩,⟨Z545,(R u32 Z1399 32),Z2339,Z3729⟩,⟨Z720,(R u98 Z1740 98),(R u124 Z2693 124),Z3904⟩,⟨Z936,(R u34 Z1918 34),(R u128 (R u124 Z3110 124) 128),(R Z4015 u126 126)⟩⟩,⟨⟨Z335,(R (R Z1234 u96 96) u120 120),(R u59 Z2184 59),Z3572⟩,⟨Z592,(R (R Z1469 u31 31) u61 61),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3767⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),(R (R Z2750 u119 119) u125 125),Z3928⟩,⟨(R u18 Z986 18),(R (R Z1982 u47 47) u55 55),Z3323,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,(R (R Z2061 u112 112) u120 120),Z3395⟩,⟨Z404,(R u82 Z1316 82),Z2253,Z3635⟩,⟨Z631,Z1510,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1840 98),(R u59 Z2916 59),Z3955⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4117,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u82 Z1103 82),(R (R Z2112 u73 73) u97 97),Z3463⟩,⟨(R (R Z510 u66 66) u73 73),(R Z1362 u31 31),Z2309,Z3684⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨(R u18 (R Z900 u2 2) 18),(R u69 Z1888 69),(R u124 Z2994 124),Z3978⟩⟩,⟨⟨⟨Z307,Z4148,Z307,Z307⟩,Z1156,(R u98 Z2151 98),Z3524⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1418 u60 60),(R u48 Z2344 48),Z3739⟩,⟨Z724,Z1751,Z2707,Z3911⟩,⟨Z952,(R u98 Z1937 98),(R u128 (R u124 Z3116 124) 128),Z4022⟩⟩,⟨⟨(R u69 Z342 69),Z1248,Z2198,Z3594⟩,⟨Z596,Z1478,(R (R u48 Z2461 48) u64 64),Z3793⟩,⟨(R u32 Z780 32),(R u34 Z1802 34),(R u56 Z2756 56),Z3933⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),Z3335,Z4044⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4097,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u69 Z1063 69),Z2065,Z3420⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),(R u124 Z2265 124),Z3642⟩,⟨(R Z643 u5 5),(R u32 Z1516 32),(R u59 Z2596 59),Z3848⟩,⟨Z814,Z1854,(R u59 Z2928 59),Z3961⟩⟩,⟨⟨⟨(R u69 Z244 69),(R Z4123 u126 126),(R u69 Z244 69),(R u69 Z244 69)⟩,(R u82 Z1113 82),Z2117,Z3488⟩,⟨Z518,Z1381,(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z695,(R u34 Z1716 34),(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨(R u82 Z910 82),(R u69 Z1898 69),(R u63 (R u59 Z3030 59) 63),Z3985⟩⟩,⟨⟨⟨Z317,Z4155,Z317,Z317⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3539⟩,⟨Z574,(R u124 Z1429 124),Z2364,Z3758⟩,⟨(R (R Z748 u31 31) u47 47),Z1768,(R (R Z2722 u55 55) u61 61),(R Z3917 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1944 98),(R (R Z3199 u61 61) u64 64),Z4027⟩⟩,⟨⟨(R Z377 u24 24),Z1262,(R (R Z2217 u111 111) u123 123),Z3603⟩,⟨Z600,(R Z1494 u95 95),Z2512,Z3801⟩,⟨(R u48 Z784 48),(R u34 Z1813 34),Z2778,(R Z3939 u126 126)⟩,⟨(R u82 Z1010 82),Z2011,Z3351,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z4058,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u56 Z2021 56),Z3372⟩,⟨Z395,(R (R Z1285 u73 73) u81 81),(R u48 Z2224 48),Z3616⟩,⟨Z617,Z1500,(R (R Z2539 u81 81) u97 97),Z3809⟩,⟨(R u48 Z790 48),(R u98 Z1827 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4107,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1076,Z2077,Z3434⟩,⟨(R u1 Z426 1),Z1341,Z2285,Z3654⟩,⟨(R u69 Z653 69),(R (R Z1552 u96 96) u126 126),(R u59 Z2609 59),Z3855⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1875 u5 5),(R (R Z2959 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4130,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u82 Z1121 82),(R u34 Z2128 34),Z3496⟩,⟨Z531,(R (R Z1393 u95 95) u123 123),(R u48 Z2331 48),Z3724⟩,⟨Z717,(R u98 Z1736 98),(R Z2671 u60 60),Z3900⟩,⟨Z922,(R u34 Z1911 34),(R (R u59 Z3042 59) u60 60),Z4005⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1230 u96 96) u120 120),(R u59 Z2173 59),Z3559⟩,⟨Z588,Z1447,(R (R Z2381 u112 112) u126 126),Z3763⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,Z2745,Z3923⟩,⟨(R u18 Z974 18),Z1958,Z3318,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4064 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1048 u5 5),Z2041,Z3380⟩,⟨Z401,(R u18 Z1299 18),(R u48 Z2241 48),Z3620⟩,⟨Z622,(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u32 Z794 32),(R u98 Z1837 98),Z2912,Z3951⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4113 u126 126),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u18 Z1093 18),Z2093,Z3456⟩,⟨Z497,(R u59 Z1356 59),(R (R Z2300 u47 47) u61 61),Z3670⟩,⟨Z660,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z2624,Z3866⟩,⟨(R u18 Z886 18),(R u69 Z1882 69),Z2965,Z3974⟩⟩,⟨⟨⟨Z288,Z4143,Z288,Z288⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u34 Z2137 34),Z3517⟩,⟨Z548,(R u32 Z1400 32),(R u48 Z2341 48),Z3733⟩,⟨Z721,(R u98 Z1742 98),(R Z2696 u120 120),Z3906⟩,⟨Z941,(R u34 Z1922 34),(R u124 Z3113 124),Z4017⟩⟩,⟨⟨Z336,Z1235,(R u59 Z2186 59),Z3582⟩,⟨Z593,(R (R Z1470 u31 31) u61 61),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3773⟩,⟨Z777,(R (R Z1796 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),Z3929⟩,⟨(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),Z3325,Z4040⟩⟩⟩,⟨⟨⟨⟨Z150,Z4088,Z150,Z150⟩,(R u69 Z1057 69),(R (R Z2062 u112 112) u120 120),Z3397⟩,⟨Z405,(R u82 Z1319 82),(R u124 Z2257 124),Z3637⟩,⟨Z634,(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z804,(R u98 Z1841 98),Z2922,Z3956⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4118,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u82 Z1107 82),(R (R Z2114 u73 73) u97 97),Z3464⟩,⟨Z512,Z1369,Z2311,Z3686⟩,⟨Z680,(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨(R u82 Z906 82),Z1892,(R u124 Z2995 124),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z308,(R Z4151 u126 126),Z308,Z308⟩,Z1161,(R u98 Z2152 98),Z3525⟩,⟨(R (R Z562 u67 67) u73 73),Z1423,(R u48 Z2345 48),Z3741⟩,⟨Z726,Z1752,Z2710,Z3912⟩,⟨Z961,(R u98 Z1938 98),(R u124 (R Z3121 u123 123) 124),Z4023⟩⟩,⟨⟨Z346,Z1254,Z2200,Z3595⟩,⟨Z597,Z1479,Z2488,Z3794⟩,⟨(R u48 Z781 48),(R u34 Z1803 34),(R u56 Z2757 56),Z3934⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),Z3337,Z4045⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4101 u126 126),Z184,Z184⟩,Z1064,Z2068,Z3422⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),(R u124 Z2269 124),Z3644⟩,⟨(R u69 Z646 69),Z1525,Z2598,Z3849⟩,⟨(R (R Z826 u96 96) u112 112),Z1855,Z2946,Z3963⟩⟩,⟨⟨⟨Z247,Z4125,Z247,Z247⟩,(R u82 Z1114 82),(R u34 Z2119 34),Z3489⟩,⟨Z519,(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z701,(R u34 Z1719 34),Z2647,Z3881⟩,⟨(R u82 Z912 82),(R Z1899 u97 97),(R u63 (R u59 Z3031 59) 63),Z3989⟩⟩,⟨⟨⟨Z318,(R Z4157 u126 126),Z318,Z318⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3540⟩,⟨Z575,(R u124 Z1430 124),(R (R Z2376 u112 112) u126 126),Z3759⟩,⟨(R (R Z749 u31 31) u47 47),Z1769,(R (R Z2724 u55 55) u61 61),Z3918⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),Z4028⟩⟩,⟨⟨(R Z378 u24 24),Z1265,(R (R Z2219 u111 111) u123 123),Z3604⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),Z2513,Z3803⟩,⟨(R u32 Z785 32),(R u34 Z1814 34),Z2789,Z3940⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),Z3352,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
