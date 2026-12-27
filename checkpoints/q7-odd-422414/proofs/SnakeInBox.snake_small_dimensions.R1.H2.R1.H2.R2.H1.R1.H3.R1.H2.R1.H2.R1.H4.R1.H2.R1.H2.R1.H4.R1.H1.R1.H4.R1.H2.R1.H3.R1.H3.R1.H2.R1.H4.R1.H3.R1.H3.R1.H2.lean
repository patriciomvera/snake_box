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
private def s2456320 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 614467) (lf 16443662549) (lf 126458199326806)) (node (lf 117658348617879) (lf 15906513101) (lf 3473723) (lf 117658348617879)) (node (lf 88521357631633) (lf 119311441649815) (lf 3309941) (lf 88521357631633)) (node (lf 3825639475) (lf 958565) (lf 126454441230366) (lf 3825639475))) (node (node (lf 10537279629) (lf 118211393167559) (lf 134155989614776) (lf 1876092)) (node (lf 32437539397651) (lf 1712209) (lf 3342663) (lf 32437539397651)) (node (lf 125356406571176) (lf 119311441666201) (lf 10604380190) (lf 125356406571176)) (node (lf 3825655831) (lf 127558852591782) (lf 13825851470) (lf 3825655831))) (node (node (lf 720655664502898824) (lf 15638012103) (lf 3547567) (lf 720655664502898824)) (node (lf 85837127663781805736280076) (lf 102158438002440724053245970) (lf 3473755) (lf 85837127663781805736280076)) (node (lf 163834346430498) (lf 120960977551514) (lf 100065759117336) (lf 163834346430498)) (node (lf 12416639145) (lf 129758144512202) (lf 126456051843126) (lf 12416639145))) (node (node (lf 117108525703317) (lf 14698520779) (lf 3227941) (lf 117108525703317)) (node (lf 720663361889681550) (lf 16443416787) (lf 3309929) (lf 720663361889681550)) (node (lf 11745443982) (lf 121510263619740) (lf 117658213859356) (lf 11745443982)) (node (lf 1548349) (lf 7852679251) (lf 14630469699) (lf 1548349)))) (node (node (node (lf 92919001391241) (lf 11953940565911115726914) (lf 942167) (lf 14630559834)) (node (lf 48932092846101) (lf 8707854109071898132620) (lf 3375425) (lf 48932092846101)) (node (lf 88521290481808) (lf 118761685827734) (lf 3449251) (lf 88521290481808)) (node (lf 7852204085) (lf 2007269) (lf 1425443) (lf 7852204085))) (node (node (lf 43432789794823) (lf 117661570236615) (lf 1711436585126035516) (lf 133056611369066)) (node (lf 50031738740763) (lf 663629) (lf 3359055) (lf 50031738740763)) (node (lf 127005338443943) (lf 1794139) (lf 1179715) (lf 127005338443943)) (node (lf 101717107957911) (lf 1621353597059760200) (lf 1876142) (lf 101717107957911))) (node (node (lf 936836693155233928) (lf 15638143177) (lf 3277077) (lf 936836693155233928)) (node (lf 121506572181645) (lf 133605361377491) (lf 3375457) (lf 121506572181645)) (node (lf 129205167038635) (lf 6241869901) (lf 119856968712216) (lf 129205167038635)) (node (lf 833265998702641304) (lf 1941613) (lf 12482797626) (lf 833265998702641304))) (node (node (lf 17044108140563) (lf 15772377291) (lf 3309863) (lf 17044108140563)) (node (lf 87971601760398) (lf 16443482325) (lf 3441003) (lf 87971601760398)) (node (lf 32439284441139) (lf 193519952724000) (lf 128653330300956) (lf 32439284441139)) (node (lf 68723570860085) (lf 7718199347) (lf 1015875) (lf 68723570860085)))) (node (node (node (lf 1663117) (lf 1876173) (lf 712759) (lf 133055537627226)) (node (lf 84122774184073) (lf 1504246261309063182) (lf 3522881) (lf 84122774184073)) (node (lf 417827) (lf 5973401673) (lf 3391869) (lf 417827)) (node (lf 12148170901) (lf 6913024071) (lf 14630469667) (lf 12148170901))) (node (node (lf 13892722831) (lf 5973286983) (lf 3195139) (lf 13892722831)) (node (lf 120407194837147) (lf 114912791199944) (lf 3539279) (lf 120407194837147)) (node (lf 126455515512999) (lf 1558296054712647706) (lf 1876112) (lf 126455515512999)) (node (lf 101167352037526) (lf 1049465172316979368) (lf 1425532) (lf 101167352037526))) (node (node (lf 3422740499) (lf 58829979639883) (lf 3522845) (lf 3422740499)) (node (lf 8117414157133615939724) (lf 133055538446547) (lf 3514795) (lf 8117414157133615939724)) (node (lf 15772016811) (lf 8389369941) (lf 10201563160) (lf 15772016811)) (node (lf 1414163272303001626) (lf 130307900154029) (lf 12483076154) (lf 1414163272303001626))) (node (node (lf 30238650327047) (lf 6241787981) (lf 3326251) (lf 30238650327047)) (node (lf 2214846489) (lf 5973401671) (lf 3375473) (lf 2214846489)) (node (lf 102816619602099) (lf 106994141352965631956762658) (lf 100066161770526) (lf 102816619602099)) (node (lf 103916399665309) (lf 133605898215603) (lf 15369617486) (lf 103916399665309)))) (node (node (node (lf 1400987) (lf 56630151028807) (lf 2007225) (lf 15705350250)) (node (lf 1269787) (lf 936862535504150670) (lf 3227973) (lf 1269787)) (node (lf 1482921) (lf 12691760790363645214744) (lf 3539325) (lf 1482921)) (node (lf 12685058197) (lf 128108608413863) (lf 1015843) (lf 12685058197))) (node (node (lf 11745353871) (lf 7047159881) (lf 3326211) (lf 11745353871)) (node (lf 12550660251) (lf 1728595) (lf 3424599) (lf 12550660251)) (node (lf 11342766217) (lf 121510733439131) (lf 1179772) (lf 11342766217)) (node (lf 3825655833) (lf 1630362445917470762) (lf 117659958689846) (lf 3825655833))) (node (node (lf 5570453523) (lf 120410416455883) (lf 3490079) (lf 5570453523)) (node (lf 17044242358287) (lf 5973385237) (lf 3309923) (lf 17044242358287)) (node (lf 15906218155) (lf 121510733389981) (lf 100066027552796) (lf 15906218155)) (node (lf 103366643826858) (lf 860241) (lf 133053390143546) (lf 103366643826858))) (node (node (lf 118208171548823) (lf 14832738507) (lf 3359031) (lf 118208171548823)) (node (lf 2214830105) (lf 5839052823) (lf 3482023) (lf 2214830105)) (node (lf 102266796671155) (lf 133056343867619) (lf 117658348077086) (lf 102266796671155)) (node (lf 499745) (lf 133605831098546) (lf 13825441870) (lf 499745))))) (node (node (node (node (lf 1543626759) (lf 680003) (lf 16443662517) (lf 128657222615126)) (node (lf 117659959230615) (lf 15906611405) (lf 3506491) (lf 117659959230615)) (node (lf 88521357598865) (lf 118211661586583) (lf 3342709) (lf 88521357598865)) (node (lf 7852171315) (lf 1876195) (lf 128653464518686) (lf 7852171315))) (node (node (lf 13758603405) (lf 127007486189767) (lf 1711436585663037532) (lf 128658296356966)) (node (lf 50031738724379) (lf 5436465229) (lf 3162443) (lf 50031738724379)) (node (lf 1368103) (lf 14564384921) (lf 1425552) (lf 1368103)) (node (lf 3691405335) (lf 127008761233574) (lf 14362722390) (lf 3691405335))) (node (node (lf 7674566190327676371080) (lf 13490512009) (lf 3383707) (lf 7674566190327676371080)) (node (lf 121506840682651) (lf 120410953392339) (lf 3490139) (lf 121506840682651)) (node (lf 102816082665643) (lf 120410617757850) (lf 102264782405656) (lf 102816082665643)) (node (lf 12416639129) (lf 129758144512170) (lf 128655075131446) (lf 12416639129))) (node (node (lf 116560313385109) (lf 129207314800843) (lf 3260709) (lf 116560313385109)) (node (lf 720663361889681550) (lf 14295916693) (lf 3342697) (lf 720663361889681550)) (node (lf 11745411214) (lf 193520221225040) (lf 119857237147676) (lf 11745411214)) (node (lf 4094124085) (lf 7852679219) (lf 15435874371) (lf 4094124085)))) (node (node (node (lf 110511187435657) (lf 1679561) (lf 942135) (lf 15369715802)) (node (lf 84628054144109948558278664) (lf 1695823) (lf 3408193) (lf 84628054144109948558278664)) (node (lf 88521156264080) (lf 118211594469526) (lf 3187075) (lf 88521156264080)) (node (lf 7852236853) (lf 1892455) (lf 12214255651) (lf 7852236853))) (node (node (lf 148439304364038) (lf 126457663258823) (lf 14020088509751603462204) (lf 15704490090)) (node (lf 50031738707987) (lf 663625) (lf 3408207) (lf 50031738707987)) (node (lf 127005875314855) (lf 51133398278171) (lf 13825605710) (lf 127005875314855)) (node (lf 100617327796375) (lf 15638257865) (lf 15436464230) (lf 100617327796375))) (node (node (lf 936836693155217544) (lf 14564270217) (lf 3522841) (lf 936836693155217544)) (node (lf 121508719730837) (lf 119861130461395) (lf 3408225) (lf 121508719730837)) (node (lf 15772000427) (lf 8389369947) (lf 126454038577176) (lf 15772000427)) (node (lf 1531963) (lf 8389501035) (lf 113262180548666) (lf 1531963))) (node (node (lf 17044108140551) (lf 1053962173398221003) (lf 3162411) (lf 17044108140551)) (node (lf 87421510402190) (lf 14832803989) (lf 3457387) (lf 87421510402190)) (node (lf 32439284424723) (lf 1859683) (lf 133051376877596) (lf 32439284424723)) (node (lf 68723570860061) (lf 134706483716307) (lf 117661569302606) (lf 68723570860061)))) (node (node (node (lf 1269903) (lf 125358554317000) (lf 1684408939645157430) (lf 14630748250)) (node (lf 7969822190145161576596) (lf 1504246261309030414) (lf 3547567) (lf 7969822190145161576596)) (node (lf 811043) (lf 5973401625) (lf 3416479) (lf 811043)) (node (lf 16443154611) (lf 13208337187768711561254) (lf 15435874339) (lf 16443154611))) (node (node (lf 96217938927759) (lf 7047028807) (lf 3227907) (lf 96217938927759)) (node (lf 12550643867) (lf 114912791199888) (lf 3277139) (lf 12550643867)) (node (lf 126456052383911) (lf 1558296054712582170) (lf 15436218470) (lf 126456052383911)) (node (lf 100617260679318) (lf 1925227) (lf 102266795671606) (lf 100617260679318))) (node (node (lf 5570224147) (lf 12175256455500821782594) (lf 3359007) (lf 5570224147)) (node (lf 8117414155484147122316) (lf 7852433491) (lf 3539297) (lf 8117414155484147122316)) (node (lf 15772115115) (lf 8389369933) (lf 86871887822876) (lf 15772115115)) (node (lf 1414163272302936090) (lf 130307833233580) (lf 15369453626) (lf 1414163272302936090))) (node (node (lf 47830836371463) (lf 5436448781) (lf 3162419) (lf 47830836371463)) (node (lf 2214846489) (lf 5973401623) (lf 3408241) (lf 2214846489)) (node (lf 133602945179827) (lf 106994141370980030466244642) (lf 102265185058846) (lf 133602945179827)) (node (lf 103916399599773) (lf 134156727894226) (lf 126457662455886) (lf 103916399599773)))) (node (node (node (lf 1663131) (lf 47834057990151) (lf 1908953) (lf 16241279077)) (node (lf 17044376608787) (lf 114363102478478) (lf 3293509) (lf 17044376608787)) (node (lf 1876137) (lf 14564384981) (lf 3383707) (lf 1876137)) (node (lf 1499191) (lf 127008828350631) (lf 12215238710) (lf 1499191))) (node (node (lf 13892837519) (lf 5973286921) (lf 3350935) (lf 13892837519)) (node (lf 14698143899) (lf 63228026200147) (lf 3211609) (lf 14698143899)) (node (lf 15637749927) (lf 121510733373595) (lf 85772107743256) (lf 15637749927)) (node (lf 3825639449) (lf 1630362445917274154) (lf 119858981978166) (lf 3825639449))) (node (node (lf 10182981059645284720658) (lf 129206509478091) (lf 3522847) (lf 10182981059645284720658)) (node (lf 1288047087694594070) (lf 7852433429) (lf 3342691) (lf 1288047087694594070)) (node (lf 15906349229) (lf 121510666338508) (lf 102265050841116) (lf 15906349229)) (node (lf 103366643826842) (lf 202317388120144) (lf 12483264570) (lf 103366643826842))) (node (node (lf 118209782161559) (lf 15906480331) (lf 3522871) (lf 118209782161559)) (node (lf 270365) (lf 12617969311018801217558) (lf 3506545) (lf 270365)) (node (lf 133053122248883) (lf 133056612303075) (lf 119857371365406) (lf 133053122248883)) (node (lf 466977) (lf 2007157) (lf 119861129461846) (lf 466977))))) (node (node (node (node (lf 4764852231) (lf 811075) (lf 1103514964915290292) (lf 133055269191766)) (node (lf 117659959279767) (lf 14832738445) (lf 3522875) (lf 117659959279767)) (node (lf 88521223381137) (lf 118761685926086) (lf 3211639) (lf 88521223381137)) (node (lf 4094107701) (lf 1908965) (lf 133051511095326) (lf 4094107701))) (node (node (lf 112710479126669) (lf 127008023060679) (lf 1711436585663037500) (lf 133056342933606)) (node (lf 32437673615379) (lf 5436465225) (lf 3244363) (lf 32437673615379)) (node (lf 1324087979878400006) (lf 14564368537) (lf 12214992950) (lf 1324087979878400006)) (node (lf 11437233557518980268054) (lf 1908841) (lf 14631157850) (lf 11437233557518980268054))) (node (node (lf 936828446616682632) (lf 14564335817) (lf 3424519) (lf 936828446616682632)) (node (lf 121508719730843) (lf 133605092925651) (lf 3539291) (lf 121508719730843)) (node (lf 11745468587) (lf 1810525) (lf 10201096216) (lf 11745468587)) (node (lf 12416622745) (lf 129758144315562) (lf 133053121708086) (lf 12416622745))) (node (node (lf 116560313417877) (lf 14698537163) (lf 3309861) (lf 116560313417877)) (node (lf 87971601793174) (lf 14832836821) (lf 3359083) (lf 87971601793174)) (node (lf 96218677297294) (lf 193520221224992) (lf 15369207836) (lf 96218677297294)) (node (lf 4094124061) (lf 7718330451) (lf 15704342595) (lf 4094124061)))) (node (node (node (lf 1171597) (lf 1745097) (lf 843863) (lf 126458467762266)) (node (lf 84628054252200188107210772) (lf 43435743043599) (lf 3473729) (lf 84628054252200188107210772)) (node (lf 319523) (lf 1777753) (lf 3219847) (lf 319523)) (node (lf 12416622771) (lf 7047274595) (lf 12482723875) (lf 12416622771))) (node (node (lf 10671497359) (lf 126458200129735) (lf 3162371) (lf 16241361010)) (node (lf 10671595675) (lf 114912858316945) (lf 3457359) (lf 10671595675)) (node (lf 127005875364007) (lf 50033349713947) (lf 14362476630) (lf 127005875364007)) (node (lf 101167352135846) (lf 15638257833) (lf 15704899690) (lf 101167352135846))) (node (node (lf 1543675923) (lf 1663051) (lf 3375389) (lf 1543675923)) (node (lf 6936696433977169445004) (lf 133055269994707) (lf 3473761) (lf 6936696433977169445004)) (node (lf 12550791339) (lf 6241869853) (lf 128653061865496) (lf 12550791339)) (node (lf 33539064487963) (lf 7315742797) (lf 117660227125306) (lf 33539064487963))) (node (node (lf 30238650343447) (lf 1679437) (lf 3244331) (lf 30238650343447)) (node (lf 1318945) (lf 1761367) (lf 3506539) (lf 1318945)) (node (lf 92487031301390908245950482) (lf 63229100089443) (lf 10469998620) (lf 92487031301390908245950482)) (node (lf 8389107765) (lf 134706483716275) (lf 119860592590926) (lf 8389107765)))) (node (node (node (lf 1400975) (lf 1630279) (lf 2007273) (lf 15435874405)) (node (lf 7969822190145161576584) (lf 1504245711217672206) (lf 3178821) (lf 7969822190145161576584)) (node (lf 160535408967714) (lf 5973385241) (lf 3473789) (lf 160535408967714)) (node (lf 12685090997) (lf 128108608643271) (lf 15704342563) (lf 12685090997))) (node (node (lf 113810124972175) (lf 4899528713) (lf 3260675) (lf 113810124972175)) (node (lf 14698127515) (lf 114912791167120) (lf 3342675) (lf 14698127515)) (node (lf 126456052433063) (lf 1558295504352788506) (lf 15704653930) (lf 126456052433063)) (node (lf 1515577) (lf 58830516477995) (lf 12214362166) (lf 1515577))) (node (node (lf 3422773267) (lf 12175328513094859710530) (lf 3408159) (lf 3422773267)) (node (lf 1302559) (lf 5704933397) (lf 3162467) (lf 1302559)) (node (lf 1053944579064430763) (lf 8389369885) (lf 10469269532) (lf 1053944579064430763)) (node (lf 1414162721943142426) (lf 130307430383788) (lf 126456320278586) (lf 1414162721943142426))) (node (node (lf 47832447049751) (lf 7315628109) (lf 3277107) (lf 47832447049751)) (node (lf 270367) (lf 5839151175) (lf 3441009) (lf 270367)) (node (lf 133603213615283) (lf 133606435250403) (lf 10603749406) (lf 133603213615283)) (node (lf 103915929829532) (lf 134156727894194) (lf 128656685744206) (lf 103915929829532)))) (node (node (node (lf 1663147) (lf 56630151012359) (lf 1908921) (lf 16242221170)) (node (lf 32437673631771) (lf 114363102445710) (lf 3342661) (lf 32437673631771)) (node (lf 1876141) (lf 119311441764505) (lf 10201727000) (lf 1876141)) (node (lf 3825655859) (lf 127558852821190) (lf 12483674170) (lf 3825655859))) (node (node (lf 13892968591) (lf 14027399367) (lf 3482023) (lf 13892968591)) (node (lf 14698373275) (lf 63228026216531) (lf 3359067) (lf 14698373275)) (node (lf 1400875) (lf 120960977617098) (lf 86871619387416) (lf 1400875)) (node (lf 12416639157) (lf 1630361895557480490) (lf 12214640694) (lf 12416639157))) (node (node (lf 10182981059645553156114) (lf 13893214411) (lf 3178789) (lf 10182981059645553156114)) (node (lf 1288047087694594062) (lf 14564368595) (lf 3359079) (lf 1288047087694594062)) (node (lf 15906218125) (lf 121510666338460) (lf 10469531676) (lf 15906218125)) (node (lf 103366643761306) (lf 1990771) (lf 13825065027) (lf 103366643761306))) (node (node (lf 118209782210711) (lf 13758980237) (lf 3359035) (lf 118209782210711)) (node (lf 270361) (lf 119311441748167) (lf 3539313) (lf 270361)) (node (lf 133053390684339) (lf 827491) (lf 10604027934) (lf 133053390684339)) (node (lf 175925887434784) (lf 68727329415221) (lf 14362124374) (lf 175925887434784))))) (node (node (node (node (lf 79187223900077411688054791) (lf 696393) (lf 942183) (lf 14362312790)) (node (lf 48932092846103) (lf 15906480269) (lf 3350935) (lf 48932092846103)) (node (lf 88521290514584) (lf 118761685926038) (lf 3252619) (lf 88521290514584)) (node (lf 3825639445) (lf 1941733) (lf 10604216350) (lf 3825639445))) (node (node (lf 1171471) (lf 127008023109831) (lf 1711436585662906428) (lf 15436054630)) (node (lf 50029859659795) (lf 663631) (lf 3293515) (lf 50029859659795)) (node (lf 100617059377319) (lf 14564270233) (lf 12483428410) (lf 100617059377319)) (node (lf 101717107957927) (lf 7047274569) (lf 1425509) (lf 101717107957927))) (node (node (lf 936836693155233932) (lf 15638077641) (lf 3244303) (lf 936836693155233932)) (node (lf 121508719763613) (lf 133605361361107) (lf 3318163) (lf 121508719763613)) (node (lf 12550774955) (lf 6241869909) (lf 113259898847256) (lf 12550774955)) (node (lf 12416524441) (lf 129207784521898) (lf 12214829110) (lf 12416524441))) (node (node (lf 1237015) (lf 15772278987) (lf 3326245) (lf 1237015)) (node (lf 87971601793166) (lf 16443449557) (lf 3391851) (lf 87971601793166)) (node (lf 1466419) (lf 193520221159456) (lf 126454307012636) (lf 1466419)) (node (lf 8389107771) (lf 7718330419) (lf 16241279043) (lf 8389107771)))) (node (node (node (lf 1400973) (lf 1745101) (lf 843831) (lf 128657491050586)) (node (lf 84628054252200188107210760) (lf 1504246261309063238) (lf 3506497) (lf 84628054252200188107210760)) (node (lf 352291) (lf 5973401685) (lf 3375485) (lf 352291)) (node (lf 12685058227) (lf 7047274567) (lf 14362001443) (lf 12685058227))) (node (node (lf 11745239183) (lf 1646665) (lf 3187075) (lf 11745239183)) (node (lf 102815008792731) (lf 114912858284177) (lf 3490127) (lf 102815008792731)) (node (lf 100067236446375) (lf 1558296054712647754) (lf 14630912090) (lf 100067236446375)) (node (lf 101167352135830) (lf 15638012073) (lf 16241770610) (lf 101167352135830))) (node (node (lf 5570207763) (lf 58829174317131) (lf 3490077) (lf 5570207763)) (node (lf 8117288054694580748428) (lf 133055538430163) (lf 3490145) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 68725718605853) (lf 133051108442136) (lf 129205167055019)) (node (lf 1414163272303001642) (lf 8389501005) (lf 119859250413626) (lf 1414163272303001642))) (node (node (lf 47830836371475) (lf 6241755211) (lf 3309867) (lf 47830836371475)) (node (lf 2214846493) (lf 5973401683) (lf 3285391) (lf 2214846493)) (node (lf 92487031319405306755432466) (lf 106993846205060452603936802) (lf 11678236702) (lf 92487031319405306755432466)) (node (lf 8389107741) (lf 134706483585203) (lf 13825253454) (lf 8389107741)))) (node (node (node (lf 1663119) (lf 47834058006599) (lf 2007257) (lf 15436914790)) (node (lf 7969822190145161560200) (lf 114363102478534) (lf 3195205) (lf 7969822190145161560200)) (node (lf 1417385) (lf 5973286937) (lf 3506557) (lf 1417385)) (node (lf 12416622741) (lf 128108608643239) (lf 16241279011) (lf 12416622741))) (node (node (lf 113811198713999) (lf 5973352521) (lf 3293443) (lf 113811198713999)) (node (lf 120409073885339) (lf 114912656949392) (lf 3359063) (lf 120409073885339)) (node (lf 12416524455) (lf 121510733439179) (lf 16241524850) (lf 12416524455)) (node (lf 3825655861) (lf 1630362445917470794) (lf 113261912113206) (lf 3825655861))) (node (node (lf 5570256915) (lf 12175328519691929477186) (lf 3473695) (lf 5570256915)) (node (lf 18144022454287) (lf 7852466261) (lf 3195235) (lf 18144022454287)) (node (lf 12684992683) (lf 121510733455517) (lf 11678220316) (lf 12684992683)) (node (lf 103916399648939) (lf 893009) (lf 128655343566906) (lf 103916399648939))) (node (node (lf 100615985504407) (lf 14027432139) (lf 3309875) (lf 100615985504407)) (node (lf 2214830105) (lf 5839151127) (lf 3457393) (lf 2214830105)) (node (lf 133603213631667) (lf 128658297356515) (lf 113260301500446) (lf 133603213631667)) (node (lf 499769) (lf 134156727763122) (lf 133054732320846) (lf 499769)))) (node (node (node (lf 909820593553129612) (lf 98531217821732469624815622) (lf 1777849) (lf 1015909)) (node (lf 50029859676187) (lf 113813011087502) (lf 3211591) (lf 50029859676187)) (node (lf 1876149) (lf 14564384969) (lf 10470162460) (lf 1876149)) (node (lf 3825655847) (lf 127558852821158) (lf 1425475) (lf 3825655847))) (node (node (lf 113811198828687) (lf 14564270279) (lf 3514795) (lf 113811198828687)) (node (lf 85837127663781805736280084) (lf 63228026183699) (lf 3391835) (lf 85837127663781805736280084)) (node (lf 163831125205026) (lf 120960977617050) (lf 11678187544) (lf 163831125205026)) (node (lf 101717107875993) (lf 130307900334251) (lf 15369420854) (lf 101717107875993))) (node (node (lf 99516339658901) (lf 129207314784459) (lf 3195173) (lf 99516339658901)) (node (lf 1288047087694561294) (lf 14832804051) (lf 3211625) (lf 1288047087694561294)) (node (lf 11745444006) (lf 121510666272924) (lf 113260167282716) (lf 11745444006)) (node (lf 102816283967642) (lf 7852679267) (lf 14362001475) (lf 102816283967642))) (node (node (lf 100066162573463) (lf 14832771277) (lf 3391803) (lf 100066162573463)) (node (lf 88521357631641) (lf 119311441748119) (lf 3277173) (lf 88521357631641)) (node (lf 1482805) (lf 860261) (lf 15369224222) (lf 1482805)) (node (lf 581699) (lf 13724904574675183108148) (lf 15369683030) (lf 581699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3a317c2c90609 0x9141094631854e 0xa7c11e829a8c67 0x137628d84dc8c6b) (w 0x122431bc51b08a5 0x36a31dc0db0c73 0x5414d463d8152 0x1906156829a8c7f)) (q (w 0x11042484643806e 0x19161ba839c8923 0x84a323c0150789 0x3d41b443218642) (w 0x183405485d48c93 0x193631b84c88c97 0x146c23e464f81be 0x126c26384648ca3))) (q (q (w 0xcf2329c209022a 0x6d40d7465584c6 0x196613b86328caf 0x974109465b853a) (w 0x146c278465d8442 0x198600b829c8cbf 0x198e15682af0425 0x199614f86350459)) (q (w 0x37222dc44108b5 0x19a607a86678152 0x11ca32dc65b053d 0x4540b6845d0a16) (w 0x19ae03e80ea88e7 0x19b611e82450611 0x19be0b080170789 0x1222338c18d02f1)))) (q (q (q (w 0x7f40e786738ca2 0x196233ac0f503ce 0x4b41cf465985ba 0x193e32783668cef) (w 0x19e628885130995 0x39233dc07901d1 0x19f62b785a300f2 0x143a33fc0390b35)) (q (w 0x104430346818886 0x134426746838b8e 0xd9c343c48f0d0b 0x12b627c84ac8d13) (w 0x132422184a90525 0x12be26884ae8d17 0x122a346c64d06cd 0x12f2347c5110a26))) (q (q (w 0x1a4e26486918a36 0x11fa34ac43f0905 0x1a54261447f8a26 0x1a5e348850e8d2b) (w 0x1a662fd84110b75 0x45422484ef08c5 0x10ec24e405b80b6 0xa5a34dc4670412)) (q (w 0xc74190469d844e 0x11e628d84788643 0x12e234fc16703a1 0x146c25b44b98a12) (w 0x15c42088578896f 0x1a8e0a281608d43 0x1442352c4b70991 0x10fc22c46a78a26))))) (q (q (q (q (w 0x116601f80ea887f 0x582354c03b01cd 0x17fc09046ab807e 0x1abe24a82088d5b) (w 0x119a358c6210241 0xd0221dc1150876 0xe4073446784ca 0xe0c1c483f48d67)) (q (w 0x76c00c81d88d6b 0x1ae601c80ea8d6f 0xf0a340c6810951 0x4b40b146bb86ea) (w 0x1afe28d84a88d7b 0x144c25f46c18992 0x1b1625684568d87 0x32c03246c78526))) (q (q (w 0x37a032c19905d6 0x5c14b42eb8d8e 0x4b40b246c7853a 0xa6c116801d0d93) (w 0x15b2365c03d053a 0x1762366c1e703ca 0x16c2367c56b03ca 0x582368c55703de)) (q (w 0x1b5601e86d3829a 0x1b5e20684070c09 0xdea21ec43d09ed 0xf1227bc01b078a) (w 0xada36cc15702b6 0x139236dc20d041e 0x3fc07246dd8a36 0x12240fe46df80f2)))) (q (q (q (w 0x7f433981d08dc3 0x1b8e285842c8ce7 0x1b9608a800108ba 0x10b6217842d0001) (w 0x13ca217c4e50775 0x110c21744e58d4e 0x1b9e16f8360885f 0xde2220c4410909)) (q (w 0x194428743798706 0x1ba61e48424890b 0x1bae00a8017078d 0x13aa254c65f0951) (w 0x55c0b0465f89f2 0x1bb600c816482af 0x128a273c51309cd 0xf2c21444a38a16))) (q (q (w 0xc1c11f822a8ddf 0x88418446f18616 0x1bd616483428de7 0x39a37bc227053d) (w 0x84a37cc1610032 0x19b418386fb85ca 0x640b0466d84fe 0x196632c83088dfb)) (q (w 0xa7a37fc2df0425 0x143c2144701807e 0x1b8c24a44438886 0x1b92371c2090002) (w 0x39a0b5c16902d6 0x5dc0ef46e5805a 0xdde1c183768e07 0xd7a382c23f0451)))))) (q (q (q (q (q (w 0x13ea1aec35d041e 0xb24183435f89a2 0x1c2617483f28e0f 0xd92385c2c7067e) (w 0x2641a280db0c9a 0x1c3616486f5067a 0x1c3e1a18279067d 0xe82388c51308a9)) (q (w 0xcf2389c247047a 0x7f238ac33f0036 0x110c25e471783de 0x1b041b14443865e) (w 0xeda38cc2a70522 0xbcc1b2471b8796 0x12fe38884be8e3b 0x1c4605483330c7a))) (q (q (w 0xcbc27584f90981 0x13e6326836889d7 0x27406d471f81ba 0x1c8e113830a8e43) (w 0xa6a392c34b0665 0xd92393c01b0026 0x1cae19887298d26 0xd4396c10301d1)) (q (w 0xd7e1af84ce8e5f 0xfd2320c2590c81 0x6ec18c473182ee 0x1444289848b03fa) (w 0x12ec08a81ed0852 0x125c263850d08ca 0x10a2399c2090936 0xf6a39ac36703f2)))) (q (q (q (w 0x39a39bc3a70556 0xb5c34d4739815e 0x16242cf8365022a 0xaac15484c90b4e) (w 0x15bc01a87388d37 0x108a39cc0ed01ea 0x1a6e28785b10d36 0x7b4215818903f9)) (q (w 0xd9c34d850f0912 0x1692215c4c90b62 0x40c070469b8592 0x1b04147473b805a) (w 0x166a39fc3690e7b 0x1d0e2d58741881e 0xf6a27cc4f901b5 0x2b42ab4745854e))) (q (q (w 0x3cc07c87478ade 0x1d2e010801e8e93 0x168a381c1530e05 0x132c1b2474d881a) (w 0x1d4620685aa8e9f 0x8223a9c0f50add 0x45c1d8449d893a 0xc1c0d4842107aa)) (q (w 0x83c200831b07ee 0xec421047558b52 0x1d5e0bc86710232 0x1d0a3acc03b053d) (w 0x1d562d5874d0eaa 0x7443adc4850851 0x59c05e859d03d6 0x1d7605a85570132))))) (q (q (q (q (w 0x8aa326c64d01b5 0x11ea3afc30504ce 0x70c210447b8926 0x7ac0e847618a7e) (w 0x1d463a885a28ec7 0x1d961ed835f06c5 0xfca3b3c1d90b39 0x1d541ba87698802)) (q (w 0x1dae11583048eab 0x148a3b6c0350add 0x13e23b7c29b0062 0x14fc2b780f30152) (w 0xc34191806700fa 0x1dc62ce83050616 0x1d342d082a70456 0x16ac3a181770ede))) (q (q (w 0x148c09c804a8ee7 0x100c09081c1035a 0x1684153836701da 0x144c26587410ede) (w 0xfdc1fd84230a22 0xa0413d83c90ee6 0xd2c2d5828707a2 0x16a43aa82130b62)) (q (w 0xa1e09881ac8273 0x9ec09c833d0b49 0x16a43aa82130506 0x4ac0a981788273) (w 0x64c09083ad073e 0xdd41f983f9078e 0x84c13d83d10272 0x73a09cc5a90eaa)))) (q (q (q (w 0x4f41e8c1e70eb6 0xfc40bb83c70b3a 0x1d5609c83c902ce 0xcc43adc69306cd) (w 0xd9a3b9c0a901ea 0xb2c265807d0ea6 0x108c0d785110a26 0xd2c19483fb0832)) (q (w 0x7840f387668ea7 0x3f41d287608ecf 0xd8c1b383db061a 0x144428984cb09e6) (w 0xfd41df87670852 0x168415387550ea6 0x16c41a587430ede 0x4e41e4820f0502))) (q (q (w 0x84c162874c8a23 0x4e42d485110a27 0x7742ce45118b56 0x144413d85128e87) (w 0x14462d581390b52 0x14442d282c90e99 0x1252288c5ab0272 0x125610484d50a16)) (q (w 0xfd421081a70ce1 0x145c211815307f6 0xe741cf84d105fa 0x1d941b183a5099e) (w 0x1a741a585a1054e 0x9ec14083c70b62 0xb1416482130b4a 0xdd409c83c90b52))))))) (q (q (q (q (q (q (w 0xb8416541a78a22 0x56412683c689ab 0x79c1ea85138886 0x5dc165859d041e) (w 0xca41a584d507ea 0x166c15c83c90b52 0xd023a9c5a30822 0xa0c3aac3c70032)) (q (w 0xdd4163821304f6 0x16943a985b08ec3 0x4e42d481a70ec2 0x1cca0d3c51106ea) (w 0xf6c211823905ae 0x133c26884fb0a2e 0x54074473386ce 0x3f42b7853f00f2))) (q (q (w 0xa9c39980ed01ea 0xa041e3869d0b42 0xb14109826d04f6 0x169c2c4859f0b46) (w 0xdd409c83c90b52 0x144a140c34b0a22 0xeb42ce812103ce 0xfd4210817702e6)) (q (w 0x166c29f81c309aa 0xa0417684110626 0xf242d483290696 0x14441ba81390572) (w 0x10442cd4281861a 0x4e42d4876089ab 0xa042d841398a22 0x4e609c85a5034e)))) (q (q (q (w 0x4ae1d6812b073d 0x69e201817307e9 0x108a140c4990411 0xe7224cc3db09ca) (w 0xe941ed44e58452 0x1d2427c856e8a23 0x1c0c033807d0132 0xc3411587710616)) (q (w 0x166c3b583230a7e 0x73a289c5ab081e 0x164198473383ce 0x109c0f481cd08e6) (w 0x1ccc0b383f707f6 0x146c2418517097a 0xd8c26784c909a2 0xf742d385890696))) (q (q (w 0xa6c15085b1081e 0x4f40a980150b3a 0x7362d5825b078a 0xd2c25ec4c906cd) (w 0x18f422985b10a36 0x167414d80f30542 0x54c00a856f0a7e 0x96c1e2807d00f6)) (q (w 0xc34183874100ce 0x7362d58139039a 0x7342d082a70a25 0x1c320e6c5a90426) (w 0x2ec185856f00ce 0x3e43b5830d0456 0x1c9c3b583230a7e 0xcf41ac827f0aae))))) (q (q (q (q (w 0x7342d2870f04be 0xa6a0e6c5a90426 0x7343a644538c8e 0x4ec1d841cd8b56) (w 0x100c0b983f6899f 0x191e1fd84228a27 0x822386c0a90665 0xdac1f9449b8936)) (q (w 0x3ec3a3867c8e67 0x19f617680ed01ea 0x1b0614886c106cd 0x12f2345c68b06d1) (w 0x11f41a580f30a36 0x14fc05481d50b62 0x1f403d82a10ade 0x4f42ce87570536))) (q (q (w 0x1d7c1e28153002a 0x16a418d83070ed6 0x1344261447d82ce 0x4e423e8750897b) (w 0x11f60e6840107ee 0xd0a261c0bd0685 0xc6c3af83c50032 0x4e423e85a50e9a)) (q (w 0xf020e6c1cd0b56 0x146e1e1847d803a 0xc123a3c0990661 0x12142134749844e) (w 0x1aec1ba847c8ea3 0x73609c81cd08fb 0x101235dc2150525 0xe141d844058712)))) (q (q (q (w 0xf561c383d48763 0x5021e9c38707a5 0x7fc10f4141821e 0x95e1008256843f) (w 0x94a12ac20104a9 0xdfc1d442538402 0xea61c083fe86ff 0x5b20b7c11102dd)) (q (w 0x434092416d8222 0x49610182c0821b 0xdc209fc10f027d 0x44c1b742c18226) (w 0x44e089837286df 0x21b8c11108e5 0x10e40004373886e 0x10c6218800087ff))) (q (q (w 0x2219c4330001 0x11140034001886a 0x10d622e8114800f 0x45221bc45f0229) (w 0x118c08a443988c2 0x4562328114888b 0x104a104c4970411 0x142400344138a0a)) (q (w 0x113e268844e800f 0x1142225c4930895 0x142c23544518926 0x117e28684d688bb) (w 0x10da218c50d0861 0x143410444378a1a 0x10ce28384328413 0xa0221cc5070871)))))) (q (q (q (q (q (w 0x13bc00042818a0e 0x111627784448003 0xdca230c4c7094d 0x131c24d4373898e) (w 0x1196243847088c7 0xb021ffc48707fd 0x8141b742c1840a 0x44e102811286df)) (q (w 0xdba160c37d0581 0xdf4089436f86fa 0xdee1c1837a8227 0x11f21bec01909ed) (w 0x1b0c255446b8272 0x11ce051876288e3 0x10920d4c1a90ce1 0x7f2243c1d1090a))) (q (q (w 0xdcc23b449383ca 0x125e16f870888ef 0x126e1fa82e107f1 0xcd2253c6c501b9) (w 0x4f43b344c7897e 0x10a434b833289a3 0x135e0f5834f0146 0x86e10d82170dc5)) (q (w 0x1cca277c2c50e91 0x197c38d44f78572 0x141e11386c68a0b 0x142616083ff09b5) (w 0x1ada285c1e10851 0xae41fb450d82ee 0xa42384c1670d8b 0xe5c0d644a7894e)))) (q (q (q (w 0x195e0b386568e67 0x155c0f380b70b39 0xcba3a9c71703fa 0x854147447188e2) (w 0x1d7e34b83308eaf 0x9442118681051d 0x94422146818796 0x10242d147618796)) (q (w 0x1dbe25f83308ec7 0x109a3b8c4070b55 0x7ac3afc0a30ebe 0x36c31c81fc8eeb) (w 0xf6c254828e8c73 0x1dde06d856e8953 0xf523abc7570609 0x19c184477982b2))) (q (q (w 0x1df623184e08ef7 0x1dd23bfc2c30e29 0xf3c3294775869e 0x1e0635384248ca7) (w 0x11ca3c1c3cb07b5 0xd3c1f483e10ea2 0x1e1604c83408ea3 0xc1a3c3c24d0679)) (q (w 0xd3c19847898572 0x16a4090478b813e 0xae4128832e8f1b 0x1e46002821e8f1f) (w 0xc1a3c9c68506c5 0x934197479580f2 0x7341ba82b90782 0xa3c24f87908f2f))))) (q (q (q (q (w 0x7f23ccc2090522 0x19f429f479b81fa 0x85415c83048cfb 0x1e7e318832f0f3b) (w 0xcc23d0c2cf0609 0x1e9604c87a38572 0xe7233ec0fd0cf9 0x89418447a7844a)) (q (w 0xa443c8828e8f53 0x1402b85088f23 0xa44199832f076e 0x1afc34886dd051e) (w 0x142612883630992 0x127c09282070f21 0x15c00084310966 0xccc197800500af))) (q (q (w 0x1afc348828f0522 0xf02218c3630992 0x1ec18447ab86ea 0x9c4137828e8f5b) (w 0x1ebe05a834084e3 0x1c5212bc257051d 0x9bc1db47b18592 0x10ec271427584ea)) (q (w 0x1bd405a83608f67 0x1ede33c83648f6b 0x92418247b9884e 0x1eee0e682250c8a) (w 0x9a4105820d0f69 0x1bd23dac2c9039a 0x9a41a047bd816a 0x9c12682908f7f)))) (q (q (q (w 0x56410583d48f83 0xdd43d583c70272 0xe8c120839e8f57 0x7740c7817a8f87) (w 0x1a3406d417b83be 0x1f1e05981dc8f8b 0x26434f47c982a6 0xf6a3e5c33f07ee)) (q (w 0x1c0c2ce43cf879e 0x1e2603387888f9b 0xcc23e7c1770359 0x1dbc06d47898f12) (w 0x1f4621d85028edf 0x1f4e1ac83570425 0x155c29180b10dc9 0x1f56076856f01f6))) (q (q (w 0xf041e382830ef1 0x1f5e20485ae8ef3 0x1f6621c846d0281 0xd542ab80b10f7d) (w 0x1f0433547bf86ce 0x102c2cd80bb0682 0x15bc3df84c90d7e 0x19f42d885af054e)) (q (w 0x1f4c016810a8f7f 0x854184831f0646 0x39433580270526 0x166c05d807d0b52) (w 0xd9c26486bf0816 0xd142b785af054e 0x1f543eb85a30f7e 0x1df41bf410b8b4a)))))))) (q (q (q (q (q (q (q (w 0x39408085228efb 0x10a23e0c0b10f7f 0xd9c26586a70da2 0x1f043eac55706aa) (w 0x102c2d1859b00fa 0x16b415383cb0812 0x1f062b785a50b62 0x7ac1b386790851)) (q (w 0x1f042d747db86aa 0x19f42d1410b8216 0x42e2d7810b0812 0x6cc0d8818d02f9) (w 0x1f6c3e98556831b 0x11b41bf813f045e 0x10ec21c83b909c6 0xf6c21183fd07be))) (q (q (w 0x16242d385a90796 0x133421e84c90dba 0xd141b384cb0d4e 0x89418f83088367) (w 0xc2401386ba8873 0xc6c109446d81d6 0xeac3d346bb863e 0x84c12f87548f4f)) (q (w 0x1f6a3aac5a90f4e 0x2f41be859d0792 0x9a41a087af0aae 0x16942d4877f0eaa) (w 0x3d420485a3054e 0xdf62d8810b0b5e 0x1d561a8830f06c5 0x1f061ce823f09c9)))) (q (q (q (w 0xc9619383250425 0xdf62d7837d0ee1 0x18ce172827f0c65 0xcde12683370ead) (w 0x1d9c0f3875d0e85 0xefc1ea84290db2 0xd142d883c90506 0xf8c21343bf8ef2)) (q (w 0x54c2ce81e7039e 0xcdc1df83c5027a 0x1afc35384090b46 0x134c26484cb0882) (w 0x16c42d780f506ce 0x11a1dfc2a7068a 0xf140838523002a 0x97c141828506b2))) (q (q (w 0x10242d186bb0646 0x16bc2d483bf0c66 0x1694085837d01aa 0xefe0f381fc86fb) (w 0x1b661ed82390ef9 0x1f543a1c2610f5d 0x1dfc3d3821301ea 0xa9c1e584090b46)) (q (w 0x1d5e2d885af0b52 0x85417e87870e7d 0xdec3ab475d861a 0x16942d787710b5a) (w 0x6ca3abc37d0216 0x16bc1c582a701ea 0x16bc3b885b10b5a 0x42c2d2837d0eae))))) (q (q (q (q (w 0x10d422e813e8217 0xdf61d2839c8367 0x1f418387a508d9 0x1b443e4859c88bb) (w 0x1f24368446d83ce 0x1d5e2d8842903c2 0x18c23b3c78901b5 0xcb43bec305042a)) (q (w 0x54c1e2477f8572 0x16743ab83c90f0f 0x1dfc197824d0152 0x166c22e856f0ece) (w 0x1afc34886a70816 0x134c26484cb08b6 0x168c153867d06ce 0x16c41a585af0fae))) (q (q (w 0x1a4422e47578216 0x2404a445d8d7e 0x1e2634a83308eff 0x1b7438d47a583a6) (w 0x126427883df0f93 0xe9415383cb07b6 0xd2c2d682510b5e 0xf7c1db44998216)) (q (w 0x18c425584e70fab 0x16ac1ce82150d02 0x126420382a70796 0xdec2d785b10696) (w 0x42c3ab85ad04a2 0x22c0c2805c8933 0x15bc04f80d7011e 0x1dda02ec06700fa)))) (q (q (q (w 0x172045c06700fa 0x109c22486af046a 0xafc000842d0616 0x1415c83e10576) (w 0xa44392832f042a 0x1afc34886a7051e 0x134c26484cb0896 0x16242cf85a706c6)) (q (w 0x166c20485a30696 0x17618685af0816 0x109c0ea81e90fb1 0x169c1f083e9065a) (w 0x1efa047c2510b12 0x2a42ab856f00fa 0x23c19880990146 0x10242d1840b0b36))) (q (q (w 0x1a4426984410b5e 0xd8c26586a70992 0x1264186810b0696 0xc2c1cd83c0811f) (w 0x108c04583c90362 0x168c15c83e1065a 0x934205859b0812 0x7741e4850a81af)) (q (w 0xcc404c8153078a 0x23c07e859d01ae 0x1a44269845b083e 0xd8c26586a70992) (w 0x9442d6824d061a 0x14fc1a582a700ba 0x168c35d826d0646 0x12642d485af0812)))))) (q (q (q (q (q (w 0x16bc3b885b10216 0x1f0417e81cc80bb 0x23e3228375047e 0x93406bc691065d) (w 0xfc41b183c10992 0xd2c20f81af054e 0x4e4207859b061a 0xc7c0e682ff0572)) (q (w 0x23c2d5840d0b46 0x1a6c145805d0836 0x10342d1831f039a 0xa2c20d808f0b56) (w 0x4e428d408f80ba 0x1f32085c3750756 0x15bc3b380990152 0x116c348818588ba))) (q (q (w 0x19f41b384d30992 0xd2c047805d054e 0x16ac207859b0b62 0x16ac3a6805d0216) (w 0x762085c05d0216 0x79c2ce81770292 0x61402e414983c2 0x89423541858d22)) (q (w 0x166c20785ab0c8a 0x134c264845b030a 0x61602e867d06ce 0xf2435384cd0e69) (w 0x18c428d84ab095a 0xdd43d58215049a 0x168c20685ab0c8a 0xd2c08582a7030a)))) (q (q (q (w 0x23e2d8808f00ba 0x1eaa085c7b50f61 0x168c20685ab04d2 0x17404785a50216) (w 0xa9c1e58764811f 0x167c1538430830b 0x73602e83dd0b12 0xd8c1c687c90991)) (q (w 0xbb40e682a7030a 0xd2c18685ad04a2 0xa9c1e58508839b 0x7342d1840d0696) (w 0xf742c4859f0b62 0xc3404785ad00ba 0x18c417a832e839b 0xd8c26486bf0d22))) (q (q (w 0x1a443cf41e9854e 0xaee26482358d7e 0x944153867d06ce 0xbd62d8834b0b5a) (w 0xbc417784710c61 0xd2c17a85a303d2 0x7342d682510b62 0x81c1bf41cd811e)) (q (w 0x137c1c581e98752 0x111421b837709fe 0x10a41fd818b07e6 0xd8c26586a70846) (w 0xf7415383cb030a 0x16b42c485a705eb 0x16c402e82c9061a 0x6161d28184865b))))) (q (q (q (q (w 0x1a9c1dc84d10851 0xfc426484cb0dba 0xa9c1e582f506c6 0x16c40c287c106d6) (w 0x16b414585890b4e 0x10342d5830d00ba 0x7342d2832d0b46 0x19c1854185811e)) (q (w 0x264186875d09f2 0x15bc07982a7067e 0xc8c19f853f0162 0x1254160432d8592) (w 0x12a438d82170863 0x19242b742178796 0x9341a084378162 0x13ec36e8685042e))) (q (q (w 0x169c1d283db09e2 0xd4418683dd0b3e 0xcb42d1840d06a6 0x6141a283550aae) (w 0xa9c02e81cd0b4a 0x112604785ad0796 0x10dc22ec68509d9 0xcfc19e824d0e36)) (q (w 0xda221bc30d0b5a 0x1a1429f846b81fa 0x1c6c10984ed064e 0x2d41a0824d04c2) (w 0x1f041b5843705ba 0xa2c2d482a70892 0x10342d5830d0b5a 0xd542ab832d0b46)))) (q (q (q (w 0x7342d28185068a 0x6162d8805d011e 0x10a437a80b50da1 0x132c35f86a7066e) (w 0xf2c33e83670992 0x1ec41a285b1054e 0xcb613f8212864f 0x10a2193c3270b59)) (q (w 0x9340f3833d068a 0xdac0bb871b0b3a 0x17420a83f307ee 0x13cc35384f10dba) (w 0xe941e582a707b6 0x14fc189846a866f 0x1ccc1fa44378386 0x7441a287848893))) (q (q (w 0x5dc2ce81e70852 0x10dc20a844902ce 0x84c1368217049a 0x1a9c3aa8337058e) (w 0x13cc22086dd0d0a 0xf6c27e84f109f6 0xe941d582a70796 0xf742cf85a70b52)) (q (w 0x76a10bc5ab00ba 0x79c2ce826d82ee 0x12440fe875303c2 0x10dc29f84d301fa) (w 0xcde02e81b50386 0x18c421bc24f0db1 0xc3c17886bf087a 0x108c17a850f0a2a))))))) (q (q (q (q (q (q (w 0x167c2d38715068a 0xa9c2d1840d0b12 0xbd61fd85ad0796 0x18c417d8755086d) (w 0x1afc25b843d0d0a 0xa9c28785150a2e 0x1adc2ce44378796 0x10dc21281e103ce)) (q (w 0xe740d7821500ce 0xbd415c83eb07de 0xf2c19b842107f6 0x16ac2cf85a7054e) (w 0x1034208859b042e 0x16c402e83270b46 0x7342d281850b5a 0xa9c3c1405d811e))) (q (q (w 0x100c0ba83f6811f 0x7360bb8286830b 0x1db210bc3750f4d 0x96c29f829b01e6) (w 0xa1e2d486bb0646 0xd417ac10101cd 0x28c2b78557064f 0x1dc219bc0990152)) (q (w 0x16a435d825b0d3a 0x10de113839c87df 0x1742d087630ee2 0xd601a80e68893) (w 0x1aec1f782ad0a45 0x102422485a306f6 0x16bc02e85a10b52 0x99c14f43ef8836)))) (q (q (q (w 0x1e8436d80310893 0x193a235c329044e 0xa7c07e82a1004e 0x99429f856f052e) (w 0xc24033807b00fa 0x168c2d5859b044e 0x168420484070816 0x198434e447180ba)) (q (w 0x10dc21e8510892b 0x16b41bd84cd0796 0x141c150846b06ce 0x168433e87710b4a) (w 0x16bc2d883ef00ba 0x16bc23885af0ec6 0x1f4c1a043ef87de 0x99c31f83c688d7))) (q (q (w 0x12660b381ae88e3 0x4e610b81390f2d 0x11b225bc18106e1 0x11b62d8842703c2) (w 0x6b409d82ff0841 0x5dc0e683f7035e 0x7440458498839b 0x1674291833703ce)) (q (w 0x116c02e85a1039a 0x5243c6408b8882 0x6d40de81c103fa 0x166c23683fb0116) (w 0x169409c85ab081e 0x12441f785b10216 0x1a9c264869109a6 0x4e434d41498996))))) (q (q (q (q (w 0x19f40a441398f76 0x73613387aa8293 0x168c19bc40d0b56 0xfbc02e85a10292) (w 0x2409881b08293 0x2560e1807b012a 0x4c62d5840f0b36 0x4c224cc24d0535)) (q (w 0x3f4143853f0a0e 0xd94076805d0b42 0x5241b185230542 0x16ac1ba84708263) (w 0xa8409885a3081a 0x16841f7814906c6 0x13dc197413180ba 0x140c0f441498e36))) (q (q (w 0x62c1ed843b09c6 0x7a4150850683d3 0xf742c485a70716 0x108c21484cd087a) (w 0xa1e1e584cb0d4e 0x1f4238c03b01d5 0x1cac04c80a90ade 0xb240bb85a50b3a)) (q (w 0xfcc1fa859b0572 0xa1c2d58377081e 0x132c353842307f6 0xa6a268c5ad0796) (w 0x52426fc24d0062 0x167405b826c8293 0x5242d281e70da2 0x7a42cd82a10a46)))) (q (q (q (w 0x13442d1840d0822 0x1742d085890b4e 0x132436e869107ba 0x108c1fd84cd087a) (w 0x132c353842903c2 0x5262d885ad0796 0x79c36887390b39 0x132c35384290a46)) (q (w 0x16840a485b10796 0xea20a4c5ad00ba 0x252136c4630a02 0x3f429f832301da) (w 0x168428385ab0e82 0x1dc397409580ba 0x3d407e856f0a7e 0x1742d084d509a3))) (q (q (w 0xa8429180950b46 0x4c40a4836506c6 0x13bc109409587de 0x14fc15682af0646) (w 0x16a407e85070a46 0x52613c86fa8263 0x1a4414381390b59 0xaa413641398992)) (q (w 0x10a421181e90316 0x169c19b85ad0796 0x1742d085890b3e 0x133421e85b107ba) (w 0xc4418784cb0d4e 0x16c41c581390b46 0xd9a09cc05d0b42 0x4c628382a10262)))))) (q (q (q (q (q (w 0xd9c0f4c4d10a45 0x137c275871a850f 0x148c23184d90582 0x169c14382a10552) (w 0x10aa143c3dd0b3e 0x94c38d42af8dba 0x136425182c1055e 0xd9c15484630d5e)) (q (w 0xbbc2cd828703d2 0xf742cf85a70822 0x168c18783110716 0xf2c02e85a10262) (w 0x4e40e685ad0b62 0xea2098c05d0b42 0x7f40f681398fa2 0xfec16b808b036a))) (q (q (w 0xf742c485a708da 0x1a9c26984910b62 0x7a420685a30996 0x16842d5840f0b36) (w 0xb5c09c408b80ba 0xf2c21484230316 0x16242d3808b0b5a 0x132c35385b107ba)) (q (w 0x62c16b826c8117 0xfcc1e586468317 0x42c16485ad06ee 0x10342d1808b0b4a) (w 0x25409885ab0b62 0x22e26586a707de 0xa5a085c0bd0e05 0x99c14d41cd8482)))) (q (q (q (w 0xd9c15085230062 0xb143b4425383d2 0xa6c32e829c850f 0xd9c15085230062) (w 0x108a0f4c5a903d2 0x7a20c5c4290316 0x168c1298377050e 0x16ac207840d0b36)) (q (w 0x1742d081310116 0x39a045c09507de 0x88436340958036 0x7a60c781788263) (w 0xda2129c2790dfd 0x84a14bc3db06be 0x2d423342af8e86 0x16941aa8557068a))) (q (q (w 0x168404585b10696 0x1a540e9405d80ba 0xb5e110862e8117 0xee219bc07701d1) (w 0x28c19843ef827a 0x119e05680e68857 0x15642b8846d805a 0x3b407d80f50a4a)) (q (w 0x13361a585c68947 0x13462cd867f02c1 0x1f6c2ac44d5803a 0x16cc2e183270796) (w 0x1b5400c81510a4a 0x5340ee44df89a2 0x171c26f859a89c7 0xec26a829b0542))))) (q (q (q (q (w 0x171c1a2842689ab 0x16ec1b8834107c6 0x73c0dd80a30142 0x15040f281fd03a6) (w 0x40408185b30ab2 0x166c29280e7029a 0x4f400a8019003a 0x124422086a709a2)) (q (w 0xa9c1b484d30996 0x28626a85b70b7a 0xb640c3804f00b5 0x7f405f83310112) (w 0x132424884510d22 0x16da027c1e509a6 0xa84393805b854e 0xd34050804f06ce))) (q (q (w 0x2ec2ac85b30b76 0x162c04c80ad0172 0xf142e1404f8b7a 0x170a044c3c90796) (w 0x101c2e04187829e 0xc3410a868a85b3 0x77a228c3070616 0x128c02744d1829e)) (q (w 0x137e1ba83c6809f 0x222275c1eb0851 0x2262cd83cb030e 0x13520c3c15303bd) (w 0x19fc02780e701da 0x13be081852489ab 0x7f40dd86530851 0x134c26584910d4e)))) (q (q (q (w 0x16f42c585b506ce 0x39c277854101da 0xc5c18a867f009e 0x19fc07384ef0a82) (w 0x40429244ef809e 0x14060f784f78ab2 0x284277835509ed 0x19fc02780e701da)) (q (w 0x171c26a85b7054e 0x28428085c68143 0x13e33f804f01ce 0x2860f981f10241) (w 0x109a26ac0a507fd 0x13be0f681fd0312 0x7f227bc0a706e5 0x190a0f1c1e30376))) (q (q (w 0x63c0ef425b84b6 0x16fc090450183ba 0xdf61b5837c8a13 0xb9e17382dd07e5) (w 0xb9a285c151003d 0xf414f42e786ea 0x148e16e82ca8a23 0x14fe1b486790849)) (q (w 0x155e1b28693065d 0xfd22c4c13b0265 0x57a2cec1750806 0x88c10945a18252) (w 0xd0416f832c8447 0x64c0bc432d8686 0xa722d3c3f907e6 0xb241fc45a98cb2))))))))) (q (q (q (q (q (q (q (q (w 0xfcc0c983f88b57 0x5e41fc45ad8592 0x5ea2d8c2c90b5a 0x4b40d8417b829a) (w 0x4cc11387008c87 0x58c0b08137003a 0x4ec0974133807e 0x1522323c39d0746)) (q (w 0x89c1d1464f81fa 0xa6c11e832c8ca7 0x8941094659853e 0x198611386468cbb) (w 0xe0c1c284370c2d 0x1bdc2d487228cfb 0x97414d45a9844e 0xb3416f83408cff))) (q (q (w 0xa8424c46818986 0x1a561a283408933 0x9ee1e1827b078d 0x1a6e2db840f0be5) (w 0x160214bc2a7052d 0x16e2368c579081a 0x170236cc40d081e 0x170636c86010822)) (q (w 0x3cc2bd80b901c9 0x39236cc0ed0a92 0x15b40798587015e 0x1b641a5834d0aa2) (w 0xa9c1b1836901da 0x1bfe1aa83648db3 0x1c062b8840f0b01 0x189c381c40f0b8d)))) (q (q (q (w 0x1cbe15382908e47 0x1cce12282470841 0x1cd609f837308dd 0x58239cc61d0241) (w 0x1d0e0ee87418026 0x57a3a6c57f0241 0xb7c1654753826e 0xd2c1a6856c8eab)) (q (w 0x1d7637680ea8eaf 0x1d8e21d84db0581 0xa423b2c251051d 0xd54309476784a2) (w 0x1bd23abc7570ac6 0xfec362476d802e 0x1dc61e585828d8b 0x15ec2a982690f5d))) (q (q (w 0x1dde1a2834b06aa 0xace159820b0569 0x58a15ac2a706cd 0x1e0e09b8753002a) (w 0x15c23c2c0a30f11 0x1e362c287898816 0xcfa199c2510665 0xd2c2bd4797816e)) (q (w 0x92411f86448f3f 0xe7e1d6839e8493 0x5740ad80d30aa5 0x161c1e483d509ae) (w 0x135e13482ca82bb 0x52c37581610add 0xf442b947ab86ea 0x9ec3bb813d02a6))))) (q (q (q (q (w 0x1eac28d83d50792 0xf462c3837502ce 0x135a2b7c1510add 0xf1c13d8213044a) (w 0xf4424d83f90afe 0x1d321e8c56f06ea 0x5440a58647034e 0x19141ba83a30276)) (q (w 0xa1c350414b87a2 0xf4432283ab0426 0x15fc1ba814b04f6 0x15cc00d815c89af) (w 0xb8c2bd84d702ee 0x125c24d83f3058e 0x15fc1d582130802 0x9ec1e183d10c8a))) (q (q (w 0xdd40a583c7049a 0x576128862a8297 0x57a1d5c0390cd5 0x5f40d643d1802a) (w 0x15be0a8866e89af 0x16121e8c3d102c5 0x58a322c5810296 0xe4369413b8276)) (q (w 0xd1419f87568cdf 0x1dde07a85208e9b 0xda23d5c13d0789 0xbfc29147b5854e) (w 0x133e1c284ce8f77 0x1cd2136c38104d9 0x7ac3a84735821e 0x10cc223802a8ea3)))) (q (q (q (w 0x10ce1cc85888057 0x1bc2223c3870a35 0x8ac184451b8572 0x132c35386ee8b13) (w 0x1f0600e86648f7f 0x1be23e4c0190e81 0xfc41bc46f98072 0x1f4603b80e48f9b)) (q (w 0xf523d9c7b306fd 0x19923ebc3c304f6 0x94419a47dd84ce 0x1f8603d81ae8fbf) (w 0x4823f1c3830241 0xb84202417182e2 0xec412381cc880b 0x91e16483f2839b))) (q (q (w 0xd543dfc7bf0569 0x1f9e05b83408fcb 0x5c23f4c2690985 0x1fae0ef81dd03e6) (w 0xc1c185823f0df5 0x77c0098156847f 0x4b40d6415783b2 0xcc4362842683b3)) (q (w 0x16140a585828d8b 0x1fb603e86428df7 0x1fbe0de81c10fc5 0x1fc600c801d0de9) (w 0x158a17cc2f901bd 0x18923f9c0a9013a 0x2a42a947f5881e 0x27c2ad47f78146)))))) (q (q (q (q (q (w 0x1fee30b81208ff3 0xcfa3fec24d0775 0x1ffe164870f047e 0x91611e82450c5d) (w 0x54c1e387cd03bd 0x7f20a9c4c3017a 0x136a3e6c1b901e2 0x73a400c1130876)) (q (w 0x104430248038282 0x5dc1fb46058816 0xf0413185ea900b 0x118e1a88462900f) (w 0x1d0a404c1ed0875 0x7840f385cd029e 0x158401984669017 0x3d407d85790a5a))) (q (q (w 0xaa41e7446781da 0x1f5c0ad8742879f 0x1ff23ebc14f0786 0xdc0b0829b027a) (w 0x1d1436a85ea8ffb 0x158405786e4901b 0x17ec12b88068dcb 0x10941a583c907ae)) (q (w 0x200c0c1842704af 0x136c23084650876 0xe341c883cf09b2 0x101c353843d0226) (w 0x122c24686510d7e 0x202c2c785fd0912 0x180c2d187d70b9a 0x13ba0c1c60706d6)))) (q (q (q (w 0x12b428783cf04ae 0x200c2408651087a 0x119421d81810312 0x44c26c84db08c2) (w 0x7f4203838d0722 0x1f5c23385cd0306 0x17f430185a31016 0x44e303836b0b1e)) (q (w 0xd4c1a8818904d9 0xf2c377842503fa 0xd4c1a8849c8307 0x17ac15087fc84af) (w 0x10f404783db079f 0xf2c244848d0dba 0xd440c4813888c3 0x1a143538367084a))) (q (q (w 0x13661ed84fb09e6 0x17ac28786dd0ff9 0xa8415582a70306 0x17f42ef81fd09b2) (w 0x118423383cb0b1e 0x1d0a0c1c5a30a5a 0x7840f385cd029a 0xdb42d1838d0306)) (q (w 0xf1a089c6070226 0xd4c231436d84d2 0x104c0b4880088c7 0x163c2fe880307ce) (w 0xdbc26d846508be 0x5a624486510226 0x3ec2bc86e50a59 0x168a1f3c0ed01ea))))) (q (q (q (q (w 0x79c0b444d98fae 0x4b41ee84d682d3 0x6d40db85b90826 0x168c0bf846703fa) (w 0x18042c785fd0876 0x135e09683d08827 0x17340f381690825 0xdbc26d845f09b2)) (q (w 0x5a6089836b0c06 0xdbe15a83cf06cd 0xd441ef82390861 0x1bbc212836906a6) (w 0x1184353868507b2 0x17f42ef848b091e 0x1d8a1e7c3cb0226 0xda21efc3df0312))) (q (q (w 0x10c615583db0472 0x10c412b82090825 0x1a141b7835306a2 0x145428b86dd087a) (w 0x7f41ef84250a1e 0x177c233852d079e 0xf2c089858f0bfa 0x168c2e681e702d2)) (q (w 0x163c2fe83de8827 0xdfc40643df8226 0xdbc218846309c2 0x145c36e843d0d0a) (w 0xf7c212850f0a2a 0x17f42ef83cf03fa 0x14b41f381690796 0x6b20b4c1130826)))) (q (q (q (w 0x19dc0968171083a 0xb0420585b90256 0x1d0c21d814309b6 0x17f40b481e103da) (w 0x18041b5858f0bfe 0x181c2d184130226 0x55e0a681568227 0xa8414e80370a59)) (q (w 0x18141ba860082d3 0x5440b04171881e 0x8a21bfc6eb06df 0x58c3e183a3006e) (w 0x10a41eb83668453 0x168c1bf86028747 0x5c426b85b8879f 0x5c62d18603079e))) (q (q (w 0x9a401780210a15 0xd542fd8561016a 0x1a141d143cf8696 0xe8e245848f0d4e) (w 0xf5e21483c90add 0xf640b482150725 0x1a1415a83670bd6 0xf5c287851709ba)) (q (w 0x18041e88123079e 0x14b408981e702e2 0x168c23386070c06 0x5c6017816082d3) (w 0x168c0b485cd029e 0x1b4a0b4c6030a5a 0x1d041a043cf805e 0xee42fd824d027a))))))) (q (q (q (q (q (q (w 0x1b741a2834b0e36 0x79c0fe84890746 0x44c30384670796 0x14fa089c1690b46) (w 0x140c10382390752 0x10ec3d983d9040f 0xf2c20581b70306 0x8a409686070b72)) (q (w 0x168c2c785fd0716 0x7ec0fb81690a5a 0x8e601786a28453 0xf4409381a70d5a) (w 0x180420786d70b72 0x14b42d181130452 0x10ec10387b28453 0xf6426b85b9036e))) (q (q (w 0x7dc0fd83cb0306 0xf741c581130c0e 0x17f4114837b06ee 0x5a41d985a30b1e) (w 0x44c1e785cc8227 0x582089c5a30a5a 0x128410f4169807a 0x9a40a9418387fe)) (q (w 0x7de3c0848a82a7 0xb2a0fdc129073d 0x1b12103c3f90936 0x10b210fc6a70d86) (w 0x8dc37142298052 0x9cc16d804d0006 0x36c1b28367084e 0x143c06080bf01ba)))) (q (q (q (w 0x1944227843f0d0a 0x2741aa81d10906 0xd2c3e2404d83d6 0xd3421540c18152) (w 0x7f40ce81d0846f 0xe7e052842c84e7 0x1a7c1a580a9043d 0x12ec18c43a38152)) (q (w 0x15425b43198412 0x5ba1ebc1d3039e 0x7cc284416f88ee 0x5343e343d983e2) (w 0x48c0b1805c87bf 0x1540b74123804e 0xbdc32640558222 0x1dba0b7c72b06ca))) (q (q (w 0x5be0b782ef05e6 0x116c35f82f90525 0xbaa17cc4d30992 0xbe41b482f305e2) (w 0xbc61a5842685d7 0xe8217cc2a70a55 0x50c0b043a1875a 0x104e093816287cf)) (q (w 0xd7e15a835f0e89 0x14ba20ec2510e49 0x161a227c5390696 0x103c299445f8f3e) (w 0xd141b344618a4a 0x5be054816e88c7 0x742233c40d0c19 0x79c1d144778302))))) (q (q (q (q (w 0x128620785d48937 0x33a25dc1ed00a9 0x5ba26cc35700c2 0x6fc3bf416f8696) (w 0x11fc2448272837f 0x10a139c4550c6e 0x3ec28f44e18042 0x103c205864489e7)) (q (w 0x140e1e585f489f7 0x1892285c6870569 0x14b636b86010812 0x183a29fc0ad0e75) (w 0x108a2b7c62b0696 0x102c16c45798d2e 0xb643fa85c485b3 0x168e20386228b1f))) (q (q (w 0x15c22dcc0ef0e41 0x3f429e45cd89f6 0x103c2a5453d81ea 0x182c09045eb8a82) (w 0x14c629881208bfb 0x189a233c4670bf5 0x10a22fdc607081a 0x7a300c5f90a06)) (q (w 0x101c2fb460784f2 0x89c18446458be6 0x1a1e20386268c9b 0x158a351c2270cb5) (w 0x180a356c7210c7a 0x1582362c623081a 0x39a2b0c567081a 0x1b8e01686d78176)))) (q (q (q (w 0x3a204ac02d0129 0x11b2372c02d00fa 0x43c0d9446d8202 0x136077804c8367) (w 0x482088c11102d5 0xf43ee415982b2 0x1bae10a877a82d7 0x1a440e887090855)) (q (w 0xb2419e442b8ca2 0x39605680e48e13 0xd3415a86930665 0x50c090434d8146) (w 0x1a4e09383d08287 0x1fc40b087410ed9 0x1cee017836e8e57 0x1240228021020d))) (q (q (w 0x1260a88168808b 0x1cb2083c6850f69 0x1edc178472d8066 0x5441b642f18696) (w 0x3ec07a855286db 0x1d8e07a85768e87 0x10a3b6c0f50b01 0x644069476f8016)) (q (w 0x1dfe07f87d08ef7 0xb3c10682dd0b11 0x7431f47818de2 0x6c00986648c7f) (w 0x1e7e07e851c8ccb 0x15fa3d9c49706b5 0x11fc24d457f81ea 0x7f432b81d08937)))))) (q (q (q (q (q (w 0x111a32bc48f0906 0x5340ef44478706 0x1a0605e86808f87 0x10ba17ec2fd0679) (w 0x994340442f827a 0x1f7603c872c8d03 0xc1232ec65d0c5d 0x2640e847f5847a)) (q (w 0x17e419986128ffb 0x9e413548018c56 0x128625085b284d7 0xcc4401c6ef0c1d) (w 0x201e35386c31002 0x13bc1c084450965 0xb4e21382d3024a 0x2a419844b380b2))) (q (q (w 0x12fe31e84bf1017 0x1832406c07d0b11 0x188a407c5bb081e 0xdc2408c5c3081e) (w 0x7440c081a100a2 0x116c22081fd0c7a 0x79c30085190922 0x15dc2f785ed0152)) (q (w 0xdc634b86ee8303 0x160a2bdc0f50af5 0x1a3c1df469781ea 0x39603c80e48d1f) (w 0x14aa409c0fd0bd5 0x79c377481588da 0x205e1b284cb0d4e 0x145a40cc1e71005)))) (q (q (q (w 0x206415387938f26 0x17e43b181809037 0x79c02982d28303 0x160c2ca863d1016) (w 0x116c34886a7102e 0x134c26484cb0922 0x1e4c377405386ca 0x14c34b81e7054e)) (q (w 0x1b431d40539036 0x103c2dd42d38f9a 0x87e34f821e8c77 0x1a7e105820d06b5) (w 0x1e7a3c9c46d0a69 0x39623680ed01ca 0x207607f80ad0fa1 0x12441df844107ad))) (q (q (w 0xdd414187b2903f 0x194410f447d88fa 0xefa10fc4890916 0x22c40547b3836a) (w 0x79c300408b8152 0x1afc10a87649043 0x1bbc15c850f060a 0xad2411c2a70ec2)) (q (w 0x5407348258996 0xdc61b88332802b 0x110440384b303a1 0x19e415a84d30996) (w 0xdc43c944b3856a 0x1f41b585a68f27 0xae436e83070e36 0x94437787610a1e))))) (q (q (q (q (w 0xe417a48078396 0x201c413c05d0a6a 0x1e4e40a87930132 0x87c259480783ce) (w 0x16542c180a901ea 0x8541be44b387ba 0x10f43b283b7011e 0x143c28a86bf0dba)) (q (w 0x94437783cb054e 0xdf641184b2811f 0x11f40f388070302 0xf741a282ed06ba) (w 0xf2c2bc83328303 0x12ce0808532876f 0x12cc00a80990f49 0x13c1e2840f027a))) (q (q (w 0xa0c15c83450f26 0x1dac16f835b04f2 0x6041ae869f101a 0x324023401583ce) (w 0xa842a381050126 0x9c03380870a56 0x18f41b28367036a 0x115426583bf0cd2)) (q (w 0x79c054849b043e 0x3261a285770ec6 0x1f8210fc2ed06f9 0x207c269437d8386) (w 0x13ec1be853d056a 0xfc404585cd0afa 0x9e41e283c1027a 0xae416f835b0506)))) (q (q (q (w 0xf741a2821f0ed6 0x54064869f0302 0xe8a00ac1e706ba 0x32622a808b88fe) (w 0x15ec32780790a7d 0x145c342852f056a 0xd141ae847d1032 0xf5a0c0c0150bda)) (q (w 0x1a9c1df88190f56 0x132c20784910882 0x79c304836709a6 0x193c03c8588843f) (w 0xd6c141821f0af6 0xd143b582df04a6 0x604306860b07ba 0x542f682a70d3e))) (q (q (w 0x3d43ad870c802b 0x161c08085388303 0xa9c31582510302 0x154210fc6130bf2) (w 0xb407e80e300f2 0x8d42648539056a 0x6042c380ad043e 0x11f4153862b04a2)) (q (w 0x184c2fc834506ba 0x2034381421f802a 0x1dcc2c342358c4e 0x1dac15382b9046a) (w 0x17e430983450d3e 0x1eda00ac21f002a 0x87e2a3882101fa 0x134c24881b90f35)))))))) (q (q (q (q (q (q (q (w 0x23c2a682a706c6 0x17420f87ed009e 0x87c029881b03ce 0xd14176847d0646) (w 0x87e00a830d07ba 0x15dc3b1849b0e9d 0x1e7c3728812846b 0x30c413425381da)) (q (w 0x17412988170df2 0xd74191830d068a 0x17b21bec015043e 0xbb41be8053046a) (w 0x5418683dd068a 0x8d60a883c480a7 0xdf60e7819d07ad 0x124422083bf0f56))) (q (q (w 0xd943dc84d30702 0xd1412983a383ce 0x3a2129c323061a 0x30e03e866b0186) (w 0x87c02983dd04a5 0xb941ad828304f2 0xa0c1d1421f802a 0x94e1a2830d04f2)) (q (w 0x94a1d1c0670a35 0xc8c029821f0a7a 0x54172835b07ba 0x87e15385ec80a7) (w 0x1c32129c2510e35 0x49220fc0f50e52 0x12d40dc808d05aa 0xc2c1ff85c700ce)))) (q (q (q (w 0x9c10a80050cd6 0x161c15c87190c62 0x26405480ab065e 0xbb4315880104a2) (w 0x17e42f4859907ba 0x1afc269844b0c26 0x3f41b284c90d22 0xd1418683230aa2)) (q (w 0x2ae11a805c811b 0xa0c046869f0292 0x5431082e506b6 0x79432b401580a6) (w 0x23615d82b480a7 0x172092c4d700b9 0x1e3c1f9414982a2 0x8d61bb88110d36))) (q (q (w 0x7a15dc0a30855 0x5d40a1401f8072 0xb5605786b28287 0x50e0ee814303b5) (w 0xad20edc0af0dbd 0x7e6276868503f2 0xb0426d8465027d 0xf2c0fc871b0776)) (q (w 0x175c2ed8251011e 0xf7a09fc38b0b96 0x6ca160c2d5018e 0x1b740fe83b9036e) (w 0x180428c850f0922 0x17bc1b583df03c2 0x1d8c2fc85030bea 0xf7409f82c10b6e))))) (q (q (q (q (w 0x9c0b141b3868a 0xad4269845b01be 0x23604682510b06 0x14f40e38009012d) (w 0x31c3f1808d0eee 0xf7c1cd80cb03e6 0x614183830500ce 0x1f0a046c2c1068a)) (q (w 0xfc41ef80c5818a 0x32c04681b28197 0x2361a283dd027e 0x48200fc0af003d) (w 0xf7c0f981d70b42 0xe0c046841707ee 0xf7409f80cb030a 0x10643e7408d868a))) (q (q (w 0x32c0468805025a 0x2361a283dd027e 0x482065c1290741 0xf7c0f9818583f6) (w 0x125c2ce835b0422 0xf741a2813f011a 0x1f1a046c35d002a 0x23402e413f828e)) (q (w 0x51e1538292811b 0xfba0d9c6850569 0x7ec36e815f06d6 0x200c2fe850f0252) (w 0xf7c0f081f103e6 0x173c2d2860f0796 0x541a2808d0c26 0x103c2d9408d86ba)))) (q (q (q (w 0x30e01c80c283af 0x1b74318839104a5 0x3d415a84c90d7e 0x1740eb80c30ae6) (w 0x172c2eb8251068a 0x7a061c5d50bb6 0x10bc0ee401f829a 0xedc21180990a1e)) (q (w 0x1b620ebc3cb04a2 0x8d43dd86910992 0x846186837707e6 0x1d8415c807f0de1) (w 0x8441fd81d703c2 0x75e19188110e46 0xf6c1b3838f0ed9 0x10f425684c90eca))) (q (q (w 0x130434883cb054e 0xae44088251065e 0x7c0eb876b0e46 0x1a6c142869f04d6) (w 0x30c1bb849706b6 0xd141ae808d002a 0x314286401f80ba 0x7c02e80c582ee)) (q (w 0x23400a835d0186 0xd74062863a803f 0x5400f85cf0c1a 0x5600f85a5011a) (w 0x7e16f82e50ed5 0xd6c13c82830155 0x1a7c00a847d003e 0x7e0278570802b)))))) (q (q (q (q (q (w 0x1752046c16100b9 0x1fe2055c56703d6 0x1a72061c0db0c7a 0xc437b40c584b2) (w 0x5c00e816083af 0x89c133837b0c8e 0x8460cd858f0c0a 0x181410881d70a6d)) (q (w 0x109a108c19b0b1e 0x26c114423583de 0x6dc06d80df086a 0x684339409b8342) (w 0x27413987210346 0x2762ec856b0d9e 0x14da114c6eb0525 0xd54135c56b020a))) (q (q (w 0x3b4247868506ce 0x8442fb82a70c5a 0xa1438b826a850b 0x26a135c62d01da) (w 0x15ac04dc3550d1a 0x186c1358537020a 0x18b407685970bce 0x9ae10885f7054e)) (q (w 0x9ac2c281030a6d 0x14dc396805c84d7 0xf9a142c60500f2 0xefc14985d9004e) (w 0x134c26484910d7e 0x184416182ae8583 0xd141aa834b0ad6 0x71c09082c106ce)))) (q (q (q (w 0x89410a861d036a 0x163c302805d054e 0xabe10885f70336 0xabc210843307a1) (w 0xc1c02e8309080a 0xabe0cd86050646 0x17c0cc86b70139 0xabc0e280930322)) (q (w 0x1e3413586050646 0x7f2049c19b050a 0x27610885f70a16 0x79c2b583df0bb1) (w 0x33a0ccc1e103de 0x26c04e41c58042 0x165c2f3861b06aa 0x26e10885f7054e))) (q (q (w 0x14dc377873b0c51 0x66415a84cb0d4e 0x27610885f700ba 0xbc06780910081) (w 0x184405a85370042 0x15ac04e83450696 0x24c02e81990136 0x66c142878d04d6)) (q (w 0x3d43c640938c5a 0x24e0cd8093050a 0x26e18a83170939 0xda415a880904de) (w 0x122426482910f9a 0x37c22b8637095a 0x26a04ec2a700da 0xda415a880904e2))))) (q (q (q (q (w 0xa9c24484c90f9a 0xf9c0bf81208333 0x69408885d900aa 0x66431b847901b6) (w 0x187409181630252 0x1b40dc805d0b1e 0x14f404e8029004e 0x165c049854f0c5a)) (q (w 0x8442fb861b0bce 0x692088c19b0f1a 0x1f341df80db0976 0x12c4248845b08f6) (w 0x1b414681230222 0x14f404e80290372 0x165c049854f0c5a 0x8442fb861b0bce))) (q (q (w 0x692088c19b0f1a 0x36c0f6812300aa 0x116c23d87cd077e 0x1560dc806d0922) (w 0xc5418b83530f31 0x12c42698369056a 0x274014811100aa 0x1e34316853d054e)) (q (w 0x66c2cb85e70c36 0x8442fb8411081e 0xd0202ac0930a9e 0x127c0588791049a) (w 0xd2c104856b0c22 0xc5c1a2835506a6 0x134c1b482b5062a 0x104420785e70c36)))) (q (q (q (w 0xa9c02a80930a9e 0x14da04ec2110bee 0x17642b580af05ea 0x153c0dc83bf0e2e) (w 0x1244057c0550126 0x2763168027013a 0x124401380af0c59 0x1b3a04ec09d0962)) (q (w 0x58436b814d0202 0x7f402e85370066 0x24c2a781b900aa 0x2ec12686948223) (w 0x123c34282b500aa 0x44424486bf0522 0x27604e82110bee 0x2ba088c2a70bed))) (q (q (w 0x134c02e84910066 0x14dc316834b056a 0x4442fb809d0c22 0x153c07e821100aa) (w 0x10fc32b40338126 0x24e05980d080ab 0x37a04ec0310539 0x64c20240af8452)) (q (w 0x44621081af060e 0x9d2091c02f0a6d 0x26a0c9c2710722 0x13241b381930876) (w 0x115c31b84e7095a 0x1d120c9c2a708aa 0x13c41478199871e 0xeec27686dd095e))))))) (q (q (q (q (q (w 0x135424e83cd049e 0x64c06f80db0052 0x64e18a8317054e 0x18b419680c10c21) (w 0x17dc31f86350542 0x179c30d861d0326 0x6409e86250b2e 0x18420c9c17f003a)) (q (w 0xa8427c80a9065a 0x6430e863f0c6a 0x51439c8193003a 0x5342ec81510c52) (w 0x48c1e8812702c2 0x161403d854f0a7a 0x135c033852d00fa 0x18b20d2c0330b8a))) (q (q (w 0x11d40b681cf03ce 0x110406f80290002 0x13e426980a508b6 0x6942fb82a70c92) (w 0x18a439c817f0326 0x5340a881450bb2 0xf440938161027a 0x14f409185970bce)) (q (w 0x1f42c2807b0a9e 0xcc2e284d70a5a 0xd14377400180ce 0x15ac32880d30a1e) (w 0x640f3804d039e 0x18b4314813d001e 0x63c0c8837f02c2 0x179c30d85d902fa)))) (q (q (q (w 0x6bc0b383790b2e 0xcc2e284d70002 0x1162091c1230da6 0xeaa0b6c03f0dfa) (w 0x16140b687810176 0x135c29680010246 0x1082000c0330b8a 0x1a41ff4123839a)) (q (w 0x1ce411c853682db 0xcc2e281c1037a 0x2dc3f540018002 0x600085ae8067) (w 0x5f601080ad019d 0x7f20bfc45b01bd 0xa9c345418f8372 0x64e1a5832e8323))) (q (q (w 0x94a0d2c1e10ddd 0xf43e041af88ba 0x9340e6415582aa 0x7b604c8458837b) (w 0x1752104c4070ff5 0x30c2e74211880e 0xaec37040c38d5a 0x3c607882d28453)) (q (w 0xd0a127c2f701b5 0xd2c1b2426b84c6 0x180c20885c284df 0xa7412c822284e3) (w 0x44a111c6630536 0xc4424e42758812 0x101c0004285861e 0x99c0a883c6851b))))) (q (q (q (w 0xd0437383428523 0xabe0d583d08537 0x202160c4090001 0x17b2169c6bb064a) (w 0x17216ac5f90696 0x99c1bd42af855e 0xf0a172c6530dee 0x93c3c5414f829e)) (q (w 0x93e3488637013e 0x10a4127814b0ee1 0xb04244848b0d4e 0x93c2c081ef069e) (w 0x1a820a5c40d0912 0x162a17ac2ed024a 0xea427f8445024a 0x8d427782db0702))) (q (q (w 0x93c226850f017e 0x102420882f5013e 0x4e217ac1ef069e 0x2fc11a84ef05b6) (w 0x27c127844d0a1e 0xbd42c985810c2a 0xd3c206840903de 0x55c02e40bf8296)) (q (w 0x95209cc2c102ee 0xa0419783cb094a 0xaac18782ef0316 0xd9c1b282b50552) (w 0x102426284d30a32 0xd2c20885bd0b6a 0x297 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1982578),(3,127242025229758921382625287),(10,1094496220117393614),(15,12214255646),(21,2877989331767002259462),(25,68916852234211894783967389),(26,932333094467485841),(34,7674557186976913670280),(36,15772278959),(38,309515235402071392051897032733),(39,12215115830),(41,129361814882668681235767322),(42,86747179741253554395152410),(43,3724379633863331451581623626217549261437100038),(45,113261912137782),(46,174),(50,14832607381),(68,7453326878972924764214),(69,126039482375444899532595231),(70,1392782),(71,69820078250699005998260284),(73,8117414171977224265868),(74,111611168940177),(77,15052993573043099418649),(78,114363102445713),(80,1026924631440031901),(85,8486340029207381065789),(87,6775032974612055878588697816588302),(95,5829734127279257419805),(96,37782289530698984778358806),(97,86446239720617418101612566),(98,8523382168583667310797),(100,86749393237969451354644511),(101,127006881996969),(107,1860037229746470986),(114,118208171581473),(120,270246216292581401),(131,235851150385184),(133,1094503916765667511),(134,161631833481222),(136,73148572348830995663216790),(137,1753174),(138,222108060123170),(145,73752961471657618573820072),(146,1892535),(149,127008761110697),(152,118211460325577),(153,7933032298535013703839),(156,102816619536471),(157,128104850071694),(159,103366643785885),(160,19999309867),(161,73450656103665879947215002),(163,183623744012302),(164,1925291),(165,15938806603542818381856),(167,1062978719843836079),(169,129208053096635),(170,70730646913613845308473515),(172,1067478468093370536),(174,1053910488633172043),(180,13892968618),(181,1058472370632253615),(182,123615100178952994213257222),(183,4612095893826194112543),(184,11745443985),(189,1089973926376104090),(190,8117288055794293702801),(191,1950076232918024206),(192,3394610781114079862815),(193,252565762575990229080561827846),(194,8523422707025748287660),(195,129205167079578),(198,1089973376687325334),(199,1441184869798641689),(200,396360202615783438),(201,1558314196654506058),(204,1657384043413102663),(210,1711471770639097948),(211,133605830877365),(212,102266997989527),(215,13023964324822814253135),(217,235851418820640),(222,1049465170907430987),(223,65288746528717261354746001),(226,8117288054694580748433),(230,1049465170907709608),(235,1040449725315760273),(236,1040432681274720431),(237,968376734893449369),(241,1441184319908610073),(244,103916332564659),(246,932341340804661275),(251,1445724207648178236),(252,199567535104061),(253,127008761045161),(259,1094498968896454834),(260,1035926881885814899),(264,126456320385082),(267,1094503917571203273),(269,2028456387322359838346025126608914),(271,119860592590929),(273,69823878784447326914224270),(276,4949509609958751707063033438404637),(283,1558295504352665629),(284,11745468561),(287,8412710711340798935190),(290,1094495120404390089),(291,1099011914909573335),(292,1094503917571219657),(297,13356005718149586182223),(299,15053106169082238533698),(301,1058459725644292241),(309,1058466323049865370),(310,35365286459720864111280180),(311,1585335794418778144),(312,128657223237738),(313,10588701346726209126426),(314,1753203),(317,129207784546474),(322,15052993573043837698114),(323,133605831139541),(326,1982567),(328,129207784562863),(331,486445940266885152),(333,986400482137440410),(343,12282388631),(345,14027440272),(346,193520221151264),(349,1022612225890252600466699935773),(352,1982551),(361,1026940025743589527),(362,119860592615502),(363,8966104026902922125513),(364,15436529779),(370,8929264581400738447502),(371,1094503917571219669),(373,3210093800228508655630),(376,4612208486017848016928),(380,13825605713),(382,8117553800062038524103),(396,247614909629780805311978291224),(400,1026940026482163865),(402,125358889861273),(403,932332544577454225),(406,8412701700842472407194),(409,12765628834750780792858),(411,824246703410585742),(422,3948013102774603743261),(431,486445940535320608),(438,129207784661167),(439,15772016782),(440,37782879880570134352855066),(441,1823994135250616326),(443,15705358563),(444,16242229475),(445,16242262243),(446,94904883147790148037976106),(447,15772434607),(463,117570471193471488694116358),(465,1035946125620305943),(469,968374536943952026),(472,128108541313192),(479,1441220604195176480),(487,12550791313),(488,1433766),(489,15906717868),(490,15906472108),(491,777460802746696892727100358698),(492,6973711533059362496566),(495,103366643802269),(511,1842008533760098310),(521,100617059377294),(526,12765709907790410670106),(527,3394610785512126373919),(534,1751936541212688390),(536,1657518184167186464),(538,213311967100962),(539,1044962122311327951),(540,127008023060630),(541,224856839192610),(542,3481969),(543,3514655),(544,3547451),(545,37782916774058281973399612),(547,1925349),(548,129206509420686),(551,14630912093),(552,64987511112381206024683534),(553,1062978718636040394),(557,3547423),(559,119857371389982),(560,15436529808),(561,193528878202912),(563,126458468679770),(565,8412701696994047139994),(566,10671595665),(568,113810125045910),(569,11585118278274758623261),(571,11584825526706659303450),(575,3416379),(578,3121467),(579,37783211994004011390222362),(584,3547457),(585,1441184320109936669),(586,1040449725382910150),(587,133605831188693),(588,113808983597131),(590,15052993570294320398402),(592,126456320933946),(593,12214255649),(595,24181431311140196295327758),(596,3984965138268276998214),(598,3481935),(599,3514703),(603,4206308040108220506130),(604,3449175),(606,3514715),(607,27808651527885493341773846),(609,120410617757883),(611,1292583126337929242),(614,100061799997494),(615,128108541313191),(616,1058448728716075162),(618,123615100291544634567647238),(619,15503646895),(620,66196547657538609962229900),(622,3383655),(623,1094503917571096746),(624,7674566196924947480712),(625,103366643802266),(626,8560329705974331457736),(627,3416427),(629,14020088505352482938909),(631,14020966716625668972576),(633,10470162465),(635,122407096840658888262115334),(636,3246987262537337356310),(640,102816485294234),(641,1053955570891857998),(642,1914098568290648138),(643,127008023118031),(644,819754099772031030),(648,113813011087535),(649,133604757135541),(657,119861331804371),(662,16242229462),(664,98967590600848),(670,10604445729),(683,3394610785512663367712),(688,126458199769116),(695,128657491050589),(701,119857371365409),(703,15369224225),(718,133605830910133),(721,128658296430698),(723,1094498968359354550),(724,8523422700980246069390),(725,1094498968963571890),(726,1094498968963571893),(728,8966135553749580988598),(732,1288061931101593622),(736,15436791990),(757,126456052252696),(765,15436791932),(768,14020579451587936239676),(771,8154384211972057055372),(791,1094495120471548102),(792,183623744045126),(793,125359158403281),(795,3383583),(796,2213861508018545573910),(798,10551947470165694996502),(800,986402131606118542),(801,1040432681274695830),(802,133056343687246),(804,193519952723999),(805,8486484160886587252763),(806,1040450275608486038),(809,1040455773166624934),(810,1058466873409683663),(811,129361814882669232803545114),(812,8412701699742960402574),(813,8412692695292820635790),(814,601708682971479263127449272524),(815,3481963),(816,8523413693780991590574),(817,1026937277300465809),(818,126458200187035),(819,10551947470165694996494),(820,1288079525166702606),(821,968374535870169230),(822,8412710711340798976150),(823,12550791327),(824,102266998014131),(826,4611951761595084128287),(827,1044962122311065775),(828,3121505),(829,968361891486441614),(830,125908511481958),(831,114363102503054),(832,1089991520709894331),(833,14362787964),(834,3514721),(835,15436054643),(836,176477790928928),(839,1715940181464776736),(840,3383643),(841,12282355881),(843,128653464518689),(844,119861130215514),(845,126457663111246),(846,1040449725382910154),(849,69823878775441777262977166),(850,2892119),(851,3416445),(852,113810192195738),(853,113811198918815),(855,14315123807345938333762),(856,98967590600828),(857,96218006151322),(858,16309330098),(859,12617998514),(860,96217939001494),(861,125358889951436),(862,127005875363982),(863,3383631),(864,3394561240968422752270),(865,3416411),(866,128658297241706),(867,13960339654),(868,1040432130981970062),(869,7896143326083057901743),(870,10469482555),(872,126458199785502),(874,13893066927),(877,14295900304),(878,3383659),(879,968361341596418201),(881,120407261962385),(882,968374535937319057),(884,1711498158918238268),(886,96218408771726),(887,1711436585058926652),(888,1035946125889749142),(889,972895730905194646),(890,1094495120404332698),(891,1040449725315760270),(892,11745362079),(893,1040418382992457758),(895,1585335794216992797),(896,126456052301854),(898,119311374598343),(899,1094495120471548054),(900,1094495670428688586),(901,1094498968963555482),(903,120410617782426),(904,27808651491856696322809878),(905,127007620407462),(906,14765744338),(909,1630371791766306890),(910,1585317652208025623),(911,3246987262537337356302),(912,10551803340134145040406),(913,15436529788),(914,1558314196654440474),(915,13960339611),(917,133605361377455),(919,183623744045070),(920,1099011914909311159),(921,134154445988024),(922,297269464129486854),(923,202317388111945),(925,15772016785),(926,1589814654229102662),(927,3246987288378746650656),(928,11745443995),(929,10604478497),(931,1558330689396105298),(932,1040450275608510671),(933,7453250304037310570638),(934,115459191160925),(936,4612203982417885093917),(937,101716571013289),(938,121510666354899),(939,14631010397),(940,113813011087519),(942,788221204926480526),(943,309520072064724675183499501597),(944,37782879880570134554337340),(945,113260301500449),(946,12322906976431257542726),(947,12322906976431257542670),(948,133605831123154),(949,8486475169637500305608),(950,126454441230369),(951,62871558931738411075223692),(952,1053929182612791326),(954,4612208486017445355549),(955,10604380193),(956,129207784677578),(957,66497856869826268782346380),(958,12323397936969086001226),(959,824246153520562329),(960,8929260079450915717270),(961,12416573609),(962,11621863147636018077725),(963,129758144315579),(964,100066162270238),(970,972895731106177177),(971,990912328639144093),(974,118761684885575),(975,10201727009),(976,8929206035155875692742),(977,1558361475721682970),(979,127008761372873),(980,1040450275608436886),(982,972895730301067417),(983,120960977551517),(984,133605428519127),(985,1441253593973219360),(986,193519952715808),(988,4612208486567603830816),(990,1094495120404332701),(991,4612167954170353516576),(993,102816284008602),(994,3394561215127013769238),(996,1433755),(997,777500098112323837167787278395),(998,1441184869798633497),(999,1094477526137757862),(1000,824246703410593945),(1001,1026942225773822109),(1002,13355969693751284949066),(1003,129207784399023),(1004,477436539572674594),(1005,4612172451171568713757),(1006,968370137823649937),(1007,12765628834200420999194),(1010,4612167947022252638237),(1011,990912328102273181),(1012,129207314825403),(1015,124806986391724),(1016,133605361377451),(1017,981870484633411611),(1018,972895731106586825),(1019,711654509138894875),(1021,1035926881885814886),(1022,1414215499172503602),(1023,8966144560948835467414),(1029,12765561280206010277919),(1031,126458468417626),(1032,128658296979562),(1033,126456052252705),(1036,114856586921469712085499963),(1038,100615985537177),(1042,228704593240096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456320,get4 s2456320 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456320 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c04c814300b9 0x45c160814b08b6 0x15640f98571023a 0x50e2088139017e) (w 0x1a9c21684ef0869 0x1c7426984cb0922 0xd2c0a1806f00e6 0x16f42c585b50ae2)) (q (w 0x612039c4110272 0x69427141398b3a 0x1c7404c84cb0d4e 0x52c22d80df01ba) (w 0x4e41ba85c30696 0x16fc17685c10582 0x10442b8805d0822 0x9c09481628273))) (q (q (w 0x4a602e82ed0b82 0x14241ec81750d6d 0x10442ac81390252 0x1fbc3e741298582) (w 0x81a09cc377025a 0x2cc2b0414382ee 0xbb409c837509a2 0x50c02e82c102ee)) (q (w 0x1cc09482ed0582 0x16ca039c0bf0652 0x10342ea8411024a 0x4b402e407380e6) (w 0x5ac0a886c8817f 0x1992094c03f00fa 0x48209cc0190d92 0x9dc14e41438d26)))) (q (q (q (w 0xe64267414b853e 0x5d615781b082af 0x77c0c2c74100b9 0x53402e418b82ee) (w 0x1720c5c18b029b 0x5d40d641a58f92 0x5661c3815882eb 0x1f620bec10102f9)) (q (w 0x4c09c410f821e 0x23e1a5808e8273 0x55a0d6c0bd0f85 0xf2c3ed41578482) (w 0x8d60d483f68363 0x19a2120c3130e7d 0x16ea064c1e70192 0x1f7a127c54900da))) (q (q (w 0x57430942558152 0x3b4068874282bb 0xaa60d083be8503 0x176a155c6bd00b9) (w 0xabe366855b03de 0x4b40a8803d02c9 0xf040ac83c68583 0xb6e13487bc82b3)) (q (w 0x45c1ea80190789 0xa6c17484210762 0xe0c3e983750426 0x114a08bc2630ef2) (w 0x98c08b828304fe 0x98e1348708822f 0xd941b482a504ad 0x139c3ea84248537))))) (q (q (q (q (w 0x9a437a42a58d4e 0xddc0b381d10132 0x109c1fd83f307ee 0x11fc16487b1068a) (w 0x43c0e742e98d4e 0x10a424281d285df 0xbd620585ba83a7 0x156a17bc28d0c19)) (q (w 0x1fcc2e7809f0fee 0xc2e209805c813f 0xa22187c1b90a91 0x1bd400a4311802e) (w 0xb1418e83068627 0xc5e07d853a862b 0x1415e82bf0305 0x1a443b3828f065e))) (q (q (w 0xe720c1c2510d7e 0x92410942bd8836 0x2a419a424985ce 0xb9e1138566857f) (w 0x172194c03900b9 0xd7628f835b805e 0x69c1464381811a 0x484092856706ee)) (q (w 0x1594209823902a2 0xa361c0805d06ba 0x147a1aec01d0119 0x684061428d851a) (w 0x22c2458455077e 0x15642b1840b0ad6 0x15b40f381cb051a 0x103c17381128703)))) (q (q (q (w 0xa8428f809d0822 0x13ca173c28d0ab2 0xd60768743006a 0x103c2b381d70a3d) (w 0xa342ac84110226 0x132415c80d6871f 0x1d5c35d83670e92 0x99412e80350ac6)) (q (w 0x159c1c7824d0036 0xb9c208840f0226 0xd614685590aca 0x15e3928057065d) (w 0x35e13086bb0c5d 0x35c2b1875700ad 0xa3c3978215000a 0x15542b286bf0d22))) (q (q (w 0x15ac153856d0aba 0xb243a64005849a 0x25427940578eae 0x15c15a80ed0e86) (w 0x157c00d80050992 0x1044089840f006a 0xa342ac840b0ad6 0xc5c016867a800b)) (q (w 0x1d0c02bc0fd09e6 0x137c2b4409581da 0x158c04c80190666 0x35e01686e301ce) (w 0xefc02e866f0ab5 0x35c081853b0372 0x159c205856b0ada 0x134c2488005081e)))))) (q (q (q (q (q (w 0x25415a84c90d22 0xa342ac84110226 0x1bd201ac0350abe 0xf3c2ad8381034a) (w 0x15ac01a855300ba 0x44c04a80050816 0x147c14685590822 0xd143848756806b)) (q (w 0x44c2b58005006a 0xa342ac84110816 0xd601680e2800b 0x79c13940d7815a) (w 0x39e0a5821281c7 0x16042f583230f29 0x44c20780ef01f2 0x132a07cc19b0822))) (q (q (w 0x9ce055810385d2 0x83418d82c50ed5 0xb9e3fa876a851b 0x12440c7c1e7031d) (w 0x9cc1b142e989a6 0x189c384834506b2 0x185c18686bb04be 0xddc20785f3054e)) (q (w 0x40e582c90b4e 0x66c20881130816 0x82c16d836084e7 0xddc13982630ed6) (w 0x44c16481cb0b4e 0x102c000819b0822 0x9ac13f872684c7 0xb5c1bb82130caa)))) (q (q (q (w 0x9ce16486170b4e 0x2ac07c81030dfd 0x189c38487d30ace 0xc3418f86bb04b2) (w 0x185c0e5826304e6 0x66c20881130592 0x40e207840b0002 0xddc0d481170ca9)) (q (w 0xa34143870707ee 0x40c106831b0802 0x104408982c90396 0x1d7a081c40b0002) (w 0x72c2b380ab069e 0x26436f8812822f 0x1a443428331056a 0x79c213850f0a2e))) (q (q (w 0x203c1a584110226 0xad20d4c19b0206 0x202c34884c90eda 0x6a2131c34b0b02) (w 0x17cc407826307f6 0x66c20781030c4e 0x18c0be84608353 0x40c00a828d0f2a)) (q (w 0x44c0d482b90806 0x102c000819b0822 0x16043b680c082fb 0xae4183806702fa) (w 0x40c313880f0352 0x66c15384110226 0x6ca0bec40f0be6 0x109c15c851701f2))))) (q (q (q (q (w 0x5f42b380ab022e 0xd2c2f981cb07f6 0x66c0818627101e 0x3ec15a40f9881e) (w 0x159c05582bb0992 0x72c2058001081e 0x66c081880f0696 0x1e406b85328157)) (q (w 0x2ac076876d1026 0x1044089862701f2 0x2ae20785f30336 0x13bc377819d05dd) (w 0x103c30a81e703fa 0x66c081880f0696 0x132c24884410d4e 0xd2c05582b509a6))) (q (q (w 0x103c2f9880f0c4e 0x17aa055c19b0206 0x134c2488323031e 0x40c407834b06c6) (w 0x2ac2f982a7061a 0x103c0cd84110226 0x44c191881281af 0x1c8a07cc19b0822)) (q (w 0x66c05580f901ae 0x122c154863c8157 0x1db4054808b01c6 0x203c20580010b02) (w 0x189c0f3819b0206 0x2b423840d7881e 0x4640de8420822f 0xae40bc86710886)))) (q (q (q (w 0xddc1e585a707ea 0x72c055834b1022 0x102c0008103101e 0x103c313819b03ce) (w 0x19c408c812282fb 0xc9c299411982f2 0xaec19885670132 0xd2c214850f0d22)) (q (w 0x40c05580d7101e 0x66c0f3840b0002 0x52a091c40f0c4e 0x11c20c7c3030076) (w 0xf241e2818f0032 0x7341d782130246 0x5f4207861701ae 0x4641fb82c50572))) (q (q (w 0x104408981cb0156 0x48e20580010336 0x1d620c7c0fb0451 0x63c2b381170606) (w 0xfdc0918421036a 0x35c407834b0232 0x40e581030156 0x79c20881130816)) (q (w 0x99c20786270336 0x17aa08bc0ab02fa 0xc8c07c836505d2 0x44c1a58117061a) (w 0x66c081880f0822 0x19fa07cc40f0c4e 0x4c410941038076 0x104408980d70206))))))) (q (q (q (q (q (q (w 0x1004055840f0c2e 0x35e205800101f2 0x35c081c66308c1 0x1004055840f0c2e) (w 0x102c000819b01f2 0x744051853a8157 0x7f40ce830f0372 0x1b3426984910882)) (q (w 0xc34051c75706ca 0x35e20881130646 0x3e61c1803b0d45 0x45e16480bb0e1d) (w 0x4660bc81e90ef5 0x46417f841707ed 0x35c00a8023015a 0x3e41c186bb022e))) (q (q (w 0x102c00080ab0636 0x66c0e584110226 0x48e35c805c81f3 0x45c06b8131815a) (w 0x104408983830d76 0x35e07c840b0002 0x147207cc3bf0a71 0x134c24880f90372)) (q (w 0x1a8a07cc2f906d2 0x3e208bc67d007e 0x16c408b80a308da 0x72c2058001081e) (w 0xc6c191830d0156 0x35c0cd84110226 0xc3423680a2822f 0x16c420881130646)))) (q (q (q (w 0x102c00081cb01ae 0x3e40cd84110226 0x2ac06b81170cc2 0x10440898323061a) (w 0xdd41bf40a38336 0x89c33e80e681af 0x158c236852e81cf 0x2ac153808f0362)) (q (w 0xdf41df40f983ce 0x2342488441027a 0x17bc16a86010a32 0x405580d701f2) (w 0xe7207cc1e70816 0x3ac1fa8303082a 0x1401180ad0232 0x18843098213069a))) (q (q (w 0x542d380f90bf2 0x1e9c143803901ce 0x72c05585b1081e 0x40cd84110226) (w 0x8dc2b440eb8816 0x14d434886f90202 0x15bc30782b50992 0xe407380eb0bea)) (q (w 0x16c43d380d7081e 0x169c15c82870156 0x1044089840b0002 0x39a075c1cb0336) (w 0x1082073c749058a 0xe6c1e840f9846a 0xc0c3ae4101860a 0x184a08bc0390736))))) (q (q (q (q (w 0x122c15d86a71032 0x140f284930912 0x4cc18980d30eae 0xb2400c801d001e) (w 0x7240cb8195036a 0x1e0c08b830900f2 0x35c08083eb0842 0x104408980ab01d6)) (q (w 0x28c20580010336 0xf42007c03902c2 0x2ac075800f072e 0x9341a286c0801f) (w 0xcf200cc343067e 0x18dc12684c908c6 0x6404c80dd094e 0xe60b6809a8033))) (q (q (w 0x14f2051c73b00b9 0x34e3cf831708da 0x206bc5ab0001 0xfe4000408b8116) (w 0x2a40f381d081d7 0xbe017874a8203 0x2077c0ef0361 0x5cc00041178592)) (q (w 0x4ce1f980008233 0x20b0c3f70001 0xf741bd416d86ea 0x5f61f6800082e7) (w 0x20c7c3f10001 0xf74167419587d6 0x6a61628000832f 0xb320dcc2c70001)))) (q (q (q (w 0xf7416841bd87ba 0x5de0bb80008393 0x20e6c4010001 0xf741bc41e98dea) (w 0x8d638580008453 0x1e82131c5130001 0x125c000427387ba 0xa1e14380008577)) (q (w 0x210bc2170001 0x1f2c00042c58c5e 0xb2616b8000858f 0x2166c5b10001) (w 0xf740c642cf8b5a 0x5ee1ee817a831b 0x2123c2470001 0x169c00042d18e62))) (q (q (w 0xba63f8800085af 0x2187c7070001 0x1ffc0004245848a 0x69e0d38000864f) (w 0x14b2103c2070001 0xf74322434387ba 0xd8e1ee8780869b 0x1a021bac72b0001)) (q (w 0x54000437987ba 0xdee3848000802b 0x4421bec65d0001 0x62c000411187ba) (w 0xb961ee82e48317 0x21c0c6b50001 0xc4c000438f8ed2 0xbde1ee82f68627)))))) (q (q (q (q (q (w 0x216dc2db0001 0x1ec400040c98192 0x92612480008723 0x207cc0f90001) (w 0x42c00040e781ce 0xc5618a80008217 0x1d92000c28d0001 0xd7c35f81830466)) (q (w 0x171c1b383cb0992 0x162c2db85bb0b86 0x60e203840b0b6a 0x11ca119c30d0841) (w 0x2b435c428d8f0a 0xc5c07b8004872f 0x1bdc00e86aa81ef 0x3f40694317807e))) (q (q (w 0x3f620585b281a7 0xe6602e83cf0a49 0x1a9c0e786ef021d 0x132c1fe83e30882) (w 0xd5437f87b909a6 0x79418685bd01f6 0x171c1cc85b30ab2 0x9f435d81bc81f7)) (q (w 0x3ec05b85bf01a2 0x9f435d410f85ba 0x43c0f88063019e 0x16fc3f3879705ba) (w 0x1f4a031c0fb016e 0x16fc13a8063063e 0x18e13a832301f6 0x24a087c32304e9)))) (q (q (q (w 0x1aec07d8525004a 0x24e20481130b7e 0xf842ab824d0111 0xd2c0f082f10852) (w 0x22613784cb0d4e 0x16dc15387870305 0x18cc14182790d3a 0xb6435d80890126)) (q (w 0x102408985c70696 0x16ec087854101e6 0x15c418685bf00c6 0x2260b3816080c7) (w 0x5a2049c16d0fad 0x16fc35d40f3828a 0xd9a0c1c1170e1e 0x16dc25182a70e7a))) (q (q (w 0x60c16282c9042a 0x1c3c1098345049a 0x45c11a833f03d2 0xcfa0c1c5bf06ee) (w 0x6f608b82cd017a 0x1aec1be87e90305 0x16fc16681170e1e 0x73e05e82cc8307)) (q (w 0x6f40e782bb0305 0x7441fd80888307 0x128c2d981eb0f72 0x8fc1ac85590b8e) (w 0x13c2b880db00ce 0x110422d81170132 0x128c2df836509a6 0x2261c88345061a))))) (q (q (q (q (w 0x45c044870f0d75 0x9e435d40898b7e 0x22426183910b7e 0x1f142b84089822e) (w 0x26439380bb0542 0x128c3a4837704d6 0xe441a28183022e 0x6f6044830f00ce)) (q (w 0x115435384eb0b8d 0x15641e287210792 0xb6c17485b30ae2 0x128c19d87e90176) (w 0xc3c0338391068a 0x7a20e7c1170112 0x145a0e7c1cf04d2 0xd1425184270366))) (q (q (w 0x15640f581bd0b6e 0xddc11285c70fa6 0x16fc04482c50306 0xfec07c41b38722) (w 0xc3c08b85b30366 0xb140c18377072a 0x166a0d9c1cf0112 0x130c174801702ca)) (q (w 0x73c1bb839b0366 0x2241628183022e 0x102435d81128113 0x198416c41838b7e) (w 0x166c1e781088367 0x752031c063021e 0x202c19983e90282 0x1a441b9846f099a)))) (q (q (q (w 0x134c26480690882 0xa415387b509f2 0x162c01386a30b6e 0x83c2df84a30b6a) (w 0xc8c2a082d90152 0x15c403185b304ea 0x1a8a034c30d0306 0xa9c2db8525006e)) (q (w 0x2a416c80690e3e 0x83c2df84a3061a 0x16cc2b8859b0306 0x16a034c27500c6) (w 0xa22084c2a1018a 0xbbc12f83e30dd2 0xbf2087c5bd0b86 0x5cc15282bd049a))) (q (q (w 0x9408783b30796 0x171c0f181e70a4a 0x3ec1ac83230a82 0x124426586a70882) (w 0x9d4084836909a6 0xb6418684a30306 0x18c2d980690b76 0x16fc05a832c804b)) (q (w 0x3ec105802504ee 0x13c03485bb0306 0x18e09d8120804b 0x102c2df86770411) (w 0x47408d83850706 0x5e41c04069823e 0x1f7429840fb823e 0x47c08d857f01a6)))))))) (q (q (q (q (q (q (q (w 0x6d41194109823a 0x124434283bf06ca 0x42437785190a2e 0x17fc123860b0696) (w 0xe241c187fb081a 0x46c35881e7070a 0x18642e9811d023e 0x3ea084c069088e)) (q (w 0xe0c03481090cee 0x159207dc05d070a 0x23c0f081ef07be 0x10dc30585f10d62) (w 0x103c2ff8617048e 0x186416885bf0822 0xe0c02e814f00d2 0x46c1c383850712))) (q (q (w 0x1a607d811d023e 0x72207dc0310eed 0x1b42084c18b06f2 0x1482087c05d09ae) (w 0xd740eb411b8cc6 0x160428382b70062 0x83410781a9080e 0x198c04e411d821e)) (q (w 0xc0c08e852100d2 0x198c14c409d821e 0xf402e410f8062 0x131a08fc29f023b) (w 0x1c4c073413b8152 0x18f20a0c38b05ca 0x740b4413b8276 0x43a00ec11f00ba)))) (q (q (q (w 0x47432c410f80d2 0x47e034833904ca 0xd0409cc13900b9 0x741818265023e) (w 0x41608281c4823f 0x264082818b0185 0xabc0e840c381b6 0xcc410385cf02ce)) (q (w 0x70c2108757072a 0x62c09c8105013e 0x8b417082e30572 0x1d540e482cb041a) (w 0x3d4061409f8a46 0x27c262845b0187 0x1d540e482cb05c6 0x120c21f80c2813f))) (q (q (w 0x7241718755013e 0x1b2c02e409f8596 0xb2c106809f0db6 0x20404e8067023e) (w 0x21400ec01d0606 0xc0c08e84488103 0x102c2e340858102 0x27e32982d8813b)) (q (w 0xc0c00e85110365 0x214040811702e6 0x7438040c384ca 0x1a40d4811a823f) (w 0x20408f8303092a 0x176a08dc01d0f12 0x16ca08fc6130276 0x4e620585bb0276))))) (q (q (q (q (w 0x4d60bd86610269 0x41409a87430271 0xc414f824d0036 0x19c03f86c70db6) (w 0x5cc08d801d0572 0x9cc16f82e3010a 0x30c04082ff0606 0x20400e8173013e)) (q (w 0x1b5402e401b810a 0x128425f880e810b 0x1741268510813f 0x1324348832f020b) (w 0xa84331852f06ce 0x6a415c809f092a 0x198c227409f80d2 0x27c0d4880f092a))) (q (q (w 0x30c08d801b010a 0x19c00e80810606 0x41409d413580d2 0x4141a585da820b) (w 0x21404f82b9026a 0xc0c061811b0036 0x27e033801d0102 0x974008876f0425)) (q (w 0x1a43318031021e 0xc605584a08023 0x27c07680110eed 0x6a4181801d00fe) (w 0x13a00dc0810036 0x4b40aa401d8822 0xfc355816301e6 0x6c03e81290212)))) (q (q (q (w 0x1a9417d408180ba 0xc5c330409f86d2 0x4bc09b87328187 0x5cc0ca80e7062e) (w 0xe2c28381410186 0x1a408140c38076 0x30c16c81a9053a 0xbfc181803b04ce)) (q (w 0x20404180810036 0x7600e81128077 0x6c01d80790102 0x6c181801c8077) (w 0x6c01d87590102 0xc0418e865a8037 0x3042e3401d80d2 0x15c425185bb0b66))) (q (q (w 0x8c30380d08077 0x20603482128047 0x19b2041c0690641 0x1a432d40c380d2) (w 0x40e034812081cf 0x1f4a082c0690d75 0x1a4192410980d2 0x46e03485a8821f)) (q (w 0xc9a090c0690cb1 0x1a4235412980d2 0x4be034837c825b 0x282019c0690065) (w 0x1a433140a180d2 0x4de0348142826b 0x88a09cc06905a5 0x1a4124413b80d2)))))) (q (q (q (q (q (w 0x18e03480628283 0x1a63a4801b0c99 0x80415f4143820a 0x8040c9414f8406) (w 0x19c3e241558406 0x7b42ba40c38186 0x80c100814f066a 0x89c0b682bc82c7)) (q (w 0x1c6c2ee85e500d2 0x1304256865f0c62 0x8040ff85e902aa 0x10442ef840b040a) (w 0xb320b4c40f0bc6 0x412049c16d0126 0x14a403480370c82 0x13b425786310bba))) (q (q (w 0x17a404985e50e36 0x8040ff81690bc2 0x177c205819b040a 0x167c20785e30822) (w 0x24c09285b48127 0x5a62ef840d0bc6 0xe3a0bcc71b0bd1 0x9a40ac41838372)) (q (w 0x45c131816d0256 0x15720acc0930b6a 0xb6c2ba85c90b72 0x1bc4033807d0216) (w 0x42e04985b5022e 0x42c0bcc1790bc9 0x116c1458169040a 0x18c425584e70962)))) (q (q (q (w 0x5e2085c1ff0402 0x5a4102810b02b2 0x80431884ab09ce 0xa84061410b83fe) (w 0x15d407a8727068a 0x1c540f480990176 0x45c08585dd04ca 0xd1438a40c382d2)) (q (w 0xa9c06982408217 0x34e2a2820103fe 0x566049818b0b69 0x40a0b4c16d0521) (w 0x69c01e86c9028a 0x4ae04985b50256 0x5f417d80630465 0x76425c80670232))) (q (q (w 0xef43f784e90c86 0xf4364813d028a 0x80c102820103fe 0x24c2da840d0bc6) (w 0x178c0b485e50256 0x17742cf85df081a 0x12f4029855c80c7 0x58c1cb809901da)) (q (w 0x172403e83ab01d2 0x177406185e102b2 0x14e04985b500c6 0x124102820102f1) (w 0x15d40a784c10cbe 0x17840ac85c900a6 0xf42cf85dd0186 0x18c2029c5dd0b3e))))) (q (q (q (q (w 0x7fc0a784c1095a 0x172406185e10402 0x382031c05302b2 0x177c06980ff00ee) (w 0x8dc04c855d0cd6 0x18c425586c3066a 0x1724101820103fe 0x14c06185e102b2)) (q (w 0x24c2da80630aea 0x1b0c0aa85e880c7 0x18c01382950956 0x7fc06185e100a6) (w 0x4942f140538402 0x14c04985b5080e 0x18e1b0871480a7 0x20203bc40f0945))) (q (q (w 0x104425140938586 0x2040a087a88187 0x34c0d4830681a7 0x52413d40d38282) (w 0x86a069c16d01a6 0xc8c03440e180a6 0x11041eb81fc81d3 0x1a241df40ff8922)) (q (w 0x14c1b941198696 0x50602983fe8257 0x12720a2c0530d5d 0x14c136414f80a6) (w 0x56602984f682ab 0x1cd20b1c05309a9 0x14c12b416980a6 0x136029804c82f3)))) (q (q (q (w 0x26a0c9c053073d 0x14c18c409b80a6 0x6d602982848367 0xa6a015c0530055) (w 0x14c01c41bd80a6 0xc60cd80308073 0x16cc2ac80ef0b8d 0x1f2409040538b86)) (q (w 0x128a01ec265007a 0xf402e40ef8816 0xb6416685c0807b 0x71620681128243) (w 0xcfa0e4c0f50b0d 0x2b415741cf822e 0x5b416b40ad8172 0x74607a85728173))) (q (q (w 0x25e0e3810f012d 0xd7a087c2a70031 0x7403441c78796 0x984096401d8236) (w 0x7563d78742825b 0x1db4251807b0871 0x2d418984070816 0x1d0c29e8109007a)) (q (w 0x2c02041d583aa 0x5c13084d90102 0x1d0c29e80ed0042 0x1d0c0ea80b50eee) (w 0x1dfc077812883ab 0x92c02141d780f2 0x4241bb8245025e 0xb3416d835706b2))))))) (q (q (q (q (q (q (w 0x84251840b039e 0x75c3cf86e5005a 0xd2016c1d501da 0xb407b84f300f2) (w 0x75405d81d501da 0x3940768056805b 0x95422f832e806b 0x1d9412884ab0d86)) (q (w 0x65c10782b08087 0x10c34b805781a6 0xb42bd81d10542 0x8f411582150ec6) (w 0xae401a853d00f6 0x1e4191830680f3 0x1e601a853d00f6 0x2e2072c3230a79))) (q (q (w 0x1e425183030816 0xc1a03cc23d0456 0x8f4115807900ae 0x15e01a802d01ca) (w 0x1a9c20e832b0ddd 0x1d9402184ab0d86 0x7240f380570d2e 0xb42bd81d10542)) (q (w 0x15e10a80350ec6 0xc1203cc03501c9 0x65e20580b98352 0x3d422f87610df5) (w 0x9cc01881c903ce 0x128c3b1802d0af6 0xae40e8853d0f5a 0x15c01a8079060a)))) (q (q (q (w 0x1e43d684a3032e 0x15e01a853d00ae 0xc5403d80ab0945 0x20c034813503a2) (w 0xd43bb853d055a 0x1a43b6840700ae 0x14f43bb82ad0106 0xc1202bc03500ae)) (q (w 0xdc02e401b8036 0x1de03d807680f3 0xc22055c0210095 0x1db407d822b00ee) (w 0x1d0c055800b0646 0x3b402b87770a7a 0x1d0c0108047006a 0xd407680570eee))) (q (q (w 0x4440ab818c80ef 0x3d603d87ad0386 0x1a400a840b0946 0x11a016c077005a) (w 0x3b406780fb8026 0x1ddc3a1802100ae 0x2aa067c02d006a 0x1ddc02b80ed0122)) (q (w 0x24601a8743019e 0x11a025c0090095 0x12c081815b0622 0x24418482250102) (w 0x8403b805701da 0x18402f802d0eee 0x11e01a8743019e 0xb402380fb0501))))) (q (q (q (q (w 0x3b43a187770042 0x14f41918057006a 0x5c270402d806a 0x7a4084800b048a) (w 0x14f407680b7039e 0x2e01687770e86 0x1ddc059802f00b9 0x332017c743005a)) (q (w 0xb201ac05f03e2 0x240204047829a 0x4411080808013 0x334011801500c2) (w 0x2408181f301a2 0xd4023802f002e 0x3b400580b30042 0x1ddc3a1853d005a))) (q (q (w 0xb40f9813e8013 0x1ec0df400b8e86 0x243bb80e501de 0x1d0c05980350206) (w 0x2c076802d0a7a 0x263a187770042 0x2540ed846d0f3d 0x195a004c02d0012)) (q (w 0x5bc039400b80ce 0x56065805c8023 0x1db2008c0d50021 0x10742eb4021881a) (w 0x1d406981128047 0x1a4089402d80ce 0xd60c78450805f 0xdc08d801d00fd)))) (q (q (q (w 0x10601b86bc803b 0x11e151835306cd 0x6ec21d809b0379 0x4b40494047808e) (w 0x36a025c0b5067e 0x1c406f405781c6 0xde01b813a80bf 0x2a40c986090869)) (q (w 0x1c60fb81fc80c3 0x12da039c13d0119 0x4041df805180a2 0x115431b847f0912) (w 0x1de03386f080eb 0x24604186f30101 0xd2c06084990e21 0x256205805a8127))) (q (q (w 0x132418386910f45 0x44c1b38067004a 0x5bc1a580c10816 0x6dc030409b8152) (w 0x27404d82f48157 0x49404ac09501fa 0x27615385ca8137 0xb40d0868f0c01)) (q (w 0x79c05480e30c7a 0x27415382d50bf2 0x452059c05b043e 0x17a05ac4ef02b2) (w 0xb43e2405f8052 0x1a9c02f80b50046 0x132c248845b0d22 0xd2c1b384d30992)))))) (q (q (q (q (q (w 0x16342ed85cb0b66 0x34c2e140238ba2 0x5bc1a583710226 0x171c2db806703ce) (w 0xee05480d50076 0x2d608c81a10181 0xa1c040815104f5 0xa3a05bc16d042e)) (q (w 0x2dc0ae811f0f3a 0x115c18684ad00ba 0x2d4054863d09f2 0xae410a80428197) (w 0x154419183070612 0x19c016806d0c56 0x1a0c05a80d50196 0xec05a85f9016a))) (q (q (w 0x2062011c0b30046 0x13d2016c3670cf2 0x8ec2188029000e 0x67c0d980610462) (w 0x79c1df87cd036e 0x10c40b1814e800f 0x123431b843d00be 0x1e32480070912)) (q (w 0x116c1df805f0155 0x15c00384d30922 0xf2c016835306a2 0x164402e80b70c1e) (w 0x1e17685cf0c12 0x68c33a813d02e1 0x1c02e852f0342 0x184c34c85cf0b76)))) (q (q (q (w 0x26c05980230bda 0x22c2654007824a 0x8bc115402386ce 0xe601c83090366) (w 0xad406086850015 0x2e0f3834b054e 0xd3410880a90d0e 0x18f41d182548077)) (q (w 0xea021c6370d22 0xee00382f7000e 0x1afc269845b015d 0x9c1b740578992) (w 0x17439d852680bf 0xa4c1e4819880c3 0x93421e84ad078a 0x2a433484a708ae))) (q (q (w 0x26c013808c8137 0x8a04dc62702a2 0xa9c04d81e70696 0x17e402f80c88047) (w 0x17ea011c05d0046 0x18202fc11302de 0x8e01d80070046 0x71c1b3838d035d)) (q (w 0x2742eb85db0696 0x4da030c5d50b96 0x12b43be409b8472 0x18f408f84570572) (w 0x2ac03380388157 0x10c26487b5061a 0xa42cc861f05da 0x60425383470692))))) (q (q (q (q (w 0x2a4315815d054e 0x2e03080a90016 0xefc31e80510201 0x1464248845b0882) (w 0x17e416a81e70dde 0x66c00585f50bde 0x8c030805f00c2 0x14ba005c03b000e)) (q (w 0x552011c05d0e76 0x109421883bf0312 0x18dc353843d0912 0x37c02b845508ae) (w 0xed41c9404383ce 0x13f427880ff09ba 0x86439b810d0952 0x4ac0a28469074e))) (q (q (w 0x6ca028c0a50326 0x15c278806b0862 0x64418686bf0086 0xbb4014821d028e) (w 0x1ec02385488087 0x18e431b80550992 0x79c304859101b6 0x1ed41868038808f)) (q (w 0x11c03386570d0a 0xd4c1a8804300a2 0x184c0f3802d0796 0x17b42e7819b05da) (w 0x18342c88609043e 0x2c23380230c1e 0x254005c0070076 0xd2c04588248047)))) (q (q (q (w 0x128434d872303ce 0x2c0038023101e 0xff40dd8070800f 0x5e407a843b0a96) (w 0xd14025822f063e 0xf2c0d887bf0ace 0xdb42d1862703ce 0x185400382110452)) (q (w 0x49415384070b26 0xd34092834300ba 0x90c022400b824a 0x4e404082c505ce) (w 0x4094870f00f6 0x42c3e24023822e 0x26403b802d822e 0x43c01385270046))) (q (q (w 0x2742068113022e 0x26a011c0d50baa 0x6417c811704c6 0x660058007022e) (w 0x35c17481ab02c9 0x1c3c1b082db06ee 0x45c000833f0252 0xa9c0164001804e)) (q (w 0x26408b86f100ce 0x49400580190002 0x2642434001800e 0x4cc19f816707f6) (w 0x6d404f401981d6 0x29406c816301c2 0x11fc23b40398052 0x18e40da84550876))))))))) (q (q (q (q (q (q (q (w 0x195a01dc4f901b6 0xec03382f3020e 0xd4c00c82b90072 0xf2c3df834506a2) (w 0x79c1b783770c46 0x164c17580270bf6 0x44c20682a70c2a 0x2c09280230002)) (q (w 0x172000c05d000e 0x42f981c506ea 0x600381250016 0x1492005c2290241) (w 0x12a011c1730e76 0x1e9c1b680530212 0x1c02d805d0046 0x2c13a840b0002))) (q (q (w 0xb2005c001000e 0x734097870f0132 0xb14033839501f2 0xb34011c117061e) (w 0x1b404c84f8805b 0x4142a180438e1e 0x274016830d0646 0x3c2016c089022e)) (q (w 0x1542022c70f0132 0xc3419181050086 0x13e2021c1170046 0x134c04c84910552) (w 0xc3408287b50e1e 0x45c15380430046 0x1c3c22087fc8047 0x1c40978519033a)))) (q (q (q (w 0x3e41fd81cd084a 0x45c18782c5072a 0x1142a3404383ce 0x140c0218323020a) (w 0xb401185f903ce 0x45c04482cd02da 0x8e0058001000e 0xe9424887b30841)) (q (w 0xbcc3da829709a6 0xae40ca80390076 0xd141a883530e2a 0x5b413883cb0f7e) (w 0x171c0f3858b0b7a 0x16c08982eb0b66 0x8bc272402d8b6e 0x50414b8179074a))) (q (q (w 0xe401d806f05e6 0xd441a980190572 0x9c41e587bf068a 0x79c2c585bd06da) (w 0x17401485b30b8e 0x16dc02d811305d6 0x134c03980fe8033 0x64016830d0f6a)) (q (w 0x16f408982eb004e 0x16dc2e381e700b6 0x8c08984110b66 0x660058001000e) (w 0xa32011c0890b81 0xb63ba834f07c6 0x2a4269824f02fd 0x24201cc71f06d2))))) (q (q (q (q (w 0x20411080830036 0x96413f837a8037 0x1024017403b818a 0x41c2764025804a) (w 0x116093805c805f 0x172023c15f00b9 0x96c02e403f807e 0x1460bd805c8097)) (q (w 0x172029c75300b9 0x1acc02e40498092 0x15e1d5805c80ab 0x17202dc16b00b9) (w 0x7ec02e405f86fe 0x1ae148805c80c3 0x172036c1ad00b9 0xb0402e406f826e))) (q (q (w 0x3e007805c80e3 0x17203bc66f00b9 0x1bb402e407b81e6 0x7600e805c8107) (w 0x17201bc03700b9 0x2408940418082 0xb63a8802c80bb 0x14ca00dc3150035)) (q (w 0x104402e409188da 0x3240138092812b 0x1ae0b6806a8137 0x102c04ec16d00bd) (w 0x1e4293409f8062 0x1a4113831b01ce 0x128420881130032 0x52c0a140a58336)))) (q (q (q (w 0xfe01f80a9844e 0x173c2ad80b1039d 0x1efc047834506aa 0xabc2368526811f) (w 0x15cc01f85cb011e 0x175c2ed840b014a 0x12842088113013e 0x14e201fc0950336)) (q (w 0x66c2c38019003a 0x14bc126841e811f 0xe4150844f0d3a 0x52c00e830d004e) (w 0x50c11380690076 0xc4205801901d2 0x3c0cd84110226 0x742904039807e))) (q (q (w 0x66c20881130062 0x1c6a00ec03f001e 0x10c126830d005e 0x117c166837b06d6) (w 0x742bb87bf068a 0x79c01c86fb0ee2 0xc4205809f011e 0x1044089803f001e)) (q (w 0x13c007c0950336 0xd2c03981d2803b 0xf2c01e860d0c96 0xbe2ea862703ce) (w 0x160401780790a65 0xbe02485a3080e 0x1834098802d0009 0x101c03e85d50c4e)))))) (q (q (q (q (q (w 0xb64017803d0686 0x12c00d8540800b 0xefc1378525010e 0x22c033848b0996) (w 0x170404485bb0136 0x171c0f38571000a 0x202a00dc00f0b66 0x1a44015810100b2)) (q (w 0x146428780030882 0xd2c03a86ef0cce 0x170c09085bb0126 0x14145801b06ee) (w 0x79c2b885bd0b16 0xe00785b30b8e 0x3c00180790a49 0x69c03d806e8007))) (q (q (w 0x1400dc04906ee 0x1400d801d0006 0xc00780248007 0x5cc3298274800b) (w 0xc03880048037 0xc00280bf0036 0x9342828480800b 0x1564084833d058e)) (q (w 0x5841b58167009a 0x8340e681b90306 0x149200dc5bd0b16 0x6c01b401d801e) (w 0x2a408980110b76 0x171c0f3801d00f2 0x1403585c30b66 0x3c00f800f0006)))) (q (q (q (w 0xe08e80030556 0x16001800900b5 0x172008c66500a9 0x3b4008401b8812) (w 0x1ec08140118012 0x1e4185801b034e 0x1400883770eee 0x1600780030946)) (q (w 0x3c25180410eed 0xca404186a88023 0x128c00280bf0022 0xe007800301da) (w 0x172002c0090685 0x2c2b840118042 0x1602005c003001e 0xc0008407024a))) (q (q (w 0x64011400b8016 0xc0078571000e 0x40518520800f 0x6600580070006) (w 0x2c00380030001 0xe4415586d08003 0x14841a2845f06b6 0x160c2c381e70f7e)) (q (w 0x6400085730aee 0x600580070006 0x48a003c00f009e 0x2fc1b1807d0176) (w 0x2e001807d031a 0x9d200cc1490119 0x2e00080070016 0x1bc200dc3290555))))) (q (q (q (q (w 0x1d1c02b401d822e 0x7e03e86f10572 0xd2c15a84c90d22 0xc2e585db0b9e) (w 0x7c15a85ec8043 0x1d5c32b84bd0d0a 0x15c09880ad0132 0x74010807d0006)) (q (w 0x2c003807d0006 0x4003801b0002 0x1f6c04885608017 0x64362401d8796) (w 0x17cc1538329003a 0xc20685fb0baa 0x6c00581130002 0xcda000c001000e))) (q (q (w 0x11b407b87d10026 0x44000400381da 0x3c00084a3024a 0x13cc40e879e800f) (w 0x1c00784a30006 0xe0e580018002 0x2003c0850001 0x2f4000400b82a6)) (q (w 0x4e0ee8000801f 0x200dc1df0001 0x534000401d82ee 0x860f98000803f) (w 0x5a2011c0510001 0x61c00040038006 0xae0198000804b 0x2016c0a10001)))) (q (q (q (w 0x1b4000402f8316 0xce03b80008063 0x25a000c5010001 0x31c16281030486) (w 0x18c08280810042 0x73c387807f00ca 0x3c08b80130252 0x2c1bb82cf0306)) (q (w 0xde2e0801f05b2 0x5d2004c0090b81 0x189a01cc1c1008a 0x3c00981e10fca) (w 0x101c1a685a30ace 0xf401c802b0016 0xc2005c037003e 0x4401b800b003a))) (q (q (w 0x3e01380188017 0xd4012401181be 0x66033809901b2 0x4400c800f01b9) (w 0xd2c1b384d308b6 0x1a6c391880f054e 0x1c16c805f0b82 0x29c001400f8016)) (q (w 0x1d9c39283bb0052 0x132435f86910dba 0xf2c128834b06ce 0x2044391880f054e) (w 0x1c380800f0d36 0xcba001c0090016 0x1324129869107ca 0xd2c3df82b503f2))))))) (q (q (q (w 0x168c306862704a2 0x1c0058407069a 0xbc002822900be 0x16da001c0330006) (w 0x162e185c70f7e 0x1e00f81850045 0x1c1408283130511 0xeb4029817d0842)) (q (w 0xb41e98061002a 0x3400b80130042 0x6c08e835b0566 0x1e9a004c003011a) (w 0x2e41828081031e 0x202005c1050006 0x2c1cd8225050e 0x2e00183130512))) (q (q (w 0xd14002c4110009 0x12007c1130682 0x2c089800f0eae 0x240fa815b008e) (w 0xd6c00b800d0566 0x78400d809d023a 0xc00f808d0026 0x1600f8185000e)) (q (w 0x1600280c300b9 0x694002801f0001 0x409280028003 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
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
  have good : Claims4 f s2456320 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u34 (R u1 Z1666 1) 34),(R u124 Z2994 124),Z4118⟩,⟨(R (R Z560 u67 67) u73 73),(R u98 Z1943 98),Z3594,(R (R Z560 u67 67) u73 73)⟩,⟨Z805,Z2205,Z3848,Z805⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2561 18) 34),Z3975,(R u18 Z1290 18)⟩⟩,⟨⟨(R u69 Z275 69),Z1777,(R u124 (R Z3121 u123 123) 124),(R Z4152 u126 126)⟩,⟨Z624,Z2011,Z3651,Z624⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2258,(R Z3897 u8 8),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u59 Z1351 59),(R (R Z2645 u119 119) u123 123),(R Z4022 u23 23),(R u59 Z1351 59)⟩⟩,⟨⟨(R Z400 u88 88),(R u98 Z1828 98),Z3339,(R Z400 u88 88)⟩,⟨Z695,Z2088,Z3738,Z695⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R (R Z2326 u111 111) u125 125),Z3923,(R (R (R Z1046 u5 5) u22 22) u23 23)⟩,⟨(R u124 Z1429 124),(R (R Z2747 u119 119) u125 125),Z4044,(R u124 Z1429 124)⟩⟩,⟨⟨Z498,(R u69 Z1887 69),Z3491,Z498⟩,⟨(R Z771 u95 95),(R u98 Z2151 98),Z3799,(R Z771 u95 95)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2381 u112 112) u126 126),Z3950,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z1500,(R u59 Z2915 59),Z4083,Z1500⟩⟩⟩,⟨⟨⟨Z184,(R u34 (R Z1729 u2 2) 34),(R u63 (R u59 Z3030 59) 63),Z4125⟩,⟨Z581,Z1955,Z3614,Z581⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z2221 u111 111) u123 123),Z3861,(R (R Z828 u96 96) u112 112)⟩,⟨(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),(R Z3981 u23 23),(R u18 Z1303 18)⟩⟩,⟨⟨Z318,(R (R Z1794 u67 67) u97 97),(R (R Z3201 u61 61) u64 64),Z4159⟩,⟨Z634,(R u56 (R u48 Z2025 48) 56),Z3680,Z634⟩,⟨Z950,Z2276,(R Z3904 u8 8),Z950⟩,⟨Z1370,(R (R Z2671 u20 20) u60 60),(R Z4027 u23 23),Z1370⟩⟩,⟨⟨(R Z404 u88 88),(R u98 Z1839 98),Z3417,(R Z404 u88 88)⟩,⟨Z715,Z2102,Z3758,Z715⟩,⟨Z1058,(R u48 Z2331 48),Z3930,Z1058⟩,⟨(R Z1441 u96 96),Z2753,Z4051,(R Z1441 u96 96)⟩⟩,⟨⟨Z513,(R u69 Z1898 69),Z3505,Z513⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2160 98),Z3805,(R (R Z775 u95 95) u111 111)⟩,⟨Z1236,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3956,Z1236⟩,⟨Z1507,(R u59 Z2928 59),(R Z4101 u126 126),Z1507⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u98 Z1740 98),(R u63 (R u59 Z3037 59) 63),Z4130⟩,⟨Z593,(R (R Z1982 u47 47) u55 55),Z3619,Z593⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2228 48),Z3874,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1322 82),(R u59 Z2608 59),Z3997,(R u82 Z1322 82)⟩⟩,⟨⟨(R u69 Z330 69),(R u34 Z1801 34),Z3319,(R u69 Z330 69)⟩,⟨Z648,(R (R Z2058 u112 112) u120 120),Z3688,Z648⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2299 u47 47) u61 61),(R Z3911 u8 8),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2696 u120 120),(R (R Z4033 u23 23) u126 126),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),Z1866,Z3458,(R u1 Z420 1)⟩,⟨Z721,(R (R Z2116 u73 73) u97 97),Z3763,Z721⟩,⟨(R u69 Z1065 69),(R u48 Z2341 48),(R Z3939 u126 126),(R u69 Z1065 69)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2789,Z4057,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z529,(R u34 Z1916 34),Z3525,Z529⟩,⟨(R u32 Z783 32),(R u59 Z2178 59),Z3826,(R u32 Z783 32)⟩,⟨Z1262,Z2512,Z3964,Z1262⟩,⟨Z1532,Z2958,Z4107,Z1532⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1752,(R u128 (R u124 Z3110 124) 128),Z4144⟩,⟨Z618,(R Z2006 u111 111),Z3635,Z618⟩,⟨(R u82 Z907 82),(R Z2247 u60 60),Z3879,(R u82 Z907 82)⟩,⟨(R u82 Z1331 82),Z2630,(R Z4015 u126 126),(R u82 Z1331 82)⟩⟩,⟨⟨(R u69 Z340 69),(R u34 Z1813 34),Z3327,(R u69 Z340 69)⟩,⟨(R u69 Z658 69),Z2064,Z3719,(R u69 Z658 69)⟩,⟨(R u82 Z999 82),Z2309,(R (R Z3917 u8 8) u126 126),(R u82 Z999 82)⟩,⟨(R u32 Z1400 32),(R (R Z2722 u55 55) u61 61),Z4039,(R u32 Z1400 32)⟩⟩,⟨⟨(R u1 Z426 1),Z1880,Z3465,(R u1 Z426 1)⟩,⟨Z735,(R u34 Z2132 34),Z3773,Z735⟩,⟨(R u82 Z1109 82),Z2364,Z3944,(R u82 Z1109 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u56 (R u24 Z2878 24) 56),Z4062,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z545,(R u98 Z1936 98),Z3572,Z545⟩,⟨(R u48 Z790 48),(R u59 Z2190 59),Z3830,(R u48 Z790 48)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2538 u81 81) u97 97),Z3970,(R (R Z1282 u73 73) u81 81)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R (R Z2964 u123 123) u125 125),(R Z4113 u126 126),(R u32 (R u24 Z1620 24) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u34 (R u1 Z1668 1) 34),(R u124 Z2995 124),Z4119⟩,⟨(R (R Z562 u67 67) u73 73),(R u98 Z1948 98),Z3595,(R (R Z562 u67 67) u73 73)⟩,⟨Z808,Z2211,Z3849,Z808⟩,⟨(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),Z3976,(R u18 Z1297 18)⟩⟩,⟨⟨(R u69 Z282 69),Z1778,(R (R Z3198 u61 61) u64 64),Z4153⟩,⟨Z628,(R u48 Z2013 48),Z3661,Z628⟩,⟨Z917,(R u124 Z2259 124),(R (R Z3900 u8 8) u23 23),Z917⟩,⟨(R u59 Z1357 59),(R (R Z2646 u119 119) u123 123),(R Z4023 u23 23),(R u59 Z1357 59)⟩⟩,⟨⟨Z401,(R u98 Z1829 98),Z3341,Z401⟩,⟨Z701,Z2091,Z3739,Z701⟩,⟨Z1051,(R (R Z2328 u111 111) u125 125),Z3924,Z1051⟩,⟨(R u124 Z1430 124),(R (R Z2748 u119 119) u125 125),Z4045,(R u124 Z1430 124)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1892,Z3493,(R (R Z509 u66 66) u73 73)⟩,⟨(R Z772 u111 111),(R u98 Z2152 98),Z3800,(R Z772 u111 111)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3951,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u32 Z1501 32),(R u59 Z2916 59),Z4091,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨Z185,(R u98 Z1735 98),(R u63 (R u59 Z3031 59) 63),Z4126⟩,⟨Z587,Z1958,Z3615,Z587⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2222 u111 111) u123 123),Z3866,(R (R Z829 u96 96) u112 112)⟩,⟨(R u18 Z1306 18),Z2594,Z3983,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u23 23),(R (R Z1795 u67 67) u97 97),(R Z3203 u64 64),(R Z4161 u126 126)⟩,⟨Z637,(R u56 (R u48 Z2028 48) 56),Z3682,Z637⟩,⟨Z952,Z2283,(R Z3906 u8 8),Z952⟩,⟨Z1381,(R u124 Z2681 124),(R Z4028 u23 23),Z1381⟩⟩,⟨⟨(R Z405 u88 88),(R u98 Z1840 98),Z3439,(R Z405 u88 88)⟩,⟨Z716,(R (R Z2112 u73 73) u97 97),Z3759,Z716⟩,⟨(R u69 Z1059 69),(R u48 Z2332 48),Z3934,(R u69 Z1059 69)⟩,⟨Z1447,(R u56 Z2755 56),Z4053,Z1447⟩⟩,⟨⟨Z517,(R Z1899 u97 97),Z3517,Z517⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2161 98),Z3806,(R (R Z776 u95 95) u111 111)⟩,⟨Z1247,Z2488,Z3958,Z1247⟩,⟨Z1510,Z2946,Z4103,Z1510⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u59 Z3042 59) u60 60),(R Z4132 u126 126)⟩,⟨Z614,(R (R Z1983 u47 47) u55 55),Z3620,Z614⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2230 48),Z3875,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1323 82),(R Z2617 u55 55),Z4005,(R u82 Z1323 82)⟩⟩,⟨⟨Z334,(R u34 Z1802 34),Z3321,Z334⟩,⟨(R u69 Z652 69),(R (R Z2061 u112 112) u120 120),Z3703,(R u69 Z652 69)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2300 u47 47) u61 61),(R Z3912 u8 8),(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2700,Z4034,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1874 u5 5),Z3460,(R u1 Z421 1)⟩,⟨Z722,(R u34 Z2125 34),Z3764,Z722⟩,⟨(R u69 Z1069 69),(R u48 Z2343 48),Z3940,(R u69 Z1069 69)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2801 u120 120) u126 126),Z4058,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z530,(R u34 Z1918 34),Z3553,Z530⟩,⟨(R u48 Z784 48),(R u59 Z2180 59),Z3827,(R u48 Z784 48)⟩,⟨Z1265,Z2513,Z3965,Z1265⟩,⟨Z1534,(R (R Z2959 u123 123) u125 125),Z4108,Z1534⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1764,(R u128 (R u124 Z3114 124) 128),Z4147⟩,⟨Z619,(R (R Z2008 u111 111) u119 119),Z3639,Z619⟩,⟨(R u82 Z909 82),(R u124 Z2252 124),Z3881,(R u82 Z909 82)⟩,⟨Z1341,Z2636,(R Z4017 u23 23),Z1341⟩⟩,⟨⟨(R u69 Z341 69),(R u34 Z1814 34),Z3328,(R u69 Z341 69)⟩,⟨(R u69 Z659 69),Z2070,Z3726,(R u69 Z659 69)⟩,⟨(R u82 Z1000 82),Z2311,Z3918,(R u82 Z1000 82)⟩,⟨(R u32 Z1406 32),(R (R Z2724 u55 55) u61 61),Z4040,(R u32 Z1406 32)⟩⟩,⟨⟨(R Z483 u2 2),Z1881,Z3467,(R Z483 u2 2)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z2137 34),Z3774,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1120 82),(R (R Z2376 u112 112) u126 126),Z3945,(R u82 Z1120 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z4064 u126 126),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z548,(R u98 Z1937 98),Z3579,Z548⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2192 u47 47),Z3831,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2539 u81 81) u97 97),Z3971,(R (R Z1285 u73 73) u81 81)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z2965,Z4114,(R u32 (R u24 Z1623 24) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u34 (R u1 Z1669 1) 34),(R Z3016 u126 126),Z4121⟩,⟨(R (R Z564 u67 67) u73 73),(R u98 Z1949 98),Z3596,(R (R Z564 u67 67) u73 73)⟩,⟨Z814,(R (R Z2217 u111 111) u123 123),Z3852,Z814⟩,⟨(R u18 Z1299 18),(R u98 (R u82 Z2583 82) 98),Z3978,(R u18 Z1299 18)⟩⟩,⟨⟨Z288,Z1780,(R (R Z3199 u61 61) u64 64),Z4155⟩,⟨Z630,(R u48 Z2016 48),Z3665,Z630⟩,⟨(R (R Z938 u20 20) u23 23),(R u124 Z2265 124),(R Z3901 u8 8),(R (R Z938 u20 20) u23 23)⟩,⟨(R Z1362 u31 31),Z2647,(R Z4024 u23 23),(R Z1362 u31 31)⟩⟩,⟨⟨(R Z402 u88 88),(R u98 Z1836 98),Z3343,(R Z402 u88 88)⟩,⟨Z707,Z2093,Z3741,Z707⟩,⟨(R u69 Z1052 69),Z2329,Z3926,(R u69 Z1052 69)⟩,⟨(R u124 Z1436 124),(R (R Z2750 u119 119) u125 125),Z4047,(R u124 Z1436 124)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u69 Z1893 69),Z3495,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2154 98),Z3801,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3954,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u32 Z1503 32),(R u59 Z2926 59),Z4093,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u98 Z1736 98),(R u63 (R u59 Z3035 59) 63),Z4127⟩,⟨Z588,Z1971,Z3617,Z588⟩,⟨(R u18 (R u1 Z833 1) 18),Z2223,Z3868,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1316 82),(R u59 Z2596 59),Z3985,(R u82 Z1316 82)⟩⟩,⟨⟨(R u69 Z328 69),(R (R Z1796 u67 67) u97 97),Z3317,(R Z4166 u126 126)⟩,⟨(R u69 Z646 69),Z2041,Z3684,(R u69 Z646 69)⟩,⟨Z961,Z2294,(R Z3907 u8 8),Z961⟩,⟨(R (R Z1389 u95 95) u123 123),(R u124 Z2682 124),(R Z4029 u23 23),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),Z1852,Z3451,(R u1 Z408 1)⟩,⟨Z718,(R (R Z2114 u73 73) u97 97),Z3761,Z718⟩,⟨(R u69 Z1063 69),(R u48 Z2333 48),Z3935,(R u69 Z1063 69)⟩,⟨Z1453,(R u56 Z2756 56),Z4054,Z1453⟩⟩,⟨⟨Z518,Z1905,Z3521,Z518⟩,⟨Z777,Z2170,Z3808,Z777⟩,⟨Z1259,Z2499,(R Z3960 u126 126),Z1259⟩,⟨(R u32 Z1513 32),Z2947,Z4104,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1746,(R u128 (R u124 Z3108 124) 128),Z4141⟩,⟨Z616,(R (R Z1984 u47 47) u55 55),Z3632,Z616⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u48 Z2236 48),Z3877,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨(R u82 Z1325 82),Z2623,Z4007,(R u82 Z1325 82)⟩⟩,⟨⟨Z335,(R u34 Z1803 34),Z3323,Z335⟩,⟨(R u69 Z653 69),(R (R Z2062 u112 112) u120 120),Z3706,(R u69 Z653 69)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2302 u47 47) u61 61),(R Z3913 u8 8),(R (R Z969 u67 67) u81 81)⟩,⟨Z1394,Z2719,Z4036,Z1394⟩⟩,⟨⟨(R u1 Z423 1),(R Z1875 u5 5),Z3462,(R u1 Z423 1)⟩,⟨Z724,(R u34 Z2126 34),Z3765,Z724⟩,⟨(R Z1071 u81 81),(R u48 Z2345 48),Z3941,(R Z1071 u81 81)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2805 u120 120) u126 126),Z4059,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z531,(R u34 Z1922 34),Z3559,Z531⟩,⟨(R u48 (R u32 Z787 32) 48),(R u59 Z2184 59),Z3828,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1268,Z2525,Z3967,Z1268⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z2960 u123 123) u125 125),Z4109,(R (R Z1552 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z1765,(R u128 (R u124 Z3115 124) 128),Z4148⟩,⟨Z621,(R (R Z2009 u111 111) u119 119),Z3641,Z621⟩,⟨(R u82 Z912 82),Z2253,(R Z3895 u8 8),(R u82 Z912 82)⟩,⟨(R u59 Z1345 59),(R (R Z2641 u119 119) u123 123),(R Z4018 u23 23),(R u59 Z1345 59)⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z1826 98),Z3335,(R u69 Z342 69)⟩,⟨(R u69 Z664 69),Z2076,Z3733,(R u69 Z664 69)⟩,⟨Z1023,(R (R Z2323 u111 111) u125 125),Z3919,Z1023⟩,⟨(R u124 Z1424 124),(R (R Z2726 u55 55) u61 61),Z4042,(R u124 Z1424 124)⟩⟩,⟨⟨(R Z484 u2 2),(R u69 Z1882 69),Z3488,(R Z484 u2 2)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2145 98),Z3784,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1121 82),(R (R Z2378 u112 112) u126 126),Z3947,(R u82 Z1121 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2912,Z4079,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z557,(R u98 Z1938 98),Z3589,Z557⟩,⟨(R u48 (R u32 Z796 32) 48),Z2198,Z3832,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u34 (R u18 Z2551 18) 34),Z3973,(R (R Z1286 u73 73) u81 81)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2972,Z4116,(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z113,(R u34 Z1720 34),(R u63 (R u59 Z3029 59) 63),(R Z4123 u126 126)⟩,⟨Z575,(R u98 Z1950 98),Z3613,Z575⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2219 u111 111) u123 123),Z3854,(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1302 18),(R u98 (R u82 Z2586 82) 98),(R Z3980 u126 126),(R u18 Z1302 18)⟩⟩,⟨⟨Z300,Z1789,(R (R Z3200 u61 61) u64 64),(R Z4157 u126 126)⟩,⟨Z631,(R u56 (R u48 Z2019 48) 56),Z3668,Z631⟩,⟨Z948,(R u124 Z2269 124),(R Z3902 u8 8),Z948⟩,⟨Z1369,(R u56 Z2653 56),(R Z4026 u23 23),Z1369⟩⟩,⟨⟨(R Z403 u88 88),(R u98 Z1837 98),Z3385,(R Z403 u88 88)⟩,⟨Z713,Z2096,Z3756,Z713⟩,⟨(R u69 Z1057 69),(R u48 Z2330 48),Z3928,(R u69 Z1057 69)⟩,⟨(R u124 Z1440 124),(R (R Z2752 u119 119) u125 125),(R Z4049 u126 126),(R u124 Z1440 124)⟩⟩,⟨⟨Z512,(R u69 Z1894 69),Z3496,Z512⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2157 98),Z3803,(R (R Z774 u95 95) u111 111)⟩,⟨Z1235,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3955,Z1235⟩,⟨(R u32 Z1504 32),(R u59 Z2927 59),Z4097,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u98 Z1739 98),(R u63 (R u59 Z3036 59) 63),Z4128⟩,⟨Z590,(R (R Z1979 u47 47) u55 55),Z3618,Z590⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2224 48),Z3873,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1319 82),(R u59 Z2602 59),Z3995,(R u82 Z1319 82)⟩⟩,⟨⟨(R u69 Z329 69),Z1799,Z3318,(R u69 Z329 69)⟩,⟨Z647,Z2044,Z3686,Z647⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2297 u47 47) u61 61),(R Z3908 u8 8),(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u124 Z2693 124),(R Z4031 u23 23),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z415 1),Z1855,Z3456,(R u1 Z415 1)⟩,⟨Z719,(R (R Z2115 u73 73) u97 97),Z3762,Z719⟩,⟨Z1064,Z2339,Z3937,Z1064⟩,⟨(R (R Z1469 u31 31) u61 61),(R u56 Z2767 56),Z4055,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z525,(R u34 Z1910 34),Z3524,Z525⟩,⟨(R u48 Z781 48),(R u59 Z2173 59),Z3823,(R u48 Z781 48)⟩,⟨Z1260,Z2511,(R Z3963 u23 23),Z1260⟩,⟨(R u32 Z1516 32),Z2948,Z4106,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1751,(R u128 (R u124 Z3109 124) 128),Z4142⟩,⟨Z617,(R (R Z2005 u111 111) u119 119),Z3633,Z617⟩,⟨(R u82 Z906 82),(R u48 Z2241 48),Z3878,(R u82 Z906 82)⟩,⟨(R u82 Z1328 82),Z2624,Z4011,(R u82 Z1328 82)⟩⟩,⟨⟨Z336,(R u34 Z1810 34),Z3325,Z336⟩,⟨Z654,(R (R Z2063 u112 112) u120 120),Z3716,Z654⟩,⟨(R u82 Z998 82),Z2307,(R Z3915 u8 8),(R u82 Z998 82)⟩,⟨(R u32 Z1395 32),(R (R Z2721 u55 55) u61 61),Z4038,(R u32 Z1395 32)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1877 u5 5),Z3464,(R u1 Z424 1)⟩,⟨Z726,(R u34 Z2131 34),Z3767,Z726⟩,⟨(R u82 Z1107 82),Z2362,(R Z3943 u23 23),(R u82 Z1107 82)⟩,⟨Z1478,(R u56 (R u24 Z2875 24) 56),Z4060,Z1478⟩⟩,⟨⟨Z544,(R u98 Z1932 98),Z3560,Z544⟩,⟨(R u32 Z789 32),(R u59 Z2186 59),Z3829,(R u32 Z789 32)⟩,⟨Z1274,(R (R Z2537 u81 81) u97 97),Z3969,Z1274⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z2961 u123 123) u125 125),Z4111,(R u32 (R u24 Z1617 24) 32)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z1770,(R u128 (R u124 Z3116 124) 128),(R Z4151 u126 126)⟩,⟨Z622,(R (R Z2010 u111 111) u119 119),Z3644,Z622⟩,⟨(R u82 Z914 82),(R u124 Z2257 124),(R Z3896 u8 8),(R u82 Z914 82)⟩,⟨(R u59 Z1350 59),(R (R Z2642 u119 119) u123 123),(R Z4020 u23 23),(R u59 Z1350 59)⟩⟩,⟨⟨Z346,(R u98 Z1827 98),Z3337,Z346⟩,⟨Z694,Z2083,Z3735,Z694⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R (R Z2325 u111 111) u125 125),(R Z3922 u23 23),(R (R (R Z1044 u5 5) u22 22) u23 23)⟩,⟨Z1428,Z2733,Z4043,Z1428⟩⟩,⟨⟨Z497,Z1886,Z3489,Z497⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2148 98),Z3794,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2379 u112 112) u126 126),Z3949,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u59 Z2914 59),Z4081,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u98 Z1942 98),Z3591,(R (R Z559 u67 67) u73 73)⟩,⟨Z804,Z2200,Z3847,Z804⟩,⟨Z1288,(R u34 (R u18 Z2557 18) 34),Z3974,Z1288⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z2989 u60 60),Z4117,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
