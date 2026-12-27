import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s1868036 : Store4 := (node (node (node (node (node (lf 90119) (lf 68723570810909) (lf 1711436585663037500) (lf 90119)) (node (lf 14026940559) (lf 5167996941) (lf 3359083) (lf 14026940559)) (node (lf 87421510402190) (lf 15101272217) (lf 10604478492) (lf 87421510402190)) (node (lf 12685025453) (lf 7047274569) (lf 15033909344) (lf 12685025453))) (node (node (lf 10134610055) (lf 12953559217) (lf 3383707) (lf 10134610055)) (node (lf 954862087250813074) (lf 114363102445710) (lf 3375481) (lf 954862087250813074)) (node (lf 15101075601) (lf 68725987057755) (lf 1294371) (lf 15101075601)) (node (lf 106114751783081) (lf 1941613) (lf 16107700336) (lf 106114751783081))) (node (node (lf 13624254603) (lf 1876169) (lf 3211569) (lf 13624254603)) (node (lf 10330573028832560971784) (lf 132506252353741) (lf 3383707) (lf 10330573028832560971784)) (node (lf 1876149) (lf 139103053652125) (lf 16912728188) (lf 1876149)) (node (lf 12685058227) (lf 1657386792527921232) (lf 128656685744206) (lf 12685058227))) (node (node (lf 96216999387271) (lf 14564270217) (lf 3473755) (lf 96216999387271)) (node (lf 120409073901723) (lf 16443416787) (lf 131951059927056) (lf 120409073901723)) (node (lf 1400875) (lf 106993846205060452603936802) (lf 1573038) (lf 1400875)) (node (lf 106115288604825) (lf 8389566579) (lf 15704342629) (lf 106115288604825)))) (node (node (node (lf 1138823) (lf 106115557187757) (lf 139104597410012) (lf 1138823)) (node (lf 12013707411) (lf 15906480331) (lf 3506539) (lf 12013707411)) (node (lf 15100797085) (lf 1558296054712647754) (lf 12483526684) (lf 15100797085)) (node (lf 97318524510351) (lf 62129453998121) (lf 16107651184) (lf 97318524510351))) (node (node (lf 13355901063) (lf 614467) (lf 3473689) (lf 13355901063)) (node (lf 1677910023) (lf 62128917192783) (lf 3473785) (lf 1677910023)) (node (lf 352291) (lf 68725718556701) (lf 1573022) (lf 352291)) (node (lf 132504104607917) (lf 68727060930637) (lf 14631329882) (lf 132504104607917))) (node (node (lf 11476885643) (lf 56630151028807) (lf 3178821) (lf 11476885643)) (node (lf 7969822186296669536392) (lf 8855446076609772716176) (lf 9663963152) (lf 7969822186296669536392)) (node (lf 96218610196615) (lf 1843297) (lf 1572899) (lf 96218610196615)) (node (lf 16443187381) (lf 13577312604388730732592) (lf 123159932829786) (lf 16443187381))) (node (node (lf 113810124955787) (lf 58829979623499) (lf 3408225) (lf 113810124955787)) (node (lf 8043618171440365453450) (lf 9003002018649834406036) (lf 10604445720) (lf 8043618171440365453450)) (node (lf 102816082649227) (lf 893029) (lf 15033811040) (lf 102816082649227)) (node (lf 101716906541208) (lf 8389566517) (lf 15704408170) (lf 101716906541208)))) (node (node (node (lf 1204363) (lf 139100906021045) (lf 3162371) (lf 1204363)) (node (lf 12013756563) (lf 15906611405) (lf 3457393) (lf 12013756563)) (node (lf 12953313425) (lf 121510733439131) (lf 113260167282716) (lf 12953313425)) (node (lf 96768768655502) (lf 1630362445917470794) (lf 1597632) (lf 96768768655502))) (node (node (lf 22541666230281) (lf 1728707) (lf 3178789) (lf 22541666230281)) (node (lf 10671562903) (lf 62127843385361) (lf 3219847) (lf 10671562903)) (node (lf 1466531) (lf 139103322218715) (lf 14631026778) (lf 1466531)) (node (lf 1466419) (lf 139104127639725) (lf 15704342595) (lf 1466419))) (node (node (lf 24740957921293) (lf 927851487757353094) (lf 3457357) (lf 24740957921293)) (node (lf 1270030489893355530) (lf 63228026183699) (lf 12886081552) (lf 1270030489893355530)) (node (lf 11879653543) (lf 193520556769360) (lf 14630469667) (lf 11879653543)) (node (lf 466983) (lf 132506990543024) (lf 131956025983066) (lf 466983))) (node (node (lf 113811198697607) (lf 129207314784459) (lf 3514795) (lf 113811198697607)) (node (lf 51131384569869) (lf 1630359) (lf 113259898847256) (lf 51131384569869)) (node (lf 3288703019) (lf 2007269) (lf 15704899690) (lf 3288703019)) (node (lf 103916399583387) (lf 206715971502136) (lf 16912449650) (lf 103916399583387)))) (node (node (node (lf 1597587) (lf 139101174472877) (lf 3293443) (lf 1597587)) (node (lf 15944596496403) (lf 1504246261309030414) (lf 3359091) (lf 15944596496403)) (node (lf 12953297041) (lf 120960977617050) (lf 128653330300956) (lf 12953297041)) (node (lf 62125695639569) (lf 129758144512202) (lf 1572965) (lf 62125695639569))) (node (node (lf 1812062219) (lf 1679555) (lf 3326245) (lf 1812062219)) (node (lf 10330428896601853558792) (lf 123709085573321) (lf 3441021) (lf 10330428896601853558792)) (node (lf 1417385) (lf 139103322218709) (lf 1294438) (lf 1417385)) (node (lf 1482805) (lf 9298226494919463764140) (lf 16913031292) (lf 1482805))) (node (node (lf 43431850270731) (lf 15638012103) (lf 3457359) (lf 43431850270731)) (node (lf 102815008776339) (lf 7852433491) (lf 119856431841296) (lf 102815008776339)) (node (lf 11879653513) (lf 15101272273) (lf 15704342563) (lf 11879653513)) (node (lf 3825541145) (lf 1666395641519816754) (lf 128657893703776) (lf 3825541145))) (node (node (lf 26939175837705) (lf 8043708269824413548682) (lf 3408231) (lf 26939175837705)) (node (lf 14832345243) (lf 6510288921) (lf 128653061865496) (lf 14832345243)) (node (lf 4094042157) (lf 1612345298024710182) (lf 1573050) (lf 4094042157)) (node (lf 103366643826842) (lf 68727329366077) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 286727) (lf 68723570745373) (lf 1711436585662906428) (lf 286727)) (node (lf 14027202705) (lf 100344827939109294114947084) (lf 3391851) (lf 14027202705)) (node (lf 10671595673) (lf 1008925627771322520) (lf 10469269532) (lf 10671595673)) (node (lf 15906250925) (lf 7047274537) (lf 1876154) (lf 15906250925))) (node (node (lf 11208351879) (lf 12953526449) (lf 3211535) (lf 11208351879)) (node (lf 954862087519273109) (lf 113813011087502) (lf 3408249) (lf 954862087519273109)) (node (lf 864778000343957648) (lf 53332555816989) (lf 1335454) (lf 864778000343957648)) (node (lf 106114751783057) (lf 68727060930667) (lf 1572978) (lf 106114751783057))) (node (node (lf 10403045515) (lf 1745101) (lf 3244349) (lf 10403045515)) (node (lf 12416393365) (lf 132506252353737) (lf 83572547584016) (lf 12416393365)) (node (lf 1026919682631073954) (lf 8265136760400524181660) (lf 1425443) (lf 1026919682631073954)) (node (lf 12148170901) (lf 1657386792527921200) (lf 131955220676686) (lf 12148170901))) (node (node (lf 96217938927759) (lf 1663051) (lf 3490139) (lf 96217938927759)) (node (lf 120409073868947) (lf 14832836821) (lf 9664610320) (lf 120409073868947)) (node (lf 1342096881098178570) (lf 125359560868002) (lf 1597614) (lf 1342096881098178570)) (node (lf 864792845361676440) (lf 7852679253) (lf 16107044965) (lf 864792845361676440)))) (node (node (node (lf 1204359) (lf 106115557187741) (lf 139104597409980) (lf 1204359)) (node (lf 10403111059) (lf 13758980237) (lf 3375473) (lf 10403111059)) (node (lf 10671562897) (lf 1558296054712647706) (lf 12886179868) (lf 10671562897)) (node (lf 792729753094504590) (lf 132506789159081) (lf 1523826) (lf 792729753094504590))) (node (node (lf 13356032135) (lf 811075) (lf 3522841) (lf 13356032135)) (node (lf 87421443301523) (lf 53331750412305) (lf 3506553) (lf 87421443301523)) (node (lf 811043) (lf 68725718491165) (lf 1294403) (lf 811043)) (node (lf 132504104607913) (lf 68727060930605) (lf 15033172035) (lf 132504104607913))) (node (node (lf 13624369291) (lf 56630151012359) (lf 3293509) (lf 13624369291)) (node (lf 1269787) (lf 1728595) (lf 10939924496) (lf 1269787)) (node (lf 92370185240710) (lf 1585320401323098192) (lf 1573027) (lf 92370185240710)) (node (lf 12685058197) (lf 132507057660081) (lf 14630559834) (lf 12685058197))) (node (node (lf 113811198697611) (lf 58829979639883) (lf 3440993) (lf 113811198697611)) (node (lf 1286173) (lf 1777875) (lf 11678187544) (lf 1286173)) (node (lf 129205167055019) (lf 1876195) (lf 1425509) (lf 129205167055019)) (node (lf 105565532782744) (lf 138554908639412) (lf 138554169589866) (lf 105565532782744)))) (node (node (node (lf 1335435) (lf 139100906021037) (lf 3187075) (lf 1335435)) (node (lf 14161240211) (lf 1695823) (lf 3482023) (lf 14161240211)) (node (lf 15100797073) (lf 121510733373595) (lf 119857237147676) (lf 15100797073)) (node (lf 96218677297294) (lf 1630362445917470762) (lf 13825998926) (lf 96218677297294))) (node (node (lf 40133852274697) (lf 1859779) (lf 3195173) (lf 40133852274697)) (node (lf 10671546515) (lf 62128917192721) (lf 3375485) (lf 10671546515)) (node (lf 1859747) (lf 139103053766869) (lf 15033679968) (lf 1859747)) (node (lf 7717937171) (lf 139104396091597) (lf 15705071722) (lf 7717937171))) (node (node (lf 42333143965709) (lf 7047028745) (lf 3359055) (lf 42333143965709)) (node (lf 102815008792731) (lf 14698569875) (lf 9664225296) (lf 102815008792731)) (node (lf 12416524455) (lf 1585320401323098192) (lf 14631067738) (lf 12416524455)) (node (lf 417831) (lf 132506722107568) (lf 14630666330) (lf 417831))) (node (node (lf 113811198828687) (lf 129207314800843) (lf 3539297) (lf 113811198828687)) (node (lf 10478164998020038606868) (lf 118761350283414) (lf 119856968712216) (lf 10478164998020038606868)) (node (lf 4094009387) (lf 57731273482311) (lf 16107552880) (lf 4094009387)) (node (lf 102816351084699) (lf 206715971371064) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 873787397950750854) (lf 139101174472861) (lf 3350935) (lf 873787397950750854)) (node (lf 29139004497941) (lf 1504245711217672206) (lf 3424627) (lf 29139004497941)) (node (lf 15101075613) (lf 120960977551514) (lf 131951865233436) (lf 15101075613)) (node (lf 1369121227708629008) (lf 129758144512170) (lf 1876160) (lf 1369121227708629008))) (node (node (lf 2885804043) (lf 1745091) (lf 3162411) (lf 2885804043)) (node (lf 10330573011789929414664) (lf 132505178595529) (lf 3473789) (lf 10330573011789929414664)) (node (lf 1482921) (lf 139103322218701) (lf 15704768618) (lf 1482921)) (node (lf 7852171315) (lf 9298240007367613317292) (lf 119860592590926) (lf 7852171315))) (node (node (lf 43431850270727) (lf 14564335817) (lf 3490127) (lf 43431850270727)) (node (lf 120407194820755) (lf 5704933397) (lf 123154966773776) (lf 120407194820755)) (node (lf 15637815465) (lf 123709823844560) (lf 15704809578) (lf 15637815465)) (node (lf 466969) (lf 1666395641519685682) (lf 131956428636256) (lf 466969))) (node (node (lf 10035389090457605750796) (lf 8634004080183119200394) (lf 3424615) (lf 10035389090457605750796)) (node (lf 8117414155484147122316) (lf 5973286937) (lf 131951596797976) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 1908841) (lf 1597626) (lf 11879686315)) (node (lf 103366643761306) (lf 68727329235005) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 548871) (lf 1423171020843745308) (lf 1711436585126035516) (lf 548871)) (node (lf 1204243) (lf 14027432139) (lf 3441003) (lf 1204243)) (node (lf 10671595665) (lf 1794139) (lf 10940022812) (lf 10671595665)) (node (lf 15906349229) (lf 7584161865) (lf 1523814) (lf 15906349229))) (node (node (lf 13355835527) (lf 106115490054320) (lf 3490065) (lf 13355835527)) (node (lf 1237015) (lf 1712209) (lf 3424633) (lf 1237015)) (node (lf 1008893188419813520) (lf 68725718605853) (lf 1425566) (lf 1008893188419813520)) (node (lf 132504104607919) (lf 68726792478797) (lf 16913006716) (lf 132504104607919))) (node (node (lf 11476787339) (lf 1026937276964864194) (lf 3350935) (lf 11476787339)) (node (lf 12416393353) (lf 132505178546321) (lf 85771570872336) (lf 12416393353)) (node (lf 1368103) (lf 9298154428528259072156) (lf 1425571) (lf 1368103)) (node (lf 16443154611) (lf 1657386792527724592) (lf 13825359950) (lf 16443154611))) (node (node (lf 113811198713999) (lf 50033081294923) (lf 3318163) (lf 113811198713999)) (node (lf 120409073868939) (lf 16443449557) (lf 138548129792016) (lf 120409073868939)) (node (lf 102816082665643) (lf 827491) (lf 13825851470) (lf 102816082665643)) (node (lf 105565532881064) (lf 7852679221) (lf 15704342630) (lf 105565532881064)))) (node (node (node (lf 1335431) (lf 139101174472891) (lf 139104597278908) (lf 1335431)) (node (lf 12013723795) (lf 14832771277) (lf 3408241) (lf 12013723795)) (node (lf 12953313433) (lf 1558296054712582170) (lf 10469531676) (lf 12953313433)) (node (lf 96768768688294) (lf 128108407095464) (lf 16912957564) (lf 96768768688294))) (node (node (lf 7305658333200028598407) (lf 1630403) (lf 3244315) (lf 7305658333200028598407)) (node (lf 10268893331) (lf 62127843434513) (lf 3539321) (lf 10268893331)) (node (lf 1368227) (lf 123709890978005) (lf 1597598) (lf 1368227)) (node (lf 8855234388183685070992) (lf 139104396091627) (lf 15033983072) (lf 8855234388183685070992))) (node (node (lf 13624500363) (lf 13893181639) (lf 3342661) (lf 13624500363)) (node (lf 50029725442067) (lf 63228026200147) (lf 11678122000) (lf 50029725442067)) (node (lf 1384489) (lf 193520556802136) (lf 1597603) (lf 1384489)) (node (lf 16443220149) (lf 132506990739664) (lf 14630568026) (lf 16443220149))) (node (node (lf 96217938911367) (lf 50033081278475) (lf 3473761) (lf 96217938911367)) (node (lf 33537051025429) (lf 1777863) (lf 12483493912) (lf 33537051025429)) (node (lf 8633859947400709554314) (lf 1908965) (lf 1876142) (lf 8633859947400709554314)) (node (lf 103916399648939) (lf 134705476960436) (lf 16107061360) (lf 103916399648939)))) (node (node (node (lf 1597579) (lf 139100906021021) (lf 3195139) (lf 1597579)) (node (lf 14161436819) (lf 1504246261309063238) (lf 3506545) (lf 14161436819)) (node (lf 15101075615) (lf 120410684874907) (lf 123155772080156) (lf 15101075615)) (node (lf 1450033) (lf 1630362445917274154) (lf 14631305306) (lf 1450033))) (node (node (lf 900812294652559497) (lf 11953940565911115726914) (lf 3227941) (lf 900812294652559497)) (node (lf 10671546503) (lf 123709085573325) (lf 3391869) (lf 10671546503)) (node (lf 10773348927599370633250) (lf 139103053766861) (lf 1294437) (lf 10773348927599370633250)) (node (lf 102816485367955) (lf 139104396091565) (lf 16107044931) (lf 102816485367955))) (node (node (lf 918828891648401546) (lf 99135754527527676485877768) (lf 3408207) (lf 918828891648401546)) (node (lf 102814874558611) (lf 981901281160872082) (lf 13087408144) (lf 102814874558611)) (node (lf 15637749927) (lf 15101305049) (lf 15033172003) (lf 15637749927)) (node (lf 1515577) (lf 64329148555347) (lf 138553095848026) (lf 1515577))) (node (node (lf 7600770206283894702214) (lf 120410416439435) (lf 3342691) (lf 7600770206283894702214)) (node (lf 10478164998020038606860) (lf 1777753) (lf 123155503644696) (lf 10478164998020038606860)) (node (lf 3020251149) (lf 1612345848116297798) (lf 1425522) (lf 3020251149)) (node (lf 846779546229620890) (lf 206715166064696) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 1105927) (lf 9298023808193998979228) (lf 3449251) (lf 1105927)) (node (lf 46731190542357) (lf 114363102478534) (lf 3473779) (lf 46731190542357)) (node (lf 12953264273) (lf 120410617757850) (lf 10469916700) (lf 12953264273)) (node (lf 106114751783085) (lf 129758144315562) (lf 1572966) (lf 106114751783085))) (node (node (lf 5033287691) (lf 1679561) (lf 3309867) (lf 5033287691)) (node (lf 10330573028832560988180) (lf 132506252353743) (lf 3506557) (lf 10330573028832560988180)) (node (lf 1876137) (lf 139103322218653) (lf 16107421808) (lf 1876137)) (node (lf 7852236853) (lf 1974385) (lf 123159127523406) (lf 7852236853))) (node (node (lf 1215980696489771014) (lf 15638077641) (lf 3359067) (lf 1215980696489771014)) (node (lf 102815008776331) (lf 14564368595) (lf 9664512016) (lf 102815008776331)) (node (lf 15637881001) (lf 1859683) (lf 16912769148) (lf 15637881001)) (node (lf 3825541145) (lf 1666395090623021106) (lf 15033319520) (lf 3825541145))) (node (node (lf 10035389090457605750792) (lf 8634058123378647646346) (lf 3457383) (lf 10035389090457605750792)) (node (lf 10671579287) (lf 15101272277) (lf 10201481240) (lf 10671579287)) (node (lf 12684992683) (lf 7584161895) (lf 13825949774) (lf 12684992683)) (node (lf 102816283967642) (lf 68726792364093) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 9518817198302440800262) (lf 106115557187765) (lf 139104127525053) (lf 9518817198302440800262)) (node (lf 5570256915) (lf 14832738507) (lf 3457387) (lf 5570256915)) (node (lf 12953313437) (lf 50033349713947) (lf 11678220316) (lf 12953313437)) (node (lf 97318524510375) (lf 7584161833) (lf 15704997994) (lf 97318524510375))) (node (node (lf 11208417415) (lf 581699) (lf 3522833) (lf 11208417415)) (node (lf 1677910035) (lf 44535523123217) (lf 3449251) (lf 1677910035)) (node (lf 1008911880117485712) (lf 68725987057693) (lf 1523870) (lf 1008911880117485712)) (node (lf 132503030849681) (lf 68726792478765) (lf 13826023502) (lf 132503030849681))) (node (node (lf 13624270987) (lf 1630279) (lf 3547567) (lf 13624270987)) (node (lf 14564139161) (lf 8265082710607389065360) (lf 10604380176) (lf 14564139161)) (node (lf 6912548903) (lf 9298167940976408625308) (lf 1523875) (lf 6912548903)) (node (lf 12685090997) (lf 1657386792259289136) (lf 138552290541646) (lf 12685090997))) (node (node (lf 96217938911371) (lf 58829174317131) (lf 3375457) (lf 96217938911371)) (node (lf 8043492070650799079562) (lf 16443482325) (lf 85772107743256) (lf 8043492070650799079562)) (node (lf 129205167038635) (lf 860261) (lf 14631157850) (lf 129205167038635)) (node (lf 105565532881048) (lf 8389566549) (lf 131957099724906) (lf 105565532881048)))) (node (node (node (lf 1597575) (lf 103916399665309) (lf 139104060407996) (lf 1597575)) (node (lf 14161207443) (lf 15906513101) (lf 3441009) (lf 14161207443)) (node (lf 15100797081) (lf 1558295504352788506) (lf 13087506460) (lf 15100797081)) (node (lf 96768768688270) (lf 1925227) (lf 1572931) (lf 96768768688270))) (node (node (lf 13745036271623) (lf 1663171) (lf 3522845) (lf 13745036271623)) (node (lf 87421443301511) (lf 62127843418129) (lf 3187075) (lf 87421443301511)) (node (lf 1400995) (lf 123709890977997) (lf 13825720398) (lf 1400995)) (node (lf 8855301943827363070096) (lf 132507057873069) (lf 1876163) (lf 8855301943827363070096))) (node (node (lf 15944059559947) (lf 13893165191) (lf 3375433) (lf 15944059559947)) (node (lf 50029725442059) (lf 50033483997203) (lf 12483428368) (lf 50029725442059)) (node (lf 7046832169) (lf 193520556802128) (lf 13825761358) (lf 7046832169)) (node (lf 466995) (lf 132506990739632) (lf 128657491050586) (lf 466995))) (node (node (lf 113810124955783) (lf 120410416455883) (lf 3490145) (lf 113810124955783)) (node (lf 51131384569877) (lf 1777815) (lf 12886147096) (lf 51131384569877)) (node (lf 8633913990596238000266) (lf 1941733) (lf 1425510) (lf 8633913990596238000266)) (node (lf 103916399648923) (lf 206715971502168) (lf 138554572243056) (lf 103916399648923)))) (node (node (node (lf 1335443) (lf 139101174472885) (lf 3227907) (lf 1335443)) (node (lf 7748434236364146507923) (lf 1504246261309063182) (lf 3539313) (lf 7748434236364146507923)) (node (lf 12953297049) (lf 120960977617098) (lf 10469818396) (lf 12953297049)) (node (lf 62125695672337) (lf 1630361895557480490) (lf 15033958496) (lf 62125695672337))) (node (node (lf 5033271307) (lf 1646787) (lf 3309861) (lf 5033271307)) (node (lf 711652314142883974) (lf 132505178595533) (lf 3416479) (lf 711652314142883974)) (node (lf 1482915) (lf 139103053766813) (lf 1876126) (lf 1482915)) (node (lf 98968060313746) (lf 8855504637150434525356) (lf 16107724912) (lf 98968060313746))) (node (node (lf 1171471) (lf 14027399367) (lf 3440975) (lf 1171471)) (node (lf 120409073885339) (lf 1744981) (lf 113259361976336) (lf 120409073885339)) (node (lf 12416589993) (lf 15101305041) (lf 1876131) (lf 12416589993)) (node (lf 3825639449) (lf 1666395641519816786) (lf 15033221216) (lf 3825639449))) (node (node (lf 1187857) (lf 129206509461643) (lf 3359079) (lf 1187857)) (node (lf 10478164998020038557708) (lf 5973385241) (lf 15369175064) (lf 10478164998020038557708)) (node (lf 7315234859) (lf 1612345848116297766) (lf 16912859260) (lf 7315234859)) (node (lf 103366643826858) (lf 2072701) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 4764852231) (lf 12953559225) (lf 3482023) (lf 4764852231)) (node (lf 117108257235091) (lf 114363102478478) (lf 3252619) (lf 117108257235091)) (node (lf 15101075609) (lf 1810525) (lf 138548935098396) (lf 15101075609)) (node (lf 132503030849709) (lf 129207784521898) (lf 15705047146) (lf 132503030849709))) (node (node (lf 5033517067) (lf 1745097) (lf 3326251) (lf 5033517067)) (node (lf 10330573028832560988168) (lf 132505178595473) (lf 3539325) (lf 10330573028832560988168)) (node (lf 1482925) (lf 139103053717661) (lf 1294450) (lf 1482925)) (node (lf 12416622771) (lf 62129722695729) (lf 13825261646) (lf 12416622771))) (node (node (lf 96216999387275) (lf 15638143177) (lf 3440987) (lf 96216999387275)) (node (lf 120407194820747) (lf 14832804051) (lf 128652524994576) (lf 120407194820747)) (node (lf 15637749897) (lf 63229100089443) (lf 1523886) (lf 15637749897)) (node (lf 106115288703129) (lf 2007157) (lf 138553498501216) (lf 106115288703129))) (node (node (lf 10035389090457605734408) (lf 1679437) (lf 3506535) (lf 10035389090457605734408)) (node (lf 10671579279) (lf 15101272265) (lf 138548666662936) (lf 10671579279)) (node (lf 15906218155) (lf 62129454243913) (lf 14631256154) (lf 15906218155)) (node (lf 1548349) (lf 1711436585663037532) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7a2f9c25b0489 0x11da2fac2a304ae 0xbe427d44778982 0x129c25245f78bb6) (w 0x1294253846a8bf3 0xfcc2fec3510bf7 0x18061be83ee8bff 0x4d42258465086d)) (q (w 0x107c23e4603846a 0x1816260848a88fb 0x64a212c4710849 0xc8c28d460782d6) (w 0xacc1a8451b8ba2 0x182e12c838c8c13 0x18362d2820b0b19 0x183410d82150af1))) (q (q (w 0x12d425b8468842b 0x1836238846e8437 0x116a22cc49308b1 0x130422e445b88e2) (w 0x6a307c46708bb 0x6a2a9c5a90aa6 0x6a2aec55d0b72 0x6a2a5c5910a96)) (q (w 0x9122a3c57b0a8e 0x16ea19dc33b0672 0x9122bdc56700e6 0x155c00d4611856a) (w 0x8bc11883168aaf 0xcd619a82448c27 0x63a25ac4b70969 0xdc4205461580e6)))) (q (q (q (w 0x106c21c461786de 0x8340fc441b826a 0x1a403385648873 0x37406c85528c33) (w 0x19c080461b81c2 0x1cc2b0461d81ba 0x5ac1ce461f8b26 0x188e03981008c43)) (q (w 0x114a312c1a50449 0x18a623386278982 0xb0c19d462b8532 0x18b629b85410a7a) (w 0x6a22bc4a708ad 0x6a2a2c5450ac6 0x14ea2a7c5a70a9e 0x17622b1c53f06be))) (q (q (w 0x5a40c7462f86be 0xe32319c06b0c63 0x18d61e883cf04ba 0xf4a31bc1a10321) (w 0xb2212fc25b04be 0xa84151825b050a 0x107e20f849084b7 0x14542ef83250b91)) (q (w 0x8fc12182c88923 0x18ee26084808c73 0x7e410f81c703cd 0x7ac09d81e68c7b) (w 0x4e409f81e883cf 0x126e253849a83d7 0x1262253c6050901 0xe841e744998982))))) (q (q (q (q (w 0x18fe081821c8983 0xf4c1e7828f0771 0x79209ec13d02ba 0x9ea320c139027e) (w 0x1cc18c831d050e 0x93c01646438af6 0x8b411882f28c8b 0x192624c848a8c8f)) (q (w 0xd4a325c24f0545 0x129c1ca464d8bf6 0x107425c464f878a 0x182a20ec4a50806) (w 0xdbc1dc44a586da 0x6fc0e381f88c17 0x194e25a84a28ca3 0x10c432ac4af0821))) (q (q (w 0xfca32bc135000e 0xbe41f9465987c6 0x36c16986428cb7 0x15ec2b2806d0a9e) (w 0x1264250457b8c32 0x76c27a461987b2 0x15ea321c597021a 0x15022bdc52f0b4e)) (q (w 0x1044003465d87c2 0x12041c944118826 0x12d424644138842 0x12060d283d28843) (w 0x6440bdc17b02dd 0x4bc0c9448d8326 0xc62246c48d025a 0xaec122465f81c2)))) (q (q (q (w 0x198e1f084028cc3 0x1934332c1db0cb5 0x294080464d85f2 0x4cc1b58362814b) (w 0x124025839e86c7 0x199e1f085dc86d7 0x11e0228047073d 0x114a334c5fb07e9)) (q (w 0xac0c844538c0a 0x19ae0b5818e8c0b 0xb413081590069 0xccc19a415985da) (w 0xcce17283ec84c3 0x121a19ac0e30631 0x6040c744878926 0x5440c7466d82fa))) (q (q (w 0x120e25b848282a3 0x7f225bc3cb076d 0xb9c207466f81c2 0x8bc118831c8ce3) (w 0x19d615e835a8ce7 0x19de03780730a89 0x101233cc20d0819 0x9c080467b8746)) (q (w 0xe8c1e2406f80de 0x19fe021829e8cfb 0xa7a197c32f0489 0x36c080468180e6) (w 0xf440ad838c8d07 0xbfc1224685879a 0xcb4197468785fa 0xcbe0fc8578865b)))))) (q (q (q (q (q (w 0xa8a15cc2b90c21 0x1954224461180e6 0xbc224c235000e 0x2fc04e80990066) (w 0xb0c1224655817a 0xb9617284088d13 0x1032345c4710929 0xa1c18c468d8662)) (q (w 0x77405f468f863a 0x1122348c03103bb 0x9ea349c26504da 0x1a5618c83170096) (w 0x7e21dcc2910771 0x18a41a5469781c2 0xe4234cc2a9052e 0xb04344469b8746))) (q (q (w 0x7140e681f68d13 0xbe42fe83f48d3b 0x64a34fc37d0bfb 0x12c33f415182a2) (w 0xc2c307834c8cff 0x11be345846e8d43 0x1a2e1a886290529 0xd32351c2a90781)) (q (w 0x113411a46a585f2 0xa7c012829c889b 0x1a9e307834e804b 0x1aa6148828f06b5) (w 0xffa1bac37d06e9 0x8d2355c3c10842 0x18a41a742358896 0x18ac1a8444b852e)))) (q (q (q (w 0x118e23884628c57 0xdda22bc45708f5 0x11fc25583f503a2 0xd8e119836283a3) (w 0x6da1f6c37107d9 0x8c416a41b78262 0x5be097816e8463 0x9e20b6c12f02d9)) (q (w 0x4b40a54279845e 0x94611682508297 0x9f216ac37107d5 0xdbc1db427d845e) (w 0x9ee117827a876f 0xe321ddc36f0775 0x1a433b438d86da 0xcce1b8833280d3))) (q (q (w 0x58a0bdc12f02f5 0x4ac1b041638252 0xdc61b784b686c3 0x5621f5c52d0c59) (w 0x8a4349415985de 0x106620c800688e3 0x1a20ac415000d 0x10c409a4007882e)) (q (w 0x10c62198134882f 0x4d2219c4350269 0x113c12a4135886e 0x124c228828284ab) (w 0x109e22384268507 0x10ba215c4470855 0x12bc21d442f888e 0x10562588414886b))))) (q (q (q (q (w 0x1a218c4b10861 0x127c2194007893e 0x106623284188867 0x10fa11ac4650469) (w 0x4b400d4437888a 0x4de09b801a825b 0x6a099c1330035 0x4c400d412f825e)) (q (w 0x10ee291801a8263 0x6a21fc5050035 0x132c00d44458ab6 0x3600681428037) (w 0x50a009c0130285 0x15340a14017802e 0xd9411583608287 0x111e2d7855686c3))) (q (q (w 0x4ca227c1550949 0x16bc0a141338466 0xdc614783708287 0x10fa21dc52d0875) (w 0x16cc222443f8a1e 0x6e26a801a888b 0x60c09c838d07a5 0x119634284518c16)) (q (w 0x11ee009800d0261 0x11fe1c083830c05 0xfd2249c04902d9 0xecc342449f8bf2) (w 0xe1c1c28602894b 0xf142108400895f 0x3a600580e88963 0xf0225bc20d081d)))) (q (q (q (w 0x12d420144cb8842 0xb46168847089ab 0x14161e084530529 0x4b2291c3870c05) (w 0x10741f9454d8046 0x155e1f08576883b 0x156e1d583a90c05 0xf022d7c3a70c05)) (q (w 0x7341f646038746 0x9120e6c409081e 0xb9219fc33f0682 0xffa172c1cd05c6) (w 0x95c1e643418746 0x9741e743cd84b2 0xf842ba425d87a2 0x18b610d834c8813))) (q (q (w 0x7ea1a0c3e10681 0x7040db4677841a 0x1ab60fe81fb0d27 0xe7c1cc81670775) (w 0xb0e161835a82cf 0x1012357c327069d 0x1ac61a7821b8436 0x17ce171828d0be5)) (q (w 0x103a358c3270d61 0x6da1d8c3b10426 0x1ace0fb81fb0122 0x10d620b843502c5) (w 0xf42166c2cd05a1 0x183424442d1854a 0x1ade14682448d6b 0x89235cc3b50815))))))) (q (q (q (q (q (q (w 0x10c422046bb8412 0x1106159834e8863 0xd3235ec46f0789 0x8fc1a145fb8bf6) (w 0xe0c0a383768d7f 0xe0e10681f6828f 0x114215bc2b70cc1 0xd42228c6850512)) (q (w 0x2ea330c3c108de 0x90c1db4685805e 0x1b0e23783c68d83 0x1222362c45d0619) (w 0x60c20546c788b6 0x1b2e0ca82248d93 0x1b36193821b0699 0x182615986bd0c11))) (q (q (w 0xf62367c1070a49 0x106c23a8361039e 0xfcc1b0c201070e 0x17e420183ef0c02) (w 0x11a42358499096a 0x141c193834d08ce 0x150c2b583e10d9e 0x107223ac3ab0746)) (q (w 0xa2c02a441d87c2 0x180410183608517 0x100c1a083f307de 0x12d4233849907c2) (w 0xd0623585f908d2 0x15d41f0847507fd 0xd3423484b50ae6 0x14921b0c5770ad2)))) (q (q (q (w 0x1b3c28343ef821a 0x15dc2b48361064e 0x15a41f784eb05f2 0x11d60b581fc86c3) (w 0x7f22a1c0e10639 0x6322b5c1fb0382 0xc8c3504601834a 0x1b4603081908d9f)) (q (w 0x7ea369c1a7031d 0xd8c1cf46d582d6 0x63a36cc16b0daf 0xf2e0b586210796) (w 0x1b6e0a8814b0325 0xc5a36ec1c10819 0xb4236fc31b0126 0x18341ff83530742))) (q (q (w 0xb4625184ab096a 0x9f21a9c0730541 0xd4c15186e1850a 0xd3430783088dc7) (w 0xe6c14482788c1f 0xdf424f46e5873e 0x5540a5449f890a 0x7ec04881f68dcf)) (q (w 0xb8617083ec8dd3 0x6da375c3a10725 0xe841e246ed838a 0x1a0e05986828ddf) (w 0x4c2378c1c10439 0xb7c35b46f3811a 0x5ba35bc31d0636 0x123436d814b0272))))) (q (q (q (q (w 0xa82246c6db0092 0x17e41f846e18dc2 0x1bde0b486ac8deb 0x1be6097812d0325) (w 0x8b6116822f0c21 0x52a37dc1a5024d 0x13436d46fd82a6 0x2cc2a946ff853e)) (q (w 0x81c0db4553816a 0x1ada380c1fb03fa 0x1ade151829f04ae 0x103420582910685) (w 0x93414682c88e07 0x195a126c2a3053e 0x11e21b2c22b06ca 0xde41cb84798906))) (q (q (w 0x1c1e32983f08e0b 0x402384c1850775 0xf12047c0db011e 0x194c200470b854a) (w 0xb4616883f28ca7 0x1ba2386c3e105f2 0x14432b470f82c2 0x264079404f809e)) (q (w 0xa241cf4051819a 0xaa433042898736 0x1986193834c8caf 0x7ea388c2a9052d) (w 0x1c26144839b0e12 0x1a9e19186a70619 0x10660b184190879 0x10f60d0819d08f5)))) (q (q (q (w 0x4c006812f0319 0x4c006812d0286 0x4c00685468e27 0x50c38947158b06) (w 0x63c03385368e27 0x14da38bc1690026 0x1c6e0068719821a 0x1c6c38b84470e25)) (q (w 0x111c38c8016888f 0x634011814a888f 0x153238bc165031e 0x15360c7818d0086) (w 0x7840ef8717088d 0x43429341df87de 0x15320efc22303be 0x5c38941e18dd2))) (q (q (w 0x7860f081fa888f 0x14b429b844702ca 0xc4416f82308e27 0x34009843a85bf) (w 0x114c14b43118a6e 0x114e156826b0cfa 0xc4629b80170621 0xfc230cc61907e1)) (q (w 0x5c2a546538ca6 0x5940b4800d0e2f 0x4c38b47198b36 0x153238bc59b001a) (w 0xdf437a419f833e 0x77c29446f58972 0x1c76036854a8e37 0xf3c1e9828f0c15)))))) (q (q (q (q (q (w 0x1c6c320863e8e3f 0x18fe0ef81c707ee 0x19c03686e90a95 0x15e42b087190326) (w 0x165416982f28c83 0xa6414b824704d6 0xc9c1a784670c4e 0xaac08180c70a16)) (q (w 0x134408780ab0b2e 0x1b4031861f025e 0x6340c8816900ae 0x15e42b085910e36) (w 0x6ba063c1df02ae 0xaac35347218216 0x19142c9472384d6 0x43c06285970e46))) (q (q (w 0x38406985950a16 0x69c26880af0196 0x19040c8813f0e42 0x15e438d863f018e) (w 0x2bc08081df0ac2 0x16440c98169026e 0x1c6c31f80c70c82 0x3160ef85610af2)) (q (w 0x314033806d026d 0x31c32085610b22 0x3160ef871b0c7e 0x6fc06280d903f1) (w 0x1c6c2bc80c70c82 0x1c72062c63f03be 0x1c8c2c940c780ce 0x13442cb85950dc6)))) (q (q (q (w 0x43c06580e10a16 0xe3c08081030216 0xe3e057806d0012 0x15840a5802b0af2) (w 0x3140a981df0e36 0x18fe2fd83f2818b 0x152a320c2d3012d 0xcba322c0d901ba)) (q (w 0xcbe0f281bf038e 0x1c760a981bf03c9 0x1c86155826b0895 0x165a392c1df0ac1) (w 0x15e2393c327021e 0xf841ff83a10c42 0x12d414b82630b46 0xd3c23384690c4e))) (q (q (w 0x142c2cb87270556 0x3142cf8103021e 0x1344039859300ae 0x77c392871b00c6) (w 0x15e2393c71b0202 0x77c0c9872982d6 0x71c0fb85788e57 0x54c392818703ca)) (q (w 0x1ca20f2c1df0e3a 0x7940c7471d83be 0x167c0f2c72b0e3a 0x3fc39281df018a) (w 0xcba38ec71b0e4e 0x1cac2bc81530c8a 0x2bc0558561018e 0x77c062859f0e3a))))) (q (q (q (q (w 0x71c0fb40af8e36 0x55c0a9818c818b 0x71c1098717065f 0x31c2bc816b0dd2) (w 0x2bc2d2871b03ca 0x7960ef856103be 0x187a38ec47706ed 0x164a392c0570e42)) (q (w 0x1914391838f049e 0x6fc0e381f90196 0x15e42b081e50b3e 0x43c2cb810b09a2) (w 0x77c38d81030a16 0x6440ab8718871f 0x84c35947278326 0x1c9c0a987170e32))) (q (q (w 0xc8c392838f0e33 0x43c28584d10b2e 0x167c38d81030216 0x16942bc856103ca) (w 0x77c2ca81df015e 0x30c0f686408207 0x55c0a980ab031a 0x84c38c8717018e)) (q (w 0x158405785a5038e 0x15e438d810301c2 0x1cc13d40ab83be 0x1c64061c31d0d1e) (w 0x5a40df81b7012a 0x38405581fb03f2 0x1c6c2b085790206 0x7940ef80af0b4a)))) (q (q (q (w 0x2be33883ec8157 0x7ea081c3230e41 0x1b920efc1650cda 0x3120f2c16b06c6) (w 0x54c0c540c5837e 0x2bc16a415782ae 0xaac15985c2815f 0xc84191851e8317)) (q (w 0x1424391857e8427 0xb562c3857d099e 0xe3e06580dd01be 0x32c06c80db05a9) (w 0x151c391861a85ab 0x6c222854f087e 0xb56065838f05aa 0x13ca1c7c2f909cd))) (q (q (w 0x1c8c2b8443f85f2 0x190634483d28a3f 0x1a7a315c2ab0c55 0x15a42b9866d8566) (w 0x19c627584cd0ade 0x5a209c41308cd 0xeb41e747198b06 0x1c96036818e8e37)) (q (w 0x1bf639286fd0319 0xf841bd871b0b19 0x11ac2fc866507ea 0x15f40b782ab06a2) (w 0xbe42af807300ce 0xc9c1f082d08e4b 0x41c1d685090b1a 0x52c31a800902de)))))))) (q (q (q (q (q (q (q (w 0x1bf4392819102a6 0x162c2c2866d0b12 0x160c0f5857903aa 0x2ac27682f90abe) (w 0x1bf6054865485a3 0x6942c4866d0b09 0x157c2bc81d505a2 0xa52168c0ab09da)) (q (w 0x4542c0472584d6 0xb462bc82d10e4f 0x15e41688111099d 0x18c033801a85a3) (w 0x4442a5472980da 0x71c0fa401b8036 0x63c11181e3037e 0x3f400d816902ae))) (q (q (w 0x1ca416880ab016a 0x71e05581e682af 0x135c233826b0d89 0xac17c86e3069a) (w 0x32c0b584df0322 0x34c262832301ba 0x136c0c780e109b2 0x88c08881150986)) (q (w 0x374055801b038e 0xb4439481570202 0xd3435a83968037 0x9ea0abc32304d6) (w 0x13640f1c31d0d1e 0x25417c835f02ae 0x137c27181f909ba 0x136c0fd816102d6)))) (q (q (q (w 0x41c10f8115098a 0x18c26184d709a2 0x364059810100e6 0xb44055801b0022) (w 0x2d403681008037 0xb4c061868282af 0x3843398157025e 0x1712061c16b02d2)) (q (w 0x174c28e85dd0206 0x1744260839289bb 0x13cc233866d0c76 0x2ac0ea8721069e) (w 0xccc17944c18556 0x1754315840d048e 0x144c279832705f2 0x1b1c14b4333863e))) (q (q (w 0xccc13583970ce7 0xcce05582ab0982 0x119c1e7863b0dd5 0x19b4191834d0b86) (w 0x13c42bd851105f2 0x15c05581d50666 0xab41e985da8667 0x122422d8297054a)) (q (w 0x16f42e4826b072e 0x15c26e835f0666 0x145c08185d68667 0x15c19985cd0b7e) (w 0x189c23882968667 0x119c1f182490496 0xbe41a8864d0c56 0x173c2ec82ab0646))))) (q (q (q (q (w 0x14642f284f90bd2 0xccc2ac85e10b82 0x79c0f4811502ba 0x5ac0b0801b0156) (w 0x1cc02b82d10186 0x194431e81ed0312 0x2cc08080850156 0xb440b48157025e)) (q (w 0x92e1f0864c810b 0xcce15583270c99 0x4bc04280950c79 0x55c16881690156) (w 0xe8c1e885b6810b 0xe541d084b70b72 0xc8c1a784670c76 0x16b416383430556))) (q (q (w 0x8dc03b8223022a 0x9ac28782390476 0xf8e2d4822d0b4e 0x21400c85b30a96) (w 0x5a40b0801b02ae 0x21616880c302d6 0x17242e6866d0ba1 0x170a238c1d509e6)) (q (w 0x16f4260c5bf0cda 0xde226ec1d509e2 0x1b3c1ea846708ee 0xc8c17c864d069e) (w 0x17642f285e90556 0x170428c84f90b9e 0x1c8c1c7868a8a1f 0xde21c7c26b0556)))) (q (q (q (w 0xd7c382437988f2 0x9ac1c785d70bba 0xe841bc8392871f 0x11c42e9863506be) (w 0x104a1bcc0ab0b9a 0xd7c1a684138742 0x171417c83230c6a 0x11e628885bf09ba)) (q (w 0xde41c784f10b7a 0x16ea1bcc0ab0a1e 0x2ac27885bd08f2 0x11e61558350871f) (w 0x1034179849105ea 0xc34187831f0596 0xfd226ec4630c1a 0xdcc2ee84fd05f2))) (q (q (w 0x13f605581d506be 0x13f428b87230bad 0x13742558489072e 0x104c1a844dd84d6) (w 0xaac17c863506be 0x17242e684710ba6 0x2ac1c784dd09e6 0x1a9c16686a0871f)) (q (w 0xaac19182f90492 0x173c2ec85e50bd2 0x17842e0851909f2 0x74055838f0ab2) (w 0x1b8c0a081c906f2 0x5140a9802b03d2 0x58400d80ab0322 0xb44061816b02d2)))))) (q (q (q (q (q (w 0x4bc1f18444859b 0x71c1118115059a 0x3fc07e80d903e2 0x58400d80850196) (w 0xb44061816b02d2 0x6c08381e68037 0x3fc0fd401b8156 0x71c111821f031e)) (q (w 0x7ea00dc2d10036 0x6c2b0408581c2 0x141c28f8568838f 0x79e26685670aca) (w 0xb3632881b703f1 0x15dc1b0870d0ae9 0xde605581d509d6 0x3740e3821f0599))) (q (q (w 0xe3e00d854505a2 0x5b40ae871b0ce1 0x19440fd81eb03d2 0xf8e00880ab03aa) (w 0x141c2bb832706f1 0xe3c06c83e30ad2 0x88c083801b05a2 0x71c08a821f0222)) (q (w 0x17e420483f286f3 0xc9c17c834d08d6 0x75427585070aee 0x71c083801b0156) (w 0x144c19385d4871f 0xe3c2b442138426 0xe3e0e381150036 0xeb4131864b03cd)))) (q (q (q (w 0xf7c22e840b061a 0xc8c1a6863f08ce 0x13ac283867105f2 0x32c07f80ab03aa) (w 0x6c2b48567059a 0x45410f8111020e 0xe3c1bc800b038e 0x384166401b85a2)) (q (w 0x87c1bc800b0036 0x95200dc1c705a2 0xcc1c082990c4e 0xa441db41c7854e) (w 0x9560b586e483cf 0x193a153c16b073d 0xd12168c26b055a 0x18821a2c23d047e))) (q (q (w 0x84c24843798742 0xbe432e863e8427 0xde429d43818a7e 0xe3e1be853886f3) (w 0x79e20581e70819 0x5ac38f43e38392 0x942974409831a 0x1822209c2a5055a)) (q (w 0x524368444585f2 0x5940b4812f0622 0x17c09644718a5a 0x11c40c7818d00c2) (w 0xde41e2405f8a5a 0x9c0c840618cfa 0x9841a143798042 0xb9c19f828d0676))))) (q (q (q (q (w 0xb1e12182c6851b 0x5ba173c2a9069d 0x89219dc191008a 0xa342074343841a) (w 0x6a4294428d8816 0x18d212ec3b504ba 0xa340c081390a6e 0x14b429b83b504ba)) (q (w 0xa361d6840a84bb 0x7e4024848102d9 0x11c620583ad03ee 0x12060df86250a49) (w 0x984297826b0a61 0x18ec16282bf072a 0xd2c07c8467024a 0x11c40d3812284c3))) (q (q (w 0xfac19c833d0c82 0xef41fb85370a5a 0x7e4024816d081a 0x12620583ad03ee) (w 0x982091c26b0619 0xbe42948471054a 0x7e40b080490a66 0x13a429b852d03ee)) (q (w 0x14ec1d0840d063e 0x126108840b075a 0x3020b6c25d07a1 0x106c0ea844d0066) (w 0x9760ca8199044a 0x3bc21581d90181 0xe1c1e142618062 0xff429e8261092e)))) (q (q (q (w 0x12541c283c884c3 0xac4019807f084a 0x13a4130841b089a 0x3c410182010602) (w 0x14ac290832b0652 0xff417a853d0a6a 0x98613585ea8067 0x8660ce82190449)) (q (w 0xd6a022c0450319 0xacc35742b1854a 0x47408b84c70a02 0xb1603586fe857f) (w 0x642022c0450321 0x1be20adc15b02aa 0x45429d43018166 0x19c318433d8b3e))) (q (q (w 0x4b4116854e8697 0x7ec0b486f28793 0x60c1b8442583f2 0x24e04982de86e3) (w 0x14a2020c0410515 0xdbc1dc428b8c3e 0xee600b847a85bf 0x1c52063c0c70ac1)) (q (w 0x4ac1b244718e32 0x11ee309869486cb 0x1062162c0090589 0xda42ad44198252) (w 0x11fe1b3847e86d3 0xee20e3c249038d 0x31c29443b98286 0x124600886f6818f))))))) (q (q (q (q (q (q (w 0x1b8a240c1c10901 0xbec0e344dd80e6 0xafe08682be838f 0xee421d81490c6d) (w 0x14940fd81df02d2 0x7ac35d44fd8a52 0x12c189827c8a1f 0x147e00d85268a2f)) (q (w 0x1392074c00901d1 0x182a296c5c70556 0xdbc1e74545847a 0x15141c6436d86da) (w 0x156e25a867a8a8b 0xab42998121098d 0x1e407b457b8552 0x16c03e40798182))) (q (q (w 0x136c15685bc81ef 0x1c4035843a8b53 0xe6c14483ba8b67 0x16e600b86f88b6f) (w 0xc3a2dfc41f0ddd 0x9ac1cb430f84d6 0x1aa4176829c8b83 0xaf41e8846508a2)) (q (w 0x6941b6812100ea 0x158c1c9429d8016 0xe8420284b30c76 0x14ec0b081ff07a2) (w 0xc9c29c818d02d6 0x14040d283430a82 0xbb629386250416 0x27c04b82dd0191)))) (q (q (q (w 0x19409282ed056e 0x57c0f681f10416 0xe2c14e85330032 0x81c35d84470812) (w 0x6340b5862506da 0x149c1a18191008a 0xe843664065834a 0x20427483d105f2)) (q (w 0x14cc0328075023a 0x15040ff800b053a 0x1140c8820b0a02 0x10241c5818d02d6) (w 0x81c35d84470686 0x6941b685270c4a 0xf9c1f485ae80cb 0x100c202824904ce))) (q (q (w 0x189c25a8299052e 0xaac1a7846708d2 0x135422a409f864e 0x9ac20d829707d2) (w 0xb5c298844d064a 0xd5c344827b0636 0xe9c1e882a50582 0x14ac1b683a1074a)) (q (w 0x14bc29d85350a42 0x47632e853e8193 0x76c0e380c90ca6 0x27c299811f09d2) (w 0x10ec263852f001e 0x14e4032805f0b66 0x5ac02b837b0a76 0x644022840903e2))))) (q (q (q (q (w 0x14d4290852b031a 0x14041a1854103fe 0x1aec223814d0416 0xdb42938625040e) (w 0xd8c0234065834a 0x63c04082bd00ea 0x14ca023c1a502d6 0xe8415280470d62)) (q (w 0x5241e783d30e3e 0x1504280806502aa 0x7fc103820b088e 0xdb431286bb0686) (w 0x10ea023c527034a 0x1ba40c78043001e 0x10e0b581fb03c2 0x35407182130701))) (q (q (w 0x1c7c0ae87130ca2 0x13a40ea86e902ca 0x69429380430156 0x540b481e080cb) (w 0x149c0d280650876 0x19617c863e802b 0x56299821f0029 0x2c0b2819f03f5)) (q (w 0x35c298409f801e 0xd3419383210a02 0xfd432884ab0c1a 0xdec0ae82f90e26) (w 0x150400a809f0e3e 0x10c05584e903aa 0x14cc0d28527043e 0xc7c2fd83f4802b)))) (q (q (q (w 0x724024840d06f6 0x13a417c852703aa 0xf7c2ff40498156 0xf4c07c82a5081a) (w 0x7a402f815d024a 0x149c0ea81f30092 0x2ac274853305f2 0xcdc39085308193)) (q (w 0x17fc1ef840d063e 0x1c41e9852f054a 0x574263812500ae 0x7e40f4805f09fa) (w 0x78417c80c90ca2 0xdb4005800f013e 0x14ec05584e903aa 0x14cc0d2821f0086))) (q (q (w 0x3ea0a6c527002a 0x15409282bb067e 0x6441d9808100ea 0x6404483cf07a6) (w 0x7a421d815d02a6 0x7ec32881f902d2 0x49202ac0ab06da 0x644064808101aa)) (q (w 0x5740a9832f07a6 0x122040c0ab0a4e 0x15404087130902 0x54299821f034a) (w 0x5b2024c14d0a4e 0x69400a8049076a 0x1261b68634802b 0x1c7c0ae8545034a)))))) (q (q (q (q (q (w 0x2ac10f81eb0086 0x15602381a50a4e 0x64122825905e5 0xd5419c80e70126) (w 0x1944206868d02d2 0x57422381c9018a 0x46c10f81a506da 0x15c33983948033)) (q (w 0x14c40c8816104d6 0x7a423d8153065e 0x103429781c905c2 0xf4c15283eb057a) (w 0xef41d083b30032 0x540f580430a76 0x11c0d280ab043e 0x66293805507ee))) (q (q (w 0x6425b83eb07a1 0x11c00a805507ee 0x6629381a5077a 0x19440b4808b01cd) (w 0xf4c0ae8447018a 0xdb41de83eb0662 0x8403a404787ee 0x7a40a98191008a)) (q (w 0x11c20686750392 0xe32010c1a505de 0x18d2023c2ef0586 0x1c7c0ae804705be) (w 0x2ac00c836d0042 0x69410f80430242 0x5629380150236 0x27c0fd808b016d)))) (q (q (q (w 0x2ac10f801502ca 0xe0200ac5270032 0xa740ed8533064e 0x5ac38f815b0716) (w 0x44045808d03fa 0x81c18883430a82 0x82c28081a50d76 0x6427480150c4a)) (q (w 0xe8410d40118a4e 0xc9c15583cf069e 0x131c299852f02aa 0x17c08f8633008a) (w 0x15040ff80b70876 0x1aec10383110686 0x54312820b0a02 0x694293801906f2))) (q (q (w 0x540568010802b 0xaac2fe40118032 0x8241038446802b 0x8604581f88033) (w 0x1ae2022c3ad096d 0x18fa023c3b5015e 0x149202ac2f9064e 0xbec291405f8022)) (q (w 0x12ba03ac3f307e2 0xf0c194832b0402 0x1aea040c3ff0802 0x5cc21a408b833a) (w 0x10cc2218204813f 0x12cc2008081015b 0x107c1e183870932 0x111426340b7893a))))) (q (q (q (q (w 0x46402f853d09d2 0x14a408d8533022e 0xeac10185010193 0x14a402f853d02f2) (w 0x6640de80ac81ab 0x2b61d1867d07fe 0x18429882630619 0x7ec0ca80cb01ae)) (q (w 0x2b429d816b0086 0x11a422e841f096a 0x14941a7846708da 0x14d429080d503fe) (w 0x14cc08c84c70566 0x14f429385010236 0x642030c52900be 0x90c0a4827b0b66))) (q (q (w 0x2240508311025e 0x8bc02080fb0386 0x59406481950636 0x7ec0fc816902d6) (w 0xc841fe853101ae 0x46c2998061063e 0x14a42808119022e 0x1060ff85270a4a)) (q (w 0x121424d83db0a7d 0x6c413182cb072a 0x7e418d831902c2 0x2da030c52703f6) (w 0xf6c0628225032a 0x6c40f9853f036e 0x184071805f0a7a 0xc7c1fd83fd067a)))) (q (q (q (w 0x14c40ff80d50402 0x14d4290852b064a 0x149c02083270a66 0xd92044c2cb0a52) (w 0xf6c01e80310366 0x1ec03f8393072a 0x122c213863b0932 0x65420983c5092e)) (q (w 0x13a400e805f0a7a 0x14a409084c7023e 0xbec11a401d82c2 0x2040cc825d026a) (w 0x12a421584b5083e 0x75403a84ad0946 0x3540ff805f0a7a 0x3bc194832b0402))) (q (q (w 0x148429583fd07f6 0x131c08f84e90a6a 0x10419385330242 0x7429f403d8a52) (w 0x2240fb803d044a 0x10ec29482cb062a 0xcf403080e501c6 0xfec1fe83270a66)) (q (w 0x354100831f01e2 0xc94298852703fe 0xcc158401d8082 0x8942458195078a) (w 0x5841ca803d0c76 0xc7c0ff805f0a7a 0x14cc09084c707fa 0xf62948041064e))))))))) (q (q (q (q (q (q (q (q (w 0xba414282b904f5 0xcc0e281c306b6 0x14dc18f8195087a 0x98c01e81f703c2) (w 0x1494263801d062e 0x184c294812100be 0xcf403080e501c6 0xfec1fe83270a66)) (q (w 0x14c429381ff063e 0xa8a00ec041064a 0xe6a019c0710c0a 0x1861dd803d86c6) (w 0x15340ce86d904e2 0x740b586e903f6 0xc7c19285310c26 0x17c293852507ee))) (q (q (w 0x7602081ff0a52 0x9c42a6819d00c1 0x14a402f852507ee 0xfdc08e4061845e) (w 0x14f42bd852e80f7 0x1a1a03fc52900be 0xa941ad807f04de 0xffc25d841f078a)) (q (w 0x314112819500f6 0xc4c117801d0282 0x7ec030833d0746 0x14f429381ff0dd2) (w 0x1ba40db852900be 0x1860ff852703ee 0x18ec259807b07fd 0x584131807f872a)))) (q (q (q (w 0x17c29e833d0746 0x1840b58529003a 0x39a030c5270a4a 0x12e37481fb0096) (w 0x5ac19e83a300fd 0x1494030804b02c2 0x3ac0ff805f0a7a 0x149c294801d0082)) (q (w 0x1c2c14f406184c6 0x1fe319806b032a 0xabc02982690505 0x76c1f982f700ea) (w 0x148429a84e9098e 0x48402f853d0a56 0x14f2029c529023e 0x1d6294805f0af6))) (q (q (w 0xe841d186210679 0x1b7c02985308103 0xf140ca80330876 0x12e420f85f900fe) (w 0x59c1ff833d0976 0xd5c15a836300f6 0x80406a83f7054a 0x184040801d0082)) (q (w 0x1494294805f0a7a 0x1bd41ff40338a4e 0x14a402f853d00f6 0x62411281d50a72) (w 0xa7c035843b0dd2 0x740ff8033004a 0x17c29e80610102 0x9629385250a52))))) (q (q (q (q (w 0x20400e838f0d55 0x149402f853d00c2 0x149c012852f00ea 0xf12012c07b0a52) (w 0x10c40cd40338d96 0xaa435183c5029e 0x1860b581e080a7 0x68c1d180430a75)) (q (w 0x7fc29284c700a6 0x107c020820101aa 0x7429382e708da 0x14cc294805f0a7a) (w 0x14e29a8521004a 0x6c41ae83d90a7d 0x14ec0b581f70736 0x14941d083a307f2))) (q (q (w 0xb9c233849903fe 0x17c29e801d0a4e 0xcc01285330a52 0x14c03b81250156) (w 0xaa4173846d083e 0x7fc294805f0a7a 0x14cc00e804101d6 0x19942744033804a)) (q (w 0x12e430685f9057e 0x14f403d83ff097a 0x14cc00e852900be 0x9cc025401d804a) (w 0xe8c29d816b0c42 0xcc297801d0742 0x149c0ff804101d6 0x14a402f853d0a4a)))) (q (q (q (w 0xe840b5803c803b 0x14f41d1853b0a4e 0x96292852900be 0x59a019c07b0961) (w 0xf6119822f0472 0x824020c3630b6d 0x674020405383c2 0x14c294805f0a4a)) (q (w 0x149c29283f7007a 0x1132020c52900be 0xd9c1bf8053886e 0xe4c0ba837702c6) (w 0xa0401b822905b6 0x3d4079830d0616 0x10bc22e84770c76 0xc9433d84bf0966))) (q (q (w 0x149c06580e30a62 0x74294805f0a7a 0x14c0b14037804a 0x3cc185817505b6) (w 0xfe01f822901ea 0xfc18383dd0a7d 0xddc1b3837f04d2 0x10bc22e84770932)) (q (w 0xc9433d84bf0966 0x14f4131831d0a62 0xfe00e852900be 0xc7c19283350a61) (w 0xfc34d40538a4e 0x19ec259863b0726 0x7f40d8809500a6 0x17c29e8563006e)))))) (q (q (q (q (q (w 0x10429d8025003a 0x1c421d818d028a 0x82c2808633031e 0x149429385290a72) (w 0x63c038843b0dd2 0xde29385250c66 0xfe0ca80250191 0xac15082a50065)) (q (w 0x16cc07281930876 0xc9429886e903f6 0x9400e805f0a7a 0x14a42938221032a) (w 0xdc01f85010a4a 0xa84015843a8067 0x7ec2d9867f0326 0xa9429285270dd2))) (q (q (w 0x19ec25d841f078a 0xdc0ca82210066 0x74294805f0a7a 0xce020853b004a) (w 0x1ec1be81db0ca5 0x74294805f0a7a 0x132a01bc539004a 0x14e403d840106fa)) (q (w 0x9400e805f0a7a 0x14a4019852f00ea 0x47c15f8532804b 0xce294805f0a7a) (w 0x140423483270ab5 0x47c08b80330a66 0x5ac29d803709d2 0x17c29e801d004a)))) (q (q (q (w 0x7629385290a4a 0x9633d84210cf9 0x1032019c13f07c5 0xedc121829107da) (w 0x150429485250022 0x2bc2054037803a 0x1c4c09c8037007f 0x87c2a080430066)) (q (w 0x149400e80110446 0xfb2019c5270a52 0xde0f3803f0d82 0x186425081d30e39) (w 0x14f41be856307e2 0x8340f3853f07be 0x742a082190022 0x14a429280330a4e))) (q (q (w 0x5ac0ed80418a72 0x102021c5250a4e 0x106292852702d6 0x158c1e3864907b1) (w 0x1040e7853906fa 0x13a408f85330566 0x79c1ef853f0086 0x834008853d02d6)) (q (w 0x68c2638219032a 0x149c00e85410686 0x10629285290066 0x1b5c021c3130095) (w 0x79c0fd840d01f2 0xc4410680110d3a 0x15041a181a10432 0x14940198527003a))))) (q (q (q (q (w 0xfa008c0410a52 0xe6a00ec0370306 0x1c7a019c5b70306 0x3409740418a8a) (w 0x8342054017802e 0x8c0b7818e8097 0x18c36940538012 0x1d60c281e080e3)) (q (w 0x189203bc31f06b5 0x1b9a03dc1c1037e 0xa44122407f8046 0x20617183d104be) (w 0x872044c1650e3d 0x2860fc81fd02fa 0x100a055c06b02a1 0x1b4c2d040ad8642))) (q (q (w 0x135c15484e0815f 0xaac2dd40b78316 0x3261a683510642 0x5a06ac1db09dd) (w 0x1a8a00bc1430026 0xb9a06bc2e708de 0x1362071c2a90d86 0x108a072c4e50642)) (q (w 0x10b406840e7882a 0x3460438007800e 0x3be1e781850e3d 0x6b2078c2150a15) (w 0x13c2079c13b027e 0xbe426140f585f2 0xd341a780f50556 0x45e00b838281f7)))) (q (q (q (w 0x13b208cc2f909fd 0xc84296411b85f2 0x46208ec351069a 0x46608e80fb0642) (w 0xd3c07a82a90bed 0x174a08ec349069a 0x17542a885d10682 0x130426b411f8a26)) (q (w 0x10fc064412189e2 0x3ec08c80e50baa 0x39636481e68193 0x162c28483e100a9) (w 0x145a07dc4ed0b1a 0xfbc2b04125850e 0x860468020826b 0x10d2023c13f008d))) (q (q (w 0x4a404f408d8252 0x10e02181fa813f 0x20208fc5cb023d 0xaac14b408186da) (w 0x50611f82c68277 0x176208bc3b9022d 0xc9428441458746 0x6142db414d8afe)) (q (w 0x5ac01e81e082a7 0x1060208048807b 0x11fa0afc33b0319 0x18b4056416387ca) (w 0xc3c2c940ad8642 0x9420b3c59f0b2a 0x1294122416d84ae 0x5e615584ce82eb))))))) (q (q (q (q (q (q (w 0x17020c2c1c50db9 0x16542cf859306be 0x5a40fe418b8b46 0x67e25383c08337) (w 0xe420d6c2d30669 0x6a400b41b38c76 0x600086fc8353 0x15d20dec0c303f9)) (q (w 0x26c05e41bf8aae 0x7060b486da817b 0x70e0b580330cd5 0x17ac2e381230ba9) (w 0x73e05a86f2838f 0x1a6a0a2c1450bb5 0x69c0c841d384d6 0x75611e86be834f))) (q (q (w 0x48c01c805b01a1 0x189c22e82970612 0x9ac155834f08ce 0x34606981568073) (w 0x143a090c1210b79 0x7ae10681e701ca 0x142a0d4c1ab0351 0x1fc0c741ab8212)) (q (w 0xac414a407f831a 0x816070831a83f7 0x60c0d783cb06b5 0x5ac3108151031e) (w 0x8142ca826b0b3e 0x1b84151418384c6 0x165c19281aa840b 0x54400941ab8642)))) (q (q (q (w 0x4ea0efc16903be 0x4ee155834f0c52 0x14a40d5832301e1 0x82e1ab82a081e3) (w 0x85612780ff0541 0x70c0a883b1035d 0x158413e816b0cd6 0xad415e83630546)) (q (w 0x164c127820b042a 0x15e432280e101ba 0x546294811301fe 0x1640bb81bb0119) (w 0x62c1c883dd07ae 0x121c24d8297028e 0x118422f845908fa 0x60c2cf816706be))) (q (q (w 0xb2c2b085a304aa 0xd64179859d06c6 0x32c2cc82a506ae 0x191405a80e101ba) (w 0x44c26880ff0af2 0x2360a882930a52 0xfcc32c817702c5 0x17e40e8818b0722)) (q (w 0x118422f8463090e 0x167c1af858f0a92 0xdf40cf41478b46 0xe842d08391055a) (w 0x6ac2d281cd0766 0x9ac1af81470246 0xbf4343859f04fe 0x9542d1859d05ea))))) (q (q (q (q (w 0x16442cd836306b6 0x3842ca80dd0196 0x544149811309a2 0x23406a85610af2) (w 0xbca046c529021e 0x2d404683550126 0x2362bc85290c8a 0xab41ba84570e49)) (q (w 0x7ec363818a828f 0x6440c9815902c2 0x91c1498113021e 0x181c2cf826b0b3a) (w 0x158407f808d0056 0x14a407085950c8a 0x62a0b1c1510af2 0x1184243819302c2))) (q (q (w 0x167c0b1831f0246 0x234015859d0c0e 0x3fc0a882930ac2 0x3842ca86450196) (w 0x1c22046c5790a52 0x78a0a8c39b075e 0xcc437881510c46 0x1a4c0e782d3066a)) (q (w 0x2140fe83630922 0x23408485910186 0x5462b085790a52 0xd142d084070799) (w 0xbcc1238251028e 0x44c268810906aa 0x254036828b0b2a 0x167c1af8101018e)))) (q (q (q (w 0x16440e7862304aa 0x1584294808d0922 0x168c2bc815106c6 0x5b41ad41638b3a) (w 0x127c1c8416785e6 0xb940ba83a10b42 0x168c1af85910b36 0x10720b6c2f50b3a)) (q (w 0xd640b685a50356 0x59c17a82ff05fa 0x3542d181ff02c6 0x31c04a806d021e) (w 0x188c12a859f04d6 0xa2c0a8859506c6 0x158424881cf0202 0x14a42bc808d0b22))) (q (q (w 0xbcc040840c81ab 0xab412385a50b42 0xa6c1ef83e1054a 0x126c22d83d9052e) (w 0x6240c584850912 0xd7c06a86e902c2 0x95404a859f04d6 0x188c02b80c70516)) (q (w 0x16440d881cf0202 0x5442ca811309a2 0x23424885a306c6 0x16742b085790a52) (w 0x40404b80c681ab 0x2d4059854a812f 0xbf40b341138a52 0x72c05080a30672)))))) (q (q (q (q (q (w 0x7e40878109012e 0x1584080806d0c46 0xbac03b8308812f 0xa5c04b82a50596) (w 0x9ac244845b08c6 0x188c02b828b0316 0x5842cf81130202 0x167406a81fd08ea)) (q (w 0x15e4294808d0922 0x1de0a885950ac2 0x16440e780fd0921 0x23629485610af2) (w 0x167a04bc1e50b3d 0xc742ca825504d6 0xd8c311861d04c6 0x31c2b0828b012a))) (q (q (w 0x15e4294808d0202 0x3c4387818a8143 0x197c241859504aa 0x4ec14b831f08aa) (w 0xaac2ce83630142 0xa2c031809509a2 0x4043118057018e 0x158430e80770b2e)) (q (w 0x2862948579011a 0x1a9c26882a9015d 0x1dc2cb826b0e46 0x7cc07f80cb0ac2) (w 0x3842ca80d30a16 0x25c2bc85290142 0x2342b0861d0526 0x14a42bc80a101c2)))) (q (q (q (w 0xa9413186a6811b 0x93c10a80a38c22 0x142c2ca808d0b26 0x32c32280d301c2) (w 0x15e429485610142 0x1652046c0770b2e 0x93c10a850b0146 0x32c32280d301c2)) (q (w 0x158403b85970af2 0x83c09340a18a52 0x7d40c080830e2e 0x5a40558633058a) (w 0x28408080b10226 0x1dc2bc85930516 0x20e294808d0ac2 0x152401c80f103f1))) (q (q (w 0x20c03b85970b1e 0x2342b084750b3e 0x15e408284d101d6 0x40c26840a18a52) (w 0x1dc2cb805700c6 0x142c23a859f0106 0x15840de85950142 0x18e2bc8529011a)) (q (w 0x18c080819b0225 0x14a404685610af2 0x119c35284ee80c7 0x48c268845d0216) (w 0xc8c06580830e46 0x3842ca80d30a16 0x165c2bc852900c6 0x374070809700ee))))) (q (q (q (q (w 0x1584041829300c6 0x9e2031c5790a52 0x342dc4077850e 0x314359400d8026) (w 0x4a409583968027 0x236190834c8107 0x594104819d03c1 0x28604a81b6812f)) (q (w 0x5940f381c5006d 0x84434e840a806f 0xf3c03a871e8147 0x7e424981f680eb) (w 0x2be33486608157 0x6da03ac08900e9 0x2d4311408985a6 0x31612784dc8163))) (q (q (w 0x105a063c0b30c45 0x12206ac2010406 0x16c2024c139076a 0x3ae114822b0722) (w 0x402078c2a90d3d 0x1c442e340218042 0x17cc04041058bbe 0x42631785d68103)) (q (w 0x42e150835904b5 0x2de05b85a90bb5 0x932087c16b0735 0xac0c88111034a) (w 0x36c2c1832d0a8e 0xc742a1831701be 0x1cc2fa8611045a 0x37c12785468227)))) (q (q (q (w 0x188a06fc5830d6e 0x37c070812785e2 0x18441168113011e 0x3ea047c07300c6) (w 0xa3c0ed82c9075a 0x3a424683630732 0x23c08880730bea 0x4342768681020e)) (q (w 0x49c03181150b02 0x702047c0110c22 0x8b401483010052 0x1be2014c01100e6) (w 0x40430e80d9049e 0x1844039822d0052 0x1092014c08f0022 0x23e07e80b5045a))) (q (q (w 0x64431983790791 0x88404740df80e6 0x23e03180b301be 0xd8c21e81850065) (w 0x7540d2816b03ee 0x69411082c90482 0x814142816b0c2a 0x36437c824f06a6)) (q (w 0x23c080861d01c2 0x18c0888107022a 0x3a2047c073045a 0x9dc2a3806f020e) (w 0x1bc0a540df84e6 0x98c2bf86a70196 0x16242c082b30a12 0x42c17940fb899e)))))))) (q (q (q (q (q (q (w 0x1bc013802b062a 0x45407d82750a8e 0x6940d08073020e 0x2c2013c0630346) (w 0x5ec139810701d2 0x9c0c9804d0a8e 0x15fa013c06300e6 0x31c06580db0d4e)) (q (w 0x160428482b30163 0x98c0138115020e 0x68c26781a50b12 0xd7c2c5402780c6) (w 0xd3c233863b072e 0x1424207858d064e 0xd4c0838581054a 0x5f409281150b0a))) (q (q (w 0x5bc037802b02fe 0x18c06f85470b0e 0x1340b0819104c6 0x1360398027031e) (w 0xa842c4844f07a5 0x142405882a50566 0x16040888107099e 0x9c0c8804d022a)) (q (w 0x1cc0148263011e 0x482013c0630022 0x13c408a811103b6 0x2ba014c063021a) (w 0x8242e3871f06f6 0x1892026c57d041a 0x76c026806f8036 0x16f4083851101ea)))) (q (q (q (w 0x69408684f1022a 0x952026c02900c6 0xd8c04a8347066a 0x153c23a8141051e) (w 0x8c07f83d3079e 0x6340c7807f041a 0xd2c026816b00c2 0x41c08a8029034a)) (q (w 0x9c2d3857d0222 0x152011c0630022 0x4d427581db037e 0x15a408385070aee) (w 0xa60318027822a 0xc7c1ef81db00c9 0xa4022820d051a 0x4542b4813509d6))) (q (q (w 0x19c2022c55f00c6 0x44409a84eb03b6 0x1160318045022a 0x15a409a82f909d5) (w 0x6a400e404d822a 0x6ca00ec20d0d66 0xd7c14f846704c6 0x15bc1d08371069a)) (q (w 0x614034840b063e 0x4fc05581b5038a 0x15a42b68575003a 0x8940268571022a) (w 0xa42af820d0036 0x18c0118565008a 0x3e4021401d8022 0x8341c18677030a))))) (q (q (q (q (w 0xa607081bc8047 0x72021c05f0a51 0x40c00e40458e46 0x5600a801c80ab) (w 0x149202fc36d0101 0xb4400e404d809a 0x196229801c80c3 0x77a006c1430019)) (q (w 0xc000406981ba 0xe0b580368003 0x201bc06700d1 0x185c08b4001800a) (w 0xcc0c74005841a 0x20613085d480d3 0x23e2e385ef020a 0x3c2055c01f0821))) (q (q (w 0xac1e440af83b6 0x17a2058c60701b2 0x31e131826b073a 0x4206dc26b052d) (w 0x8bc1cf40df822a 0x1062074c16b0466 0x7c06780cd02e2 0x1c9409183950cfa)) (q (w 0x189c22e863b083e 0xe8c173846708da 0xa4c26984e1016e 0x3c613584db064e) (w 0x119c078862701b5 0xa4c27080b705ce 0x172078c4db064e 0xa5c392801f01ce)))) (q (q (q (w 0x33c06684670c4e 0x17613586a7069e 0xe441ff83d509c5 0x117431d84b50612) (w 0x464135846708d2 0x17415283d10742 0x133400881a5021a 0xfdc14984c909a6)) (q (w 0x17607884db064e 0x174008811509a1 0x161c1af858480bb 0x2403581c081cf) (w 0x3c60a9839a80d7 0x3d60ed81bf0cb5 0x195402783a50505 0x76c1f983e90d22))) (q (q (w 0x11ac2fc80f4809f 0x44426682ab069e 0x15a41828213003a 0x41c09a84eb022a) (w 0x3d61fb801100c6 0x13b207dc2210031 0x4440bc810d0c9a 0x162c008801d07c2)) (q (w 0x1a2081c32100c6 0x5ac33581a506c6 0x1a403381e480d3 0x44182810300cf) (w 0x18c00e829307ee 0x19c008406981ea 0x3d4393801d0526 0x44034830500c6)))))) (q (q (q (q (q (w 0x46c366406787ee 0x4340ff85810a12 0x441128115020e 0x161c1d1806300d3) (w 0x1104393410380ce 0x12543068107029a 0x68c26782ad0cfa 0x441828103032a)) (q (w 0x19c2c380f500c6 0xdec00a4103803a 0x13b41e7810583b6 0x43426783a10b02) (w 0x6940888069022a 0x3d400881030b12 0x1a6008801b00c6 0x106418480870619))) (q (q (w 0x122c02d805908ba 0x19f4032806102e6 0x136c2d5826b004a 0x84c03385d9028a) (w 0xef405b8305020e 0x45400e82930222 0x9603183f70022 0x164053809d0891)) (q (w 0xe2403e80bf0182 0x1661b380010062 0x27a030c2f90bb1 0x21c003814f0402) (w 0xf14202801f0076 0xc2404180eb072a 0x12d439280db0246 0x189c22e863b083e)))) (q (q (q (w 0x19c233846d08d2 0x2dc18281070426 0x4541498111077a 0xd9c03183f70022) (w 0x1e1d1801d04d6 0x1c940e983730bad 0xef405b8459090e 0x1c17382930222)) (q (w 0x4540838213003a 0x18c18283f70022 0x2a401780b880cb 0x33c07680d50822) (w 0x48c1848405010e 0x19421484610976 0x15542d580250332 0x1c17384db0a2a))) (q (q (w 0xd9c030826b0746 0x84c0888067003a 0xfdc0088115020e 0x106203ec30500c6) (w 0xe5400f803b010e 0x65c06d81230612 0x94313845d0c76 0x35c245822709b6)) (q (w 0x9ac1d186030a0a 0x2dc18281070426 0x741498111077a 0x18c1fb8011022a) (w 0x45403380610077 0x190a041c0630022 0x1f4030800705ce 0x84c033801d0106))))) (q (q (q (q (w 0xfdc0088115020e 0xea030c30500c6 0x13d427c834f000e 0x41c109810d00ce) (w 0x4441de80b7060a 0x4408a801d0526 0x1a1203ec06307ee 0x354041c4110152)) (q (w 0x53c04380cf01da 0x940918309080a 0x136c28a85550b56 0xb9c21484610976) (w 0x9ac1d1800700ca 0x41c1098111003a 0x18c1fb8011022a 0xd9c03e8061060a))) (q (q (w 0x21c06780aa800f 0x1a9c34586990c1e 0xe142264025803a 0x20a032c36705b2) (w 0x19436780cd01da 0x106c012826504da 0x80c100814f082e 0x2dc366860907fe)) (q (w 0x18400e8293077a 0x16c42ac836700fa 0x11a425a84730856 0x44426f85190882) (w 0x84c03380070bb2 0xfdc0088115020e 0x3da012c30500c6 0xfa4056402f805e)))) (q (q (q (w 0xd9c208841701aa 0xb3c129836880cb 0x29c18582010176 0x18406680510132) (w 0x10ac2d8855900fa 0x119c22e8473085e 0x44426f85190882 0x84c03380070bb2)) (q (w 0xfdc0088115020e 0x146012830500c6 0x7413680cf0d4d 0x18402880648107) (w 0xbc1d585b10ab2 0x11cc2138025077e 0x137c18282130882 0x14642ec808300fa))) (w 0x2dc0338107000e 0x741498111077a 0x18c1fb8011022a 0x5f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5679322303629496983598779609522183),(1,76473413374560222181712043),(2,9334921798841533825192),(3,563012083009790043),(6,8412526041763293757582),(8,158),(9,103366643884202),(10,468427691318779921),(11,1026919682631098536),(12,68915893012529460567990440),(13,1515679),(14,78),(16,6936818032266620067982),(17,76472048338016765945921694),(18,563012083076898907),(19,138551418536095),(20,986391134678147231),(23,563012082875457576),(25,9298240006267967250602),(27,8412557569709665673355),(28,2170458015767001613514229202255889),(29,563012083009781851),(30,76171182131326297667141807),(31,139104060145844),(32,9298244509314483323048),(33,1974430),(34,3948040130967424417809),(35,139104395690157),(36,139104395591853),(37,1139544861982597307),(38,12953436249),(39,11734236022228911288912172726239241711112084971409202923045508008401518598),(41,70729023428980979902242951),(42,3948040130967424344078),(44,14062375326980857813323457695974017138622598341413731402194961),(46,477888381105830866381948821520),(47,1085489020795371696),(48,563012081935917081),(49,192),(51,15771607131),(52,12483272795),(53,113812004266123),(55,1085473625686270111),(56,1085463728873529489),(58,623994626214584608231733461167),(59,995415378242396298),(60,386607293668238145668766643469147292467217),(61,1085473625216540847),(62,68727060783128),(63,128104917229738),(64,9298212975317508284491),(65,436899197002948619),(66,986391685037899935),(68,120410684686515),(69,869297544769167533),(70,1585335794821455960),(71,6774948801943641015287354764525582),(73,14832787611),(75,873804443132747949),(80,14161445043),(81,1139540460647653546),(82,87421510336535),(87,508963389251903513),(88,4766859013517517274544288597885006),(91,1080987069696835665),(94,84628054252211733247762454),(97,986391134476787871),(98,70730204160213284889378951),(99,8707628877405831684171),(100,106394770266998495654314081),(104,842269348257308807),(106,117270416639030957860732957),(109,12322906976431257542670),(111,1843393),(113,4169432588352093806640),(114,9335151511563211866289),(115,128655343640675),(116,129205704024239),(119,9298244509318241558704),(120,9298240006267967348906),(121,1080963428250927248),(122,11677966427),(125,8412584596256037658792),(130,128099614400529),(132,1053965465825337440),(135,1062978719843836079),(141,102264782725209),(142,12987588805061992259676),(143,874061838917533221584221454424),(145,12765628834750780792858),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,1425561),(155,873797843311214726),(157,3579082724901046591502),(158,76171219020309195453202601),(160,1008923428546789520),(163,279806791444641315438356643857),(171,96217939001479),(172,65590756609176836601135239),(173,128104850071694),(175,8633913992795529773222),(211,1085463728604979342),(214,120960977428627),(219,12081062034),(225,76171182131347188388061326),(227,856730678146176996341057290266),(238,10330573020586223779848),(241,8634062630277010899082),(245,76473561182725831944265880),(265,1135030266030686301),(278,113812541137055),(280,119860996235410),(293,4612203985717024129049),(298,71032730812578761746538634),(324,129207784546474),(326,1139544862318485692),(339,1058470170803527855),(358,846779546699251858),(362,579418203932035384258610643041),(384,58639359327890676726710406),(409,37783211944474858836140049),(417,1139516821147680944),(432,1135039062526664878),(433,227),(434,29922832695026112912244742),(437,129207784136843),(438,16175112368),(449,1139516821147631786),(502,16443408564),(520,14351864145614343323654),(523,14315123789751604543522),(531,3547409),(533,3547417),(535,3547421),(540,1139516821147631770),(543,981868288160776281),(544,1585329197751697425),(547,8412526042313250930856),(549,3579082725451138416654),(558,3383643),(568,102266662387880),(572,1585320401054588945),(584,102816082509963),(602,3416445),(653,8855419025868775497821),(655,1523897),(673,986403780672577695),(678,7158129430352400441490),(681,981872140075745370),(686,1134987379708313724),(693,102816485294234),(735,1914160141344309296),(736,13355924648408021327914),(764,3449209),(767,522470888995160120),(768,1085473624813813926),(772,4169450602750334599185),(778,932341891634380959),(781,842260551895662682),(785,932341340804694166),(786,1085473625686343855),(787,3383631),(796,1080987070167130256),(797,3383659),(801,123155973406777),(803,14497112214),(806,522470889263595545),(808,102816753819802),(810,3122240455364105195389349438561857214248787978),(811,4169450606599229603919),(817,1711436585595797564),(818,206715971444761),(819,123153691877472),(821,1058448728581857422),(823,986391134678106271),(827,1139516821147566234),(828,1139544860908855483),(843,986391685037965471),(846,134702725243050),(851,3579078221851175133210),(854,102815746965650),(857,103366643843242),(862,1589832798117167152),(870,4612172460519363936285),(874,1058449279075868826),(883,15637733510),(886,16443138194),(893,72846045570359781437407376),(896,869297543829471378),(897,76473561110659443088392348),(899,209464750571576),(909,1139543212648366256),(911,9298244509318241452204),(914,12322906976431257542726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1868036,get4 s1868036 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1868036 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xefc01781d900b1 0x109c21580250752 0x176426f844108e6 0x1c2ac85b10a32) (w 0xc14083821300ce 0xa4c08883bd016e 0xfdc0088115003a 0x1e03e806100c6)) (q (w 0x105c06a809b00f1 0x432a80a70822 0x664215842f03b6 0x38c23983ab0752) (w 0x137c22086570106 0x16c42f085190bb2 0x184003803b0ab2 0xa4c1de80b700fa))) (q (q (w 0x84c0888067003a 0xfdc0088115020e 0x1ba000c30500c6 0x76c00a400781f6) (w 0x56008811109be 0xd940ad81b90019 0xe542e0871f074e 0xdb40c7816102ca)) (q (w 0x3d403183f7034a 0x74135806900ce 0x2940eb80bc801b 0x35436683a7082e) (w 0x334208800d0bc6 0x48c02b801f0196 0x20c00a872501b6 0x41c1098067003a)))) (q (q (q (w 0xc141fb8011022a 0x189c239842b0002 0x234233863b08ba 0x17426f400d80c6) (w 0x440888067003a 0xaac006401f80c6 0x3617c801d003e 0x4a409585c10ab1)) (q (w 0x89c39285b0804b 0x189c31d8025001a 0x7c155834f08ce 0x41c1098067003a) (w 0x18c1fb8011022a 0xe428c400d860a 0xbe281850d098a 0x15c06580a503b9))) (q (q (w 0x5400e80db0246 0x189c239842b0062 0xaac1a7846708ba 0x4540838213003a) (w 0x3417c83050022 0x19c00e802f003e 0x45408382130222 0xc1403183f70022)) (q (w 0x199c3838402801b 0x6c31281ff0c86 0x84c07a800d0bb6 0xfdc0088115020e) (w 0x36000830500c6 0x59438f815b000d 0x1540d28057031e 0x13e426184fb09ce))))) (q (q (q (q (w 0x3d400684f509ee 0x444083811500ce 0xfdc0088069021a 0x22a003c00100c6) (w 0x1c7c09f813903d2 0x294027400d87ee 0x15c02d80cb019a 0x9ac02a804505f2)) (q (w 0x4342da85e709f6 0x20c00383670002 0x17e4239842b08da 0x119c31d802508d6) (w 0xbc00f82ab069e 0x45408382130222 0x18c18283f70022 0x3200ac01d00ce))) (q (q (w 0x19c07a8015034a 0x18c0088069021a 0x1d2006c00706f6 0x342d685db034a) (w 0x454000800706f6 0x18c07a806700d2 0xf2003c3f70022 0x360b580f10066)) (q (w 0x30c1b0401586c6 0x42e985a301be 0x7f41de85f10022 0x8342d1401f8b16) (w 0x7e2c581f9003e 0xef40f680030ae9 0x168a012c01f0b16 0x962c580250cee)))) (q (q (q (w 0x78c04a80c30d59 0x174c2ba80150922 0x942f880110002 0xef400e8293003e) (w 0x16fc23640018b16 0x89422080c7032a 0x138c2e983230d4e 0x3842ee80b70a3a)) (q (w 0x4406f81070222 0xef400e82930026 0x162c0f781f30196 0xe0a009c5a30002) (w 0x1c2f485f102d6 0x147427185d3008a 0x4442ba80e10bba 0x168c00880df020e))) (q (q (w 0x162c00080cb0026 0x19ac02285e88003 0x32c07080ff0ba6 0x14742c580df0bba) (w 0x10c08884e3020e 0x42f68575034a 0x1c01485d28027 0x15d400984390be2)) (q (w 0x42f680430b16 0x4c2d140158b46 0x540f6806e8027 0x17b402185a30b16) (w 0x98c2a1401f8002 0x1c193813b0ba6 0x19dc0c785f100ae 0x177428e84e3003e)))))) (q (q (q (q (q (w 0x37c08381110142 0x742d181a500f6 0x42f680430b16 0x62ba8013002a) (w 0x112a009c0f30449 0xc7418c8263063e 0xa9c01186b2802b 0x69c37d401f82d6)) (q (w 0x5ac34e40238322 0x4e40aa815e804b 0x454106801e8053 0x13fc00384f2805f) (w 0xce06f84ee8063 0x1a5c273804509e5 0x7e40658011020e 0x83427c80e5038a))) (q (q (w 0x110201cc03309ea 0x19e41d0831f0d7a 0xe40b580250146 0x65401984f50566) (w 0x140d184c309f6 0x160d2819d0342 0x14112801b09d1 0x2c41504005841a)) (q (w 0x3fc38182930c72 0xa9c00f831300ee 0x1b5407c836b005e 0x1bb200fc679041a) (w 0x25433740258122 0x1c2ef402f83c6 0x2bc2e840338b92 0x117418584f30b9a)))) (q (q (q (w 0x31201cc11d08ce 0x17c17940098012 0xd0c0e486790126 0x6941b68041088e) (w 0xac04b814902ae 0xee031800f016a 0x15340f8801b0449 0x18c0ab800f0016)) (q (w 0x71c003811e801f 0x119c179845d05ea 0xcc01c80c90596 0x940f58213003a) (w 0x3c110818703ee 0x444065802b0076 0x4340ab80e10012 0x34405a8063022a))) (q (q (w 0xd411f8230801f 0x2e005802d05e6 0x71c003843f023d 0xcc064846708ba) (w 0x4240a3402b8426 0x176c2ec802d89b6 0x7432685c90bae 0xb42de4035816e)) (q (w 0x17242eb85db0bb2 0x123c2fc8664805b 0xe84016851b078a 0xf7c01a831f081e) (w 0x91c01581eb000a 0x2dc00081590016 0x8c0f881950342 0x2400781930322))))) (q (q (q (q (w 0x55c07080cb01a2 0x18c088810d022a 0x7a002c06d016a 0x7dc1b181c3004a) (w 0x5ac3358221034a 0x1b40318111000a 0xe0c006400582ae 0x15340988133034a)) (q (w 0x3a40b580d901ba 0x6b40a083468013 0x4b4373825507a6 0x180401b8615022a) (w 0x341b781a500e2 0x15ac1b1810f0512 0x3a408380090cee 0x191a004c00502d6))) (q (q (w 0x1392005c23b0606 0x7420280810276 0x360648469096a 0x198c1528081052d) (w 0x189c25a83d1003a 0x3423384690742 0x84c00080330192 0x1fc02b80730186)) (q (w 0x7fc00c80ef02b6 0x45408381a506da 0x36004810d0222 0x7a2007c1390279) (w 0x34312800f0ca2 0x360d28009021a 0x504007c3ed0e05 0x4540ae862307a6)))) (q (q (q (w 0x44406180170166 0xd0c0248651059a 0x340838677041a 0x10e2006c1a506da) (w 0x3433b820d0006 0x188c03583008007 0x5e002822d00e6 0x30c3808491005d)) (q (w 0x92c04740198012 0x1c2ae401f80ae 0x40424880b30aa6 0x3242338627003e) (w 0x6410980330062 0x240028017016e 0x4440838003001a 0xe08a8001021a))) (q (q (w 0x4bc11d8115001d 0x2a004c20d0d66 0x8dc08a810d01fa 0x1c2ae8009026e) (w 0x37407080d30c36 0x18c00180d9000a 0x15dc00385668007 0x11c0c08048800b)) (q (w 0x13b41f08332800f 0x14242be8581099e 0x11e42c040098b1a 0x42005c4cf003a) (w 0x2bc2c4400d8006 0x742c084ed0b0a 0x5e082871a801f 0x98c135831b0afd))))))) (q (q (q (q (w 0x101c16a80e70722 0x18ec1e780530742 0x119c014858702be 0x133c0058471002e) (w 0x18940888107042e 0x69400e82930a3e 0x46c1a4800709da 0x16040008043021a)) (q (w 0x2003c043022a 0x45408881070012 0x43400e8293000e 0x1e02180030086) (w 0x9a004c13509d5 0x159a005c043000e 0xe440b0826b010a 0x15c41d0835f0726))) (q (q (w 0xf7c31d828d0096 0x76c1a885ff08ce 0xaac000856f009a 0x4542b48111099a) (w 0x157c1068009003a 0x60058043000e 0x82003c0270a49 0x2240db801500ae)) (q (w 0x384003820d0872 0xa4c08880b70abe 0x4542b48001003a 0x81c00940078a4a) (w 0x157c00d8111000e 0x1e00680010a4a 0x408a810d001d 0x1e00380098a4e)))) (q (q (w 0xe00880030009 0xfc1d0804d0c11 0x13342b4819501e6 0x6c08881150686) (w 0x83400085250ae6 0x3400380090006 0x630012 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h31 h55 h60 h61 h80 h95 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u27 Z1560 27) 31) 63)
  have u29 := (R u63 (R u31 (R u27 Z1566 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1571 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1572 27) 31) 63)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s1868036 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1519,(R (R Z3199 u61 61) u64 64),(R u1 Z8 1)⟩,⟨(R u80 Z388 80),(R u34 Z1912 34),Z3801,(R u80 Z388 80)⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z2256 107),(R Z3940 u15 15),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u60 Z2655 60),(R Z4056 u29 29),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u80 Z1646 80),Z3341,(R u65 Z125 65)⟩,⟨(R Z509 u66 66),(R (R Z2009 u111 111) u119 119),Z3858,(R Z509 u66 66)⟩,⟨(R u80 Z823 80),Z2332,(R Z3961 u15 15),(R u80 Z823 80)⟩,⟨Z1213,Z2753,(R Z4075 u32 32),Z1213⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1737 98),Z3546,(R u65 Z227 65)⟩,⟨(R Z591 u16 16),Z2051,Z3881,(R Z591 u16 16)⟩,⟨(R u82 Z914 82),Z2375,(R Z3980 u15 15),(R u82 Z914 82)⟩,⟨(R u82 Z1319 82),(R (R Z2880 u55 55) u64 64),Z4109,(R u82 Z1319 82)⟩⟩,⟨⟨Z332,(R u98 Z1840 98),Z3738,Z332⟩,⟨Z660,(R u98 Z2151 98),Z3914,Z660⟩,⟨Z1023,Z2511,(R (R Z4019 u23 23) u32 32),Z1023⟩,⟨Z1437,(R u60 Z2966 60),Z4143,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1528,(R (R Z3224 u125 125) u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z440 65),(R u98 Z1937 98),Z3808,(R u65 Z440 65)⟩,⟨(R u80 Z807 80),(R (R Z2297 u47 47) u61 61),(R Z3945 u29 29),(R u80 Z807 80)⟩,⟨Z1158,Z2666,(R Z4061 u29 29),Z1158⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1666 1) 34),Z3436,(R u65 Z129 65)⟩,⟨(R u27 Z520 27),Z2019,Z3862,(R u27 Z520 27)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2348,(R (R Z3966 u15 15) u32 32),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1223,Z2767,Z4084,Z1223⟩⟩,⟨⟨(R u65 Z237 65),Z1752,Z3632,(R u65 Z237 65)⟩,⟨Z615,Z2063,Z3898,Z615⟩,⟨Z949,Z2435,(R Z3987 u32 32),Z949⟩,⟨(R u82 Z1329 82),(R Z2885 u64 64),Z4124,(R u82 Z1329 82)⟩⟩,⟨⟨Z341,Z1860,Z3759,Z341⟩,⟨Z669,Z2166,(R Z3919 u15 15),Z669⟩,⟨Z1063,(R u34 (R u18 Z2560 18) 34),(R Z4025 u23 23),Z1063⟩,⟨(R (R Z1444 u91 91) u124 124),(R u60 Z2978 60),(R Z4159 u121 121),(R (R Z1444 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1533,Z3317,(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R u98 Z1948 98),Z3829,(R u65 Z449 65)⟩,⟨(R u80 Z811 80),Z2309,Z3949,(R u80 Z811 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2721 u55 55) u61 61),(R Z4066 u32 32),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z158,(R u98 (R u65 Z1694 65) 98),Z3488,Z158⟩,⟨(R u107 Z545 107),Z2030,Z3868,(R u107 Z545 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2358,(R Z3971 u15 15),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,Z2788,Z4093,Z1235⟩⟩,⟨⟨Z261,(R Z1795 u115 115),Z3675,Z261⟩,⟨(R (R Z639 u15 15) u29 29),Z2083,(R Z3903 u32 32),(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z997 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3997,(R u82 Z997 82)⟩,⟨(R u31 (R u27 Z1346 27) 31),(R (R Z2909 u119 119) u128 128),Z4129,(R u31 (R u27 Z1346 27) 31)⟩⟩,⟨⟨Z345,Z1886,Z3763,Z345⟩,⟨Z691,(R u123 (R u107 Z2216 107) 123),Z3928,Z691⟩,⟨(R u18 Z1077 18),(R u98 (R u82 Z2587 82) 98),(R Z4029 u23 23),(R u18 Z1077 18)⟩,⟨Z1481,(R (R u60 (R Z3093 u59 59) 60) u64 64),(R Z4166 u121 121),Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1541,Z3325,(R u65 Z32 65)⟩,⟨Z460,(R (R Z1983 u47 47) u55 55),Z3833,Z460⟩,⟨(R u80 Z817 80),(R (R Z2325 u111 111) u125 125),Z3956,(R u80 Z817 80)⟩,⟨Z1201,(R (R Z2747 u119 119) u125 125),(R Z4071 u32 32),Z1201⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1731 98),Z3496,(R u1 Z205 1)⟩,⟨(R Z586 u16 16),Z2042,Z3876,(R Z586 u16 16)⟩,⟨(R u82 Z906 82),Z2367,(R (R Z3975 u15 15) u115 115),(R u82 Z906 82)⟩,⟨Z1288,Z2804,Z4102,Z1288⟩⟩,⟨⟨Z304,(R u98 Z1828 98),Z3684,Z304⟩,⟨Z656,(R u34 Z2125 34),Z3908,Z656⟩,⟨(R u82 Z1008 82),(R u80 Z2479 80),Z4007,(R u82 Z1008 82)⟩,⟨(R u27 Z1402 27),(R (R Z2934 u59 59) u61 61),Z4136,(R u27 Z1402 27)⟩⟩,⟨⟨Z365,Z1900,Z3786,Z365⟩,⟨(R u80 Z701 80),(R u60 Z2242 60),Z3935,(R u80 Z701 80)⟩,⟨(R u18 Z1087 18),(R (R Z2620 u55 55) u59 59),(R (R Z4050 u29 29) u32 32),(R u18 Z1087 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3195,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1520,(R (R Z3200 u61 61) u64 64),(R u1 Z10 1)⟩,⟨(R u80 Z399 80),Z1929,Z3803,(R u80 Z399 80)⟩,⟨(R u80 Z804 80),(R Z2275 u124 124),Z3941,(R u80 Z804 80)⟩,⟨(R u82 Z1115 82),(R u60 Z2656 60),(R Z4058 u29 29),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u80 Z1649 80),Z3384,(R u65 Z126 65)⟩,⟨(R Z511 u66 66),(R (R Z2010 u111 111) u119 119),Z3859,(R Z511 u66 66)⟩,⟨(R u80 Z824 80),Z2333,(R Z3962 u15 15),(R u80 Z824 80)⟩,⟨Z1216,Z2755,(R (R Z4076 u32 32) u121 121),Z1216⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1739 98),Z3601,(R u65 Z231 65)⟩,⟨(R u80 Z603 80),Z2054,Z3895,(R u80 Z603 80)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2377,(R Z3981 u23 23),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1322 82),(R (R Z2881 u55 55) u64 64),Z4110,(R u82 Z1322 82)⟩⟩,⟨⟨Z334,Z1852,Z3739,Z334⟩,⟨Z663,(R u98 Z2154 98),(R Z3915 u121 121),Z663⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2538 u115 115) u121 121),(R Z4021 u23 23),(R (R Z1044 u23 23) u29 29)⟩,⟨(R Z1441 u91 91),(R u60 Z2968 60),Z4145,(R Z1441 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1529,(R (R Z3225 u125 125) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z443 65),(R u98 Z1938 98),Z3826,(R u65 Z443 65)⟩,⟨(R u80 Z808 80),(R (R Z2299 u47 47) u61 61),(R Z3946 u32 32),(R u80 Z808 80)⟩,⟨(R Z1176 u95 95),Z2692,(R (R Z4062 u29 29) u121 121),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1669 1) 34),Z3439,(R u65 Z130 65)⟩,⟨Z539,Z2020,Z3863,Z539⟩,⟨(R u18 (R u1 Z840 1) 18),Z2349,(R Z3967 u15 15),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1226,Z2768,Z4085,Z1226⟩⟩,⟨⟨(R u65 Z238 65),Z1765,Z3639,(R u65 Z238 65)⟩,⟨Z618,Z2064,Z3899,Z618⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z2456 u47 47) u64 64),(R Z3988 u32 32),(R (R Z967 u91 91) u115 115)⟩,⟨(R u82 Z1331 82),Z2901,Z4125,(R u82 Z1331 82)⟩⟩,⟨⟨Z342,Z1866,Z3760,Z342⟩,⟨Z671,(R u123 (R u107 Z2199 107) 123),(R Z3922 u23 23),Z671⟩,⟨Z1064,(R u98 (R u82 Z2577 82) 98),(R Z4026 u23 23),Z1064⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R Z3013 u121 121) u124 124),Z4161,(R (R Z1445 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1535,Z3318,(R u65 Z29 65)⟩,⟨(R u65 Z450 65),Z1958,Z3830,(R u65 Z450 65)⟩,⟨(R u80 Z812 80),Z2311,Z3951,(R u80 Z812 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R Z4067 u32 32),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z159,(R u98 (R u65 Z1695 65) 98),Z3489,Z159⟩,⟨(R u107 Z551 107),Z2031,Z3873,(R u107 Z551 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2361,(R Z3972 u15 15),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u27 Z1251 27),Z2793,Z4094,(R u27 Z1251 27)⟩⟩,⟨⟨Z262,(R u34 Z1815 34),Z3680,Z262⟩,⟨Z647,(R u107 Z2103 107),Z3904,Z647⟩,⟨(R u82 Z998 82),(R (R Z2461 u16 16) u64 64),Z3998,(R u82 Z998 82)⟩,⟨(R u31 (R u27 Z1352 27) 31),(R (R Z2910 u119 119) u128 128),(R Z4130 u121 121),(R u31 (R u27 Z1352 27) 31)⟩⟩,⟨⟨Z346,Z1892,Z3764,Z346⟩,⟨(R Z694 u16 16),(R (R u107 Z2218 107) u111 111),Z3930,(R Z694 u16 16)⟩,⟨(R u18 Z1081 18),Z2597,(R Z4030 u23 23),(R u18 Z1081 18)⟩,⟨Z1490,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1542,Z3328,(R (R u65 Z34 65) u66 66)⟩,⟨Z471,(R (R Z1984 u47 47) u55 55),Z3837,Z471⟩,⟨(R u80 Z819 80),(R (R Z2326 u111 111) u125 125),Z3957,(R u80 Z819 80)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z2748 u119 119) u125 125),(R Z4072 u32 32),(R (R Z1203 u23 23) u32 32)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1732 98),Z3517,(R u1 Z206 1)⟩,⟨(R Z587 u16 16),Z2043,Z3877,(R Z587 u16 16)⟩,⟨(R u82 Z907 82),Z2369,(R Z3976 u15 15),(R u82 Z907 82)⟩,⟨(R u18 Z1297 18),Z2805,Z4104,(R u18 Z1297 18)⟩⟩,⟨⟨Z307,(R u98 Z1836 98),Z3686,Z307⟩,⟨Z657,(R u34 Z2126 34),Z3909,Z657⟩,⟨(R u82 Z1009 82),(R (R Z2482 u111 111) u128 128),Z4008,(R u82 Z1009 82)⟩,⟨(R u60 (R u27 Z1404 27) 60),(R (R Z2935 u59 59) u61 61),Z4137,(R u60 (R u27 Z1404 27) 60)⟩⟩,⟨⟨(R Z377 u16 16),Z1901,Z3787,(R Z377 u16 16)⟩,⟨Z722,(R u60 Z2243 60),Z3936,Z722⟩,⟨(R u82 Z1103 82),Z2647,(R Z4052 u29 29),(R u82 Z1103 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3196,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1521 u29 29) u32 32),(R (R Z3201 u61 61) u64 64),(R u1 Z11 1)⟩,⟨Z406,(R u98 Z1932 98),Z3805,Z406⟩,⟨(R u80 Z805 80),Z2276,Z3942,(R u80 Z805 80)⟩,⟨(R u82 Z1120 82),(R u60 Z2664 60),(R (R Z4059 u29 29) u115 115),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1654 u95 95) u128 128),Z3397,(R u65 Z127 65)⟩,⟨Z512,Z2011,Z3860,Z512⟩,⟨(R u80 Z825 80),Z2339,(R (R Z3963 u15 15) u23 23),(R u80 Z825 80)⟩,⟨Z1217,Z2761,(R Z4078 u32 32),Z1217⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R Z1745 u66 66) 98),Z3613,(R u65 Z232 65)⟩,⟨(R u80 Z608 80),Z2056,Z3896,(R u80 Z608 80)⟩,⟨Z917,Z2380,(R Z3982 u23 23),Z917⟩,⟨(R u82 Z1323 82),(R (R Z2883 u55 55) u64 64),(R Z4111 u121 121),(R u82 Z1323 82)⟩⟩,⟨⟨Z336,Z1854,Z3756,Z336⟩,⟨Z664,(R u98 Z2157 98),Z3917,Z664⟩,⟨Z1051,(R u34 (R u18 Z2551 18) 34),(R Z4022 u23 23),Z1051⟩,⟨(R (R Z1442 u91 91) u124 124),(R u60 Z2969 60),(R Z4153 u115 115),(R (R Z1442 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1530,(R (R Z3226 u125 125) u128 128),(R u65 Z26 65)⟩,⟨(R u65 Z446 65),(R u98 Z1942 98),Z3827,(R u65 Z446 65)⟩,⟨(R u80 Z809 80),(R (R Z2300 u47 47) u61 61),Z3947,(R u80 Z809 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2697 u115 115) u124 124),(R Z4064 u29 29),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R u98 (R u65 Z1689 65) 98),Z3445,Z139⟩,⟨(R u107 Z542 107),Z2021,Z3864,(R u107 Z542 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2356,(R Z3968 u15 15),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1231,Z2781,Z4086,Z1231⟩⟩,⟨⟨(R u65 Z239 65),(R u107 Z1777 107),Z3641,(R u65 Z239 65)⟩,⟨Z625,Z2070,(R Z3900 u23 23),Z625⟩,⟨Z970,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3992,Z970⟩,⟨(R u82 Z1332 82),(R (R Z2906 u119 119) u128 128),(R Z4127 u115 115),(R u82 Z1332 82)⟩⟩,⟨⟨Z343,Z1867,Z3761,Z343⟩,⟨Z677,(R u123 (R u107 Z2204 107) 123),(R Z3924 u29 29),Z677⟩,⟨Z1072,(R u98 (R u82 Z2583 82) 98),(R Z4027 u23 23),Z1072⟩,⟨Z1478,(R (R Z3015 u121 121) u124 124),(R Z4162 u121 121),Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1536,Z3319,(R u65 Z30 65)⟩,⟨(R u65 Z452 65),(R (R Z1979 u47 47) u55 55),Z3831,(R u65 Z452 65)⟩,⟨(R u80 Z813 80),Z2320,Z3952,(R u80 Z813 80)⟩,⟨Z1182,(R (R Z2724 u55 55) u61 61),(R Z4069 u32 32),Z1182⟩⟩,⟨⟨(R Z193 u66 66),(R u34 (R Z1729 u2 2) 34),Z3491,(R Z193 u66 66)⟩,⟨(R u107 Z556 107),Z2039,Z3874,(R u107 Z556 107)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2363,(R Z3973 u15 15),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1267,Z2794,Z4095,Z1267⟩⟩,⟨⟨(R Z296 u66 66),Z1824,Z3682,(R Z296 u66 66)⟩,⟨Z650,(R Z2115 u121 121),Z3905,Z650⟩,⟨(R u82 Z1000 82),(R u80 Z2474 80),Z3999,(R u82 Z1000 82)⟩,⟨Z1394,Z2920,Z4132,Z1394⟩⟩,⟨⟨Z348,Z1893,Z3774,Z348⟩,⟨(R Z695 u16 16),Z2223,Z3931,(R Z695 u16 16)⟩,⟨(R u18 Z1082 18),(R (R Z2615 u55 55) u59 59),(R (R Z4031 u23 23) u121 121),(R u18 Z1082 18)⟩,⟨(R Z1494 u95 95),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1552,Z3333,Z88⟩,⟨Z472,(R (R Z2005 u111 111) u119 119),Z3839,Z472⟩,⟨(R u80 Z820 80),(R (R Z2328 u111 111) u125 125),(R Z3958 u121 121),(R u80 Z820 80)⟩,⟨Z1210,(R (R Z2750 u119 119) u125 125),(R (R Z4073 u32 32) u115 115),Z1210⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1735 98),Z3524,(R u1 Z207 1)⟩,⟨(R Z588 u16 16),Z2045,Z3878,(R Z588 u16 16)⟩,⟨(R u82 Z909 82),Z2371,(R Z3977 u15 15),(R u82 Z909 82)⟩,⟨(R u18 Z1306 18),Z2859,Z4105,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u98 Z1837 98),Z3733,(R (R Z321 u15 15) u23 23)⟩,⟨Z658,(R u98 Z2145 98),(R Z3912 u115 115),Z658⟩,⟨(R u82 Z1011 82),Z2488,Z4016,(R u82 Z1011 82)⟩,⟨(R u60 Z1414 60),(R (R Z2938 u59 59) u61 61),(R Z4138 u121 121),(R u60 Z1414 60)⟩⟩,⟨⟨(R Z378 u16 16),Z1903,Z3789,(R Z378 u16 16)⟩,⟨(R u80 Z751 80),(R u107 Z2250 107),(R Z3937 u121 121),(R u80 Z751 80)⟩,⟨(R u82 Z1107 82),(R u60 Z2652 60),(R Z4053 u29 29),(R u82 Z1107 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3197,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1527,Z3223,(R (R u1 Z18 1) u2 2)⟩,⟨(R u1 Z424 1),(R u98 Z1936 98),Z3806,(R u1 Z424 1)⟩,⟨(R u80 Z806 80),Z2294,(R Z3943 u23 23),(R u80 Z806 80)⟩,⟨Z1156,(R u60 Z2665 60),(R Z4060 u29 29),Z1156⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1663 1) 34),Z3399,(R u65 Z128 65)⟩,⟨(R u27 Z515 27),Z2018,Z3861,(R u27 Z515 27)⟩,⟨(R u80 Z829 80),Z2345,(R (R Z3965 u15 15) u29 29),(R u80 Z829 80)⟩,⟨Z1218,Z2762,Z4080,Z1218⟩⟩,⟨⟨(R u65 Z233 65),Z1746,Z3620,(R u65 Z233 65)⟩,⟨(R u80 Z610 80),Z2059,(R Z3897 u15 15),(R u80 Z610 80)⟩,⟨(R u27 Z926 27),Z2381,(R Z3986 u29 29),(R u27 Z926 27)⟩,⟨(R u82 Z1325 82),(R (R Z2884 u55 55) u64 64),Z4113,(R u82 Z1325 82)⟩⟩,⟨⟨Z340,Z1855,Z3758,Z340⟩,⟨Z666,(R u98 Z2160 98),Z3918,Z666⟩,⟨Z1058,(R u34 (R u18 Z2557 18) 34),(R Z4024 u23 23),Z1058⟩,⟨(R (R Z1443 u91 91) u124 124),(R u60 Z2977 60),Z4158,(R (R Z1443 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1532,(R (R Z3227 u125 125) u128 128),(R u65 Z27 65)⟩,⟨(R u65 Z447 65),(R u98 Z1943 98),Z3828,(R u65 Z447 65)⟩,⟨(R u80 Z810 80),(R (R Z2302 u47 47) u61 61),Z3948,(R u80 Z810 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2700,(R Z4065 u32 32),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z146,(R u98 (R u65 Z1692 65) 98),Z3458,Z146⟩,⟨Z543,Z2027,Z3866,Z543⟩,⟨(R u82 (R u65 Z862 65) 82),Z2357,(R Z3969 u15 15),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1234,Z2783,Z4090,Z1234⟩⟩,⟨⟨Z249,(R u107 Z1790 107),Z3652,Z249⟩,⟨Z627,Z2071,(R Z3902 u29 29),Z627⟩,⟨(R u18 Z983 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3994,(R u18 Z983 18)⟩,⟨(R u31 (R u27 Z1342 27) 31),(R (R Z2907 u119 119) u128 128),Z4128,(R u31 (R u27 Z1342 27) 31)⟩⟩,⟨⟨Z344,Z1880,Z3762,Z344⟩,⟨Z690,(R u123 (R u107 Z2206 107) 123),(R Z3925 u32 32),Z690⟩,⟨Z1074,(R u98 (R u82 Z2586 82) 98),(R (R Z4028 u23 23) u115 115),Z1074⟩,⟨Z1479,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4164,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1539,Z3321,(R u65 Z31 65)⟩,⟨Z455,(R (R Z1982 u47 47) u55 55),Z3832,Z455⟩,⟨(R u80 Z815 80),(R (R Z2323 u111 111) u125 125),(R Z3955 u115 115),(R u80 Z815 80)⟩,⟨Z1198,(R (R Z2726 u55 55) u61 61),(R Z4070 u32 32),Z1198⟩⟩,⟨⟨(R u1 Z201 1),(R u98 Z1730 98),Z3495,(R u1 Z201 1)⟩,⟨(R Z559 u91 91),Z2040,Z3875,(R Z559 u91 91)⟩,⟨(R u82 Z903 82),Z2365,(R Z3974 u15 15),(R u82 Z903 82)⟩,⟨(R (R Z1285 u91 91) u121 121),Z2802,Z4096,(R (R Z1285 u91 91) u121 121)⟩⟩,⟨⟨Z300,(R u98 Z1826 98),Z3683,Z300⟩,⟨Z654,Z2117,Z3906,Z654⟩,⟨(R u82 Z1007 82),(R u80 Z2476 80),Z4004,(R u82 Z1007 82)⟩,⟨(R u27 Z1397 27),(R (R Z2933 u59 59) u61 61),(R Z4135 u115 115),(R u27 Z1397 27)⟩⟩,⟨⟨Z353,Z1894,Z3784,Z353⟩,⟨(R Z697 u16 16),(R u60 Z2239 60),Z3933,(R Z697 u16 16)⟩,⟨(R u18 Z1083 18),(R (R Z2616 u55 55) u59 59),(R Z4033 u23 23),(R u18 Z1083 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3177,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u80 Z1644 80),Z3335,(R u1 Z101 1)⟩,⟨Z489,(R (R Z2008 u111 111) u119 119),Z3854,Z489⟩,⟨(R u80 Z822 80),Z2329,Z3960,(R u80 Z822 80)⟩,⟨Z1212,(R (R Z2752 u119 119) u125 125),(R Z4074 u32 32),Z1212⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1736 98),Z3525,(R u1 Z213 1)⟩,⟨(R Z590 u16 16),Z2047,Z3879,(R Z590 u16 16)⟩,⟨(R u82 Z910 82),Z2374,(R (R Z3978 u15 15) u121 121),(R u82 Z910 82)⟩,⟨(R u82 Z1316 82),Z2872,(R Z4108 u115 115),(R u82 Z1316 82)⟩⟩,⟨⟨Z329,(R u98 Z1839 98),Z3737,Z329⟩,⟨Z659,(R u98 Z2148 98),Z3913,Z659⟩,⟨(R u82 Z1012 82),Z2499,(R (R Z4018 u23 23) u29 29),(R u82 Z1012 82)⟩,⟨Z1432,Z2965,Z4140,Z1432⟩⟩,⟨⟨(R Z379 u16 16),Z1905,Z3791,(R Z379 u16 16)⟩,⟨(R u80 Z752 80),(R u107 Z2254 107),Z3939,(R u80 Z752 80)⟩,⟨(R u82 Z1109 82),Z2653,(R Z4055 u29 29),(R u82 Z1109 82)⟩,⟨Z1500,(R (R Z3198 u61 61) u64 64),Z1500,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
