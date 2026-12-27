import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126458199326806) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994520700901422022666) (lf 123709085556881) (lf 8121147495)) (node (lf 113809185431687) (lf 8929061901273685835922) (lf 1117015867253227720) (lf 1056865)) (node (lf 118209782145171) (lf 139100906021037) (lf 827491) (lf 136349106503696)) (node (lf 18143888220177) (lf 99740291179273090748661770) (lf 132507057627309) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 102157552558725185994768402) (lf 16712114361)) (node (lf 114910844690577) (lf 531455546046693414) (lf 53332555816989) (lf 3244331)) (node (lf 32437673631771) (lf 70372771168288) (lf 1044962122311188646) (lf 138548666662936)) (node (lf 123705863905425) (lf 14832771277) (lf 62129722499121) (lf 1425509))) (node (node (node (lf 10403029131) (lf 133056611369066) (lf 10403029131) (lf 10403029131)) (lf 11745452175) (lf 1810645) (lf 4722929499901061201980)) (node (lf 10403111059) (lf 8120639529) (lf 1135028616360984732) (lf 3277139)) (node (lf 86322065875085) (lf 56630687948871) (lf 132506789159081) (lf 136349911810076)) (node (lf 1482925) (lf 4058707078566841466894) (lf 4501537042520552914994) (lf 131953610063926))) (node (node (lf 112711552966797) (lf 797232803100295312) (lf 15101255893) (lf 1007735)) (node (lf 47830836387863) (lf 549472143847866394) (lf 576514084926259232) (lf 3187075)) (node (lf 423355409148067854) (lf 1035945575462789254) (lf 129758144315562) (lf 136350046027806)) (node (lf 3288670247) (lf 62127843434513) (lf 112434676543674628493180980) (lf 14362001475)))) (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 129204227498123) (lf 132505178546321) (lf 7986896983)) (node (lf 96217938911371) (lf 12416622771) (lf 51133398278219) (lf 3260675)) (node (lf 6715326495144419672198) (lf 851282596235411612) (lf 1892455) (lf 11678187544)) (node (lf 6509830173) (lf 129206375243915) (lf 1135039063399170220) (lf 16107462768))) (node (node (node (lf 7305658333200028598407) (lf 15435874405) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 133604958691475) (lf 8389615723)) (node (lf 7674638256168252850316) (lf 12416639155) (lf 68725987057693) (lf 3350935)) (node (lf 50029859659795) (lf 614467) (lf 66528037642343) (lf 11678220316)) (node (lf 352291) (lf 15906480269) (lf 132506789224625) (lf 16241770610))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 3288702993) (lf 14832803989) (lf 139104664395965)) (node (lf 14161240211) (lf 101717107875993) (lf 6510338079) (lf 3162467)) (node (lf 121508719730829) (lf 98531217821732469624815622) (lf 1925227) (lf 11678236702)) (node (lf 10847144904496058220550) (lf 114912858267791) (lf 134706483585203) (lf 12482797626))) (node (node (lf 17043571204107) (lf 63225878470707) (lf 16711950551) (lf 974943)) (node (lf 30238650327047) (lf 12685107371) (lf 123709890896033) (lf 86871082516496)) (node (lf 720663361889681550) (lf 14027399367) (lf 68727060930667) (lf 12214255651)) (node (lf 12416524455) (lf 62128917192721) (lf 136905641320629) (lf 13825163342)))) (node (node (node (node (lf 1006706695) (lf 15435874394) (lf 1006706695) (lf 1006706695)) (lf 6862972516324592599178) (lf 8855378520966094717072) (lf 7986667575)) (node (lf 113811198697607) (lf 12416622741) (lf 4501428942933745877066) (lf 3244303)) (node (lf 84122774184073) (lf 1532063) (lf 4353927054535982596134) (lf 117657945423896)) (node (lf 6509830161) (lf 128656686538890) (lf 7449960551) (lf 16912769148))) (node (node (node (lf 900803498022609030) (lf 16643981413) (lf 900803498022609030) (lf 900803498022609030)) (lf 97318524510375) (lf 1744981) (lf 8255332443)) (node (lf 1812111379) (lf 828762948696850582) (lf 123709890863261) (lf 3260741)) (node (lf 87421711769747) (lf 11953940565911115726914) (lf 136905372803303) (lf 117658213859356)) (node (lf 1400995) (lf 61028331806795) (lf 132506722107568) (lf 12214362166))) (node (node (node (lf 7453250302387237781643) (lf 138555109113976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11216124826914660876304) (lf 531476438915366982) (lf 139104597278908)) (node (lf 99516339658901) (lf 136901614182553) (lf 6376054863) (lf 3211625)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 4501501009324950503466) (lf 113260301500446)) (node (lf 127004935774343) (lf 114363102445710) (lf 134156727763122) (lf 123157785346106))) (node (node (lf 43432789794827) (lf 133603213615283) (lf 16711868569) (lf 8658067569)) (node (lf 100615582834835) (lf 4094124085) (lf 63229100089443) (lf 113259361976336)) (node (lf 2214846493) (lf 15638077641) (lf 139104396091627) (lf 13825761358)) (node (lf 11879653513) (lf 114912858316945) (lf 139104933028053) (lf 128656685744206)))) (node (node (node (node (lf 2617434119) (lf 16643981402) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 63228026200147) (lf 4722911483303528562744)) (node (lf 114908697059465) (lf 1499191) (lf 1810525) (lf 3260709)) (node (lf 10268876937) (lf 102266796621982) (lf 128108608413863) (lf 128653061865496)) (node (lf 123705863954577) (lf 14027432139) (lf 1974385) (lf 13825851470))) (node (node (node (lf 1812062219) (lf 133056342933606) (lf 1812062219) (lf 1812062219)) (lf 97318524477583) (lf 1745107) (lf 8255135803)) (node (lf 5570256915) (lf 3825655833) (lf 1135030266232471756) (lf 3211591)) (node (lf 837755303000948874) (lf 14228750536) (lf 136904835915945) (lf 126454307012636)) (node (lf 1417379) (lf 61028197556239) (lf 64329148424243) (lf 123157516910646))) (node (node (lf 112709673787531) (lf 132503030849705) (lf 14430134471) (lf 1056891)) (node (lf 17044108140563) (lf 1116994424628641944) (lf 576514084926357584) (lf 3277173)) (node (lf 52228882915351) (lf 127007486173319) (lf 130307900137643) (lf 126454441230366)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 68727597867123) (lf 131953878499386))) (node (node (lf 96216999387275) (lf 133603213598867) (lf 16711950537) (lf 8658034785)) (node (lf 118208171548823) (lf 68723570860061) (lf 133606435250403) (lf 126453501706256)) (node (lf 53328528793625) (lf 50033081294923) (lf 139104127639725) (lf 1335386)) (node (lf 8560118009301034123400) (lf 132506252353743) (lf 1117027414004367540) (lf 138552290541646))))) (node (node (node (node (node (lf 1138823) (lf 128657222615126) (lf 1138823) (lf 1138823)) (lf 10994736873683535806474) (lf 132505178579089) (lf 8121147479)) (node (lf 96217938927759) (lf 3825639475) (lf 1008923978503880856) (lf 3162371)) (node (lf 118208171532423) (lf 139100906021021) (lf 860261) (lf 138548129792016)) (node (lf 2214830105) (lf 99740291233316286277107722) (lf 1135039063399415980) (lf 15704342563))) (node (node (node (lf 11208417415) (lf 133055940280416) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 102158438002440724053245970) (lf 16712016057)) (node (lf 6493974569610265067656) (lf 531455546046693398) (lf 68725718605853) (lf 3326251)) (node (lf 50029859676187) (lf 70372771102752) (lf 127558852591782) (lf 86871887822876)) (node (lf 725166411895472272) (lf 15906513101) (lf 132507057856721) (lf 15436464230))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 11745419407) (lf 2007253) (lf 4722929499900524331068)) (node (lf 12013723795) (lf 8120639513) (lf 6510338139) (lf 3293523)) (node (lf 103914386186389) (lf 47834057990151) (lf 1080992019110232232) (lf 138548935098396)) (node (lf 98967590600866) (lf 4058707078016750108686) (lf 4501537041969656250418) (lf 133053121708086))) (node (node (lf 774704907479523466) (lf 1080961229026328744) (lf 16711868629) (lf 1007727)) (node (lf 47832447000599) (lf 549472143847800858) (lf 576514084792041504) (lf 3219847)) (node (lf 88521357582479) (lf 1646665) (lf 1062978719843958954) (lf 138549069316126)) (node (lf 3825606697) (lf 53331750395921) (lf 112434676557187076642734132) (lf 737347)))) (node (node (node (node (lf 1335435) (lf 138552827412566) (lf 1335435) (lf 1335435)) (lf 129205167055019) (lf 132506252353681) (lf 7986896951)) (node (lf 113810124955787) (lf 12685058227) (lf 51133398278171) (lf 3293443)) (node (lf 7896026205551422750854) (lf 1135011022429913260) (lf 61029808365607) (lf 100065759117336)) (node (lf 2214797329) (lf 129206509461643) (lf 7584211051) (lf 16643981347))) (node (node (node (lf 84122371432583) (lf 15704342629) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 133605092909203) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 12282388647) (lf 139103322218709) (lf 3178821)) (node (lf 32437673615371) (lf 680003) (lf 66527500754985) (lf 100066027552796)) (node (lf 417827) (lf 8707854109071898132620) (lf 132506990739664) (lf 16644423800))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 3288670225) (lf 16443416725) (lf 139104127525053)) (node (lf 14161436819) (lf 136901614297257) (lf 6376087639) (lf 3195235)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 61030211084363) (lf 100066161770526)) (node (lf 96218610196615) (lf 114363102478534) (lf 133605898215603) (lf 113262180548666))) (node (node (lf 43431850270731) (lf 63225878437907) (lf 15101255833) (lf 909407)) (node (lf 47830836371463) (lf 103916399648939) (lf 15101206689) (lf 11678122000)) (node (lf 1318945) (lf 1646791) (lf 68727060930637) (lf 12215148598)) (node (lf 11342766217) (lf 101553901283135817486237712) (lf 139104664576213) (lf 123159127523406)))) (node (node (node (node (lf 1543626759) (lf 15704342618) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 8855446076609772716176) (lf 2039929)) (node (lf 113811198828687) (lf 16443187381) (lf 4501428942933745877018) (lf 3178789)) (node (lf 10268893333) (lf 1499311) (lf 4353927053985891008550) (lf 10201284632)) (node (lf 88521357631633) (lf 1679437) (lf 7449960527) (lf 12215238710))) (node (node (node (lf 900812294115631238) (lf 16912449637) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702699) (lf 6241820755) (lf 8255332411)) (node (lf 1812127763) (lf 1515577) (lf 139103322218653) (lf 3293509)) (node (lf 87421711769739) (lf 1679561) (lf 132506789404873) (lf 10469720092)) (node (lf 1466531) (lf 44535523139599) (lf 1085497268139327664) (lf 113261912113206))) (node (node (lf 42333143965709) (lf 97318524526737) (lf 531476438915366934) (lf 139104060407996)) (node (lf 117108525703317) (lf 833265998702641304) (lf 6376054815) (lf 3178861)) (node (lf 8117414155484147122316) (lf 127007083520135) (lf 4501501008774590709802) (lf 117658348077086)) (node (lf 127005875364007) (lf 113813011087502) (lf 1099011914909499570) (lf 12483076154))) (node (node (lf 43432789794823) (lf 133602810945683) (lf 16711950549) (lf 8658067553)) (node (lf 118207768879251) (lf 4094124077) (lf 106993846205060452603936802) (lf 117657408552976)) (node (lf 53328528793629) (lf 1908937) (lf 132507057873101) (lf 14362001443)) (node (lf 15637815465) (lf 123709085573321) (lf 139104933028021) (lf 131955220676686)))) (node (node (node (node (lf 4764917767) (lf 16912449626) (lf 4764917767) (lf 4764917767)) (lf 3020251149) (lf 63228026216531) (lf 576527280676700216)) (node (lf 97317584773263) (lf 31339772796951) (lf 53332555817045) (lf 3309861)) (node (lf 12416393365) (lf 4094107697) (lf 127008828350631) (lf 131951596797976)) (node (lf 88521223381137) (lf 14832738507) (lf 62129856946225) (lf 14362722390))) (node (node (node (lf 2885804043) (lf 136354877866086) (lf 2885804043) (lf 2885804043)) (lf 11879702671) (lf 14832804051) (lf 2072701)) (node (lf 10403094675) (lf 8120639543) (lf 1008927826794610844) (lf 3293515)) (node (lf 837756402512576650) (lf 1630279) (lf 128108608430249) (lf 128653330300956)) (node (lf 1482915) (lf 61028197523471) (lf 63228563054643) (lf 12214640694))) (node (node (lf 95118293049483) (lf 132503030849681) (lf 14430134423) (lf 1056887)) (node (lf 47830433718291) (lf 1531963) (lf 436900847076114464) (lf 3309941)) (node (lf 423355959239458838) (lf 127008023044231) (lf 129758144512202) (lf 128653464518686)) (node (lf 8486285992611741450374) (lf 62127843434569) (lf 68727329415253) (lf 133053390143546))) (node (node (lf 113809185431691) (lf 6863008549520194945170) (lf 15101141145) (lf 1056889)) (node (lf 118207768879239) (lf 8389107757) (lf 128658297348258) (lf 128652524994576)) (node (lf 2214846481) (lf 58829979639883) (lf 130307900154029) (lf 15033172003)) (node (lf 1400875) (lf 123709085573265) (lf 1135041812513849524) (lf 14362034262))))) (node (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 132506252353737) (lf 8121147447)) (node (lf 113810124972175) (lf 7852171315) (lf 1117010369560772760) (lf 3187075)) (node (lf 118209782210711) (lf 139100905971869) (lf 893029) (lf 85772107743256)) (node (lf 53328528777241) (lf 129206509478091) (lf 1080994218401956012) (lf 15704809578))) (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 102158438020455122562727954) (lf 136905574121656)) (node (lf 7674566190327676371080) (lf 531455546046595094) (lf 68725987057749) (lf 3211569)) (node (lf 50031738724379) (lf 70372502667296) (lf 127008761233574) (lf 10469269532)) (node (lf 1008894837821472912) (lf 14027432077) (lf 132507057856689) (lf 15704899690))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 1745045) (lf 4612235521360850026556)) (node (lf 14161207443) (lf 101717107974297) (lf 6510338135) (lf 3342675)) (node (lf 103914386186381) (lf 56630151012359) (lf 1117020816129196200) (lf 10603487262)) (node (lf 1368103) (lf 114912858300615) (lf 134706483716307) (lf 136351656640566))) (node (node (lf 918828891648401546) (lf 1466419) (lf 14430150809) (lf 1007711)) (node (lf 30238650327059) (lf 549471593488007194) (lf 15101305041) (lf 83572547584016)) (node (lf 10805829775) (lf 5436416071) (lf 129207784521898) (lf 1425443)) (node (lf 7046897705) (lf 62128917192777) (lf 139104933028083) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 15033172058) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 8855446076609906966728) (lf 7986798679)) (node (lf 113811198697611) (lf 16443154611) (lf 51133398212635) (lf 3326211)) (node (lf 252219172996694036) (lf 1532087) (lf 61029808136231) (lf 102264782405656)) (node (lf 53328528744465) (lf 113263389532298) (lf 7584211047) (lf 16644333688))) (node (node (node (lf 92919001391241) (lf 16107044965) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 117661972979858) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 12282388631) (lf 123709890928797) (lf 3195205)) (node (lf 50029859659787) (lf 811075) (lf 66528037642313) (lf 102265050841116)) (node (lf 811043) (lf 1695823) (lf 132506990739632) (lf 16912859260))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 7583703081) (lf 1761367) (lf 139104597410012)) (node (lf 86321931657363) (lf 136901614297241) (lf 6376087631) (lf 3309923)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 59930564976683) (lf 102265185058846)) (node (lf 127005338443943) (lf 936862535504150670) (lf 134156727894226) (lf 117660227125306))) (node (node (lf 17043571204103) (lf 92487031301390908245950482) (lf 16711868617) (lf 576527830432464990)) (node (lf 47832447049751) (lf 12550824107) (lf 123709823778976) (lf 100065222246416)) (node (lf 18144022470681) (lf 15638012103) (lf 68727060930605) (lf 12482723875)) (node (lf 15637749927) (lf 123709085573325) (lf 139104664576181) (lf 13825253454)))) (node (node (node (node (lf 2617368583) (lf 16107044954) (lf 2617368583) (lf 2617368583)) (lf 8633913991695749628042) (lf 1728595) (lf 66528440393785)) (node (lf 6420178585566483398790) (lf 16443220149) (lf 4501428942933745811482) (lf 3195173)) (node (lf 10268893321) (lf 1499295) (lf 128108608643271) (lf 123155503644696)) (node (lf 123705863954589) (lf 5436448843) (lf 7449927759) (lf 12483674170))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 97318524510351) (lf 7852433491) (lf 8255266907)) (node (lf 3422740499) (lf 3825655861) (lf 139103053717661) (lf 3342661)) (node (lf 102814874558611) (lf 1745097) (lf 132506789404841) (lf 123155772080156)) (node (lf 1859747) (lf 61028331806735) (lf 1990771) (lf 117659958689846))) (node (node (lf 86321394720907) (lf 132503030849709) (lf 531476438915268630) (lf 1139544861982818492)) (node (lf 954862087250813074) (lf 1116994424628740264) (lf 6375989279) (lf 3211631)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 130307900334283) (lf 10603937822)) (node (lf 127005338427527) (lf 1712209) (lf 133605831098546) (lf 126456320278586))) (node (node (lf 9961593089371192508422) (lf 133603213631667) (lf 15101239449) (lf 1056893)) (node (lf 87421443301511) (lf 4094124061) (lf 106994141352965631956762658) (lf 9664413712)) (node (lf 18144022437905) (lf 1646729) (lf 132507057873069) (lf 14362632278)) (node (lf 15637881001) (lf 132505178595529) (lf 139104664330421) (lf 133054732320846)))) (node (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 50033618214931) (lf 576527280676601912)) (node (lf 114909770817679) (lf 31339772698647) (lf 53332555817037) (lf 3326245)) (node (lf 6789122479188201341064) (lf 32989107322912) (lf 127558852821190) (lf 133051108442136)) (node (lf 123705863938201) (lf 15906480331) (lf 62129856913457) (lf 1425498))) (node (node (node (lf 5033287691) (lf 138553901154406) (lf 5033287691) (lf 5033287691)) (lf 11745452199) (lf 16443416787) (lf 4722929499901061333084)) (node (lf 12013707411) (lf 66524279136281) (lf 1135030266232471708) (lf 3342667)) (node (lf 1286173) (lf 47834058006599) (lf 136905372803273) (lf 131951865233436)) (node (lf 1417385) (lf 4058707078566841499718) (lf 4501537042520553046098) (lf 126456051843126))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 14430036119) (lf 1056879)) (node (lf 17044108140551) (lf 33539064487963) (lf 576514084926357536) (lf 3342709)) (node (lf 423355959239458830) (lf 963883583378350214) (lf 129758144512170) (lf 131951999451166)) (node (lf 8486322021408760414342) (lf 62128917192783) (lf 68727597867093) (lf 136351925076026))) (node (node (lf 87420906365063) (lf 8929061901273753084066) (lf 16711950489) (lf 8657969249)) (node (lf 118209782161559) (lf 8389107741) (lf 133056343859362) (lf 131951059927056)) (node (lf 53328528793617) (lf 50033081278475) (lf 139104396091597) (lf 15033720928)) (node (lf 58827831877675) (lf 132505178595473) (lf 1135043461982617780) (lf 123159664394326))))) (node (node (node (node (node (lf 1335431) (lf 133055269191766) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 123709085524113) (lf 7986896999)) (node (lf 113811198713999) (lf 7852204085) (lf 1117015867118911640) (lf 3227907)) (node (lf 118209782145159) (lf 139100905906333) (lf 958565) (lf 86871619387416)) (node (lf 2214830097) (lf 113813212455051) (lf 1135037413930401964) (lf 16107044899))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 133605092925651) (lf 8389615731)) (node (lf 7674638247921714299016) (lf 531454995955236886) (lf 68725987057741) (lf 3309875)) (node (lf 32437673615379) (lf 581699) (lf 1908841) (lf 10940022812)) (node (lf 319523) (lf 15906611405) (lf 132507057660081) (lf 16107552880))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 16443482325) (lf 139104664527069)) (node (lf 12013756563) (lf 136901614297269) (lf 6510338127) (lf 3318163)) (node (lf 121508719763613) (lf 98531217785703672605851654) (lf 1117024664621220008) (lf 10940039198)) (node (lf 56628540153895) (lf 114912858300559) (lf 134706483716275) (lf 138550679928886))) (node (node (lf 1171471) (lf 32439284441139) (lf 15101255881) (lf 974959)) (node (lf 47830836371475) (lf 12685107379) (lf 15101304993) (lf 85771570872336)) (node (lf 10671546511) (lf 5436416009) (lf 1941613) (lf 1425571)) (node (lf 11879653543) (lf 53331750363153) (lf 136905641320661) (lf 117661569302606)))) (node (node (node (node (lf 89070240874630) (lf 827482) (lf 89070240874630) (lf 89070240874630)) (lf 129205167022219) (lf 8265082710607389065360) (lf 7986798647)) (node (lf 113810124955783) (lf 12685090997) (lf 50033349713947) (lf 3350935)) (node (lf 252219172996694024) (lf 1532079) (lf 4353927054535982596166) (lf 113259898847256)) (node (lf 6509830169) (lf 128656552321162) (lf 7584211023) (lf 16912449571))) (node (node (node (lf 110511187435657) (lf 16241279077) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 133055135768722) (lf 8255332459)) (node (lf 1204243) (lf 12282290327) (lf 139103322218701) (lf 3227973)) (node (lf 50031738740763) (lf 630857) (lf 108807456308923179341512744) (lf 113260167282716)) (node (lf 1368227) (lf 44535523139655) (lf 132506990543024) (lf 102266795671606))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 7583703057) (lf 65426781003799) (lf 139104597409980)) (node (lf 99516071190675) (lf 136901614280857) (lf 6376087583) (lf 3342691)) (node (lf 8117414157133615939732) (lf 113812943986823) (lf 4501501009324950700106) (lf 10603749406)) (node (lf 127005875314855) (lf 114363102478478) (lf 134156727894194) (lf 12482986042))) (node (node (lf 43432789811215) (lf 133602945179827) (lf 14430052505) (lf 8658067577)) (node (lf 87421443301523) (lf 1548349) (lf 1859683) (lf 102264245534736)) (node (lf 18144022470673) (lf 1712329) (lf 110016824881924623227781164) (lf 12483584058)) (node (lf 12416589993) (lf 132505178595533) (lf 134706483601589) (lf 126457662455886)))) (node (node (node (node (lf 4764852231) (lf 16241279066) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 50033618231379) (lf 576527280676700264)) (node (lf 114908697059469) (lf 16443154581) (lf 4501428942383386017818) (lf 3227941)) (node (lf 12416393367) (lf 1433759) (lf 128108608643239) (lf 126454038577176)) (node (lf 123705863954585) (lf 6241787981) (lf 13503521126143666995278) (lf 1425475))) (node (node (node (lf 2885787659) (lf 131956831289446) (lf 2885787659) (lf 2885787659)) (lf 11879702695) (lf 6241820693) (lf 8255266875)) (node (lf 5570224147) (lf 3825655849) (lf 139103053652125) (lf 3162439)) (node (lf 102814874558603) (lf 1745101) (lf 136904835915977) (lf 10469810204)) (node (lf 10773348927599370633250) (lf 43435743043599) (lf 64329148555347) (lf 12214550582))) (node (node (lf 95117487743115) (lf 97318524493969) (lf 4353854987594686316566) (lf 1139544861982818492)) (node (lf 1237015) (lf 1116994424628740248) (lf 1843297) (lf 3285391)) (node (lf 1302559) (lf 118211393151111) (lf 130307900334251) (lf 123155906297886)) (node (lf 127005875298439) (lf 53331750412365) (lf 2007157) (lf 128655343566906))) (node (node (lf 87420906365067) (lf 133602945163411) (lf 16711852185) (lf 8658034801)) (node (lf 100615985504407) (lf 8389107771) (lf 106994141370980030466244642) (lf 123154966773776)) (node (lf 2214846489) (lf 1663051) (lf 139104127639757) (lf 737315)) (node (lf 15637749897) (lf 114912858284177) (lf 1135043461982863540) (lf 136353267253326)))) (node (node (node (node (lf 11208351879) (lf 128657893703776) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 63228026183699) (lf 16712114409)) (node (lf 114910844559501) (lf 65424767508503) (lf 68725987057755) (lf 3162407)) (node (lf 1269787) (lf 70372771168304) (lf 127558852821158) (lf 136349643374616)) (node (lf 123705863938193) (lf 13758980237) (lf 62129856716849) (lf 15033811040))) (node (node (node (lf 2885902347) (lf 131957099724906) (lf 2885902347) (lf 2885902347)) (lf 96218744414351) (lf 14295916693) (lf 4722929499901061333052)) (node (lf 14161191059) (lf 8120639541) (lf 1135030266232406172) (lf 3244369)) (node (lf 3394471143134332141580) (lf 56630151028807) (lf 136905372803241) (lf 133051376877596)) (node (lf 1482921) (lf 4058707078566841499662) (lf 4501537042520553046066) (lf 128655075131446))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 118211594469526) (lf 1056863)) (node (lf 30238650343447) (lf 549472143847866410) (lf 4722803383716721328160) (lf 3252619)) (node (lf 423355959239426062) (lf 1035941177416278150) (lf 1062978719843958954) (lf 133051511095326)) (node (lf 8486322024707295297670) (lf 53331750412305) (lf 68727597867061) (lf 138550948364346))) (node (node (lf 96216999387271) (lf 8929061900174174208146) (lf 16711753881) (lf 1056881)) (node (lf 118208171532435) (lf 139100906021045) (lf 133056612294818) (lf 133050571571216)) (node (lf 6509830175) (lf 58829979607051) (lf 139104396091565) (lf 15435874339)) (node (lf 58827831861259) (lf 132506252353741) (lf 8121147507) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef2429c24f0dd5 0x21561ee858f098e 0x215e2c6858f0fdd 0x16343d180870df1) (w 0x69c0d6851090b3 0x21761b7833890b7 0x217e1e98369079d 0x1e9a430c6010a1d)) (q (w 0x56a431c7a30b1a 0xfc41e74865825e 0xc92434c08710cf 0xaec30c486b849e) (w 0x21be09787d090db 0xce2438c4f90a39 0x180430b487388de 0xb0c19248758a52))) (q (q (w 0x5fc26484e090ef 0x204409787d490f3 0x21f631c866c90f7 0x180443fc58d0cd9) (w 0x220e15d82a09103 0x1862442c1ed0a8d 0xe6442e48878c0a 0x1382444c3d110bb)) (q (w 0xfdc19c488b8322 0xcec228488d87e2 0x22461ea84e0911f 0x13140bf80ed10c9) (w 0x225617a873c9127 0x138244bc5270c2d 0x1f3a44cc3e9031a 0x200244dc6350c6e)))) (q (q (q (w 0x20da44ec6010c06 0x202244fc58b0b22 0x227644e883b0c1a 0x5fc450c12f02b9) (w 0x1eac301879a9147 0x180c30887c4914b 0x202430287b4914f 0x22241e948a7914e)) (q (w 0x180430287bc9113 0x1f14307883a9153 0x13243aa48a99152 0x133c3ab48ab8986) (w 0x1bda455c8ab101a 0x1be2456c17f02f6 0x3a457c6f306aa 0xc7a458c1b304f2))) (q (q (w 0xa4c2fe48b385ee 0x22de294861c916b 0x5e445cc0df02bd 0x22f6144827a9177) (w 0x22fe10f82210c9d 0x5fc460c2f70641 0x15c42d548c38ce6 0x231e21c885c918b)) (q (w 0x1eca464c5e50ba1 0x1d5a465c7930126 0x132c3aa48cd8d02 0x1f3c31587de919f) (w 0x234e34087d091a3 0x203246ac675104d 0x1de400748d78d02 0x1df63be800e8ef3))))) (q (q (q (q (w 0x1ad23b7c76f001d 0x236634e83310d1e 0x13b246dc3550795 0x11d419c84af07da) (w 0x12ac19c48dd88f6 0x119443948df895e 0x133426887fa90e7 0x238e1f6833891c3)) (q (w 0x23963a884d30fcd 0x239426a84d10ea5 0x239e13282e091cb 0x23a63fb86050f65) (w 0x23ae3a586110ea5 0x20223b5c76b001d 0x2092476c7b50576 0x1f1a477c7b90576))) (q (q (w 0x1902478c7b311ba 0x1dd40e148f38c4e 0x23d635583308eeb 0x1d823c8c7910385) (w 0x229a47bc7530c06 0x1d8247cc46b08fa 0x1d4247dc74b0c0a 0x1a7247ec75d0b1e)) (q (w 0x1e62347c1b70d1e 0x16aa044c08b0112 0x82c2b0469d8afa 0x1ee430288248417) (w 0x24062f285ce91ff 0x237a481c4f90ab9 0x19bc3b14905880a 0x242633d8760920f)))) (q (q (q (w 0x124a485c34b07a1 0x19ec404490d8836 0x20142988800921f 0x19cc33788249223) (w 0x24562be85ae9227 0x245e340867b1049 0x24660e685350a45 0x246e3d185310f4d)) (q (w 0x1e6a48ec15f0e91 0x25248fc74909a6 0x2561e883cb0092 0x13b41e5839b0671) (w 0x1f5c31c88129243 0xfb4490489b9136 0x233e46787529243 0x233c26984cf0ff5))) (q (q (w 0x1d742c5875a919f 0x24960e985229247 0x249e3ac85950ea1 0x24a63a885930eb5) (w 0x24ae17b82f50e85 0x1ce2496c6270cd9 0x1eb2497c7d505ea 0x2062498c72905fa)) (q (w 0x3a499c761099e 0x165440049358ece 0x1dc400749378fce 0x8142bd855e8ee3) (w 0xc1c0a9455f870a 0x16042d54939896e 0x76e0d781da9277 0x24f60f381ed0b61)))))) (q (q (q (q (q (w 0x16bc2d683710a89 0x16442c6883e927f 0x183430388069283 0x1d6409087389287) (w 0xdcc2d849458faa 0xe64209494786de 0x25261e883d306de 0x252e3d3858b0f49)) (q (w 0x1cd441384a31019 0x87c1158560929b 0x25462ec861a929f 0xc824a9c35907a1) (w 0x6fc16b495585fa 0x9a417042d785b2 0x255e1d1858685b3 0xb524acc5b10b5a))) (q (q (w 0x9824adc1bd0382 0x15a431e495d83de 0x40c07f800e92bf 0x258e1ea83d092c3) (w 0x190a4b2c65f116d 0x9a4153496785f2 0x25ae370868292d3 0x25b60db80010d26)) (q (w 0x16ba4b7c5d90ec1 0xaec4214971848e 0x25be4b7876292e7 0x23ca4bac3770a9d) (w 0x1a0c000497785f2 0xaf430d46838d0a 0x25e62b486428d0b 0xc824bdc5d70c7d)))) (q (q (q (w 0x91c191497d91da 0x2606177832092ff 0xc924c1c1c50549 0xaec38f4985848e) (w 0xaec3c949878572 0x262e1fa83389313 0x159227ec1b509f9 0x18fa4c6c04b009a)) (q (w 0xaec192498f8ace 0x264e2b8855c9323 0xa824cac2f50641 0xbbc32842a184d2) (w 0x26662b8864c932f 0xa8a4cdc4430bf1 0x267e15e899d81be 0x19324d0c2690545))) (q (q (w 0x153a4d1c653052a 0xfd41e849a58ace 0x26a629985aa934f 0xc8a271c3e909c5) (w 0x159c2d549ab85de 0x26be2238652935b 0x24d24d8c5d90ff1 0x18724d9c08f0126)) (q (w 0x197c43549b58a4e 0x26de42987a690d7 0xce24b2c66912c9 0xd341e849b986d6) (w 0xd2c23083389377 0x10e419c49bd88be 0x27061aa83d2937f 0xce24e1c045079d))))) (q (q (q (q (w 0x14a430c49c58696 0x27262208338938f 0xf3a4e5c3a106de 0xd2c1e549cd8126) (w 0x27462338338939f 0x15124e9c36b06bd 0x27562d585af03e6 0x27424ebc4430671)) (q (w 0x88c18449d188c2 0x276e1ab845e93b3 0xce24eec19509d9 0x17642de49df88f2) (w 0x278e2b3863c93c3 0xc224f2c43b0671 0x9a42e049e78516 0x27ae15982a293d3))) (q (q (w 0x153a4f6c28905a5 0xfcc47149ef89de 0x27ce1fc83ca93e3 0xcc4000896b0d55) (w 0x25ae14a85fc8d57 0x133440c49f58c92 0x101419c49f78fee 0x1edc26687b293f3)) (q (w 0x1c3c266871293f7 0xccc19b848493fb 0x1fa426587e693ff 0x23640db48e191c2) (w 0x28061b784ec91b3 0x1e6a501c4430c99 0x1e72502c79909a2 0x1c4a503c79b0996)))) (q (q (q (w 0x1c22504c7110996 0x190a505c7930572 0x131c3cf4a0d8946 0xdac1ae4a0f8f32) (w 0x12f419b84be9423 0x12fe1f484e0897b 0x22c0b4804d07a5 0x285622385cc9427)) (q (w 0xc8250bc2f50645 0x196426e4a198cb2 0x19443d64a1b8cca 0x287e174864e943b) (w 0xe7411585550b09 0x2886328864d0b9a 0x56a511c6050d09 0xb82512c4d301c2))) (q (q (w 0x17fc3364a2785ee 0x130c339866c9453 0xde41be86aa9457 0xdc41b4852286f3) (w 0x28be27c85cc945b 0x2552518c22b0c99 0x19ec19049558cea 0x28d61d385869467)) (q (w 0x153a51bc5d70c2d 0x28e6314858b0ad2 0x125251dc5310b61 0x105c3554a3d825e) (w 0x11d419c4a3f883a 0x149c2d84a4188f6 0xb0c192861d048e 0x277e23989de9487))))))) (q (q (q (q (q (q (w 0x12524fcc3ff13f1 0x291631a837b0246 0x16c42d582271469 0x291e1bd8552946b) (w 0x56a524c06f02b9 0x5bc3824a4b8242 0xd5422f4a4d8dca 0x18ac24f8494949f)) (q (w 0xf4400f809494a3 0x270e02689c2812b 0xe0434686a90d79 0x18043364a538002) (w 0x218c52bc7a314ab 0xe142bb855a94b3 0x297604283d094b7 0x297e3758191097d))) (q (q (w 0x125a530c62b0f39 0x18ac31e4a63825e 0x9942e84a65893e 0x29a6071845494cf) (w 0x175c5334a6b8e12 0x29b6091815a94cf 0x29be03783df077d 0x1bac538c06f02bd)) (q (w 0x1e9c2b887ac94e7 0x115253ac6770cde 0x11dc5354a7781da 0x29e6076815a94d7) (w 0x147a53dc62b0f59 0x138253ec1cf0a6a 0x127c26e4a7f87b2 0x218c2b887ad1503)))) (q (q (q (w 0x18e43d1860d0cda 0x2a161ef84e09507 0x1c22543c49909b9 0x54c3944a8982f2) (w 0x18f431f84a305de 0x2a3624f863c9517 0x1e8c547c5950cd9 0x1d2443287949523)) (q (w 0x2a5618187289527 0x2a5e24f84a10f5a 0x1eb250ec49f143a 0x29ec2eb85eb151a) (w 0x126450e4a7b8bd6 0xcc254cc4dd143b 0x165452a46b58d6a 0x2a76316866c9537))) (q (q (w 0x1d2426781791525 0x21d643a87a69527 0x124c24e8a53092d 0x1a3435486c50846) (w 0x2a4c06e80d90002 0x1d943cb84650e12 0x18e422684310a92 0x1e543a4812f0986)) (q (w 0x294e01a83ad062a 0x218c54fc52910c1 0xab44de4aa18f4e 0xab4529879e855b) (w 0x174413b8275001e 0xcdc2da87670886 0x26f655087a2855b 0xbdc529c18f0641))))) (q (q (q (q (w 0x1d2418887951543 0x26f42b887ad133a 0x1e8c307845f0676 0xf4a551c2bd04ca) (w 0x117400781090116 0x11943848aa30186 0x13bc2e887930ece 0x137a551c4430b9a)) (q (w 0x2a8c3d54aa587aa 0xab63ce82ad08c6 0xcdc15689d10f3d 0x2a4c0bc8a98855b) (w 0x2a8254cc0e30e92 0x168c3d686250566 0x2143ca84130ae2 0x11dc3848a990622))) (q (q (w 0x1e6c26b85e7066e 0xaa43124a998f26 0x3c03d84130b46 0x11cc3cf8a9904ee) (w 0xcdc3b385e70ba2 0x2a661b083cb07a6 0x1eb4550c49f09b1 0x27aa553c5eb1547)) (q (w 0x2643a4811d01da 0x18342098085013a 0x5f426e40998f46 0x27ae17b8794813b) (w 0xf5404c85711545 0x42a04cc26509ae 0x1d9c061800f0112 0x2a4c04c87089553)))) (q (q (q (w 0x1d9c00788b1017a 0x1382555c74901da 0x1ec3758aad82fa 0x2aae1ea87491556) (w 0x70c01882d703f1 0x15d42d185a70132 0x3c20980bd04e6 0x2aa4555808b010a)) (q (w 0xeb43b3879303be 0x2a0a018c4d70f36 0x1ec3a486eb02fa 0x9d400787950112) (w 0x1d9c2e8803104ee 0x2a9c3cd83ad066e 0xd841e583d307aa 0x18ac33640319532))) (q (q (w 0x17ac04cc7ad0113 0x3b44c482a283bf 0x1e520fcc7930e92 0x7e418882d790fa) (w 0xb5a0fcc2650f36 0x77c2e881f904ea 0x2a0e15e861c83f3 0x1e7c4f9886303f1)) (q (w 0x183454c87ab0062 0xab43cd8a0706c2 0x22da018c79d0f46 0x133433641f98c02) (w 0x15c43d6862b055b 0x1e4c15e81f90f4e 0x2a6630087090b2a 0x2a6413a81051525)))))) (q (q (q (q (q (w 0x1e7c2e887090f56 0x2744221846508c6 0x1e8c19b845f01ae 0x2a9e23b87089533) (w 0xd04535c60d14d5 0x2aa63d184cd0f26 0x21f204cc5710131 0x1e5426687a30b2a)) (q (w 0x2aa413a87a30c1a 0x2aae239879e9553 0x2aa62f38aa90ba1 0x2abe2ca85290a1d) (w 0x1eb431584cd151d 0xd0455787a70ae2 0x18ac54d4ab18c1a 0x2abc3d385710f5a))) (q (q (w 0x133453d85cd09de 0x29ee2b3860d0682 0x77a458c20f1161 0x1e6430684cd0b2a) (w 0x13bc04c89bc83bf 0x13342ca81df0b9a 0x1e8c3cc83410c1a 0x2a643cd8aa90f56)) (q (w 0x1e74018879906be 0x266277850e8063 0x77e13d80090421 0x1d221afc60d0cd9) (w 0x2a3c3cc4a998622 0x2aa6431866c9537 0x1732545c62b1515 0x2ad62aa8ab38886)))) (q (q (q (w 0x21d43d140318062 0x2ade09282e090eb 0x118c3d54ab985f2 0x1e8c0448abb8c02) (w 0xcdc4e8879f0986 0x2afe0c784dc957b 0x1e8c560c35f0f35 0x2af43ce862b140e)) (q (w 0x4bc5134abd8f3a 0xf3c01083ca9587 0x2b1e1ea84d8958b 0x2b263cd860d0111) (w 0x276c1ab801d07a5 0x1d2418889ea9597 0xfe4550879e959b 0x16543cc8ac507aa))) (q (q (w 0x1e8c55e866b10c6 0x117a55ec79d0062 0xaf419d8793020e 0x1c243d581f9155e) (w 0x2b2c23284630f32 0x29ac3d141079576 0x29ae54f87aa83f3 0x2041e9833b03f2)) (q (w 0x1e8c19b8ac50826 0x2abe2b888630f4e 0xd0455881f90f55 0x1e8c3c98aaf0f32) (w 0x1d240708a9283f3 0x2a4e23b83150e12 0x2041e9833b10c1 0x104e2948ac50826))))) (q (q (q (q (w 0x1eac2098a7b0f31 0x1e7c0fc82751526 0x1e6c2e88863066e 0x17ac2e684ef020e) (w 0x1e8c01885710f4e 0x194417382d683f3 0x174443181f911be 0x13bc083879b0c1a)) (q (w 0x15c43d385eb0b9a 0x41c50387a30062 0x17ac3d385cd09de 0x1e8c55e87ad0ae2) (w 0xc655a879d0062 0x2aca083c9311465 0xc601881f989f2 0x1e9c33e89df0f3d))) (q (q (w 0x1eb43398aaa8827 0x29d43d584130ae2 0x18f2018c3370062 0x19c433644138bae) (w 0x183c43187a714f7 0x1d22549c7a30f26 0xd82555c6eb010a 0x137a557c3cb158a)) (q (w 0x1d2437583e902fa 0x2b14007808b00f6 0x2ac62618767079e 0x1e641ee84c309b1) (w 0x19c454982771562 0x127c261862b0f4e 0x2ad6307866c9563 0x159c55884130ba1)))) (q (q (q (w 0x1e9c33883a3073a 0x1eb424f862b0ae6 0x104e01883390aee 0x2ac602388b10421) (w 0x29ae277846914d5 0x1e9c3b38ab10aca 0x175255dc8630f46 0x2abc19d8abb14d6)) (q (w 0x1e9c1e583cf158a 0x2b22535c8630f46 0x1e8c3d3867108d2 0x1eaa55dc4cd10c6) (w 0x19c455d8a5594aa 0x18ac43187a30f4e 0x29ac3cc84cd0f5a 0xe8c2bd84130f3e))) (q (q (w 0xce41ce85770ae6 0x38422a44138062 0x11f455dc70914d7 0x104e209879c957b) (w 0x77a564c3dd09b1 0x147c01381cf1162 0x70c2fe85390a3a 0x17342ea8565051a)) (q (w 0x15dc2bd841309f2 0x1d9c0188339073a 0x77e17b82de8063 0x1d24209c12f0925) (w 0x2b3e18683150f2a 0x5fc3a44ad18986 0x127c5688a9295a7 0x10542bb87ad0c56)))))))) (q (q (q (q (q (q (q (w 0xc44df84c30062 0xd042284a938f3e 0x2b562b989be95a3 0x2a4e3ce80311526) (w 0x2abc3cc8a0515a1 0x10544ef839d0746 0x2a4c234879b0c1a 0x277a549c7a30062)) (q (w 0x2a0c3c94ad78ae6 0x2b66267866c9507 0x1e6256dc4590795 0x29843ce8adb055a) (w 0xab63d188630c02 0x28141a0860108a1 0xab43cd8aaf0f32 0xe742bb83a30f5a))) (q (q (w 0x1eac53a8031082a 0x1242156c7a31526 0x214c1914a9386ee 0xc415689be95bb) (w 0x1e62156c03115aa 0x19845674adf9592 0xddc2b24acf8cd2 0xcdc2c484910442)) (q (w 0xce42bd81c295c3 0x1e4a571c43d0bd2 0x8442b24ae58c22 0x10b41ce857b0012) (w 0xaa42e74ae78672 0x14e40e7851e95d3 0x17a413785ce95d7 0x2bbe2bb89be95db)))) (q (q (q (w 0x17943d68a650f39 0x2b7a532c5670bae 0x10b41ce83a311b6 0x29942e780cb0672) (w 0x2b8401882ad09f2 0x1054261862b093e 0x1e9c15684f90062 0x2bbc3d6879d0c76)) (q (w 0x19c48e4a658062 0x1d240b583cf01da 0x14743c984ed06ba 0xe9c1d180050622) (w 0x2b9c29c8aeb073a 0x10f45718339085a 0x132c15684f90ece 0x2b8601884690f36))) (q (q (w 0x32c571c4390859 0x13e45708ae78b9e 0x29943cf8469055a 0xcc2532c79d0062) (w 0x9c1ae46af8d5e 0x2bc628e8ae18a3e 0x1492579c3590a49 0x2a2a442c51d110a)) (q (w 0x2fc3d685cf0bae 0xe9c1d480c90196 0x159c19c842d0aee 0x2a2e15684f90062) (w 0x221454584590061 0x10e453282ad09f2 0xc456a879d0062 0x1e9c56b879e855b))))) (q (q (q (q (w 0x2bbc3d686710ce6 0xc41568a750f56 0xab62618aa08063 0xab2532c18f09c1) (w 0x179432642ad87ba 0xf541d08aa314eb 0x15842618047079e 0x6f40ed4a8b870a)) (q (w 0x188418682b10422 0x2a8e13b81010ba2 0x130c56ac8630111 0x287c45f821095af) (w 0x183c56b87ad0bca 0x2a2c0078aa30f26 0x2b2c2b087a30ece 0x2a243a44a1f870a))) (q (q (w 0x3c4b080f31513 0xc450f49618ece 0x1e9c1568798943f 0x1ca40c284dc855b) (w 0x2a2e53a8499096e 0x11c438482ad0f5a 0xce401884c3143e 0x11a43cf42ad8f3a)) (q (w 0x4bc17242ad855a 0x126426c4a1f8f2a 0x2b2e06f815a9547 0x1eb43cf88df14e9) (w 0x1baa56bc6710cfa 0x183456a4aef8322 0x1e6c2628ad58f46 0xe145574af58f3a)))) (q (q (q (w 0x2be619c89f115ef 0x2be45028ad50f35 0x2b5c1568af50f3e 0x28163ce80310f4e) (w 0x2abc5038adf0f3d 0x12641cd83a1095e 0xce450287ad14ea 0xc43d38ad7055a)) (q (w 0x13b40cf86ea855b 0x1742502c3d507c2 0x121a56ac5e904de 0x295207ec45f01fa) (w 0x19dc2618a558c56 0x2b7e3ce879f0f56 0x1362359c6b30661 0x1e7257ac3dd0cee))) (q (q (w 0x2b7c3d14afb893e 0x2b7e15688630f4e 0x17f256cc62b15b1 0x2bf62e685d5051a) (w 0x2bf427789bd0f55 0x2b643a44aff8c76 0x2b663d586010cee 0x117c56c81051505)) (q (w 0x19dc4318aff0676 0x1e9c3d585290c02 0x11ac384879d0f46 0x2aba082c2ad15be) (w 0x2bd43cc8385158e 0x132c3d58677093e 0xd044304a838f36 0x2a0c3cf8af90f32)))))) (q (q (q (q (q (w 0x1eac29488630672 0x2bf427787a30f4e 0x4143cd82ad0c76 0x28dc2e641058f3a) (w 0x14a4300867709de 0x1582541c7a70f46 0x19b431c8795041e 0x3ec079800f0712)) (q (w 0x2a0c4de833b08be 0x1d9c3cf84c3090e 0x19dc43183390062 0x1e9c15687ab0c02) (w 0x60c1904ad98f46 0x28dc3264adf8586 0x19dc0188ad911be 0xab43d585290c02))) (q (q (w 0x4143d687a30f4e 0x2abc1f88a5e946f 0x26f252fc677070a 0x297c3cc83411506) (w 0x1e6c3d587a70f46 0x19dc30b49bd940e 0x175c52fc5290c02 0x26f43cf88df0c9a)) (q (w 0x4143d6879d146e 0x1eac19c87a30062 0x1742082c7a7055a 0x8740e18ab10bd2) (w 0x2b142d585af0a7e 0xe141f78561079e 0x26f655f8708855b 0x1e642668a3788e2)))) (q (q (q (w 0x19cc560849f0ce6 0x13343d185950c56 0xce408282ad0f32 0x842541c7670062) (w 0x15741768389043a 0xd0404c85d50ab6 0x149c234879b0c1a 0x1e7c1ff85ab0b5e)) (q (w 0xab43cc85951506 0xce43d180310ece 0x6445554099820a 0xfbc4ea42ad82fe) (w 0x26408283390062 0x18ac3cf84c31536 0x1e8c3d586010cde 0xffc4ea4a838132))) (q (q (w 0xc404c8a831537 0x70a04cc1050672 0xa2c4a785ab0a7e 0x1744327839b0742) (w 0xb5a541c5e514ea 0x194c2ca82e90cf2 0x1e642b0879f141e 0xfbc1cc89f90742)) (q (w 0x2a0c3d589d50c02 0xc43b380990f5a 0x26608283390f46 0x137a082c06f077d) (w 0x2a543ca4a0f893e 0x1362541c12f0246 0x2643ce4a958cf2 0x2a040c78aa68133))))) (q (q (q (q (w 0x18e455b4aa7940e 0xbbc17387290f2a 0x179c53a864f096a 0x19cc5534aab84ca) (w 0x1e7c0188aab0f5a 0x2aae07682a2954f 0xcdc23189df154d 0x2a9e04c85e70ba2)) (q (w 0x1e72558ca990f29 0x18e451e4aa7954e 0x18e40928494947b 0x2b0656389d4956f) (w 0x287a56cc4430131 0x287e13281fb05da 0xb7a52cc62b14b1 0xbb450f8795159a))) (q (q (w 0x287e315826503f6 0xc424f8ac114b1 0xfe44ea4a598f56 0x29643cf808910c6) (w 0x1eb43d186010f3a 0x2b6401884410c9a 0x296604c8aa70f56 0x1e743d1859514a9)) (q (w 0x19343d68a590f32 0x2a9c04c80310882 0x4945584a5595b2 0x11843cf4a598246) (w 0x29543ce8a070986 0x13c1c64a558132 0xf3a558c55d0ab6 0x12ac3264ac1855a)))) (q (q (q (w 0x1e7c57ac5eb15b3 0x2bfe33786790f5a 0x126424f864d0f59 0x2952581ca951603) (w 0x26455387ab15fe 0x110427640998062 0x2a9e0b9815a94ab 0x2bfe4ea83d51605)) (q (w 0x842581c8df0c99 0x2bc2582c2eb043e 0x262583c4690c3e 0x287c3d641f983f2) (w 0xe6c3ce8653143f 0x13c58281f90672 0x240c27c85d50ab6 0x2663b380310132))) (q (q (w 0x28ca0fcc5310b55 0x21d43d547678586 0x2c2e15c83249613 0x1eaa586c2e30f29) (w 0x13ea56bcad70cee 0x6cc13f44fb836a 0x7660d781d884ff 0x84227fc1b509fd)) (q (w 0x6c410942118362 0x7760d781dc8427 0x9f2140c1b30501 0x6cc13d427d8366) (w 0x8560d8821484f7 0x22f242cc85910ad 0x22c4d948bd8366 0x27d622389f49367))))))) (q (q (q (q (q (q (w 0x80a582c1b31609 0x140c29742038352 0x14be28385e08a07 0xd222f0c68110f1) (w 0xca41c14349864e 0xe0619483808707 0x9b22f1c5070bc5 0x14142b741ab8356)) (q (w 0x1096195842484db 0x108a210c32b0841 0x6a410044238656 0x69e0d381c88403) (w 0x13d20e4c327068d 0x6b42794347835a 0x13d60d684f689e7 0x24e227bc4c91175))) (q (q (w 0x19e4511450580c2 0x21e626788648adf 0x226245dc4c314a1 0x19f425f48998cfa) (w 0x228e26488a2897f 0x115249cc62b1455 0xca41bc4a23898a 0x28ae315849086f3)) (q (w 0x289a528c68109b9 0x131c2704b0f8c5a 0x292626a8a489623 0x28fa589c4c31501) (w 0x13240ad4a3f8656 0x2c5e33e84d8962b 0x29da58cc4c30925 0xccc4904a778c22)))) (q (q (q (w 0x2c76308866c9637 0x247255ec4d31579 0x19f4271491f923e 0x1a2e345800089c7) (w 0x2346c68d0001 0x1a2400046878d0e 0x1a2634981b68003 0x6da349c695036d)) (q (w 0x1a640db46958d2e 0x6de34d81b68d2f 0xcc234cc6ad0661 0x1b542cb43318d62) (w 0x1a6e37086c88b2f 0x1a7a356c6e10d6d 0x1b8c365469f8dc2 0x1a4e37186928d63))) (q (q (w 0x1a1a34cc6e30d31 0x1b7c34a46878dbe 0x1abe36f86ae8d2b 0x1a5a000c6d70001) (w 0x1b5c19846978dae 0x1ade36386ba8663 0x1a2a35dc6c70d85 0x1b1c359468b8d8e)) (q (w 0x1a8e35486a28d67 0x3a346c6a90d19 0x6ec00741af835e 0x6d60da800e8377) (w 0x3a0d8c1b1001d 0x6e400741b38366 0x1aa63a3800e8373 0x3a361c781001d))))) (q (q (q (q (w 0x1c9c00746c78f12 0x1b2e3c6800e8d93 0x70a007c785001d 0x2c0e14007800e) (w 0x3600681c28017 0x13ca0e1c32d068d 0xcb427a4347865a 0x70e28081c289e7)) (q (w 0x13ca1a3c501068d 0x19d445944f38a02 0x1b56302888289eb 0x28f236bc4d314f1) (w 0x5f452446df899e 0x1b8e3398b128dc3 0x29a2393c4d314ed 0x134454a47478c22))) (q (q (w 0x1e164df80988f03 0x2643c4c41508a1 0x1e641a087a30c1a 0x1e8c503879b15f2) (w 0x15723c6c785066e 0x17242e58b03143e 0x1e4a2e5c0990062 0x71415982bd0562)) (q (w 0x144630085110c3a 0x14442948a9b0f4d 0x11ac22d87ab0e12 0x173c27787a308d2) (w 0x172c04c87850062 0x11a44ea8b088a23 0x175c2e2855b0732 0x172e04c87850062)))) (q (q (q (w 0x2b141e780471269 0xffc3cc83850ac2 0x220e3d188630b2a 0x10ac44185cb0a21) (w 0x144601887850132 0x1eb22e5c33b0795 0x11a44ea48838cea 0x2b5c3d383ff1167)) (q (w 0x1e14018878d0a22 0x75c13d45118f3a 0x84429281c10f1b 0x6cc176842d06b6) (w 0x229444b4a1f8196 0x221a53bc7ab15e2 0x149c0eb87931312 0x11640d8851d0a4a))) (q (q (w 0x2c1c3d58a770856 0x13c50f85cf0bae 0x240c4df8385066e 0xc427c855b0132) (w 0xd6c21641d78a22 0x1eaa443c0cb0366 0x173c5838a778cf6 0xcdc1c281d7143e)) (q (w 0x240c0278099137e 0x144401884f90ab6 0x14462c8866c83af 0x287e0eb87a50c6a) (w 0x89c0de85450b61 0x29e64ea85458b0e 0x75c54ac4fb0b99 0x10e419c84431537)))))) (q (q (q (q (q (w 0x1c0d94b078672 0x4bc5124b098016 0x6543848749163f 0x287a590c16b033a) (w 0x24843cc4a1f8c02 0x287c3ce8337099a 0x32c216879d08b2 0x265c3d64921866e)) (q (w 0x18d433649978642 0x1d244d983d0943f 0x133426787991647 0x248422c84eb143e) (w 0x13ec2e780cb085a 0xcdc0eb87a50b22 0x1e8c300879d160e 0x49439449219536))) (q (q (w 0x248649087aa964b 0x2c9e21680cb0b9d 0x248454d8b2988d2 0x75c583833709f6) (w 0x2a6e1d385ae9243 0x1e9c595c57d1605 0x2cb633786770f5a 0x17345968b290f55)) (q (w 0x2c1c19b84fb1242 0xffc43a492183ae 0x2cb62be89d49653 0x13ec57e8b2910ea) (w 0x175c0eb8b07066e 0xd7a597c9210f56 0x1644234879b140e 0x1e943ce86350f46)))) (q (q (q (w 0xc8a1afcb2f03ae 0xc543a44b2f85ee 0x10ac22c8b229663 0x133450384cf0f32) (w 0x1eac3008b29143e 0x1e7458387a30b22 0xd7c2eb81d70f4a 0xc543c94b079242)) (q (w 0x114c07080e30e92 0x281c384860d1647 0x2c1c234847d0f36 0xd7e3d1835f082a) (w 0x1912583c12f05c1 0x18d417184950a9a 0x29dc2f288828a9b 0x2ca624c84908c8b))) (q (q (w 0xd7e490864506bd 0x1e9a322ca5f0f4d 0x24861d183ff15ae 0x285256bc1230dad) (w 0x10f42ea4a158876 0xdec51c443d8b9e 0x2cd62c98a1e9667 0x19b259bc94b0cd9)) (q (w 0x5743a44b398b26 0x2cf6024838e9677 0x145459fc3d10796 0x2d0e30287929683) (w 0x277c5a2c8a50cd9 0x1e7431a859308c2 0x2d1e0eb83390f4a 0x16ac2d882270b0d))))) (q (q (q (q (w 0x252c1fc8b411693 0xc825a5c63b0112 0x13b40b58b4d8586 0xbbc115858507f2) (w 0x2d2c3d68ad90ca2 0x277c38487ab114a 0xce4220846108ea 0xd7c5a3879903ae)) (q (w 0x2acc19c84430f3a 0x287c3d24ab38672 0x8ac2c24a1f9296 0x2b645a5c651168f) (w 0xce421c8ab295b3 0x2d3e2308a069567 0x2832559c3391566 0x128c5224b5185f2))) (q (q (w 0x13bc4424a458e52 0xef45a9c54f0676 0x296424a4b5587aa 0x21de429887696af) (w 0x6740cf8b598e12 0x28325aec16b16b7 0x2d6c31d87291262 0x10b2506c16b0f56)) (q (w 0xf840824b5b818a 0x10040cf84ec820b 0xbf43214b5f8962 0xc44522874896c3) (w 0x18d409e8b510f2a 0x11f4505831e827b 0x65442984ed16aa 0x1bc3a48acd062a)))) (q (q (q (w 0x28145af86eb077e 0xdec09e87290962 0x252c31a8ab306be 0x75c3d287a70ad2) (w 0xc344b38794827b 0x2b924b3c7270f26 0x259c3a4866d062a 0xc344f549678946)) (q (w 0x1e4c502c32313d7 0x65412787490e4e 0x2d7c27686eb02d6 0xcec4b387290962) (w 0xfb446d83cb0f36 0x29162518b5692cf 0x1e52505ca0b0649 0x1e6c505830d1642))) (q (q (w 0x6744298a0d08d2 0x5ac522872916be 0x259c1bb839b09da 0xd7c09e879907da) (w 0x15a44a586351566 0x4f60eb87a50f4e 0x1e624b3c4a316c1 0x28361bb837b11b6)) (q (w 0x1e52566c8c10f29 0xa140d54ae590f2 0xbdc17086a70a9a 0x123c24487950d16) (w 0x114418680e701d6 0x1e5c393879308aa 0xdfc31a85b50eca 0x13b4258872881d7))))))))) (q (q (q (q (q (q (q (q (w 0x6ae1ff816b02e2 0x1e641e5833b01d5 0x1d243cd837706f6 0xdfe4c285ae81d7) (w 0x2914276819d0e51 0x28144c4448f874e 0x123c2d7837f048e 0x18d43a481ab01d6)) (q (w 0x26d451a40eb87fe 0xc540cb898909da 0x1eac452848501d6 0x18ec19b81d70f4a) (w 0x2b92075cab307fe 0x1c240708a0b061a 0x1d2418a8a0a8357 0x91c276816b0356))) (q (q (w 0x14c423e85b1146a 0x18ec0eb879b01d6 0x3ae55983ff06be 0x1ca43cc8b5f14e5) (w 0xdfc1ce8a4511b6 0xffc506863501be 0x2b320d5c1770586 0x5dc0d58793061a)) (q (w 0x5ac1bf41ab8586 0x236c1aa839d1636 0x181433685930f32 0x6ac3a483150f26) (w 0x11ac3d587090586 0x1e9431a80eb08d2 0x4f41ff835f03ae 0x24d2075cab3066e)))) (q (q (q (w 0x4f6005800d000e 0x9940d5c4150ba1 0x15362b389ee891f 0x5a2353c2c30c35) (w 0x125c229811f01ae 0x1ac19e8749147e 0xef4033806f002e 0x252c3cc837b077e)) (q (w 0xffc1f684eb0dd6 0x1d943d083d50802 0x1ae3d286350726 0x17b4111830d0611) (w 0x2c0c32985af1312 0x67459b857d06fe 0x121403584ed02d6 0x18d419b87ab114a))) (q (q (w 0x2acc25781d70f4a 0x1ae07587ad0f36 0x5ac0708a8302b5 0x1d240cc8adc936b) (w 0x11f40b58709136a 0xe8c17787a709da 0x179453a86510afa 0x1eb4257879b00d6)) (q (w 0x19b2035cab301d6 0x62c19149b58c0a 0xbbc235870910a6 0xffc37586530f4e) (w 0x1ac25784010746 0x281655980eb0f5a 0x1e52505c9810ca5 0x26d43c9830d132a))))) (q (q (q (q (w 0x5ac31a8b5d0e52 0x1eac3d282c309da 0x12bc502846b0e12 0x1ac07587ad1566) (w 0x75e0eb894b0f4e 0xb0c0eb857d1415 0x13b4235816b0e12 0x1eb425787ab140a)) (q (w 0x11a40358ab301d6 0x5dc512406b80d6 0xce0f5803281d7 0x28d20ebc2f71699) (w 0x25fc2d841eb8a62 0x3b40af497f8a62 0x281631b866c936b 0x194c29a822304c1))) (q (q (w 0x282e2be85ab0b5e 0x1e7251ac2ef1465 0x10ac22f406b80d6 0xd541e889b301fe) (w 0x133c3cc874907da 0x1ac3ce8a07099a 0x29da035c35f1566 0x3fe035833908e6)) (q (w 0x220a522c67f00d5 0x1e9c29885ab0afa 0xd7c33d87ab148a 0x1ae03580ff1242) (w 0x17fc07fc6310cd9 0x248620f837886bf 0x19b2486c6311219 0x29644864a458b1e)))) (q (q (q (w 0x29ce1bd8a2a94b3 0xf42559c1250925 0x2b36024800306c2 0x2b965578add871e) (w 0x1c243a480e108a5 0x53a590c19d032a 0x48c32887290896 0x11425a6c11f1506)) (q (w 0x2d5624b815d076e 0x128c5aec2fd0c81 0x19425b1c5d90c62 0x8842c44b658606) (w 0x1eaa5b4c56516cf 0x176443a4b6b9452 0xb0c2ff895096db 0xfec429831e92a3))) (q (q (w 0xbbc1af858f0f32 0xb0c4a887ad0ca2 0x110c3d389c909da 0x1ea419c84750e12) (w 0x1942429c7ab00d6 0x2d8c3d682c31302 0x106c590872902d6 0xb0c45b49818bfe)) (q (w 0x260442948b78f46 0x11d4221879b0e12 0x1eac4e4833908c2 0x16f2429c06b0f52) (w 0x2d8e27789818bae 0x1e4a5b7cad10f45 0x17643428a3313d6 0x265e4cb82c30bfe)))))) (q (q (q (q (q (w 0x13b420586eb0316 0x11d422187090586 0x1ea43d589c90672 0x2ac2429c85300d6) (w 0x106c56849eb8ae2 0x1c24161899695a3 0x214c0b584750886 0x1ea43d589c90672)) (q (w 0x176452f485380d6 0x2dc6278854e932f 0x29125b9c6271451 0x2dde3d58b758bfe) (w 0xc343c94b798f4e 0x19b25bec79516f7 0x214c3ce4b7f8c66 0x2ce2429c339169e))) (q (q (w 0x128c4bb4b4f8bfe 0x15b42b588d892ef 0x236617b8a328ad7 0xbf43b34b818586) (w 0x2e0e52287a68ecf 0x16f25c2cb350f49 0x3840af4b878836 0x2d2e5a5864c9713)) (q (w 0x11cc19c4b8b8be2 0x2ce43d2485390a6 0x48c25184929673 0x2e3e14a8652971b) (w 0x17e25aac12316a9 0x2ec06a4b91852a 0x16aa5c9c15502a2 0x163c3d38897912e)))) (q (q (q (w 0x17fc1d383a106be 0x2dd43d3435f8bb2 0xd7c31884ed07fe 0x1ac3d488530f32) (w 0x17fc2b9889686bf 0xd7c3d548978bb2 0x19345c8865286bf 0x12bc1d184ec96eb)) (q (w 0x1ac19b8b7510a6 0xd7c3d68853095e 0xc45a3435f8f3a 0x17ac24c8b010ca2) (w 0x1ae41a44b478672 0xefc29680170d32 0xf742c7861710aa 0xc542f087488a5b))) (q (q (w 0x2e561cd855a9723 0x91c2018aef0645 0x2bfa5cbc5ad0b56 0xc43d584f90b8a) (w 0x15342e64aff8132 0xce42f584271602 0x4f429a8b969733 0x194c2f682ef060e)) (q (w 0x1ca424c857d1602 0x2e665cc8b978942 0x1ca45cdc18914a1 0x2e762be864d096e) (w 0x14d45cfc2230279 0x13641ea85ab0b5e 0x6241ef84da9743 0x14d409e825d0dd6))))) (q (q (q (q (w 0x12dc2d585af0e52 0x17b45d086530742 0xe844cc4ba1973a 0x2e8e27c85c513aa) (w 0x194a5d2ca930ab5 0x1e9a54bc499152e 0x17b409e4ba79592 0x27542d589990a6a)) (q (w 0x15741cc839b040e 0x2ea60188ab10ab6 0x125c01f80b30d19 0x103a059c37b0aa2) (w 0x14d42d685ab04be 0x12441d784d89757 0x5c1a44bad88a2 0x149c0e2851e8693))) (q (q (w 0x1e54134861d0daa 0xc5418887931312 0x1aaa5d7c5ff0e92 0xf0c1ec803b00e6) (w 0x149c28e833b077a 0x125c20f85b70c2e 0x13c43d18baf169a 0x15f42a785510672)) (q (w 0x1d943cb87a10ace 0x13fc1bd86310bfe 0x4f22dbc5b50a92 0x17d419b83071756) (w 0x7960f28502969b 0xc543ca82690f25 0x1e941bd8b708a07 0x2eb25b8c5670ae2)))) (q (q (q (w 0x12dc19c4bab8836 0x2ec63298baf896a 0x1ca25b8c63116e1 0x2a0e0918a831762) (w 0x12425d9c4ef0b85 0x10545d24bb5882a 0x17325d2c09909f2 0x88c3294bb793de)) (q (w 0xe641cd82110b5e 0x2ea42ae855b0712 0x1e9427c80311562 0x163c2c987a30f4e) (w 0x1e7a5dcc7990b2a 0x2de43cc4bbb974e 0x2d4c42a4b798c62 0xdec5c186010f46))) (q (q (w 0x159c01887a50c6a 0x1ea43d3858f0f56 0xb8c0fd890296a7 0x14b41bd848d0f4a) (w 0x126c24e87970f42 0x2c42246c5090c72 0x1e4c18a874902fe 0xbbc43a848d0c0a)) (q (w 0x2c0432987950bae 0x12042268b53152e 0x2de43d48b47066e 0x1e9c1ee8bbb0932) (w 0x1eb43cc87ab0f3e 0x1eb42b88b38891b 0x14b631887ab0bfe 0x175c39483050c9d))))))) (q (q (q (q (q (q (w 0x149c09e86170312 0x16bc2d5825f04ba 0x13641ea83df0dd6 0x2d1e2ff87ad09ba) (w 0x2d1a501c4411405 0x14b63d5879f0a5a 0xdec2f58439176d 0x15f43d283390c6a)) (q (w 0x27525a9c5670062 0xf5459c8b79974a 0x10545674bb789b2 0x2eee12e813c959f) (w 0x2edc3008ba10f45 0x2d4c50183390f56 0x2ea45d180989743 0x18e431a87950f4a))) (q (q (w 0x2d4c50183391742 0x1e7c29687a91772 0x1e7424687ad0f32 0x1e942c985b68a5b) (w 0x280c5ba45b78ae2 0x1eac2da85b71743 0x1e745a987988b6f 0x2d4e3d687a91772)) (q (w 0xce431c8b9714ad 0x2d4c54b8a030f2a 0x126c2db87a91772 0x12342968499093a) (w 0x1e743cc87ab0f3e 0x14cc28e448d8f5a 0x2d3c3d5452d86a2 0x1eb42b88b468b6f)))) (q (q (q (w 0x18f429389ac94af 0x17fc52b85d90c2e 0x17fc59c84d907aa 0x26b65bb87a70f56) (w 0x124a52bc4ef0b7d 0x290c3844b47882a 0xf541ef86eb0336 0x2d3e246816b09c2)) (q (w 0x2dc427f87a30a5a 0x16d426b83ad0ae2 0x2d4e3d587ad0bfe 0x12345b8c33516e9) (w 0x1eb426b816b176f 0x1bac0cd8bb6977b 0xeb45de84e107be 0x290a5dbc7ad09ae))) (q (q (w 0x1c240c784e107aa 0x17fc2da8b53176e 0x2cc3d24a438f56 0x1d943cb85670ae2) (w 0x2cc5b88b4e8167 0x11441a1833d0d6a 0x290c3cd841b08a6 0x135c1d687970f42)) (q (w 0x12643d585ff0b6a 0x1284394849b093a 0x1e9c4d6849f0f5a 0xcd45a640b396ee) (w 0x15c45ba864d0ca6 0x16542c987a30f4a 0x12843d687290166 0x1e9c4d68499093e))))) (q (q (q (q (w 0x135c1d685b516ee 0x26b61a8851c8167 0x14b2521c3331561 0x2e42114b4d89f2) (w 0xdb41b485aa969f 0x16bc1b885ac96a7 0x2dde5a6803096e3 0x70c21186bb0d99)) (q (w 0x22ec5a784908d77 0xefc1a483bc969f 0x14ac17d81b68693 0x2d3c27983af10c2) (w 0xcc435986c10d9a 0x13642ef85dd07ae 0xd8c2ca863d0c86 0x2ddc01887ad0f46))) (q (q (w 0x1e5c3d085490ae2 0x159c22687a90eca 0xf545bc43af9672 0x1ea43d583af09b2) (w 0x14ae56487a70166 0xf54430c3730b55 0x1e9c1d7852b09b2 0x2ce43d580b31592)) (q (w 0x14ae27c8afc875f 0x1a0c24a80390785 0x1154289801906f2 0x1acc47a86cd09e6) (w 0x105c20e84d907ae 0xde62ca8341175a 0xd8c29584f38f46 0x15242b88031066a)))) (q (q (q (w 0x1ea43b287970f42 0x105456487a70166 0x144e1d7879b175a 0xd0c22a80130785) (w 0xf641eb8a3f169f 0x12542a884d9007e 0x144c3d2859306f6 0x2eb43b287a10ace)) (q (w 0x1e8a289c3af0f36 0xd8c558837909f2 0x1e842a480990666 0x1ea41d687650f2e) (w 0x70a1bccbad082a 0xfc1e185530682 0x1b345a786830072 0xf641eb86b311ea))) (q (q (w 0x164c1bd849509b2 0x105c28983790f4a 0xebc3cd8bad083a 0x2cc3b287970f42) (w 0xebe0bf8b3086f3 0x105e302879309ba 0x1e921bcc7ab06f2 0x13e42ad451390e2)) (q (w 0x1874143852e9663 0x14be21385cc850f 0x153c277852d1731 0x159c5bb87a506f6) (w 0x148a5bbc49f0f5a 0x2e661a88b79839e 0x164c5dc8b4d0f49 0x2cc3d483ad0cda)))))) (q (q (q (q (q (w 0xde424f87ad1706 0x14be2f5852e969b 0x2a42143c2870c2d 0x122442a4b4d969a) (w 0x2cd4289485588a2 0x149c1a087a90f46 0xcf419886d9050e 0x1e5c3d088550676)) (q (w 0xcc624d849f093a 0x164c3d284f913d5 0xeb43d18b970cda 0x1e6c19887a70f52) (w 0x1eb43d580b3169a 0x1e9219ec379093e 0x144e2b385710aa2 0x194c54b82ef1619))) (q (q (w 0xf6451f803b0a26 0x122c5a783bd0786 0x16541a084510912 0x1e6c19887a7067a) (w 0x1eac3b287a1169a 0x127c3d6849d0932 0x2dda198c0b306f2 0x18043d183790cce)) (q (w 0x1ea43d58331114a 0x14d45cc433d8166 0xc142f5813d0672 0xcf43298b01060e) (w 0x12843948499172e 0x1ea41bc849f0f5a 0x18043d188a50166 0x1eac19886050f26)))) (q (q (q (w 0x1ae41ee8348867b 0xd263cb87a10d32 0xf0e13785ed0b9d 0x21c42bc853b027a) (w 0xd241bd87a509f2 0x1e8c3d4836306a2 0x13840b5848c8693 0x135c1d683490913)) (q (w 0x1eb424d849d0166 0x18043338379093e 0x18143c98603114a 0x1e9c1ee87ab0662) (w 0x14ec29140b3867a 0xc1c182813d039e 0xd2632987a306a2 0xd2424f84d70911))) (q (q (w 0xcf43d383dd0166 0x180430288a50f26 0x12843d687290662 0xeb41bc8499093e) (w 0x4c34640b38f56 0x1b141e083bd007a 0x114422a80b7084a 0x185c0f2861a8663)) (q (w 0x117a0f2c6990da2 0xf41c1433d81f6 0x2a221a4c3c1077a 0x40e4b0810301f6) (w 0x2eea059c0b30f39 0xbdc32043798a6a 0xc821c1c30d0f2a 0xcd404c43bd82fe))))) (q (q (q (q (w 0xdcc43844258a56 0x257a244c09906a2 0x178454c448d8bb2 0xccc2c445138f2a) (w 0x2cc42b280310442 0xdb428f469989f2 0xf7458b46b98a4a 0x1b461ee84e08d8b)) (q (w 0x15045cf46d98f4e 0x23143298b710bda 0xf743d385711332 0x15c454b878107aa) (w 0x2bfc5d4495f8f3a 0x1e6c3d583ad12be 0x18c43d486390f2a 0x18d43d2862b0f5a))) (q (q (w 0x11424afc0b30f3a 0x18e428949618cc2 0x1e744af87a707ba 0x290c5d445138166) (w 0x257e2b889990b8a 0x1d241ea817f06fd 0xc3418889890f02 0x1e6c3d58ba70ae2)) (q (w 0x18ac3d686390f2a 0x2cc3ce86350f4a 0x2ac2289c5130932 0x1e0627c8b310736) (w 0x23124c4c121154d 0x2a8a51fc36f06e6 0x2a663d38a8987ba 0x126c35986db050d)))) (q (q (q (w 0xa1e29484d9093a 0x28fc3d187a707ba 0x1e8404c848906c6 0x1e943d6879d0f2e) (w 0x2a5c26c44898f52 0x18ac3d686390f2a 0x257c3d3803107ba 0x1eac33085130912)) (q (w 0x18ac3d686350f4a 0x18e43ca86310f52 0x1ace1d680b30f3a 0x4f42f682710b9d) (w 0x21c4558853b0af2 0x14ee19984f906a2 0xd8c29d82870f45 0x257c3d383dd0d66))) (q (q (w 0xeb43cb87a10912 0x1e5428986610f56 0x1eb431887a90c72 0x1e7431a87a50c56) (w 0x2e8c19c42878166 0x15c404c8ba9084e 0x1e541d68a99147e 0x1e9431587ad0c72)) (q (w 0x1e7431887a90c6a 0x2ce14385130166 0xa1e07d80f31269 0x214c3d583ff112d) (w 0x2e0c244c0b30f3e 0x27e42764513914a 0x1eb450085128a77 0x22943ce841b1642)))))))) (q (q (q (q (q (q (q (w 0x1ca4059879f0f36 0x1e743d685d912ee 0xb7432045138f56 0x144c24c85c10926) (w 0x22943cd879d0836 0x1eac3d687a90bb2 0x2d2216ec8a51672 0xb743ca451386e6)) (q (w 0x93416084f485bb 0x225e1b588708d67 0x2a444afc06b0a66 0xb74059879f114a) (w 0x25de23d8aba85bb 0xb7645282dd1671 0x1a6421283771769 0x229416e8b828d33))) (q (q (w 0xe34004842c85bb 0x122624487a89523 0x12243d285931689 0x1c243428b7a8913) (w 0x1ea42ec88a508f6 0x1224059879f0f56 0x29a2244c7ad05ba 0x10545b74a698682)) (q (w 0x1c2453487a29533 0x22943cd847b12be 0xb74186879300d6 0xb76059879f0912) (w 0x1ac20283330a25 0x122416e80b30f3e 0x1ca44988ade85bb 0xb04126831e8913)))) (q (q (q (w 0x19042ef85dd0ad6 0x81c2c445138c86 0x229416e8b82840f 0x156a16ec7ad14c2) (w 0x14ea103c565040e 0x15cc1bf456b88c2 0x1c242c982c30f4a 0x13ac4e8846b16e6)) (q (w 0xb743d6856b02d6 0x2e0c3d580b30f3e 0x1eb43d486270bfe 0x119c1af45dd8f56) (w 0x1e7c16e83ad09ce 0x1aa1afc5dd0166 0x1e7c16e835f08ce 0x14cc5a442dd8166))) (q (q (w 0xcdc5ba435f8666 0x280427688530746 0x2964233879a8bbb 0x237c25987290f3a) (w 0x1e7c16e85dd0932 0x28a22eec7a90166 0x15f43d2894b0c5e 0x1ea416e8b750aee)) (q (w 0x2dd2498c3370f56 0x24c4429495f8afa 0x2ce2498c0b30f3e 0x18c42ff82dd147e) (w 0x6645ac4a598f56 0x1e9c5aa8749032e 0x106c590872914b2 0x1e7c3cd879d0c62))))) (q (q (q (q (w 0x1eac3d485ff0166 0x119c49885dd02d6 0x24c6059879f1262 0x2314558853309f9) (w 0x18c42db4a598ae2 0x2e0a2dbc7a90f3a 0x18c42db87a514b2 0x237c25784e90f3a)) (q (w 0xb741d685dd1262 0x1ea42ff80b30f3e 0xdec5ab45b78f56 0x126451f87a50c6a) (w 0x28043ce84b30e52 0x2cc3cf85b700d6 0x24c65c185dd85ba 0x1c2443888b70f4d))) (q (q (w 0x1e9423d836b06e6 0x1e743d589310c6a 0x2cc3cf85b700d6 0x119c45245dd8bba) (w 0x1e7c2db806b0bba 0x14cc46245dd8166 0x16542c987a30f4a 0x24c61a08976916f)) (q (w 0xb7420288b70cd9 0x16dc0358467114a 0x1e7245bc0b30f3e 0x1e9445b89778c6a) (w 0x16dc03582dd147e 0x2d1216ec0b30f3e 0xdec1df48b788ce 0x1e7c45b806a94b3)))) (q (q (q (w 0x1e9c2c785b70166 0x66443b48b785ba 0x24c43a4487782d6 0x1e9c45b866110ee) (w 0x1e6c3d585dd05ba 0x1ac23d870908ce 0xb76059879f0b6e 0x1e8c43889770f49)) (q (w 0x22dc1b5837305ba 0x2cc3cf85b700d6 0xb764db83248167 0x2d9a2dbc4770671) (w 0x17762ad8565074e 0x80a43bcaa512fd 0x1c2234ac6950d42 0x137a350c18f08e2))) (q (q (w 0x181c54748b787ba 0x25de01381d89263 0x140a4bfc57d0c99 0x25dc28e45038622) (w 0x100c2d549778a3e 0x15cc2ad49b78ae6 0x29a629e833894c3 0x2a3e23684630671)) (q (w 0x26b2551c5370a39 0xdac57849ad8a6e 0x11fc2db4aa58a3a 0x2a9e2b985aa8b6f) (w 0x2aee2bc894f0ca5 0x194c56fc5770671 0x2c3623f847715ff 0x14c42d5817f1121)))))) (q (q (q (q (q (w 0xb1c3124b178ae2 0xbfc3284b218be6 0x3845114b458be6 0x1e7407f87a8969b) (w 0x24c63188930969f 0x15e45aac3070ca5 0xcd419b885296af 0x16542c7891a96b3)) (q (w 0x2d9e28a855a9237 0x23125b7c0e30f25 0x163c5a74b7393f2 0xc14183813c969f) (w 0x2dee541874896ef 0x1b8a20cc4191241 0x1e6c2388709031e 0x1ea431880b31756))) (q (q (w 0x2e9a490c79d093e 0x63c5284b838a62 0x2e7e23887091733 0x127c49086090f36) (w 0x248605987a90f3a 0x12843948b770ca1 0x1e9c3628ba38932 0x1e7430f85310a72)) (q (w 0x2cc3cf89210f5a 0x1bac4db86d88d8b 0x63c3a48a830dc2 0x1eb43ce8577062a) (w 0x2a3c30587931242 0x1e6c238870908da 0x1b6605987a90c12 0x5543a4813101a9)))) (q (q (q (w 0x1840b5817902a2 0x2bac09e8b771622 0x12843948b210e12 0x11c42318a8f0932) (w 0x1e6c305879309b2 0x1a743d340d58c12 0x13fc06a83d507ba 0x1eb43ce86c50db2)) (q (w 0x1e6c547879f1242 0x35605987a90c12 0x12642508b570e51 0x1b1648d866c8d3b) (w 0x2cc3d4879d0c62 0x2d3c58b87a68db3 0x246e49087ad0166 0xf541ee88c50f4d))) (q (q (w 0x11c45328708936f 0x2eca4dbc9b70166 0x26dc3cd8aa50836 0xeb448d87490a06) (w 0x1eb43d4879d0c62 0x18c459c86d91242 0x1e7c06a87a90f3a 0x140e3038ad081ab)) (q (w 0x1e7406a89310f45 0x2c8c38440d58f52 0x1e6c20d860908fa 0x1ea405980d508d2) (w 0x27e455340d58f3a 0x246e0188ba48db3 0x24863078acf0f25 0x127c48dc91b0f46))))) (q (q (q (q (w 0x1e741b980990cc2 0x2a9422c80989263 0x26de43884f906d6 0x1e6c23689210131) (w 0x24c44db87a30c1a 0x127c1d680d50166 0x198424849218f3a 0x1e7c49087ac9263)) (q (w 0xc4580891a9243 0x246e33083730132 0x12dc3ca8b251631 0x193c58084150602) (w 0x15dc04c813d14ea 0x2a3c2368b210596 0x1834307879b0f26 0x246c4db86250f46))) (q (q (w 0x246e2f28661075a 0x14dc018878114e9 0x1e7448d879e954f 0x246e05980d51242) (w 0x1732490cb830f45 0x183c27d8793159e 0x187c06a89210a12 0x2ca567c0b3093e)) (q (w 0x16ca568c49f173e 0xbdc43b4b1784ba 0x189416689bc9647 0x2d3e24f80b3164b) (w 0xe0a5c1c36f06bd 0x1e4c24f8b4f0bae 0x1e6c56786610c22 0x1e7c48d87ad15a2)))) (q (q (q (w 0x248429c8ba28707 0x105449849218f46 0x1e9c1ee8b909263 0x17344988b010afa) (w 0x142430784fb0f26 0x294a498c7a506f6 0xacc24c865105de 0x24c44908625157e)) (q (w 0x179454784710e12 0x2482498c0d50166 0x179459289218c1a 0x18443c980b301aa) (w 0x246c1c189310f36 0x8ac3284acf8f3e 0x4f456784991602 0x24843128b210596))) (q (q (w 0x24c43cd86110f26 0x2cc06a83830bca 0xe0e3ce891b0f3e 0x2ca48dcad10f3d) (w 0x1b161c1862b0d8a 0x2644db836309e5 0x1d943cb87a10a92 0x105406a85b5075a)) (q (w 0x13ce1c1879f175a 0x246c3cd86c51672 0xe0c3cf862b093e 0x1c22362c7ad0f3a) (w 0x2a3c23885771516 0x35436280b30f3e 0x2a9c54c80988ecb 0x246e3cd83ad06e6))))))) (q (q (q (q (q (q (w 0xd043cf885509e5 0x1b1448d89b70f46 0xeb406a80b30706 0x2dba42ac7650f36) (w 0x174423f870904ea 0x1e5451184150132 0x1e9a490c63912c2 0x13cc42a84991332)) (q (w 0x26dc3d183411242 0xe0c3cf83ad1236 0x35436280b30bca 0x2e143ce87650f36) (w 0x28a1c1c79d0706 0x15fc32744f380ba 0xce42be8a748d8b 0x215659385cc8ecb))) (q (q (w 0x1aa48dc4f91359 0x2cc06a838308f2 0x3561bb85ca8167 0x236c27e8a6110c5) (w 0x3542484383870a 0x14c43d140d588a2 0x172e3d285911296 0x1472490c5730671)) (q (w 0x106c228493186aa 0xf2c1b58aae92c3 0xe6c1ce864c935b 0x26de30387a311b6) (w 0x2aea511c9cb0c99 0x73c46d813d1396 0x2c8427f8523070a 0x1e8c3c9893106aa)))) (q (q (q (w 0x2a3c3d486070c16 0x2a6617482109517 0x352553ca370f3d 0x1824567c41b158e) (w 0x1e643188aa70f36 0x2a9e3d4879f0166 0x2b4603389b31675 0xce2553caa70f39)) (q (w 0x11fc23b8b01870a 0x2c9e1108210964b 0x94612886930d49 0x1a4e040807b1269) (w 0x16f42e182850bc5 0x1a965c58338850b 0x3fa59cc62f0a21 0x21cc4de40ff90c6))) (q (q (w 0x114400d81c89677 0x106c06a41c988a6 0x2dbe44783ca969f 0x19c06b81671239) (w 0xce42bb8b7482cf 0x2b1c1c18b3a923b 0x2cc3cc85ff0cda 0xe0e3d587a90c62)) (q (w 0x15945bac047079d 0xe0c3ce4b858716 0xe0c567879a8707 0x17fc3cf879d0c62) (w 0x1e643d48aa70f56 0xe1453043838166 0xcdc5da80fc94c3 0x12400f838f03b2))))) (q (q (q (q (w 0x236c1e88a0d06e6 0x1ea43d2862f154e 0x24c41aa852503da 0x2cc3cc838309fe) (w 0x13643cf4a0d8f3a 0x352506ca0d07aa 0x2cc3cc87a50c5e 0x2b1c2ff879d0836)) (q (w 0x2e2e15683d0959f 0x2b3e3d48acf0f35 0x2b3a479c5d911e5 0x2a9c3d5879f141a) (w 0x105422f4a0d8706 0xddc02484910206 0x1e8a081c3cb07a2 0x18bc50685118a22))) (q (q (w 0x1eac2ff83830f4a 0x12ea1c1c7a9154e 0x10a419c4a0d866a 0xd3449a8099154f) (w 0xe145984acf86b2 0x246c29780310672 0xe145b7491b89f2 0x26419c8611082a)) (q (w 0x11c423f84770f36 0xebc1ea87090f26 0x1e6426e84d9031e 0xe8c5414b6f8166) (w 0x1e7c51b87aa9507 0x2e961888ad2973f 0x287a5d3c39b1391 0xebc3c9861116de)))) (q (q (q (w 0x2e7c3cd879d09ba 0x2dbe1c1879f0f56 0x21c45cfc3731109 0x1e7a5d4c35509f2) (w 0x1e7431a866d082e 0x184c5d487a51296 0x2cc3cc838316de 0xc41c2855a882f)) (q (w 0x2e145c5834d159e 0x13e426e84d907aa 0x229450f80b30f32 0x1e7c20b879d0c26) (w 0xb5a20bc38316de 0x218c26e82d7974a 0x105c3ce87a30c02 0x173220bc79f16de))) (q (q (w 0xe144334b6f8bce 0x2eb61ce85aa90cf 0x2ece1f7853111b6 0x1e925dbc4dd0f3d) (w 0x2625dcc66d0b22 0x2d2256dc38515b6 0x63419b86eb07fa 0x2eee3cf87090906)) (q (w 0x1e125dec4390131 0x13e44388a61069a 0x16ac1ce8ac08f0b 0x1bac23b83fd0672) (w 0x2e0c5db81911776 0x28dc05987990f0a 0x105c298879f0706 0x2eee1c283ca9583)))))) (w 0xf543848b251359 0x592c4d9157e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(24,1094505017351143598),(25,900811744359817350),(53,133605763907758),(68,4722929497701635309659),(74,62871780463815627778539664),(76,1094503916161794222),(78,4722803383716720926737),(89,95666102321231),(106,4219253741612402948851370402963538),(117,47830836396057),(126,614085967264501865862003212471),(127,594280738511653836411256946779),(129,292677399678846551195425045412030326726689),(130,34156213111191290935238673),(131,9297942725254804078624),(158,98967724851368),(179,783709357887701024),(211,1324114368224616454),(213,134156727500883),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,95117554827398),(221,99515601338502),(225,194621209362531),(228,807172572689305748030863556680),(235,4722929499347479691289),(236,819750800968704134),(237,1035923583082487942),(238,1035927981128999046),(239,563017027590438954),(242,174244678830568309319523322743205279629378),(245,76171514199766513923891408),(252,1121528814205984976),(256,1342104577746755594),(257,1342130966025822218),(259,76171182131347189529133243),(261,1062978718233223343),(264,837765199746654346),(265,1053944578930204810),(266,1053944579064422538),(296,277328793864097631546246447120),(310,13429788193594314162220),(317,837769598330101906),(318,1089973376620331187),(319,1089973376486105234),(320,1089973376620322962),(322,7545363418564829420328417107804242),(323,968369587665166474),(336,4353949547791953354790),(342,932340789974671393),(363,430841823651467054485573689377),(364,4501523500931586908186),(366,8855220860889174835232),(408,1315899153751414424690787493712843790826881058),(414,968389381894381703),(419,194620672491619),(420,6693467548053696636604553487810630),(431,9298244509318174605513),(444,72846377854950238275879057),(447,8892393607397862998048),(448,12175328513094859710474),(449,8929233033658056294492),(471,100616991678497),(478,576514082644361247),(481,1139544311555612853),(521,36875705900513246224801823),(523,8855446057363218088028),(524,2332724719933924086383570313297926),(528,12470404365078758055954),(529,12470512451469814947858),(530,76171477315286115515252910),(542,133605831123122),(580,9297942725255274373145),(582,316950433490470860305430569052),(583,134156726722611),(606,138553499295900),(607,508960090515308561),(625,508960090381090833),(633,53199119357155448965939336),(634,68723436617776),(635,436879402505281550),(637,15705358563),(638,16242229475),(639,16242262243),(641,4243215059397970157647),(642,9334975834338937225364),(648,69519654671306658902007902),(649,174245343525708219894616942037241111740450),(661,76171477315286115515269330),(662,1085494518957662409),(663,1139544311555875029),(669,1085491220020101280),(674,5111781311226231937892173995409608),(678,8744779075131332714570),(687,8670987641972487217325),(693,1085491220020125856),(695,544999333096251417),(715,14462751817976563679310),(731,16711778457),(741,1121524965713494127),(750,9298240006267967611082),(752,6510215199),(753,13724936103172250435636),(802,1080959576201658471),(833,14351864145614343323654),(834,4722911483303528161305),(835,14647012050793696149510),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(841,932340790176391311),(842,262473513392650549699564290058),(843,14794739135668052885538),(844,343045836853395119502269599676154197540955),(845,3187043),(846,76473228844061388218015835),(847,3186983),(848,1121514516392976417),(849,3350827),(850,76473745650166570851860680),(851,576527280676700185),(852,711649014735487006),(853,2028448957264014187361744988487686),(854,3187015),(855,14647165200672710262850),(856,3219811),(857,563016481458577449),(858,15052993570294320398402),(859,3318091),(860,127008761258150),(861,34458149440711615975153682),(865,1035908187906162790),(866,1139544862318100653),(867,1080944184179867760),(868,702641815480746012),(869,1116972981198831736),(872,4722875442960160907296),(874,66524144877606),(875,391843406298734618),(876,8892389116998885998797),(879,414381198463688735),(880,436892596644823057),(881,68725987041312),(915,47833453879327),(931,423386198426705945),(946,76473745663681218024734920),(947,563016476022513689),(949,819735405792378934),(951,837749804301860922),(952,927821796849270862),(954,963869287847886934),(956,80273610948698),(958,1008886590141939808),(960,8966180598543021744334),(962,73451135930705721652011182),(964,950324398870159430),(966,69822329082286605218234503),(968,1135006073687965820),(1065,1013422079767593088),(1066,1099011914909532372),(1067,126457662546031),(1068,1035906536960811024),(1069,531485236149411875),(1070,14228791499),(1071,113813011112078),(1072,132506990543049),(1073,131956831797359),(1074,3468397745861227175958),(1075,1058459725644046478),(1076,932357836364963985),(1077,508958988453543953),(1078,4722911483303528562743),(1079,8264979067335235330075),(1080,1094503917638443206),(1081,14430077081),(1082,8855473078960982532212),(1083,5050916748228390374983918508539936),(1084,409860003831472150),(1085,1035930175721955355),(1086,4722897968105123438651),(1087,4722915986902954598494),(1088,4722915988552222040158),(1089,16912859265),(1090,9150666051479267770566),(1091,8523350641186648252554),(1092,116562125701262),(1093,576514084926259217),(1094,116562259992721),(1095,896281203341713490),(1096,941322697374941216),(1097,3579078225698459410463),(1098,1080949679992578107),(1099,1094503917638443209),(1100,508960090515251217),(1101,15704998011),(1102,136354878636151),(1103,131956831281259),(1104,3468397745861227175950),(1105,436899195593678862),(1106,136353804566647),(1107,136353804632183),(1108,136354878374007),(1109,15033679967),(1110,123154966257695),(1111,7637848342013284106256),(1112,8966176068551625236614),(1113,72846488530935822467858632),(1114,1135043461982617785),(1115,38689795628729639025369120),(1116,3468235601431167705102),(1117,563003285842771994),(1118,837771247731761298),(1119,139104596893867),(1120,576529475740041248),(1121,563003283695140895),(1122,1139543212648366288),(1123,14161682635),(1124,1139547611231568050),(1125,819742552953045046),(1126,123155906568222),(1127,14362591327),(1128,138550948356154),(1129,123157785616442),(1130,138553498542176),(1131,15033442394),(1132,563016477834674208),(1133,1040449725382910154),(1134,1139534414675706009),(1135,139103322218696),(1136,14362984543),(1137,1013426478418354376),(1138,117661569892447),(1139,806211407535628314),(1140,1117005969500332110),(1141,963870386419589150),(1142,1117010367546572857),(1143,1117015865104793657),(1144,68008792688825782694953014),(1145,4722929499351238279228),(1146,14315123807345938333762),(1147,1117010365936230430),(1148,123707273191543),(1149,1116992773750186014),(1150,1080977170870689822),(1151,1117015865104982112),(1152,1139547611231699122),(1153,1094504467595583658),(1154,1139543211977187537),(1155,1134993976173994014),(1156,136350046101534),(1157,968388282987126926),(1158,4243174525901812195354),(1159,136353804197974),(1160,9187528005075795230806),(1161,136354475286653),(1162,1139543210836205744),(1163,16644833409),(1164,1085494517078286505),(1165,626472924476849522508379578542),(1166,76473708765686172443377864),(1167,7895990176746416816142),(1168,1085497818096500936),(1169,1080992564033478686),(1170,1044962120432017583),(1171,1035941174596984862),(1172,1053955573106466846),(1173,138548934582331),(1174,4722929497701970985054),(1175,1035930179346415677),(1176,1044962122311327951),(1177,136350046027871),(1178,95667310641286),(1179,1035945575864721494),(1180,563014831990120539),(1181,1085495067505434797),(1182,132505111175335),(1183,9150670557827942449320),(1184,131957099716711),(1185,133055269232743),(1186,8486340030308973068315),(1187,16174882992),(1188,8855446075509857976462),(1189,131957100232815),(1190,1135030261869445213),(1191,129206173802669),(1192,576529479901274137),(1193,1040445877024571527),(1194,68723235094557),(1195,1135037413930442924),(1196,9298244509318241452204),(1197,136351858475181),(1198,833263249520951440),(1199,76473708765689470978261197),(1200,4353949567035755913286),(1201,113812742193233),(1202,544997684231790648),(1203,4722929499900524322845),(1204,4353949547791886106646),(1205,1135043461982617789),(1206,2028404384168011861222355525255174),(1207,9298275992726473170974),(1208,132506990542897),(1209,1117021357562339383),(1210,7489927593561005318242),(1211,8560329705972183711912),(1212,38690238463187845106073660),(1213,9039481125597648617532),(1214,74961296842296063217336352),(1215,1139544862318362829),(1216,9039454100151123853394),(1217,752166012715458582),(1218,97315369451552),(1219,136349642858551),(1220,3579091721102299471894),(1221,1085484072456282316),(1222,129207784136843),(1223,8744333220418295857212),(1224,576527276448284704),(1225,1139543212648317098),(1226,576493191654801437),(1227,563016481593237607),(1228,1139544862318485724),(1229,136355885498548),(1230,4353683833214512390169),(1231,4464643520833666670617),(1232,4353949547791953354774),(1233,139104060407989),(1234,8744306190573187645514),(1235,1085481323140268174),(1236,1085497268072218825),(1237,103912439152672),(1238,1035945575999725770),(1239,1139545411738575036),(1240,9298086821201158496334),(1241,113810124980367),(1242,3468379729263694438414),(1243,5132053809450481465011621147369587),(1244,14228750535),(1245,1040445877025054862),(1246,6420151555169538785372),(1247,14161641672),(1248,1040449725315760270),(1249,114363102093451),(1250,968390482010407111),(1251,38690090871222506590363704),(1252,14832730312),(1253,1810641),(1254,936862535503962271),(1255,968388282987135177),(1256,15101255884),(1257,126457663250566),(1258,9150670557827942711496),(1259,16443343048),(1260,851282596235452572),(1261,968389382498336903),(1262,1013430876397363357),(1263,16711950540),(1264,37783433413511580656353362),(1265,8744333220418295857244),(1266,121510196510920),(1267,851282596168302748),(1268,36876591452328369479704631),(1269,9335137998015013961932),(1270,833265998635532440),(1271,8375371309099063795786),(1272,123709286916303),(1273,1085491219147604166),(1274,136355885326525),(1275,136353267253343),(1276,132506252378321),(1277,113261912252470),(1278,113259898986520),(1279,136353804820632),(1280,123709823721632),(1281,16980476117),(1282,4722897968105995878459),(1283,14362722399),(1284,117657945497624),(1285,626470506182420868841535291536),(1286,1008927826257715356),(1287,38690238350587407987507232),(1288,117661570228358),(1289,7637843847213575487627),(1290,133605831188693),(1291,576493191117930525),(1292,67623992098848),(1293,67626475421728),(1294,9002853376764601409627),(1295,72544183036800958378786907),(1296,76473561196239931173388491),(1297,139104597410001),(1298,391830761847865369),(1299,563017027590438938),(1300,4722915988552356315230),(1301,4612109407376003186762),(1302,127007620407462),(1303,1099011915513651410),(1304,1139544860908822701),(1305,66524480471072),(1306,103911969456160),(1307,75263565154659071649628252),(1308,563012083009732682),(1309,1121528813870252208),(1310,3468402267055859392543),(1311,139104396075209),(1312,15101165721),(1313,1062978719843991753),(1314,4722915986902954524751),(1315,36876296263881448235851818),(1316,355801964828901393),(1317,3468253615829677219862),(1318,5756068777307792465944),(1319,1040449725517127830),(1320,53332622934048),(1321,576514082644361241),(1322,123709354016928),(1323,8375371313497647243314),(1324,33249408066022474269712398),(1325,1139539913509298381),(1326,936862535235395729),(1327,66528239034471),(1328,1085496717980852429),(1329,36875705896004698258235423),(1330,576514084926259225),(1331,133604756594739),(1332,1121528814004502732),(1333,4353854987593880690713),(1334,3468397731017753075734),(1335,33249039131134402605867025),(1336,3468343687822224572433),(1337,37782879889577884168896591),(1338,1139547611231781084),(1339,16644423809),(1340,623996742093032377856596476104),(1341,4612235522460697346142),(1342,1085494518957400233),(1343,4722803383715848855584),(1344,4722929486155689451552),(1345,626460833816543169283344293915),(1346,4722803383715848519697),(1347,995365892903387168),(1348,8154037403460842537039),(1349,626472924439942514765448200311),(1350,38690238463189494440665179),(1351,16711868620),(1352,7896161342680993464523),(1353,7489927584763838423122),(1354,1099011915446534354),(1355,76473265796096880548749403),(1356,851275998628765834),(1357,1085489020191482032),(1358,4722929497701635309627),(1359,4464621033075656900678),(1360,4722929486155689451600),(1361,1121523315976511686),(1362,1044962122311319758),(1363,1094490721619607699),(1364,72544035462848368971006046),(1365,4353823445353052389407),(1366,4722803383715915620369),(1367,8486466158589753508040),(1368,1062978719843991756),(1369,36875705900513246224801821),(1370,4722915982504236924983),(1371,3468402267055859392541),(1372,4612235507613666000925),(1373,1139539913106604205),(1374,75263934089535047611236383),(1375,576514084926357529),(1376,623997043955507333251730227292),(1377,4612235507613666000927),(1378,114363102478471),(1379,941322697374941276),(1380,4722875442960161013839),(1381,3468235601431167713305),(1382,69521130771167260804972683),(1383,601709892007925292405209022602),(1384,62568331289598877700980762),(1385,95668115611681),(1386,1121529911972389045),(1387,3357699264821437128733),(1388,626471413208890032881827225804),(1389,601709891417633987295801049262),(1390,579425459516329135913662243016),(1391,1139541013624946888),(1392,70126220951341723301773511),(1393,14363025554),(1394,70730646913614396473835720),(1395,1099011914909532371),(1396,1099011914909294775),(1397,1121523315976364201),(1398,1121529913046130869),(1399,95667176087585),(1400,8560329705974331457736),(1401,1040455772629418119),(1402,1139544312227045589),(1403,71032878368518053767520456),(1404,71032878418060948539039944),(1405,95665901019229),(1406,9298276039463033012434),(1407,9335110968169972957372),(1408,1058462474557808840),(1409,1139544861982859464),(1410,851278747542053002),(1411,4501415414540529975327),(1412,810746350761476242),(1413,576490992094674969),(1414,9335174026811630125209),(1415,68723436568602),(1416,576514083986726944),(1417,576529478290464800),(1418,436866758121570326),(1419,8892393620597372199057),(1420,4501442453732627988506),(1421,8301989710103513186464),(1422,4722915982503632887863),(1423,3357699267020460384281),(1424,1139547610493149365),(1425,41377110001486974984899440450235490336),(1426,41376988304579467927040674695893205084),(1427,1067455377946534026),(1428,8154010371417315098698),(1429,9335151512112363839688),(1430,76473708761179823231574216),(1431,576529475739975712),(1432,1094504467595583690),(1433,4612194984015730270287),(1434,4722897966455855997007),(1435,72544183036800958647418974),(1436,4722897970854775021662),(1437,64987289859565102054490204),(1438,128656552321167),(1439,1053956675907190982),(1440,70730757670650477824041164),(1441,100067236061303),(1442,1139547609687875765),(1443,7785075489943191248922),(1444,9298244509318241714380),(1445,9335151511563212128460),(1446,4353868498392762802201),(1447,4219253741612403043428062156513367),(1448,38690238463185095252992029),(1449,132506990485703),(1450,1139540462862180509),(1451,1139539913106366621),(1452,123709353738368),(1453,117661972979863),(1454,4722929499901061201949),(1455,123708816728209),(1456,4722929499900524331037),(1457,9039926980311222476882),(1458,1139544860908806301),(1459,8707921676811948867783),(1460,76171182140359338062610634),(1461,74959820859572489986883678),(1462,72544035462848369172357235),(1463,1121529913046376658),(1464,132506990485680),(1465,9335137998015416770772),(1466,936862535503929483),(1467,1139514621251879069),(1468,1044962120432017577),(1469,76473265854643679798190107),(1470,11677417526),(1471,4722897970854976274491),(1472,563016477834477593),(1473,1135039612953878729),(1474,1058470171206344843),(1475,36876591452328370553708631),(1476,3468379716619243560974),(1477,7674777888649368051745),(1478,37783433291899545095233565),(1479,1139545411738632373),(1480,100616991678544),(1481,544757697290793403921059741836),(1482,1062978719844114637),(1483,42041764588988573802080721730978685019),(1484,53332622934041),(1485,53332622934045),(1486,626471413245652888594250711132),(1487,9150666052579115155654),(1488,1139547061408858332),(1489,76473560885451966210875483),(1490,102816014934049),(1491,14832722120),(1492,74962367014719950362960079),(1493,21270122678718908938008039242376863823),(1494,1085495067505434827),(1495,139103053611165),(1496,1139540461520126109),(1497,9187564043225576104141),(1498,7785075489943191248970),(1499,8264925041732094754848),(1500,70728580490921288076681310),(1501,1058460275534569670),(1502,1094503916363120814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe742d5861f10a9 0x11fc1fe8339135a 0x64438486eb08ee 0x2c9427d84dd031e) (w 0x28de51b80b30f32 0x28da4c5c3ef1315 0x105c1c1879f1582 0x2b0629e8b48946f)) (q (w 0x273a592c33907ea 0xccc57b49cf87ea 0x28de51b87aa95ef 0xce25dfc4fb10a9) (w 0x15c451f8bc19406 0x26f623f89bc9787 0x18945e2c1ef0b61 0xa2c27d813d0a62))) (q (q (w 0x19442e885cd0afe 0xce422084391406 0x2b1c2f28b9d1786 0x13ec50a49bd937a) (w 0x1eac4de8a36978f 0x26f620b83830f3e 0x28de49a801f0a49 0xd5446d8b3d07a1)) (q (w 0x1e745da8a4e967b 0x236c1bb8387050e 0x1164081879c850f 0xa1c27d8afd09ba) (w 0x2b6c24387a50c52 0xe0c3cf8333066e 0x26f430980b30f32 0x2b1c3cf8b3b0f5a)))) (q (q (q (w 0xcdc24041038f3e 0x3b443c42878666 0x10e41b9848095b7 0x1732212c4250f0a) (w 0x1e1622184391682 0x2d243c28b830901 0x1202212c287084a 0xdac5c54785977a)) (q (w 0x110c21c8a949677 0x109459d84810f0a 0x1e7c0598799176e 0x26f430984170706) (w 0x40e3cf8ac70206 0xccc212c34b167d 0x15161ce85448f0b 0x2b3c2148a3707a1))) (q (q (w 0x13e45308b850672 0xa2c13d4a378132 0x2b1e5d68b48952b 0xce22a2c54513a9) (w 0x2b3e2be84fb0a5e 0x28de2b88a3713a9 0x117a5a0c4b50ca1 0xf44349842b01e6)) (q (w 0xd5456789d49707 0x2b3e1fe8a371706 0xff41e8808515a5 0x27542f6837895a7) (w 0x15f45ce85ab0b5e 0xa2c5a0437987fa 0x97c0c4813d0e52 0x14542d585b10afe))))) (q (q (q (q (w 0x13ec2f585d10b9a 0xce42f587890b9a 0x1e6c569833b06f2 0xff43028a37159e) (w 0xebc38486eb0f26 0x184c26e818f0322 0x2dc21bcc0b30f32 0x2cec26e47898ae2)) (q (w 0x26f4081837907ea 0x1e7c0598799082e 0xe6c4f241038706 0x19b434c886286f3) (w 0x17321c1c7ad0c56 0x17943d184f915ce 0x105e3cd88a50c1a 0x24c234cc2650b9d))) (q (q (w 0x176430b49bd8a62 0x1e7c57d87ac93cb 0xe8c4db4a378206 0x187c29c8b770cae) (w 0x1eac3d18a8b151e 0x26de3d485ff0c0e 0x293c545c439085d 0xf440248935003a)) (q (w 0x2df2567c35511b6 0x21cc38488a109ee 0x2141c280670e92 0xf5437588db07a2) (w 0xd543d384e1097e 0x1e7405987990f36 0x1ea43188b370f3e 0x1e742508729136e)))) (q (q (q (w 0x40c24c8a370f3e 0x2b4e3cd80b30f32 0x16b4573c1e70a45 0x15c43298b770a6a) (w 0x76405f80fc95f7 0xe7c00f833702a6 0x236c1e88b3d159e 0x13fc28e852503da)) (q (w 0x110c32b40fd86aa 0x3f41f785a30672 0x26f429681ed16ee 0x2bec27f85250a3a) (w 0x1ca451b849915a6 0x1e7c081879d0942 0x1e6c059879906aa 0x3240608a4e81fb))) (q (q (w 0x26f44488ace937b 0x1e643cd879f01fa 0xe2c10840fd8166 0x1a7454b855b0aba) (w 0x3fc5dc8acf8ae2 0x18c407e87a309fa 0x1ca43cd89b70f52 0x28dc3cf879d0942)) (q (w 0x2cc3cc81030932 0x13f45678aa881fb 0x14e430f8ba281ff 0x2bee5cf851c95a7) (w 0x2cee47a86ad0391 0x182405987970f42 0xf942704b418836 0x142424d849d1682)))))) (q (q (q (q (q (w 0x1ea43ce80fd0f4e 0x2cea5a0c79f0206 0x266259dc4e107ca 0x12645a08acf16c6) (w 0x18243cf81030c62 0x1e743d480fd0836 0x3fc51b80b30f32 0x18c451b80b30f32)) (q (w 0x3f4304879f0206 0x147207fc79d0f52 0x257a5a0c531111e 0x223c59f495f866e) (w 0x2cdc5a0849912be 0x3fc27f81030c62 0x1ea4304879d0836 0x2cc3cc8a3701fa))) (q (q (w 0x17d42bf813c966f 0x2ddc5d183390ca6 0x1ca424c85350a66 0x224459b4b418942) (w 0x3fc3d285110f3e 0x1ea407e86090c62 0xd3455140fd8f3a 0x14460f381d881ff)) (q (w 0x2ea2551c3a30671 0x7b409e491b9236 0xd3435c828d0a3a 0x13e404c85d50b9a) (w 0x4f420a8b3a827b 0x1e9c48d879b082e 0x1e8428484f9159e 0x127405987990f2e)))) (q (q (q (w 0x1e74081869d0936 0x4f651b80fd0f3e 0x1eac53a846d0061 0x105e24c84170c02) (w 0x17942b886450f55 0x1e5450e8a970bae 0x3f4081879f0c72 0x2312322c7a3146e)) (q (w 0x2ddc04c854107ea 0x15c44cc86530b8a 0x12843948499159e 0x218c20b866c8133) (w 0x26409e87a30c8a 0x40c51b80fd0f3a 0x4f605987990f3e 0x288220bcb430f55))) (q (q (w 0x59c1e988890bd6 0x2dea0b3c355149e 0xccc1ce8ad11366 0x1e7459e88db07a2) (w 0x11b43d5464586aa 0x2e4419c87930c0a 0x1a761ea84270732 0xdbc3a48a830671)) (q (w 0x1a741e98ad11366 0x59c213842b0c8a 0x2cc3cc83550f3a 0x4f408184990f3e) (w 0x18920b3ca3701fa 0x1e4c5d185390596 0x1e6c45286110bca 0x2e5c4488b3c8c8b))))) (q (q (q (q (w 0x2cc3cc864502ce 0x28dc07e81030f3e 0x19420b3c13d0f3a 0x91c19c85eb1356) (w 0x1e6459f85b1069a 0x2e5c5a084990166 0x3f409e8167143e 0x1e7c0818a370f3a)) (q (w 0xf2a0b3c79f1122 0xce422c83a3073a 0x179453a85cd08da 0x18043cd87ab0a5e) (w 0x275234ec4990c1a 0x1e8619c857d14ea 0x224627d852f0f0a 0x1e845668337071d))) (q (q (w 0x19b23d0c891155e 0x1e8c27d85910d3a 0x3f4059879902ce 0x1e9431a8103146e) (w 0x1e6a07ec79d027a 0x17fc30487ab0d42 0x183c1d78792827b 0x106c22941678f46)) (q (w 0x1e9620d888e8d3b 0x25843cd488f87a2 0x4f41e8833b06aa 0x3f40598799055a) (w 0x4f63d4879f0f3a 0x1ea430489b70f35 0x147456988849123 0x11442e1833b09de)))) (q (q (q (w 0x9a4439879b0836 0x2e943c987090f2a 0x1ea431883af031e 0xfc41fb84991122) (w 0x1e742508729027a 0x1e7c07e8a370206 0x5a209ec0b30f32 0x1e5606b83190262)) (q (w 0x1e7c07e813d15dd 0x2940f88b76827b 0x1540a881f18152 0x7c4329491b9386) (w 0x119419c839d073e 0xcec4b0879b0696 0x2aa20f8c3cf07a2 0x1ea43188891027a))) (q (q (w 0x28dc24c80b30f32 0x40c3ce84a10e52 0x1a8420b413d8f3e 0x59e0b38645075e) (w 0x2e0c20bc3f110e5 0x1e5422a464586aa 0x246c19d8359126a 0xebc5d2816b07a2)) (q (w 0x63c38486450f36 0x126451b879f01fa 0xebe05987990206 0x194401883070b09) (w 0xfdc19c85eb0c9a 0xab41d7403187e2 0x1ca401880fd02ce 0x126451b879f0942))))))) (q (q (q (q (q (q (w 0xc605987990206 0x59c018886305ad 0x28dc3cf80fd0206 0x1e7407e813d15de) (w 0x5ac0f840318f3e 0x1ea4448818f0e12 0x1284394803107fa 0x40c24c8a370f3a)) (q (w 0x1e7c07e80b30f32 0x3f40598799055a 0x2e5c3d0413d8f3e 0x1e7404c84990666) (w 0xf3c48d838e82cf 0x4f404c8167055a 0xc40c886eb07fa 0x1e643ce84a10e52))) (q (q (w 0x3f40b584990166 0xc651b879f0206 0x2663cd8b890e91 0x19c042874902ee) (w 0x27441b5870907a2 0x27c45af88531482 0xc4059879916b2 0xd541bf887481fb)) (q (w 0x1eac24282c30bb2 0xe7403587a90e12 0xf3c1e8836b10a6 0x1e640188b5913e2) (w 0x182455e41038166 0x1ea408184690f36 0xf4419d836b00d6 0x1e640188b5913e2)))) (q (q (q (w 0x38434e41038166 0x2e243cd413d8c12 0x59e3d4806b08ce 0x11a43cd80e1123d) (w 0x25443d541f18e92 0x1c240ca816b03e2 0x2d644f884ed033a 0x1c24081806702ce)) (q (w 0x5ac0ca819d0e92 0xc45ac89f109da 0x40e3d680b30f32 0x16c20b3c5d90d09) (w 0x59c3d48383130a 0x26418a8793057a 0xdcc3d6879d0932 0x229452087090f56))) (q (q (w 0x19c59f89df13a2 0x12c4429836b07a2 0xc45ac89f10206 0x1c240c580b30f32) (w 0x12c407e86eb1482 0x13fa04cc0310206 0xccc44283cb070a 0x1eac4ea8b6c81fb)) (q (w 0x2d644f8846906aa 0x40e05987990062 0x1e6c20d860901a9 0x2c6c1d3810301ab) (w 0x27c427684c10666 0x2cc3cc803116b2 0x1eb43ce84a30c4e 0x3f20b3c0990e52))))) (q (q (q (q (w 0x2d644f8887506aa 0x1eac05987990062 0x2540b18a4e81fb 0x16bc29284150136) (w 0xe742a284ff1526 0x2561e883cb070a 0x3f404a89e30205 0x119c4e887ab0bb2)) (q (w 0xc45ac89f108d2 0x189c2da80b30f32 0x1ca43d6879d0946 0x27c406a81670132) (w 0x2cc3cc803116b2 0x1eb43ce84a30c4e 0x1c2204ac0990e52 0x11e423d87ab0912))) (q (q (w 0x2543d4806b0132 0x5943a440958062 0x1c244478099827a 0x237c276879b0c12) (w 0x1e645ac89f1012a 0x11a423e80310166 0x247206ac03108f2 0x26427640fd91be)) (q (w 0x119c3cd847b0e12 0x2d644f8836b07a2 0x2ca405987990062 0x1e6c1e5841b06ee) (w 0x27c407e846706d6 0x254059879916b2 0x1ea406a86310062 0x18c406a8b6a8133)))) (q (q (q (w 0x40e1b58b3e81ab 0x1e7404c894b01a9 0x172c33640998f52 0x16ac304853115f2) (w 0x277c234857d0f36 0x2545ac89f108f2 0x35605987990062 0x25442988df12bd)) (q (w 0x1ea431880d50062 0xdac51f8b3e81ab 0x26406a81638666 0x1e640188b5913e2) (w 0x2663ce80950166 0x1c2423c82c30f55 0x14a430e806b08f6 0x27c459f88710f46))) (q (q (w 0xccc059879916b2 0x1eac1b583730f4e 0x1ac23c8467114a 0x1ac0b180310132) (w 0x1e645ac89f10132 0xc601880950166 0xc204ac6810f3d 0x11cc4fc40999106)) (q (w 0x35623c88de8167 0x187c326416789da 0xab628187a283e3 0xb5e018867f0f4d) (w 0x1ea42d585310559 0x11a4035857d0f36 0x1e643ce847913be 0x29dc01842ad812a)))))) (q (q (q (q (q (w 0xb5c04c8031055a 0xc44ef8a76855b 0x25416b82ad07fe 0xe9c2d540958062) (w 0x1a0401842ad8672 0xe9c0fc89ac85af 0x15f40f885aa8707 0xfb433f87a703e3)) (q (w 0xc423c89df11be 0x26416b879f012a 0x277a018c03114ee 0x1a2c36d409587da) (w 0xb5e22185fa8133 0x6ba1d7c4f91109 0x1eca011c023018a 0x22a2062c7bf0b26))) (q (q (w 0x1daa244c8a706aa 0x163c46545cb8262 0x1a8616187c48c8b 0x1eca36dc4f90ac9) (w 0xfc41c746eb87a2 0x4cc2e5479587a6 0x1e8626284e08b97 0x25e23d1c62d0f5d)) (q (w 0x12b419c47a78c52 0x12845cd48538962 0x220e201891490eb 0x21a2442c60716fd) (w 0x2c3b5488f870a 0x19143754891801a 0x17644f146458b1e 0x19744ef87c50b56)))) (q (q (q (w 0x21c43e183330cc6 0x1f1c1b585950f7a 0x1efc2c787c1118a 0x1bae1b9836f0b26) (w 0x96c26c83df0dd9 0x1e4c335865d128e 0x163c3e086eb0f72 0x1bb40c78a848dd7)) (q (w 0x1c2c3dc894704b6 0x19ac32e85b708f2 0x1e4c2c787c10666 0x129c25281e4914b) (w 0x163c2ca86670cba 0x11ec353870a83cb 0x1eec3d881e50f72 0x1bac1b186670cba))) (q (q (w 0x1f1c45287c50bb2 0xdbc2c787c1118a 0x164c3df88710f86 0xdcc1b585950f7a) (w 0xd8e24f87b683cb 0x1ef4252c2370a45 0x1efc4a385910f26 0xdbc1b58373118a)) (q (w 0x1bb40be84be894f 0x232c043874b0d4f 0xf443c987b30cd6 0x1f1c25387c10f66) (w 0x7941b7836b06c6 0x7c11c851086c7 0x1d2c04e86ec894f 0x197444488cb010e))))) (q (q (q (q (w 0x1ecc1b583350cd6 0x2763c9836303ca 0x1bb4070817b02bd 0x1e4c46580870e96) (w 0xd8e03387b30cd6 0x2222288c13d0f85 0x119c38587b506c6 0x1ecc04e87b908f6)) (q (w 0x27619a836b03ca 0x16ba0f2c337167d 0xce41ce83638476 0x2741e583d103ca) (w 0x1ecc2c587c10f26 0x2a020f2c7bf0b26 0x1bae3e3866b0cba 0x2662452c0071121))) (q (q (w 0x14c430f84fd172a 0x232e46285711786 0x157448dc2330f25 0x16ac2d7853109fa) (w 0x2eac5a787b2923b 0x2a3c3dc87b5093e 0x1f1c48e857313be 0x199c331865d1196)) (q (w 0x232e3e181e50cd6 0x1764331865d1519 0x198c32e863c923b 0x65409e874a923f) (w 0x1ed448f84a30e56 0x29044e884ed0e16 0x11042ec891d0f72 0x15cc2b883390f8e)))) (q (q (q (w 0x79404e866b0ace 0x19744f2491d8f86 0x247e29387c30cce 0x232c3e2891d0b56) (w 0xe6c48d8560926b 0x24d43e38bc312be 0x232c3e2891d0b5e 0x16543d948cb83ca)) (q (w 0x232e46587b69237 0x247622184390b99 0x173411d85550b5d 0xe1419c84430872) (w 0x232c04e83cb07a2 0x1e4c2ca87b303ca 0x8c43c949358f7a 0xce42b985af1206))) (q (q (w 0x24d427c8525123a 0x7960f2809d1196 0xc3c3d7817b1141 0x1bb403387b70cd6) (w 0x163c3d98793010e 0x1ecc1e886450e96 0x7960f287c10b1e 0x19163858a410f71)) (q (w 0x1b82465c3170e95 0x19745504935825e 0x24d446549518cd6 0x1ee420186ed0f6e) (w 0x1ebc2c787c107fe 0x7941d183990416 0xf544a849358f26 0x163c3e089990f8e)))))))) (q (q (q (q (q (q (q (w 0x27449a83390886 0x1d2a4bcc1e51396 0x19ac18b8a2f0a22 0x1c2c3c985950f7a) (w 0x14464e88a410f6a 0x261618b85e10e95 0xce421c84430a21 0x25e43dc4511813a)) (q (w 0x144649a87b70a22 0x1e4a49acaa10f8d 0x13e448e4979862e 0xfc435387c09367) (w 0x274335833907de 0x1d2c28887b303ca 0x7944f887b912f2 0x1eba353c5110f66))) (q (q (w 0x3843c9830f10f2 0x1bb43da870b02ea 0x26de1fd846108ea 0x1ee44f1c3d50bc1) (w 0x1d2c3db86a7136e 0x79428887b312f2 0x19ac32e8aac8a23 0x1bb41fc87b907aa)) (q (w 0x7942c587c107fa 0x14443df85930f66 0xf4a0f2c7931196 0x25843e14511811a) (w 0x19ac33384f90d4f 0x7941aa87b50676 0x1ef43df820d0aca 0x1edc3e0858d0b16)))) (q (q (q (w 0x287654a8650936f 0x1edc335865d1269 0x1ee41ea8984926b 0x2341e789b707f2) (w 0x26de48e86a6930b 0x194250fcb2f0f8d 0x28745a44a218516 0x145427f85d1061e)) (q (w 0x19ac33389b6943b 0x79450e81e50676 0x10e422184410012 0x162c3e0809d0672) (w 0x1ed43df85910f7a 0x1efc2c887bd06aa 0xf141c3838b0f6e 0x1eda1e2c1e5130a))) (q (q (w 0x26de3e1898592c2 0x7921e2c3c50f25 0x1ed433586670f4a 0x158411985ae8f4b) (w 0x1f043c983ef0ae6 0x28761c287bd0b1a 0x1ed251bc241079d 0xcec27c87c3130a)) (q (w 0x28dc2b2498586aa 0xe143358667130a 0x26160f28a1d0f26 0x26141d18b31136d) (w 0xe1450e83550f6a 0x79419d866b0cce 0x1f0c3d287b6930b 0x1f1c0eb87ae8f4b))))) (q (q (q (q (w 0x1f043c98bc3061e 0x1c2c3e2858d02f2 0x21cc54787bd0f72 0x19743d2835513a2) (w 0x1d2a3d2c98503ca 0x1e963d289b792f2 0x29043da8a6b0e15 0xcec335866713a2)) (q (w 0x9945614a1d83ca 0xc3c2e8874b0f5e 0x10e42218663062e 0x2f0c3e3809d0672) (w 0x1ef42c687c10f26 0xce43db87a51366 0x1d2a3d2c09d130a 0x5bc0ae4985943a))) (q (q (w 0x1cac03386ed0246 0x120425883cf10d2 0xe6c4e6874b03f2 0x11044e58339074e) (w 0x1f043c9809d0cd6 0x16443de83550b16 0x1edc0f287a50f7e 0x29ae13985d2946f)) (q (w 0xbbc17e86530f8d 0x29de2d782470646 0x159c2be89670f8d 0x5ac0ce872b14ee) (w 0xcdc14384850a76 0x1f0404e86630cba 0x16443de83550b16 0x1edc0f287a50f7e)))) (q (q (q (w 0x27344c24967946e 0x1e943c983c5071e 0x29de1828650930b 0x1f1c395857f1122) (w 0x14d426e849f0942 0xc8c1238a818b62 0x162c3e0866b0cba 0x1efc2c887bd06b2)) (q (w 0x28dc3db81e50f4a 0x1ee419189710886 0x162c3e0865d130a 0x27419c87a50f7e) (w 0x19ac32e8a8092e3 0x1ef41ac858b0f82 0x7943d287bf0b22 0x2a062218a370f6e))) (q (q (w 0x2a0412a86510b0d 0x27419c8443146e 0x1efc3c9858b0f82 0x195c37545878f4a) (w 0x25c43dc82ef0b0e 0x110c51b87b7130a 0x1912375c09d0672 0x1d2c375817702fe)) (q (w 0xf144b3838f139a 0x24d2322c7a50f26 0x1f041fc87b907aa 0x1bae3d287bf0b16) (w 0xc3c28d82130489 0x19342d3857f123a 0xce437586a70886 0x19ac33383c907de)))))) (q (q (q (q (q (w 0x1e4c1e2833b013a 0xd543da858b0f82 0x1e943df85910f7a 0x1a9e51b87b703ca) (w 0x1ee414781910b0d 0x15f42f989df0c4a 0xd6412c889103f2 0x96c376825503ca)) (q (w 0x16443de85310b62 0x1f043c986a70c8a 0x161e3d287bf0b16 0x1ebc395813502a5) (w 0x2c8c17782fd019e 0x135c24f88770906 0xd5404e866b0cba 0x28dc3db83c50ed6))) (q (q (w 0x7941ac82591122 0xea419b87c704aa 0xe744e6874b02f6 0x1bb40fc85871692) (w 0x1ef429885b104b6 0x1e4c35386450b22 0x1e943df858b0f82 0x1c2c0338b88819f)) (q (w 0x33c3dc847d079e 0xe744e6874b02f6 0x96c37685871692 0x191429881f90b62) (w 0x1ef41aa87b50d4e 0x162c2c887930f82 0x79433587a50f7e 0x11cc36c89de819f)))) (q (q (q (w 0x100c44586ec878b 0x19742b981f907aa 0x14c41e287b90cd6 0x163c3e085950f7a) (w 0x33c3d985930f7e 0x1ed45a688ca8b0f 0x161c2db8a8f0e16 0x199c29883c50f72)) (q (w 0x164c3df81e50676 0x163c3e085950f7a 0x161e06787b30f26 0x96c37683df1115) (w 0x19ac32e85b10c8b 0x1ecc3c9858f0f82 0x147a353c9e3019e 0x1a9c46546eb839a))) (q (q (w 0x28bc48f46a78f26 0x161c3e285950f7a 0x26643e386a70872 0x27419c84410886) (w 0x164c3df858f0f82 0x16ba353c0cf0f66 0x1efc2c787c10ae6 0x19ac32e86450b26)) (q (w 0x1e962c787c10f26 0xe643228b670b59 0x1a9c2b981e50f4a 0x1ef42c787c10f26) (w 0x1ecc2c987bf0b2a 0x191632e866b019e 0x158428a82330b59 0x2e8450f46a78ab6))))) (q (q (q (q (w 0x8cc376890302f6 0x1efc32e824704b6 0x161c2ca87bd0b26 0xc5c3a5858f0f82) (w 0x1ecc3c9830f0f5e 0xe6450e47a5819e 0xc5c3a587a50b5e 0x1f0432287b90f26)) (q (w 0x1a9c06787b30b1e 0x1ef42c787c10f26 0x1ecc2c987bf0b2a 0x1a9c5d381e5019e) (w 0x164c3df81e5013a 0x1f043c985950f7a 0x27606787b30b1e 0x1d2c3d781771701))) (q (q (w 0x1f1c3858317061e 0x2742b985711482 0x161c3e286450f72 0x163c3df87c10f26) (w 0x27606787b30b26 0x2d6a067c09307a1 0xe641c741e58872 0x19161fd84ec8b0f)) (q (w 0x552353cb5f1481 0x194a05dc1510176 0x7723d2c223044e 0x13e45b441dd83da) (w 0xdcc19c488b9662 0x9c42f485ce9123 0x247e11185ae9197 0x19234ec6090d39)))) (q (q (q (w 0x24d60a6814f0452 0x5724b3c37b0929 0x18a4b8c123099e 0x260c2924063844a) (w 0x6f412a893e9307 0x26064c0864c927f 0xbd432f82b90641 0x278e06181b2930b)) (q (w 0x17542e6828d04f5 0x161e2c383d0943b 0x117a463c8c707a1 0x71415349d393a6) (w 0x22ae18b88aa943f 0x147429281ed03b1 0x2a06455879c946f 0x2612541c18f0e25))) (q (q (w 0x61c50b49858306 0x2a1621c89da942f 0x22ac54084c30f3d 0x1594593855a9157) (w 0x2a361b985229503 0xc92549c3550a49 0xd5451b4a9791da 0x193c1d384ba9543)) (q (w 0x231c5274aa98ca2 0x2222463c3551382 0x25b2556c43908b2 0x148a196c32d0a02) (w 0x842924abd86aa 0x251c19c4acf803e 0x2b4e17e8a3295a3 0xf421a7c34f134d))))))) (q (q (q (q (q (q (w 0x269e1fa8b4906da 0x13b2577c5310a3d 0x11d452089f10962 0x2ca65d384ec964f) (w 0x237a59bc09502cd 0xc5c4674b3b869a 0x14f42d54a07940e 0x179454788549683)) (q (w 0x22f444886249687 0x158c175827a9123 0x1934327839b0516 0x24745a145638aee) (w 0x173c2e680cb0ac6 0x16c42c445638bca 0x189416981bd03de 0x16dc19c885d06e6))) (q (q (w 0xbb4465855d0aca 0x173406585631122 0x1592448c91d0b9e 0x2a725a1c55d073a) (w 0x11641ae4b4d8ce2 0xc1068b85146e 0x7544438524969f 0x9ec0e082110362)) (q (w 0x150c5a780cb05da 0x6fc19983a30ae6 0x32c5a182ed04f6 0x16bc2928542969f) (w 0x84422c8233047a 0x156c1c4839910aa 0x6fc0e08625169e 0x2d0c176827b117a)))) (q (q (q (w 0x173406588910666 0x2392176c91d0b9e 0x1b422a1c8ab08d2 0x19fc19146d18cfa) (w 0x3b430884529123 0x1d44090872e969f 0x15d42ae4b598f96 0x1edc30887fa96b7)) (q (w 0x2d9e33f884a96c7 0x156c2c4833710a9 0x18b40ef4b69809e 0x2c003876e96d7) (w 0x2c3544b6d801a 0x1e9a5bbc00d000e 0x18f25bdc2fd0946 0x10f445a463d8946))) (q (q (w 0xf7c26f48b58b9e 0x2dfe35c835c96fb 0x14925c0c37b1175 0x13e428f4b8389f2) (w 0x26be4d785f89717 0x15725c8c57f127d 0x2c625cbc2050af2 0x26bc2fb4b9d882a)) (q (w 0xf7c1f487f28bef 0x127c2508742935f 0x2e8e4fc85b0973f 0x2e963e884a10e59) (w 0x274a5d4c5710b59 0x12a440d49d38856 0x1fd2254cb9f0e66 0x179432749b19362))))) (q (q (q (q (w 0x2eae27887bc973f 0x283a2c2c3a70b09 0x175c0d54a0f87d2 0xccc19a84c08357) (w 0x12a6254894c975b 0x161632785850ca1 0x101e20084070671 0xe8c1b885a30819)) (q (w 0x96412a8b7686e3 0xe8446f84ba881b 0x2d6a4a6c447175e 0xc1c3274bb5840a) (w 0x2ee619b840e976f 0x2ef63b1862b0ea9 0x97c5bb4bc991be 0x27e41af4bcb84ba))) (q (q (w 0x10f419c4bcd866a 0x15c45c78998979f 0x193c4a68652971f 0x2f4629885ac929b) (w 0x138252cc4cd14b1 0x18e45594bd38d02 0x17cc17f864e9567 0x2f5e340866c97ab)) (q (w 0x2e625ecc4410975 0x1c1a5edc4d71156 0x22ac2db8bdd9732 0x1d5a5efc49909ae) (w 0x2f541d38bdf01aa 0xb445ee4bdf968a 0x3543ab88ab0932 0x2f8632385aa97bb)))) (q (q (q (w 0x14fc4e58bdd0c4a 0x2f8e340832097bb 0xbbc383868114a5 0x189432882b305a2) (w 0x147c3ac4a538a7e 0xa9422a850d038a 0x1c1c15c80e30cda 0x2a3c2db862f0ea6)) (q (w 0x15c42be875b09fe 0x1a043af84d71156 0x91c2d6450d8e96 0xc0c39181890646) (w 0x1a04286865305de 0x294c2f2853f061a 0xc343a5450d97ba 0x17943af850d0c16))) (q (q (w 0x7c2286cbdd14a6 0x14343ab89df07fe 0x14365ef8b7717ba 0x277a529c5710c9d) (w 0x106c2e14b2b9656 0x1d4c3068bd697bf 0x22ac326857d151e 0x18dc29e8b2b0eae)) (q (w 0x187c4cc875b0b22 0x1c8a5f2c5310eb2 0x2f945d7875510ea 0x187c59588ab0eae) (w 0x1436286874d0a7a 0x15f44ef8bdb0ead 0x189416787070932 0x2cae4e585ab0be6)))))) (q (q (q (q (q (w 0x14345958bdd16ed 0x16c420687489657 0x1d5c0c88bd2881b 0x280c4c589f90a86) (w 0x2f2c2d386e907aa 0x1a045324543881a 0x277c38388ab0eae 0x150c2d6857d0b6e)) (q (w 0x1036286840d07aa 0x18922a1c5f30c99 0x10342f98651051e 0x1d52206c50d1656) (w 0x102419c450d86f6 0x2cae298875894cb 0x173c0658a8f15c5 0xbb25e9c555073a))) (q (q (w 0x151a574c4f915d2 0x188e31181f506e6 0x1d625eec49f0ea9 0x1d7447e858d149e) (w 0x225e1b9889697cb 0x73413d80091501 0x22c45bb81cf839e 0x13e42e685d50bd2)) (q (w 0x17245b486a897cf 0x7343a44b698196 0x17a45f5cb7717d3 0x2d0c5f38b690b9e) (w 0x2cc42bb857b09f2 0x2fb64d98339070a 0x2da62e68b690b9d 0x2da430f8bed0a3d)))) (q (q (q (w 0x29841c28b310aee 0xd5427c89b30672 0x2a9a5b4c34d06b2 0x82459886a9070a) (w 0xd341ac8b690442 0xce421486a8954f 0x2a9c2b28b430716 0x2a9e1a6835909f2)) (q (w 0x2ddc5b4c5390a3d 0xe14598857b17ce 0x179c2f483391686 0xd6427c8aa70b9a) (w 0x18f4391457b869a 0x3243aa81530c56 0x2a9e5c286a88c7b 0x175c2fe82950c79))) (q (q (w 0x2bf455380bf10aa 0xea41d185770ec6 0x2cc433b8567074e 0xcdc53083850eba) (w 0x147a05fc76109f2 0x22c45bb8535039e 0x2cc42b2888b0442 0x54c39141cf89f2)) (q (w 0x16245a8822d0456 0x18f63b1862b0ace 0x6f4102854712ed 0x2fc4d98338954f) (w 0xd541ac834d0af6 0x1d44266887c817f 0x1d543b08677017e 0x14d41ae875d17ca))))) (q (q (q (q (w 0x8440e6851f0d72 0x13c05f84f916ee 0xcdc57e457b8e9a 0x87c3c0838d0ca6) (w 0x9dc06188fb0af6 0x13e400280cb04e6 0x15ee0278559017e 0x194c2d7822316ed)) (q (w 0xc4c108487d8a6a 0x9ec43e8547037a 0x221c57e88550bda 0x1e041c683370732) (w 0xd4c1ad8af10ab2 0x2fc027857b0d52 0x194c57e457b89f2 0x1e041c68337110e))) (q (q (w 0x2fc27c857b05d6 0x10b2175c04f0ab2 0x1aa22bdc35d000a 0x15ea43ec35b0856) (w 0x175421e887d1486 0x13e42ac804f05d6 0x15e45f542eb817e 0x17342ea8afd051a)) (q (w 0xcd41a886b91522 0xbac5a1855d017e 0x9d44bb488789f2 0x151c31e874d061e) (w 0x28542ae8b7716b6 0x13e45a18339087a 0x290e3b087630cde 0x162429a8be90a3d)))) (q (q (q (w 0x17bc2258a43037a 0xd74213852f0b9a 0x1d541c68003009a 0x15745a188870672) (w 0xbae05f84f905d6 0x14bc2e685ef039d 0x13e419b843d084e 0x15dc22c8afc839f)) (q (w 0xc1ae81cf0672 0x13e41758b31017e 0x73c56f8afc8897 0x2cc427c835b10fa) (w 0x15dc57e41cf85d6 0x26cc27c83390af6 0x2cc405f844b039e 0x15ea0e7c36b05d6))) (q (q (w 0x179c05f887d06d6 0x22c410842eb839e 0x14e428f8027039a 0x112e0e784f916ee) (w 0x25dc01382770d51 0x6f4102861f0a3e 0x179c19c8b430896 0x13e42ea81cf0bd2)) (q (w 0xbb2175c2eb06d6 0x15ea225c5cf04de 0xd4c27c85cd1366 0x173c43e80cb0d52) (w 0x2fc27c82eb0b9a 0x15e445f890285d7 0x173c1378aeb16ee 0xd4e27c85e50ac6))))))))) (q (q (q (q (q (q (q (q (w 0x15742b28bd30b99 0x13e40e782eb0412 0x21f42f389b890fb 0x2bac5bb82091686) (w 0x13e40e782eb04de 0x22c45a189b890fb 0x13e42f385e904f6 0x73c17580090006)) (q (w 0x13e443e82ed10fa 0x8343a441cf839e 0xce41a88a9090fb 0x175405f85651686) (w 0x21f427c81cf087a 0x14cc19c40bf85d6 0xccc44541cf8ae6 0x17a42f681cf0a8e))) (q (q (w 0x2ddc13785cf087a 0x8341048b31146e 0x14940f68003009e 0xbae05f887109f2) (w 0x84406581d50d51 0x17a446585cd0b9e 0x1aa40ea821090fb 0x17342e780cb04e2)) (q (w 0x74c186821084e3 0x21c4293886c910f 0x1d843b1866f0bae 0x17b444388fb0e96) (w 0xbac0e0887d04e2 0x9c627c80bf0a4a 0x28da175c78d0d51 0x1494175800504ee)))) (q (q (q (w 0x2ddc102874885d7 0x13e429281ed04e2 0x2bea138c0bf10e2 0x157405f83530ae2) (w 0x9ea1a9c4f904e2 0x1e360e081d3061e 0xcd42fe85cf0e92 0x21c429281ed0a8e)) (q (w 0x2d0c2c481c1017e 0x13e4138855d06a6 0xce42f382ec90db 0x2d0c05f88710a6e) (w 0x18f243ec4f904e2 0x9d43a682eb009a 0x1e3421f875510fa 0x179c50a843d0b9a))) (q (q (w 0x70443685370672 0x21c43ae85890ce2 0x2d0c2ae80bf0a4a 0x1d8c27c82710aca) (w 0x26cc0e7427586a6 0x157405f887104ea 0x10f213ac4f904e2 0x2d6c0e78b7704e6)) (q (w 0x2fc438852503da 0x9d427c82710aba 0xcd42f383ae85d7 0x2bf429b833886a7) (w 0x17345bb857906a6 0x14940f680cb04e6 0x2d0c2ae80bf10e2 0xbac13a84f904e2))))) (q (q (q (q (w 0x2ddc2bc85fc84eb 0x7042f6858886a7 0x10f419c853706a6 0x2d0c17582750b9e) (w 0x14940f682710aba 0x2fe27c80bf10e2 0xf3a138c8e50cd9 0xbae1fd8275810e)) (q (w 0xd4e3a6862d0ec5 0x244c413867910a1 0x18f634088d4887f 0xa342e480cb04fd) (w 0x1e361d4806484ff 0x2caa436c3331481 0x21f63a588fb0c1e 0x269a458c0bf0ebd))) (q (q (w 0xe3c42f48bf8666 0x5b456548cb8666 0x1af635186bc91ab 0x22b437481910ead) (w 0x244e2f68a76915b 0x194a1c1cba70705 0xf743d949a78aee 0x12c45204a438f82)) (q (w 0x2b2e23089f09523 0xb8256fc4cf0f6d 0x17d453b4b2b8242 0x2d6e09787b696a3) (w 0x275a2fac5f50671 0x272c4a686510746 0x3d43b54bd386de 0xcdc2414be581de)))) (q (q (q (w 0x11345034be78666 0x79622d81e4940f 0x2f9222dc0870d25 0x19d459740f781ee) (w 0x2c260068b088d27 0x23ca1fac3f51681 0x19c43d348f38cde 0x2d062698b4e8f4f)) (q (w 0x2e325a7c4cb0d39 0x18ac55c4b8d899e 0x228626788a09573 0x2582281c4cd0a05) (w 0xdbc0b149618c12 0x26d626989b482c7 0xcb2368c4c70da1 0x19f445b432d835a))) (q (q (w 0x2c6e19b8b1a916f 0x2432262c4c50e8d 0x18bc24647478996 0x24363088684891b) (w 0x2912514c66f1451 0x1354082467d8cfa 0x291633a8640820b 0x137a5f2c4cb092d)) (q (w 0x133c09e4be98986 0x134e2698b88827b 0x2dea443c8870561 0x162c53d4b7b8cfe) (w 0x2e2633c84e094f7 0x19b25f5c4d50cd9 0x19ec1bf4bed8cde 0x260e302898286ff)))))) (q (q (q (q (q (w 0x25825c6c62b1719 0x131c45b44cb8996 0x123633b848c916f 0x28a243ac4c310e9) (w 0x164c52349618c4e 0x19f6263867c9453 0x41259ac4cd1669 0x1a0459741058b1e)) (q (w 0x29ee3148a7a965f 0x2c8a59cc6071671 0x1a0443b4b238d02 0x1a1c348807490ef) (w 0x10f42fe85ce80eb 0x1a4612d8ba28d0f 0x2a7a5f7c2fd1489 0x13e45704a9f8b1a))) (q (q (w 0x14640ee4ae190e2 0xe641c641dd804e 0x1fe41a0883c97e3 0x2fd61ee8b1097e7) (w 0x2fde1e7837717c9 0x2fe628f86b90a8d 0x15742ad804f0421 0xd3e047834e97f7)) (q (w 0x1faa5fec2950c49 0x2f921f0c6f707c2 0x2343544bff8836 0x2d0c2c44c018122) (w 0x343654c038aba 0x1492365c0070016 0x2d3c3fe4b7f96fe 0x2d22602c823101a)))) (q (q (q (w 0x16b21d4c5ab0752 0x128c4794c078aae 0x15fc2fb86c49813 0x303625889d09817) (w 0x1d1e09184a30e8d 0x1c005800d0369 0x304600681ae981f 0x304e42585d9108d)) (q (w 0x26b260ac0e3169d 0x128c3d34c1789d6 0x306e17e87a69833 0x174260ec5f70c9d) (w 0x6ac3204b47968e 0x16343ac41ab8926 0xcc61a08330983f 0x1d7c610c0bf0eb5))) (q (q (w 0xb1c1658c0e9847 0x1c1c4e68708984b 0x28242338ba7099e 0x27f6272871313fa) (w 0x22aa504c39b13a1 0x119c46f49fd93fa 0x30a62ec8bee984f 0x3a518ca310ca1)) (q (w 0x3e006800b000e 0x30ae00680070361 0x3400580070ee1 0x30b609087328ee3) (w 0x1892617c53112ed 0xdec4064c318bca 0x18dc1714c338fd6 0xb6631982d8986b))))) (q (q (q (q (w 0x1b7a616c12f1859 0x18bc3eb4c3786f6 0x183c41c4c398c66 0x3b406f87109877) (w 0x9a430582a2987b 0x34003877c987f 0x1040324c418016 0xa82020c155029e)) (q (w 0x4bc39140658c16 0x133c3a842a1824a 0x48c3964c43899a 0x1d3407087cc988b) (w 0x3843da4c478e1a 0x1bda624cc3d0e16 0x1b0a625c17502f2 0x3136005800d000e))) (q (q (w 0xa92627c3fd0b61 0x5dc1904c5181da 0x17cc48b4c538572 0x106c4f44c558c7a) (w 0x182c308880693d3 0x98e0f7826298af 0x316633f867b1091 0x1d6262dc00904f5)) (q (w 0x121262ec71702ee 0x16541e04c5f8886 0x162c40243c18682 0x2d5c2bf8c619006) (w 0x319624c815098c7 0x27ca4d5c6811355 0x19c4504c679372 0x201c4a1892c98d3)))) (q (q (q (w 0x1a662eb8698925b 0x1b7a4a1c1d515e5 0x13e44004af386ee 0x31b63078c5718d7) (w 0x254a637c06707a1 0x1a7c0d340818102 0x81448141a78d12 0x254e0e086868d3f)) (q (w 0x190230ac6150641 0x1a0a30ac6150cc2 0x91c3494c718256 0xb8c09787fa98e7) (w 0x2d3263ac2f70c5a 0x14c43124c778b1a 0x31ee123899098f3 0x31f640488ed1465))) (q (q (w 0x13e45b4c1cd16d1 0xbdc33a832098ff 0x1ed462987109903 0x7ec63a87529907) (w 0x321622185fc98eb 0x2a7263acc750f99 0xf4254ec8cf0cea 0xd8e1b189d516a6)) (q (w 0xfe4557833518cd 0x1fec20a8a6296a7 0x2d4c1bb85550baa 0x1ff41fc8af706c6) (w 0x19ac31689371186 0x159c4bd85ce8cd7 0x19d4316890309f2 0x15545a94a6385ee))))))) (q (q (q (q (q (q (w 0x9c41fc8af706c6 0xbdc3a983bd0ffa 0x19ac2e7862d0cea 0xd8a5a9c75314c6) (w 0x19d431683f9131e 0xef43fe827105ee 0x18b433a82f70ea6 0x298c3358b530bae)) (q (w 0x254c60143638ea6 0x20044678c768cd7 0xd8c402866b09f2 0x277a1b1c63b11da) (w 0x230c3fe83f915ee 0x20042c68805126e 0x254e1c285608cd7 0x1c442db8a638ae6))) (q (q (w 0x24dc402866b0572 0x1d4c54e88010b1a 0x25ec176466b9006 0x19ac48184f90ace) (w 0x19d431687b506c6 0x263a1b1c80305ee 0x31b4176855d0bae 0x18b43da8363114e)) (q (w 0xbb640182f70cea 0x18b41b1cb070ff5 0x201c134866b85ee 0x21dc24f87fa926f) (w 0x263e23e87fc90ef 0xb8249bc9370f69 0x24b40acc9a102b2 0x315c17b86750c5a)))) (q (q (q (w 0x1d4a496c80704d2 0xbaa176c2ed126e 0x1bcc5e683f91652 0x5ac0bf817b0ffa) (w 0x2c1e11d83ce926f 0x164c3f389371901 0x162c40285911002 0x1dd25a9c63b0a92)) (q (w 0x7e42d8858104b2 0x17a42f38b251316 0xacc4768c791222 0x201440087e716a6) (w 0x18ec2c585910b26 0x93c3794b258a92 0x20043078a9c96a7 0x2a763a98b250f6a))) (q (q (w 0xef633a83bd0ff9 0x2c9637986a70e61 0x5dc0bd81710e22 0x1d4c17b83bd1902) (w 0x21de0bf8876877b 0x22240438b530645 0x145423b86d10fce 0x25ec0bf85cf0c4a)) (q (w 0x1ff443b88050ad2 0xbdc33a862d1156 0x11f415c87110566 0xef447682b90e22) (w 0xbb43a987b5153a 0x176c3608420877b 0x4bc2df85c30d2e 0x2dac17081fd024e))))) (q (q (q (q (w 0xad4210c2f70c5a 0x1644278892d056e 0x1d4c3b987ff1002 0x1ed4403826918ae) (w 0x70411b89588bb7 0x244463c851f05ae 0x24dc64082b311da 0x162c2c988050fce)) (q (w 0x14242a484ff0c76 0x19b413481588d2f 0x1d4c17b86750c5a 0x5663da880718ae) (w 0x3a4153801502bd 0x7fc0fe8127065a 0x2dac170842102fe 0x1dcc3ff88ab0ffa))) (q (q (w 0x11f413482f70c5a 0xadc15a82b90e22 0x176c34b815911da 0xbb41de880718ae) (w 0x1d4c3e687b518ea 0x5c459287fc802b 0x5dc388817f02f6 0x175421e842c82b3)) (q (w 0xef615d8c8085db 0x1cc200ac3170029 0x19c450744219656 0x176e17c8c18885b) (w 0x1d4a34bc58f1009 0x1f3400a82650cd6 0x19ae0748682802b 0x5243bc3ed1481)))) (q (q (q (w 0x229c3364015862e 0x24de43c87fa925b 0x1dd2432c4c910c9 0x20124bdc305060e) (w 0x23b41278c310a7e 0x283e19083230566 0x2eba54ec5351751 0x2c962bf865316e2)) (q (w 0x200c40085790d3d 0x2c94402858b0b1a 0x26ae12389aa8d3f 0x2e7c32883a70b6d) (w 0x26ac19288ed0bca 0x1a0400a880b048e 0x1bcc33f8a0e9357 0x25ec12c8257100a))) (q (q (w 0x26ac3fe4a0f85de 0x17b432889ab8966 0x202c12a82590eea 0x179454b4b53802a) (w 0x26ac33f82470ca2 0x202c5078b53100a 0x19fc4be49ab802a 0x200c2bb8a40941f)) (q (w 0x13e435c4a978c6e 0x271c5a9c801039a 0x24b24e3c5770672 0x2642496c67f173e) (w 0x30c440489918cf6 0x17b4123864d0b4a 0x2246448880496d7 0x1ff460cc6810645)))))) (q (q (q (q (q (w 0x25f2636c2f518cf 0xe842d74c758bca 0x13ec2db85711332 0x30c42f289010a62) (w 0xc8463bc2b311da 0x17942b78808990f 0x1ff438887b50bae 0x23564c288d48adf)) (q (w 0x20145d485911005 0x7340f688010b1a 0x322632e8320930b 0x201429c858d1001) (w 0xacc4768c771862 0x2eba63bc97b1912 0x17943288c8b88fe 0x31de63b8c8911da))) (q (q (w 0x16442d88a2d1001 0x15c419c88030a82 0x2d4c57f4c898afa 0x20142c5858d1006) (w 0x17b43ba89851912 0x2bfe32886530bd6 0x200a646c02f0155 0x20142c5858d16a6)) (q (w 0x17b4323877516e2 0x2d4c5ce85d096a7 0x12645d787fb025e 0x31dc177869f15fe) (w 0x27e434b469f8cc6 0x237427687e708ea 0x1a7c3fe84b3033a 0xbbc5f187fc8d2f)))) (q (q (q (w 0x13b41d18a408d3f 0x1a7e326869f033a 0x1a7c2f28a331011 0x15dc27d469f85de) (w 0x29d429c85b715ff 0xacc47689011862 0x2e7234fc97b0d3e 0x17443fe8639025e)) (q (w 0x126432484b30ff6 0x19b2324c7530d3e 0x271c3ba469f8cf6 0x200c2b88b57100a) (w 0x19ec455869f0c6e 0x237454b82708d3f 0x23b433d869f033a 0x17ac2f68809114e))) (q (q (w 0x194432985d70bca 0x2dc4496880484e3 0x18e40978b470c8e 0x12645d787fb119e) (w 0x26ac34b864904e2 0x5440587530f9a 0x191e33f832484e3 0x9c4324cc49126d)) (q (w 0x1cc2138c7530f9a 0x224234bc7cd18da 0x1ed4184828f16d6 0x91c3e6873105ea) (w 0x179463e469f8f4a 0x202c34f86510f4b 0x9c439882f5002a 0x31ac401469f8f9a))))) (q (q (q (q (w 0x321a448c58b0b1a 0x1f9a496c7fd0d02 0x16dc368839d10d2 0x2014507824f0de6) (w 0x1ff43268697125a 0x54405873105ea 0x1ff43408c750f9a 0x54405873105ea)) (q (w 0xbd44be46978f9a 0x19ec13887cd0e62 0x1a7c34b847d1012 0x233c559469784e2) (w 0x12642e884150ff6 0x5440586970f4a 0x1f34138873105ea 0x1a7e5e984ec8d2f))) (q (q (w 0x1cc4388812111a9 0x1f3413886970ea6 0x91c63346978f6a 0x235623e88088f4b) (w 0x1e94191892d8cf6 0x10d42f147a5848e 0x162c5ab8802886b 0x147c0f989110eea)) (q (w 0x13bc0e2850b1002 0xb9401d815c8a17 0x394074832d0256 0x315c2df850b054e) (w 0x4ae40382690c66 0xcb612a8b5718c1 0x19442eb85f30255 0x1ed419288ed056e)))) (q (q (q (w 0xbcc17782471016 0x1ff434088ab05e2 0x22ac3fe86810cda 0x1ed4403863318ae) (w 0x9645c787748257 0x163c2c988051006 0x315c336432d865a 0x24b4285c8070c66)) (q (w 0x23743f388e5065a 0x202c3da812b033a 0x67446e412b8ea6 0x1ff2196c8ab11ca) (w 0x178e340867b11aa 0xd8a095c12b0f49 0x1ed440382690c66 0x167430c43638f9a))) (q (q (w 0x197440488ed064a 0x640f081a68b3b 0xbcc13486d51342 0x15c4401859105e2) (w 0x23b42ce8325100a 0x315c3b987ff1012 0x194c32e87b5100e 0x6617786510bae)) (q (w 0x20142c58b0d1005 0x17c43ba89851912 0x194c63180190be6 0x1f341b182ef0ca2) (w 0x1ed200cc0151016 0xcb43e685e30a16 0x16da0d3c0151016 0x178c285459d8afa)))))))) (q (q (q (q (q (q (q (w 0x1f34196812b0032 0x1d4c00a880b0f6a 0x2cac3a940198d2e 0x1ed440382690c66) (w 0xbd4595412b85ea 0x18cc3a980190e62 0x1ed434b880704d2 0x19744be40198f9a)) (q (w 0x201444885cc865b 0xc1413d859d0196 0xcb42f28a750ca2 0x108400a880b06c6) (w 0x9943a987cd0cc6 0x14e457f432d8032 0x32c61885b70b9a 0xc144bd827b05a2))) (q (q (w 0x25f42f28a750ca2 0x64196880b034e 0x8ac4f341a7802a 0x25f42f28a750ca2) (w 0x202c0d387310256 0x178c3e680150032 0x195c0cd878c8257 0x704146814f02a6)) (q (w 0x9f400480c7017a 0x8b43c641a78502 0x53c0a9819b045b 0x287400480c7017a) (w 0x194432985c704fe 0xbbc17a8731034e 0x202c3e680190256 0x1a5c4034019802a)))) (q (q (q (w 0x1ed43e6826504d2 0x320c32d82a28257 0x1ed43a98c490572 0x315c4d041a78e22) (w 0x67c1164281900e 0x2f40a781530ade 0x9fc50e8009018e 0x9c432886530b8e)) (q (w 0xbd439882ef1016 0x540958019034e 0x312415c82810f9a 0x1ed43e680190e22) (w 0x263c47640198ea6 0x91c191831d0d02 0x22ac26e87fc834f 0xc84476849908fa))) (q (q (w 0x12ac29e8ba2845b 0x1ff4404880511be 0x8b4340867b0cfe 0xec17241a7834e) (w 0x57407280e90d06 0x8b6097863902b6 0x1ffc3f082b70d12 0x3232138c7b50ee6)) (q (w 0x1bcc402819b0812 0x19c344824b049a 0x1ffc3f0815d045a 0xc94123812f0ee6) (w 0x1fec3fe868104e2 0xbc43988baf0966 0x1ed40d382f305ea 0x6432488cf0ea6))))) (q (q (q (q (w 0x5440587cd0256 0x563a981590ea6 0x5200cc4730a75 0x175c4cc4015862e) (w 0x13b423a84068257 0x8b62f28650834f 0x251c126c3a70671 0x295429d82718b5e)) (q (w 0x1e6a140c40b04ff 0x49c6384015802a 0xc7644b8338824f 0x277a196c0e50cd5) (w 0x12c44ef436396be 0xce2285c4ed0843 0x17c44c5456f8afa 0x16762b881f91446))) (q (q (w 0xd1c2df84350b85 0x1a24347869b0dba 0x158e27c8562886b 0x2ebc2f1ca2d1351) (w 0x19ae065827a8c93 0x16ba34bc5eb0ca1 0x102c276469b8ae2 0x12cc32946dd8332)) (q (w 0x1c4662487528de7 0x16c2138c44104e1 0x4bc0d5473187f2 0x520d5c62d093e) (w 0x239c0d547738626 0x15820d5c62d025e 0x1e6a3bac21d044e 0x160453447738ee6)))) (q (q (q (w 0x29923c6c5af0b62 0x1e363c687a58806 0x1f36149828f0c9d 0x2eba3f0c5ff100d) (w 0x1f9e618822d06e6 0x26a2401c4f90785 0x10242d848918812 0x17cc2c248d58a66)) (q (w 0x22464488bb08b0b 0xf12472c9210b5d 0x25d44d648e78a62 0x69e0d081a691db) (w 0x244625689f90a15 0x248639f85d90e85 0x227e44f89411069 0x1fd2496c2bb0641))) (q (q (w 0x204a49bc8410b26 0x21324bac6290c56 0x20624bdc6030c12 0x1eda4bec851093e) (w 0x14d462749858dc6 0x26ae1258324931f 0x248c3ae80bf183d 0x279e20d8b40938f)) (q (w 0x249a507c6d70f8d 0x2aaa516c929017e 0x88c5e84a658c22 0x162c40a4a698456) (w 0x164c2c587f2952f 0x1ef429887c09557 0x1bc41ee86fc95ff 0x14e429149af935e)))))) (q (q (q (q (q (w 0x184430687bc961b 0x2d1e15c8a189657 0x189422083730905 0x14fc12f85b08907) (w 0x1b443e04b5387fa 0x1a843854b6b8f66 0x38c38346a1930e 0x1f1a5cec44d1892)) (q (w 0x2c6154bb1930a 0x307e2f2885497c7 0x21024a9c57712a5 0x156a615c6310c6a) (w 0x1b5c3dc4c619602 0x319e31a881e98c7 0x31ae38082bb0dd9 0x150619c85410b61))) (q (q (w 0x2fa2636cb350eb5 0x127c37a4be9893e 0x2f743b14c718e06 0x1cf417e884a97bb) (w 0x1cf4091881498eb 0x1b4e34186d298ef 0x31f63a5892d0ec1 0x23ca641c6810ff9)) (q (w 0x48436b4c8785fa 0x3236316881a9913 0x1d02647c1e70b59 0x1b5a648c72b0c0a) (w 0x3b43db4c9382fe 0x13fc28f47fb8ff6 0x325e0338970992b 0x127426f83950929)))) (q (q (q (w 0x204c3178816872b 0x1740a8462f9856 0x32661468b089857 0x1eba64dc2ef045d) (w 0x17c0a64c9d825e 0x30ae1838c2a993f 0x32860688305029d 0x16c2646c6391919)) (q (w 0x97c4c74ca38a6a 0x6240c886e6931f 0x25ec3f08808994b 0x125420c84928fc3) (w 0x206c31a88448833 0x18d440a449392ea 0x18ac40a4975907e 0x15a43f9497b9096))) (q (q (w 0x272c0a64ca78fe2 0x1ecc15d87f69953 0x229415d86ca9957 0x200430787b4995b) (w 0x3436447b59656 0x1892364c00b000e 0x1d62595c2d10a72 0x1b1a657c7610c02)) (q (w 0x32c60058007001a 0x2f7a659c1890e5d 0x127c4094cb584d2 0x91c18f4cb7908a) (w 0x32e62be81f8863f 0x7cc65dc21d17c5 0x1d7c305874a997b 0x182c30387bc997f))))) (q (q (q (q (w 0x330461d87c29983 0x2c2400682ec9877 0x3316454866c9987 0x331e40c86050f6d) (w 0x33263ad86370e99 0x1f5a665cb0905d9 0x18a43ef4ccd8c5a 0x10e42404ccf8c6e)) (q (w 0x1f7c45087628903 0x1f1c302885099a3 0x3356319875e99a7 0x1d52468cc8d11a1) (w 0x213a646c74d0c72 0x1f6a66bc6330c5a 0x335e66b87df0c4e 0x33663d786050fb9))) (q (q (w 0x1f6a66dc18f0e35 0x205a66ec6310c72 0x337666e87cf0c66 0x337e0bf818f0e0d) (w 0x338638986390e19 0x338e3e086051091 0x3396385860f0e2d 0x339e3db86390f5d)) (q (w 0x332e0068c0f1995 0x3400580070ef1 0x259e31a896699d3 0x6360be818d0e0d) (w 0x63437481790dc9 0x20143018848831b 0x1fe4653864299d7 0x33366678ccc994f)))) (q (q (q (w 0x2112676cb091201 0x206a666cccf199a 0x4bc40d4ccf99a2 0xe742d74cd18fbe) (w 0x12e2677cb3d11b6 0x18043ee4cf18742 0xcdc2434cf38faa 0x17fc3008838890f)) (q (w 0x33de303884c99eb 0x20ea67cc35515f5 0x304267accf519ee 0x1fa2608c00b000e) (w 0x222267bc7cb0c72 0x2e943e74cfb86aa 0x33f6300867c974b 0x284267fc6d10ea1))) (q (q (w 0x1c3a680c02508ba 0x9c0ed4d0387ba 0x34163d3875c804f 0x341e52588790e65) (w 0x2e72600c0931801 0x13441e04b9d8532 0x132626489888783 0x31424c4c6351451)) (q (w 0x131c53f4a298c22 0x10b6261842c898f 0x302a53fc4ab15b1 0x18c44f44ad98382) (w 0x302e3188cb493d3 0x29b2628c6790c35 0x130c34e4a6d8986 0x185632d86148d3b))))))) (q (q (q (q (w 0x6aa20cc6310831 0x134419841ab8986 0x130e33f85128663 0x259a263c679098d) (w 0x17ac53f44d1899a 0x259e30889e88a27 0x1e324f4c6111815 0x5cc536478d84ba)) (q (w 0x29b61838b2482e7 0x6aa20cc4cd0831 0x183419841ab8ce6 0x29fe19a8bb88663) (w 0x1c32592c22117c5 0x1bd25dcc7190c6e 0x1212605c6ef0c72 0xbe46044cb594aa))) (q (q (w 0x3026092874285f3 0x34263e784a30e59 0x1c1a685c1750dcd 0x5b43a14a4d949a) (w 0x5b439e4d0d8ec6 0x5b46854d0f8eba 0x11d429d4d0b949a 0x27fc0818cb49a23)) (q (w 0x340d78b7e8207 0x1fca4ffc0070016 0x215e42b88370b2a 0x2dfe42085911071) (w 0x344e42285911079 0x345640e85950fd5 0x1be268bc5950ff1 0x134a68cc06f0b2a)))) (q (q (q (w 0x1c0c39087f900de 0x1f5268dc80b0ec6 0x1cea68ec7d70b22 0x204a68fc7390b22) (w 0x1c6a690c8110b22 0x1b443e54d0f9a1e 0x31c61f48c709a47 0xf3a216c42d0ddd)) (q (w 0x207211ac561046a 0x123c5594d259102 0x10044e8448f85c2 0x349e50a8afc8803) (w 0x20f2694c5930fdd 0x18e44084d179a2e 0x6043744d2b8faa 0x6066858a4d0e46))) (w 0x29363ec858d0fa9 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053941280395296874),(10,117660227911766),(12,1121528813467697312),(17,116009685147786),(19,1035937327380496551),(24,1425502),(25,900811744359817350),(32,544755279439118145865691332752),(49,797222905616375946),(50,517946396499173414),(53,133605763907758),(58,193138594659002634868287946758),(64,1040445877024596103),(68,4722929497701635309659),(74,136904298864847),(76,13761568335255637671942),(78,12214722614),(89,136905372737745),(93,8117414157133615882380),(95,1094503917570736158),(98,1053955574717079606),(103,936862535235526815),(106,139104932864221),(117,47830836396057),(123,716156463526002742),(126,76473708765686172778922184),(127,1121523315976560841),(129,614088989947994790009343574168),(130,508950193568473105),(131,9297942725254804078624),(147,117570471193471488694116358),(149,1139543212648267893),(158,517963990765395993),(172,117653515804703),(177,139104395845833),(179,1139547610023592096),(185,436899193714614294),(192,711654513233231905),(198,711652313672720417),(211,123709823328401),(213,73446855664506345412321311),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,95117554827398),(221,99515601338502),(225,194621209362531),(228,807172572689305748030863556680),(231,8892398125847945208020),(235,4722929499347479691289),(236,819750800968704134),(237,1035923583082487942),(238,128106460790951),(239,563017027590438954),(242,1728663),(245,76171514199766513923891408),(248,9335174030110165172429),(252,1121528814205984976),(256,1342104577746755594),(257,1342130966025822218),(259,76171182131347189529133243),(261,1062978718233223343),(264,837765199746654346),(265,1053944578930204810),(266,1053944579064422538),(278,1139547611231649980),(282,71335294263840300300902575),(294,130306960687304),(296,277328793864097631546246447120),(305,1080965627274182828),(310,13429788193594314162220),(312,132505983910064),(314,936862535503962257),(317,837769598330101906),(318,1089973376620331187),(319,1085491219214500000),(320,1085491217066885265),(322,7545363418564829420328417107804242),(323,136354475983053),(336,711654509138894875),(342,8892375600151817486536),(363,138554908754100),(364,517946946456313882),(366,8855220860889174835232),(373,1013423729169260689),(374,1094498968627724434),(380,4612231017210325721117),(398,1094503917571178700),(399,97315369484344),(406,117570471175457090184601610),(408,18943730260034305006467365772215205922),(414,968389381894381703),(419,194620672491619),(420,6693467548053696636604553487810630),(423,1085481323139948679),(425,1135009371282956318),(431,9298244509318174605513),(433,136904298438801),(440,1067481219825541326),(444,121510196502728),(447,8892393607397393236000),(448,12175328513094859710474),(449,616566985499175923570521514184),(458,316949525873647335261576888346),(468,9298244509318241714317),(471,74962367014719950362837190),(478,563016477834666016),(480,463918595744325646),(481,1139544311555612853),(482,1121528814138884321),(496,8265069165717538734161),(506,1121528814205788361),(512,123709488242833),(515,123709286916241),(518,9335174030106943537182),(521,36875705900513246224801823),(523,968388832742547601),(524,2332724720236450689190755142156294),(528,136904298963101),(529,12470512451469814947858),(530,8634044614779057307849),(534,460557220555862567430465732640),(538,11327998198126752551818059643479550248442963230754),(542,133605831123122),(543,138555109933185),(549,9187577560622870315189),(557,113809252556943),(576,1117015867253219528),(577,75264635291046463315312792),(579,1117015866649149592),(580,1117006520397512823),(582,4612231017211802509404),(583,40546382799059404216483635499561623578),(585,16913350779),(594,1044962120431968431),(595,100067437764751),(596,138553498763357),(606,138553499295900),(607,508960090515308561),(609,20771662187726601369143032175787474978),(610,436896997308817433),(611,544988886527975456),(612,436881601528569878),(613,63228026216518),(616,481935743771074586),(617,391830761847857166),(625,508960090381090833),(633,53199119357155448965939336),(634,68723436617776),(635,436879402505281550),(637,15705358563),(638,16242229475),(639,16242262243),(641,517970588104056911),(642,9334975834338937225364),(645,1121520016233332893),(646,711627570298839070),(648,932356186829086859),(649,76473524289237686672859340),(661,76171477315286115515269330),(662,1085494518957662409),(663,1139544311555875029),(669,1085491220020101280),(672,8892285521011907362985),(673,1139547610761887925),(674,623996742093032377856596467912),(678,8744779075131332714570),(687,8670987641972487217325),(689,9335174031210683621558),(693,1085491220020125856),(695,1139543212782420168),(701,7896161342680993431751),(706,76473745650166568704188588),(707,8634008583232654786698),(715,14462751817976563679310),(718,9335174030111171993807),(731,16711778457),(741,6715331001493094449206),(749,4612194984015260246045),(750,9298240006267967611082),(752,6510215199),(753,1085497268072161446),(762,1139545409590984885),(763,9150688575525389566132),(778,4612231019409416093728),(785,16108036281),(791,16242262139),(798,16913268865),(802,1013430876330262673),(803,62126165458976),(804,76473450484245343788908701),(821,950361788171845811),(830,549504033309335631),(833,14351864145614343323654),(834,4722911483303528161305),(835,9298276039463032750258),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,8892375602350840471697),(841,68723436552224),(842,262473513392650549699564290058),(843,1139544311153205436),(844,133605830336563),(845,1139543212648169648),(846,517967289569173526),(847,1139534415548350624),(848,136351656902713),(849,3350827),(850,76473745650166570851860680),(851,123705595469969),(852,711649014735487006),(853,2028448957264014187361744988487686),(854,3187015),(855,14647165200672710262850),(856,3219811),(857,563016481458577449),(858,15052993570294320398402),(859,3318091),(860,127008761258150),(861,34458149440711615975153682),(862,2711851),(865,1035908187906162790),(866,1139544862318100653),(867,1080944184179867760),(868,810742502202245148),(869,1116991675178483832),(872,62128917176352),(873,13466420430076284846086),(874,66524144877606),(875,391843406298734618),(876,8892389116998885998797),(877,1094503917571096746),(878,1085491220019667089),(879,414381198463688735),(880,436892596644823057),(881,68725987041312),(885,1044962122311000233),(889,1139540463197847709),(904,7896026205551489368087),(915,47833453879327),(920,1085495068646301872),(931,4612203982418153299997),(946,76473745663681218024734920),(947,563016476022513689),(949,819735405792378934),(951,837749804301860922),(952,927840490828922958),(953,14362820694),(954,129206173704365),(956,80273610948698),(958,1008886590141939808),(960,8966180598543021744334),(962,1053960524265021641),(964,1139543212648112304),(966,1121528812594897041),(968,1135006073687965820),(970,70729872118832601561677962),(976,576514084456497184),(977,837769594638655542),(978,132505379938449),(979,563012083009683516),(986,126458199982199),(998,139104060121269),(1008,136355683942519),(1011,9335174031207529119901),(1021,963870381855465495),(1025,9335147005214604058805),(1065,123709890822301),(1066,1099011914909532372),(1067,131956832059503),(1068,1035906536960811024),(1069,531485236149411875),(1070,14228791499),(1071,113813011112078),(1072,132506990543049),(1073,131956831797359),(1074,3579078210303484485654),(1075,1058459725644046478),(1076,932357836364963985),(1077,508958988453543953),(1078,15101141145),(1079,8264979067335235330075),(1080,1094503917638443206),(1081,14430077081),(1082,6510305309),(1083,123709085573273),(1084,409860003831472150),(1085,1035930175721955355),(1086,8892380082307343507486),(1087,4722915986902954598494),(1088,4722915988552222040158),(1089,1139543210634641553),(1090,4722884457306845331515),(1091,571983915489858026226276548746),(1092,116562125701262),(1093,76171292834334579537576138),(1094,116562259992721),(1095,1058459725644292241),(1096,76473450484245341574242449),(1097,3579078225698459410463),(1098,1080949679992578107),(1099,133606435250377),(1100,508960090515251217),(1101,15704998011),(1102,136354878636151),(1103,131957100691567),(1104,409860003831472142),(1105,436899195593678862),(1106,819754099772031030),(1107,136353804632183),(1108,136354878374007),(1109,1835103),(1110,123155906691105),(1111,7637848342013284106256),(1112,1058472916629209118),(1113,72846488530935822467858632),(1114,9298276039463032791218),(1115,508960090381475872),(1116,3468235601431167705102),(1117,563003285842771994),(1118,837771247731761298),(1119,9298244509316563935374),(1120,576529475740041248),(1121,563003283695140895),(1122,1139543212648366288),(1123,1040449725315334286),(1124,1139547611231568050),(1125,1053956125748215946),(1126,123155906568222),(1127,14362591327),(1128,16912957563),(1129,123157785616442),(1130,1085494517279621265),(1131,15033442394),(1132,563016477834674208),(1133,1040449725382910154),(1134,1139534414675706009),(1135,139103322218696),(1136,14362984543),(1137,1013426478418354376),(1138,8892389106002628772016),(1139,1121528814138876129),(1140,1117005969500332110),(1141,963870386419589150),(1142,4665484110048478461772392387403874),(1143,1117015865104793657),(1144,68008792688825782694953014),(1145,563016481593065532),(1146,14315123807345938333762),(1147,1117010365936230430),(1148,123707273191543),(1149,1116992773750186014),(1150,1080977170870689822),(1151,1117015865104982112),(1152,1139547611231699122),(1153,1094504467595583658),(1154,1139543211977187537),(1155,1134993976173994014),(1156,136350046101534),(1157,968388282987126926),(1158,4722911482202070376473),(1159,136353804197974),(1160,9187564039927443488925),(1161,1139544311152943261),(1162,1139543210836205744),(1163,16644833409),(1164,1085494517078286505),(1165,927841586246377526),(1166,16309305557),(1167,1085497266528559277),(1168,9298248970029465772060),(1169,1080992564033478686),(1170,1044962120432017583),(1171,1035941174596984862),(1172,1053955573106466846),(1173,138548934582331),(1174,576527276783886368),(1175,1035930179346415677),(1176,1044962122311327951),(1177,136350046027871),(1178,544755278406032920444406988938),(1179,1089999766509469807),(1180,563014831990120539),(1181,1085495067505434797),(1182,132505111175335),(1183,9150670557827942441133),(1184,131957099716711),(1185,1040455772629491847),(1186,8486340030308973068315),(1187,16174882992),(1188,8855446075509857976462),(1189,131957100232815),(1190,1139540462124204220),(1191,129206173802669),(1192,563010982826958928),(1193,1139539912234213546),(1194,68723235094557),(1195,1135037413930442924),(1196,9298244509318241452204),(1197,136351858475181),(1198,833263249520951440),(1199,9335169527061703000269),(1200,563016481593213022),(1201,113812742193233),(1202,544997684231790648),(1203,4280162589091381600311),(1204,4353949547791886106646),(1205,1135043461982617789),(1206,2028404384168011861222355525255174),(1207,9298275992726473170974),(1208,409845160357371918),(1209,1117021357562339383),(1210,131957099815024),(1211,8560329705972183711912),(1212,12215115830),(1213,138554572234864),(1214,1135043453593067613),(1215,1139544862318362829),(1216,626468994618876578685910794322),(1217,69823804902845401987997718),(1218,819723858168168480),(1219,136349642858551),(1220,481939042305957930),(1221,132505379938511),(1222,129207784136843),(1223,1085494517682217105),(1224,66524144861216),(1225,1139543212648317098),(1226,576493191654801437),(1227,563016481593237607),(1228,1139544862318485724),(1229,136355885498548),(1230,4353683833214512390169),(1231,4464643520833666670617),(1232,4353949547791953354774),(1233,139104060407989),(1234,8744306190573187645514),(1235,1139539913106628796),(1236,1085497268072218825),(1237,576491541380726801),(1238,1035945575999725770),(1239,1080977169931051089),(1240,9298248997517256466510),(1241,133606435250389),(1242,391843406298734606),(1243,12214255646),(1244,14228750535),(1245,1040445877025054862),(1246,1040449725315375251),(1247,14161641672),(1248,1040449725315760270),(1249,114363102093451),(1250,968390482010407111),(1251,1094506661450473502),(1252,14832730312),(1253,1810641),(1254,936862535503962271),(1255,1085485721589465289),(1256,15101255884),(1257,73450730012249808406995078),(1258,9150670557827942711496),(1259,16443343048),(1260,851282596235452572),(1261,968389382498336903),(1262,1013430876397363357),(1263,16711950540),(1264,37783433413511580656353362),(1265,98416425255046),(1266,4722929499351439794280),(1267,517963990765592607),(1268,4243192539750297198647),(1269,9335137998015013961932),(1270,833265998635532440),(1271,8375371309099063795786),(1272,123709286916303),(1273,1085491219147604166),(1274,136355885326525),(1275,136353267253343),(1276,132506252378321),(1277,113261912252470),(1278,121506236194840),(1279,69823804974949733592563880),(1280,123709823721632),(1281,16980476117),(1282,4722897968105995878459),(1283,778327),(1284,123709890945227),(1285,626470506182420868841535291536),(1286,1008927826257715356),(1287,76169041809058652980764698),(1288,117661570228358),(1289,7637843847213575487627),(1290,133605831188693),(1291,576493191117905937),(1292,67623992098848),(1293,67626475421728),(1294,8966135548799832473746),(1295,752166012648308758),(1296,1139544860908757171),(1297,139104597410001),(1298,391830761847865369),(1299,563017027590438938),(1300,391843957598109727),(1301,4612109407376003186762),(1302,1094487969752801310),(1303,1099011915513651410),(1304,139104597278893),(1305,66524480471072),(1306,103911969456160),(1307,8523413684433464967302),(1308,563012083009732682),(1309,1121528813870252208),(1310,3468402267055859392543),(1311,139104396075209),(1312,15101165721),(1313,8855364996965891448886),(1314,563017031415988284),(1315,36876296263881448235851818),(1316,355801964828901393),(1317,3468253615829677219862),(1318,1080990366889271354),(1319,1040449725517127830),(1320,53332622934048),(1321,1139544862318485692),(1322,123709354016928),(1323,8375371313497647243314),(1324,4058765631409378418702),(1325,1139539913509298381),(1326,936862535235395729),(1327,66528239034471),(1328,1085496717980852429),(1329,1085496716705767594),(1330,391843957598208031),(1331,133604756594739),(1332,1121528813870096557),(1333,9003105606938620502163),(1334,1139543208688459933),(1335,33249039131134402605867025),(1336,3468343687822224572433),(1337,37782879889577884168896591),(1338,1139547611231781084),(1339,1139544860908757149),(1340,623996742093032377856596476104),(1341,563014832191529054),(1342,1085494518957400233),(1343,1008923428546789520),(1344,8670987639222433071242),(1345,83569394008097),(1346,968391031765778567),(1347,995365892903387168),(1348,8154037403460842537039),(1349,16242073746),(1350,127007083511974),(1351,16711868620),(1352,123709890470041),(1353,1040455773166624934),(1354,851282596369686674),(1355,131948845293658),(1356,851275998628765834),(1357,1085489020191482032),(1358,9335137998015349260457),(1359,544997684231815238),(1360,69823804979453883109982342),(1361,130306356682952),(1362,1044962122311319758),(1363,5030631863957386563715866889134251),(1364,9335151502765642449052),(1365,131955220668523),(1366,118211661652110),(1367,8486466158589753508040),(1368,1062978719843991756),(1369,3468402267056396263453),(1370,4722915982504236924983),(1371,3468402267055859392541),(1372,562999985160208413),(1373,1139539913106604205),(1374,1044962121573064870),(1375,576514084926357529),(1376,76171514199766512380248265),(1377,4612235507613666000927),(1378,114363102478471),(1379,9298244509318241714379),(1380,4722875442960161013839),(1381,123709488242895),(1382,69521130771167260804972683),(1383,127008760782983),(1384,132505379897520),(1385,563016477633151005),(1386,1121529911972389045),(1387,3357699264821437128733),(1388,9335169527061702738093),(1389,3357699267022003896351),(1390,579425459516329135913662243016),(1391,100061933912095),(1392,73450914556265487358607560),(1393,14363025554),(1394,70730646913614396473835720),(1395,1044962120431968425),(1396,9187577560622870356153),(1397,1121523315976364201),(1398,1121529913046130869),(1399,1121528813870399654),(1400,8560329705974331457736),(1401,914281307998478367),(1402,1139544312227045589),(1403,8671005660219488985293),(1404,71032878418060948539039944),(1405,1117024664487215302),(1406,9298276039463033012434),(1407,9187527987483609186358),(1408,1058462474557808840),(1409,1139544861982859464),(1410,851278747542053002),(1411,936862535503978671),(1412,98968060395688),(1413,576490992094674969),(1414,1121523314097201318),(1415,68723436568602),(1416,576514083986726944),(1417,576529478290464800),(1418,436866758121570326),(1419,8892393620597372199057),(1420,4501442453732627988506),(1421,1013423729370775712),(1422,4722915982503632887863),(1423,3357699267020460384281),(1424,1139547610493149365),(1425,5050916748228279694519476251222048),(1426,130304208887976),(1427,1013423726350540953),(1428,1013424278992388256),(1429,1121530463137374361),(1430,76473708761179823231574216),(1431,563003283695075360),(1432,1094504467595583690),(1433,4612194984015730270287),(1434,576525630670856271),(1435,1139547610023583904),(1436,576523981403512926),(1437,9335092956520846581959),(1438,8634116676221453066444),(1439,1053956675907190982),(1440,47834259185695),(1441,129207784546474),(1442,1139547609687875765),(1443,553975743206653977),(1444,9298244509318241714380),(1445,9335151511563212128460),(1446,4612217505313207337019),(1447,63228026216470),(1448,1139531666299461789),(1449,1121528812259319953),(1450,1139540462862180509),(1451,1139539913106366621),(1452,7600896314770914394139),(1453,819687571398582299),(1454,4722929499901061201949),(1455,123708816728209),(1456,4722929499900524331037),(1457,117659958960218),(1458,1139544860908806301),(1459,138554572284028),(1460,1121523315976298665),(1461,8855364996965891227680),(1462,837768498281513018),(1463,1121529913046376658),(1464,132506990485680),(1465,9335137998015416770772),(1466,936862535503929483),(1467,810742502202261534),(1468,1044962120432017577),(1469,563012083009675293),(1470,38689205319407381053177873),(1471,1089999768120082543),(1472,4612167956919938048026),(1473,1094503917571063974),(1474,1058470171206344843),(1475,36876591452328370553708631),(1476,544988887534665760),(1477,1094503917638443174),(1478,562999986703556637),(1479,1139543212648267957),(1480,9335169526511208620205),(1481,544757697290793403921059741836),(1482,1062978719844114637),(1483,1139539913509036205),(1484,53332622934041),(1485,53332622934045),(1486,711652309847171095),(1487,1139547611231781052),(1488,1139547061408858332),(1489,1085495068646342832),(1490,1008908581582118970),(1491,14832722120),(1492,1139543212648366256),(1493,8486321992267675230262),(1494,138553297805468),(1495,139103053611165),(1496,1135007168165494816),(1497,9187564043225576104141),(1498,1085496717980590253),(1499,1139544861982433437),(1500,1053944577587634200),(1501,1058460275534569670),(1502,138549069307934),(1503,9003105611338009460948),(1504,139104060276936),(1505,139104396075212),(1506,1085495067505270953),(1507,1094503367748329685),(1508,8302030238648714092574),(1509,8892141388778314014750),(1510,9298244509318174744777),(1511,1094498967956816050),(1512,1121528814205984944),(1513,16980254908),(1514,1139547610761617589),(1515,549504033108009054),(1516,123160135041180),(1517,6510313497),(1518,1134993974026280990),(1519,36876591447815424607707186),(1520,9335156015712461103312),(1521,98967590625448),(1522,4501415429385480650778),(1523,123159665287320),(1524,4722929486155488034848),(1525,4722915986902753075231),(1526,4612235524110300332126),(1527,563017031415988253),(1528,114912791191690),(1529,9298194954321929101383),(1530,576522881220599840),(1531,515045623493308057539496787994),(1532,9150666051479267508390),(1533,8707921672960638042284),(1534,1121523863249158325),(1535,4501523517975896342554),(1536,932341339932188702),(1537,9298240006267967209642),(1538,1089994269488054294),(1539,8892389116999019921579),(1540,9297861642867312123931),(1541,102264246067216),(1542,123709890945181),(1543,124806650757288),(1544,98967590600871),(1545,9298249016208954138736),(1546,517963990765592601),(1547,8486515701484189466785),(1548,53330340872224),(1549,563012083009683485),(1550,9335169527061367193780),(1551,9335174031210079502548),(1552,1094501713648107550),(1553,1040418382992457758),(1554,1121521114201645228),(1555,139103322218711),(1556,4612235524110098858013),(1557,76472675437228434505547921),(1558,85765866643483),(1559,75264524642109965081100456),(1560,1139547611231748280),(1561,1008919573410086987),(1562,481918149437243418),(1563,3948017612972643278879),(1564,128655343706227),(1565,133056343490679),(1566,963853886832238615),(1567,517946396499173398),(1568,1008905284121591904),(1569,113260301639771),(1570,6862891406993494630427),(1571,7896044219949998620695),(1572,963870386016215063),(1573,1008885483583037465),(1574,1035926881885814886),(1575,1085495067438088337),(1576,545000433883291704),(1577,576493741343498265),(1578,134705208270977),(1579,133055269232695),(1580,16644964481),(1581,837769598330101899),(1582,1035914785915191329),(1583,1117027412125221016),(1584,8707921672962383143112),(1585,67706560945655459191447578),(1586,6936696433977169379421),(1587,1053965466362183771),(1588,644064778452729887),(1589,1116992772810154000),(1590,70727990195108728535638046),(1591,114363102445583),(1592,9297807593624872656977),(1593,97315168149536),(1594,1135039057962598461),(1595,1080949679992332315),(1596,1121530463808970936),(1597,797207510909378592),(1598,74960116142588953004081182),(1599,9187573052624927580329),(1600,68723436617760),(1601,123159664664662),(1602,138555110105268),(1603,563016481593065501),(1604,3209999211442194341917),(1605,1139547609754738841),(1606,102265185591326),(1607,1085497268139008167),(1608,1116992773615968284),(1609,436896996301987866),(1610,1089999768255258790),(1611,644064776640782365),(1612,134702188298408),(1613,8707655931444491026493),(1614,6863008500583537827867),(1615,66498483964537087903039633),(1616,76472675473257231524511897),(1617,1085494517749383337),(1618,85771571437601),(1619,5111761502068839011908662646652988),(1620,7711459685072970612876),(1621,1117005969499996217),(1622,9150404814659709632569),(1623,1117019162029252638),(1624,1080962878159519856),(1625,927827291655487521),(1626,74961702814824861019668632),(1627,1135035756072149085),(1628,9335174030110903369933),(1629,98967926169768),(1630,128105185681579),(1631,1089971175985963038),(1632,126456051982451),(1633,8966135550998452994216),(1634,74961887138106424339316830),(1635,136351656632410),(1636,1053944577990287390),(1637,1094492369276207272),(1638,138554170097787),(1639,9297996769550045282318),(1640,1135009369000501275),(1641,1135043457754038391),(1642,1089957979497127966),(1643,138554706968699),(1644,1116994974384054330),(1645,1080947480969617441),(1646,16241868923),(1647,86871619936289),(1648,102264782938136),(1649,1117024661198004336),(1650,1035927980054863896),(1651,102266796204086),(1652,98967590600794),(1653,1117024663345487984),(1654,76473745663672969002844328),(1655,72846414748457629229113520),(1656,1135030266232471761),(1657,1117019163908300858),(1658,136355684073591),(1659,113262180917326),(1660,9150666051479267893455),(1661,1040449725651345550),(1662,4501550551669362401359),(1663,7600770189238376595486),(1664,13826056343),(1665,7600743167640612773912),(1666,72541378911013826168586270),(1667,5755807521800093687830),(1668,837755300987248698),(1670,9297870667660967288857),(1671,8855148809893817745441),(1672,1085491220019675289),(1673,1135035764393869423),(1674,1035951073422860384),(1675,1135033563760001135),(1676,8486150853280932290575),(1677,623986464931951251892013596704),(1678,1053968769125048378),(1679,1053968767111782428),(1680,128658296397914),(1681,7600896290027943182368),(1682,569520122640089334239602671710),(1683,9298276039463033086162),(1684,1035941171442835558),(1685,126456320450662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342e410858d1039 0x1f6266accd50e99 0x18cc3ee4d2d8c66 0x34c625088189a5f) (w 0x1d52691cd230fa1 0x1342699c2a1185a 0xcec54f4d35824a 0x21242c6883a953f)) (q (w 0x34e60d88c029a6f 0x1c321e0c3dd0781 0xc4c0184d3b831e 0x1dbc31c87789a7b) (w 0x3340cd811c8edf 0x53c182800c8ef3 0xb40178baf1856 0x18e440a4d3f819a))) (q (q (w 0x350e0cd814a9a83 0x19b4270859f0649 0x6240bf87228b3f 0x351e0bf87509a8b) (w 0x1aa26a4c17f0eb1 0x35043ec4d4b82fe 0x1a3e179868e9a83 0x35363ee86391031)) (q (w 0x26aa5bac04f16e9 0x2cb419c49ab8582 0x35464c587851a9f 0x6ec0d989930d0d) (w 0x27526a9c1b50362 0x2cfc1e58333073a 0xcdc1f78d4e9aab 0x176417b8a449aaf)))) (q (q (q (w 0x16543e54d59893e 0x24f40ed4d5b8faa 0xa361468a2083b7 0xf2a510cd291069) (w 0x16543f84d299316 0x1d6a510ca210b22 0x1026aec7590b22 0x76c1584d5f834a)) (q (w 0x31c06485d483b7 0x6440c786e49ac3 0x35960bf8c8c9ac7 0xd826b3ca150971) (w 0xbdc0d54361805e 0x28c418486509ad3 0x1d5426a87e89ad7 0x274445544d59886))) (q (q (w 0x35b60bb870e9887 0x35be2b087750421 0x35c640884cf0eb1 0x35ce40d84cf0ec5) (w 0x14542842f13b5 0xccc2bb8b0293b7 0x205426687f2950b 0x35d626686f49607)) (q (w 0x35de40a84cf0eb9 0x1d263ce84cf0e91 0x2bf26bcc04907a1 0x35ee234846103ca) (w 0x1c1a6bec46915f9 0x17526bfc713099e 0x1d6a6c0c2770856 0x1d226c1c813099e))))) (q (q (q (q (w 0x133c3af47498626 0xc543a444cf902e 0x11842338d4e8e93 0x22ac6c2c3f908d2) (w 0x27541d38a789b0f 0x1fe253ccd550696 0x1e726c4c81b099a 0x1bc23ccc799099a)) (q (w 0x13343994d759aea 0x5ac34944cd8e5e 0x363606f8c3e9b17 0x2cf41ce84a70b5d) (w 0x363e46d8a9319f6 0x2b7e3a48adf0e95 0x197c23586851afd 0x2b7c46788ab0cd2))) (q (q (w 0x1a1626789330bb2 0x27426c8c38513a1 0x236c4ea8d938ae6 0x236a6cac4671b22) (w 0x36664558d979b22 0x233a342c6851ae5 0xaec56f4c439886 0x310a6cec6191b37)) (q (w 0x11a43424d9f87da 0x33e2342c8cf1156 0x35da6c7c4ff1b1e 0x363c6b88d8712ca) (w 0x233c3a484611b36 0x24cc455868509aa 0x2b2c46788ab08d2 0x366e45584d5119e)))) (q (q (q (w 0x11a4230846701f9 0x233c3428d9b1156 0x366e0b5837e8d0b 0x1c424f7c9ef1239) (w 0x25946b84711973a 0x236c1ce8d9a9b43 0x355422c8d7c9b37 0x11a46cd84fb1b0e)) (q (w 0x22ac27689d108c2 0x35f606b8a4e9aab 0x28e46b98a350ca5 0x2bec1bb839d09de) (w 0x274426a88db06aa 0x24cc2358d7f057a 0x5ac56f88cf08d2 0x36846bb88ab09da))) (q (q (w 0x13543428d551aee 0x11ac6bf82bd1b06 0x233c45584691266 0x13544558acb15be) (w 0xaf46d04685919e 0x36446bf8a3591b6 0x35dc4998adf08d6 0x135423486851b2a)) (q (w 0x13546cf88ab119e 0xe6c59e46859156 0x29e653c8d7f91b6 0x233c34288ab07f2) (w 0x12346bb4d9b89aa 0x24cc24c8d831b36 0x119c46f8d73099e 0x12364558685119e)))))) (q (q (q (q (q (w 0xe6c1d388db13a9 0x233c1fc8d8393a2 0x367e26a88ab0d0a 0x14a4334865f1b39) (w 0x35cc2ec8d991ae2 0x35dc499868511be 0x1354233848d1b3e 0x139426788ab119e)) (q (w 0x1092246c6851156 0x1862212c8df095e 0x133e29486690cbe 0x1a1445584251b35) (w 0x27f2212c4d5119e 0x13542358ba7146a 0x35dc467893315be 0x1e144558685084a))) (q (q (w 0x22ac27284d5119e 0xde42ee44258d0a 0x1a122eeca1515fa 0x2c6a334c8ab09ce) (w 0x24cc4558c43153e 0x13bc27c8d7109aa 0x19a46c18d770bba 0x233c34288ab11be)) (q (w 0x119c26a8425091a 0x22ac27288cf1156 0x2dd410844258d0a 0x233c2348424891b) (w 0x2b4c41e44259156 0x31d451944d58e72 0x22ac212819502d6 0x2b4c6c445dd92ca)))) (q (q (q (w 0x1a162be837e8cd3 0x1e1645584ed02d6 0x19a43c2886b1605 0x65426689f702d6) (w 0x27ec4c381991aea 0x1094276846b0e92 0x1f7a334c8ab13a2 0x364c1bf47858622)) (q (w 0x177426a486b9156 0x24ce0c18954919f 0x6540b5886b119d 0x27ea435c8ab084a) (w 0x24cc26648cf8e92 0x237c6c489d10962 0x11ac4fe89f7057a 0x238433488cf1156))) (q (q (w 0x29e44e682dc857b 0x5ac15e865f0736 0x10940cb86a10332 0x1302266c7491156) (w 0x6542668b3d178e 0x133615e84251156 0x23c0d981bb0d0d 0x10ac22c8a13079a)) (q (w 0x236c27d8d7b15fa 0x295450484251156 0x23e15e88ab099a 0x5ac0cb86a112a9) (w 0x6ee21287491156 0x23e45588df011d 0x1d2423586a11aa9 0x133645582bd011e))))) (q (q (q (q (w 0x1184212816519f5 0x33c16e46699156 0x19a427d8afd08b2 0x118415e865f099a) (w 0x13b4350819902d6 0x22ac047846b084a 0x6ec3a044cd8e92 0x65426688510377)) (q (w 0x22ac047842509da 0x233e18b8424899b 0x19a46c382dd85ba 0x5ac0cc86a1099a) (w 0x197c04784ed08d6 0xaf421287491156 0x21045bd8816811f 0x133649085d91826))) (q (q (w 0xbf463a84cf0e71 0x133633284cd148a 0xaf42a289cd020d 0x65c350819502d6) (w 0x17743a488ab084a 0x1a842308d8f09aa 0x22ac0b58195032e 0x23c15e84250e92)) (q (w 0x1eb424c84cc820f 0x10944e687490d42 0x363c53c8ba710a6 0x41c52a84ed08d6) (w 0x23c15e87491156 0x22ac0ca81ba820f 0x65e0838851084a 0x13b45d389cd0f55)))) (q (q (q (w 0x10944558107032e 0x1a8416e4107857a 0x5ac0cc8d8f1b0e 0x237c276846b08c2) (w 0x10943a488ab0cbe 0x23e083808f057a 0x41e45588cf00d5 0x13f415e83a718c1)) (q (w 0x21ac2764197820e 0x118407e89d1032e 0xaf46c888db020e 0x1d24455846b0d42) (w 0x22ac6c889cd0f56 0x23e04782bd084a 0x52083c1b91a71 0x23c50381978622))) (q (q (w 0x1092047c4250e92 0x23a0ddc0150622 0x1d240cb88ab08ce 0x41a047ca07084a) (w 0x11a40cb4107836a 0x22ac2128749140e 0x14c4552408f811e 0xaf64678798832f)) (q (w 0x22ac15e8acb011d 0x23e50387490376 0x1e9a0ddc0e3187d 0x83c0d842bd85ee) (w 0x1c340c1872c85bb 0x133630287be884b 0x212a267c08f0cd9 0x206a26ac6770cde))))))) (q (q (q (q (q (q (w 0x177642287f909a2 0x20fa32fcc091035 0x1772332caab0b1e 0x23c68345dd8cbe) (w 0x1d2635083208cd3 0x21223ccc2a109a1 0x1b9a3d5c66f0ce2 0x31f2373c17b02e2)) (q (w 0x31b43a847ad85ee 0x23c20948418eaa 0x21ae3028b348827 0x22ae3fb86010fdd) (w 0x2cd2467ca7f19e1 0x1b7c3ab48e18c1e 0x1d5a490c81f1866 0x6360c687151896))) (q (q (w 0x207a4aacd470fd5 0xbdc653496582fe 0x64437849f78c7a 0xaf440f49fb8fd6) (w 0x64437a49fd9042 0x2826490880c940f 0x1d6a509c17f0ea9 0x7ac3ee4a3592ca)) (q (w 0x291630786050faa 0x19d43fb81d70e1d 0x1fac3fc846908d6 0x91c349881a83af) (w 0x1e64349884494f3 0x9c4429824714f2 0x29e624c84e508ce 0x214c38781830e5d)))) (q (q (q (w 0x2a7e3f5846b08ce 0x2b2e3aa81710e65 0x5c439d47998f32 0x119c42987990eb6) (w 0x28f43ab47998932 0x1e64406881f1866 0x1e660478a9f0932 0x19b251ec1770e09)) (q (w 0x23c5a64ad3998e 0x2c0e0c78ce495bf 0x137258dc18f0e31 0x5fc6824b4d811e) (w 0x135c5a68a3505ee 0x1336266884296f7 0x22da5e3c08f150d 0x23c0444c0982fe))) (q (q (w 0xe9c50a84c08113 0x2302609c78109f2 0x310e33a87b70576 0x37c43c4c4b9032) (w 0xccc19a84b898c3 0x2df60478b7c98db 0x358c38a818b0ded 0x31ce63985ae98eb)) (q (w 0x329e40985930fd1 0x312c0448d6911fd 0x31ca3d6c8ad0f5a 0x13ec50a84b9074e) (w 0x22b431e87ad03d6 0x35a43f547ad919e 0x164c6b4881e919f 0x2102467ca2d119e))))) (q (q (q (q (w 0x312e3ac874b0c1e 0x359a672ca131019 0x33c63c084f9074e 0x2a6a682c6010111) (w 0x16544084a9b8742 0x13bc6934d078fd2 0xe841d389d49a4f 0x351e682881c9a73)) (q (w 0x2a6a6aac8ab0111 0x12e26b1c39b0eea 0x183c3db4d679a72 0x29ce0478a729ae3) (w 0x1a6617086990c81 0x199655586650fe1 0x1fc647d8c370999 0x1c02555cd690ec1))) (q (q (w 0xcfc1a44c379492 0x1e040db88110d6e 0xf6c2b3856d0bbe 0x130c3218641065e) (w 0x1f8c2a484990d66 0x1fa42c78777101e 0xb6c468808f05ee 0x6de40c88150f56)) (q (w 0xcbe3f7860f0f65 0xcfe41a860f0f7d 0x75a1a4c08f09bd 0xc5c01841d7953e) (w 0x29e2261c08f07b7 0x15b626b81d70f32 0x19940448d3d0fe1 0x19d424c84c30ada)))) (q (q (q (w 0x135c60981d708d2 0xb0c49941d7811e 0x75c40c87130e66 0x75e606846b08d2) (w 0x28f22b6c4671165 0x34f445445df82e2 0x19d42b688570112 0x23022b6c08f08d2)) (q (w 0x1c4c39982c30306 0x13041d3856d1032 0x19d423584e50882 0x75e60681d708d2) (w 0xc62260c63d0111 0x34f416d87ad04b6 0xe841388cf10986 0x23c22081d70972))) (q (q (w 0x15b41ed88ce8adb 0x15b604781d719e2 0x1332260c6650981 0xc542608ce3057a) (w 0xaf45bd8a08857b 0x33c431e84990ada 0x2aac41242bd83ae 0x284c18a8ad28983)) (q (w 0x164c047849914a2 0xaf43f4880d1026 0x33c431e82db11a2 0x1e9c66d42bd83ae) (w 0x2b2441f456d969a 0x27dc17b89fd0ada 0x33c415e847103d6 0xe8416d88d10932)))))) (q (q (q (q (q (w 0x75c31e84410972 0x35543f442bd811e 0x2b7a2b6ca210c7a 0x1ace40e88210c02) (w 0x20d235bc601106d 0x1acc539883f19fa 0x1acc53988428d67 0x288416d88d113aa)) (q (w 0x1dc03e81b28d67 0x47c2eb81690b9e 0x284c50386990c82 0x203417b84dd02d6) (w 0x794215856d0d66 0x234427d8afd082a 0x15b6047863d05b6 0x18f404483151151))) (q (q (w 0x3522044c9d510ae 0x18f46a386e31a0a 0x35a449344c18982 0xe8404484c11a2a) (w 0x27540db4089874e 0x31b424c856d0112 0x110425c83a70742 0x1372044c2bd03ae)) (q (w 0x34f43dc41b799be 0x1d5c38a82f718a6 0x6dc04784710c7a 0x18f404484710986) (w 0x22604781d70932 0x75e3f483dd1029 0x212a15ecd711021 0x34e441e84d51102)))) (q (q (q (w 0x274442885dd1826 0x12642348467181a 0x23c04482db11a2 0xc54669866c8983) (w 0x164c16d88d1011e 0x21141bd86df0ec6 0x135640d863d0ff2 0x180433e89d51095)) (q (w 0x214426a8cf1107a 0x1fe416d88d10932 0xe9c63688271396 0x130404484410972) (w 0x11c455f872089ab 0x209c24c863d09aa 0x22604784c10112 0x1bc2260c60f0f8d))) (q (q (w 0x1fda26ac75102f6 0x19ec40c456d8cf6 0x190604780308bbb 0x1a6647f81891921) (w 0x1ace04784dd1019 0x207a36fcb990e1d 0x34d439a46f19636 0x1cd46198ab68f33)) (q (w 0x1aca3d5c08f103e 0x5c43ab46b39506 0x1fc23d6cd450e6a 0x137449047ef8932) (w 0x1fac2c9881e8fe3 0x56e047815a906b 0x2122440c25b11a9 0x23c5eb46b78d6e))))) (q (q (q (q (w 0xe9c29784ba9167 0x2832467c78109f2 0x18e420949218666 0x23c55987349267) (w 0x27f60c4873293ef 0x1faa503c0791a95 0x1e6640f880d0f32 0x1ee2506c5e515d1)) (q (w 0x28fc19c4a3d8c1e 0x2a0e06f815a94f3 0x23c3d689170fe1 0x1edc15d837e8fe3) (w 0x353c3c087f11032 0x126418b83130f5a 0x12ec1d389211396 0x22461380310882))) (q (q (w 0x1a6426e47f1811e 0x137234cc08f122e 0x1a6634c83150f5a 0x2a7e49088cf1a71) (w 0x2aae40f8b350fd5 0x2aac47f83151411 0x1fc425989170932 0x2f6c3874a098112)) (q (w 0x137443986f1166a 0x12dc48b808f0932 0x1fbc47446f18966 0x1bc432083170626) (w 0x1bc63f880891412 0x1ace40688730d65 0x12dc48b8bc30de2 0x22424c87f10966)))) (q (q (q (w 0x309c24c87aa8de3 0x62439e47ef8112 0x23c26e8cb30cfa 0x12643f786990fe3) (w 0x22461386f118b2 0xb8234cc08f0c72 0xbd420a8a5f14ce 0x20844fb881d024a)) (q (w 0x1fbe31c88250e6a 0x1fc435b8ac91155 0x18e434c88cf0fde 0x309c3788c590932) (w 0x1cca34cc08f0112 0x309c34c880d1736 0x1a6604780890932 0x180440e89250061))) (q (q (w 0x23c4128aab11fe 0x1adc44b8d248d6f 0x20845d7837306d6 0x12cc3788c59104a) (w 0x23c31c80890d32 0x336c33e86de8d6f 0x19f604784dd10e6 0x23c4748ac919c5)) (q (w 0x126418a81b68dbf 0x126436f808f18b2 0x126433e887318b2 0x1a6425b86f118b2) (w 0x1acc35b86390112 0x316434c84b3096e 0x6de04484990de2 0x9c233ec4690f55)))))))) (q (q (q (q (q (q (q (w 0x240414583090446 0x2aa416d81f909f6 0xe9c1d080890bca 0x6dc23484410976) (w 0x32cc1ee8cda8d33 0x23c34084dd09b2 0x19f423886990d67 0x123a33ec499036e)) (q (w 0x235c26e448f824a 0x203424c8733030a 0x6dc238871308d2 0x12645284699811e) (w 0x11c43898733030a 0x6dc234867d101a 0x11b40448baf011e 0x123c39a467d836e))) (q (q (w 0x18e417785e508d2 0x5ac52846b7811e 0x84403b804b02d2 0x104c206823304c2) (w 0xa2c2e8841503ca 0x156c2b0894f181e 0xb6c462869b0a7e 0x12e04786390bca)) (q (w 0x104e0478639091d 0x11c435b804b0d65 0xe9c1cd86990097 0x110455484bb0742) (w 0x1264044867d0bca 0x11b45d781b708d2 0x2142044c089036e 0x1d9a0dbc6750cf6)))) (q (q (q (w 0x1cb43ee870d084a 0xc3c03544258fbe 0x2eb4044846b084a 0x60c3914425897a) (w 0x1d72247c5df0e0e 0x215c662467d9836 0x5c43a14699811e 0x1ade235848e8d67)) (q (w 0x2a0a36fc08f10fd 0x19d440d416d82da 0x12f423484248de3 0x12c45e68338884b) (w 0x2df43e844ad895a 0x1f3a25ec7cb0dde 0x23c5374767861e 0x1f7454d8a8e8f57))) (q (q (w 0x96c18987af10d6 0xc5c3a687ab0dde 0x164c25687d10c7a 0x10943e587d706f6) (w 0x2243b3830f0112 0x576047815c895b 0x1f2c3eb886b0f5d 0x97c5b647ab8fba)) (q (w 0x12b401847ef84ba 0xc4450944ad811e 0x1f5c6798b348fe3 0x6dc336486b8f96) (w 0x124c18688a9011e 0x12b40db886b1442 0xc543d7486b8112 0x1f5451089390c1e))))) (q (q (q (q (w 0x291449c487f8fa2 0x21fe43f87de9157 0x2a6a455c8ab0fbd 0x22ac3d78aed0fde) (w 0x21fc3a6817f097a 0x11a425c87d10742 0x22424c87df0cea 0x12b427d8a151442)) (q (w 0x27e456044bd90d6 0x1ee23f7c4b110a6 0x21fe40f881d11c2 0x19b2455c3110979) (w 0x18f451088cf865e 0x23c24848e1811e 0x23845a6887e8923 0x1fbc24c863d0926))) (q (q (w 0x13ec50a842510d6 0x5fc62548e1895a 0x238449cc95510fe 0x109443587ef0c7a) (w 0x22ac25684fb142a 0x2ad225ec4bd061a 0xc343db47ef811e 0x1f3c40886f10fde)) (q (w 0x2242568a21097a 0x28f440e44ad8926 0x10546938b32897b 0x1f5c3ef87d914e6) (w 0x190418784990f96 0x13423f7c089095a 0x1b3c3518201007e 0xbec51c85510386)))) (q (q (q (w 0x1f641bd87a70ad2 0x19943e587d70fbe 0x73458641c38a12 0xd6c0ea85248403) (w 0x126418781c285f7 0x12b424980890b6a 0x34ea0e1c08f0062 0x1f643e888b708e2)) (q (w 0x331c53d44d18f96 0x204c40d808f061a 0x22da2a8c7cf102a 0x1544234880d0fe2) (w 0x70c3f487cf102a 0x70e25680890932 0x20544098a7b1035 0x204404788190c02))) (q (q (w 0x15460e184ad0fde 0x1346234849909a1 0x2d9a351c4690aa1 0x199446746cf8cea) (w 0x13723f7c08f0d9e 0x1b3c43f83111272 0x134424c87ef011e 0x1a8c04484930aa2)) (q (w 0x134418684ad0386 0x70e04484ad0aa2 0x70c3ce80890ece 0x356c679866c8387) (w 0x70c2128c0d19e2 0x1f7c3ee866f11a2 0x1092249c08f0112 0xe6c1054425981a)))))) (q (q (q (q (q (w 0x30243b1420b874e 0x11046b344ad904e 0x70c2128cf118da 0x10fe21f869889a3) (w 0x18ac4bd84ad0ff1 0x124c24c8311087e 0x109426881c319e2 0x292221fc493061a)) (q (w 0x11a421f449382f6 0x1f5455a87ae895b 0x33c404488d11ab6 0x23c256863d0386) (w 0x1344105864089a3 0x70c25684410972 0xc0f281da89a3 0x2db4108826f15aa))) (q (q (w 0x15843ba853f184a 0xe6c54d85ab0ab6 0xc4c25c83a1074e 0x33c421f80890882) (w 0x76e0e184d1095a 0x23c3e58a890fb1 0x18f404487d103b6 0x76e268830d095a)) (q (w 0x1e7221fc8b70fb1 0x12e2105c7cf0416 0x70c212820b0882 0x1bba0e1c1db0112) (w 0x309c0e141db80de 0x109646987aa8417 0x1f443968189150d 0x2a3a256c8d3011e)))) (q (q (q (w 0x1094256c4ad096e 0x22410587cf0386 0x126454f843e884b 0x1f4439681890f96) (w 0x82c5ec80890386 0x29e421f44b9884a 0xf6c3e5874d02fe 0x70c25b84b50932)) (q (w 0x82c3e884250972 0x82c256808f0112 0x29c20e1c1c30112 0x23c45c420b811e) (w 0x1096123899087b7 0x10fe25584af14f1 0x12b639181870dd1 0x23c0e1830f0061))) (q (q (w 0x20940bf87608063 0x1ee40bf874a8387 0x1c6431a87128973 0x1376286875a89a3) (w 0xc2286cc0f19d9 0x12b2018c08f1a7a 0x26c43fb44ad8dce 0x1814305884c8aa3)) (q (w 0x1f0c2ff87c48cdb 0x164c42146998cda 0x164c42246a38fee 0xec426f46e78ff2) (w 0x137e0478495011e 0x91c03381c50489 0x23c192815f054a 0x57e047815e8ecf))))) (q (q (q (q (w 0x1382228c08f08a1 0x23c0b044e1811e 0x1e76047889882c3 0x136a24ac08f0929) (w 0x23c26c44db811e 0x1156047845489b3 0x114a22bc08f08ad 0x23c24b4453811e)) (q (w 0xefe04783be892f 0x29423d5c08f1455 0x23c25f47ef811e 0x1fc60478960897f) (w 0x2c72435c08f1495 0x23c5f6487f811e 0x22ae0478b229133 0x722442c08f1109))) (q (q (w 0x23c55941c9811e 0x233e0478a7a9173 0x2e22470c08f1671 0x23c5024939811e) (w 0x25860478b9a929f 0x34f21cac08f0729 0x23c2cf49b1811e 0x167e2c884ce811f)) (q (w 0x237c4fbc1f113bd 0x19d44274a0588f2 0x27b2502c0b3140a 0x31e42d88c2503de) (w 0x16042b984fb0a62 0x282618b8d1a93db 0x19d439087030316 0x11f4234864104b6)))) (q (q (q (w 0x13ec57c84790eca 0x277c4f685af03f2 0x11a42e885cd13f2 0x1d2a4f6c47d08f2) (w 0x202a388cc490e22 0x2fcc228480b8cea 0x2be440586750cb6 0x114623c846909f6)) (q (w 0x1c843e380e308a5 0x3094405865b0cea 0x11440fc8c790b02 0x11f423489f913be) (w 0x27b420a84790eca 0x160618881a288a3 0x114a45ec2a91179 0x114442a49ed8e22))) (q (q (w 0x19d4390445188d2 0x28ae0718454942b 0x114a51cc33b08a9 0x9640354a3d882a) (w 0x25642f486750f22 0x114430f84790eca 0x187c4fc89df1276 0x1c4422a406b88a2)) (q (w 0x24ee388815e8f23 0x114430f83c500d5 0x21542f48cc280d7 0x291633a87f888a3) (w 0x1dd62ba87750b5d 0x1aa525c6750ec5 0x2822035ca0508e6 0x60c320867504b6))))))) (q (q (q (q (q (q (w 0x9c44d686750e86 0x214c50a83a703f2 0x11e423e8ba713be 0x1ac272846900d6) (w 0x294606b815e9413 0x20043ac8a650f79 0x1ac06a8a089003 0x299e1a0845480d7)) (q (w 0x1ef43ea82691001 0xffc2d18ab09003 0x56c43c8c4494df 0xf441cc8a8e94e3) (w 0x315c1aa89db003a 0x276e33682991876 0x32fa539c2450c81 0x13fc51b80cf07b6))) (q (q (w 0x1c741c28067031e 0x2a3c4118cfb10ba 0x19b4234846308e2 0xa6461d8c5706aa) (w 0x1e7437f49db93b6 0x34a438e83f1108e 0x118c2388a8f1046 0x236c1aa866d08d2)) (q (w 0x315c14c8c3b13b6 0x19b42388c5687e3 0x29e610586fe93b7 0x190253dc0550299) (w 0x11a43364a87861e 0xe8c5474a8998ae 0x14c412d8bd10b62 0x30ec3208c570cda)))) (q (q (q (w 0x2fd4423466d8532 0xfc43fa865b0cda 0x208c4ed871d02ee 0x29e414c8cbf1512) (w 0x37c1f887f502ee 0x276c38e8299197e 0x19b60ba815e87e3 0x1ea20b6c12302d9)) (q (w 0xfc61f889db862e 0x277c53cc3ff1971 0xfc44d887c29513 0x2a7e450881687e3) (w 0x1eaa555c573151d 0x12741a447ab86ee 0xf542704ab387ae 0x10cc05c86aa956b))) (q (q (w 0x2ad632d8ab48173 0x2c621b80b10d55 0x16c221bc57f123d 0x89c51d46ab8a7a) (w 0x15d45e8422783f2 0x2afe3d280a4956f 0x5fc4edc9db0ebd 0x4440698abe9583)) (q (w 0x136633c84d88223 0x1a7a04fc09f02a9 0x11ec46f46798966 0x2afe2c784ce8d3f) (w 0x5c44ed4ac98fea 0x2b0441186a70e7e 0x1bfc0bd89da8e7f 0x5dc4ed473f8e7e))))) (q (q (q (q (w 0x53239fc73f0e3a 0xf4a4edc0550266 0x106c2484ac18b0e 0x2b561fc822695a7) (w 0x133a574c3d51271 0x126424846318c62 0x88c11480ac95fb 0x2c3620687608453)) (q (w 0x1c8258dc37b092d 0x2a92075c47d01d6 0x2c8e1e28b1d89fe 0x6543b1813d0de1) (w 0x11a44058a090a16 0x277c1ff847d142a 0x142e31e86cf036e 0x202c378812301d5))) (q (q (w 0x6dc285874308d2 0x197c3c240eb8c7a 0x125c0758a4b0a16 0x19641bb86f10836) (w 0x6dc234880b1412 0xb5a285c6cf0c7a 0x25741308625037e 0x27342988ad51476)) (q (w 0x139c36e850b155e 0x11e42348a090b6a 0x18f40db89df07fe 0x3ae0758a4b0d9e) (w 0x11a407583830a75 0x277c1ff847308f2 0x3ae31e86cf036e 0x282441e85030de1)))) (q (q (q (w 0x3ac52284691016 0xb5e31e86cf036e 0x16d416b85311645 0x6dc23486cf1412) (w 0x9b2075c0eb0c7a 0x19d407541b78da6 0x9b61cd838c81d7 0x208216bc6811881)) (q (w 0x2c1a1c1c6810cfe 0x3ac4bf83190736 0x982273c2db0706 0x139c3278313086e) (w 0x16bc2d5861f0a7e 0x118c0758a8f1316 0x15f426184690706 0x11a41c180eb151e))) (q (q (w 0x193c18082d689cf 0x234a285c0eb17aa 0x187c29f850b09ce 0x2a3c4c5857d0b56) (w 0x3ac23484630706 0x16bc11d8a0a89cf 0x237c19c8cfb0afa 0xfe423084671a9e)) (q (w 0x3ac273891718b2 0x18f633d87dc89cf 0x142a32fc67b1099 0x1a0440e450b8a7e) (w 0x1b4e33f88468d9f 0x2bda378cb3b167d 0xfd44c5833903f2 0x202e340881e8f0b)))))) (q (q (q (q (q (w 0x2f12504c68118c5 0x14f45724a158a7e 0x16bc51d85b10afa 0xa3c16b4a458d36) (w 0x2822525c0eb086e 0x9a45324a09825e 0x208e340882295ab 0x194c4d1843705ad)) (q (w 0x11e41c14ae581d6 0x19ec4214af798b2 0x2c8e33d86ca960f 0x285648b8a151495) (w 0x2cce075816315ed 0x134c59cc67b0e3d 0x68c32883030ee6 0x242419c8a410886))) (q (q (w 0x139c046808b1416 0x237c276816b00ce 0x245c1fc8b3301d6 0x134c0b287609677) (w 0x5ac03384750e3e 0x18c2d74b678cf6 0x12142be83ab033a 0x2022031c8df0672)) (q (w 0x2cec031867b16ce 0x13b41e784e7155e 0xfe459980eb11be 0x29e419c4063922e) (w 0x20261fc8473155e 0x257411682391929 0x110c2208c79142a 0x7e4113857d0672)))) (q (q (q (w 0xf3c52285310b3a 0x2ccc0318809155e 0x332a11cc0eb09ce 0x8b42e88a690516) (w 0x147429184ff03d2 0x29ca2cecc790a62 0x146c45e80090426 0x173453485a705ce)) (q (w 0x3ac1168a750ba2 0x132c41145a798f2 0x167419d83c90b4e 0x272c46b84e71906) (w 0x110c07583ef1786 0x280a1e4c98b0872 0x26245ec0eb0afe 0x268c16b40998036))) (q (q (w 0x3ac312853f0b46 0x233450488d292bb 0x190418b830f115a 0x320c14782d70596) (w 0x235c45e895d0ca2 0x8e44c584431396 0x3ac2738b331012 0x238c1c1406380c6)) (q (w 0x134c0b2875c8473 0x1c6c0b583cf00ce 0x8e40b3867f100a 0x31641c1847308fa) (w 0x2ccc27380eb00c6 0x106c278898080c7 0x11cc1c142398da6 0xe145e1833918b2))))) (q (q (q (q (w 0x134e0318b3301d6 0x202656681f1071d 0xfe42698d5715b9 0x139c075891718b2) (w 0x7c245ec0631666 0x277c0758b33174e 0x20fa466c063117a 0x201440a88370472)) (q (w 0x277c1ce8a75119a 0x196c32c8ba709a6 0x18c59984e701d6 0x11cc47188bd0cfe) (w 0x26211cc8bd1666 0x2d3c265828501b6 0x173441184f10836 0x11dc1c78715006a))) (q (q (w 0xfbc21884430872 0x18ec32d865910ba 0xe0c45e867b01d6 0x1b3c46b84e71906) (w 0x13ec031877b0fca 0x8e434084d3103e 0xe0c5d384d31012 0x139c07588bd0472)) (q (w 0x194201ac0631666 0xce42218c79142a 0xf240fc8ba70afa 0x2ccc07589170706) (w 0x1d0204cc03500c6 0x4bc48481950cf6 0xc0c2c040db824a 0x8e60758651032b)))) (q (q (q (w 0x18f420d80db17c9 0x36e32c82390ee6 0x174414689b104f5 0x295406d865f0872) (w 0xe3c0048c5907f2 0x11d426985dd066e 0x11cc273806306ee 0x110c22080eb0132)) (q (w 0x197c2e8865105ce 0x17741fc8a5501b6 0x10e4239847518b2 0x139c07584430882) (w 0x36e04c806306ee 0x8e662c8a0b01d5 0x8e412a89a31645 0xe742d785ab0a6a))) (q (q (w 0x12141fc8a41174e 0x2ccc27380eb18b2 0x36c04c803500c6 0xa1633f87d88473) (w 0x2f921e4c67f0e79 0x134e32c841b024a 0x1d722c0c67f1029 0x4bc4ee877b8cfe)) (q (w 0x106c2698be50792 0x26459988e289a7 0x134c14240db81b6 0x194c36981950ee6) (w 0x29e41ce858114ea 0x36c5d384ed13be 0xd404c823908fa 0x139c599806306ee))))))))) (q (q (q (q (q (q (q (q (w 0x1c6a01ac0eb0cb2 0x48c2c040638cfe 0x36e33f88048133 0x1dec0318099144a) (w 0x277c53c80998792 0x6640b580eb08d2 0xd427681a1033e 0x121404d8cfa832b)) (q (w 0xccc19b857d0b5e 0xa164d48bc08473 0xdac04dc09b1111 0x2ce21e4c33911aa) (w 0x1dcc31e8c2d144a 0xf24221865105fe 0x2744142857f1646 0x3164484898f0472))) (q (q (w 0x6640b580eb032a 0xd427681a1033e 0x2b345e1838e832b 0x361460b8335066e) (w 0x6542768c5901d6 0xdac04d89468473 0x31646c28239090a 0xd427681a101d6)) (q (w 0x27dc04c409b832a 0x67c0d0809b08d2 0xd4276816b0332 0x2a3c476409981d6) (w 0x15f42b3865d0cb2 0x13ec480882309e2 0x1b3c2b8880b051a 0x31543288a1518f2)))) (q (q (q (w 0x3ac572857f05ae 0x245c01a838316a6 0xfec1c140998132 0xce204dc03507fa) (w 0x1104075857d02c6 0x6561c1809b0132 0x21411cc2b10631 0xf2c1e7845d004e)) (q (w 0x193c5d3828b135a 0xfd40fc87cd17aa 0x96c16b8c55032a 0x2d4c22082710f1a) (w 0xd407589170706 0x237a013c09b0132 0x264013803582c6 0xce20cac0eb0136))) (q (q (w 0x12ac257819515ee 0x26c0758099004e 0x9c34087ea804f 0x197432d850e8133) (w 0x9ac2e1409b89e2 0x65632d8659083e 0x6de0ff81fd036d 0x197432c8195148e)) (q (w 0xc9c1a2885b0c76 0x3ac32e865b0136 0x13c404c83830b32 0x15f42d585270a9e) (w 0x140c6418a8f0726 0x3ac32e865909e2 0x2641bd89170706 0x2a3c044897e8137))))) (q (q (q (q (w 0x208c2f2891d10aa 0x9c07588d70136 0x202c27d8383122e 0x12c57140898d9e) (w 0x84427e85d10012 0x156c46b828b0466 0x358c32783090ac2 0x187c24c84b70736)) (q (w 0x15c4462869b03e2 0x3ac16d80891786 0x12e1c18917004e 0x245c2d5861f0a15) (w 0xc443c840898706 0xd04641865b061a 0x15f42db8a8f1906 0x1b3c02588d30112))) (q (q (w 0x2641c1891701d6 0x7640028ae28097 0xce41b58523046e 0x194414484410ba2) (w 0x7bc6128a4b05ae 0x2a9427f85e51862 0x89c462857d151e 0x12c2988a3b03f2)) (q (w 0xe0c48b802701d6 0x140c0cb86ce8097 0x235c2318c830132 0x110c2e68823004e) (w 0xe0c02587a50872 0x842d34089922e 0x13fc27d859d06ba 0x110c23184391786)))) (q (q (q (w 0x3ac3d284030112 0xdbc4e58917004e 0xb5a010c3830096 0x3ac12a82590a86) (w 0x25fa044c383122e 0xe8c04485ad0c3e 0xdbc3208021081e 0x245c1c1804b1396)) (q (w 0x2c1a010c02701d6 0x15b2025c02113be 0x226010802713be 0x20ea04cca050cbd) (w 0x26e010867b13be 0x13940758a030a75 0x820cac02109d6 0x16d458e41ff8166))) (q (q (w 0x2449a426b804e 0xa3413d80c70612 0x17443288313061e 0x15fc205826b0cbe) (w 0x111422189d10b46 0x1394275853b0872 0x654075857103fe 0x14ea063c02107fe)) (q (w 0x8427284eb123a 0x6542b880c709f6 0x140c487419581d6 0x31c04d81950132) (w 0x2240ff89d10bba 0x31e320802107fe 0xdec32e865913dd 0x159c02580890bba)))))) (q (q (q (q (q (w 0x3ac19b8bc315ea 0x1f120cac02108e6 0x7fe33d871f01c6 0xcec29281d30c81) (w 0x2d3c0ff84ff0996 0x224281809b08ea 0x65404c8461121e 0x11cc0758bc30bba)) (q (w 0xb62044c3370042 0xdcc552419585ea 0x17720e9c33913a2 0x274404d890f0a06) (w 0x26e013856d0042 0x74a0ffc4af12bd 0x7fc5e1809b09fe 0x264044802701d6))) (q (q (w 0x844ef80998042 0x26c25781f08137 0x8404c80c701d6 0x3ac2848d4e8133) (w 0x2642da806b0112 0x26e1b98021018e 0x2c8a0f8c67b1075 0x26c0f88535086e)) (q (w 0x842da806b018e 0x3ac04c86531346 0x68a04dc0c70b56 0x17b43288305062e) (w 0x1a444a382591646 0x290419c83730c82 0x22404d857f0afa 0x2642da806b01d6)))) (q (q (q (w 0x26e01080c709da 0x1964142854d03a5 0xdec04480c70cba 0x28fc257804b0bba) (w 0x15b4075809b11be 0x8404c85b500d6 0x2f8442a404b804e 0x28fc1b9804b09f6)) (q (w 0x26404d88df184e 0x8407580c70112 0x29d42a68c1e8097 0x66420384ec8113) (w 0x26e18a87c08133 0x384071877b0cfe 0x11a406d847d00c6 0x114c025802118b2))) (q (q (w 0x11a406d865b0836 0x31e010804b18b2 0x196406380890da5 0xce425784690cba) (w 0x12c57b8c5908e6 0x16041bd80eb0042 0x19fc3f940898096 0x38c04d4027804e)) (q (w 0x160409e877b169e 0x20fc2bb8a750da6 0x18c23480db0cfe 0x11cc19c84af08fa) (w 0x3ac0108af718b2 0x8602580270112 0x30fa013c06f077d 0x241c6404b8572))))) (q (q (q (q (w 0x2262988af080c7 0x133a04dc57f16a9 0x265439a40c78042 0x1f3a06dc0210fa2) (w 0x207a075c66914e2 0x15c44a641998b22 0x156c1cc8ab083a7 0x9ae31984ce83e3)) (q (w 0x264c6b1821f0ca5 0x5dc58542858afe 0x2bc41b4851c85af 0xe0435e820285ff) (w 0xc9e0b8872e8407 0x2faa1a2c44f02b5 0xedc22b435d8c56 0x1d4a1b4c49702c2))) (q (q (w 0xff42d743818622 0x1fc01580aa8707 0x5641c08772871b 0xe062588c9e82b3) (w 0xede43688531a21 0xb521dfc06702b9 0x32a2149c6210526 0x100c05643c9812e)) (q (w 0x3340a643f580be 0x103e1478bfc87ff 0x69a20fc671099d 0x7042c2444f8d3e) (w 0xede0ce83b6890b 0xf42255c2bb1465 0x152c24a44a7894e 0xc3c3cd44d38c86)))) (q (q (q (w 0x241c3b04015802a 0x4c0fe896c89cb 0x56c0ae8c350076 0x139e01084e083fb) (w 0x142e17b862d0c85 0xf8e1f183e711e9 0xf44287c36b174d 0x143c276454d879e)) (q (w 0x2652287c3cf07a2 0x4dc363456d82e2 0xb246584135826a 0x21c2a64137858a) (w 0xfec27683fb0593 0x11543fd87548b03 0xaec3ee45858996 0x8404e84ce8b47))) (q (q (w 0x133a2e1c8f90b4f 0x2ca22eec0211246 0x1252310c3fb08f6 0x5c43a0463d8246) (w 0x16062c086408cb3 0x1f0c3af873f1369 0x205409787d88cbf 0x19c601e86828cd3)) (q (w 0x84a33fc60b099d 0x9145ba82210ab2 0x1a7e3d288e48427 0x1d7c2388c530e39) (w 0xbdc18987c30986 0xeec22a46bd8f52 0x3b41f884cf0cbe 0x1af4403875f0f86))))))) (q (q (q (q (q (q (w 0xeee26187a90626 0x157235ec5730f09 0x201a2aec653043e 0x35c03386cf918e) (w 0x1cfc43c88a115b6 0x2b22369c4c30ebe 0x1f0a3bdc02107e2 0x1ea441c83130da6)) (q (w 0x205c26787db0b1a 0x1dee01083f10ef6 0x1d7c3c2c12f102d 0x77410947918986) (w 0x313c1c183cf07a2 0xff4189825b010e 0x1c742db884c83bb 0x1e6e15c82138576))) (q (q (w 0x1b3e06b80ed0d9d 0x31c5bf86d3102d 0x190418987c307e2 0x8342b246d38fb6) (w 0x298443947e58716 0x1b3c403871d09fa 0x1cfc0ad86d701be 0xc4c3e184c30ebe)) (q (w 0x211c36987910f52 0x1582367c7db0ef6 0xf1e2b8869b078e 0xbdc4608c530425) (w 0x1f0c53183c7109e 0x1904189823b0482 0x1d7c39f86d30d9e 0x211c01087db0986)))) (q (q (q (w 0xeec42642138ef6 0xc4c3e180210576 0x213c46083bb909e 0xc821e3c0210e7e) (w 0xe640e982ef0f36 0x15c43c4869b0ac2 0x1cfc11d8241078e 0xc4c3e187f50042)) (q (w 0xe643cd8324878f 0x1cfc5d488c5048e 0x31ec42646cf8042 0x1b3c28b8531048a) (w 0x1cfc4c9856109fa 0x15c418987c30042 0x2f4427e81f08d9f 0x2132369c69b0ae2))) (q (q (w 0x74c17786d3125a 0x1b3c11987890d36 0xc4c3e180210e7e 0x3b422b46cf878e) (w 0x1d7c3c282e288af 0x2a7a369c1fb0986 0x130c3af873f00de 0x37c439871c8f0b)) (q (w 0x28a4152871d900e 0x1a7c1228337038a 0xeec3c286ff04b6 0x1f0c261875f0da6) (w 0x213c17b83c70626 0xeee3fa83f10d9e 0x1bc105865f0e39 0xeec19988810dfe))))) (q (q (q (q (w 0x1f0c26785951072 0x1d7c39f83f10626 0x1fd442380210986 0x24dc26743bb8c82) (w 0x843bd82130776 0x1c9a109c7db07e2 0x337410943bb8676 0x1a6c0f988c48427)) (q (w 0x197e36887d8878f 0x337234fc19d1401 0x67427646cf861e 0x12843f746d38966) (w 0x74a38ec17f0dff 0x267239fc69b0f12 0xdd44e4477b8572 0x1b3c3204785823a))) (q (q (w 0x11d423d80fc8d9f 0x284c259880c88eb 0x28404f47919596 0x18942f889b8813f) (w 0x17c644689ba8143 0x2c22138c9cb04e1 0x5dc3ab479b84aa 0x1d5a3e1ccdf0e2a)) (q (w 0xf8441047db97ba 0x180436f43e1935e 0x1f7c21687ce8dbf 0x18e4406442d8fb2) (w 0x12a43cc87d08feb 0x48c1a28b8c8f33 0x11344d888ea868b 0x11dc1694345868a)))) (q (q (q (w 0x7043c685e718f2 0x2cc113478d837a 0xb1c2f48c788167 0x202623e8716900f) (w 0x202e1e9839907a1 0xd61fc803509d9 0x117a40bc08707a1 0x4061aa842b0202)) (q (w 0x2012411cd6d0ea1 0x14fc2d84839944a 0x213650d80da908f 0x1b6242dcc671019) (w 0x17942e646d9866e 0x144e19b8512917b 0xe02460c19313b5 0x6842c04381833e))) (q (q (w 0xf6e0bb83da8343 0x2aba2c0c67b1355 0xfe46ca48cd959a 0x18c6304863091a7) (w 0x115234ac1a90d29 0x183453348d58c12 0x17c619a85f091af 0x187223ac47d08e9)) (q (w 0x15f432948e38cee 0x2e619580b891cb 0x23a2c2c44d0b09 0x197426f408f8d02) (w 0x4460cd811089bf 0xd720dbc1a9036d 0x1654198435d8b26 0x197633d84ce8663)))))) (q (q (q (q (q (w 0x1b7a191c0210645 0x19d4285467b8cee 0x1a061fc8a6e8a17 0xd722c2c6090b09) (w 0x26642ce435d8c12 0x1b7e36b80148b3b 0x2f4451d878d12ad 0x19441d38b9e8f1b)) (q (w 0x241e15d874a91db 0x24263e086d10f71 0x226a323c24f0c8d 0x1cca487c641061e) (w 0x33ea31ac73b0c6a 0xf3a48bcaa1159e 0x193242fc85f1546 0x47c632492d8062))) (q (q (w 0x9a49ac4970922 0x1d4a49bc3ad1866 0x1f3a306c7590c1a 0x24dc37b49478dc6) (w 0x24de40f87eb0eae 0x1f424abc4e11809 0xa34584495d9a76 0x260629a86ea92db)) (q (w 0x137c097830f0fad 0x19042c98ca70cc6 0x1284536873a931f 0x9544b2898f196e) (w 0x164c65386650c82 0x32f42d5498f906a 0x2d0c2b981f10b5e 0x1c4c06f87b68b57)))) (q (q (q (w 0x1c3416187dc933b 0x14d4647851e9357 0x26e630284ce935f 0x1d8a4ddc7db0921) (w 0x1f2a4edc74d165e 0x27be3a887e9025e 0x8424fbc12f1635 0x263409d4a0598b6)) (q (w 0x10ac13c85d49413 0x2856022813a84f3 0x1eb2260c4c11079 0x1d8250dc16b02a2) (w 0x168c3d74a45920e 0x1f0415d88488b47 0x292e2d589ea948f 0x1f52536c0df1629))) (q (q (w 0x1c8a537c7af0c1e 0x8ac53a4a719572 0xbdc6294a79845a 0x1d7412786e8953f) (w 0x31843ec49db93b6 0x2a8e24f87f89543 0x214254fc021153d 0x1f7a557c5e90bda)) (q (w 0x24ae495872d05fa 0x1e6a551caa30fd1 0x165441d479b84b2 0x2c942b24ac98fee) (w 0x119c4ea4acd8ab6 0x2b762c6883c959f 0x9a44274ae39096 0x213e17182e505ee))))) (q (q (q (q (w 0x2b963de80ed0eb1 0xab23d1c7a30f8d 0x1232156c4411396 0x2584399448d846a) (w 0x2ebc24c8639101a 0x25843e84af191be 0x2ebc24c8af10e5a 0x277c490496191be)) (q (w 0x30c2578c9610666 0x38c5334af786e6 0x30941e58ce719ee 0x11b43b988550aaa) (w 0x11fc670836f06d6 0x226c50685791a56 0x19845cf8af10fce 0x258419a86cf0bca))) (q (q (w 0x2b463a8a18941b 0x7bc18481470292 0xacc17786cf0a1a 0x21320a3c64b0f9a) (w 0x31d20a4c4790566 0xc1c0a4816b0452 0xdbc23c8375028e 0x28344b0849908fe)) (q (w 0x1cd40c386f6828f 0x51c57b4149994a 0x51e46886cf12c2 0x1f621bac4710ee5) (w 0x964423450d87ba 0x112e2f4844a8c97 0x33840c787f512b9 0xbbc6738b470def)))) (q (q (q (w 0x16dc4ef8ce1045a 0x1b3c53a889b0aee 0x51e4d888d1028e 0x17b414689bf0ba1) (w 0x2c246078bce8f9b 0x51c6a647cd8f9a 0x213629488e2908f 0xb7c01f82190d29)) (q (w 0x35e44e7403f85c2 0xce2471c34b1316 0x2dda472cbaf11ca 0x1d6a12bc25304ae) (w 0x306c3914961919e 0x188631082ea937f 0x275a4e7cb5f13a1 0x17524ebc4b31402))) (q (q (w 0x9dc215810109f6 0x283660086408203 0x32ba035c06b09c9 0x2832272c0bf08d2) (w 0x11a447d41018202 0xf42080c4e50202 0x11a465783551396 0x1d8a080c0310202)) (q (w 0x126446f8853137e 0x183447b8c2108f2 0x19f2080c75d0202 0x1c8c46f87630932) (w 0x14c415644e590a6 0x21f643e82ac8cfb 0x139433a831f1535 0x237c3b1872305fa)))))))) (q (q (q (q (q (q (q (w 0x7ac52289c910a6 0x139446f80bf07f2 0x31a17ec9b11842 0x139443e82fd1252) (w 0x2fc61089b11792 0x271c080841e817f 0x11f424741018eba 0x106c45c874c85fb)) (q (w 0x1c8c2348753150e 0xc7c6438760863f 0x214c39187550932 0x237c3b180bf0ebe) (w 0x12645f78722817f 0x25bc3b18bc910a6 0x1d4218fc75f11be 0x2e9c3a98503135a))) (q (q (w 0x1d643aa84691396 0xc7e18f875f017e 0x2be420fc927099d 0x1ac5e48337177e) (w 0x183418f85b511be 0x13964ef80bf08d2 0x126427285d716b9 0x214c39187631792)) (q (w 0xc7c2da88df00d6 0x1ac5e4841e89cb 0x32bc18f85b511be 0x275220fc0bf09ca) (w 0x107c1fc8a55049a 0x2d82126c4e5017e 0x1c8c3b18bc90932 0xc7c2da806b10a6)))) (q (q (q (w 0x2fc27289d50ace 0x40412684e911be 0x237c5e48763063e 0xfcc164886280d7) (w 0x1d6205fc85711be 0x25c43ae41018c7a 0x237a126c73d102a 0x1a841bf42c986d6)) (q (w 0x107e21f8a20863f 0x198c40881010e71 0x1a6c11d86408203 0x107c1fc8b3f07a2) (w 0x93220fc2c9095e 0x12cc24c81010b1a 0xf2c1bb8863019e 0x237c1f983d100ce))) (q (q (w 0x40620f88570592 0x4040b588dd0301 0x237c05f83f3019e 0xb2420f885710c6) (w 0x162c3eb40bf8966 0x49424a40cf8fb2 0x4962c9873a8203 0x1f3c09182a10e59)) (q (w 0x15fc4d44123985a 0x496092872e8303 0x27a2126c2f50e5d 0xae438942a189de) (w 0xfce0bd86ec8593 0x3a20fc17b0de9 0x32743db443f8b26 0x13a612c8a9c89cb))))) (q (q (q (q (w 0x140e3ae81710e79 0x2092306c34b1601 0x62438f8701089e 0x1c0231ec183030e) (w 0x274a3a9c8250322 0x15e42ae475f800a 0x2f441d18a3a8abb 0x1af619b86bc90fb)) (q (w 0x1aae19c898b0d55 0x1a5a45cc4f91ac1 0x236c0184697896a 0x25c62be86530736) (w 0x17b43288b3d0061 0x604291893d181e 0x2f0c1a885330a5a 0x14ce5e989710672))) (q (q (w 0x8419284f512b9 0x1c140c4871489eb 0x63c0c187348e0b 0x2eac3df47058e0a) (w 0x2c61b380b092bb 0x21cc23283851a51 0x25c642989dc86cf 0x26b63e189cf091d)) (q (w 0x26fe2b88b9513d5 0x17942db89df0905 0x1bf40bd875c8907 0xfce1f9874a9393) (w 0x5dc0bd83b70dc9 0x277620d893293a7 0xc72288c38b0a21 0x74c462431d9366)))) (q (q (q (w 0x283624f84d883a7 0x286603e80f502d1 0x1c5a533c12f092d 0x1ffa54dc7190b22) (w 0x1404407882f170e 0x1d52280c6cf0a0e 0x1794476441f883e 0x272c1cd8ac48a0f)) (q (w 0x8a6114830a8fff 0x31a417c3851501 0x91c64d48ed828e 0x1f42540c3250642) (w 0x2dd42b047f58fea 0x1adc3d64ac58716 0x123c0d087ac8d6f 0x2dd40284af1895a))) (q (q (w 0x1ec4e1838700b2 0x5ac310864080b3 0x1c8c3d685df095a 0x168428545df8e5e) (w 0x1cca1a4c6930692 0x177c190450b8c72 0xc3c49583170cee 0x163c189872b0576)) (q (w 0x16863a087290c76 0x190a310c87709d9 0x7f22cdc6730b36 0x2d414d87bb0f62) (w 0x56c12582830352 0x1a4c19082e305c2 0x2d633a82f70c6e 0xa0e54a89f50ba1)))))) (q (q (q (q (q (w 0xa6e099807702d1 0x181433ac4c30ec1 0x21de12786fa8e53 0x2a3a4e1cbb3151d) (w 0x303c5774af790fa 0xa6418c4af99822 0x1292583c4c305b6 0xa242e884a588b2)) (q (w 0x95457c85e918f2 0x14c457b8b0704b2 0xfc414c8611002a 0x5ec3494af78c16) (w 0xa3422085329617 0x2abc2e88273152a 0x1c043658b0b19a6 0x5412d825904aa))) (q (q (w 0x182c1f882990c22 0x181457b876105b6 0x24b2557c2470986 0x8ec2528aad0b4a) (w 0x331c09780b519a6 0x2abc38085c502f6 0x184400a8b0704b6 0x210c26187610532)) (q (w 0x2bdc30583f109f2 0x16a425344a58c0a 0x129e1aa89311526 0x4bc2538a490fed) (w 0x96c380817b198e 0x184400a84a50c82 0x181457b87610532 0xa7c64044a58986)))) (q (q (q (w 0x1d846638879053f 0xa6466984c30c0a 0x15ac0e145a995ee 0x184400a85c582d6) (w 0x30da496c6050532 0x16a429783391106 0x129430583f1125a 0x4bc30880150a5a)) (q (w 0x2bdc3b08299198e 0x2bdc3fb84c30c0a 0x219447f45a98c0a 0xf4446383f901ae) (w 0x181457b84c30ec2 0xa64308801506aa 0x1d8414c8cc718d2 0x130c57b892d0c0a))) (q (q (w 0x2c1e4058338955f 0x2c522d4caaf0b51 0xff443988ff031a 0x184400a83ef07f2) (w 0x33bc30287610532 0x4bc30583f109f2 0x1d8425285a9198e 0x54261860515ee)) (q (w 0x293c06b82990c22 0x63614c8611002a 0x29b2013c667004d 0x119438f8a6d82f2) (w 0xa6430880150c0a 0x1c043d2840b11fe 0x1d8409783d5004e 0x210c0c687f706f6))))) (q (q (q (q (w 0x181430583f109f2 0x2bdc26185a9198e 0x12942d840278532 0x331c4968878831b) (w 0x181457b87610532 0x145422f80d70986 0x184400a8027031a 0x1712013c2990b52)) (q (w 0x5457b84c30c0a 0x27da0c6c2990c22 0x13e442187610cc2 0x130c2d48cc70c0a) (w 0xa64013841515ee 0xf422d4c60b07e2 0xd544c585c598d2 0x109c0c685a90fee))) (q (q (w 0x184400a8cc7004e 0x1d8430583f10532 0x9e3028af70986 0xf2c6bf8897174d) (w 0x272c0c6c03106aa 0x9c25282708797 0x1296234881c804f 0x19022d4c2550c81)) (q (w 0x9cc0d9892d811a 0x13ec2e985a9189a 0x1ffc13889cb0a9a 0xab430f853f151e) (w 0x183c30583f10062 0x22a4308801508da 0x12320d9c299004e 0xe9c0d98a631ac6)))) (q (q (q (w 0x11b45478ba704e2 0x9c45482db1396 0xa6430880150062 0x2a3a0d9c60b07e2) (w 0x24cc3ac448d8ffe 0x238c1bc83cf0116 0x109c4c5848d0d86 0xc40d984150856)) (q (w 0x184400a8499057a 0x22a4307860b07e2 0x842045c299004e 0x15cc3ba85af046a) (w 0x6ce1f78a63070a 0x20721bcc42b14d5 0xa64307848d9606 0x20f4371881c8a7f))) (q (q (w 0x182c1f884630eca 0x184400a846d0116 0x9c30782991152 0x11a4238853f057a) (w 0xa644548611002a 0x11a42464027804e 0x5445484710c1e 0x2a52045c2990c22)) (q (w 0x179445e85cf0856 0x15dc5e38a74891b 0xb6c32d848d09f6 0x54547860b07e2) (w 0x14fe14c88a90c22 0x14fc1168baf1551 0x184400a846d08c6 0x22a430583f10bca))))))) (q (q (q (q (q (w 0x129404584d70532 0x183c4548611002a 0x2c4c40e43f18532 0xfc441e84690116) (w 0x183c32d88a9057a 0x22e14c8611002a 0x8b20c9c1930535 0xd54583429b891a)) (q (w 0x1454061845e87e3 0x187c246c5cd0ba2 0x6b44c48782894b 0x19cc5f441a98352) (w 0x56c0368126835b 0x2e3c4be406d82be 0x1a84519453f8932 0x84e18782128ba7))) (q (q (w 0x196e180857f0ca5 0x138424d83d90d69 0xc92270cab3169a 0x2dc24b43258042) (w 0x1ea205bc12902b6 0x14c10142138426 0xb8c24a821b006e 0x2ebc32b4037827e)) (q (w 0x1074073836880a7 0x80e0f98ae6827f 0x314a10dc3ed1775 0x12cc34f43698042) (w 0x19ce1998b2c883b 0x1c6a34fca690615 0x2a62361c70f0b1e 0x2aec2b08ac50482)))) (q (q (q (w 0x1c8446f85770ca6 0xf3c38b87131a0a 0x2744233838511b6 0x1c3c234871f0cee) (w 0x18042cf87188eeb 0x1c3c6c2871b0cee 0x243c38b84690e3e 0x1c8431488988b3f)) (q (w 0x180438c85910b3e 0x167e234871f0e2e 0xc7a314c90f099d 0x162c38d856b02d6) (w 0x1c2c30280210c52 0x236c1cd839d1362 0x1c7c4e887190b3e 0x118438789f108d2))) (q (q (w 0x1c6c2c68774863f 0xe1446d871711a6 0x11a438789f1063e 0x338218fc46113a2) (w 0x165432084cf061e 0x11a438f86770c02 0x2b3a2cfc717063e 0x167c38d89f90ae6)) (q (w 0x167e23089d108d2 0x2fec18689910e15 0x13e4481821d0466 0x8760b582470ae6) (w 0x1c842ec866f0c2d 0x87410980fd0bfe 0x11a438f84670ad6 0x15cc2d786d90a4e))))) (w 0x167c23089f913a2 0x43b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053941280395296874),(10,14362787926),(12,1121528813467697312),(16,129),(17,116009685147786),(19,132499137585207),(24,133605495595214),(25,900811744359817350),(26,1139543211977072800),(27,166075409194569132504813759587516560916497),(31,2474716445159191657735386458103848),(32,544755279439118145865691332752),(37,517946396431818774),(41,9335151509361906909341),(44,936862535705043083),(49,113263389532307),(50,517946396499173414),(53,1013431425616298014),(54,963137300016918435932225585169),(58,193138594659002634868287946758),(64,1040445877024596103),(68,75264524642109967228846280),(69,126451823632439),(71,4501537040870077300768),(74,136904298864847),(76,1013430876665798801),(77,1139543211641249949),(78,12214722614),(79,66498631664601462463430801),(80,9335174025161289031864),(88,136128400686889749762659555718424179056646),(89,1121528813870391469),(90,450647957179610338971116322833),(91,4501415422235299274771),(92,2028471242300489109506482273075206),(93,8117414157133615882380),(95,1139537164663234671),(98,1053955574717079606),(99,8188248174),(103,1080992565912526906),(106,139104932864221),(109,8264979100320919912480),(117,837755294745616406),(123,716156463526002742),(126,76473708765686172778922184),(127,1121523315976560841),(128,4501419935183594283037),(129,614088989947994790009343574168),(130,508950193568473105),(131,9298240006262598221958),(136,596734554919356978718689050764),(145,837756402578743323),(146,1053955572972249116),(147,117570471193471488694116358),(149,1139543212648267893),(154,8855279414832968810608),(155,8855270421928506237040),(158,517963990765395993),(159,302093036255010696651549655059),(163,16711630971),(164,123155772473377),(172,14362001441),(173,17594266632214),(174,17594266632206),(175,17594266599438),(176,17044175241230),(177,139104395845833),(179,1139547610023592096),(182,409857804741091353),(185,436899193714614294),(192,9335137995814782705837),(198,1094501717876859088),(201,716158662482206859),(202,517946396431851546),(203,9187564043226314358990),(204,1053965465556934752),(208,123708950913169),(211,123709823328401),(212,128648968003619),(213,73446855664506345412321311),(214,563003285842821152),(215,91819019944070),(216,94018043199622),(217,8892389103253648261258),(218,124804368777350),(219,20605305834445075151186452002658992134),(220,95117554827398),(221,4243142982560129671193),(225,1117015863494377505),(228,98531808189608669443899464),(231,8892398125847945208020),(233,9335137998015416565948),(235,1080977166776877137),(236,819750800968704134),(237,6862837357200896417807),(238,1085481322133446801),(239,563017027590438954),(242,1728663),(245,76171514199766513923891408),(248,1062978719844016334),(252,1121528814205984976),(254,1193225992035504769351963476334033625973735442),(255,9335169527061703041229),(256,1121523314097250473),(257,127006882013353),(259,76171182131347189529133243),(261,355801964828868625),(264,837765199746654346),(265,1982578),(266,1053944579064422538),(269,1058469621383405766),(270,72846451614926928132374552),(275,1121528813870252205),(276,623984650916158647625929859208),(278,1139547611231649980),(282,71335294263840300300902575),(284,56221839815635784063762582),(294,927827290380279867),(296,277328793864097631546246447120),(299,6641625099887354978334),(305,1080965627274182828),(309,576525631207882811),(310,121509860958346),(312,16175046832),(314,936862535503962257),(316,1094498968694907027),(317,837769598330101906),(318,1089973376620331187),(319,1085491219214500000),(320,1085491217066885265),(321,614091709883496945490031198354),(322,9335137998015013953709),(323,136354475983053),(326,139102986346675),(329,134702591033512),(333,626472924476808984064419119286),(335,4612221979222329262103),(336,8375339773454902059063),(342,132506722214088),(350,126456051982426),(356,83568923975735),(363,576490992094666777),(364,517946946456313882),(366,1058448728246075526),(373,1013423729169260689),(374,1094498968627724434),(380,4612231017210325721117),(381,1040455773166362759),(382,1121520012877856801),(383,8560329705974331482318),(398,133606435250380),(399,1013428123859533848),(401,4026925088),(402,3758489632),(403,927827290380050463),(406,117570471175457090184601610),(407,1035941176207663182),(408,2312449737668424269810952225439778),(414,968389381894381703),(415,1053968768856678506),(418,47757182096774669063684125),(419,194620672491619),(420,38690238422646651359813664),(423,1085481323139948679),(425,1135009371282956318),(430,316950433232153379682829066271),(431,9298244509318174605513),(432,69521130730605173451858054),(433,136904298438801),(435,8892389107651829088409),(436,32989040074777),(440,1067481219825541326),(442,136901681160278),(444,9003105606938956046483),(447,8892393607397393236000),(448,8301958157414907936913),(449,1085497266461343889),(454,62870636662092568835793031),(458,38690127670121315522838554),(468,9298244509318241714317),(471,74962367014719950362837190),(475,132506251927705),(477,109407245885471),(478,563016477834666016),(479,78617229123610),(480,4169428084752130891790),(481,1139544311555612853),(482,1121528814138884321),(483,1139543212648169641),(484,63172277740117775260721295),(485,133606166733015),(493,30238650343438),(496,1080987069696835665),(497,117269494288329120636485649),(504,8523364152535823220878),(505,819742003264143393),(506,72845344589573134576918664),(511,66496823744058005826723980),(512,123709488242833),(515,123709286916241),(518,9335174030106943537182),(519,136904768463029),(521,73753440528493400023326749),(523,968388832742547601),(524,2332724720236450689190755142156294),(526,1139534414273028249),(527,86871083008033),(528,136904298963101),(529,12470512451469814947858),(530,97314899681312),(534,76171181910625720629411872),(538,11327998198126752551818059643479550248442963230754),(539,1139543210836074669),(542,133605831123122),(543,8633886968998272032847),(549,1121529913650462901),(551,139103321661585),(552,75264598406561666725937320),(553,64877025181718),(554,64877025083414),(555,4353823459647710224415),(557,113809252556943),(570,1139543762404122777),(576,1117015867253219528),(577,76473745663670222505738424),(578,9335174029561348718773),(579,1117015866649149592),(580,1117006520397512823),(582,73753441163577923699622035),(583,86871888822305),(584,549489738181656650),(585,43432789884945),(586,549489738181591066),(587,549489187821797402),(594,75264598438096210168004755),(595,72846304045475188767637681),(596,138553498763357),(597,66524480462880),(598,86871888756769),(604,1008906382692761633),(606,1035951071812313184),(607,62128916791313),(608,1135033562149388407),(609,159),(610,436896997308817433),(611,544988886527975456),(612,436881601528569878),(613,63228026216518),(614,1117021362663121002),(615,70376932425838),(616,128653062004760),(617,2596457951153568316700270065582106),(618,927828394321231905),(620,66526963794000),(621,53332488618016),(622,1053929179525505054),(623,302090920856209824533436432410),(624,1010197761372883686390122430496),(625,508960090381090833),(626,837769589873172507),(627,6510215200),(628,9335137998015349252265),(633,53199119357155448965939336),(634,8264979098123842814000),(635,436879402505281550),(637,15705358563),(638,16242229475),(639,16242262243),(640,133055269224549),(641,1080950782457413665),(642,9334975834338937225364),(643,1139547611231527100),(645,85770161840156),(646,8855274878243026100282),(647,1013424279260496014),(648,1058459725174530187),(649,9335147007963584798933),(661,76171477315286115515269330),(662,1085494518957662409),(663,1139544311555875029),(665,76473524293739636361691324),(669,1085491220020101280),(671,74962293205195963123900509),(672,8892285521011907362985),(673,1139547610761887925),(674,623996742093032377856596467912),(678,121509995208846),(680,9298276038911934242894),(686,1139539913509404845),(687,8670987641972487217325),(689,9335174031210683621558),(693,1085491220020125856),(694,576493191654793245),(695,1139543212782420168),(701,7896161342680993431751),(704,66523205206033),(706,819742001318256710),(707,8634008583232654786698),(715,14462751817976563679310),(717,309521886228307428464094838833),(718,5132066197616804104223936564838598),(719,8671005666267272249368),(720,9150287690828868345884),(721,1116994974383554617),(723,100063746375734),(724,16174686381),(725,8892389113699075989684),(731,16711778457),(737,1013409981985144886),(738,62871780463769990797197343),(741,6715331001493094449206),(745,9150404799263123406880),(749,4612194984015260246045),(750,8855491084562996314142),(751,711654508266266652),(752,6510215199),(753,1085497268072161446),(760,1040445326866129038),(762,1139545409590984885),(763,9150688575525389566132),(774,8670938105125499658439),(778,4612231019409416093728),(784,1013430876330262681),(785,16108036281),(788,128651451351150),(791,16242262139),(792,576523981604741207),(794,128653330440220),(798,1139547053219913757),(800,174),(802,1013430876330262673),(803,62126165327889),(804,76473450484245343788908701),(805,1121528812326477993),(812,1116978477548183583),(813,1139543211641364653),(814,67078330433646),(815,8855274878242891710496),(818,131957100494959),(820,1080966172666748955),(821,950361788171845811),(822,139625333820366862),(824,117570803266390011985125382),(825,9335169526511208890573),(826,16643981342),(828,1139534413400637597),(829,67078330392679),(830,1121528813870358728),(831,576527830231138359),(832,8892389117548709028049),(833,14351864145614343323654),(834,76473450358130253859586080),(835,9298276039463032750258),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,123616354679162591376637986),(840,8892375602350840471697),(841,68723436552224),(842,32040223802813787805122570),(843,1139544310683238557),(844,136355683680375),(845,1139543212648169648),(846,517967289569173526),(847,76171514199764861837590708),(848,136351656902713),(849,1117021364273741935),(850,76473745650166570851860680),(851,123705595469969),(852,711649014735487006),(853,9187564032779678744752),(854,3187015),(855,14647165200672710262850),(856,3219811),(857,1134992876326101023),(858,15052993570294320398402),(859,118208104464417),(860,127008761258150),(861,34458149440711615975153682),(862,9187564045424532250829),(865,1080977170468036632),(866,1139544862318100653),(867,1080944184179867760),(868,810742502202245148),(869,1116991675178483832),(871,1982587),(872,62128917176352),(873,1139534414742790297),(874,66524144877606),(875,391843406298734618),(876,1085496718383653069),(877,1094503917571096746),(878,1085491220019667089),(879,7896026148918587023386),(880,436892596644823057),(881,68725987041312),(883,1135035762783256687),(885,1044962122311000233),(888,626468390562259068385643585740),(889,1139540463197847709),(891,1008908581313929249),(895,53332421115933),(898,123155772538913),(904,963870386419859479),(910,53332421107741),(915,47833453879327),(916,136347428249630),(920,1085495068646301872),(927,1139543212648005808),(931,4612203982418153299997),(932,9150404799263593168928),(937,1117015862554853409),(943,8966153565948462940307),(946,76473745663681218024734920),(947,3549842618942379264985581572317206),(949,819735405792378934),(951,837749804301860987),(952,927840490828922958),(953,14362820694),(956,55616380669045303061651592),(957,531454995955179545),(958,1008886590141939808),(960,8966180598543021744334),(962,66800678634040638034854036),(964,1139543212648112304),(966,5111783787710920992413176068178065),(968,1139532212363542561),(970,70729872118832601561677962),(972,76170960720867712788824160),(973,1085466478256726191),(974,62128916733969),(976,576514084456497184),(977,1135009372893569078),(978,132505379938449),(979,563012083009683516),(981,914299450007707730),(982,123155906789409),(986,126458199982199),(993,123155906756641),(998,76473524199149199772975272),(1005,1135030262003638302),(1008,136355683942519),(1010,1058470171138973835),(1011,9335174031207529119901),(1015,6510313504),(1016,68727597850734),(1018,123157785567328),(1021,963870381855465495),(1024,569517102465632846535715504184),(1025,9335147005214604058805),(1027,9187573055923462529205),(1028,1121522766152777752),(1029,113813212414094),(1035,936862535235526801),(1041,927828394858102817),(1047,71032730763038616022532234),(1050,1053965471932342368),(1052,72543444887762050702589977),(1056,8634004054889317974046),(1059,12483256440),(1062,545000433682014264),(1063,76171255409324907253022746),(1065,123709890822301),(1066,1099011914909532372),(1067,131956832059503),(1068,1035906536960811024),(1069,128657893843040),(1070,14228791499),(1071,1067469673812541582),(1072,132506990543049),(1073,131956831797359),(1074,3579078210303484485654),(1075,1058459725644046478),(1076,932357836364963985),(1077,265729972281516054),(1078,15101141145),(1079,8264979067335235330075),(1080,1094503917638443206),(1081,14430077081),(1082,6510305309),(1083,1053921485226065969),(1084,409860003831472150),(1085,1035930175721955355),(1086,1121528813870227632),(1087,576527829895405623),(1088,1085494517279613073),(1089,1139543210634641553),(1090,576523981604839483),(1091,571983915489858026226276548746),(1092,116562125701262),(1093,76171292834334579537576138),(1094,116562259992721),(1095,1058459725644292241),(1096,76473450484245341574242449),(1097,3579078225698459410463),(1098,1080949679992578107),(1099,133606435250377),(1101,15704998011),(1102,136354878636151),(1103,131957100691567),(1104,409860003831472142),(1105,436899195593678862),(1106,819754099772031030),(1107,136353804632183),(1108,136354878374007),(1109,616566985867709923647262515232),(1110,123155906691105),(1111,7637848342013284106256),(1112,1058472916629209118),(1113,67078129041505),(1114,9298276039463032791218),(1115,508960090381475872),(1116,1094503917570711699),(1117,563003285842771994),(1118,1139547611231699154),(1119,9298244509316563935374),(1120,8117283551094550700171),(1121,563003283695140895),(1122,1139543212648366288),(1123,1040449725315334286),(1124,1139547611231568050),(1125,1053956125748215946),(1126,8486466158589753491595),(1127,68727396507755),(1128,16912957563),(1129,9150670557277851410639),(1130,63227757641750),(1131,56630687948822),(1132,563016477834674208),(1133,1040449725382910154),(1134,1139534414675706009),(1135,139103322218696),(1136,70376462573671),(1137,8892299034010014261387),(1138,9335137985368885264541),(1139,1121528814138876129),(1140,1117005969500332110),(1141,963870386419589150),(1142,136901680873582),(1143,1117015865104793657),(1144,68008792688825782694953014),(1145,563016481593065532),(1146,14315123807345938333762),(1147,1117010365936230430),(1148,123707273191543),(1149,1116992773750186014),(1150,1080977170870689822),(1151,1117015865104982112),(1152,1139547611231699122),(1153,1094504467595583658),(1154,1139543211977187537),(1155,819742001720664094),(1156,8855446061757975937056),(1157,968388282987126926),(1158,4722911482202070376473),(1159,1917051),(1160,9187564039927443488925),(1161,1139544311152943261),(1162,1139543210836205744),(1163,69823804979456633566838958),(1164,1085494517078286505),(1165,927841586246377526),(1166,16309305557),(1167,1085497266528559277),(1168,123160135016604),(1169,1080992564033478686),(1170,1044962120432017583),(1171,1035941174596984862),(1172,1053955573106466846),(1173,138550948626493),(1174,13892706443),(1175,1035930179346415677),(1176,1044962122311327951),(1178,465513817596995778698006904906),(1179,579423645832226594168253448272),(1180,66526963695648),(1181,64684246675877797279555598),(1182,132505111175335),(1183,9150670557827942441133),(1184,131957099716711),(1185,1040455772629491847),(1186,8486340030308973068315),(1187,837738256677683232),(1188,8855446075509857976462),(1189,131957100232815),(1190,1139540462124204220),(1191,576525630872313915),(1192,563010982826958928),(1193,1139539912234213546),(1194,1008919576832491553),(1195,73148277191870781319282710),(1196,9298244509318241452204),(1197,136351858475181),(1198,8634112154473641828406),(1199,9335169527061703000269),(1200,8633787863964591202334),(1201,113812742193233),(1202,1053965465220816927),(1203,4280162589091381600311),(1204,4353949547791886106646),(1205,1135043461982617789),(1206,1139531664017686696),(1207,9298275992726473170974),(1208,1013424278790725789),(1209,1117021357562339383),(1210,131957099815024),(1211,8560329705972183711912),(1212,12215115830),(1213,138554572234864),(1214,1135043453593067613),(1215,1139544862318362829),(1216,1085494518957334697),(1217,69823804902845401987997718),(1218,819723858168168480),(1219,136349642858551),(1221,132505379938511),(1222,129207784136843),(1223,70730425516637467043291167),(1224,66524144861216),(1225,1139543212648317098),(1226,576493191654801437),(1227,563016481593237607),(1228,1139544862318485724),(1229,136355885498548),(1230,819738701105192983),(1231,4464643520833666670617),(1232,4353949547791953354774),(1233,139104060407989),(1234,8744306190573187645514),(1235,1139539913106628796),(1236,1085497268072218825),(1237,1116994972370288697),(1238,968360791504986145),(1239,1085497268072366249),(1240,183),(1241,133606435250389),(1242,391843406298734606),(1243,12214255646),(1244,576527830633791543),(1245,623989485475450694262982262814),(1246,1040449725315375251),(1247,9335137998015014084814),(1248,1040449725315760270),(1249,1121528813870309583),(1250,968390482010407111),(1251,1094506661450473502),(1252,1080950781652107297),(1253,1810641),(1254,936862535503962271),(1255,123709487816849),(1256,15101255884),(1257,8892344039765488967711),(1258,9150670557827942711496),(1259,9335156006914488533149),(1260,851282596235452572),(1261,623994322211908979632065740830),(1262,4243165518152532975647),(1263,16711950540),(1264,37783433413511580656353362),(1265,98416425255046),(1266,4722929499351439794280),(1267,517963990765592607),(1268,4243192539750297198647),(1269,9335137998015013961932),(1270,64684246675877803051376722),(1271,927843788423544859),(1272,123709286916303),(1273,1085491219147604166),(1274,136355885326525),(1275,36876185511350615042121759),(1276,132506252378321),(1277,1008919575892967457),(1278,85768417263649),(1279,69823804974949733592563880),(1280,123709823721632),(1281,16980476117),(1282,56221766037669437796352171),(1283,433326771706860244160326934561),(1284,8670987630424460845202),(1285,626470506182420868841535291536),(1286,563016480385097808),(1287,76169041809058652980764698),(1288,117661570228358),(1289,86867928891425),(1290,837756402512576655),(1291,576493191117905937),(1292,5903674260600472608903),(1293,67707963312575267686416417),(1294,8966135548799832473746),(1295,752166012648308758),(1296,128658297176175),(1297,139104597410001),(1298,391830761847865369),(1299,563017027590438938),(1300,391843957598109727),(1301,531472589483597849),(1302,1094487969752801310),(1303,1099011915513651410),(1304,139104597278893),(1305,66524480471072),(1306,1053965468711075873),(1307,8523413684433464967302),(1308,109409326522390),(1309,1121528813870252208),(1310,116006396289046),(1311,139104396075209),(1312,15101165721),(1313,8855364996965891448886),(1314,1116992773749678110),(1315,1117024661197946937),(1316,355801964828901393),(1317,9335137998015013961908),(1318,1080990366889271354),(1319,1040449725517127830),(1320,83015275634702),(1321,1139544862318485692),(1322,123709354016928),(1323,8375371313497647243314),(1324,4058765631409378418702),(1325,1139539913509298381),(1326,936862535235395729),(1327,66528239034471),(1328,1085496717980852429),(1330,391843957598208031),(1331,4501415426636164587551),(1332,1121528813870096557),(1334,436879402505289753),(1335,1035930181091385402),(1336,47758325821928834941206558),(1337,96768433111182),(1338,1139547611231781084),(1339,1139544860908757149),(1340,1139547611231649965),(1341,66496823744058005491163275),(1342,1085494518957400233),(1343,1008923428546789520),(1344,71333006696401535869845536),(1345,247715573772009497),(1346,1139544861915750605),(1347,187),(1348,1139547611097522401),(1349,16242073746),(1350,127007083511974),(1351,16711868620),(1352,123709890470041),(1353,1040455773166624934),(1355,131948845293658),(1357,1053968766843346968),(1358,9335137998015349260457),(1359,562982392705572889),(1360,594267438040075142523951243289),(1361,1135020362305347662),(1362,1044962122311319758),(1363,5030631863957386563715866889134251),(1365,1121528814273126615),(1366,118211661652110),(1368,1062978719843991756),(1370,114906951852064),(1371,9187564045425672847533),(1372,562999985160208413),(1374,1044962121573064870),(1375,576527830432489551),(1376,1053956125546889354),(1377,4612235507613666000927),(1378,1062978718636040331),(1379,9298244509318241714379),(1380,1117019165250486383),(1381,86871888314401),(1382,1058470170803470504),(1384,132505379897520),(1385,4501523518525920698442),(1386,4243142982560129671199),(1387,3357699264821437128733),(1388,9335169527061702738093),(1389,3357699267022003896351),(1390,1135033558256984175),(1391,563014832191553595),(1392,73450914556265487358607560),(1393,1135039062928752751),(1394,8486322015906839584791),(1396,114907086069792),(1397,1121523315976364201),(1398,1121529913046130869),(1399,1121528813870399654),(1400,113810057953313),(1401,914281307998478367),(1402,1139544312227045589),(1404,9187564043223227007144),(1405,1117024664487215302),(1406,995362593965752394),(1407,9187527987483609186358),(1408,1058462474557808840),(1410,851278747542053002),(1412,98968060395688),(1414,9335137963375833579550),(1415,68723436568602),(1416,576514083986726944),(1418,436866758121570326),(1419,8892393620597372199057),(1420,4501442453732627988506),(1423,3357699267020460384281),(1424,1139547610493149365),(1427,1013423726350540953),(1429,1121530463137374361),(1432,1094504467595583690),(1434,576525630670856271),(1435,1139547610023583904),(1439,1053956675907190982),(1440,47834259185695),(1441,129207784546474),(1442,1139547609687875765),(1444,9298244509318241714380),(1445,9335151511563212128460),(1447,63228026216470),(1448,1139531666299461789),(1451,1139539913106366621),(1452,7600896314770914394139),(1453,819687571398582299),(1455,123708816728209),(1457,117659958960218),(1458,1139544860908806301),(1460,1121523315976298665),(1461,8855364996965891227680),(1462,837768498281513018),(1463,1121529913046376658),(1464,132506990485680),(1465,9335137998015416770772),(1467,810742502202261534),(1468,1044962120432017577),(1472,4612167956919938048026),(1473,1094503917571063974),(1474,1058470171206344843),(1477,1094503917638443174),(1478,562999986703556637),(1479,1139543212648267957),(1480,9335169526511208620205),(1481,544757697290793403921059741836),(1483,1139539913509036205),(1486,711652309847171095),(1487,1139547611231781052),(1488,1139547061408858332),(1489,1085495068646342832),(1490,1008908581582118970),(1491,14832722120),(1492,1139543212648366256),(1495,139103053611165),(1496,1135007168165494816),(1497,9187564043225576104141),(1498,1085496717980590253),(1499,1139544861982433437),(1500,1053944577587634200),(1501,1058460275534569670),(1502,138549069307934),(1505,139104396075212),(1509,8892141388778314014750),(1510,9298244509318174744777),(1512,1121528814205984944),(1513,16980254908),(1519,36876591447815424607707186),(1521,98967590625448),(1523,123159665287320),(1528,114912791191690),(1531,515045623493308057539496787994),(1532,9150666051479267508390),(1533,8707921672960638042284),(1535,4501523517975896342554),(1537,9298240006267967209642),(1538,1089994269488054294),(1539,8892389116999019921579),(1541,102264246067216),(1542,123709890945181),(1543,124806650757288),(1544,98967590600871),(1546,517963990765592601),(1547,8486515701484189466785),(1548,53330340872224),(1550,9335169527061367193780),(1551,9335174031210079502548),(1553,1040418382992457758),(1554,1121521114201645228),(1555,139103322218711),(1556,4612235524110098858013),(1557,76472675437228434505547921),(1558,85765866643483),(1559,75264524642109965081100456),(1560,1139547611231748280),(1561,1008919573410086987),(1564,128655343706227),(1566,963853886832238615),(1567,517946396499173398),(1568,1008905284121591904),(1569,6715177859310191861792),(1571,7896044219949998620695),(1572,963870386016215063),(1574,1035926881885814886),(1575,1085495067438088337),(1576,545000433883291704),(1582,1035914785915191329),(1583,1117027412125221016),(1584,3357573164031870754841),(1588,644064778452729887),(1589,1116992772810154000),(1591,114363102445583),(1592,9297807593624872656977),(1593,8892393607397661696032),(1594,123155504037921),(1595,1080949679992332315),(1596,1121530463808970936),(1598,74960116142588953004081182),(1599,9187573052624927580329),(1600,68723436617760),(1602,138555110105268),(1604,3209999211442194341917),(1605,1139547609754738841),(1606,102265185591326),(1608,1116992773615968284),(1609,436896996301987866),(1611,644064776640782365),(1612,134702188298408),(1616,76472675473257231524511897),(1617,1085494517749383337),(1619,128656685785178),(1621,1117005969499996217),(1622,9150404814659709632569),(1626,74961702814824861019668632),(1627,1135035756072149085),(1628,9335174030110903369933),(1629,98967926169768),(1632,126456051982451),(1635,136351656632410),(1636,1053944577990287390),(1637,1094492369276207272),(1638,138554170097787),(1639,9297996769550045282318),(1640,1135009369000501275),(1641,1135043457754038391),(1642,1089973375009251358),(1643,138554706968699),(1644,1116994974384054330),(1647,86871619936289),(1648,102264782938136),(1649,1117024661198004336),(1650,123155906248737),(1651,102266796204086),(1652,98967590600794),(1653,1117024663345487984),(1655,72846414748457629229113520),(1658,136355684073591),(1659,113262180917326),(1660,9150666051479267893455),(1661,1040449725651345550),(1663,7600770189238376595486),(1664,13826056343),(1665,7600743167640612773912),(1667,126457662529626),(1668,837755300987248698),(1669,1080990369439408224),(1670,9297870667660967288857),(1671,8855148809893817745441),(1672,1085491220019675289),(1673,1135035764393869423),(1674,1035951073422860384),(1675,1135033563760001135),(1676,8486150853280932290575),(1678,1053968769125048378),(1679,1053968767111782428),(1680,128658296397914),(1681,8265069188807282606112),(1685,126456320450662),(1686,1080966173405634672),(1687,1116994970424639603),(1688,1116958684795871261),(1689,86871888060443),(1691,1117024664419237999),(1695,626446022704158281875865084041),(1696,131953878589552),(1697,56825306493165181198278796),(1698,86871888371745),(1700,1035914782559707169),(1701,5829828728713110102049),(1703,76473708761179823500034248),(1704,626472622171603138406864552143),(1705,74962367019223544285446278),(1707,76473708761179823164465352),(1708,37783433413509930180894779),(1709,1035941176476033082),(1710,1053968767246000158),(1711,37222846517226809697148522232261279888),(1714,837756400364691489),(1717,9335151500564874297500),(1719,71335294236807155986841738),(1726,1040449725517127703),(1728,1094498968694874259),(1730,9335137995266167857359),(1733,88519075127344),(1734,4243016880121228550169),(1739,8671010169866900078799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc10985ff13c9 0x87446f87210796 0x274423386d90a4e 0x8762cf84690e3e) (w 0x1e04119c7f10425 0x19be46f83a70e42 0x163c23482330e3d 0x8ce18f821d0e36)) (q (w 0x8cc1d784590a55 0x118423384690c76 0x174a119c21d0b3e 0x844276831302d6) (w 0x7c42ae838905d2 0x13e42ad890305de 0x1c8407e85770ca6 0x163c33784610466))) (q (q (w 0xeb42cf821d0e36 0x2744234871f063e 0x181431440fd88ce 0x164c010830d0e16) (w 0x1c7c07e8719063e 0x2ee4267421d88d2 0x3f438c8593043a 0x1c2207ec021063e)) (q (w 0x3f4302870b0626 0x40207ec4690e3e 0xcd447141018946 0x8ce4e681a2843b) (w 0x170218fc0210e91 0x9a447982d90916 0xcd631686050bb2 0x84a245c25b189d)))) (q (q (q (w 0x127447a459f9706 0x141c109449d8936 0x1c542618cde8a0f 0xce41a58a5c8b83) (w 0x6ac10945d3911a 0x1bb403787b28357 0x1c0403787f68c53 0x19be5a788188c5b)) (q (w 0x19de38a80e31809 0x344236ccc270ad5 0x3f2384c86d11be 0xfe413f474981be) (w 0x1e0e1fc83ce8eeb 0x25322eac5d50425 0x1d2a3d4c5af16e2 0x1e0410947ff9142))) (q (q (w 0x22662b98a408f03 0x29d2464c8c90425 0x1d2461e48e38062 0x23ce3888b4e8e93) (w 0x240e33a81210e81 0x84a499c0211669 0x12bc378475f8ebe 0x9fe12d827e8de3)) (q (w 0x196217ec2fd0f59 0x11ac47b81590c06 0x19663d6848f05fa 0x271c2278bbd099d) (w 0x123c3d68659095a 0x168426748f78042 0x8431581710a06 0x23dc22786b31596))))) (q (q (q (q (w 0x19643d6848f095a 0x25843ae42fd85fa 0x1ac0d344cf8ec6 0x1902035c4ad10da) (w 0xe9c2d785a184b6 0x102c24781a71482 0xbf625687ad05fa 0x1902269c02109a5)) (q (w 0x5fc12b46598c96 0x1ace0bd86f884af 0x104247bc021157d 0x102030c06100ba) (w 0xa441478155074a 0x1ba40bb86e48083 0x62c0bd87068523 0xbdc16c42918522))) (q (q (w 0x258620d89e08dcb 0xdf6096837d092d 0x28ba094c129027d 0xfa09fc52b0bde) (w 0xfe0f18269056a 0x9aa0f1c0210cfd 0x13e4225426b8042 0x17be0f187b28897)) (q (w 0x84a33fc0211371 0x9cc109426f84de 0x17a62f4821284e7 0x84a2f6c5ed0425) (w 0x173410945cf8b9e 0x17462e882128b9b 0x17e227cc4f90425 0x16d42fd45f98b6a)))) (q (q (q (w 0x13fe2da84fe8bf7 0x10ba2e3c5c70425 0x1794109442f8b6a 0x17ae2f582128bcb) (w 0x187230dc0210c35 0x8430b461d8042 0x186601086188c2f 0x84a213c4270425)) (q (w 0x10ac10944298852 0x17262e482128857 0x18fa321c0210c85 0x16d413e463f8042) (w 0x179e2f3821284fb 0xc8213bc2770425 0x16d427e43218042 0x26262da899a89fb))) (q (q (w 0x84a4cdc0211621 0x8443f49b994ea 0x278657a821290ff 0x84a289c5130425) (w 0x14bc109452b8a56 0x21c643882128a5f 0x84a486c0211219 0x2cc4109443d887a)) (q (w 0x215642a821293cb 0x221252ec5b51741 0x16d44af48858042 0xebe1d7821292bf) (w 0x84a48ec91d0425 0x222c10949b39366 0x285e0108a169117 0x23822fbc5b50bed)))))) (q (q (q (q (q (w 0x225c10948e18042 0x22d645a8212912f 0x84a480c9010425 0x844a746878d0e) (w 0x298e5708212929f 0x84a535c5b515b1 0x16d460e4a75973e 0x2a666188212952b)) (q (w 0x84a50eca1d0425 0x1f9c109422d845a 0x200e40182128fcf 0x84a1e1c3c30425) (w 0xbb41094aa995da 0x158e2b1821285db 0x84a36dc6db0425 0x28b41094aaf98fe))) (q (q (w 0x271e4e38212945b 0xe52559c02118f9 0x16d43f043958042 0x2aee2da8cf48fc3) (w 0x335a517ca2f0425 0x36041094abf8b6a 0x2b666a98212959f 0x1a62570c5b519a9)) (q (w 0xc410946998b6a 0x104e20982128063 0x21023b3c0210ecd 0x16d42a848418042) (w 0x7fe2da81fe8aa3 0x84a318c0210c61 0x8416b4ae79996 0x2bb660f821285af)))) (q (q (q (w 0x84a228c4510425 0x1d9410948bd917a 0x15b6010856c8ecb 0x84a4cac0211329) (w 0x843d04af59716 0xd76010835c8f43 0x84a403c8070425 0x16d4545478d8f1a)) (q (w 0x1b3e2da86ce9517 0x11d2317c5b50c5d 0x2dbc10944758b6a 0x29e653c821295ef) (w 0x213a489c9130425 0x9e4109484f8b6a 0x1f363e6821284f3 0x84a1e5c3cb0425))) (q (q (w 0xa6c10945338a66 0x1a5e34b82128537 0x84a241c4830425 0xde4109418d831a) (w 0x22e645c821286f3 0x84a246c48d0425 0xa0c109431d863a 0xd2601083488507)) (q (w 0x1382280c5b50a01 0x8454044e18042 0x842da89569503 0x129625282128043) (w 0x84a2dac5b50ced 0xbf4109467791c6 0x4fe09f821285fb 0x211a109c44b0425))))) (q (q (q (q (w 0x31a225cce70576 0x181c06348e38bfe 0x255e69888248c0f 0x31a581ca21018d) (w 0x18bc0634b0790ae 0x2c4615c83209617 0x1f5a589c3d509b5 0x31a58dc7cb0b26)) (q (w 0x1b3c0634b1d8d32 0x19442be85f49647 0x2a5c40945f58ca6 0x2ec09d8150952f) (w 0x1efc2c587c08177 0x258e0338962964b 0x31a594c89f018d 0x348c3ec4b2d8c12))) (q (q (w 0xa1e2578286965f 0x18fa598c7ef0f71 0x2743f84b338ace 0x2ce666080c6966b) (w 0x1ee40c286ff0f6d 0x1cac238870b08d2 0x274367865c830b 0x61459dc6990f8a)) (q (w 0x121e1998486830b 0x5259ec44f0dd9 0x2740c286cf165a 0x5430485a6830b) (w 0x31245a787b6968f 0x1f14234847d002a 0x2b0259ac74b166a 0x2545dd83cd070e)))) (q (q (q (w 0x57c19d80670c52 0xd8c4ef874b11aa 0x5d42348015030a 0x11a41b18c490dda) (w 0x2cec38581850e96 0xf5452c87b6812b 0x1b4c47887bf0c52 0x67423a844f0c42)) (q (w 0x2cd43e384b3012a 0x130c0c2809d0e96 0x61608c80a4812b 0x5fc24c80951661) (w 0xf363a580950f72 0x1caa52ccce7018d 0x1ee42598ac18306 0x1ee2598c70b031e))) (q (q (w 0x2cd60c48187167a 0x15407b4b319662 0x1ef259ec169014a 0x25e425c4b4d8cf6) (w 0x2cc6598872b0966 0x1daa5a9c44f0971 0x1dc03e85cb07fe 0x44c0b44097812e)) (q (w 0x50c5e94113812e 0x7bc08e41138226 0xc1418380f7114a 0x28c08981551182) (w 0x5145e94113812e 0x44c02a80f702d2 0x7bc1494097812e 0x51407b811d0ca2))))))) (q (q (q (q (q (q (w 0x29459e80550282 0x1ef2089c0970156 0x5429187c10782 0x17c4398a110b62) (w 0x5340f781e903ea 0x32840668779114a 0x3dc2e5876b1856 0x21403b807d0f66)) (q (w 0x1ee404b811300ce 0x32844524097889e 0xac01685cb1856 0x2cc40b58b53012e) (w 0x25c59a872a812f 0x25c560870a812f 0x339c5178b4c8227 0x1f1421c85130f82))) (q (q (w 0x1b7418889d7012a 0x1ee45af83630132 0x1c2c598816b031e 0x1d2a04cc113012e) (w 0x25c385809902ee 0x23da04cc3f3012f 0xc4447c87c119ce 0x1ee438588f1076e)) (q (w 0x5ac04c81910316 0x26604b86ed0c76 0x1bb404c81870e55 0x18ac3db4097812e) (w 0x44e06380998f8e 0x1f1c3db862b0b85 0x1ee404b81830e16 0x1e120a1c72b0312)))) (q (q (q (w 0x12e20a2c3370892 0xa4e0b5811d01ee 0xa4c0a08b3d0971 0x29402f80551482) (w 0x1eda0a0c14302d6 0x1ee42db87c5141a 0xe941ea80970f8e 0x3da149c3a51482)) (q (w 0x4744e584b91182 0xc2a1e0c14302d6 0x5421f9c2230622 0xffe0a1816b1396) (w 0xce43df83a31add 0xc5c24f836f0f4e 0xffc09987b717e2 0xfcc18887af05ee))) (q (q (w 0x22343d287c10972 0x1ee41e080d301a2 0x50414980a30d4e 0x50c04b87c702d6) (w 0x1dc03e876a8283 0xe061c08a408527 0x3dc3b580c10972 0x5ac08e801d0286)) (q (w 0xf3401840c18282 0x1ec022810b029a 0x304004807700aa 0x50c0b5811d003a) (w 0x1a9c25c401d8282 0x3341498143008b 0x760a18141003a 0x28c05287a504c5))))) (q (q (q (q (w 0x634042875e80f7 0xa4c09883c9029a 0x256c25c831700f6 0x21cc3e2805f0fe2) (w 0x5ac235846508e2 0x2740a180970f8e 0x30600e811b022e 0x350c1e4828f0451)) (q (w 0x45c188813102d2 0x25c0b580450236 0x2292022c01d0286 0x2b40aa81ef051e) (w 0xd8c20384b112b6 0x2b619b814302d6 0x1ec4e58223013d 0xc5c14980a3014a))) (q (q (w 0xcdc02280ad0972 0x7408d814302d6 0xc443d180c6803b 0x29042db84b9114e) (w 0x27404b801d008b 0x17c022401d8182 0x2740a18097003a 0x88c185401d8182)) (q (w 0x12e40418792808b 0x50a03dc1430d4e 0x4540b440838d4e 0x50c0b584b90b96) (w 0x20c03d801d0056 0x1ecc04c88f6803b 0xedc31087c111f2 0x25c0b581910f72)))) (q (q (q (w 0x1ee00e86ed0286 0x50c0c88a910f71 0x7603d801d0dda 0x229c04e80970225) (w 0x1ee0a189cf06c6 0x1c2c03d818b0dd9 0x63c3dc407b803a 0x7600e870b00f6)) (q (w 0x44a03dc8a70b4d 0x272c04e88a716ca 0xd8c353836f18be 0x2b7c3e34083939e) (w 0x25e3d787c1013a 0x25c34b82ef063d 0x7420584070106 0x273c1b188a70d4e))) (q (q (w 0x18ac03d4083812a 0x13b43db84b30f8e 0x67c4e783630106 0x20e187879280f7) (w 0x2443c9409794b2 0x117a04cc42b0ed6 0x1d2c1c3809914a2 0xfb4033897111b6)) (q (w 0x2744233846119f6 0x229c45486990912 0x25e00e809d012e 0x18a4450830f0f5d) (w 0x1e4c00e83170e96 0x1ee03d80970f6e 0x25e45386990061 0x1cfa04cc595018d)))))) (q (q (q (q (q (w 0x2d6c0ad40ad85de 0x7423e84690e22 0x3063d789790e96 0x1ea07bc19d164d) (w 0xe8c329407b8182 0x1ea060c3030da6 0x11a43da40838106 0xb9c13d410b9152)) (q (w 0x3362089c28d0ca2 0x2e9426d4117804e 0x128409241418fa2 0xaec33a4125994e) (w 0x226c1708321185a 0x264c4fc81490282 0x10dc10f83d50f4a 0x194c04d865b05de))) (q (q (w 0x1ea20a0c5e50bd6 0x5042f289f50b52 0x9942f689af1612 0xf2c32d41418baa) (w 0x5430588a9022e 0x1f520a1c2990c22 0x29e453a83cb0602 0x183c305857f0286)) (q (w 0xa643088015004e 0x1f442d18c508287 0x136c412418d8fba 0x8a62048b16843f) (w 0x1862131c61f0b59 0x18f43a0428f8bae 0xb861838a6a8527 0xdcc2d9822314d5)))) (q (q (q (w 0x272c22082870672 0x7044c48a310afe 0x7041808a9485cf 0x1fd40c88c0a863f) (w 0x175c0a1861a870f 0xf063a9857f0c9e 0xf2612e857f0f51 0x12bc19c43c18782)) (q (w 0x18d40c184d0879b 0x21b40b18a21018e 0x27e41e68a3f0302 0x193c2f583c10966) (w 0xb9c0a1857f0ca6 0xf364fc85ae8783 0x1c121f9c57f13c2 0xa0c2e880c3028a))) (q (q (w 0x1e942f5864d0876 0xb541f98149123e 0xf0418083070446 0x6f40e0829905ce) (w 0x1c12061c16b0afe 0x52448f840310e6 0x5ac36c83070afe 0x262c43089d4828b)) (q (w 0x193c01883cb0bd6 0xa0e2bf8a6b0ca6 0x13ea061c0c3028a 0x178c53582ed0ac2) (w 0x5a45d780470092 0x4cc02d827b02a2 0x11e2bf81c10622 0x76402383c90291))))) (q (q (q (q (w 0xa0c0de81b9062e 0xa4a023c29902d6 0x8bc02e80498576 0x97418b873f042a) (w 0x30c18880090afe 0x14143c2814e80b7 0x16c0a480cd0262 0x5ac06189870566)) (q (w 0x27ec1ef84d880b7 0x26c24c8baf069e 0x23bc63581490ea6 0x4e202ec0c30532) (w 0x1f401584f30622 0xc02e825d1432 0x5ac4c3805b008e 0xbc4a640478186))) (q (q (w 0x1dc02b80a30152 0x31aa017c57f04ba 0x3bc0dc802f0322 0x23bc4c3804701ea) (w 0xbe14c816b0186 0x30c477817f1489 0x261c384802f0532 0x122017c0c302d6)) (q (w 0xbe01780c3060e 0x11e39681890fa1 0x5ac00c890502cd 0x12426187ac8093) (w 0x29d202bc02f060e 0xe0c5e88a211646 0x15c0a4825d0e7e 0x15e2bf8143005e)))) (q (q (q (w 0x26a02dc53d0451 0x16e2bf805b175e 0x16c63a8c8b0135 0xbc024802f00ae) (w 0xc1c2bf86f2805f 0x2f4412a8c2e8093 0x1fbc2da4057837a 0x12dc54785b7002a)) (q (w 0x29d4024809b0932 0xc1c017857f0532 0x190202dc2e10093 0x1de024805d9722) (w 0x23944d483d5043d 0x194c25984990d2e 0x2dc203ec3070afe 0x1dc03e88e5084a))) (q (q (w 0x16c34b8049005e 0x1f5a024c57f060e 0x187202dc73b132a 0x288c2d740778a4e) (w 0x190412a893f04c6 0x1b3c0f1407d8afe 0x175c52b80568187 0x3be2bf864f14d6)) (q (w 0x36a07ac8ef01b5 0x237c47740db91be 0xa6424c84db01b6 0x4c615d861881b7) (w 0x240c06d8a310bae 0x16b45b883d50a4e 0x29a4111843705b2 0xb6c13480ef05de)))))))) (q (q (q (q (q (q (q (w 0x124017857f0532 0x3be367814300fa 0x74c32984051241 0x14c40fc8a6909fe) (w 0xc82099c57f00ae 0xbbc07781398b46 0x124099831f14d6 0xa642bf802f00fa)) (q (w 0x126458985ae80fb 0x136a077c57f14f2 0x4c41ea874112ae 0x149c024802f0286) (w 0x4ce2bf85af0b5a 0x149c09981311049 0x4ce0a1857f0b5a 0x272c2bf843714e9))) (q (q (w 0x16a403e813314f2 0x4e411180ee8267 0x36a0a2c3010fa2 0x88c18085af07aa) (w 0x15fc32680491242 0xbc09985d70d8a 0x2034209873481b7 0x15fc3268499028a)) (q (w 0x88c06d80ef0d8a 0xa6409985d70d8a 0x36e03e8049005e 0x31a077c0d514f1) (w 0x4ce06d8143017e 0xdfa0a1c18111bd 0x50c09988470896 0xb6c06d802f0532)))) (q (q (q (w 0x15fc4f089f90afe 0xf32099c07d01b6 0x278409986530446 0x4ce03e80db0afe) (w 0x4e6077865b0271 0x237c190847b130d 0x36c099813901de 0xbe14c802f00fa)) (q (w 0x27e446f89a900b9 0x29d4329864f088e 0x1f42bf802f05de 0xe842d485ae80bb) (w 0x17432784470976 0xbc17780490ca6 0xc5c6a4402f8afe 0x1260b58035103a))) (q (q (w 0x11dc2db898b1229 0xaec15c883b0e2e 0x15f41f785ae80bb 0x36e1ea87a080fb) (w 0x17602e83130f79 0x31345a283171001 0xbc27383d50c96 0x17445e83130f7a)) (q (w 0x1aac4ef8439103a 0x13ec03e8271151e 0x17651086410092 0x1f632b82ef0645) (w 0x126405f87ef1039 0x1ef459085a500fa 0x91c51080490572 0x95412c8c4d0be6))))) (q (q (q (q (w 0xc94320889f00ba 0x1741238a210092 0x14a024c641113e 0x204443a8739060a) (w 0x11fc2db881d0afa 0x17cc024871708fa 0x17412c8255189a 0x1eda024c641113e)) (q (w 0x2592029c7af0ffe 0x1764aa88411266 0x17203ec163175d 0x11bc0b181590c06) (w 0x16dc0e187c3147e 0x1eb43e18791096e 0x1eb425b84b50672 0x3be64680c680bb))) (q (q (w 0x1f0a099c36b1519 0x50e25981398986 0x50e0a184c3091d 0x139a0a2c6070f79) (w 0x2a3c00a414f87aa 0x27406386090d32 0x59e20d81c882a3 0x2d1a0a8c6cf02a1)) (q (w 0x33042d341698d9e 0xf743e0857d03f2 0x54436780950f72 0x245c660418187aa) (w 0xcdc1c284ff0b4e 0x5120dcc6cf02a2 0x6043d981b911b6 0x2cec04e86cf07aa)))) (q (q (q (w 0x7427387c702d2 0x26120a2c0950f72 0x51404a87b9003a 0x5a612d887c828b) (w 0x2ffa0c0c30f0289 0x6c07388f50ce2 0x228424d812f06ca 0x139c3db8585169e)) (q (w 0x1da43dd80150fde 0x2543dc801d0f62 0x1d2c36781510726 0x1efa00dc1810f5e) (w 0x125c43385bb0aa6 0xf437687b305ca 0x4bc03480710076 0xf600e88a100ce))) (q (q (w 0x1a0c27083e300e9 0x37406c803d0d1a 0x139c45088790936 0x1ec43b487bb0fde) (w 0x6c238870b003a 0x1b3c3a581810f5e 0x27404a87b902a2 0x51418b8b3b0f6e)) (q (w 0x1d62c787d8807b 0x36600e89090f65 0x106c24883b112a1 0x5162c787c081bb) (w 0x20920a8c5d912cd 0x30944ff418192fa 0x1dc20dcc2cb058e 0x7263328259087e)))))) (q (q (q (q (q (w 0x1c620e9c58b018d 0x187210ac71b0b16 0x1634063421f8566 0x8be15d808e8453) (w 0x1df20c8c19109c5 0x66440e42559a96 0x204443c87d48333 0x10c026814c84c7)) (q (w 0x9ee0cd8a7a84e3 0x2042141cccd018d 0x21e4149c8150b1a 0xb2e46880c6858f) (w 0x1eb216ac7ab0ac9 0x252a138c16b04e2 0x22c53742e1861e 0x1174232888885cf))) (q (q (w 0xc4653085aa8603 0xcdc19988530a75 0xd3e01380c6863f 0x19021d0c87f0029) (w 0xdac43f87b9124a 0x2a3c22087fd0672 0x8b453a83a710b6 0xaa443f87b88763)) (q (w 0x1ff4241843b1192 0xec429b8a8f0672 0x8b453a83a710b6 0x1ff451287148553) (w 0xf2c02e85b7025e 0x162c26188210eae 0x8b453a83a70552 0xaa63e8881f101a)))) (q (q (q (w 0xe5c08680b1021d 0x43603383da8163 0xc9425582470159 0x4ac09840ad8576) (w 0x16b43c48527175e 0x298418e412b8ae2 0xca4533413189f2 0x2ecc52e43298656)) (q (w 0xca2195c5711786 0x1f243a787e30c72 0xa3a194c30f062e 0x18e4063428f8a4e) (w 0x2441ab88888763 0x86e10d89d086af 0x1a6a194c3290f2d 0x29f440189931976))) (q (q (w 0x22d444343c189f2 0x2a3a1e4c1c104de 0x236a1e6c5e512fe 0x118444443db9396) (w 0xedc20843e386aa 0x113c46e80c109da 0x81a060c4b31402 0x81e27c89e50746)) (q (w 0x167c1f9c1d50c81 0x10165c78c1087ff 0x8f4203cb430639 0xffc27c8a370b3e) (w 0x10262148af687ff 0x222a208c4f9080d 0x10f40e785470666 0x2b341378aa90786))))) (q (q (q (q (w 0x13e4208804f13ca 0xffc2cf887103da 0x7b627c8afa839f 0x13e4155861f0b9d) (w 0xf041e4868684df 0x7b434082af0556 0x21c42cf84f904de 0x13e420381cf07fe)) (q (w 0x7b62bb831c839f 0x15ea137c9f103e1 0x2ac419982ab88b2 0x13e40e781ed13c2) (w 0xf061a68b00855f 0x1d240af8a330c59 0x1b4c0cf86a11162 0xc24189831700f6))) (q (q (w 0xbbc1748b0502d6 0x15744d184ed0baa 0x1e0415786531372 0x2794027826f0782) (w 0x73c27c81ed13c2 0x187c531407b8822 0xaac2e6852b08d2 0x67e03d81cf09f2)) (q (w 0x13e41e08ab10666 0x13e448e89e5039e 0x67e4d9819e83db 0xbb418680090421) (w 0x79c1188c9912ee 0xd444458ba310aa 0x13e419986b906da 0x8842ac807b039e)))) (q (q (q (w 0x8464d9841103da 0x5940b5893b1161 0x6fc2fe847d09da 0x8fc417830d03b2) (w 0x2e141ac83a700f6 0xd5442a83390746 0x67c42f806709f2 0x7b42ac81cf0422)) (q (w 0x17f20b2c9b30822 0x2fe2118c1bf0a72 0x215428f823108a2 0x67c530835502ca) (w 0x8844d982110672 0x73c208807b03da 0x4b40ae407b89f2 0xc41e6407180e2))) (q (q (w 0x1c54541875682cb 0x1fac527881c833f 0x73e410858f0b1a 0x23b205cc0b908a5) (w 0x247457641ed90ae 0xd5439380148423 0x273c38142218676 0x34340bc8175104e)) (q (w 0xa3c2e741758ec6 0x71448784f915ea 0x181415182a504ca 0x7dc311811c8463) (w 0x2fec584816b0dd6 0x5046a08aa70da2 0x33dc6738273017a 0x2b3c2ea8a2f0fea))))))) (q (q (q (q (q (q (w 0x121c199842b04f2 0x27941c286771686 0x13e418e807b0aee 0xa142024141921e) (w 0x21c41d7859f0a6a 0x19dc0a081b106b6 0x279402783850736 0xc7419985771686)) (q (w 0x19020a0c90f09f2 0x2f8a11fc4f905f6 0x23145538bfb039a 0x73c32e426f8a32) (w 0xf84273882511fe 0xa1455340a7814e 0x90405341cf8666 0x7cc0fa811d02d6))) (q (q (w 0x2fec5f1853503ee 0x2f41378af5039e 0x2b3c2ea845f04e6 0x6c4243842b04f2) (w 0xe141cf83890cee 0x2d0c2bb89e50732 0x13e418e807b0666 0x247429540a7847e)) (q (w 0x190205ec4f90856 0x8fc05e81b1041a 0x2f627c831d1686 0x13e45758aa90015) (w 0x28dc22c8a1c839f 0x834104820f039e 0xc745a1823f0012 0x73e05380bd09f2)))) (q (q (q (w 0x8f40ec81bd1409 0x12942ea8af504e6 0x6c42158279159e 0x2d0c11f80bd039e) (w 0x29e05384f9063a 0x504468827905b9 0x8fc18e8b43014e 0x22a406340a789f2)) (q (w 0x50606b88c6817b 0x2e3a0d8c4710e35 0x17b451741cf937e 0x73c525413f827e) (w 0x7662c389c0839f 0x218a0f9c47119f1 0x1b5c40241f5861e 0x8263f7882083ef))) (q (q (w 0x139a107c2b91b19 0x218a11ec15f076a 0x2012120c94b00f6 0xe1444f426f88d6) (w 0x2052139c3cf118e 0x25ec06342798762 0x5dc1778b10850b 0xa3c33c8284851f)) (q (w 0x2012142c4c30eba 0xa643088ce308d2 0x9e409a87d8851f 0x12c427683a5029a) (w 0x1c6c06680051482 0x199209ac28f050a 0xb8213cc85700f6 0x31820fac1f500f6))))) (q (q (q (q (w 0x1f6440a871b02ee 0x130c3ae813503ea 0xa164e5854c83eb 0x4d413c81f50c42) (w 0x1c6c3a4866c83eb 0x19c04386fd164e 0x4d413c824103ea 0x20e209ac4c30eba)) (q (w 0x5dc27683ed13a2 0x4d43e0830d0cd2 0x20e20fac4c30eba 0x19a40bb81f5181a) (w 0x1d7409a87c1061a 0x2c7c40241f58986 0x124c37e4241939e 0xc343ec86690482))) (q (q (w 0x5dc40a81f50fe6 0x4d43e084c30eba 0x2c9c3f941f58e36 0x1f6437e88a100de) (w 0x1d7440a830d0d4e 0x7d409a87c10986 0x1a9c23d803280df 0x9dc002811d0562)) (q (w 0xe02019c0f1019a 0x130c4e485d10192 0x1f0413b806f019a 0x2ea037c1f5026a) (w 0x12cc20e830700c2 0x2406086d311ba 0xb1464240618986 0xcc09b806100de)))) (q (q (q (w 0xb340fa81350f82 0x4d43e081f50066 0x18654f87d88067 0x26c43e08a871541) (w 0xcc0b5819d0e36 0xce261875d102a 0x1f042618b410eb9 0x2054019841b1362)) (q (w 0x31a037c46b100a 0x26843ec40c19282 0xae454380c98c16 0x1f0403787490e36) (w 0x130c3ae80331362 0xcc63b815a8067 0x2012037c4c30eba 0x1bc687846b169e))) (q (q (w 0x1be2618033102a 0x1bc076826f0e91 0x1f02037c4c30eba 0x1f02037c06f1362) (w 0x1bf40b789b115ae 0x20542358805034e 0x130c3ae80330e7a 0x9e464b854c81e3)) (q (w 0x33ac143897b018e 0x205423e8a411396 0x1d7417e844d0e7a 0x9bc07880330986) (w 0x5b43e0406f80de 0x1bc38d88151362 0x130c019875d0e7a 0x1be64987c08067)))))) (q (q (q (q (q (w 0x2084261875d100a 0xfaa078c9b10066 0xcb435f807100d2 0xca424d849d0d5e) (w 0x219c4ba80c6826b 0xf9c3f986fd04e6 0x139c1ea8135098e 0x35c40a882d0f0e)) (q (w 0x21cc0ae80670726 0x338c0ad80df0e36 0x1d7401988211092 0x3c44d887c10986) (w 0x4dc0198208826f 0x2084261875d02fe 0x29b40d841378066 0x1f04078813702db))) (q (q (w 0x2084261875d1362 0xca400040338066 0x3c6194868a8003 0xcc209bc3290d69) (w 0xca4196416f8652 0x49e1948126833b 0x7f20d3c329036d 0xca403641b18652)) (q (w 0x6de194849c80db 0x1b1a058c3290161 0x231c527842b125a 0x7f61ab864083eb) (w 0x1dca046c08d0d8d 0xa64173420985b6 0x77618781dc8483 0x45a091c1570245)))) (q (q (q (w 0x5f410541178532 0x82e3018a2a82fb 0x62020c1c10081 0x164c2a7426f9222) (w 0x9de301896084e7 0x263a143c603045d 0x23ec2ee428f875a 0x22b44e984ac854b)) (q (w 0xabe55d80c68557 0x2c92162c0ed12d1 0x1cea166c92301da 0xef442142db8b16) (w 0xb7642287bf0fae 0x209a170c17f0ec5 0x11ac173c76302fe 0x181a0bac1750e42))) (q (q (w 0xf544cd42e98d9e 0xc2618984c085f7 0xfbc2b98ac50365 0x186c2dc82a28367) (w 0x163c42543298576 0xcc668980c6865b 0x31a1a8c89d018d 0x356c0634357924e)) (q (w 0x25142ca8b5886db 0x2084353871a8703 0x140c4e4817f02ee 0x182c06043898eba) (w 0xae406f80c88183 0xe6646387728727 0x32436b83af81ae 0xec34a43b58cd2))))) (q (q (q (q (w 0x30606088368783 0x3040f98665018d 0x1c6c69684ff0c16 0x19a436b87730726) (w 0x19a416c87d88183 0xdd636b83748787 0x1c6c3348299148e 0x4b405843c98726)) (q (w 0x13dc3f784e70022 0x37c0bc810f02b6 0x2c618988628023 0x22b2087c5270c31) (w 0x5e626b812d8986 0xf3627789e909f1 0x14921f0c17f0eb9 0x284c07d81590542))) (q (q (w 0xac0ea801d0052 0x63c2e089b106b2 0xc3c3a688b109ae 0xa8626181790c82) (w 0x56400e83cd1411 0xd541898a1300a2 0x144410680550716 0xc3c3a682a10d52)) (q (w 0x5e426186411a8a 0xa860bc845b02fe 0x289a1c5c07f140d 0x5fc3a6876304d2) (w 0x2ea42aa8051023e 0x198c27c85170b5a 0xc4c00e8245061e 0xe2c6a28055041a)))) (q (q (q (w 0xf840bc864104b6 0x135c15089550b1e 0xdc428e40518986 0x154054805103e2) (w 0x96c1c5816b1a8a 0x2554320858f07c2 0x5e426184d70542 0xbbc32182e080a3)) (q (w 0x9ec0a585670932 0x146c4c681f113d6 0x100c3d280d300a2 0x83402a82450152) (w 0x1704331816b1a96 0x96c1c58d45031e 0x19040bc858f07c2 0x130c26b82a112aa))) (q (q (w 0x149c10f811c80a3 0x2bbc28f80250386 0x34c01586670a4a 0x17040b5838d0f4a) (w 0x1440ea8d45031e 0x5e42c783e104b6 0x135c15089550c82 0x2d3c50940258986)) (q (w 0xa40ac80d70297 0x155c2d6851510e6 0xfd4122802509f2 0xe2c028802b03aa) (w 0x163c32083e104b6 0x5e40b582a112aa 0x351426b818f0b82 0x5fc3a640258986))))))))) (q (q (q (q (q (q (q (q (w 0x198c24f80dc8053 0x95c182809e80a3 0x52c0ac40dd9a8a 0x8c18084430ba2) (w 0x47402a80d713c6 0xb40e581e90146 0x34c043816b1822 0x8e6a28b5719be)) (q (w 0x10f42f585570c99 0xb7a08ec26504d2 0x155c177843d0c66 0x4740fd864d0ca2) (w 0x7418783170052 0x9f42e6411d8626 0x4742ab81130196 0xc4c2218a770c9a))) (q (q (w 0x32e18b8d45061e 0x32c1228b510045 0x22345d780d301ba 0x21c18b8cdf1a8a) (w 0x119466f402387ee 0x77460382fe8197 0x73412c80ab048a 0x14450940dd8a6a)) (q (w 0x1fc406e808712aa 0x14d40ac82e115ea 0x70c06581cd153a 0x351401683f50b6e) (w 0x5ac66f88ad04b2 0x3594063405189ae 0x16dc0e18601061e 0x9646a2802d07ea)))) (q (q (q (w 0x25542ca816b19be 0x352426b88ad010e 0x1fc40b7405180a2 0x165450687270e8a) (w 0xff400e89550682 0x10c4055831307aa 0x2f0c17085b70386 0x22b40168d4507ea)) (q (w 0x9640b58cdf09ae 0x56402880dd1a92 0x135c456802d02d6 0x14666f846519be) (w 0xfd402887a50a81 0x22b466f8d45005a 0x14626b816b04b2 0x2052065c59505d1))) (q (q (w 0x1fe206ec7e90b1e 0x2a8a08ec84b0b1e 0x52e06e849f065a 0x6da0b7c269133d) (w 0x20cc03884c7033a 0x17d20e5c49f0f1e 0x328a0e6c305175e 0x1cc20c41d584be)) (q (w 0x56c0ae813502ba 0x1ce1eb83d907ba 0xbc417981e104a1 0x4d625589910daa) (w 0x720f8c2531159 0xd4c063420d85b2 0x1f743f887de843f 0x94e39480c6848b))))) (q (q (q (q (w 0x7213ec301118d 0x2a2c22f42a18cfe 0xb8612080c685bf 0x28e05583a50145) (w 0x1b3c174c0a7121d 0xb7e1ad82de85ff 0x2072180c18b1815 0xa43e8430f9a92)) (q (w 0x29403f86408053 0x21cc02f816b0056 0x130c23588ad0f5a 0x123c4e7829080ff) (w 0x1fc1a0c7c3065b 0x11ac456407f8986 0x130c1c5c29106e3 0xf5c01589ac87af))) (q (q (w 0x130c196402b8986 0x1934468432d88d6 0xd6c187860111ee 0xe8c23881c31396) (w 0xe24446895510e6 0x22b43e184650f4a 0xf5e261807f065a 0x130c196833d0f85)) (q (w 0x70c468867a867b 0x11943d2838908e2 0x1fc19688ad0f86 0xdec50943d98986) (w 0x148427782731866 0x28c0de801f0a8e 0x3442b480450616 0x4ec053814d146a)))) (q (q (q (w 0x1eb4015816b085e 0x25541d2847106de 0x11943d28389111a 0xbfc0018175115a) (w 0xe8c32683d9061e 0xcf4002807f1396 0x1f0c07d887307ae 0xa8200fc4c3065a)) (q (w 0x3ec17f81d10562 0xe242c784710386 0x119444689550f4a 0xcb403f88ad0f86) (w 0x35943fa402b8986 0x117c2e4802a808b 0x46c52f830f06b6 0xc1c003813b029a))) (q (q (w 0x175c14a896b0bf2 0x14001816b003e 0x70c4e580fb0f5a 0xe2443983a508e2) (w 0x22b43e184650f4a 0x1e261807f065a 0x28d400e8605119d 0x19ec1878207061a)) (q (w 0x1e941c484710386 0x1fc232885d115a 0x1c3e1830302ea 0x7e261832d0f5a) (w 0x19ec00f82df061d 0xc0c0ba8ce50c56 0x3ec3d68005000e 0x1e941c484710386)))))) (q (q (q (q (q (w 0xcb445687c308ca 0x24d2003c4c300fe 0x10bc1038a3506f6 0xc3c1ad845f082a) (w 0x5d4672862b0cf6 0x70c07d80050ca6 0xe241d1885d08e2 0x119444689550f4a)) (q (w 0x5ac4e58007115a 0x1eb403f8873074a 0x2ec261832d0f86 0x272c43983a5000e) (w 0x1fc19687c30f5a 0x1e0b580030986 0x1bea00fc18b0ddd 0x2a015cc2302f6))) (q (q (w 0x2082005c307060a 0x70a03fc58f07c2 0x28e3e184710cfe 0x28c068c9b10039) (w 0x4ee33f80d081f7 0x1fc261832d01f5 0x11944aa88ad0f4a 0x1fe261832d0f86)) (q (w 0x130c3e184171159 0x3dc25640fb80fe 0x1fc07d83fb0522 0x21c320407f8986) (w 0x5d60ee864081f7 0xde417389970711 0x2ec0068305052a 0x13ec016825b03e2)))) (q (q (q (w 0x223c05280a90a9a 0x16412a8641010e 0x70c187800702d6 0x11bc232833900be) (w 0x11ac3d6807f0716 0x130c1c589ad0986 0x1662618340801b 0x2ee2ec82f70c7d)) (q (w 0x32e4aa80cb061d 0x2620c5c0f30ebd 0x255418781c30c02 0x16423584c3001a) (w 0x11a423887c2801b 0x185a006c00d0986 0x1662ff85b30a4e 0x16204cc58f0145))) (q (q (w 0x7404c838904b6 0x17641ed89550626 0x16632081c305ce 0xe6c1ed803108e2) (w 0x214c5d78339074e 0x34232807f0986 0x153c21986ba8133 0xeac2b38495092e)) (q (w 0x28d41c8859306f6 0x2bc00485091172 0x28e4aa8ce5023e 0x28c32083130419) (w 0x47c4de82ef0052 0x17c0a6815508d6 0x113423783390132 0x119403f84c302d6))))) (q (q (q (q (w 0x130c1b880cd001a 0x190204cc4c30d6e 0x28540c240a384ae 0x1eb40b58a1b02aa) (w 0x16445640af915a 0x2e9c2328339074e 0x11c43d6846f175e 0x2e9c1ed803108d6)) (q (w 0x11bc006807f015e 0x1c04c825500aa 0x130c23588ad0f5a 0x95403c8640815f) (w 0x11ac45680070132 0x16842c140cd8986 0xc405382710756 0x53645687ad00aa))) (q (q (w 0xeaa05dc5670175 0x22b43d6805504e2 0x6145d38058830b 0x2c173814d0176) (w 0xb408a81190446 0x3341f880a50152 0xce40e18055015e 0x1eb4456802904aa)) (q (w 0x11ac232846f08e2 0x130c003816b0132 0x130c1a0800d00fe 0x309c20084ec8017) (w 0x5ac07e88d10602 0x3600586f70016 0xb604288670ba5 0x1dbc0c9850b008d)))) (q (q (q (w 0x6241c3802d0316 0x1194174890f0fea 0x3407c800b000e 0x34235800b0d9e) (w 0x114235800c800f 0x1e543800b000e 0x2e635817b1489 0x1c3a006c5771371)) (q (w 0x2ab422f402d8da2 0x2041ac879480b3 0x130c51a40038006 0x9f2040c4d700ff) (w 0x1764628408598d2 0x29619d820a8133 0xc9412380770b61 0x23c41f84e707aa))) (q (q (w 0x2a6317860b0102 0x1902057c711187d 0x12644ee40bb8402 0x3e60ed815e819b) (w 0x2c4207ec8d71021 0x236440d411585ee 0x53644d80c68233 0x4920c2c4f9039d)) (q (w 0x271a092c4991226 0x1d1c395418980de 0x64e51680c68317 0x114a0e8c9290cfd) (w 0xe5c05c41db8652 0x1fbc1b280170072 0x203446a815b02be 0x2d3c3bb880f0042))))))) (q (q (q (q (q (q (w 0x8634e87ce802f 0x1f4201cc8791a41 0x12c3e740b98042 0x12e070813d0f6e) (w 0xd940b386ad036d 0x3863f784e70996 0x16f4134841b0f9d 0x21bc406413d8b7e)) (q (w 0xfe18d803e82cf 0x8f43e541b7987e 0x76c33741dd81da 0x3062100c20901da) (w 0x6dc34942078b36 0x82656d8a96836f 0x122a106cb8f16ed 0x246c3de42238a62))) (q (q (w 0x95e57080c684ab 0x9c6522808f0eb9 0x2072139ca4d018d 0x210a14ac81f11c2) (w 0x1efa150c83b0b22 0x2b9407682b18b22 0x19ec3ae42df9aba 0x1efc44987d685d3)) (q (w 0x2b6c3ef42ff9026 0x1eda180c81b0f8e 0x1caa0c5c0830316 0xbdc17c82d90106) (w 0x182407087b885f3 0x54304850113ce 0xe616f803881c3 0xb7e3e0858d0f79)))) (q (q (q (w 0x2d8c3dc86ff0e55 0x1caa181c7730c22 0x3b43fd87b90e3a 0xc2e091877302b6) (w 0x1ccc40c82bb0ad9 0xb6c39e430d8f6e 0x212c2c5884485b7 0x207c30888ce8637)) (q (w 0xca63dc8821104e 0x1ef2196c2f51565 0xc14529433d8b2a 0xbdc55943418bda) (w 0x1efc46787c086b3 0xd961ef84e686b7 0x1eda1b8c87f02b1 0x12521bcc72b0e3a))) (q (q (w 0x1d021c3c4db0766 0x9a43928737026a 0x1b3c1c38ba50942 0x1f3c0ca8732826b) (w 0xc4c07a8379026a 0x1664320815d1492 0x4d609181570f5a 0xc821bcc3790f71)) (q (w 0x27dc39d438b9256 0x2e9424d84a10846 0x3d400083870d82 0x3940d4815d00e2) (w 0x226c0ad80ed01d2 0xde409181570f5a 0xc2c06b80a68003 0x12aa038c12302b6))))) (q (q (q (q (w 0x1f3c40c873305ea 0x1eb41bc80710002 0x64d8813502ae 0x22442fb81bf04c1) (w 0x15c4535873f14a6 0x3964d8869880e3 0x3d604d89a3181d 0x60424f81cb0f8d)) (q (w 0x4d60ae815b070e 0x6a636780e5018d 0x229412c82fb1945 0x23fc04b89130136) (w 0x336204bc3ad0626 0x127c30a41bf8626 0x1f1466982f711fe 0x404b81bf0626))) (q (q (w 0x632081170352 0xeb40d48185029a 0x25c00082ca812f 0x25e64088268003) (w 0xbb436d8b4300c5 0x2b0c171826503f6 0x11409d81c280c7 0x331a000c1570002)) (q (w 0x6140a6413b9362 0x6a4000813b075a 0x12ac4d887b68277 0x206409d881b05ee) (w 0x55c0008ce50f9e 0x1b3c47187dc8003 0x4ec072826a8277 0x1f14372885081cb)))) (q (q (q (w 0x6a61db87488277 0x273c44189a313b1 0x13ac4e88a0b0afa 0x15ac18984610a66) (w 0xb2e4d88cd8837f 0x27440d1825b1105 0x229c04186d908d6 0x40464842ed8626)) (q (w 0x334c266808306f6 0x1ec0ab82ed0626 0x226c08b82cb0c82 0x31c00080e500f6) (w 0x4072807b1136 0xb2e36788e281cb 0x2b2c0bb83b70e25 0xc4c66342ed82ae))) (q (q (w 0x226c063864101ca 0x39440c82cb00f6 0x60426f40018002 0x137a072c663104a) (w 0x1f5a0c0c835196e 0x1f7a165c593015a 0x1ebc2d182cb0132 0x26633387d10fba)) (q (w 0x13a4017853f0d95 0x209435187c509be 0xb2e3208663075a 0x3d4364802f0e55) (w 0x137c24c84a1171e 0x73207ac5710cc6 0x303c3b9873508de 0xbc1e682f50e2a)))))) (q (q (q (q (q (w 0x3d43dc82d902de 0x199c1d681cf09d2 0x2a207ac12f0c82 0x20d406280a98576) (w 0xb2c2c983ad01ea 0x44d88099025e 0xaec0e582a281eb 0x137c24f87c704d2)) (q (w 0x72e09786670cc6 0x72c41386e50f71 0x127c26f41cb825e 0x3d40e580e48597) (w 0x44d88099025e 0x125c1dc81608133 0x4bc189801d01da 0x1c0ac80290836))) (q (q (w 0x190433181570132 0x7fc5e140998002 0x1dcc4e780f881cb 0xedc3868749121a) (w 0x1cb46848c2881eb 0x3943ef85d901ea 0x198c3ee87d70f5e 0x26c404c80010b26)) (q (w 0x3e607286a281eb 0x5bc02d83b70e31 0x3e407280c512e6 0x42c98667075a) (w 0x3e6097813a80b7 0x4bc15d82f90f8d 0x9a40d482a28277 0x199c09d838b0106)))) (q (q (q (w 0x26c407a805b01f2 0x9fa02dc0990002 0x16c0b582ab0816 0x16e32081570132) (w 0x2663e881dd0ee5 0x1e413d80550221 0x3cc0be8ad90dde 0xc4053823f01ae)) (q (w 0x48c008870d0132 0x1f7c24f84df023e 0x1f5c3d785a3030a 0x198c3e887d30eda) (w 0x16c4d886410b26 0x328a02ac3ad0002 0x3c0e48079829e 0xa3c41a84df024a))) (q (q (w 0x19042c98663030a 0x4bc1d6800100b6 0xb2c3e3409980aa 0x1c82079c6630f72) (w 0x29c3b940f59506 0x56c088c0d701da 0x60209dc12f024b 0x4ec2c98663075a)) (q (w 0x154097809901e6 0x156000805b1362 0x14d417786971745 0x1c6400781c906d2) (w 0x1cec25983b71226 0xb7458d802f0ada 0x15403d80c512e6 0x19042c983ad1362))))) (q (q (q (q (w 0x207a02ac05b0002 0x5ac0c280810502 0x2b9c240813e8103 0x2ed444b8a630a6a) (w 0x2660038a3509f2 0x102c5e68a550671 0x20404c807b063e 0x5ac15582fd04b6)) (q (w 0xeb40ab805b00aa 0x15600086410b26 0x206a02dc0ad0f6d 0x1edc02d8081877a) (w 0x16e40c87cf0626 0x2660ab82ed19c9 0x190402a8ca700b6 0x502000c3ad0002))) (q (q (w 0x2b43d9405580ce 0x2e9c1ed405b8fee 0x382062c32b147e 0x142402d80c501ca) (w 0x17ba02dc9b10002 0x21cc0cf40f38d9e 0xf541f784e702ce 0x384253803d19de)) (q (w 0x50627f850902ae 0x25411081ff167d 0x16c079814107f2 0x365a079c0011362) (w 0xef43fc414187f2 0x6063e587f70f66 0x15643c80551141 0x2d040c541a9848a)))) (q (q (q (w 0x1dcc070841b0602 0x3cc4d881810352 0x1922079c0010a12 0x4ac0388653046e) (w 0x7344c440718ae2 0x13fc2968baf0ca2 0xbbc126877300e2 0x1fdc3d982d90dae)) (q (w 0x40ab87cb13de 0x2b43d740718cce 0xfbc439870c8317 0x129c4c18cef01be) (w 0x6a63d787dd06aa 0x1dcc07681db0fb9 0x199c3d785a30352 0x13fc07989b100e2))) (q (q (w 0x37c38f41cb80b6 0x7364128b1510e6 0x5bc43984e70e29 0xf541fc83ef039a) (w 0x199c253809d19de 0x2ba45fb41cd89fe 0x279c3dc88a100ce 0x2720edc41b025e)) (q (w 0x4bc0e6877313ce 0x26c4038805b0396 0xb643d9405b81e6 0x1fe432082f70626) (w 0x1c60ab87cb13de 0x5040e5c6e30fa1 0x3dc6238b4e8283 0x106c5c6872d0396)))))))) (q (q (q (q (q (q (w 0x5060ab81410ee6 0x1c3439683b70171 0x106c48680ed171a 0x176427f81a90ee6) (w 0x1ebc2d187df0282 0x402d80710fba 0x19c1d741419362 0x1b941b38720839b)) (q (w 0x199c1aa809d02de 0x76c17c8a0e83bb 0x1b520edc773025e 0x13fc1348a93038a) (w 0x3e40ed81dd013a 0x1c44d88141025e 0x436780f300b6 0x26c447480c680b7))) (q (q (w 0x1cba038c00119ee 0x1e43b840f38ada 0x1fac07989130392 0xc401781850c82) (w 0x13ac34289d080f3 0x1e63fb80790db2 0x32ac03c8adb0ee5 0x1f2c03889b10f66)) (q (w 0x2de2038c05b0002 0x244c5b640798a6a 0x10546be409b8136 0x2e943968b1902e6) (w 0x1f4403c809b0246 0x226c1e58355037e 0x15f44d140798262 0xbc0d48c0f0f9a)))) (q (q (q (w 0xc643d785a31232 0xf2c098816300f2 0x1c402d815706aa 0x16c40a787d080f3) (w 0x26c29a82590e62 0x1ebc07680eb00fa 0x1e43b989b10632 0x1e6038805b02ae)) (q (w 0x2f4c3e6822b1405 0x2a4a04dc3ef1316 0x8ec67740f3835e 0x4c448c809b07a2) (w 0x26e1aa83cb02c6 0x169a098c2591945 0x1e409786390dae 0xc6404d88a70ee6))) (q (q (w 0x16c03881571362 0x44d8818080e3 0xd542e2407980e2 0x5ce1ce837e8283) (w 0x1f441fc89d113e6 0x1f743ef85a30dc6 0x35c58a80968303 0x21cc21386a1149e)) (q (w 0x4bc0a083ef1316 0x25c1df83e2812f 0x16c1aa8181025e 0x25e4d8807900e2) (w 0x2cfa0c0c07b0395 0x5ce1fc89f302e6 0x3ac1db820b0e19 0x6040e581730676))))) (q (q (q (q (w 0x1f7c3d785a301da 0x1e4038805b0fba 0xf420b9c9b10ee6 0x328a0c0c59f0486) (w 0x10f409f8ae70f36 0x6041a683390852 0x1f9456c8a61176a 0x2b9a0c0c4f91286)) (q (w 0x262c214813f1302 0x1f944a18ad90302 0x1f1209fc4f9176a 0x1b8c3dc418195b6) (w 0x4bc5078181077a 0x31c2a586428303 0x20c39584a30202 0xc0456d82f70f7e))) (q (q (w 0x1dcc038818111a2 0x4fc0b989b1114e 0x190402d8079012e 0xbdc5998c7280b7) (w 0x1e61fc80718bb2 0x43f480c50401 0x26c43db8cc70f9e 0x1dc498409780b6)) (q (w 0x1dc532877280ef 0x43f4809709fe 0x9a440c82bb198e 0x16c3e789b10f6e) (w 0x1edc15d87cf0232 0x25e02d88191362 0x244c6748a391231 0x1dcc3fd830d00fa)))) (q (q (q (w 0x55c01783190136 0x331c3e780010fd2 0x25c02d89b10f6e 0x20644d887b70102) (w 0xc9a02dc05b0f9e 0x55c4118955076e 0x1e7c1bb82748103 0x5ac01a816717fe)) (q (w 0x55c15583fd0132 0x1c0ac80010102 0x25e02d817f0d9e 0xa40e1815105cd) (w 0x26e003815902ae 0x68427680cd0e19 0x5ac0bb80970136 0xff404c800702b2))) (q (q (w 0x404081570556 0x25e02d89b1003a 0xff403d81a10205 0x88463781608137) (w 0x25c04d8029025e 0xff44d8801d01da 0x56415580990102 0x402d816b000e)) (q (w 0xd243fc400182ae 0x1f6202dc7f31546 0x1a6404bc7cb11ee 0x55414b85f88133) (w 0x11942bb805f0caa 0x1b8437e819b10e6 0x1dcc06384df0932 0x1b5c38d82ef112a)))))) (q (q (q (q (q (w 0x1f041c982d90182 0x4367812f0d32 0x4d4367869911ee 0x23a02fc12f0d9e) (w 0x1a6402f87f31956 0x436789b10132 0x26e47b882080bf 0x402f80c58fd6)) (q (w 0x17e4d886990d9e 0x17c066c0dd018d 0x1b3c00089b10d32 0x1c6c23a884a80bf) (w 0x1f041c986e50182 0x17c4d88099025e 0x1a6447b80010d9e 0x1dca060c6cf1362))) (q (q (w 0x1b5c387810188d6 0x3043fb87b302de 0x26c434c8099025e 0x17e02f86cf0002) (w 0x17c06e88e31031 0xed202fc6cf0002 0x1f043ec8a4718d2 0x2664d8805f0002)) (q (w 0x3062d1808f0fa1 0x1b3c28480e100aa 0x26c434c805f075a 0x9a421a40558132) (w 0xa8c0e6815c8207 0xbc408182b70dae 0x1424127832305e6 0x1eda081c269025e)))) (q (q (q (w 0x206440a880d045e 0x1a64367800100aa 0x162c58e40559362 0x1e2c41886990206) (w 0xa8a081c7c50fba 0x113c35081198e92 0x9a431d81030e02 0x1a643ee87c501f2)) (q (w 0x40e1aa821a81f3 0xcec3b9841b08ad 0xfec04383d107c6 0x168c32086470dde) (w 0x15404c86990f5e 0x25209ac05f1362 0x46207cc0f90576 0x46604a846b04d2))) (q (q (w 0x4643b986d70129 0x4d4097869901f2 0x26c402f86cf0132 0x191c40a409580aa) (w 0xf8c3fd8c3e8133 0x190404c86f5010e 0x1f3c40c87b70576 0x17c4d88055012a)) (q (w 0x55c1c440558002 0x18c202fc0550002 0x55c4aa8ce50b1e 0x17c02a800702b2) (w 0x3c41a184ca812b 0x4a41be83470d9a 0x113c3ef835d04ee 0x1f2c3ee86ef0e1a))))) (q (q (q (q (w 0x259a04cc41b0eda 0x208c26a844f0aa2 0x55c04c80c70b1e 0x5643f0817702f6) (w 0x3740614099800e 0x2544d8801d0132 0x1b3c000850900be 0x23bc56a405f80aa)) (q (w 0x55c01489b1003a 0x256003817f02b2 0x68438d409980aa 0x1a9c38640c39392) (w 0x2c61f40f18dde 0x21c5fb400b803a 0x4bc320800b07f6 0x7407685df01e2))) (q (q (w 0x1b3c0ab841b1362 0x5dc0b8817b02b2 0x17c1d68055000e 0x684389400b8132) (w 0x17c04c800b083e 0x2e0ab805502ee 0x19c07683e30ee5 0x338a02ac8a110f2)) (q (w 0x199202fc0011362 0x26c43e080c70276 0x20546a087d900be 0x23a202fc00b0002) (w 0x2664d888ff0da2 0x226c078c1110461 0x1ebc2d188f701f3 0x163c1d8800b0fba)))) (q (q (q (w 0x46602f89b10132 0x1ecc06381250cc9 0x55c08c89ef19ee 0x2c02f89b10132) (w 0x3e406341198002 0x37440c87b70576 0x404c89b10232 0x1c7a04cc05f0016)) (q (w 0x3e63e28c6111f2 0x1cac22786a10ad9 0x176c3e341198106 0x20c376872b0232) (w 0xdec08280f90c0a 0x133466388e919b2 0x226c02f89b1018e 0x2c04c827900f6))) (q (q (w 0x219c18e405f8002 0x3e663483e28133 0x422082c0cf018d 0x231c13e81d90012) (w 0x502001c0870006 0x331c45388ff156a 0x331c4538cd901f2 0x302004c9b100be)) (w 0x1ebc2d187d901e2 0x244d880010fba 0x60c00b00f6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117025214242701343),(1,4746655840540041373036287613976721),(3,1761313),(4,9150625494336427786271),(5,1117019713664081951),(6,9335174026811630264434),(7,1053941280395296874),(8,247617327665761362970434330649),(10,14362787926),(11,554661819485149308999159767062),(12,1121528813467697312),(13,963870386419556406),(14,12214255649),(15,837748699420696601),(16,6862706762709253701654),(17,626468691981976142713428123681),(18,8671010126429210550305),(19,132499137585207),(20,1008908581716049953),(21,70730683554865774146175009),(22,7600743167640612372504),(23,139104395567159),(24,121510464962674),(25,131951261253658),(26,1139543211977072800),(27,166075409194569132504813759587516560916497),(28,4746653354684516617670421419130911),(30,12214755382),(31,302092130114106843692739780657),(32,66498631651092862805975184),(34,1008908581716582433),(35,1008908581581832225),(36,9335174026262544769126),(37,6863008513779891953689),(40,72846451389718905391685665),(41,6863008537417177366542),(42,4685793754029988052768004772200479),(43,75264524664630714949877933),(44,968387732626915470),(45,76171182000671873378508832),(46,9335137991967364071457),(47,9150625505336040357919),(48,72542411928684700199280665),(49,21468381342018887621990986064980937851540963844122),(50,517946396499173414),(53,8301746487682597658654),(54,117570212826463366564462609),(55,72542264296177071177326618),(56,596749967690408777328561184800),(57,156546506101198065766588267816342144671770),(58,1080966172600033338),(59,69823804979453879015882808),(60,4888617850064254393876162055462944),(61,129208120254578),(62,1139543211708637341),(63,128657893703713),(64,1085480765128712223),(65,123707273224246),(66,571993285550291120612016652319),(68,75264524642109967228846280),(69,126451823632439),(70,72543186917134474973069424),(71,4501537040870077300768),(74,9150593969138767765535),(75,8855364999166592729146),(76,8671010159966597267570),(77,8855446028775244693583),(78,12214722614),(79,66498631664601462463430801),(80,9335174025161289031864),(81,6641625090540633333793),(82,896282852139130905),(83,1058472920454709362),(84,8633621225280014917687),(86,9335137998007966294048),(87,529893348768790960945731403831),(88,131956831871087),(89,1121528813870391469),(90,450647957179610338971116322833),(91,4501415422235299274771),(92,8264979077780327579670),(93,136904701427881),(94,1117019163639890030),(95,1139537164663234671),(96,74962071826255424717586463),(97,72543851144042911581347864),(98,8855446074955001675872),(99,8188248174),(100,72542411883648703992881174),(101,8486511193483226538017),(102,1080977168454828122),(103,1080992565912526906),(104,442401),(106,139104932864221),(108,1080987069697146934),(109,114905475375136),(110,131955220668506),(112,4543789644565156320741616764846111),(114,9335169526511544574067),(117,837755294745616406),(119,837756400029253662),(121,69823804979453880693768326),(122,76167935004396638221623322),(123,123708950945945),(124,571996308160231256744184250399),(125,13892722831),(126,1035877398157582358),(127,1121523315976560841),(128,123707541626966),(129,1058472921126330575),(130,8855491099956159103034),(131,9298240006262598221958),(133,126458938179703),(134,78618772627481),(135,1049405241550602296),(136,71032915135853724371771415),(137,9335151500564605853842),(138,562982392705581081),(139,1117025211222253623),(142,1135039061318140015),(145,102265050619931),(146,581901640792913710053618606106),(147,14351832620417824284678),(149,626470506329796635004423290935),(150,15033565217),(152,1085494517749375145),(153,15503794342),(155,1837523629186318408),(156,15033630753),(157,4766938241375549274903675224195103),(158,460550571205613790633027887159),(161,139103053217825),(162,1080963973576777782),(163,16711630971),(164,123155772473377),(165,9298239990317330473053),(166,128655343665262),(167,14026547232),(172,14362001441),(173,17594266632214),(174,17594266632206),(175,17594266599438),(176,17044175241230),(177,139104395845833),(178,9335174030109829611634),(179,1008908577555079195),(180,9187564043224904753297),(182,616566683045900662833624113178),(183,36574359992890324420911129),(186,16174932113),(188,9664471073),(190,436892596644790289),(196,4868228962807477017058249439633434),(197,626470506329841684744591851552),(198,74961665795221624879743034),(200,62128917282833),(201,7600770194187588878366),(202,517946396431851546),(203,9187564043226314358990),(204,1053968771675185248),(206,14351814606019314769930),(207,67705675754146449611554842),(208,123708950913169),(211,2515296122368783587787465577086982),(213,37783138157505163148353567),(214,563003285842821152),(216,145657469609199642671983077534381105168402),(217,1085496716705767610),(218,124804368777350),(219,2535603292586572909837099016126486),(220,75264155630656302309892268),(221,4243142982560129671193),(229,8264979083278154154016),(231,1139543212648317134),(232,70729761217649994510032926),(233,67078129066091),(234,1085494517749325969),(235,1080977166776877137),(239,563017027590438954),(241,67077927714871),(242,1728663),(245,76171514199766513923891408),(246,9187559539075588767862),(248,8264938578374802260001),(249,8855477611153751400601),(250,594281042256097556076757401712),(251,72543444887774695153459226),(252,1121528814205984976),(254,118211728760967),(257,127006882013353),(259,309521886228307428464094838816),(260,594281945112999017728685899807),(262,626470506329994801637519245342),(263,517946396431867929),(264,1139547610090750066),(265,1121525515335147634),(266,1080992563630825496),(270,1085485721589457035),(271,9297996769549643268126),(272,8523328116590299766815),(273,9187564043225038971025),(275,1121528813870252205),(276,67078129066087),(278,1139547609687883890),(280,69820004526785198222139414),(281,515045625707156075652431675536),(282,71335294263840300300902575),(284,56221839815635784063762582),(286,4095614076960232431638),(288,126456320417847),(296,277328793864097631546246447120),(297,1116959785179602974),(298,1035941176207597622),(299,6862900429039982198814),(305,8486339999514325409814),(309,64878904459323),(310,121509860958346),(311,1121528813467205789),(312,5030631847936425760767821801062430),(313,8855473085557649621050),(319,8892344067805116891281),(321,1135035761441030254),(322,14832754830),(323,36876702119272117585764384),(326,139102986346675),(328,86871620321313),(329,131956831281242),(330,1053968771675218016),(333,626472923849592661209804882034),(335,4612221979222329262103),(336,1117021365884354671),(338,74962256307204768383582238),(340,5132066194594120588763097979568224),(341,1085454381278830623),(342,132506722214088),(343,1117019159613300846),(344,1053942375812751414),(350,126456051982426),(354,35667554821614120716255263),(355,72544035179083653254995990),(356,83568923975735),(358,72544183072846247602348055),(362,71032730596361443035799634),(363,30239791243289),(364,517946946456313882),(365,1080992563899260956),(367,1080990366620835894),(368,1035930177064779831),(371,1135030262003892257),(372,8855148791200039624734),(373,1013423729169260689),(382,86871888511009),(383,70729023455964639481487391),(384,76169189644240365700775967),(385,67707741942652378190635040),(388,1135033561679626359),(389,67707741942652378189922335),(391,1035951070201561121),(392,1085496717980836020),(397,1135039063197188207),(398,129208120082546),(400,4026990624),(402,3758489632),(404,76171182126842488912871511),(406,74960116142551017973858333),(407,1035941176207663182),(408,9298212981914578403446),(410,37783396492986988374745143),(414,1035927977303072822),(415,1053968768856678506),(416,9335137998011993661554),(418,47757182096774669063684125),(419,194620672491619),(420,4612194978517769216032),(423,1085434587788042295),(424,1117019165787373678),(425,1135009371282956318),(427,8486430102299238907934),(428,74960116142587303669530654),(429,8855491097757337174070),(431,9298244509318174605513),(432,69521130730605173451858054),(433,136904298438801),(434,53331615809553),(436,32989040074777),(438,8486430117692401696826),(440,963837397849006113),(442,75262495148887067783847962),(447,8892393607397393236000),(448,69520835524155948460269595),(449,1085497266461343889),(452,131951999451169),(453,1135009371148189728),(454,62870636662092568835793031),(457,72542411883648703925575705),(458,4501442453181932240922),(460,8523328109441327415382),(464,963870384003596343),(468,9298244509318241714317),(472,64878568759355),(475,132506251927705),(477,109407245885471),(478,563016477834666016),(480,32040223802813787805122575),(481,72542411883648704261316639),(482,1121528814138884321),(483,1139543212648169641),(484,594267438150850183659438473247),(486,71032915320488666857955383),(493,1040453024387555530),(496,1080950779504500769),(504,8523364152535823220878),(505,15503515783),(516,1121520566324584562),(518,9335174030106943537182),(519,136904768463029),(528,136904298963101),(533,118211661160562),(534,76171181910625720629411872),(549,102266796204089),(551,139103321661585),(552,75263971163218862876721266),(554,64877025083414),(570,1139539913441747059),(577,76473745564587181741637746),(578,9335174029561348718773),(582,73753072219680453824766066),(583,86871888822305),(585,43432789884945),(586,549489738181591066),(596,138553498763357),(606,1035951071812313184),(607,62128916791313),(608,1135033562149388407),(609,159),(610,436896997308817433),(612,436881601528569878),(615,9298240005713647550494),(617,309521886154502435021900972058),(622,1053929179525505054),(626,837769589873172507),(627,6510215200),(628,9335137998015349252265),(634,8264979098123842814000),(636,129208120270962),(637,15705358563),(638,15436898419),(639,15705333875),(643,1139547608681250930),(646,8855274878243026100282),(647,1013424279260496014),(663,1139534964968824946),(669,1085491220020101280),(673,1139547610761887925),(674,623996742093032377856596467912),(687,8670987641972487217325),(689,9335174026812368273522),(695,1139543212782420168),(704,66523205206033),(706,819742001318256710),(715,14462751817976563679310),(718,5132066197616804104223936564838598),(720,16174686353),(721,1116994974383554617),(724,16174686381),(731,16711778457),(736,123155503128600),(739,134705409581170),(744,134154512908402),(746,124258908258418),(750,8855491084562996314142),(752,6510215199),(754,139104933027954),(755,136905641074802),(756,136905640812658),(757,139104664330354),(758,139104664068210),(760,1040445326866129038),(765,1135041810500321395),(774,8670938105125499658439),(781,66528373276728),(782,66528373178424),(788,7600878292668978028559),(791,15704481907),(792,63229301317719),(800,174),(802,1013430876330262673),(805,1121528812326477993),(812,136905372598441),(814,67078330433646),(815,8855274878242891710496),(818,131957100494959),(820,1080966172666748955),(821,950361788171845811),(825,9335169526511208890573),(826,16643981342),(827,9335174027361050542194),(829,67078330392679),(830,1121528813870358728),(831,67078330368055),(836,14315123789751604543522),(839,123616354679162591376637986),(840,8892375602350840471697),(841,68723436552224),(842,32040223802813787805122570),(843,1139527816330846322),(847,76171514199764861837590708),(848,136351656902713),(850,76473745650166570851860680),(851,123705595469969),(856,3219811),(857,1035907085977788447),(862,9187564045424532250829),(865,1080977170468036632),(871,1007731),(874,66524144877606),(875,391843406298734618),(878,1085491220019667089),(879,7896026148918587023386),(880,436892596644823057),(881,68725987041312),(883,1135035762783256687),(885,1044962122311000233),(888,76473192207307015183794383),(898,123155772538913),(904,963870386419859479),(916,136347428249630),(920,1085495068646301872),(932,1013393482733314071),(946,76473745654662473360932978),(947,433330397450900551167922921494),(953,14362820694),(954,1085491219147391136),(957,531454995955179545),(961,1085491219147604110),(964,1139543212648112304),(966,5111783787106199814651092227203186),(972,76170960720867712788824160),(974,62128916733969),(978,132505379938449),(982,123155906789409),(986,126458199982199),(993,123155906756641),(998,76472675576862014193336434),(1005,1135030262003638302),(1010,1058470171138973835),(1011,9335174000970690699378),(1015,6510313504),(1021,963870381855465495),(1027,9187564043223428407410),(1028,1121522766152777752),(1029,113813212414094),(1035,936862535235526801),(1050,1053965471932342368),(1059,12483256440),(1062,545000433682014264),(1063,76166828159222019569041434),(1067,131956832059503),(1068,1035906536960811024),(1073,131956831797359),(1074,3579078210303484485654),(1075,1058459725644046478),(1076,932357836364963985),(1077,265729972281516054),(1083,1053921485226065969),(1084,409860003831472150),(1085,1035930175721955355),(1088,1085494517279613073),(1090,63229301415995),(1092,116562125701262),(1094,116562259992721),(1095,1058459725644292241),(1097,3579078225698459410463),(1098,1080949679992578107),(1100,1085497818096607385),(1101,15704998011),(1103,131957100691567),(1104,409860003831472142),(1105,436899195593678862),(1107,136353804632183),(1109,616566985867709923647262515232),(1110,123155906691105),(1111,7637848342013284106256),(1112,1058472916629209118),(1113,67078129041505),(1115,508960090381475872),(1117,563003285842771994),(1118,1139547610090717298),(1119,9298244509316563935374),(1121,563003283695140895),(1122,1139543212648366288),(1123,1040449725315334286),(1124,1139547609016713330),(1125,1053956125748215946),(1126,8486466158589753491595),(1127,68727396507755),(1128,16912957563),(1129,9150670557277851410639),(1132,563016477834674208),(1133,1040449725382910154),(1135,139103322218696),(1136,7718396007),(1139,1121528814138876129),(1141,963870386419589150),(1142,136901680873582),(1143,1117015865104793657),(1145,64684246675877802850082903),(1147,67078129066063),(1150,1080977170870689822),(1152,1139547610090455154),(1155,819742001720664094),(1157,968388282987126926),(1161,1139531664151781490),(1169,1080992564033478686),(1171,1035941174596984862),(1172,1053955573106466846),(1173,138550948626493),(1174,13892706443),(1175,1035930179346415677),(1179,579423645832226594168253448272),(1180,66526963695648),(1182,132505111175335),(1185,1040455772629491847),(1187,837738256677683232),(1188,8855446075509857976462),(1191,64878568890427),(1193,1139539912234213546),(1194,1008919576832491553),(1196,9298244509318241452204),(1198,8634112154473641828406),(1199,9335169526510537777267),(1201,113812741693455),(1203,4280162589091381600311),(1206,1139531664017686696),(1207,9298275992726473170974),(1215,1139544862318362829),(1221,132505379938511),(1224,66524144861216),(1226,32439351377949),(1228,1139544862318485724),(1230,819738701105192983),(1233,139104060407989),(1234,8744306190573187645514),(1235,1139539913106628796),(1237,1116994972370288697),(1240,183),(1242,391843406298734606),(1243,12214255646),(1244,1139547610761887858),(1245,623989485475450694262982262814),(1249,1121528813870309583),(1250,968390482010407111),(1251,1080950779638833182),(1252,1080950781652107297),(1253,1810641),(1254,936862535503962271),(1256,15101255884),(1261,623994322211908979632065740830),(1263,16711950540),(1264,1139540463198052466),(1265,98416425255046),(1267,517963990765592607),(1270,64684246675877803051376722),(1273,1085491219147604166),(1276,132506252378321),(1278,85768417263649),(1287,76169041809058652980764698),(1288,117661570228358),(1291,32438814482449),(1295,752166012648308758),(1296,128658297176175),(1297,139104597410001),(1298,391830761847865369),(1300,391843957598109727),(1302,927828392308236318),(1304,139104597278893),(1306,1053965468711075873),(1309,1121528813870252208),(1310,116006396289046),(1312,15101165721),(1313,8855364996965891448886),(1314,1116992773749678110),(1318,1080990366889271354),(1325,1139539913509298381),(1328,1085496717980852429),(1329,71032952232058840738758770),(1330,391843957598208031),(1332,1121528813870096557),(1335,1035930181091385402),(1336,47758325821928834941206558),(1337,96768433111182),(1339,1139544860908757149),(1340,1139547609687761010),(1343,1008923428546789520),(1344,8707642418994327519264),(1346,1139544861915750605),(1347,187),(1348,1139547611097522401),(1351,16711868620),(1355,131957099716698),(1356,1139547610493157490),(1357,1053968766843346968),(1359,562982392705572889),(1362,1044962122311319758),(1365,1121528814273126615),(1367,9187537021625127215218),(1371,9187564045425672847533),(1372,562999985160208413),(1373,136354877857907),(1374,1044962121573064870),(1375,138550948356211),(1377,4612235507613666000927),(1379,9298244509318241714379),(1380,1117019165250486383),(1384,132505379897520),(1385,4501523518525920698442),(1389,3357699267022003896351),(1390,1135033558256984175),(1391,563014832191553595),(1392,837756400364838942),(1393,1135039062928752751),(1395,963869287847886962),(1396,114907086069792),(1399,1121528813870399654),(1400,113810057953313),(1401,914281307998478367),(1404,9187564043223227007144),(1406,995362593965752394),(1407,9187527987483609186358),(1409,1053968770467315830),(1411,1080990368231538806),(1413,128650780237934),(1414,9335137963375833579550),(1415,68723436568602),(1421,1053955574985515066),(1428,1080992568865407094),(1429,1121530463137374361),(1430,67077927714903),(1431,8855446074959296151584),(1435,1139547610023583904),(1436,1035927978041565294),(1439,1053956675907190982),(1441,129207784546474),(1444,9298244509318241714380),(1445,9335151511563212128460),(1451,1139539913106366621),(1455,123708816728209),(1460,1121523315976298665),(1461,8855364996965891227680),(1465,9335137998015416770772),(1467,810742502202261534),(1472,4612167956919938048026),(1480,9335169526511208620205),(1481,544757697290793403921059741836),(1483,1139539913509036205),(1486,711652309847171095),(1490,1008908581582118970),(1495,139103053611165),(1496,1135007168165494816),(1499,1139544861982433437),(1505,139104396075212),(1509,8892141388778314014750),(1519,36876591447815424607707186),(1521,98967590625448),(1523,123159665287320),(1531,515045623493308057539496787994),(1535,4501523517975896342554),(1537,9298240006267967209642),(1541,102264246067216),(1543,124806650757288),(1546,517963990765592601),(1547,8486515701484189466785),(1553,1040418382992457758),(1564,128655343706227),(1567,517946396499173398),(1568,1008905284121591904),(1569,6715177859310191861792),(1572,963870386016215063),(1582,1035914785915191329),(1584,3357573164031870754841),(1588,644064778452729887),(1592,9297807593624872656977),(1594,123155504037921),(1596,1121530463808970936),(1600,68723436617760),(1604,3209999211442194341917),(1606,102265185591326),(1616,76472675473257231524511897),(1619,128656685785178),(1621,1117005969499996217),(1622,9150404814659709632569),(1626,74961702814824861019668632),(1628,9335174030110903369933),(1636,1053944577990287390),(1638,138554170097787),(1639,9297996769550045282318),(1640,1135009369000501275),(1644,1116994974384054330),(1648,102264782938136),(1650,123155906248737),(1651,102266796204086),(1652,98967590600794),(1660,9150666051479267893455),(1661,1040449725651345550),(1663,7600770189238376595486),(1664,13826056343),(1665,7600743167640612773912),(1667,126457662529626),(1669,1080990369439408224),(1673,1135035764393869423),(1674,1035951073422860384),(1675,1135033563760001135),(1676,8486150853280932290575),(1678,1053968769125048378),(1679,1053968767111782428),(1680,128658296397914),(1685,126456320450662),(1687,1116994970424639603),(1689,86871888060443),(1691,1117024664419237999),(1695,626446022704158281875865084041),(1696,131953878589552),(1698,86871888371745),(1700,1035914782559707169),(1703,76473708761179823500034248),(1704,626472622171603138406864552143),(1707,76473708761179823164465352),(1708,37783433413509930180894779),(1709,1035941176476033082),(1710,1053968767246000158),(1711,37222846517226809697148522232261279888),(1717,9335151500564874297500),(1730,9335137995266167857359),(1733,88519075127344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c4000813b0f81 0x1f12078c0c10016 0x30400589b10276 0xaec04e83b08213) (w 0x42406089b10012 0x46604787b88213 0x4240978639024a 0x2c03d80c101e2)) (q (w 0x412060c0091362 0x30444d80090002 0x35c04881f481e3 0xd5400188791292) (w 0x1dca084c64102ae 0x4410810900de 0x3044d8805f0016 0xe62037c0f1025e))) (q (q (w 0x21e403380d701da 0x1a82084c7c51142 0x74c40f4085810a 0x6c2042c085011e) (w 0xf9407381370d1e 0x24e443c83950936 0x1eec3b487bf0fde 0xaec47782bf0582)) (q (w 0x2b6c08c4125825e 0x4240428773024a 0x244d8805f00de 0x1be07880c11136) (w 0x6c2042c0910119 0x1cac43c82f501ce 0x1eec3b480830f7e 0x4bc15d82bf0582)))) (q (q (q (w 0x20c4ca872a811b 0x3e43b9808d00aa 0x304078806f0212 0xa1a02ac9b100be) (w 0x203467c87730462 0x205403d84f90222 0x31a037c8190576 0x1edc037889b152e)) (q (w 0x17c4d8800900aa 0x26a004c00b0002 0x55c03d8955008a 0x1c453800b0002) (w 0x229c0a640558012 0x4332805f800e 0x240bf89b100aa 0x1be0e98a3480ab))) (q (q (w 0x3b40b080670131 0x55c03d88ad02ce 0x7402a817f0016 0x2400381591362) (w 0x55c0378820803b 0x226c00388a702fe 0x5dc0ab80c280df 0x26c400e805e811b)) (q (w 0x68438c405f8012 0x23402f858b0056 0x1544d8801d00de 0x55c004800102ee) (w 0x5143d940018016 0xf415d80768013 0x162c424400b8bfe 0x8dc099401d9086))))) (q (q (q (q (w 0xc6a015cad10672 0xa4202ac01d077a 0x17e0b580f70c8a 0x18bc0008abb1605) (w 0x427e81ce80df 0x2e9424a406f80de 0x2f0a03bc7cf0246 0x1bc00084fd14c2)) (q (w 0x24668e80c6811b 0x455d808d0c5e 0x153c05b81a68133 0x21e445080130aa6) (w 0xddc0a783ce8027 0x13c41ca80670026 0x210c150812f1142 0x166400088191076))) (q (q (w 0x2ba41e7409b8c5e 0x19c1ca801306ee 0x1efc4ae80530b22 0x26c43de87b709ca) (w 0x40ab82950136 0x18bc03785990c76 0xf02009c099011a 0x14e36a82e5038e)) (q (w 0x10c02680d302a5 0x355c5d7838f0672 0x10c10e88ca8087 0x6742c086888087) (w 0xf4c1fe88af00d2 0x19c0218067079e 0x1c5c414877f1142 0x5bc4f380a90b22)))) (q (q (q (w 0x9a415d8abb0546 0x347c17982f105de 0x348409782d905ea 0x13602988a08087) (w 0x34844f380430ee5 0x455d809b1616 0x4c046806f0c76 0x6640f140438132)) (q (w 0x18bc00080130086 0x253c4214013811a 0xaba021cabb0542 0xac43de40538002) (w 0x23655d827280df 0x26636780130002 0x20da04dc6cf00a5 0x1b3c2a4882d009a))) (q (q (w 0x4bc16c82f305e2 0xaec04782690526 0x218c367831305be 0x26404d8d371a16) (w 0x13600980011576 0x4c026889f1615 0x1dca009c0011576 0xfc3e2404d8dae)) (q (w 0x190464086930626 0x2afc41887dd10a2 0xc4c0c640998a92 0x2aec3ef85d90c82) (w 0x2a600980990002 0x1b5442781e10781 0xbcc17882691142 0xc4c3e3899105b2)))))) (q (q (q (q (q (w 0x206c66888330c82 0x4c04c8549157e 0x356462140b78152 0x26455f80b71362) (w 0x23ba04cc0a90026 0x209c3208c810626 0x26600980990fa2 0x242054c293018d)) (q (w 0x2de55f80919576 0x26455f8abb0661 0x210a060c0010026 0x10c05b40c391c2) (w 0x10e00080130132 0x26c406383bd00dd 0x2afc55d80c10086 0x40098099016e))) (q (q (w 0x39415080c68027 0x469780131576 0x34dc063404390a2 0x455d8d2f0086) (w 0x1ce41db87168087 0x266072801280df 0x1f1a05bc749187d 0xedc3ef80b70626)) (q (w 0x2de1db87210586 0x48416c89b10f8d 0x190405b892b0e86 0x4c02180990fbe) (w 0x28940978d208133 0x361452087731536 0x288468e83f90ce6 0x264009800100a6)))) (q (q (q (w 0x455d80990662 0x1c6c1c987c08133 0x293444a80f70626 0xb7a05bc85710c6) (w 0x2c6526816f0162 0x2dc2c684750e2d 0xc4c16f40b7913e 0x2c405b82d90183)) (q (w 0x29344318293025e 0x2aec04c805315c6 0x1b3c02180130002 0x10c31380528087) (w 0x83c18987c480a7 0x2663ee86410e3e 0x285c12388990b5d 0xedc0d087410e02))) (q (q (w 0x1f7456483f90132 0x26602980130002 0xc94123810f0e61 0x168a058c5d91356) (w 0xedc49583210626 0x2aec6ad86410162 0x14c009863b0002 0x1c3a058c0430132)) (q (w 0xb0c38b859500f2 0x1c203cc8d90c4e 0x1fb434a40718c4e 0xb8c68c803b0432) (w 0x102c0ab838102ba 0x189c349807107f2 0x14c05882f70a92 0xafc00080130086))))) (q (q (q (q (w 0xedc46c80990582 0x14c04c80b100f2 0xee02180130002 0xec00080c31075) (w 0x246313809080f3 0x14c51083f900e1 0x401d80790122 0x2b7a009c0430026)) (q (w 0x2aec3ee88491a6e 0x1c6313808c8077 0x218c01d82bb0181 0xec038805311b2) (w 0x4e00080430026 0x1db43e980110e19 0x223448583388023 0x10e0d98bc28077))) (q (q (w 0x10c27d852f1aa1 0x44d880bc80a7 0x112c330861c80e3 0x26c469588470a52) (w 0x26c467380ad1a82 0x1c444d88d1108e 0x15143c140798002 0x62a046c3f9117e)) (q (w 0x347452687dd0626 0x24603c80010c82 0x356c68e88d30395 0x2941e84099949a) (w 0xedc1fc80670e1a 0x2643b981cb136a 0xc4c3d787cf0246 0x1f745268d5b0c82)))) (q (q (q (w 0x16430683ce8133 0x11944c5815d00ce 0x46008815b01ae 0x13400888d30fa1) (w 0xc4c2d180990f5e 0x29346ad8d1d0c82 0x403c80910fbe 0x17ac4cc40118f9e)) (q (w 0xf1c3c4898b175e 0x10c564409184b2 0x10e4288d370542 0x26615d833d1955) (w 0x264052cae906fd 0x2c65108d150ae2 0xde17a84a1006d 0xd04095825919d1))) (q (q (w 0x2de097812309ca 0xde37680370e55 0x1e44d880530161 0xe0a029c0010026) (w 0x24465640bd84b6 0x23bc3db80370682 0x2f42a483ad0576 0x2b43dc40378ae2)) (q (w 0x15c405b8037014a 0x26c405886670cc6 0x2e4400980790022 0x14c3b980390002) (w 0x1e400889b102ae 0x26c40ab83190002 0x2dcc1b98d4e806f 0xe62b889e113f2))))))) (q (q (q (q (q (q (w 0x3614466838f182d 0xfe40b1867309da 0xdc05f80391442 0xde03c80130002) (w 0xe644a858d125d 0x14e1e7860d07a1 0xd2c19c8baf134d 0x57406b806700b2)) (q (w 0x227c42b869702b6 0x4bc19082ef0072 0x62201cc2df0576 0x342c01c8773050e) (w 0x4c021866302ae 0x4bc03c800105be 0x269c4e840398022 0x2fc44f832105de))) (q (q (w 0x4bc15d8039009a 0x26c401b829305be 0x403c80110086 0x16423289c4806f) (w 0x333c0ad806701ae 0xf3a01cccd102ae 0xe4033838507de 0x16344258157199e)) (q (w 0xe668b8d13107a 0x3d401c8a0f0ee5 0x190418987c719a2 0xde0008079006e) (w 0x320201cc2f70355 0x2b2432083130132 0x4401b80790002 0x209401c88188087)))) (q (q (q (w 0x16600880370026 0xbdc15d81ab0f6d 0x23bc64040919902 0x190402c83130122) (w 0x4e0098011006e 0x6cc6408a410d41 0x4401b86410626 0x23202cc0430026)) (q (w 0x4c02c8d2118d2 0x4401b863b0086 0xb7a009c00100f2 0xdc3208313077a) (w 0x40098d370022 0xd8440b401180f2 0xff404380ab071a 0x342c68a864104b6))) (q (q (w 0xde04a80108027 0x10e000800706a1 0x215c040859500dd 0x317202cc17702e2) (w 0x1640ab86b30342 0x1c6c1fd827e80f3 0xaaa040c16b0522 0x2722043c1570342)) (q (w 0x204043808d8342 0x16403c858d0c82 0x40ab80370136 0x10a01bc01102ee) (w 0x4c0088157008a 0x40ab87c3115a 0x440bf800702d6 0x1c3422787de8027))))) (q (q (q (q (w 0x1a9c67040438dde 0xedc04640459816 0x1e42c686410102 0x4c022807100b2) (w 0x40ab803705fa 0x46008817702f6 0x1fe43818cd10dc1 0x26c401e4013904e)) (q (w 0x440a380c70c16 0x24f411b8260806f 0x1e62022c2271476 0xc7202cc4a90fde) (w 0x84c27c80718622 0x4cc15687cc80f3 0x28ec65c804503de 0x1162988a99044e))) (q (q (w 0x29fc511836f0add 0x13d2040c5e5008a 0x21e2f486250566 0x21c34f8b9300b1) (w 0x91c1d481eb034a 0x1e45a483371476 0x189202cc5310102 0x8e2043c5e9059e)) (q (w 0x31e468080890b8e 0xb44325820303ce 0x164238808715f2 0x89c1af8a3b0026) (w 0x20403c853102ae 0x178449b40598022 0x1e40ab805907aa 0xc6202cc011006e)))) (q (q (q (w 0x75412d8af9100e 0xdc0ab82271476 0x2842040c0590022 0x16740dc8113000a) (w 0x14c43128a311192 0xc0c207809e800b 0x97c06381b915f2 0x226298814704ba)) (q (w 0x1404489b10f19 0x110422284390c4a 0x2043d285e708c6 0x14c401b807900b2) (w 0x2cb43b940058022 0x1660b3819e806f 0x1ca03cc03d09ce 0x19a43f98787105a))) (q (q (w 0x3184681407383ae 0x2cbc02c81d700e6 0x55c23889b1007a 0x5a02cc0050022) (w 0x18244d8803d01da 0x1e200bc0590ee6 0x5c4d8815708e2 0x440a380370022)) (q (w 0x1f3c0d687de802f 0x16628687ca806f 0x1c3a039c16d03ed 0x8b423882ef06d2) (w 0x1cc1ee804d0062 0x290c0eb8059025e 0xda41ba8714809b 0x59c3dc82a905de)))))) (q (q (q (q (q (w 0x13427340738ac6 0x22ea026c9b100e6 0xf7442588a30766 0x75c02c805b025e) (w 0x1400b804d0bc2 0xa7c467405b8022 0x1ee443c8111103e 0x1f4440688271042)) (q (w 0x5c02689b100b6 0x1902002c011000a 0x2aac2d7404d8612 0x360068a8e80b7) (w 0x2ce202dc7a500b5 0x26c40028011028e 0x16e12d805a80e7 0x1e60a38a6f018d))) (q (q (w 0x31c04586291145 0x2041b286f48103 0x16e0a3846300b6 0x1f1c24c85711371) (w 0x20644986e30fde 0x1dcc04087fb01f9 0xcbc063405b80b6 0x55c18c807900b6)) (q (w 0x444d88005028e 0x197c3e5405b80e6 0x31c01c84c08103 0x362044c031001a) (w 0x2243b9887901da 0x2052040c081028e 0x2043f482bd11ee 0x440a3807300b6)))) (q (q (q (w 0x13202dc9b1000a 0x4bc19f832f1702 0xc414d80c700f2 0xc02018c4fb028e) (w 0xc43b986e30422 0xaf4063403189f6 0x16c03981470062 0xc64d880050022)) (q (w 0x26c401884bd018d 0xc60088147000a 0x96c4408a630f19 0x6d4079404d8a62) (w 0x57c4b184e680b7 0x2674450870c80e7 0x1dcc463847100ce 0x1e606b80ed01be))) (q (q (w 0x57a040c46307e1 0x714162407980f2 0x1fac2c788208113 0x1d603a87ca8117) (w 0x2360f289e30ba9 0x1cca048c00706e1 0x227c170409581ee 0xee433803a8133)) (q (w 0x26e07681010e91 0x341a04fcadb0525 0x16401b40a595b6 0x2c600480c680b3) (w 0x190205bc46d0101 0x23f412b40c1939a 0x240433588bc8187 0x141c547848281a7))))) (q (q (q (q (w 0x3660a382e081af 0x1902072c31710c5 0x90c32040e7840a 0x24e049864081e3) (w 0x1902079c55f0c81 0x223c32040f590d2 0x3f6175864081f3 0x1902080caaf0c81)) (q (w 0x1d9c3204109846a 0x44e3488640821f 0x190208ccb690c81 0x2e5c32041239102) (w 0x4a63f28640824b 0x1902095c6eb0c81 0x250c32041358466 0x4ee0b48640826f))) (q (q (w 0x190209fc2230c81 0x8c320414183e2 0x14602886408047 0x19020a2c4e90c81) (w 0x4c43204085810a 0xe00186408263 0x1902026c04d0c81 0x2f4320402b8056)) (q (w 0x5360038158817b 0x16340a68611043d 0x54e4b7896682a3 0xb7c3de88850f5d) (w 0x904426875c82af 0x4452287590ec2 0x22b405641598532 0x221205ec571017a)))) (q (q (q (w 0x1d843a680bd124e 0x2f60ac80110eb2 0x22b41a08bcb0705 0x2b42b887571a8a) (w 0x56c49380ee82b7 0x1d841208159017a 0x54419040bd8022 0x3be3a6876305ee)) (q (w 0x1d8c17b83350ea9 0xd640ba88ac82a3 0x443ae874d0ec6 0x2f41a980ef06ae) (w 0x90414c8759148a 0xba205ec4c30022 0x1d8a077c759015a 0x1d340778159877a))) (q (q (w 0x3be0088c8d0022 0xa420adc67b0eb1 0x2bc43ba83b70b42 0x56c3ae80c7124e) (w 0x9040778c8d02d6 0x2f62618011017a 0x3be1fc80930a1d 0x2f600880bd0ce9)) (q (w 0x13f40adca5b151d 0x57e06c80bc82bb 0x57400a80ed04c5 0x3220b0c299017a) (w 0x3b40b0858d0792 0x2f442b815d002a 0x16343ae40c98532 0x216401d41618eb2)))))))) (q (q (q (q (q (q (q (w 0xee0c8858d0df2 0xcc04289cb00a5 0xa4c24c812f0076 0x215c526800d08c6) (w 0xee05e8d0b0192 0x5407682c71499 0xa640af81610076 0xc3c11483888077)) (q (w 0x90405e81470076 0x14e15c81ba8077 0x58201dc4c30075 0xa6400a8a4d013e) (w 0x57c42b815d0986 0x2d7c247409f817a 0x32623e89df0522 0x27c0b58b37160d))) (q (q (w 0xec05e81470482 0x179454289de813f 0xee01d80bd013e 0x20f204fca4d02bd) (w 0x212a0aec03b1902 0xec0ae858d1186 0x57c0b08d0b013e 0x2a424f820682bb)) (q (w 0xf2456e82f70482 0x57c685816102ba 0x27c01d80bd028e 0x18c467240a98986) (w 0x5fc0b0415d829a 0x130c054815d1a16 0x26e04d82c68153 0x2a40a381e302c2)))) (q (q (q (w 0x58e261809f017a 0x2bc40b4c42100bd 0x58c05e80a902db 0x130c05e824103da) (w 0xbdc0d582928153 0x57c68589c715c6 0xee054803b013e 0x57c526809b138d)) (q (w 0xee261803b0152 0x342c0bf80e502c1 0xbf204dc03b02be 0x215c261809f82d2) (w 0x2a401d809b02be 0x4242d7403b817a 0x26e2b983ef070a 0x2a63b18cd10dad))) (q (q (w 0x83c56d85b70e25 0x1c3407180b881cb 0x1d8a05cc299002a 0x38e14c80150602) (w 0x1c4a084c9470fa1 0x1d5417b85b706d2 0x2a7c2db871482c3 0x4240b086e30eae)) (q (w 0x2a3c5e184c301c6 0x38e05e803b0366 0x38c084c1750259 0x6cc4ef40e38076) (w 0x38e05e803b01c6 0x5863a68d5b0061 0x1a4a0b1c7ed036d 0x2b0c68b403f807e))))) (q (q (q (q (w 0x9a40f189271a0e 0x73c05e814702c2 0x32c071803b09fa 0x52065c4c301c6) (w 0x58614c81651126 0x341c0b080391a2d 0x57c68a8d5b124e 0xec06584c301c6)) (q (w 0xedc3874039817a 0x2ae403785950e5e 0x11a400a80531a0e 0x356c13481cf1a2e) (w 0xec05e829902be 0x1be27e803901c6 0x51c12080e306d9 0x29400a40cb817a))) (q (q (w 0x130c0af8a2d08d2 0xe4037829901c6 0xbf2052c0cb017a 0x5ac037826f0986) (w 0x2f401d8039014a 0xee261874c8073 0x9c43ab406f8002 0x1ca403786330986)) (q (w 0x1be14c80390002 0x40c00087290185 0x29603784c30072 0x106c00a80f713d9) (w 0xa6400a87290eaa 0x34cc0ca8722817b 0x2b8406388fd017a 0xe400087290e9a)))) (q (q (q (w 0x1be26180a500de 0x2aa052c1510ec1 0x47c6508d3f0146 0x17c40118baf17ee) (w 0x3ec3aa841b014a 0x1d5c06388fd004a 0x1ca445687c30f5a 0x1d34037814d02d6)) (q (w 0x8e01c800115c2 0x1d540a984b300bd 0x23f457888fd029a 0x1ca43a6802304ae) (w 0x130c03780390002 0x236405687628047 0x9614c8761120e 0x83202fc9950e45))) (q (q (w 0x186a02ec02f00ba 0x94028805d12de 0x1d8448387290eae 0x51410640258532) (w 0x1d840ac802f0966 0x48c65a405180be 0x1c0b582910816 0x1741db806a80bb)) (q (w 0x241c3a6802500a2 0xe400082990ec2 0x2032011c4c30046 0x130c4584025879a) (w 0x8e01180390002 0x1b0a028c3cd0029 0x1d423882690ef6 0x8c0ad803100d7)))))) (q (q (q (q (q (w 0x23b4011406f8c16 0x279c06e40a38c16 0x29601185b714b6 0x12e00a804b0e19) (w 0x3b405180a5187e 0x2ae14c806f002a 0x56c2db88f30029 0x1d5413588fd14b6)) (q (w 0x8c30580ab0e9a 0x279c16440ab8532 0x1bc00a80a3014a 0x296c67f406f8532) (w 0x1bc3ae87070b6e 0x1be01180ab0572 0x5c03c8067016d 0x5e01180390532))) (q (q (w 0xf6c1e183690059 0x268c327839b05de 0x17cc2388a8f0aee 0x2a02016c0390046) (w 0x39c2b08a8f073e 0x1b0a033c0230af2 0xd54035407988e2 0x182c01180390176)) (q (w 0x254c15c807880d7 0x303c0738a8f00ce 0x8c00b802d00d6 0xb625b8a76802f) (w 0x17cc02585b701d6 0x1ccc5d78a768097 0xacc312853713ce 0x12c13484c914ca)))) (q (q (q (w 0x5c00a80ed0be6 0xa64011803900de 0x106c57e8b568097 0x43a033c7cf00ee) (w 0x39c00a80ed0c16 0x1ae14c806f002e 0x254c1cd8b570e5d 0x16dc43c82c880ef)) (q (w 0x163c03384c900ee 0xddc051806b0792 0x51c2bc80e70ac2 0x1bc00b801501da) (w 0x1612033c2990046 0x19c60780bb0676 0xe400b80150096 0x5e03782990046))) (q (q (w 0x9ac1cd83db11f9 0x182c54785771346 0xd5447e826a8097 0x22ca033c60b0176) (w 0x39c547895311fa 0x182c0258067181e 0x16dc2bb864e8097 0x142033c5f3060a)) (q (w 0x5c3a687550096 0x8c01c814700de 0x19c18540178532 0x4640928c4108e2) (w 0x1c5401c80230532 0x182c3e882690ef6 0x1c5423880228097 0x182c3e882690ef6))))) (q (q (q (q (w 0x1445ef801480a3 0x9a4406804b09de 0x51c00b87d10eae 0x5e14c80230c16) (w 0x231457c85f31445 0x14c40178571028a 0x5e01c8023002e 0x282025c5391549)) (q (w 0x14e428f851d03d2 0x5e261801680d7 0x1eb4033817f16ed 0x130c08c81250f86) (w 0x19e00b80390046 0x29da037c3cd19c9 0x17cc2db87050286 0x11c1e689fc80ef))) (q (q (w 0x1da023c14d0072 0x4f2016c5f3005a 0x15e45db40a18c16 0x2842eb8b2b181e) (w 0x11c016818f0b82 0x8c0a3806709de 0xb600b814d0072 0x156c4d1804f04d9)) (q (w 0x1dc2bb8b4314b6 0x12c52d806a808f 0x12c0928c408097 0x1c01c8023008e) (w 0x1f44012802d002e 0x5c0a68039005a 0x268c08c8be2802f 0x277c2bb84af1686)))) (q (q (q (w 0x277c00b4025824a 0x11a400b402d8046 0x28400a40478046 0x19342eb84ef028e) (w 0x9401684af0aee 0x5c14c80390046 0x83c03c4017808e 0x127c569402591fa)) (q (w 0x51c3e887df0f9e 0x2ffa016c0170046 0x77c3b1881b19a2 0x9a400b8023028e) (w 0x130c14c8015005a 0x11e00b8c0303f6 0x6da025cbdf1035 0xa6440787550ff6))) (q (q (w 0x542a483cd009f 0x54305804b0532 0x19e27782690532 0x8c0a380470986) (w 0xddc0168039002e 0x26ea023c299002a 0x339420d8bff025e 0xddc01680470986)) (q (w 0x5400b8023028e 0x72c3ef402d8532 0xa2023c7cf002e 0x1ae02380298986) (w 0x1ac261806f00cd 0x2a3c00a802d0ab6 0xe401181470532 0x1f42016c0170b12))))))) (q (q (q (q (q (q (w 0x81c1e1405980b2 0x47447e814b05ee 0x8c0a380a30116 0x166261801700b2) (w 0x1d5a035c42d0fa1 0x53c028406f93b6 0x206a028c03911b6 0x13e00a8adb009e)) (q (w 0x152414c806f00a2 0x1ac1c28023028e 0x130c00b802d01f2 0xb601680f9025a) (w 0x23f203bc60b0199 0x130c0ae808b02fe 0xb6016805980b2 0x270c35e85b70171))) (q (q (w 0x1e601c8023005a 0x3943ab87db1155 0x165c35883470096 0x51c28485490146) (w 0xeb42cc80170c16 0x8c4e180150d7a 0x9a414c8039005a 0x4fc09684c300f2)) (q (w 0x12e011802d0072 0x1c842db813b0025 0xb430587630ef6 0x12c02382690072) (w 0x8f2009c023002e 0x83c38984710ff6 0xa643aa880d0fd2 0x22e24f88aa80f3)))) (q (q (q (w 0x1e40458ac30ead 0xb40a380a30026 0x9a402580230072 0x16da009c4c3008e) (w 0x130c45687c30276 0x8c01c802d0026 0xe14028806e8027 0x8c54784c301f2)) (q (w 0x3843a6402d802e 0x1ac07c84c3151e 0xe428482990f9e 0x11e1d680170046) (w 0x12e40d8adb0ec5 0xb52027c299009d 0x13c3aa87db0836 0x5400980e70096))) (q (q (w 0x11c2a480670532 0x8c0a38017005a 0x1f42016c4c30072 0x89c1ea8017006e) (w 0x4c01c8023005a 0x1a4c1e6881a806f 0x15c1238015006e 0xb42ba8ab71386)) (q (w 0x5c01c80230532 0x4740f1402d8026 0x78c2618024806f 0x51c016860b012e) (w 0x182c06240258046 0x3b42c78162808f 0x1a4c0be82508097 0x12c3c3882d0fe6))))) (q (q (q (q (w 0x3b419082b5056e 0x23f2025c2f70a92 0x85c0f1804b0986 0xdc14c8025002a) (w 0xb43058097008e 0x8c0a380170026 0x942d48ab6804b 0x9600980390046)) (q (w 0x16da016c147012d 0x63c2e088ad01f2 0x287c53940378986 0x5043ab80fb01da) (w 0x130c073814d115a 0x8c0148269006e 0xde01280130c16 0x46c63c404780b2))) (q (q (w 0x52453f81550bf6 0x974112867d18ea 0x89c55b8a6906de 0x940b58037008e) (w 0xe401180130382 0x93c16b4013802e 0xd8c07b86ef0e1a 0x11a400a80ed01d6)) (q (w 0xec14c80230026 0x5c05440258fb2 0x8c0098469002a 0x25438940378532) (w 0x29c2023cadb1912 0x11c3aa870701ee 0x11a400a803700a6 0x9a414c80230026)))) (q (q (q (w 0x5b2012c4c3004a 0x8c00980250986 0x4c011803911ce 0x182c0168022804b) (w 0x2b0c47e402d804a 0x9a403b81e3023a 0x8c00b8147005a 0xe447384c3004a)) (q (w 0xce2009c0230026 0x29c204845101e6 0x4dc0948107011a 0x158c27c80ff0202) (w 0x4c14c8023002f 0x1d401840258072 0x1443c80dc805b 0x308c012802d0222))) (q (q (w 0x130c01c80130a92 0x16009803900f6 0xbdc672816700c5 0x152461182e702fe) (w 0x5c27c8563028e 0xe40118013000e 0x130c00280290532 0x1601c801300f6)) (q (w 0x13e4002821300e1 0x1601c80230026 0x1461c860b1651 0x1461c81e28027) (w 0x426189228047 0x600280230026 0x24c491877b0429 0x3fc30581f30102)))))) (q (q (q (q (q (w 0x2a5a012c4ff0cca 0x9400a892313ce 0x8c06782690002 0x130c14c80050026) (w 0x4e10480148003 0x162c41084c307c1 0x5b4008402580fe 0xde01286651246)) (q (w 0x2404069828b0909 0xe600080050532 0xea023c0050209 0x11c0a3804b8022) (w 0x13e23483a0808f 0x118c444810d0e19 0x3364016835508e2 0x11c5378611002a))) (q (q (w 0x54234803b0532 0xa64023861119b2 0x18442348014805b 0x534308804680a3) (w 0x44129402d805a 0xaec047881e808f 0x14063801d0b16 0x1d7200ec0110e52)) (q (w 0x7400880538986 0x19341ce80f4803b 0x3ec2f88baf1696 0x4439481d280af) (w 0x14c002801d00fe 0x130c664401d8022 0x760028011003a 0x14e41838305001d)))) (q (q (q (w 0xc941598a990fce 0x15c476858b10ee 0x1401c84fb0bca 0x1994018400f8002) (w 0x1c6423886de80af 0xb6c09082f506d2 0x15c00788ed0b16 0x74002802d0532)) (q (w 0x2af4215848c801f 0x202c49680f100b6 0xc4547835503fa 0x199c308801508c6) (w 0x414c85e5001e 0x74002803909f6 0x16626185dc801f 0xc383879d0dd1))) (q (q (w 0x130c3ab835508e2 0x19dc26e89a480b7 0x164475805b0ea2 0x51c00789230eb6) (w 0x13ec26184ef0532 0x7400080050072 0x19a40198084801f 0x130c3ae846319f6)) (q (w 0x54104802c8067 0x130c3ae80570066 0x1401c84fb001e 0x744768299003a) (w 0x15c01980150c22 0x130c14c800f0eba 0x74002803909f6 0x960128090801f))))) (q (q (q (q (w 0x1400e8147001e 0x3c6668098801f 0xc6c0634033800a 0x15e002800f199a) (w 0x166002800f0505 0x16e23881150e31 0x162c002829905fd 0x1642c5805b002a)) (q (w 0x14016801d00ae 0x130c611405b8532 0xcc000858b00b6 0x11c4009405b80b2) (w 0x164016801d0532 0x18438d4013800a 0x16c02b801300b3 0x1bd2009c05b00a6))) (q (q (w 0xfa463888db15e6 0xd5400184e707aa 0xcc00780050062 0xa6430880150cce) (w 0x14e01680130986 0x141aa800300dd 0x184400a8033001e 0xe00984c30532)) (q (w 0xc3a887db116d 0xe261800f00a6 0x212c3ae847100b1 0x130c30880150006) (w 0x7400782990026 0x11c454f87148007 0xca400a84c30eae 0xb414c8003104e)))) (q (q (q (w 0xe00e8005001e 0x140078ccd0049 0x130c15240038006 0xa64002889b0022) (w 0x303c1dd80ba801f 0x13ec26189130bba 0x2322009ca790c22 0x4c6b5828d147a)) (q (w 0x5438888df0c22 0x130c234847908fa 0x226c00780390bca 0xc00080050532) (w 0x466680468003 0x40168055000a 0x4141400f800a 0x21ac16d4013800a))) (q (q (w 0x1c6200ec66501ee 0xc6c17b858b06d2 0xb3400e831b00b2 0x4c14c8469002a) (w 0xc000800f099e 0x1442618005005a 0xe0018299001e 0xdc0028ccd0122)) (q (w 0x130c00280010006 0x1461c80468003 0xf5419d8b3e8007 0x1f4273895f0b0a) (w 0x13fc00580150002 0xa640088761000a 0x4400289291aba 0x5d4456832d0e46))))))))) (q (q (q (q (q (q (q (w 0xa643ab80031252 0x12c00280010022 0x290405740038986 0xfe4005837f0afa) (w 0x401189291aba 0xc025800509fe 0x443b08299148a 0x5ac01a81d08017)) (q (w 0x400887610016 0x130c00180051872 0x2e32e87608007 0x139c5bb83d50261) (w 0x17c03e802f1226 0x33240058a2d1aba 0xa643a68757148a 0x408b8011000a))) (q (q (w 0x64a005c4c30006 0x18dc26188ad02ea 0x14005802900fe 0xc00081170022) (w 0x15f421c802a8017 0x25b41bf85ed0ba2 0xfe4378813116ee 0x1d840638a2d1aba)) (q (w 0x45c008802f148a 0x14005889b0006 0x3e26180010532 0x1d8401a8a2d0cfd) (w 0x1444d84c302d6 0x3c00080110006 0x1444d40038016 0x31a007c0470017)))) (q (q (q (w 0x7c386400b8016 0x4e25983b70dba 0x1cb40c181870085 0xa009c63b0026) (w 0x3b4039401d81b2 0xc44e180150442 0xc00082990e9a 0x7e00e84c30fa2)) (q (w 0xa2414580d70519 0x592012c90101a6 0xacc63c40299386 0x2be40e285f300ca) (w 0xbc27f81190a3e 0xd3c00f402b8a62 0x7e00181470002 0x37c00a84710e31))) (q (q (w 0x9a414c8c3f14ca 0x1242c880251a3a 0xa64001800509f6 0xce261840c805b) (w 0x4001802f005a 0x204c4f38032805b 0xae438c8471002a 0x1242c88025005a)) (q (w 0xbc002829909f6 0x7e00f80030002 0xac3e884c50e19 0x150c2be8a8f002a) (w 0x31e41b582cf055a 0x4ac19d8af90be6 0x1414c84ff0a3a 0x40018531005e))))) (q (q (q (q (w 0x10e415687648057 0x9940e288c90266 0x2a641598a651452 0xa6401480150a62) (w 0x184c01784c3161a 0xc000801f0056 0x5460a8718803f 0x1644234847d1a42)) (q (w 0x1414c801d0092 0x34a00ec01f0006 0x7406a8901051a 0xc002829909f6) (w 0x400f8a89003e 0x51c048801d8006 0x1644024401f8006 0xc002807f003e))) (q (q (w 0x9ac009401f803a 0x53400180c90c22 0x4e00e8001003e 0x7c00980bf0031) (w 0x740b580030002 0xc00284fb0422 0x2842009c01d000e 0x147c28e803507e6)) (q (w 0x5ac00284ff0056 0x4c298801d000e 0x25fa00fc0010006 0x4e2014c333055a) (w 0x179401485b713be 0x740098531003e 0x2a001c0010006 0x320468940138482)))) (q (q (q (w 0x760028d1d0006 0x1a2200fc82b007d 0x924349402980da 0xa614e80288057) (w 0xa9c0748127161d 0x1be401586890052 0x7c2c8877f1052 0x7e15b82b504d2)) (q (w 0x7c014c4c31ab9 0x34740008175003a 0xc66682411a26 0x7600980051442) (w 0x6642c884c31a91 0x1400e807f0026 0x3bc1558d5c803f 0x28840ba801d02d6))) (q (q (w 0x4002801f0026 0x4c0088028803b 0x1a4451401f800a 0x1a4c10c824b0d2a) (w 0x2b0c097826705c6 0x333441586fb1a42 0x34740018d1305ee 0x140098a2102ea)) (q (w 0x127c269402b8002 0xac2c88d2110f6 0xc68982f7199a 0xae00280131a3a) (w 0x2022016c47d0e31 0x6641b4802d0b22 0xc68982f70056 0x7c00280131a3a)))))) (q (q (q (q (q (w 0xa600280130052 0x5e40cc80ef013d 0x7c0ba802902d6 0x1400e80131442) (w 0x4fc02640138002 0x270c018803a803b 0x2c3088027002a 0x400780130532)) (q (w 0x1c00e812c8017 0xc14c80230016 0x1e00780010026 0xc6668299009d) (w 0x1e003800f000a 0x24a2005c4c30ec5 0x3e26188ad02ea 0x2e00880030015))) (q (q (w 0x2c008829906b1 0x3c005c4c30096 0x440038001000a 0x24a41db8af0801f) (w 0x4c00084c300ba 0x14003800f0022 0x3b4010400b8016 0x270c00a87d10e9a)) (q (w 0x4009800b0532 0x13fc0448aee801f 0x1d8c0458754803b 0x199c007801d0eae) (w 0x2c4e18015000e 0x1400080030026 0x21c5f3400f8532 0x89c32c8b4915f2)))) (q (q (q (w 0x6f46af401d8a62 0xa64020869f05a6 0x2c00980030002 0x31e4159838b034a) (w 0x179c2208477088a 0x3c00e83ef1316 0x1400189c302ea 0x3e00980010016)) (q (w 0x20d458d808b194d 0x4002800f0dce 0x2c00380130006 0x424000400f8986) (w 0x130c4aa401d801e 0x3c03f8593003a 0x1152007c007000a 0x1c33380c1173a))) (q (q (w 0xcec23e89c3002a 0xfe42988ac713e6 0x414c8003001e 0x56002800b0026) (w 0x91c0f58d8b09d9 0x2cc239895913f2 0x3c00a86e71636 0x4c003800b0a62)) (q (w 0x600280010006 0x1f1c3db849f0691 0x43d787c10f72 0x164d8874a8007) (w 0x2e00880078002 0x40ab400f8986 0xb7c47640139362 0x3200ac00f0002))))) (q (q (q (q (w 0x13ec00a87b5050a 0x360078013004a 0x4e07d84bf0dd9 0x43dc87c1001a) (w 0xf2001c9b10006 0x564d8800d8002 0xc145738b2b17cd 0x8b453c8b4b0e56)) (q (w 0x1edc3f784990942 0x179400087b9016e 0x5c3dc87c10026 0x40078003002a) (w 0x26c400087b91762 0x4e00080d08007 0xe00080d10005 0x440a3810b018d))) (q (q (w 0x26dc000800305be 0x1ea00ac9b10002 0xc00a81030036 0x68a00ac4c30002) (w 0x1a9423e839d01fa 0x11e459b88df1372 0xd6c1a287b6802f 0x1dcc00680170f8e)) (q (w 0x1cac3a5801108d2 0x400a80030106 0x406889b10986 0x16dc38888648007) (w 0x1ebc3dc8a8f0f6e 0xc3a580110136 0x4404d89df0002 0x130c00080030e96)))) (q (q (q (w 0x1ef447087be802b 0x139405a40178002 0x1bb400b80250f8e 0x1ebc001801102ea) (w 0x5400084fb0f7e 0x11200bc001136e 0x1dcc09f800d01b6 0x43a580111386)) (q (w 0x1eda00dc0170006 0xc00d87c70116 0x1d2c00880170f5e 0x11f409a401b8002) (w 0x1140f58ac70a76 0x1ee41fc808308e6 0x4457f813f0036 0x400185990e96))) (q (q (w 0x3400b8509002a 0x406889b10986 0x1d2c00480308007 0x264d880030002) (w 0x45b5400d862a 0x2600483150006 0x4004800d0f71 0xc00080b08013)) (q (w 0x3600781471362 0x1f1c2278c4910f1 0x1edc2348773068a 0x1cac09084930dda) (w 0x1ebc04187b30e96 0x3c00680030002 0x34426189b10012 0xc01840098002))))))) (q (q (q (w 0xc0008254801b 0x46006800f9362 0x3e00788ed0015 0x4600884690015) (w 0x3c00889b10f69 0x26c404e4007800e 0x11a4006c00d0002 0xf1427f400f8016)) (q (w 0x14c4001800f032e 0x3400480070016 0x2be440380828007 0x408986590346) (w 0x6423e80b30a62 0x27e44ef81f9074e 0xc005800908e6 0x40028007001a))) (w 0x54384c30026 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h95 h96 h97 h108 h109 h114 h184
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4118,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1044 u23 23),Z2052,(R u63 Z3023 63)⟩,⟨Z333,Z1287,(R u108 Z2270 108),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z554,Z1535,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨Z788,Z1875,Z2795,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),Z2086,(R u108 Z3113 108)⟩,⟨Z399,(R (R Z1363 u31 31) u155 155),Z2333,Z3521⟩,⟨Z621,(R (R u32 (R Z1629 u31 31) 32) u160 160),(R Z2644 u123 123),Z3939⟩,⟨Z821,(R u98 Z1942 98),Z2875,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4159,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u95 Z1169 95),(R u108 (R u98 Z2154 98) 108),(R Z3200 u190 190)⟩,⟨(R u65 Z443 65),(R u32 Z1412 32),(R Z2380 u109 109),Z3703⟩,⟨Z702,Z1763,Z2692,Z3959⟩,⟨(R u82 Z910 82),(R Z1983 u167 167),(R Z2935 u185 185),Z4046⟩⟩,⟨⟨Z293,(R Z1229 u96 96),(R u108 Z2250 108),(R u63 Z3237 63)⟩,⟨Z519,(R (R Z1470 u31 31) u157 157),(R (R Z2460 u44 44) u176 176),Z3866⟩,⟨(R (R Z750 u31 31) u143 143),(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),Z3979⟩,⟨(R u18 Z971 18),Z2021,Z2990,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1059,Z2056,(R u63 Z3030 63)⟩,⟨Z340,(R u82 Z1316 82),Z2281,Z3323⟩,⟨Z559,(R Z1547 u96 96),Z2594,(R Z3922 u23 23)⟩,⟨(R u32 Z793 32),Z1888,(R Z2805 u114 114),Z4010⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,(R u82 Z1119 82),Z2100,(R u63 Z3126 63)⟩,⟨Z403,(R u95 Z1368 95),Z2345,Z3613⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),Z2652,(R Z3943 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),Z2904,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1196 32),(R u98 Z2161 98),Z3222⟩,⟨(R u65 Z450 65),Z1428,(R u63 Z2392 63),Z3765⟩,⟨Z717,Z1770,Z2700,(R Z3963 u23 23)⟩,⟨(R Z940 u23 23),Z1991,Z2948,Z4051⟩⟩,⟨⟨Z302,Z1248,(R u108 Z2255 108),(R u63 Z3242 63)⟩,⟨Z529,(R u95 Z1475 95),Z2476,Z3897⟩,⟨(R Z772 u111 111),(R u98 Z1826 98),Z2755,Z3983⟩,⟨(R u82 Z998 82),Z2031,Z2995,(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4127 u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1070,Z2060,(R u63 Z3037 63)⟩,⟨Z345,(R u82 Z1328 82),(R Z2297 u173 173),Z3385⟩,⟨Z593,(R u127 (R u95 Z1595 95) 127),(R Z2616 u179 179),Z3929⟩,⟨(R u32 Z797 32),(R (R Z1904 u97 97) u109 109),(R u63 Z2817 63),Z4016⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4149,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1156,Z2117,(R u63 Z3136 63)⟩,⟨(R u1 Z411 1),(R Z1391 u123 123),Z2370,Z3637⟩,⟨Z645,(R u34 (R Z1729 u2 2) 34),Z2678,Z3950⟩,⟨(R u82 (R u65 Z862 65) 82),Z1961,(R (R Z2910 u119 119) u128 128),Z4036⟩⟩,⟨⟨⟨Z244,Z4167,Z244,Z244⟩,(R Z1205 u23 23),(R (R Z2191 u44 44) u171 171),(R (R Z3226 u125 125) u128 128)⟩,⟨Z497,Z1440,(R u63 Z2399 63),Z3794⟩,⟨Z721,Z1780,(R Z2724 u181 181),Z3969⟩,⟨Z953,(R (R Z2009 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z4056⟩⟩,⟨⟨Z315,Z1268,(R u108 Z2259 108),(R u63 Z3266 63)⟩,⟨Z541,(R u32 Z1501 32),Z2499,Z3906⟩,⟨(R u32 Z780 32),(R u98 Z1837 98),Z2781,Z3994⟩,⟨(R u82 Z1008 82),Z2041,Z3003,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4131 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2070,(R Z3093 u188 188)⟩,⟨Z386,Z1341,Z2329,Z3493⟩,⟨(R u108 Z606 108),(R (R u95 Z1600 95) u96 96),Z2630,Z3935⟩,⟨Z812,(R u98 Z1932 98),Z2859,(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4155,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1161,(R u108 (R u98 Z2145 98) 108),(R u63 Z3140 63)⟩,⟨(R u1 Z424 1),(R u32 Z1400 32),(R Z2376 u109 109),Z3644⟩,⟨(R Z669 u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z3955⟩,⟨(R u82 Z902 82),Z1974,Z2922,Z4041⟩⟩,⟨⟨Z277,Z1215,(R u108 Z2198 108),(R u63 Z3232 63)⟩,⟨Z513,(R Z1445 u96 96),(R (R Z2456 u44 44) u176 176),Z3847⟩,⟨Z737,Z1791,Z2736,Z3975⟩,⟨Z964,Z2016,Z2966,Z4061⟩⟩,⟨⟨Z329,Z1280,(R u108 Z2266 108),(R u63 Z3270 63)⟩,⟨Z545,Z1510,Z2525,Z3912⟩,⟨Z784,Z1854,Z2788,(R Z3998 u109 109)⟩,⟨Z1021,Z2045,(R Z3015 u114 114),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4119,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1046 u23 23),Z2053,(R u63 Z3024 63)⟩,⟨Z334,(R u18 Z1290 18),(R u108 Z2271 108),Z3317⟩,⟨Z556,Z1536,(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨(R u32 Z789 32),Z1877,(R Z2801 u114 114),Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),Z2088,(R u108 Z3117 108)⟩,⟨Z400,(R (R Z1364 u31 31) u155 155),Z2339,Z3525⟩,⟨Z622,(R (R u32 (R Z1630 u31 31) 32) u160 160),(R (R Z2645 u119 119) u123 123),Z3940⟩,⟨(R Z824 u96 96),(R u98 Z1943 98),Z2897,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u95 Z1172 95),(R u108 (R u98 Z2157 98) 108),(R Z3201 u190 190)⟩,⟨(R u65 Z446 65),(R u32 Z1413 32),(R u63 Z2385 63),Z3704⟩,⟨Z703,Z1764,(R Z2696 u114 114),Z3960⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1984 u167 167),(R Z2938 u185 185),Z4047⟩⟩,⟨⟨(R Z294 u66 66),(R Z1230 u96 96),(R u108 Z2252 108),(R u63 Z3238 63)⟩,⟨Z522,(R (R Z1471 u31 31) u157 157),(R (R Z2461 u44 44) u176 176),Z3868⟩,⟨Z755,Z1799,(R Z2751 u125 125),Z3980⟩,⟨(R u18 Z981 18),Z2026,Z2991,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4123,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1064,Z2057,(R u63 Z3031 63)⟩,⟨Z341,(R u82 Z1319 82),Z2283,Z3325⟩,⟨Z564,(R Z1548 u96 96),Z2607,Z3923⟩,⟨(R u32 Z794 32),Z1894,(R u63 Z2808 63),Z4013⟩⟩,⟨⟨⟨Z172,Z4143,Z172,Z172⟩,(R u82 Z1120 82),Z2106,(R u63 Z3127 63)⟩,⟨Z404,(R u95 Z1378 95),Z2367,Z3632⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),Z2656,Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,(R (R Z2906 u119 119) u128 128),(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1199 32),(R u98 Z2163 98),Z3223⟩,⟨(R u65 Z452 65),Z1429,(R u63 Z2394 63),Z3767⟩,⟨Z718,Z1777,Z2703,Z3964⟩,⟨Z949,(R (R Z2005 u111 111) u119 119),Z2958,Z4053⟩⟩,⟨⟨Z304,Z1254,(R u108 Z2256 108),(R u63 Z3244 63)⟩,⟨Z530,Z1478,(R u108 Z2479 108),(R Z3900 u23 23)⟩,⟨Z777,(R u108 (R u98 Z1827 98) 108),Z2767,Z3984⟩,⟨(R u82 Z999 82),Z2034,Z2997,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4128 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,Z2063,Z3071⟩,⟨Z346,(R u82 Z1329 82),(R Z2299 u173 173),Z3488⟩,⟨(R u108 Z595 108),(R u127 (R u95 Z1597 95) 127),(R Z2620 u179 179),(R Z3930 u109 109)⟩,⟨Z805,Z1905,(R u63 Z2820 63),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4151,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u95 Z1157 95),(R u34 Z2122 34),(R u63 Z3137 63)⟩,⟨(R u1 Z417 1),Z1394,Z2371,Z3639⟩,⟨Z646,(R u98 Z1735 98),Z2679,(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1962,(R Z2911 u128 128),Z4038⟩⟩,⟨⟨Z262,Z1211,(R (R Z2193 u44 44) u171 171),(R (R Z3227 u125 125) u128 128)⟩,⟨Z498,(R Z1441 u96 96),(R u63 Z2401 63),Z3810⟩,⟨Z722,Z1782,(R Z2726 u181 181),Z3970⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),(R Z2962 u123 123),Z4057⟩⟩,⟨⟨Z318,Z1271,(R u108 Z2261 108),(R u63 Z3267 63)⟩,⟨Z542,(R u32 Z1502 32),Z2511,Z3907⟩,⟨Z781,(R u108 (R u98 Z1839 98) 108),Z2782,Z3995⟩,⟨(R u82 Z1009 82),Z2042,Z3004,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4132 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1082 18),Z2076,(R (R Z3094 u44 44) u188 188)⟩,⟨Z387,Z1344,Z2330,Z3495⟩,⟨(R u108 Z607 108),(R u32 Z1617 32),Z2636,Z3936⟩,⟨Z814,(R u98 Z1936 98),Z2863,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4156,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1163 95),(R u98 Z2148 98),Z3177⟩,⟨(R u65 Z437 65),(R u32 Z1401 32),(R Z2377 u109 109),Z3668⟩,⟨(R Z670 u109 109),Z1746,Z2683,Z3956⟩,⟨(R u82 Z903 82),Z1977,Z2932,Z4042⟩⟩,⟨⟨Z281,Z1218,(R u108 Z2200 108),(R u63 Z3233 63)⟩,⟨Z516,Z1447,(R (R Z2457 u44 44) u176 176),Z3848⟩,⟨(R (R Z747 u31 31) u143 143),Z1792,(R (R Z2747 u119 119) u125 125),Z3976⟩,⟨Z966,Z2017,Z2971,Z4062⟩⟩,⟨⟨Z330,Z1282,(R u108 Z2267 108),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z547,(R u32 Z1515 32),(R (R Z2537 u97 97) u114 114),Z3913⟩,⟨(R u32 Z785 32),Z1866,Z2789,Z3999⟩,⟨Z1023,Z2046,(R Z3016 u114 114),(R Z4114 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z2054,(R u63 Z3025 63)⟩,⟨Z335,(R u18 Z1297 18),(R u108 Z2273 108),Z3318⟩,⟨Z557,Z1545,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨Z790,Z1881,(R Z2802 u114 114),Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨Z401,(R (R Z1366 u31 31) u155 155),Z2341,Z3546⟩,⟨Z628,(R (R u32 (R Z1631 u31 31) 32) u160 160),(R (R Z2646 u119 119) u123 123),Z3941⟩,⟨(R Z828 u96 96),(R u98 Z1944 98),Z2898,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1178 u119 119),(R u108 (R u98 Z2158 98) 108),(R Z3202 u190 190)⟩,⟨(R u65 Z447 65),Z1423,(R u63 Z2388 63),Z3706⟩,⟨Z705,Z1765,(R Z2697 u114 114),Z3961⟩,⟨Z917,Z1985,Z2946,Z4048⟩⟩,⟨⟨(R Z296 u66 66),Z1235,(R u108 Z2253 108),(R u63 Z3239 63)⟩,⟨Z524,(R (R Z1473 u31 31) u157 157),(R u108 Z2472 108),Z3895⟩,⟨(R u95 Z758 95),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),(R Z3981 u23 23)⟩,⟨(R u18 Z985 18),Z2028,Z2992,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,Z2058,(R u63 Z3035 63)⟩,⟨Z342,(R u82 Z1323 82),Z2285,Z3327⟩,⟨(R (R Z588 u44 44) u140 140),(R u127 (R u95 Z1592 95) 127),Z2613,Z3924⟩,⟨Z795,(R (R Z1900 u97 97) u109 109),(R u63 Z2811 63),Z4014⟩⟩,⟨⟨⟨Z184,Z4145,Z184,Z184⟩,(R u82 Z1121 82),(R (R Z2112 u97 97) u109 109),(R u63 Z3128 63)⟩,⟨Z405,(R u95 Z1379 95),Z2368,Z3633⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),Z2664,Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R (R Z2907 u119 119) u128 128),(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1200 32),Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨Z486,Z1430,(R u63 Z2396 63),Z3773⟩,⟨Z719,Z1778,Z2710,Z3965⟩,⟨Z950,(R Z2006 u111 111),(R (R Z2959 u123 123) u125 125),Z4054⟩⟩,⟨⟨Z305,Z1259,(R u108 Z2257 108),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z531,(R u95 Z1484 95),(R (R Z2485 u111 111) u128 128),Z3901⟩,⟨Z778,(R u98 Z1828 98),Z2768,Z3985⟩,⟨(R u82 Z1000 82),Z2039,Z2998,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4129 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1075,Z2064,Z3075⟩,⟨Z347,(R u82 Z1332 82),(R Z2300 u173 173),Z3489⟩,⟨(R u108 Z600 108),(R u127 (R u95 Z1598 95) 127),Z2623,Z3931⟩,⟨Z807,(R u34 Z1906 34),(R u63 Z2823 63),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1158,(R u34 Z2125 34),(R u63 Z3138 63)⟩,⟨(R u1 Z420 1),(R u32 Z1395 32),Z2374,Z3641⟩,⟨Z650,(R u98 Z1736 98),Z2680,Z3952⟩,⟨(R u82 (R u65 Z866 65) 82),Z1968,Z2912,Z4039⟩⟩,⟨⟨Z275,Z1212,(R (R Z2195 u44 44) u171 171),(R Z3228 u125 125)⟩,⟨(R Z509 u66 66),(R Z1442 u96 96),(R u63 Z2402 63),Z3820⟩,⟨Z723,Z1789,Z2732,(R Z3971 u109 109)⟩,⟨Z962,Z2011,(R (R Z2964 u123 123) u125 125),Z4059⟩⟩,⟨⟨(R Z323 u23 23),Z1274,(R u108 Z2262 108),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z543,(R u32 Z1503 32),Z2512,(R Z3908 u109 109)⟩,⟨Z782,(R u108 (R u98 Z1840 98) 108),Z2783,Z3996⟩,⟨(R u82 Z1011 82),Z2043,Z3010,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4135,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),Z2077,(R (R Z3096 u44 44) u188 188)⟩,⟨Z388,Z1349,Z2331,Z3496⟩,⟨Z612,(R (R u32 (R Z1627 u31 31) 32) u160 160),(R (R Z2641 u119 119) u123 123),Z3937⟩,⟨Z816,(R u98 Z1937 98),Z2866,(R (R Z4024 u23 23) u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4157,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u95 Z1166 95),(R u98 Z2151 98),(R Z3198 u190 190)⟩,⟨(R u65 Z440 65),Z1404,(R Z2378 u109 109),Z3670⟩,⟨Z671,Z1751,Z2690,Z3957⟩,⟨(R u82 Z906 82),(R Z1979 u167 167),(R Z2933 u185 185),Z4044⟩⟩,⟨⟨Z287,Z1224,(R u108 Z2205 108),(R u63 Z3234 63)⟩,⟨Z517,Z1453,(R (R Z2458 u44 44) u176 176),Z3849⟩,⟨(R (R Z748 u31 31) u143 143),(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),Z3977⟩,⟨Z967,Z2019,Z2977,Z4063⟩⟩,⟨⟨Z331,Z1283,(R u108 Z2268 108),(R u63 Z3272 63)⟩,⟨Z548,(R u32 Z1516 32),(R (R Z2538 u97 97) u114 114),Z3914⟩,⟨Z786,Z1867,Z2793,Z4000⟩,⟨Z1032,Z2047,(R Z3017 u114 114),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4121,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2055,(R u63 Z3029 63)⟩,⟨Z336,(R u18 Z1303 18),(R u108 Z2275 108),Z3321⟩,⟨Z558,Z1546,(R u34 (R u18 Z2561 18) 34),Z3919⟩,⟨(R u32 Z791 32),Z1882,(R Z2804 u114 114),Z4009⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2093,(R u63 Z3125 63)⟩,⟨Z402,(R (R Z1367 u31 31) u155 155),Z2343,Z3560⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z2647,Z3942⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z2901,(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u98 Z2160 98),Z3220⟩,⟨(R u65 Z449 65),Z1424,(R u63 Z2390 63),Z3756⟩,⟨Z713,Z1769,(R Z2699 u114 114),Z3962⟩,⟨Z926,Z1988,Z2947,Z4049⟩⟩,⟨⟨Z300,Z1236,(R u108 Z2254 108),(R u63 Z3241 63)⟩,⟨Z525,(R u95 Z1474 95),(R u108 Z2474 108),Z3896⟩,⟨(R u95 Z767 95),(R u34 Z1812 34),Z2753,(R Z3982 u23 23)⟩,⟨(R u82 Z997 82),Z2029,Z2994,Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4125 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1069,Z2059,(R u63 Z3036 63)⟩,⟨Z344,(R u82 Z1325 82),Z2294,Z3328⟩,⟨(R (R Z590 u44 44) u140 140),(R u127 (R u95 Z1594 95) 127),(R Z2615 u179 179),Z3928⟩,⟨(R u32 Z796 32),(R (R Z1903 u97 97) u109 109),(R u63 Z2814 63),Z4015⟩⟩,⟨⟨⟨Z185,Z4147,Z185,Z185⟩,Z1126,(R (R Z2115 u97 97) u109 109),(R u63 Z3135 63)⟩,⟨Z406,(R u95 Z1384 95),Z2369,Z3635⟩,⟨Z634,(R u34 Z1719 34),Z2670,Z3949⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,(R (R Z2909 u119 119) u128 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1202 32),Z2186,(R (R Z3225 u125 125) u128 128)⟩,⟨Z488,Z1436,(R u63 Z2398 63),Z3774⟩,⟨Z720,Z1779,(R Z2721 u181 181),Z3967⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),(R Z4055 u109 109)⟩⟩,⟨⟨Z309,Z1265,(R u108 Z2258 108),(R u63 Z3265 63)⟩,⟨Z539,Z1500,Z2488,Z3902⟩,⟨Z779,(R u108 (R u98 Z1836 98) 108),Z2779,Z3986⟩,⟨(R u82 Z1007 82),Z2040,Z3001,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4130 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2065,(R (R Z3092 u44 44) u188 188)⟩,⟨Z383,(R u82 Z1334 82),(R Z2302 u173 173),Z3491⟩,⟨(R u108 Z601 108),(R u127 (R u95 Z1599 95) 127),Z2624,Z3934⟩,⟨Z810,(R u34 Z1916 34),(R Z2829 u23 23),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4154,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u95 Z1160 95),(R u34 Z2135 34),(R u63 Z3139 63)⟩,⟨(R u1 Z421 1),(R u32 Z1399 32),Z2375,Z3642⟩,⟨Z652,(R u98 Z1739 98),Z2681,Z3953⟩,⟨(R u18 (R Z900 u2 2) 18),Z1971,Z2920,(R Z4040 u109 109)⟩⟩,⟨⟨Z276,Z1214,(R Z2196 u171 171),(R Z3229 u128 128)⟩,⟨Z512,(R Z1443 u96 96),Z2435,Z3823⟩,⟨Z724,Z1790,Z2733,Z3972⟩,⟨Z963,Z2013,Z2965,Z4060⟩⟩,⟨⟨Z328,Z1277,(R u108 Z2265 108),(R u63 Z3269 63)⟩,⟨Z544,(R u32 Z1504 32),Z2513,Z3909⟩,⟨(R u32 Z783 32),Z1852,Z2787,(R Z3997 u109 109)⟩,⟨(R u82 Z1012 82),Z2044,(R Z3013 u114 114),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),Z2083,(R u108 Z3111 108)⟩,⟨Z395,Z1351,Z2332,Z3498⟩,⟨Z618,(R (R u32 (R Z1628 u31 31) 32) u160 160),(R (R Z2642 u119 119) u123 123),Z3938⟩,⟨Z818,(R u98 Z1938 98),Z2869,(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4158,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1167,(R u98 Z2152 98),(R Z3199 u190 190)⟩,⟨(R u65 Z441 65),(R u32 Z1407 32),(R Z2379 u109 109),Z3691⟩,⟨(R Z695 u142 142),Z1752,Z2691,Z3958⟩,⟨(R u82 Z907 82),(R Z1982 u167 167),(R Z2934 u185 185),Z4045⟩⟩,⟨⟨Z288,Z1227,(R (R Z2222 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨Z518,(R (R Z1469 u31 31) u157 157),(R Z2459 u176 176),Z3854⟩,⟨(R (R Z749 u31 31) u143 143),(R Z1795 u97 97),(R Z2749 u119 119),Z3978⟩,⟨Z969,Z2020,Z2978,Z4064⟩⟩,⟨⟨Z332,Z1286,(R u108 Z2269 108),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z551,Z1533,(R (R Z2539 u97 97) u114 114),Z3915⟩,⟨(R u32 Z787 32),Z1872,Z2794,Z4005⟩,⟨Z1043,Z2051,(R u63 Z3019 63),Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
