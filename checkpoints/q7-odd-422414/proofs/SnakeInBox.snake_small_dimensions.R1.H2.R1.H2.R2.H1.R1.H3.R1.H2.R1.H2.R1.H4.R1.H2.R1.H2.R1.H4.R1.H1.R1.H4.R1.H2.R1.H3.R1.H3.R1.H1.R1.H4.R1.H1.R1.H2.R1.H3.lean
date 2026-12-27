import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2563793 : Store4 := (node (node (node (node (node (lf 155659) (lf 3288703019) (lf 53332287332377) (lf 3473761)) (node (lf 7674566190327676371080) (lf 1396146124410372118) (lf 1941733) (lf 113259898847256)) (node (lf 7969822190145161576596) (lf 1745101) (lf 7852679219) (lf 16107462768)) (node (lf 1008894837821505688) (lf 53331750412361) (lf 3391773) (lf 15435874371))) (node (node (lf 10134610055) (lf 26941189316623) (lf 136903762026649) (lf 3244397)) (node (lf 1466515) (lf 35737953542169) (lf 108807751488355205353373736) (lf 10469531676)) (node (lf 1532063) (lf 1646665) (lf 1117027413064843444) (lf 126455514972206)) (node (lf 1876137) (lf 123709085524113) (lf 3326251) (lf 15369683030))) (node (node (lf 1171595) (lf 97318524526737) (lf 53332555702301) (lf 3219847)) (node (lf 30238650327047) (lf 12685107379) (lf 129207851638955) (lf 10603724830)) (node (lf 10805829775) (lf 13893214411) (lf 1024059) (lf 131953610063926)) (node (lf 127005875314855) (lf 1089988771796639890) (lf 3440961) (lf 15705350250))) (node (node (lf 43433863536651) (lf 3825639475) (lf 123709823844560) (lf 123154966773776)) (node (lf 118209782145159) (lf 103915929829532) (lf 1925327) (lf 12215148598)) (node (lf 53328528777233) (lf 14832771277) (lf 3285391) (lf 12483264570)) (node (lf 12416589993) (lf 1540279456911376406) (lf 3490127) (lf 133057014022256)))) (node (node (node (lf 1335431) (lf 4094042157) (lf 103972048137830297449857048) (lf 3162467)) (node (lf 7674638256168252833928) (lf 101167352135830) (lf 1612345848116297798) (lf 126454038577176)) (node (lf 10671595659) (lf 47834058006599) (lf 134706483585203) (lf 16644333688)) (node (lf 417827) (lf 62127843434513) (lf 3473695) (lf 1015875))) (node (node (lf 13355901063) (lf 1360112928808026126) (lf 136903761928345) (lf 3457393)) (node (lf 46732801187861) (lf 136901614297269) (lf 136904835670185) (lf 10469810204)) (node (lf 51131384569877) (lf 14027399367) (lf 1693419988130136120) (lf 136351119769646)) (node (lf 1026919682631073954) (lf 8855446076609906966672) (lf 3506479) (lf 133055269191766))) (node (node (lf 42333143965709) (lf 1466419) (lf 15101304989) (lf 3383707)) (node (lf 118207768879251) (lf 1548349) (lf 68727060930637) (lf 123155906297886)) (node (lf 18144022470673) (lf 13893197963) (lf 1702428836518248506) (lf 12482773050)) (node (lf 8486322024707362447522) (lf 7852466261) (lf 3547567) (lf 16242221170))) (node (node (lf 43433863667727) (lf 12416622771) (lf 123709555343520) (lf 131951059927056)) (node (lf 7896026205551489900678) (lf 1441187618913386528) (lf 1695919) (lf 1335360)) (node (lf 53330676293657) (lf 15906480269) (lf 3449251) (lf 15033172032)) (node (lf 15637749897) (lf 118761685827734) (lf 3293523) (lf 16241361010)))) (node (node (node (lf 89070240874630) (lf 12685025453) (lf 123709622509769) (lf 3359079)) (node (lf 3422740499) (lf 1515577) (lf 128108608643271) (lf 136349643374616)) (node (lf 1286291) (lf 118211393167559) (lf 133605831098546) (lf 102266258800686)) (node (lf 1466531) (lf 114912858316945) (lf 3195173) (lf 126457662455886))) (node (node (lf 9740205152083120300038) (lf 35737416622125) (lf 14832787659) (lf 3277173)) (node (lf 17044108140563) (lf 136901614280857) (lf 7315742763) (lf 131951865233436)) (node (lf 14832345237) (lf 15638077641) (lf 136904835801273) (lf 12214362166)) (node (lf 56628540153895) (lf 12470512450370236071954) (lf 3359031) (lf 126458870415456))) (node (node (lf 112711552966797) (lf 133602945179827) (lf 123709890863261) (lf 10939924496)) (node (lf 100615582834823) (lf 68723839311931) (lf 130307900154029) (lf 128653464518686)) (node (lf 35736342749209) (lf 5436448843) (lf 8389500989) (lf 123157785346106)) (node (lf 3825541159) (lf 14832836821) (lf 3342661) (lf 128658296356966))) (node (node (lf 96217938927759) (lf 12685090997) (lf 1053968771944571042) (lf 85772107743256)) (node (lf 84626873552489231146975240) (lf 680003) (lf 13577312604388730732592) (lf 14362001443)) (node (lf 88521357598865) (lf 1504246261309063182) (lf 3383707) (lf 15704342592)) (node (lf 102816082665643) (lf 66526426882133) (lf 3473751) (lf 102816082665643)))) (node (node (node (lf 9597689991) (lf 15906349229) (lf 119311441666201) (lf 3539303)) (node (lf 12013707411) (lf 35737953558553) (lf 62129454243913) (lf 95667980976156)) (node (lf 12550660243) (lf 118211393151111) (lf 112434676543674628493180980) (lf 117659421818926)) (node (lf 1417379) (lf 132506252353741) (lf 3326245) (lf 136353267253326))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 1810525) (lf 3449251)) (node (lf 47832447000599) (lf 1531963) (lf 15906726059) (lf 10940039198)) (node (lf 157232310509582) (lf 15638012041) (lf 1121530463204868280) (lf 12214640694)) (node (lf 88858040197222780681601030) (lf 16309215443) (lf 3522871) (lf 136354475212896))) (node (node (lf 43432789811215) (lf 133602945163411) (lf 1585320401323098192) (lf 9664200720)) (node (lf 118209782145171) (lf 35738221912093) (lf 1974503) (lf 10604216350)) (node (lf 53330676293663) (lf 6241787981) (lf 3162371) (lf 128655343566906)) (node (lf 7046897705) (lf 14832803989) (lf 3342667) (lf 131957099724906))) (node (node (lf 26940249612303) (lf 1499191) (lf 893029) (lf 100065759117336)) (node (lf 101715094462601) (lf 11953940565911115726914) (lf 132507057856721) (lf 15435874339)) (node (lf 123705863938201) (lf 936862535504150670) (lf 3457297) (lf 1015872)) (node (lf 129205167022219) (lf 53332287348761) (lf 3318163) (lf 129205167022219))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094009387) (lf 66526963769417) (lf 3490145)) (node (lf 7674638247921714299016) (lf 101717107957927) (lf 2007269) (lf 117657945423896)) (node (lf 7969822186296669536392) (lf 1876173) (lf 7718199347) (lf 16241279011)) (node (lf 1008894837821505680) (lf 62127843434569) (lf 3359007) (lf 15704342595))) (node (node (lf 11208351879) (lf 1360113478899417126) (lf 136904298930377) (lf 3285391)) (node (lf 1728659) (lf 35737953443865) (lf 136905372803303) (lf 113260167282716)) (node (lf 1532051) (lf 5436416071) (lf 2039929) (lf 128654538260526)) (node (lf 1482925) (lf 132506252353681) (lf 3359023) (lf 126458199326806))) (node (node (lf 1400971) (lf 132503030833297) (lf 68725987057693) (lf 3342715)) (node (lf 47832447049751) (lf 12685107371) (lf 1062978719843958954) (lf 10603749406)) (node (lf 87971601760398) (lf 15772262603) (lf 942187) (lf 133053121708086)) (node (lf 100617059360903) (lf 5973385299) (lf 3473729) (lf 16107044965))) (node (node (lf 25840603750407) (lf 7852171315) (lf 1013430876934635680) (lf 15369109520)) (node (lf 6715326495144419672198) (lf 35738222010417) (lf 1925295) (lf 12482723875)) (node (lf 53330676293661) (lf 15906513101) (lf 3293443) (lf 548928)) (node (lf 15637815465) (lf 1540278906820018198) (lf 3539279) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 7315365933) (lf 123709622509781) (lf 3228003)) (node (lf 1204243) (lf 828762948696850582) (lf 1612345848116297766) (lf 128653061865496)) (node (lf 12550660253) (lf 56630151028807) (lf 134156727894226) (lf 1015843)) (node (lf 811043) (lf 62128917192777) (lf 3490079) (lf 117661569302606))) (node (node (lf 13356032135) (lf 11745452199) (lf 8265118743802991411352) (lf 3482023)) (node (lf 86321931657363) (lf 101717107875993) (lf 8855486620552901755048) (lf 15369207836)) (node (lf 10478164998020239958036) (lf 14564270279) (lf 1693419987324829752) (lf 11677958190)) (node (lf 1368103) (lf 8855446076609906933904) (lf 3522863) (lf 136353804124246))) (node (node (lf 112711552835723) (lf 30240126951443) (lf 14832803997) (lf 83572547584016)) (node (lf 87421443301511) (lf 35738222026805) (lf 68727060930605) (lf 10604027934)) (node (lf 35736342749213) (lf 15772246155) (lf 8389566557) (lf 12482797626)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 3178821) (lf 16644874360))) (node (node (lf 81604190059559036492267526) (lf 12685058227) (lf 1859683) (lf 133050571571216)) (node (lf 7896026205551422750854) (lf 1441187618644951072) (lf 1080992568866095278) (lf 1335363)) (node (lf 53330676293649) (lf 8707854109071898132620) (lf 3482023) (lf 827456)) (node (lf 1400875) (lf 118211594469526) (lf 3342675) (lf 16644014200)))) (node (node (node (lf 1105927) (lf 11879686285) (lf 136904298930391) (lf 3424615)) (node (lf 5570224147) (lf 35737953558581) (lf 15504007335) (lf 10201563160)) (node (lf 12550643851) (lf 127008023060679) (lf 2007157) (lf 11677466670)) (node (lf 1859747) (lf 123709085573321) (lf 3227941) (lf 128656685744206))) (node (node (lf 84122371432583) (lf 62125695688749) (lf 1810643) (lf 3252619)) (node (lf 47830433718291) (lf 136901614182553) (lf 7181459499) (lf 133051376877596)) (node (lf 1302559) (lf 14027399305) (lf 136905574121688) (lf 113261912113206)) (node (lf 56628540203047) (lf 14430150867) (lf 3424567) (lf 128657893703776))) (node (node (lf 918828892453707914) (lf 133603213615283) (lf 1008927826794610844) (lf 95667175669776)) (node (lf 118207768879239) (lf 68723570860061) (lf 132507057627309) (lf 131951999451166)) (node (lf 53328528793625) (lf 6241755211) (lf 8389369917) (lf 12483076154)) (node (lf 7046766631) (lf 16443449557) (lf 3211591) (lf 131956831289446))) (node (node (lf 96217938911371) (lf 12416622741) (lf 1089997568963535010) (lf 86871619387416)) (node (lf 84628054252200188107210772) (lf 811075) (lf 1657386792527724592) (lf 14362632278)) (node (lf 123705863954585) (lf 1504246261309030414) (lf 3293449) (lf 16107044928)) (node (lf 129205167038635) (lf 48934106603545) (lf 3490135) (lf 129205167038635)))) (node (node (node (lf 10134560903) (lf 15906218125) (lf 136903762043033) (lf 3211625)) (node (lf 1237139) (lf 66524816023607) (lf 62129454243881) (lf 100066027552796)) (node (lf 1302675) (lf 127008023044231) (lf 136905641320661) (lf 123156980039726)) (node (lf 1482915) (lf 123709085556881) (lf 3211559) (lf 13825441870))) (node (node (lf 2885804043) (lf 62125695688721) (lf 68725987057749) (lf 3506553)) (node (lf 30238650327059) (lf 4094124083) (lf 15772442827) (lf 95668115193886)) (node (lf 1288047087694561294) (lf 8560262142083443769480) (lf 136904768684216) (lf 15369420854)) (node (lf 88859811084653856798556166) (lf 14430134419) (lf 3350935) (lf 15033401440))) (node (node (lf 43433863553039) (lf 133603213598867) (lf 1585320401323098144) (lf 9664225296)) (node (lf 100615985488007) (lf 68723839311917) (lf 1974479) (lf 11677319203)) (node (lf 35736342732825) (lf 14027432139) (lf 3187075) (lf 131953878499386)) (node (lf 12416524455) (lf 1761367) (lf 3359055) (lf 133056611369066))) (node (node (lf 82209907429036952849072140) (lf 1396146674501828646) (lf 958565) (lf 102264782405656)) (node (lf 119309428072601) (lf 1679561) (lf 1085497268139327664) (lf 15436374118)) (node (lf 123705863938193) (lf 1712209) (lf 3522833) (lf 13825065027)) (node (lf 6862972516324592599178) (lf 66526426882121) (lf 3375457) (lf 6862972516324592599178))))) (node (node (node (node (lf 1138823) (lf 3020251149) (lf 53332287234073) (lf 3514795)) (node (lf 7674638256168252850316) (lf 101717107957911) (lf 1892455) (lf 123155503644696)) (node (lf 7969822190145161576584) (lf 125358554317000) (lf 63228563054643) (lf 16241680498)) (node (lf 319523) (lf 62128917192783) (lf 3408159) (lf 16107044931))) (node (node (lf 13355835527) (lf 1360113478899417102) (lf 123709622395033) (lf 3375473)) (node (lf 14161436819) (lf 66524816023577) (lf 136904835915977) (lf 117658213859356)) (node (lf 1532043) (lf 7047028807) (lf 1693419988130267224) (lf 131953073193006)) (node (lf 1876141) (lf 8855446076609906966728) (lf 3440943) (lf 128657222615126))) (node (node (lf 1663115) (lf 132503030800529) (lf 15101305045) (lf 3391869)) (node (lf 47832446984199) (lf 12550824107) (lf 1941613) (lf 113260301500446)) (node (lf 1318945) (lf 13758980235) (lf 942139) (lf 136351656640566)) (node (lf 127005875364007) (lf 6241820755) (lf 3506497) (lf 16108003440))) (node (node (lf 43432789794823) (lf 4094107701) (lf 123709823844512) (lf 126453501706256)) (node (lf 7895918115861830975622) (lf 1441187618913452080) (lf 1892559) (lf 12483584058)) (node (lf 35736342700049) (lf 15906611405) (lf 3326211) (lf 13825065024)) (node (lf 12416524425) (lf 118761685926086) (lf 3162451) (lf 16107143280)))) (node (node (node (lf 1335435) (lf 11879686315) (lf 136903762043093) (lf 3309923)) (node (lf 3422724115) (lf 101167352037526) (lf 1612345848116068390) (lf 131951596797976)) (node (lf 1302685) (lf 56630687948871) (lf 134156727894194) (lf 1335420)) (node (lf 1368227) (lf 62128917192721) (lf 3522847) (lf 123159127523406))) (node (node (lf 7305658333200028598407) (lf 792729753094504590) (lf 9150562459341049888920) (lf 3506545)) (node (lf 954862087519248530) (lf 136901614297257) (lf 1925227) (lf 126454307012636)) (node (lf 10478164998020239958028) (lf 15638012103) (lf 136905641238713) (lf 102266795671606)) (node (lf 30239724216359) (lf 1728595) (lf 3277107) (lf 14362312790))) (node (node (lf 95118293082253) (lf 92487031319405306755432466) (lf 14832738461) (lf 85771570872336)) (node (lf 100615985504407) (lf 35738222026797) (lf 110016824868412175078228012) (lf 15369224222)) (node (lf 53328528793629) (lf 1053955576194228362) (lf 8389566525) (lf 113262180548666)) (node (lf 1384489) (lf 14832804051) (lf 3260741) (lf 1015909))) (node (node (lf 87420906365063) (lf 12148170901) (lf 106994141370980030466244642) (lf 136349106503696)) (node (lf 1253401) (lf 581699) (lf 1657386792527921232) (lf 13825064995)) (node (lf 88521357631641) (lf 1695823) (lf 3514795) (lf 1876032)) (node (lf 58827026571307) (lf 1777753) (lf 3359063) (lf 58827026571307)))) (node (node (node (lf 1543626759) (lf 15906250925) (lf 123709622509721) (lf 3457383)) (node (lf 5570453523) (lf 31339772813337) (lf 1908841) (lf 86871887822876)) (node (lf 1286283) (lf 118210990497927) (lf 68727597867093) (lf 11677491246)) (node (lf 10773348927599370633250) (lf 114912858284177) (lf 3260709) (lf 131955220676686))) (node (node (lf 92919001325703) (lf 35737416622121) (lf 1728715) (lf 3375481)) (node (lf 30238650343447) (lf 833265998702641304) (lf 15906726115) (lf 10469998620)) (node (lf 1288047087694561294) (lf 15638143177) (lf 136905574121656) (lf 117659958689846)) (node (lf 56628003266567) (lf 133605092925651) (lf 3473719) (lf 131956428636256))) (node (node (lf 1171471) (lf 102816619585683) (lf 1843297) (lf 100065222246416)) (node (lf 118209782161559) (lf 35738221977629) (lf 1080994217999302828) (lf 133051511095326)) (node (lf 35736342749201) (lf 7315497035) (lf 68727329366077) (lf 15369453626)) (node (lf 3825606697) (lf 14564368533) (lf 3162443) (lf 136354877866086))) (node (node (lf 96217938911367) (lf 16443187381) (lf 827491) (lf 10939990040)) (node (lf 84628054252200188107210760) (lf 696393) (lf 1657386792259289136) (lf 15033720928)) (node (lf 123705863954577) (lf 1504245711217672206) (lf 3326217) (lf 16241279040)) (node (lf 102816082649227) (lf 53332287348809) (lf 3539287) (lf 102816082649227)))) (node (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 136904298930389) (lf 3228009)) (node (lf 12013723795) (lf 31339772715033) (lf 108807456308923179341512744) (lf 102265050841116)) (node (lf 12550660235) (lf 1035945575865450695) (lf 136905641320629) (lf 11677769774)) (node (lf 1417385) (lf 132505178579089) (lf 3227943) (lf 123159664394326))) (node (node (lf 5033287691) (lf 62126769446953) (lf 53332555767837) (lf 3539321)) (node (lf 47830836371475) (lf 4094124075) (lf 15772442795) (lf 100066161770526)) (node (lf 157232243326990) (lf 1663051) (lf 1024115) (lf 126456051843126)) (node (lf 100617059377319) (lf 133605092909203) (lf 3375425) (lf 15435874405))) (node (node (lf 25840603750411) (lf 6863008549520194945170) (lf 1585320401323032608) (lf 113259361976336)) (node (lf 118208171532423) (lf 68723839311901) (lf 1974447) (lf 11678277678)) (node (lf 53328528777241) (lf 15906480331) (lf 3195139) (lf 133053390143546)) (node (lf 11342766217) (lf 1540279456911474758) (lf 3440975) (lf 136355146301546))) (node (node (lf 82209907429036952849072136) (lf 1396146674501828630) (lf 1876195) (lf 10201071640)) (node (lf 6789122479188201341064) (lf 1745097) (lf 1990771) (lf 15704809578)) (node (lf 123705863905425) (lf 53331750412365) (lf 3424537) (lf 14362001475)) (node (lf 8633859947400709554314) (lf 48934106505241) (lf 3408225) (lf 8633859947400709554314))))) (node (node (node (node (lf 1204359) (lf 7315234859) (lf 66526963769369) (lf 3539297)) (node (lf 7674638256168252850312) (lf 101167352135846) (lf 57731273252903) (lf 15369175064)) (node (lf 10671595667) (lf 1630279) (lf 134706483716307) (lf 16643981347)) (node (lf 352291) (lf 53331750412305) (lf 3440927) (lf 16643981379))) (node (node (lf 11208417415) (lf 1360113478899384334) (lf 136904298930329) (lf 3441009)) (node (lf 29139004497941) (lf 101717107974297) (lf 136905372803273) (lf 123155772080156)) (node (lf 837756402579685514) (lf 7047159881) (lf 1693419988130267192) (lf 133052584837166)) (node (lf 1876149) (lf 8855378520966094717072) (lf 3457327) (lf 131955757547606))) (node (node (lf 15944059559947) (lf 1080961229026328744) (lf 15101305037) (lf 3416479)) (node (lf 100615582834835) (lf 103366643826858) (lf 68727060930667) (lf 117658348077086)) (node (lf 18144022470681) (lf 15772278987) (lf 876603) (lf 12214829110)) (node (lf 127005875298439) (lf 6241853525) (lf 3522881) (lf 16241279077))) (node (node (lf 43433863536647) (lf 93091568025198314593337364) (lf 123709823778976) (lf 128652524994576)) (node (lf 7896026205551489900690) (lf 1441187618913452064) (lf 1892527) (lf 524323)) (node (lf 53328528744465) (lf 14832738445) (lf 3350935) (lf 14362001472)) (node (lf 15637881001) (lf 118761685926038) (lf 3277139) (lf 136355683172466)))) (node (node (node (lf 1335443) (lf 11611234445) (lf 119311441764505) (lf 3342691)) (node (lf 5570207763) (lf 100617260679318) (lf 1612345298024710182) (lf 133051108442136)) (node (lf 12550643859) (lf 98530627489893313900199942) (lf 134156727763122) (lf 100067235512366)) (node (lf 1400995) (lf 123709085573325) (lf 3178789) (lf 15369617486))) (node (node (lf 1122313) (lf 1450033) (lf 9150593986187708924056) (lf 3539313)) (node (lf 1237015) (lf 136901614297241) (lf 7315742795) (lf 128653330300956)) (node (lf 10805813397) (lf 14564335817) (lf 136905641107641) (lf 12214337590)) (node (lf 56628003282983) (lf 47834460741651) (lf 3424565) (lf 15369764960))) (node (node (lf 112711552868493) (lf 102816619602099) (lf 123709890928797) (lf 86871082516496)) (node (lf 118208171548823) (lf 35738222026781) (lf 132507057873101) (lf 126454441230366)) (node (lf 18144022437905) (lf 1679437) (lf 8389501021) (lf 117660227125306)) (node (lf 3288670247) (lf 16443416787) (lf 3293509) (lf 1876092))) (node (node (lf 96216999387271) (lf 16443154611) (lf 133606435250403) (lf 9664692240)) (node (lf 48929945346057) (lf 614467) (lf 1657386792527921200) (lf 13825761358)) (node (lf 88521357631633) (lf 1504246261309063238) (lf 3547567) (lf 15435874368)) (node (lf 90068884532266470469812234) (lf 53332287348821) (lf 3424599) (lf 90068884532266470469812234)))) (node (node (node (lf 2617368583) (lf 12684992653) (lf 136903762043081) (lf 3506535)) (node (lf 1220755) (lf 35737953558569) (lf 66528037642343) (lf 10940022812)) (node (lf 1532061) (lf 127008023109831) (lf 68727597867061) (lf 113261375242286)) (node (lf 1384611) (lf 123709085573265) (lf 3309861) (lf 133054732320846))) (node (node (lf 110511187370119) (lf 35737416622097) (lf 14765670602) (lf 3424633)) (node (lf 47830836387863) (lf 1116994424494424216) (lf 15906726091) (lf 10603487262)) (node (lf 157232310509590) (lf 14564270217) (lf 136905573990584) (lf 123157516910646)) (node (lf 56628540137479) (lf 16309199059) (lf 3506487) (lf 133055940280416))) (node (node (lf 25840603766799) (lf 133603213631667) (lf 53332287299617) (lf 102264245534736)) (node (lf 100615985488019) (lf 68723839311925) (lf 1974507) (lf 136350046027806)) (node (lf 53328528793617) (lf 5167996941) (lf 14020088509751603462204) (lf 126456320278586)) (node (lf 7046832169) (lf 16443482325) (lf 3244363) (lf 15436054630))) (node (node (lf 1187857) (lf 16443220149) (lf 860261) (lf 95667712540696)) (node (lf 101715631349911) (lf 696397) (lf 16175145169) (lf 1876131)) (node (lf 88521223381137) (lf 114912858300615) (lf 3293455) (lf 16643981376)) (node (lf 129205167055019) (lf 66526963769431) (lf 3293529) (lf 129205167055019)))) (node (node (node (lf 13355786375) (lf 1433647) (lf 123709622493337) (lf 3342697)) (node (lf 14161207443) (lf 66524279136281) (lf 108807751456828358694338600) (lf 10469507100)) (node (lf 1302667) (lf 1035941177416278150) (lf 1103514964915290292) (lf 15369355310)) (node (lf 1482921) (lf 132506252353737) (lf 3244331) (lf 14362124374))) (node (node (lf 5033517067) (lf 62126769446929) (lf 68725987057741) (lf 3187075)) (node (lf 47832446984211) (lf 3959840811) (lf 15772246187) (lf 102265185058846)) (node (lf 10805829783) (lf 12175328511995280900106) (lf 1024107) (lf 128655075131446)) (node (lf 100616656707719) (lf 16309182611) (lf 3408193) (lf 15436914790))) (node (node (lf 43432789794827) (lf 8929061900174174208146) (lf 1585320401054597152) (lf 117657408552976)) (node (lf 118209782210711) (lf 103916399599773) (lf 1925351) (lf 12214255651)) (node (lf 35736342732817) (lf 13758980237) (lf 3227907) (lf 136351925076026)) (node (lf 15637749927) (lf 1540279456911474710) (lf 3457359) (lf 15704490090))) (node (node (lf 6493974569610265067656) (lf 1396146674501730326) (lf 1908965) (lf 10201096216)) (node (lf 7969714099905612644488) (lf 1876169) (lf 7852679251) (lf 16107044899)) (node (lf 725166411895472272) (lf 62127843434573) (lf 3522841) (lf 15033172035)) (node (lf 1417261) (lf 66526426882073) (lf 3440993) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a3f6c3b907c9 0x1c4a3f7c6610476 0x19623f8c23b047e 0x1fc63f886530472) (w 0x122a3f9c38506dd 0xc123fac1850316 0x1fc427a47f7865e 0x1fee32486108ff3)) (q (w 0x19242c147fd8b7a 0x4dc400c5bd0fff 0x201631c85a49007 0x1a32403c6490b79) (w 0x20263f187b5080e 0x161a2e3c56f0b8d 0x1712405c6130c72 0x20362c582eb0ada))) (q (q (w 0x1704407c6390c6d 0x189e31c86269023 0x106418248138c6e 0x205e32485a2902b) (w 0x206631b86390bfd 0x125c292481b88be 0x207e3ff85fa903b 0x192431a48218276)) (q (w 0x15a431b85289047 0x1b4c1c6864e8c6f 0x173c2fc8596904b 0x1852413c2f9032a) (w 0x201c2d148298ad6 0x201e41185b08b47 0x10da415c347086d 0xd6c3fb482d8772)))) (q (q (q (w 0x20c63248624905f 0xe461c883950609 0xa221cac36b0609 0x1632419c0c704b2) (w 0x20d609c858d8ade 0x13342c986330c41 0x6cc11144cd832a 0x15c42c181388c43)) (q (w 0x160e11c82ea8ae3 0x20de2d3862b0b11 0xfa241cc2cf0d61 0x125c3fc483b81a6) (w 0x5640aa86608ff3 0x64412d8010907b 0x21060ba8142907f 0xb92421c29b04f5))) (q (q (w 0x9d4290484585a2 0x88c2d18844908f 0x20c430848458472 0x4e2425c4ed1093) (w 0x162409c484d906e 0x2d409d484f8ad6 0x9a412e485182a6 0xba4400813a90a7)) (q (w 0x215e212846890ab 0x180a42cc6f30021 0x21762e2885b8c0a 0x18ac2ef485f88ba) (w 0x218e1cf846890c3 0x16a42f0c6050bc1 0x219e2b485b290cb 0x42434c81f08b9))))) (q (q (q (q (w 0x45c3728111022a 0x21b642f82e890d7 0x42437c70d0021 0x1bd400846e98dd2) (w 0x1b9637280108deb 0x21c622383930609 0x169a207c40f1029 0x170c11385a78ad6)) (q (w 0x1d942748712902b 0xe3e1c7830490e7 0x4237bc6f70021 0x16c243ac11b023e) (w 0x204429445b18c92 0x21e62d885bc90ef 0x15b42db487b84fe 0x21fe2c5827f10fb))) (q (q (w 0x161c440c6390bdd 0x17b2442c3e11107 0x222631a88878c92 0x219c2c3488b87c2) (w 0x13d42b7862e911b 0x162c43e8280911f 0x224e2b785f49123 0x16aa370c6e10021)) (q (w 0x22042ee456f8ade 0x225e1b983e1112b 0x1d9c39a829b0f55 0x226e44385fa9133) (w 0x162a322c6470c89 0x77c0d4456d8ada 0x1da414d87b88b17 0x474008489d8e6e)))) (q (q (q (w 0x9342b085ac913f 0x1bcc0d445618b2a 0x172c17c48a18f42 0x1f3c38681a89147) (w 0x6542b385988e1b 0x1666379889e8acf 0x14ec241851d0b15 0xb1a2c5c18d0a6e)) (q (w 0x217417446f38086 0x22961dd83e6913f 0x229e0c68191051d 0x176a454c81505d1) (w 0x22b62fd88ab8c92 0x223409a48af86e6 0x15a4309848c826b 0x16e444983e09163))) (q (q (w 0x22ce41485f09127 0x4ea2d9c8050b65 0x22541b94805910a 0x1b1c44b86c4916b) (w 0xd261a48436912f 0x150436a82570d7d 0x1ad245bc6d90a7a 0x1ab245cc2d1059e)) (q (w 0x1caa45dc757059e 0x1f7a45ec69905ba 0x123245fc6af05ba 0x203409d48c1892e) (w 0xf841b9878a9187 0x15a42b585ef0bbe 0x225c09d85870b12 0x225e36e80108ad3)))))) (q (q (q (q (q (w 0x2b2453c8a70021 0x25e04b83d90262 0x2b2098c6ef0021 0x120c285426d84da) (w 0x20dc09d43d988fa 0x6340e546ef844e 0x11fc24185348397 0x31c12a8288918b)) (q (w 0x23262b58628918f 0x232e38c83f70e51 0x722466c23705d5 0x16f417348cf83b6) (w 0x234e2d9822891a3 0x1dc21eac3d50159 0x1de246ac7dd0536 0x156400148d78536))) (q (q (w 0x46c37a45598ab6 0x9fc403852a8ab7 0xa6414d8690900f 0x7260c681c891b3) (w 0x123a46dc29f0a51 0x11f423948dd8366 0x21e442144738326 0x20c42ed48df85d6)) (q (w 0x170a470c4f51063 0xbac2b5c6290ad6 0x238e14d86c08c53 0xb9c472c87904f9) (w 0x4d609a827c91cf 0x23ae14f88e9816a 0x1792476c1b304f5 0x144c29445e58c7e)))) (q (q (q (w 0x175631f85d491df 0x19a2438c44510e1 0x87c11c8725046e 0x23ce443862491e3) (w 0xc7a47ac29f0eed 0x23de1f583e70656 0x23e6208831107d1 0x184a263c4c709e5)) (q (w 0x111c18246138c72 0xb4e169869e91f7 0x23f6013802b07d5 0x176a47fc3d10609) (w 0x104418245db9046 0xc641f548238816 0x240e21183049203 0x11ca482c19d056d))) (q (q (w 0x147a483c4c309be 0x2426299853b04ea 0x14a2485c44511f5 0x79c255490d87fe) (w 0xe3a487c5330a6e 0x223c2d5438f8726 0x16ae0ed81ca8727 0x2446147888f8512)) (q (w 0x245606b89138142 0x9f233ac6750021 0x138c238491790ce 0x65c008491989ce) (w 0x246e1cf8304832f 0x247629984831211 0xa3a48fc46b0a19 0x125429a492184ae))))) (q (q (q (q (w 0x119c41784649247 0x119c1978464924b 0x1c3c14c8676924f 0x11c623e84709253) (w 0x18b244fc89f08b5 0xee41f3492b8c0a 0x20ee207883a925b 0x116a497c3d70a15)) (q (w 0x79c29b493187f2 0xcac1f341e78a66 0x21e4175493387d6 0x15840ca493584fa) (w 0x98e13185010ac3 0x24de09b888307bd 0x10e409b881f08b5 0x4da49cc3b9086e))) (q (q (w 0x95c288493b816e 0x10dc022834c927b 0x24fe16e82e6869b 0xe9a43bc87705cd) (w 0xbf4230846502f6 0x226c22f49418602 0xc124a2c3e11287 0x240a4a3c425083e)) (q (w 0xe6448d4903883a 0x9bc13b82c68733 0x252640f845e9237 0x206c295494b8272) (w 0x221240dc497080e 0x253649d80b707f2 0x50a4a7c7f105d5 0x24ac301495182e2)))) (q (q (q (w 0x254e12b850c9257 0xe2e24c838b09d9 0x1c9a24cc1170e21 0xdba4aac53d0772) (w 0x17ca456c45f115a 0x9f243ec27d10fa 0x256609b8957911a 0x256e303858d1275)) (q (w 0x13b24aec949026d 0x221409b495f870a 0x117a4b0c0c3110b 0x150439549638702) (w 0x1a624b3c71112cb 0x15043884969829a 0x6fc155828c92d7 0x17462e882f892db))) (q (q (w 0x4da4b7c11705c1 0x12224b4c11712d2 0x13e4299484b9096 0x17ce30285f289f3) (w 0x11942308175074d 0x5f41d3497189ae 0xe9e26b846108ca 0x24fa4b9c81f026d)) (q (w 0x16e24bac6070b8e 0xa41f345b98b92 0xc3438b497787ca 0x25d64ba845a92f3) (w 0x10dc1eb84b50a15 0x24ac22c44b5896e 0x48435d44b789da 0x25dc18f83e492f7))))))) (q (q (q (q (q (q (w 0x8bc042865292fb 0x1e602a8079028a 0x13ca042c81f0271 0x104c487497f870a) (w 0x260e20984609303 0xa1c14480270395 0x261e08b8698930b 0x10da4c4c4951095)) (q (w 0x12d4182836506ba 0x23cc1ee435d8e3e 0x12d61c2830d09da 0x117c279807906e5) (w 0x18e42fd86250bba 0xf742f685ef0c92 0x11b44c44079870a 0x17e4159860d0a76))) (q (q (w 0xbe428e85cf0352 0xfe41f7890f0cee 0xc3403c83ed07ea 0x1c542708717070a) (w 0x1c7c38e86dd0db6 0xeb426284ad09fa 0x1e6392872106ba 0x1c62479c0c3026d)) (q (w 0xd8c1a783b900f2 0xc14267836909a2 0x1c6c38f835d076e 0x12d4270871680f3) (w 0x1e439488cb092e 0x1c6418284cf0e4a 0x1c7c38d83b9076e 0x1c841ae83ad098a)))) (q (q (q (w 0xd941b1846080f3 0xed420983051313 0x24ec4bd8710876b 0x17bc31c85870a82) (w 0xfb421383dd0cee 0x1cac2338461028a 0x1c641d6836506c6 0x240c1e7890e9317)) (q (w 0x25e44c5498d860a 0xed44c6871909c2 0x1c8438f835d00f2 0xf3427c8460876b) (w 0x133c1828903079e 0x1e41ae871f076a 0x13e64aa872a876b 0x17bc1c4862709e1))) (q (q (w 0x5f41ee86530fe2 0x13e438c842d061a 0x119c230871707da 0xd741d684c509c2) (w 0xd941808729092e 0x5f433b442d86c6 0x182431f85ca89e3 0x10b403c44f985f2)) (q (w 0x1e639083b50e4a 0x1e41dac3b70609 0xed203cc35d0e3e 0xd7438f8079099e) (w 0xd7624b848880f3 0xed628e82510a19 0x14ca03cc4df00f1 0x2bc49c442d879e))))) (q (q (q (q (w 0xc7c43a83eb0d76 0x133e4be83ed0dba 0x1c3a2e5c93f0e25 0x24e405780b51242) (w 0x23f438881210d76 0x25f41f684cf0a82 0x25f420d867702ba 0x113434c872b09c2)) (q (w 0x1c7c1828343086e 0xe3c2238982899f 0x133c38d841312fa 0x21a2267c71f060a) (w 0x1aec0618969029a 0xe142a087110242 0x113434c84e10e2e 0xc141a184370872))) (q (q (w 0x1c3c38c87250e3e 0xd0c22384368c4f 0x189c49cc71b10eb 0x1cac267871f060a) (w 0x77e0ef84aa8c4f 0x19dc15780d10511 0x4435d814d129a 0x49409182570242)) (q (w 0x1c6436e85410e22 0x1a642708717061a 0xc141a18437089a 0x1c8426787190e3e) (w 0x94428744cf8c4e 0x133c49c42518a3a 0x133e395871f060a 0x1162313c46b0911)))) (q (q (q (w 0x261a36ec3e11136 0x173c17c49398886 0x12242fc830b0b9f 0x142c0ca846b0b2e) (w 0x144c28a851703aa 0x18b440e852b09ea 0x180c302863b0c2e 0x125c25b84590996)) (q (w 0xd0c21b430b870a 0xfb418584390a2b 0x1c6c270871712fa 0x1c8438e86db0e2a) (w 0x1c9438f8305069e 0x19da28bc4cf0e52 0x9bc2904603854a 0x145a302c50b0a22))) (q (q (w 0x145e38f830510ea 0x1c6c38b88cb0615 0x10dc21c844709c2 0x1b6c38a85170686) (w 0xc141a787210e3a 0x133c39487250e3e 0xa940ad82e68617 0xc2e185872a869f)) (q (w 0x116a267c8190a49 0x74c2504517829a 0x177a0e9c489091e 0x1641b984a1909e) (w 0x213e457845e8bbf 0x10da185c4d70615 0x12ec48788af87a2 0xb144b5495589ae)))))) (q (q (q (q (q (w 0x142c38f895492d3 0x25124aac30b0a36 0x20724b5c0b702a6 0x1c922edc7f30bb6) (w 0xc342ed897989ae 0x1c5c4be87191196 0x1ca421b833d068e 0xf4c289872112aa)) (q (w 0x10da2edc30b07ae 0x11841f2897d06ee 0x2dc445852486ef 0x1aec186849707fe) (w 0x25c438b87250cee 0x1c6427084d7074e 0xc042ed871b06ee 0x144c39089550e52))) (q (q (w 0xdde18583d707a6 0x142c1d3c4bb086d 0x14961bb830b07a2 0x1c6c465838508b1) (w 0x17ec21b8439088a 0xc3424486110c92 0x25f43928719092e 0x138426b84bb0e2e)) (q (w 0x2554394830b0e42 0x14941bb850b08d6 0x1c841ae87248617 0x149618687f286ef) (w 0xc2a2edc9690e55 0xc5c1f2430b89be 0x25561db830a9117 0x50a4b4c71f11f6)))) (q (q (q (w 0xe6c3fc40418082 0xf741f6846106f6 0x192431586250be2 0xc341bb86110c2a) (w 0xc144b483b90e32 0x1c5c39083ad12aa 0x1c7c185846b09c2 0x4da308c4d70e4a)) (q (w 0x1a6405b8615828e 0x1c4409081170d76 0x18e42c389558a82 0x19dc18683dd0bde) (w 0x26041f684270e32 0x1cac3088729121e 0xc2c1d6871f0a0e 0x135c27087170e42))) (q (q (w 0x25a614c82ea8c23 0x177c35d812112cd 0xdec1cd81450ca6 0x1c84186846108ca) (w 0x255433b4971888e 0x207439484270e56 0x192431c86350b0e 0xfb41ee85ed0bde)) (q (w 0x176c286851312e2 0xc1418683430986 0x1c7c1dc83b70e32 0x1c8418583ad00f2) (w 0x135c39284e10e2e 0x26413645db8c22 0x9b60c984708133 0x147a12fc19104bd))))) (q (q (q (q (w 0x63c0fd44718906 0x7f60c781fc83f7 0x211a12ec19104b9 0x120c290451f8906) (w 0x12ae23f84aa8a43 0x214a26ac48109a9 0x63446745ed8322 0x18460c989188bdf)) (q (w 0x146224ec4770939 0xbbc19f451988f6 0x7be0c381ee867f 0x93224fc477093d) (w 0x6140dc424d8312 0xec617883b08373 0xc3a0ddc1850375 0x62c236430f85da))) (q (q (w 0x1926068896c88db 0x98a423c44f1281 0x158c001426388f6 0x158e2b2800288f7) (w 0xa2aec55d0005 0x163c0ca40038abe 0x15962c881948abf 0x6522c7c5930329)) (q (w 0x165c0ca45918b2a 0x99e2d78266832b 0x152217cc5cd05f1 0x191c2c045498c86) (w 0x15f631c857c8b03 0x15e2133c63904cd 0x17242bd45798c56 0x15fe2e4857e8af7)))) (q (q (q (w 0x15722c9c63f0c11 0x19042b2455d8c82 0x1656319860a8acb 0x18722cbc6330b39) (w 0x18cc001459d8c66 0x163e319858e8007 0xbe22c8c6230b21 0x17e42b942f98c46)) (q (w 0x15de2fc85768ae7 0x17da2d7c5f90bd1 0x17e423d45c98bf2 0x17362fc85ce88f7) (w 0x16822bac5bb0ae9 0x16ec2b145a18b76 0x6360c680108ac7 0x420cdc19b0021))) (q (q (w 0x63c00841938326 0x6460c88010831f 0x420ccc1990021 0x1ae400845bb8dd6) (w 0x17a637d80108b9f 0x422fbc7050021 0x1a5c00845f98e02 0x182e38480108c13)) (q (w 0x4230ec6fd0021 0x240d440118ca2 0x3600681a88013 0x11b2007c00f0351) (w 0x18420d4c47505e6 0x624131446d88fa 0x18460a9894c84c7 0x1732311c8b30911)))))))) (q (q (q (q (q (q (q (w 0x6a2315c3fb07e2 0x137c2ed46338c1a 0x18e614285ec8bb7 0x18fe391853f0e55) (w 0x740e545db8bb6 0x1906011828e803b 0x190e00680090321 0xbaa323c2cf05cd)) (q (w 0x27c4884651854a 0x15ac2794697800e 0xf3449746b985d2 0x14341e78510879b) (w 0x1bee25083748dd7 0x159a37ec7f109e5 0x22f4174470185b6 0x35c0c947058fe2))) (q (q (w 0x5ec233470981b6 0x22ce228839b10a7 0xbac408c8110a55 0x3c0048896919f) (w 0x12841b84919801a 0x247e124891e8943 0x1262497c53f0e45 0x24fc173869905a2)) (q (w 0xee41ad84368933 0x24da4a0c4471306 0x2e41ef494d816e 0x25b626284ec92ab) (w 0x12762b2861b0939 0x1caa4b8c06d0285 0x176c4c0c7270a7a 0x25dc04d88969317)))) (q (q (q (w 0x10dc022889787ce 0x263e0578142931b 0x209e26584c9104d 0x10b61a684f70859) (w 0x13de175856b09e9 0x19da34bc0a50d2d 0x5e438987f10ca2 0xfaa328c17b028a)) (q (w 0x1c7c48c4991804a 0x264e44d83dc9233 0xb9a4cac0cf07cd 0xd4c1b7499782d2) (w 0x542b1435986b2 0x26661b9836f007a 0xf741f080930761 0xec44cc85ea9337))) (q (q (w 0x17ae1ee83e10126 0x179c185832105f1 0x1c741ee899b075a 0xcfa17cc7270e2a) (w 0x26761b9836f007a 0x26324cfc35f0101 0x159c30f498d8772 0x268e08a84529343)) (q (w 0x2696173885d08b5 0xc2c17d82fd1345 0x35449649a38772 0x26664cc85d8934f) (w 0x153417349a9933a 0x239e06188e69357 0x14824d6c4df0c7d 0x130448d830b05fa))))) (q (q (q (q (w 0x95c49e850f04da 0x13044b0870e8983 0x48434c86bb029a 0x1c841868437022e) (w 0x232c4c089ad12ce 0x45c22944c18e32 0x1c8c18582fb05fa 0x13044c089678a7e)) (q (w 0x1cac2a0871108aa 0x1aec22185168983 0x145e08b81210d32 0x17fc39585410e22) (w 0x13041d683dd1102 0x26b4390830d1196 0x2bc1f544c18e32 0x26b618d83e89197))) (q (q (w 0x145a4d7c31507d1 0x4dc39587ff0bf6 0xc2c19583eb015e 0x1a640a6898d07da) (w 0xee409086bb022e 0x26044b287110c7e 0x21a409b45178982 0x11544b3872a8c7f)) (q (w 0x259438889810772 0xf02260c4c10a2e 0xc0443a85178146 0x2596050828890d3) (w 0xf724b3c39908cd 0x1c1438949b1861a 0x1a6445e834e8e0b 0x1c4c0af8704869f)))) (q (q (q (w 0x13c2382c6530d32 0x13c63898705069e 0x13c24d9c4df0e41 0x135c39144f18ca2) (w 0x26d639586518a7e 0x19dc31e85c7069d 0xd3e1f684250a56 0xe84382856b0ff1)) (q (w 0x180c1a7463d86f6 0x125c31e8469084a 0x249c22484df0e42 0x1c4c39285db0e52) (w 0x14f4393853f0e46 0x26d4260871b0e56 0xdfc26484ec869f 0xeb41ee862b0c07))) (q (q (w 0x11ac0d486050c1a 0x1c84186849706ee 0x1c5438e871f09be 0xbf429f87230e32) (w 0x1cac29e87270bb6 0x23242de87fb110e 0x1c941a784f10b86 0x1ca4260871b136a)) (q (w 0x11841cf898a8c7b 0x1fe60928896873f 0x11ac183831306ed 0x1c7c1dc860507ca) (w 0x16f43fd82fd0e52 0xd3c4da872509e2 0x1ca44c085db0822 0xd3e260871b0c7a)))))) (q (q (q (q (q (w 0xa1a1bbc8c90df9 0x112c18244c184ae 0x1754451444b889a 0xd4c31ec99d09e3) (w 0xe1429283f5061a 0x9a412f43c7878e 0x36c0e3828f051a 0x105c20683048dfb)) (q (w 0x10ec1f78458881b 0x10a421083048e3f 0xf441b087f68e53 0x145e28b84368fef) (w 0x125425384ed0e49 0x249e2b185d8894f 0x14ea4c5c255051d 0x67c23849b5855a))) (q (q (w 0x253c38949b78956 0xc2c19683e4929f 0xefc28849b98772 0x134c12184fa9377) (w 0x217642e845e89a7 0x24ba4dec0b5026d 0xd3c1dc84170616 0x25ac4bd49bf9302)) (q (w 0xfb418584290cee 0x26741c584f08617 0x116438f83530a9e 0x218446485ff0a4a) (w 0xeb41ee85f11102 0xe142a087110616 0xfb438d87150e3a 0x137c390830d095a)))) (q (q (q (w 0x26fc38c8981069e 0x1c7c2f5430b92f2 0x1cac185892e89e3 0x1a6408686ba8617) (w 0x17fe389816302b2 0x26624d9c30d1365 0xbe44ce83dd075e 0x17ec26488ab110e)) (q (w 0x1c5422c86dd096e 0xbe61c287230db6 0x5c0b5815900d5 0x1834246845d0aee) (w 0x18b40d487fb10b6 0x1324301884b0c4a 0x14941b9803d0c7a 0xfd41c287150e3a))) (q (q (w 0x1ae18682f907de 0x122430184f90351 0x177445586130c4a 0x12dc0358712896f) (w 0xc3417c83f507de 0x1c5438e84df0e42 0x1c6424a872b09fa 0x13c2035c7231372)) (q (w 0x22ac443885b078e 0xc3427686250c5a 0xe1403587210a9e 0x1c6426b872509be) (w 0x1c5438e84951372 0x14fc39184fd0db6 0x268c44b406b8e56 0xcfa17cc98d0772))))) (q (q (q (q (w 0x5417b83af124e 0xdcc2f583dd007a 0x17ec45588870fe6 0xf1e1c284590dba) (w 0x17fc14884990e25 0x126225bc72b0a72 0x155c2ff871305c6 0x191427984b70a26)) (q (w 0x18042fe85c71192 0x261a171c72b0c0e 0xb8c22e449982c6 0x1c7431e84c90932) (w 0x1c4c1f783f5070a 0x1b6c27e89b3078e 0x1c4417c87190e2a 0x1cac29f87230a82))) (q (q (w 0x2604185871b00d6 0x126422e406b869e 0x1c4c03588610c02 0x1cac2a08711070a) (w 0x14fc39189790e36 0x150438889390e56 0x2462035c71b0e56 0x130c28681f304d2)) (q (w 0xdbc244833d08d6 0x25b2171c8ab0ff6 0x16f42e182e31192 0x14dc1488713127e) (w 0x1ac4c085db0846 0x130a171c145069e 0xdbc244833d08d6 0x261217cc8ab0ff6)))) (q (q (q (w 0x5f4494430b84ae 0x16f43898705127e 0x126634c81450e56 0x20c31785c70e09) (w 0x85410d8055094e 0x22ac17c8373098a 0x24640f9830b0932 0x1cac171851d0a5a)) (q (w 0x11a42548339092a 0x1c844dc8719061a 0x11842248699094a 0x26042ed84230662) (w 0x24ea171c06b069e 0xc2c49442f98ffe 0xbe42de893f0522 0x5f438986bb0cee))) (q (q (w 0xb8c1c4865302ea 0x1c640a284490d32 0x1c444dc846908c2 0xcc429f85410e46) (w 0x176c21184a50952 0x1cac1a7806b1302 0x108c1dc87f885c7 0x92c13344998bb6)) (q (w 0x163c0dc85630152 0x1224247849b002e 0x17642ca85970352 0x132c4ce863d0bae) (w 0x170432285570992 0x1c4c45e893f0b7e 0x11840a284490d32 0x1b6c38a871d08d2))))))) (q (q (q (q (q (q (w 0x14cc289832109fa 0x1fec26f87210522 0x22ac1b78373007a 0x1c4424c87191366) (w 0x176c211853b0a82 0x14fc391834f00d6 0x5e4c082e30e56 0xe84329805912f5)) (q (w 0x26cc4558373002e 0x150438884990e32 0x1c8c1a7806b0bb6 0x5e4c0872b0a7e) (w 0x51422485cb0d31 0xf6148846908c2 0x1194054c145129d 0xf41d087050892))) (q (q (w 0x14ec14880170b7a 0x26042ed842305c6 0x5e035872b069e 0xee41f380af026d) (w 0xf417c8718807b 0x1c4c49f85bd0ffe 0x5f434c86bb0cee 0x194c0a2844902ea)) (q (w 0xdec1c4846908c2 0xb8c29d8291002e 0x1ac4c085db0846 0x1c9200bc72b069e) (w 0x5e39580170ca2 0x118423283a10151 0xe841bb85c2807b 0xe7a01ec461007a)))) (q (q (q (w 0xf2054c5db0846 0xa441bd872b0a9e 0x1c9423083310a76 0x108c00b84390152) (w 0xd3c4c0806b0bb6 0xf62c9855e802f 0x1ae1eb83cf1055 0x116a054c3f912a9)) (q (w 0x30c09d41b99032 0x99e1dc850a8497 0xb8e1de80d907cd 0x117a17cc51b0a15) (w 0xdde276834f9256 0x117a1cfc3f708bd 0x30c49b4499899e 0x104c2238516894f))) (q (q (w 0xc441f244b79206 0x138449743118772 0x5e00b87170e56 0x132e29a83d308e1) (w 0x632267c0cd0285 0x1cb2278c027013e 0x13e63a385410242 0x227a28bc44312e9)) (q (w 0x1d12292c2dd0886 0xb74174452d854a 0x15de2a0872c8a73 0x26922cac53f0e7d) (w 0x157a2cbc407054a 0xc122e5c231046a 0x1b822fec451089e 0x2439d800f001a))))) (q (q (q (q (w 0xf4c1e5850a8bff 0xf461e888fa8c03 0x2012316c0a3086d 0x1cec2ff4651816e) (w 0x8e424b88ce8bff 0x1b8441f89ba8ca7 0x94c28e850c8cef 0xdbc1aa84ec84a7)) (q (w 0x189430b85e106fe 0x106c34243558ff6 0x243a1bfc299113a 0xfa234cc909136e) (w 0x89a35dc3e509e2 0x21ec17543938726 0x1b7604e81908db7 0x1444285826f04b9))) (q (q (w 0xeee1dd88f68e0b 0x1442388c3b90a21 0x1c5e1dc850b04de 0xee438b825d0a21) (w 0x1b6e14c86da8e37 0x1c76167815f05d1 0x156a1bfc37f0e6d 0xc4c182455b823e)) (q (w 0x1c8611c89688627 0xfa2391c5a30445 0x9ea392c335065a 0x22ba13dc5bd0b62) (w 0x35c42c47f98976 0x36c36e480581b6 0x1ec240cc28d050e 0x15043f2482b8366)))) (q (q (q (w 0x2534325484b8eb6 0x1e6a42cc64f0cbe 0xe242ef487b8a82 0x225e2a087788bbf) (w 0x15a244ec5410cdd 0x16c186814d070e 0x1ac433486d30fa6 0x15a63ca87a70f6a)) (q (w 0x22be02d80690c9d 0x22bc36280570cb9 0x22f61868372915f 0x104c073831d0059) (w 0xe2427a48cf884e 0x67c162825c91f7 0x29419a84ab1213 0xdda48cc50d0a16))) (q (q (w 0x20ac39b4377870a 0x8e406188549057 0x1a9c3b4879d05ba 0x1ed436487370f76) (w 0x8e406186ee924f 0x1e443b2878b0366 0xdde1bb86c50e66 0x1d0436984a70f4d)) (q (w 0x20c02a892706ee 0xc3432841838306 0x1f4c34687a7094f 0xf7a494c7950da6) (w 0x1c84341492f8186 0x22042de892f0ece 0x24de09c85870ffe 0x2e411c81b30db5)))))) (q (q (q (q (q (w 0x1b1c36086cf0ce6 0x129c33c4937926e 0x1ccc39a86bd0e7a 0x233c02a8929126e) (w 0x1e40c18427119f 0x130c0c884c506d2 0xee40928121022e 0x9741f683ad0686)) (q (w 0x143428580a5033e 0x15a20c1c4e109c6 0x22bc057892706ee 0x1e4215808901fa) (w 0x119c04c84c506d2 0x10cc09081170986 0x138427183ed0686 0x2940cf825d0306))) (q (q (w 0x78c48c85310a1a 0xc1425581df03d2 0xcd423f850b0c02 0x1e628583b9092a) (w 0x1da436081570cb1 0x1b1425a86c88307 0x60c41e86c70d9e 0x22407e80af0ad2)) (q (w 0x26426283690856 0x48408b84c308ce 0x5141a183b90866 0xfb41d6801700f2) (w 0x97427081e9092a 0x78c28680a5033e 0x246427185310956 0x142c3008335060a)))) (q (q (q (w 0x224c140407988fe 0x1e840d9830d0172 0x1cec3df878f0d0e 0x240f288ce8133) (w 0x5140c884c309a2 0x119c09282c50242 0x26448183d10686 0x109c27185ef0bb6)) (q (w 0xeb4124842309c2 0x14d42f6826907da 0xee428680a500f2 0x7cc26141e98a16) (w 0x10ac159864309a2 0x9a417d83030686 0x120416284c28607 0x17b41818305086a))) (q (q (w 0x21f40544303814a 0x1cf434480a98172 0x1a021bbc7a30f62 0x1e2c270878d0152) (w 0x23b400b40a98e66 0x1c7c21f863c896b 0x1cdc3a38385078e 0x1b7c39887390e82)) (q (w 0x16e443085fb096a 0xf742fa85f1110e 0x1b1a2b4c3ed061a 0x216c22f81530242) (w 0x1e7425a83850b6e 0x15a434187350f4e 0x138c27083770152 0x7a418183210852))))) (q (q (q (q (w 0x92427e84ad0772 0xa4430083ed075a 0x29403c85350bda 0x1eea03cc50d0a16) (w 0x116a054c7510a82 0x242426141e98886 0x14d41a183630956 0xcbc0528303074a)) (q (w 0x9740d181fa8607 0xd8c2618043058a 0x176c04c8903105e 0x9241dc8303084e) (w 0xfb4286850b014a 0x138c270832f0c02 0x1e626b84df00f2 0x514044883d0305))) (q (q (w 0x1d0412587a68133 0x170c3ff88c909de 0x4d212ec2eb0b7a 0x10d426143038186) (w 0x1b4a1bbc1f30436 0x1d921d2c7410606 0x13bc1c285698472 0x24fc34a44ed89da)) (q (w 0x163409c86d90d82 0xe94276862f0b8e 0x1b040b18694874b 0x8e412e44ed8132) (w 0xe943d387670d8e 0x264493425d89da 0x5c148825d0d92 0x15404188ae8133)))) (q (q (q (w 0x45c23080170132 0x131410a84330242 0x99c1bb84350986 0x137c48783390662) (w 0x7cc26b84e309c2 0x9a424a847f0c86 0x14dc0f385330bda 0x142c052824900f2)) (q (w 0x22c42ee40798a1a 0x1d9403486c08133 0x3400486e4814b 0x1d40a1425d8eaa) (w 0x3c12e43778196 0x3400786e884bb 0xa3a1d2c76d0012 0x147a276c1c301a2))) (q (q (w 0x1ba22edc50d0dd6 0x50a2f6c07300ea 0x14a22f7c99501f6 0x47437441b98372) (w 0xc343b346df8232 0x9c4163471f8ede 0x21f60b889708f43 0x8b2134c2690f41)) (q (w 0x1e520f0c1e103b6 0x50a3d0c387071a 0x3342f7489382e6 0x1d412f83b90bdf) (w 0x97e153800709da 0x23da276c46d0a19 0x1cc00848b1877a 0xa3a467c07500e2))))))))) (q (q (q (q (q (q (q (q (w 0x136413648ed8386 0xf5407e490989ae 0xd60658035020a 0x38e1f3897701c5) (w 0xc12037c06f0459 0x77a1cdc39b0742 0xf5629a8537066a 0xf4c17e81df0a75)) (q (w 0xeaa48cc3d508e2 0x11721d4c3a905f6 0x1b3448543ab870a 0x24a624b84ee924f) (w 0x22541b749378472 0xe64230489587ba 0x219643282268733 0x24e635f85410db1))) (q (q (w 0x253e3af83ff0cf5 0x25561fb83ff0d09 0x255434883f90f71 0x1e74203868292ab) (w 0x14424aac9550f56 0xfdc3bb496984da 0xe6199803892db 0x218e17d894710c5)) (q (w 0x1b224bac1471379 0x20f641e864f02d6 0x25e63a083850e65 0x117a4bdc0690e65) (w 0x58c4364981870a 0x10441e842cf859e 0x77e23f81de87a3 0x60a402c0df1009)))) (q (q (q (w 0xe742694183907a 0x134e0078642873b 0x23b2321c0cb10f9 0xf64302483d81c2) (w 0x181600386fc87b3 0xf5237ec3f912d5 0x58c29243d5918a 0xd60cf80348a4b)) (q (w 0x12da23cc479104d 0x1c07444b7883a 0x1c01a40e781ce 0x3a60b48596806b) (w 0xc341c3805b06e5 0x1eec0a686b48b2f 0x9763aa825c904f 0x21b637585210a19))) (q (q (w 0x49a43ec0211321 0x1232476c005000e 0xc343eb496b861a 0x125c3f549878f36) (w 0x35c4b2498d8fae 0x26464d0849e92cb 0x6324cac4930a19 0x1e324ccc8190386)) (q (w 0x21024cec6610712 0x125c3ee484180e2 0x3c30549a18fa2 0x268e3e58009001a) (w 0x176a4d9c36900a5 0x114441149b784ae 0x3400781929373 0x134a4dec47d0012))))) (q (q (q (q (w 0xf3c23849bf849e 0x19ac1c48796879f 0xf5e1eb86989383 0x25da34cc4970a4d) (w 0x11c09649c38772 0x4b646484c6808f 0xa324e2c257058d 0x9c14449c78052)) (q (w 0xa224e4c2570982 0x9e01381bf137e 0x23fa4dfc2750a19 0x23fe1f383eb0656) (w 0x272e12482c9058d 0x273601180210519 0x273e198832f0a75 0x2746209842701c9))) (q (q (w 0x11c612b824f08e1 0x122a4e9c23b0c9d 0xc3436249d5892e 0x17ae18685ea93af) (w 0x276629f84df0da1 0xa7c1ff80b9100d 0xaa415689bc900f 0x277640a82e493b7)) (q (w 0x3c00680090c39 0x240c749df8f82 0x2409849e1801e 0x278e3c7800f001a) (w 0x27963c881b30e65 0x1a0a4f3c05b0f2d 0x1d3a4f4c0c3016a 0x27ae33d86bf016e)))) (q (q (q (w 0x27a433c80b70e69 0x6cc05a868893d3 0x53c0a9866093db 0x27c6006801093df) (w 0x3400780090bd1 0x6cc37749f38f7e 0x1d140d987d493eb 0xcb419a87ec93ef)) (q (w 0xca419787ec865b 0xeac034882093f3 0x27ee03483749043 0x22424fec0c304fd) (w 0x1eea4ffc8f30186 0x247a500c7b30a7e 0x149c421848b0a26 0x122e40788670c26))) (q (q (w 0x2712314c62911f5 0x8e4174491f83e6 0xa640a882e69407 0x281e034878c940b) (w 0x1eda504c0690ddd 0x1eda505c7bb0a7a 0x15c4614a0d8a8a 0x11fc2994a0f846e)) (q (w 0x1fc43b94a118906 0x54436748f191e2 0x95c2874a138d12 0xa644728720942b) (w 0x11b425e81fc91cb 0x215e0b98856942f 0x4e2482c1a31209 0x15c3634a1980ae)))))) (q (q (q (q (q (w 0x28762a0874e9437 0x1d3a50fc53d0f51 0x28863d685410242 0x1c024cbc2a5132d) (w 0xec0f7470185ae 0x287e50f87ac9447 0x10ee21f843b0ba1 0x288e1118a23044d)) (q (w 0x1e92201c40312c5 0x155427749638a7e 0x153c22e45558a4e 0x216c2e188c909e6) (w 0x4940c94a258b8a 0x28a604d8192944f 0x1ea250eca1d0f59 0x1a409c47a98a8a))) (q (q (w 0x28b621385369457 0x11a4232844f0735 0x23ea227c8b3128e 0xe6c2344a2f847e) (w 0x30606085589463 0x245a519c7ff026d 0xaee09b85870576 0x245e3ff85bd1409)) (q (w 0x1194233841f0735 0x28de1c2881a946b 0x8a2060c0bb0181 0x11444814a398b4e) (w 0x11ea228c46708d2 0x1b1a51dc06300ba 0x20dc1124a3d93d2 0x176e2ed8288947f)))) (q (q (q (w 0x9be1ea826f1231 0x149c29583c90a31 0x9ac13882868793 0xf56224885284d7) (w 0x26ea28cc94708c1 0x240c232452784b2 0x24660be8a3490a7 0x28d63ee853f0fd5)) (q (w 0x1d1a520c29b05cd 0x152c43b45958b2a 0x223644689fc9487 0xbac522c5710b79) (w 0x4ec41b8228948f 0x29261d68a14906f 0x1f7a525c1250319 0x15c3774a4d8a86))) (q (q (w 0xbb417883e2949f 0x30c4ab88f294a3 0x295602b885494a7 0x295e29f853d0fb5) (w 0x237252cc2dd0d45 0xe044a24a5b861a 0x2952184c30907ea 0xfdc22d4a55846e)) (q (w 0x19741c2866894bb 0x14f42fb47a18f42 0x298629f866694bf 0x1fa2531c53d0db1) (w 0x25ec35e4a4d949a 0x1b6429f86d092f7 0x2364296867894cb 0x236447a867c8a5b))))) (q (q (q (q (w 0x27a405c867291eb 0x14f43494a6787b6 0x29ae29e868e94d3 0x2dc536c0690275) (w 0x29c6535869294df 0x2782539c53d0e19 0x15ac27749e1801a 0x90c12284d294eb)) (q (w 0xb1c37981fc8487 0x1bce11c897e848b 0xa1a4bfc5430fb1 0x16c32c4a77831a) (w 0x24ac1d54a798eca 0x258c3d6492b8de6 0x1ac416e87e494f7 0x110421e85d094fb))) (q (q (w 0x8a42d98842887b 0x16ce21c845c8883 0x22f2421ca4505d1 0x2692432c1b310ca) (w 0x98a4d2c3f70536 0x28cc4684263812a 0x1d2215dc2bb11a3 0x1a443d4a33912e)) (q (w 0x29fe2a087ea948b 0x2a060d582910519 0x14ea541c22705d6 0x21e44fe44a38946) (w 0x2a160ac82eb10f3 0x29f2521c5531485 0x4c2543c2e70b06 0x1872544c1250246)))) (q (q (q (w 0x21ba545c86f0a7e 0x14f43f04a5f94be 0x2400789f0951b 0x217e221885e93e3) (w 0x872526ca571499 0x21ec3a6421d8592 0x227644e865694af 0x1d7253bc19114ed)) (q (w 0x234c1404a8f8a7a 0x11c6238853691a7 0x2a460b1816b0c99 0x17aa549c0c70b9d) (w 0x25aa54ac8ab110e 0x14fc3ec496b8366 0x164c2e54a978fca 0x145e0b185168b27))) (q (q (w 0x1e622e5c19f12dd 0x268a4b7c7330536 0x17e22ffc5ff0536 0x360068009001e) (w 0x221c54a83c507b9 0x125c1e384f50c4a 0x3e18683f7070a 0x1de200ec1dd0039)) (q (w 0x1de20eec7710a7e 0x53434f43c78a7a 0x2a6610689e09347 0x2a6e36288bd0d9d) (w 0x2a763a685470f25 0x1d5c3ad86990ebd 0x1d7c2a387dc8d33 0x1b442a386be953f))))))) (q (q (q (q (q (q (w 0x274e4e986d29543 0x15bc2c682270272 0x2a962a087589547 0x151c553c53f0ec1) (w 0x209e41386d89553 0x2aae39685470e7d 0x1afa556c62f098d 0x1b62557c74d00d2)) (q (w 0x53409b44c7898e 0x16240d98a38829b 0x9742a0870c9473 0x15142a087e884bb) (w 0x2ac454787609563 0x1b3c00786d6951f 0x1adc36186d30d8e 0x5a43b94ab38d8a))) (q (q (w 0x54c33e4ab58d1a 0x5a43394ab782b2 0x1f140064ab982b2 0x25261c28948801b) (w 0x1a0403483851295 0xc343e94abb8d1a 0x1a042038798957b 0x125c110848c957f)) (q (w 0x1b3c54d8ab3061a 0x151445587fb09be 0x117c2fd8aa10a8e 0x1afc36286d3070a) (w 0x1d7a110c6c70dae 0x151c3b84a9b880e 0x198c4f84aa18e92 0x1a4c20387ea8cc7)))) (q (q (q (w 0x2a6e54d867a93e3 0x2ace35184430f35 0x2b0634983f90f59 0x117455f83851011) (w 0x19ca404c45508b6 0x192a0abc15702ce 0x55e0ab864f02a6 0x1d6a552caa91549)) (q (w 0x2482561c7d90a8e 0x1a42534ac58042 0x2aa455287de894f 0x1d5c2a387d0958f) (w 0xfac01588f69593 0x207c4044acb851a 0x202621b8439026e 0x147a40fc60107b1))) (q (q (w 0x1ac290451f80d6 0x1e5c1c3866a80d7 0x29fe53f875e959b 0x2aca546ca8d0fc9) (w 0x2ace22d845f070a 0x10ba567c31707d1 0x10be1f383eb0656 0x1fac3cd800f0fad)) (q (w 0x150438587890fca 0x2b4601581ca801f 0x1eb2569c84d0449 0xfe43a74ad58a7a) (w 0x71c40c4ad78cf6 0x36c4b84ad994ee 0x10bc3fc860095b7 0x1e623fcc3b91386))))) (q (q (q (q (w 0x19aa56ec66d00b6 0x86c4d949e793ce 0x23c610f88f08437 0x26424d9c27914cd) (w 0x5dc227499188ee 0x29560aa8a54889f 0x9ba507c155141d 0xbfc431426f918a)) (q (w 0x299e0928a8e90c7 0x2b7e06d80d7031d 0x23da570c3070675 0x1b3a3fcc3b90ff2) (w 0xc343a649d793ae 0x29843374ae38eae 0x1a2c2a3867a95cb 0x1b640a386b495cf))) (q (q (w 0x119420f896695d3 0x2bae1c488bc92cf 0x1a2a528ca510ef9 0x2baa576c7a507fe) (w 0x2072577c66d15ba 0x642409c9291026 0xfdc3a8481d84aa 0x138c563474f8e9e)) (q (w 0x2bc629e87e49253 0x11a2579c53d0fd5 0x25f257ac41113f2 0x2bde1dc88751046) (w 0x1d4257cc5450ead 0x15143ad4a0d941a 0x1e9c1fb87b495f7 0x15143af4afd8fc6)))) (q (q (q (w 0x1d3a580c7e715ff 0x283458083f70f52 0x2c063a7875e8f53 0x63a581c5470f65) (w 0xf4c2174b058136 0xb8c12c80d90a1e 0x36445242e3877a 0x2c1e1c288bc885f)) (q (w 0x19d4584c2a50ca5 0x17a62f486e90bf2 0x2ae655b8ab90d81 0x233a0b3c1670cb1) (w 0x19d22f6c5ed02d6 0x2ae408e86df02d2 0x297a36fcab90232 0x19ea467c12314ce))) (q (q (w 0x2a3a585c74902d2 0x8ac48d48cf919e 0x13b44db886d0982 0x2482115c25708da) (w 0x392447c257111e 0x223c04d85e9023a 0x11544aa822b002e 0x256c55d491b919e)) (q (w 0x1384110c2211566 0x255408f8115158e 0x212c00b8a1d08aa 0x67c0e54ab39236) (w 0x88428f806b0516 0x9b404d811b0222 0x9641df850f0a22 0x5c4258ab30bd2)))))) (q (q (q (q (q (w 0x2554467891b143a 0x1ae48d892908aa 0x47c48a854110dd 0x1ac36f8b0b1572) (w 0x1ae03586df1252 0x88612a80d91221 0x5c145c1250bd1 0x101c53589f08a3f)) (q (w 0x147e03582210a3e 0x10606f8041114d 0x88428f81451572 0x8860358a4d09c6) (w 0xa2c20381250ce9 0x1b7c11582e3002e 0x88603584550442 0x19cc36088b901d1))) (q (q (w 0x202408a84390d7e 0xd2c05780df086e 0xb8c27085e90ff2 0x2a3c22a8ac70772) (w 0xa2e110801700d6 0x51455c89150081 0x884494806b0516 0x2a6c2a089f08083)) (q (w 0x262a020c2210082 0x297a035c8c70b56 0x31c0354221824a 0x31e020822100d7) (w 0x31c110c4e31499 0x15342a5889e818f 0x64c4db8a768517 0x8ac03582e3824a)))) (q (q (q (w 0x2542035c041018e 0x1ac54740c780e2 0x15442a7889e8a3f 0x150414587571026) (w 0x2874270800e8517 0x1d845548ac701aa 0x28741dc8aca8a97 0x2b1c27e84e1001e)) (q (w 0x194c148854b1552 0x13f414587d70ec2 0x147c00b8a330472 0x1a72007c06b0082) (w 0x43436c428b90d6 0x56414585410d6a 0x1ac519800f02c6 0x1ac425806b1252))) (q (q (w 0xfdc4d38a1c801f 0x1ac28f800f07da 0x334549400f8082 0x1ae39182e88083) (w 0xa2e09281230bf1 0x19f21a7c34f09e9 0x268c360416782ce 0x46c40288a68a3f)) (q (w 0x17a62a2874c8a97 0x147c0b181590d29 0x1d940ac86c48a3f 0x48c092860a8dbf) (w 0x3e0078a7f001e 0x64c0cd819110d9 0x1c7e38f87648e47 0x1fe64c3854115c5))))) (q (q (q (q (w 0x20163bc84430d3d 0x3c404c4d71499 0xf6c08f854a9027 0x227e05089ba8a97) (w 0x229e1d68439086d 0x9b444f82e3158d 0x291455742e39026 0x135c17148139272)) (q (w 0x5a432542e3801e 0x58432c48c782d6 0x27220b0ca910d3e 0x54434048cf936e) (w 0x18d42aa82e4922b 0x18643fd85c70c4a 0xd161a284368aab 0x29dc14780cd056d))) (q (q (w 0x66c0cb818d0322 0xeee06c83ba9237 0x20562c182391029 0x13da1a2c3450699) (w 0x26cc51e44f7847e 0xf5e1eb890e9317 0x25c2487c15f0c95 0x594326497181ba)) (q (w 0x14b449f49a382b6 0x243e4878670934f 0x14a323c5c70c8d 0x84e04080870426) (w 0x2312189c3130fd9 0xad60d381a1056a 0x17e24d9c17308c9 0xf924ddc119023a)))) (q (q (q (w 0x9cc05649f18652 0x243a51ec0ff020a 0x23d4397490f9346 0x268e034879a91eb) (w 0x2943b789f50e5d 0x841f44a458d82 0x52c3264a5f804a 0x1643374a6b82aa)) (q (w 0x1a144f786c89523 0x1b7c3c6415782ae 0x1ecc0ac87708dbf 0x1d940b5865c93df) (w 0x51c3604a938f1a 0x19c254dc69f0cfa 0x2d44014ab382a2 0x5943304803940a))) (q (q (w 0x18e2463c8c70d0a 0x1244285409d813a 0x2d441044918a66 0x52c559453382a6) (w 0x2ace24b8a2e8c73 0x2aee1d0817d08d1 0x1b2241dc3151075 0x147c3b486a70296)) (q (w 0x2b8e43f81368a3f 0x2c3605580c901fd 0x2c3e36283850da5 0x1da24d7c0e1135d) (w 0x1dca0b3c8c702ce 0xe1455a48399072 0x19cc0ad8694918f 0x1e6a31cca9b0c72)))))))) (q (q (q (q (q (q (q (w 0x7ac5694a5994b2 0x1ad40a587789537 0x2c4605a8a6c956b 0x1d02245c29b0915) (w 0x29b2589c7d30366 0x5d4234487f90fe 0x8fc3144b158742 0x2c5e05a887e8c53)) (q (w 0x2c6634a815f0c9d 0x2c5a067c0cf12a1 0x10c4e249518366 0x20064008a028087) (w 0x29ac58c4b17826e 0x20f406c818e9633 0x262c35e483d851e 0x188c1ee498b93d2))) (q (q (w 0x271e01589c68c47 0x19ba58dc0690ca1 0x220c1f14b1d82ea 0x1184180842c963f) (w 0x135c26d8a110732 0x286e50d865e885b 0x100620084050ba1 0x4ea202c4e7002d)) (q (w 0x252453645d1947e 0x15c603485709293 0x1a5e003869711ed 0x89a0ecc1d91321) (w 0x15bc54149919502 0x41c2fb4a3f8b8e 0x5ac33581090c86 0x5a434781630d66)))) (q (q (q (w 0x2a063ba81590daa 0x25e232809701fd 0x1aca1b1c363120d 0x1edc0af8a838892) (w 0x2c8633587751502 0x190c08f811b0bed 0x2a0a590cb211647 0x1edc59086d50296)) (q (w 0x2932541c7751502 0x10544a3886990d2 0x1f245418918928f 0x1aca540ca810f6e) (w 0x5540af86d5021a 0x2a063ba8a810cd6 0x2a0e36a810b151d 0x1a3c0ad86b302a2))) (q (q (w 0x2172540c7751502 0x2a6c483485d870a 0xcf454084af0fb6 0x20d431744af898a) (w 0xdc454084af09e6 0x1f6e1c2884e895f 0x2442427c2dd1405 0x11b449e46418c82)) (q (w 0x2226444890c9643 0x4f2486c5131491 0x7c0414a49963e 0x2c9e270826c964b) (w 0x119a47ac52d11e9 0x3fa594c1750736 0x1c4894b2b815a 0x54436d40d781ae))))) (q (q (q (q (w 0x5444014913816a 0x15a62b487949007 0xf7a4b7c96f0ec9 0x24ea596c3ff016e) (w 0x52c3514b2f82a2 0x2cc616482df05ce 0xb640e880490999 0x89c03d84f304ca)) (q (w 0x1894427858305d2 0x22ac2e3856f0af6 0x4e2024c15f0bc6 0x16620e8c6c71436) (w 0x1b1c266c1190c86 0x1a0c3b38a1d0296 0x28722ccc76702b6 0x16643528b33822e))) (q (q (w 0x2cd60858a1c8b33 0x2cd436381550ecd 0x1d9a59ac5990cbe 0x197c59a86a502be) (w 0x17f44b345998b32 0x11242324b3590c6 0xbf41978b2a966f 0x2ce626f8a7a9657)) (q (w 0xc3a59dc2391225 0x12c4187c48f0716 0x13843d2438b8966 0x2ec2ae85d30716) (w 0x1fec464822304fe 0x16f42e188170b62 0x16643be86f10b06 0x1e2c031805d0366)))) (q (q (q (w 0xc3a1c5c23900d2 0x81c3fd88c90352 0x1ac2de85c303da 0x6542e982d91406) (w 0x1a451d855d0c1a 0x17611c806300ba 0x1ffc2de884f0f59 0x2b5402e80bb026e)) (q (w 0x1a941c582970526 0x1bc43cf87671666 0x1cd40d985990efa 0x17638c8a210d8e) (w 0x1b6a031c1211435 0x13340a18683015e 0x194a05dc59902ea 0xfb421387ab1132))) (q (q (w 0x1a0c1cb817d08d2 0x1b1c0348b3b0f16 0x1d9c11c80630176 0x287402a805d0f3a) (w 0x1c6439a81b30b32 0x166409c86c680bb 0x16a4341856d099a 0x8e440a82270532)) (q (w 0x6cc2cc8a1d0ece 0x18e02e87190e6a 0x89c2d4856d03a1 0x197c11d805d0366) (w 0x1cd42cc871900c6 0x1e8a02eca1d0242 0x2aea02ec05d1672 0x138c53d4063884a)))))) (q (q (q (q (q (w 0x75c24e405d80ba 0x7460bc8b348177 0x1e9c3d684d712c5 0x137400b405d80ba) (w 0x7b62c6813683af 0xc3e31081eb058d 0x1dba1c5c90b08c9 0x1514396439786ba)) (q (w 0x12763238606884b 0xf7417b83af1351 0x151c4558887152a 0xbde186845f0bf6) (w 0x17e21d7c0b71491 0x70c14544b3824a 0x1f84271897e899b 0x133626689210abb))) (q (q (w 0x15b615382ab0019 0x16a626680db1375 0x144c3d388891659 0x14442868711075a) (w 0xa4423685430fc2 0x1b4c27187d90fc6 0x1a3426682850b52 0xeb44a645438ada)) (q (w 0xab4006456d9642 0x2342006c5430552 0xb1c36982c902a2 0xa1414880af0b52) (w 0x1dcc00681f1099a 0x1572006c2af0d1a 0x36143800d0456 0x26c00681c30965)))) (q (q (q (w 0x95c2ae400d899a 0x9b449e400d801a 0x7dc26081c509e2 0x132c29d41f583ea) (w 0x36407085f88997 0x1d7c14d8748899b 0x6640cb82468a87 0x157655b8768848f)) (q (w 0xec22d4c2390445 0xec61f083e30786 0x210a2e9c56b0de5 0x8e40348ad3057a) (w 0x191e1ad899e857b 0x40a2e9c5d31405 0x5643a4465f806e 0x1bc627180168d4b))) (q (q (w 0xeaa379c2fb1075 0x12ba38cc069010a 0x2a0403488350bc6 0x1cd614d88de895f) (w 0x1e7614c815111d1 0x4e23cfca9b058d 0x8e43cf82c91002 0x1c842d185a88f3f)) (q (w 0x200614c827e8b47 0x15c42de483b816a 0x92a2b8c23905d6 0x241a444c0c3163e) (w 0x14e10d80530686 0x12ac17e833508e1 0x86e12782570996 0x54e18681531635))))) (q (q (q (q (w 0x1a1436481510ab9 0x261c58d44719572 0x1b6456087ad0d26 0x29322aec36d0f76) (w 0xf2c29b468589be 0x13d21e0c3cf0782 0x232403f88f10f42 0x2a342c484e100a6)) (q (w 0x60445b8137149a 0x1a1410d819d03c6 0x11c400d89cd015e 0x45c265849501b6) (w 0x34412b824f058a 0x95c4048285103a 0x14c12b8a0a80a7 0x14c110801680a7))) (q (q (w 0x5ec429405384ae 0x29320f1c5fd1166 0xd6c1b143cb84ae 0x2074070886886c7) (w 0x12821e7c05304ae 0x8e419e8765014a 0xf0400b8a8d086e 0xc14423863904aa)) (q (w 0x12a41eb846106f6 0x137c27084cb0436 0x34407083cb09c6 0x240c12b824f01b6) (w 0xa1402988c5079e 0x8e43604255903a 0x138c00b82550da6 0x95640e80db0796)))) (q (q (q (w 0x29c21e0c2571519 0x163445b8a1f1276 0x9541e084f50c5e 0xf5c31c846106f6) (w 0xf3c4818305108e 0x132c10d84950952 0x95c1e584df09c2 0x231407080d1049e)) (q (w 0x207406d828500a6 0x14c26b83ca80a7 0x199416e8a5480a7 0x86e3b787d70d5a) (w 0xba2029c12500a5 0x13bc127c77314fa 0x16243ff88c90b7a 0x1e6c427876484ab))) (q (q (w 0x1de2142c7950d46 0x1ed21e0c7e50472 0x29321e5c7a1133a 0x15043eb43cf89c2) (w 0x28c2265c75707af 0x4dc36944ef9422 0x1a162e3858d0b06 0x14ea3d0c38906e5)) (q (w 0xf8240ec2af084e 0x214e1fc88478172 0x1ed43f786ef0d91 0x14e029828c8fdf) (w 0x22663c9853f0f35 0xfaa459c4db09ae 0xc5e18b83bd01b2 0xae01580291241))))))) (q (q (q (q (q (q (w 0x1b12011c0231589 0xffc43b48b7922a 0x23a658289c491bf 0x227c2368493111d) (w 0x95c003809b051e 0x1e2c07d86ba922b 0x1fc05880bd0d02 0x1b14457814b026e)) (q (w 0xec2cf81210006 0x1ffc40b85a91446 0x85c10885bd0d46 0x277417281ff05be) (w 0x9a411c82c9137a 0x1bb43ca8765138a 0x12b427084bd0ef6 0x2b4432080050026))) (q (q (w 0x5c2d5826d003a 0x22cc15c846d0926 0xa240ed82910356 0x1492001c257051e) (w 0x19bc326801d87f2 0x2f633086590c96 0x286c05e805714c9 0x2ab43bc40bd91e2)) (q (w 0x22a455187730ee2 0xe441c788f1017a 0x18e4275837906f6 0xfa421a81210986) (w 0x864467852f055e 0x6ac16482c305be 0xac00b893d0dd6 0x120c00481c70046)))) (q (q (q (w 0xa240ed850d04ea 0x1b4207dc257051e 0x2b4c31786d3098e 0x55c47880bd1546) (w 0xdec1c8838f055e 0x10d40908379119e 0x120c49e86eb022e 0x8c01582570a1a)) (q (w 0x13ac1dc89c503d6 0x71c00480fb123e 0x24f414781db0356 0xa2428682750906) (w 0x292c07dc01704ae 0xc14789151166 0x13a4544400384ae 0x95c14780030386))) (q (q (w 0x2a2414889c88007 0x4dc3ff85bd1662 0x1d9435186c50296 0x4b43b8415785be) (w 0x4dc46185890ee6 0x19cc00e86c6825b 0x4b436086950d92 0x230c36c401d8c72)) (q (w 0x23c405e801d0ef2 0xde41bd8391071e 0xac01180e1086a 0x24f412b86eb015e) (w 0x66200ec63904da 0xa44157801d024a 0x5c1368985136e 0x55c27484e109ca))))) (q (q (q (q (w 0x6940ce80af122a 0x2f6090825705be 0x9ac27689950395 0xb82096c19f04ee) (w 0x4b445980bd0216 0x55e12b800301b6 0x4402a8391010d 0x3dc07c814b10aa)) (q (w 0x29dc304823914aa 0x13a408b8017048e 0x173c0c981310dd6 0x95c37485f90dee) (w 0x49448a80e5015e 0x55c45980030592 0x2f408982e0810f 0xc12b812d1166))) (q (q (w 0x54458b801681cb 0x173c098867509d2 0x35407286e90bf2 0x2bc48a88b3010e) (w 0x21e0ab82c90006 0x221c43b890d1659 0xb943cc85bd07fe 0x1e2c11c82ad02a2)) (q (w 0x1d944f186c50d02 0x1eaa072c2910f2a 0x1a1443b85f507be 0x19f44a6876681ef) (w 0xe3c4aa80f70d82 0x2431c8379055a 0x144c2418117086a 0x24f428686eb075a)))) (q (q (q (w 0x39427084e504da 0x8c0158257002e 0x1e62072c9c90522 0x144c156815111be) (w 0x278c36286810f16 0x87c27484ed10e6 0x384148827101ca 0x55c04389c901a2)) (q (w 0x22cc12b82c9017a 0x8aa043c003015e 0x9d44f080bd855a 0x7c427484ed0f1e) (w 0x23a44e489c504ae 0x39600180870086 0x6741568a1710d9 0x27140218257033e))) (q (q (w 0xadc50b89be81ef 0x13844f140f9920a 0x45c00e412d848a 0xa4406d80d109ca) (w 0x2034597401d9392 0x1a043c5823902a2 0x743ca87650d8a 0xaa409681a5123e)) (q (w 0x39400b80f701f2 0x34407080db0522 0x10c4e288e91392 0x95c4598003010e) (w 0xabc394865e803b 0x3961c2863e810f 0x88a07bc0690f3d 0x9ec2c1412d8962)))))) (q (q (q (q (q (w 0x88e034883482af 0xab4029c053050d 0x45c357422b837e 0xaa415380f8848f) (w 0x29344e28043033e 0x7d60fa828884d7 0x29344e2824504d6 0xefc51342458346)) (q (w 0x9c44a98a151392 0x916526824504ee 0x4e405780690005 0xb9c2de87ff026e) (w 0xa443b88a4d0296 0x1abc30e86d11392 0x45c09281230242 0x9ae52680170592))) (q (q (w 0xa2404d81250c39 0x277a13aca4d1392 0x70c0f0822d0422 0x494091861d0046) (w 0x91452682c304ea 0x5442b641e184d6 0x2b7c3d28aed0da2 0x248441e87dd0d16)) (q (w 0x6f415682ab0ee2 0x9140f881f513be 0x29340f089c50086 0x45c49f86ae837b) (w 0x5443ff87df0b7a 0x1a2c1488771165e 0x1b4407080d10f4a 0x27140218adf11d2)))) (q (q (q (w 0x136c3c941f5949a 0x16a411487d900d2 0x1e4c26d87d88423 0x21342de80690b06) (w 0x91a108c211102e 0x1dc414882110296 0x7d449081ab03d6 0x7840de8017138a)) (q (w 0x48436841bd949a 0x23a414441bd837a 0x78402181bd1392 0x10c47441bd949a) (w 0x13c4514893c8087 0xb0c02141e1949a 0xa2409281e083eb 0x78652689c90982))) (q (q (w 0x1824374814b11a1 0x48443581250b9e 0x1de2108c2c90572 0x24ec3ff85bd05ce) (w 0x1ad43d68693028e 0xa440de853f14ca 0x36c08b82c903c2 0x26c10880e101a2)) (q (w 0x7841488a4d138a 0x2f43864147815e 0x60205ec00503fa 0x19bc03f80830746) (w 0x7c400b8a0f150e 0xbac11780bd041e 0x293401182910ef2 0x1fe3498ae914ca))))) (q (q (q (q (w 0x1fc0cf82a901f1 0x2ba449d87ff0b7a 0x29943d68693022e 0x78405781bd0a7e) (w 0x3845268005028e 0x7d406d801b01a2 0x157200dca4d028e 0xabc00180fb085a)) (q (w 0x176c38884330a5e 0x5c136893d0a1a 0x1de40e181c70296 0x48435a818d14ca) (w 0x14fc08b81250246 0x6c49081e1037a 0x2c0c5804003949a 0x6e2918a1d07ee))) (q (q (w 0x1fe32b85470ccd 0x1aba001c003158d 0x196205ec69d0a8e 0x2c6434f86c10292) (w 0x3ee09086d881f3 0x45c35a41478296 0x51e5638779028e 0x18720c6c117158d)) (q (w 0x199c08d8643023e 0x56c0af8a650d16 0x1dc40c686af0296 0x1eea0a3c1470a7e) (w 0x14fc0c6c77902b2 0x34402041bd93de 0x71e00383ba8083 0x2ea0f0c3490689)))) (q (q (q (w 0xccc59540bb88ee 0x7d60ac871883e3 0x1bca0fec52305c5 0x36434b421185fe) (w 0x21e0688086845b 0x210a122c4151385 0x9b2123c057046e 0xee438883eb0636)) (q (w 0x23cc09b805d015e 0x9ae0a38003149a 0x1eca13ac41b1385 0x9ee1f6842703d2) (w 0x128c54b82390809 0xb0e2748016856f 0x1e4c26d8a970472 0x14441d683e3061a))) (q (q (w 0x9ec15b826d0fa2 0x1f7413a805d0186 0xba417382910536 0x1ffc44085bd0bf6) (w 0x200c345826b0b0e 0x1f7c357873f05ba 0x51c0018a4d0ee2 0x4940918a8b022e)) (q (w 0x13a4395427b958e 0xf8c4c384db0782 0x29341368511075a 0x2a2c13585871102) (w 0x30c56381250246 0xc13d853f0e8e 0x56f 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15704973490),(4,1026919682631073927),(6,1080966727188471920),(7,9150666050926625734753),(8,657604719695413264),(11,1425454),(13,8634085150472828559449),(14,133603213631566),(17,1094477526070321287),(19,68915671629080378624761991),(21,1094484123408851079),(26,55616823422433217888854151),(28,941344690761965702),(30,13097638680886774136866),(32,824242854582894622),(33,8965964399369407094918),(35,85837127663781805736206347),(36,3735528645998027023593271840337698645522653198),(41,1121499123901980838),(46,14362787926),(49,123708548259985),(53,19647258394225192691089440),(55,6494042137350181625991),(60,9187577560622870315190),(63,128655343878160),(66,194065950040078),(67,616563055863014316976903454855),(75,68010047157498637729317000),(76,1508763056686546982),(78,102266997989527),(82,927828388952268815),(84,15033909344),(93,277330306866150144393750085666),(94,128655343976476),(96,117570471175457090184601610),(99,788217356233130129),(103,968361341327909006),(107,1035928531287400595),(113,65289927304997658451706002),(114,34155733486838172413583382),(115,963870386419859607),(116,4464548965583463874585),(123,463043376061025054576750100511),(124,86871888756769),(125,12550373406),(150,11142324371707046256678),(152,927821796849270862),(154,16926990841650492131688462),(163,1916961),(166,1288082821822521366),(169,255044967790932804961032200217),(171,279794095989347741577211330592),(176,85771571437601),(179,123155504037921),(193,123155906691105),(198,123153624080415),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194621209395299),(220,36574286124867380446691360),(221,10847144907794660253702),(222,128657893105695),(227,1035946125621125267),(228,1035927981531660455),(229,1035923583082487942),(232,1085492869622636697),(233,7302553858654636807934968194465862),(235,1974318),(236,297137347494716231541116469282),(238,1916992),(239,1080992019110232231),(240,128657626120331),(241,9187505493130878361745),(243,136905573990569),(244,12987070831177165439005),(246,238046415151126),(247,10994736881380184383498),(248,517519691585273118271856623762),(250,34155733486838174628306975),(253,837765199746654346),(254,1035928528602734689),(264,118210990121095),(265,515044717463179285298995609736),(269,69518990660566599514447894),(270,8707655931444491026493),(272,1982639),(273,1950102072515100703),(277,1121499123834757255),(278,8486470661088258408595),(289,8892357563211104788625),(290,1094498418938814599),(291,2398346971400554930193),(293,10551929453568162258958),(294,11289920815357093109778),(295,11806997156854105505824),(296,1121529911972389045),(297,1121529913046163637),(298,86749282697125946347356192),(302,102266662387880),(303,532370438769445160685529145479),(305,4316911943906366947368),(307,134156727894231),(308,102816753819818),(309,10552591550340263239711),(310,15705358563),(311,75264561576132708304052391),(314,1121529912307687559),(317,128654806695967),(322,96722920934153004941434912),(325,131953945788528),(346,136904567079064),(347,8634112152272739115039),(349,19647221536770239666315286),(350,34155069282443334821085215),(353,1695790),(359,29319845686888028321480733),(361,702630265642000443),(379,1271282688770091462077457424766480533688680471),(380,1121529913046376658),(385,26296202859679909463449614),(388,3579060206902842753046),(389,73450729886136926427529384),(391,747772610141775554539866685487),(392,1094493471136932041),(393,73450766964290252902662348),(395,8966158069548157690003),(406,133606300901577),(415,1486246156249423882),(422,1053963273178300620),(423,34155991763778153507848224),(426,13245271208861257801798),(428,1504253408134668358),(430,13208413754460270772294),(433,1090000316467355818),(443,788217906391621767),(447,67707852753721205614714937),(453,1026944424595751072),(455,1026944424327389391),(456,1026937277300465809),(457,34155991687194967395319822),(458,584376615431939793531317059724),(459,108207346902780901425987648),(460,8892357587952868196564),(461,1026944424327389329),(462,1085495067303846033),(463,12987052816778589241376),(466,98967590600768),(467,129207851778258),(468,1080987069898670224),(469,12987016787981905813536),(471,3210102802479893913614),(472,103375628089502813068115986),(474,1121529913046130869),(480,131949717233711),(483,942144),(484,931043344219167655751412285492),(485,1080987069696835665),(486,133605831188693),(487,1982671),(488,1026944424931434711),(490,123709018054801),(491,15435874363),(492,1117026313418997970),(512,123314123386405014953541657),(513,12987052816778052313120),(514,1892398),(518,1121521666105204940),(519,1026940026482163865),(530,102266796138550),(535,118761685704851),(541,123315045737123898500644930),(542,123314123386407213708361757),(544,299601136580997818180438376462),(549,125359158263965),(551,1026944420635943057),(552,9187505493131415257245),(566,1859759),(568,123155906756641),(569,16242229475),(572,2535581007851665260734022372622370),(573,14942159955973048975366),(581,1042418959786412277015595376678),(584,75264635376620353927921863),(588,36574286156395326617550880),(590,13023694082454073901085),(591,13282196222757367775272),(592,2951834876848168493070),(593,1121528813870317752),(595,255042247670909137507758366745),(597,1080992019110232232),(599,599197437569307562045134463007),(601,1080966724705108080),(602,11437765008663691845682),(603,9187568545176607203530),(608,1094477526137757862),(613,15436562534),(614,8855405529915917942896),(615,824246703410585742),(617,1026919683100868776),(618,131957301805228),(631,9187491977384999256209),(635,34155991687204313848086545),(636,12215115830),(650,129207381934285),(651,4612122915974116999197),(652,8412728728487953268889),(655,123155906789409),(656,136355885252788),(658,4612122915974116933661),(659,133605830877331),(662,1116992773347090489),(665,279803768724178321057532600345),(668,11806479192864883736605),(673,1116994966062047287),(676,1837536825339363386),(677,118209782210694),(682,888878731603387024313852297264),(684,14351864145614343323654),(685,123155973718112),(687,14315123789751604543522),(688,2312442300355490579888528234397714),(689,15089733908562725388294),(690,14499591230488700059682),(691,15089887040847405711394),(692,1080977165501472815),(693,3023169),(695,3547439),(696,34155069282441685553643551),(697,3318025),(698,3350793),(699,102266796220470),(700,3481873),(701,3547409),(702,3449113),(703,3547417),(704,3416349),(705,11806425149669892284448),(709,9187573042176412975271),(710,3547423),(711,14647165183078376472610),(712,14794739135668052885538),(713,107295856132375647535620130),(714,15704965174),(715,100949106403997718168330257),(716,14362001441),(718,3252585),(720,3350827),(721,279794095952418220234122723353),(723,3481903),(727,3318099),(728,3383607),(729,1585388571379499040),(732,3547447),(733,80273610948675),(739,3547457),(740,3318105),(741,103916399591593),(742,14942313105852063088706),(743,711649014735487006),(744,14508844018487257410486286),(745,279807093454649707523289243680),(746,3187019),(751,4169319983513975644177),(752,3514703),(754,3187027),(756,113262180851790),(757,465561775529117575319551556915063255744546),(758,6457076578413041164321),(759,64987511270063823201181838),(761,3514711),(763,1089951383434608754),(764,1080944184179867760),(766,1026944424931295389),(767,74960116241692341310070841),(768,133605831155925),(769,13577366650333038239821),(770,8929264565456209174663),(772,702641815480746012),(773,1116972981198831736),(776,436896997308620825),(777,3449191),(778,1288046537804554262),(784,11142297321521979711530),(785,31435871780660690543067206),(787,1612413468148555846),(788,34155991682700714220716049),(789,122408203798455938494070850),(790,14765605011),(793,222109000089699),(795,1896081971361808440),(796,86871888822305),(798,55497419007051623021921723318199173186),(799,3579082725447983947798),(801,87421443252359),(802,3416445),(803,7564079388915934544008),(804,100616656593031),(808,26599578080260235488075790),(809,299615645461891771489036132384),(817,810742502202146832),(827,73450582312183234219262006),(844,931005871798895159290219675704),(850,837722860897443871),(860,34156139261156903793066016),(877,19647073926779507122053142),(878,98416425255046),(879,1008919576832491553),(880,819735405792378934),(882,837749804301860922),(884,80273610948672),(887,14508844000472858901004302),(888,1925166),(890,1008886590141939808),(893,2914918868503589281806),(894,3579060207452397232153),(896,123617277192009961460531234),(898,8966135548799832473746),(900,1022417731398590602),(902,98967590600828),(904,133605831139506),(907,133605831139509),(909,8966135551548611543186),(910,11806208973588706598929),(911,1035945575864393792),(912,96718234826095207838384153),(913,1117026308049682566),(914,128107534688406),(916,1121521666105114777),(922,36572404367797585294180384),(935,8265105217604838694970),(974,2398324455051618361358),(975,463043376060961994285355622414),(976,12322933991431280402446),(980,9150675054829426393177),(1005,34155733468823776454246414),(1014,133605160050886),(1015,326708294157513406181957256344753058005006),(1016,95667176218673),(1017,12322934001327489499206),(1018,196819561537571),(1019,125359158403281),(1020,1035941176475836487),(1021,3383655),(1022,2941249),(1023,3383583),(1024,11437274089914821189654),(1025,292766964819157017),(1026,85768417288256),(1027,4464580488031405129753),(1028,1982705),(1029,2941215),(1031,3449209),(1032,1445722007819452472),(1033,927843788423290895),(1034,34154552733070276633559054),(1035,3383599),(1036,828762947891486858),(1037,299615645461932312132019552281),(1038,1121523865665069209),(1039,1117026313419038930),(1040,279803768724178316658479456278),(1041,1026944424662982860),(1042,8855148803293056737310),(1043,1008893188419584033),(1044,3481959),(1045,8486511180284925698087),(1046,133605428486346),(1047,1026940026280878283),(1048,3023183),(1049,1094475876802961555),(1050,238046415151118),(1051,14206428078128464511811598),(1052,1080949679992578107),(1053,11437274089914821238809),(1055,1094477525801844870),(1056,1013406134097330321),(1058,309519164374091654748703113254),(1059,12617969311017995788313),(1060,3023207),(1061,16107651184),(1063,96718677764131256539545629),(1064,10551974489564368805902),(1065,12618009843414642122777),(1066,19647258394216945615552526),(1067,1013424278857834649),(1068,529886094992476300647285915664),(1069,3514721),(1070,11843318655411645177888),(1071,11843372698606636367901),(1072,3481935),(1073,1085491218744606873),(1074,255041945181199821217651351566),(1075,3449143),(1076,133056008208589),(1078,1117026313418735794),(1079,80273610948732),(1080,1026944424931369167),(1082,129207717478605),(1084,11843201539279130247199),(1085,13825065019),(1086,118211594018951),(1087,195611453197918226425913270294),(1088,3449175),(1089,2810143),(1090,3247018808625517027350),(1091,3383639),(1092,26297162157928485549760526),(1093,1040450275608510671),(1094,10588822942266880737311),(1095,73450729886136376067539078),(1096,1292563332980850710),(1097,1013397337601654926),(1098,26599578134329822517215302),(1099,524347),(1100,15705161806),(1101,2892119),(1102,12483428368),(1103,16309305491),(1104,963869287847886934),(1105,14315123807345938333762),(1106,118761685434515),(1107,13556752467),(1108,19647258394225192422604814),(1109,3383631),(1110,29319698112943136233275424),(1111,927828394320977935),(1112,73450730012249808406995078),(1114,1544778657955364878),(1115,7600770210677578539041),(1116,85766269542459),(1117,8486340029205837258813),(1118,12322888959833724805134),(1119,1053928081825734717),(1120,13208413754460270542886),(1121,19647110820264355939139598),(1122,16711983288),(1123,8855121755855695503393),(1124,3481969),(1125,118211594469399),(1126,11806208971939372072977),(1128,2398346976348357255190),(1129,16624574905800796888285198),(1130,1117021357562339383),(1131,68177841561655),(1132,1116976274834137143),(1133,13872496542762075086873),(1134,13208332681418425950255),(1136,1508768004556062768),(1137,711635265403674654),(1138,279794095952431733781381193750),(1139,215421214094086426220741001247),(1141,36572035410388216220688398),(1142,102265185861767),(1143,1693488158186602552),(1144,131951059410991),(1145,1288077325875019807),(1146,136351656902713),(1147,8486470663288824971398),(1148,1013428127551529110),(1149,13577312602188029493265),(1150,118211594215559),(1151,8412710711340798935190),(1152,968389382498336903),(1153,1121521666642092236),(1155,1090000867967975594),(1156,1974499),(1157,125359426871496),(1159,702645114417717281),(1160,8486326530506415587462),(1161,2398324453952576544793),(1162,133603213631635),(1163,10588723865274101784601),(1164,1026944424863801489),(1165,9150409306712719835270),(1166,1121529363693240532),(1167,8966176069101918019757),(1168,1094477526070509718),(1169,136905573728361),(1170,8412728728488221696160),(1171,1013431425616298014),(1172,1523887),(1173,279807093454708262015361998880),(1174,133605160050838),(1175,12617969311018801094687),(1176,12986944727638752886809),(1177,118211594494102),(1178,19647110851799450076315670),(1179,111225640025577860217970735),(1180,12483543070),(1181,1288077324331507737),(1182,1094498968359362743),(1183,11806479192865420607517),(1184,1121529912979284173),(1185,1544788004408262688),(1186,29319698144468883111936022),(1187,1089996469250498713),(1188,279803768576604364068803043350),(1189,3579064711049474465806),(1191,9150422813659485626426),(1192,255039526444008785631066185753),(1193,1099011914909311159),(1194,1117015867252736089),(1195,1292563883072307222),(1196,2066283061724913590294),(1197,1589818499365330969),(1198,3579064711049474465814),(1199,13577312604388730871887),(1200,3247018808627060539423),(1202,101167351980179),(1203,8892357587952867737753),(1204,1094503367748239538),(1205,108202698242195238399959087),(1206,1116946039875231808),(1207,1117005969499996217),(1208,968361891486376071),(1209,194065950040086),(1210,1288059732078338073),(1211,118761685926023),(1212,8855364996965891448886),(1213,7600878300365559554063),(1214,8486475169637500305608),(1216,12987016787981637378080),(1217,1121520017039089872),(1218,8486331036855090659496),(1219,1035941172315086919),(1220,130307229155533),(1221,963870386419859479),(1222,1117019159747502185),(1223,87971601694743),(1224,91280651564806763794784270),(1225,1589819052812550214),(1226,1099011915244781735),(1227,11806461196059701379097),(1228,6789226074074862731402),(1229,103375628089503363965288518),(1232,9150639029324163661929),(1233,927809696113614863),(1234,299610809352780439751368302624),(1235,792356585258758941641747464221),(1237,11806479221453327106080),(1238,1040450275608019079),(1239,972895730502393991),(1240,12618036865563303231567),(1241,1013430876934234265),(1242,1121523865061089449),(1243,9150679559526753444023),(1244,8412728729038313152669),(1246,124806650757288),(1248,8929151952371149840465),(1249,133605160050823),(1250,1094478076094898346),(1251,109413756493959),(1252,1094477526137757831),(1253,102815746203699),(1255,136903225057464),(1256,75263934283211826116313222),(1257,8855148803289835233310),(1258,13208413754460270772262),(1259,8486430102296889712670),(1260,127004197232670),(1261,1121521114201645228),(1266,8486430115490425069607),(1267,8929151952371149299727),(1268,963870386016215063),(1269,7896044219949998620695),(1270,69518842685763405895426071),(1272,972895731106586825),(1273,1035926881885814886),(1274,255032272593907155633241767950),(1275,9150620988537844391975),(1276,133605092892873),(1277,12322780866295170981919),(1278,11437373169657520111647),(1279,3209981194295308451871),(1280,15705309280),(1281,11806425149670160719904),(1282,11806208974138932191257),(1283,8265069139324829949967),(1284,23878056036510077672480790),(1286,133055940870240),(1287,2398328957001978265617),(1288,16711983320),(1289,8486213926217247629345),(1290,1099011913835569335),(1292,1288055334098952209),(1294,14362820694),(1298,97020909219052508233990176),(1301,1288072927291637791),(1302,1121530462734844057),(1303,13577312602188029632529),(1305,1523776),(1306,16644915320),(1307,299615645461932311582263738393),(1308,10588894999310626013198),(1310,534854175943384603354314457224),(1311,1072111387911702669827462397966),(1312,11806461178467179749408),(1313,37783396393906147640672288),(1314,4665464295148024026030813487562774),(1315,2398328957551801262094),(1316,3210102802479893889038),(1318,1982698),(1319,14508844000472858901004305),(1320,188030850195478),(1321,3209985700644520198175),(1323,13825949774),(1324,927827290380312637),(1325,108202661326189092844003375),(1326,12987052816778924843040),(1327,118761685377159),(1328,128652525150224),(1329,10604142622),(1330,15704768542),(1331,1982603),(1332,10201489432),(1333,702640711069343775),(1334,10551893420373096783894),(1335,86441406191725022686732313),(1336,16241590296),(1337,98967590600819),(1338,1445717610041507888),(1339,828762946549137542),(1340,927820692370874383),(1343,16644522104),(1344,16241279009),(1345,133051443986462),(1346,240186664156269352916145717279),(1347,96722920708922994317451296),(1349,128652659474566),(1351,1982650),(1352,648586521364127759),(1353,1008919575892967457),(1355,16108044400),(1356,1026919682966642856),(1358,128656686399566),(1359,136355146842232),(1360,15704997952),(1362,15704998013),(1363,12483125306),(1364,1523819),(1365,128655344189494),(1367,7600896314764337471503),(1368,1982523),(1369,111225640025575109828288529),(1370,85770228736031),(1374,8855473044873370263623),(1375,9150512885652569923662),(1377,131957100331120),(1379,1917114),(1380,128658297012326),(1381,69521167673662056447795350),(1382,8929151952371149709393),(1383,1040450275608486038),(1385,1771099123350495289358),(1386,14362239062),(1387,7896044216647773003834),(1388,8523224525001234464906),(1389,824246703410520199),(1390,9150512881256066572303),(1392,8560262142083443261511),(1393,2066283055127843823638),(1394,15704653840),(1395,128655343943704),(1396,711654511353274393),(1397,100949475365900790123339790),(1399,55500299371676765250809424672625123375),(1400,16107069552),(1401,16643981427),(1402,1094498418939207840),(1403,601709891971126391395910795464),(1404,126456320385126),(1405,131953878524016),(1406,9150666047630171045977),(1407,136351925076083),(1408,9150593984536695742522),(1411,100949475365906288218857486),(1412,299615645461891771488432029721),(1413,837753100084658209),(1414,65289927079803932852248712),(1415,8855364983771751915550),(1416,86441110935733452277014553),(1417,8855473083357954695207),(1418,1013428676904345745),(1422,1013398437515722768),(1423,1292580927314640918),(1425,1089958531266912370),(1426,62871485216815312027091079),(1427,15436898511),(1428,8412728728488221335697),(1435,123709554950301),(1437,34154552728566677006180377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563793,get4 s2563793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c00b84d90781 0xade13d853f056e 0x2b4c03484e50f35 0x95629f82550962) (w 0xbd419283271335 0x139c39542df893e 0x121425182df04aa 0x161c4408a4d09fa)) (q (w 0x16442f382910a46 0xb6416a85650c36 0x2b1c08b86b505d2 0xbac14b870b0f9a) (w 0x14fc3bc87ff0b7a 0x13a4187801684ab 0x14441d683e3130e 0x2204526826d0fae))) (q (q (w 0x9ac2c485a70b0e 0x2b1c09281231516 0xb7e00187470186 0x116c4ae83230879) (w 0xfb421388850f76 0xa5c2b382df04aa 0xbac16482d905aa 0x17406182b705d2)) (q (w 0x1e243bc814704ea 0x1f3438581170d6a 0x9ac3ff85fb0b7a 0xc13d853f0e8e) (w 0x2b1c09281231516 0x2340794255949a 0x16b44e1824d07da 0x73c15b859100ba)))) (q (q (q (w 0x9f4175820905aa 0xa64502883b016a 0x293427e82550d26 0x1ad43bc82b9028e) (w 0x15f43e6870b022e 0x1ffc2de858710ce 0x9ec29f874704d6 0x4940918a8b0006)) (q (w 0xfb4477408d958e 0x9561dc89c30a1e 0x121c05d82390375 0x25449783e307f6) (w 0x18c42cd824d0792 0x73c2c885650b5a 0x17406189fd14a6 0xb9c10482d504aa))) (q (q (w 0x2343f5829b05d6 0x203c43388810b7a 0x1f3413585870ffe 0x1de435a87470e16) (w 0x13f4001827b0a7e 0x45c15c8147149a 0x4940918a8b0026 0x98c2944003958e)) (q (w 0xcf43f9408d87be 0xc0908a64812b 0x151c3a54003958e 0x6e20a3c7830177) (w 0x4bc05641bb87ee 0x73e47186bc825f 0x1b4c36789d71181 0x1b62104c6c70dae))))) (q (q (q (q (w 0x16c334424d9522 0x98e26f8ac684ab 0x26618680991179 0x1d42135c3f91159) (w 0x146c248427b9616 0x19ec152875e856f 0xef412d851085ab 0xb6619d839484b7)) (q (w 0x1b5a16fc08b0e09 0x150c39641cf839e 0x1dcc14d87e285c7 0xa9440d42e58e82) (w 0x19f451b877285eb 0x1da43b2876f0eee 0xc8e50386c8861f 0x1a043cc8abf1611))) (q (q (w 0x1e52192c7910f2a 0x1d82193c6d300d2 0xcee45c869d05ba 0x29320b7c16f15b5) (w 0x2af43ca4345876e 0x1cf406186ce8693 0xeee0b18748872b 0x1bc21dfc5770e8d)) (q (w 0x2b1a1e4cac700b6 0x1fe431143df89ae 0x231c22c442d8996 0x57c330443d88b6) (w 0x5860b086a70ed2 0x5dc349854115ad 0x1174498845b0796 0x19ea23bca1d028a)))) (q (q (q (w 0x1d92243c6930a82 0x24c40b483f9087a 0x124e19a85368923 0x2dc251c10d1271) (w 0x12c62fd888707c2 0x11541fc84530922 0xbf417d83df0872 0x287456384e10ff2)) (q (w 0x121c54784a5065a 0xec41d682de8923 0xb7e54784fd07c6 0x173416f83550c4d) (w 0x23cc49c42df8b5e 0x18f41c48657162a 0x185c1aa858d0bc2 0x18340d484890c32))) (q (q (w 0x1d4c3ad874d05be 0xc845548a8f09fa 0x2c7449c44c7877e 0x178431e86150712) (w 0x186430b83550b1a 0xb7c30681a90912 0x1f343f2879b0d6a 0xf841f984c70a82)) (q (w 0x2aa454784fd14a2 0xefc05c81450642 0x6cc37842df943a 0x17c4414848d06ab) (w 0x2b1c1ef83bf05be 0x47c40c42df8892 0x123449c81ab098f 0x17c42c68829026e)))))) (q (q (q (q (q (w 0x1fe426584950bea 0x12941968a1d09c2 0x1a7a275ca8f158e 0x3c415082650256) (w 0x161c01885810afa 0x5fc09b80770b0a 0xec404784c71272 0x183c2b385730b5e)) (q (w 0x6ac0d781b50c1a 0x122424684750352 0x2aa454784fd0fea 0xf8c0a284870642) (w 0x93c47d889c80ef 0x24e40ba88f1011f 0x16343128285026e 0x1dc30c87fb0b8e))) (q (q (w 0x1fe4265849509d6 0x12941968a1d09c2 0x12a428e825d03fe 0xcc419a8469028a) (w 0x2a3c56384e3002e 0x1894047828480ef 0x123430c87fb0b8e 0x5d4478828d0356)) (q (w 0x1dc05780b71272 0x51416f84e3002e 0x1244054844908d2 0x12541ef8439090e) (w 0x13843fc84cb066a 0xcb450e8ac70662 0x1de5478493094a 0x22bc49c88350c31)))) (q (q (q (w 0xf841e18408811f 0x40c05784eb07c6 0x149c30680ad0b92 0x23c244846b0352) (w 0x11a40318173028a 0x13f429184550892 0x125419082fd1552 0x1fe42658339066a)) (q (w 0xcb450e833109c2 0x1dc076851d094a 0x2b1c24984e3002e 0x21422e408f951e) (w 0x130a042c3cb0306 0x85454c81990696 0x134082808901a2 0x11ac293808502ee))) (q (q (w 0x1b7a026c2ff0912 0x4ec1f08457117a 0x216c23b8105015e 0x185c2c685e10be6) (w 0x24e4409804d0c32 0x2a412e8a1d158e 0x5c0478453021a 0xbec1ef843909c6)) (q (w 0xce419a849505fa 0x13843fc84cb0952 0xcb450e8ac70662 0x124c547851d094a) (w 0x434229404d80ee 0x21617e82fb10ae 0x123430c858d0279 0x24e406181b31026))))) (q (q (q (q (w 0x1f342a087528113 0x21404486f0811f 0x1fe403b804d077e 0xcb426584e1143a) (w 0x2a3c24a84a50662 0x1224265404d958e 0x1de563846b08de 0x121c13d8169112d)) (q (w 0x1dcc1c28764810b 0x287420b87ec81e3 0x2a3c18384df0ff2 0x5642514103958e) (w 0x4f61c2884a8277 0x10f424384b11439 0x14ec1f68429082e 0xf7c21c80a908a6))) (q (q (w 0x13408182fd05f6 0x240c29d417794ae 0x5fc270817682ff 0x2b1c17d82ff009a) (w 0x5de2708ac6809b 0xb3a0dac99308b1 0x138c00b87790782 0x1ad44258385158e)) (q (w 0x15043e7844b0a82 0x2a41ef804d0872 0x1d2210ac17714ae 0x2b1c2718017109e) (w 0x181c2e3869d0ec2 0x1d22132c84b0756 0xcec3a4427b927e 0x295c13280a8850b)))) (q (q (q (w 0x1d54225869d0776 0x10e40548177042a 0x1e6a10ac04d07be 0x216c1d5826589c2) (w 0x58c19d82e70b8a 0x212c56384390ef2 0x2a422586b507be 0x1f3c48582150522)) (q (w 0x4ec3bc42cf8a82 0x4e449c413b8152 0x2c4157848685bf 0x194060847b077e) (w 0x128c09c863f00be 0xb3411e81950abe 0x23c17382eb0596 0xa442a0870b0f12))) (q (q (w 0x181c2c685c7070a 0x212c09d87790756 0x10e422980a90a82 0x13417e82fb07be) (w 0x19ba02fca57059e 0x1960a2814909de 0xee447f813f15e9 0xf241c48865143a)) (q (w 0x138c33780170476 0x212c5638a8f162a 0xbec2a087cf07be 0xb3c02f842314ae) (w 0x2872058c2630996 0x30618387f90fda 0x1de4243833b1005 0x1942ef866f00c6))))))) (q (q (q (q (q (q (w 0xf7c42580b11272 0x112435a8a5705fa 0x108c13180c10a82 0x19654782cf00be) (w 0x22ac33783c90f41 0x2a1c49c85bd162a 0x121c00b815b057a 0xefc15784e30ef2)) (q (w 0x1ad413180c100ca 0x295c02f84490846 0xf7c4258ac7151e 0xb3c02682910a82) (w 0x9ea02fcac709c2 0xeac032c6070b8e 0x2b1c270876114ae 0x212c21c810d0d3a))) (q (q (w 0xa44054805f07be 0x43434e40b1842a 0x2a402f80b10776 0x295c05780e48163) (w 0x105c1dc831111fe 0xf7c4258439151e 0x2a405889390d4a 0x17c3aa844b089a)) (q (w 0x28744ad89308277 0x24e435284870276 0x17c21c80b10152 0xeac270874c832b) (w 0x28740618973047b 0x24e43528ac70276 0xf7c42580b10152 0xabc1df805f0872)))) (q (q (q (w 0x9ea09dc215032a 0x19411e41958b7a 0x24e4352813b0d3a 0x2a410a82910162) (w 0xf7c4258ac70872 0x1bc2032c05f0ec2 0x2b1c27080b19026 0x40c3d0413b85be)) (q (w 0x1ffc0ca421594ae 0x112434e87610276 0x194485804d0522 0x1d22026c05f0eaa) (w 0x2aa408187a10092 0x8ec34e86e3011e 0x4ee52b8389002e 0x2aa43a480490429))) (q (q (w 0x8ec34e86e3011e 0xe2456384e3002e 0xf2458a865714ae 0x2c5432b84e114ae) (w 0xf7c4258ac7009a 0x242c22389030892 0x13602f875500ca 0x13bc32b815f0e91)) (q (w 0x240c34e804d028a 0x1942248447088a 0x972026c05f0eaa 0x17e0d381a1034a) (w 0x2a43528159112d 0x65627087f880cb 0x117c2fd888707ba 0x12c0934215958e))))) (q (q (q (q (w 0x8541bd836b00a2 0x137c054813300ca 0x10dc1d6862d09a2 0x12e5638343009a) (w 0xdac02784d70795 0x13441a1837b09c2 0x1960ca8ac680a3 0x2112093c03302c1)) (q (w 0x1a7435a86b1057e 0x58c1ce84b50366 0xabc4028161077e 0x49c07e82910a62) (w 0x117c0a28377002e 0x17d444385b90bf6 0x14403283dd036a 0x47c05681990196))) (q (q (w 0xeb40258939021a 0xfb402684370c5a 0x2a420d8a1d0842 0xd0c26f84cb084e) (w 0x12e563805f0e52 0x204c0a2810d0069 0x21842fd88bd08be 0x26c41c285f1110e)) (q (w 0x137c26584e114ae 0xd600b8ac7143a 0x204c4d883851169 0x13842658a570ff2) (w 0xd40cb811f09be 0xacc50e84d71096 0xd0c21b83ad0c5a 0xd600b804d158e)))) (q (q (q (w 0xd2028c9230859 0xfb4025825d1252 0x1ca421380a90836 0x135c255403580be) (w 0x14740cf8535158e 0xac421484df151e 0x1e201acac7006a 0x1bc2025c51d076a)) (q (w 0x20a41df806594b6 0x26c429a85f113b6 0x11bc21684cb092a 0x21d41d6804b08d6) (w 0xfb417d83010856 0x68c2708a570a3a 0x2a3c563803507b6 0x74c2ba861e80f3))) (q (q (w 0x3d418483870062 0xa44042898108be 0x12540d881b70a6a 0x20a42fd8077091e) (w 0x17d42f888870afe 0x23c29180b910a6 0x295c28e848707da 0x138426f87f90996)) (q (w 0x1e448180a9006a 0x2b1c025846b00be 0xeb40284031951e 0xc41df825113b6) (w 0x14741f6804b08d6 0x2b1c0d184e109be 0xcec5014031951e 0x29e4326815b00a3)))))) (q (q (q (q (q (w 0xf244098b29021a 0x1de52b805f009a 0x23c432c813f147d 0xdac0a2804f10b2) (w 0xdcc575837b08ce 0xd0c20e848700ee 0x13442fa85c70ff2 0x218427180171096)) (q (w 0x21d41d689b10be2 0x240c2658a5707da 0x17c01a83db09c2 0x159a027cac7009a) (w 0x9fc24d860f04c2 0x25ac0c581a90502 0xefc05c8a5b0366 0x212c2718017009e))) (q (q (w 0x2aa427e81ff09ae 0x17d42dc8487011e 0x132c4d885f11052 0xfb44818875075a) (w 0x17c01a84e114ae 0x89a027ca8f158e 0x212c2b3823300ee 0x9fc26b860f04c2)) (q (w 0x6cc0c581a90502 0x2aa454784fd14b6 0x2e45638a57011e 0x171c20e84870de2) (w 0x20a42fa85b90ade 0x21d41d689b10be2 0x138452b83ed1206 0x734563805f006a)))) (q (q (q (w 0xeba03bc03104ba 0x29da03cc9391026 0x1e408f8819037e 0xefc15684e3002e) (w 0x1fe4027825d00ee 0x138401884870996 0x21d41d680a3006a 0x137c02f8903158e)) (q (w 0xe9c17c4031958e 0xf6c018842b076e 0x2a3c0268ac7006a 0x135c09e88ac8063) (w 0x2a452b83ed010a 0xd427081030846 0x10dc19e8031158e 0x154109404f809a))) (q (q (w 0xe144c088bd028a 0x47c44e83df1096 0x21842fd8597021a 0xeb44d885f1110e) (w 0xfb40a98939009e 0xcdc17d8a57090e 0x138421180a9065e 0xc426f84cb006a)) (q (w 0xc656386f1158e 0x287441683430819 0x2b1c0268a8f0062 0x64c288403180be) (w 0xd2c1f386dd0136 0xd641683b912ee 0x412027c355158d 0x9aa03bc037025e))))) (q (q (q (q (w 0x2b1a03cc487010a 0xf7c09e40858976 0xdec23080a90147 0xcf4018804d06de) (w 0x3d6563834714ae 0xd1c52b833d00f1 0x1da03cc0a9158e 0x1de04380d1055e)) (q (w 0x287405480a300f1 0x2a3c0268031006a 0x1e6563834714ae 0x24ec01681411271) (w 0x273c0a2809d0506 0x118423283330652 0x3d42f1858d00f2 0x2b1c0188035143a))) (q (q (w 0x40c2438a8f009a 0xc1428e819100ee 0xbe428585110e0a 0x2a3c018805f010a) (w 0x2b1c1a3834b0686 0x11841cd889c80f3 0x184437d80a900b2 0x287402f84870c72)) (q (w 0x44452b833d006a 0x143c28d811b1272 0x227c23780c10142 0x2b1c1a3804d00f2) (w 0x20ca042ca8f0062 0x2a3c03c8085055e 0x184c027848e810b 0x132c23580f50bba)))) (q (q (q (w 0xd1c44f846f0182 0xc403c8085077e 0x13e21a8a8f158e 0x1e634e85410d69) (w 0x1e41ee815d1285 0x24e421b810d075a 0x295a042c3f90dfa 0x2a404280a309c2)) (q (w 0x2b1c0188035143a 0x121c0278a8f009a 0xf7407783e2810b 0x15ec44087f100fa) (w 0x1e842f185dd09c6 0x212c44e8a570792 0xedc1cc839b071e 0x10dc1bd8145075a))) (q (q (w 0x17c042846108ca 0x2b1c0188035143a 0x121c0278a8f009a 0x138426f87f8810b) (w 0x2b1c0188035143a 0x302043ca8f009a 0xc404284df09c2 0x972042ca8f158e)) (q (w 0xf24432409d8336 0x20c44e87f10147 0x83410783bf070a 0x5c0fd80770152) (w 0x138c02584611096 0x7c17d832909ae 0x287402f831d004a 0x2145638031006a)))))))) (q (q (q (q (q (q (q (w 0x13c21b83b70c5a 0x5dc52b8a8f009a 0xb2012c2630996 0x26404480550196) (w 0xb640548495070a 0xd450e805f08c2 0x21c0428ac70062 0x1340278437076e)) (q (w 0x6cc0bb8a57151e 0x2922044c2630996 0x26649c88130186 0x434016814103e1) (w 0x72404480990196 0xbec01b8077077e 0xc401a8a1d00be 0x18b40438085158e))) (q (q (w 0x13c21b83b7075a 0x98c0bb8a8f009a 0x26cc1d4402d802e 0xabc1df80990c86) (w 0xc14255836b0a76 0x7ec0ce820f005a 0x12e4025884b002e 0x287402f84d709c6)) (q (w 0x2145638031006a 0x10dc1db83ad010e 0x5dc547804d009e 0x2b1a012c02504c6) (w 0xc429b402d897a 0x13402784370a0e 0xb40124037951e 0xcc0b880fe804b)))) (q (q (q (w 0xd4c177863c805b 0xfbc1c3845d06de 0x26cc054816107ea 0x434056802d113a) (w 0xf8c05780c31272 0x17842f9885b07ba 0xd450e808f1552 0x18b40438ac70062)) (q (w 0x13c21b83b7075a 0x5dc52b8a8f009a 0x21415783bf0562 0xb430b8064805b) (w 0x287401b82af077e 0x2145638031006a 0x98c265817714ae 0xb6547804d08d6))) (q (q (w 0x2a44b5884912bd 0x14ec1df8989092a 0x674159864909aa 0x2b1c0188035143a) (w 0x295c0428a8f009a 0x131413184cb02ee 0x8ec05140379096 0x26cc321889d0796)) (q (w 0xc1403b83bf0132 0x212c01b825d09a2 0x130c26b80170096 0x17c012802d09c6) (w 0x2b1c0188035143a 0xeb43168087010a 0x1340278437076e 0x132c0bb8a57151e))))) (q (q (q (q (w 0x66404e402584c6 0x13c3168025032e 0xabc1464025809a 0x26452483bf015e) (w 0x138c00b81cb1026 0x2b1c0188035143a 0xeb40438085151e 0x141318177086e)) (q (w 0x134012811f1272 0xa1c1df402d809e 0x79c2c580990a12 0x67415984e3002e) (w 0x5dc012811f005a 0xd450e8437075a 0x2a3c0268ac70062 0x960438085009e))) (q (q (w 0xb64c0889b1361 0x116c22f83810875 0x19cc15286d68063 0x12e4e4888e806f) (w 0xfb41fb89c31439 0x11441d081e2809b 0x18c4858466809f 0x1de493891880cb)) (q (w 0x9641de831712d1 0x125c47088bc810b 0x1aac0a5876c810f 0x8ec43240898d9a) (w 0xbc570408f80b6 0x28bc03e87a1092a 0xe24464857910c2 0x9cc07f402f847e)))) (q (q (q (w 0x924001407d820a 0x2761ff84a68133 0x19ca051c34912c1 0x1d92056c6d707fe) (w 0x83c4e240c1916e 0x289417540cb842e 0x1ee40b5866c81df 0x3f600388b081eb)) (q (w 0x3fe06480d30dd1 0x25b2081c3b910f9 0x18c4854105804a 0x57c34486650223) (w 0x127a093c7bf02b6 0xcfc27a85d70b3a 0x13242c088c9008e 0x170c0248371035a))) (q (q (w 0x16c45486b90b7e 0x199416e884f0a7e 0xe6c3eb87910642 0x49c22288711216) (w 0x1be43df87bd06f6 0x148c11c84390e7a 0x1b3c58a8664808f 0x1f42024c06900b6)) (q (w 0x13843e8412f8a7e 0x1b3a09ec7d70a7e 0xbc33281750272 0x213c2de85c30ffe) (w 0x1ab43eb8469028a 0xbe3df89030092 0x150409d81210d9d 0x27e43ff87a314de)))))) (q (q (q (q (q (w 0x207448e85bd0d12 0xe6c198884f0cca 0x87c0178127008e 0x112435687d7088a) (w 0x240c09e87910092 0xbe3df890b088e 0x1f4c29f84d70fa1 0x582017c7d7005e)) (q (w 0x745264047821a 0x49e02b88348093 0x126270836d0091 0x1e8c3ea839f0f61) (w 0x1a440a886d68277 0x1260248024827b 0xbac173822f0439 0x5061dc8a4c827f))) (q (q (w 0x29340018257158d 0x65611c834e82bb 0x160a0cbc0e11201 0x66615283ff1022) (w 0x18220cdc4e102b9 0xe2a0dac6e90296 0x207c4bb41b780c6 0x181c2e389aa837f)) (q (w 0x73642e85828393 0x74e333823f0ee1 0xf920f1c9f112f9 0x79e2068305056e) (w 0x255a0f8c83111f5 0x7ee05a8975053e 0x259a0a4c1491431 0x17da0ffc8631216)))) (q (q (q (w 0x290c3f4420d823e 0x3a42a687e8841f 0xa94203820f0372 0x3a63ba868f02d2) (w 0x82c107c5670a91 0x66c3cb892b0aa2 0x280c15182a10e86 0x1f1c38185830e42)) (q (w 0x12b43ba81690e4e 0x135c3f0420b949a 0x29342e3820b0427 0x1e5a105c0250572) (w 0x1f841d5821589c2 0x2934105860709ae 0x1f9c3ba868f02d2 0x154c3f4420b81d2))) (q (q (w 0x153c103820e842f 0x6ac10b806b0ba6 0xa4415182a100a6 0x12b40b487c70e06) (w 0x8e401282b9149a 0x66c3cb87270eea 0x8e407787e880d7 0x1ac1c287270eea)) (q (w 0x66c3cb877502d2 0x1aca035ca4d0426 0x48408b86d512ea 0x1f8439085bd0ffe) (w 0x9403587431012 0x1c9c07487e70416 0x1ae3ba868f02d2 0x1f82074c3cf0f2d))))) (q (q (q (q (w 0x48454740ef9012 0x2ac40f742078daa 0x81419f85d90b42 0xdc403d803f06ae) (w 0x205c4558579044a 0x12b446685bd0b86 0xfe3938775046e 0x14ec0bf841310d1)) (q (w 0x1f840d58393092a 0x1f2401284d700a6 0xa943a187e70e4e 0x279c01f82910532) (w 0x1ac3db83cf0f2e 0x19ac0b28727046e 0x84a01fc7750d1e 0xfe01f84e11382))) (q (q (w 0x1c9c26b85710fc1 0x85410387751502 0x1a4137879e80f7 0x135c3cb80530fc2) (w 0x1c9c0cd802509be 0xa943f382911502 0x1a3c03d82990e86 0x2b6c106417f8eea)) (q (w 0x5fc36a817512ca 0x1ec14882990e86 0x1a3c03587b7007e 0x91a01fca4d0eea) (w 0x48436a406b85ba 0x1acc33582dd048e 0x1f24485844900c6 0x1c9c3ba8a81007e)))) (q (q (q (w 0x1aca031ca8f0fd2 0x5cc0bc86d500d6 0x18c48c84650cd6 0xfc4a38a810fd2) (w 0x18e39387750f92 0x18c3db8385095d 0x3a439387750472 0xfdc1f0407b81de)) (q (w 0x16cc21b40e9861a 0x12843ff833d0bf6 0x154c12340ef8272 0x49e093860708ba) (w 0x1ec36a8b23007d 0x1d7408586b2807f 0x1b543ba82d105ba 0x1ec541417f80f6))) (q (q (w 0x11742708acc80f7 0xba42e2885b149a 0x1c9c01f866b046e 0x110c0bf87751502) (w 0x18c3db807b0d66 0xa7c13f403f8fd2 0x1ee1ff884680c7 0x7f20bfc2af0511)) (q (w 0xfa0e1c1c3038a 0x7c43d0403f8442 0x7c62738712838b 0x36607080d90dd1) (w 0x1a4a102c4e10d01 0x814103c68b0a7e 0x104457b8a70840b 0x137c102836d0d0e))))))) (q (q (q (q (q (q (w 0x81429f868a840b 0x135c10342058d26 0x83609084868417 0x14fc50186f10d15) (w 0x18e409b87ff0b7a 0x8144968449015e 0x19cc33e820b0d1a 0x82e5388693041a)) (q (w 0x82c16e84490ce1 0x1a2a105c67d0d26 0x1a4c29f8a71006a 0xfa102c2050416) (w 0x164399420b8e22 0x178c1b940598caa 0x30c02b87ee841b 0x83e39b882b0cc2))) (q (q (w 0x6b44fe81d5044d 0x16242d3858710ce 0x262c05a8204835b 0x1f5c11d89f483ab) (w 0xfa02bc0570fca 0x11ac28282138a22 0xe240474215875a 0x4f609e8776811f)) (q (w 0x1c001883f1499 0x3f401f400b8016 0x22421381b681fb 0x51428f80f90c72) (w 0x18e40db851e842f 0x6de0a2808901f2 0x2240a2839b00c9 0x147c0db841f01f2)))) (q (q (q (w 0x218c03b40658c72 0xc34097898680ef 0x54432540899132 0x55433941b78c9e) (w 0x234a0b2c1b702ca 0x6260c38189030a 0x1d5a0dbc3970ee5 0x1e5210ec75b06ba)) (q (w 0xee401f422184aa 0x8ce287803e844b 0xfa11ec46f007d 0xedc01f423f907e) (w 0x956284803e84a3 0xfa12bc257007d 0x96401f425d8a36 0x98627e847284b3))) (q (q (w 0xfa135c4fd1239 0xf6401f4273927a 0xa0e490803e84f7 0xfa143c941007d) (w 0x1fb401f429f879a 0xac627e86048547 0xfa159c30b007d 0x13f425b42b78c02)) (q (w 0xb3638d803e8597 0xfa167c717007d 0x19dc01f425384a6 0xb664db803e85a3) (w 0xfa16fc86d007d 0x99c01f42e99386 0xbfe4e4803e84cf 0xfa184c953007d))))) (q (q (q (q (w 0x285401f430b8982 0xc5e48f803e8623 0x9ba18ec4fd120d 0x13f4547426f89fa) (w 0xca657b803e8643 0xfa196c4fd14cd 0x13f4506432f932a 0xcce293803e8663)) (q (w 0x1ea219ac723007d 0x227c01f433789fa 0xd3e416803e8673 0xfa189c313007d) (w 0x7401f43538916 0x10e021803e803b 0x29321aac4fd06c5 0x9d401f435789fa))) (q (q (w 0xd8e48a803e84eb 0xfa011c023007d 0xbe401f402b8056 0xd601a803e85f3) (w 0xfa026c04d007d 0x96c01f4085810a 0x12e025803e84b7 0xfa065c0cb007d)) (q (w 0x91401f41e783ce 0xdae496803e848b 0xfa0dfc1bf007d 0x44448c403f8206) (w 0x44641c875a8207 0x1b4c364882509e5 0xdc61c288ac86df 0x1cbc0a584f90d79)))) (q (q (q (w 0x45c1df43818d36 0x1dda1c0c3810717 0x34c37a40f581ea 0x1fc432186e88727) (w 0x29d21cbc21f0472 0xb321ccca030472 0x90c04142cd8672 0xe141c387410caa)) (q (w 0x104c13d40838e76 0x7a2121c2b7044a 0x1a6c35e874712e6 0x2bc1c081170242) (w 0x1cdc1f6822507d6 0xa8e16682a30486 0x7c02c81810101 0x2bc02a83eb1202))) (q (q (w 0x1af41c081370272 0x116c2fd81210ffe 0xd9c174827507da 0x49422982d106c2) (w 0x8941c0827b022e 0xa7c21c8455059a 0xb4417482430e6e 0x22b2040c2cd024a)) (q (w 0x1ccc39b835f0106 0xadc121882f060a 0xc5418c801f07da 0xc1c168803f05d2) (w 0xd3c151833d024a 0x82c16782cd0102 0x39200fc73b0702 0x13643a387410886)))))) (q (q (q (q (q (w 0x1cba040c6bd0702 0x16f43a38381134e 0x104c1c081370ffe 0x2bc06980810e6e) (w 0x1ccc136831b07d6 0xd3c00f83410686 0x1af408b869b05d2 0xd32040c2250242)) (q (w 0x1d1a041c23d09ca 0x29b43ff85fb03d2 0xd1c27187330e1e 0xe04057808304da) (w 0x1a6c1f6834f003e 0x89409086bd022e 0x1cec04088230e6e 0x25ec37d408385d2))) (q (q (w 0x1ccc1a684e30e1e 0x20c1f58901060e 0xe0409086bd0102 0xefc112834f067a) (w 0xc141a18aaa8103 0xdac119832b07a6 0x48c04d80a107d6 0xd3c02280810dc2)) (q (w 0x9b2022c2250e76 0xc6c387808189c6 0xe0418387db12f6 0x1af431f88cb0e66) (w 0x48c09281210326 0x10e400f8225077e 0x1141e88737070a 0xe041f687330e76)))) (q (q (q (w 0x11600f89090e82 0x7c02284e5164d 0x1b8409283be803f 0x7c1b582e90136) (w 0x1161e289b0803f 0x1cc03a85ed0de9 0x46c08f86e480e7 0xcec169877880eb)) (q (w 0x3962a689a48107 0x8dc27d83a30cc5 0x6940d081a7045e 0x8e43e2848108fe) (w 0xa4446285fe8303 0x7a60d281a1034e 0x8ce15a84271421 0x27cc24b855512d5))) (q (q (w 0x1f14270878f09be 0x1f2c00b818109ae 0x1cec0f4823309c6 0x99c18487c11142) (w 0x1c34539805f0a7e 0x6841d2848308fa 0x1b320c0c1a5034e 0x8e443280690242)) (q (w 0x1cec00b838513e6 0x138c3c784df1142 0x17c27082670612 0xe94241847d14e6) (w 0x1ebc0d281a70342 0x1f3a02fc7c50302 0x17e02f87c10a7e 0x1c3429f84d70f81))))) (q (q (q (q (w 0x6940d381a100be 0x6060bd8b3680bf 0x68602f8345071d 0xde421883410a31) (w 0xa427080e70342 0x66c04f80eb0042 0x14fc33740e780be 0x14fc02b866e8343)) (q (w 0x49c33340578b2a 0x83c02b87710fbe 0x15e0c1801714ca 0xe42041c0830509) (w 0x2992093c05f068a 0x39c27081a5837a 0x49c21a8378834f 0x3ac010802909c2))) (q (q (w 0x293a010c19b013e 0x199c3e881b30476 0x2a5c1c681a10e7e 0x139400b820f00ae) (w 0x17427084db09d2 0x169c096836e8053 0x92414085b51192 0x1b3c4e981b30006)) (q (w 0x8401486bd0da2 0x139426d8017034e 0x2bc27080e709d2 0x8627081410336) (w 0x5da014c1550dd1 0xd5a010c0210242 0x17c182405789ae 0x39e02f840e813f)))) (q (q (q (w 0x2492075c05f1045 0x17c004412780be 0x4b602f840c8013 0x112a0a0c05f0fed) (w 0x17c16541a180be 0x7a602f84d2834f 0x9a107c05f0735 0x17c47f402780be)) (q (w 0x8f602f844e8467 0xc4a142c05f0651 0x17c48542a380be 0xade02f89b8856b) (w 0x742165c05f0bf9 0x17c02741d180be 0x79e02f81e6809f 0x40a0ffc05f03fd))) (q (q (w 0x17c03b410380be 0x17e02f83d080ef 0xb9a031c0b900c5 0x9c02940b98e02) (w 0x2b3a013c1a30552 0x1e22010c88b0042 0x15043c441a38a7e 0xb4e29e878885a3)) (q (w 0x1e1a168c2d10e95 0x4843614305804a 0x2942184c77b13f6 0x33e0678171131e) (w 0x1e0a0b8c4e10ef5 0xc4e26b81a38346 0xca617982ed11b9 0x56432d804f0efd))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c361821702aa 0x56c3904217828a 0x33c085867f0d42 0x15402d86c30cb6) (w 0x17842f9822713f6 0x186430b85c70ade 0x1e043bd81b30652 0xbbc17684df09c2)) (q (w 0x1e1438a87630472 0x33e16881a30626 0xd5a168c12105a1 0x138c067431389c6) (w 0x4940a340cf8346 0xca612b8002828f 0x1e0c06787310176 0x68a195c4df0177))) (q (q (w 0x35c2dd433989c6 0x1b0c0ba8adb023e 0x1dec1c489fb0cb6 0x1784312819b09ea) (w 0xd7424b86170ff6 0x1e0417982ef05da 0x33c39887630472 0xc2401240d78e2a)) (q (w 0xbb430b85e10336 0x35c3c3871505de 0x33c398832b0672 0x94148830a8613) (w 0x1cc43b185c30b06 0x85c4fd8861019e 0x13843bd82d10d86 0xc2424781ab05de)))) (q (q (q (w 0xbcc3c082ed0e2a 0xcac19c80d70f0e 0x35c26b878481af 0x2bc0bf40d78176) (w 0xfdc528867f0f0e 0x177444a888107f2 0xbbc17687f3070a 0x1df4067873105e2)) (q (w 0x33c3988257003a 0xc1210bc0d70efe 0xbb41c2889507ee 0x1dea168c2f105de) (w 0x1cc410b82d10336 0x1df406b877f019e 0x53435042178f0a 0x2bc06f81150d86))) (q (q (w 0x35c3bf88f70b76 0x33c39881c7044a 0x19fc0b48370829b 0xbb4174827507da) (w 0x35c3bf876305de 0x85a0e3c785042e 0x178c2c6836d029a 0xbbc06b877f0fe6)) (q (w 0x5360e382ed0f0a 0x5340d1c4df0345 0xd740d18780829b 0x1774309814d0f0e) (w 0xbcc17782ed0fe6 0x35e3c280d70efe 0x51c2dd414d82e2 0x1dec0a68085032e))))) (q (q (q (q (w 0x1cc410b822501ae 0x135c05d4085819e 0x1262042c2d3010a 0xe1424b802d09fe) (w 0x29ac0818638805b 0x2205dc133022e 0x90403740cf8456 0x35e26f835680df)) (q (w 0x51e5348b3b0ef1 0x21bc06e80d30db2 0x536578853d0e8e 0x51433780331479) (w 0x25d409c81490d26 0x297c59241498d6a 0xd54337836907d2 0x7ac117823b0986))) (q (q (w 0x16242d38229044e 0xfb41ab83010292 0x35c3eb81b304c2 0xc5404f41718a7a) (w 0x5c41f383e90766 0x1e6c0348af107da 0x138c00b853d09c2 0x10d41f3417186ae)) (q (w 0x48c08b83ed02e2 0x14f419081210db2 0x5c4069814682e3 0x48c090886f0db2) (w 0x2bc427180170366 0x35c3eb832106ae 0x49402b853d0e8e 0xf0452340d78642)))) (q (q (q (w 0x271c034829100ae 0x38418983e9002e 0x1ad443786d90296 0x1e6c08b81250242) (w 0x35c0cd842f0ef2 0x35e29e832107da 0x1de41e08991150d 0x1ffc2d385bd09ae)) (q (w 0x5c03481390b12 0x1b640a580e10626 0x49409086b510de 0xc841ab81170246) (w 0x14f40cd879b0ef2 0x5c61078462828f 0x68e0a889171621 0x14f40ac80bb0f75))) (q (q (w 0x203c46d40bb8642 0x23ac0e3c5870a02 0x29a457980691622 0x39c0968017104e) (w 0x21bc4bb84e301d6 0x35c08b8123086a 0xd2c1a181470e8e 0x1b641ab83470f36)) (q (w 0x85e29e83210242 0x1a40d189cb0f39 0x37400b86d90ef2 0xfa4534879b09c6) (w 0x27c18a821109c2 0xcb443789770766 0xd5c29e81470e8e 0x7ea0d1c3210246)))))) (q (q (q (q (q (w 0x1ad436c8975038e 0xc8429e81170242 0x4b45348af3038f 0x1d1c06b81a301ce) (w 0x1bc20d1c53d028e 0x209c1c2894b00d2 0x11820fdc6d90f76 0x2bcc0e38693082a)) (q (w 0x13843cd81fb1306 0xd9457881170242 0x1d1c06b84d706aa 0xd5c18e853d028e) (w 0x68e0d18321042e 0xfa20fdc1210641 0xecc04f8315029a 0x7dc00b814712ee))) (q (q (w 0xd5c19081f9031e 0x71c53442118346 0x48c06b821101ce 0x137c3eb81b309ae) (w 0xc840d181f7002e 0x14f40a3874706ae 0x9ac0a68724838f 0x4b44bb83b3013e)) (q (w 0x1f5c0d981c715e6 0x51c3a384d709be 0x48c0c781f7002e 0xd5c19081f90a7a) (w 0x3dc3bc414d8346 0x5c0698a6915d2 0x7e4091818f03ee 0x1b640d183570642)))) (q (q (q (w 0x1f5a0e3caf10a7a 0x71c4d681491472 0x7ac0a3874700d2 0x48c0c781f7002e) (w 0x68c1ab832103f2 0x14f436c814d0602 0x1e6c08b82c509ae 0xd5c0d1832109c2)) (q (w 0x52619081210a7a 0x6cc3bc81690b45 0x15c57884df0fae 0x69c20d87bb14d2) (w 0x7ac0a387470292 0xc8429e81f7002e 0x18da0a4c1a306ae 0x8a422085a50a02))) (q (q (w 0x7ec36c414d8536 0x1d1c06b814d00d2 0x7dc00b81eb028e 0x2bcc1ab83210346) (w 0x35e29e87790292 0x35c0d984df0fad 0xd5c19081f7002e 0x14f40a387470346)) (q (w 0x35e1ab853d04ca 0x68a0a3c1510ef1 0x35e1ab80d7097e 0x19f432c814f0d81) (w 0x51c36c414982ca 0xd443a80ea828f 0x2c56340eb844a 0x53626f80028017))))) (q (q (q (q (w 0x53e433827d0492 0x6440b2c125158d 0x8941f580a10636 0x8941f541698006) (w 0x19c0308558831f 0x9c0674067810a 0x33e24b81c4804f 0x68e064841b1149)) (q (w 0x454152811111a1 0x1b4c0a880250fc6 0x37c05781250ee6 0x44606a868d099a) (w 0xd5c00182571585 0x244411288fc834f 0x137c12b800d0506 0x2bc442581a70222))) (q (q (w 0x2c340f28100801b 0x2ae055841502f2 0x26c1058b2701f9 0x48c425409b8142) (w 0x4060d980628143 0x158a088c0850c55 0x2144514123810a 0x71e0428478834f)) (q (w 0x10020f2c0850bd5 0x21417b41eb810a 0xc6042803083ef 0x17ec079812908b5) (w 0x25d42c387ff0afa 0x56414c80b51006 0x95c070828e810b 0xb9428b87e481e7)))) (q (q (q (w 0x1ac4042868d04ea 0xfb43da8773022e 0x23f4079874105d2 0x4843694085844a) (w 0x9b2042c28b010a 0x1d0407588d9029e 0x161c121805f0826 0x4dc174824501c2)) (q (w 0x1ac43b9814b0516 0x3ce0578085022e 0x3cc36980dd0965 0x3ac13640f38142) (w 0xfac121805f0636 0x214079828b06d6 0x4cc0ea4085844a 0x4a6090825e81e7))) (q (q (w 0xad20a5c3f902a5 0x2c7c479414f91f2 0x213c34a41538186 0x5920eac6c10db2) (w 0x96c166416589c2 0xce019864683f3 0x55416581710cdd 0x1a4c20a8779156a)) (q (w 0xbec36c8145028e 0x5c636c818d0602 0x2ad40ac81810f75 0x1a4c07386d90ef2) (w 0x1de20a3c171028e 0x1b640a3866f02aa 0x5c6156870c828f 0x636099811700c9))))))) (q (q (q (q (q (q (w 0x1d8416c84bd04d1 0x5c034801c83f7 0x16f43ff813909c6 0x1c3418b82c905ce) (w 0x76c148877903f6 0x1d8407d87610506 0x7ee194876083b7 0x1e6c07b84d70fc9)) (q (w 0x7ec3bc82570336 0x8460fd86f10ec2 0x1b6408e870903b5 0x1d8416c81fb0422) (w 0x4e402489a283b7 0x76c17385bd0ffe 0x1de415c82b30522 0x95c0ce814d002e))) (q (q (w 0x9dc19740498592 0x95c18581c10e1a 0x76c1388170829b 0x5342e581ca82e3) (w 0x1240b8830b05fe 0x10c14440498572 0xca20a6c25705fe 0xaa4156870d062e)) (q (w 0x1240a682b903b6 0x95c27180028093 0x1eea024c0fb0092 0x8c06d86931126) (w 0x1ad4437815b02c6 0x1b64085811d0232 0x8e3bc8049031a 0x1afa024c17303fd)))) (q (q (q (w 0x3ba07dc74902b2 0xfe432840ef870a 0x3241c9410b861a 0x29944ec82848233) (w 0x64416f411d81ae 0x105404b41718326 0x11e0368046812f 0x51406e8019012e)) (q (w 0x1f420a804680db 0x6406e814500da 0x19940b587b08033 0x640a140478ede) (w 0x5a200cc14501ba 0x37406b806d89be 0x25e0a2897080fb 0x50e205826d04f5))) (q (q (w 0x89402f80eb0826 0x35c04b816706d6 0x6606e801900fa 0xba40a2840b024d) (w 0xcc073405f869e 0xd3c02f84710306 0xfc1748019028a 0x68420c84708067)) (q (w 0x1941748033056e 0x1d4200cc0d70032 0x1514166403381f6 0x47c2a580750326) (w 0x1d202fc11b0032 0x2ac01c40758a8a 0x640a280c9161a 0xa40084039882a))))) (q (q (q (q (w 0x32407e40118b9e 0x2b1c22480ea8053 0x17c23886390642 0x2b1c224803480fb) (w 0x1f420a805f00ca 0xcc2a0814680fb 0xce02f832100fa 0x17e01981170a3d)) (q (w 0x105403ec0c91149 0x173c0c081b4812f 0x17c20a8019012e 0x4401c8468812f) (w 0x51420a809701f2 0x1ba2008c05f0032 0x81408785cf02a2 0xcc00c80110c72))) (q (q (w 0x44c019401180be 0xcc09080650022 0x79c17e82a28023 0x92410a4019825a) (w 0xce0d98a5b0502 0x251201cc1f71289 0xbe202fc9d7161e 0x614114409784a2)) (q (w 0x29743cc40ab830e 0x223412540c98756 0x6a4091860e81bb 0x1ee03d867c81f3) (w 0x3ee1be843f08b9 0x159c018c1eb0061 0x2a207ec0fb0542 0x3243f1410f82b2)))) (q (q (q (w 0x64c10540c994ba 0x70c14641138322 0x38607081fc8247 0x1b92093c38d09ed) (w 0x594112809b032e 0x84c0f081908137 0xd3c19e86fa828f 0x24cc1f581a1060e)) (q (w 0x4cc0fe80e111da 0x229c4d84159844a 0x5a60fe804d14ba 0xf7c3f282bd0de1) (w 0x66c3b08ac714ae 0xfb421c803482d7 0x28720b9c9810756 0xb34124829b14a6))) (q (q (w 0x9b454f80031556 0x116c24e80788307 0xd0c1a78439089a 0xfb420a80e70f76) (w 0x2d450e869306d6 0xa6c15d80af0186 0x60c3b087eb0e8e 0x5ae190826302d6)) (q (w 0x2abc0df8081002d 0x24cc1f5809b063e 0xcf40b44081844a 0x220443085fb06ea) (w 0x26e2c385890ffe 0x87430181110c65 0x220430988c907c2 0x125c3a985870b12)))))) (q (q (q (q (q (w 0x2040ac41118eae 0x2063af813301c2 0x35404182d511a1 0x21d41198449015e) (w 0x89404080a901d6 0x5ac0cd874d154a 0x4e2040c2630642 0x4cc05480b10136)) (q (w 0x1fe43a687570ebe 0xec204dc19b143a 0x17542f2833f0002 0x1bec45e8351034e) (w 0x162443085871102 0x4444254159826e 0x564409801709ba 0x4dc44283fb07e2))) (q (q (w 0x14fc3ab87530266 0x4460cd87f90e9a 0x5f404182470cad 0x24da0c1c1ff03a2) (w 0x60c4258a030aa2 0x23242de84e3002e 0x2a943ab85890ffe 0x60c05881388307)) (q (w 0x287404d811113d6 0x1d7c552819b0102 0x4cc190816b04c6 0x6e2040c16b0a82) (w 0x1d445808a4301ca 0xcd204dca1d0ebe 0x14a404583ed05d2 0x6c440781150ac2)))) (q (q (q (w 0x20c16b82db0a9a 0x234457189590b0e 0x1b8c3a9816b026e 0xb8c39687570ebe) (w 0x22e13180810642 0x145c1a7844d0d39 0x105407387510686 0x2d41b5867b07da)) (q (w 0xb34136808b015e 0x1cb40b5832104c6 0x253a045c08105c6 0x2204046869903a2) (w 0xb6c2a681b1101e 0x234457185870106 0x26c06188f314a6 0x1cb4171808b143a))) (q (q (w 0x2040b5875f0eae 0x2060b5854104c6 0x28ca045c0e10245 0x24cc14240818102) (w 0x43c040408d844a 0x227411e84868137 0x544099809b00ca 0x206519808102aa)) (q (w 0xba40a3409b804a 0x18fc4ae843907da 0x129404f40b1844a 0x8941438018813f) (w 0x3860c580f88033 0x3962fa85b90201 0x5a07cc30d0071 0x11b400b407180e2))))) (q (q (q (q (w 0x43e10f82b28203 0x5a088c377002d 0x266400b41158252 0x4a642080168247) (w 0x8b2099c21f1309 0x31c00b4137843e 0x12e10f804a818f 0x5a039c073002d)) (q (w 0x22c00b406f80de 0x22e0088598802f 0x1164045804503c9 0x22ac443885b1302) (w 0x125c29586350c76 0x51e0408938808b 0x1d242c183530b81 0x1d7c24b827905c6))) (q (q (w 0xfdc07c41518366 0x188415f815682ab 0x205c11c81b302a2 0x132c37885830b7a) (w 0x28cc14d83211096 0x58c086807882a3 0x54451981470152 0x5820a8c4d714fe)) (q (w 0x1c7c03d4163820e 0x195c24b862880f7 0x5ae3ab875b0e9a 0x2443ad80e113a9) (w 0x9fc15f80150076 0x6cc3108735044e 0x16f43fd85b1102e 0x212c11c829b05d6)))) (q (q (q (w 0x23200aca330642 0x17405780eb029e 0x16f42d8806304fe 0x43424380831482) (w 0x1bc40d980150092 0xc842658a330536 0x51c0a884ad04f2 0x23c081889c802b)) (q (w 0x201c24384e114ae 0x132c42581b3092e 0x1bc400a808b02a2 0x121c0ad80788077) (w 0xec5198049021a 0x29fc0a88147002a 0xee0bd804e802b 0x21ba00ac0250029))) (q (q (w 0x5b40848111020e 0x1ad40af866e8093 0x5626f801480c7 0x1c6038816300e5) (w 0x1aba010c41b0041 0x18a039c66702be 0x5456340498092 0xefa031c425002b)) (q (w 0x33451f4079802a 0x24642d81728107 0x31a04dc09b1271 0x28fc10640c7819a) (w 0x3ae0bb85e8819b 0x2bfc19b802d15f1 0xb606b80eb143a 0x26c01682b100e9)))))))) (q (q (q (q (q (q (w 0x1a32016c02500c6 0x5bc3218839132e 0xb457d40638ee6 0x454187402d8662) (w 0x1ddc00780170522 0x54397817703e2 0xe200bc0250136 0x5c50e871f020a)) (q (w 0x1d9407881f10ede 0xb40bb87490dce 0xe600a84f8802f 0x2b9c09380c700fd) (w 0x2a7c1c282f5092e 0x1bc40bb8a9d1592 0x1400381230522 0x1e400b809b001e))) (q (q (w 0x7a002c025080a 0xa445654007802a 0x1b9c0268225008a 0x1ddc3b781770eca) (w 0x3c06f817701e2 0xa440e68324802f 0xfc56585ef07da 0x3c06f822506d6)) (q (w 0x26c0168007002e 0x5e0128177000a 0x3c43b781550eed 0x5dc3a486e70eca) (w 0x190c1e58194809b 0xc943c883f7092e 0x125c0ca40758f32 0x31e3af874f0eae)))) (q (q (q (w 0xfdc4aa864315b9 0x65424b870681d7 0xc3406680eb01f2 0x3361c2823901b6) (w 0x171c501810d1175 0x31c066813b0c0e 0x3c0268075070a 0x28740bb8005005a)) (q (w 0x9404d8079002e 0x1c06f806c802f 0x1e00b802d0136 0x13600b84df1541) (w 0x5c00a84df1555 0x31e0bb8a5680eb 0x964148811f15b1 0x2a7c00d8003039a))) (q (q (w 0x31c04d802d09be 0x5c003804d00ea 0x2b0a002c025000a 0x5e00280078de2) (w 0x18c4788221147d 0x5dc3ad87730b8e 0x6e00a874101b6 0xf141ba8067034d)) (q (w 0xf7419e83590126 0xd240b480e90192 0x100c0068a1d15fa 0x6c2f185f50c0e) (w 0x1bfc04d87d3001e 0x543a087950f86 0x1f8c0bb8017005a 0x137c561400d800a))))) (q (q (q (q (w 0x2a40128005001a 0x1d5c5598656800b 0x360bb875f0e9a 0x246a00bc6f11541) (w 0x6e09480db023e 0xb63788aa70eb1 0x74c517856b0e39 0x1fc54e80bd1342)) (q (w 0x5c01681770a8e 0x9b4199810d0036 0x26c19080390de2 0x1e0128007000a) (w 0x104c11281e31305 0x47c56d891a8037 0x20a016c1750236 0x195c31782d500b6))) (q (q (w 0x1d7c3a6800d02d6 0x1e404d81770eb6 0x21ea006c00711e2 0x28cc016800d02ee) (w 0xe600280790136 0x37c1b5808d0285 0x28bc337404d844a 0x22ac4648aef092e)) (q (w 0x1440bb85bd0b86 0xe41eb80070a82 0x13450e8a33001a 0x1e4190802d021a) (w 0x1f940bb80050136 0x28cc016800d0a82 0x9403c809b000a 0x156a002cac709be)))) (q (q (q (w 0x51c0a28adb001e 0x1e00a80050702 0x1540388397010d 0xf2c08384cf0212) (w 0x5840b380f5008e 0x22c0a281771526 0x1c00a80050702 0xe040a3802d028e)) (q (w 0x122003c015000a 0x5c48780730a7e 0x140a386f1021a 0x33c53f400d800e) (w 0x132c44e8a570ff2 0x22c0bb84cf00aa 0x3e00a8381028a 0x14007810d121d))) (q (q (w 0x34519800711e2 0x17e2003c263028e 0x2840a28adb023e 0x141c080810da6) (w 0x434358400d802a 0x1dcc006866902be 0x1c00280810da6 0x5f403b4005804a)) (q (w 0x3607d8030800f 0x12007c1fd0de9 0x5615c800587be 0x1200bc1f30009) (w 0x4940024025847e 0xc608b8004805b 0x1201cc1210009 0xb040024047858a)))))) (q (w 0x13616380048093 0x12028c01503dd 0x9cc002405584ae 0x18e141800480b7) (w 0x12033c10f0009 0xb64002407184a6 0x1d6188800480e7 0x3bc3170009)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1917106),(2,186),(3,8892344040315849678878),(4,98967590600839),(5,1917075),(6,1010265462141132823406800273433),(7,69521499593425204844478585),(8,1761313),(10,59),(11,15772000427),(12,1121523315909517426),(13,75264118786715449386713202),(14,102816619053134),(15,118209714733110),(16,1121523315238363289),(17,102816619135090),(18,98415552807026),(19,1121499123834781831),(20,8486470661086244921458),(21,896319142465953906),(22,139),(23,75264118786715991558070319),(24,157),(25,7261870192064704909931283600498710),(26,1058466873208397938),(27,9150296712868308394014),(28,159),(29,136904298438801),(30,13097638680886774136866),(31,118207097659506),(32,824242854582894622),(33,6936818045460558168178),(34,20106885910747251165514141654466363426),(35,1466539),(36,1548467),(37,69520134538887691735285807),(38,12617924778),(39,1121520013012082833),(40,1342130966025822218),(41,1121499123901980838),(42,12282388594),(43,1974387),(44,7600878292668978028559),(45,124258908299378),(46,14362787926),(47,39881505337835368405827885684811350038),(49,100616455241842),(50,10604478497),(51,8486331036854419079215),(53,37781330151373520704348177),(54,127008022642802),(55,6383339152709354840110),(56,136904365744242),(57,1117016964818460786),(58,134154512949362),(59,1058449278807416946),(61,6937153601552074652471112371798071),(62,118761685459091),(66,1080982120619196528),(67,299615645461887276137289482254),(68,1053968770467029063),(69,704545),(70,71032878418061497891733618),(71,34155954825249060334985233),(72,1062223586031372059509007179808),(74,12323339334091253866566),(75,136904366006386),(76,1916979),(78,299612622557006382263531986969),(79,1121524415823773900),(81,4868347819558284353864306998378527),(82,927828388952268815),(85,166029410197518),(86,9150296712869919252510),(88,38884503233637561451376162715736465430),(92,8296297847301297351307029624668192),(93,63226280943647),(96,927828394858102817),(101,842273747243212914),(107,1761395),(108,968374535333167168),(110,26296202859673312393682958),(112,4206335084793312657414),(113,65289927304997658451706002),(114,103669853607938883508887577),(115,119311441690777),(116,103367622153040725921095702),(119,63472774930821286742712334),(121,8301854571868054609943),(123,463043376061025054576750100511),(126,3925101312742167678799194081404364583195639833),(127,968358042658750528),(128,1859630),(129,15100747921),(133,255044967754003262176997089294),(137,968354193495605362),(140,8265109703064537874528),(142,68010010381126071189741598),(150,136903762043084),(151,128658296512614),(152,927821796849270862),(153,8486331036855090610223),(154,16926990841650492131688462),(155,8486470661088258187311),(158,1116979579208007713),(159,792352958149339777467081490464),(160,14832836817),(164,86871620321313),(165,31133418915283602346598425),(166,846779546632380530),(169,3210102802481504583711),(171,279794095989347741577211330592),(172,10414381245691157701379347544730457303052816924686),(174,1917111),(178,1695883),(184,9150395788766475239538),(185,871580819981423497174542049312),(191,1121496924475826326),(192,123709554925713),(196,247723820377620494),(199,118210788769906),(204,299615645498780756036223762457),(205,1695927),(209,136903627317395),(210,128657894129697),(212,194621209395299),(214,86743637538542289527496718),(219,108207716328559133046915136),(221,36574286124867380379582496),(222,128657893105695),(223,9150602992287317287026),(226,34155991682703462462791694),(227,309519165997517732022256468002),(228,13023964330318157512736),(230,279803768576604373966018437152),(231,1116992773749678110),(232,132506251927705),(234,96719895442921293625950238),(235,1974318),(236,297137347494716231541116469282),(238,1916992),(239,1080992019110232231),(240,128657626120331),(244,98968060395688),(246,238046415151126),(250,34155733486838174628306975),(252,1017931725500735602),(258,123709487775768),(259,15704719384),(260,7261716728910819203424703360581662),(261,124259243802738),(263,123709286916241),(265,124258908258418),(269,69518990660566599514447894),(273,1950102072515100703),(274,14430134386),(290,1013428123927109746),(291,2398346971400554930193),(293,10551929453568162258958),(294,711647914283884559),(295,11806997156854105505824),(298,134704335839346),(301,1017931725836279922),(302,136905641074802),(307,134155586953330),(310,15705358563),(311,75264487744095128089059443),(314,1121514514984001650),(335,124259646742642),(346,15101305032),(353,1695790),(359,124259243827314),(372,118761685311602),(383,842274297670066290),(385,26296202859679909463449614),(401,8265069173412978876431),(403,8855364983772758269967),(410,1116972981198831730),(420,8855473096552094556231),(423,120960709116018),(427,1917043),(433,102816619323506),(437,118761685434482),(447,67707852753721205614714937),(448,12214255649),(453,12215099446),(458,8486322015906839584791),(460,34156139369243294849949728),(469,12987016787981905813536),(480,131949717233711),(483,942144),(490,123709018054801),(514,1892398),(568,123155906756641),(595,255042247670909137507758366745),(650,129207381934285),(656,136355885252788),(658,4612122915974116933661),(662,1116992773347090489),(665,279803768724178321057532600345),(668,11806479192864883736605),(682,888878731603387024313852297264),(688,2312442300355490579888528234397714),(691,15089887040847405711394),(692,1080977165501472815),(704,3416349),(705,11806425149669892284448),(710,3547423),(711,14647165183078376472610),(713,107295856132375647535620130),(714,15704965174),(723,3481903),(728,3383607),(739,3547457),(743,711649014735487006),(744,14508844018487257410486286),(751,4169319983513975644177),(761,3514711),(773,1116972981198831736),(777,3449191),(799,3579082725447983947798),(802,3416445),(804,100616656593031),(809,299615645461891771489036132384),(877,19647073926779507122053142),(884,80273610948672),(887,14508844000472858901004302),(888,1925166),(911,1035945575864393792),(974,2398324455051618361358),(975,463043376060961994285355622414),(1021,3383655),(1022,2941249),(1023,3383583),(1024,11437274089914821189654),(1026,85768417288256),(1029,2941215),(1034,34154552733070276633559054),(1040,279803768724178316658479456278),(1045,8486511180284925698087),(1051,14206428078128464511811598),(1064,10551974489564368805902),(1066,19647258394216945615552526),(1069,3514721),(1071,11843372698606636367901),(1072,3481935),(1074,255041945181199821217651351566),(1075,3449143),(1084,11843201539279130247199),(1087,195611453197918226425913270294),(1088,3449175),(1089,2810143),(1090,3247018808625517027350),(1091,3383639),(1092,26297162157928485549760526),(1096,1292563332980850710),(1100,15705161806),(1108,19647258394225192422604814),(1111,927828394320977935),(1118,12322888959833724805134),(1119,1053928081825734717),(1120,13208413754460270542886),(1121,19647110820264355939139598),(1124,3481969),(1126,11806208971939372072977),(1130,1117021357562339383),(1131,68177841561655),(1134,13208332681418425950255),(1138,279794095952431733781381193750),(1139,215421214094086426220741001247),(1144,131951059410991),(1145,1288077325875019807),(1146,136351656902713),(1161,2398324453952576544793),(1176,12986944727638752886809),(1178,19647110851799450076315670),(1183,11806479192865420607517),(1188,279803768576604364068803043350),(1192,255039526444008785631066185753),(1196,2066283061724913590294),(1205,108202698242195238399959087),(1207,1117005969499996217),(1212,8855364996965891448886),(1213,7600878300365559554063),(1219,1035941172315086919),(1221,963870386419859479),(1222,1117019159747502185),(1239,972895730502393991),(1242,1121523865061089449),(1246,124806650757288),(1256,75263934283211826116313222),(1259,8486430102296889712670),(1266,8486430115490425069607),(1268,963870386016215063),(1270,69518842685763405895426071),(1275,9150620988537844391975),(1279,3209981194295308451871),(1280,15705309280),(1281,11806425149670160719904),(1284,23878056036510077672480790),(1287,2398328957001978265617),(1289,8486213926217247629345),(1301,1288072927291637791),(1302,1121530462734844057),(1306,16644915320),(1313,37783396393906147640672288),(1314,4665464295148024026030813487562774),(1315,2398328957551801262094),(1321,3209985700644520198175),(1324,927827290380312637),(1328,128652525150224),(1329,10604142622),(1330,15704768542),(1332,10201489432),(1334,10551893420373096783894),(1339,828762946549137542),(1346,240186664156269352916145717279),(1347,96722920708922994317451296),(1349,128652659474566),(1355,16108044400),(1386,14362239062),(1393,2066283055127843823638),(1394,15704653840),(1400,16107069552),(1401,16643981427),(1411,100949475365906288218857486),(1415,8855364983771751915550),(1416,86441110935733452277014553),(1417,8855473083357954695207),(1437,34154552728566677006180377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563793 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1200ec01d0009 0x10c002405380a6 0x5600a85608087 0x1203cc79f0009) (w 0xac002407f81ee 0x20612d80048057 0x12025c04b0009 0xbfc00240838196)) (q (w 0x9e01380048127 0x1204dc3630009 0x21400240238046 0x160a68004810b) (w 0x235a050c6f106ad 0x11c00140a98a7e 0x6fc0b840bd8de2 0x31e11281f9059e))) (q (q (w 0x2c3c0e783f70089 0x1adc36286cf0dae 0xa7c0f040458da6 0x99c11280c70a42) (w 0xe1405840c9859e 0x280444c8a65016a 0xb40128275040e 0x7c0fc820b0192)) (q (w 0x284378826d010a 0x25421b40b18586 0x16241d6843910c2 0x30c47981530c7e) (w 0x22645328089070a 0x1742ca8a971402 0x25637882c30162 0x57404a86f10349)))) (q (q (q (w 0x182a04ac1d70de2 0x124001400f801e 0x25601c80948093 0xe2c34d85390e8d) (w 0x23cc02c40b18e5e 0x125c2aa40598272 0x2a605488d48197 0x92451a859514a6)) (q (w 0x2f402e8049009a 0x284378826d0192 0x192024c6f114ca 0x126024804d8062) (w 0x2bc4c5841306d5 0x33620982e8817b 0xdcc12685df14c1 0x226454b808910c2))) (q (q (w 0x83c53280590b12 0x6c230805d06f6 0x7a40378ae48037 0x14ec14084a90356) (w 0x177c2c3829110ce 0x22406188f312b2 0x1c444c8a970b2a 0x1740238249056a)) (q (w 0x10cc1098025019a 0xb0c37880970036 0x284016810103ae 0x1bc453280950092) (w 0x17404488848037 0x104c21380bd14ca 0x1bc4161801b07da 0x13402480950142))))) (q (q (q (q (w 0x11e03d87768037 0x57200dc0390035 0x14a00dc01b0de2 0x21e4173404984de) (w 0x1be14d80dc80b3 0x93a038c03105c1 0x1ffc46485bd09ea 0x101400d407b8b12)) (q (w 0x1b04444872e8037 0x22602e80a50e3e 0x261a019c03307c5 0xa0428183e309c2) (w 0x23cc2c388671102 0x1b643a380c30366 0x14f406b8ad50fae 0xd5c26f83570036))) (q (q (w 0x110c018869a812b 0x77a04bc6070756 0xab44da80530952 0x88c2f18b0680a7) (w 0x1e6c3dd87ad00d2 0x6c29e87d70fca 0x291a050c0d709be 0x1a403f80490522)) (q (w 0x2bc43cd87790782 0x137c04a801b0a7a 0x19bc0818a688093 0x261c03481c50332) (w 0x1e6c3bc83c1131a 0x14f45788af315aa 0x35c05080490036 0x1261ab8a6309be)))) (q (q (q (w 0x8c411a80fd0171 0x16f42fd807f801a 0x12602b80488143 0x15e536888301d1) (w 0x12205cc3ed0301 0x19ba024c0950336 0x19b204ac6930206 0xf1a066c6910206)) (q (w 0x12653180490176 0x2ee4f288010d01 0x122067c30d0065 0x25443b740498072) (w 0x35e360872f0eca 0x36e58889e51675 0x2ea06bc0d70cf9 0x230c2d8897b00d2))) (q (q (w 0x2ee2c182390b7a 0x12400e8a2b0035 0x1e9c04e87d281bf 0x1a403c87e30d1a) (w 0x6c024801d00aa 0x1a0414c873280f3 0x20ac04b8746813b 0x171c034881513da)) (q (w 0x36c39940978b06 0x16f43ff80970d02 0x1b2204bc0bb0b06 0x216c04b86c502e6) (w 0x137c06b85830b8a 0x12404284710036 0x14cc0188804812f 0x1da439787650cfa)))))) (q (q (q (q (q (w 0x124042801b0d82 0x20ac2fd817281b7 0x6c5368a090ffe 0x3bc1bf40e98092) (w 0x3a4057822506d6 0x6c03482390092 0x3a604e8049010a 0x3ae33982990d79)) (q (w 0x137c04b80db01d2 0x159c006409788e2 0x291441b85fb0402 0xa5405a81b30ffe) (w 0x1dbc06b8851053a 0x1d9433e8779014a 0x1b9c3b587690e5e 0x1f5a006c4710d82))) (q (q (w 0x6cc34487bd00fe 0x1a4461887f1056 0x29b43ff85fb0b7a 0x19e403f874681b7) (w 0x2ac06d87390e6e 0x1ffc2d385bd0bf6 0x1a44618a6d0b12 0x9fc2d880a080ff)) (q (w 0x135c04b40db8db6 0x181c2a98930812f 0x27943cd81ed00b2 0x1fc3c686810e66) (w 0x6cc06d40598036 0x1b2435e86cf0db2 0x1adc36586730d8a 0x1a2202cc01b00b2)))) (q (q (q (w 0x219c00d8299019e 0x1cf203fc6131102 0x1fc39b86790296 0x3ac00d8a6d0b0e) (w 0x1744c58059013a 0x6c238800d012e 0x4028400d89be 0x163c140859f002a)) (q (w 0x161c41b820110ce 0xa5458881b3148a 0x1dbc06b829d01e6 0x1cbc3b2867d014a) (w 0x12436086e70ed6 0x24fc34d40018036 0x2c4a00ac7470716 0x16f400a887f09ae))) (q (q (w 0x5653680bb0ffe 0x54079801f13d1 0x296200ac0490036 0x16f41d182e707aa) (w 0x283c2b485b10cba 0x2794079891304fe 0x6c00a86810e66 0x12b426f800d0002)) (q (w 0x24fc1ea8694802b 0x1b4c32785bd0746 0x9fc11c82370b62 0x14636c801b0db6) (w 0x144057808d1315 0x19cc35e86cf0366 0x400d8049002a 0x5625684df001a))))) (q (q (q (q (w 0xa6403f82050d05 0x8e426b874080a3 0x1ffc2de80510162 0x2f400d8a6d0b0e) (w 0x5404e852d0092 0x3425684df0002 0x12b4000801501d6 0x11a000c00d09be)) (q (w 0x5633e876f01ca 0x16dc2f980b907c1 0x284c0d9830d04fe 0x13c47a813d002a) (w 0xe040a480c11316 0x514008808b00ca 0x6c26f800d0002 0x1ba401583ea8003))) (q (q (w 0x4dc016822501b2 0x12400e810b0ece 0x19f4052876f0036 0x137c00d86c10ed2) (w 0x282006c4710002 0xc435386710d52 0x1ffc2de893f05d6 0x37c2c485a70156)) (q (w 0x6c024801d00d2 0x67c0ce80708023 0x160338005002b 0x42023c01b0092) (w 0x12401180470522 0x2442e2401189be 0x13e024801b0b06 0x13c028c4d70da5)))) (q (q (q (w 0x13e3648049003a 0x741fc81cd00a1 0x1b1a028c01b0092 0x1b243398051009e) (w 0x13c1488004809f 0x124238800d0022 0x1600084df0036 0x12401680d90119)) (q (w 0xe0c1e18158801b 0x2dc45e83e3094e 0x12b400687670e3e 0x1dbc33e876b003a) (w 0x12400284d70ee6 0x162443085871102 0x6c05286c101be 0x1e2006c00109be))) (q (q (w 0x2a1c04286690076 0x11c1488583119a 0x6c06f87ff0b7a 0x10444d740118092) (w 0x6c09b811d0b9e 0x71a01dc0490046 0x10e42ab812b014e 0x144c2478437035e)) (q (w 0x16c03a846b0976 0xf8c1f983fd075a 0x1fec443801b07c2 0x16fc32285810b7a) (w 0x13e024801d061a 0x2054247806101c1 0x2bc05980630356 0xc41648695009e))))))) (q (q (q (q (q (q (w 0x173c009802700ee 0x1fec35b84ad0136 0x135c36985830b7a 0x74186802d0036) (w 0x2b432940138092 0xec36380130dae 0x19cc011801b005a 0x135c36984df0d9e)) (q (w 0x26c4e840138092 0x19c025809300a6 0x440098291006e 0x135c26f801b001a) (w 0x1340248001000a 0x2392002c1dd0003 0x9243ce400d8132 0x1a42ca8003040e))) (q (q (w 0x14000801b1132 0x140008a64800b 0x601c800102ba 0x3454b400589ca) (w 0x27a006c2070036 0x12429b853b04ba 0x4e27080008023 0xd041bc8141069d)) (q (w 0x940968319007e 0x894040820b01c6 0x594024836d003a 0x7740068594804f) (w 0x4c13680271316 0x124000836d003a 0x9e00084db000a 0x143b781b315c5)))) (q (q (q (w 0x1b0433e872f016a 0x7401388f50036 0xde024800106da 0x14009826d0191) (w 0x41b6801d004e 0x136c00640058092 0x144c580130b2a 0x41b6801d006e)) (q (w 0x601c804d0092 0x1ec4002c06901dd 0x3600d86cf0f22 0x4c2009c12f0fad) (w 0x46421c85cf1042 0xd40168027815e 0xdac0d1808509c2 0x400d82750836))) (q (q (w 0x1ff446e40378092 0xe544eb86d303aa 0x8e4377403b8186 0x1da441583230f6a) (w 0x2014410403f8d92 0x1a44f2404b8eca 0x2372027ca851186 0xd243e9824b1016)) (q (w 0x1e6a028c6d3064e 0x252411c86a30a4a 0x296450140538096 0x1ffc03d85bd070a) (w 0x71c1cc40598472 0x29b4376879b14b2 0xa4c29d849500b2 0xfbc0278291052e))))) (q (q (q (q (w 0x12c029823907ea 0x754587885e8097 0x12e02586d90d2a 0x1bbc0d482930b25) (w 0x2c4c3e1805101ba 0x1b4c3b983270dfe 0x6c024803f0096 0x8e403088648097)) (q (w 0x1b4c3628b0f01c2 0x31401d86c10d92 0x6c0618395017e 0x14c051403b8092) (w 0xfc02583ed00be 0x174256801b0076 0x7d201bc4df006e 0x1d1c3a087330886))) (q (q (w 0x1af4397869b0e6e 0x3ba01bc01b006e 0x2943b28089075a 0xa4c01e403b8036) (w 0x282443f81a90402 0x30c12581ad106e 0x1e5458987c300a2 0x1b4c3b983270dfe)) (q (w 0xda01ec01b0092 0x29da01bc4e10062 0xabc016809b01a2 0x124000805502fe) (w 0x68c01681128097 0x146024800104ea 0x17d430c88670065 0x1c7c12581ed0b0e)))) (q (q (q (w 0x6c05287650ede 0x135c01b40338186 0x9c01a40378096 0x400d836b05d2) (w 0xc8a013c049005a 0x216c0ea813908b6 0x186430b85c70b1a 0x34c1f5830711ba)) (q (w 0x10e4063833508d6 0xfb407380310a2a 0xa4016800d004e 0x40248225010a) (w 0x3626f801b006e 0x25bc14d89f71411 0xfc01d8239009e 0x9e02e801b0186))) (q (q (w 0xf401380450d91 0x12b4024800d00ba 0x172006c03709be 0x25ec11c8979010e) (w 0x1d143a087330e7a 0x343978737003e 0xdc26f80490036 0x7240dd400d89c2)) (q (w 0x7e1fb8a4308b6 0xeaa006c4d70019 0xb9c3b48773100a 0x822013c5bd0bf6) (w 0x1ffc3fd80df031e 0xc403b82c9004e 0xa9c03180090356 0x24c06886490522)))))) (q (q (q (q (q (w 0x135c270800f0056 0x3400e802d0136 0x402484df006e 0x3610181d88013) (w 0x3e4fb8a090f31 0x1a42d889e504fd 0xa6c2c188c30b7a 0x4ca007c239001e)) (q (w 0xabc0688043002a 0x154000801b02fe 0xca00ac4df0092 0x14402e872f09c2) (w 0x5e4232402789be 0x109c00d802f0436 0x22ba014c0010206 0x6c47886ef09c2))) (q (q (w 0x135c00480010206 0x6c06180290366 0x1a6a014c00909be 0x1d1c1c5865500d6) (w 0x40c00d80270052 0x14402e80090002 0x6c007803c804f 0x3fc1b5400f8186)) (q (w 0xa60008049082a 0x174125880b12d5 0x1dcc24b802d0052 0x135c00d872f0ede) (w 0x1ddc0048765014a 0x138400d84df004e 0x1f401683348053 0x40248245082a)))) (q (q (q (w 0x1bbc11b80cc8057 0x22bc10d81b300de 0x30c00781d10206 0x3e00d800101da) (w 0xb7408182470ca9 0x3c3a3838b0d36 0x17427080010036 0x12b426f80290056)) (q (w 0x27da007c0270012 0x74434a40278536 0x23c45486d305ba 0x6cc00086c5115e) (w 0xa600d864f046e 0x4028810300ba 0x138426f86cf0d7a 0x82411c80ca805f))) (q (q (w 0x1740148007007a 0xbc0e786d70056 0x12b400084e10db2 0x1b3c0d986c10012) (w 0x6c00786bd09be 0x105406a836a800f 0x4fc3bb81b70e3e 0x20c00b80770432)) (q (w 0xa9c03989bd08d6 0x16f402382910556 0x37c2c387ff0c26 0x741b684d70002) (w 0x3e00a84df0092 0x6ac14885551181 0x1b1c031828913ae 0x4016802b0082))))) (q (q (q (q (w 0x8c00e836d00aa 0x1b5c24b801b0472 0x1b3c02484d70da6 0x5400786c109be) (w 0x1e0268009000e 0x1400d400983ba 0x8940428899000b 0x3e00080490042)) (q (w 0x174403d82930019 0x29b40c4830310aa 0x22641fa8069070a 0xc12480c300a6) (w 0x148c2728a970472 0x3c02e801b090a 0x3601884d91402 0x9d4007c02d1515))) (q (q (w 0x5600580490002 0x6cc00a89ff00b9 0x5600180130492 0x1c004800d0036) (w 0x2400385948013 0x2992004c00714ca 0x5944b7400d800e 0x34c0028935004a)) (q (w 0x1b41128239015e 0x4024801b010a 0x7740018a010492 0x92411c8934800b) (w 0x28d40018a970536 0x1402e80c3002f 0x1c2ca801b03ba 0x2a451a40058012)))) (q (q (q (w 0x1626c8004803b 0x4d2010c89114d9 0x860348021004e 0x15c00f84db0f35) (w 0x2804009801d002e 0x6c0ee80c3146a 0x124064805d0b2a 0x24002800704da)) (q (w 0x1c0ae4005801a 0x1c0de4005800a 0x160038a65000a 0x111c21b835b08c1) (w 0xa44516801104aa 0x30c26c88f1126a 0x109c00c810300ba 0x12412480010036))) (q (q (w 0x124122800e8013 0x22fa005c00b0002 0x283c0e880950a7e 0x17406188e7002e) (w 0x6c004801d0016 0x924002800101da 0x1c0ee85950006 0x1c2ca80150003)) (q (w 0x136c44c40058036 0x17454b80c30042 0x1400e80c902ae 0x413680130366) (w 0x12400d859503ba 0x299400380030492 0x1c0ae804d000e 0x72)))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h59 h61 h77 h95 h96 h97 h109 h119 h123 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u55 := (R u119 Z2806 119)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563793 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1077 18),Z2236,Z3761⟩,⟨Z401,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z614,(R u98 Z1739 98),(R u61 Z2919 61),Z4010⟩,⟨(R Z826 u96 96),Z2016,Z3452,Z4091⟩⟩,⟨⟨(R u65 Z125 65),Z1135,Z2265,Z3813⟩,⟨(R u77 (R u65 Z449 65) 77),Z1406,Z2673,Z3947⟩,⟨(R u109 (R u77 Z660 77) 109),Z1799,(R Z3017 u126 126),Z4028⟩,⟨(R u82 Z909 82),Z2055,Z3525,Z4117⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z1211,Z2344,Z3868⟩,⟨Z529,(R u77 Z1479 77),Z2745,(R Z3966 u96 96)⟩,⟨(R u77 Z752 77),(R u109 Z1880 109),(R u63 (R u61 Z3128 61) 63),Z4046⟩,⟨Z952,(R Z2114 u97 97),Z3616,Z4144⟩⟩,⟨⟨Z316,(R u18 Z1290 18),(R (R Z2482 u111 111) u128 128),Z3909⟩,⟨Z558,(R (R Z1552 u96 96) u126 126),(R u127 (R u119 Z2846 119) 127),Z3984⟩,⟨Z792,(R u98 Z1942 98),Z3324,(R Z4064 u126 126)⟩,⟨(R u82 Z1007 82),(R (R Z2195 u47 47) u59 59),Z3686,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1087 18),Z2249,Z3765⟩,⟨Z405,(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3934⟩,⟨(R u77 Z646 77),Z1751,Z2948,Z4014⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,Z3464,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1155 u31 31) u55 55),Z2269,Z3829⟩,⟨Z478,Z1424,Z2693,Z3953⟩,⟨Z690,(R u98 Z1826 98),(R (R Z3094 u59 59) u64 64),Z4032⟩,⟨(R u82 (R Z916 u66 66) 82),Z2061,Z3542,Z4121⟩⟩,⟨⟨Z262,Z1235,(R u109 Z2359 109),Z3881⟩,⟨Z542,Z1500,Z2767,Z3972⟩,⟨Z779,(R u109 Z1893 109),(R u61 (R Z3149 u45 45) 61),(R Z4050 u96 96)⟩,⟨Z965,(R u34 Z2131 34),Z3620,Z4148⟩⟩,⟨⟨Z320,(R u82 Z1316 82),(R (R Z2486 u111 111) u128 128),Z3914⟩,⟨Z563,(R (R Z1630 u31 31) u64 64),(R u127 (R u119 Z2852 119) 127),(R Z3988 u96 96)⟩,⟨Z796,(R u98 Z1950 98),Z3333,(R Z4070 u96 96)⟩,⟨(R u82 Z1012 82),(R (R Z2221 u111 111) u123 123),Z3704,(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1113 82),Z2254,Z3784⟩,⟨(R u1 Z420 1),Z1394,Z2623,Z3938⟩,⟨(R u109 (R u77 Z651 77) 109),Z1777,(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨(R u82 (R u65 Z864 65) 82),Z2041,Z3489,Z4108⟩⟩,⟨⟨(R Z164 u2 2),Z1184,(R u109 Z2307 109),Z3847⟩,⟨Z513,Z1436,(R u61 Z2709 61),Z3957⟩,⟨(R u77 Z704 77),(R u98 Z1837 98),Z3117,Z4036⟩,⟨Z926,(R Z2089 u45 45),Z3572,Z4135⟩⟩,⟨⟨Z293,Z1265,Z2370,Z3899⟩,⟨Z546,Z1504,Z2789,Z3976⟩,⟨Z783,(R u34 Z1906 34),(R u61 Z3186 61),Z4056⟩,⟨(R u18 Z972 18),(R u98 Z2154 98),Z3641,Z4153⟩⟩,⟨⟨Z334,(R u82 Z1325 82),(R Z2537 u97 97),Z3918⟩,⟨Z586,(R u34 (R u1 Z1668 1) 34),(R Z2882 u55 55),Z3995⟩,⟨Z808,(R (R Z1982 u47 47) u55 55),Z3341,(R Z4074 u96 96)⟩,⟨Z1051,Z2226,Z3721,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1120 82),Z2258,Z3792⟩,⟨(R u65 Z440 65),Z1400,Z2653,Z3943⟩,⟨(R u77 Z656 77),Z1790,Z2990,Z4023⟩,⟨(R u82 Z902 82),Z2051,Z3496,Z4112⟩⟩,⟨⟨(R Z190 u66 66),Z1191,Z2329,Z3861⟩,⟨Z522,Z1447,(R u119 Z2730 119),Z3962⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),(R u98 Z1841 98),(R Z3121 u123 123),Z4042⟩,⟨Z938,(R u109 Z2102 109),Z3579,Z4139⟩⟩,⟨⟨Z309,Z1277,(R (R Z2456 u47 47) u64 64),(R Z3903 u96 96)⟩,⟨Z554,Z1514,(R u127 (R u119 Z2837 119) 127),(R Z3980 u126 126)⟩,⟨Z787,(R u34 Z1916 34),Z3317,Z4060⟩,⟨(R u18 Z985 18),(R u98 Z2161 98),Z3670,Z4158⟩⟩,⟨⟨Z361,Z1341,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z599,(R u34 (R Z1729 u2 2) 34),Z2897,Z4005⟩,⟨Z816,(R Z2006 u111 111),Z3395,(R (R Z4078 u96 96) u126 126)⟩,⟨Z1069,Z2230,Z3756,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1081 18),Z2240,Z3762⟩,⟨Z402,Z1369,(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z615,(R u98 Z1740 98),(R u61 Z2931 61),Z4011⟩,⟨(R Z827 u96 96),Z2017,Z3460,Z4093⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u55 55),Z2266,Z3823⟩,⟨(R u77 (R u65 Z450 65) 77),Z1411,Z2678,Z3949⟩,⟨(R u109 (R u77 Z663 77) 109),(R u34 Z1800 34),Z3071,Z4029⟩,⟨(R u82 Z910 82),Z2057,Z3536,Z4118⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1224,Z2345,Z3872⟩,⟨Z531,(R u77 Z1481 77),(R Z2751 u125 125),Z3967⟩,⟨(R (R Z775 u95 95) u111 111),(R u109 Z1886 109),(R u63 (R u61 Z3135 61) 63),Z4047⟩,⟨Z960,(R u34 Z2119 34),Z3617,Z4145⟩⟩,⟨⟨Z317,(R u18 Z1297 18),(R Z2483 u111 111),Z3911⟩,⟨Z559,Z1617,(R u127 (R u119 Z2847 119) 127),Z3985⟩,⟨Z793,(R u98 Z1943 98),Z3325,(R Z4065 u96 96)⟩,⟨(R u82 Z1009 82),(R (R Z2196 u47 47) u59 59),Z3688,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),Z2250,Z3769⟩,⟨Z406,(R Z1391 u123 123),(R (R Z2616 u55 55) u59 59),Z3935⟩,⟨(R u77 Z647 77),Z1752,(R (R Z2959 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,Z3465,Z4103⟩⟩,⟨⟨(R u65 Z130 65),(R u119 Z1168 119),Z2271,Z3830⟩,⟨Z486,Z1428,Z2696,Z3954⟩,⟨(R Z694 u13 13),(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64),(R Z4033 u126 126)⟩,⟨Z917,Z2062,Z3543,Z4122⟩⟩,⟨⟨Z283,Z1238,(R u109 Z2362 109),Z3895⟩,⟨Z543,Z1501,Z2768,Z3973⟩,⟨Z780,(R u109 Z1898 109),(R u61 Z3183 61),Z4051⟩,⟨Z966,(R u98 Z2145 98),Z3632,Z4150⟩⟩,⟨⟨Z321,(R u82 Z1319 82),Z2488,Z3915⟩,⟨Z564,(R (R Z1631 u31 31) u64 64),(R u119 Z2855 119),Z3991⟩,⟨Z797,Z1955,Z3335,(R Z4071 u96 96)⟩,⟨Z1023,(R (R Z2222 u111 111) u123 123),Z3706,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1114 82),Z2255,Z3787⟩,⟨(R u1 Z421 1),Z1395,(R u119 Z2633 119),(R Z3939 u126 126)⟩,⟨(R u77 Z652 77),Z1780,Z2965,(R Z4019 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2042,Z3491,Z4109⟩⟩,⟨⟨Z172,Z1186,(R u109 (R u77 Z2309 77) 109),Z3854⟩,⟨Z516,Z1440,(R u61 Z2718 61),Z3958⟩,⟨Z724,(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128),Z4038⟩,⟨Z935,(R u109 Z2091 109),Z3575,Z4136⟩⟩,⟨⟨(R Z298 u66 66),Z1268,(R Z2381 u126 126),Z3900⟩,⟨Z547,Z1510,Z2795,Z3977⟩,⟨Z784,(R u34 Z1910 34),(R u61 Z3187 61),Z4057⟩,⟨(R u18 Z974 18),(R u98 Z2157 98),Z3644,Z4154⟩⟩,⟨⟨Z340,(R u82 Z1328 82),(R Z2538 u97 97),Z3919⟩,⟨Z588,(R u34 (R u1 Z1669 1) 34),(R (R Z2883 u55 55) u64 64),Z3996⟩,⟨Z810,(R (R Z1983 u47 47) u55 55),Z3357,(R Z4075 u96 96)⟩,⟨Z1058,Z2227,Z3722,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1121 82),Z2259,Z3794⟩,⟨(R u77 (R u65 Z443 65) 77),Z1401,Z2654,Z3944⟩,⟨(R u109 (R u77 Z657 77) 109),Z1792,Z2994,Z4025⟩,⟨(R u82 Z903 82),Z2052,Z3500,(R Z4113 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z1192,Z2341,Z3863⟩,⟨Z524,(R u61 Z1454 61),(R u119 Z2738 119),Z3963⟩,⟨(R (R Z749 u31 31) u47 47),Z1850,(R (R Z3122 u123 123) u128 128),Z4043⟩,⟨Z940,(R u109 Z2103 109),Z3613,(R Z4140 u126 126)⟩⟩,⟨⟨Z310,Z1280,(R (R Z2458 u47 47) u64 64),Z3904⟩,⟨Z555,Z1515,(R u127 (R u119 Z2840 119) 127),Z3981⟩,⟨Z789,(R u98 Z1932 98),Z3318,Z4061⟩,⟨(R u82 Z998 82),Z2170,Z3680,Z4159⟩⟩,⟨⟨Z377,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z610,(R u98 Z1735 98),(R Z2911 u128 128),Z4006⟩,⟨Z818,Z2011,Z3399,Z4079⟩,⟨Z1070,Z2231,Z3758,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1082 18),Z2241,Z3763⟩,⟨Z403,Z1370,Z2594,Z3931⟩,⟨Z616,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2932,Z4012⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,Z3462,Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u55 55),Z2267,Z3826⟩,⟨(R u65 Z452 65),Z1413,Z2681,Z3950⟩,⟨(R u109 (R u77 Z664 77) 109),(R u34 Z1802 34),(R (R Z3092 u59 59) u64 64),Z4030⟩,⟨(R u82 Z912 82),Z2058,Z3539,Z4119⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1227,(R u109 Z2356 109),Z3874⟩,⟨Z532,(R u77 Z1490 77),Z2753,Z3969⟩,⟨Z777,(R u109 Z1887 109),(R u63 (R u61 Z3137 61) 63),Z4048⟩,⟨Z961,(R u34 Z2122 34),Z3618,Z4146⟩⟩,⟨⟨Z318,(R u18 Z1299 18),(R (R Z2484 u111 111) u128 128),Z3912⟩,⟨Z560,(R (R Z1628 u31 31) u64 64),(R u127 (R u119 Z2849 119) 127),Z3986⟩,⟨Z794,(R u98 Z1948 98),Z3327,(R Z4067 u96 96)⟩,⟨(R u82 Z1010 82),(R (R Z2217 u111 111) u123 123),Z3697,(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1103 82),Z2252,Z3773⟩,⟨(R u1 Z414 1),(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3936⟩,⟨(R u109 (R u77 Z648 77) 109),Z1763,(R (R Z2960 u123 123) u125 125),(R Z4016 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,Z3467,Z4105⟩⟩,⟨⟨Z139,(R Z1176 u95 95),Z2273,Z3831⟩,⟨(R Z510 u66 66),Z1429,Z2700,Z3955⟩,⟨(R Z695 u13 13),(R u98 Z1828 98),Z3112,Z4034⟩,⟨Z922,Z2064,Z3559,(R Z4123 u126 126)⟩⟩,⟨⟨Z287,Z1260,(R u109 Z2364 109),Z3896⟩,⟨Z544,Z1502,Z2778,Z3974⟩,⟨Z781,(R Z1901 u97 97),(R u61 Z3184 61),Z4053⟩,⟨Z970,(R u98 Z2148 98),Z3637,(R Z4151 u126 126)⟩⟩,⟨⟨Z331,(R u82 Z1322 82),Z2513,Z3916⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R (R Z2880 u55 55) u64 64),Z3993⟩,⟨Z804,Z1958,Z3337,(R Z4072 u96 96)⟩,⟨Z1027,Z2223,Z3716,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1115 82),Z2256,Z3789⟩,⟨(R u1 Z426 1),Z1397,Z2647,Z3940⟩,⟨(R u109 (R u77 Z653 77) 109),Z1781,Z2977,Z4020⟩,⟨(R u18 (R Z900 u2 2) 18),Z2044,Z3493,Z4110⟩⟩,⟨⟨Z175,Z1187,(R u109 (R u77 Z2320 77) 109),Z3858⟩,⟨Z518,(R Z1441 u96 96),(R u119 Z2727 119),(R Z3960 u126 126)⟩,⟨(R (R Z745 u13 13) u31 31),(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),Z4039⟩,⟨Z936,Z2093,Z3577,Z4137⟩⟩,⟨⟨Z300,Z1273,Z2435,Z3901⟩,⟨Z548,Z1512,(R Z2805 u126 126),Z3978⟩,⟨Z785,(R u34 Z1911 34),Z3195,Z4058⟩,⟨(R u18 Z981 18),(R u98 Z2158 98),Z3661,Z4156⟩⟩,⟨⟨Z343,(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z590,(R u34 Z1720 34),(R (R Z2884 u55 55) u64 64),Z4000⟩,⟨Z812,(R (R Z1984 u47 47) u55 55),Z3359,(R Z4076 u96 96)⟩,⟨Z1063,Z2228,Z3724,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1126,Z2261,Z3795⟩,⟨(R u65 Z446 65),Z1402,Z2670,Z3945⟩,⟨(R u77 Z658 77),(R Z1793 u97 97),Z2995,Z4026⟩,⟨(R u82 Z906 82),Z2053,Z3501,Z4115⟩⟩,⟨⟨(R u1 Z207 1),Z1200,Z2342,Z3864⟩,⟨Z525,(R u61 Z1456 61),(R u119 Z2739 119),Z3964⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),Z1852,(R u63 (R u61 Z3125 61) 63),Z4044⟩,⟨Z948,Z2106,Z3614,Z4141⟩⟩,⟨⟨Z314,Z1282,(R (R Z2459 u47 47) u64 64),Z3906⟩,⟨Z556,Z1516,(R u127 (R u119 Z2841 119) 127),Z3982⟩,⟨Z790,(R u98 Z1937 98),Z3319,Z4062⟩,⟨(R u82 Z999 82),(R (R Z2191 u47 47) u59 59),Z3683,Z4160⟩⟩,⟨⟨Z378,(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),(R Z3925 u96 96)⟩,⟨Z612,(R u98 Z1736 98),Z2912,Z4008⟩,⟨Z821,Z2013,Z3434,Z4081⟩,⟨Z1072,Z2232,Z3759,Z1072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1083 18),Z2242,Z3764⟩,⟨Z404,(R (R Z1389 u95 95) u123 123),Z2604,Z3933⟩,⟨(R u77 Z645 77),Z1746,Z2946,Z4013⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z3463,Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1154 u31 31) u55 55),Z2268,Z3828⟩,⟨Z471,Z1423,Z2690,Z3952⟩,⟨(R u77 Z665 77),(R u34 Z1813 34),(R (R Z3093 u59 59) u64 64),Z4031⟩,⟨(R u82 Z914 82),Z2060,Z3540,Z4120⟩⟩,⟨⟨Z249,(R Z1230 u96 96),(R u109 Z2357 109),Z3875⟩,⟨Z541,(R (R Z1495 u95 95) u125 125),Z2755,Z3970⟩,⟨Z778,(R u109 Z1892 109),(R u63 (R u61 Z3139 61) 63),(R Z4049 u126 126)⟩,⟨Z963,(R u34 Z2128 34),Z3619,Z4147⟩⟩,⟨⟨Z319,Z1311,(R (R Z2485 u111 111) u128 128),Z3913⟩,⟨Z561,(R (R Z1629 u31 31) u64 64),(R u127 (R u119 Z2850 119) 127),(R Z3987 u96 96)⟩,⟨Z795,(R u98 Z1949 98),Z3328,(R Z4068 u96 96)⟩,⟨(R u82 Z1011 82),(R (R Z2219 u111 111) u123 123),Z3703,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1108 82),Z2253,Z3774⟩,⟨(R u1 Z415 1),(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3937⟩,⟨(R u77 Z650 77),Z1768,(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨(R u82 (R u65 Z862 65) 82),Z2039,Z3488,Z4107⟩⟩,⟨⟨Z141,Z1182,Z2275,Z3832⟩,⟨Z512,Z1430,(R u61 Z2708 61),Z3956⟩,⟨(R u77 Z698 77),(R u98 Z1836 98),Z3113,(R Z4035 u96 96)⟩,⟨Z924,Z2068,Z3566,Z4134⟩⟩,⟨⟨Z289,Z1262,Z2368,Z3897⟩,⟨Z545,Z1503,Z2782,Z3975⟩,⟨Z782,Z1905,(R u61 Z3185 61),Z4054⟩,⟨(R u18 Z971 18),(R u98 Z2151 98),Z3639,(R Z4152 u126 126)⟩⟩,⟨⟨Z332,(R u82 Z1323 82),Z2525,(R Z3917 u126 126)⟩,⟨Z574,(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z3994⟩,⟨Z805,(R (R Z1979 u47 47) u55 55),Z3339,(R Z4073 u96 96)⟩,⟨Z1048,Z2224,Z3719,Z1048⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1119 82),Z2257,Z3791⟩,⟨(R u77 (R u65 Z437 65) 77),Z1399,Z2652,Z3942⟩,⟨(R u109 (R u77 Z654 77) 109),Z1789,Z2978,Z4022⟩,⟨(R u82 Z901 82),Z2046,Z3495,Z4111⟩⟩,⟨⟨Z176,Z1190,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3860⟩,⟨Z519,(R Z1446 u96 96),(R u119 Z2729 119),Z3961⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128),Z4041⟩,⟨Z937,(R u109 Z2096 109),Z3578,Z4138⟩⟩,⟨⟨Z308,Z1274,Z2453,Z3902⟩,⟨Z550,Z1513,(R u127 (R u119 Z2834 119) 127),Z3979⟩,⟨Z786,(R u34 Z1912 34),(R Z3203 u64 64),Z4059⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3665,(R Z4157 u126 126)⟩⟩,⟨⟨Z353,(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨Z597,(R u34 Z1723 34),(R u119 Z2891 119),Z4004⟩,⟨Z814,Z1985,Z3388,(R Z4077 u96 96)⟩,⟨Z1064,Z2229,Z3730,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1129,Z2262,Z3800⟩,⟨(R u65 Z447 65),Z1404,Z2671,(R Z3946 u96 96)⟩,⟨(R u109 (R u77 Z659 77) 109),(R Z1795 u97 97),(R Z3016 u126 126),Z4027⟩,⟨(R u82 Z907 82),Z2054,Z3521,Z4116⟩⟩,⟨⟨(R u1 Z213 1),Z1202,Z2343,Z3866⟩,⟨Z528,(R u61 Z1465 61),(R u119 Z2742 119),Z3965⟩,⟨(R u77 Z751 77),(R Z1877 u45 45),(R u63 (R u61 Z3126 61) 63),Z4045⟩,⟨Z951,(R u109 Z2109 109),Z3615,Z4142⟩⟩,⟨⟨Z315,Z1286,(R (R Z2460 u47 47) u64 64),Z3907⟩,⟨Z557,Z1534,(R u127 (R u119 Z2843 119) 127),Z3983⟩,⟨Z791,(R u98 Z1938 98),Z3321,Z4063⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),Z3684,(R Z4161 u126 126)⟩⟩,⟨⟨Z400,(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3926⟩,⟨Z613,(R u98 Z1737 98),(R u61 Z2918 61),Z4009⟩,⟨(R Z824 u96 96),Z2014,Z3439,Z4085⟩,⟨Z1076,Z2233,Z3760,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
