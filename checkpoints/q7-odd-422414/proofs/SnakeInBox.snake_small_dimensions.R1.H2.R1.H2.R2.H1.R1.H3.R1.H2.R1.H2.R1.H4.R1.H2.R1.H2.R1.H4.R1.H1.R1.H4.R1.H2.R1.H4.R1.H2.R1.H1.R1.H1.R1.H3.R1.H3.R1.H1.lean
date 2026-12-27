import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2546947 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119858445107246) (lf 155655) (lf 155655)) (lf 1450033) (lf 5436465229) (lf 8121131061)) (node (lf 7674638256168252833928) (lf 30239992635415) (lf 12617996333166656897094) (lf 3490079)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 121510733389981) (lf 3342675)) (node (lf 3288670247) (lf 5973286983) (lf 8121032777) (lf 3359103))) (node (node (node (lf 1188989886728839174) (lf 113262180548666) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 106114751783081) (lf 1008921229322191048) (lf 1693419987324829752)) (node (lf 100615985488007) (lf 35737953558569) (lf 53332287348809) (lf 3408175)) (node (lf 53328528793617) (lf 4228243487) (lf 6376054815) (lf 3473761)) (node (lf 32438747504683) (lf 50033081294923) (lf 129758144512202) (lf 119856431841296))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 11289668611578937106450) (lf 120410953392339) (lf 778303)) (node (lf 50031738740763) (lf 33539064487963) (lf 51133398278171) (lf 3359035)) (node (lf 1008911880453079184) (lf 12953460897) (lf 15101304993) (lf 3391851)) (node (lf 129205167022219) (lf 129206509461643) (lf 7315726417) (lf 1884262))) (node (node (node (lf 13892837515) (lf 133055940280416) (lf 13892837515) (lf 13892837515)) (lf 7852236853) (lf 14564368595) (lf 3482023)) (node (lf 981886983818403978) (lf 1548349) (lf 53332555817037) (lf 3227973)) (node (lf 10847144907794660253702) (lf 12027664488512367419398) (lf 1612345848116297766) (lf 3506547)) (node (lf 12685025453) (lf 15906513101) (lf 1666395090623021106) (lf 100066161770526)))) (node (node (node (node (lf 1105927) (lf 133052584837166) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 53331750412305) (lf 136355885498580)) (node (lf 3422773267) (lf 11437260579116744491030) (lf 119311441748167) (lf 3227941)) (node (lf 10551960982613844549658) (lf 106115557138589) (lf 1008927827197329564) (lf 3211609)) (node (lf 7046832169) (lf 7047159881) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 1812045835) (lf 126456320278586) (lf 1812045835) (lf 1812045835)) (lf 106114751733905) (lf 1728595) (lf 16712016089)) (node (lf 100066162565254) (lf 66524816023593) (lf 66526963769417) (lf 3211569)) (node (lf 53330676293661) (lf 35738222010401) (lf 53332555800609) (lf 3162467)) (node (lf 58827831861259) (lf 50033081278475) (lf 1062978719843958954) (lf 133050571571216))) (node (node (node (lf 774704907479523466) (lf 133054732320846) (lf 774704907479523466) (lf 774704907479523466)) (lf 133602945179827) (lf 119861130461395) (lf 1843393)) (node (lf 87421711769739) (lf 11584834534455804051482) (lf 12765570287955624935450) (lf 3244349)) (node (lf 1417385) (lf 1679561) (lf 1859683) (lf 3285391)) (node (lf 1053944578930204810) (lf 1053962173263995018) (lf 202317388120144) (lf 86871887822876))) (node (node (node (lf 13892968583) (lf 136354877866086) (lf 13892968583) (lf 13892968583)) (lf 16443154611) (lf 14832836821) (lf 3178761)) (node (lf 51129237069837) (lf 4362575931) (lf 6241869901) (lf 3211591)) (node (lf 127005338443943) (lf 127008023060679) (lf 127008828350631) (lf 3252619)) (node (lf 8707709976289488486540) (lf 8707854109071898132620) (lf 133605898215603) (lf 117658348077086)))) (node (node (node (node (lf 4765048839) (lf 113261912113206) (lf 4765048839) (lf 4765048839)) (lf 4362477613) (lf 53331750363153) (lf 2039929)) (node (lf 1237015) (lf 101167352135846) (lf 118761685926086) (lf 3162407)) (node (lf 10805829787) (lf 4362592311) (lf 6510338139) (lf 3490139)) (node (lf 11342766217) (lf 15638012103) (lf 59930564976683) (lf 85771570872336))) (node (node (node (lf 1155211) (lf 113262583201856) (lf 1155211) (lf 1155211)) (lf 864788446778294416) (lf 63227623530515) (lf 7852630109)) (node (lf 1269787) (lf 136901614297269) (lf 123709622509769) (lf 3424567)) (node (lf 123705863954589) (lf 11806208975238779568160) (lf 12986944728738600517664) (lf 3408231)) (node (lf 102816082665643) (lf 12175328519691929477130) (lf 7315742797) (lf 1425454))) (node (node (node (lf 13892722827) (lf 128657222615126) (lf 13892722827) (lf 13892722827)) (lf 133053122248883) (lf 1744981) (lf 3195139)) (node (lf 120407060603019) (lf 103916399583387) (lf 120410684874907) (lf 3408193)) (node (lf 1368103) (lf 1630279) (lf 194621209395299) (lf 3457393)) (node (lf 7315234859) (lf 6241787981) (lf 1990771) (lf 113260167282716))) (node (node (lf 927837190414745734) (lf 12685058197) (lf 14832803989) (lf 3490065)) (node (lf 121506572230805) (lf 35738221977629) (lf 6510321741) (lf 3359055)) (node (lf 100617059360903) (lf 118211393151111) (lf 127558852591782) (lf 3449251)) (node (lf 1360121175547961386) (lf 1504253957957607498) (lf 133605831098546) (lf 128653464518686)))) (node (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (lf 4362477585) (lf 123709085573321) (lf 66527500640313)) (node (lf 30238650327047) (lf 100617260679318) (lf 118211594469526) (lf 3244331)) (node (lf 18144022470673) (lf 4228341807) (lf 6376087639) (lf 3318163)) (node (lf 15637881001) (lf 15638143177) (lf 1630362445917274154) (lf 102264245534736))) (node (node (node (lf 1400971) (lf 126456722931776) (lf 1400971) (lf 1400971)) (lf 63225878454323) (lf 63228026183699) (lf 208914994790492)) (node (lf 32437673615379) (lf 1116994424628740264) (lf 1117015867454570696) (lf 3211577)) (node (lf 106113677893777) (lf 12953559217) (lf 15101305049) (lf 3211625)) (node (lf 129205167038635) (lf 129207314784459) (lf 892973) (lf 1687630))) (node (node (node (lf 11745353873) (lf 133055537627226) (lf 11745353873) (lf 11745353873)) (lf 4094074931) (lf 6241853525) (lf 3293443)) (node (lf 120409073901723) (lf 103366643826842) (lf 120960977551514) (lf 3522881)) (node (lf 30239724199943) (lf 56630687899719) (lf 16242262243) (lf 3359091)) (node (lf 11879686315) (lf 14832738507) (lf 63228563054643) (lf 128653330300956))) (node (node (lf 10035389090458612408332) (lf 1499191) (lf 48934106587207) (lf 3359007)) (node (lf 8117288054694580748428) (lf 4094074909) (lf 123709890978005) (lf 3539279)) (node (lf 819750800968704134) (lf 1035941177416278150) (lf 7047274569) (lf 3391869)) (node (lf 11879702699) (lf 13893198023) (lf 66528306159669) (lf 102266258800686))))) (node (node (node (node (node (lf 141838208024582) (lf 123156980039726) (lf 141838208024582) (lf 141838208024582)) (lf 35737416622125) (lf 53331750412361) (lf 13724918087124272185396)) (node (lf 1812127763) (lf 11437260579666835947558) (lf 12617996333166656897046) (lf 3522847)) (node (lf 1302559) (lf 106115557187741) (lf 123709890928797) (lf 3424599)) (node (lf 3825541159) (lf 7047028807) (lf 8121032745) (lf 3383707))) (node (node (node (lf 109960827576454) (lf 117660227125306) (lf 109960827576454) (lf 109960827576454)) (lf 97318524493969) (lf 1008921229322190992) (lf 16712114393)) (node (lf 118208171532423) (lf 66524816023607) (lf 66526963769431) (lf 3457327)) (node (lf 53330676293663) (lf 1581121) (lf 6375989279) (lf 3490145)) (node (lf 58827831877675) (lf 58829174317131) (lf 129758144512170) (lf 123154966773776))) (node (node (node (lf 9887797121271134789642) (lf 123159127523406) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11289920813158069854226) (lf 133605092925651) (lf 25636356158)) (node (lf 50031738707987) (lf 33539064422427) (lf 51133398212635) (lf 3391803)) (node (lf 1008911880453062800) (lf 869298094524989600) (lf 15101272273) (lf 3457387)) (node (lf 837765199746654346) (lf 129207314768011) (lf 7315726385) (lf 1917034))) (node (node (node (lf 13892968587) (lf 136354475212896) (lf 13892968587) (lf 13892968587)) (lf 12416622771) (lf 14832804051) (lf 3514795)) (node (lf 1286173) (lf 35738222026805) (lf 6510321755) (lf 3260741)) (node (lf 10847144912192706764806) (lf 12027736550504451858438) (lf 1612345848116068390) (lf 3539315)) (node (lf 15906250925) (lf 15906611405) (lf 134706483716307) (lf 102265185058846)))) (node (node (node (node (lf 2617319431) (lf 136351119769646) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 5436465169) (lf 136355885498548)) (node (lf 5570256915) (lf 101717107957927) (lf 119311441748119) (lf 3260709)) (node (lf 10551960982613844549654) (lf 106115557073053) (lf 1008927827197264028) (lf 3359067)) (node (lf 7046897705) (lf 5973286921) (lf 136904835670185) (lf 3506559))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 797232803100295312) (lf 50033618231379) (lf 16712016057)) (node (lf 117658348609670) (lf 11511056563710617616424) (lf 12691900403601495457864) (lf 3162419)) (node (lf 53330676293649) (lf 35738221944865) (lf 53332555735073) (lf 3309923)) (node (lf 10994520702001000833034) (lf 58829979607051) (lf 129207784521898) (lf 136349106503696))) (node (node (node (lf 918828891648401546) (lf 136353267253326) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 133055269994707) (lf 16644833472)) (node (lf 102815008792731) (lf 11584834534455803985946) (lf 12765570287405265141786) (lf 3277117)) (node (lf 1482921) (lf 1745097) (lf 63229100089443) (lf 3375473)) (node (lf 1417261) (lf 1679437) (lf 202317388120112) (lf 100066027552796))) (node (node (node (lf 13892968607) (lf 133056611369066) (lf 13892968607) (lf 13892968607)) (lf 12685090997) (lf 16443449557) (lf 3211529)) (node (lf 51131384602653) (lf 4094124085) (lf 6241869853) (lf 3342663)) (node (lf 100616656707719) (lf 118210990497927) (lf 127558852821190) (lf 3375481)) (node (lf 1433647) (lf 1695823) (lf 134156727894226) (lf 119857371365406)))) (node (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 3288702993) (lf 6510223377) (lf 66528306077785)) (node (lf 30238650327059) (lf 101167352135830) (lf 972895731106496662) (lf 3211559)) (node (lf 10805829783) (lf 4362592303) (lf 6510338135) (lf 3244381)) (node (lf 15637749927) (lf 13490512009) (lf 58830516477995) (lf 86871082516496))) (node (node (node (lf 11476770955) (lf 117660629778496) (lf 11476770955) (lf 11476770955)) (lf 1466419) (lf 63228026216531) (lf 7852630077)) (node (lf 32437673631771) (lf 106115288719529) (lf 136904298930391) (lf 3473719)) (node (lf 106113677910161) (lf 11806208975238779502624) (lf 12986944728738600452128) (lf 3424615)) (node (lf 96218878664843) (lf 120410416455883) (lf 7315742765) (lf 1490998))) (node (node (node (lf 10671497351) (lf 123159932829786) (lf 10671497351) (lf 10671497351)) (lf 133053390684339) (lf 5973385299) (lf 3227907)) (node (lf 120409073885339) (lf 102816351084699) (lf 120960977617098) (lf 3440961)) (node (lf 30239724216359) (lf 47834058006599) (lf 133606435250403) (lf 3482023)) (node (lf 4094042157) (lf 7315529805) (lf 64329148555347) (lf 119857237147676))) (node (node (lf 927837191354318986) (lf 16443220149) (lf 16443416725) (lf 3522833)) (node (lf 121508719730843) (lf 4362575925) (lf 53332555702301) (lf 3440975)) (node (lf 127005875364007) (lf 127007486173319) (lf 127008761233574) (lf 3187075)) (node (lf 1360121175547961382) (lf 1504253957957607494) (lf 2007157) (lf 133051511095326)))) (node (node (node (node (lf 11208417415) (lf 128655075131446) (lf 11208417415) (lf 11208417415)) (lf 91880723694654925561987088) (lf 123709085573265) (lf 1693419988130267224)) (node (lf 47830836371463) (lf 1515577) (lf 1777753) (lf 3309867)) (node (lf 35736342749213) (lf 4228341791) (lf 6376087631) (lf 3375457)) (node (lf 15637749897) (lf 15638012041) (lf 1630361895557480490) (lf 105562780467216))) (node (node (node (lf 1663115) (lf 128655746220096) (lf 1663115) (lf 1663115)) (lf 32439284424723) (lf 12470404365078758055954) (lf 208914994790460)) (node (lf 50029859659795) (lf 1116998273120764072) (lf 1117015867454554312) (lf 3277113)) (node (lf 123705863938193) (lf 12953559201) (lf 123709890961569) (lf 3309929)) (node (lf 102816082649227) (lf 120410282221707) (lf 130307900154029) (lf 1753174))) (node (node (node (lf 13892837521) (lf 136354072559706) (lf 13892837521) (lf 13892837521)) (lf 7852171315) (lf 7852466261) (lf 3326211)) (node (lf 120409073868939) (lf 103366643761306) (lf 120410617757850) (lf 3547567)) (node (lf 56628540203047) (lf 56630687948871) (lf 1892455) (lf 3391859)) (node (lf 12684992683) (lf 15906480331) (lf 1666395641519816786) (lf 133051376877596))) (node (node (lf 10035389090458612408328) (lf 34638441930803) (lf 48934106587159) (lf 3408159)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 123709890977997) (lf 3244369)) (node (lf 1035923583082487942) (lf 1035945575462789254) (lf 7047274537) (lf 3416479)) (node (lf 11879702695) (lf 114363102478534) (lf 7852679253) (lf 105564793733166))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 3288719405) (lf 5436465225) (lf 136905641320661)) (node (lf 3422740499) (lf 11437260579666835947542) (lf 12617996333166656798742) (lf 3178789)) (node (lf 18144022454295) (lf 103916399665309) (lf 123709890863261) (lf 3473751)) (node (lf 2751782921) (lf 5973352521) (lf 13282196222757367775272) (lf 3408255))) (node (node (node (lf 109962438189190) (lf 119859250413626) (lf 109962438189190) (lf 109962438189190)) (lf 106114751783057) (lf 1008921229322158224) (lf 16712114361)) (node (lf 118209782210711) (lf 66524279136297) (lf 66526426882121) (lf 3506479)) (node (lf 35736342732817) (lf 35738356260913) (lf 1843297) (lf 3514795)) (node (lf 32438747488267) (lf 58829979623499) (lf 1062978719843958954) (lf 126453501706256))) (node (node (node (lf 86321394720907) (lf 126457662455886) (lf 86321394720907) (lf 86321394720907)) (lf 11289920815357093109778) (lf 133605361361107) (lf 2040033)) (node (lf 50031738707979) (lf 32439015923739) (lf 12765570287955625001034) (lf 3506491)) (node (lf 434221) (lf 630857) (lf 15101272225) (lf 3506539)) (node (lf 1053944579064430763) (lf 981897982156300426) (lf 7315529777) (lf 1982578))) (node (node (node (lf 11745353863) (lf 128658296356966) (lf 11745353863) (lf 11745353863)) (lf 12685058227) (lf 16443416787) (lf 3547567)) (node (lf 33537319477275) (lf 35738222026797) (lf 53332555816989) (lf 3293509)) (node (lf 100617059377319) (lf 118211393167559) (lf 1612345298024710182) (lf 3309941)) (node (lf 15906349229) (lf 14832738445) (lf 134706483716275) (lf 105563719991326)))) (node (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 4362477615) (lf 6510223437) (lf 134706416484532)) (node (lf 12080873621) (lf 101717107957911) (lf 119311441649815) (lf 3309861)) (node (lf 10551960982613777399830) (lf 864795044384964764) (lf 995415378645057692) (lf 3391835)) (node (lf 11879653543) (lf 14027399367) (lf 136355079848104) (lf 3539327))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 864788446912544912) (lf 63227757764691) (lf 136904835801273)) (node (lf 117659959279767) (lf 11511308765289750364200) (lf 123709622509781) (lf 3277107)) (node (lf 88521357631633) (lf 35737953509409) (lf 53332287299617) (lf 3342691)) (node (lf 10994736874783114616842) (lf 12175256455500821782538) (lf 1941613) (lf 1277980))) (node (node (node (lf 10671497355) (lf 119861129461846) (lf 10671497355) (lf 10671497355)) (lf 133603213631667) (lf 133055538430163) (lf 3162371)) (node (lf 120407194837147) (lf 11584834533905444192282) (lf 121510733439179) (lf 3350935)) (node (lf 1482925) (lf 1745101) (lf 194620672491619) (lf 3408241)) (node (lf 3288703019) (lf 5436448843) (lf 202317387923504) (lf 102265050841116))) (node (node (node (lf 783713206245867654) (lf 136355146301546) (lf 783713206245867654) (lf 783713206245867654)) (lf 12416622741) (lf 14564368533) (lf 3326221)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 6510321749) (lf 3244363)) (node (lf 127005875314855) (lf 127007083520135) (lf 127558852821158) (lf 3408249)) (node (lf 26941189349415) (lf 12322848423588720623686) (lf 134156727894194) (lf 123155906297886)))) (node (node (node (node (lf 1237127) (lf 119858981978166) (lf 1237127) (lf 1237127)) (lf 4362477609) (lf 101553310987325458780586000) (lf 66528306077753)) (node (lf 47830836371475) (lf 828762948696850582) (lf 118761685926038) (lf 3309863)) (node (lf 87971601793174) (lf 4362592287) (lf 6510338127) (lf 3293533)) (node (lf 12416589993) (lf 14564335817) (lf 1630362445917470794) (lf 95667175669776))) (node (node (node (lf 13624254603) (lf 119859653066816) (lf 13624254603) (lf 13624254603)) (lf 32439284441139) (lf 50033618214931) (lf 7852499005)) (node (lf 50029859676187) (lf 136902151184567) (lf 136903762043081) (lf 3506487)) (node (lf 123705863954577) (lf 11806208975238511067168) (lf 12986944728738332016672) (lf 3457383)) (node (lf 129204361732267) (lf 129206509478091) (lf 7315742765) (lf 1523770))) (node (node (node (lf 11745239175) (lf 126458467762266) (lf 11745239175) (lf 11745239175)) (lf 1482805) (lf 6241820755) (lf 3260675)) (node (lf 102815008776331) (lf 846779546229620890) (lf 990912328639266970) (lf 3473729)) (node (lf 56628003282983) (lf 56630151028807) (lf 15705358563) (lf 3506545)) (node (lf 7315267629) (lf 7315628109) (lf 64329148555315) (lf 123155772080156))) (node (node (lf 927837191354318982) (lf 16443154581) (lf 9003002018649834406036) (lf 3244315)) (node (lf 121508719763613) (lf 4362575917) (lf 6510321693) (lf 3457359)) (node (lf 127005338427527) (lf 127008023044231) (lf 1908841) (lf 3219847)) (node (lf 1360121175480811558) (lf 1504253957890457670) (lf 8121131123) (lf 136350046027806)))) (node (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 106114751783085) (lf 123709085556881) (lf 1693419988130267192)) (node (lf 47832447049751) (lf 35737953558581) (lf 53332287348821) (lf 3326251)) (node (lf 53328528793629) (lf 4228309039) (lf 6376087583) (lf 3408225)) (node (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 130307900137643) (lf 113259361976336))) (node (node (node (lf 11476885643) (lf 136352327729216) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 12470512451469814947858) (lf 208914994659388)) (node (lf 32437673615371) (lf 1531963) (lf 1794139) (lf 3309881)) (node (lf 1008894837821505680) (lf 12953526449) (lf 15101305041) (lf 3342697)) (node (lf 129205167055019) (lf 129207314800843) (lf 15906717868) (lf 1785946))) (node (node (node (lf 13892968593) (lf 126458870415456) (lf 13892968593) (lf 13892968593)) (lf 4094107701) (lf 7852499029) (lf 3350935)) (node (lf 837756402579759242) (lf 846779546229620890) (lf 1810525) (lf 3178821)) (node (lf 56628003266567) (lf 47834057990151) (lf 57731273482279) (lf 3424627)) (node (lf 11611234445) (lf 13758980237) (lf 1666395641519816754) (lf 136349911810076))) (node (node (lf 10805715081) (lf 31339772796967) (lf 48934106488855) (lf 3440927)) (node (lf 8117414157133615939724) (lf 95507501207548606221221916) (lf 123709890977949) (lf 3162451)) (node (lf 1035927981128999046) (lf 1646665) (lf 66527500755017) (lf 3473789)) (node (lf 11745452199) (lf 1712209) (lf 7852679221) (lf 113261375242286))))) (node (node (node (node (node (lf 1130630) (lf 128654538260526) (lf 1130630) (lf 1130630)) (lf 35737416622121) (lf 6510223439) (lf 136905641320629)) (node (lf 5570224147) (lf 11437260579666835849238) (lf 12617996332616565440534) (lf 3195173)) (node (lf 86441664369572614550798358) (lf 103916399599773) (lf 1008927827197329612) (lf 3490135)) (node (lf 3825606697) (lf 7047094345) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 106114751766673) (lf 1008921229187940496) (lf 136905641107641)) (node (lf 118209782145159) (lf 66524816023605) (lf 66526963769429) (lf 3522863)) (node (lf 53328528777233) (lf 35738222010417) (lf 53332555800657) (lf 3539297)) (node (lf 58827831894059) (lf 58829979639883) (lf 129758144315562) (lf 128652524994576))) (node (node (node (lf 112710479126669) (lf 128656685744206) (lf 112710479126669) (lf 112710479126669)) (lf 102816619602099) (lf 133605361377491) (lf 2040001)) (node (lf 85232590957988797898440714) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 3522875)) (node (lf 160532187676712) (lf 178126521466952) (lf 1013430876934635680) (lf 3539307)) (node (lf 1053937981860438154) (lf 1053955576194228362) (lf 7047094321) (lf 2031736))) (node (node (node (lf 13892837511) (lf 133056342933606) (lf 13892837511) (lf 13892837511)) (lf 12148170901) (lf 14295916693) (lf 3383707)) (node (lf 51129505521691) (lf 35738222026781) (lf 6241869909) (lf 3342661)) (node (lf 96218610196615) (lf 127007486189767) (lf 128108608643271) (lf 3342709)) (node (lf 15906218125) (lf 15906480269) (lf 134706483585203) (lf 113260301500446)))) (node (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 3288719377) (lf 6510223433) (lf 136355885252788)) (node (lf 14228553877) (lf 100617327796375) (lf 118211661586583) (lf 3326245)) (node (lf 88521357615255) (lf 4362592315) (lf 1008927826794610844) (lf 3473755)) (node (lf 12416524455) (lf 14564270279) (lf 1925227) (lf 1179664))) (node (node (node (lf 5033517067) (lf 136351925076026) (lf 5033517067) (lf 5033517067)) (lf 864788446912512144) (lf 63228026200147) (lf 1121530463204868280)) (node (lf 117659959222406) (lf 106115288719541) (lf 136903762043093) (lf 3359031)) (node (lf 106113677910173) (lf 11806208975238779568176) (lf 12986944728738600517712) (lf 3359079)) (node (lf 10994736881380184383498) (lf 12175328513094859710474) (lf 893035) (lf 1294366))) (node (node (node (lf 11745239179) (lf 123159664394326) (lf 11745239179) (lf 11745239179)) (lf 102266796671155) (lf 133055538446547) (lf 3187075)) (node (lf 102814874558603) (lf 103916399648939) (lf 121510733439131) (lf 3375425)) (node (lf 12081004712) (lf 14228750536) (lf 194621209362531) (lf 3441009)) (node (lf 4094009387) (lf 6241755211) (lf 202317119488048) (lf 105563585773596))) (node (node (node (lf 927828394321723526) (lf 136355683172466) (lf 927828394321723526) (lf 927828394321723526)) (lf 16443187381) (lf 16443482325) (lf 3457297)) (node (lf 121506840682651) (lf 4094124061) (lf 53332555767837) (lf 3342667)) (node (lf 127004935774343) (lf 127008023109831) (lf 1044962122311188646) (lf 3424633)) (node (lf 11142112670088899674150) (lf 12322848423588720623686) (lf 134156727763122) (lf 126454441230366)))) (node (node (node (node (lf 1368199) (lf 123157516910646) (lf 1368199) (lf 1368199)) (lf 3288670225) (lf 123709085573325) (lf 66528305946681)) (node (lf 47832446984211) (lf 101167352037526) (lf 118761685827734) (lf 3162411)) (node (lf 1318945) (lf 4228341815) (lf 6510338079) (lf 3342685)) (node (lf 15637815465) (lf 15638077641) (lf 1630362445917470762) (lf 100065222246416))) (node (node (node (lf 1269899) (lf 123158187999296) (lf 1269899) (lf 1269899)) (lf 63225610018867) (lf 63227757748243) (lf 7315628093)) (node (lf 50031738724379) (lf 136901614297257) (lf 1117015867454570708) (lf 3522871)) (node (lf 123708011454623) (lf 12953559225) (lf 12986944727638820388896) (lf 3539303)) (node (lf 102815948431499) (lf 113813212455051) (lf 893005) (lf 1572928))) (node (node (node (lf 13892722823) (lf 128657491050586) (lf 13892722823) (lf 13892722823)) (lf 3825639475) (lf 7852433491) (lf 3285391)) (node (lf 120407194820747) (lf 103366643826858) (lf 120960977617050) (lf 3506497)) (node (lf 56628540153895) (lf 43435608825863) (lf 16242229475) (lf 3539313)) (node (lf 7315365933) (lf 14027432139) (lf 64329148424243) (lf 126454307012636))) (node (node (lf 1187857) (lf 9002857885867424759956) (lf 1761367) (lf 3375389)) (node (lf 6936696433977169445004) (lf 4362575901) (lf 105180088500219139439820828) (lf 3490127)) (node (lf 127005875298439) (lf 963883583378350214) (lf 8121032807) (lf 3375485)) (node (lf 97318524510375) (lf 114912858300615) (lf 66528306159701) (lf 100067235512366)))) (node (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (lf 97318524526737) (lf 123709085524113) (lf 1693419988130136120)) (node (lf 47832446984199) (lf 66524279136309) (lf 66526426882133) (lf 3359023)) (node (lf 35736342749201) (lf 4228309023) (lf 6376054863) (lf 3440993)) (node (lf 1400875) (lf 1663051) (lf 129207851638955) (lf 117657408552976))) (node (node (node (lf 13624369291) (lf 117661569302606) (lf 13624369291) (lf 13624369291)) (lf 63225610002451) (lf 12470512453668838203410) (lf 208914457788476)) (node (lf 50029859659787) (lf 33539064487979) (lf 51133398278219) (lf 3326265)) (node (lf 1008911880453079196) (lf 12953526433) (lf 123709890896033) (lf 3359083)) (node (lf 129204361715851) (lf 120410416439435) (lf 15906472108) (lf 1835104))) (node (node (node (lf 11745353867) (lf 128657893703776) (lf 11745353867) (lf 11745353867)) (lf 7852204085) (lf 7852433429) (lf 3449251)) (node (lf 981871590655615114) (lf 102816283967642) (lf 53332555817045) (lf 3195205)) (node (lf 56628540137479) (lf 56630151012359) (lf 1612345848116297798) (lf 3473779)) (node (lf 15906218155) (lf 14832771277) (lf 1666395641519685682) (lf 95668115193886))) (node (node (lf 11879587985) (lf 31339772796951) (lf 47834326425623) (lf 3473695)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 121510733455517) (lf 3293523)) (node (lf 1384489) (lf 5436416071) (lf 66527500754985) (lf 3539325)) (node (lf 96768768688294) (lf 53331750412365) (lf 8121131093) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200e3d1820f1005 0x21c610782190ff5 0x21c43ca820d0f35 0x101c28a83ec8f2b) (w 0x21ce1ca834e90e3 0x1b3c43ac7830e5d 0x19e63c1867890ef 0x15dc43148798d9e)) (q (w 0x15dc3e0487b90ba 0x21fe3c186ce90fb 0x1b62440c039000d 0x198c36b46d98cca) (w 0xb62441c681066a 0x1dc43b748858162 0x1d3a444c6d3110f 0x1a445c76f0ee2))) (q (q (w 0x304413488d802a 0x22461ca84ba911f 0x1a7a449c5530ad5 0x225e3b588958f06) (w 0x226618983110fed 0x1dbe3b787710e3d 0x15dc30d489b8a6a 0x21540608828913b)) (q (w 0x228633c871a913f 0x1e2c32148a38216 0x229e3408663114b 0x1e0432148a98216) (w 0x1e0c38d48ab8cce 0x22be3c18780915b 0x22ce32188b18e36 0x1e0c36048b58a6a)))) (q (q (q (w 0x1e9245bc71b0d83 0x104c3c948b98826 0x22f633087349177 0x22be32188af0ed5) (w 0x21fc34f48bf913a 0x23061de84d28d3f 0x1632461c3970b19 0xec00348c58326)) (q (w 0x23263c1874a918f 0xe42d348cb8f02 0x199434148cd8782 0x1e3406081090d07) (w 0x1c9433848cf8c86 0x7ba468c7550ce3 0x93414948d382b6 0x235e44a874a91ab))) (q (q (w 0xcd246cc24d05ad 0x22bc30f48db841a 0x1a8c3a9867e91bb 0x238602d879891bf) (w 0x1f92471c0910525 0x422472c80f063e 0xdc26c48e78182 0x66414848e9877e)) (q (w 0x7c2475c16d0ae2 0x1f7c3f188ed834e 0x48c08f87a291df 0x23ce30c85ce91e3) (w 0x1aaa47ac1750ae1 0x90c34286ab8ee6 0xa8c14148f7828e 0x125423585ea91f3))))) (q (q (q (q (w 0xba419748fb8886 0x23fe137860e91fb 0x240630082eb0c75 0x240e10485830b95) (w 0x24161c68395092d 0x158c2e488c90e5d 0x172a397c5af0aee 0x16bc2bb86211116)) (q (w 0x241e01d85a69193 0x93a442c2e11109 0x1a2c0a3490984c6 0x1da4370490b8cae) (w 0x13dc1a387130dc3 0x24360b9856c8e27 0xc5419988790215 0x195c3718346921f))) (q (q (w 0x24460dd80068dc7 0x1dec38e491385b6 0x199c3bb49158ef2 0x24661878332922f) (w 0x1b5c48dc7250e45 0x1bd63a986f48daf 0x1a9437bc7250ded 0x197e32f86b08d4b)) (q (w 0x1b42358c8a10a65 0x1faa48ec7790ef6 0x344003491f8a32 0x248e06780069243) (w 0x1c6c492c7830e15 0x24a633186c4924f 0x19ec495c77b0d85 0x24a64948710925b)))) (q (q (q (w 0x24be49189211049 0x1a498c9250eed 0x197437349338192 0xd3a49ac68f068e) (w 0xdbc1fd49378832 0x24de27d89369273 0x12423c3c7870c85 0x147c426493b888e)) (q (w 0x1984351493d8a36 0x25060308006927f 0x20fa4a1c417069d 0x1fa24a2c7e70a42) (w 0x25164a285230a3e 0x1aba4a3c0d7000d 0x222430f46af8f06 0x1abe35786ce9113))) (q (q (w 0x1ad24a4c2330591 0x1dc438146b58cc6 0xa224a5c67d0e07 0x1e2235ac6810d6a) (w 0x1a8e32186a30ea6 0x1994353494d83e6 0x253e0b982988d4f 0x205c40984a31039)) (q (w 0x25463bd87789027 0x218a340c6630d01 0x254e40b88370546 0x51c35c87750d0d) (w 0x198c39185328d73 0x255610e814e8cc7 0x1a2c12286570d59 0x195e36e8346848b)))))) (q (q (q (q (q (w 0x19760a3865d0d1d 0x1362345c037000d 0xc443f0468f877e 0x2556110895492af) (w 0xb5a343c687028d 0xb7a4acc2d9007a 0x225438d495b8072 0xcca4afc1f312bb)) (q (w 0x35400349618dae 0x259618e87fa92c7 0x1f124b3c1bd0b4d 0x245429b4969849a) (w 0x25b61df800692d7 0x1bc24b7c5530b45 0x25c638d86f18f06 0x1dec386497387e6))) (q (q (w 0x25d62a985f08e1b 0x1c124bbc6f50cfd 0x1c162428563117a 0x25e63ef85210ffd) (w 0x1b61fd803b00d9 0x1fe63ef831b0ff1 0x1fe419083190fc5 0x1ff429187de8ff3)) (q (w 0x247e48f87e892f7 0x247c290851d1099 0x25f61df84d2923f 0x21524bfc1730ae1) (w 0x1e024c0c8670866 0x21fe321833310fe 0x15dc41e498385ee 0xbdc3ec49858c8a)))) (q (q (q (w 0x1f9418987de930f 0xc5419087fa9313 0x147442d47fb9312 0x15dc2b149898fea) (w 0x1fd4291884a9317 0xc54441810a931b 0x1ae635c82ac931f 0x1fcc4c8c54b0fe1)) (q (w 0x26562a5885e9327 0x265e3ea80b510a5 0xc840f988df0215 0x1e2e392878a9333) (w 0x266e17f824705ad 0x214a4cec6610ea1 0x16fa4cfc7d509d6 0x1e0c39f49a187c2))) (q (q (w 0xb2a4d2c76b1347 0xae24d3c2ef034e 0xb5a4d4c149029a 0x1dc43ae49ab84a2) (w 0x1e0e3c187588ebb 0x135c26d83d9078d 0x26be0338006935b 0x18f44d8c91d0661)) (q (w 0x20540ad88549367 0x26de28b87ae936b 0x1d2a4dcc9a30eed 0x245c3ac49bb8f06) (w 0x1efa48bc63d0eb3 0x19c4a049b7936e 0x26fe3b58620937b 0xb624e0c0a3000d))))) (q (q (q (q (w 0x71a4e1c26304d6 0x271616c82df03b6 0x1a144e3c7730c99 0x1f8a4e4c1470006) (w 0x1a470c82111c2 0x17d43fa49cb80ae 0x1d6e3bd875a939b 0x1daa4e7c06b0f61)) (q (w 0x69c0fa49d18f06 0x21b4151883a93a7 0x7c434f833293ab 0x193c326800293af) (w 0x193e05080068c9b 0x1cfe333873f0b2d 0x177a4ecc9510e99 0x1dec35049db8bea))) (q (q (w 0x118c28746c38d86 0x277615187c68a1f 0x277e41781a71015 0x124a4f0c26504a1) (w 0x1a40e149e386a2 0x248601c80d31242 0x18f2332c6650d8d 0x56c2b246c78bea)) (q (w 0x279e174883093cb 0x18e2360c6c10eed 0x198435949e989ea 0xf401f85aa8d67) (w 0xe401d85aa93d7 0x27be151833493db 0x1b524f8c5770c41 0x173a330c7510cc2)))) (q (q (q (w 0xa8c3f247518826 0x27d6032800693e7 0xa124fbc0390385 0xe72357c3310d5e) (w 0x1d4c3a149f98aea 0x1ace359873493f7 0x1d0239ac23d0591 0x99412747418ef6)) (q (w 0x27fe33282c693fb 0x1bf246bc8d703e1 0x45237ec6dd0ee6 0x14843d74137826e) (w 0x24de27c89369403 0x17b2501c5af0c7d 0xe3c1bc4a058c1e 0x282624c8495140f))) (q (q (w 0x282e2588365092d 0x1732506c44709b5 0x1dc43994a0f8b5e 0x1dc612982928e67) (w 0x1f3a508c4fb069d 0x11a41a74a1385de 0x285e1b283fa942b 0xd3a50cc14d0461)) (q (w 0x28762568a1b8962 0xa6250fc3710931 0x151408a4a218466 0x28960a482ba9447) (w 0x17d430f89d10bbd 0x289e50e849693a3 0x2842514c463069d 0x5241164a2b89f2))))))) (q (q (q (q (q (q (w 0x8cc16f422d845e 0x20e42a5883a845f 0xbbc48b85de945b 0xfdc2484917847a) (w 0x158c359828687ef 0x28be4fd85988d67 0x5ea4a1c4191285 0xa64518c293031e)) (q (w 0x1ee428d87bc9467 0x199c3bb863e946b 0xc4e386dc8ccf 0x8ec4e449c7868e) (w 0x9cc3074a37846a 0x28ee12682989473 0x24f44208519107d 0x28f628c87bc927b))) (q (q (w 0x1eea51fc41f069d 0xb7a520c7b90a3e 0xc0416d4a43849a 0x24d649a8146948b) (w 0x1f02523ca3d0f75 0xe3c1bb4a4982b6 0x25864b085309497 0x1426284834d0a15)) (q (w 0x1d52285c4130a69 0x63c0a74a4d8e4a 0x29462238494949f 0x135c529c46f0bd5) (w 0x5c0034a55888a 0xfea52cc03714af 0x9140a34a5b877a 0x29760538006848b)))) (q (q (q (w 0x14c252fc46b0c1d 0x135a530c1071142 0x17c2531c4db07b2 0x17d446e4a65849a) (w 0x22ce459853094cf 0x1314534c70d0f09 0x14442718a6b8c86 0xe841d489c694db)) (q (w 0xe5c1c6857094df 0x134c01f83c694e3 0xbdc1984a7389ae 0x2226444833094eb) (w 0x199e26286670e15 0x41a385c5af0b29 0x1bea53bc0c10636 0x105620a83470dc2))) (q (q (w 0x1b861d380b50991 0x13143a187530e1d 0x53a37dc3a70b36 0x5d40b480070366) (w 0x9a413982d68e87 0xc6c059810694f3 0x226e44d862094f7 0x29f61a784410789)) (q (w 0x29fe3c781190f59 0x9604080130049 0x1322540c36f0931 0x19241864a8389c6) (w 0x131c4938530950b 0x1c8e5268722950f 0x17b2526c2150b95 0x1c242554a89849a))))) (q (q (q (q (w 0x12ae1a386df0eea 0x1c262bc840f0b91 0x17ba526c5831499 0x25c41f64a8b8466) (w 0x98c2f74a8d8a6a 0xb8416d4a8f84de 0x2a4e20385c89523 0x14d254ac1c11485)) (q (w 0x1e2c3834a978806 0x2a66242878b8c86 0x70a54dc7850c85 0x13d44594a9d83be) (w 0x2a8627188b2953f 0x1de63bc877b0f09 0x1e1631c877b8c86 0x18ea373c6e7068d))) (q (q (w 0xc7c3fb4aa38eee 0x2a9648e863e8fef 0x2a9e2df81df0b55 0x1e063c088ad0a5d) (w 0x18fa383c7250e0d 0x2a623bcc6430ef2 0x1e32456c09d063e 0x190c1668a998cca)) (q (w 0x2aa61e08006859b 0x1e3435bc6db0d6d 0x1252555c643050a 0xfea556c491003a) (w 0x5450f4aaf8032 0x2ace17782c89563 0x124255ac14d0b7d 0xdea55bcaad06f2)))) (q (q (q (w 0x17321bdc3fb155e 0x6c0bd4ab9880e 0x2af614882931577 0xa44149814b1575) (w 0x41a55dc8ff0c1e 0x232c3214abf813a 0x1ca43b986dc9197 0xadc0a746dd868e)) (q (w 0x2b0e2bb855e9583 0xa42562c195052d 0x5b42b64ac78566 0x17b2565c5891593) (w 0xdda566c6070492 0x15ac567c56d003e 0x2b4e1b9857295a3 0x23162b588c50ae5))) (q (q (w 0x134a313c6270525 0x132256ac3b909f6 0x1b941a34ad78182 0x2b6628e86428dcb) (w 0x183a56dc5490bd5 0x2b762f585f104d2 0x180a3b7c76f0c35 0x1e043214adf8eca)) (q (w 0x10d42158a6e8f03 0x1bf637e834695c3 0x1c424b9c9730a69 0x36c26d47118e4a) (w 0x2a6654c86428e4b 0xa12571c0050789 0x12b455b4ae5813a 0x168402083c495cf)))))) (q (q (q (q (q (w 0x2a641644ae98b46 0x1fde3fb87de9533 0x138c56c88b10a65 0x2b6605884c69163) (w 0x29a63218a69098d 0xfb2575c30305b1 0x76c0e14aed86b6 0xdbc2484aef859e)) (q (w 0x2bce0a8856095e3 0xfca57ac0370229 0x19244c24af786a2 0x2be61918794930b) (w 0x29da57dc46f1471 0x14445414a778a3a 0x23f618788fc9507 0x2afa47cc31111f1))) (q (q (w 0x1fe44774abf863e 0x23be28a8a8c8ff3 0x2a1a546c5111541 0x145c4584a878a22) (w 0x196632c80029163 0xa32dc65b0005 0x194c00146518ca2 0xe32a80028ca7)) (q (w 0x51a32ac685028d 0x1a340a346858d12 0xd1e36f8346828f 0x190a344c78d0c85) (w 0x1d4c33746438f12 0x19ce36d86728cdf 0x1a42346c7730e51 0x1dcc34b46918ee6)))) (q (q (q (w 0x19463ba86508d2f 0xd1a343c7750d0d 0x1da432943478eea 0x1a163b486848ca7) (w 0x1bfa001c7490005 0x1c6438a46db8e32 0x196638c86588dbf 0x19b2372c7190dc9)) (q (w 0x1b3434e466d8d9a 0x1afe36686be8d3b 0x2afa32dc6cd0cb5 0xc644d346cd8a42) (w 0x1c5629088ac8dff 0x1c66252849f0dc9 0xfea13bc277029d 0x1bd41fa472986a2))) (q (q (w 0xe9c57647498c86 0x1da605b8ab28ea7 0x172c31d83270c39 0x22ac4ce89510ed6) (w 0xa623b9c6431536 0x7840a74775802e 0x1e3617383308f13 0x2ba456c3851269)) (q (w 0xf40e349a7802a 0x2ace45586ce9543 0x173255fc8cb0b99 0xeec26c4aed8cc2) (w 0x2bfe10a814695fb 0x17c2529c46314a5 0xf22580c5ed08ca 0x2c0e1fd83c98076))))) (q (q (q (q (w 0x196a582c9fb0c85 0x2c1e085809b012a 0x271a584c2f50cb9 0x1a585c35d06a6) (w 0xc407c4b0d82ee 0x1c3454d4b0f8192 0x2b6e2148ada9623 0x23a589c99d0b99)) (q (w 0x9c607c80fd04e2 0x71a58ac65b0e59 0x2bb41994b178072 0x2c66559833495db) (w 0x24d258dc4290bdd 0x16bc3bc4b1d8346 0x2afe2d78abe8ef3 0x135a58fc375000d))) (q (q (w 0x1262590c0b10852 0x1a040834b2386ea 0xd7c1f94b25914a 0x10e621c8a6e964f) (w 0x18f2398c9510e61 0x2442434b298eee 0x16bc1d386669657 0x2cb655983308ccf)) (q (w 0x16fa597c227029d 0x2a9c2d04b3183be 0x2cd604884969667 0x14c59bc04d000d) (w 0x2cee11988e29673 0x2cf61ae835314dd 0x153259fc6e50e75 0x26943854b15962a)))) (q (q (q (w 0x26962fa854b113a 0x1a5a0c3731189 0x2d0e2688037155e 0x2d162dc85b71269) (w 0x17225a3c8cb0b91 0xef45994b498b5e 0x2d2e21484949667 0x2d3619a86610b9d)) (q (w 0x2d3e05a84eb098d 0x10f25a8c0190931 0xe9c535443d8dfa 0x29ae20387808dfb) (w 0x17825a9c65b0dd5 0x10a42624b558a92 0x2d661a684ba96af 0x160c2e781870c39))) (q (q (w 0x2d762d7863896b7 0x13141a884290921 0x11342484b5f90e2 0x2d8e2a485dc96c3) (w 0x15aa5b2c54d0bb9 0x154c56e4b6786d2 0x2dae2ff863896d3 0x15c25b6c5530b41)) (q (w 0xf3c1f64b6f86d2 0x1cac2a64b7187a2 0x2c8e0538b2296e7 0x2dd61ea83cf0b29) (w 0x124239ec65d0e79 0x17d45ae4b7786d2 0x2dee0688a0c96f3 0x5825bec3c309b1)))))))) (q (q (q (q (q (q (q (w 0x17cc2f646958d2a 0x1c4a38b7c96ff 0x15cc1c8856c9703 0x1a5632c86949707) (w 0x154c5b683d915d1 0x2e1e1ba8496970b 0xb7c4f0c9e105b5 0x2e2e1b5834e9713)) (q (w 0x41a5acc34916b1 0x1b3c19a46b18d62 0x2e3e06782da971b 0x2c44a44b918382) (w 0x23f25c9c4d70bde 0x24625cac2150552 0x2d5a559c2e91566 0x26c5374b57873e))) (q (q (w 0x2e661ad8480972f 0xcba5cdc6170c79 0x17fc5a282a9042a 0x2e7631f863d0c02) (w 0x16ac2d081b90b7d 0x2e862db85c8973f 0xda45b04ba38802 0x2445a54ba58696)) (q (w 0x2e9e2a685da9697 0x293a5d4c3c709b1 0x9341484a4f84d6 0x2dfe2a48b7e9757) (w 0x135c08a84291655 0x140427f834e9657 0x16ac1f18b30975b 0x1a640d64b318b42)))) (q (q (q (w 0x2e1a0d6c1cd0d0a 0xdac24b46998146 0x198e33188a4975f 0x18fa59fcb3f0b09) (w 0x13d41778533122a 0x119e2338270922b 0x15b42b5801f02f1 0xa5c13182529763)) (q (w 0x2840bb8bb38532 0x2bde57b8496976b 0x2ede21b8095090d 0x12d625a84af069d) (w 0x16ac2dd803d0385 0x161c5b34bb98b42 0x2eee0538b8696cf 0x2ef6276849d0a5d))) (q (q (w 0x21ce23483df10e5 0xcc25dfc44b09a5 0xba448c4bc185d2 0x2f162e2863e9787) (w 0xfca5e3c65b0ddd 0x1a5c0d54bc986b6 0x1d742ed4bcb8caa 0x15d42b54bcd8f0e)) (q (w 0x10e62178438979f 0x5b45e8c247029d 0x1e2c2198b9897a7 0x189e31385ec8f17) (w 0x2d7a5ccc48b0525 0x134a5afc6f1124a 0xd3a5eac3e307b6 0x93416c4bd787be))))) (q (q (q (q (w 0x2f6e2038b4897b3 0x2f76303824b0bdd 0xec25efc8bd0abd 0x11242f54bc7978e) (w 0x2f8e1268abc97c3 0x2a25f2c55316cd 0xd345df4be7800a 0x15aa5f4cb331662)) (q (w 0xe3c1bd4beb86de 0x1184460437b87f6 0xd442a5855e97db 0xdc400a849697df) (w 0x2fce028800697e3 0xa6c3174bf580ae 0x2fa25fcc5f317ef 0x9cc16c4be9877a))) (q (q (w 0x2fee39185cc84e7 0x2d825fecbad09b1 0x2fb25b0c34b06ca 0x2d0c26c4bed88d2) (w 0xd825a1c3bd1182 0x15841a380110dd2 0x84410a865c8dd3 0x15fc0ab856097ff)) (q (w 0x300604e810a8aff 0x1a601c25711ed 0x1b9456f4c0581b6 0x301e1ec8a1495bf) (w 0x3026130845b15bd 0x181622186050bd5 0x302631f8c090c71 0x24e2605c3b507f5)))) (q (q (q (w 0xf6451443c98792 0x172439185349453 0x1abe11e86ae981b 0x15c2569c17715a5) (w 0x1132607c17706e6 0xe644624c1188c2 0x1dbc29a4c138ad6 0x305638387608edf)) (q (w 0x14d431085c70669 0x22ac48d88870d9e 0x173a60bc8a50f0e 0x104c2858c198e46) (w 0x307621984829837 0xa4260fc4330901 0x19941654c218466 0x309617f814e9847))) (q (q (w 0x309e2098bfb0a15 0x1774218827b0481 0x1cb4355854d0bb6 0x9065a2865d0caa) (w 0x2d1213dc37d1689 0x12a218c6010bfe 0x1604120404b87ba 0xbec17c82ef0b06)) (q (w 0x18e430f861b113a 0x1e0c2fa863d16f2 0x221c38e89510e36 0x2dc26342418e3e) (w 0x1aae2a988c485f7 0x1a55acab50c1d 0x288c24b4c298036 0x25ca511c0150032)))))) (q (q (q (q (q (w 0x125424c849b06a2 0x6f416f49738a2a 0x30b62a985aa9857 0x2d12617c2ef0c7d) (w 0x2f0a618c5810b06 0x70416f4aa5954a 0x19863308a0e9867 0x53a34fc69f03e1)) (q (w 0x196a61ac307060a 0xcc261bc0b9017a 0x18f261cc2a705e6 0x30ee179833104be) (w 0x30f610182070ca9 0x30fe05d80bf0cb1 0x31062828503069d 0x310e16d826505bd))) (q (q (w 0x311628282f70f95 0x2f3a623c0d305b5 0x11842f54bcf8a92 0xc2c0a74c4988d6) (w 0xb6a626c3091897 0x154c6244c4f837a 0x314e034800698a3 0x11842244c5580c6)) (q (w 0x28462348a1098af 0x249e29889270989 0xf1262cc24b05ad 0x16ac62dc5a307b6) (w 0x317e4b883f098bb 0x12de25b834b0971 0x2040cd839b0049 0x2db42a98aa68337)))) (q (q (q (w 0x92c30385ec8973 0x2a9e30986388c0f 0x1c2a630c019092d 0x5a40ff4adb95b6) (w 0x30961808c2498c7 0x319605a851d0211 0x280a633c1270f91 0x31a617786ff0d82)) (q (w 0xfec439803709a9 0x25ac5014c6b877e 0x8f42ee496b8826 0x1bb634286ec98db) (w 0x125a637c5ad0b99 0x1a9c0f84c719852 0x283c0d388d698e7 0xd3c23484d691af))) (q (q (w 0x31de132830c98eb 0x304424b4c7983c2 0x13642318bd698f7 0x9a41274bd789b6) (w 0x53a63ec5f10bd6 0x16d431d4c7f83be 0x320e22385f09903 0x111c2f582690be1)) (q (w 0x321e0e789c8990b 0x111c642824f0be1 0x31d65318c74849f 0x322610c86611785) (w 0x136a645c173052d 0x64c0bc4c8d891e 0x125a647c56b0ae6 0x32461b88a1f08c2))))) (q (q (q (q (w 0x942649c5490b35 0x325616d82df05fe 0xb1a64bc3e30b7d 0x1682361c1f10d86) (w 0x15c254ec5ab153a 0xdbc2b94c998732 0x32761b4834e9937 0x26da64fc36f191d)) (q (w 0x1efc28a87b9137a 0x52c0c78770936f 0x14da3b8cbb302f6 0x1e6229bca0f0e46) (w 0x16b42d34ca1841e 0x32962d685a89947 0x7ba653c75b0bbd 0x8f41414ca98d4e))) (q (q (w 0x32b61b785709957 0x32be1cc8391092d 0x126424a8019140d 0x32c60f285be940f) (w 0x32ce3b880171765 0x32d600b80190ae5 0x1b0a65bc369092d 0x118c26c46c38c82)) (q (w 0x272265cc7250896 0x136265dc1a1034a 0x32f65998b311772 0x7bc16381511841) (w 0xa5a65fc6a70cca 0x118c2254cc18c9e 0x33160ad885c9987 0xc5c11a82eb058d)))) (q (q (q (w 0x331e1b38c98862f 0x53a510c1511441 0x1a4c0b141e983d2 0x152c2ee41638ca2) (w 0x168c1ed85aa9993 0x333620585ce9997 0x203a351c6a303e9 0x303244cc89912ca)) (q (w 0xc743f04965880e 0x56c4a64c0d8642 0x33166628816929b 0x14d2667c31d0f65) (w 0x120a62fc40718be 0xbdc3ea4cd1813a 0x1f94090879a99a7 0x13ec26c4cd5906e))) (q (q (w 0x32c08a4cd78772 0x336e27187bc99b3 0xfc266ec4130f1d 0x8344184cdf880e) (w 0x168c65882da99c3 0x27fc3444cb19996 0x1a6a671c2e913ff 0x339e0d58ce58cb2)) (q (w 0x7fa3b0c91b0ec1 0x30343fb4a5994b2 0x303606a82da8fef 0x6c4674ca5905b5) (w 0xc544ab4ceb829e 0x1a342a848e591ca 0x33b60d8814e92af 0x23fe2f68b0111fd))))))) (q (q (q (q (q (q (w 0xdda677c05f13e9 0xe4c2b843779706 0x154c2b943938736 0x20e41ad88328737) (w 0x33ce2a9856c99e3 0x7fa135c26b05ad 0x15ca0cac195031e 0x118c2244cf586a2)) (q (w 0x9ae131826a99ef 0x38267ccb23140d 0xc643da4cfb888e 0xabc0a74cfd8f62) (w 0x340602f800699ff 0x1943d84cfd99fa 0x33f43da83191a07 0x1974396854e99fb))) (q (q (w 0xfb61d383ec9a0b 0x1eda683c1710531 0x342e3d88d098626 0x31ec67c4d0d99de) (w 0x36400380670032 0x36416d4cf981aa 0x34463c185de9a1f 0x344e400831d1029)) (q (w 0x1ec267fc2b319fd 0xcfc6864ccf999e 0x138c27a87d29a2b 0x34662fa88489a2f) (w 0x1ea268dc5f510d5 0xe416d4d1d8bea 0x333a690c0d51a3f 0x125c230844d1476)))) (q (q (q (w 0x5c00c8cef0932 0x3454051811501b2 0x2946674d2399fa 0x349600380d5022a) (w 0x3492693cc4915b9 0x33f468a8cef1a46 0x34561ad881099fb 0x2232691c54b1031)) (q (w 0xec5064d259a42 0x309e2d78c269a53 0x1eba695c065199d 0x34be3d98d2d863e) (w 0x34046674d2b9a56 0x1eba667cd2b1a5e 0x6f462e4d2b99de 0x2c6e2f98b1a98bb))) (q (q (w 0x1432698c195029d 0x267a699c3490696 0x16bc3f8499f9a2e 0x125455680a89a6b) (w 0x34e602780069a6f 0x107451f4d3b80aa 0xf841cb8420947f 0x9741e888ac872f)) (q (w 0x18e42e481d3030e 0x1362210c5cb0c76 0x1682456c3c301a2 0x8269ec5a30082) (w 0x1092005c38b0016 0x14ca010c4230692 0xe40e44423880e 0x172a0e4c149032a))))) (q (q (q (q (w 0x34fe10684258aee 0x132201fc03f01b9 0x34c26b4d41874e 0x2d1e2d78b469a87) (w 0x18b40cc83990b19 0x35160d385968c5b 0x224a6a3c4e30fd5 0x15b26a4c399071e)) (q (w 0xf0c0034d4b8b12 0x353e35281f29a9b 0x1efa6a8c055000d 0x35563e38d538946) (w 0x1d2c2e44d578f76 0x1d663ac863a9ab3 0x356e2488391156d 0x7fa398c7310ac1))) (q (q (w 0x1bb41d74d5d8072 0x1bb61298290875f 0x34aa6afc6490f6d 0x358618c87b10636) (w 0x17826b1c1bf120d 0x30562198c1d182a 0x359626e84d7133d 0x1fb259fc353167d)) (q (w 0x23c647887930256 0x3f26b3c4071021 0x12c450843dd87ba 0x315e2458c569423) (w 0x1eca01ac0350095 0x23c466a404b8622 0x33566a987ba91e3 0x2b5a005c1850015)))) (q (q (q (w 0x148466841858a3a 0x307628c8c1c95af 0x1b82668c0a71a0d 0x146c3a946e18a36) (w 0x2d3e28e8b4e8ea7 0x2ef2683c5230211 0x147447345138a26 0x2ede2908bb6977b)) (q (w 0x2592600c5211801 0x146c3c549658a2a 0x2cfe1ad8b3e8f17 0x275a37dc51b0df5) (w 0xc3c55949d78626 0xc3e1878ce29567 0x1d22583c521160d 0xc6465f4ce38a46))) (q (q (w 0x32fe2918bc88633 0x1ce039800500e9 0x307a03ac31b1779 0xc7c600431b8a32) (w 0x300628a8cde977b 0x317a211c5150845 0x14545354c1f8a2a 0x1bf628d86fc94d7)) (q (w 0x2d42502cb011409 0x5c45d94b51802a 0x337e26e84d698bf 0x2b3e4498553159d) (w 0x24d26a9c54b0ac1 0x10243e84d698b62 0xd6c2b14d6b8f22 0x35be39685509adb)))))) (q (q (q (q (q (w 0x125a6b8c30b19fd 0xac45604d7386f2 0x1c744a88a029583 0x35de2d785969aeb) (w 0x1632382c6410e09 0x25fa6bcc56d1706 0xfca6bdc57506a2 0x1a2c08a4d7d880e)) (q (w 0x36062f485569aff 0x360e2e483590861 0x168c2d080410385 0x1cf639e85849b0b) (w 0x1a0bdc17b052d 0x36266608d8782e2 0x362e3d1840b1085 0x16fa6c6c063000d))) (q (q (w 0x21b26c7c5a31996 0x15ca6c8c8650aee 0x2674637437786ee 0x15642f484da98df) (w 0x214c60e884e9b27 0x36561d3859a909f 0x1ba6cbcd5d000d 0x35843da406f806e)) (q (w 0x266c55082d89b33 0x1eba4cdc2ff029a 0x93447f4d9b8642 0x28140b685549b3b) (w 0x36862828a1c9b3f 0x16bc2a587310c75 0x368e00e80aa8e63 0x1832468c8d100f5)))) (q (q (q (w 0x26ec2e5446588ca 0x26ee2a585770bba 0xbf26d2c1cf1795 0x1322342c6850d92) (w 0x15dc30e46c9873e 0x36a60de8ce89b4f 0x2ab26d5c4470bd5 0x35d42114dad888e)) (q (w 0x36be06984d89aeb 0x283a6d8c3c30e49 0x2f424ecca0313b2 0x36ce16f82db060e) (w 0xb56182824705a9 0x36d6113822917a1 0xa4a6dbc2410a61 0x36e61268bab0036))) (q (q (w 0x6c0b58bd10525 0x36f65ff86e69b77 0x28526dfc0150d15 0x285624a8499071e) (w 0x15c26e0ccd1000d 0xa5a6e1c55506ea 0x18326e2c017002a 0xb7a306c24d048e)) (q (w 0x33c16a4dc7806e 0x37260b6814e85ab 0x1cc26e5cdc5000d 0x1772398c5f50aee) (w 0x78c2d14dcd8eb6 0x83c3c94dcf9b1e 0x374e1cf84da9ba3 0x337a6eac1730521))))) (q (q (q (q (w 0x2f4c14b4cdf8852 0x1dec3634bd38526 0x131c58d863c9baf 0x22ac38887771637) (w 0x15dc2b04dd9914a 0x8846314ddb9326 0x377e1ad87e69bbb 0x186a594c8ab1651)) (q (w 0x37865a28c31094a 0xa126f1c0a51915 0x1d642ee4de5847a 0x34c61358d308eb3) (w 0x2832139c2731511 0x2bc26f3c03d0082 0x24dc1fd8a1d099a 0x1eec3de836f09f6))) (q (q (w 0x37a64db85210a3a 0x37a66f489bd0f5d 0x26da6f5c6450f8d 0xb846874ded8c8a) (w 0x7c431f87b5033e 0x1d34353895111da 0x16bc10785cb0eae 0x37b43e386410aee)) (q (w 0x1ac02d87b10f1e 0x1eec29087af0f82 0x37a426e83bd0f86 0x37be2d787c29bd3) (w 0x1ebc6f48aaf1281 0xfea6f4c7bb0a42 0xd9450e8491099a 0x26dc27d84f9069e)))) (q (q (q (w 0x25043d74de99bd2 0x291c5f887bd0a3a 0x14f44db8de90a72 0x27744d94a47936e) (w 0x123c2a081149bd3 0x133c4db85230f5e 0x1ee428f87bb146a 0x4946f44df1948e)) (q (w 0x348432482e10f6e 0x1f1c2fa89170f6a 0x1e3c32289b70c82 0x28c3d98007009a) (w 0x1f146f88497014a 0x13f43d68429088e 0x26dc51a84fb143a 0x147c29187af0f76))) (q (q (w 0x245e26e8a470f72 0x35c6f4c03b09b5 0x287448b8aad000e 0x148c27d87bb0f5e) (w 0x291c3dc8a350a3e 0x56c4084917936e 0x2cc3e94a47908a 0x1eca6f8c10900ea)) (q (w 0x152c42a4df3813a 0x210c1d388529beb 0x358418e880c9bef 0x37ee04e87ba9bf3) (w 0x206a359c15b0d65 0x12526fec80d034e 0x49c3c74dff8122 0x32ae6b08caa824f))))))))) (q (q (q (q (q (q (q (q (w 0x380605b80c10f91 0x16626fdcdfb0f65 0x1c343704e038e82 0x25764ae81f09c0b) (w 0x1a960f886a507e1 0x21a2654cca90d11 0x135a703c81d02b6 0x38262238a63142a)) (q (w 0xe461c883991275 0x159c00383bf1ab5 0x301c5298dad1276 0x298c5068391069e) (w 0x108a1c8c44709ae 0x358432143999146 0x356e04e8286980f 0xb7a54ccd611531))) (q (q (w 0x36c0e085ab1b02 0x18945444d818e4a 0x6e446c4e0b9b3a 0x383e43c86cc9c1b) (w 0x452708c44716a1 0x8341994e13802a 0x384c19f8dc49c2b 0x386605087749c2f)) (q (w 0x16fa70dc23b0511 0x97c0a343e787ce 0x141a70fc1831c3b 0x11e07d80f7008e) (w 0x7a2710c3150f5d 0x21920f4c0390062 0xfcc1f8835b074e 0x206c0ad88649c47)))) (q (q (q (w 0x3512712c1f311da 0xa8c58c4e278b5e 0xc040db88d89633 0x38ae12685ee9c53) (w 0x2afa512c14d1449 0x5446bc4e2d8816 0x22be457861c9c5f 0x1b926c4c05f1b11)) (q (w 0xbcc5844e3189da 0x38ce13582ba9613 0x2e82692cd250229 0x2ffc3b34ba1881a) (w 0x38de01e8a789c6b 0x1b9a5e2cbc50cc5 0x180a71cc4f109da 0x16aa71ac25f1c6a))) (q (q (w 0x70453c4e3b8786 0x23545d58a051852 0x29e66ce8a89049a 0x38c254bc4a9152d) (w 0x18046824e3189e2 0x546cb4d058bea 0x1cf2645cc8b02e6 0x6646454e3d8316)) (q (w 0x24340b98d79032e 0x390600681609c7f 0x38c4553caa70a5d 0xa9414f865c9c87) (w 0x391e71886389c8b 0x371a724cd5711b9 0x25640034e4b8376 0x172c30a863a9c9b))))) (q (q (q (q (w 0x32c0988d248c2b 0x394631985ca9c9f 0x56c2b04e538c3a 0x35746a84e558aee) (w 0x396617083429caf 0x14ca72dc9fb0b2d 0x32d41bb4e5d89c6 0x196c37583629cbf)) (q (w 0x1bae6bd83f286c7 0x35ee25384a91689 0x2daa730c39f1801 0x2e8420786e51c62) (w 0x2dae3bb874b0b92 0x2dac2e385811c85 0x24040a34b6b8eee 0x246c3bb8b6b1c87))) (q (q (w 0x16bc71387451346 0xf0c6c04b6b840a 0x398e1df8c289b03 0x33a2732c3bd155d) (w 0x1932733c33b0682 0x5a46a54e69817a 0x16bc72d8c069a97 0x308e61186889cd7)) (q (w 0x39b628b81231659 0x3332737c3810abd 0x2c042244e718432 0x1c3458d4e738be2) (w 0x38c40a34b1b92a2 0x39762098e5c9ceb 0x42273bc0990c99 0x2cc16486c50d02)))) (q (q (q (w 0x1b1628b8d6105de 0x358406084e30d61 0x10346de4e798a2e 0x39ee6b088aa9b7b) (w 0x195273ec4e505f5 0x26dc7244e7f8d22 0x3a0620985cc9c93 0x341a39acd610e69)) (q (w 0x8ec16648a7914e 0x272211dcd610172 0xbb40fa815902a6 0x8ec16682c7017a) (w 0x1a2433286a7062e 0x2dfc31d423b9ac2 0x2e47344b7f9a8a 0x2d92741c6551cd3))) (q (q (w 0x24c73b4b659c3e 0x3a16254852e9cef 0x27fa743c4e30c79 0x17724ffcd61034e) (w 0x1cac0a3854d0bf2 0x3a2e0d081ee9d13 0x2c6a46fc8df03e1 0xdda746c4e30182)) (q (w 0x25247464e8f8aa6 0x169a4a4cd610182 0xb1a0f1c1d903c6 0x92455e4e8d834e) (w 0x1343274e91829e 0x2246014e93822a 0x3a566b082cb058e 0x178274bc54b1cd5)))))) (q (q (q (q (q (w 0x6645644e998a96 0x2a6c3a0859a9593 0xd542af4e9b8a96 0x3a7e1068ab29d3b) (w 0xa5a750c1650dd9 0x7d408581510122 0x3a962fa87da9d47 0x216a753c43313b5)) (q (w 0x6ec5c74ea989c6 0x3aae1a88570971f 0x31e3298675018d 0x1f42329c5bb0b4d) (w 0xd6c4f2467585ee 0x3ab60dc865293cb 0x3abe20984070f39 0x198a530c0b514c1))) (q (q (w 0x16242b84eb18826 0x3ad6237860c9d67 0x1eca594c4e31651 0x27743db4eb793ba) (w 0x3aee0a88eaa9d73 0x11dc75ecdfb0f5d 0x3b06106887e9d7f 0x3b0e344868318c9)) (q (w 0x2982762c16f1705 0xa8c3cb4a6189ca 0x83455c4ec78f56 0x3b261e185a69573) (w 0x30662038c190845 0x37a765c4e30f41 0x13bc3734ecd806e 0x129c32b44ef89e6)))) (q (q (q (w 0x3b3e0608b2489e7 0x353e0ad8d4f1791 0x2a62768cce5035d 0x5b43764ed38466) (w 0x54414d82968ddb 0x205276ac1f3066a 0x271a76bc84d013a 0xf342644ed98176)) (q (w 0x138454d86630e1a 0x3b7661f81089db7 0x38e276fc00501bd 0xbdc3ee4ee19612) (w 0x277e4ef886c9dc7 0x2c62772c38715bd 0x30c42e74ee7841a 0x3bae18a88ce9dd3))) (q (q (w 0x15b267ac54919e9 0x8f454c4eed831e 0x8cc0488aaa9ddf 0x3a162018e849de3) (w 0x10e62648439098d 0xb626b6c15b1ad9 0x16bc4234ef38496 0x2044151884a9deb)) (q (w 0x8f421985e09def 0x3bee27188569df3 0x3bf606180c50cb1 0x1aaa2c5c58b069d) (w 0x5bc2b94eff8692 0x3c0e21689c69e03 0x1f3a782c11d0f9d 0xeac2654f0789ca))))) (q (q (q (q (w 0x56c6a94f09817e 0x1f4c08e8df09e17 0x1e42786c8250fd6 0x3c32787c11d0242) (w 0x319c3c94c6598ca 0x83c3ce4c679e1e 0x29ee08e8a7a9e1f 0x37c4632cc650f99)) (q (w 0x3c460a8819c9be3 0x15c2789c1190fa9 0x351278ac57502a2 0x4844734f178a96) (w 0x1c4434081851d96 0x239e09187b6830b 0x1e3a78cc1230f5d 0x1eb2597c121165e))) (q (q (w 0x3c763d78f1b823a 0x1e826f8cd9b1be1 0x58a78fc79900ea 0x83c2e781f30b06) (w 0x216c060882e82c7 0x3c8e204878e9e43 0x1eb2792ceaf0a65 0x77c5b64127824e)) (q (w 0x31943f141df985a 0x3c9e27a87ac98cb 0x1f42794c4f50fb9 0x138c7924f2b89ea) (w 0x34c08487ea9e5b 0x101c3dc4f2f8162 0x1eba799c5331e63 0x21b279ac78f0242)))) (q (q (q (w 0x21b24b5c7ab12d6 0xa2c6bc45378a6e 0x3ce666d87809e6f 0x3cee2928d571d5e) (w 0x210279eca6b0f71 0x216279fc4c907e2 0x3d0642d87d30482 0x23a7a1cef50c7d)) (q (w 0x11c607b80fd08e2 0xa4414981770155 0x89c1a14f45957a 0x170430d42278272) (w 0x3d1e3c388870f0a 0x29e2613c20f184d 0xc047064a798aa6 0x3d2e00a8a3a9e93))) (q (q (w 0x15ca55ecdb51579 0x5b42a982971b46 0x136c2f48b309b47 0xa3c6414f4d89b2) (w 0x154c6bc8b6911f6 0x7c5044f4f888e 0x3cca7a8c2970932 0x2c426e81071142)) (q (w 0x3cca7a9c4db09a6 0xeec53984dd1146 0x2c8c0038d9b1ea6 0x15a46934f55888e) (w 0x24414b8a510932 0x3d5632384471eaa 0x3d4a7abc4071169 0x3d4404880a71a9a))))))) (q (q (q (q (q (q (w 0x1c6f38d8e9ea7 0x111c0a48b230aa6 0x3d4e22382b31ea6 0x3d66209820f11ad) (w 0xef4558868b1419 0x31ac0034f5b888e 0x31ae591836f15e2 0x36b47aec97d000d)) (q (w 0x155456e8c4914a6 0x111c7ad864718d6 0x319453b8f0c9893 0x267c79987270d06) (w 0x3c7a53bcd9b0a4a 0x1a0c6f84c65841e 0x14944cf8f330e4e 0x1ed473c87bc98d7))) (q (q (w 0x3c3679687bc9be3 0x17b42478eff1569 0x3bfe2a984430526 0x228e6cd88a31e19) (w 0x26641008c4d0685 0x2440a888a30272 0x89a78fc2930522 0x123c2b942278616)) (q (w 0xff40cd430b8bd2 0x126c24685350ae2 0x12441a88d7c9e5b 0x1bd438d830b1e5a) (w 0x4e4085867f0cf2 0x29dc0038229008a 0x2b1c6cd88a30f72 0x5b414b80a70122)))) (q (q (q (w 0x2684483430b8566 0x29dc09c80450102 0x6442aa81f5033e 0x52c5638a0502a2) (w 0x24fc45182290292 0x3cb66cd810b0cfe 0x2c416484e3125d 0x110c2368ab69eb7)) (q (w 0x3d6c07c808f0696 0x4e4022834305c2 0x8cc7998a7709ba 0x19e4495871b1e5a) (w 0x1c114810b0cf6 0x366c04880a71146 0x191c18582b30296 0x1a0c63281f288db))) (q (q (w 0x366c78687270d4e 0x24144488d729147 0x228c09c80450102 0x634221800718d6) (w 0x3d440a8819102d6 0xacc292846d052e 0x3b2a022c6470616 0x20629a85310826)) (q (w 0x6463da8a7b0f59 0x125a185c0a717e5 0xdbc2f4846d9826 0x367c56348919502) (w 0xdc54a48a38296 0x3d2467f8db9000e 0x29745868a3a920b 0x28142aa814f1c52))))) (q (q (q (q (w 0x24144cd87bb0c8e 0x2cc6344a77849a 0x34426a4ac789ea 0x20bc36287dc98cb) (w 0x31ae2038f2a98d3 0x11b26cfc5310a6a 0x22743eb446d86de 0x398c49c4ea59d4a)) (q (w 0x304c46288c3174a 0x230e6bc836f17d6 0x3a5a65ec3bd1979 0x21bc434886d13be) (w 0x7c3b84e63905e 0x1bb2796c4971766 0x16bc78b46ed8296 0x3c5e3d387a90f32))) (q (q (w 0x1eac45c8d1d1139 0xc0c09c83429e93 0x3d7e1b784969eb7 0x15dc4dfc8ab137d) (w 0x3d8e09c80fa9ec3 0x356255ec2291579 0x22fc53588ab0c62 0x23fa6acc4070aee)) (q (w 0xbb46824f379e6e 0x389c4818a030c72 0x1c744d1899d12a2 0x16bc298871b0e42) (w 0xc2c44882929ecb 0x246c7a3852e8617 0x15546ce4f47914a 0x12345254e0d9c1a)))) (q (q (q (w 0xc2478e401d803a 0x83c4af4f67829e 0x3bfc055495f8a16 0x361412482930be2) (w 0x154c6bc8177029e 0x1eb411986c49dff 0x3bfc0a68227140a 0x35e40a8895f0f1e)) (q (w 0x1ed46cd81eb0aa6 0x3d146248f5492bf 0x89c3de814f0492 0x3d943c787ad09c6) (w 0x257c3e18f59158e 0x1ed42ad8d9b03d6 0x1124afc6470f8e 0x154c6d18c9b1ea6))) (q (q (w 0x27fa022c16d1b36 0x4e41a18c4985c2 0x1f0c7ac878f0452 0x8cc36287ad008a) (w 0x366c4af816d0522 0x544654495f8f6a 0x1f0c1008291034e 0x53c77f83430492)) (q (w 0x1ed46cd81eb1ece 0x3d1678e8227022e 0x70c01983970335 0x363c64d856d1b0a) (w 0x66e0b685531b46 0xb840cd89ff0f85 0x8a414883430466 0x1e3c1138f4502da)))))) (q (q (q (q (q (w 0x257c08b81211e3a 0x191c29281eb0f6a 0x32a42a48e2e872f 0x2dfa4afc1a71cd6) (w 0x27fc3bb87410466 0x3a224ffc8ab1536 0x51448082390b5e 0x160c71886bd0556)) (q (w 0x1ddc3ad861b0b02 0x22ac54d8f470ed6 0x1f143e385f514ce 0x3ba42e641458f6a) (w 0x2dfe11c8e888d7b 0x9e41cb86470289 0xe5e2ad8d9b0646 0x1bfa6d1c1211d45))) (q (q (w 0x61237fc67b1256 0x1d540ef87bd073e 0x1142e68eff1e9e 0x1e3c0908413041e) (w 0x16b43da8d9b03d6 0x355c5dd80071a7a 0xe5c24d85250c8e 0x8a40cd40458aa6)) (q (w 0x11411381391dfe 0x11629281eb0c8e 0x694041800d02c5 0x368c08488a903e6) (w 0x9e40908413041e 0x1a04455874b0ab6 0x58e34486a7114a 0x3cca0c2caa91271)))) (q (q (q (w 0xff429381850a5a 0xc241a182010d7a 0x89c09c814f04aa 0x1c6c3a581630f1e) (w 0x355c2538bbb1156 0x11437686470f8e 0xe5c24d8d9b0a4a 0x24459240458f6a)) (q (w 0x2cc36282330526 0x1ed40228f1b0f5a 0x3ac43d540459b36 0x3d643c741639e52) (w 0x3c7a0c2c7b50f86 0x53c7a28f550492 0x89c2928d570616 0x1f0c3da8ac70f5a))) (q (q (w 0x366c1cb8647030a 0x8cc624419b808a 0x66c11488a30686 0x1f0c56387ad0272) (w 0x11432381850f6a 0x38c472141859b36 0x1e1410482050eee 0x12a42fa895f1156)) (q (w 0x1f0c3e387c50b5e 0x6143768d9b0f6a 0x1161cb80450c8e 0x61610788cb1999) (w 0x15dc209820f0b9d 0x1f04455874b0337 0x77e6cd87c70f1e 0xd0c11581d91b9d))))) (q (q (q (q (w 0x1140ef422b989a 0x16e438441df8c8e 0xaac35d890b0dc6 0x22744df85ff0c02) (w 0x1d2c2bb8ba10ed6 0x2dec00342ab9156 0x126c6ab8dad1a9a 0xb844a482ab0f7a)) (q (w 0x3a440bf82290686 0x149413c82270272 0x1a243328a9b0646 0x29ea155c7c70f82) (w 0x3c6c3d686c51676 0x10842d68d848617 0x17d445f861d094e 0xaac2ab87c50aee))) (q (q (w 0x1ddc340830b044e 0x22ac452874b0ed6 0x7ac3da87c70f82 0x77c32380451b36) (w 0x1f7408e8c688557 0x8a472c89fe872f 0x89c09c8e910b5e 0x1ed46cd81eb03be)) (q (w 0x77e02282ab0f86 0x1eb418580b30dfd 0x77c74b87c48617 0x1f0c3e081a70616) (w 0x11602282ab0f6a 0x77e3d385af0849 0xaae41486c50fad 0x283a185c5af1a35)))) (q (q (q (w 0x1143d745278826 0x240c5b581f0808b 0x1d1c4d186a70e96 0x1f0c0d385af1c4e) (w 0x366c79b85490aa6 0x1ed415982b50f8e 0x8240f946bb808a 0x18040a381550d8b)) (q (w 0x12a45d0861d0dca 0x1d2c3b586a7094e 0x15dc4558689137e 0xa6c6cd86bb0f82) (w 0x53c0e582b50f8e 0x1aee02282b3055e 0x18ec7188b7f1689 0x22ac3bb85f51bae))) (q (q (w 0x391a371ca9b0eb6 0x1b8a37fc147168a 0x1bfc17589010b5e 0x1ddc30e85770b06) (w 0x22ac25384a90ed6 0x1aec3e285f514ce 0xad43e3829b1b36 0xacc157814f0396)) (q (w 0x1f1a022c0450f6a 0x38a40a746bb8c8e 0x22ac38d8d9e8dc7 0x1d562d787848e8f) (w 0x232e1268db91c99 0x368c797819f1b65 0xa424afcd9b1cba 0x89c6da8bd31852)))))))) (q (q (q (q (q (q (q (w 0x257e4af878f1eb6 0x2f4c4ffc0911151 0x22ac38d895f0292 0x1a2435388a50d02) (w 0x1ef24afcd9b008a 0x10a426e84e31a86 0x8cc3e185df0eaa 0x1d6c4af89591722)) (q (w 0x232c3e285f51536 0x232e0228d9b0606 0x228c53b8d551165 0x14940f5824d14f2) (w 0x1aec30880451b36 0x3ccc1de893892bf 0x1c6c1fe8d570f86 0x198c45987550f7a))) (q (q (w 0x1f142fa8ec31156 0x232c3d684f512be 0x1aec3088d9b0a4a 0x1e3c55e8f5a9197) (w 0x7ac455874b0336 0x29de3e080451b36 0x9345f189051145 0x3ccc1de85a0920b)) (q (w 0x1ef438d85ad0f86 0x3b0c45587850eaa 0x24143e285570bea 0x232c53b87ad09ea) (w 0x18440228d9b03d6 0x152c3e148cb8d76 0x34c3d649058bb6 0xb6427184f50f7a)))) (q (q (q (w 0x53c180824d12be 0x11446582af0566 0x29ee5c8800692bf 0x138c145892f05b1) (w 0x1f0c2ac87551af2 0x375a554c2bd14f6 0x2aa43d684f505f2 0x2eec30e85830dfe)) (q (w 0x129c254876b0eee 0x299c4558e490936 0x14944af87c50bea 0xa6c35d86111b36) (w 0xacc0a783010396 0xbe602288cb055e 0x1bfe3e285f5115d 0x1f042bb88af9c1a))) (q (q (w 0xacc0a7830105f2 0x366c465829b055e 0xbe635d8611008a 0x33c00381771e95) (w 0x3c6c181824d05b2 0xa444ac8c289197 0xd0c1138db517a6 0x2eec554495f8606)) (q (w 0xacc5338e490936 0x1f142fa895f0536 0x1e3c30885251196 0x3c6c18181170242) (w 0xacc457814e9197 0x15dc53b829b055e 0x3c6c18188cb0f82 0x18440228d9b05f2))))) (q (q (q (q (w 0x1b8c00340458d76 0x93453c88a31336 0x5b40cb856c85f3 0x1b8e0ef87a48d77) (w 0x22d4457c4131e91 0x2efa465c8ab0ed6 0x257e1a683b91662 0x22d245cc8b9141d)) (q (w 0x3a043d5499b8936 0x11602287ae94ef 0x22d4554c4f51ad5 0x3c9c7924abd9166) (w 0x2b1e455871b024e 0x2a7c5b5c4130f21 0x14946ab8b7f916a 0x24a43b44c29824e))) (q (q (w 0x1e3a624c7bd1cfa 0x49c5bf4c698336 0x5244fb8d8e9a37 0x372a115c12f0456) (w 0x1e026b5c1150192 0x3abc79d84d909ba 0x355c06480610076 0x35ac05080a5000e)) (q (w 0x191c0228525025e 0x22cc65e899e9b3f 0x1a55ec525157a 0xa5c0bb8da393da) (w 0x2af26dac553014a 0x36d46ab855303d6 0x49c32380450a4a 0x287c4a04abd9b3e)))) (q (q (q (w 0x346a6dac0a51ea2 0x8cc6244e2f9b3e 0x36d41498a510852 0x1eb43da8d57014a) (w 0x149455e8e2f0936 0x2af66cf8647008a 0x1ef478688b70ed1 0xa4c52882331122)) (q (w 0x1eb43da8d57014a 0x1142928e2f0936 0x22466cf81270c8e 0x1ef43b4892905f5) (w 0x111c4cf87b50f5a 0xa4c56e82330852 0x30a42aa80a511f6 0x14946cf8abd1122))) (q (q (w 0xbee6cc8647008a 0x5123b4c0a51ad5 0x9e409787691aae 0x156c32383230a4a) (w 0x2452448c2fb008a 0x1c69e8eaf0b5a 0xa5c24b856906de 0x1eb43da8d57014a)) (q (w 0x191c2928b7f0936 0x49c02282fb176a 0x11b456348b79122 0x156468d8d57014a) (w 0x1142928891116e 0x512448c2fb0c8e 0x3c5c3d241458336 0x1da47318d57028a)))))) (q (q (q (q (q (w 0x149413c812f0456 0x26742ab80450646 0x2244323864313f6 0x1f020a2c2fb03d6) (w 0x514093816318d2 0x191c4488643133a 0x5dc66041459b32 0x2ce40224163800e)) (q (w 0x35c42384145828a 0x4bc15780c90062 0xbee6cc8f3a8457 0x33f424b849b1e71) (w 0x33400c8eaf05f6 0x1c0508067022a 0xad4022812f0456 0x35845bf422b828a))) (q (q (w 0x17a42b742fb8f6a 0x224619f81448ed3 0x38445bce11000d 0x3860528115006e) (w 0x22443da8d611852 0x51415a80450456 0x35fa115c0451672 0x312c23848fb814a)) (q (w 0x245600380c90062 0x355c48a812705f5 0x1142928bb511f6 0x51415982b5055e) (w 0x32ca17dc8910456 0x33479d4929814a 0x24540508067022a 0x24a43da8d611852)))) (q (q (q (w 0x1140f5889105f6 0x51415982b5055e 0x2860228b390456 0x1e520a2c1e707cd) (w 0x9e475f41e783d6 0xb266b082c88457 0xb1a165cd610595 0x358447642c79ac2)) (q (w 0xf9e28f8bc885f7 0x3c221f6c51b07d9 0x91c13948918a3a 0x23b628a8a9684e7) (w 0x239a48ac5111cb9 0x358446b4929965e 0x2a5e6b0832e91af 0x3b9a4a6c31d1299))) (q (q (w 0x35841664abd863a 0x145e28b86b0859b 0x1aca358cd611c49 0x146471146b3863a) (w 0x2c661888b18958f 0x2982597c5150731 0x148c4544a618a22 0x308e6b08c229793)) (q (w 0x229a3a4c51b0e91 0x35845c948a78a46 0x30a619081f49727 0x356a4a4c5111291) (w 0x35846f24c49863e 0x236e18988da9897 0x2b9228ac5151d09 0x146c6a0431f863e))))) (q (q (q (q (w 0x31a66b08e8c95cb 0x2cba28cc5191829 0xc547364b2f8642 0x14462888b28982b) (w 0x2f22530c11d14c1 0xc746a74b298642 0x10e628d84389793 0x32e228dc51b119d)) (q (w 0x33e408a48cf8076 0x43c19d82d89983 0x33e619f824d0526 0xcec70b888105b5) (w 0x18fa68dc0450142 0x25ae4b5863d0616 0x14de3d584130a6d 0x283c2e7857710c9))) (q (q (w 0x2ea229bc537115e 0x26b42258463069a 0x1ea4613886a915f 0x14c47a08a870866) (w 0x191c3dd8d5716fe 0x33e40588133022e 0x28468d80d9133e 0x2ea62928045025e)) (q (w 0x16ac49286c91e81 0x14c42ab871b16fe 0xa4c6ab82d302c6 0x3544cf8ba90c8e) (w 0x346c058810f01b2 0x33e4099812f022e 0x1b2629280450142 0x15ac1a883f31de9)))) (q (q (q (w 0x3abc2e785cd0aea 0x1ea412087aa9753 0x267429b820f0f5a 0x90638f88870e42) (w 0x1e9a29bc33f0d91 0x83c3d487ab16f2 0x2544170896a8d93 0x204003871d1a42)) (q (w 0x267c08a80151aae 0x66c437496b8a4a 0x1eec4c084330f52 0x26744cf8b7f1e82) (w 0x14946ab80810e42 0x2047a08a8702c6 0x267c0228d5716fe 0x25ac05880d50a4a))) (q (q (w 0x58e29b80a1008a 0xd0c16d81d9162d 0x1a543c0cb0606 0x36408a8015119e) (w 0x309c0938162984f 0x28402281eb150e 0x3a4a0b1c6470a6e 0x58c543c05312c6)) (q (w 0x58e29b80a1008a 0x169c17085ad0c7d 0x70401d8d2112a2 0x355c29880070e3a) (w 0x14944cf8115002a 0x33e46e2896299f3 0x284022853702c6 0x32c1818d2482c7))))))) (q (q (q (q (q (q (w 0x49c32381629a37 0x28429b8c271a36 0x2840228a87008a 0x2a5445141638a6e) (w 0xbe40038be301aa 0x58c3238db9049a 0x58e050804503d6 0x25ac4b180671751)) (q (w 0x1c844ce86f10ab2 0x90438e89510d92 0x2045bf899f0e36 0x20609385251aae) (w 0xc0c08a828d05b1 0xad404082418196 0x28429b8c2702c6 0x2840228a87008a))) (q (q (w 0x27e41a740818a6e 0x169c2d685bb0b92 0x3cfc0a7839f0372 0x3abc01080130032) (w 0x1bc4492899d08ea 0x1c84227808d00ce 0x14c405889630e36 0x49c4cf850919f2)) (q (w 0x355c25b82b30482 0xad4157860b0a4a 0x11429b8c2702c6 0x282009c0a10102) (w 0x11429b8013150e 0x38a470c80068027 0x58c009824d19fe 0xb6a009c0a1008a)))) (q (q (q (w 0x371400380390676 0x284022833f0222 0x2d4400c8c7a8103 0x2840408cc0811b) (w 0x2060228013014a 0xc047148b0d1c19 0x28ec1498cff056a 0x4c0528081049a)) (q (w 0x306a009c0450142 0x7640e340458aee 0x28675787808103 0x21543d0819b10b5) (w 0x45401b8dca8223 0x16bc42f4163814a 0xad600987be8483 0x1fba17cc0d315d5))) (q (q (w 0xfc269444f9bbe 0x83c3d3403f89ae 0x152c28c4475834e 0x21844cf8dd6896f) (w 0x29fc3d7451990c6 0x16ee1818c468a6f 0x215215ac6490569 0x1b262428c1d06b6)) (q (w 0xf9a3c0c6490f7d 0x1eac434884b0816 0x25ae20588d69147 0x27e666a887b137d) (w 0x1ec253fc1e51b1d 0x30843ac4a878442 0x17d42d7854b02a2 0x222c44e47318e62))))) (q (q (q (q (w 0x5cc6bc4759884a 0x1e6402288269117 0x209a022cd611052 0x114411c8230946) (w 0x15dc37f40459ac2 0x222c3d846ff8f82 0x3a9454f87be961b 0x1ec25d4c8ab0ed6)) (q (w 0x3c4c3f64c1b9916 0x1ec2610cc670f46 0x17fc3734c2792aa 0x209c285879898cf) (w 0x1c6c285878e98f7 0x2bcc1484cc19156 0x2bce3a5823310ea 0x60c017825d1b49))) (q (q (w 0x16542cb863b0c3a 0x268c4a888870ac2 0x1d2c3a6874f10ea 0x16bc2a585f50b96) (w 0x201440488070aee 0x36ec003474d9016 0x335610787a48e9f 0x1fba67cccfd1b11)) (q (w 0xd4459a4d1b9bb6 0x26ec5798424966b 0x17d42a585770b5e 0x3584416882b1052) (w 0x20ac39888289377 0x94a398cd61105a 0x22a468d4af384ca 0xa4404880a502a2)))) (q (q (q (w 0x1e1c3998af30526 0x2ada398c2e10e62 0x287455b4af38886 0x3a8268dc44715aa) (w 0x2d142104d218296 0x11b40c988c28843 0x25aa236cbeb1936 0x111c26948c3841e)) (q (w 0xbbc05982c892d7 0xdc67d8b509937 0x18b43b4829899f7 0x2d445c3817706ea) (w 0x58c08a80c9000e 0x32dc1a74769814a 0x2dde5bb834e996f 0x1c6c60c86f10dd5))) (q (q (w 0x1bae7868eaf0f72 0x214c4218d610a35 0x146e3d786eb104e 0x2b72070c76901c1) (w 0x111c01f86eb94a6 0x1da61598d20807f 0x20ba3fcc7f90fe1 0xb1a022cd61008a)) (q (w 0xd82690c2e1033e 0x208c417436196a6 0x2d4e272885a9047 0x125c3e28bef0f85) (w 0x27fc24b4bef814a 0x1f0c2a5855f06a2 0x15dc5f787af0f8a 0x1e1c39981170936)))))) (q (q (q (q (q (w 0x15924ffc7c11ac2 0x10a41a885e11442 0x53a2b2c495092e 0xad43d8419d833a) (w 0x288627a8db6856b 0x28825f7c1210a15 0x6046d24a21823a 0x15842cb802f04b2)) (q (w 0x152c4d2863b0bba 0x15dc3a688070b5e 0x1dac3c189a310ea 0x201444e876d12a2) (w 0x96640588090bea 0x399a3a6ccfd02c5 0xcfe19f8dc51222 0xacc19e82af19d5))) (q (q (w 0x7dc16b4337866e 0x8741108bd10522 0x1db419f83428edb 0x37140b28d96867f) (w 0xcdc19f8339184a 0x26ec4174337856a 0x2fbc371433f9ac2 0x16bc53b46e38946)) (q (w 0x1b8c695476d90da 0x190c48d899d0eda 0x894100833f114a 0x1b8e3dd8337056a) (w 0xad437181f91b9d 0x1d440ef41f98aae 0x22e443241df8aee 0x190c4ce876d03be)))) (q (q (q (w 0x297414b41df867e 0x77c6e781bf03ee 0xcdc0fc85570402 0xa420efc2b5044a) (w 0xad44aa824903f6 0x21f42b041df83be 0x7de3c387330f82 0x7e608b84a31195)) (q (w 0x7e43d58d570a15 0x366408b88a51236 0x232a0fcc6490f76 0x35840fc811713fe) (w 0x155c6e28da3066e 0xcdc0ef83430f6a 0x21b42a5856483f7 0x1c6ae89ed051e))) (q (q (w 0x21a443788cb0936 0x1e1c3ad873303f6 0x37143da8d611536 0x7e42ab8117056a) (w 0x7ee19b81df0686 0x35844168a210f99 0x1d1a19fcd571752 0xd4424b849b17ea)) (q (w 0x36643c387330ac6 0xcfc72b8151051e 0x1ebc1cb82ab0aee 0x8cc0fd81390266) (w 0xd0c08b82b50c92 0x22a20fdc33703be 0x2943d787b51ac2 0x77c1a1811703f2))))) (q (q (q (q (w 0x7ec1498091066e 0x2294340819083f3 0x4e409987af1b32 0x7ec149809103f2) (w 0x6460ef8343066e 0x26742e485ad03d1 0x31ec2bb84130e42 0x33020f4c8290f32)) (q (w 0x128c08b81e91ac2 0x7e66ab88b483d3 0x20bc3d58d610826 0x19243dd81e903f7) (w 0xcdc3da41e9822e 0xcfe0318eae8557 0x27b43e0872f1df5 0x125452883510bd2))) (q (q (w 0x22d4331849b092e 0x5441558d61022e 0x35740b281e9051e 0xcfc19b83430492) (w 0x77c0c88dc5000e 0x228403a42ab856a 0x38243fa885b122a 0x53c0d98a5900be)) (q (w 0x7a4155882f0f56 0x1c6ae8165051e 0xad46e283370492 0x6440ef8343022e) (w 0x1dbc4ce8d828367 0x15dc20987210e0a 0x20a43cc8c7b042e 0x1162518d61008a)))) (q (q (q (w 0x246c097850b0f25 0x45c4528b7f1152 0xcdc32480450946 0x2440ef8343022e) (w 0x6cc14881510526 0xcdc32481fb0f76 0x1160ef8343022e 0x1ebc2a48c831be1)) (q (w 0x28320f4cd9903ee 0x320c06885550786 0x20bc3fa8e7910b6 0x4f4003833f03d2) (w 0x2440a88045014a 0x19240d982930522 0x45c15a8dc5066e 0x34e40c881df0686))) (q (q (w 0x20aa022c2b51b8a 0x16b42d780071ac6 0x104c390899d0b92 0x20a43cc8c7b0aee) (w 0xcdc6608dc51ac2 0x192415a87bb0946 0x3cd419b864903f6 0x1cc209ec2b51b12)) (q (w 0x4f42ab8dc51b46 0x3ca20c8c337008a 0x1eac2098663189a 0x1da43da8d610322) (w 0x6460228337056a 0x34a20d9c3371b31 0x1eba0efcde714b2 0x58c0d987bd1162)))))))))) (q (q (q (q (q (q (w 0x1c0ef833f0676 0xce409e81911b8a 0x58c79a82b5008a 0x116022833b027a) (w 0xad40228dc51a71 0x4f60318d8a808b 0x4f45a341918b9e 0x15842a489ed10be)) (q (w 0x6441008d5d02a2 0x22ac3a58007009e 0x4f632487870e66 0x146a022c0450f01) (w 0x16fc1f184d91a2e 0xec07b85a71842 0x6fc0318031006e 0xcdc324800700be))) (q (q (w 0x89410e83410402 0x9242ac82670672 0x38fc1488c8b12aa 0x371402282b502e6) (w 0x17743ad8a9a81ef 0x218c4308d610bea 0x255412480f7104e 0x38fc64582330a92)) (q (w 0x192402281730522 0x1bfa022c337056a 0x11414d83371b32 0x23fc2a481f681ef) (w 0x1c6ae81510516 0x3dc022833d056a 0xf9a07bc7c70366 0x3cd40fc4191880e)))) (q (q (q (w 0x266c24b41b39ac2 0x6400a86490366 0x1a475780651e6a 0xad402a87b51ac2) (w 0x226a07bc33701ee 0x17a42ba8b231aae 0xa6479a8eaf12fe 0x15403280690032)) (q (w 0xa6c3248007002a 0x33fc0da85591aba 0x222c19e817303fe 0x11415982b501ee) (w 0x5463040f78f8e 0x27e424d813d0367 0xad442e887b1ec2 0x358443180450536))) (q (q (w 0x192419b80f7104e 0x6d4735885e827b 0x222c0ff8549033e 0x209c0a7813d02e6) (w 0xabc19e82b301ee 0x192415a8337008a 0x239c78c87e4808b 0x1ebc18a87b681ef)) (q (w 0x15541398a04827b 0x28ea0efc24d152a 0x192a0f4c24d1462 0x2d120fbc0450a4a) (w 0x3445fe41f984ba 0x67c17089d683f7 0x9ce16f82d9042f 0x1e3a155c0cb1a49))))) (q (q (q (q (w 0x3c143f242af809a 0xad60df8e3a8567 0x20d219bc4430bdd 0x48c3e443399e0e) (w 0x1f9a159c2b30252 0x1fba19dc8310246 0x2f1219ec8390246 0x1ddc55982e909c6)) (q (w 0x37fa19fcd611156 0x11cc07f43418936 0xd2c2308d72872f 0x10cc74c4473889a) (w 0x11ce2398a088a37 0x1ee42b2c6fd0f85 0x1bfe67c8d0a8dc7 0x20c20efc1df000d))) (q (q (w 0x73447b470599e2 0x1cbe26e84d28e43 0x1e3a398c5e91465 0x294c28347478256) (w 0x1da601c8d0e8ea3 0x21423b6c4371e05 0x296a416c7f10a42 0x26da430c3bd17ae)) (q (w 0x19c520486f8c92 0x22e650087ba9137 0xba4361489b9136 0x232e6ce8db88d87) (w 0x32146d584ad0c1d 0x226c6f689b71b5a 0x266e50e89b691ff 0x29c2aa88ff1965)))) (q (q (q (w 0x2e2a4d2c0691136 0x287455684970882 0x8343ac49bb936e 0x148c4238d190b5e) (w 0x148c42247598f5e 0x126c3ac49d78fde 0x29c79689b71abe 0x25ec4eb8ded131a)) (q (w 0x27fe29187b893f3 0x29c4d28c5f13f1 0x26962aa88ff1136 0x83c3d48d1d1991) (w 0x27c43b587831192 0x1ea44ed886a8f53 0x1ea64f8876b0f06 0x1f1c3d489d110cd))) (q (q (w 0xa6414d823304b2 0x37b402b80171b8a 0x269415e855511fe 0x125c24d8a1f0852) (w 0x1a444d80a706e2 0x19243ac87b684b3 0x275c4c689b712f6 0x1fc44e68cc886e3)) (q (w 0x346466447598fe6 0x1d6429188471092 0xa6c4f8876b0f06 0x5c466882970466) (w 0x2634053849b06e2 0x96463089d71bda 0x155447f889b014e 0x1940538cb284b3)))))) (q (q (q (q (w 0x36451143719136 0x7c24b4523936e 0x96429183708eb3 0x9662aa88ff1136) (w 0x15ca1b8c9ff0f5d 0x2c8c1ba84470ab2 0x96644d825902ee 0x26dc2238ad51375)) (q (w 0x335c1dc8bb88f53 0x1ea42ab89b71376 0x219e44d80a704b2 0x21ae4db8943155d) (w 0xa4c6dd82d30ca5 0xb4c6c74653814e 0x7ba464cead0532 0x126c0cf8621112e))) (q (q (w 0x53c24b829b04d6 0x5440b5801f0ca6 0x21bc3db820d1192 0x26344bd85771d5a) (w 0x335c1dc886b13ae 0x190443389bb069a 0x1ea42ab8ded136e 0x9ae44d80a704b2)) (q (w 0x26ec5d981bd1995 0x1ea42ab826b02e2 0x9ae44d80a704b2 0x26ec66b80d91965) (w 0x1ea44db826b00ca 0x9ae44d80a704b2 0x52414a8bd304a5 0x12c42c6862d0296)))) (q (q (w 0x5dc5dd83750ae2 0x29c12c87a904d6 0x9666f689b71136 0x9ae3d7851d0f79) (w 0x96451a429584b2 0x287a12cc29500ce 0x2aa14acc91089a 0x245c26c465384b2)) (q (w 0x1c06b83bf0f53 0x1b0a433c65304b2 0x14457c87e3034e 0x19243dd87b70a42) (w 0x8cc0038979136e 0x363412c81e91466 0x1486433882d04b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(5,145141507874825),(9,869295339906777135),(14,119310837670039),(16,123159329751184),(18,62871522110316105037914252),(26,111611974123661),(31,614091710068004932917424013468),(34,136352395354206),(35,4543799557155107736773363735101585),(37,12214345791),(54,62871780463815627174445190),(55,927828395059970182),(57,113261375897744),(58,1288079525166710815),(64,1053939631262097546),(70,1089990971020722311),(80,62264992809347477924413502),(99,27202970889757340920266758),(112,73450766905726962924519583),(123,105563720261665),(136,911198830801340127131095220271),(147,85771571437601),(155,1013416029702013078),(158,12886196287),(162,1941645),(163,222104838832168),(177,968375087236645023),(189,69520023853914703256535174),(194,3837346149131429994513),(200,1504258906900848719),(202,101716571013289),(205,13577348630436500594705),(206,70124486750212318741971080),(214,32038452901873012317683722),(217,14497276039),(228,1053944579802652841),(239,74962366969657562588463238),(241,129206173704365),(243,105562780344367),(244,73450729886136376067539078),(251,136351723561054),(252,4021768550023894081576),(253,986399382491603083),(267,6973639411135840378912),(275,869295894763380881),(277,86867257516055),(278,105564995960976),(279,102815746965555),(285,28411933724469953783218207),(288,128657893728352),(290,34456525915544702910005266),(295,8966135553749580988598),(300,12282028127),(309,14631026783),(312,8117522243524672831628),(313,56523849801464234482458656),(315,73751411801024293963628692),(317,905283454122754088),(330,8929206034605582499975),(341,846779545021571229),(343,10671448080),(345,864778000343506977),(346,1058470171944280203),(355,1414163272303001642),(356,1414163272303001626),(357,1414163272302936090),(358,423370803921633306),(362,6899906541816393212043),(380,986394433817034909),(381,1360145915297792047),(389,1089999760805240941),(391,423374103060561962),(395,1414162722278776874),(396,1072111691360620170398830813226),(397,12618090910408166268998),(399,11437373169657520209951),(411,1099011914171326642),(412,8043645193034236928064),(413,7600923336364719194145),(414,8486367051903113371681),(415,3579091738696767463456),(416,118211593576471),(419,216059672625224),(432,25994783138088232987738118),(433,30830781564451929039388678),(440,13825720415),(443,8523413693231168536710),(445,8486479672687237652682),(456,1094502817254269082),(457,127007083249801),(459,74054823978158554413744268),(460,240188780772681445136163659798),(461,1094503917571063974),(471,262466865186226001313681178634),(484,70730683825120790760251596),(494,66498484158208914712928410),(499,1504258906229702735),(502,12322906976431257542726),(507,7969961829225159319755),(522,29017319088589939268976656),(528,63145794013751172247063839162172342312),(529,1585320401323024416),(530,1657391190574424112),(536,544999883657510952),(540,856689267197407851383156326406),(542,34457559077345613054541842),(551,8486430102296889712670),(562,134706416476340),(563,66498705325465972417667212),(566,9150675058678522634447),(568,6936786507619185672332),(569,73148498570861901555875974),(570,8633724777281293246507),(597,4427619445341766123592),(602,136903762043084),(603,284758551601751309691830812694),(604,1094503917571113162),(631,1837521980522823709),(633,14315218390085811142728),(644,123160135155868),(645,12986944728738331623441),(647,1008927826727501980),(648,522470889196339260),(649,1585320400987529296),(650,12987052816778924777545),(651,240188175866973202366140203030),(652,5030636812392517770641665379778620),(653,111829881547431942942285874),(656,4929204959147056736617429174829151),(657,8080642281019676876895),(659,1657383493254381585),(667,86871888756769),(690,8633490607695070879806),(703,13208413748962376736809),(709,1121524414548639913),(733,986394433816969373),(770,1121529913046393045),(771,1121529913046163637),(774,1103498469489172659),(778,114861530212022954393804848),(787,75264598406563314047271062),(790,15638143161),(801,28454928446),(806,213856219643910),(807,100615985488010),(808,216055242899462),(809,963870936175665247),(810,213308745809960),(811,213310893555784),(812,222652312666118),(813,224851335921670),(814,224853617901608),(815,3449143),(816,176478797561904),(817,3579091739247529934880),(818,3547451),(819,32342234076958386819817532),(822,3350797),(823,3481873),(824,3514641),(825,3547409),(826,927827290380312637),(828,3383583),(832,3514655),(833,3547423),(834,19345063877848428003524636),(835,216057524879400),(836,28991799358),(837,1269894),(838,3187043),(839,990912328437547147),(840,3186983),(842,30829305680793252013359110),(843,3186987),(844,1040450275608092807),(846,3350827),(847,1445689568468000810),(849,423372452987748390),(850,232756908816962648371146121258),(851,3547439),(853,9150679564477508681926),(855,2332638055365613277248436169867286),(856,91282533493058972573630511),(857,31435871654542306642878486),(858,10588710351726105116694),(859,3547447),(860,4427475312559356477480),(861,1040455771018895529),(862,13577348619989999321136),(863,3350841),(864,3121467),(866,1360121175480803366),(867,1711434386572542012),(868,6937153602757642903437406078885910),(870,10551929453568162258970),(875,2892097),(876,3547457),(877,3318099),(878,195168951697480),(879,3318109),(880,104576031414278396255133725),(881,8634004018602950934590),(882,222656742391880),(883,224306009833544),(884,59485062437019035034756677438475403335),(885,1117026313419071698),(886,8929264565456276480169),(888,3383631),(890,3481935),(891,3514703),(893,32342381650910976496230442),(894,3948017612972844769342),(895,968379485283147839),(897,3449175),(898,8486466157489234174016),(899,3514711),(900,1657384043413250121),(901,199018786078794),(902,3416411),(904,3514715),(905,29017651170518961222123548),(906,396364600662482975),(908,1824024375511933004),(912,282266651374322594358569009170),(913,3023201),(914,986403780672577675),(916,114363102478407),(919,120410617757789),(920,601708380703094824381023699078),(921,3449191),(922,11585073225236054728730),(926,36271648864101102147436584),(927,1860046026913366058),(928,3416427),(929,1040430481714536615),(931,79171347292193),(932,409871001766641726),(934,968374535937318975),(935,6899911046515666509962),(936,8966135556498762973388),(937,100949254004974105169363023),(938,522476386956050494),(940,972895728220422279),(941,3416435),(942,3449203),(944,3039585),(948,986391685037809803),(950,34759827421229969580310534),(951,299616552193190518950048956448),(952,73148498426729119146492038),(953,36574286174413573820260414),(954,100617260548231),(956,481936843349671996),(957,25569247294),(960,1581152),(961,3383667),(962,522476936711864382),(963,28186492990),(964,103915929870504),(965,34760417753075723381891134),(966,96716463925155532466552861),(970,105564794388529),(980,120410080493663),(1019,100067236364351),(1020,91282533294896197566595102),(1021,105564794503231),(1025,1008901983707070513),(1033,9150593984536427307062),(1041,9150593984536695742522),(1063,846818694760842776950768074774),(1072,8670956116774760267930),(1079,1581151),(1080,1504255607157899334),(1081,14832836817),(1082,3383655),(1083,2941249),(1084,2629919),(1085,1117019166458323040),(1086,15436030057),(1087,3468280653922062172192),(1088,1400966),(1089,10588723866373680660512),(1090,102816283074587),(1091,3449209),(1092,299616551602750575809202159648),(1093,9150625516330956480680),(1094,1237130),(1095,8264979067335235330075),(1096,12765628834200420605963),(1097,1094503917638443206),(1098,3383599),(1100,105565331505215),(1102,1693419988130259032),(1103,8486484160886587252763),(1104,2892063),(1105,100954456558823269683101783),(1106,28723363902),(1107,355818457570467866),(1108,423372451981025302),(1109,27716730942),(1110,1058466873409249419),(1111,73148646149317541103878282),(1112,3579078221850369851423),(1113,3579091739248066805792),(1114,3579091737048506679328),(1115,133605361377418),(1116,14362591327),(1117,711647912471961630),(1118,3481959),(1119,4464634540025644253246),(1120,1058466873409683663),(1121,481928594797748241),(1122,1117019716349132998),(1123,1663110),(1125,9150679559526753427591),(1126,129758144356491),(1127,8929210537654111912075),(1128,13614057440758265421832),(1129,91277699689437103546294314),(1130,1094477526137757846),(1131,481929144553570351),(1132,1094478076094898346),(1133,1441187618644942880),(1134,4464634535077439062072),(1135,1292567181137403946),(1136,837712415536955408),(1137,101167352135703),(1138,105565331374143),(1139,105559626096671),(1140,120960977592459),(1141,1040440377856114857),(1142,12987052816778052313120),(1143,29319698112943136233275424),(1144,1008911880251637793),(1145,13577348622738778431536),(1146,1044962120431952007),(1147,34456378341592113233592338),(1148,11437526296992653131814),(1149,968374535937319046),(1150,1441187618846343216),(1152,1711434386102509621),(1153,1657391190573965353),(1154,13651644520637265666130),(1155,129758144053387),(1156,102266998014131),(1157,220455571390504),(1158,1044962122311065775),(1159,28412155107915735916339222),(1160,102816082649222),(1161,846779546028163206),(1162,1585320401255530513),(1163,1810527),(1164,11806208974139200765984),(1165,3514721),(1166,3121473),(1167,119861130018911),(1168,8080606243977126191259),(1169,102814874558598),(1170,3383643),(1171,240188780772735502628699062304),(1172,6641625096034969722911),(1173,3416379),(1174,2580767),(1175,707150362641645626),(1176,3121499),(1177,87421711769734),(1178,3099395317540793450536),(1179,1013431426891784399),(1180,1040449725382910154),(1181,1094495120471548102),(1182,119861130412127),(1183,3481903),(1184,13892837510),(1185,123709286916303),(1186,117661569892447),(1187,120407194820742),(1188,1032536902406401416674587140127),(1189,2810143),(1190,463922442357047343),(1191,1040432131183337622),(1192,3416445),(1193,9150593972441799458873),(1194,106114953126063),(1195,213862662881379),(1196,103366643826827),(1197,102816283836555),(1198,1589804756543856682),(1199,8929282601847367581901),(1200,1967626492090138453476072975892512),(1201,102815008776326),(1202,3984965147614729855008),(1203,1062978718233223343),(1204,102816619585650),(1205,1094495670428688586),(1206,120410416439430),(1207,1094504467595583658),(1208,2892111),(1209,64987511112390551941013536),(1210,1094503917571162290),(1211,2744607),(1214,990912328639307915),(1215,1044962120432017583),(1216,8929260079443331440723),(1217,3468280653921256734749),(1218,123702105399360),(1219,1053928081825734717),(1220,1117012564959494239),(1221,1612355193964904486),(1223,28412155089901337406857238),(1224,8633787858466026315806),(1225,8929278060856559296542),(1226,8634085096041432768608),(1227,8265123215508995563547),(1228,28411527860064937077628950),(1229,119311441690719),(1230,3481969),(1231,123159933321309),(1232,15906513068),(1233,3383659),(1235,14362787991),(1236,136351858475181),(1237,8929070911221921120426),(1238,8634062630277010899082),(1239,13892837514),(1240,14056711752231344865312),(1241,35062243262501873290510368),(1242,8486484158686758821927),(1243,1835103),(1244,3121515),(1245,8080642290364921733215),(1246,1695903),(1247,4464580491881910616120),(1248,118208171532426),(1249,102816753819802),(1250,8633918497494601515146),(1251,3099395317538511470598),(1252,1918659564040838266886),(1253,13892722826),(1254,1116979576859156510),(1255,13892837422),(1257,11142315339769518088230),(1258,9150639008432972570679),(1260,481935743032721456),(1261,1666398390298755122),(1262,136343804387383),(1263,9150639005139001606187),(1264,8929066404873313271962),(1265,972895731106103367),(1266,108202661326189092844003375),(1267,927847081589579835),(1268,1711431637323751453),(1269,129207784136843),(1270,15772434571),(1271,96718529974004236018909216),(1273,7084261359569871495198),(1274,11745353866),(1275,102266259734699),(1277,3481963),(1278,103916332564659),(1281,208914390679612),(1282,1117026313418735794),(1283,1035946125889749142),(1284,8486470663288824971398),(1285,1013428127551529110),(1286,1094495120404332698),(1287,202317320814640),(1288,1013431426891849943),(1289,864776894657568827),(1290,995413729243398294),(1291,968388282987135177),(1292,864790646137094288),(1293,1013429227600117964),(1294,123709622509772),(1295,968389382498336903),(1297,1013428124329918599),(1298,136352328261805),(1299,1013428127350177942),(1300,121510196502728),(1301,123709890977992),(1302,8634112159971199967296),(1303,1914089222441615402),(1305,8486326530506415587462),(1306,14631419999),(1307,17833685210871661313736710),(1308,136355885252797),(1309,1094477526070509718),(1310,14630510679),(1311,123709286916241),(1312,14362984543),(1313,1094477526070542490),(1314,869297544030929050),(1315,8486430115490425069607),(1316,126447528566823),(1317,977398780709625990),(1318,1657391190574112809),(1319,103916265373863),(1320,1094495120471548054),(1321,133605831188693),(1322,1094498968963555482),(1323,1368202),(1324,96768768688283),(1325,1058466322915647686),(1326,118209782145162),(1327,136355885293748),(1328,29319808829427026774695958),(1329,120410617782426),(1330,1094498968359362743),(1331,4464630031477811691576),(1332,3468402267056396288026),(1333,436899747296043070),(1334,436899197137535038),(1335,27506161805062804009533446),(1336,127007620407462),(1337,8634067138824709456076),(1338,11806208975238510936093),(1340,9150679564477508575415),(1341,1058449279075721350),(1342,64987548258139110620332170),(1343,1067482319471222954),(1344,1040449725517127830),(1345,1558298803491651610),(1346,1013413832088191132),(1347,106114751733806),(1348,1099011914909311159),(1349,134156727762995),(1350,436899197540089888),(1351,133604757151925),(1352,102815746965565),(1353,1657384043480358991),(1354,8966176068551893532811),(1355,11806208974139200831536),(1356,423371354281492506),(1357,27918057534),(1358,8670987639222433071242),(1359,3579091737047298474013),(1360,1053937981860438171),(1361,226507180834876),(1362,32644391623271515362295840),(1363,7708187195749282681807231766986832),(1364,7600761199081552584785),(1365,3468267139824309649430),(1366,118761685926023),(1367,114363102478471),(1368,118211594543239),(1369,423374103060545568),(1370,1117027413668823244),(1371,8486475169637500305608),(1372,13577290080341602082863),(1373,74962440756647601322213550),(1374,4464535439940503592992),(1375,481936842544365616),(1376,136901614297260),(1377,1612355193965133894),(1378,824256049930616982),(1379,100953940049925980071526479),(1380,1040455771153162409),(1381,1121523315976364201),(1382,1121529913046130869),(1383,73450914556265487358607560),(1384,8560329705974331457736),(1385,1040455772629557383),(1386,1058469622188753101),(1387,12617969311018801094687),(1388,12765845008632473411666),(1389,13356541721272637874250),(1390,1117026313418997970),(1391,36272091640008665385730100),(1392,27506272503543844001349638),(1393,981897982156300423),(1394,12765628834750780792858),(1395,69521536631065378811396296),(1396,8707921672962785788108),(1397,869297544366366874),(1398,32643948901414845911793696),(1399,851278747542053002),(1400,1040450275608510671),(1401,73450730016758360065032392),(1402,87971601760395),(1403,100953275899617768179892303),(1404,95667175825457),(1405,136355885326525),(1406,990912328303329419),(1407,1819489987075645484),(1408,133605831123122),(1409,8634058125577939419334),(1410,24361287742),(1411,123623216985053249566662666),(1412,224854490456104),(1413,26297235985448724523532298),(1414,9150625516330956423214),(1415,8117288055794293702795),(1416,23287545918),(1417,233653469315120),(1418,3911169165215450349574),(1419,128654538801323),(1420,4464535439940503601184),(1421,1032515441575013017177448480794),(1422,264944558653512676857186967592),(1423,127008023044234),(1424,120960976576539),(1426,3468267126628559306774),(1427,12322888963682015502343),(1428,355810211233259542),(1429,6937128844260749150472459382349894),(1430,3468280653922062237728),(1431,29319845682374531277381654),(1432,129207784677578),(1433,1058470171944542412),(1434,118761684787223),(1435,10671497350),(1436,1302673),(1437,101167351095319),(1438,27506272508047443628711954),(1439,297137346941367964621597106216),(1440,9150625516332567298183),(1441,1058466873409667279),(1442,490938543704014888),(1443,481942341042176062),(1444,202317321011280),(1445,118761684885527),(1446,31435023081800216468652064),(1447,1558295504352436253),(1448,14430126215),(1449,9150566911255912357917),(1450,1666456664415027250),(1451,12766097270135124099163),(1452,136354476007629),(1453,13873608934620693921833),(1454,208914994782300),(1455,8377170021388453065394537611518026),(1456,8929206035155875651785),(1457,1666456664482406450),(1458,67133519155187911042231414372339908647),(1459,1121523315976626377),(1460,9150679564477508780242),(1461,702640713217220636),(1462,1094504467595583690),(1463,1044962121573015718),(1464,12322848430735546228806),(1465,222108463186019),(1466,1630361895557636173),(1467,8523368657785053659340),(1468,1711434386572664924),(1469,8966104026352293486731),(1470,1058466873409224843),(1472,1058466873409265798),(1473,127008761258150),(1474,73450951463264434129682638),(1475,1040450275608019079),(1476,1089973926376063130),(1478,15200409884801068564512),(1479,846779546028187787),(1480,1058449279075721355),(1481,777500098112323837167787278395),(1482,1441218405574598697),(1483,1845914700889494800027447644577810),(1484,8006855317920656318642),(1485,14020070482157679116345),(1486,940931148386984615847521665084),(1487,1058470170937868475),(1488,202317119627341),(1489,202317119479885),(1490,8929264583050610270409),(1491,111838699131638170830815314),(1493,1094477526137757862),(1494,121510733349021),(1495,972895730502123655),(1496,8560329705972183711912),(1497,1089973376687325334),(1498,8929264565456209174663),(1499,12618090908207934595091),(1500,71032730754029767500349595),(1501,1040450275608289415),(1502,1288077325875019807),(1503,8929215044004330766538),(1504,11806208975238712459296),(1505,1441187618846277664),(1507,32039854976035745423245318),(1508,255044061059643080644877484079),(1509,17531343052985563827470346),(1510,4280162592940142247998),(1511,127006881423459),(1512,842273747646120104),(1514,130306826453197),(1515,986403230916870298),(1516,1094478076094898330),(1517,1657383493724545103),(1518,1121529911972421813),(1519,1914087023150121030),(1520,9003105606939157643476),(1521,73450729886136926427529384),(1522,9187573052624927908041),(1523,100066162565259),(1524,8929282601847367581903),(1525,1044962122311327951),(1526,1058466323519676623),(1528,118761685901447),(1529,13892722822),(1530,1695889),(1531,1121530463204868153),(1532,1121523865060548665),(1533,194071050715184),(1534,986399382491603098),(1535,224854490382385),(1536,183624952045642),(1537,34456489031063754745643026),(1538,120409073868934),(1539,28454928443),(1540,940870701837821535947617566792),(1541,1058460275534569670),(1542,846779545692659851),(1543,1044962121035997319),(1544,133055538471123),(1545,1117019716349272262),(1546,436884902009831455),(1547,299610809426571919645968105504),(1548,3837359667078278545440),(1549,1040432681274703918),(1550,12618090910408166268950),(1551,436897547668766752),(1552,1008893188419747873),(1553,423371354281426970),(1554,106115557187752),(1555,106114953125934),(1556,1360112928808026143),(1557,1058448728716075162),(1558,1094503917571096746),(1559,1711427238203187229),(1560,544995485342662708),(1561,1058448728715903115),(1562,103916399558813),(1563,1842004685268148230),(1564,11806461178467313950752),(1565,114859759193963849717293088),(1566,1747432393037717551),(1567,1824007878944710662),(1568,123709890822301),(1569,102816485294234),(1570,68010231737541454230691894),(1571,986391685037899933),(1572,11437373169657520111647),(1573,11437499272096421175318),(1575,1058449279075868826),(1576,1094503917571219669),(1577,13892968586),(1578,1695919),(1579,119861331779735),(1580,1094478076094881962),(1581,71032730812578762820239498),(1582,71032730812578761746538634),(1583,8929061901823173116039),(1584,118761685434503),(1585,1040428282691272873),(1586,8117553796212875042955),(1587,1837535176273002568),(1588,11585037196439035723823),(1589,927827291655610449),(1590,13651113095330338922551),(1591,233662126358576),(1592,972895730300936330),(1593,1950092726733496362),(1594,986407629500252314),(1595,864795044317855900),(1596,864795044317896860),(1598,1094498968359354550),(1599,130304208887976),(1600,1711431637256339501),(1601,1094498968963571890),(1602,1094498968963571893),(1603,18438037404183536125165574),(1604,3947963555482121273361),(1606,8080642289268698595479),(1607,8523413684433464967302),(1609,1630427866859126826),(1610,8929093429220057890970),(1611,15906611372),(1612,1040450824424702118),(1613,1414162721943052317),(1614,1040449725651321031),(1615,69823804979453883109982342),(1616,837748699420827695),(1617,129206173646957),(1618,1058470170803388525),(1619,1878064824006098994),(1620,3468267135425726201894),(1621,11437499272096421175334),(1622,1044962121573064870),(1623,128107534688406),(1624,1058470169796755610),(1626,15503999111),(1627,8523368657785053610134),(1628,73148092724470733335642251),(1629,17833574512392270791196678),(1630,8670987648569691291822),(1631,12322888959833724805151),(1633,133055739773139),(1634,8486511180284925698087),(1635,1040450824827379878),(1637,129207784546474),(1638,1657381842778980369),(1639,1491007),(1640,968374537145409671),(1641,1008892084880941117),(1642,1035907085977919535),(1643,1058469622188712090),(1644,842261101920100502),(1645,14630527069),(1646,9664471121),(1647,120406858768467),(1648,927847081589481519),(1649,355825057190625311),(1650,164378196393990),(1651,17531121683048928624328710),(1652,846779546095444138),(1654,842272098110234792),(1655,1433759),(1657,1094503917638443174),(1658,127004733890631),(1659,121510666354899),(1661,8966085996007778377863),(1664,11745353862),(1665,10671415342),(1666,4464639043075850993704),(1667,10551893428619433992218),(1668,12885418031),(1669,12886327359),(1670,12886204479),(1671,986391685037899935),(1672,1860050425496617010),(1673,981884786002575423),(1674,7600878270131204579382),(1675,119857237205085),(1676,1089984367642452046),(1677,601709891971112877298493800648),(1678,1089950282781990928),(1679,103366643630219),(1680,1414234198319259698),(1681,8486321992267675230262),(1682,846779545021571226),(1683,1117026313419038930),(1686,10603716663),(1687,12215107647),(1688,842274846889312426),(1689,121510666248348),(1690,128653464543262),(1691,972895731106365598),(1693,1433745),(1694,129758144512139),(1695,13577348633185682464815),(1697,990912328639144093),(1698,13355929156955920621615),(1699,981871586695684126),(1700,1094503917571219657),(1701,1121523315976298665),(1702,129207314768006),(1704,11745239178),(1705,13208386729564038815782),(1706,136354474958935),(1707,136354475982937),(1708,36573806509522563510165566),(1710,96768768655499),(1711,1843264),(1712,516155),(1713,129758144094347),(1714,1008921775722152029),(1715,927841585306673206),(1716,32947176566072373462532136),(1718,108202698242195238399959087),(1719,224308023345251),(1722,3948040131520535953440),(1723,199018786078762),(1724,1117019716348870822),(1725,4464603011529381937192),(1726,1504255608164573254),(1728,1058472370967634059),(1730,8707921672960638042284),(1731,100617059360906),(1733,1008919575893114961),(1734,13892968582),(1735,129207784276138),(1736,1117021365884239977),(1737,8634098664021563957402),(1738,13355924648408021327914),(1741,10603716655),(1742,9150679559526753444023),(1744,1013431426757615773),(1745,15772434566),(1746,18438258805648117498970122),(1747,1693419988130259000),(1748,1058449279075877039),(1749,1099011914909573335),(1750,1094495120471548039),(1751,990912328102273181),(1752,1058466323049701515),(1753,6899906535768945041562),(1756,1094477526137757831),(1757,6899911046515666509959),(1758,29319550543490297289408561),(1759,1269911),(1760,968374537145409674),(1761,8634121186418619629703),(1762,12349530247),(1763,102816283967627),(1764,1040432131317530791),(1765,12349530250),(1766,1878064824006230066),(1767,129207784317098),(1768,711647909250457630),(1769,120410617364555),(1770,1040432681274720431),(1771,4464630031478080127036),(1772,601692659760069931654302892058),(1774,1040437628540108969),(1776,930967483828784874551069016104),(1777,8523364137141049614495),(1779,1094495120404078731),(1780,120410617364619),(1781,1843320),(1782,2039903),(1783,1917037),(1785,100061396852759),(1786,8486484121854260568154),(1787,8265123242997524987979),(1788,102266795712559),(1789,117659958239255),(1790,8633913996085943459883),(1791,118761685925911),(1792,711654509138894875),(1793,1878060425422651434),(1794,126034464712438064106168349),(1795,9150620988537844391975),(1796,1094495120403939478),(1797,1094498966815842487),(1799,11843201538727830872090),(1800,133605361377415),(1801,87971601793159),(1802,11806208975238779494432),(1805,93694038682141518159069203),(1806,1819518574713471016),(1807,1819518574713471015),(1808,10603733055),(1811,1630361895557357615),(1813,1099011913835569335),(1814,3948026613573687312401),(1816,222657614946376),(1817,9150449854505146466472),(1818,36272091640008664647409713),(1819,1103484725190942859),(1820,224306882388040),(1822,36271648864101102483046444),(1823,1117019716348993711),(1824,10847144907794660253719),(1826,1842038771873669164),(1829,102816284008587),(1831,1013413282802032797),(1832,1657388991282389040),(1833,113652604392406126262943792),(1834,13208413748962376736815),(1837,1914089222441812010),(1839,1040455773099507878),(1840,183632065732687),(1842,1058466322915647623),(1844,1751932692720738310),(1845,481939042507120682),(1847,13208337187768711716937),(1848,1657381842779119633),(1849,1094498968896454834),(1850,3579087224650907090984),(1851,1751930493697449994),(1853,27716730939),(1855,162181455118376),(1857,17833574498879822037737478),(1859,1711431636585504828),(1860,8195009592078595304595239553302568),(1861,91276187042908412123127846),(1863,73450914551752541345202310),(1865,824246703410593937),(1866,6368958884011645846577117779017768),(1869,34760565381074806249078826),(1870,13208337187768711635017),(1871,423374103060537376),(1875,13651135613328006242354),(1876,1117012562409168989),(1877,127558852329543),(1878,1058458625931436205),(1879,113259362132049),(1881,1121523314097201318),(1882,1103503417291497651),(1883,136351656190009),(1884,136352327213111),(1885,127558851551271),(1886,117659959279639),(1888,3468280653922062164000),(1890,1040455772226789511),(1891,9150404794861318774800),(1892,1062978719373934731),(1893,981863890114289680),(1894,119857371906203),(1895,28413114347620815381717014),(1896,32038674240282247750041606),(1897,806196014372839450),(1898,6491118844266153468708620952002592),(1899,8043744286519219970071),(1900,225330477396380492665574211590),(1901,29319919523410516331724826),(1902,1002817873485658216164776730630),(1903,981871590655615111),(1904,3579087224651779645480),(1905,1116978477548445757),(1906,297140974715045566830726447156),(1909,3468397749161574006815),(1910,1044962122311082153),(1911,4243174508307478405146),(1912,6604614473612960137271),(1913,1094478076094881946),(1914,128656685768782),(1915,9150512902143969075257),(1916,111829881506892948957519927),(1917,1053962166686457949),(1918,1824007880823758854),(1920,1040455772025462919),(1925,108203104088588605979025455),(1926,106393515834324199324500000),(1927,927820693310414895),(1928,8560118009301033877543),(1930,127006881423399),(1932,86867928686625),(1934,86871888371745),(1936,9150566947541339070491),(1937,79171347423311),(1938,106393072833217414673694752),(1940,1116978477548707933),(1941,927827291655610446),(1944,13825220689),(1945,12987435622747385593888),(1946,86871083065377),(1950,927794855727005758),(1953,14020579451587936239676),(1957,1094477526070509703),(1958,8966176086145354850458),(1963,3579091737048439570464),(1965,7121285486749087408273),(1966,990912328639307910),(1967,1040450275608486038),(1968,4464575988282283245624),(1969,66498041368780108440174737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546947,get4 s2546947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184361c259000d 0x14865208521105b 0x194a433c1bb05bd 0x136a329c6c300c2) (w 0x18c01b89ed0e62 0x9641de86530d86 0x35c3d446538a42 0x193e4a2864f0786)) (q (w 0x16b45e1891d185d 0x147c2d488210fa2 0x28cc26e87bb0bd2 0x45c09880390f2a) (w 0x17c26d84d9152a 0xf0c06b804d022a 0x21bc3db864f000e 0x26dc2908653128a))) (q (q (w 0x191456e451f84b2 0x26dc4b684d309f2 0x2952290c44704b2 0x191456e803f01a2) (w 0x1c2238a65136e 0x148450480a504b2 0x283201fc44704b2 0x96400383c3006e)) (q (w 0xfe28f803f0aaa 0x147e400851d0fbd 0xcba290c94307f5 0x1b643a5876b1ca6) (w 0x9aa2d4c73710ea 0xfc51a882d007e 0x193e06d8cb8807f 0x134c220848f0a41)))) (q (q (q (w 0xfdc2694521936e 0x1dc21fbc9430882 0x136406d852100c6 0xefc45c803f04b2) (w 0x32341fd45218d86 0x22e44db853d006e 0x14f629086c3077e 0x13e429e8a0b069d)) (q (w 0x22e44db852109f6 0x14f61dd84d28a43 0x1486135852106e1 0x147642c851d0fe5) (w 0x2efa329c0d70d1d 0x13621edc34d07b6 0x1cde4a38731918e 0x245c29086530d85))) (q (q (w 0x28940bd46c39482 0x28cc3b48c770292 0x4c4003805f0ee2 0x2944a38115026e) (w 0xfc12c89b70d86 0x4de4db86450a42 0x11ca0bdc82d0a41 0x4dc0bd893d014a)) (q (w 0xfe12c803f0a42 0x1a09bc0d715f9 0x8340f9417b91d2 0x14860f987b088e7) (w 0x1b0e520882d1171 0x1da606b803b09b1 0xfc12c88c71271 0x1f7e1b887a98d86))))) (q (q (q (q (w 0x20b624485591189 0x172a29ec53d14e5 0x96439b4859841a 0x14ec65b47378fbe) (w 0x45439b84fb09f2 0x26dc3ef80a5128e 0x28d4361803f04b2 0xf0c269453b8f52)) (q (w 0x3c542e7473794e6 0x1d7c353899d03e6 0xff401f86410ec6 0x1104578475f8a76) (w 0x14ec20b8943143a 0x1d7a3b1c03f136e 0x176c031851f0f2a 0x11b44c485490bea))) (q (q (w 0xdbc20d86450c92 0x2bc421480070a3a 0x14ec20b8259143a 0x1d8c01f8371136e) (w 0x2bc228ec8b906e2 0xfc4a18a1d0886 0x26dc29d8371082e 0x11147ae451f8a3a)) (q (w 0x147c48f8943126e 0x9644db83710a3a 0x14fc398451d8a76 0x9644db8947022a) (w 0x28d428e80a50a76 0x105c1b78a2684b3 0xfc4db80a504b2 0x1bb201fc51d0a76)))) (q (q (q (w 0xfc36142599592 0x147632086ae807f 0x147e32089b10c75 0x2b543b584291a21) (w 0x26dc24d8a1d0c3e 0x1e0c21489da8a77 0xcc404886cf092a 0x14ec2a381170a3a)) (q (w 0x26dc320823d05d2 0x1ec228ec2a30bea 0xecc50e453b837a 0x2412357c9b70a7f) (w 0x17d444e876b0f06 0x156423687c50f82 0x1abc26984290f8e 0xdc44db86450936))) (q (q (w 0x296c24488c08d5f 0x34da357c3710d5e 0x2fc40bd46c3807e 0x5ee45c86af06e2) (w 0x5ec20b899b07ed 0x5ee45c89b706e2 0x9aa1fbc3bf0c9d 0x14fc361417b82f6)) (q (w 0x111c26989b706e2 0x245c13588b902f6 0x2b745148b3082f7 0x102c644426b94a6) (w 0x204440d8797101a 0x202c461882e86e3 0x105e425886d0f56 0x1b5420582191625)))))) (q (q (q (q (q (w 0x22241988d191a3a 0x4943c746af8c82 0x1bb617b86af0d87 0x190424d830b1111) (w 0x1eb417b86ed0d86 0x122c531430b8936 0x5ec18580cd022a 0x1a185c9b7143a)) (q (w 0x5ea398c17b00a6 0x134398475f80a6 0x105a185c17b0616 0x1c291875f00ca) (w 0x26dc2568a1b026e 0x33467d441782f6 0x14f463a800701b2 0x5ec20b830b088e))) (q (q (w 0x15143db8eb9146a 0x26dc01f86490f66 0xfa40ee80488617 0x1bb43d641dd8b4e) (w 0x4dc1dc81dd0b5a 0x5ec4db8cd7019a 0x2b5409b84470e62 0x21bc3db89b70936)) (q (w 0x1edc75b8a1d02f6 0x1f1c4db803f10de 0xc2e48b8a350616 0x21bc3db803f1d6d) (w 0xbdc2fa851e882f 0x45c3e187c50b5e 0x198620586608a47 0x2944376c10f09ad)))) (q (q (q (w 0x4c43d68523088e 0x1edc0bd89b70a8e 0x28ac185841710de 0x8643304523936e) (w 0x4d43ee87ab14ea 0x19042a381170262 0x21bc3db817b136e 0x212c43684171456)) (q (w 0x148e18589b70a46 0x184c68c8e711a39 0x4d408b86af0a3e 0x77228fc9b702f6) (w 0x4de0bd81370772 0x7760bd86ed0929 0x147c2d68137069d 0xbdc53a86d5133a))) (q (q (w 0x4c408b84170c82 0x151c0ee8441026a 0x1edc29189b702f6 0x1f3228fc30b10de) (w 0xd3c28e8cd701b2 0x21bc3db851f0fb6 0x5ec098803f0f66 0x26dc2a381dd0882)) (q (w 0x774223830b0a46 0x28ac18589b70a8e 0x31bc09b403f936e 0x864205834f0daa) (w 0x1f743d5844114ea 0x45c098813503ba 0x5ec4db86410a8e 0x28ac20b886f0f6e))))) (q (q (q (q (w 0x26dc291803f1096 0x29ca01fca350616 0x290209bc34d088a 0x26f40bd403f807e) (w 0xc2e6c687b083bb 0x105e0bd8bf11281 0x151a01fc1dd007d 0x1b0c3d641dd922e)) (q (w 0x147e32989ae8a3b 0x12c420b45239456 0x28f401f89b70f76 0x44c0bd4641946a) (w 0x136401d83c68227 0xd2408989bb128e 0x44e4db854102f6 0x28c0878d4d09b1))) (q (q (w 0x35c5be410f82f6 0x43c4dd8b808ca7 0xd240bd85410226 0x7744db803f0c82) (w 0x290401f89b70962 0x43e17b8a02807f 0x19040bd89170a3d 0x57c4e4403f807e)) (q (w 0x77664e893a8227 0x147e3e6810f1055 0xfa320c2e90f69 0x258c692403f9bda) (w 0x1abe17b87ac8cc3 0x3182361c76902f5 0x1b0c00386ed8146 0xe361c684908d87)))) (q (q (q (w 0x1cc60d281a1146d 0x5ec4db85430d85 0x245c51a8a41007e 0x26dc2a184168d87) (w 0x1b0c51e87bb007e 0x1b0c20c817b0a46 0x168201fc03f136e 0x3ae4407417b87c2)) (q (w 0x148e0d387c2882f 0x215a2a1c9c10229 0x46c3c846c39406 0x2774198475f823e) (w 0x1fc21b8c2e906e2 0x1d8e3f587e70dfa 0x1da601f80c1098d 0x29424b81b306f1))) (q (q (w 0xfc08b85328f07 0x1f6e79a87be8f53 0xfc40d894d10c9 0xcee19d88428fbf) (w 0x202e42f81231075 0x1efa435c1231069 0x4ac3ce486f81ee 0x20d243ac8431062)) (q (w 0x2f02444c7a10256 0x21ac3f548979ac2 0x226e40587f090d7 0x3abc3d88f0f11ad) (w 0x211c003804d00be 0x249457248b99086 0x23260588ae49187 0x280a46bc03f1621))))))) (q (q (q (q (q (q (w 0x1ddc2cc8ae50586 0x229445589fb0e22 0xfc2d78d61180e 0x20d417486c291ff) (w 0x35847698dd8920b 0x294c2864917807e 0x247e5c2855307c6 0x1a49ec03f1565)) (q (w 0xd2c28349458366 0x1d1c3df496d8692 0x150e08b85428e8f 0x1344bcce13000d) (w 0x304174891692f7 0x30544a88b9a9313 0x263601f8a9b1166 0x1a8e01f815b0d45))) (q (q (w 0x1d42435c86b10a5 0x1d465c2855307c6 0xffc2018c3b15bd 0x198c36c895108b6) (w 0x1a2454d8511151a 0x1524375499b807e 0x129c21e87688dd7 0x3b6c3868093070a)) (q (w 0x2a6c76788b1151a 0x10f601f80c11ac2 0x269641882e91e85 0x245c57282e91075) (w 0xfc6b08a9b0e1a 0x23fe1d388fe9363 0x378c1b849b79076 0x225c14d8ab315f2)))) (q (q (q (w 0x2a6c4a889a5136e 0x358415e86890db2 0xdc626e8b39007e 0x1e9a4ddc8ff0fb1) (w 0x3adc47e88ff0432 0xfc6b086890db2 0xdc408b80e112f6 0x26944d889b70162)) (q (w 0xaf46b08a9b12a2 0x1fc21b8c03f09ba 0x25444d2837111fe 0xfc6b084dd1536) (w 0x199e01f866686e3 0x26c648b89b113cd 0x26c24e4c11f0f1d 0xdc626e83710182))) (q (q (w 0x2746620837d1739 0xe9c4db886d05d2 0x2dc26289a51376 0x26c436c870d12a2) (w 0x358426e86891536 0x34cc3c149b1807e 0x4540d989329377 0x24ce05289bb0262)) (q (w 0x294c56e84291361 0xdc63de83710aaa 0x217c43685151739 0x26dc174863f0b5e) (w 0x1b644a8891b134a 0x35843448a9b114a 0xd441f649b1807e 0x10a43bb84910de2))))) (q (q (q (q (w 0x26ee20386671406 0x24124d8c4dd1361 0x13741b889b10ef6 0x245a1b8c03f1ac2) (w 0x159205bc2ef016e 0x19241b842ef8852 0x1bb637688b8920b 0x1e7411289090685)) (q (w 0x204421e81170242 0x7fa21ec2bd08ee 0x10f4124817312aa 0x351473587b1033e) (w 0x17ac2f785490aaa 0x1bb43f387690852 0x3d0c3c282e10be6 0x210c77a88471096))) (q (q (w 0x25443a0870d0ba2 0x10f601f8d611536 0x241421e88ff0f85 0x2d1a21ec37109ba) (w 0x101c53587550c26 0x192442986ed807e 0x10f4420885b10ae 0xdc66b084dd06e2)) (q (w 0x1b644a889d10fa1 0x13743448a9b016e 0x212c01f82e91ac2 0x44c3e5443d9062) (w 0x18041aa89330ac6 0x3140618e010b72 0x18fc31e8b9d0aee 0xba45ca87d7122e)))) (q (q (q (w 0xdc421e87cf123e 0x1a2436c84dd016e 0x1e1c3998a9b12a2 0x3102089c03f1ac2) (w 0x15fa13dcb9504f6 0x10c432b856392ae 0x203c41c8c4106fa 0x18042ff8b8504f6)) (q (w 0x18fc31e85ad0b6e 0x1b642c785d109ba 0x1ccc54d89510d12 0x22e601f8d610f0e) (w 0xfc5b48b570971 0x195c2b1865c91ff 0x3d8430e845b0dce 0x20e42bb8ba3082e))) (q (q (w 0x203c620837d11fe 0x22e417482eb05da 0x10f42c785d109ba 0x1d2c54d870d06e2) (w 0x1e1c39988ab0ed6 0x44c28285031ac2 0x3844994563807e 0x44c15e81310ac6)) (q (w 0x17fc13d87e481c3 0x18fc31e80c10c02 0x1a2436c84dd122e 0xfc6b08a9b12a2) (w 0xd442a48ac284f7 0x20e4214849115ba 0xba43f288ff0ed2 0x140c28280e104f6)))))) (q (q (q (q (q (w 0x1c341b884dd0226 0x35843c387331536 0x288c59b40e1807e 0x62c77e8e1c8227) (w 0x102c7388b27152e 0x1fd408987ab0432 0x2c406085b910d2 0x245c31f863d11fe)) (q (w 0x1f7417485030a0a 0x1bdc3a580e1107a 0x2dc36c870d12a2 0x1a2454d88a51156) (w 0xdc421e8d6109ba 0x145421840b7807e 0x262a089c85d01c3 0x3bf440b827b82be))) (q (q (w 0x10c40a3851506aa 0x10a426283af0226 0x18040628783156e 0x31601f85b70b72) (w 0x3143f380e10fd9 0x2e543db40c58182 0x245c31f863d018a 0x254438686890db2)) (q (w 0x1ccc452891b1536 0x38601f8d610f0e 0x129c5a2863316b5 0x101c53585151526) (w 0x20c441c88370aee 0x1dac07082e905d6 0x2294455891b0e96 0x1d443e3803f1ac2)))) (q (q (q (w 0x163c26e80b712da 0x38632480b786e2 0x1ecc1528157050d 0x18fc31e80c50f82) (w 0x254438686890d6e 0x1ccc452891b1536 0xfc0488d610f0e 0x33bc4fb85a6818b)) (q (w 0x3141708471029a 0x163c15e812f022a 0xe7c26380b1008a 0x1c3455b8429098a) (w 0x31601f8d611536 0x129c537835f04f5 0x1f9c3f08d590a2a 0xf9406287ed0fde))) (q (q (w 0x131428380c307c6 0x10a42318769098e 0x2dc26e8045156e 0x2a6c386896d0a12) (w 0x1e1c39988a51236 0x35841b880e10ea2 0x2a3c0a740b7807e 0x1ef405b87c68187)) (q (w 0xba46f7863e816f 0x358454d8951136e 0x2a6c4a889a5007e 0x31601f8d6109ba) (w 0x2f9448f8c410ea1 0x150a070c0b7018a 0x26243f34113809a 0x44c43a43719062))))) (q (q (q (q (w 0x44e01f8843067e 0x358408b899b0f7d 0xebe7098880867f 0x1e6a089c33f0225) (w 0x4b40898837122a 0x18442d383af022e 0x13141cf88a51236 0x2adc21484c70162)) (q (w 0xfc6b08a9b0e1a 0x1ea41d785a68227 0xba44188837080e 0x2c41cf83e30226) (w 0x118c26384c50a0e 0x174426e8ab70852 0x229448d8a9b0e1a 0x25b428480c51ac2))) (q (q (w 0xfc05b80e10c8a 0x2b7c1c48e9c8227 0x15240cf82c704b6 0x144422d85a10b4e) (w 0xe841f182e914d6 0x1fbc3f287ed073e 0x118c3b484c50a0e 0x18446b084dd0852)) (q (w 0x44c1b88ab7007e 0x1ccc062864512da 0x2a6c3c386650e1a 0x174426e80e10d12) (w 0x31601f80b71ac2 0x16545ed8351179d 0x1bc44d1899d07da 0x16bc20387770efa)))) (q (q (q (w 0x2b92070c3a71406 0x1a089ca031262 0xfc73d433f8d32 0x10f6495894886e3) (w 0x1ef405b86470189 0x31601f8b5e816f 0x2da288c11b0f59 0x137453545158a72)) (q (w 0x1ee43df849b1ac2 0x210205bc0b70a2a 0xe9c3854515880e 0x158e79e87be8a87) (w 0x20c43f3811f0f39 0x105c555880e8ed3 0x1a6447d477d807e 0x108c062871a8f07))) (q (q (w 0x21d601f8f32818b 0x20dc3ea811b0fd9 0x101c3f342b38566 0x23ee0538bae9173) (w 0xcba47fc7470f6d 0x26a41a14905841a 0x125c00d8c8e922f 0x154c498c3691706)) (q (w 0x252656187ee9267 0x2aea4aac1a71925 0x1fd24abca89049a 0x212c3ee886d0dc2) (w 0x31143678b19124a 0xfc26e8eb7066a 0x1f947028a9a8dc3 0xfc418883b0f9e)))))))) (q (q (q (q (q (q (q (w 0x1edc28887ae9313 0x2b742a485428a23 0x199c3bb84291346 0x1f3440f82f70a3e) (w 0x2cb228fc8211056 0x20ea4cdc03f1d6e 0x1de601f899b0ef2 0xfc6228abd1dc5)) (q (w 0x2c6c05882729337 0xfc10683330da2 0x1f9405a811284e7 0x9cc418883b0f9e) (w 0x49415780068227 0x14c28e42738f5a 0xb84330427384e6 0x1e0c34c8ccf0ef2))) (q (q (w 0x16bc7018a9a855f 0x19d417b87d9074e 0x8043d88ce9033e 0x1de4370899b05c2) (w 0xfc26e8ccf1312 0x1ec43fd81128cc3 0x1c4ac82e11c96 0xabc3308bbb049a)) (q (w 0x137405b851f0a1a 0x44e28485390a82 0xb8426380b11a49 0x333c54d87790e1a) (w 0x36740b146d1807e 0x1a368c5550da2 0x77c5448a051c6e 0x1b44330824d1196)))) (q (q (q (w 0x44c2aa8ab70852 0x2dc28f850d1a66 0x142429c854109ba 0x144413987b68227) (w 0x1dec7a141138226 0x1dec087451f807e 0x198601f811b0fe2 0x1bf43a085f315b5)) (q (w 0x1b461d38a9b0eaa 0x262433087d10fb2 0xde2330c03f199e 0x26e408743798ad2) (w 0x20ac3e6881f0a86 0x1504284410f9042 0xabe1578d368dc3 0xabc33082730ef9))) (q (q (w 0x43c71586e1199e 0x17bc2a480910466 0x294c2568a15156e 0x44c1a6846308de) (w 0x142469980b709ba 0x44e05b87b4821f 0x7a2139c46315cd 0x25120f4ca3b0eb2)) (q (w 0x44c2d382af8382 0x9cc28683e307b2 0x43c6998509123e 0x43e3de85090a72) (w 0x1b42139c3131c29 0x1924087446f807e 0x8bc142410f8a12 0x143672a87c0845f))))) (q (q (q (q (w 0x1e6c1d3840b0d49 0x198601f81e71076 0x1e5a368c91d04e5 0x203a370c7a502b6) (w 0x1d666cd88390d46 0x43e2848645021d 0x2e1a3bcc24b19d9 0x2e3c003477b802a)) (q (w 0xb6c3bc82d88efb 0x28940dd8d308ef3 0x5cc6688bab000e 0x10a44f14783849a) (w 0x5dc0538a3a923f 0x2f6401e80069313 0x1bf442f403d91b2 0x189e62b86269337))) (q (q (w 0xaae181812f0555 0x150c31c8a4d1a09 0x24944ce89fb0eee 0x199c26282f50e1e) (w 0x269601f85af074e 0x140c2828da116ed 0x1ddc5538bda9363 0x1d144d1891b0e96)) (q (w 0x26de01f84070b5e 0x209c4db86eb0a85 0x20bc4d284291362 0x1374410882b103e) (w 0x1c3456c46eb8ab6 0x147c1708a9b05b2 0x1a6468049a5807e 0x131c4428b9c93a3)))) (q (q (q (w 0x22ac38689510d9e 0x1bf4436883b1536 0x17a4620837d134a 0x221601f842909ba) (w 0x31c40b48c35171d 0x14e462083691706 0x14e46678b77110a 0x140e28285030f06)) (q (w 0x256a3c1c8991109 0x2624442c007019e 0x140c4d885e90f06 0x36844988c408f07) (w 0xf2281c7830a06 0x140c4c48a8915f6 0x11bc41d45038f06 0x24c623484ba8f07))) (q (q (w 0x43c37585030c95 0xcac5074503816e 0x268c48d874b0846 0x1d2a375c4070e8a) (w 0x6ac507802b1186 0x153c396869d17fe 0xbcc375870b0b32 0x3842d7840705ea)) (q (w 0x20ac40f8827074e 0x1d160f5855b1042 0xa7410880bf1795 0xcc419981070b2e) (w 0x5fc36c86831346 0x3d0c0a7877f0eee 0x2443be82e1060e 0x7ac5ee8495155a)))))) (q (q (q (q (q (w 0xc4477a88470a92 0x162413b48c3807e 0x23d407881b10c56 0x1df416c82d706ea) (w 0x1ddc0cf873e81e3 0xb840798f4305be 0x230c2f485e301e2 0x3bd4408833b0fce)) (q (w 0x27442a48831108e 0x13742e886450e8a 0x150c4dc8a0284ef 0xe643f8473f90be) (w 0x3dc01f80c5074e 0x2443be82e10e7e 0x191426e8495155a 0x3c2062c9d10a92))) (q (q (w 0x1a078c5e30bd2 0x6ec3a185891b86 0xc1418382df029e 0x3c62f480f101e6) (w 0x274413b88e50189 0x1744322874501e2 0xdd447a40c589ba 0x88c757897284ef)) (q (w 0x1cfc63180a901ee 0xc1c167805f029e 0x9dc3be800705c2 0x188c31485ef0f72) (w 0x3c45ee8549018a 0x13742e886450e8a 0x5cc3128baa818b 0x1d1407880c51c56)))) (q (q (q (w 0x31626e85d10c8a 0x3c64238ef50b2d 0x3aca1ccc6fb0f85 0x5d42b9416982d2) (w 0x352c0a745e386ea 0x181c2f1877d060e 0x174426e8745018a 0x43c2818645016e)) (q (w 0x101c37589d8818b 0x209c3d88543041a 0x1896410882b103e 0x1a375c92305b5) (w 0x1a7c19a46fb836e 0x13408b81e70cc2 0x18bc14d8d3708e2 0x33c4ac80330bca))) (q (q (w 0x22643d88bdd038e 0xf437586fb033e 0x12442b387b9155a 0x191406285490c4a) (w 0x140c26e80b7021e 0x268c6ca87c28d3f 0x45c3df85310e36 0x33c16d8471033e)) (q (w 0xfc24d8549000e 0x1bee01f8d7c8dd7 0x191426e86eb0f71 0x2d4425a83e517ba) (w 0x3142a486250d3e 0x2dc08785030c8a 0xe643dc43e589ba 0x152449182dd033e))))) (q (q (q (q (w 0x90407b85308d3f 0x1c6c3e183a70b2a 0x131c387892513f6 0x1bae01f80b10196) (w 0x1bac16e819f0731 0x1a7c0d9849b0f72 0x18941f284290bd2 0x140c32280c50a92)) (q (w 0xe6626e80b7021e 0xcec08a804d1381 0x276436c8eaf04e6 0x1ff47a1820d0efe) (w 0xf964218831108e 0x1b6419789bb1075 0xd4414d86fb0df2 0x17a42f284910c5e))) (q (q (w 0x2c5c02682df03ce 0x1ec42a4873f000e 0x17a44ad80068d3f 0x152405b86251a6e) (w 0x162444c869f09ba 0x152405b862507ca 0x5b414843e589ba 0xf9434fc24d1582)) (q (w 0x137405b85490c4a 0x1c02680a087cb 0xd4437d40a1807e 0x1c6c37880a90932) (w 0x20ea375c03f0a62 0x10a449383a704e6 0x14c439386d90dd6 0xfc17080a101ee)))) (q (q (q (w 0xf9424d87b90e7e 0x1ec407a80f305c2 0xc140a7869f1132 0x15243128399060e) (w 0x137405b810f0c8a 0x15c2050c0c50a06 0x1624050837502de 0xe641828307029e)) (q (w 0x2dc26e85490c4a 0x31408785030c8a 0xe663688a028143 0x1a921f2c9890079) (w 0xfc42f83a71b16 0x7bc14d8f108c4b 0x1c9c36c86a7066a 0x16243128eaf0f52))) (q (q (w 0x67c0db8661029e 0x8b40f38023000e 0x349409682db022e 0x18ba011c7b10196) (w 0x162469b85e71dda 0x1c0db814f03df 0x181c49182d905b6 0x179e1068c18845b)) (q (w 0x1ee430380230459 0x226426e86450f6a 0xdd463885728047 0x1ed41f28023000a) (w 0x20dc3a383988047 0x26ec3e1422d90be 0x1ec4003804d045a 0xe40f782de845b))))))) (q (q (q (q (q (q (w 0x8b43038007029e 0x53a0f7c30705c2 0xc1c30381ef1596 0x31c42c4856e83df) (w 0x7bc0028375029e 0x1ee401180f3060e 0x137432287b50c0e 0x7be44c85628047)) (q (w 0x7ba116c03d0936 0x191426e822d1312 0x254431e41ef8936 0x15bc0a881f30d42) (w 0x17ac0f385890be6 0x123462b804d029e 0x1ec43038115000e 0x9cc501883a845b))) (q (q (w 0x1c9c38e86d912a2 0x8b43df80f70a62 0xfc24d88990f62 0x9343138a6481ef) (w 0x16240b7856e845b 0x8b407b8375029e 0xb84079830701ea 0x1ed4303802303de)) (q (w 0x19144b680c50142 0x43c05b84dd0a06 0x37e423740238f7a 0x286410882b0f62) (w 0x1a7400380270355 0x153c0e785e30e5a 0x26dc38585990a92 0x209c1d385af01c2)))) (q (q (q (w 0x1374410882b105e 0x3160f5855b0ba2 0x3bc16c85e916a1 0x163411081990686) (w 0xdd40ba85e30ae2 0x192406283030efa 0x1ec400980a0818b 0x3c2050c03f104e)) (q (w 0x34da070c03f160a 0xc0c16c85e91262 0x30a40ac8c3e81df 0x1c3449f872b098e) (w 0x38454d86430a9e 0x159401f87e71022 0x3bc5298add0852 0x67c2ad85d109ba))) (q (q (w 0x1fdc3d8892305b6 0x284181803d0556 0x2dc324896d018a 0x286087802309ba) (w 0x19244b689310365 0x33a2050c0a10046 0x16342cb8221033e 0x5d42f18dc30a92)) (q (w 0x1bb2062c3030efa 0x31440080131a26 0x19244b68853136e 0x209442b885b0b5e) (w 0x2dc26e80a11082 0x191c01f8023021e 0x192440f40138046 0x10945ed8325104e))))) (q (q (q (q (w 0x1bf4262870f133a 0xe9c2d786670aee 0x2084415882f1052 0x125a011c03f09ba) (w 0xc441b589a51de2 0x3bdc4088da11882 0x28601f84dd1062 0x30fc17a82f315fd)) (q (w 0xdf42638b9d1ca6 0x1d2c3b585770546 0x310438689510d9e 0x22ac43688651036) (w 0x1d8c37e87831536 0x232c0508e4f11ca 0x8c26e877d0012 0x15545298add0852))) (q (q (w 0xfc05b810f0026 0x18f4218886c8013 0x1bf41be817f0c7e 0x147c620814f12a2) (w 0x2bec5448ccf1536 0x13741708305060e 0x15545298add0852 0x34fc42240a1807e)) (q (w 0x316418884b1dea 0x1bf43c1820d0fbd 0x1ec4455874b018a 0x137400487fb12ae) (w 0x10a401180a11c9e 0x4c2aa8a5315ba 0x192401f810f016e 0x34bc37140098c96)))) (q (q (q (w 0xc0c2aa877d1196 0x3165238c288143 0x1bf443286a31035 0x2c416d819f018a) (w 0x190c386893f098e 0x34bc3b187b11536 0xc0c15580a112ae 0x2dc26e80230012)) (q (w 0x294c56e8429021e 0x1ef401f80130aaa 0x11ba011c6450013 0x29ac42f40a191ca) (w 0x286472849b0142 0x22c2062c8e50df9 0x1d8c062880b080e 0x28455b84291336))) (q (q (w 0x1ee44b68cef11ca 0x28626e80130046 0x17aa062c2ef156d 0x1554062862305de) (w 0x13743dc80a11132 0x4c011896d0012 0x3cc48882de8047 0x2861268cd1007a)) (q (w 0x9340f480a71109 0x1ed4011822d0142 0x155405b810f0012 0x1ef400486470026) (w 0x8041708ce88013 0x17a462e40138662 0x1df45c782d7155a 0x17a469b4023837a)))))) (q (q (q (q (q (w 0x3cc65882df0142 0x141450e8cef0046 0x8e00481bd021e 0x2861f183d912cd) (w 0x2de2318469156d 0x25b43a880a10a0e 0x8e08980090046 0x154c1358da11265)) (q (w 0x3862bb8e52818b 0x8ba077ce0708e5 0x45475c83af0122 0x1432079c0cb0f66) (w 0x2e441e28b310a92 0x43c151832f05c2 0x1ccc45586cf0012 0x3de01f820d0f0e))) (q (q (w 0xca40ae8edd028d 0x15dc72981f30552 0x1f845ce82f505e6 0x137410680f71032) (w 0x31041be85050226 0x1a0454d89510f62 0x1dac3a586cf114a 0x314321893f1156)) (q (w 0xfc08780090046 0x190c49f87b101de 0x43c0048023018a 0x33c1e240ef807e) (w 0x15842a48b311962 0x203c4c2819f02b6 0x3cc07787591072 0x1e1c32f87330a82)))) (q (q (q (w 0x2406285050226 0x8c44c87b1021e 0x77a011c649007e 0x368462088fb1246) (w 0x24087802314f2 0x12ec4a240238226 0xf642d381c1016e 0x44c05b850707c6)) (q (w 0x24011875112da 0x21fa062c6450047 0x1c0268af90e8e 0xb8407a81150146) (w 0x3be01f80cb05b6 0x3bc0cf820d03e1 0xfc34486a70f62 0x3bc535883681df))) (q (q (w 0x3be24d889909ba 0x83478c895d0845 0x1ee407787590f7e 0x22643d884dd055e) (w 0x44c05085a7033e 0x141c1ec83e3021e 0x25b40048751016e 0x2860118647018a)) (q (w 0x7045608a5d11a9 0xf642d381131d5a 0x8c05b850707c6 0x24062875112da) (w 0x1e1a004c7bd0142 0x24c32d4023807e 0x31601f8abc8143 0x3be3e481250f25))))) (q (q (q (q (w 0x1fd2009c0130669 0x22aa079c8630246 0xfc53440f5807e 0x3be3af80ee81ef) (w 0x2455b80b70899 0x43e68c884a816f 0x44e6208da11749 0x49616486c10d8d)) (q (w 0x42a083c03f020d 0xfc240410b807e 0x77e01f853482df 0x4220f4c03f0a61) (w 0xfc0864109807e 0x7be01f84c8821b 0x1312116c03f098d 0xfc299422f807e))) (q (q (w 0xabe01f852e84d7 0x121a177c03f0909 0xfc2414325807e 0xebe01f84ca86d7) (w 0xfca1f2c03f07e1 0xfc1f743f1807e 0xfce01f83f487df 0x22a21fac03f121d)) (q (w 0xfc4cc444d807e 0x11a601f898e88c7 0x22ca237c03f1305 0xfc4b04473807e) (w 0x120e01f850a8903 0x2aaa242c03f14cd 0xfc46e4487807e 0x12ee01f8772891b)))) (q (q (q (w 0x2a6a262c03f0d11 0xfc45244c7807e 0x132e01f86428993 0x2c92166c03f0599) (w 0xfc5b84503807e 0x141e01f8af68a0b 0x22d2285c03f1655 0xfc187450d807e)) (q (w 0x147e01f8b46861f 0x1dba297c03f1799 0xfc3314531807e 0x14d601f88be8a67) (w 0x375a2a0c03f0f09 0xfc54c4563807e 0x17ae01f8b188acb 0x301a311c03f1c59))) (q (q (w 0xfc7354625807e 0x190e01f8abe8c4f 0x21fa330c03f1d3d 0xfc11d4663807e) (w 0x199e01f8aa68477 0x32a2344c03f1d35 0xfc4a6469d807e 0x1a8601f8bc88d3f)) (q (w 0x3c92352c03f1845 0xfc77546c1807e 0x1b8e01f8ec08da3 0x3d82375c03f1ddd) (w 0xfc3aa46ed807e 0x1c3e01f8d588df7 0x14620c2c03f0309 0xfc3644519807e))))))))) (q (q (q (q (q (q (q (q (w 0x1c7601f8f0c8d93 0x2a7a39fc03f137d 0xfc0224743807e 0x7de01f81f6808b) (w 0x305a3a2c03f1ead 0xfc7674751807e 0x2de51580b6807f 0x1f023aac70705dd)) (q (w 0x252c192475986b6 0x5f600b817c8ebf 0x1d8e19284330f79 0x1dbe1d38ac710a1) (w 0x1dbc42a83e71099 0xecc49c477387ca 0x23600a808c8767 0x9aa3bfcb3507e1))) (q (q (w 0x13f408947839142 0x1e161a883f08227 0xcc414d82011835 0x17323c3c33304e6) (w 0x1c6c3a5826b07aa 0x138413547a9881a 0x104c03d47df87fe 0x1ff626e8a028ff7)) (q (w 0x42a405c0d31b65 0x1c6c0ef487f91be 0x42c20388858cf2 0x115404589c69133) (w 0x340c18c868117 0x7cc0f880830056 0x1a0c353810b0212 0x25c413548a184ba)))) (q (q (q (w 0xcd44508332914b 0x1a9c76a48a18db2 0xb8c19748a98db2 0x69432c8147053a) (w 0x7c40a981590342 0xc4436c86a703e6 0x132448d82ae9157 0x1a0c26248b18946)) (q (w 0x30ca45ac10d1167 0xf842d348bf81aa 0x1b643bb8b9c87c3 0x358417484c501ea) (w 0x23764a884c69187 0x13da371c3130dc5 0x69c16648df8e2e 0x124e3c2849291cb))) (q (q (w 0x101c0ef897107e1 0x23ee17b82728f0b 0x296a240c20d0901 0x7c2487c395071e) (w 0x249e0818d9b041e 0x1362498c13119b1 0x1dd4519493381b2 0x252e60e88348eeb)) (q (w 0x1ff24a6c70d075d 0x361c14b47fd85c2 0xa4c0ed8a4e92af 0x93451d8a4317b2) (w 0x1d363a68cce92b3 0xeba4adc43301ed 0x7fc3d8495d8866 0x25c652c87b092c3))))) (q (q (q (q (w 0x25ce0e380410c9d 0x260e0eb81d10595 0x1ec220bceb7082d 0x25dc6834985921a) (w 0x25cc0e2498987ca 0x25ce07a8b8c838b 0x1ac4414869f1019 0x8b6219822c8d63)) (q (w 0xc92165c92d0595 0x3d4367492d8866 0x9aa4ccc331131f 0x8cc18f499b89ba) (w 0x4e0de8012934b 0x30c24d8c99d0995 0x3bdc41849b785e6 0x26ee10c85cc9373))) (q (q (w 0x132c4b9899d11e5 0x26fe10c85ea91e7 0xfca4e8c7070649 0x11fe37b810d08fe) (w 0xf924ebc20d12e5 0x329c263476f8ede 0xebc4488ed893b3 0xd4c38684e909ce)) (q (w 0x338c26386fd06ba 0x1eb2386c433074e 0xef426d4891969e 0x278e51784ca93bb) (w 0xb6a4f3c4e303d1 0x87467449f18606 0x132a4fcc1b10602 0x3d455149ff93f6)))) (q (q (q (w 0x5f40ff4a018b5e 0x2826271842282fb 0x9aa50dcebd08d1 0x101c0ef4a218826) (w 0x149e10c85269447 0x278a512c6f70991 0x2a8416b49e3874e 0xe9c1d74a2785b2)) (q (w 0x1fac3f887f30866 0x237431f4a298fce 0xf661ec83fa945f 0x5c49b8a71084d) (w 0xfec1ef800700ae 0x28ce49f84ca9463 0x7cc0fa84751941 0x54416f8a3308eb))) (q (q (w 0x2f5c6c987b114e2 0xdc6478c2d0fee 0x1401c806100a2 0x4223fbc3fb1462) (w 0x2cc518c4c90d02 0x28ee1e683ac946b 0x1b9a51ecac31071 0x1d4a520c49d0942)) (q (w 0x10043734753944a 0x13d42994a4d880a 0xd6c3aa84c8949f 0x28be1748a2e8eab) (w 0x286a531c5f50a81 0x46c3c64a1b882e 0x131a3c6c1031c42 0x46c2374a65827a)))))) (q (q (q (q (q (w 0x27fe4ff859a94cf 0xc6c1778ed70fd5 0x4f44b987e494d3 0x116323804494e3) (w 0x7044f04a77999e 0x17d42ee49e1917e 0x2a260be87b094f3 0x109a166c23d0599)) (q (w 0x114c21f4395872a 0x180a213c2ef064a 0xba4517863b08ba 0x42221fc0f50eee) (w 0xa7415082e51d06 0x25cc33186830132 0x9ca229c4c5089a 0xa2c0bc4a8f8d9e))) (q (q (w 0x30320bcc017031e 0x15dc359428b8382 0x2743af8bbc8d67 0x136428784da8ebf) (w 0x2a5633187e48a1f 0x80448982e1089a 0xdc00a80911aba 0x11402788f1027a)) (q (w 0x244e322828f00be 0x2e7a54bc4070c85 0x146c41f4a998aae 0x21044248847108a) (w 0x26564ca885c9093 0x2476199891d1d0d 0x2a6e3f88bdb0fcd 0x1c0c2398cdf06d5)))) (q (q (q (w 0x8345074a9f8046 0x24b61ad892c9543 0xf82419c94b1065 0x26c42e743e187ae) (w 0x2ae25a80aa9297 0xe5e75a83970c19 0x201c40284b71001 0xdaa25bc8090ffe)) (q (w 0x21243dd87551302 0x342401187030eba 0x342426444b7896e 0x20dc12088588fff) (w 0x177c2a589809003 0x18444648058bba 0x1f0c5ed8800900f 0x18bc2f988049003))) (q (q (w 0x1eec3e288010aea 0x1d2c42487c30936 0x1ec401180f50eba 0x15641bb84b71a16) (w 0x11405280050122 0xa34147888d100e 0x223402f8233049a 0x19143a344b78c8a)) (q (w 0x13414582e10dc6 0x17c02287b70f62 0x354467888d096e 0x12de446824d014a) (w 0x1f9c3f685e70fc9 0x19e454788368bcf 0x2102400c10b1132 0x20043e8884314c2))))) (q (q (q (q (w 0x1fb46a385e69003 0x2cbc37188308bcf 0x2ca4420884309c6 0x351c3f645e78bce) (w 0x42c4bb83f2900b 0x2026106891c900f 0x4f43f687e50fd6 0x20c4404884090b3)) (q (w 0x216459488099086 0x191c09e809105c2 0x1cdc32285f3096e 0x91c232860d069a) (w 0x233e1268eb5111a 0x247609e80910a05 0x1f943e482f710b1 0x2c4067891d10b3))) (q (q (w 0xb6c0198396923b 0x20c440482e10cea 0x233c16d48098be6 0xd3475a8737123a) (w 0x17cc12384650c1a 0x223425b86470c8a 0x2ca442c48cf849a 0x233c1678033072e)) (q (w 0x4f4048891d1012 0x19142f984b70c8e 0x1194306834d0e6e 0x93475a888d048e) (w 0xe5e489888c8067 0x18bc232c5750bcd 0xb84048834d0156 0xb8423240ab85b6)))) (q (q (q (w 0x1fc0ce446585b6 0x119404780f900fa 0x1ec404884d90156 0x1f616d830700e6) (w 0x4f43f684810fc9 0x18bc24d844d00ff 0xb8409e809108ca 0x162c6d940ab85b6)) (q (w 0x193c27f848b0c5e 0x137405585010e4a 0xec3d8800500fa 0x9203ec031006e) (w 0x143c1a483df027e 0x200403f40258a12 0x179c2ba862f0936 0x52401284d9133e))) (q (q (w 0xcc03e8c7918ee 0xa340488247049a 0x4f43d88645051e 0x1cc018803b0c8e) (w 0xb6c17084b7072e 0x12dc437888d006e 0x20da012c6450c8e 0x3abc6c5403399a6)) (q (w 0x9203ec3e500e7 0x14ca012c88d0072 0x2374501407f900a 0x11340f38a948157) (w 0x2234048813d00a2 0x12dc32387b1004a 0x347a07cc2e1072e 0x3e607c888d006e))))))) (q (q (q (q (q (q (w 0x3e447880510049 0x223432384b70c8a 0x264c6e68a64804b 0x1d207cc7f30fde) (w 0x358401f413f9166 0x67610f87b0807f 0x38f210fc40b07e1 0xe7c3854247870e)) (q (w 0x40c69688b4851b 0xf7e03587ae872f 0x119618e87b10f72 0x1ec43d980451a11) (w 0xf7e3dc83df08ca 0x4f2232c1730f61 0x34bc1ef8103008a 0x1fb21efc3df0206))) (q (q (w 0x1592231c80308c6 0xa5a240c5031676 0xe46e344b7804a 0x162e03388f08a13) (w 0x3d2a2f3c98f065d 0x934284460d802e 0x239c3df4509800e 0x142630685088c9f)) (q (w 0x7a2392c2d114b1 0x12dc14847378946 0x5ae0b582b7096f 0x28fc20d844114e5) (w 0x1b6028806c8fe7 0x1f3c3f281190f35 0xc8408540ef81de 0x200618e88d28233)))) (q (q (q (w 0x14f21edc3e307b5 0xc8443f453d92fa 0x216618a8a669013 0x1b243fcd61145d) (w 0x11dc534406d800a 0x22ce6968a32911b 0x22a2450c3151141 0x358451a43138626)) (q (w 0x22d630881f69153 0x226218ec31d0d45 0xc544c646a38642 0x219e06d8866862b) (w 0x24e244cc9f30fc1 0xdd4609487390e6 0x14f400346998d32 0x234e65a8c9e919f))) (q (q (w 0x11c246ec2ed1901 0x10cc44844718062 0x5960b287b09123 0x1eb2473c80303e5) (w 0x28943b94913949e 0x143455484728ee7 0x25de02287b6923b 0x1efa4beccdb04d5)) (q (w 0x11469749819e3a 0x16fc574498d827a 0x21040608820931f 0x6d40be49938fce) (w 0x5ae0b5814e82fb 0x1fa0dac18d1589 0x9044f1407f9a5e 0x27ce429884310be))))) (q (q (q (q (w 0x1872517c3a707c9 0x21f6011888710fa 0x1fd2519c0f31079 0x369c3fa4a599132) (w 0x8643c94a618fde 0x422534c7e514cf 0x1fc3f64885910a 0x29ce10c866280ff)) (q (w 0x5ba547c4e31081 0x330c26d4a9586b6 0xba45524aa389b2 0x168463f85aa954b) (w 0x12a40fc8e868b57 0xefc0fd41f9894e 0x1784119894e954f 0x2aa62e885490aae))) (q (q (w 0x2aae40c809d0fdd 0x2dea559c4071061 0x2ab46a64abb8786 0x2aaa55ec96b088e) (w 0xdac0b78ad71a2a 0x198a55fc16f089e 0x100c71c4ac195f2 0x6b2562c1e903be)) (q (w 0x6b616482c70056 0xa6c14980a50f5d 0x2b261ea8712958f 0x1a82565c0450f65) (w 0x27bc4364ad9841e 0x21b24f7c83b1036 0x15dc2bd85791ad2 0x2b9256dc5cf0b9a)))) (q (q (q (w 0x152c56148d791ae 0x3b3416d4adf86b6 0x11fe340847e95cb 0x1ec2573cc630f61) (w 0x47c3d04af792fe 0x27ec2ca4afd906a 0xd742134aff8996 0x1fd42278948960b)) (q (w 0x1ffc23f894c889f 0x11fe09e83a714ca 0x21524a4c40b1375 0x216c42b884d15be) (w 0x1ba6374855e909b 0x4524a6ca0d0011 0x3a2c32a4b11822e 0x2c4e14e82a1187a))) (q (q (w 0x165258cc0971c35 0x158258dc3cd07a6 0x19a2591c18b0306 0x4243e580291cee) (w 0x1fec03c81f30016 0x19bc49f8681008a 0x143422684c90f9e 0x1f24330820f0c4a)) (q (w 0xa66cd807716d6 0x366c0148413149d 0x1f5451a87ec8053 0x1dc6108d9b0052) (w 0xe2c46885ce8053 0x31c45c1438b8712 0x19a62a983691a92 0x1432337cd231035)))))) (q (q (q (q (q (w 0x69c40047fb8946 0x2fb4487834e9003 0x28d637b83f291a3 0x8c2c9873313c9) (w 0xd6c51283f3063a 0x2c9e03487b0964b 0x2f1a595c4fd0a21 0x21ba1e6c02d079a)) (q (w 0x106c0f34b2b9656 0x2cbe17f8ef2965b 0x1eda59ac2ff18b1 0x18a46094b3b9392) (w 0x35241a7456b8ad6 0x23d43d84b4798a2 0x2d3e0668e1291eb 0x2d5e022806710dd))) (q (q (w 0x13125adc04510dd 0x82c4504b5f98e6 0x217c4ca870a96d7 0x18ae31584b696e3) (w 0x1141fe81e71295 0x6647194b778aea 0x2ddc5578dc50b3e 0x156403487b10c56)) (q (w 0xf7c0bb8c0f15a6 0x2b4e1f58509008a 0x2dde3d08ea70f55 0x29822c5c0450b15) (w 0x3843d24b7b939a 0x19c5bd811f0f56 0x1d2c3b587c5065e 0x131407a89730db2)))) (q (q (q (w 0x1141f583df03ce 0x25cc322858a81c3 0x1a43d88af901c2 0x25dc1ef8dc50536) (w 0x38656983eb0a12 0x162e3d2851b0f4d 0x1fbc3f5851b0fe1 0x2b4e59d87ae8f4b)) (q (w 0xa5c14c819917a1 0x38602b80e096fb 0xd601a81450b41 0x209a5bfcb6b0989) (w 0x275c3d84b818cc2 0x1a44bb8dc50536 0x19145ab83eb07be 0x287e0538a1e96af))) (q (q (w 0x14425c2c24d1ce5 0x171443f4b8b808a 0x313a5c6c93d0a66 0x345a5c7cc2b18ee) (w 0x28625cdc4dd09b2 0x23cc2864a198296 0x23ce10683231a12 0x2e7e17082db0c81)) (q (w 0x2ab25d2c3510ebd 0x6646bc4ba99a4e 0x116431c4baf8ada 0x2c2437385ff091a) (w 0x3d43bb86cf065e 0x3d43a585cb0b02 0x2efe3728e888c73 0x18ea5e0c42913b1))))) (q (q (q (q (w 0x10825e2c32f0b86 0x108615382a90c32 0x186646d86d71445 0x1c6c15785c114c5) (w 0x95c74445c181ea 0x2f1e151831e8daf 0x153a53fca7f0b45 0x82432a868d063a)) (q (w 0x69c71382fb040a 0x27f457d85ee9793 0x1e9c10c883a93fb 0xd2c2578af295f7) (w 0xe361c68ab6895f 0x14ba579c2190f1d 0x29bc39585fb0a9a 0x2f361d483a70cb2))) (q (q (w 0x263653b8d0d1319 0x10fa5e7c4e30a65 0x2ffc2ea843f8ece 0x16bc18b8597061e) (w 0x1314332862513f6 0x1d9e6b082e91402 0x10fe6b08bff087d 0x225c2b281050509)) (q (w 0x1adc36c829d046a 0x2f4e1748d61098a 0x103c64d80c109ed 0x1c5c373823d0e6a) (w 0x13143328bff087e 0x21fc1e882e91ac2 0x3b942e5473597a6 0x165c18787670baa)))) (q (q (q (w 0x18944fd899d062e 0x280422e84c50cca 0x21fc1e88d6105d2 0xe1c58e45d58b5e) (w 0x172c15083d10baa 0x18944ce88fd0c86 0x280422e84c50db2 0x16bc43f8d6105d2)) (q (w 0x212c23687ba8bab 0x164c2e983ef02de 0x5be2e887070dee 0x1c2c25f83f10759) (w 0x15e4434816f0bc2 0x1bdc37383830712 0x1d6c31289fb0992 0xba4500845d098e))) (q (q (w 0x6a42d7887f1ac2 0x1cf20b7c6ef105e 0x5bc1a28b750a96 0x21fc31289fb0b8e) (w 0x20bc2d7843f17fe 0x212a0b7c2150422 0x1cd452687f500d6 0x8f42ac816f0a3e)) (q (w 0x2ffc21f87b10ba2 0x11742ea820d0ece 0x21fc6b082e91402 0x1ae417886d0b5e) (w 0x1fd404880b11621 0x2f4c44b82850aca 0x1b64035829d046a 0xba46b084c50d6e)))))))) (q (q (q (q (q (q (w 0x35ec298406b905e 0x38e20b7c5c30b8a 0x6a6239850d081e 0x34121a2c9b10d79) (w 0x10ac37e43ad8346 0x36a2215c98d09ce 0x10fe0de8a7f1b9e 0xeba298c6510cd5)) (q (w 0x1c4405d8503010e 0x128c17740878992 0x22941f245c586b6 0x136c26b839f09ba) (w 0x1c6c4cd84d28b8f 0x4244c48679073e 0x293a2e9c5c70162 0x25408645d5880e))) (q (q (w 0x1af623e83f08cd7 0x266239ac745080e 0x2ffc5848a0104be 0x65c0c685708e7b) (w 0x350c66b882c831b 0x1d9e25984b101a6 0x121a416c1e11a61 0x229628189990582)) (q (w 0x7fc6ea882d05ad 0x1ff416d482d82e6 0x165c1cf819f09b2 0x1b1a3fec5af0e16) (w 0x14d2072c0e701ca 0x2f7a073c7c70bea 0x1f1456e84cb0a92 0x12243e0857701ce)))) (q (q (q (w 0xed4605893906a2 0x1f1c2568a1d0936 0x39e3dc83df0966 0x7b41dacc530f61) (w 0x51c372837f1316 0x97c2ff8187039a 0x1bb428f85cb0b32 0x126c2bb85af0a6a)) (q (w 0x22f407a874b0796 0xf7c3e184cb13f6 0xedc1cf84b30f8e 0xede3e08a1d0f72) (w 0x12cc256848915b9 0x1ee44a183b707f6 0x2b0a1dbc555095a 0xf7c26588bd0e52))) (q (q (w 0x1f1c25687b91286 0x7b44b047298966 0x5441bf8adb0402 0x2b0c2ca819f03a2) (w 0x27ec37489ff0ac2 0x17dc1cf874b117a 0x1ca407a84cb0bf2 0x1f142a585770a6a)) (q (w 0x126c23b87c1076e 0x28741e584b30f8e 0x1c2a1dbc7c307be 0x132c4fd8c130a92) (w 0xdbc3e183df0966 0x250c1db8939073e 0x250c07387b9095a 0x1eba073c4ad0f72))))) (q (q (q (q (w 0x263429a43b79392 0x1f1c3e285f50bef 0x23542458e2a8e53 0x8cc5cc85ee91ab) (w 0x1ed406082e90592 0x3adc0b187af11aa 0x1bb433285f30536 0x1edc4c684c50a6a)) (q (w 0x346c3de86490a8a 0xfac258849b0e52 0x12cc3e387c101ce 0x10bc3468ba682c7) (w 0x17d40eb8c310caa 0x1b9c5848d5e885f 0x9742178a6309ce 0x16040c580230eba))) (q (q (w 0x30c437286d6885f 0x18f431d84e70b72 0x3d43bb85f5085e 0x16040c580230eba) (w 0x176c2a48c12885f 0x1ef456a84290912 0x1dac3ae861b085e 0x17d424280f50046)) (q (w 0x28741e5849b0f8a 0x1f1c0b1855b0b1e 0x12245b446d78966 0x12c425986d70d56) (w 0x4f20b1c163095a 0x122632485450e9a 0x111c5c9416382c6 0x15ac1a883f28963)))) (q (q (q (w 0x1bd44fd85430a92 0x122407384cb074e 0x1d9a2a2c1630f86 0x22da36bcd43088e) (w 0x28021ddc96b0776 0xeec3e287298bea 0x287436b87b505d2 0x14e424484b30f8e)) (q (w 0x58c3e186490f6e 0x2bfa1ddc5450f7a 0x111c1cf8add0a92 0xbdc39487c512d6) (w 0x15143de83bb0f5a 0x192429c87b70b5e 0x12cc3e384ad0912 0x357a1ddc1630f86))) (q (q (w 0x17fc373842517fe 0x14d4202874b04be 0x16bc28f80f50e7e 0x1f0c50e83cb0936) (w 0x1f1c2bb816301ce 0x39e1dd87c10966 0x58e1888a770f6d 0xfb2073c48901cd)) (q (w 0x1bfc09e4311944a 0x4f60b187b3008a 0x25120b1c20d0d3d 0x25bc3e243bb81ce) (w 0x45c18986f88797 0xfb605281150a0e 0x15d40f98ebb043d 0x132c4a5893f0dea)))))) (q (q (q (q (q (w 0xfb43d9869f0f82 0x1ee43d88af90816 0x18402f80370f1e 0x1edc09e80e7009a) (w 0x47c49e43bb8776 0x358c6e543ed8432 0x26643d8829b082e 0x1edc3e182e90dc6)) (q (w 0x187419685ce8913 0x2f142178712895b 0x114425685770b02 0x46c2a383fd147e) (w 0x16b42db8489022e 0x1dac3bb84dd0c76 0x158c4ce878f0d9e 0x17d431283ed06e2))) (q (q (w 0x19143e382e90e52 0x4f407385250f8a 0x1ed41dd87af0f6e 0x5442f48290885f) (w 0x15dc1a885610922 0x168c2a887c11586 0x19740cf872d12de 0xa6c3e185d11d2a)) (q (w 0xa9c30a85ad0b72 0x1f1c19684171d72 0x22f44ce87b705d2 0x2b0c3e042918c4a) (w 0x1c396877b0aa2 0x18042188bff0702 0x1edc2e1861d0c42 0xcdc51f44898ba2)))) (q (q (q (w 0x17cc0d685470466 0x21fc31d890109ba 0x8343d8804f0912 0xba4217829111fa) (w 0x25444958625117a 0x2e5407a876b14ca 0x1ed409e84c50db2 0x1e3c08b86450f8e)) (q (w 0x39c3db87af023e 0x2a2c2b242918776 0x1ef451f80c10886 0x17cc26e84b10a8e) (w 0x25441488a011406 0x10bc09e8a651256 0x47c3c782e9022e 0x1ed41dd80e70f5e))) (q (q (w 0x24401f42918f6e 0xcde6d68b870f7a 0x12263db84171331 0x222c2d785530f85) (w 0x267410081970b96 0x5cc00386d51aba 0x1edc17484890f0e 0x4f419b81978aea)) (q (w 0x1ebc3da842f0522 0x141e32280e70776 0x150c1cf896b0f79 0x268c3e187b90e16) (w 0x1b3c6798cad0a92 0x12243c38173121a 0x1ed43db850705d2 0x191409e842f0522))))) (q (q (q (q (w 0xda451580088a0f 0x12240b9897f195a 0x4f419b82e9032e 0x1ebc3da842f0522) (w 0x191407387b70776 0x24452841978a0e 0x19e403a81190f7a 0x1ec41068bc30d9e)) (q (w 0xeec3d787b7032e 0x39c21782910f6a 0x65e09e80f480eb 0x8340cb86cf1785) (w 0xcde14887b50f6e 0x1edc1f6805d0f1d 0x1ec43da83bb0f5e 0x2ffc6334337866e))) (q (q (w 0xba461c84051402 0x15dc49e8b491746 0x1ed43db86450f8e 0x1d43e0813d0522) (w 0xcdc3dc874b0d9e 0xa4409f43ed832e 0x1f0c55e87bd027a 0x1ebc073842f07da)) (q (w 0x38d21f6c7b50776 0x2cc0768b9d08be 0x19045e188970c7a 0x241be84fd0f5a) (w 0xcdc1f684dd016e 0x65c36786770eee 0x10bc2e8829100ea 0x1edc09e80e70f6a)))) (q (q (q (w 0x1a03ac3bb0f5e 0x254450187c31b62 0x24428881070cf6 0x36b42238a5109fa) (w 0xeec3d7813d01ce 0x34da05bc4dd00ea 0x1ef428480f70852 0xeec09e80e7016e)) (q (w 0x37aa05bc4dd00ea 0x1f1426e813d0ac6 0x2a205bc0b701db 0x2450585090366) (w 0xeec07384fd1882 0x201c3dc419780ea 0xd441b28091073e 0x24ec5288a2b141a))) (q (q (w 0x1eb428880b50f7a 0x4f405883bb0f5e 0x2dc076819701ce 0xbdc0cb87ac816f) (w 0x150a076c7b7016e 0x30fc21c41978a96 0x7cc0aa815d028e 0x1f0c21f87b1041a)) (q (w 0x1c443538741032e 0x1ee426484c514ca 0x44c5b087c10aae 0x1ef41be80ed0f8a) (w 0xbcc3d684fd1882 0x39c05b82f705ea 0xeec3d787b7027a 0x5bc4dd00ea)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(4,1094496220117393614),(5,145141507874825),(9,792352656434416184639904743456),(14,119310837670039),(16,123159329751184),(17,3440702),(18,1121499123834839191),(20,8264852999528870436881),(25,1008911880117026877),(26,1058470168789909645),(30,1094478076094898310),(31,409860003831472150),(34,1581239),(35,4543799557155107736773363735101585),(37,12214345791),(53,9150639005135377276983),(54,7674777888649368551563),(55,927828395059970182),(57,123159127916625),(58,123709488103610),(62,12323433960813873455178),(63,67707889498577370117046302),(64,1053939631262097546),(67,3357640721874572009491),(69,28110587807869520008265734),(70,133055538454663),(80,15089684367317892415494),(85,58830046609468),(91,123709890945216),(97,1094490170588496040),(98,544971292731105312),(99,27202970889757340920266758),(112,113812004331655),(114,14020070494798304485403),(115,15101272279),(119,864778000343892001),(120,13356496664934795034666),(121,9150593953745940783137),(122,3383358),(123,414381199000584218),(124,599233709660938560761948946462),(131,10551816850933027127318),(132,1288063580436160538),(133,1288063580436160534),(134,1288063580369010710),(135,1117025762320228430),(136,911198830801340127131095220271),(140,1288055334098952214),(146,36574249208843640758485018),(147,85771571437601),(155,8966171583096624423118),(158,1761343),(159,409861654910861343),(162,1941645),(163,222104838832168),(177,56629211357231),(178,100616656707630),(180,1121523314097250473),(181,9187320822455069933703),(183,299616552377657936594782715936),(188,101716839481511),(189,1058470171273437386),(190,71032878224385271357874344),(194,468417796116963345),(198,127006882013353),(200,1504258906900848719),(202,101716571013289),(203,13355960682153648021583),(205,13577348630436500594705),(206,97318390079534),(212,1837521980187197472),(214,6368939076971017257972522568499240),(217,14497276039),(218,100617193595030),(226,73148646149317538956542123),(228,1053944579802652841),(238,73450766923757856256327884),(239,1585320401054597152),(241,129206173704365),(243,105562780344367),(244,1585320401323098144),(247,1558296054712582170),(251,16644497505),(252,7707615265940012419057993432637480),(253,986399382491603083),(267,6973639411135840378912),(271,183623744012305),(275,869295894763380881),(277,86867257516055),(278,12765664863547799822362),(279,1558296054712647754),(285,2176963526168177623071),(288,128657893728352),(290,34456525915544702910005266),(291,36271648864106050285371436),(295,8966135553749580988598),(300,8929264587446643253417),(309,1585320401323032608),(312,8117522243524672831628),(313,1441187618913378336),(315,1044962121572802695),(317,13208413748960497688583),(325,1058449279075737739),(326,199025228603490),(330,8929206034605582499975),(341,106115422740637),(343,1585320401323098192),(345,1008911880251736097),(346,1058470171944280203),(355,1414163272303001642),(356,1414163272303001626),(357,1292566082363932698),(358,517946396431958042),(362,6899906541816393212043),(375,1540279456911376406),(380,986394433817034909),(381,1360145915297792047),(389,13892632622),(391,35738087735338),(392,3948013103325702045758),(393,130872972157190267312922656),(394,36573585126059736060657695),(395,1414162722278776874),(396,1072111691360620170398830813226),(397,12618090910408166268998),(398,56628540203050),(399,11437373169657520209951),(402,1540278906820018198),(412,8043645193034236928064),(413,8265069192108837552161),(414,8486367051903113371681),(415,1040450275608092810),(416,118211593576471),(418,4464490412191036899376),(419,216059672625224),(432,25994783138088232987738118),(433,30830781564451929039388678),(437,1540279456911474710),(440,3383355),(443,8523413693231168536710),(444,8375749660951893565574),(445,8486479672687237652682),(453,3283880773225885728785),(454,8486475169637500330190),(456,1094502817254269082),(457,127007083249801),(458,1008925627570028688),(459,30238650351638),(460,3948017598677716951072),(461,1094503917571063974),(470,299616854535348407794569404456),(471,1558295504352788506),(473,8523382168583667310797),(474,13892665390),(475,86871082803233),(477,123709488103583),(484,70730683825120790760251596),(485,1062978720179241074),(486,32039854998553744164143110),(492,995409880751382726),(493,1090001416650145997),(494,66498484158208914712928410),(495,639039),(496,129206643695786),(498,183623811194954),(499,1504258906229702735),(503,1504246261309063238),(504,183623811194950),(505,183623744045126),(506,2398346971950310744086),(507,8929210537655454359691),(522,29017319088589939268976656),(523,136352328237113),(528,7708226809830834889816465551663161),(529,1585320401323024416),(530,1657391190574424112),(531,846853145309220564801958363154),(533,481935193746874447),(536,544999883657510952),(542,126039482249344109966221343),(543,129207784399023),(550,34087008198678),(551,886440030015578486134232768542),(553,19647332230745481879486495),(561,4543690602109528456742335236276246),(562,127005875298350),(563,66498705325465972417667212),(564,2398328957551801262102),(566,9150675058678522634447),(567,292768063861030941),(568,6936786507619185672331),(569,436899747295903776),(570,91282533294879698449719334),(575,3894613865295658275534087376855066),(576,455617245100933824002987909146),(577,1585320401054203921),(578,544998782736515128),(579,279253966913945622),(580,9150449851748112105504),(582,544999332492329016),(585,100953275899650757286821967),(597,4427619445341766123592),(598,931042135182645053182674739233),(599,9187573049875075080398),(600,777500098112323837168122822715),(602,136903762043084),(603,1121499123901980838),(604,1094503917571113162),(605,4464634542775094222910),(610,3539006),(611,3407934),(612,3506238),(613,3473470),(631,1837521980522823709),(633,14315218390085811142728),(641,279240771163602966),(642,1504253408134668358),(644,16308986039),(645,846817485871673480282282582086),(646,436897547735777312),(647,8265127745504016564378),(648,105563720744993),(649,1585320400987529296),(650,981897974974726225),(651,240188175866973202366140203030),(652,614091407762758516924031156284),(653,111829881547431942942285874),(654,85771571175457),(655,58830852063294),(656,1360182749138649126),(657,128646820257835),(659,1657383493254520849),(663,522480785270915134),(664,145686498721798),(665,436899746759032864),(667,86871888756769),(669,129205167022126),(670,1053963273782313099),(671,8302021240799134081227),(672,63778922922046),(673,1630361895557619791),(689,544998783004950588),(690,32989308665882),(693,127008761389254),(703,13208413748962376736809),(709,7505070978808051422927532427984912),(724,108505556890888905677013040),(725,1058470170803470504),(733,986394433816969373),(736,36574249267410779094319166),(738,103367622153040725921095702),(739,66196436950019579625201696),(745,542281209391555010142201446431),(746,436892598725247005),(753,1040455773166362759),(755,292768064666533936),(757,544971292731113504),(763,66528238952536),(770,1121529913046393045),(771,1121529913046163637),(774,133603213631623),(778,114861530212022954393804848),(780,29319698108431838816362528),(785,481928594999083025),(786,3473467),(787,58830449238058),(789,1121524412870746278),(790,15638143161),(796,299614133308389488781555007528),(800,12482781245),(801,58829241303088),(806,213856219643910),(807,123158187483167),(808,216055242899462),(809,1058466873409265803),(810,213308745809960),(811,213310893555784),(812,222652312666118),(813,224851335921670),(814,224853617901608),(815,3449143),(816,35738087710752),(817,292768064666468384),(818,3547451),(819,940940819793613608619046830160),(820,8966176092743297212554),(821,10551929457416385806355),(822,3350797),(823,8634112154473641828406),(824,3514641),(825,3547409),(826,927827290380312637),(828,3383583),(832,3514655),(833,3547423),(834,19345063877848428003524636),(835,216057524879400),(836,4243233078743140909098),(837,1269894),(838,3187043),(839,990912328437547147),(840,3186983),(842,30829305680793252013359110),(843,3186987),(844,9150625516333103833223),(846,279249568330498086),(847,56628540211247),(848,31133049948876931300982831),(849,29319698108421941600968726),(850,32989308600346),(851,3547439),(853,9150679564477508681926),(855,10469515325),(856,91282533493061179851276335),(857,36573806387904480635379734),(858,10588710351726105116694),(859,3547447),(860,4427475312559356477480),(861,1040455771018895529),(862,12322825909438941618199),(863,3350841),(864,12987435648586110173216),(865,14020579458185006104636),(866,1360121175480803366),(867,1711434386572542012),(868,846820508149126327687409426454),(870,10551929453568162258970),(872,409863304178303007),(876,3547457),(877,3318099),(878,195168951697480),(879,3318109),(880,8486322008206566809616),(881,35738154819616),(882,222656742391880),(883,224306009833544),(884,7261360160768925175141195976376392),(885,517946946456313882),(886,544992185666748472),(888,3383631),(890,3481935),(891,3514703),(893,63778855813182),(894,3948017612972844769342),(897,3449175),(898,8486466157489234174016),(899,3514711),(900,1657384043413250121),(901,199018786078794),(902,34760565327027762765479967),(903,4464575989931550826558),(904,3514715),(906,396364600662482975),(908,1824024375511933004),(910,12987489725869653237792),(912,282266651374322594358569009170),(913,3023201),(914,851283145722814619),(916,544998784011583548),(919,120410617757789),(920,17833685210873310782750726),(921,3449191),(922,100948884998028438192521239),(923,12987052816778924843040),(926,123616612951595670885957664),(927,544992735422562360),(928,3416427),(929,436897546527571997),(930,436897547668668448),(931,123154966519841),(932,409871001766641726),(935,6899911046515666509962),(936,36573585108045337685590048),(937,32342566113845914806902846),(938,3800425643785434152982),(940,126449676312647),(941,3416435),(942,3449203),(943,3210102802481504583711),(944,3039585),(945,12618554794363857715222),(948,7600923336367873310753),(950,34759827421229969580310534),(951,100953940049993600305070159),(952,73148498426729119146492038),(953,70730646931632084994351166),(954,1035928531555958934),(956,8965964399368870363290),(957,127008090284167),(958,846779546028187782),(959,12323397936960361848855),(960,1581152),(961,1292586425543950368),(962,436897547668733984),(963,96722588789126857887285280),(964,103915929870504),(965,34760417753075723381891134),(966,11806208973589243486237),(970,105564794388529),(978,7505070978810781734718419558088734),(980,1855536377958367264),(1005,123155906691105),(1007,12986944727088460570656),(1017,579423948580465090505991618705),(1019,4929197528786737898674918973161646),(1020,91282533294896197566595102),(1021,4464548962835691454496),(1022,114861309292490270379434082),(1023,28724166703),(1024,91277847448039477437923375),(1025,1008901983707070513),(1026,1008926173902381086),(1028,1771099123350495289366),(1029,8080516178031825715357),(1033,9150593984536427307062),(1041,9150593984536695742522),(1046,8523238035801391882410),(1049,846816881224440323224990384150),(1060,7505090787060779112545627602010162),(1062,7261716727097430492021553269260367),(1063,846818694760842776950768074774),(1068,35737349382173),(1072,8670956116774760267930),(1075,986391134678147211),(1077,8265123235304366096417),(1079,123158188507169),(1080,1504255607157899334),(1081,8523391176882903441610),(1082,1585380325042389024),(1083,2941249),(1084,2629919),(1085,1117019166458323040),(1086,1035894442533830712),(1087,59379802447931),(1088,1400966),(1089,10588723866373680660512),(1090,29319698112933787565547546),(1091,3449209),(1092,8043645186437167136801),(1093,9150625516330956480680),(1094,846816880043695580120248672326),(1095,8264979067335235330075),(1096,12765849523776905732127),(1097,1094503917638443206),(1098,3383599),(1099,1441187618846343200),(1100,7084369466306188484638),(1101,8634085138376321482785),(1102,1693419988130259032),(1103,8486484160886587252763),(1104,15975173128199684227103),(1105,100954456558823269683101783),(1106,160950945634271495004671434774),(1107,355818457570467866),(1108,32437740757021),(1109,130868618315755808209887250),(1110,1058466873409249419),(1111,73148646149317541103878282),(1112,4464548965584940433470),(1113,20335280183),(1114,12281913441),(1115,133605361377418),(1116,927828391167139870),(1117,711647912471961630),(1118,3481959),(1119,1058448728715944075),(1120,1058466873409683663),(1121,544986137279078459),(1122,1117019716349132998),(1123,1663110),(1124,12765845015779298992207),(1125,9150679559526753427591),(1126,129758144356491),(1127,1053963273782313094),(1128,1058466323519627468),(1129,8523413693780991590574),(1131,3948017612972643303450),(1132,1094478076094898346),(1133,1441187618644942880),(1134,1711431637256331309),(1135,123313975794438577060413468),(1136,837712415536955408),(1137,101167352135703),(1138,481917599077490714),(1139,747783489994383614050839158822),(1140,120960977592459),(1141,1040440377856114857),(1142,12987052816778052313120),(1143,29319698112943136233275424),(1144,1008911880251637793),(1145,4464548958986394001440),(1146,1044962120431624238),(1147,34456378341592113233592338),(1148,11437526296992653131814),(1149,1441187618040840221),(1150,1441187618846343216),(1151,123158188392481),(1152,1711434386102509621),(1153,1657391190573965353),(1154,11806208975238779568175),(1155,129758144053387),(1156,102266998014131),(1157,220455571390504),(1159,1058466323519627465),(1160,102816082649222),(1161,702614873552961568),(1162,1585320401255530513),(1163,74960522106096258035064992),(1164,11806208974139200765984),(1165,3514721),(1166,62265435742876078438858784),(1167,972895727079022663),(1168,8080606243977126191259),(1169,102814874558598),(1170,3383643),(1171,1360112928807968785),(1172,6641625096034969722911),(1173,3416379),(1174,103367400792108542871592982),(1175,707150362641645626),(1176,1013412731167154326),(1177,990912328102273183),(1178,3099395317540793450536),(1179,1013431426891784399),(1180,1040449725382910154),(1182,35738087718944),(1183,3481903),(1184,13892837510),(1185,123709286916303),(1187,120407194820742),(1188,1657384041802375185),(1189,57179973861424),(1190,8966113033551817031834),(1191,1040432131183337622),(1192,3416445),(1193,9150593972441799458873),(1194,13356465085309967097903),(1195,828762948495392906),(1196,1094477526070411414),(1197,4243165518152533000218),(1198,12765664862997775466522),(1199,8929282601847367581901),(1200,96768433111086),(1201,102815008776326),(1202,3984965147614729855008),(1203,1062978718233223343),(1204,102816619585650),(1205,1094495670428688586),(1206,123160135155913),(1208,96768433020974),(1209,292768064398032928),(1210,1094503917571162290),(1211,1499200),(1212,87971601793162),(1213,87971601793169),(1214,1585386922112057376),(1216,123155906789409),(1217,1414190210337841178),(1218,1044962122311065646),(1219,1053928081825734717),(1221,1612355193964904486),(1222,63),(1223,8670987648019868516524),(1224,8633787858466026315806),(1225,8043708259925788049435),(1226,8634112177563386011744),(1227,8265123215508995563547),(1228,292768064666533920),(1230,3481969),(1231,123159933321309),(1232,15906513068),(1234,11437787517865735675935),(1235,14362787991),(1236,136351858475181),(1237,8929070911221921120426),(1238,8634062630277010899082),(1239,13892837514),(1241,35062243262501873290510368),(1242,8486484158686758821927),(1243,4464603015927093010493),(1244,9150512907648506642489),(1245,1657384041869484049),(1246,1695903),(1247,544971292730982417),(1248,118208171532426),(1249,102816753819802),(1250,8633918497494601515146),(1251,3099395317538511470598),(1253,13892722826),(1254,1116979576859156510),(1255,13892837422),(1256,1932092074401251350),(1257,11142315339769518088230),(1258,9150639008432972570679),(1259,292768064398024736),(1260,522480784197009458),(1261,1666398390298755122),(1262,1058466323049865370),(1263,9150639005139001606187),(1264,73148682898672905106964619),(1265,3984978655114472964138),(1266,108202661326189092844003375),(1267,1585320401255989280),(1268,1711431637323751453),(1269,129207784136843),(1270,15772434571),(1271,6490985162157264901172992024117280),(1272,869297543829495962),(1273,70730425570698803506823210),(1274,11745353866),(1275,102266259734699),(1276,106115422871725),(1277,3481963),(1278,74962366929137810728763574),(1279,481939041164967978),(1280,63778855567420),(1281,208914390679612),(1282,1117026313418735794),(1283,1035946125889749142),(1284,1585320401255915552),(1286,1094495120404332698),(1287,202317320814640),(1288,1013431426891849943),(1289,864776894657568827),(1290,995413729243398294),(1291,968388282987135177),(1292,105565264421008),(1293,5030567478077583075846084280713247),(1294,123709622509772),(1295,968389382498607239),(1296,1585320401322639377),(1297,1585320401054588960),(1299,8633923006042299809964),(1300,7018312956572696246439134701535258),(1301,123709890977992),(1302,8634112159971199967296),(1303,1504261105521393743),(1304,34087008198682),(1305,9150593972440189042721),(1306,235850546364486),(1307,17833685210871661313736710),(1308,136355885252797),(1309,12175256457150223441930),(1310,108207347222540873015803968),(1311,123709286916241),(1312,1837521980254511180),(1313,1094477526070542490),(1314,869297544030929050),(1315,8486430115490425069607),(1316,126447528566823),(1317,977398780709625990),(1318,224306009874511),(1319,436893148481060893),(1320,1094495120471548054),(1321,133605831188693),(1322,1094498968963555482),(1323,1368202),(1324,9150449851754554531870),(1325,1058466322915647686),(1326,118209782145162),(1327,136355885293748),(1328,113648177664750485858877470),(1329,544998784078938174),(1330,27918860446),(1331,711647910324215838),(1332,864777999537807390),(1333,436899747296043070),(1334,436899197137535038),(1335,27506161805062804009533446),(1336,7084261323835139424286),(1337,292768064666337297),(1338,11806208975238510936093),(1340,1666398390298886194),(1341,1058449279075721350),(1342,64987548258139110620332170),(1343,129207784415402),(1344,1040449725517127830),(1345,1558298803491651610),(1346,1013413832088191132),(1347,106114751733806),(1348,8486322025807008301102),(1350,436899197540089888),(1351,981897974974750798),(1352,102815746965565),(1353,1657384043480358991),(1354,12618036865563303231567),(1355,481938491744698416),(1356,8929282604045384106171),(1357,111229809408600771780157470),(1358,8670987639222433071242),(1359,542264284430116438528821035030),(1360,1657383492113670191),(1361,1089991520709853338),(1362,3984911086825068953632),(1363,986402131270672523),(1364,111834013960417611940257874),(1365,8486322015906839584791),(1366,118761685926023),(1367,114363102478471),(1368,118211594543239),(1369,927847082864812096),(1370,1117027413668823244),(1371,8486475169637500305608),(1372,13577290080341602082863),(1373,8966176086146227085451),(1374,8966176086696251818199),(1375,846820507706706249576388157522),(1376,6420115491735554457632),(1378,15054128484548048707616),(1379,968374537144442910),(1380,32946770778245046251094044),(1381,1581110),(1382,1121529913046130869),(1383,73450914556265487358607560),(1384,8560329705974331457736),(1385,105563720646689),(1387,12617969311018801094687),(1388,31133049948876931300974609),(1390,1117026313418997970),(1391,108203325485547936780312655),(1392,27506272503543844001349638),(1393,981897982156300423),(1394,8043627195683057156252),(1395,1040428282355720238),(1396,8707921672962785788108),(1397,869297544366366874),(1398,32643948901414845911793696),(1399,851278747542053002),(1400,1040450275608510671),(1401,9664208945),(1402,87971601760395),(1403,1044962120432017454),(1404,95667175825457),(1405,1053947875585507377),(1406,8043645186436696907807),(1408,133605831123122),(1409,8634058125577939419334),(1410,6937420966373134866862590713282567),(1411,123623216985053249566662666),(1413,26297235985448724523532298),(1414,9150625516330956423214),(1415,8117288055794293702795),(1416,87421510402081),(1417,7870322661647908724924154431004710),(1418,3911169165215450349574),(1419,128654538801323),(1420,93694961032858202682998803),(1421,1630361895557537869),(1423,127008023044234),(1424,120960976576539),(1425,1612345298024603689),(1426,32342566095827117042753583),(1427,13892640814),(1428,355810211233259542),(1429,995415927058317345),(1430,8301976199303757439023),(1431,1094480824873951386),(1432,129207784677578),(1433,1058470171944542412),(1434,1094480824873951402),(1435,10671497350),(1436,1302673),(1437,105562780213279),(1438,27506272508047443628711954),(1439,297137346941367964621597106216),(1440,9150625516332567298183),(1441,1058466873409667279),(1442,490938543704014888),(1443,1094503917571219660),(1445,118761684885527),(1446,31435023081800216468652064),(1447,986376289995956359),(1448,14430126215),(1449,9150566911255912357917),(1450,1666456664415027250),(1451,136903090692231),(1452,136354476007629),(1453,123157584527393),(1454,208914994782300),(1455,34088082071594),(1457,1666456664482406450),(1458,67133519155187911042231414372339908647),(1459,1121523315976626377),(1460,9150679564477508780242),(1461,15975173127648921772049),(1462,1094504467595583690),(1463,1044962121573015718),(1464,109416420787301503696896074),(1465,222108463186019),(1466,1630361895557636173),(1467,916150590515426508145647042576),(1468,1711434386572664924),(1469,113648177664750485791768606),(1470,8597025012095827361942),(1471,2398355978599809671185),(1472,8264979067333490630688),(1473,127008761258150),(1474,8966135553199758074039),(1475,1040450275608019079),(1476,1089973926376063130),(1477,100615918420001),(1478,3579082717203660234784),(1479,71031476294353117611524250),(1480,1058449279075721355),(1482,1441218405574598697),(1483,1845914700889494800027447644577810),(1485,909812896971366493),(1487,93468823658557),(1488,202317119627341),(1489,202317119479885),(1490,7342195999587650764831),(1492,9150679559528632696967),(1493,1094477526137757862),(1494,121510733349021),(1495,1117019716349010086),(1496,8560329705972183711912),(1497,1089973376687325334),(1498,8929264565456209174663),(1499,12618090908207934595091),(1500,71032730754029767500349595),(1501,1040450275608289415),(1502,1288077325875019807),(1503,503638009949164751317350483943600819634216),(1504,950323300767612978),(1505,1441187618846277664),(1506,940931148202575718057089925176),(1507,93696215524048504151752735),(1508,896359866548335789934847098927),(1509,17531343052985563827470346),(1510,19109721470517611187540152245624651782),(1511,436899197003218976),(1512,842273747646120104),(1514,130306826453197),(1516,1094478076094898330),(1517,1657383493724545103),(1518,1121529911972421813),(1520,9003105606939157643476),(1521,73450729886136926427529384),(1523,100066162565259),(1524,8929282601847367581903),(1525,1044962122311327951),(1528,118761685901447),(1529,13892722822),(1530,1695889),(1531,1121530463204868153),(1532,1121523865060548665),(1533,194071050715184),(1534,986399382491603098),(1535,224854490382385),(1536,183624952045642),(1537,34456489031063754745643026),(1538,120409073868934),(1540,940870701837821535947617566792),(1544,133055538471123),(1545,1117019716349272262),(1549,1040432681274703918),(1550,12618090910408166268950),(1551,436897547668766752),(1554,106115557187752),(1555,106114953125934),(1557,1058448728716075162),(1558,1094503917571096746),(1559,1711427238203187229),(1560,544995485342662708),(1562,103916399558813),(1563,1842004685268148230),(1564,11806461178467313950752),(1565,114859759193963849717293088),(1567,1824007878944710662),(1568,123709890822301),(1569,102816485294234),(1571,986391685037899933),(1572,11437373169657520111647),(1573,11437499272096421175318),(1575,1058449279075868826),(1577,13892968586),(1578,1695919),(1581,71032730812578762820239498),(1582,71032730812578761746538634),(1583,8929061901823173116039),(1586,8117553796212875042955),(1588,11585037196439035723823),(1589,927827291655610449),(1590,13651113095330338922551),(1592,972895730300936330),(1595,864795044317855900),(1596,864795044317896860),(1598,1094498968359354550),(1601,1094498968963571890),(1602,1094498968963571893),(1607,8523413684433464967302),(1610,8929093429220057890970),(1611,15906611372),(1612,1040450824424702118),(1614,1040449725651321031),(1615,69823804979453883109982342),(1617,129206173646957),(1618,1058470170803388525),(1621,11437499272096421175334),(1622,1044962121573064870),(1623,128107534688406),(1624,1058470169796755610),(1626,15503999111),(1629,17833574512392270791196678),(1630,8670987648569691291822),(1631,12322888959833724805151),(1634,8486511180284925698087),(1635,1040450824827379878),(1637,129207784546474),(1638,1657381842778980369),(1639,1491007),(1642,1035907085977919535),(1643,1058469622188712090),(1645,14630527069),(1646,9664471121),(1647,120406858768467),(1648,927847081589481519),(1649,355825057190625311),(1650,164378196393990),(1651,17531121683048928624328710),(1655,1433759),(1657,1094503917638443174),(1658,127004733890631),(1659,121510666354899),(1665,10671415342),(1666,4464639043075850993704),(1671,986391685037899935),(1675,119857237205085),(1680,1414234198319259698),(1682,846779545021571226),(1688,842274846889312426),(1690,128653464543262),(1691,972895731106365598),(1693,1433745),(1694,129758144512139),(1697,990912328639144093),(1698,13355929156955920621615),(1701,1121523315976298665),(1704,11745239178),(1705,13208386729564038815782),(1706,136354474958935),(1707,136354475982937),(1714,1008921775722152029),(1715,927841585306673206),(1718,108202698242195238399959087),(1719,224308023345251),(1722,3948040131520535953440),(1723,199018786078762),(1724,1117019716348870822),(1728,1058472370967634059),(1730,8707921672960638042284),(1735,129207784276138),(1736,1117021365884239977),(1737,8634098664021563957402),(1738,13355924648408021327914),(1745,15772434566),(1746,18438258805648117498970122),(1747,1693419988130259000),(1749,1099011914909573335),(1750,1094495120471548039),(1751,990912328102273181),(1752,1058466323049701515),(1753,6899906535768945041562),(1756,1094477526137757831),(1757,6899911046515666509959),(1758,29319550543490297289408561),(1759,1269911),(1760,968374537145409674),(1762,12349530247),(1764,1040432131317530791),(1765,12349530250),(1768,711647909250457630),(1769,120410617364555),(1774,1040437628540108969),(1776,930967483828784874551069016104),(1779,1094495120404078731),(1780,120410617364619),(1785,100061396852759),(1786,8486484121854260568154),(1787,8265123242997524987979),(1789,117659958239255),(1790,8633913996085943459883),(1791,118761685925911),(1796,1094495120403939478),(1797,1094498966815842487),(1799,11843201538727830872090),(1800,133605361377415),(1801,87971601793159),(1807,1819518574713471015),(1816,222657614946376),(1818,36272091640008664647409713),(1820,224306882388040),(1822,36271648864101102483046444),(1823,1117019716348993711),(1824,10847144907794660253719),(1826,1842038771873669164),(1831,1013413282802032797),(1832,1657388991282389040),(1837,1914089222441812010),(1839,1040455773099507878),(1840,183632065732687),(1842,1058466322915647623),(1844,1751932692720738310),(1847,13208337187768711716937),(1849,1094498968896454834),(1850,3579087224650907090984),(1851,1751930493697449994),(1855,162181455118376),(1857,17833574498879822037737478),(1863,73450914551752541345202310),(1865,824246703410593937),(1866,6368958884011645846577117779017768),(1876,1117012562409168989),(1877,127558852329543),(1884,136352327213111),(1886,117659959279639),(1890,1040455772226789511),(1891,9150404794861318774800),(1892,1062978719373934731),(1893,981863890114289680),(1896,32038674240282247750041606),(1903,981871590655615111),(1904,3579087224651779645480),(1914,128656685768782),(1916,111829881506892948957519927),(1917,1053962166686457949),(1918,1824007880823758854),(1920,1040455772025462919),(1925,108203104088588605979025455),(1932,86867928686625),(1934,86871888371745),(1936,9150566947541339070491),(1937,79171347423311),(1940,1116978477548707933),(1941,927827291655610446),(1944,13825220689),(1950,927794855727005758),(1953,14020579451587936239676),(1958,8966176086145354850458),(1965,7121285486749087408273),(1967,1040450275608486038),(1969,66498041368780108440174737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd443e08c710ae1 0x147c18885750aee 0x190c10687b1009e 0x10743dc87f30f7a) (w 0x2dc3db813d0836 0x163c32287c701ce 0x9340278dc081db 0x1ca410687c50f62)) (q (w 0x1eb417b8aed0912 0x3b42a381170276 0x4f403a87b70b5e 0x19143e380e7016e) (w 0x83469d87b081db 0x4ec3d682f70cc6 0x4f43db8113822e 0x110c53e8a988277))) (q (q (w 0x5560038aad1776 0x30c417082a71789 0x1eb42e685cf1722 0x216436c874b0eee) (w 0x5762fa84c501ea 0x93422189750719 0x11440aa815d0f8a 0x17344db85ce82ab)) (q (w 0x3d436c874b065e 0x1edc0aa8417098a 0x31c20aac4510f8e 0x13c02a81ff06f2) (w 0x8343d8843f037a 0x107c20e81550402 0x4ec2a3841b147e 0x4f407380ed0f86)))) (q (q (q (w 0x1d41dd87af0f6e 0x151a076c645016e 0x1edc07683fd0226 0x2de07380b7027a) (w 0xa6c3d88a5d12ad 0x1ecc5c8897316fe 0x47c3e382190bd6 0x15dc71f87c081cf)) (q (w 0x17d45b584bb0f62 0x1ecc3e28559098a 0x47c3e382190bd6 0x39c28487c30b5e) (w 0x198c17085eb0f66 0x1abc3e38219023e 0x1e3c10c811f0cc6 0x1ebc03a8645016e))) (q (q (w 0x1d609e87b70776 0x1d205bc77f0215 0x13044ec40e78c92 0x17d411e85630dd6) (w 0x44e1cd87c481db 0x4ee352832b0d39 0x4f626f84e10cad 0x1efc3a38b391e31)) (q (w 0x16602c87b082ab 0xb1a0aec0550f61 0x93611e8cab03da 0x8ea148cb4f000d) (w 0x30043dc423b834e 0x8d45e44311873e 0x8ec35389fb047a 0x1f1219bc4c50996))))) (q (q (q (q (w 0x2c844ec43799906 0xc421c6c23d059a 0x17742a48a9d197a 0x132401186f70eba) (w 0x24a415c83428623 0x169a1cdc045022e 0x1f0c3dc86f51cc2 0x1c19b80570c4a)) (q (w 0x3440a287b10386 0x3d8c08087b5044a 0x9bc13a82f90686 0x333c3d9814d04d2) (w 0x11ac69b4101808a 0x182c3078145888e 0x1ebc02286470202 0x5543db81171672))) (q (q (w 0x51430541018f7e 0x40418486471472 0x5543db8b39008a 0x1f0c55d88b68203) (w 0x13fc32386090df6 0x333c2f9810109ba 0x4060aa87b7008a 0x2a453580570f71)) (q (w 0x111c50a8d370936 0x51626e8045199e 0x9a624d890f1e79 0x8f413acbc11a6d) (w 0x2eb413487c50f6a 0xeee3df87b309ba 0x34c16c823304e9 0x1bec3e182690776)))) (q (q (q (w 0x333c0a287c50bea 0x1143e387bf1672 0x5162808bad09ba 0x14a42538c310ccd) (w 0x17d4242861d0a5a 0x3d43bb876b0e36 0xaf411e831084d3 0x22b448586cb05fa)) (q (w 0x158c2a087c303ae 0x1143d980e30df6 0xd1213ac5f50f6e 0x89413a852b09da) (w 0xa6c15283430402 0x1ecc08b8ccf04d2 0x5543db87c5008a 0x34445b42758f7e))) (q (q (w 0x51413a844709ae 0x9540aa87b70f8e 0x5160aa87b70c8e 0x2a213acd431211) (w 0x9d42808a151c22 0x15b213ac4470bde 0x21f43ae823716c6 0x1f142fa802304d2)) (q (w 0xa6c0c7819904ea 0x1f1c1cd82290686 0x333c3d981450c8e 0x45c59c87af008a) (w 0x4043df81550f6e 0x111c4fe84b0828b 0x2c466f427585c2 0x8f437585630bbe)))))) (q (q (q (q (q (w 0x1d7413a87c50bea 0x1f1c26280230cca 0xb8418187b50c8e 0x333c3d98101028a) (w 0x4060aa87b7008a 0x10a42c389db0f8d 0x1f042b884db17fa 0xfc40a8815b06a2)) (q (w 0x1adc37b875d0512 0x13142648023047a 0x10243e28c950f6a 0x1ee404887b1141a) (w 0xe408a805f0076 0x2d3c066800700c2 0x1efc08087db0f1e 0x1edc0228ccf0f66))) (q (q (w 0x49a080c11702aa 0x4040a2cf1d1672 0x24424941018f7e 0xe5c21486f70936) (w 0x101c07b84c914d6 0x9d63d780450f66 0xa0c17ec25d0ca9 0x69451b8e770aca)) (q (w 0x1a7c18e8209039a 0x26454087c11492 0x131435b83970122 0x333c3d980f70852) (w 0x3040aa87b7008a 0x9d43dc81010f7a 0x1edc0228ccf0f7e 0x4043de80c102aa)))) (q (q (q (w 0x1f12104cb390f5e 0x3043758275887a 0x86c2bb8e508623 0x33cc35487c110fa) (w 0x6640c781c90d0e 0x1ec407a874b02fe 0x9a43e280c30536 0xbac1a1829b1352)) (q (w 0x10a418882e105da 0x1ec411284e301ee 0x1ebc06082bd00ee 0x4043de84c71672) (w 0x1efc3d986470f8e 0x5543db8045199e 0x138c1044077822e 0x4043de87bf00ee))) (q (q (w 0x249411687bc80ef 0x72679885328187 0x1fd43d5812110c5 0x331404e84628413) (w 0x39c3dd421b902e 0xd160028c8e8623 0xb1a1cdc5f10f89 0x17641cd43bb946e)) (q (w 0xc421cdc4290a92 0x102c56c43ed813a 0x107e35a810a883b 0x165437e86310a5d) (w 0xe9c4c684cb13f6 0x10e6394883a885f 0x10f63f28a6714e1 0xcb439f445194b2))))) (q (q (q (q (w 0x1d2c2c084050b9e 0x2d1430a445f81ea 0x2ffc19782a70552 0x458242a98dce) (w 0xcbe61587b08003 0x1f8a0aac1550f6d 0x14ba231c7e511fa 0xb22235c4330bea)) (q (w 0x1502244c0c105d2 0x19aa249c4e90b6e 0x2cf41f244b18176 0x8f414e81ac8983) (w 0x2eb463244e1830e 0x18c0364501877e 0x28ac49b806106ca 0x111c3e2450791d2))) (q (q (w 0x94e2e88252888f 0x1f12124c2490f89 0x17b43e2424b8496 0x14d62f787c48a5b) (w 0x156229cc5530f89 0x17943e245458ba2 0x15662f487c48aa7 0x1f12128c5d104a1)) (q (w 0x11143e244438886 0x112e2e8844a888b 0x155a2b6ca0d0f89 0x29543e245578ba2) (w 0x176656e87c48b6f 0x1f122f2cb690f89 0x294c3e245e99126 0x17be58087c48bdb)))) (q (q (q (w 0x1f122f8c6050f89 0x17445da460596da 0x182e5f087c48c13 0x1f12310cbe30f89) (w 0x17445f4463d8d56 0x93e12787c48ccf 0x2eca335cc850f89 0x12e43e246778ba2)) (q (w 0x181e30387c48973 0x1f12354c5d11929 0x2b3c3e246ab940a 0x1ad66d687c48d5f) (w 0x1f12365cdab0f89 0x23643e246d59b72 0x1bf65d587c48daf 0x1f1237fcbdd0f89))) (q (q (w 0x379c3e2471398fa 0x1d3670887c48e8f 0x1f121c8c3910f89 0x382c3e247679c12) (w 0x1fce56687c48eff 0x1f12403ce730f89 0x17442364859985a 0x14662e8851888db)) (q (w 0x257a43ecf4d0f89 0x17443b848938ba2 0xf6e2e883da8ee3 0xa52046c5d10119) (w 0x232c3e242958ba2 0x9662e88258916f 0x1f121fbc5d107ed 0x4dc3e240098012))))))) (q (q (q (q (q (q (w 0x232e4b587c4826f 0x1f123bcc7790f89 0x174408741dd83ba 0x235652187c4821f) (w 0x22ba0e2c5d10389 0x17444d548af8ba2 0x24264ba87c491b3 0x1f12485ccf30f89)) (q (w 0x2f643e247f78fee 0x243e2e88a28921b 0x1f12492c5d113c1 0x174442445098a12) (w 0x24a64ac87c49093 0x2e2201ec03d0f89 0x1744608493b8ba2 0x3e62e880f8928b))) (q (q (w 0x2a8a306c60d0f89 0x2af43e249598ba2 0x25364a687c492bf 0x1f12334c6690f89) (w 0x2cd43e2496b965e 0x25d65a387c492df 0x1f122e8c5d118bd 0x2ea43e2497f94a2)) (q (w 0x12be25787c49313 0x1f124cdcb850f89 0x1e5429047c59d1e 0x1e56763879a8a43) (w 0xb5a4d1cb81106d 0x2d4c43149ab8ab2 0x26de2a58d949363 0x2dc228cc98d0a31)))) (q (q (q (w 0x13ac46b49c99bee 0x111c4d648d7931a 0x27f62fa861c93c3 0x105c3db804b1331) (w 0x132c2a58e5a8097 0xf7c4228847140b 0x278c6fa85969417 0x216a506c4cb13f6)) (q (w 0x1f0a50ac8530946 0x28a63538a2585f6 0x172a521c5771aa5 0x36f2123c5cd048e) (w 0x3c2c4074a49881e 0x294e241878e94a3 0x294641c8a511075 0x2082477c40711dd))) (q (q (w 0x121a52ac8270e8a 0x8f44724a5d847a 0x1b1c564863a91cb 0x1c0c01146c78bea) (w 0x2fc0844a67983a 0x17062e0861a94e3 0x10fa53bc43f1761 0x185c6044a8b8a72)) (q (w 0x14cc2a08473081e 0x3b8230bc0f50eee 0x185c2e683870316 0x198c4b987a90b96) (w 0x177230bc0f50e96 0x4a4413427d84fa 0x1f8a094c81f0f9a 0x91254ccc491956))))) (q (q (q (q (w 0xa0c143808504b6 0xa147208282848b 0x205409f87e084b7 0xe3c64c4aa3901a) (w 0x14443248980871f 0x2aee09387be955b 0x2af63e9811d10a5 0x39dc32a81530d89)) (q (w 0x10b422e852e8d8b 0xe1c1ac855e885b 0x3ec1338250870f 0x26344f9426785b2) (w 0x121413f89d893e7 0x1f1c2198a670bea 0x1b02561c7b30f7a 0x33d42f046c189ba))) (q (q (w 0x2b3665a80069593 0xcc2567cea910c5 0x10cc4ec4ad58546 0x10e621c883c95b3) (w 0x284a56dccef0f61 0x18d44ec4a138c82 0x8f421986eb12b6 0x2bfe1cf83ee95bb)) (q (w 0x6ba580c5af1409 0x13f46a14b0583a2 0x2c761fe85469613 0x26ea590c0a70ba1) (w 0x2fcc47849bb8826 0xfac1ef844c965f 0x11404887b7076e 0x13221dbc7af17ea)))) (q (q (q (w 0x2be419943df93a2 0x1fb469a861693a3 0x190440f46178fca 0x104c3f646419426) (w 0x284e3f887930a3e 0x1e82056c3b70159 0x2fc40544b358242 0x2b6056848b076e)) (q (w 0x339a245c7db0899 0x1e9a0e8c59503a2 0x2b22cac799066e 0x133467b40ad937a) (w 0x283c3918914899b 0x1f2c2728a208e47 0x139640b8797102a 0x2174413820f1001))) (q (q (w 0x1a9c40b885f0f46 0x1eea3e5c4c50a66 0x2441a8848f064a 0x104c391448f8852) (w 0x249e0f689268e47 0x2b0a59ecdd10ff1 0x8942454ac3931a 0x1f4421448b83fe)) (q (w 0xca44d282d880fb 0x117471a49a585c2 0x280405589990cc6 0x130626083f0968b) (w 0x2d1e3f28a691231 0x5341588dbb096d 0x20ec022881a8563 0x1c9c3418b6b177a)))))) (q (q (q (q (q (w 0x136442884dd1442 0x2d2609084db088e 0x1e408480e90085 0x19b426486710d02) (w 0x17342d985b10dce 0x10e107838b08b2 0x3404185310015 0x7cc085810900f6)) (q (w 0x1d5c35386830ce6 0x83c241826b0086 0x2c07a871a8017 0x2b47af400b8642) (w 0x10e25a800d95e2 0x234a03cc5391979 0x27ac26c407b8a72 0x29f426b40e98786))) (q (q (w 0x21cc00643218772 0x120e341810a8717 0x17920b5c2b102d5 0x18f4638834b0892) (w 0x44c29c86450ad6 0x31c2298c0050563 0x14e4089856b13da 0x2ad40fe85a28b63)) (q (w 0x16341a4834b0c16 0x44c2f481930c8a 0x16c42988539191e 0x18f41a585e48a63) (w 0x191431e45b18c8a 0x2ad4296460b8696 0xd3c24b8587051e 0x25d42d8860b0892)))) (q (q (q (w 0x44c29c83cb1996 0x12e22d8c5310bd2 0x16ac3f9858d0692 0x64c29c85b10082) (w 0xac429881130bd2 0x112432285e48327 0x14e4665834f06d2 0xf0435742b18326)) (q (w 0x35e42c6801f000e 0x7e29c85bf0292 0x332c42c83cb0886 0x14e4158834b0326) (w 0x29dc38943c18c8a 0x12546bc858d051e 0xf2c2df801f0292 0x64c665897510b2))) (q (q (w 0x14e415885ef0696 0x1122158c3c10c8a 0x64c32285e5163e 0xf0615886050082) (w 0xf041a683f915d1 0xf060c985390c0a 0xf042ce834d0971 0xdd46d142b18562)) (q (w 0x14e432285e50892 0x183a0c9c2b10326 0xd8a158c14b0b12 0x20c0078383005a) (w 0x307c3518785110a 0x21e4198400f880e 0x18344914083820e 0x86408f897286c7))))) (q (q (q (q (w 0x157c48f85e08707 0xfe644181088783 0xa5c1998dbf1521 0xfe433c829b0d9e) (w 0x6f40ff82010212 0x151a1fcc17312ee 0x5ec732444989fa 0x9aa0bdcb33077a)) (q (w 0x6e43a7453187fe 0x37426c459d8382 0x16ae1de856c81bb 0x9a415281f90b81) (w 0x298c02282eb0f66 0x1ef40aa85f50ac6 0x3d43b587770f6a 0x1ef20fcc7c70a4a))) (q (q (w 0x5240be45b18182 0xb2e165810682fb 0x1eea111c2230f61 0x17061a8836f0e2a) (w 0x19a42f486290c79 0x182e0028b8706ea 0x27b231ec5391b46 0x156424c46698a72)) (q (w 0x15ae5c383750ad6 0x1312336c9b913ad 0x105c4eb46719142 0xe0430d46738646) (w 0x1d222afc57d0abe 0x2634252849f14de 0x263479189128afb 0x26343fd87f48e93)))) (q (q (q (w 0x26343fd884a8e9f 0x1e164c684c88eaf 0x4f2262c98d0989 0x1a042018a711cee) (w 0x2634264850d08e6 0x3be477e8b72827b 0x21ce6578b6e8fe7 0xe5243cc3750225)) (q (w 0xfec2488051143a 0x182c00d8878872b 0xfc437b87fe8037 0xc1c0dc88d88c17) (w 0xcc40c38e9490f3 0x263436c86651232 0x1df63be87b09107 0xa2470f815f0cb1))) (q (q (w 0x57e4c6809d063e 0x1132442cba514b5 0xb84163444d931a 0x7fc69083429143) (w 0x132437b84c09227 0x10a45aa44c1931a 0x247e1fe84c08993 0x7c20f9c98d03e5)) (q (w 0x26340fa41f1931a 0xcd64c6833483eb 0x41a199c98d0665 0x26340854107931a) (w 0x4264c681088217 0xa12086c98d0219 0x26341434285931a 0xcc64c68330850f)))))))) (q (q (q (q (q (q (q (w 0xa22141c98d0505 0x26342374289931a 0x11ce4c6847288df 0x29d24bac98d14d9) (w 0x26342424a1d931a 0x29b64c68a8c890b 0x338a243c98d090d 0x263407a4a6f931a)) (q (w 0x12364c6848c81eb 0x29aa25dc98d0975 0x26340114a6b931a 0x131e4c684c68047) (w 0x2c1a265c98d0995 0x26342814a75931a 0x26ce4c689b28a07 0x30ea3c5c98d0f15))) (q (q (w 0x263461c4a77931a 0x14364c6850c94fb 0x14ba28fc98d0a3d 0x2634299452f931a) (w 0x145e4c685168a67 0x158a2a0c98d0a81 0x26343114563931a 0x190e4c686428c47)) (q (w 0x229a331c98d0cc5 0x263434448a7931a 0x1a764c6869c8d13 0x1bea376c98d0dd9) (w 0x263438746fb931a 0x6164c681848e1f 0x1d0a39fc98d0e7d 0x263479e4743931a)))) (q (q (q (w 0x2a464c68b4c951b 0x1d423a2c98d0e89 0x263407b4751931a 0x256e4c6895a81ef) (w 0x22c23c3c98d0f0d 0x26344b948b1931a 0x11d64c6847492e7 0x1d52531c98d14c5)) (q (w 0x26342294755931a 0x1c364c6870c88a7 0x27fa500c98d1401 0x26344f149ff931a) (w 0x4e4c6801293c7 0x1d4a527c98d149d 0x263454f4753931a 0x12064c68480953f))) (q (q (w 0x2472473c98d11cd 0x26344ec491d931a 0x1dce4c6877293b3 0x2b020e4c98d0391) (w 0x26345394ab5931a 0x26664c6899894e7 0x2c62560c98d15d9 0x263409f4ae9931a)) (q (w 0x27be4c689ee827f 0x2dfa576c98d1625 0x26344eb4af1931a 0x2c1e4c68b8c93af) (w 0x252a589c98d1649 0x26345e2494b931a 0x18e64c686389633 0x6a258fc98d1799))))) (q (q (q (q (w 0x26342e941a9931a 0x21e4c680868ba7 0x17522d4c98d0b51 0x263419b45d5931a) (w 0x2a5e4c68a96866f 0x124a076c98d01d9 0x263409d4493931a 0x28c64c68a308277)) (q (w 0xaa239ec98d0e79 0x263445242a9931a 0x107e4c6841e914b 0x11aa1c6c98d0719) (w 0x2634290446b931a 0x1cd64c687348a43 0x2da3fdc98d0ff5 0x263425840b7931a))) (q (q (w 0x9a64c682688963 0x2412394c98d0e51 0x263422f4905931a 0x284e4c68a1288bf) (w 0x2b52592c98d16bd 0x26345804ad5931a 0x2a8e4c68aa29603 0x29721efc98d07bd)) (q (w 0x26345334a5d931a 0x1f2e4c687ca94cf 0x295230bc98d0c2d 0x26345e74a55931a) (w 0x2ae4c680aa9667 0x2832502c98d1409 0x26344e94a0d931a 0x9164c6824493a7)))) (q (q (q (w 0x10e2362c98d0d89 0x26344e84439931a 0x179e4c685e693a3 0x2b7212dc98d04b5) (w 0x26342ca4add931a 0x10b64c6842c8b2b 0x2d12245c98d0915 0x26342414b45931a)) (q (w 0x29c64c68a708907 0x20a007c98d001d 0x26341c14083931a 0xfe64c683f88707) (w 0xb2a0fcc98d03f1 0x263433642cb931a 0x19c64c686708cdb 0x2b62339c98d0ce5))) (q (q (w 0xd8c46a498d931a 0x1aa602286a886c7 0x2a0243cc14d10f1 0x20da56cc00d128a) (w 0x1e6c41d87e50016 0x2d3634184c48017 0x2d4e40f88a90f9d 0x2bc43c84b558fca)) (q (w 0x22a457887988f23 0x14445aa87af0f22 0xb0c0f847918f62 0x1a9c08483331153) (w 0x1ffc26286810db2 0x2bc4209879895e3 0x142402286170a66 0x90455288268c2f)))))) (q (q (q (q (q (w 0x2be43d885090c2e 0x12e443e87748c2f 0xedc02880630c2e 0x13644bb8b2b09ba) (w 0xd240228061077e 0x12e60318790876f 0x1fe43d38b4910bd 0x274436788950732)) (q (w 0x136426e805115f2 0xf8c46687b1077e 0x2a9c1a780630c82 0x25dc5958509076e) (w 0xefc26c84db088a 0x1b21ccc04500c2 0x14425c43b786ce 0xefc26c839909fa))) (q (q (w 0xdc0308509008a 0x12e637187e48733 0x114028806101dd 0x12e632084b88c2f) (w 0x12e402286e316a5 0x185c03080630f62 0x190a25cc0450c82 0xd941ca461787fa)) (q (w 0xe561df85010692 0x141ca80ad0ee1 0xe641df89590732 0x14423a450181a2) (w 0xe641df895888eb 0x94a3b8c4b901a2 0x50414980fd04ca 0x2b42a28beb0c5a)))) (q (q (q (w 0x18423088ad1286 0x24e41ca80510062 0x14043b8800d0716 0xefc25c80d100c6) (w 0x20da056c399008a 0x2ad43cd800b0826 0x2cbc16d82e10f62 0x9c28380510072)) (q (w 0x146c08061008a 0x13641cc83f70716 0x18c05680db077e 0xcc410c8ec68017) (w 0x2b626286d90cc6 0x34675e81070f5d 0x3f640b8a210f2d 0x1e1448d8a210f7d))) (q (q (w 0x94e2ca87928283 0x86e3d8821b0fd9 0x1fc46e888bb141d 0x30bc41342658242) (w 0x1f6a149c2410faa 0x23a21cac06100a2 0x14429b839509fa 0x24dc1db439580c2)) (q (w 0x1fba1ccc0631456 0xede3f08dd10d3e 0xd443af8a1b101d 0x1b41db81e70852) (w 0x1eec322864909b6 0x18c3d8800b077e 0xe6449b839500a2 0x24dc50b80610d1e))))) (q (q (q (q (w 0x1b61df868f1456 0xfec1fe893b0f95 0x155c4f6803900a2 0x15b426c84dd0716) (w 0x1ec41ca806d077e 0x14821ccc00b00c6 0x131435381410dc2 0x104c12941418f62)) (q (w 0x50435487cb0526 0x18401c805101fa 0x1e1448d806d072a 0x155c4f680f50eee) (w 0xefc2b680630f62 0xe641b28aa70016 0xefc26c84dd0716 0x374449386e08283))) (q (q (w 0xa4e030805108ea 0xa63cb80291019 0xa4459875f1679 0x1fdc1a88367154e) (w 0x18402880630f62 0x2c3dd806d072a 0x1364214814112b2 0x1ac2014c3bf09b6)) (q (w 0x1ec426286a70526 0xa6014800b00c6 0x206a149c09d0899 0xb6c04e82e10156) (w 0x1eec1ca8039089a 0xa426c84dd0282 0x1843d7800b077e 0x2ef41fe87828053)))) (q (q (q (w 0x83c5fd4365910a 0xd943cb80fd0826 0x1ebc2d687bb0f62 0x137401480390b4e) (w 0x50426d842909b2 0x144030839500da 0x86c1df800b00c6 0x1eec4ac802910b2)) (q (w 0x1841ca806d0282 0x2c1df80510072 0x293c3e4400b80c6 0x3af428140298fda) (w 0x1b604e850280a3 0x1c005c0370015 0x50622384d681fb 0x7461d381d11b29))) (q (q (w 0xf2105c20b03e1 0x175c142403d8daa 0x300a107c2a30c3e 0xe0c3cc421b839a) (w 0x1b3c198843d05d2 0xd241e2428581ea 0x2df432281e30b1a 0x7fc2ab8571036a)) (q (w 0x1462e81bd0c1a 0x1a400a801902e2 0xa6c5698284872b 0x1141ca87b71b8a) (w 0x1ed2142c06500aa 0xaec0ca819f061e 0xa641248233008a 0x1143db86451b8a))))))) (q (q (q (q (q (q (w 0x1742124c01502e2 0x10f2124c249002a 0xb6c2ab80b107f2 0x202c0f080ef087e) (w 0x19414d8195029e 0x1141428a190c1a 0x9240de81ff00aa 0x1e1202acdc502e2)) (q (w 0xac16440658e0e 0x9fc28140ef858e 0x260c31f41bd8aca 0x138c53541ff85da) (w 0x14e438942498f7a 0x207c09187e2850b 0xe5626e895a8577 0x278a1ccc4070ba5))) (q (q (w 0x28d43c243b78b5e 0x6fc76443f786b6 0xfe61c48e3c837f 0xccc19a8a2304ba) (w 0x1772209c6cf0e36 0x2c407b44758aba 0xf941e785328973 0x14063c286f707fe)) (q (w 0x173c2e681d70825 0xd7e1af83f28a0f 0x298a261c4c307c9 0x129c239453789c6) (w 0x39dc279813c8abb 0x4f63c2868114e2 0x136a279cb391d95 0x111c0668b4f118e)))) (q (q (q (w 0x174e32f80228ba3 0x1a9c17581a50d89 0xe5c26286eb059a 0x1baa0d2c0450f66) (w 0x1143d981a505da 0x26a411341a58182 0x9d42634227808a 0x3d6c1a187b505c2)) (q (w 0xf2213ac7bd0452 0x343e18b590c2e 0x1f0a03dc04500f6 0x28bc1cf85ad0c0a) (w 0x1ee42038c010b9a 0x1bdc34f87c100f6 0x1ef407a87850e96 0xd0c11287b10402))) (q (q (w 0x1ecc13a814f0612 0x45c08087af008a 0x3c743ed8647044e 0x98c29a407b8a4a) (w 0x1dc3da426384de 0x9be29287db00ef 0x1a7c6d382050489 0x63c65687c102b6)) (q (w 0x63e14d817f0332 0x270c0ccc4290971 0xaf40c782b904c6 0x13143b586b704de) (w 0x191c3e387b101ea 0x138c03d80450f66 0x17429281010f7a 0x3ea0c7c5250fb6))))) (q (q (q (q (w 0x3ee13682630332 0x23c07b80b1008d 0x3ec69b84290886 0x1ee400482490936) (w 0x3c740228117031e 0x1ef4271807b0fb6 0x1da023c5250202 0x1f6c78e80470606)) (q (w 0x138c09240478a4a 0xc0c3da80c1047a 0x369c5df407785c2 0x16e411b84a9094e) (w 0x124c242876b0eba 0x3d4011853704d2 0xa6c27185f50df6 0x4043de87c7008e))) (q (q (w 0x53c0bf80450f66 0x1f6c78e8647044e 0x53c11483430a4a 0x1dc3ed8227022e) (w 0x1ebc32387c7008e 0x149408087bd1e3a 0x1a1203dc0450f66 0x158c29b82a50b72)) (q (w 0x38c19184e304d2 0x69402287b31e3a 0x45c1a182250f62 0x1ebc03b85250fb6) (w 0x1de02287b31e3a 0x95403b829b04d1 0x1ef432387c7008e 0x11e292807b0202)))) (q (q (q (w 0x191c66d82ab03f1 0x11c0a285250202 0x2c3c233849080ef 0x1c1a88031006e) (w 0x126c37b81b307e2 0x2420482490f0a 0x1e3c03b89bd0f72 0x40402381451672)) (q (w 0x1efa023c1170a4a 0x23400d407781ce 0xb2439886a480f7 0x1da07dc4c50cca) (w 0xd046254047808e 0x13d45314101890a 0x5161328252824b 0x5fe24b89450931))) (q (q (w 0x11e02380e702a9 0x21720c7c5550bb1 0xaec4134199867a 0x7e632086ea834b) (w 0x916375832914b9 0x94e3d7811f0f4d 0x2b4a12ac4430921 0x1743d842638836)) (q (w 0x9a605882cc84cb 0x2962136cb190c39 0x19c2137c795023e 0x74c31f4275841a) (w 0x17242e581470a56 0x17fc5d084310dca 0x22c431885c883a7 0xa7c30d81d3081e)))))) (q (q (q (q (q (w 0x25443a5876b054a 0x128c26380f50e7e 0xa7e5a78b3683a7 0x3da152c32d1155) (w 0x77a15cc5031696 0x38e452082ef06fe 0xb44ff42bb89e2 0x8f414442ef8056)) (q (w 0xcf64fc87b08613 0x1ec20d8c1b10f61 0x8cc1cd416982d2 0xd060ad89e50512) (w 0x24621bfcc1d10b5 0x1c34425439b85ca 0xf2642d886d0fea 0x2b8432d8d6f070d))) (q (q (w 0x1c0c107836a870f 0x1ec2107c8870cbe 0xbbc08444439516 0x119e20b848685df) (w 0x1ec2242c2e90f0d 0x8740be40138026 0xff4286417d808a 0x42401683f6843b)) (q (w 0x14142018a950eda 0x26c34187030dea 0x8c26584730a1a 0x12e61ad8755098a) (w 0x1382282c88f10a5 0x83c1bf4327864e 0x1c0c419820f8e06 0x96612c888a86ff)))) (q (q (q (w 0x32fa184c09d0611 0x29643a844e1880e 0x2112295c7e50fea 0x103c28645378e8a) (w 0x1fc4219842e8b73 0x10be3f489910fd6 0x1b3c49e8327112d 0x175e263892b01ea)) (q (w 0xe542a345ff8cc2 0xc6c1ef849b020a 0x10cc3c28707022e 0xe561748b448637) (w 0x1d4a302c57703a5 0x216c434886d080e 0x22e401446179096 0x108c39b884a8053))) (q (q (w 0x96e73f825a8c37 0x215a101c2031105 0x3043da461f866e 0x4f6476813c8c5b) (w 0x246c3ef882f101a 0x126c05b463f8f0a 0x18fe31f88268ce3 0x96a342c3ed0f65)) (q (w 0x18f43dd468f8302 0x2c0a358c091013a 0x4fc3de43d987b2 0x1b5609f87b48d8b) (w 0x1ed2398c2750f61 0x1e62368c7bd0da2 0x1534235473780ba 0x4323a8c65b0e5a))))) (q (q (q (q (w 0x1a0c12c8aa90122 0x1d4e0608433098a 0x1d7e26286830219 0x7c417d802f0ea1) (w 0x8343af809b012a 0xebc3e387530f62 0x299435387110eb6 0x10cc08184c50f0a)) (q (w 0x11c3dd87b50182 0x1d463de855b0da2 0x2743da80c10489 0x29723a9c0470f76) (w 0x209442d876d8546 0x1d443d9809d0ea6 0x1edc36880470f76 0x101c20985ce8da3))) (q (q (w 0x1d4629c8e3e8827 0x1d4e3d8820d15e1 0x1ec236ac6d50f79 0x332c57147378e6e) (w 0x5440cf87c510b2 0x131435381f303e2 0x14e43a887b1041a 0xeb45004771808e)) (q (w 0xba42a18b950d4a 0x131436c80c10ed2 0x34ec0818a650e82 0x1dc43e3855b0f86) (w 0xeb636a86d10f6a 0x1ec43e1847f0f71 0x1ed40608771075a 0x1b4408180470f76)))) (q (q (q (w 0xe5a1d6c7bd0daa 0x1ecc04e87b50182 0x1b541d680470f76 0x64c43743ad8f7a) (w 0x11fe36a86d10206 0x834368ca290989 0x2cec02e87b10ee3 0xeb436a847f0f6a)) (q (w 0x13c413543ad8f6e 0x1bdc338426b87fe 0x13143c2850d0d06 0x100c1ab83ee87ff) (w 0x153439586591c62 0x1364214839f0bc2 0xd5e2c784dd09ae 0xc86456832117f9))) (q (q (w 0x20721f7c74b0825 0x85412d44138bfe 0x28c212dc2e505c6 0x128c3a2447f8162) (w 0x1b3c1cd83ee8ce3 0xfbe6f9844c8737 0x1e0e12787758f76 0x1c48589eb0721)) (q (w 0x18f400d8379051e 0x1d4325428f8a72 0x2440b9867686f3 0x5ce13a844d0f62) (w 0x1db21c8c413105d 0x1eec3da87b3013a 0x163c0b9839106f2 0x2cc426685e486f3))))))))) (q (q (q (q (q (q (q (q (w 0x36121c8c53909f2 0x2e0c6bc801f0292 0x1c1dc81770226 0x1d4429c828f153a) (w 0x192c147839101d2 0x7e1bc8539075a 0x2662074c4450509 0x14e43c141138546)) (q (w 0x7e1d68379003e 0x1eda0bbc09d072d 0x40c437801f803e 0x10b411c8de0850b) (w 0xdc43b585f50bba 0x7c211cc0230eba 0x168c3d8819f041a 0x16b411c854904b2))) (q (q (w 0x1ddc3538b950c76 0x158c1b884c50d9e 0x1eec3e382e90bea 0x8e63da801f008e) (w 0x2743da841714b9 0x11c3dd82390f66 0x2c40bb4239803e 0x13f44568acc84b3)) (q (w 0x7c142828f8a22 0x8e429c83ad0206 0x244226401f8f6e 0xa1620483fe8473) (w 0x2b5a12dc25b15a9 0x2b121bcc4290946 0x9ac47686e7094e 0xb9c0de878c8723)))) (q (q (q (w 0x6f607a86cf0166 0x140c26e80b10281 0x26408542e788e6 0xffe3b387ba8217) (w 0x1a44000890502c1 0x8545ff86550e02 0x3d436785e70422 0x2a7a000c7850e0e)) (q (w 0x282204c5030162 0x1eea050c44d0132 0xb1414444138526 0x126404882e6885b) (w 0x341b784470936 0x128c04e840885cf 0x2c41cb44998f76 0x5ce0b98976899b))) (q (q (w 0x13e427d8a1103b9 0x13f4320878683bb 0x253a27dc0f50d9e 0x2c426b85590472) (w 0x13ec3988a311c7e 0x25dc1d681730c96 0x68c36f814682e7 0x2dd422e860109ee)) (q (w 0x2e5450080ab0c4e 0x1eac3cc854905d2 0x12f469d8e3f04a6 0x3d4367851101c6) (w 0x185211cca650e82 0x240c20086390652 0x20ac2d7820d1542 0x1ddc3a58821105e))))) (q (q (q (q (w 0x8e43d8877101ea 0xeb4081811f0a4a 0x25dc00f81730c96 0x241414d8dca84a7) (w 0x8e436787b105d2 0x2c4bb852501ea 0x5cc4bb811f0f6a 0x7c1d6810304a6)) (q (w 0xfb422641738c96 0x5cc32582398f66 0xfb60a087ba84a7 0x1aa27dc53f1195) (w 0x77427d453f8546 0x29743da41dd801a 0x11c3dd809d0a7e 0x7c12981730f66))) (q (q (w 0x1664161839689f7 0x115438b84f7079e 0x1bec4ec89fb1c8a 0x18942d782ed090e) (w 0x10e411e80e30bea 0x207c41e883b0a22 0xeb425e810309f6 0x2743258525003e)) (q (w 0x94c3d980470f76 0xba400040e382e6 0x602387bb0ed2 0x15c429a82b10b19) (w 0x1c5456b83510852 0x28fc224849b071e 0x5443da82350002 0x1c1c32f82331892)))) (q (q (q (w 0x4dc3c28023090e 0x14fc04e84bd0ab6 0x38c081851109fa 0x45c02387bb0f66) (w 0x5cc1d6864b04a6 0x16541da4001803e 0x144427e85470836 0x5cc08b87b30206)) (q (w 0x94c08f801f0c96 0x8d61d680010016 0x163429a814b14bd 0x170456b85710852) (w 0x8cc6248151198e 0x8c24387070cbe 0xac624d809d0f0a 0x38c29f8001046a))) (q (q (w 0x94c02387bb0f66 0x39a2000c01f02e6 0x87c32a839706ba 0x283c3cd81890426) (w 0x2741fe8a3f0a3e 0x84e31286f5133a 0x304c26985490519 0x1c5456b83510852)) (q (w 0x84c41842358936 0x314a09bc83b026e 0x151c09b82138016 0x1c1c3bb8901046a) (w 0x1e143d880f513f6 0x20ec19b85af0c4a 0x13f4000881f107a 0x1eec3d980e30a22)))))) (q (q (q (q (q (w 0x5cc1298117008e 0x40c1d6801f0c96 0x1b9427785308003 0x38e17881470cba) (w 0x42209bc7fb0f75 0xd6c2be41739d06 0x8d604a8433152a 0x2644cc82e302e5)) (q (w 0x11341938211042a 0x9d40fb881d08a6 0x19943c28681105e 0x40c5514173898a) (w 0xa36058810884a7 0x17ac15180c504b5 0x3d43678819047a 0x187212dc0230cbe))) (q (q (w 0x1ddc25384a90842 0x3d42fb874b0ed6 0x20bc41485770bea 0x163c45a817285e3) (w 0x17dc2548420864f 0x96c3a5877709da 0xba407a83151332 0x5ec07e43158bea)) (q (w 0x5cc193831482f7 0x1efc2c7800105e2 0x68c2da859682e7 0xc9e3848e38862b) (w 0x280c19bc73d0b5e 0x1ddc3a5886910da 0x5bc31d43ad81ea 0x61c1d685f514fa)))) (q (q (q (w 0x1ddc174893d112e 0x417880f50d9e 0x115449a416f82e6 0x157c46e818716ea) (w 0x1d044cc856314fa 0x1b3c3b587770e66 0x2994174893d0a5e 0x21742fa83710046)) (q (w 0x265442f882710c6 0x4081817302de 0x51c38c87ba82df 0x7543e08075113a) (w 0x61c153863b07aa 0x26642b1876b0eee 0xba42fa80f5127a 0x40b787c70f6a))) (q (q (w 0x130c211416f8f6e 0x16c43da4173880e 0x24404e83fe83ab 0xdc614d848085e3) (w 0x2c2238a1f000d 0xad615a8006875b 0x108c24d84dd12bd 0x128c51143b59446)) (q (w 0x61c04a821a87ab 0x140c35285651332 0xdc44cc4095927a 0x86e0ea87b505d2) (w 0x138c536849b0571 0x1ed420b88968573 0x86c1b8c0f50d9e 0xf9c1e683f28437))))) (q (q (q (q (w 0x13fc1e1818e879b 0x1da0c7c7dd000e 0x504053818f116a 0x2c422387670ada) (w 0xd6c04d83cc814f 0x1e1437b884b089a 0xf4c520418f90d2 0x29d443f84730a66)) (q (w 0x63c1de84d909ba 0x2f405884bd0b1e 0x218c3c286810172 0x2a5453a8a40831f) (w 0x3d438d884b04d6 0x21a43c287070d02 0x277c10143d390c6 0x80e00380690f62))) (q (q (w 0x176421483d30016 0x9e40c785550b6e 0x24f43dd80bd0162 0xba405980a7098a) (w 0x2c1de8202831f 0x13641cf83f71096 0x21a43ee818f09fa 0x24f43dd80b104f2)) (q (w 0xba405980a7098a 0xc3c0e68146831f 0xc32c86ad0486 0x24f40c3844d0136) (w 0x9e41748999054e 0x63c3dd80b9017a 0x5bc00080b3014e 0x1ae2001c7b50436)))) (q (q (q (w 0x2f0c12b8187039a 0x19e449586cf0592 0x41c04182cb0cf6 0x244503408385d2) (w 0x111c13c83eb0106 0x20c1d6884a8107 0xa9c04287208107 0x140c2b286a5030e)) (q (w 0x9e4041893d1332 0x2543dd408385d2 0x1ed417480030106 0x86c0b7800104f2) (w 0x15f2001c7b706e2 0xd6c258892d0136 0x1e1438386810f16 0x21632780028107))) (q (q (w 0x256434892d10b5 0x24b441282e90d8d 0x254252849f113e 0x40c08289930d92) (w 0x1ddc091811b0f76 0x11c3c2870701ea 0xc6c22c891e812b 0xd6c4ad84b10f16)) (q (w 0x1eec434885b1096 0x29e02387850d02 0x1ef20b7c0010f81 0x11c3dd816f0106) (w 0xc0428095014e 0x151a04ac7b90002 0x40c569841b06f6 0x13741cf8047022e))))))) (q (q (q (q (q (q (w 0x11c3dd895b12ba 0x7543de87850e22 0x2140018001012a 0x11c1fb87ba812b) (w 0xf7c2528b96831f 0x139c0c784bf152a 0x1e1434087070962 0x75602387bb06b6)) (q (w 0x17220c7c3a7031d 0x11ec086420387a2 0x18c419684248437 0x117a121c89d0dda) (w 0x95e02387bb094a 0x9b6153860104d9 0xea404d838707cd 0x1e1437b818f0eaa))) (q (q (w 0x1eec21a80230e66 0x11c3dd821b008e 0x1c440f780f70d02 0x5bc31687b90f0a) (w 0xaa20c7c003012a 0x208425282e904da 0x13a427381d50486 0x1d2c36787bb031e)) (q (w 0x1f1c07a87770ed6 0x63e001804702de 0xd64252871511ed 0x122446181ff04da) (w 0x10d43da82e9172a 0x1ddc3b586cf01ee 0x756262866501ea 0x10542e486310959)))) (q (q (q (w 0x13a42738243094a 0x48c08f87bb03aa 0x11c07a876b0e96 0x18b40c7857707d6) (w 0xc0b780950f8e 0x126c22440958f7a 0x10a4222836b147e 0x45c058810509ae)) (q (w 0x47e27e80470f76 0x134c24d84291529 0xfdc1fe839f0892 0x11c3dd811707ce) (w 0x13f43c287070dee 0x40c288816f0f72 0x5be04a8003010a 0x1f0c17482431405))) (q (q (w 0x11245a1849b0f6a 0x1f043e38ad30836 0x21428884fd02de 0x3d43a5876b0eee) (w 0xc00081170206 0x1c0c2134003812a 0x30dc1e687010de6 0x1eec1ad81050172)) (q (w 0x28b451e4085808e 0xe00187b6812b 0xcd20b7c4590955 0x2ccc412418f842a) (w 0x7be203882083ab 0xd1c0ffc38107e1 0x63e150818e8437 0x90e09f81ef1665))))) (q (q (q (q (w 0x280444b857517f1 0x2da153c2e90a3e 0x1c6c37887270d06 0x1efc12187bc816f) (w 0x7560f781d48487 0x1ed2164cb3109b1 0xb2e07a86cf090a 0x12e2196c4470731)) (q (w 0xa9c3e143359482 0x1b3c20387450936 0x155c59082b501ea 0xc12182cb0f6a) (w 0x11321a3c7b50ea6 0xd663c286f70e6a 0x42404d8c370669 0x1e143408501089a))) (q (q (w 0x1ed41a387bb0f82 0x233a165c7b90596 0xed426e849b0d6a 0xb2c22387450846) (w 0xcd607a871b0486 0x7bc22686bd0e89 0x1eea1a3c7850dee 0x372a19ac33506b2)) (q (w 0x1374795829b115a 0xe545838897108e 0xcd441080f50d9e 0xc12186110596) (w 0x30dc08442cb8f7e 0x1d2c2838662866b 0x42c19a435981ea 0x1eca1b5c7850d02)))) (q (q (q (w 0x22b46a843718596 0x108c3d887cd09ba 0x1c6c13a87990baa 0xa16142854501ea) (w 0x2442b38bf71149 0x1cba1bdc4950922 0x126c25a81e90772 0x17842f9842906f6)) (q (w 0x3d438d823d0bba 0x15142a480230eba 0xdec142882086f7 0x147c1c48584850b) (w 0x86c39c82b51056 0x108c3d884ed0bc6 0x7bc13a826b031e 0x1b3c2ad861114aa))) (q (q (w 0x1e1437b80f50e36 0xdc40018243050a 0x9d415385d68437 0x126c20380f50d9e) (w 0xc1b8821b0e8a 0x2ef43d9421b8f72 0xb2c10d8774850b 0x16b438484aa8437)) (q (w 0x2adc19084d10b42 0x126c23b80f50e96 0xdf42bc851f1056 0x1f3426e845902de) (w 0x7bc2ea826b0846 0x1c6c308882914aa 0xad62ab847701ea 0x3d436782a70bfd)))))) (q (q (q (q (q (w 0x101c153c7450936 0xc9a15ac7b3056a 0x63c19b43218e7a 0x20842ff8b07127a) (w 0x1b3c3d982b5108a 0x1eea15ac0f50e96 0x1e1434082b5050a 0xb2c12180030436)) (q (w 0x60e0c186948437 0xa160ef89e70a29 0xe4219bc5750bd1 0x1c6c09f885b066a) (w 0x4fe3c2868101ea 0xae219ac0990f7e 0xcd442088431326 0x113432386490206))) (q (q (w 0x209431f8820866b 0x1924022844d066a 0xcd656584130c8e 0x39a420185fb0cad) (w 0x10a41a885df07e2 0x1e1437b8495092e 0x38e21b8c0230eba 0x14342398403186e)) (q (w 0x28c428083710936 0xdc611e80990122 0x125424b84411939 0x1eec1b887b486f7) (w 0x1ee42268781013a 0x126c3a287be86e3 0xcd4324809112fe 0x1ee404e87bb06e2)))) (q (q (q (w 0x128c2044335889a 0x2e40c1828886e3 0x2b2a0c1c23d1896 0x13d428b4335866a) (w 0x137c20889c686fb 0x1b144128799017e 0xf4404c809300ba 0x1924282850d08e6)) (q (w 0x126c3c286810212 0xcd404e87bb001a 0x15242fa85da870f 0x424790838711a6) (w 0x1e1401186810eba 0x1eec5408429008a 0xe1e19a8091013a 0x3741f081491241))) (q (q (w 0x23442c688610716 0x32b466383bd14b6 0x1c65a80170a8a 0x341b783870016) (w 0xcd4081809d0f76 0x8741d940dd889a 0x126c25984b50f7e 0xcd404e87bb001a)) (q (w 0x2b2c22686d501ba 0x1eec5de8aca81bb 0xb9c3df421d969a 0x87419a80dd03ba) (w 0x77401f87bc83bb 0x1ed456587bb013a 0x32d44aa87b0807f 0xe7c01d800700d2))))) (q (q (q (q (w 0x1ac41fe87c31272 0x131c226850d0e82 0x3424d8acb01ba 0xfc03b8335007e) (w 0x3424d8a6c80d3 0x7744128335007e 0x1924413403f80d2 0x277201fc069007e)) (q (w 0x1b742a640698852 0x277465d826881bb 0x54c214843704be 0xc242f085dd02b2) (w 0x8c243865f0eba 0x7c20eec09d047a 0x9a626286a71976 0x8040f688a10685))) (q (q (w 0x153412f85dc83db 0x1cb40f682fb04d2 0xc240ac8153186e 0x1d7435386650536) (w 0x131424380b90cbe 0x156c11e83970046 0x1143d9809d022e 0x97e01f80470f76)) (q (w 0xd7456b83cf0115 0x1c1c38a8a6b06a6 0x1ed2045c02d0f0a 0x152453c425f84be) (w 0x8841128d790412 0xa6c18481511226 0x121c32f875d0cca 0x40c11e8023098a)))) (q (q (q (w 0x1143d9809d022e 0xfc3da80470f76 0x886323825f0f62 0x87c0a885751d55) (w 0x88210fc1f3199a 0x1cb45b242218c92 0x2e461b81a10cb2 0x1bac63480ef058e)) (q (w 0x1994011875d047a 0xe5a12fc159098a 0x45c0f6825f1152 0xa6c26286650d4e) (w 0xc2411e809d090e 0x11c3dd80230cbe 0x272a0f6c0450f66 0xbf418f425f8016))) (q (q (w 0x56451b83bb1cd2 0x7c44e98181040a 0x1a9c011865f017a 0x11c3dd84c50cca) (w 0x5144014181834e 0x3d43a587b1144a 0x1e408184c50d4e 0xfc3d9825f18a6)) (q (w 0x1e611080450016 0x1ecc0a2c0c10c3d 0x2cd42824205808a 0x5140bb425f8182) (w 0x5163d980470f76 0x28540e985c1066d 0x1ecc06085051e42 0xe5c0a280470f76)))))))) (q (q (q (q (q (q (q (w 0x1ecc04e87b10c8e 0xfc02387bb008a 0xe5a0a2c0790442 0x1ecc04e805d04be) (w 0xfc02387bb008a 0x43203cc079028a 0x1f0c3d8809d0302 0x11c3dd87850d02)) (q (w 0x516022803f0f66 0x54414482c503e9 0xb241dc834f1706 0x8c32f809d0162) (w 0x11c3dd84c50d4e 0x14e43d8809d021a 0x11c3dd87850d02 0x10a46ab8ad683a7))) (q (q (w 0x3a40e987b284bf 0x1141108145007e 0xd441a28a9c81d3 0x145460083f1073e) (w 0x40c06089930a0a 0x1e1434086f7021a 0x1eec02287b3013a 0x14e403c803f008e)) (q (w 0x3a60748221028a 0x2b5c16085290155 0x1c4c0a884290512 0x1ecc04e8cb506ee) (w 0x244a0a2c0470f76 0x121c144829b02a2 0x131433280230cbe 0x2b5c24e8b0a83a7)))) (q (q (q (w 0xe8c26d842907be 0x274162859b073e 0x131c3a087850e0e 0x9a605c80bd0162) (w 0x8041128073141d 0x152413480f08583 0x1c1c3e18145058a 0x1d04011865f0f0a)) (q (w 0x1ecc02387bb098e 0x11c0bb87ba828b 0x74a134c0450f66 0x9a408b809d028a) (w 0x1eec07a874b0582 0x1efc02287b3008e 0x3a43e180790442 0x285404540e9807e))) (q (q (w 0x3a44c986471802 0x1e1437b82690182 0x1143d981030f7e 0x1e401f80470f76) (w 0x8cc12f890881d3 0x8c383865f0512 0x32d43e281510f0a 0x27407485390c8e)) (q (w 0x11c3dd80450f66 0xfe03c8221007e 0x1ed203cc29b090d 0x189a01fc649007e) (w 0x3a6337881b1bfa 0xfc074823d0475 0xc22074c7c3008a 0x1eec3d981ed02b6))))) (q (q (q (q (w 0x2ef20a2c045008e 0x93c10e41ed8d02 0x1142aa87b101d2 0x6041cb421d807e) (w 0x1eec10e87b3013a 0xfc2aa8045049e 0x3a63d880e90f86 0x606074804504a5)) (q (w 0x4240d3831d113d 0xfc0c087850d02 0x60607487b10f86 0x1eec3d9820502ed) (w 0x1ec40748181008e 0xfc3e040e9808a 0x177422b843a8303 0x1c040c0854b0bc2))) (q (q (w 0x1d7404e8099186e 0x8f405c80c10046 0x10346044205889a 0xe7c26c84dd0a66) (w 0x1d0407a87770b32 0x280210ec5af098e 0xb1416181a302be 0x2f4011865f043a)) (q (w 0x2a7c25083710172 0x1efc3e180b1013a 0x81412787bb0302 0x2b2c3e18555008a) (w 0x28ec2cc4205807e 0x1b0c29984230586 0x1ddc38d86ef1c72 0x16bc263874101ea)))) (q (q (q (w 0x88604c844c843b 0x16bc384821d186e 0x30405e8205113e 0x3d43a587bf0f86) (w 0x2152102c03f1596 0x814518421d8572 0x68c1cf8688840b 0x1774214815f09b6)) (q (w 0x1eec11e854b0bc2 0x2c402287b3008e 0x212a0afc0b9017a 0x1c4c1bc820900ba) (w 0x1eec081835b0c8e 0x17602280470f66 0x1bec05582eb0c05 0x14a424e84a30eca))) (q (q (w 0x17421387150db6 0x1c1c3d987bb013a 0x57c05c80c10f0a 0x11c011865f0eba) (w 0x1efc3e18555008a 0x60401f820501d2 0x81413480c10f7a 0x21141ab842280bb)) (q (w 0x155c11e82c9077a 0x1c6c05c80bd0162 0x1d743c286f701ea 0xed442240b98046) (w 0x191c43484990b56 0x11440c80f50e36 0x206405880b9007e 0x217401f889f008a)))))) (q (q (q (q (q (w 0xe3205cc05d007e 0xb1c0e484dd0c6a 0x1314332823d033e 0xb241de817d1b1e) (w 0x17401f85570162 0x1143d980c10f7a 0x50426e81c881d3 0x1ba20a0c4130b56)) (q (w 0x6a42a884a9094e 0x1ccc09f8c370e5a 0x1d2c2bb8ba10046 0x29040d4413f81ea) (w 0x2e841108c37027e 0x163c0a08f210aee 0x3d43a580b90162 0x1ecc02e80e90c8e))) (q (q (w 0x55c65540e9808a 0xd0c73486550536 0x4e408582e105da 0x1f418b82c7044a) (w 0x363c1cf83bd033e 0x2cc3ea80b10592 0x155c0228817047a 0x1e1437b868102fa)) (q (w 0x131433280230cbe 0x2442cf848a8167 0x40c12787670ada 0x2ef43dd410b808a) (w 0x15840a8810b0273 0x88461b872d0aa2 0x1ccc059864710f6 0x14143c280230d02)))) (q (q (q (w 0xfc02280e9102e 0x2e4058805d0b1e 0xec460040b39462 0x1ee42808c370dde) (w 0x2f43c286f70132 0x2ca452382888173 0x12f42c780b8817b 0x1742ab8cbd017a)) (q (w 0x1ec4011865f047a 0x28c4022803f0166 0x2e62d881088167 0x2ce3c286810166) (w 0x28c405882f10899 0x1e1434080b30172 0x12a42dc40b38f7e 0x2ce0598aca8173))) (q (q (w 0x2114251808b1801 0x6443dc408b90d2 0x1e1437b80470f76 0x1bdc3d987bb0116) (w 0x84c02280470f0a 0x1eec04e83970c8e 0x2cc02287b3008e 0x10b418e408b807e)) (q (w 0x2740c080bd82b6 0x197c3d887b30f76 0x2cc023808b0046 0x1eec04e8397008a) (w 0x11405987b3008e 0xb241cf807c8117 0x74c05882250cce 0x8f40a287b102ee))))) (q (q (q (q (w 0x1eec04e81170aae 0x197c3c286f70f66 0x1f602280470046 0x1eec042835b04f5) (w 0x84c4214085808e 0xe5c25e858f010a 0x1eec04e864710c6 0x8c399885d0f66)) (q (w 0x2f2042c045008e 0xe5c02387bb013a 0x197c03e80850f62 0x174045885d0046) (w 0x11c3dd809d007e 0x16c402280b30f66 0x11c30287ba807f 0x27401f839680bb))) (q (q (w 0x1143d980470f76 0x13741b2403f8166 0xef44ee84d90852 0xfe01f87b480fb) (w 0x1374412834707d9 0x1c6c410842302e6 0x2c43c286f701ea 0x2640498360810b)) (q (w 0x734768408b813a 0x26418e869f0056 0x22c4c540b38126 0x4240168c008117) (w 0xfe324803e805b 0x3a604f8b151df1 0x42e01f805b0f5d 0x14ca09fc03f0f5d)))) (q (q (q (w 0xc743e0414189ba 0x55e2198974828b 0x2b720afc9150dc1 0x24543cc417d8fe6) (w 0x2c4d74181904a 0x6a601f87af0347 0x26f43f589150f25 0x42c01f87851236)) (q (w 0x293a085c7bf0352 0x14c0e9c7ad00e6 0x6ca102c007169e 0x2d3c029891d0936) (w 0x194c03981408413 0x8161028141809a 0x8863df810b027e 0x1fb403fc8b900fd))) (q (q (w 0x93e01f80450477 0x27dc0ec81db122d 0x191c54e83c51996 0x93c2ab804513ea) (w 0x155c4f6810b0442 0x38c45b985dc83b3 0x2e4299875d139a 0x1fd445c823d0046)) (q (w 0x76e2ad803f0fc6 0x76a104c209000d 0x764323858f040a 0x25620edc7bf0216) (w 0x1d3a102c0d70786 0x201429942219172 0x138c43a424f9172 0x1e1448d82538f7a))))))) (q (q (q (w 0x2b3a12fc1db0216 0x9ee30d8a8f0ce2 0x15343968e450201 0x177417684290f76) (w 0x17d407689db131a 0x131435b823d0ab6 0x218a076c0230eba 0x209c42980ed0c8e)) (q (w 0x76c0ec858f04be 0x17e42d9865c81db 0x177422c8a930dce 0x15dc05c857f16ea) (w 0x8f44c887450846 0x1f8c3f387ef0fea 0x3d43a587851236 0x1d04011875d0e66))) (q (w 0x2ce40384101898e 0x1ec447280b11c26 0x2f447241d993ea 0x17c04887b10f82) (w 0x1adc3da81d915ea 0xfc3e18101098a 0x1efc32380ed0216 0x17b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019714067316767),(1,136352328269855),(4,995415378846400626),(5,14698537099),(6,127008090284239),(7,2129905577471137752055272991621151),(9,96722736381093845670412320),(13,1058472920454586482),(14,119310837670039),(15,9150643533478849101855),(16,123159329751184),(17,420),(18,1121499123834839191),(20,67707446668632111660138526),(22,100955857912324294663462923),(25,1008911880117026877),(26,1058470168789909645),(30,846779546632380530),(31,12953534495),(33,1121523315238363340),(34,1581239),(35,1761313),(37,1116998272918454304),(40,7896026205543435853850),(42,1058469619772547207),(44,10671497262),(46,544992186270670881),(50,343),(52,1058466322848104531),(53,9150639005135377276983),(54,391843406298734618),(55,927828395059970182),(57,123159127916625),(58,15101255872),(59,1761376),(60,101708516966422),(61,1058472920656568455),(62,4766908537162942745316768503562271),(63,554663031657897660813274251294),(64,1053939631262097546),(65,36574249258400280969076767),(66,510087515442483283372680667163),(67,409868250168680467),(69,59485407237976251967416350949559689226),(70,119861196939379),(74,886435798775146764197513707584),(80,1842002486312034314),(83,41210733380680143680404701278867021850),(85,7181402172),(86,9150404794861318799392),(89,262474420308425731350280232983),(91,106695673542748772845748255),(92,66526963638304),(94,569520125038454315638606716960),(97,15237992452830949728282),(98,544971292731105312),(99,27202970889757340920266758),(104,10552501480548282400794),(110,3911169165219880075336),(112,113812004331655),(113,479133691218048271657400916156215307010077),(114,14020070494798304485403),(115,1843415),(116,503637012845616319352831089184251855388682),(118,581899525431308118387597959200),(119,1414163272303001611),(120,13356496664934795034666),(121,9150593953745940783137),(122,413),(123,50583642456090),(124,579425458704447166655320440862),(125,18136064257743956060880902),(126,14698537094),(131,1288047087694594070),(132,157232310509594),(133,1008920128938000416),(134,157232243359766),(135,1117005965138223182),(136,911198830801340127131095220271),(137,544971293066715168),(140,1288055334098952214),(143,6937141223661031260738377006440475),(146,544998784078979101),(147,85771571437601),(148,8265006138415385100321),(155,963836847220981792),(156,1288147144863383583),(157,19647221496230696597069850),(158,58488486226286213858576681870402248727),(159,12953534622),(160,581899526390628881664897196064),(162,126447528566826),(163,222104838832168),(170,15033958433),(171,517967289569173578),(174,9731891246),(175,7139977687914897155813936638255136),(177,56629211357231),(178,100616656707630),(180,1121523314097201198),(181,1121499123834781831),(183,4427637461389677264968),(185,106397794988027802290487323),(187,47832447049754),(188,101716839481511),(189,129207784661199),(190,7504776311600451459777818459037702),(191,981902929555538035),(192,106393515744252206776795168),(193,421969244703354975981790823339307602886662),(194,57179906629649),(198,127006882013353),(199,1441187618577784864),(200,1504258906900848719),(201,1058472921126355058),(202,101716571013289),(203,13355960682153648021583),(204,8486511185786645037089),(205,13577348630436500594705),(206,97318390079534),(209,14698537119),(210,8265006138415519318049),(212,120410416357562),(214,6368939076971017257972522568499240),(216,102815948431406),(217,14497276039),(218,100617193595030),(222,2398342472198974070813),(223,1062978719373975691),(226,70730241085226080816947315),(228,113256207974432),(232,60149737269758787654810196241998233606),(233,8265069172316688883744),(234,8043708259921694244896),(238,39050514736427039979787215294714732575),(239,1585320401054597152),(241,129206173704365),(243,105562780344367),(244,1585320401323098144),(246,1932092072589000735),(247,927843784329928762),(248,166029477404714),(249,166029477404710),(250,166029410254886),(251,16644497505),(252,58035302232922388087365658),(253,986399382491603083),(255,1504251209178538057),(257,1657384043480326221),(258,8670956120620299018355),(260,542282724570580068453107638304),(261,1360122824748253201),(263,8539508527287539113596986302324758),(265,14698537135),(267,6973639411135840378912),(269,4543769840549461799902350890237983),(270,569518312461003295929179299866),(271,911224825362851499330266062865),(272,74961001586287450444267550),(273,97318121644078),(275,1116998822071083153),(277,86867257516055),(278,12765664863547799822362),(279,1558296054712647754),(282,56826951276124537651950867387947081734),(284,123707272200223),(285,67707889606676960547962910),(288,128657893728352),(289,8265123243002826063903),(290,34759015656392787813941270),(291,911160140673584439623822999596),(292,119853277708367),(293,102816485367922),(294,6369444173129812637842476311650351),(295,67707889606663762314788894),(296,100067639189619),(297,1585386929427062816),(298,972895731307823218),(299,544978990520606753),(300,85217990074399),(301,569507428660697427955360948256),(305,8301976199303758331937),(306,13892722734),(307,544750443698991235197847158899),(308,106105086926874),(309,1585320400450592800),(310,114861826256151606754508853),(311,614076294640216609290952581153),(312,8117522243524672831628),(313,1441187618913378336),(314,35737282281503),(315,1044962121572802695),(317,871584749322847063534669062176),(318,111829918476946136319320103),(321,1396146674501828646),(322,12987489725866499047456),(323,1396146674501730326),(324,1396146124410372118),(325,1058449279075737739),(326,157240564908063),(327,581901642269153225679712796705),(328,986376289995956362),(329,47832447057951),(330,8043748803866770071667),(335,986376289995956369),(338,1072075721242680591902941913106),(339,5050604746837704533552752033718304),(340,63145794518835846025728883961429983284),(341,106115422740637),(343,1585320401323098192),(344,5030609575595627290424260231094303),(345,1008911880251736097),(346,2776755874217456106564910822145185759814492192),(348,7932536850888888934426),(349,1010265470147006238399377178646),(355,1414163272303001642),(356,1058470171944501402),(357,554659404363948011002140033055),(358,517946396431958042),(362,6899906541816393212043),(371,571994494771501847447356047391),(375,10552019549200209666059),(380,986394433817034909),(388,93695994163116321102151711),(389,13892632622),(391,35738087735338),(392,1843286),(393,130872972157190267312922656),(394,1630361895557357613),(396,1072111691360620170398830813226),(397,557135886064202096774431907871),(398,56628540203050),(399,11437373169657520209951),(400,61146678571293626359994587408111042592),(402,1540278906820018198),(403,15054200548190407368797),(406,66196621237316331558404127),(407,1058448728715903022),(408,1441187618913452064),(409,1441187618913386528),(412,8043645193034236928064),(413,8265069192108837552161),(414,106115422855214),(415,1040450275608092810),(416,7261870192064704909931283600498710),(428,297136440615920120724659240992),(431,1504258905692782599),(433,842273747042017394),(437,1842004686878801951),(445,8523382169133892862102),(446,29319402748838783467339798),(447,69955653855569445169670854628402978838),(449,35737886253073),(453,1040453024387555530),(455,127008157278374),(457,127007083249801),(458,4427732046876047269920),(459,30238650351638),(460,8080619713538147221535),(461,8356649893145104130275695577661472),(471,1558295504352788506),(473,8523382168583667310797),(474,871580820129452313876338696224),(475,58829979639850),(480,61484056442545548688442607980019204146),(484,614088989689704316686761353303),(485,1062978720179241074),(490,12987052816778589233184),(492,8634071641874446803142),(493,1067473522573025395),(494,66498484158208914712928410),(495,47834259308566),(498,183623811194954),(503,100061396860959),(505,183623744045126),(506,2398346971950310744086),(507,56630687948874),(508,36271648864110448331882540),(521,117651435421727),(523,136352328237113),(526,3800421135786149535761),(527,2029367048982287867926),(529,1585320401323024416),(533,481935193746874447),(535,579421832738645061460455710750),(536,544999883657510952),(542,7084261372214187917342),(543,129207784399023),(545,1058472918575366190),(546,120410819158130),(547,120410953375858),(548,8302021240248908120221),(549,117661972979827),(550,2147737622),(551,886440030015578486134232768542),(552,74960485185573316563566622),(561,96721149956651034312310814),(562,127005875298350),(563,9150449851747642261526),(564,2398328957551801262102),(565,544998783407841367),(566,9150625516333104226419),(567,35737349390365),(568,6936786507619185672331),(569,53332488683552),(570,111829918476949987696984103),(575,10402136095),(577,238046415151126),(579,30790016974870),(582,66528238829624),(583,188030649950359),(585,7785373773),(599,9187514494833447780466),(600,1288079527045750803),(602,136903762043084),(603,1121499123901980838),(605,544999333834850369),(608,3357699280767577350162),(610,432),(611,416),(612,1666456670857748530),(613,424),(614,85215842394134),(624,12322888965331752706079),(626,871577495546406289803884019744),(633,981872136451498000),(640,53331616178208),(641,17594266632214),(644,12550856818),(645,846817485871673480282282582086),(646,53332220182560),(647,8265127745504016564378),(648,105563720744993),(649,1585320400987529296),(652,74961665939322519102947388),(653,111829881547431942942285874),(654,85771571175457),(656,1360192652260278310),(657,128646820257835),(659,1657383493254520849),(661,614076294640216583453972627486),(662,134155586650226),(665,53332488618016),(667,8486430071511235362848),(668,129208120270962),(669,129205167022126),(670,1053963273782313099),(671,9150639005131686223927),(672,7785513052),(673,1630361895557619791),(674,15705333875),(681,134705409581170),(683,15436898419),(684,124808731189362),(686,544988887400488992),(690,32989308665882),(693,8523364134390055624818),(694,986406529451376754),(709,7505070978808051422927532427984912),(718,8670811988941159620775),(724,13245307237657337069616),(731,1017933926604423282),(733,986394433816969373),(738,103367622153040725921095702),(739,66196436950019579625201696),(744,8080642266176270082162),(745,311),(746,53331615809565),(747,34760528316430630261211168),(753,1040455773166362759),(755,35738154893360),(757,544971292731113504),(758,124259646742642),(759,124259109585010),(760,1121520566459342962),(770,4464575989931483521057),(771,1121520564580032626),(772,8523233532200489115763),(773,864735114222420015),(774,102816619225202),(779,614088990132480244039597957207),(780,29319698108431838816362528),(781,106394622638942783038742560),(784,69520134538887693346340978),(785,58829174079505),(786,3473467),(789,1121524412870746278),(796,36573990882371763364560936),(798,1058472920454709362),(801,7181303856),(806,213856219643910),(808,216055242899462),(809,1058466873409265803),(810,213308745809960),(811,213310893555784),(812,222652312666118),(813,224851335921670),(814,224853617901608),(815,3449143),(816,35738087710752),(817,35738154827808),(818,3547451),(820,129208119550066),(821,1017933926738862194),(822,614080526249628192074428178464),(824,544988887064895520),(825,1116992767508471840),(826,927827290380312637),(828,3383583),(832,3514655),(833,3547423),(834,123707272192023),(835,216057524879400),(837,1269894),(838,3187043),(839,51509653781110971594074648733632790567),(843,3186987),(844,9150625516333103833223),(846,26391433527334),(847,56628540211247),(848,31133049948876931300982831),(849,29319698108421941600968726),(851,3547439),(852,869297543829471347),(853,1117016964482875506),(855,71032952232058840738758770),(857,36573806387904480635379734),(858,986407080079450226),(859,3547447),(860,4427475312559356477480),(861,1040455771018895529),(862,12322825909438941618199),(863,3350841),(864,12987503236668535349280),(865,14020579458185006104636),(866,119850727112735),(869,1099002568590942322),(870,10551929453568162258970),(872,128646820266031),(875,846779546565165170),(876,3547457),(881,35738154819616),(882,222656742391880),(883,224306009833544),(884,7261360160768925175141195976376392),(885,517946946456313882),(886,66527366414392),(888,3383631),(890,3481935),(891,3514703),(894,842274297670320242),(895,1121511768487010418),(897,3449175),(898,8486466157489234174016),(899,3514711),(900,1657384043413250121),(901,199018786078794),(902,4243233072146943696927),(903,544992186270941263),(904,3514715),(908,1824024375511933004),(910,12987489725869653237792),(913,3948040130968699535377),(914,851283145722814619),(916,66528171876412),(921,3449191),(923,932347381339766800),(927,66527433523256),(928,3416427),(929,53332219789341),(930,53332220174368),(931,986406527370879090),(932,702640713217204256),(934,120410952753266),(939,74961001311562375147143200),(940,126449676312647),(941,3416435),(942,3449203),(943,2080587798),(944,3039585),(945,12618554794363857715222),(947,986406526230118514),(951,100953940049993600305070159),(953,8634112174271494750287),(956,6936818041063652671602),(957,127008090284167),(958,846779544820039726),(959,1017916332539568242),(960,1581152),(962,428),(964,103915929870504),(970,9150449851753615007760),(978,7505070978810781734718419558088734),(980,1855536377958367264),(1005,123155906691105),(1021,544988887064903712),(1022,114861309292490270379434082),(1023,28724166703),(1024,91277847448039477437923375),(1026,1008926173902381086),(1027,1017933376915914866),(1028,1771099123350495289366),(1029,8080516178031825715357),(1033,9150593984536427307062),(1041,9150593984536695742522),(1046,8523238035801391882410),(1060,7505070978810781986970028349177906),(1062,7261716727097430492021553269260367),(1063,846818694760842776950768074774),(1068,1058472919582457970),(1075,986391134678147211),(1077,8265123235304366096417),(1079,123158188507169),(1080,1504255607157899334),(1081,1040449724912812182),(1082,1585380325042389024),(1083,2941249),(1084,8670811987840976789619),(1086,8670956114024571551858),(1087,59379802447931),(1088,1400966),(1092,8043645186437167136801),(1094,846816880043695580120248672326),(1096,12765849523776905732127),(1097,8670987648570161209459),(1099,1441187618846343200),(1100,7084369466306188484638),(1101,8634085138376321482785),(1105,100954456558823269683101783),(1107,43432857034778),(1109,130868618315755808209887250),(1110,1058466873409249419),(1111,70730241085243671794761843),(1115,9150602976892342558834),(1116,927828391167139870),(1118,3481959),(1119,1058448728715944075),(1120,1058466873409683663),(1121,544986137279078459),(1122,1117019716349132998),(1124,12765845015779298992207),(1130,842273747041992818),(1131,481935193209544730),(1132,6936818044912748806259),(1133,1441187618644942880),(1134,1711431637256331309),(1135,123313975794438577060413468),(1136,837712415536955408),(1137,101167352135703),(1139,91282164305955031011942438),(1141,1040440377856114857),(1142,12987052816778052313120),(1143,3579064710502537543712),(1144,1008911880251637793),(1145,4464548958986394001440),(1146,1044962120431624238),(1148,11437526296992653131814),(1149,1441187618040840221),(1150,1441187618846343216),(1151,123158188392481),(1152,1711434386102509621),(1153,1657391190573965353),(1154,1441187618913452079),(1155,129758144053387),(1158,846779546565034098),(1159,7018293144695921463842028973703194),(1160,102816082649222),(1162,1585320401255530513),(1165,3514721),(1169,102814874558598),(1170,71031291804385585078034547),(1172,842273745968218226),(1173,3416379),(1174,103367400792108542871592982),(1175,707150362641645626),(1176,1013412731167154326),(1177,990912328102273183),(1180,1040449725382910154),(1181,842273197286178931),(1182,35738087718944),(1183,3481903),(1184,13892837510),(1187,120407194820742),(1188,1657384041802375185),(1189,6979977264),(1190,8154429267762761384050),(1192,3416445),(1193,9150593972441799458873),(1195,828762948495392906),(1196,986405979695562867),(1197,517964540790104090),(1198,12765664862997775466522),(1200,96768433111086),(1201,102815008776326),(1202,3984965147614729855008),(1203,1062978718233223343),(1204,102816619585650),(1205,869297544567668850),(1206,123160135155913),(1207,869297544567799922),(1208,96768433020974),(1209,35737886392352),(1210,53332421525578),(1211,1499200),(1212,87971601793162),(1213,87971601793169),(1214,1585386922112057376),(1216,123155906789409),(1218,1044962122311065646),(1219,1053928081825734717),(1220,9150602992287317287026),(1222,522480784801194034),(1223,8670987648019868516524),(1224,8633787858466026315806),(1226,8634112177563386011744),(1227,8265123215508995563547),(1228,35738154893344),(1229,8338910223695779127410),(1230,3481969),(1231,123159933321309),(1232,15906513068),(1233,8265006138411358478368),(1234,6288010013253564645046023434280991),(1235,14362787991),(1237,8375772172352155369586),(1238,8634062630277010899082),(1239,13892837514),(1240,9150593986731289845789),(1241,4280058992004488953888),(1242,8486484158686758821927),(1243,109412029908202684592807978),(1244,9150512907648506642489),(1245,1657384043010334737),(1246,1695903),(1247,544971292730982417),(1248,118208171532426),(1250,8633918497494601515146),(1252,7342811701981790002521733363228768),(1254,1116979576859156510),(1255,13892837422),(1258,9150639008432972570679),(1259,35737886384160),(1260,63779392602162),(1261,1666398390298755122),(1264,70730241089747271422132338),(1265,486447589735653418),(1267,1585320401255989280),(1268,1711431637323751453),(1269,129207784136843),(1270,15772434571),(1271,792356587177400500631468638240),(1272,869297543829495962),(1273,8634085152673193787434),(1277,3481963),(1278,1693419988063158328),(1279,58830449360938),(1280,7785504828),(1281,208914390679612),(1282,517973337956999210),(1283,1035946125889749142),(1284,1585320401255915552),(1285,70730646877534465519370282),(1286,69521277926230652866912298),(1289,8634085119683684270110),(1290,9150593986729276547159),(1292,105565264421008),(1294,1441187618644819997),(1296,1585320401322639377),(1297,1585320401054588960),(1299,8633923006042299809964),(1302,8634112159971199967296),(1303,1504261105521393743),(1304,2147737626),(1305,9150593972440189042721),(1308,136355885252797),(1310,108207347222540873015803968),(1312,1837521980254511180),(1313,13208413755560050876454),(1314,869297544030929050),(1316,3579046697202935562289),(1317,977398780709625990),(1318,224306009874511),(1319,53331682918429),(1320,7261682063566002567025611843829807),(1321,1585346240181895200),(1323,1368202),(1324,9150449851754554531870),(1328,113648177664750485858877470),(1329,66528171884636),(1330,27918860446),(1331,517963990832963606),(1332,864777999537807390),(1333,53332488683599),(1334,53332421574688),(1335,43435675926559),(1336,1288079523354763275),(1337,35738154696721),(1339,14020966698481915174944),(1341,1058449279075721350),(1343,129207784415402),(1344,1040449725517127830),(1345,1558298803491651610),(1346,1013413832088191132),(1347,106114751733806),(1348,8486322025807008301102),(1350,113256207974488),(1351,981897974974750798),(1352,3837283091039662768160),(1355,58830382293040),(1356,767579045237236939775961128998),(1357,111229809408600771780157470),(1359,66194370657973198062354454),(1360,1657383492113670191),(1365,8486322015906839584791),(1366,10604478497),(1367,114363102478471),(1368,118211594543239),(1369,927847082864812096),(1370,783705504362233888),(1372,13577290080341602082863),(1373,123155772473377),(1374,8265123215508592926751),(1375,846820507706706249576388157522),(1376,3984857043629607616544),(1377,9150566945341980737623),(1379,968374537144442910),(1380,111834161457776018038775858),(1382,15503999114),(1383,1117015867520909405),(1384,8560329705974331457736),(1385,105563720646689),(1388,8523377664983972364403),(1389,1302574),(1390,4243161012352003268634),(1391,108203325485547936780312655),(1394,8043627195683057156252),(1395,1040428282355720238),(1396,11437373171306787553299),(1397,869297544366366874),(1398,960732746783178471124440047654),(1399,851278747542053002),(1401,9664208945),(1402,87971601760395),(1403,1044962120432017454),(1405,1053947875585507377),(1406,8043645186436696907807),(1407,1504313881341321286),(1408,63229100089386),(1409,8634058125577939419334),(1410,10994750418568285085706),(1411,436899745752375328),(1412,1013430326775996573),(1413,26297235985448724523532298),(1414,9150625516330956423214),(1416,87421510402081),(1417,3948067150369521066031),(1419,128654538801323),(1421,1630361895557537869),(1422,1013430876934242385),(1423,2332729671694044334416522490560518),(1425,1612345298024603689),(1426,3221610538),(1427,13892640814),(1428,355810211233259542),(1430,8301976199303757439023),(1433,53332421509152),(1436,1302673),(1439,297137346941367964621597106216),(1440,9150625516332567298183),(1442,4427732046876047278112),(1443,792339659411804556763693580318),(1447,986376289995956359),(1448,14430126215),(1451,136903090692231),(1453,123157584527393),(1454,208914994782300),(1459,1121523315976626377),(1464,109416420787301503696896074),(1466,1630361895557636173),(1467,916150590515426508145647042576),(1468,1711434386572664924),(1469,113648177664750485791768606),(1473,127008761258150),(1477,100615918420001),(1479,71031476294353117611524250),(1482,1441218405574598697),(1485,909812896971366493),(1487,93468823658557),(1488,202317119627341),(1489,202317119479885),(1494,121510733349021),(1495,1117019716349010086),(1499,12618090908207934595091),(1500,71032730754029767500349595),(1502,1288077325875019807),(1507,93696215524048504151752735),(1509,17531343052985563827470346),(1512,842273747646120104),(1514,130306826453197),(1517,1657383493724545103),(1523,100066162565259),(1530,1695889),(1534,986399382491603098),(1535,224854490382385),(1536,183624952045642),(1538,120409073868934),(1540,940870701837821535947617566792),(1549,1040432681274703918),(1554,106115557187752),(1555,106114953125934),(1559,1711427238203187229),(1560,544995485342662708),(1562,103916399558813),(1567,1824007878944710662),(1568,123709890822301),(1569,102816485294234),(1571,986391685037899933),(1572,11437373169657520111647),(1573,11437499272096421175318),(1575,1058449279075868826),(1578,1695919),(1581,71032730812578762820239498),(1582,71032730812578761746538634),(1589,927827291655610449),(1590,13651113095330338922551),(1595,864795044317855900),(1596,864795044317896860),(1607,8523413684433464967302),(1611,15906611372),(1615,69823804979453883109982342),(1617,129206173646957),(1618,1058470170803388525),(1621,11437499272096421175334),(1624,1058470169796755610),(1626,15503999111),(1629,17833574512392270791196678),(1630,8670987648569691291822),(1634,8486511180284925698087),(1637,129207784546474),(1642,1035907085977919535),(1643,1058469622188712090),(1646,9664471121),(1648,927847081589481519),(1650,164378196393990),(1651,17531121683048928624328710),(1655,1433759),(1665,10671415342),(1666,4464639043075850993704),(1671,986391685037899935),(1675,119857237205085),(1682,846779545021571226),(1688,842274846889312426),(1690,128653464543262),(1694,129758144512139),(1698,13355929156955920621615),(1701,1121523315976298665),(1704,11745239178),(1706,136354474958935),(1707,136354475982937),(1714,1008921775722152029),(1715,927841585306673206),(1718,108202698242195238399959087),(1722,3948040131520535953440),(1723,199018786078762),(1728,1058472370967634059),(1736,1117021365884239977),(1737,8634098664021563957402),(1745,15772434566),(1746,18438258805648117498970122),(1747,1693419988130259000),(1751,990912328102273181),(1752,1058466323049701515),(1753,6899906535768945041562),(1759,1269911),(1760,968374537145409674),(1762,12349530247),(1764,1040432131317530791),(1769,120410617364555),(1774,1040437628540108969),(1780,120410617364619),(1787,8265123242997524987979),(1789,117659958239255),(1791,118761685925911),(1799,11843201538727830872090),(1816,222657614946376),(1831,1013413282802032797),(1839,1040455773099507878),(1847,13208337187768711716937),(1850,3579087224650907090984),(1865,824246703410593937),(1884,136352327213111),(1886,117659959279639),(1890,1040455772226789511),(1893,981863890114289680),(1903,981871590655615111),(1904,3579087224651779645480),(1914,128656685768782),(1916,111829881506892948957519927),(1917,1053962166686457949),(1920,1040455772025462919),(1934,86871888371745),(1940,1116978477548707933),(1941,927827291655610446),(1953,14020579451587936239676),(1965,7121285486749087408273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546947 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c647848f1bd1 0x1140038af500be 0xfc3d782530d32 0x2f448d87070a8a) (w 0x35e08580ed0f0a 0x1d5c795829f00e5 0x54472f41018c36 0x1d1420386bd0512)) (q (w 0x131435b87850dee 0x1eec110827b0202 0xfc3da823d01ae 0x42c3c2891b0a8a) (w 0x1efc32380bd01da 0xed40c887ba817b 0x3b6677813e81af 0x2e84718855d0dc9))) (q (q (w 0x56c2b085510e56 0x2e42bb80ed0f62 0x2f408588451096 0x1ccc07a874b0b1e) (w 0x246c1da40b98046 0x66c27940ed8f0a 0x2ccc42a41018846 0x1eec07684070202)) (q (w 0x2f467787b10ce2 0x1d2c3c2891b027e 0x26c2076c0b901ea 0x246c21186f701ae) (w 0x50414840d78f0a 0x108c06b87dd159e 0x42c05c80ed10d2 0x1e1448d813f017a)))) (q (q (q (w 0x2b3205cc6470f7e 0x2e406bc53913da 0x23740a340b9817a 0x160c3098e311202) (w 0x1d1447684230b5e 0x1f8c3f387f51536 0x1ddc3a587851236 0x30bc3e840ed81ea)) (q (w 0x13403941019e56 0x2d3c3dd80070ff6 0x212c77a81010ba2 0x1b02080c10b1042) (w 0x111c104853d009a 0x142a0a0c7851236 0x9ac0668189167e 0x12747948bdb152e))) (q (q (w 0x246c383850d0ff6 0x137407a874b0f0a 0x5043dd861b080e 0x246c3bb80ed0202) (w 0x1f0c01f878501ea 0x2f605e80b90216 0x2f2057c0af0229 0x2ce438e40bd8c8e)) (q (w 0xfc07687851236 0x42c05e86470f86 0x1143d987bf0172 0x126c00687c0807f) (w 0x16bc27a8c2e8173 0x3b62a685e0817b 0x4bc3d68cdd149d 0x1efc01f813f0266))))) (q (q (q (q (w 0x4063a487b8807f 0x17842148dd313fd 0x355a085c0230eba 0x11d430e40b98172) (w 0x4be11e85f51956 0x8f462580910781 0x1ccc26286b71322 0x31b20a0c0230eba)) (q (w 0x1f8c3f78991139a 0x66e11287b08313 0x1ec20ecc42909a9 0x5d43d8417182e2) (w 0x59e0b387b082eb 0x70a038c1eb00e1 0x7ac0e341c383d6 0x6ee0dd87b0838f))) (q (q (w 0x1ec202fc05f0f61 0x18c3d841db83fa 0x13e02787b080c7 0x18820fec1eb15dd) (w 0x7ac5dc420983d6 0x8964b387b08443 0x327a129c1eb191d 0x6543d8425f83d6)) (q (w 0x9ee62e87b0832b 0x1ec214fcc550f61 0x7ac58b42c19a62 0xbae0f58cbc8587) (w 0x1ec2176c7790f61 0x7ac4e242f19a96 0xbf62f187b085f7 0x1ec213bc2770f61)))) (q (q (q (w 0x7ac0e243179b82 0xcd64ab87b0838b 0x289a19bcc4f0f61 0x7ac040434583d6) (w 0x5e60f581788103 0x1ec21a3c8670f61 0x7ac47343538e4a 0xd860f58ab486af)) (q (w 0x1ec21b2c43f0f61 0x20b43d8436f971e 0x7ae0f5852086e3 0x1ec21bbc9110f61) (w 0x37743d843799aa2 0x6fe0df87b0870f 0x1ec202ac0550f61 0x11c3dd42138426))) (q (q (w 0x355c12487b8871b 0xbac26488c08493 0xea626e8a6a8723 0x11c08b89a70229) (w 0x194c14887ac875b 0x2a32148c4dd09ea 0x45c14883b19aae 0x1f0c3df8647008e)) (q (w 0x6a60d4813f007e 0x4fc02280cd0759 0x2f43d643bb807e 0x3d43bb87b50776) (w 0x4fa05ec7bf0352 0x3be429c413f937a 0x191c12441a98a92 0xfc05e813f008e)))))) (q (q (q (q (q (w 0xb1a01fc6490f7e 0x102c51740bd9976 0xfc00187ae827f 0xeee01f87b68493) (w 0xfc0aa43c1818a 0xf3e30082a8879b 0x3ec162c2c50639 0x56c47c8287013e)) (q (w 0x179c10384c50d6e 0x80c15440fb8546 0x230c530826d0862 0x2544367876b042a) (w 0x179c24f84a5133a 0x1bb43128a6501ea 0x1f9417487ef0aee 0x81e02c87988407))) (q (q (w 0xa8c2f58219112e 0x92407a86cf0776 0x2e8c1e742158782 0x1bb46d3849f05d2) (w 0x1d2c36782a30aee 0x1f0407a87770ed6 0x1ed44e787b904ae 0xeec1248215071a)) (q (w 0xaa64e7824884af 0xb1409d82bf01f5 0x131435b82830f6a 0x95c10a838d02b6) (w 0x1f1c3e083bb0546 0x83434f882881f7 0xeea09dc03f103e 0x1ed410ac58f0bae)))) (q (q (q (w 0xa0e681800684af 0xfc15fc6610f6d 0x95c1e0c13b058b 0x67c1cf8ca4879f) (w 0x2014187897510fe 0x2b7406087e50fda 0x8f41c6886b0866 0xf3e1e683ce8183)) (q (w 0x3b21e9c0911621 0x1954326872d086e 0x19141e740ed8cba 0x3bc32643cf81f6) (w 0x2bb41448ae9013e 0x84c132818087c3 0x1eea0c0c7851236 0x2140ea86cd076a))) (q (q (w 0x1a0448d81811042 0xf3c41387e30f0a 0x11345fa8b46810b 0x61c14e81ad04fe) (w 0x163c174893d112e 0x131433280f50d9e 0x60604283bb007e 0xa740d6827f0899)) (q (w 0x24f40c384c50cca 0xba407a86cf112e 0xed415d87ba87cf 0x1fb43f38bff160e) (w 0xa740d6827f07ce 0xba449e8897030e 0x3d438d86cf0b1e 0x1e1438384c50cca))))) (q (q (q (q (w 0x6b612787ec830f 0xf3c0c081870486 0x19141e080850776 0x209a042cadb01f6) (w 0xf04042418183aa 0x2acc5998834810b 0x75601f886e830f 0x3ec32283cd0109)) (q (w 0x1b34058807c810b 0x3ee14987e480fb 0x1fd43f684a30a55 0x9fe29587ec8487) (w 0xfc042801f0f5d 0xb94171868e8577 0x1adc4cc89731956 0x3ba171c23d098a))) (q (q (w 0x1a4c328868705ca 0x160c2fc8a9902c2 0x24ac35b809f012e 0x1314243873f091a) (w 0x58611e803f14ca 0x5843ad847b13b5 0x22641c68a65090e 0x8f401f87e504f2)) (q (w 0x2b6c15d41618fc6 0xe3404b88aa8577 0x83411e84c5090e 0x1f8c3f283b593ae) (w 0x9e401f87f51132 0x20bc062881e8783 0xaea1e7c03f0576 0x22aa162c3cf058a)))) (q (q (q (w 0x2c4405885650656 0x13142438091012e 0x2562195c23d071a 0x93447e43cf877a) (w 0xba436c86b70cca 0xa8c19587b4849b 0x21400f82bb0782 0xf9e1dd82c5007e)) (q (w 0x153432c84370bc1 0x1954144868d02b2 0x2c40d083d3028e 0x1d742b282c701de) (w 0xa8414e86b70cca 0xcac26280230652 0xeec1f3882f047a 0x163c1e082c5071a))) (q (q (w 0xfc042801f0ab6 0x3345fe401f8576 0x27c0ac82888577 0x3bc0d080ec813f) (w 0x68662d885881db 0x7e042801f01ad 0x20d2162c1a90f79 0x21401f881f0352)) (q (w 0xf9e17e80068783 0x3ea1f6c2930fc5 0x2b3404243f18bae 0xf9a1ffc5bf1a7a) (w 0x224c16489eb0442 0x88604283ff0772 0x1784058842909b5 0x8c3ae823d059a))))))) (q (q (q (q (q (q (w 0x209c10d87e287cf 0x12421ffc03f103e 0x17cc214862f0ace 0x312c2ee85e10536) (w 0x131435b8549047a 0xffa201c0230eba 0x11c110840315b6 0x12d41bd80910086)) (q (w 0xd62204c085003e 0x207c41081ef041a 0x24420489a30806 0x11c02184b506f6) (w 0x7c308855b007e 0x1f21bdc221010a 0x209c01f87e3034a 0x169c0cf83e7139e))) (q (q (w 0x1f62628683077a 0xfb601f81a507d9 0xfb42c7803f07e1 0x67c2cf83e687e3) (w 0x441f944098a92 0x27437580ef0306 0x20dc3f682e90612 0x10242d3839f1802)) (q (w 0xfb411e83f10676 0x1adc042855b007e 0x1e1437b84c50cca 0x6fc141854900fa) (w 0xef40e185a68023 0x198407d407d8016 0xa9412640ef807e 0x3bc19d8c01106e)))) (q (q (q (w 0x17842d38437073e 0xfc1f6823d0812 0x1e1437b84c50a92 0x288a077c0230eba) (w 0x1984418887108f2 0x3d438d803f1346 0x8f42f087850dee 0x29aa07dc0230eba)) (q (w 0x20c4148887108f2 0xa7415080bc8307 0x1314332832b0652 0x60c41b40bd847a) (w 0x10dc07d8117017a 0x1ed411e809f0bc2 0x8140e185a7073e 0x1d74008807d01de))) (q (q (w 0x1e1401186b70dee 0x8842a4803f098a 0x16fc1bd80118f76 0xfc0d283fe817b) (w 0x175415d87cc81df 0x1024413882107fe 0x84c008804701f7 0xee41a482210b4e)) (q (w 0x340c4a34011817a 0x1d742f0823d07fe 0xecc21484d90046 0x26845ea83e3008e) (w 0x1524042801107b6 0x4605e83b90442 0xf9c0fd812901f5 0x169c03e819f0386))))) (q (q (q (q (w 0xd241108549007e 0x1f600880bd0772 0x8f440f8ab91041 0x8c3a5875d0bc2) (w 0xecc21489a301ea 0xf6c4d08bd5008e 0xfc008807d0b5a 0x2f41108549010a)) (q (w 0x209c0ab88248023 0x2f64e780c080fb 0x2f40d489cf10d5 0x1d74042803f042a) (w 0x1eec00887b50046 0x10e00f80850086 0x10a425a8dff0805 0x1d7411e85490bc2))) (q (q (w 0x175c1e040bd8046 0x2142c780bd0f76 0x2f600f80230eba 0x263a02fc05f0789) (w 0x10c0088181017a 0x3040d4886a817b 0x76c72f40c1871a 0x304162805f0b4a)) (q (w 0x21401f80230eba 0xe3402385bf0022 0x10e02180bd0f6a 0xfc13288ff04ad) (w 0x2f60c3883680bf 0x163c01f81810bae 0x8c3ae80c081f7 0x4a6042803f0183)))) (q (q (q (w 0x55e42980591111 0x6a4187819f1995 0x8c3ae87b702ae 0x1ed4094823d071a) (w 0xfc021805f01f6 0x1ed2021c011010a 0x69202fc03f057e 0x306042803f0182)) (q (w 0x207c413812b11c1 0x40e08183eb007e 0xb1a094c17d1069 0xca414e82a101da) (w 0x1d7404f8129076a 0x131401186b70cca 0x40c04fc23d071a 0x163c01f805f0182))) (q (q (w 0x2f202fc0850ab6 0x17c01f81810cc2 0x7cc0a985848183 0xe8425086e50e76) (w 0x138c28982af1296 0x20840f7807d041a 0x27c40f8827104a 0x1c6c35380c1071a)) (q (w 0x10c02f80f5098a 0x2142ad858f007e 0x46008801f0c22 0x9f2021c58f0bad) (w 0x1d7412381f30c66 0x1314011874b0d4e 0x834371829d01ea 0x156c01f881f13ae)))))) (q (q (q (q (q (w 0x1f600f8611010a 0xff41c8876103bd 0x3449c838b0936 0x251c034409f877a) (w 0x1d743f285e100ce 0x152401f802303ba 0x1eec330823d05d6 0x152403e823d013e)) (q (w 0x95c02f89a305d6 0x440e58085007e 0x83410c82068023 0x20840f783ff06b2) (w 0x17e01f881f104e 0x282034c1ff0dcd 0x1bdc2628683005a 0x128406e407d8f0a))) (q (q (w 0xcfc21487bb0bc2 0x1f43f280cd09ae 0x137427888ad00d2 0x126c22c86f70eba) (w 0x1e1401185330f9e 0x20c455985d50e8a 0x8f42ad858f106e 0x1a4330804300d3)) (q (w 0x442ad861100be 0x10e01f8085003e 0x4402180c101f5 0x91a008c03f02aa) (w 0x191400840438b5a 0x35c0424011803e 0x16447f40118022 0x126c2bb8140803f)))) (q (q (q (w 0x2964121827f0f76 0xc3fa87ef0fc6 0x17e0088279007e 0x207c41385270e6d) (w 0x3d43a5803f1056 0xc843df40698022 0x16bc49e887f0f82 0x1d2c36785d7031e)) (q (w 0xfc03487b701ea 0x2163848e7480d3 0x16bc03e83270845 0x20dc41887e51076) (w 0x3d43a5871b1072 0xe8c22a88de80fb 0x2dc443f836b0bc2 0x6f41208843132a))) (q (q (w 0x131c3a08279056a 0x8c3ae823d097a 0x15e40b7409f8022 0x2a6c583874504d6) (w 0x27c3f787ed0fce 0x3d43a5871b08ee 0x3bc03e805f0c22 0xa9a04fc03f0022)) (q (w 0xa4c3f687e71172 0x1f42eb809f0f76 0x4401f806901de 0x1b143d7405f80be) (w 0xfc43787b500be 0x1a612d886880bf 0xfc05880cd03f1 0xe7c26e81d880fb))))) (q (q (q (q (w 0x1c2c211809f8bc2 0x20dc418883b145a 0x8c3ae80f50e36 0x1aa050c4c70e82) (w 0x9e429f8069025e 0x131435b80f50ed6 0x1a600880230eba 0x16bc58385fd0109)) (q (w 0x1d2c2a585dd062a 0x1d7411e84c70e82 0x3d4367818f0046 0x2f6c10883f880d7) (w 0x14dc422839b053a 0x3d43a5806b05c6 0x28403486110bae 0x8f402f807d139e))) (q (q (w 0x1a63da8011007e 0x26545b8809f10fd 0x273c05080690482 0x8c3ae803f00fa) (w 0x17c00884c70e82 0x17a034c7b5047a 0x164765406b939e 0x3d43a58527160e)) (q (w 0x1ac05e85d700be 0x27243da803f00d2 0x1a403580bd0bae 0x131c3a0803f0f6a) (w 0x17e01f81550022 0x4e2034c2f31b49 0x1a0c035c7af00ea 0x21602f803f098a)))) (q (q (q (w 0x1643db8af31279 0x2163da803f010a 0x20c441a81971075 0x102c2c5409f9072) (w 0x21343d280590ede 0x1e1437b803f0006 0x1d74023838d0e66 0x30611e80110046)) (q (w 0xfc32280030311 0xf4a06ec9cf0022 0x62403ecc4b00fa 0x131435b80030a7e) (w 0x1ed4011875d0f6e 0x191401f8011010a 0x191406040ed80be 0x17c06e823d1092))) (q (q (w 0x11c3da80230eba 0x17e008808501da 0x170c6a240858276 0x20ec5168a511002) (w 0xfc40f82791072 0x8c39984c50d4e 0x17c00884c70e82 0x304330805e8183)) (q (w 0x69c18740dd810a 0xf841c640ed847a 0x37412682e902b6 0x21411e80ed10ca) (w 0x1adc332805f0182 0x17e00884c50d4e 0x126c3df826514a5 0x86c3df400d801a)))))))) (q (q (q (q (q (q (q (w 0x1c6c00687af007e 0x3602f83bb01ea 0x343dd8bbd0f5d 0x1fd2006c4c50d06) (w 0x3a2000c00102c2 0x257401780970b26 0x1e1438882cd048a 0x8c3ae838d1df2)) (q (w 0x2c41e98466805f 0x8f413c87bd005e 0xfc035800c805f 0x3656d84c50d06) (w 0xfc000406b83aa 0x1914006805f0ab6 0xfc00f400180d6 0x14fc03e802e803f))) (q (q (w 0x1adc02f855b007e 0x3400083bb098a 0x7c32287b50022 0x91a000c00d0002) (w 0x27ba006c5af05ea 0x44368401f841a 0xeec017c7b5041a 0x302423940018002)) (q (w 0x103415087771dc2 0x275c37180f5081e 0x16bc062820d0c86 0x102c2c883e480bf) (w 0x225a035c20b1292 0x3d436787b70a7e 0x1f601f80110f6a 0x1f0a042c03f02aa)))) (q (q (q (w 0x404bc611072a 0xeec3da80850022 0x25c03e4085879a 0x4400087b50776) (w 0x1b9c2c0873e8003 0x11746828b750e32 0x8445008bff028e 0xba41368a030ab6)) (q (w 0x1fc41018463172a 0xc52c87f50fca 0x25443a087b504f2 0x1dac367803f14ca) (w 0x44000838d01ea 0xbc56d80850c8a 0x1a0c17740018776 0x43d94003898a))) (q (q (w 0xbe0fb87be8023 0xaa40088b570615 0x215c29387a080fb 0x25e5ab80fc810b) (w 0x922060c26511e1 0x83459240c5937a 0x1ed4330807c81bb 0xfc325407d8776)) (q (w 0x3612e800c81d3 0x1312076c33912b5 0x19140aa40ef8626 0x1f601f80c500fa) (w 0x4403e82cb0f5d 0x2592062c3bb007e 0x1f43dc400f801e 0x4405280ee81f7))))) (q (q (q (q (w 0x461dd820d018a 0x97441182e50d71 0x1d14479894b0316 0x3ec20389d70dc6) (w 0x1afc15640a58002 0x252c1ac8a410af6 0x9743d484070e8a 0x83407a89d70dc6)) (q (w 0x31656d80c481df 0x312081c6190f71 0x407740118022 0x83400880a481df) (w 0x3ba052c0c50776 0xeec05280fb0c22 0x1efc06280110f76 0x29656d82488023))) (q (q (w 0x2b7c0878ef50975 0x31626588bd0aee 0x3be3b187590f71 0x4600886450149) (w 0x2d3c26c803b00e1 0x33609884fd019a 0xeec00886610f69 0x20ac10c86228023)) (q (w 0x3ee03e88210f32 0x20aa094c21f0f35 0x1f4410879900d6 0x4be59c82488257) (w 0x1e3c3dc85770309 0x132c37a88a30f82 0x4bc008807d071a 0x148c18c40a5814a)))) (q (q (q (w 0x4ee26285e70536 0x1f401f81291061 0x15d465185ca8253 0x8143b183510ae2) (w 0x1c1c265899d008e 0x506008838d0f0a 0x5440a085230255 0xe404881eb03e2)) (q (w 0x1c06481150076 0x24fc37a81290a3a 0x45c30484cb133a 0x9240528adb03ce) (w 0x4bc00880010f66 0x3340c940c9807e 0x3ec174813a819b 0x3241dd851d019a))) (q (q (w 0x4bc0748adb03ce 0x1f401f8249014a 0x600080110f66 0x4400086450799) (w 0x4628e87b68003 0xfe42187430fa1 0xd9203ec2bd0001 0x21f2052c0010aae)) (q (w 0x59c003832f0786 0x53c543896112e2 0x429d833d12de 0x192a064c0a50f6e) (w 0x1e72064c0c90646 0x1c0ae82e114e6 0x1eea066c001066e 0x19d43a683331c1e)))))) (q (q (q (q (q (w 0x25c40698c050402 0x20443f380cd0162 0x191c3db8d810a76 0x4052829f0192) (w 0x1cc2e387be81d3 0x1c197815d0ab2 0x3ee0008d81053e 0x2c8c2e681d701c5)) (q (w 0x1c6c3a580130666 0x127425086d90e66 0x23bc37c86f30de2 0x41ad840710e2) (w 0x2f5417089aa8027 0x78c2d685bf1582 0x8041b2853b044a 0x2aac1be40e38002))) (q (q (w 0x38c1cf80130fde 0x8041b28549080e 0x1d343dd87bf0002 0x25c406987ad000e) (w 0x14ec07480fb0162 0x191c3db83651b02 0x4e00080a50192 0x3604009837911e1)) (q (w 0x4e00080c90c8e 0xd4c0f0816b000d 0xd942ab86d711aa 0x14ec06480131b02) (w 0xe7c6d740138002 0x16bc531859909ba 0x8cc085854b10d2 0x132c4fd80d305f2)))) (q (q (q (w 0x16bc09240c98002 0x3a6580886881c7 0x3243d6819f01c6 0x3260cf87c30f7e) (w 0x21b46c889d513f9 0x38e07a876b1036 0x1eba064c0c90c95 0x90450240fb823a)) (q (w 0x311c3d6410b90ba 0x17d439489e905c2 0x1ddc00087c70b5e 0x16ec000412581ea) (w 0x1f0c09287be8253 0x191c064c0130192 0x21142ea87d6824b 0x24ec000412b9602))) (q (q (w 0x45938376825f 0x288431b89ba8277 0x1c6c57d87a70cc6 0x50641d80f50e96) (w 0x662085c10b10bd 0x20a3c7c31602 0xbfc00041578496 0x59e182800082c3)) (q (w 0x20bec1b90001 0x14ec00041818382 0x36e06d80008307 0x2069c0d30001) (w 0x35400040d981b2 0x616169800081ab 0x2067c0cf0001 0xc0c00040cb8196))))) (q (q (q (q (w 0x62616b8000830f 0x20c5c2db0001 0xb64000418f85ba 0x69616f8000832f) (w 0x6aa0d3c07d035d 0x25a400041a980fa 0x6be0d880008357 0x20d8c1bb0001)) (q (w 0xb3c00041b98602 0x6de0db80008377 0x20dec3070001 0x1f449741bf85a2) (w 0x70e4b180008383 0x20eac2090001 0x32c400041d7844a 0x76e612800083b3))) (q (q (w 0x20eec6070001 0x1f467341df8d52 0x7be687800083c7 0x20fbcd250001) (w 0x9ec00041f9948a 0x7fe5e8800083f7 0x2101cdb30001 0x1f45e542059b62)) (q (w 0x82637e8000840f 0x2105c6ff0001 0x1dfc00042119b02 0x86e1608000842b) (w 0x31a10fc2d50001 0x301400040c780fa 0x89649180008443 0x211ecc350001)))) (q (q (q (w 0x22dc00042419eb6 0x9163be80008487 0x2124ce4f0001 0xaac000424b85da) (w 0x95e17d8000849b 0x212dcdaf0001 0x2364000426d91aa 0x9ee19b800084f3)) (q (w 0x213ec8bf0001 0x202c000427f865e 0xa7649980008523 0x2150c9f10001) (w 0xd1400042a595d6 0xaa64868000854f 0x2155c33d0001 0xa2c00042ad924a))) (q (q (w 0xabe28480008517 0x215ac3470001 0x9400042bb896e 0xaf64948000804b) (w 0x215fc60d0001 0x25ac00042c195ca 0xb1e4b78000858b 0x2165c3650001)) (q (w 0xdbc00042cd85f2 0xb463158000859f 0x2169c99b0001 0x1ff400040e181c2) (w 0xb5e1b8800085ab 0x216ccc430001 0x99c00042db86ee 0xb7603e8b0484cf))))))) (q (q (q (q (q (q (w 0x216fcb090001 0x269400042e39262 0xba6221800085cb 0x20b5c16b0001) (w 0x167400042eb86c6 0xbbe53d800085db 0x742179c8790001 0xf400041d180fa)) (q (w 0xf603e80b28003 0x2bfa034c07d00d1 0x1f640b7825b06aa 0x101c26e8a4f04d6) (w 0x219427087450846 0x1c6c42f87f1108e 0x4c26586f501ea 0x1f609d80c90c22))) (q (q (w 0x108c1cf84dd04b5 0x4ac2d78a0b0b32 0x132c4fd80f50e36 0x67c009807d0216) (w 0x4c0cf81470276 0x29cc3cb407d824a 0x3af422640b3901e 0x4ae23f812e8193)) (q (w 0x34c09580290fd9 0xa603e8213025e 0x664069854b05a9 0x49401487c30566) (w 0x3d4265877713f6 0x2c9c12240298026 0x2624003407d830e 0x17b429e4125888e)))) (q (q (q (w 0x1b2c22381250c1e 0x2f9c3b341258cd6 0x1d1401f412b93c2 0x1c35a849b0f7e) (w 0x4c09580d301b6 0x1eba014c29f0052 0xfe3dd87b30526 0x4ae3f88b450fc9)) (q (w 0x342083cebd020d 0xfa068c4c50d06 0x1f478e40298052 0x28cc302819880fb) (w 0xa43d9838d00fa 0x355455f407d8f7e 0x51e0d889ad0852 0xe340a380d30f59))) (q (q (w 0x4c3df80fb00ca 0x1f5a032c02900fa 0x4a407d87dd00ba 0x1ecc032886f0f7e) (w 0x191c43740658052 0xa6014806500fb 0x42421e4065805e 0x51e262868302ba)) (q (w 0x59615b81650575 0x5ae0d7816b05b5 0x74a109c02900ca 0xa4415a800702ba) (w 0x194109809702ca 0x17543ce41d38052 0x86419a804f0f5a 0x2844cc83330536))))) (q (q (q (q (w 0xa44022818b05c2 0x5940128233012e 0x51a050c0f50d9e 0x36c00383350536) (w 0x4c02280a10162 0x1940e980250426 0x2c445340258052 0x132c3bb89fb05aa)) (q (w 0x210c42f899501ea 0x25c00980250fda 0x1a009c02900ca 0x4c0d582b5057e) (w 0xa4022886f0052 0x9607080068027 0x2832014cb011031 0x57438e40658b5e))) (q (q (w 0x205204bc0f50e36 0xb6a050cd671666 0x25e14f8013012e 0x1f0475e85c50f71) (w 0xe3430b838d008e 0x60c3c28707012e 0x72204bc29f0026 0xa7c00982a11a2e)) (q (w 0x44c05e4147812e 0xa7c00980a1028e 0x25c0c582e10f8e 0x51e15089808227) (w 0x51c0cc870f0675 0x1f1c089838d0946 0x25e3df829f012e 0x25c0588a310f5d)))) (q (q (q (w 0x74e04e810c8227 0x1a0c0e9805d0fdd 0x2c43e3838d098a 0x17604b81130f66) (w 0x210204bc9eb03f5 0x155c2198097109a 0x17602e87be8227 0x74e226809d0165)) (q (w 0x1bdc07a871b02e5 0x1a5c0d441738f0a 0x13b438481cd0cae 0xb458085af152e) (w 0x215442b826b0846 0x1c6c26286831082 0x1e1437b80f50e96 0x84e77a8a0a8353))) (q (q (w 0x15ec3744293880e 0x9842fd82070543 0x3d0c2a0854b039e 0x10344228ef5108e) (w 0x1ddc2ab82cb02e6 0x2ccc26588bd01ea 0xae4103c0bf09c6 0xe14149813908ee)) (q (w 0x1c6c14281a91666 0x131407a80a10d06 0x4e62ab824f0596 0x108c0b783891cdd) (w 0x1c6c420885504d6 0x98607a84cb117a 0x101c058804f0199 0x98459982b900e6)))))) (q (q (q (q (q (w 0x152407a871b050a 0x2f430884770596 0x174009829f0c8e 0xa7c00980a10826) (w 0x16bc384816e819b 0x215c3a2842304d6 0x1c6c308884110aa 0x5be07a874b08ee)) (q (w 0x101c2068ef51811 0x279c59984e3070a 0x1ddc38d861102de 0x334050841301ea) (w 0x4c14f813900fe 0x1efc02e807d00ba 0x1f64f681fa80bb 0x3002017c02f00b9))) (q (q (w 0x3bec211407f874e 0x99404240cd908e 0x9940a04085906a 0x4e602285570596) (w 0x1e6c03485fb0541 0x2d741d583a5081e 0x2ccc48a8b010156 0x1ddc38d84e30e16)) (q (w 0x132c4fd88bd01ea 0x2c40c741418a96 0x3dc0b7c19f05c2 0x138c58080ab0466) (w 0x9940a0851b0866 0x214011875d07d6 0x155c16580f50e96 0x25ca07bc139008a)))) (q (q (q (w 0xbd42fd8a49048e 0x16bc0558b5d14ee 0x3dc41c84e31666 0x1d2c3bb80850272) (w 0x11426280f50db2 0x2162ab82cb0c22 0x214055c0450181 0xbe009805d005e)) (q (w 0xe0c3318b2300d1 0x42c26588bd0432 0x26540018045106e 0x9943d1885d10be) (w 0xb2c055802f0fda 0x2142001c05d0aae 0x1bdc43288470322 0x1c24103402f8f0a))) (q (q (w 0x11dc77a82130572 0x152c2a180f50e96 0x3340d484cb13f6 0x872034c0f50e36) (w 0x6a4034884502e6 0x5bc1164069849e 0x2a3c10982331e86 0x1d7403f883f1092)) (q (w 0x6a43bb86f70e22 0x1e140118069005e 0xc009824f01ea 0x742017c5570596) (w 0x1a61d3854b06be 0x1ebc1ad83a714dd 0x1f0c0cc886b0676 0x29c4034407f871a))))) (q (q (q (q (w 0x132c34086f713f6 0x37dc4218785010e 0x1fb442e885310be 0xb2c001807f005e) (w 0x17402280130aae 0xa0a001c05d055e 0x2b6c001401381aa 0x135a017c0e70007)) (q (w 0xb7a02ec4f9088a 0x78416782cb0ab2 0x1c00b8961184e 0x9fc13d82d90422) (w 0x2a2200bc0030306 0x13f45428c790292 0xb64324803b09b2 0x3af42434069834a))) (q (q (w 0x114203fc7b3082e 0x1c1c55f408583a6 0xc7a043c7850936 0x2c043f840ab9d72) (w 0x2c0442b40c18fde 0x192400140cd90aa 0x1f9c4db87ea81ab 0x1eca073c7ef0fe2)) (q (w 0x14b207bc417063e 0x4e60dd810b9472 0x1f9c3f58d3513c5 0x8e400141418fe2) (w 0xa440d416f8f5e 0x63e1638c268053 0x16a20c8c7051479 0x113c44c87e50aee)))) (q (q (q (w 0x1f220d4c7ef0fea 0x1fd444c87e5143a 0x42c0c44107820e 0x25c40c785108217) (w 0x5bc052801701a6 0xa8c0c840178306 0x11c2658487117a 0x192411582330f66)) (q (w 0x9fc14f807d0a92 0x1ecc1c680030f8e 0x89203ec01702de 0xc3248511164e) (w 0x2b4a0c7c07d02de 0x6f40a781918446 0x9641c641bb82ce 0x6a40fdc7b303a3))) (q (q (w 0x80404b8549071a 0x1f40c7864912e2 0x5bc0018183002e 0x1ca41728a2c802f) (w 0xe3406080e905aa 0x25e5e387a480fb 0x5bc06a826515a5 0x67c03e80e2831f)) (q (w 0x1adc0b787b3025e 0x27ec07a8777098a 0x1f606a80170996 0x38c109870d0199) (w 0x27ec0b7838d01ce 0x35400b818f0996 0x1c3442240e780fa 0xa8c0628b7b10aa))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc1c680e3013e 0x132c4fd80f50ed6 0x27c1198096818b 0x39c0cf87c7034a) (w 0x1ecc1c680d500fa 0x27ec26286b702de 0x63c011875d0996 0x1c1404a407d802e)) (q (w 0x25e0698510812b 0x25c48780c5014d 0x1c4403e80b101aa 0x5bc1c680030f0a) (w 0xf1a03ec017031e 0x3160d8813907ba 0xf1c1eb80870a8d 0x10a4062818b00d2))) (q (q (w 0x17427e82df04b6 0x15541c681170006 0x5c0c780d50a22 0xb6a034c16f00fa) (w 0x8cc055408782ba 0x131435b87af100e 0xe3402380d500d2 0x5c2aa816f0f66)) (q (w 0x5dc3d7401780fa 0xe343d980170162 0x10bc3f3401782de 0x1c3443240698fde) (w 0x1f60668213125a 0x5e0018645002d 0x1edc3e389bf0f1d 0xc32480590f66)))) (q (q (q (w 0xeb400b4059802e 0x191400b801300b2 0x191400140138006 0x20d446b87ce802f) (w 0xaba02cc83b1062 0x27b2052c013014a 0x3f2055c0070aae 0x38418540c581c2)) (q (w 0x22bc12140d58026 0x155400981b105b6 0x38e05280d5005e 0x39e4ac803b115d) (w 0x35401780e304da 0xb6a017c013014a 0x4e2046c02f011a 0x2340d582a90bde))) (q (q (w 0x23605285550026 0x29c2028083163d 0x41404d8773075e 0x1c1c1c6807d0866) (w 0x33410987850e22 0x20e5bb879e80fb 0x1f0a071c40b0ee5 0x155400982d300ca)) (q (w 0x12c403e4065814a 0x1e1434080cd071a 0xb4c032821280fb 0x3542aa819f011a) (w 0x1960178013014a 0x236111819d03fd 0x13c4b08171000d 0x21240718083011a))))) (q (q (q (q (w 0x1d7403b81a50466 0xbc032826d0046 0x29406a80030a4a 0xbe00186450026) (w 0xa62032c0951079 0x5c404b85030122 0x614058804505b6 0x4c0cf80c1005e)) (q (w 0x3a44364083814a 0x6c418b8012812b 0xb6a066c02f030a 0x28c2071c01301c2) (w 0x20c06680e300fa 0x67c05880030182 0x1a03ec0a5005e 0x1554009807d0486))) (q (q (w 0x25c203ec1b1014a 0xc5c03286630402 0x1f4022818905c2 0x29400984cb117a) (w 0x9404b802f01b6 0x4c017804501b6 0x1961708188804b 0x140a034cac700d1)) (q (w 0xcc414d806911c6 0x2c403284c50db2 0x35404f807d005e 0x29426589fb004a) (w 0x2b4a032c013008a 0x114003806982ba 0x1eb401780cf0026 0x27c03287af0236)))) (q (q (q (w 0x27ec022802501aa 0x9605280130996 0xba032c9cd01f1 0x94119806508fe) (w 0x20e0098045014a 0x25c08989db014d 0x1940418047071a 0x1d740128233053e)) (q (w 0xc2658023117a 0xbc0588013008a 0x17bc0854003814a 0x155400980030356) (w 0x1e6a001c07d014a 0x5c00140138c46 0xb3478e400395b6 0x2741ef40178f7e))) (q (q (w 0x223450a88130866 0x963c287070f76 0xb6a017cd771075 0x1962a28003196a) (w 0xedc41a407d84fe 0x1e82041c83b1062 0x27e57d879d076e 0xe7c0788b9b0845)) (q (w 0x132c4ff891b13f6 0x1f0c2a480fb0f0a 0x192435587ad0f7e 0x29613f82c5054a) (w 0x27ec017815d0159 0xb6c65a85490996 0x65c170827f033e 0x4ec03e80a50006)))))) (q (q (q (q (q (w 0xb5404f40a7833e 0x179c10c80870f4e 0x67c01787c70546 0x3d43bb87b305c2) (w 0x152413f84cb13f6 0x65c28881670d56 0x4ec03e80a5014e 0x19203ec1a5033e)) (q (w 0x2d4409b40658306 0x1efc03985590f8e 0x19245938cb5010e 0x6c40018065000e) (w 0x5743ed409f80fa 0x6c404f8649000e 0x1514236807e813f 0x1f4119809f0306))) (q (q (w 0x3dc0a0407f8006 0xb6c17e87bb115e 0x1fc26286b70a8a 0x67c0c181b1013e) (w 0x1fe001807d0466 0x1142052c0150ad5 0x121a053c7bb07de 0x20c0a0826f013a)) (q (w 0x2943dd80a70f66 0x32d40438559135a 0x27c03f8007164e 0xc0cf81830362) (w 0x53a03fc07d0466 0x74c3d740878556 0x29603f812e813f 0x1eea053c19115cd)))) (q (q (q (w 0x20a042c56d010a 0x26435b88f903c6 0x113426280b30126 0xba411980850f5e) (w 0x72c3e382e100fa 0x13c013815103f2 0x5d400380630076 0x62c0f0800312c2)) (q (w 0x20c2013c0a500fe 0x17ac009c83b0026 0xa7c10082230f66 0x9c0a7838715ce) (w 0x1f1c03e815705d2 0x9e001807f014a 0x53a041c38703b5 0x20c28881bd014e))) (q (q (w 0x2940ab818b004e 0x9e001807d00fe 0x20ec41a870d1061 0x13ac4d9407d8fca) (w 0x29643f589cd0f92 0x1b440e407f8fca 0x13ac4ad40838fea 0x2052052c7eb010b)) (q (w 0x1eb4052806d010a 0x2160ae845080db 0x14440c28649002d 0x28c4042401781a6) (w 0x2963a682da810b 0x60c0cf8a310281 0x4ec01380b1014a 0x1e0408340a580ca))))) (q (q (q (q (w 0x32d42a480f107aa 0xc0cf80d305b6 0x1a0405887bb0106 0x131436c87851236) (w 0x4ec05284cb13f6 0x502041c183004e 0x2c4052808300a2 0x4ec0c18027033e)) (q (w 0x2c9c1228aac80a3 0x20c0e881408107 0x5c3d981bf033e 0x5e0c18051004e) (w 0x9a028c161029d 0x6342c640838442 0x5d443988f5014b 0x20c00c80d1002a))) (q (q (w 0x9c058800312e2 0x88c0374083802e 0xaac02840a795ce 0x14423f807e80a3) (w 0x89414f8003014e 0x20c1708027002e 0x20c00b82250582 0x61c04f407f804e)) (q (w 0x27344c6409f85c2 0x6241198a310fd6 0x3b7c03d87bb013e 0xc041807f02ba) (w 0x1ee00b80270162 0x9c00180db1599 0x16203fc07b0a8a 0xb8411e81db0cc6)))) (q (q (q (w 0x1a04146802680b3 0x8943e440838f0a 0x243c3dd88d705fa 0x20c3f887eb0fce) (w 0x1fc14f87850e22 0x2c4001807b0a8a 0x19243ed407b804e 0x86c02883430336)) (q (w 0x45c00183870556 0x28640dd827880a3 0x144067897106f2 0x5c01380510a22) (w 0xb1c043405180f6 0x9a03dc003070e 0x62203fc01712e2 0x6740a7815700b2))) (q (q (w 0x5c03f82010446 0x9c0588221053e 0x1bc001805105d2 0x2c40428027053e) (w 0x14400b807b004e 0x2ab4034822480b3 0x14403d802700b2 0x1aec60d4017802e)) (q (w 0x9e2328b0d175e 0x325c2a381170cc5 0xec0eb864b1342 0x6346e28007003a) (w 0x7840a7821b036a 0x8044bb818b05c2 0x1144b0808d1432 0x15140c182d7053e))))))) (q (q (q (q (q (q (w 0xc00b8465004e 0x15c42ba8a90803b 0x6414d88f100e6 0x36fc037829700aa) (w 0x804046829f003a 0x15140c1896105ae 0x9c2328977008a 0x5c1578003002e)) (q (w 0x20446ba8816802f 0x194097401d9036 0x1460548ad8804f 0x1fc43f587230f25) (w 0x265a02aca690fda 0x3d0c08486c302e6 0x1ddc3c2868105c2 0x1660d6899f01ea))) (q (q (w 0x1eea034c225004d 0x884034805100da 0x14601380b10006 0x884322847f0359) (w 0x14600b802700a2 0x8c450c81e104f1 0x57400c81690c8e 0xaca034c17512c2)) (q (w 0x9c32382250c8a 0x5c032806900a2 0x191c0e940278006 0x65c170812b05c2) (w 0x1eec32386110ab2 0x1e140f680a080a3 0x15602a89f300cb 0x1eec02a80511359)))) (q (q (q (w 0xb6c1b9815d06ea 0x6c40a782f102d2 0x191c322819f035e 0xc01382e9002e) (w 0x12d44a683e880a3 0x6542a9862f1496 0x16f417881690b12 0xec0c581bd047a)) (q (w 0x191402780210062 0xc0d2800700c6 0xd3c2ac8b6680ab 0x12d400182550922) (w 0xda42f8834e80d3 0x25341f480690ad2 0x3af420f40698006 0x7456885751426))) (q (q (w 0x136428784dd0692 0x1a402c82331b26 0x31e40f2896102a2 0xc40108055061a) (w 0x1c031804f0076 0xba400b86470c8a 0x1440c582e1034a 0x1e2200ec0270006)) (q (w 0x5d400c896102d2 0x5c028818b003a 0x6416d401d8006 0x5c0d7814f02d2) (w 0x6f4122404f8006 0x166345801c80a3 0x18e33f899d0b9d 0x15d403181091425))))) (q (q (q (q (w 0x640ae88f500e6 0xa7c02c89710402 0x191400e80b1009e 0xc01382e9002e) (w 0x165c2a482f0803b 0x154028819f029e 0x27ec0ae82250006 0x23c43e185af0996)) (q (w 0x191c322801d155a 0xc01382e9002e 0x7416d82d8803b 0x198c4fd802e809f) (w 0x92c17082e90996 0x6cc0e987ba805f 0x6453488f50c52 0xb84027802f02ba))) (q (q (w 0x191c16c824b033e 0x7742a480030296 0xbe0138017003a 0x1eec4f980650281) (w 0x9dc314877a809f 0x34c0c4819f009e 0x2c9c0ab864502ce 0x74174802f0d16)) (q (w 0x13e0138003002e 0xdb41c9838f0739 0x1241f4834f0b0e 0x1344267815d0042) (w 0x2c9c02780df088a 0xbc345800502ea 0x5342de820b0c8a 0x9c1748017003a)))) (q (q (q (w 0x1914323886f0006 0x80c63c4005802e 0x76022827f04f6 0x742a282d11309) (w 0x5ac136816512c2 0x14001801708ca 0x641688af6803b 0x5c00e8037000e)) (q (w 0xe001800508ca 0xa002c2ad000d 0x2d4541400395b6 0x2abc1cf80570222) (w 0x267c08e853307fa 0xb843d687af0a32 0x3d43a587850e22 0xa940038197150a))) (q (q (w 0x155c0c0817d02f6 0xb0a00bc2510006 0x94400b81970372 0x57c66240178006) (w 0x31ac5274019936a 0xc7440b401d8392 0x763d6801d10ba 0x1ecc08e831d10b9)) (q (w 0x2a143d687af003a 0x5f400b819f0006 0x5e1288197054a 0x219439482e1032d) (w 0x5c0148095063a 0x191c0cf800304a2 0x2741bf4017825e 0x1eec41e880f0946)))))) (q (q (q (q (q (w 0x8601e8108803b 0x9e00186730f6d 0x1f02010c0210899 0x1edc3d9800302c6) (w 0x67c0d24017802e 0x191444d40298466 0x1e143408020805f 0xb640cf81448043)) (q (w 0x172a00bc003002e 0x5c3d940378aea 0xac67281a6802f 0x1ebc23f80168093) (w 0x1461a08324809f 0x1560018cb504bd 0x7cc0fa81cd0091 0x5cc01680c68093))) (q (q (w 0x1e1437b86810baa 0x113404c809300ee 0x1eec3c286810212 0x1ee43c28681177a) (w 0xa04024402d8f5e 0x2a042a484290bc2 0x26408487bb00aa 0x1d740488093013a)) (q (w 0x8c22686810d4e 0x163c0018785098a 0x151402a84128093 0x1ebc027802d0092) (w 0x5b415d402d8f66 0x1d2c0064049856e 0x3607a89d70dc6 0x9d44bb404f908e)))) (q (q (q (w 0xb63d78003005a 0x256202ac2750005 0x20dc6008059873e 0x1914031c0b1008e) (w 0x2741cb87850dee 0x1302032c02d071a 0x15342ed845b149a 0xd7432c865b0e56)) (q (w 0x2ec05f875d07be 0xe5c011843314ce 0x2744188065106a 0x1962c7802d071a) (w 0x8fc21b8ac9176d 0xac0a88159018e 0x2740868b2503e6 0x1a9c3c287070d02))) (q (q (w 0xe34011875d098a 0x194106811b097a 0xc01686470ab6 0x15d416e85ca8057) (w 0xd4432c85710d36 0x2fc1ef815102b2 0x10cc2588b2503e6 0x1a0404e886b021a)) (q (w 0x1d2c26286a70f0a 0xac322838d01ea 0x1ecc3238065041a 0x163c001855b005a) (w 0x20c4031810c8057 0x18e3c286f70d02 0x5445c1859f12b1 0x8cc1338289175a))))) (q (q (q (q (w 0x34c1668129030e 0x1963d98047022e 0x1eb43e380e50219 0x1ddc3db806500d3) (w 0x131407a86810d6e 0xe343d9809d0f0a 0x20da032c02b005a 0x2af200ec047003a)) (q (w 0x902036c38d1122 0x121c5bb82010536 0xa940cf8233164a 0x27408680b1028e) (w 0x8c3ae87850d02 0x2c2a037c121071a 0x12c405f849f0926 0x213c03dc5f50ebe))) (q (q (w 0x1bc431884310a6 0x274012801d00da 0x1c4438386810f66 0x11c1c680230f0a) (w 0xf7c2008b0a803b 0x10cc25880bf0982 0xdfc41a810d093e 0x1a0404e8831107a)) (q (w 0x7432480230f0a 0x1ecc0238065003b 0xac001802d071a 0x1b617285e680cb) (w 0xc8c3d98953041a 0xe3426286b70246 0x53c780825280df 0xd4412881a50b3e)))) (q (q (q (w 0x99c1ef82f302ce 0xb7c27e842904b6 0x45c3d680d300de 0xc1c687b3013a) (w 0xb4032811b0056 0xcec03d886a80ff 0xc8c02380f3004a 0x8c10787850d02)) (q (w 0x1ee1c687b3013a 0x216c10682a300d9 0x131435b838d0006 0xf9426e8b1c80db) (w 0xe041ae8b1f045e 0x1b421984b107be 0x1a0408b810d0162 0x126c3c287110dee))) (q (q (w 0xe3404e8023041e 0x54c61886388107 0x124c30e849f046e 0x210442584871892) (w 0x20c4dc8ce1021e 0x1adc3b5820f00f6 0x1fc26280f50046 0x27401580650646)) (q (w 0x156c016838d0f66 0x1914031402b8006 0x1ecc04e8647005a 0x712032c02d071a) (w 0x34c09488af036e 0x11c03287b700d2 0x1e1434087b3013a 0xe3401580f50eee)))))))) (q (q (q (q (q (q (w 0xe32032c003005a 0xb4015864700fa 0x11c032801d00ca 0xc016838d0f66) (w 0x2c940cf812e803b 0x83432282b301a6 0xc016801d0646 0x1eb4069806e80cb)) (q (w 0x10409740698236 0x1a427e825b115e 0xc03287ad01a6 0x7408d802b008e) (w 0x1c344354041805a 0xe3401786450676 0x18e2017c02d0646 0x33844208ef50926))) (q (q (w 0x17d462481530106 0xbc03d83c90546 0x1adc00e83230082 0x1ecc001802b098a) (w 0x762ad802d071a 0xb400e81fb002d 0x11f41d484d8803b 0x2acc600860b073e)) (q (w 0x18c159883701a6 0xe343c286f71062 0xbe5c5802c8057 0x65c1a888eb0479) (w 0x276c1cf823307e6 0x13f441e842904b6 0xbc32280d305be 0x8c37b875d0056)))) (q (q (q (w 0xc01688310f0a 0x192a015c01d008a 0x2c940cf82910092 0xbe02282b3041a) (w 0xff42a384610895 0xe7c023811707ca 0x2c9401489d88083 0x1bdc0208ce1021e)) (q (w 0x13f4214825b0f0a 0xbc288864505be 0x114016802b012e 0x72014c003003a) (w 0x19145ad402b92ee 0xb2017c02d003a 0x1c343e140418a22 0x622024c38d0f7a))) (q (q (w 0x1524119819f14fe 0x11ac024898d164a 0x1f1c3de85f5041a 0xa4015802f071a) (w 0xa63dc802d0006 0xcec069805907ed 0xe3402381990566 0x2e2c00e402b808a)) (q (w 0xf943dc402f805a 0xe7c230844907fa 0x34c16f89590896 0xac3c286f7005e) (w 0x740168047022e 0x8d43de402b8052 0x1f1c077809b0f82 0x19141c687850e0e))))) (q (q (q (q (w 0x74014802b16b6 0xb200ec7b9005a 0x2d04003402990de 0xef42a2844b0696) (w 0x191416f84fd04b6 0x2c01680470082 0x5a015c029003a 0xac02080d3018a)) (q (w 0x3941cb402b803a 0x47407a88630eee 0x1143d9809d0f5a 0xac323802d071a) (w 0xb402383ce805f 0x5e41a1404981a6 0x1242a280811706 0x4a40c38267175a))) (q (q (w 0xc01780d3059a 0x114005802d022e 0xac324802b003a 0x218c521885c805f) (w 0x191c3d6811d198a 0x8c39980450f86 0x5c0bd80d30c92 0xac022802f0aae)) (q (w 0xae00e802d0006 0x256a017c3290c71 0x2af44cf87ad016a 0x2942b84049871a) (w 0xa2414d81510686 0x99c119896d090e 0x1143d98117054a 0x133426286b7030e)))) (q (q (q (w 0xe3402287b3013a 0x18e65a825280b3 0x114012835100b1 0xac02386470092) (w 0x702012c029005a 0x2bf441a806d00ae 0x2c9459683fa8093 0x8cc0d2819f0b3e)) (q (w 0x8c3ae85490bc2 0xe5c05880630a8a 0x12421983df06a2 0xe343d9809d0006) (w 0xb400e86450056 0xc6a024c0250082 0xe3400e835104c6 0x8cc4754059805a))) (q (q (w 0x18e2a4814f0bc2 0x1640318dc90ae5 0x38417781bd02ce 0x1ef421980230eba) (w 0xac01280410092 0x106016838d003a 0x1ca41e88903005d 0x83455085af16f2)) (q (w 0x1d2c41a885b10ae 0x2c0a017c0f50eee 0x16446283490832 0xc0208545005e) (w 0x7401286450056 0x1924012402f805a 0x96400b4025805e 0xb41c680250f66)))))) (q (q (q (q (w 0x10607080aa805f 0xfea024c3d90a8d 0x299c082895d073e 0xc6c1a880490936) (w 0x1e1438881170836 0x1ef40208ad3071a 0x9400e8029005e 0x9a200ec02b005a)) (q (w 0x7402280170162 0x5e3d7802d004a 0x2c9200ec37502fd 0xa6c46d4025833e) (w 0xb84012818a8053 0x9440a681c6804b 0x1b8a015c257025e 0xc3db820d004a))) (q (q (w 0x19d42118032804b 0x2f43c2891b0dc6 0x364016c0cb133e 0xbe00b8003004a) (w 0x1eb2006c00d10bd 0x28c14a403391f6 0x20dc07688348083 0x1b8c17b87d280b3)) (q (w 0x1eec4cf805912b6 0x32c058802f0082 0x5c01281c301b2 0x7ba012c1550006) (w 0x9cc0f882e1033e 0x5a017c6d90d4e 0x355c5614005800a 0xd6c02840418f76)))) (w 0xa3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,103366442541170),(1,46),(2,1058445978326057075),(4,995415378846400626),(5,14698537099),(6,4746638480663628886178025175375904),(7,2190752806282092763327114745479199),(8,105563586428961),(9,8634004073582088945712),(11,1294451),(12,7139977700611348762725557370937376),(13,1058472920454586482),(14,8523377664980147036275),(15,6490985162157264901172992225435680),(16,3911173644627768246303),(17,420),(18,15033958515),(19,136352328237088),(20,1441253589946589216),(21,8633895966299908890671),(22,554663031657942697363196207136),(23,130874300363295971046973472),(25,1441237647027986464),(26,1058470168789909645),(27,202325776760880),(30,32040334496790677406572567),(31,117659959279648),(32,9150593986737598808179),(33,911195502196530025296212394028),(34,1581239),(35,1761313),(36,579423948506664599563846336672),(37,1116998272918454304),(39,4746593914822214531423335514234912),(40,7261949482789720653150694150627350),(42,4362338335),(46,1013430326977052786),(47,34458333899133606997385248),(53,911224825362293052977612972049),(56,927820697337643055),(57,123159127916625),(58,15101255872),(59,1761376),(60,101708516966422),(69,59485407237976251967416350949559689226),(80,8043708257722670956576),(87,7896026206651471315078),(91,106695673542748772845748255),(92,1117015866782564441),(97,15237992452830949728282),(100,963870386418876447),(101,10671595675),(107,15772475506),(108,14698143899),(110,4362461226),(115,8634062632476034154611),(119,103371644061222677013782550),(122,413),(126,14698537094),(128,927827294809759776),(129,62263258774856207245369376),(132,157232310509594),(140,1288055334098952214),(143,6937141223661031260738377006440475),(146,9150639027132254838898),(147,85771571437601),(151,100066967896179),(158,58488486226286213858576681870402248727),(159,1504261105521385489),(170,15033958433),(171,12148170866),(190,15772000427),(192,15771984011),(195,12953559197),(201,1058472921126355058),(203,12617924762),(208,581901642269121693334019063922),(209,14698537119),(210,11946770586),(225,10671579270),(234,8486331036854419079215),(236,129207784259738),(238,136904365744242),(239,106114281848947),(243,105562780344367),(244,1585320401323098144),(245,1360192650246217766),(247,120409141100703),(248,166029477404714),(250,166029410254886),(251,103364831731866),(254,851278747340455983),(258,129207314825355),(260,101167352037490),(266,124257230577778),(267,6973639411135840378912),(271,824258249020907659),(275,1116998822071083153),(284,123707272200223),(285,67707889606676960547962910),(288,869295894964707473),(292,123707675893917),(294,12953313437),(303,69823804979453883109654575),(312,8117522243524672831628),(318,129204562944139),(323,1396146674501730326),(325,129205234032779),(327,581901642269153225679712796705),(334,120960977551519),(339,1053945678844493871),(343,1499250),(344,5030609575595627290424260231094303),(348,7932536850888888934426),(350,100615649935474),(356,1058470171944501402),(369,123705729720470),(371,571994494771501847447356047391),(373,100616723734642),(374,1058447079784145063),(392,1843286),(398,56628540203050),(406,66196621237316331558404127),(427,11142842306008380203046),(428,297136440615920120724659240992),(432,648554084496171040),(454,704545),(459,30238650351638),(460,8080619713538147221535),(470,100066229698593),(472,9150593984538037985372),(485,1062978720179241074),(505,183623744045126),(506,2398346971950310744086),(523,136352328237113),(526,3800421135786149535761),(533,481935193746874447),(547,120410953375858),(550,2147737622),(564,2398328957551801262102),(567,35737349390365),(568,6936786507619185672331),(569,53332488683552),(577,238046415151126),(579,30790016974870),(599,9187514494833447780466),(610,432),(613,424),(626,871577495546406289803884019744),(640,53331616178208),(648,105563720744993),(654,85771571175457),(665,53332488618016),(668,129208120270962),(674,15705333875),(684,124808731189362),(694,986406529451376754),(731,1017933926604423282),(745,311),(770,4464575989931483521057),(798,1058472920454709362),(815,3449143),(820,129208119550066),(822,614080526249628192074428178464),(825,1116992767508471840),(826,927827290380312637),(828,3383583),(834,123707272192023),(846,26391433527334),(848,31133049948876931300982831),(849,29319698108421941600968726),(851,3547439),(855,71032952232058840738758770),(857,36573806387904480635379734),(859,3547447),(862,12322825909438941618199),(876,3547457),(881,35738154819616),(890,3481935),(891,3514703),(897,3449175),(899,3514711),(904,3514715),(921,3449191),(928,3416427),(931,986406527370879090),(945,12618554794363857715222),(947,986406526230118514),(962,428),(970,9150449851753615007760),(1005,123155906691105),(1023,28724166703),(1028,1771099123350495289366),(1079,123158188507169),(1082,1585380325042389024),(1083,2941249),(1088,1400966),(1124,12765845015779298992207),(1133,1441187618644942880),(1154,1441187618913452079),(1155,129758144053387),(1165,3514721),(1183,3481903),(1184,13892837510),(1209,35737886392352),(1212,87971601793162),(1213,87971601793169),(1214,1585386922112057376),(1216,123155906789409),(1219,1053928081825734717),(1223,8670987648019868516524),(1230,3481969),(1231,123159933321309),(1235,14362787991),(1239,13892837514),(1246,1695903),(1248,118208171532426),(1264,70730241089747271422132338),(1267,1585320401255989280),(1270,15772434571),(1281,208914390679612),(1283,1035946125889749142),(1284,1585320401255915552),(1297,1585320401054588960),(1303,1504261105521393743),(1319,53331682918429),(1323,1368202),(1330,27918860446),(1334,53332421574688),(1343,129207784415402),(1359,66194370657973198062354454),(1368,118211594543239),(1373,123155772473377),(1385,105563720646689),(1413,26297235985448724523532298),(1417,3948067150369521066031),(1421,1630361895557537869),(1426,3221610538),(1428,355810211233259542),(1433,53332421509152),(1436,1302673),(1473,127008761258150),(1487,93468823658557),(1567,1824007878944710662),(1568,123709890822301),(1572,11437373169657520111647),(1595,864795044317855900),(1611,15906611372),(1642,1035907085977919535),(1643,1058469622188712090),(1707,136354475982937),(1714,1008921775722152029),(1718,108202698242195238399959087),(1745,15772434566),(1789,117659958239255),(1865,824246703410593937),(1886,117659959279639),(1890,1040455772226789511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546947 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7605180d90039 0x4ba02cc1c3002d 0x11400240398072 0x77a031c025000b) (w 0xd5a032c0251102 0x246c4cf85330032 0x1cc26286a70f0a 0x1eb452787be80d3)) (q (w 0x194029824d00e6 0x70c032c017004a 0x32c034406d802e 0x19400e80d90006) (w 0x940368053008a 0x191c020401d802e 0x19406c801d0083 0x760128045002e))) (q (q (w 0x18a032c31d19a9 0x18e00b801d00ce 0x67c00c80650d39 0x246c126812f09ca) (w 0x16c02280030f0a 0x68c012801d002e 0x114001854504be 0x9400e806700c6)) (q (w 0x19c02c4019802e 0x6600b8019003a 0xc03180610055 0x740128045002e) (w 0x7a4061871a803b 0x1efc32387bb1aae 0x2c406c80cb133e 0x9400b8019003a)))) (q (q (q (w 0x45400a80048033 0x6408b8025002e 0x760228040800b 0xe40154041808e) (w 0x1407380408057 0x1600c8025008e 0x16c00c824d1575 0x160128017000a)) (q (w 0x1402380d90039 0x1600b80250032 0x1400b81351d25 0x31dc0f289068033) (w 0x1c0c0827d0516 0x1914025401d802e 0x1400b824905c2 0xd843db4025803a))) (q (q (w 0x92417080250032 0x1400b8003003a 0x76001802b0033 0x4c4238819f043d) (w 0xb8423787ad03e2 0x1340f3801306c2 0x7400384c50d4e 0xc00b80050032)) (q (w 0x2e7a009c0171282 0x79c1b08b25033e 0x5c00980530f6e 0x192400240138006) (w 0x4c08b897a8033 0x9c200ec0170032 0x147464b85bf069a 0xec2d381e50f6e))))) (q (q (q (q (w 0xc03881810062 0x7dc00e8115002a 0x640098117002e 0x45c08a80151282) (w 0x5600b80190026 0x5442d780370add 0xd440f381eb0f86 0x151404880ef0ec6)) (q (w 0x7408a804701ce 0x1ffc3838017022e 0x3d43a584c50d4e 0x4c1c680150006) (w 0x1844bc40158032 0x640098117002a 0x5c0e18013802e 0x70a00ac01700a6))) (q (q (w 0x11bc3db401980a6 0x32c00881e70f5a 0x5c0098003002a 0x25cc03587948023) (w 0x1bdc0f3801f0cda 0x131435386d90ffe 0x42009c0f50e96 0x18f2002c0050c92)) (q (w 0x11a2008c01b0152 0x2c415e4015841a 0xc08c81090122 0x3af400a4017800a) (w 0x267402183ca802b 0x19fc0cf81cf04ba 0x1408c880907ea 0x54001820d0ab6)))) (q (q (q (w 0x3af43d780030f6e 0x184443780050022 0x21bc00a87b6803b 0x1ebc001801d082e) (w 0xa00ac0050022 0x1edc336801d9652 0xa3a00fc7af0006 0x9600281930a72)) (q (w 0x3af400a8645003e 0x1f0200ac0050022 0x1ecc001801f8042 0x5443787af0b1e) (w 0xc02887c08043 0xae39987030cbe 0x46433e87b30622 0x543dc86850006))) (q (q (w 0x1aca018c7af0042 0x105c3e387c106b6 0x1ecc3dc8ebd0c8a 0x840188047071a) (w 0x29fa00ac003002a 0x854104800105da 0xbaa010c0050a72 0x54418681f5033e)) (q (w 0x824000814b0292 0xa4001800503aa 0x19fc33c893f0d9e 0x1edc3d78003002e) (w 0xa000c0150042 0x14175819f01ba 0x5400085110f6e 0x3af400e87b88003)))))) (q (q (q (q (q (w 0x1edc4378054802b 0x5403a80178f5e 0x2c2c2a78b1a802b 0x28bc05f83f30e56) (w 0x56421583a7187e 0x22408f8c490f7a 0x1bdc38386b70e82 0x29945898397090e)) (q (w 0x105c3e18785098a 0x2b4c3dc8ebd0c8a 0x11c1c685110f66 0xc0008005002a) (w 0xaba000c7af002e 0x60008015800a 0x1429c801b1b45 0x1d9c10289c0802f))) (q (q (w 0x1b8a00dc0d9088e 0x11c4e0828b05c2 0x65c10b81a48043 0xd407f40298006) (w 0x14c0be81fd0286 0x27b4047800703b2 0x281c014855902ae 0x8342578047022a)) (q (w 0x6c00480030f6e 0xb40028001002e 0x11c3db80030042 0x2600280010036) (w 0x1c1a78ec5029d 0x7742db83b902fa 0x14e433482c903b2 0x1b4c0194021800a)))) (q (q (q (w 0x10743c7812d0056 0x1eec00187b30f82 0xa435e8a228053 0x1c9c37c87bb080e) (w 0xc08b820d005e 0x269c06c81150f7e 0x1ee4014c0010f6e 0x400480d90042)) (q (w 0xd242c486ae8043 0x7740be898f029e 0x14e433481a10a72 0x25f4015871e805f) (w 0x1efc0aa84070142 0x28435087c08057 0x45408b87bf080e 0xc106802b0122))) (q (q (w 0xb2015c7b70002 0xbc3dc802b02aa 0x1400487bb0042 0x19ca004c0030002) (w 0x243db8003008e 0x1efc0aa81028043 0x105c010802f9aae 0x2600187b70012)) (q (w 0x3642b6803b13c1 0x101c59987bc8043 0x843df87b9008e 0x8600280090002) (w 0xc6106840706b1 0x13a006c20d0019 0x36106800d0062 0x156c014802d0055))))) (q (q (q (q (w 0x18440008155001a 0x1eec00187b70012 0x17c423400d8042 0x5543d9800d1086) (w 0x2400187b7000a 0x105c010802e8013 0x263db80030012 0x3640f7874713c1)) (q (w 0x1f0420e878e801b 0x22010c0030f72 0x1914004402980ea 0x19a452b8b828057) (w 0x17466b834f0a72 0x82016c00501b2 0x1400d87bb1672 0x860008009005a))) (q (q (w 0xb609a8053015d 0x15dc46d88771ad9 0xc3dc87c70f82 0x840c980290f76) (w 0x105c00487b7000a 0x3641d640218056 0x45400c851c8053 0x1adc143809105c6)) (q (w 0x64c3e084c502b6 0xc01081170052 0x243db8001000a 0x663d9802b082e) (w 0x243db802d0025 0x3640018019075a 0x2403a802b0002 0x261c46481f68027)))) (q (q (q (w 0x9a010c2e10cea 0x3ac01040278056 0xb8412487bd0f5a 0x1e143678711120a) (w 0x4013811701ea 0xc00c80090f6e 0x5401584170026 0x262238ab08003)) (q (w 0x1dc3e0803d0571 0x1edc02a87ae8027 0x4e00987bc802b 0x140058009000d) (w 0x1241b38c40800f 0x15c07e82b10a8e 0x14441c68117004a 0x105c569841b0f66))) (q (q (w 0x4157886f0c8a 0x3122004c015000a 0x243e0815b0ba6 0x105c3d9838d0006) (w 0xabc00a886f0c8a 0x44de87af000a 0x1ee435187be8003 0x1924004cebd1aae)) (q (w 0xc32387af0022 0x2e0008045000a 0x1ebc03b83990f71 0x8ea008c005088e) (w 0x163c0228011003e 0x1ecc00080030016 0x11401f8001008a 0x2e00086490002))))))) (q (q (q (q (q (w 0x2dc504832d0f79 0x1423b800f0936 0x2007c4070006 0x16bc00740118c8e) (w 0x243e1855b0f7e 0x4400580450006 0x72004c7b90002 0x1ee400080450d0a)) (q (w 0x4f2004c7af0012 0x1f1c3df87bd0a02 0x113438d8dfb024a 0x1142aa800501ea) (w 0x402282390002 0x44004800b0f66 0x1ebc3dc8001008a 0x2e00280d68013))) (q (q (w 0x11343de82e71bf5 0x3d438d87bf13ce 0x19242ad80b9008a 0x1400480010c8e) (w 0x29b442a400f8f5e 0x120a00ac0b910ba 0xc00384c50026 0x1e2c7800f0012)) (q (w 0x1c00080450191 0x49475e8482800f 0x1c2628555000a 0x4022800f0022) (w 0x2fc254808a800f 0x1f1c3df82b914da 0x56c2418dfb0f7a 0x13143998007002a)))) (q (q (q (w 0x241f580030046 0x4022800f0022 0x1ebc00080450472 0x1e00080450f66) (w 0x2604881330229 0x3e0228b3900d1 0x5c00789bd000d 0x1412680030036)) (q (w 0x2a7a007c0070002 0x1eec12681010012 0x2600380d90002 0x11ca009c0070346) (w 0x355c3df8013133e 0x1c1268011001e 0x3594501400f8002 0x364006844705c2))) (q (q (w 0x4fc3d1400d8f86 0x1ef443a88431672 0x1c126800d133e 0x1bd407a87770e36) (w 0x1400087c30996 0x3600389bd001e 0xa7400483bf135d 0x1efc23984dd133e)) (q (w 0x934008800d1aae 0x2003c001000e 0x192400340098c92 0x1e412040078002) (w 0x8cc0ab814f0452 0x18143df400d854e 0x1ecc1c6800b0f82 0x432387c7008a))))) (q (q (w 0x191c113800d000e 0xc3ed8981030e 0x11c75e87b3000a 0x19240008045000e) (w 0x11401440038002 0x1600180070002 0x1efc1d8805b024d 0xc126899f0c8e)) (w 0x40038005008e 0x12 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h12 h55 h56 h59 h61 h71 h73 h76 h95 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2546947 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4024,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R u56 Z2014 56),(R u62 Z2978 62)⟩,⟨Z405,Z1355,(R Z2191 u59 59),Z3465⟩,⟨Z723,Z1528,Z2364,Z3706⟩,⟨(R u18 Z971 18),(R u34 Z1801 34),(R u56 Z2664 56),Z3880⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4053,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1213,(R Z2058 u120 120),(R (R Z3096 u59 59) u64 64)⟩,⟨Z555,Z1399,Z2228,Z3538⟩,⟨Z786,(R u63 Z1573 63),(R u63 Z2401 63),Z3761⟩,⟨Z1025,Z1854,(R (R Z2747 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1256 u17 17),Z2091,(R u63 Z3246 63)⟩,⟨Z634,Z1453,Z2283,Z3589⟩,⟨(R Z828 u76 76),(R u128 Z1652 128),(R u128 Z2477 128),Z3803⟩,⟨Z1069,Z1894,(R u56 Z2871 56),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z341 71),Z4138,(R u71 Z341 71),(R u71 Z341 71)⟩,(R u18 Z1306 18),(R u98 Z2145 98),Z3335⟩,⟨(R Z669 u73 73),Z1500,Z2331,Z3635⟩,⟨(R Z940 u17 17),(R Z1768 u33 33),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨(R u82 Z1113 82),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),Z3964⟩⟩⟩,⟨⟨⟨⟨Z88,Z4031,Z88,Z88⟩,(R u56 Z1189 56),Z2020,(R (R Z3012 u114 114) u126 126)⟩,⟨(R u1 Z423 1),(R Z1367 u59 59),Z2198,Z3491⟩,⟨(R Z748 u7 7),Z1538,(R Z2378 u126 126),Z3726⟩,⟨(R u18 Z983 18),(R u34 Z1813 34),Z2682,Z3884⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4059,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1225,Z2064,(R u128 Z3114 128)⟩,⟨(R (R Z559 u73 73) u76 76),Z1412,Z2240,Z3546⟩,⟨Z793,Z1618,Z2448,Z3765⟩,⟨Z1043,Z1867,(R Z2751 u125 125),Z3915⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4111,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1265,(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z646,(R Z1470 u61 61),(R Z2300 u61 61),Z3601⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),Z2488,Z3823⟩,⟨(R Z1074 u81 81),(R Z1903 u97 97),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3940⟩⟩,⟨⟨⟨(R u71 Z345 71),Z4156,(R u71 Z345 71),(R u71 Z345 71)⟩,(R u82 Z1323 82),(R u98 Z2154 98),Z3351⟩,⟨Z680,(R u62 Z1504 62),(R u62 Z2337 62),Z3644⟩,⟨Z950,Z1780,Z2636,Z3854⟩,⟨Z1126,Z1955,Z2958,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1197 56),Z2029,Z3071⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨(R u71 Z752 71),(R u63 Z1560 63),(R u63 Z2385 63),Z3739⟩,⟨(R u82 Z999 82),(R u98 Z1828 98),Z2710,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4067,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1234 u120 120),Z2074,(R u62 Z3194 62)⟩,⟨Z618,Z1424,Z2254,Z3575⟩,⟨Z807,(R Z1629 u64 64),(R Z2458 u64 64),Z3786⟩,⟨Z1051,(R Z1877 u33 33),(R u56 Z2756 56),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4119,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1285 u73 73) u81 81),Z2117,Z3319⟩,⟨Z653,Z1481,Z2320,Z3615⟩,⟨Z917,Z1746,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3829⟩,⟨(R u18 Z1083 18),(R u34 Z1916 34),Z2912,Z3949⟩⟩,⟨⟨(R u71 Z349 71),(R u82 Z1331 82),(R u98 Z2161 98),Z3397⟩,⟨Z704,Z1512,(R u62 Z2343 62),Z3680⟩,⟨Z960,Z1790,(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R (R Z1153 u7 7) u55 55),(R (R Z1982 u7 7) u55 55),(R (R Z2964 u123 123) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4044,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u56 Z1202 56),Z2042,Z3091⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z779,(R u63 Z1568 63),(R u63 Z2394 63),Z3756⟩,⟨(R u82 Z1011 82),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4073,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1242,Z2083,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z630,(R Z1444 u76 76),(R Z2274 u76 76),Z3582⟩,⟨Z817,(R u128 Z1647 128),(R u128 Z2473 128),Z3794⟩,⟨Z1058,Z1886,(R u62 (R u56 Z2768 56) 62),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4130,(R u71 Z334 71),(R u71 Z334 71)⟩,(R u18 Z1293 18),(R u34 Z2128 34),Z3325⟩,⟨Z660,(R (R Z1496 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨Z934,Z1754,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3833⟩,⟨(R u82 Z1103 82),(R u98 Z1936 98),Z2932,Z3956⟩⟩,⟨⟨(R Z377 u7 7),Z1341,Z2172,Z3460⟩,⟨Z719,(R u62 Z1519 62),Z2356,Z3688⟩,⟨(R Z964 u81 81),(R Z1795 u97 97),(R u56 Z2653 56),Z3874⟩,⟨(R u71 Z1158 71),(R u71 Z1997 71),Z2969,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4025,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1184,Z2016,(R Z2989 u50 50)⟩,⟨(R u1 Z417 1),(R Z1363 u59 59),(R Z2193 u59 59),Z3467⟩,⟨Z724,Z1529,Z2368,Z3719⟩,⟨(R u18 Z972 18),(R u34 Z1802 34),(R u56 Z2665 56),Z3881⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4054,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1214,(R Z2061 u120 120),(R u128 Z3109 128)⟩,⟨Z556,Z1401,Z2229,Z3540⟩,⟨Z787,Z1606,(R u63 Z2402 63),Z3762⟩,⟨Z1032,Z1855,(R (R Z2748 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4105,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1259 u17 17),Z2093,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z637,Z1455,Z2285,Z3591⟩,⟨(R Z829 u76 76),(R Z1653 u95 95),(R u128 Z2478 128),Z3806⟩,⟨(R Z1070 u81 81),Z1898,(R u56 Z2872 56),(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z342 71),Z4139,(R u71 Z342 71),(R u71 Z342 71)⟩,(R u82 Z1316 82),(R u98 Z2148 98),Z3337⟩,⟨Z671,Z1501,(R u62 Z2332 62),Z3637⟩,⟨(R Z941 u17 17),(R Z1770 u33 33),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R u82 Z1115 82),(R u98 Z1948 98),Z2946,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,(R u56 Z2021 56),(R (R Z3013 u114 114) u126 126)⟩,⟨(R u1 Z424 1),Z1369,Z2200,Z3493⟩,⟨(R Z749 u7 7),Z1540,(R Z2379 u126 126),Z3733⟩,⟨(R u18 Z985 18),(R u34 Z1814 34),Z2693,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1231 u120 120),Z2065,(R u128 Z3115 128)⟩,⟨(R (R Z560 u73 73) u76 76),(R Z1415 u12 12),(R Z2247 u12 12),Z3553⟩,⟨Z797,Z1620,Z2450,Z3773⟩,⟨(R Z1044 u17 17),Z1872,(R (R Z2752 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4112,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,(R (R Z2114 u73 73) u97 97),(R u128 (R (R Z3316 u120 120) u126 126) 128)⟩,⟨Z647,(R Z1471 u61 61),(R Z2302 u61 61),Z3602⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2499,Z3826⟩,⟨Z1076,Z1905,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3944⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4159,(R u71 Z346 71),(R u71 Z346 71)⟩,(R u82 Z1325 82),(R u98 Z2157 98),Z3352⟩,⟨Z687,(R u62 Z1507 62),(R u62 Z2339 62),Z3651⟩,⟨Z951,Z1781,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z1129,Z1958,(R (R Z2959 u123 123) u125 125),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u56 Z1198 56),(R u56 Z2031 56),Z3085⟩,⟨Z524,(R (R Z1390 u95 95) u123 123),(R Z2218 u111 111),Z3500⟩,⟨(R u71 Z755 71),(R u63 Z1562 63),(R u63 Z2388 63),Z3745⟩,⟨(R u82 Z1000 82),(R u98 Z1829 98),Z2719,Z3897⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4068,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1235,Z2076,(R u62 Z3195 62)⟩,⟨Z621,Z1425,Z2255,Z3577⟩,⟨Z811,(R Z1630 u64 64),(R Z2459 u64 64),Z3787⟩,⟨Z1052,Z1880,(R u56 Z2757 56),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4124,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1286 u73 73) u81 81),(R u34 Z2119 34),Z3321⟩,⟨Z654,Z1490,(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨Z922,Z1751,Z2525,Z3830⟩,⟨(R u18 Z1087 18),(R u34 Z1917 34),Z2920,Z3951⟩⟩,⟨⟨(R u71 Z350 71),(R u82 Z1332 82),(R u98 Z2163 98),Z3399⟩,⟨Z707,(R u62 Z1513 62),Z2344,Z3683⟩,⟨Z961,Z1791,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R (R Z1154 u7 7) u55 55),(R (R Z1983 u7 7) u55 55),Z2965,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1203,Z2046,(R (R Z3092 u59 59) u64 64)⟩,⟨Z530,Z1394,Z2223,Z3524⟩,⟨Z780,(R u63 Z1569 63),(R u63 Z2396 63),Z3758⟩,⟨(R u82 Z1012 82),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4074,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1247,(R Z2086 u33 33),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z631,(R Z1446 u76 76),(R Z2275 u76 76),Z3585⟩,⟨Z818,(R u128 Z1648 128),Z2474,Z3799⟩,⟨Z1063,Z1887,Z2789,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4131,(R u71 Z335 71),(R u71 Z335 71)⟩,(R u18 Z1297 18),(R u34 Z2131 34),Z3327⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z935,Z1763,Z2594,Z3835⟩,⟨(R u82 Z1107 82),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3958⟩⟩,⟨⟨(R Z378 u7 7),Z1342,Z2174,Z3462⟩,⟨Z720,(R u62 Z1520 62),Z2357,Z3691⟩,⟨(R Z966 u81 81),(R Z1796 u97 97),(R u56 Z2654 56),Z3875⟩,⟨(R u71 Z1161 71),(R (R Z2005 u111 111) u119 119),(R u62 Z2971 62),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u56 Z1186 56),(R u56 Z2017 56),Z2994⟩,⟨(R u1 Z420 1),(R Z1364 u59 59),(R Z2195 u59 59),Z3488⟩,⟨Z725,Z1532,Z2370,Z3721⟩,⟨(R u18 Z973 18),(R u34 Z1810 34),(R Z2671 u50 50),Z3882⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4055,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1216,(R Z2062 u120 120),(R u128 Z3110 128)⟩,⟨Z557,Z1403,Z2231,Z3542⟩,⟨Z791,Z1608,Z2435,Z3763⟩,⟨Z1037,Z1860,(R Z2749 u119 119),Z3912⟩⟩,⟨⟨⟨Z275,Z4108,Z275,Z275⟩,(R Z1260 u17 17),Z2096,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z638,Z1464,(R Z2297 u61 61),Z3595⟩,⟨(R u18 Z894 18),(R u34 Z1719 34),(R u128 Z2480 128),Z3808⟩,⟨(R Z1071 u81 81),(R Z1900 u97 97),(R u56 Z2875 56),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4153,(R u71 Z343 71),(R u71 Z343 71)⟩,(R u82 Z1319 82),(R u98 Z2151 98),Z3339⟩,⟨Z674,Z1502,Z2333,Z3639⟩,⟨Z948,Z1777,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R u82 Z1120 82),(R u98 Z1949 98),Z2947,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1191 56),(R u56 Z2025 56),(R (R Z3016 u114 114) u126 126)⟩,⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z1370,Z2205,Z3495⟩,⟨(R Z750 u7 7),(R Z1552 u126 126),(R Z2380 u126 126),Z3735⟩,⟨(R u82 Z997 82),(R u98 Z1826 98),(R (R Z2699 u114 114) u120 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1232 u120 120),Z2067,Z3117⟩,⟨(R (R Z561 u73 73) u76 76),(R Z1418 u12 12),Z2250,Z3559⟩,⟨Z805,Z1623,Z2453,Z3774⟩,⟨(R Z1046 u17 17),(R Z1874 u33 33),Z2753,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4114,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1274,(R (R Z2115 u73 73) u97 97),Z3317⟩,⟨Z648,(R Z1473 u61 61),Z2307,Z3613⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3827⟩,⟨(R u18 Z1077 18),(R u34 Z1906 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R u71 Z347 71),Z4160,(R u71 Z347 71),(R u71 Z347 71)⟩,(R u82 Z1328 82),(R u98 Z2158 98),Z3380⟩,⟨Z694,(R u62 Z1509 62),(R u62 Z2341 62),Z3665⟩,⟨Z952,Z1782,(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨Z1130,(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u56 Z1200 56),Z2033,Z3086⟩,⟨Z525,(R Z1391 u123 123),(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z1563 63),(R u63 Z2390 63),Z3747⟩,⟨(R u82 Z1007 82),(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4069,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1236,Z2077,(R u62 Z3196 62)⟩,⟨Z622,Z1427,Z2257,Z3578⟩,⟨Z812,(R Z1631 u64 64),(R Z2460 u64 64),Z3789⟩,⟨Z1053,Z1881,(R u62 Z2762 62),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4127,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1288,(R u34 Z2122 34),Z3323⟩,⟨Z658,(R Z1494 u95 95),(R Z2324 u111 111),Z3617⟩,⟨Z924,Z1752,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3831⟩,⟨(R u18 Z1089 18),(R u34 Z1922 34),Z2921,Z3952⟩⟩,⟨⟨(R u71 Z351 71),(R u82 Z1334 82),Z2166,Z3445⟩,⟨Z713,(R u62 Z1515 62),(R u62 Z2345 62),Z3684⟩,⟨Z962,Z1792,Z2647,Z3868⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z1984 u7 7) u55 55),(R u62 Z2966 62),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1210,Z2052,(R (R Z3093 u59 59) u64 64)⟩,⟨Z531,Z1395,Z2224,Z3525⟩,⟨Z781,(R u63 Z1571 63),(R u63 Z2398 63),Z3759⟩,⟨Z1021,Z1850,Z2736,Z3906⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4077,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,(R Z2088 u33 33),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z632,Z1447,Z2276,Z3586⟩,⟨(R Z825 u76 76),(R u128 Z1650 128),(R u128 Z2475 128),Z3800⟩,⟨Z1064,Z1892,(R (R (R Z2801 u114 114) u120 120) u126 126),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4135,(R u71 Z336 71),(R u71 Z336 71)⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3328⟩,⟨(R Z665 u73 73),(R Z1498 u125 125),Z2329,Z3632⟩,⟨Z936,Z1764,Z2598,Z3837⟩,⟨(R u82 Z1108 82),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),Z3959⟩⟩,⟨⟨(R u71 Z384 71),Z1343,Z2179,Z3463⟩,⟨Z721,Z1521,Z2359,Z3697⟩,⟨(R Z967 u81 81),Z1799,Z2655,Z3877⟩,⟨(R u71 Z1167 71),Z2011,(R u62 Z2972 62),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4029,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,Z1187,(R u56 Z2019 56),Z2995⟩,⟨(R u1 Z421 1),(R Z1366 u59 59),(R Z2196 u59 59),Z3489⟩,⟨Z747,Z1534,(R Z2376 u126 126),Z3722⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),Z2681,Z3883⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,Z1222,(R Z2063 u120 120),Z3113⟩,⟨Z558,Z1407,Z2235,Z3543⟩,⟨Z792,Z1617,Z2446,Z3764⟩,⟨Z1038,Z1866,(R (R Z2750 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,Z1262,Z2102,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z643,(R Z1469 u61 61),(R Z2299 u61 61),Z3596⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2483 u111 111),Z3809⟩,⟨(R Z1072 u81 81),(R Z1901 u97 97),(R u56 Z2878 56),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z344 71),Z4155,(R u71 Z344 71),(R u71 Z344 71)⟩,(R u82 Z1322 82),(R u98 Z2152 98),Z3341⟩,⟨Z675,Z1503,(R u62 Z2335 62),Z3641⟩,⟨Z949,Z1778,Z2623,Z3849⟩,⟨(R u82 Z1121 82),(R u98 Z1950 98),Z2948,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4035,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1192 56),(R u56 Z2028 56),(R (R Z3017 u114 114) u126 126)⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1381,Z2211,Z3496⟩,⟨Z751,(R u63 Z1557 63),(R Z2381 u126 126),Z3738⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z2700,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4063,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1233 u120 120),Z2070,(R Z3121 u123 123)⟩,⟨(R (R Z562 u73 73) u76 76),Z1421,Z2252,Z3572⟩,⟨Z806,(R Z1628 u64 64),(R Z2456 u64 64),Z3784⟩,⟨(R Z1048 u17 17),(R Z1875 u33 33),(R u62 (R u56 Z2755 56) 62),(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4115,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2116 u73 73) u97 97),Z3318⟩,⟨Z652,Z1478,Z2309,Z3614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3828⟩,⟨(R u18 Z1081 18),(R u34 Z1910 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3946⟩⟩,⟨⟨⟨(R u71 Z348 71),Z4165,(R u71 Z348 71),(R u71 Z348 71)⟩,(R u82 Z1329 82),(R u98 Z2160 98),Z3395⟩,⟨Z701,(R u62 Z1510 62),Z2342,Z3670⟩,⟨Z953,Z1789,(R Z2644 u123 123),Z3860⟩,⟨(R Z1151 u55 55),(R Z1980 u7 7),(R (R Z2961 u123 123) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4041,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u56 Z1201 56),Z2039,Z3087⟩,⟨Z528,(R (R Z1392 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨Z777,(R u63 Z1566 63),(R u63 Z2392 63),Z3749⟩,⟨(R u82 Z1009 82),(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4070,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1239,Z2080,(R u62 Z3197 62)⟩,⟨Z628,Z1429,(R Z2272 u76 76),Z3579⟩,⟨Z813,(R u128 Z1645 128),(R Z2461 u64 64),Z3792⟩,⟨Z1057,Z1882,(R u62 (R u56 Z2767 56) 62),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4128,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u18 Z1290 18),(R u34 Z2125 34),Z3324⟩,⟨Z659,(R (R Z1495 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨Z926,Z1753,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3832⟩,⟨(R u18 Z1094 18),(R u98 Z1932 98),Z2922,Z3955⟩⟩,⟨⟨Z353,Z1337,Z2170,Z3451⟩,⟨Z718,(R u62 Z1516 62),Z2351,Z3686⟩,⟨Z963,(R Z1794 u97 97),(R u56 Z2652 56),Z3873⟩,⟨Z1156,Z1985,Z2968,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1211,Z2055,(R (R Z3094 u59 59) u64 64)⟩,⟨Z532,Z1398,Z2226,Z3536⟩,⟨Z785,(R u63 Z1572 63),(R u63 Z2399 63),Z3760⟩,⟨Z1023,Z1852,Z2745,Z3907⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4103,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1251,(R Z2089 u33 33),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z633,Z1452,Z2281,Z3587⟩,⟨(R Z826 u76 76),(R u128 Z1651 128),Z2476,Z3801⟩,⟨Z1065,Z1893,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4136,(R u71 Z340 71),(R u71 Z340 71)⟩,(R u18 Z1303 18),(R u34 Z2137 34),Z3333⟩,⟨(R Z666 u73 73),(R (R Z1499 u95 95) u125 125),Z2330,Z3633⟩,⟨Z937,Z1765,(R (R Z2615 u55 55) u59 59),Z3839⟩,⟨(R u82 Z1109 82),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),Z3963⟩⟩,⟨⟨(R u71 Z387 71),Z1344,Z2185,Z3464⟩,⟨Z722,Z1527,Z2362,Z3704⟩,⟨Z970,(R u34 Z1800 34),Z2656,Z3879⟩,⟨(R (R Z1177 u95 95) u119 119),Z2013,(R u62 Z2977 62),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
