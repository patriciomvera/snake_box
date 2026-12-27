import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576201 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13825065027) (lf 155659) (lf 155659)) (lf 15637749927) (lf 1504246261309063238) (lf 3326211)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 106114751783057) (lf 66526963769429) (lf 3473761)) (node (lf 50029859676187) (lf 66524816023577) (lf 8634112179769926238370) (lf 10201374744)) (node (lf 53328528744465) (lf 12953526433) (lf 16175145137) (lf 16107462768))) (node (node (node (lf 2885804043) (lf 16643981379) (lf 2885804043) (lf 2885804043)) (lf 1053944578930204834) (lf 62127843434513) (lf 3359007)) (node (lf 86321931657363) (lf 133603213631667) (lf 136903761928345) (lf 3457393)) (node (lf 1286173) (lf 9150449853405433594008) (lf 127558852821190) (lf 113260167282716)) (node (lf 123705863938193) (lf 1876169) (lf 136905641320661) (lf 126455514972206))) (node (node (node (lf 25840603750407) (lf 15369715802) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 132505178546321) (lf 3359023)) (node (lf 10268893331) (lf 16443154611) (lf 53332555816989) (lf 3416479)) (node (lf 8117414157133615939724) (lf 103366643826842) (lf 136904835915945) (lf 10603749406)) (node (lf 1384611) (lf 13490512009) (lf 1024115) (lf 128655075131446))) (node (node (node (lf 114908697059469) (lf 15705350250) (lf 114908697059469) (lf 114908697059469)) (lf 35737416622125) (lf 16443416787) (lf 3506497)) (node (lf 119309428007063) (lf 100617327796375) (lf 1008927826794610844) (lf 133050571571216)) (node (lf 18144022470681) (lf 103916399665309) (lf 68727060930667) (lf 12215148598)) (node (lf 100617059377319) (lf 1053962173398212802) (lf 8389369917) (lf 133053390143546)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 12416524425) (lf 114912858300559) (lf 3514795)) (node (node (lf 12013707411) (lf 16241361010) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 66526963769369) (lf 3162467)) (node (lf 102815008792731) (lf 106115288719529) (lf 860261) (lf 131951596797976)) (node (lf 88521357631633) (lf 614467) (lf 134706483716307) (lf 1015843))) (node (node (node (lf 24740957921293) (lf 119860592590926) (lf 24740957921293) (lf 24740957921293)) (lf 3020251149) (lf 123709085573325) (lf 3490079)) (node (lf 954862087250813074) (lf 8929043885775664726162) (lf 6107521051) (lf 3277173)) (node (lf 103914386186389) (lf 1531963) (lf 1908841) (lf 126454307012636)) (node (lf 123708011454617) (lf 56630151028807) (lf 2039929) (lf 136351119769646))) (node (node (node (lf 113810124972175) (lf 133055537627226) (lf 113810124972175) (lf 113810124972175)) (lf 1360113478899417126) (lf 16309199059) (lf 3522863)) (node (lf 100615985488019) (lf 12685058197) (lf 68725987057693) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 35738222026805) (lf 9150666052578913616040) (lf 123155906297886)) (node (lf 1482921) (lf 14564270217) (lf 942187) (lf 12214829110))) (node (node (node (lf 97316510998665) (lf 16644874360) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622097) (lf 14564368533) (lf 3260741)) (node (lf 119309428007061) (lf 100617260679318) (lf 1585320401323032608) (lf 86871619387416)) (node (lf 18144022437905) (lf 864795044787683500) (lf 130307900154029) (lf 12886237248)) (node (lf 819750800968704162) (lf 5167996941) (lf 2040033) (lf 13087801408)))) (node (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 114363102445710) (lf 3457297)) (node (lf 14161207443) (lf 1466419) (lf 15101272265) (lf 3457383)) (node (lf 120409073885339) (lf 136901614297257) (lf 1941733) (lf 86871887822876)) (node (lf 106113677910169) (lf 1728707) (lf 134156727894194) (lf 105564793733166))) (node (node (node (lf 112161729937549) (lf 126457662455886) (lf 112161729937549) (lf 112161729937549)) (lf 11879686315) (lf 132505178595529) (lf 3227941)) (node (lf 17044108140563) (lf 7852171315) (lf 120960977617098) (lf 3424633)) (node (lf 121508719763613) (lf 3959840795) (lf 66527500754985) (lf 136349911810076)) (node (lf 417827) (lf 15503843527) (lf 1693419987324829752) (lf 12214362166))) (node (node (node (lf 113260302041231) (lf 126458870415456) (lf 113260302041231) (lf 113260302041231)) (lf 97318524510351) (lf 14698569875) (lf 3424567)) (node (lf 819742003801809042) (lf 31339772698647) (lf 121510733455517) (lf 102264245534736)) (node (lf 88521357615247) (lf 68723570860061) (lf 130307900334283) (lf 128653464518686)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 876603) (lf 113262180548666))) (node (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 14564352199) (lf 3359055)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 15101305041) (lf 100065759117336)) (node (lf 53328528793617) (lf 1441187618913452080) (lf 1974385) (lf 13825064995)) (node (lf 1384489) (lf 14832738507) (lf 1843393) (lf 12885729344)))) (node (node (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 62127843434573) (lf 3522841)) (node (lf 7748434236364146507923) (lf 102816485367955) (lf 14564270233) (lf 3342697)) (node (lf 120409073868947) (lf 106115288604825) (lf 1612345848116297766) (lf 102265050841116)) (node (lf 88521223381137) (lf 1679555) (lf 2007157) (lf 119858445107246))) (node (node (node (lf 43432789811215) (lf 136353267253326) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 132505178595473) (lf 3162411)) (node (lf 30238650327059) (lf 7852236853) (lf 1810525) (lf 3162491)) (node (lf 121508719730829) (lf 103916399583387) (lf 136905372803303) (lf 95668115193886)) (node (lf 1466531) (lf 7047028745) (lf 16712016089) (lf 123157516910646))) (node (node (node (lf 44532435656719) (lf 136354475212896) (lf 44532435656719) (lf 44532435656719)) (lf 96768768688270) (lf 1744981) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 1396146124410372118) (lf 1008927827197329612) (lf 113259361976336)) (node (lf 87971601793166) (lf 68723839311901) (lf 129758144512170) (lf 10604216350)) (node (lf 56628003282983) (lf 129207314800843) (lf 8389566557) (lf 15369453626))) (node (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 14497235094) (lf 3539279)) (node (lf 1269787) (lf 66524279136281) (lf 1013430876934635680) (lf 13087473688)) (node (lf 35736342732817) (lf 12953559225) (lf 1657386792527724592) (lf 15033720928)) (node (lf 7046832169) (lf 14027432077) (lf 3195139) (lf 131954281152576))))) (node (node (node (node (node (lf 548875) (lf 13826023502) (lf 548875) (lf 548875)) (lf 12416589993) (lf 1504246261309063182) (lf 3350935)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 132504104607919) (lf 53332287332377) (lf 3490145)) (node (lf 50029859659787) (lf 106115288719541) (lf 8929260084949279064226) (lf 15369175064)) (node (lf 53330676293657) (lf 869298094524989600) (lf 1085497268139327664) (lf 16241279011))) (node (node (node (lf 2885902347) (lf 16644595832) (lf 2885902347) (lf 2885902347)) (lf 1053944579064422562) (lf 62128917192781) (lf 3408159)) (node (lf 99516071190675) (lf 133602945163411) (lf 9150593986187708924056) (lf 3482023)) (node (lf 51129237069837) (lf 9150418326558640242840) (lf 127558852821158) (lf 119857237147676)) (node (lf 123708011454621) (lf 1745101) (lf 1117027414004498644) (lf 128654538260526))) (node (node (node (lf 43432789794823) (lf 126458467762266) (lf 43432789794823) (lf 43432789794823)) (lf 8707709976289488486540) (lf 132506252353681) (lf 3440943)) (node (lf 100615985504407) (lf 12685090997) (lf 68725718605853) (lf 3383707)) (node (lf 8117414155484147122316) (lf 103366643761306) (lf 9150666052579048063176) (lf 13087522846)) (node (lf 1417379) (lf 14564335817) (lf 1024107) (lf 131953610063926))) (node (node (node (lf 88520417992841) (lf 16108003440) (lf 88520417992841) (lf 88520417992841)) (lf 62125695688749) (lf 14295916693) (lf 3522881)) (node (lf 119307817394325) (lf 101167352135846) (lf 1843297) (lf 136349106503696)) (node (lf 18144022470673) (lf 103916399599773) (lf 68727060930605) (lf 12482723875)) (node (lf 127005338443943) (lf 1679437) (lf 68727329366077) (lf 136351925076026)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 15637881001) (lf 113813078204559) (lf 3547567)) (node (node (lf 14161191059) (lf 16644014200) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 15101272277) (lf 3342691)) (node (lf 120407194837147) (lf 106115288719513) (lf 958565) (lf 133051108442136)) (node (lf 106113677910173) (lf 811075) (lf 134706483716275) (lf 1335420))) (node (node (node (lf 95118293082253) (lf 123159127523406) (lf 95118293082253) (lf 95118293082253)) (lf 7315234859) (lf 132505178595533) (lf 3522847)) (node (lf 954862087519248530) (lf 8929061900174174208146) (lf 121510733439179) (lf 3309941)) (node (lf 103914386186381) (lf 4094124083) (lf 66528037642343) (lf 128653330300956)) (node (lf 8265006124671490523280) (lf 13893181639) (lf 1693419988130267224) (lf 11677958190))) (node (node (node (lf 113811198713999) (lf 136354072559706) (lf 113811198713999) (lf 113811198713999)) (lf 1360113478899417102) (lf 14295916691) (lf 3277107)) (node (lf 10671546515) (lf 16443220149) (lf 123709890978005) (lf 10939924496)) (node (lf 1288047087694594062) (lf 35738222026797) (lf 1925227) (lf 10604027934)) (node (lf 1876137) (lf 15638012041) (lf 942171) (lf 105565599039546))) (node (node (node (lf 114908697043081) (lf 1015909) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446959) (lf 16443482325) (lf 3293509)) (node (lf 119309428007049) (lf 1515577) (lf 1585320401054597152) (lf 10200834072)) (node (lf 35736342749209) (lf 851282596235411612) (lf 132507057627309) (lf 548899)) (node (lf 1035923583082487970) (lf 6241787981) (lf 2040001) (lf 113262583201856)))) (node (node (node (node (lf 9740205152083657170950) (lf 15436636262) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90068884532266470469812234) (lf 113813011087502) (lf 3490065)) (node (lf 12013756563) (lf 92487031319405306755432466) (lf 16711950553) (lf 3506535)) (node (lf 102815008776339) (lf 136901614297241) (lf 2007269) (lf 10940022812)) (node (lf 123705863954585) (lf 1859779) (lf 134156727763122) (lf 11677491246))) (node (node (node (lf 112161730035853) (lf 128656685744206) (lf 112161730035853) (lf 112161730035853)) (lf 12684992683) (lf 114912858284177) (lf 3260709)) (node (lf 30238247673875) (lf 4094107701) (lf 120960977617050) (lf 3449251)) (node (lf 103914386137229) (lf 3959775259) (lf 66528037642281) (lf 10469998620)) (node (lf 811043) (lf 1035941177416278210) (lf 16712114393) (lf 13087719478))) (node (node (node (lf 113261375783055) (lf 128657893703776) (lf 113261375783055) (lf 113261375783055)) (lf 97318524477583) (lf 16309182611) (lf 3473719)) (node (lf 1253401) (lf 1396146674501828646) (lf 121510733389981) (lf 105562780467216)) (node (lf 87421577519247) (lf 68723839311925) (lf 130307900137643) (lf 131951999451166)) (node (lf 1026919682631073954) (lf 120410416455883) (lf 745531) (lf 119859250413626))) (node (node (node (lf 7674638256168252850316) (lf 133056342933606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 14161600663) (lf 3440975)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 15101304993) (lf 102264782405656)) (node (lf 53330676293663) (lf 1441187618913452064) (lf 62129454063665) (lf 13825761358)) (node (lf 3825541159) (lf 15906480331) (lf 136355549806784) (lf 15369502784)))) (node (node (node (node (lf 109962438246537) (lf 16107724912) (lf 109962438246537) (lf 109962438246537)) (lf 129205167055019) (lf 53331750412361) (lf 3244315)) (node (lf 1220629) (lf 133603213615283) (lf 16711884953) (lf 3285391)) (node (lf 837756402579759250) (lf 136902151184537) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 106113677893785) (lf 1745091) (lf 68727597867093) (lf 123156980039726))) (node (node (node (lf 43433863553039) (lf 13825441870) (lf 43433863553039) (lf 43433863553039)) (lf 11879686285) (lf 123709085556881) (lf 3244331)) (node (lf 30238650327047) (lf 12416622771) (lf 53332555817045) (lf 3187075)) (node (lf 6936696433977169445004) (lf 102816351084699) (lf 132506789404873) (lf 100066161770526)) (node (lf 1859747) (lf 14027399367) (lf 16712016057) (lf 12214640694))) (node (node (node (lf 82208726765350394861289480) (lf 15033401440) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 96768768655502) (lf 7852499029) (lf 3375425)) (node (lf 84122774184073) (lf 101717107957927) (lf 1008927827197329564) (lf 119856431841296)) (node (lf 87971601760398) (lf 106115557187765) (lf 129758144315562) (lf 11677319203)) (node (lf 56628540153895) (lf 981897982156300482) (lf 8389566525) (lf 126456320278586))) (node (node (node (lf 1543675923) (lf 133056611369066) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 14497136790) (lf 3318163)) (node (lf 17044376608787) (lf 35737953542169) (lf 1859683) (lf 113259898847256)) (node (lf 53328528777233) (lf 12953559217) (lf 1657386792259289136) (lf 1876131)) (node (lf 11879653543) (lf 15906611405) (lf 3227907) (lf 133053792796736))))) (node (node (node (node (node (lf 548883) (lf 14630469699) (lf 548883) (lf 548883)) (lf 11879653513) (lf 1504246261309030414) (lf 3449251)) (node (node (lf 10134659219) (lf 16107143280) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 66526963769417) (lf 3514795)) (node (lf 85232590957988797898440714) (lf 101717107974297) (lf 8929278099347788546210) (lf 126454038577176)) (node (lf 53330676293649) (lf 1597507) (lf 1990771) (lf 16241680498))) (node (node (node (lf 5033517067) (lf 1015875) (lf 5033517067) (lf 5033517067)) (lf 3288703019) (lf 62128917192777) (lf 3440927)) (node (lf 99516339658901) (lf 133603213598867) (lf 1794139) (lf 3506545)) (node (lf 85837127663781805736280084) (lf 9150449853405433495704) (lf 127558852591782) (lf 123155772080156)) (node (lf 106113677861009) (lf 1026937276964864194) (lf 1117027414004498612) (lf 131953073193006))) (node (node (node (lf 43433863667727) (lf 128657491050586) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 8855446076609772716176) (lf 3457327)) (node (lf 10671562903) (lf 12416622741) (lf 68725987057749) (lf 83572547584016)) (node (lf 8117414157133615890572) (lf 102816283967642) (lf 8855486620552901755048) (lf 113260301500446)) (node (lf 1482915) (lf 14027399305) (lf 1024091) (lf 133053121708086))) (node (node (node (lf 97316511015049) (lf 16241279077) (lf 97316511015049) (lf 97316511015049)) (lf 35737416622121) (lf 14832836821) (lf 3547567)) (node (lf 101715094446217) (lf 101167352135830) (lf 1585320401323098192) (lf 9664692240)) (node (lf 35736342749213) (lf 106115557138589) (lf 132507057873101) (lf 12483584058)) (node (lf 127005875314855) (lf 6241755211) (lf 68726792364093) (lf 12483264570)))) (node (node (node (node (lf 13020446866) (lf 827459) (lf 13020446866) (lf 13020446866)) (lf 15637749897) (lf 114363102478534) (lf 3383707)) (node (lf 10403111059) (lf 132503030800529) (lf 16711885013) (lf 3359079)) (node (lf 102814874558611) (lf 136902151184567) (lf 1876195) (lf 136349643374616)) (node (lf 123705863954589) (lf 1630403) (lf 133605898215603) (lf 100067235512366))) (node (node (node (lf 112710479126669) (lf 13825253454) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 114912858316945) (lf 3178789)) (node (lf 954862087519273109) (lf 3825639475) (lf 121510733439131) (lf 3252619)) (node (lf 121508719730843) (lf 4094124075) (lf 62129454243881) (lf 131951865233436)) (node (lf 319523) (lf 127007486189767) (lf 1693419988130267192) (lf 102266795671606))) (node (node (node (lf 113811198828687) (lf 14630748250) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899384334) (lf 133605361361107) (lf 3309875)) (node (lf 12282159251) (lf 9002857885867424759956) (lf 123709890977997) (lf 95667175669776)) (node (lf 1288047087694561294) (lf 35738222026781) (lf 7315742795) (lf 15369224222)) (node (lf 1482925) (lf 1663051) (lf 942139) (lf 12482797626))) (node (node (node (lf 114910844559497) (lf 1876092) (lf 114910844559497) (lf 114910844559497)) (lf 62125695688721) (lf 14832803989) (lf 3342661)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 15101305049) (lf 10939990040)) (node (lf 53328528793625) (lf 864795044384964764) (lf 1067481769849749676) (lf 1335363)) (node (lf 1035927981128999074) (lf 7315628109) (lf 1974497) (lf 119859653066816)))) (node (node (node (node (lf 92919001391241) (lf 15704342595) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 1712209) (lf 3424537)) (node (lf 14161240211) (lf 102816619602099) (lf 15101272217) (lf 3539303)) (node (lf 120407194820755) (lf 106115288703129) (lf 1892455) (lf 95667980976156)) (node (lf 106113677910161) (lf 11953940565911115726914) (lf 1099011914909499570) (lf 13087653934))) (node (node (node (lf 1171471) (lf 131955220676686) (lf 1171471) (lf 1171471)) (lf 11611234445) (lf 132506252353743) (lf 3309861)) (node (lf 30238650343447) (lf 3825639445) (lf 120960977551514) (lf 3506553)) (node (lf 121506572181645) (lf 103916399648939) (lf 108807456308923179341512744) (lf 10603487262)) (node (lf 1368227) (lf 1646665) (lf 16712114361) (lf 113261912113206))) (node (node (node (lf 113261375897743) (lf 131956428636256) (lf 113261375897743) (lf 113261375897743)) (lf 96218744414351) (lf 133605361344659) (lf 3506487)) (node (lf 48930482233367) (lf 1396146674501828630) (lf 123709890928797) (lf 9664225296)) (node (lf 720663361889681550) (lf 35738221912093) (lf 129207851638955) (lf 133051511095326)) (node (lf 1368103) (lf 129206509478091) (lf 13946297028757492023354) (lf 123157785346106))) (node (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783085) (lf 14497235142) (lf 3457359)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 15101272273) (lf 105563317338136)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 1657386792527921232) (lf 14630469667)) (node (lf 3825606697) (lf 13758980237) (lf 3162371) (lf 126456722931776)))) (node (node (node (node (lf 109962438312073) (lf 16241279043) (lf 109962438312073) (lf 109962438312073)) (lf 837765199746654370) (lf 62128917192783) (lf 3391773)) (node (lf 29139004497941) (lf 133602810945683) (lf 123709622493337) (lf 3375473)) (node (lf 981871590655615122) (lf 136901614182553) (lf 128108608643239) (lf 10469531676)) (node (lf 123705863938201) (lf 1679561) (lf 68727597867061) (lf 11677769774))) (node (node (node (lf 43432789794827) (lf 123159932829786) (lf 43432789794827) (lf 43432789794827)) (lf 15906250925) (lf 132505178579089) (lf 3309867)) (node (lf 87421443301523) (lf 12685058227) (lf 53332555817037) (lf 3219847)) (node (lf 8117288054694580748428) (lf 846779546229620890) (lf 132506789404841) (lf 102265185058846)) (node (lf 368681) (lf 14564270279) (lf 16711884985) (lf 15369420854))) (node (node (node (lf 82209907429036952849072140) (lf 15435874405) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96218677297294) (lf 14564368595) (lf 3440961)) (node (lf 101715094462613) (lf 101717107957911) (lf 1008927827197264028) (lf 123154966773776)) (node (lf 87421510402190) (lf 106115557187757) (lf 129207784521898) (lf 11678277678)) (node (lf 30239724199943) (lf 1053955576194228418) (lf 8389501021) (lf 128655343566906))) (node (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 97318524493969) (lf 14094483606) (lf 3375457)) (node (lf 17044376608779) (lf 66524816023605) (lf 106994141370980030466244642) (lf 119856968712216)) (node (lf 53330676293661) (lf 12953559201) (lf 16175177961) (lf 15436374118)) (node (lf 12416524455) (lf 14832738445) (lf 3285391) (lf 136352327729216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 1504245711217672206) (lf 3482023)) (node (node (lf 10403094675) (lf 136355683172466) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 53332287234073) (lf 3539297)) (node (lf 87421711769747) (lf 136901614297269) (lf 827491) (lf 128653061865496)) (node (lf 88521357631641) (lf 581699) (lf 7852679219) (lf 16644333688))) (node (node (node (lf 15944059559947) (lf 1597564) (lf 15944059559947) (lf 15944059559947)) (lf 4094009387) (lf 62128917192721) (lf 3473695)) (node (lf 117108525703317) (lf 6863008549520194945170) (lf 6241869899) (lf 3539313)) (node (lf 86322065875085) (lf 9150449853405299277976) (lf 127008761233574) (lf 15369207836)) (node (lf 123705863905425) (lf 1630279) (lf 1117027413064843444) (lf 133052584837166))) (node (node (node (lf 96217938927759) (lf 131956025983066) (lf 96217938927759) (lf 96217938927759)) (lf 26941189316623) (lf 14698586323) (lf 3506479)) (node (lf 12282175639) (lf 16443187381) (lf 68725987057741) (lf 85771570872336)) (node (lf 1302559) (lf 1548349) (lf 9150634525732254580904) (lf 119857371365406)) (node (lf 1417385) (lf 15638143177) (lf 1024059) (lf 136351656640566))) (node (node (node (lf 114908697059465) (lf 16242221170) (lf 114908697059465) (lf 114908697059465)) (lf 62125695688745) (lf 16443449557) (lf 3178821)) (node (lf 119307280490633) (lf 101167352037526) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 53328528793629) (lf 106115557073053) (lf 132507057873069) (lf 12885426211)) (node (lf 127005875364007) (lf 7315497035) (lf 2040049) (lf 12885450816)))) (node (node (node (node (lf 1006706695) (lf 1876163) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123400) (lf 114363102478478) (lf 3211529)) (node (lf 12013723795) (lf 8855301943827363070096) (lf 14564368537) (lf 3424615)) (node (lf 120407060603027) (lf 101717107875993) (lf 1908965) (lf 10201563160)) (node (lf 88521357598865) (lf 1663171) (lf 134156727894226) (lf 102266258800686))) (node (node (node (lf 112711552966797) (lf 15369617486) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 123709085573321) (lf 3195173)) (node (lf 1237015) (lf 4094074931) (lf 121510733373595) (lf 3375481)) (node (lf 103914654638229) (lf 4094124059) (lf 66527500755017) (lf 133051376877596)) (node (lf 352291) (lf 15503794375) (lf 1693419988130136120) (lf 105565330604086))) (node (node (node (lf 95668115996815) (lf 15369764960) (lf 95668115996815) (lf 95668115996815)) (lf 1360112928808026126) (lf 16309248211) (lf 3359031)) (node (lf 12282224791) (lf 1499191) (lf 123709890977949) (lf 100065222246416)) (node (lf 88521357615255) (lf 68723839311931) (lf 7181262891) (lf 126454441230366)) (node (lf 1876141) (lf 58829979639883) (lf 876635) (lf 13087752250))) (node (node (node (lf 6493974569610265067656) (lf 128658296356966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 9003002018649834406036) (lf 3342667)) (node (lf 7969714099905612644488) (lf 31339772813337) (lf 123709890961569) (lf 95667712540696)) (node (lf 35736342749201) (lf 1581121) (lf 1080994217999302828) (lf 1597603)) (node (lf 1035927981531652258) (lf 14027432139) (lf 1974465) (lf 123158187999296)))) (node (node (node (node (lf 110511187435657) (lf 15705071722) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 53331750412365) (lf 3490073)) (node (lf 14161436819) (lf 133602945179827) (lf 16711885001) (lf 3211625)) (node (lf 120409073901723) (lf 136901614280857) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 123705863954577) (lf 1646787) (lf 133605831098546) (lf 113261375242286))) (node (node (node (lf 25840603766799) (lf 133054732320846) (lf 25840603766799) (lf 25840603766799)) (lf 15906218155) (lf 123709085573265) (lf 3326245)) (node (lf 30238247673863) (lf 4094074901) (lf 120410617757850) (lf 3539321)) (node (lf 121508719730837) (lf 103916399648923) (lf 108807751488355205353373736) (lf 10940039198)) (node (lf 1400995) (lf 7047028807) (lf 136905641107641) (lf 119858981978166))) (node (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 8929206032956583854226) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 1396146674501730326) (lf 123709890863261) (lf 13087408144)) (node (lf 87971601793174) (lf 68723839311917) (lf 129758144512202) (lf 136350046027806)) (node (lf 30239724216359) (lf 129207314784459) (lf 8389566573) (lf 12483076154))) (node (node (node (lf 7674638256168252833928) (lf 15436054630) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526737) (lf 118761350283414) (lf 3490127)) (node (lf 7969822190145161560200) (lf 31339772715033) (lf 15101272225) (lf 10201096216)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 1657386792527921200) (lf 14631067738)) (node (lf 3288670217) (lf 14832771277) (lf 3187075) (lf 128655746220096)))) (node (node (node (node (lf 1812062219) (lf 16241942642) (lf 1812062219) (lf 1812062219)) (lf 1053937981860438178) (lf 53331750412305) (lf 3522845)) (node (lf 46731190542357) (lf 102816619585683) (lf 123709622395033) (lf 3441009)) (node (lf 981886983952621714) (lf 9150449853405433594024) (lf 127008828350631) (lf 13087506460)) (node (lf 106113677893777) (lf 1745097) (lf 112434676543674628493180980) (lf 15369355310))) (node (node (node (lf 43433863536651) (lf 14630559834) (lf 43433863536651) (lf 43433863536651)) (lf 12684992653) (lf 123709085524113) (lf 3326251)) (node (lf 100615582834835) (lf 12148170901) (lf 68725987057755) (lf 3342715)) (node (lf 8117414157133615939732) (lf 103366643826858) (lf 136904835915977) (lf 105563719991326)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 1121530463204868280) (lf 126456051843126))) (node (node (node (lf 79724190736521) (lf 15436914790) (lf 79724190736521) (lf 79724190736521)) (lf 1450033) (lf 14832804051) (lf 3473729)) (node (lf 101715094462601) (lf 101717107859607) (lf 995415378645057692) (lf 131951059927056)) (node (lf 1318945) (lf 106115557187741) (lf 1941613) (lf 12214255651)) (node (lf 56628540203047) (lf 1053962173263995074) (lf 8389500989) (lf 131953878499386))) (node (node (node (lf 3422724115) (lf 15704490090) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 1777753) (lf 3440993)) (node (lf 32437673631771) (lf 35737953443865) (lf 133606435250403) (lf 123155503644696)) (node (lf 35736342700049) (lf 12953526449) (lf 16175177905) (lf 15704809578)) (node (lf 11342766217) (lf 1695823) (lf 3293443) (lf 12885917760))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e42446c44f08e9 0x1b4a447c26d04e6 0x1b3644786cd04d6 0xe92447c41d0801) (w 0xeec20748918786 0xdc12548938826 0x1a36361868c912b 0x196c310c6c30c41)) (q (w 0x190a44cc149112f 0x2276347889b8d66 0x227e428852b10b1 0x196a450c4890e09) (w 0x122438448a38d86 0xd02452c88310aa 0x10b420748a7811a 0x198e30586629153))) (q (q (w 0x21d643a88a110a1 0x18a41bb86090cc1 0x22ae07c83409143 0x1974456c6b30d61) (w 0x1a7a458c5ad115f 0x128a459c6b10d66 0x13fc29048b58786 0x22e624c83a4916f)) (q (w 0x19fa45dc6c30c81 0x13ac358c6b10d66 0x16aa45fc5af117b 0x188433e48c18a56) (w 0x2302462c14d1187 0x1a3435748c7915a 0x232629588c10a2e 0x6fc335867b0c69)))) (q (q (q (w 0x1acc32e48cb872a 0x1a463038690919b 0x1902467c1fd05c9 0xf6425848a39146) (w 0x234e100854891a3 0x224246ac44f0961 0x236620888d787de 0x10b621684330749)) (q (w 0x236e05f82a305c9 0xa8c2cb851f05d1 0x237e049859691bb 0x184a315c60b0c55) (w 0x86c12e46138d0a 0x238e0ef824891c3 0xcfa472c2a105c9 0x9ac1bb48e78542))) (q (q (w 0x1914351862691d3 0x23b61a6872c91d7 0x23be15281130681 0x23c639c821b0e79) (w 0x23ce2e785d10fa5 0x1b7246cc8d90825 0x3247ac17302de 0xb4a47bc1b9054a)) (q (w 0x119c2c748f985ea 0x169a47dc44908f2 0x14cc2bb48fd858e 0xf0c23d453384ce) (w 0x23ac0a548ff8776 0x52c1a388aa9203 0x181c32d862706e6 0x190632086450c1a))))) (q (q (q (q (w 0x22ae0b680b50299 0x1caa481c2bb054d 0x2416391872107b2 0x241e30386450499) (w 0x148a484c14d0c4e 0x225c0a6490b83ce 0x3140ab490d86ea 0x2446062815a921f)) (q (w 0x244e3c6804d0f69 0x1d863d987610019 0x198448ac6850d05 0x19d248cc4e9122f) (w 0x1a1433b46758d46 0x194248dc6470cef 0x230c27446058c0a 0x247e087800c923b))) (q (q (w 0x24863e985c50fc9 0x1f3c3b2891f0fa5 0x201c3bb800c923f 0x247c088810d0eef) (w 0x248e0c3890e923f 0x3248cc91906e9 0x32492c78b104e 0x323b4c7e90ed2)) (q (w 0x323bcc7791016 0x10323b2c7cf0eca 0x123c45c49278762 0x24a62f887fe9173) (w 0x197a322c6070c89 0x6444874907920e 0x10a621483a4921f 0x3208dc00b0235)))) (q (q (q (w 0x454006477b8ef6 0xe3c1c884b09257 0x193e361864e925b 0x196a497c8af0b5d) (w 0x24ce16b89318c9e 0x18a416b86090ca9 0x24de3028624926b 0x24e62bd860b0d4d)) (q (w 0xba2305c60b0c91 0x1824314493b83ce 0x1fbc17a88588c13 0x17f432546298f72) (w 0xe522fec6330526 0x1e2c0e946338cce 0x180c31b464b90da 0x24c0064603837e))) (q (q (w 0x199e05e81568c6f 0x144c2c8478b8226 0xdd249ec50d10b3 0x114423c493f922e) (w 0x6d40dc82e89283 0x45c08987769287 0x251e10d8256928b 0x25261c6839108f9)) (q (w 0x183630686710809 0x86c2ad494b8cb6 0x1836306867c929b 0xdd24a7c4ff0ab1) (w 0x4540ab4951920e 0x2556361867092a7 0x13fc2cb49578cfa 0x19d633a862692b3)))))) (q (q (q (q (q (w 0x211244dc89b0ca1 0x23ce47987dd0ba6 0x9724adc6b30ce5 0xd34399495d83ce) (w 0xd643d5495f869e 0xe4c29349618e2a 0x22840a64963871a 0x1d743ca800c92cb)) (q (w 0x25244a1800c92cf 0x200c3b9800c9287 0xafe15f80aa8ee7 0x25a628685130b1d) (w 0x15ae215856b0b05 0x25ae247844b08f1 0xcfa0f5c1b503d5 0xb924b6c35b052a))) (q (q (w 0x1a824b7c0bf053e 0x130c41e49718c0e 0x156a261c72510b6 0xc824b9c2330482) (w 0xdda190c3250392 0x61c0ab432584d2 0x71c0e6831e92eb 0xe341c8847692ef)) (q (w 0x1edc0ef884292f3 0x25f6148833e92f7 0x41c0ab497f8422 0x15b6288856c9303) (w 0x260e15d82c30681 0x17d24c2c89b049d 0x6fc003862d0d76 0x262624485ae930f)))) (q (q (q (w 0xdd24c5c3c90035 0x1a4c6c24b1146 0x1de22fac5f70bea 0x8c411045f7822a) (w 0x263e22f84e08443 0x264617982f50e19 0x264e3c682f50f21 0x16ba4cac08d0019)) (q (w 0xbe44c4499785f2 0x2666057815c9313 0x140a4cdc1df0a35 0xdda281c1bb0a1a) (w 0x181c32f499d85ea 0x267e10d82588c0f 0xddc303c6070d41 0x268617a873e8d43))) (q (q (w 0x268e08c8451096d 0xb524d2c09102ad 0x26a61b989a79262 0x2c45c80c108ed) (w 0x26b608c84b29357 0x26be119823904b1 0xdca4d8c1fb04b1 0xb4a328c651119a)) (q (w 0xe4425b48cd83be 0x9a436f49b3871e 0x1ff2366c6cd0f4a 0xeac23d47fd85f2) (w 0x12da4dbc491136b 0x15842bc49b9889e 0x13be27784789377 0x55a4dec6b30d1d))))) (q (q (q (q (w 0x233c0f544f789ee 0x26fe1d88412919f 0xe924e0c4cd0969 0x133425849c3899a) (w 0xd461a8871a938b 0x11e44e3c4650749 0x10324e4c3f711fe 0x13bc25949cb8756)) (q (w 0x27361de847889df 0xa3a4e7c3f10965 0x12441d249d1839a 0x71c19349d38916) (w 0x275e22f83a493ab 0x16b24e1c4cb1385 0x7a429149d98b32 0x10a6217842893b7))) (q (q (w 0x1922217c04d0825 0x7f40f546499272 0x277646782e89273 0x1bb637c86ed0019) (w 0x324efc2cb0b4d 0x13ec2c841c18382 0x278e15082e893c3 0xd124f2c2eb05c5)) (q (w 0x143428049e78542 0x24fe49f84e68a03 0x136e26d83a309b9 0x1a9226ec42709d5) (w 0x113c23c49e98d0a 0x27b6235858e93d7 0x1e2a4f7c44d0966 0xf6420649f18326)))) (q (q (q (w 0x27d626784b293e7 0xdda4e6c9cd08f9 0x17f40df49319262 0x27de15885870bfb) (w 0x164c23c84670b4d 0x52446184e693f3 0x12c407c89fb8972 0x12da4fec44f1372)) (q (w 0xa842cb49cf939e 0x280628f850293ff 0x532501c3dd0961 0xdca502c2d5126e) (w 0x24bc1b94a0786b2 0x282608b8340925f 0x72505c5550689 0x12741d2401d8782))) (q (q (w 0xb2c19f449f893e 0x230c2754a0d8582 0x284607f8148941f 0x14ac24488bd0b61) (w 0x284e1d8847c917b 0x56a4d8c9b104b9 0x1a0a50ac049031e 0xa842c849e993d2)) (q (w 0x28660858158942f 0x100250dc44f0f31 0x130438a440192ae 0x287e2e287aa943b) (w 0x28860f2853d0a45 0xe52511c41b09d5 0x287c3cc466d8cda 0x289e2e3878e944b))))))) (q (q (q (q (q (q (w 0x164c514c08f0019 0x11ac3ae879508f2 0x28ae51284b108ca 0x119c514ca2908f1) (w 0x1e543ae858f0b2e 0x281a515ca2b0aa2 0x195a516c6870cc6 0x17143cc46578cca)) (q (w 0x15d44f484e4945f 0x28c61d984748aeb 0x15e2519c8c30295 0x11fc23c4a35883a) (w 0x28e60f582e2946f 0x28ee17181c903d5 0xfcc50f84b10f31 0x1e5451583a507f6))) (q (q (w 0x287c50d4a2b8f3e 0x1aaa515ca2b1437 0xe542cf866b0cf6 0x28fe2958516947b) (w 0xb8a520c20305cd 0x2441724a438612 0x291e2f4879a948b 0x234e29088d30a4d)) (q (w 0x164c524c5b308f1 0x13a2525c2a3019a 0x2d43774a4d8cfa 0x11fc24d878d13fa) (w 0x1ce423c8a4b02ce 0x1d744958995001a 0x12c426987150f2a 0x287c3cc89cf07ae)))) (q (q (q (w 0x291c3cf8795074a 0x26561eb89c49257 0x8042a249c58f32 0x11f406384a293fb) (w 0x7342d34a4788ea 0x464049821d0b26 0x17143cc89cf001a 0x28ac3ae83d50ab6)) (q (w 0x292e3cf8795074a 0xea4335c66b0729 0x13ec31a85170cf6 0x16740fa858f037e) (w 0x16c42bd85990b36 0x1ad434986a51182 0x13942b186830d0a 0x7d620e852b0aea))) (q (q (w 0x1e641d4c3d70961 0x11fc0fa84b9097e 0x1e6c52587971462 0x1e843ce875b0f26) (w 0x1e7c3ca83a507c6 0x7d649587a90f4a 0x163c2cb82c10b4d 0x7d42e289c487c7)) (q (w 0x7d63cf8795074a 0x166e180817506e5 0xb920fac1f50f55 0x167615080c70616) (w 0x1bba341c16709cd 0x11fc24484790182 0x100c4ab84e88d4b 0x100a3adc0390d6b))))) (q (q (q (q (w 0x7344fc44a7894e 0x464049808d043a 0x273c3ae85e7001a 0xf5c0fa8a2b0ab6) (w 0x1e643cf8795074a 0x183427541f5943e 0x12dc19d8a268f3b 0xf6451848c18ab6)) (q (w 0x122c518492b8962 0x271651684e692af 0xb8a4fcc3db0aad 0x28fc3d24a2783aa) (w 0x22bc1b947a18f42 0x256c34748af8b62 0x119431b84b28d1f 0x287c3cc875d1462))) (q (q (w 0x256e2c9879503ea 0x256c1ec88c10f55 0x164c50f87991456 0x119c235892a9183) (w 0x1e5450f87991182 0xd7c1a041f583ea 0x276a495c1091183 0x87415181c70a92)) (q (w 0x163c2d088f7001a 0x8cc10e495b8b2e 0x17b44ad4335866a 0x256e3ca879f0eba) (w 0x1e7c4ad85e907c5 0x28ac0fa894f09fe 0x1d7431b89ee92b7 0x1e541ed85970f2a)))) (q (q (q (w 0xec423a46378746 0x163c233863713b7 0x7d451584ff0aae 0x13940a18a1c8c6f) (w 0x3435280930112 0x223c33886c30cfa 0x1d743d488d3074e 0x1e9420e87950f3e)) (q (w 0x16cc51441438f2e 0xcd42c787950286 0xf8a0a1c75d0b2e 0xfd43cc81430bce) (w 0xe941eb83f107aa 0x1e7c4ad879b0c6e 0x13fc2ab83cd0f2a 0x50e51581f5129e))) (q (q (w 0x140a0fac2f306ed 0x22415f43358726 0x140e1c68a00857f 0xaaa280c1bb0a01) (w 0x6d40f442ab8372 0x7be0da81ee83d3 0x14122d1c5130b45 0x6e415445058376)) (q (w 0x115e1c884568553 0x87a10ec1b70439 0xe3c1ed421f836e 0x7b60da81ec87b7) (w 0x16921d9c38d0765 0x6e415345a58a26 0x18de28988fc854f 0x88a2d3c5130b4d)))))) (q (q (q (q (q (w 0xe3c1ef4223836e 0xf761c783dc87bf 0x235a1f0c38f07c1 0x143c2a14671871e) (w 0x151628785448a87 0x15ba2a4c50f0a91 0x143c2a3456f8a22 0x1a960dc89028a8f)) (q (w 0x882361c36f0d99 0x11ac4ef4221836e 0x14d628485348d9b 0xf422cfc50b0b3d) (w 0x6bc10943d18712 0x14de28485368427 0x13f2149c1b10525 0x3044b544fd8366))) (q (q (w 0x1e5e4a489c88ebb 0x1a285c50b13ed 0x180400345ff8bfe 0x17e62fc80068c03) (w 0x6fa003c5fb000d 0x18bc0df45fb8c5a 0x18be31881be8c5b 0xe520dfc635037d)) (q (w 0x1afc2ea43958cd2 0x175635c85d48c63 0x185230ec6c10c39 0x1a8c30846158d66) (w 0x185e34286168c23 0x187a30cc6650c31 0x1aec344461f8cca 0x18e635d86388c6b)))) (q (q (q (w 0x17e22eac6bb0ba9 0x1af431645f98d7a 0x1e35680068c5b 0xe52317c6ad0c5d) (w 0x19ec2ff43958d36 0x199633d866a8bff 0x180231fc6590c7d 0x6d400646018cb2)) (q (w 0x7160e2800c836b 0x320ddc1bb0019 0x6e400641b7836e 0x70e0e1800c8373) (w 0x3232cc76d0019 0x1df400646698e6e 0x19ee3c2800c8cd7 0x32342c7810019))) (q (q (w 0x1e1c00646898e26 0x1a8e3bf800c8d37 0x74a006c6cb0019 0x1dbc0e940098012) (w 0x141c1c584fc83a7 0x141e407877a89fb 0x1412280c3930a01 0x144c36645058a1a)) (q (w 0x6ee1c981ba8d5b 0x74a32cc3850cb1 0x1d0c33441d3901e 0x19ae409866a8cd3) (w 0x1a1233dc81f0cf5 0x1c7c34446859036 0x1a6e411869a8d13 0x32351c8170d45))))) (q (q (q (q (w 0x6c4285400d8dae 0x1ace50d81428a17 0x1a9235cc0970371 0x23c23c46bb85ba) (w 0x1afe1a683728d7b 0x1b0629785311195 0x87a365c09113b9 0x1b361a283410466)) (q (w 0x181c2bc4713812a 0x17fc326473786ea 0x1dbe22f89ec8edb 0x1dee2c884610b2d) (w 0x101c3bec6750295 0x1e061ef840c8eff 0x1e163d185c30f55 0xd5c30146b38d66))) (q (q (w 0x1e9606481ba8f0f 0x27823bec77d0805 0x324172480f8522 0x114c23e48138546) (w 0x235e11b856e9197 0x240e2ab88fd8aba 0x14d24adc0af08f5 0x12d229ac62d0d2e)) (q (w 0x2344b3462d87b2 0x25ae259869788f2 0x240a4e4c1931221 0x25c365490387b2) (w 0x277e06284788d97 0x13fc1d7853b0a41 0x278627f83e28a77 0x155a0aac0c502a9)))) (q (q (q (w 0xebc23d49ed89fe 0x119c224858e93ef 0x15941eb85569403 0x25ae227896a9437) (w 0xdcc50ec91709cd 0x28ae00a820e9453 0x28b629383bf0a45 0x28ee2d386371475)) (q (w 0x1a0a525c2cb0b4d 0x45c38a87390992 0xfc44fc46838222 0x11f24fcc4ff13da) (w 0x1eaa527c3a7015e 0xaa2528c7a70b82 0xd141a18a53857a 0x295e2e387aa94ab))) (q (q (w 0x1eac310867d0d05 0xef423e80af0292 0x3e44b5847f0286 0x1ce4088871502ce) (w 0x1e1422784b3022e 0x1a0e5288a570f1e 0xd123c2c91d0291 0x296e2aa8a5991ee)) (q (w 0xf8c27081111372 0x1e8c0a1839d073e 0x1e7c3ca87ab0b86 0x22f252ec44f09c6) (w 0x29745284a5f85f2 0x28943418a570f1e 0x289604982e48d07 0x166a389c0970e25)))))))) (q (q (q (q (q (q (q (w 0x15ba2cdc71512c2 0x25bc4b349618432 0x259a4c9c2eb1326 0x281c0b2873913e2) (w 0x1eac2cd86ef1326 0x166e3c884cf0e2a 0x1bbe2ae89610aad 0x1c561ae82190685)) (q (w 0x12443d5896b145d 0x1a0c3cd8a510d66 0x1e3c331859a8e73 0x13ec3d085c70d2a) (w 0x22341f183a7075e 0x1eac3d4879f089e 0x1acc24885ed073e 0x1e6c5288739145e))) (q (q (w 0x12d22cdc7ab0d06 0x17c42cd4739879a 0xb8a2cdc6830f36 0x13441d246838542) (w 0xfec46b479b89a6 0x148a3cfc5570aba 0xaec15547a183d2 0x19c23d4c2e905ce)) (q (w 0x15942ab467188ba 0x125c24683a491af 0x11941fb889092c3 0x259e08784b29123) (w 0xaa24b5c34f06e9 0x264e19f83430126 0x334517c29f05d1 0x297614a82e494af)))) (q (q (q (w 0x29861508219067d 0x522531c4550b2d 0xfdc1d24a65816a 0x29a6150834094cf) (w 0x125c0a185c30f45 0x17143cc859b089e 0x165a0a1c7ab14a2 0x1a5c47b89b914b6)) (q (w 0x1ba2cdc795089e 0x166c3cc46978056 0x171c3c785c30f46 0x29440a18a1f0f56) (w 0x166e1508a388287 0x1e3e024818902b1 0x23423cac3b10a41 0x8dc10e47a388ba))) (q (q (w 0x11ac23088d0943f 0x2946165834088c3 0x12d252dc9e90af1 0x11943d14a6b8f36) (w 0x235e1ea88d68f47 0x1462358c6b109cd 0x271a298c53103b6 0x33423c4a6d87e2)) (q (w 0x16842c74a6f88a6 0x233c4f14a718892 0x46425b48cf8542 0xf544544a7388aa) (w 0x29d61ea840c9153 0x11e2218c4311395 0xaf415349cb88a6 0x29e6152834494ef))))) (q (q (q (q (w 0x259a4ebc3f113ad 0x2444ed496788aa 0x284a53dc3b108f6 0x234a53ec095011a) (w 0xd0253fc521078e 0x3040774a8191ee 0x2a1606481569507 0x2232543c3ad0669)) (q (w 0xeac23a4a898756 0x2a3605a8a049517 0x13762138a5b09b9 0x296e1e382070a91) (w 0x234a018c3f50061 0x2440da48d389fe 0x17ec31c8212951f 0x2a4e05e87609523))) (q (q (w 0x5cc0c1873b0de2 0x2a5e2e187c8952b 0x1f2254cc5c10f91 0x2a763db8a9b8b8a) (w 0x1cec3b08a951301 0x57c0be81730e2e 0x2a5608387609303 0x17143d681170f6d)) (q (w 0x8441254a9f8b8e 0x2a8e24a847a9543 0x1f141ec8455096d 0x170c2e087b70f82) (w 0x13244e24aa58b8a 0xd64264893e938b 0x1edc08a8aa4954f 0x91402b80530b8a)))) (q (q (q (w 0x55c0838716954b 0x1f1a554c15f02f6 0x281c2f38aab8602 0x1a1c13586630f86) (w 0xd6426484e7127e 0x65437887170f5e 0x55a49fc18f0312 0x139249fc93f153e)) (q (w 0xe9c20e860d8c1a 0x1c5c23e87c30992 0x1ebc08380950bde 0x24fc0af898102ae) (w 0x2a9436780490f6a 0x24fe3e480cb006a 0x1f1422885cb0f6d 0x2ab623c8aa588a6))) (q (q (w 0x24fe49f80cb08fe 0x13de06584f71559 0x24fc3dc87c9153e 0x2a7c3e4493f8ec2) (w 0x11fc1d3879c953f 0xd123cec47908fa 0x2a943ce4aad8436 0x244c01a841f1552)) (q (w 0x1d8406580470d9e 0x1d82552c93f0f1a 0x13de55287b909ee 0x5e44b583a71295) (w 0x25438b87ad08fa 0x108427b81070226 0x1ebc3e487c304e6 0x2a943dc85f10bda)))))) (q (q (q (q (q (w 0x11c36787610196 0xd449f878d1226 0x244e27f855c89ef 0x1d8249fc5c70f59) (w 0x13dc54f815d0196 0x12241808a2889ef 0x25ae451824a9297 0xbf617e835306e5)) (q (w 0x28a613082650bf5 0x2a7e26b84d50749 0x2a961308265037d 0xd12554c117096d) (w 0x1d82557c343057a 0x962558c7bd0012 0x86c1a14ab3850a 0x2ade27f8a00956b))) (q (q (w 0x2ae608a80bd02b9 0x97255dc5850a05 0x12c2110c25b0442 0x148a55ec4b5012a) (w 0x13dc39d4abf83c6 0x2b0e25c84e69583 0xcfa562c3ef07bd 0xfcc1ed4ac78536)) (q (w 0x1ee2564c55d0ab2 0xd02565c73b02da 0x81400e4acd854a 0x2ac200ec07100e6) (w 0x512567c36706ca 0x231a568c141010e 0x13942ba867f0bae 0x13fc47e45758a56)))) (q (q (q (w 0x23dc53148c793da 0x95a47ec7b30ec2 0x24c19f4ad383c6 0x2343b04ad58686) (w 0xc5418c8ab095af 0x2b6e080814a95b3 0x1aac14985c70b3d 0x1bfa326c2b10c9a)) (q (w 0x18a617986290936 0x12ca0bdc17b0e21 0x11ea355c3a508ca 0x6e256ec475151e) (w 0x19241264adf811e 0x1aae4e786aa8c93 0x8e4570c2bd06d9 0x24ce499837695c7))) (q (q (w 0x12dc25a845f14cd 0xb041534a678776 0xb92572c5970b1e 0x114c46f4ae78626) (w 0x2b16562841091bf 0x19c6208867108f5 0xeca4a9c0cb12a5 0x2ba623e8479077a)) (q (w 0x113c2cb4aeb88a2 0x163c160859695db 0x89c4c34aef889e 0x2bbc153859695e3) (w 0x79c1734aef889e 0x6dc0da825c95e7 0xe341c7842e95eb 0x119c2d985a6885f))))) (q (q (q (q (w 0x24ce179893295ef 0x7a257cc0cb0eed 0x7a629085270402 0x1ee257dc1830df9) (w 0xfec2b746298c52 0x157450f855695fb 0x2bfe0658156943f 0x1bb2580c3c70a49)) (q (w 0xec42934b038196 0xc8e1918382960b 0x103a583c3a70a35 0x104a533c41314ce) (w 0xe92584c38d071e 0xec40f44b0b875e 0x1a8c1ec855c961b 0x7f415582e4961f))) (q (q (w 0xaae3d481eb0392 0x103c1d583f70889 0x1e5442f44458826 0x7d23cac50d0a1e) (w 0x19c450941f584d6 0x922338c3b1137e 0xec429247a99146 0xf1c1df847a90bf)) (q (w 0x2c46120856e9147 0x11f423c83af0d55 0x228c2a14b139292 0x228e23f847a8a87) (w 0x2c56225846508f1 0xb9c58bcadf05c5 0x2c6e0ef88509633 0x148a58ec0910b25)))) (q (q (q (w 0x72400d45398a72 0x2c061d68b00963f 0x9e0138029130d 0xa62ac83f30ab9) (w 0xfce01d80450d91 0xfcc3a280370db1 0x2c86210857a87e7 0x1b4a58dcb1b0f71)) (q (w 0x2c8e3f7873f02e2 0x163a4e0c3d71381 0x4240ab4b25889e 0x1d4c07f872c964f) (w 0x13242734b298fbe 0x2cb605a89649657 0x100a597c5670ab1 0x9ac3f54b31883a))) (q (q (w 0x156458883429667 0x11439f4b118052 0x17fc31e4b358fd6 0x1b8414087fa8c7b) (w 0x2ce608b8344966f 0x95a59dc1150ccd 0x2cfe0db8b3d836a 0x243b24b4183a6)) (q (w 0x2d1656a8b3c9687 0x2d125a0c0091681 0x1d345a08b47842a 0x117c22b4b498e86) (w 0x2433444ad895a 0x243b44b4b8e9a 0x1dec31b4b4d8fe6 0x1ac42d74b4f8b22))))))) (q (q (q (q (q (q (w 0x2d4e089876896a3 0x2d5617480931509 0x148a5abc4ff0a4d 0xb0c19f4b5989fe) (w 0x2d7604a859296b7 0x2d7e10181fd04ad 0xd0a5b0c3a70a4d 0x2d6a5b1c215135e)) (q (w 0x109c41a4b5b8576 0x13043994b65883e 0x122437e4b67897e 0x16dc2c94b699096) (w 0x41c57f45b788f2 0x2db62298ae896d7 0x96a57fc11315fd 0x273c1ee4b6f83fa))) (q (q (w 0x33c4a143dd896e 0x27064e089d296e3 0x2dce56f805302b9 0x2d9c39184c91099) (w 0x2dd656f834096cf 0x1bc03a83f90065 0xfe610d8ac880df 0xf72564c21b0ab9)) (q (w 0xe7c26f49a5934a 0x2d9c2614b77873a 0x12dc04b83408987 0x2d745664b798232) (w 0x2dee068847896bb 0x1d0c59e8743036d 0x10ec21f83a496fb 0x2e0610b8b2e96ff)))) (q (q (q (w 0x1d1a5c1c41d09d1 0x1d0c3ac85c51386 0x29cc3344b858e9a 0x2e262958576970f) (w 0x5c0774b8b84d6 0xe925c7c1a5171b 0x44425944418882 0x2e4e1e385489723)) (q (w 0x29d25cac4bf0e8d 0xef445b4b978856 0x15243d048b7878e 0x2e6e0e382171733) (w 0x1d342e98b130e8d 0x25c049808f0e7a 0x2e763a188f70cd2 0x2e742cb84530cd1))) (q (q (w 0x17143ac4b9d89fe 0xe8c1ed4b9f8e8e 0x2e8e1ec840e9743 0x2e9621b804b081d) (w 0x2e9e39e85c70eb1 0x11e25aac0c916a9 0x12243a44ba9812a 0x1ba42f585f10eae)) (q (w 0x31c1734bab8e7e 0x3042288a36975b 0x10d422183f2975f 0x110e5ce8754886b) (w 0x2ec6103820104b5 0x6a532c16114c9 0x6143a44bb38782 0x2ac247ac8f50d92))))) (q (q (q (q (w 0x274a5dac2870516 0x1143da4bb7899a 0xd340be89189773 0x14161c98504869b) (w 0x12b248cc391151d 0x143c4fe44ad812a 0x2a3e1858ad893fb 0x29b247ac8f51645)) (q (w 0xe444eb4a6d871e 0x2a4e0618a9293af 0x193256cc0090371 0xe4435c45878b0e) (w 0x18a61b786288c9b 0xf8a35cc92d1405 0x5f455343e392d2 0x269608a89a49407))) (q (q (w 0x1aaa360c5090d81 0xf6c2ab46ab9366 0x2b660e98ad8954f 0x252a591c2a516b9) (w 0x59c399494b8306 0x1f645a14b5d90b6 0x1dec2d385909687 0x2ef65bf84f89777)) (q (w 0x299a5d4c08d1751 0x107c3724a6787b2 0xc0c5a04bbf9076 0x2c3b44b418612) (w 0x14462888aa69783 0xba25e1c1071509 0x2f163b480c90546 0xa5c15181c31699)))) (q (q (q (w 0x5dc38d4bc19782 0x148c5168548978f 0x2f262f88748945b 0x222a5e5c0cd036d) (w 0x2a125e6c8770a56 0x2c62512c0c9144a 0x10844154a85836a 0xa42b74bcf8dba)) (q (w 0x2457a4bd18ab2 0x9d413d8bd383a6 0x21a4004869a97ab 0x2f5e067894890d3) (w 0x472358c6b10b61 0x85c12b4bd9811a 0x73410f896c97b7 0x2f7606382e492db))) (q (q (w 0x274a5efc2a1169d 0x14345a04be189ae 0x143400481ba9683 0x2f9614a8ad897c7) (w 0x2f9e0e980090369 0x2fa63708421106d 0x274a5f5c44f0ea9 0x4741a14bed87a6)) (q (w 0x14ac2d64bef95aa 0x2fce10d8b4497e3 0xe4c1c783990ddd 0x2fde08884b497eb) (w 0xd141a1836317c9 0xd7c086833c97f3 0x2fee06682e4867b 0x11f44a483bd138d)))))) (q (q (q (q (q (w 0xa7c5fd49c788f2 0x2f4411e855897fb 0x30061e684b697ff 0x1462601c1e705c5) (w 0x17043aa4c058a56 0x302613d8ad2980f 0x2232605c1191679 0xf645c34c0d874e)) (q (w 0x170c2e287510e8e 0x2e1e3ac85c10eaa 0x1d1c5d58baf0cd1 0x1d1420e85c50aea) (w 0x1d3c2f58757170e 0x1d643a484c906de 0x17bc3a9835f0e22 0x1d545ce8750970f))) (q (q (w 0x2e1c5d5c5c10b86 0x86c6044b878eb2 0x2d6c5af8be2975f 0xc1c1888be29813) (w 0x29465288a16981f 0x1bb2608c90706e1 0x1a8a609c7030012 0x2b5260ac8610012)) (q (w 0x240db4c17842a 0x306e5f18bba9833 0x1ed260ec30d0612 0x11d260fc83103be) (w 0x20da610c391071a 0x17243ee4c238076 0x243bc4c258b9a 0x77c05a8704984f)))) (q (q (q (w 0x5a40b686dc9853 0x213e4278c269857 0x2422613c0090cf5 0x246c2014c2d83be) (w 0x271c259491b8496 0x2232617c44f139e 0x22321dfc3bf078e 0x164a1e3c3bb0786)) (q (w 0xefc1d2846b15be 0x12cc4e789b3185e 0x1144624c31889e 0x9a41ba4c339706) (w 0x30de2e3885a986b 0x216a61ccadf08f1 0x2e2a61dc8530b86 0x216a350c26b0d42))) (q (q (w 0x203a61ec83d0b8a 0x16b447c85190b32 0x203e4568605137a 0x11541a2855513fd) (w 0x285a61fc11914e6 0x3072620cbdf0b6a 0x310e1bc830314c2 0xdd2622c5b50b25)) (q (w 0x15542cb4c4784d6 0x464539845514f2 0x215c429877911ee 0x17142e085c3107a) (w 0x202c61b87d510b6 0xbcc0b583729017 0x15642bf8bfe986f 0xa8c58e82e48aff))))) (q (q (q (q (w 0x2c7656f8b1c9893 0x2422625c0c1036d 0x119c2d14c4d808a 0x9a401b89648b47) (w 0xf14033801a989f 0xcfc16d8256878b 0xe441cd83e298a3 0xa842c94c538726)) (q (w 0xbcc4d381f498ab 0x315e04b86bc934f 0x52a4eac1cd13a9 0x13143324c59806e) (w 0x1e1e1a9878698b7 0x298a5bacb7502ad 0x841094c5d854a 0x131c262866c98bf))) (q (q (w 0x92462f824c898b 0x318648c868298bf 0x318e5ef89ff11ca 0x316a242c4851445) (w 0xa641a04a23898e 0x4243c74c5b821a 0x2bce58b8af28f1f 0x242c0f38a2d0416)) (q (w 0x4240c68b74962f 0x18b6088862c98cb 0x178e2d685e30aed 0x26b2333c1070ccd) (w 0x11c0ac4c6788aa 0x31ae25f84e898d3 0x2cc2636c3d91579 0x46453c4c6f879a)))) (q (q (q (w 0x15941ea855a98e3 0x2c861398b2098e7 0x17d2635c42718d5 0xedc29b40bb8176) (w 0x2ea29bc5190a36 0x13f429b40b98172 0x14de354859e8177 0x156a2cfc2170ab5)) (q (w 0x110211ec231047a 0x79c579443d887a 0x1aa61518a628883 0x21162e185c51089) (w 0x1ffc531c5c50fd9 0x31d617a871695e7 0xa4a63bc5c11091 0x9a44ce42938eda))) (q (q (w 0x231646284ea8edb 0xdb24cec3a70a49 0x31e61a083450466 0x416003861b0209) (w 0x186e0a688eb049d 0x91c475c25b0285 0x91e12f803503aa 0x20e0d880830525)) (q (w 0x31da149c5690ab5 0x170443d45698b8a 0x8641494c778b86 0x1b6420e86de8527) (w 0x172c44446d996ca 0x14922b4c569109a 0x107c41446df8a82 0x2d9627384eb097e))))))))) (q (q (q (q (q (q (q (q (w 0x1bc25dccbb90e75 0x1bd2555c9911556 0x5323fec9910ffa 0x74c60c4991808a) (w 0x3066004811c83a7 0x31ee144828d15b1 0x28d2613c867184d 0x6d41714a3584d6)) (q (w 0x28d44f48b8298fb 0x1b9425f86da98ff 0x2e565ca87589903 0x320e39683591109) (w 0x245e5c1891711d1 0x321656c81d30689 0x23e2253c679094d 0x84a44dc24f1136))) (q (q (w 0x213231ec0230c7a 0xe342904c878b8e 0x17644974c898726 0x23a464145d98bc2) (w 0x4643b94c8386e6 0x3236264872e9917 0x1f7a121c3470485 0x4f2647c8850b8e)) (q (w 0x174c6434c91805a 0x227644e824e990f 0x2f72253c4a709d1 0x2b0a649c305052e) (w 0xe243bf4ac3922a 0x261416c4c95870e 0x325e00a80ec930b 0x21e24bfc97f11f1)))) (q (q (q (w 0x21fa64cc8850b86 0x2116422884d0b9e 0x211a64dc29b0681 0x20d264ec8850b8a) (w 0x1cc22b0c8330ac2 0x24344473198ea 0x327e004868498eb 0x32861b4823f0279)) (q (w 0x1c6a651c1ff01e9 0x8c40e94ca582ce 0x17262e4887e994f 0x1306260891d15b5) (w 0x24763a885d10e79 0x2b6e0b381710d8d 0x1f923eec5c70fb9 0x1d62654c5d10b86))) (q (q (w 0x170c3ac4b5d96ba 0x5ec3644cab8ea2 0x321c490417b95b6 0x28460b38a109243) (w 0x2b6e5a185c70c95 0x1734656c5c71111 0x1f942e087e0995f 0x171436d4cb1995e)) (q (w 0x32d62e288429967 0x1c92659ccb30dc9 0x171c41d4cb782c6 0x32ee1c781c09973) (w 0x32f62e585d30fc1 0x32fe0b9816d0de9 0x32f43e985cd1091 0x5cc0c186e8997b))))) (q (q (q (q (w 0x1b141438c129983 0x1b9a661c17102da 0x1c42662c16d02ce 0x331666286e902ee) (w 0x20e264fc863193d 0x1f8a663c6fb0912 0x12243624cc98912 0x13a4663841f0dc6)) (q (w 0x8dc4f646e389ce 0x122444542379226 0x33243794ccb8e1e 0x139c25f8bbe9993) (w 0x12fc6654bbf89d6 0x22925dfcbbf0dc6 0x139c2748cc7083a 0x6043744cc789c6))) (q (q (w 0x5b4362418182e2 0x20ea0c0c1810d92 0x170461345618ac2 0x333e1438382999b) (w 0xd94613419f833e 0x1f7665487dc99a3 0xfce1f986d91189 0x21e643c85d10fbd)) (q (w 0x2982462c4ff18c5 0x17244444cd386ba 0x1f7443f45c998ee 0xb8457647dd9952) (w 0x13fc51689e111f6 0x331a654c44f12d2 0x3e425c81491186 0x31f2663c4b70962)))) (q (q (q (w 0x33566298c7d97f6 0x335466bc2a30371 0x28c266ac5eb18a6 0x336631b839f08ce) (w 0x33642c982dd15d1 0x1ae266cc44f18a6 0x1ae631b83a308d6 0x33661868ca919b1)) (q (w 0x164c15182dd1285 0x17bc2278cd90d72 0xb9a35cccd5061a 0x7945218cd595be) (w 0x32ec6634a438612 0x290c57480af019a 0x17bc22785eb18a6 0x1ae60b680d30d72))) (q (q (w 0x290e0f58cd51471 0x70a65dc4610c6d 0x2f8c65d85930546 0x1e7c6298a430606) (w 0xf6446885eb1952 0x29fa521c44f0bde 0xec44ed80cd0376 0x2b7c5764ca99426)) (q (w 0x23ee28083e311f6 0x290c2f58c531952 0x290e22789690bde 0x6ea230c4610b4d) (w 0x23443cf84611892 0x32a447d844f07b2 0x72418485eb18a6 0x17bc22789691486)))))) (q (q (q (q (q (w 0x2d92230c2450d72 0x2efc640884d16d2 0x2b6460e46b98dc6 0x118449046e38606) (w 0x67e1b3819e88c3 0x165247dc51f08f9 0x29fc23d459588ce 0x290e229894292d3)) (q (w 0x6ea5b2c3031839 0x2d942f58c6317f6 0x6ea5dfc2a119a6 0x290c23e4c1d819a) (w 0x140460e89e30a3e 0x2efc4b685eb1776 0x9142308a438542 0x2efe666864a88c3))) (q (q (w 0x32a641b841f0dc1 0x333644285c11101 0x334e41b85c11075 0x25a61d8879512d1) (w 0x1e5453f891913b5 0x335651685150762 0x32c24b4c51512d1 0x17044434cd988c2)) (q (w 0xd0414f894299b7 0x337e0da8a2c99bb 0x33860668bf5183a 0x331a671c5c10c95) (w 0x24640da811d071e 0x2efc1ae819f0682 0x14144b68a2d05c2 0xfcc066824519c2)))) (q (q (q (w 0x307451643f3815e 0x6d21f9c3f305be 0xb9414f82e71292 0x33862878520998f) (w 0x18ac0a580f919b9 0x333420e84eb0d0e 0x331c1bc8cd3008a 0x33642f785eb07e6)) (q (w 0xfce069816d08c2 0x115a66acc1d19a9 0xb6c2aa8bef067a 0xde4580840d13e6) (w 0x117466384a3116a 0x25a4509847b0a0a 0x17ac1f98cd50762 0x336423080d309c6))) (q (q (w 0x2fd40e142db8bde 0xcf463b8924867b 0xfce0f582e6867b 0xa7c19e8295177d) (w 0x33419e44579472 0x277414f833c916b 0x115c1818bbf116a 0x118412285ef05b6)) (q (w 0x107466642db99b2 0x2fd40e0433d99a6 0x17bc66380cd0b92 0x336423082db0612) (w 0x115e1d8847a85b7 0x34c2f58cdb1995 0xb6e16d848908c2 0x11e423e83bd0945))))) (q (q (q (q (w 0x26fc1c788d888c3 0xb6c5d348b58762 0x25a604681b691b3 0x2e1c1a0833f05ca) (w 0x236460387430542 0x26fe16d875909c6 0x2c0616d8bab0eb1 0x2eae530850117bd)) (q (w 0xd7458085c10eaa 0xc0c18683091696 0x236416d8759137e 0xc0e0f28bac85b7) (w 0x236637985c70e1d 0x13fc66f49bf85b6 0x2c0646d8c530bde 0x2eb637285c70da1))) (q (q (w 0x26fc2f58b010fb9 0xc0e65889bf0606 0x11e40788463057d 0xfca580c0c717ba) (w 0x314c0e08245018e 0xc0c2f589bf11b6 0xf6450f43039962 0x26fe21389ba87e7)) (q (w 0xb6c181830b11b1 0xb6c2f5870c8607 0x222c2ce8cda8e1b 0x1676181870d0bd6) (w 0x290a386c5c10e15 0x249a521c303048a 0x290c3864bbf87b2 0x6d216dc2db0e1e)))) (q (q (q (w 0x2a12521c68318a6 0x17bc185896f17ea 0x290c2e4830305b6 0xb6c18585a912de) (w 0x157216dc3030b3a 0x24041254303836e 0x24063938c748b3b 0x290e1af819b0705)) (q (w 0x4125f7c35d199d 0x2a1263ac0230102 0x314c16d88139026 0x2dc263bccb10bd6) (w 0x147c2ca4bc39786 0x31da2cac47d08c2 0x29f44a14cc78702 0x33c0ab815b00a6))) (q (q (w 0x333e66382db048a 0x2dc40f5c1eb16a9 0x9146638ccf19ab 0x331e63b830905b6) (w 0xc3462981c30dc5 0x2d52283c5070612 0xa8c2298a6f0b2a 0xc2c27180cf16e2)) (q (w 0x331c0ca8c77061a 0x331c0ca8cd505b6 0x31dc18482db048a 0x33c0f582aa861b) (w 0xaae0ca8bc283d7 0x11fc669833d0c19 0x29f423e8479074e 0xd426181eb012a))))))) (q (q (q (q (q (q (w 0x2dc40ab815b12a6 0x6542f782ab019e 0x31dc184830d198e 0x7ae16d84e3048a) (w 0x19a2155cc230dc1 0x314581415382a6 0xcf62878c30861b 0x199a2cac36118b5)) (q (w 0x23c453460d830e 0x1b8e14a8a508ccf 0x32fa453c2a5187d 0xa846214a519986) (w 0x30c60b78c4e9847 0x163a535c9b314d5 0x62c50c4c3f89fe 0x54e04681529887))) (q (q (w 0x271258ec00b1639 0x59c26049c582fa 0x313e57f89428983 0x6d262dc0c9036d) (w 0x33c17382e5053e 0x7ac16d838117ae 0xb6c06781eb189e 0xb6e5c4884683d7)) (q (w 0x1b6a5ebc1111181 0x163a627c6d10ba6 0x170442d458f8722 0x5843964c7790ae) (w 0xd6c6134cc38ea6 0xd941c14cc786ba 0x334e1208bd0999f 0x6e24a3c1e1128d)))) (q (q (q (w 0x2fd45a24cd5853e 0x86c5e84bf58436 0x258c2204cd986ba 0x2af433d4cdb83ce) (w 0x1b7465b874899bb 0x330c384417b82f6 0x330e2e08884996f 0xa84280896d1775)) (q (w 0xe341cd8a4699bf 0x33961d3895a948f 0x113c4ca89d31461 0x2bc07c8c2e99cf) (w 0x33ae2e387d499d3 0x7ac42d4ced90b6 0xb6c42547ab8f56 0x33be2e687de85b7))) (q (q (w 0x50c2f881eb18ed 0x33c660e88e498ef 0x31dc66f8c2318c6 0x147c46581b49847) (w 0x25b45dd8c1d13c6 0xa846298c23118a 0x7ac67548c598ee 0x17c43d588c50286)) (q (w 0x231614583828f57 0xe0a1c0c3811509 0x232e66c821b17fe 0x17224b6c21503a5) (w 0x308e1bf837917ea 0x318e1a0808d1509 0x318c1ad835d1835 0xa84472868303c2))))) (q (q (q (q (w 0x2eac5b24c1b98a6 0x2d961508c1b06f2 0x291e1cb8391148d 0x2ff41c088cb0b91) (w 0x2d9452383350bde 0x308a1c0c5f10f56 0x1eac1c08b650bde 0x2d0410a8c508703)) (q (w 0x2c5c220837f06f2 0x17bc1c081e712c6 0x335a1c0ccb10f56 0x314c63e838118a6) (w 0xa8c5fd44418702 0x1bf42e2870e9197 0x222c2e387e292c7 0x2d960db8bd09683))) (q (q (w 0x141e1c085070881 0x3342c9846708c1 0x141c2298a6f0546 0x110418585f10702) (w 0xe0606689408617 0x110665f8cc10e7d 0x141e3e581830de5 0x1b8e28086e31775)) (q (w 0x25062e285c70fa5 0x2896512893916a9 0x2d5614f80cd13b9 0x250a5d5c18f0f15) (w 0x2f7c5424bfb818e 0x2af260dcc530376 0x17ca611c3d90f3e 0x2bd2628c4e30616)))) (q (q (q (w 0x11c0d5442f885e 0x1c6c086876898c7 0x2d4e5a9873f02ce 0x263263bc10916e9) (w 0xd0463ec211068e 0xa7c0db4cd7868a 0x1a2266cc3430682 0xdd266fc1130212)) (q (w 0x174c3f647a98f52 0x17343fd4ceb8f96 0x1d942e9877699e7 0x2840cc80ec99eb) (w 0x3296652873e99ef 0x1bb267cc11516e1 0x66409d4bfb97f6 0x33f614f834499f7))) (q (q (w 0x34c1934cff8436 0x2fec54281c1038a 0x5cc3884bfb948e 0x3b2652cca502fa) (w 0x19a24c5c0f11316 0x2d4c0868d0182e6 0x34043b44d03994a 0xb1407483269a03)) (q (w 0x29bc174809903c2 0x33415184531196 0x212c2e2888a9a0b 0x34265aa8bfa9a0f) (w 0xd142ae838f0371 0x1b8a685ccff0436 0x1b8e15083450436 0x6ec0e281b91775)))))) (q (q (q (q (q (w 0x343e2e289249a1b 0x95a682cd0517f5 0x3422688c27f03c2 0x248437184e30616) (w 0x25c52246e38ad2 0xef41e080f2948b 0x138c6848cb09a27 0x32c42e48d0b0616)) (q (w 0x11ac51d4d15866a 0x12cc68682a30b26 0x34143718d151366 0x1b8c271830b089e) (w 0x132438d46e39a2a 0x102c12c4a3b8ffe 0x2542bf855d08fa 0x2fec10d83f9011a))) (q (q (w 0x1724271830b1a12 0x2fea682c6e3066a 0x138c1858d050232 0xc0a682ccb10dc6) (w 0x2545fd4303925a 0x1b8c271830b13fe 0x2fee47985011a0a 0x138c52381b915d9)) (q (w 0x34142808bfb11be 0x2d5460d4a478dc6 0xf6a5aacd051242 0x9642c1855b0812) (w 0x151c13c8567042e 0x7841cf83a317c6 0xba42c982c70c6e 0x23404a88df05ca)))) (q (q (q (w 0x2d546298d0d0126 0x34145238c510dc6 0xb9465d8ae88813 0x24c04680950b26) (w 0x291c2048c531a1a 0x337a204c6e31a0a 0x1a22371cb5302fa 0x1dbc26c4a4782fa)) (q (w 0x2ace0258ab296a7 0x1bea5aac0cd185d 0x80c4b64bfb82d6 0x10ba4b6c25b04ba) (w 0xe3c206442f809a 0x30c193440d871a 0x6d40dc8a8505d2 0x2baa628c1c50382))) (q (q (w 0x9ac4834aeb819a 0x338453f4d0591d2 0x2b740dd8b0494ff 0x26b253dc3b114f6) (w 0xe3c5f64ce188a2 0x34561d388c897db 0x1e7a68bc4931841 0x275e3b783e313ae)) (q (w 0x272a68cc11716e9 0x70c5b249cb8196 0x6d40e08a2c96cb 0x347622883dc9a37) (w 0xca5b2c1bb16c9 0x1c603880750476 0x2c2a11dc17f0019 0x1a12585c88d1842))))) (q (q (q (q (w 0xf7c2094d1f8226 0xeee1dd847487bf 0x2b92690c2730da1 0x348e1c983910016) (w 0x3bc07a82c50155 0x34963fe87ae858b 0x2cd43fa8c2d0f5d 0x171c3ff4c2d8e7e)) (q (w 0x5bc0b286c69a4f 0xece1d9847a9a53 0x60437f8c2b0e91 0x214c0b987f68303) (w 0x1d1c0b987ec9857 0x1d1c0b287229a57 0x1bd40b0873e9a5b 0x5ac37341618e36))) (q (q (w 0x2bee57d87ec9a5f 0x1fa2690c1891a41 0x1dbc26f4d3182d6 0x1dbe4fc84ff07f6) (w 0x30de61b80b51131 0x1362288c50d0a21 0x20f2699c39d073e 0xfec5a94d359a56)) (q (w 0x2eea4fcc9f909fe 0x1aea5a9c1d10a1a 0xc4c5ee46bb811e 0x5b405a8c329a6f) (w 0x34be0b28d2e9a73 0x1e82465c8cb16c9 0x143e28681cb0a1e 0x1fbc39281650e91)))) (q (q (q (w 0x24d40a44ca5994a 0x2a0e0508a829a77 0x7a269ec26b06e1 0x1fe269fc4ff075e) (w 0x345c26c48ed91da 0x345e1cc839b18a6 0x350634481750dd9 0x350e37481750e21)) (q (w 0x350a6a0caff1a81 0x136a0b0c1611a5e 0x117c4ab4d2f89e6 0x2bfc0db855a92af) (w 0x3516108859c9a87 0x2e142ad8101008a 0x1ccc3ff826b1a86 0x17b42e28c9d1076))) (q (q (w 0xfc4490894d0d66 0x1dbc4ab84df07f6 0x34bc5bb84db108a 0x1ccc0b287fe9a8f) (w 0x350c2e28b851a93 0xfc44908d2f1a8e 0x1dbc4ab84df07f6 0x2e1626d8b77108a)) (q (w 0x1bf4062894502ad 0x34be0b281750e8e 0x16b40d383010df9 0x2e2459085d70db6) (w 0x197432f88ad12e2 0x9ac295815f188e 0x1edc58086fc8db7 0x11fc17582f50602)))))))) (q (q (q (q (q (q (q (w 0x2e242eb85ab0b5a 0x197432f88ad12e2 0x9ac36d8d2f188e 0xfec1f8894d0d66) (w 0x210c42384df0a56 0x21143b785ed12ae 0x212c39187ed06b2 0x2e14414884d0fa6)) (q (w 0x17c426d8b77190e 0x136e26d85e909b6 0x2dea26fc41f0eb5 0x43459f45ab8d7a) (w 0x1af647b86cc8d67 0x239c534810d036d 0x1d6e08489228db7 0x1dbe1af818b18ed))) (q (q (w 0x3da4abc10d0375 0x78c36f4b01802a 0x4340db833e8dbf 0x7d2540ca8111ee) (w 0x4343b94a1d943a 0x137e0b884de9643 0xd1259fc3191485 0x1b6c0968b85836e)) (q (w 0x11945184b898542 0x42452c4d2f88be 0x97c1a38b4494b3 0x6407b4b4586e6) (w 0x30245c4858d0b56 0x2c4453c834517c6 0x4b41b0813706c6 0xe942798a591502)))) (q (q (q (w 0x135c2f6851113a6 0x211410d84db09aa 0xfec1f8894c825b 0x144669784d8826f) (w 0x4b469989f9026e 0x275a52cc921108a 0x143e27f850f1a7e 0x1d62407c2f5101d)) (q (w 0x9341a3804518ca 0x203c32e864306e2 0x2f3413581df05ea 0x1ffc43b87c91116) (w 0x50c2e28c9d1076 0x29642f6850f1242 0x143e2f884db108a 0x2d4c5f08a6f1835))) (q (q (w 0x248426d850f0542 0x28c42298d0c8a1f 0x226c148864096a7 0x1140b9889b849e) (w 0x2d4c251875b0eb2 0x1f2444581df05ea 0x20ec3ff887710b6 0xfc42ad82110b8a)) (q (w 0x136c69784d907f6 0x29640a18d331242 0x2d4e422850f13f2 0x24845a9835f1501) (w 0x27e46844a8189b6 0x11ac62a4b53908a 0x1eac5a94b8988be 0x248452c850f1502))))) (q (q (q (q (w 0x1f0a3d5c5e90a1f 0x1d62438c87103be 0x245a52ccb8302e6 0x2962540c18305e6) (w 0x1c3c323875b122a 0x9ac0ef8a810492 0x1ffc43b885b0f92 0x8442e28c9d1076)) (q (w 0x4dc0a185e70ab6 0x143c26d84b91242 0x34bc26c83f107f6 0x1eac699884513f2) (w 0x33c252cc50f0bd6 0x155c4908293181e 0x34bc26c83fb07e2 0x1eac4fc8d330a1e))) (q (q (w 0xb6a149ca59108a 0x197434f83710bbe 0x77c135852b101e 0x34fc3cc88471086) (w 0x136c54f812d0bda 0x321c3e98841108a 0x1edc3f682f5109a 0xeca096c2931096)) (q (w 0x34bc3ad8af90946 0x34ac022889a85b7 0x8440ef82db0e8e 0xfc409b855b0f32) (w 0x210c69784d907f6 0x4b469989f9107a 0x211426d87ed05ea 0x1edc64387d31052)))) (q (q (q (w 0x1462096c2931096 0x8440ef8045113a 0xfc409b855b0f32 0x14ac27d84d907f6) (w 0x275c3a388431a5e 0x1dbc69989f9108e 0x212c09685f10bde 0x20a4420884509b6)) (q (w 0xa4c3db8c870fa6 0x254216dc5e9025b 0x34ac0228c7f0bbe 0x2a0437e875b0e8e) (w 0x211a1d9c7ed04d6 0x77c1d984a38bce 0x1f4c25c81370f32 0x27e441e88430a22))) (q (q (w 0x211426d82db1a66 0x1edc643884d1052 0x4b216dc12d0526 0x1dda096c2db0bd6) (w 0xb6e4208be114de 0x182c0ea863b18bd 0x1a1c2b186830c5e 0x31fc17582ff05f6)) (q (w 0x128c13589171706 0x2d4c69b86fd15f6 0x20fc2a584b90fda 0x20f4150884d0eea) (w 0x136409b87991052 0x4b45c484db05b6 0xa4c4228c870fa6 0x136409b879903d6)))))) (q (q (q (q (q (w 0x4b45c482db107a 0x136c42282930fa6 0x24d44c8412d990e 0x7ae0628ae8826f) (w 0xa4e38881790d91 0x1cea16dcb4506ed 0x5721d9c7b902e6 0x311a251c15718c6)) (q (w 0x345c09644d9912e 0xa4e6948292825b 0x50a26dcbcb05d1 0xe4c2c7450f84b2) (w 0x163e0ef89848a23 0x249a3bacc191909 0x3394202479987a6 0x1f4e2f388808f57))) (q (q (w 0xe601c82731219 0x19b241fc5e910ad 0x19ea44dc483090e 0x62450c489d8196) (w 0x26764ce8404926b 0x9ac4ebc5ed1101 0x225c0a549f98f4e 0x29660228404912f)) (q (w 0x2bee20b84bd09d1 0x2cc25a2c5ef1101 0x3fc0a54b538cea 0x2f2e0888bf89713) (w 0x283a5f0c0c70f89 0x221a507c991083a 0x7cc5784c0f8bce 0x92c04080230022)))) (q (q (q (w 0x182c0a6814b049a 0x21220f9c2b30c56 0x8c30042b3896a 0x93412580810022) (w 0x188445d89910296 0xc3c5154023808a 0x2ba2578c1e50a7a 0x6240ab46cb8d96)) (q (w 0x17944444c5f8212 0xddc0f983748bcb 0x1f40a441f38cc6 0x19ea03ec0b101ae) (w 0x3ba631c157020e 0x318c3974c6580ce 0x5cc3aa817d18c7 0x1d5438580c502be))) (q (q (w 0x19ea642c1730306 0xc546134c87817a 0x30433d4ce58632 0x32b665687e099e3) (w 0x1d540b68cf10e15 0x23fc1d2489d913a 0x11b4072807707ee 0xd9c0cf81410276)) (q (w 0x207c43382870056 0xa2c59f8cb088db 0x23fe23680a5184e 0x3b409d801519a1) (w 0x23fe2368ce511fe 0x4cc462c8c5184d 0x309a099cce5014a 0x3b400a8069199e))))) (q (q (q (q (w 0x11b467288ff0266 0x5c40b386e10e5e 0x1fec0af81570eaa 0x3b2099c89d190a) (w 0x4ac093838300d2 0x5143cd8568824f 0x5400b8c2706ca 0x339440f886701da)) (q (w 0x4a405288c48257 0x49e67281270256 0x1da095c0a10cf5 0x11e2236c0ef1122) (w 0x12b423680eb81d6 0xd9c0cf812b028a 0x219c09382870056 0x325c6134127903e))) (q (q (w 0x1b84093872e8257 0x1fec0af817102ce 0x49e099889d190a 0x67e084810b1979) (w 0x231608981151979 0x4cc09387550cf6 0x5dc6318754824f 0x2274093870b02da)) (q (w 0x4e403b412782be 0x22762f888568267 0xf1407748ff824e 0x1cbc2678568878b) (w 0x19ec4628156967f 0x2cfa462c15f190e 0x215c462875502ca 0x231647f87fb024e)))) (q (q (q (w 0x57c59fc49509f1 0x318e0938857118a 0x3192642c5c310f5 0x19ec0ad8157010e) (w 0x23433d415b990e 0xb0c2d24c6581de 0x23404a80f108de 0x3194035867b028a)) (q (w 0x1145504c65814e 0x24452987a7068a 0xc3c0fe88e11176 0x309c1b4865b08de) (w 0xbac16183710b4a 0x18403580f701de 0x4fc09e8347047e 0x21ec63280a70ff6))) (q (q (w 0x1d540b285c30e5e 0x2dfc21b883702b6 0x1fec0af8c6309ea 0x231444485e911fe) (w 0x49c42b881f10ce 0x594632872e86d3 0x13d45bf815b0eaa 0x23fc3fd85e902be)) (q (w 0x219c462812710ae 0x23140af8b3f103e 0x1da0adc12710ae 0xb4237c13d01ce) (w 0x2dba550c4f9093e 0x3dc1618c2700c2 0x4f409f806b0056 0x2a8427a8b7f014e))))))) (q (q (q (q (q (q (w 0x31a43aa81650e5e 0x97c135814302b6 0x219c2f6888106d2 0x49c42b815f103e) (w 0x18646288ff0ff6 0x1cbc0b789230ea9 0x1fec03086e102f2 0x1d54397819f11fe)) (q (w 0x184370816f02f2 0x19ea030c8ff0ff6 0x317c2678b910122 0x5ac3aa8cb10ad2) (w 0x5d4397817f0dc2 0x23fc3fd80610e16 0x26c2030c12710ae 0x12a415940f78436))) (q (q (w 0x156c108859d01f2 0xf34030854d10f6 0xccc31841278abe 0x92c0a5854f0952) (w 0x1a74305862b0046 0x207409385790d4e 0x49e20180610f06 0x18ca0adc359188d)) (q (w 0x6440ab419f8baa 0xf0c1de89f28567 0xda613688948667 0x12d20c6c18d164d) (w 0xb1c4b643c3822e 0x2341a244a998aa 0x2b14209454d853e 0x46404883dc8a9f)))) (q (q (q (w 0x21ee0f385268bab 0x22562ac85671621 0x264a462c0cb0ed1 0x23c52948ff96b6) (w 0x294e5558d249363 0x13a2550c08d0ed1 0x5ac4994ac58972 0x5ac61b4b27816a)) (q (w 0x30de65a887696df 0x12da16dc21b05b5 0x135c6484c6387b2 0x319625f84e689af) (w 0x52a648c3cf09bd 0x15cc27548a19142 0x196c33e85b106ee 0x15ce3128621115a))) (q (q (w 0x9ac474804512d5 0x325e310814a92d7 0x97410380351339 0x95a4cec1e315a6) (w 0x9ac5934cb583da 0xaa604b82a8997b 0x17f2667c42709d1 0x10742754cd1855e)) (q (w 0x345e48a8cce9a13 0x14d24dfc273137d 0x1e6c31641f983f2 0x18b602484108a6b) (w 0x1cea692c21f067d 0xadc4c34d2b829a 0x35c0fb800f045a 0x53406c837700fa))))) (q (q (q (q (w 0x10441de8a6c83ef 0xb0c172422d881e 0x7844318be5193e 0x52c01a89ae856f) (w 0xbac503865b0c42 0x347c3a9816505ca 0x1fe444280f9066e 0xadc1b1872d06ba)) (q (w 0xcdc4f38ccc866f 0x336215bc2b70466 0x327215bc2b71036 0xade15b86850232) (w 0x95c5af8239193d 0x17ac18543378586 0xba414f86848617 0x7dc1b942b7856e))) (q (q (w 0x206c26d8b5e83ef 0x327c15b82df05ba 0x218c26d8b5a90c7 0xadc16e82df1036) (w 0x218e44c83729037 0x206c10a8337067d 0xade15b82df05ba 0x27fa16ecbfd0d09)) (q (w 0x1a0c0f389190a02 0xadc16e43378436 0xb760668684856f 0x1fda40dcd2d0fd9) (w 0x1f2a44cc72b02ca 0x1f724c3c7e305ea 0x1fba5afc92118c6 0x9ac1244bfd997e)))) (q (q (q (w 0x32fe13f8ad2993f 0x19c2303c6071469 0x2632666c867015e 0xdd266cc59d065e) (w 0xf405c4897912e 0x52c19684d89a3f 0xf72196c26b19b2 0x311a66cc1190e26)) (q (w 0x6645c646078c0e 0x224e1ec8892971b 0x9ac5c181f30d0d 0xbcc5964d2d808a) (w 0x7cc33c8126965b 0x219440e8783008a 0x24c447c412780c2 0x2454274493185ea))) (q (q (w 0x25164a28c689a5f 0x335c19f80f91a89 0x34fe086813a9a67 0x3e41a384d90295) (w 0x13661358cd71a66 0x101a45ec41d1179 0x941e84d33808a 0x34cc20c896b0cde)) (q (w 0xbcc16b44198046 0xdc483832492d7 0x106452c4d4384d2 0x9ac1bb865b12aa) (w 0x351610d81428833 0x23aa52ec30514b9 0x1c3a6a3c25f04d6 0x57c0bb8b5d1676)))))) (q (q (q (q (q (w 0x12da6a5c85b0e66 0xe24c7c4b5131e 0x9e456c403982de 0xa5468882571a9b) (w 0x19ec2e08826852b 0x353e14f81b90542 0x1bfc3a4816b17f9 0x1c3438744418882)) (q (w 0xce1fa803297fb 0xfd6442826b0ffd 0x1d22599cb331069 0x19d46994b95972a) (w 0x171441446759322 0x21526a9c83b1aa3 0x156236cc6d9179e 0x2e243ac4bcf8436))) (q (q (w 0x21da5c4c7e50e66 0x32426aac7db0b8e 0x174c41e4c91897e 0x10344014d578faa) (w 0x1fac64887ee881b 0x35665ec893a9923 0x356e0fe898303a5 0x10426aec093036d)) (q (w 0x1b6a1f7c41307de 0x27145f1872106c6 0xc2c3f582eb061e 0x20a42278b908827) (w 0xd1c4a584b9097e 0xc044e287210db6 0x20a618587eb0912 0xba4209851f1145)))) (q (q (q (w 0x324c5ee80c71776 0x20e420488290df6 0x17b4150882b1076 0x11f2209c5e718a6) (w 0x20a61d88453019a 0x228e20485e71836 0x2c746248d5b05d1 0x29a44f382330542)) (q (w 0x30d63318c3497bb 0x2f7662a809517b9 0x104c2f388a31015 0x322c6a844138bda) (w 0x310441d8501155a 0x1dca451c9390542 0x285c62a84ff0e26 0x24e616f82a11276))) (q (q (w 0x20ce41d85c31065 0x24ec38988dd08f9 0x253a389c7730542 0x1c4c10c8a610482) (w 0x228c49c82c717ce 0x1c4e41782df03fa 0x20be2a682330ccd 0x1d12451c54d0ee5)) (q (w 0x1dcc62d88db17f6 0xcdc0a1826b0f52 0x200c1a388a30422 0x75418587eb106a) (w 0x104c150871305ca 0x228c33387729147 0x1c4e150871305ca 0x1c4c4f180cd0ee5))))) (q (q (q (q (w 0x21665f188588e27 0xa844f382331ab6 0xf7a451c2c303fa 0x26bc46789590a3e) (w 0x7f41638be30b12 0xe8c17488a30232 0x6ec5ee85b50c6e 0xf7e15082e50a1a)) (q (w 0x256402784370f01 0x52c5cf47819276 0x2bca46ec65b0c42 0x13e246ec8dd06e6) (w 0xd446e815f078a 0x17cc31b846707be 0x3e408c8113010e 0xbac1a388a30d5a))) (q (q (w 0x2f7416385b5064e 0xb940fe850d0376 0x1e02193c2a105d2 0x16d42f986370746) (w 0x464467851f0a9e 0x29a460b88ef14c2 0xb1c2c48be3064e 0x7f428681bb17ba)) (q (w 0x310415082e905ca 0x27fa193c2a105ca 0xf160db81bb0722 0x31821efc8e70cce) (w 0xc9c60e89ff1882 0xc9e209830b0e26 0xb9417488a314d1 0x22c447442e98542)))) (q (q (q (w 0x153e19c8c0a8827 0x19ea333c04509b1 0x1140f947138232 0xb8e6a782e28f03) (w 0x45c062818f02ad 0x285c59181ba9147 0xb92163c5c9058e 0x239c69282c7066e)) (q (w 0x6ea163c1cd0b92 0x211450b8c5508aa 0xb1e2e482c70596 0x1a8a458c3390d99) (w 0x172445889e70232 0x356428048b1908a 0x46446f810d0226 0x23be45886a30b92))) (q (q (w 0x85419b8d5b09b5 0x22c447782e913ce 0x218640b88610b92 0x85460a81e109b5) (w 0x218447382c7102e 0xf7c2e442c78b92 0x1cac08888449163 0x114127864102ca)) (q (w 0x29a418587f7064e 0x278c0ea82eb0422 0xb1c0a188e71162 0x2112163c5c910c2) (w 0xb1c3a88641822e 0xb1e2e4886114d2 0x218416383df05c9 0x20bc10f42c78b92)))))))))) (q (q (q (q (q (q (w 0x14040dd81e70a9a 0xb942e4891913fe 0x218a417c5c90d06 0x21863a387ed1036) (w 0x170c2a6c54d1249 0x21640e948b1858e 0x113c25486cc90b3 0x196c310814d006a)) (q (w 0x316c655816b06e6 0x314c422870f0ffe 0x72c188830f0612 0xb0c19c823310b2) (w 0xb7c45883df068e 0xb1c2e185c9015e 0x6d216fc82f05d6 0x209c42283098232))) (q (q (w 0xba44f182c70b86 0x1402163c5c905be 0xb7e576844f11f6 0x2542163c2c70fb9) (w 0x12a60a18d290d86 0x1b0e14583190705 0x1c6c39f81630da5 0x59c42942938526)) (q (w 0x32ac5ae85c30e56 0x57c1a08d190222 0x314c2f887dd108a 0x702417c5c90bd6) (w 0x59c3838cab1676 0x57c395885302ee 0x45c5c24859908a 0x21642e18b5d1a96)))) (q (q (q (w 0xd741af8bbb17c6 0x17ac629882f06b6 0x21143ee85c90be2 0x45c4a286cc905f) (w 0x5940bc87590dca 0x70242cc4a502be 0x286410f804d134a 0x133c63381c09163)) (q (w 0x32ac0b9885b11df 0xd8c1a2864b1162 0x2164399811106c2 0x57c2e488270ffe) (w 0x216641788450fba 0x22c465588ef1855 0xd841b18345182a 0x1f740af85c90222))) (q (q (w 0x21642e18817108a 0x2cec3514363905e 0x5940ba8cab0e0e 0x170c3fb83630e56) (w 0x20bc422815f10b2 0x1a8c2e1892486c7 0x22c610c8b2e90b3 0x2bc2361c1a50d85)) (q (w 0x68426b428d851a 0x135e6108adc8343 0x350a477c16b1659 0x3084518491982de) (w 0x25166108a7a9273 0x7e24d2c15f1a81 0x5cc69641f98a12 0x10dc024840e93ff))))) (q (q (q (q (w 0x16a62d484089463 0x2252365c0cd0d95 0xd8c1a048958436 0x170c44c4a698fba) (w 0x32ac53481111a92 0x20bc1b188451412 0x9a444b43638fba 0x46442c482f806e)) (q (w 0x226642287dd112f 0x12ca534ca970f81 0x50a356c3410d5a 0x9042b64a7b808a) (w 0x17ac44b86ac8483 0x1724422844f0b26 0x2d44429456d8fba 0x25844e9887d0ffa))) (q (q (w 0x11ac585847f1172 0x22644e784b30972 0x24f453483630ada 0x166457685010726) (w 0xb1c422844f0b26 0x2d4442d46ad8b92 0x25844e9888b0ffa 0x11ac585847f1172)) (q (w 0x22644e784b30972 0xe4c49e8a6906c6 0x164c2cc8aed0a02 0x17241638845089e) (w 0xd8e2b686ad0b86 0x15b643e85c31115 0x161a356c10b12e9 0x17443e645878cca)))) (q (q (q (w 0x1fc2c34665902a 0x201c2e788168b0f 0x214e5a9814c8ffb 0x6ea43ec9a10e75) (w 0x2d4244bcc2f022a 0x84430d489985f2 0xb1c15088f2927b 0x141e28387d4858f)) (q (w 0x1eda479cbff04b1 0x4fa4bac6fd016a 0x81c56949a19942 0x85c65a4a97957e) (w 0x114c1528596842f 0x29060fd8a4095bb 0x1eb243ec87d0ead 0x2fc43ab4987930e))) (q (q (w 0x119c2d34af18e9e 0x1d4c13986c8965b 0x30467b4b538e7e 0x2f7645c8a82970b) (w 0x1cdc33085dd1a2d 0x1a0a5f8c27306ea 0x251e0f089470406 0x20d25fdc0b5026d)) (q (w 0x22f2615c753008a 0xd643f248bd85f2 0x25ea4afc95f0e32 0x25ee61b81df1536) (w 0x1fba624c27f1a99 0x4543b444098812 0x78c13f820e98c3 0x1f3c2e6881e9917)))))) (q (q (q (q (w 0x33ce67987ca9943 0x1f5a49fc93f0f91 0x32c267bc86b0b8e 0x349a1dfc921077e) (w 0x345e46c85070306 0x32c41d384971119 0x32e43e84d199242 0x2e9c3068b649973)) (q (w 0x13a468b860d82e6 0x107420289550cfa 0x33b43ee88850ffe 0x13a430685069a4b) (w 0x107420289550cfa 0x34942e387df0f96 0x2e9a306cced0fba 0x24840af81731432))) (q (q (w 0xdd42ef85789a4b 0x1e7c27d851b048e 0x1a344b8888f079a 0x19f4340866312aa) (w 0x10746928b830d0e 0x12e43f287df0f96 0x522694c0350fba 0x42c1bb8ba705a2)) (q (w 0x146c25b824701f2 0xf343cf84fb0b12 0x18ac4aa868d111e 0x2e0c343867d0cc6) (w 0x171c44287ff1a4a 0x1f7449084b91a52 0x2c2c6aa4589806a 0x33b4270860d0b12)))) (q (q (w 0x32c42df85eb0bd2 0xe5c49085e70972 0x34641d0839f073a 0xe8624b8cb9077e) (w 0x13ec2c58a270a35 0x1a3444783cd0f3e 0x3494274867d12aa 0x171c44287ff083a)) (w 0x179c25c8cb11a52 0x162601a830b0fba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(4,1026919682631073939),(6,9799073808),(14,62871485144761566481203340),(17,8377647825138995449960361045000223),(19,16616688715103144019930474951534026758),(20,129207784546474),(24,111611974123661),(25,111611974221965),(28,34155069282443883503075345),(48,16241279009),(55,53199082463666751791022216),(56,62871669612204502599975048),(62,708186330525489717430808944659),(65,282270278373146871828672757766),(92,117570471175457090184601610),(93,59822521789457141373682874577469112358),(117,945857636842258569),(123,1058448728514699406),(130,1825580289944514897476308764278790),(141,878304192523108507),(147,329429887464653593155921912945421123444767),(149,40212879281571180919325734689263722610),(150,133605495619790),(153,547232368480420023590592848008),(155,195611453197918226425913270294),(161,1425454),(169,85222285762590),(170,720663361889706126),(173,96718677764131256539545629),(176,864778000343957537),(189,1008893188419747873),(192,1008893188151312417),(198,1013412731167154326),(207,20605346391834527115220600851666583610),(208,8301958157414907936913),(218,13020487826),(219,13020520594),(220,13020586130),(221,1859730),(223,14905419600110310195234),(224,13020504210),(225,13020536978),(226,13020602514),(233,1026919682631098536),(244,1040455772025569454),(245,1035943376841859225),(246,126456052383911),(247,126456052433063),(249,71946493676246668789299004826024402958),(250,96718234826095207838384153),(251,239478555724302879372056982676053456799775627191435274),(252,277330306866150144393750085666),(265,10994736881380184383498),(267,71032878224385271357874344),(270,102266259734699),(271,128654538801323),(272,1053944579131490446),(273,128655344124075),(278,8412710712440176369806),(283,1094503917571096749),(285,657604714795638809),(286,129206173704365),(288,130307833036989),(289,8707655931444491026493),(291,3288653839),(326,8892371075658583056529),(329,864778000343892001),(330,596756014607177867081553363110),(339,837769598330101906),(340,1089987120515678387),(341,8929151952371149299727),(345,869282149592932502),(347,1080966727188471920),(351,116560246309013),(354,534854175943384603354314457224),(355,133606368034999),(365,792352656692724705340707766304),(366,131953677492336),(367,8966171582544116768918),(369,102816686727334),(372,1094477526070411414),(382,11806479223652350337056),(385,8670987649120252543122),(388,986394983572758683),(389,1581239),(390,10671546392),(400,1116998273120780440),(401,5030515483387007369400132094394520),(402,11806208971939372072977),(403,133603213631566),(406,279794096099992167325771186190),(409,1058466323519627465),(410,16242229475),(411,73449143452635238231269527),(414,133606300934298),(422,29319845686888028321480733),(424,7084252354570109820987),(433,1917106),(436,11142342353119804121105),(448,120411020255379),(458,14794739153262386675778),(464,75263786659743282387943479),(468,1058466873409683661),(473,8264961087019841667105),(477,118761350373577),(479,15638012090),(481,990912328102273183),(482,1094477526070550674),(483,133605361328329),(488,12175328519691929477130),(493,119860593524939),(494,1053962723422486682),(495,1094478076094898327),(496,128657491869899),(497,1117026313418997970),(503,113813212414094),(505,8670987648569691291822),(506,1080969472007086127),(508,8670987648019868377263),(512,1589814654229102662),(516,9150621011632421527616),(518,13960241230),(521,299616552525263421529146122272),(524,1260136398395972121675823779675341625254739999),(532,8412728724089973891266),(534,8412670175645416308881),(535,113811198828690),(536,132505044336841),(538,8892344068353730928655),(542,8892357580805304238225),(544,1008911880251703329),(545,1058472916629209118),(546,72543814313632103021019278),(555,127008090218646),(560,9150593983438795243670),(566,310374242490502703344517289643383903584392),(567,36558171682005433899783182154179158156),(578,12987052816778052313120),(591,8412728726838417309849),(593,554655172496268449266531500182),(595,1069686582993772866731728175118),(596,4868209155163492134113735046586382),(598,133055739748507),(608,3579078221848289452046),(609,123159933321309),(610,123315045737123898500644930),(619,14497136807),(620,463043376060961994285355622414),(621,873798944970596518),(622,34156139337730741036646417),(623,3579082724901046706193),(631,8302021236947219071126),(635,12215115830),(638,194621209395299),(640,15705358563),(641,133056142303399),(642,16242262243),(643,8265006138415116664865),(645,4316799350066922192914),(647,96768432914478),(648,16376553667),(664,13208413748962376736809),(665,13577348635934796931113),(666,581900735316453022437379367069),(667,14757953769650516557876),(668,1121528813870399654),(669,1094507216374653129),(673,1117024664621465750),(674,1080992019110232232),(675,1117020816129196200),(676,1117024664621220008),(678,842273747041968252),(679,66195846811884692344004763),(688,1080992567254687822),(692,1982682),(693,8892375592454766067885),(694,16644915320),(695,131957301805228),(697,710614156725252678529719926816),(698,309521583996816496009782427728),(703,129207784317098),(707,289708195437664667597495754773),(708,2776776290660341468177219837735402054980517903),(711,31131869222130632009891854),(714,102816485187731),(717,73450729886136926427529384),(718,14508844018487257410519054),(719,1062978718233125037),(721,136355885498585),(722,136355885498548),(723,136355885252788),(724,126456119107681),(725,7969939295831846011032),(731,9187573038877945249942),(740,1982698),(746,8634062628076712550547),(748,37783396393906147640672288),(753,7627097172625338603273428251639856),(754,1089933789302071357),(762,14351864145614343323654),(763,1008926723725811808),(764,14499438098204019736582),(765,14315123789751604543522),(766,2312442300355490579888528234397714),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3449143),(771,279807093454649707523289243680),(772,3514655),(773,3547439),(774,39881383613677464706254135998231920654),(776,3481873),(777,3514641),(778,3449113),(779,3514649),(780,3547417),(781,14206428078128464511811598),(782,3416349),(783,3547421),(784,3383583),(788,8265118726203019632697),(789,3547423),(790,936862535235395729),(791,14647165183078376472610),(792,15053101673180065120314),(793,14315123807345938333762),(794,3187043),(795,136355885252793),(796,3186987),(798,2150098843603310626698782281187334),(799,3350827),(800,128655411110043),(802,3481903),(804,34155991687194967395319822),(805,98967590600828),(806,1728691),(807,3383607),(808,1400655222267117600),(811,3547447),(812,1196099),(817,3547457),(818,15704997955),(819,463043376061025054576750100511),(820,10604396574),(821,15436234854),(822,15052993570294320398402),(824,1040456872140914830),(826,23879015370789649801011222),(827,3514703),(829,16241541234),(833,1094477526137757862),(834,16107323504),(836,10470178844),(838,3383655),(839,2941263),(840,3481959),(843,53199119357155448965939336),(845,16644194424),(848,299615645646426766220542205984),(849,15704670314),(850,837771247731761298),(852,1094498968963309715),(853,8412701705241055789210),(854,986375740105891990),(856,36573843403009611417452576),(857,7158178970498392891547),(858,29319845686895725909377038),(860,871584749101432061770966245408),(861,102266997989527),(862,8966171568800825458842),(863,11806208973589243494429),(864,2454431560583041301546289728946210),(865,869298093518168209),(869,1035941176275222675),(870,1053945129088696474),(876,1080987069696835665),(877,8965991421517195829405),(879,1121523314097250473),(881,7084391984856363180065),(886,10201743384),(887,8855495625551522644155),(902,133051108532248),(905,1089991518897528946),(906,1058452027854921882),(920,9150404801458388541468),(923,34156139261156903793066016),(924,120960977158219),(941,102815008792729),(942,14295441555),(944,12215009334),(946,12483444794),(948,12886097984),(950,96718529974000387191210001),(951,873804443132616861),(953,13825622094),(954,564566551271195428713596698780),(955,14630928474),(956,15033581664),(957,133605831123122),(958,24181431311140196295327758),(959,23879015370781403396653070),(960,71946493708433412669367604883407241247),(962,29319845686869884500394006),(963,123617277192009961460531234),(965,842261101920067731),(967,932347937874485393),(970,15369625702),(971,1026942225169916054),(972,1040451924406165709),(973,8412710713539151020189),(974,63474139989883294159470606),(975,1080993118353596618),(976,8560329705972183711912),(977,1058466323519676623),(978,124806851977367),(980,19647258394225192691089440),(981,12323397862743259406350),(1001,136905438937200),(1006,1917114),(1022,15705260227),(1029,1835104),(1031,1042418959786412277015595376678),(1033,1094481374428455071),(1037,8043645194137707954209),(1044,1094501716937072787),(1047,19647258389713345988214801),(1049,15705161806),(1055,136905438937184),(1058,1917146),(1063,1008905284121591904),(1065,279803768244540444497489870862),(1068,1917074),(1071,127558852665510),(1072,4422040710329475402731867395538966),(1073,19647258430245742634549270),(1076,1116991675178483832),(1080,8855473083357954695207),(1082,9150621011629736509529),(1084,131957100331120),(1085,1040455772025577647),(1086,9150449851754554531870),(1094,133605361385670),(1095,12322934001327489499206),(1096,1026942225639678146),(1097,1058466322848489614),(1098,8670987630975357657242),(1099,8966144565347150454934),(1100,299616551934913580619228512281),(1101,123314123386405014953541657),(1102,133053859905632),(1103,9150621011627119288416),(1104,19647110820264355939172366),(1105,986391133402898577),(1106,9150666047626010296409),(1107,8966176086144348250259),(1108,1058459725644046478),(1109,10551974489564368805902),(1110,3449209),(1111,36573843362462369485094944),(1112,1085496717980688557),(1113,3088753),(1114,8523422702080093708430),(1115,1094503917571219657),(1116,1026940025743884441),(1117,3383599),(1118,299615645461932311582196629529),(1119,36574286124865180886564896),(1120,869297544366366874),(1121,2892063),(1122,105563787812928),(1123,8966198612941531087050),(1124,36574286196931022469922886),(1125,8966198612939047895223),(1126,11437445227251558137903),(1127,8966153550553756844182),(1128,1058466873409683663),(1129,614091710584585833374241325254),(1130,133605428519114),(1131,1085496717980852429),(1132,12483493912),(1133,1094475876802961555),(1134,539799891397208676114737872910),(1135,133605830647955),(1136,1058448728514674830),(1137,11142297321521979711530),(1138,1094477526137757846),(1139,1094478076094898346),(1140,11806425149669892284448),(1141,96768164479022),(1142,8855301932278463569979),(1143,2398324453952106733582),(1144,8670739917045080899614),(1145,8855495625549576224910),(1146,1008911880251637793),(1147,133603683426483),(1148,11437526296992653131814),(1149,1040456322586566806),(1150,8966135553747701907510),(1151,8929070911222122463402),(1152,810742502202245148),(1153,8855495625552529318092),(1154,7490080713748104462364),(1155,1445681871819423758),(1156,14508844000472858901004302),(1157,1044962122311065775),(1158,19647258394216945615552526),(1159,106113543651481),(1160,87971601784974),(1161,1094503917571096746),(1162,3514721),(1163,279803768724178326555694850080),(1164,2398328957002448101393),(1165,24181431311148993462222862),(1166,128655343992862),(1167,86322065391674),(1168,1786042),(1169,87421711761561),(1170,1196156),(1171,127007553347786),(1172,15100510272),(1173,869297544366383261),(1174,14765744323),(1175,36574286084320138514333728),(1176,36572404367797585294180384),(1177,19647073926779507122053142),(1178,986375740105826446),(1179,2547999),(1180,1035946675645563080),(1181,1040432131183337622),(1182,51683312953622706023219214),(1183,12483739702),(1184,14631256189),(1185,12282151058),(1186,15503917263),(1187,8966176068551893704873),(1188,1597590),(1189,4464548965583463874585),(1190,1062978718233223343),(1191,1094504467595583658),(1192,19647258394225192422604814),(1193,120407261962387),(1194,3383631),(1195,124807120396443),(1196,1094503917571162290),(1197,14497136663),(1198,1040432130981970062),(1199,102265050898493),(1200,1121521666105114818),(1201,14630977560),(1202,19647110820264355939139598),(1203,1094495670428213395),(1204,106664104779927),(1205,11437274089914821189654),(1206,68915671633582329186009230),(1207,842274297670213779),(1208,3481969),(1209,129206173802669),(1210,8043600154838469697559),(1211,1116998273120780461),(1212,14497112214),(1213,1035947773276839975),(1214,103366643761203),(1215,767579650770084912868771586086),(1216,819708462857895969),(1217,102816753819802),(1218,16624574905800796888285198),(1219,9150449853955188408377),(1220,13872496542762679066649),(1221,55616786528941771532173456),(1222,19647258394225192691040270),(1223,8265127745504016564378),(1224,10551893420373096783894),(1225,8929070911221921120426),(1226,1058469622188753101),(1227,13872496542762075086873),(1228,87421510336535),(1229,13208332681418425950255),(1230,100953829121806994521063503),(1231,1058448728581857422),(1232,544751652587908354480348020884),(1233,120410080764051),(1234,6899798441680232259617),(1235,279794095952431733781381193750),(1236,19647258430258388293386262),(1237,8412661165696778182803),(1238,990912328639144083),(1239,103915594293390),(1240,1089975025887764631),(1241,14698438810),(1242,118761148981398),(1243,123708951306390),(1244,133605361270938),(1245,13577366650333239574576),(1246,3449191),(1247,111225787599529899735916561),(1248,71032804631087402815340698),(1249,8412728729038447247554),(1250,4612122915974116999197),(1251,1026942225169875094),(1252,123705729687694),(1253,133605159592083),(1254,14094508182),(1255,120410617782426),(1256,8855301946026721869968),(1257,1026944424662892738),(1258,1116998273120706712),(1259,133056007389296),(1260,1693488158186733624),(1261,127008090243279),(1262,1035928531555958934),(1263,118761349963929),(1264,74962366992199753001500882),(1265,1094477526070509718),(1266,100617260679225),(1267,1094477526070542490),(1268,3023201),(1269,133605361385622),(1270,1094504467595583690),(1271,1094498968963555482),(1272,1013412731167121555),(1273,1058466322915647686),(1274,1013430326775750810),(1275,127008090169494),(1276,8929237537256743903281),(1277,66796730598392923030765590),(1278,1080992019110232231),(1279,18777373921610477701906416211834716191),(1280,133605831155925),(1281,4612122915974116933661),(1282,16926990841650492131688462),(1283,11806479192865420607517),(1284,986391685037965471),(1285,8670992143371883397274),(1286,134702725243050),(1287,279803768576604364068803043350),(1288,10551974491763392094230),(1289,127007687565462),(1290,932332544308986001),(1291,1099011914909311159),(1292,986376289995956366),(1293,1085496717980950733),(1294,2292152473388800892537029227970585),(1295,1058470170803519662),(1296,1085494518957400233),(1297,122408351372412926619615298),(1298,8486326528306452881555),(1300,117269494144196338226946082),(1301,70124486732194071539032209),(1302,9150666051479267508390),(1303,842273746773524627),(1304,1013423729169129617),(1305,1589788262728417294),(1306,111225344855148633803726895),(1307,14094090329),(1308,8486331036855090659496),(1309,864776896872423488),(1310,2515308503280075497729613917339700),(1311,13208413754460270772294),(1312,100617193595030),(1313,7121285486749087408281),(1314,116010826260627),(1315,702641812728717345),(1316,136905641050262),(1317,136355885252797),(1318,1855536378965262368),(1319,14093443095),(1320,54408192786748712834834463),(1321,1116998272919207993),(1322,8929066404872709161106),(1323,102816619479187),(1324,12322785372643577421855),(1325,1117024664621359281),(1326,842273747780182166),(1327,299615645461932312131952443417),(1328,8966176069101918019757),(1329,119859653353536),(1330,10551785325185745502233),(1331,71032804604059206437519502),(1332,15704965174),(1333,8412701696994047139994),(1334,1026942225639629000),(1335,133605159788691),(1336,136905506963669),(1337,1094495119531794579),(1338,1058460275534569670),(1339,851282596369686674),(1340,1094477525197996179),(1341,95662813470735),(1342,127007485812883),(1343,9150666051479267909830),(1344,279803768724178326555627741209),(1345,7969714102104837218440),(1346,106664977424530),(1347,1089995918286594247),(1348,1094495120471482569),(1349,118761350357193),(1350,16926990841650492131713038),(1351,869296444452053046),(1352,2150183023526277184971203076702218),(1353,87421443301430),(1354,819742553893199926),(1355,1040455770481967273),(1356,12214755382),(1357,12214558774),(1358,14631223350),(1359,8412728729037172129949),(1360,105563519377472),(1361,123708346933398),(1362,122105197422654854925770786),(1363,8707921672962785788108),(1364,986403780672577695),(1365,1116992773347090489),(1366,1058448728716075162),(1367,102816485294234),(1368,819754099772031030),(1369,1085481321395208337),(1370,1058449279075868826),(1371,1094503917571219669),(1372,986375739837407374),(1373,124807925784691),(1374,120960977551507),(1375,1044962122311000233),(1376,12214255646),(1377,1932165742687092768),(1378,1585388571379499040),(1379,1094478076094881962),(1380,1058470170803527855),(1381,8264961087019103297561),(1382,1094478076094660755),(1383,7121294492848293650486),(1384,8117414157133615882380),(1385,1040428282691272873),(1386,103366643761299),(1387,100065961238582),(1388,1026919683100868776),(1389,102266662387880),(1390,133605830910099),(1391,13020586135),(1392,864795044317855900),(1393,864795044317896860),(1394,8966135548799832473746),(1395,1121496924475826326),(1396,126457931743382),(1397,1035948324644380819),(1398,133605831172274),(1399,8966135553747634798738),(1400,931005871429635980159749652510),(1401,14631305280),(1402,106664373141646),(1403,16443449524),(1404,119857438974042),(1405,12986944727088460570656),(1406,131957301944492),(1407,102815075917971),(1408,65288783422205408773832849),(1409,87421376192536),(1410,127008761307302),(1411,1612398074918617126),(1412,13893132430),(1413,73450766964291902237212876),(1414,1040455772629549230),(1415,8338914723445974646890),(1416,8855495625550381531290),(1417,8523422703179470684310),(1418,121510330286227),(1419,74962256293718161173700783),(1420,106664977424550),(1421,8486511180284925698087),(1422,134156727279763),(1423,109963310661769),(1424,927844338112880718),(1425,1099011912359174291),(1426,134156727894235),(1427,2398324453952576544793),(1428,8855274911783164182555),(1429,12987070831177165439005),(1430,136355885293748),(1431,1085496717980573866),(1432,12322934001327489499150),(1433,8855365002462174257199),(1434,7600923336362504347663),(1435,8929021365024385925136),(1436,986391134678106271),(1437,986376289995923603),(1438,873795096478564498),(1439,1013430876397371545),(1440,16644522104),(1441,837768498281513018),(1442,133053859905648),(1443,7158183480145401471149),(1444,465521978694990563564387024926),(1445,810742502202261534),(1446,864790096045736000),(1447,1117026313418776754),(1448,36574286124867380446691360),(1449,8855301933380122583070),(1450,8966144560946687983763),(1451,1094503917571063974),(1452,1094503917638443174),(1453,102816753819818),(1454,1008893188419584033),(1455,115462613975194),(1456,127008760971335),(1457,842269349196808334),(1458,131957167505554),(1459,119857237205085),(1460,9150566928848098377817),(1461,87971601817747),(1462,1094501167113879699),(1463,2398346975798534291481),(1464,12282224786),(1465,62266837853094003285901456),(1466,7158183480144327598234),(1467,121510666248348),(1468,986399381686542483),(1469,7969939295830436675730),(1470,792729752289034270),(1471,8412728724089973784721),(1472,1085496717980590253),(1473,12987016787981905813536),(1474,6789108968389117878408),(1475,8265010643666361106462),(1476,86445059002895917297958926),(1477,111225640025577860217970735),(1478,65289410557456870878118033),(1479,65289410719586457463455889),(1480,990912328639144093),(1481,1117024664621359272),(1482,1008926173902381086),(1483,1085496716705767622),(1484,614090803558139179633424580776),(1485,5030631863957386563715866889134251),(1486,1094503917570736158),(1487,14631026718),(1488,119861063303371),(1489,1058466322915647630),(1490,1013423729169260689),(1491,12483543070),(1492,14496784531),(1493,842260551761551505),(1494,12483428368),(1495,8671010152272834715817),(1496,128104850071694),(1497,109412682432649),(1498,7121262966551994310710),(1499,8412728729038447386818),(1500,7600878300365559554063),(1501,1117026313418735794),(1502,564568668109027014758045581457),(1503,1058472920723620047),(1504,8965982411568625025088),(1505,100616052662429),(1506,8965982411567752536128),(1507,7084252339176946802713),(1508,106113476067358),(1509,68916852234211894783967389),(1510,1117019159747502185),(1511,1062978719843836079),(1512,1080993118353195178),(1513,8412526041763293757582),(1514,8412584591307564245134),(1515,986394433817034909),(1516,981871590655615127),(1517,1058442681200779430),(1518,564562320288991114303527608456),(1519,9150679559526753444023),(1520,1089955232597557302),(1521,124806650757288),(1522,8412557571359201657000),(1523,1026919682631073959),(1524,8929151952371149840465),(1525,986404327475003422),(1526,8412728727938801459403),(1527,7121285486748886106257),(1528,309519165554777856006963855377),(1529,8670843516337842946223),(1530,8855495604659660652719),(1531,990912328102273181),(1532,68915671624569631903293594),(1533,195611453197918226425913270297),(1534,16241590296),(1535,1080993118353236138),(1536,120410617364555),(1537,1040432681274720431),(1538,13208413754460270772262),(1539,133051511185438),(1540,8375664084311025746090),(1541,66195846802871445708161179),(1542,133605361385543),(1543,133057081180274),(1544,19647258430254539801411598),(1545,810742502202212376),(1546,1053941280395296874),(1547,846779546028318867),(1548,564566551012904980684949651611),(1549,1117026310801514642),(1550,15235211415),(1551,8486430115490425069607),(1552,1769667),(1553,8855495625552529318035),(1554,15704998003),(1555,1089970077414260850),(1556,69518842685763405895426071),(1557,8855364983772758269967),(1558,38219483530618670629929661365341126678),(1559,1094500068474699926),(1560,2398328957001978265617),(1561,279803768724178316658479456278),(1562,15975173134796753993745),(1563,15436824678),(1564,118761350250675),(1565,15705309280),(1566,15034171488),(1567,1099011915513651410),(1568,1094498966815842487),(1569,986394431937814670),(1570,1121529911972405426),(1571,11806425149670160719904),(1572,8892357563211104788655),(1573,106664104763543),(1574,23878056036510077672480790),(1575,119859250855952),(1576,9150458864453045969042),(1577,16644989123),(1578,1099011913835569335),(1579,14496981139),(1580,10551749296938616569873),(1581,873798944500736151),(1582,1094498968963342483),(1583,842260552030011537),(1584,986393882181984320),(1585,1058466323049865370),(1586,12987070831177367224352),(1587,1094495670428459155),(1588,788217906391629969),(1589,106390084321065885076029457),(1590,1058466873409659027),(1591,12323339334091253866510),(1592,1094495118525022355),(1593,1085496716705767594),(1594,1825580289944846965891783660331014),(1595,7158183480144327598237),(1596,7084391996402779259034),(1597,8892357563211104788625),(1598,57128054056024804384047118),(1599,279807093454708262015361998880),(1600,981863890114289680),(1601,96722920708922994317451296),(1602,133056611459186),(1603,1089958531266961522),(1604,15571148995),(1605,72846340961464289745772680),(1606,8928926761944420720733),(1607,16107651184),(1608,4543769840547211261093262703976465),(1609,133602945179801),(1610,2914887322415409610766),(1611,1860004240370647054),(1612,16108044400),(1613,1094478076094881946),(1614,16107913328),(1615,11142342363015744405542),(1616,16241942714),(1617,65288783422209257534333078),(1618,1008911880251736097),(1619,1026919682966642856),(1620,8929151952371149709393),(1621,15704768542),(1622,16241868914),(1623,1982523),(1624,1982650),(1625,14630912016),(1626,8486322025807343861928),(1627,8855148809893817745441),(1628,13825949774),(1629,9150688571675958173881),(1630,34154552728566677006180377),(1631,1085494515534741673),(1632,711652310518341665),(1633,16107069552),(1634,711654513232846881),(1635,8929093430319905046642),(1636,9150422813660022513722),(1637,1116976278793887833),(1638,8929264576998329434135),(1639,12987016787981905428497),(1640,2312442301262406305528384630046738),(1641,8855504637700055998634),(1642,106665178751155),(1643,463043377573595008880301309966),(1644,8634062628076712738963),(1645,127005942538415),(1646,1089992070801211506),(1647,102815008776220),(1648,120960977428627),(1649,98967590600819),(1650,8929093428119875035250),(1651,4929207435027467398317500259696834),(1652,1094500068473659415),(1653,119859653853248),(1654,15033909344),(1655,131953878524016),(1656,133051175854194),(1657,133053793386560),(1658,14631256210),(1659,1523813),(1660,120408805466267),(1661,56825306493165181198278796),(1662,842273747041992851),(1663,8670811988390866796691),(1664,864777999672418337),(1665,7084391984306607366177),(1666,34154552733070276633559054),(1667,16644784248),(1668,12987016787981637378080),(1669,8670987630975894544538),(1670,136355750887570),(1671,1196123),(1672,1085468127255675049),(1673,7416487435122425118868),(1674,60148524160373325248086104),(1675,8265006138415116984353),(1676,136902688063559),(1677,9150666051479267721362),(1678,1053962723153625235),(1679,963141229284181177200663519247),(1680,460562359745172693794660237361),(1681,133603750527158),(1683,12885426235),(1685,86444911428887246354432014),(1687,1932097572630560800),(1688,878307482668359705),(1689,12322780866295170981919),(1690,8265123235304366096417),(1691,136901480038553),(1692,279803768724178321057532600345),(1693,16926990787607296603275286),(1694,11806425149670160793647),(1695,56826413324833400558870668),(1698,129205167022126),(1699,747675611052908593),(1700,864776898683871263),(1703,12550856883),(1705,14631419982),(1706,15436562534),(1707,123159933567072),(1710,106664641781915)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576201,get4 s2576201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x355427f86a91509 0x125c2df860d0b12 0x12e46588ced09c2 0xe5c3ee89210bce) (w 0xefc68c839f073a 0xe8449f830b1972 0xefe1998a888743 0x248465885e90742)) (q (w 0x2c6415343a18fba 0x15144fe80930392 0x113423585bf0b26 0x1e6c27f83a5131e) (w 0xf643cf83930a1a 0x26e44b48478854f 0xa9c1fd855b089e 0xa9e1ec879f0726))) (q (q (w 0x2e9c6628a3309cd 0x26e407c8b65022a 0x224411680350936 0x14343cd82a708fe) (w 0x32c41ec879f0726 0x1f7449085e70972 0xd32153cced0742 0x17ea2a2c7ff07ea)) (q (w 0x49403d85f5056a 0x3fc0a4803d0086 0x209467b8ba71712 0x1ee2e387330f12) (w 0x24fa15acab916c9 0xad446c82f31026 0xdcc03d82b5808e 0x1b94331862b0c3e)))) (q (q (q (w 0x9cc138826f0d0e 0x257c1a681431706 0x17ac3ff854502fa 0x209c436879b0e66) (w 0x248425c8cb10b8e 0x323c20e83a10fba 0xa9c65c8ced0bce 0x50c15a86d080f7)) (q (w 0x17ac3e5815b17e2 0x323c3ee89211962 0x15e215ac7e50f9e 0xad21a6c56304c6) (w 0x1a1c3318719083a 0x1f2a15acc8f1706 0x158e50385458bd6 0x198c38c87e5056a))) (q (q (w 0xad66478b830d0e 0xad615a895f0a89 0x2e42ff80430299 0x52a07dc0fd01f6) (w 0x17ec07d87851a3e 0x24fa07dc2ed037e 0x9c413780fb1196 0x1f2c4af837506e6)) (q (w 0x18ac15a8ba70bd6 0x32c45c186870cc6 0x323c20e8cf70fba 0x1d8c3e78cb919da) (w 0x151207dc7190f9a 0x1e6c38c80fb02fa 0xa9c03d87cf0fb2 0x24842f384b919da))))) (q (q (q (q (w 0x171c3e7407b8742 0x1aec4e340fb904e 0x1384226846b0b26 0x270c03d879b1962) (w 0x9be436892101f6 0x2d9404680930b6d 0x1ffa153c44f1372 0xc6c46c42b58bd6)) (q (w 0x9bc1eb82a68a8b 0x248465889c300f6 0x21b407d85e70fba 0x374356426f8b8e) (w 0x304401a86968b13 0x162409d83470472 0x31a40a1826b03be 0x24fc08580170056))) (q (q (w 0xc5c5d386e50c96 0x5cc0c2831d0626 0x57c2f587ff1a2e 0x33b41758c8f1242) (w 0x11c0a58ba68b6f 0xc4c46c45bf806a 0x2e42ff893f0162 0x52c3c2803d0086)) (q (w 0x2c449a8ba68163 0x6fc2fd86e50b7e 0xd241a5827304e2 0xdcc1bb8143065e) (w 0x209467b8921122e 0x107417585c70f12 0x2e0c343862b0cc6 0x171c64785b7056a)))) (q (q (q (w 0xb4c49f40b199da 0x19e435482910cae 0x75444781b50b2e 0x34645ac83cd0956) (w 0x355429f84ff118e 0x32c467684e10162 0x323c3ee89210972 0xe7c1ce80fb0bce)) (q (w 0x32e413783a105d6 0x6fe60689208163 0x9bc1df85e90161 0x2c63ee89211962) (w 0x24845af845516c9 0x6fa137c0fb0fba 0x19f44aa8405092e 0x9bc65c841d1706))) (q (q (w 0x6fe6478cb1006a 0x198c1bb8d211431 0x310c3e58b830d0e 0x9c444987d084e3) (w 0x12e43cd810b037e 0x179c64787dd1242 0x33b405887d901f6 0x158a0dfc07b05d6)) (q (w 0x2e0c138c6870cc6 0x2d92139c7e51972 0x32c4139826f022a 0x3ec64787dd1242) (w 0x179c25c81bf0e32 0x1ec1758ced0162 0x9be2a287ca837f 0x1d92139c17d02ee)))))) (q (q (q (q (q (w 0x5c2c480ef017a 0x345c0c284a10da2 0x1c643cd85eb0f96 0x24840df815f04e6) (w 0x33b405887d901f6 0x5b413741bf80f6 0x3004429426f82e6 0x12945448cb9123e)) (q (w 0x125c6588921089e 0x32c422789c7015e 0x2e9c13785e7191e 0x134c676807b037e) (w 0x2c43ec80fb0f36 0x4143c242739242 0x107401e804300f2 0x271c65c8765015e))) (q (q (w 0x32c424b844f1512 0x179c64784a50972 0x2e9c13787cd0ec6 0x484676807b037e) (w 0x1f6407d879b09a6 0x10e13989210162 0x13a43e884151745 0xf6415341219706)) (q (w 0x32c433e8b830fa2 0x323c3ee89210972 0x2e9c13780fb0bce 0x2c4676807b037e) (w 0x52c674814c84e7 0x9bc3ec89211962 0x33b403d81bf174e 0x9ce13986210162)))) (q (q (q (w 0x9cc01a82710241 0x2e9c13780430e32 0x33b403d82eb037e 0x323c3ee89210972) (w 0x17a405887e50bce 0x1ee20e87de8087 0x7440e581cf15b5 0x23541eb89608163)) (q (w 0x1f7449080431962 0x165a058c0b101f6 0x12cc56f808d0376 0x2c4090c44f08f2) (w 0x32c4021892101f6 0x2c62e387328087 0x106c26241bf8e32 0x196a137c4e709d6))) (q (q (w 0x1d5a011c3750046 0x239a138c6e90602 0x9f45a54273843e 0x302c53c42a784ee) (w 0x1704478875516fa 0x9143ac8b9f1956 0xad619482a70e86 0xd262f88b870d85)) (q (w 0x1d24220835f1989 0x5841b082b48697 0x15a21a5c34b0be2 0xa9c088833f0536) (w 0x32ac4788bf3156a 0xd2c1948743048a 0x5846628bc88697 0xc545a4434b8696))))) (q (q (q (q (w 0xd745a543a18706 0xa041a483a106b6 0xf742e08bea8503 0x1d0c2e287470a9e) (w 0x164c60343498eb2 0x23c45568b3d012a 0xca43a182450692 0xcc03943498eb2)) (q (w 0xd2421b8ba50096 0xad40e682bd0596 0x57c1a58281194a 0x1d0c5f98caa8067) (w 0xa062f68752839b 0x301a019c0330399 0x32ac478833f0536 0xa9c19482450eb2))) (q (q (w 0x164c04a8668839b 0x2ab43ac85c10eaa 0x73415e82cb1956 0x34fa019c033054e) (w 0x14042cb41cd8142 0xa9e15184531052 0x1fa215ac29106c5 0x1b3a1a4c71f02ca)) (q (w 0x1cb21a5c7af02de 0x21f21d0c75302ca 0x15e21dfc73102ca 0x8d4473440584d6) (w 0x17742744235847e 0x19844b889150af2 0x4b211fc3770cbe 0xe3c2ae441b9372)))) (q (q (q (w 0x12ae10d84a18726 0xa6c1b144c585b6 0x48c02e453f8b92 0x109c3098915199e) (w 0xa8c046893a8247 0x158e27f88de8a8b 0x1626224848f08f1 0xe6c3bd8a011871)) (q (w 0x5f437a45b78892 0x1c920bec6e70dfe 0xccc1d245bf82ea 0x17043ff43338f46) (w 0x231461745f58ff6 0x1f2a2ffcc610fe6 0x23dc556460d9a4e 0x1da408c860c8c27))) (q (q (w 0x154309860c8c3f 0x17fc227861f18c6 0xd6c64d45ff8fd2 0x1a5e1ad8ac68c3f) (w 0x29fa1a5c34b0e75 0xe92290c5210b72 0x1fda2dccab7116e 0xa8c26d46ad8b86)) (q (w 0x41c46281568d77 0xdc0f941078ed2 0x20743aa86e10da3 0x1b4613486d08dcb) (w 0xb8a22ec45d01dd 0xb1c2b447318b76 0x1e8e1ff8326858f 0xddc1b9825f0485))))))) (q (q (q (q (q (q (w 0x1176231845c8487 0xffc2e483270fb9 0xd8c15087dc8fb3 0x170449248138b92) (w 0x6ec08c8cfc9053 0x11440db487d8aba 0xf6443e89b3096e 0x21f63d185c90ad2)) (q (w 0x21f408c88290e25 0x32c43d1c7a30ad2 0x164c65d82e490fb 0x1e8c442c04308aa) (w 0x248443e82a306c6 0x314c0db48938f46 0x1e8c021887d1126 0x1d942e88b0e90fb))) (q (q (w 0xd8a2e8ccf50376 0x21f42e882a3110a 0x1a5428d45d18f46 0x22163d1892090fb) (w 0x32c43d185d11241 0x23463145d18f46 0x171c49248938122 0x221444987a30eca)) (q (w 0x1c9a2e8c7d90ba2 0x1d363f9874d02ca 0x162440d85cb00c1 0x10fc21d83a5088e) (w 0x31c23c82931292 0x1d340b08ca5092a 0x171440d443b8616 0x13e406389491386)))) (q (q (q (w 0x125421d8d490e9a 0xc2c652815f02c2 0xebc57582c4887f 0x10fc1d583c116ee) (w 0x125427c847908be 0x57c21d80c71546 0xb161858161194a 0x10ee3b481650d11)) (q (w 0xbac1df88db1835 0xefe65285e902c2 0x257c0a1825f168d 0xdcc6418377068e) (w 0x117e2e0872e887f 0x57c0c1878b02f9 0x335c04b879c8f17 0x50c390826b083a))) (q (q (w 0x57425180350092 0x1cb457f81ab0196 0x1c6c3c58cdf0bce 0x128e2f485eb0e4a) (w 0x31e40798d13163d 0x11ec4ef8c570116 0x2f45d585eb0936 0x2c438c8cdf0946)) (q (w 0x12e46708b6681e7 0x1caa251c5e90e4a 0x311c2e18143155a 0x179c3968341068e) (w 0x1e762f5871b0e66 0x198c3ce88f708bd 0x1c7c25184e90d0e 0x17a465287330e4a))))) (q (q (q (q (w 0x2c438c80f30bd6 0x2ab45708ab481e7 0x1c8c4828a7288bf 0x170c2e085c50e5e) (w 0x17a439280f3083a 0x1c6439985e70e5a 0x171439940f38162 0x1c6407981190e46)) (q (w 0x170c48240b18162 0x2c434440f38b8a 0x97c135850e8163 0x143e2e1872a8947) (w 0x11c34481ab15fd 0x240418e81fd12da 0x2c42f585e90e4e 0xaec10d8362808f))) (q (q (w 0x143a0d5c0b116b6 0x1ccc60b82bb92e6 0x2de42b4431d8d12 0x1a2418e836d1646) (w 0x2c42da85eb0356 0x2b5415d836c8357 0x103c01a824b0422 0x22ec48a84e9082a)) (q (w 0x23a4390865b0cc2 0x1ccc2f48725122e 0x1c6c13580b105d6 0x1cb40d581430bd6) (w 0x1e2c65242bb8bce 0x1c6c2f487250576 0x1ca215dc6890bd6 0x327c47181d510be)))) (q (q (q (w 0x2a0432d87211176 0x1c5c373818303ea 0x2d6c18383170422 0x6ac0a1826b0576) (w 0x179c39685e90e4a 0x2c42dd85eb0e36 0x235439741ab837e 0x1c945b387330b82)) (q (w 0x6ae0d584b90bd2 0x46415dc5c50e45 0x325a18bc7330d12 0x10fc5b1865b006a) (w 0xc7422f850e863b 0x1c6c39985e70e3e 0x2c418b82eb0bd6 0x11407943178e22))) (q (q (w 0x23a432d86210296 0x1cb438883170286 0x17ac38d87330bce 0x3ce0d580b105d6) (w 0x241402489bf0d8d 0xf3401a8b310e42 0x353c16a8716862f 0xa4418b815d015e)) (q (w 0x1714391811718f2 0x197c327895512e2 0x1cb42f487250cb6 0x17ac38d87330bce) (w 0x6ae0d580b105d6 0x320c21f80470285 0x1c6c2f3871f0356 0x3cc05882eb0bd6)))))) (q (q (q (q (q (w 0x260c08b82ba808f 0x2c439980f3008e 0x32943c58688808f 0x17ac38d85e90e4a) (w 0x31e42de8c5681e7 0x3cc02380f91306 0x6fc34485eb0162 0x2c60e489d0808f)) (q (w 0x148a079c5c10e65 0x27bc1f141ab8b02 0x1c6215dc8df08aa 0x114c2cb82a50ba6) (w 0x1a2402382bb0e46 0x148c1058a2c808f 0xf2c10685488577 0x6fc5398688841b))) (q (q (w 0x1a2218bc5c50e46 0x1c8c18b855518e2 0x143c02381bf0b8a 0x176c1b940478e66) (w 0x139c5a886870cc6 0x11c079872e862f 0x31e44c180f0808f 0x31e2079c0950116)) (q (w 0x28e07980990146 0x270a18ec1170ad1 0x334c2ac43ad875a 0x45408b8aee8797) (w 0x14e221fcc2f112e 0xe9222fcbe717c6 0xeec49c450f87de 0x114c0658a128777)))) (q (q (q (w 0x1e5428745238376 0xd9c004450f8762 0x62c5b5453986ca 0x23cc34b83348317) (w 0x86c4cf828317aa 0xf2c5ff8bf48ab3 0x1c4c2b445818436 0x16ee10d83430b6b)) (q (w 0x160419a8baf198e 0x172463185688b7b 0x2dd44d881568d8f 0x1c462b481170616) (w 0x6542b4811716e5 0x19ea388c81f0e22 0x1c44363871b812e 0x172388c569022e))) (q (q (w 0x189c0ee80270c22 0x264448482f705de 0x1cbc38580b5151a 0x20743c181a30352) (w 0xdc18587c510ca 0x26b42b4402782be 0x137a0d1cc330972 0x12cc25b84b9079a)) (q (w 0x66c39784c11092 0x1f140d180b50e16 0x215c0af80370616 0x1b1c41b8be9004e) (w 0x1d5414887a704da 0x1b8404b809300f2 0x221a013cb450e22 0x2a340d1c2f90bd6))))) (q (q (q (q (w 0x15a20d4c30b0f8a 0x3b407883c90d56 0x1c542e441dd90ce 0x1c2c0ee83c999ca) (w 0xdc01380610352 0x1d5414887a70dc2 0x25c04780930e22 0x2fbc09540278112)) (q (w 0x2642095c1a50792 0x2d4363883700c2 0x2d416a86550c12 0x9c095870b0346) (w 0x23c14c80970112 0xc2c3e287a70126 0x9e38887550522 0x191a095ca670b91))) (q (q (w 0x9b41b4859d0246 0x9c33d4123806e 0x68e52d8524804f 0xd7c1a081110ad1) (w 0x26c58041a5804e 0xda4092847f0dc2 0xd1c663837d06f2 0xd0410884c91656)) (q (w 0xd1442b88811112 0x17c42f785b500c2 0x189c32286230c3a 0x69439786210cfa) (w 0x316204dc0270f4e 0xdec515412582c6 0xd020b1ccc706f2 0x150c0f781630b6a)))) (q (q (q (w 0x11405788370ce2 0x1840a58149006a 0x219c09286e10bde 0x26c013830b0f4e) (w 0x2304086867a8137 0x26e013809b0e5e 0x123c4e784510155 0x2bc07a80ed1172)) (q (w 0x18440f8867029a 0x10545df8872824b 0x2e0c27481df106e 0x1884322867d049e) (w 0x1b3401a81250c4e 0x1b84424801500de 0x84426481230202 0xd6c1be837906f6))) (q (q (w 0x2204397835d198e 0x23041a0834510ae 0x22242f885ef00c2 0x1f143d3809b01f2) (w 0xaca037c0270616 0x1d542b48117190e 0x161a037c5eb00de 0x35c22d84250846)) (q (w 0x12244c484e709d6 0xbe4546889d05f2 0x185433e85eb110e 0x5343128621115a) (w 0x1f14432881d016a 0x142a04dc70b0616 0x35c16a826300fe 0x182c30c86570496)))))))) (q (q (q (q (q (q (q (w 0x2cac264868716a2 0x331c444821103e2 0x45c504872f068a 0x215c24485691256) (w 0x1f1444382f90be2 0x1c2c01383290616 0x1e9c037809b0eaa 0x55a013c8810bd6)) (q (w 0x175c444407f863a 0x9b421384dd117e 0x122403f81950dc2 0x215c2f5888705f2) (w 0x1d5401380af0be2 0x1c2c18587c50136 0x1843d3888100de 0x299c0ca82aa804f))) (q (q (w 0x17242b4811702b2 0x1e9c01a881f10ce 0x1c4c095406f804e 0xd440f88670ad2) (w 0x1bc3aa8045106e 0x9e2f787a7004e 0x19ea037c10b1245 0x33c422b407f9676)) (q (w 0x9c658409b88fe 0x48e1ec8cdc804f 0x2222092c5d91111 0x2d444a5812b8bb6) (w 0x60c1808489024a 0x49601387fb0e16 0x18c20acc0b51321 0x177c11781638c06)))) (q (q (q (w 0x1f142e8883718fe 0x7d462382ff05f6 0x179c44081a591d2 0x1e0c27386870cc6) (w 0x1fec0c187a710ca 0x17242a584a5004e 0x6920d4c0430652 0x60c3d388650f06)) (q (w 0x17242a580270ff6 0x10c19486630fa6 0xcd4611867a834b 0x22045c18837128a) (w 0x11fc0d286870bce 0x1c2c0c185c90352 0x221c25280270ff6 0x49460741a5824a))) (q (q (w 0x7762f088888353 0x181c2ee822b02c5 0xb8c0ea81dd0f52 0x1e0c17582ff05f6) (w 0x152c252818310ca 0x9ac02183290b92 0x20dc3d380270ff6 0x8fc44441638ba2)) (q (w 0x1e9c01387fb04d6 0x1fec0c18163083a 0x1f4c2e88837004e 0x1cbc07c8a6482c7) (w 0xf0c5fb84b50eaa 0x120c243819e83bb 0x28d4684823f07da 0x60c432881d083a))))) (q (q (q (q (w 0x1fec13585c90a96 0x7720cfc7a7004e 0x24540cf883707b2 0x197c330862112e2) (w 0x6a444081f50cb6 0xca40b187c505e6 0x69425c85c90086 0x1e9c2528125110e)) (q (w 0x9c3fd870b0306 0x17b442b41258ad2 0x221a0cfc12502c7 0x1fec0d2c3010bd2) (w 0x299c08b8cb08353 0xda41258755006a 0x10142af855b0422 0x15a445d897107b2))) (q (q (w 0x6a4192865b0cbe 0x207c433819f1102 0x1e9c134812510ae 0x1fec38586e102fe) (w 0x32bc10941a9804e 0x8a41e8866f0c7e 0x100c02e802507d2 0x255430884a50496)) (q (w 0x196c32f85691176 0x1fec134854b064a 0xaac0d287a7004e 0x49442b81a9106e) (w 0x1c2c370817f0f4e 0x1c2a012c0270ff6 0x215c01387fb034a 0xeb4091405d824a)))) (q (q (q (w 0xd412681df10e6 0x17445d189f30f8a 0x215c40f88670ad2 0x9420a8269024a) (w 0x174192865b1176 0x9c3fd870b02fe 0x275a02ec6e10f4e 0x215c012805d17d2)) (q (w 0x27044ad4025824a 0x10640a583a701f2 0x20743c180451322 0x12942a5881f10ce) (w 0x23a432d86210ad2 0x1843d3819f1102 0x9c3fd812510ae 0x65c4a9867a80bb))) (q (q (w 0x15a4012805d0eaa 0x1d5202ec12510ae 0x1f14518803511de 0x10dc2e883d91746) (w 0x9ac2b4805d106e 0x215c3d3819f1102 0x9c3fd870b024a 0x49441f4025804a)) (q (w 0x1c2c0128301110e 0x962e480270ff6 0x17601389f90ff5 0x6f4114801300b5) (w 0x17e431d860f0426 0x4404080fd000e 0xda4486882f0952 0x18f2003c26b006e)))))) (q (q (q (q (q (w 0x26344a880110102 0x10142ef890d105e 0x2fa2009c037069a 0x1b9435380130246) (w 0x219440e87830dc2 0x152c01387fb0f4e 0x2204657888900c2 0x15a42e4805d0bda)) (q (w 0x8c3364013828e 0x15ec1db83e70bbe 0x1a9c52c8403080a 0x116402287810cf2) (w 0x105421b8b7f106e 0x1e0c00981a709f2 0x1fec3d38865103a 0x9424a8061004e))) (q (q (w 0x22044448867103e 0x55a009c05d0bda 0x1d540c98117190e 0x32c42b480250026) (w 0x13cc03f80248027 0x1b82011c5690026 0x34c40e8783000e 0x32bc2e4854b004a)) (q (w 0x219c40f89c3076a 0x184432d88bb06b2 0x133c397815b0cbe 0x22043d388890026) (w 0x18401387fb0bda 0x1e01187550ad2 0x264415f80af01dd 0x2a1c481405b8cce)))) (q (q (q (w 0x5c02d883713e6 0x18840118755000e 0x1334397815b0cb6 0x13cc4e184cb099e) (w 0x32c4440801309e2 0x18424a85ed1112 0x207c43385c90ad2 0x9401387fb0f4e)) (q (w 0x12e42648126800f 0x20743c1841d13fe 0x9ac003885710ca 0x4e3d380270ff6) (w 0x1c4c33d84510d8d 0x15cc6668a108047 0xcb417a809b006a 0xfcc07f8887066a))) (q (q (w 0x943d387e10086 0x1fec003806110ae 0x1f142b485c9004e 0x8c00988370ba2) (w 0x4e2b48013106e 0x10cc4f98a870ddd 0x219c1ec8535073a 0x32c42b485c9103e)) (q (w 0x12e439c8b308047 0x1143c089ff0cf2 0x32c40888023106e 0x1e0c2b480130e5e) (w 0x18442b8865103a 0x1fec1358571000e 0x4f2009c7a7004e 0x3bc5c6805f0f36))))) (q (q (q (q (w 0x11ba011c1990142 0x2efc2b4405b8332 0x8c4c7405d8b92 0x287c46b87130666) (w 0x19ec449805d066a 0x207c4338ba307b2 0x17242b48025000e 0x15a2011c0131102)) (q (w 0x176658867b1346 0x120420b86c10a2d 0x18d413784e909fa 0x28a424286031446) (w 0xbf41308265154a 0x255433187810cfa 0x20743c184070cf2 0x1c030885710ca))) (q (q (w 0x17242a580270ff6 0x19ea040c7a7008a 0x1a3c040409b88a2 0x26c23b83a7080e) (w 0x222402e83cd1172 0x114012881f10ce 0x21cc3d38023106e 0x15a42e483351436)) (q (w 0x9467880131102 0x9840fc85ac80bb 0xdcc1bb812b055e 0x4c3c182f5140a) (w 0x22b402e8515008a 0x19f4242865b0c4a 0x215c3d389910c42 0x1c0308023106e)))) (q (q (q (w 0x2bc5f080270ff6 0x28bc33d4023804a 0xa2445885830a3a 0x32c452e8c270ace) (w 0x2062e48025051a 0x34e17a85d9062d 0x34c23f809b08f1 0x1c03088571112)) (q (w 0x1f1401387fb0ad2 0x4c44080230102 0x111c2b4402380ba 0x8c40f8867087a) (w 0x1ad202ec0131102 0x12dc25983cd0972 0x18842648a4c8103 0x3e4088814b0e5e))) (q (q (w 0x2224658805d0102 0x105421c8837008a 0x18442b87a70046 0x15a40098881000e) (w 0x19f456284b08047 0x52c3be8621079a 0x303a02ec08101f2 0x4e00988810046)) (q (w 0x20bc4c6801118e9 0x13242f08951121a 0x9a4368868709d2 0xca44448011806e) (w 0x1e9c432881d0f06 0x9c3fd806110ae 0x129400986e1000e 0x42011ccb1082a))))))) (q (q (q (q (q (q (w 0x12943c18889195e 0x215c03080130dc2 0x1e9c01387fb000e 0x2e8a008c81d10ca) (w 0x215c0088ca9009e 0x17240098147000e 0x1fa008c5690046 0x443aa8025031e)) (q (w 0x1cbc0c38c768027 0xd1c1a783590fc2 0x9401387fb103e 0x1f82011c0110eaa) (w 0x1d5401285c70eb6 0x34e444809b8022 0x4c3438c350dc1 0x1cbc264856909d2))) (q (q (w 0x18442b87a701a6 0x105401387fb000e 0x34e44480231112 0x54433d845118c5) (w 0x13a4654807f1746 0xdd433089150b92 0x1e9c00986e104d2 0x9401387fb00c2)) (q (w 0x8c06980110eaa 0x215c04d872f0992 0x1e4448569000e 0x4634e85e50af1) (w 0x2202009c3750ff5 0x2345564023850a 0x207c2e4867b15be 0x9e6568025800e)))) (q (q (q (w 0x1fe34386630d7d 0x1c12f82830025 0xdd400884e88027 0x309a008c65b0cfa) (w 0x26e003827704fa 0x16a2069c1e7145d 0x16f400340fd83ce 0x48e2e485ef1962)) (q (w 0x17242e882a918c5 0x1c6c04041258ad2 0xaf40928837083a 0x86c6058035155a) (w 0x207c6588bf3133e 0x1c2e4856900c2 0x23e417a86508103 0x3f414887c5024f))) (q (q (w 0xd1c12b8aad03aa 0x207c5f9821b1816 0x1c2e4856900c2 0x22042f388871962) (w 0x20609187fb0102 0x1c654841d0045 0x1774697402387fe 0xdd439b88890cc2)) (q (w 0x15c1428b371102 0x20412f8061000e 0xd6c1474057868e 0x253207ec2390392) (w 0x442af895518de 0x3dc3fd80350e6e 0x15c407e8c2704f6 0x97c2e48061000e))))) (q (q (q (q (w 0x8c02b8239068e 0x323427440118102 0x309c48a83611112 0x2204009827f0cc2) (w 0x18400380230022 0x460408239068e 0x1c4c55682bd0249 0x17242b48011106e)) (q (w 0x1c4c55a4011800e 0x15a42e480070022 0x4e0b180119962 0x222400385bd1909) (w 0x26c3898aae8047 0xa3a02bc0070436 0x255402b8be9133a 0x8e41ba85690cb6))) (q (q (w 0x172410d85bb068e 0x97c0308007106e 0x32b401187fb1102 0x124c0d140238026) (w 0xec4338845704a6 0x219c65680250046 0x4c003801110ae 0x86c28182568047)) (q (w 0x9c658847b0b02 0x1c008885709da 0x4e2e480130046 0x15a46588ce10cf5) (w 0x8e460440138026 0x32c42f685808047 0x4442b80070b92 0xcfa003c013066a)))) (q (q (q (w 0x79c12b8c030046 0xc2c15085f48023 0x24ec5508aac8027 0x1da2009c30b0026) (w 0x8e49d80cd0616 0xc2c66d820b1781 0x33cc01181e716b2 0x4e18587910026)) (q (w 0xa9c3b440238b92 0x4e01180130616 0x8c028830b1789 0xc2c009879103ce) (w 0x80c56f8c028027 0x8c43f4828f1482 0x79c009825b12ba 0x136a012c30b0f22))) (q (q (w 0x9413f8b4d052e 0x4c4ae825b0462 0x8c3c881e70fd2 0x307449d40138616) (w 0x300c18381e70576 0x9f45a68023052e 0xc2c3c8828504ee 0x1aec3b440138026)) (q (w 0x79c011801304ae 0x4e18587e90f22 0x29d4238899512c5 0x1bec38186f913a6) (w 0x1c3c2e187068047 0x1bec2148023004b 0x8e24587030df2 0x12445fe8ce712c5)))))) (q (q (q (q (q (w 0x8c1ff87030df2 0x234c23889e08047 0x124424987030e1a 0x1c3c2f680230916) (w 0x272c5fe4023804a 0x184a013c6ed0046 0x50c12f821b1816 0x170c62383750e0e)) (q (w 0x5840a486210cb6 0x1be44f584cf015e 0x1bd42f687090046 0x258c46c80270dd2) (w 0x258a02bcbfd0e1e 0x29bc3764061899e 0x16ac55685d48103 0x19d40a1808116f6))) (q (q (w 0xeac05783cd0df6 0x27ac4e189b9074e 0x40437e888d089e 0x1be438186e702c2) (w 0x3e446c80270dd2 0x15c5fe80610046 0xd6403086e6804f 0x9e37a870f004e)) (q (w 0x1be45fe812112c5 0x17c4011c023004e 0x15e5ab8006804f 0x18625d84bd0c65) (w 0x1bb2040c40109c9 0xeac316409b96d6 0x5f207ec42d074a 0x1bfc660836f0136)))) (q (q (q (w 0x2bb4003410182be 0x4ae2dc81208247 0xc2c0af8a510645 0xb045eb88d882a3) (w 0x259c2338b7a82c7 0x58c2d285a7089e 0x57c04d830b0bd6 0x169a0bec1010dea)) (q (w 0x5f426885eb02c6 0x23620b1c1010dea 0x2ff422785930536 0x2e44352417d82c6) (w 0x2c74068418792ce 0x164c0c384d3138e 0xe0c5fe8703089e 0x5f42f581510516))) (q (q (w 0x57c04d86e90616 0x58c37f81010dea 0x26c1af88d88137 0x1bb204dc1010dea) (w 0x26c0c0815192a6 0x544662409b82be 0x26e37f815f0136 0x9a0a8c0270dfd)) (q (w 0x165c0034163816a 0x6061228b0c82fb 0x1a0c3c3c7000d 0x1644003418f9776) (w 0x66608c8d068327 0x67e2b4895906c5 0x29e40e481250689 0x32d2092c69b0332))))) (q (q (q (q (w 0x25c43482391426 0xd14557829f15be 0x494411819915aa 0x119c52541258d36) (w 0xd8c47b85c88333 0x69653c80068347 0x2b320d3cb6d000d 0x237c2c8877b1496)) (q (w 0x1ab43ff41a9854a 0x7762f48ca4837b 0x13344e1801700e1 0x319c21d407189e2) (w 0x1fdc40d85ff00e2 0x349c3e585c30b8a 0x1d340af81651a92 0x314c02381610526))) (q (q (w 0x2e2a038c1dd194a 0x22b44b88af10bae 0x9ac1b8865d0cbe 0x2e9c01983bf0286) (w 0xa4c6558b9d0e9e 0xd640ee87570ea6 0x11c03887590e7e 0x21ba019cca50bda)) (q (w 0x40437a40718b86 0x1b240b586c48203 0x5fc0b786e883bb 0x6b44c241dd83ba) (w 0x1f6a0d8c1af0362 0x2f6a0f7c7df147e 0x253c00341f184f2 0x1d0c022880283eb)))) (q (q (q (w 0x82e227800683f3 0x1a114c297000d 0xa74003422b8536 0x8c62c98006845f) (w 0x1a11fc4ff000d 0x1614282425391ee 0xa262c5800684db 0x1a145c58d000d)) (q (w 0x1134003428d8892 0xa5e22a8006851f 0x1a14dc453000d 0x1684003429d8542) (w 0xa861528006853f 0x1a151c2a3000d 0x161419a42a59372 0xabe1f180068557))) (q (q (w 0x1a159c9e3000d 0x14ec00342bd93c2 0xb063bd8006857f 0x1a17eca71000d) (w 0x223400342ff93da 0xc765378006862f 0x1a191c59b000d 0x259c003432594e6)) (q (w 0xcce5778006865b 0x1a19ac8c7000d 0x1614256434d91fa 0xd665668006869f) (w 0x1a1adcb23000d 0x2f7c0034369969e 0xdee592800686df 0x1a1beca17000d))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c00343ad91ce 0xede6298006876b 0x1a1dfcc55000d 0x239400343c395ca) (w 0xf265308006878f 0x1a1e8c9eb000d 0x30bc003433d867a 0xf9e620800687c7)) (q (w 0x1a1f4c8a7000d 0x244c00343ed98ba 0x1006633800687e7 0x1a201cc93000d) (w 0x30fc0034237846e 0x101e2c28cb0880b 0x1a20ccce7000d 0x1aa40034423919e))) (q (q (w 0x10a66868006884b 0x1a219cc1b000d 0x237c003443b96aa 0x4b60968006887b) (w 0x1a224c8d5000d 0x2c2c003444d8db6 0x114e4078006889f 0x1a22acd23000d)) (q (w 0x1af400344579396 0x116e4f3800688b3 0x264a237c58511fd 0x311400344718b0a) (w 0x120e288800688ef 0x1a243c959000d 0x2d640034337866e 0xc9e19380068917)))) (q (q (q (w 0x1a247c5850b45 0xba400343c5878a 0xf7e1ef800685d3 0x1a248c58514a9) (w 0x16142b442df85be 0x12a62c285c8894b 0x1a090c121000d 0x9cc003441b8836)) (q (w 0xa9e153800684e7 0x1a256cadd000d 0x16146504235846a 0x12d64a380068963) (w 0x1a260c61f000d 0x10fc00344dd8d2e 0x137e2b18006887f 0x1a272c5b9000d))) (q (q (w 0x17fc00344ed8a46 0x140e309800689ff 0x1a282c5b7000d 0x1514003450b8b12) (w 0xaa62c282a88a23 0x1a095c12b000d 0xcc00341a98352 0xce47687de800f)) (q (w 0xd0a28ecccb10b5 0x1902291c359036e 0x6ec08b842f07f2 0x82c1ee45258226) (w 0x12ac24885028a6b 0x2c54270453b8436 0x338409889cf09de 0x4bc16480ac8263))))) (q (q (q (q (w 0x11e404c80e308d2 0x2bfc15083590536 0x2dc43b040998196 0x68c67f84f6815b) (w 0x2b629280ad0016 0x2ad425280970261 0x2bfc0d18503155a 0x38e292800b0196)) (q (w 0x14ec42284a90a69 0x2b416780e3085e 0x114458940ad8a4a 0x79c26d40e3822a) (w 0x2b4408f8140825f 0x1ee40b88ac0823f 0x1ee40b3873a8263 0x50638b85f109ee))) (q (q (w 0x5043d781651581 0x2843b041418e2e 0xb2654983b282cb 0xd6654a815f02a9) (w 0x1d82234c5c50f6d 0x512277c141170a 0xc645da8acf08da 0x57c3d987bd062a)) (q (w 0x38607480e10282 0x1ebc1d98b6b0ec1 0x125445c802d01c2 0x5040af87b30f7a) (w 0x24c11840e189de 0xb0c55840e9812a 0x59407745258406 0x3840af8a930a77)))) (q (q (q (w 0x4d45de45438282 0x3043b04135814e 0x1ecc0a0813501de 0x150c1d9815f0f7a) (w 0x5040158a8f0f5e 0x4f209ac0e109de 0x5040af84d515ae 0x13bc06e81350592)) (q (w 0x135656b813a8593 0x5040af8319159e 0x149403b454381ba 0x17a45bf8cfb12ee) (w 0x2a4c3b083b3011a 0x5040af87b30f7a 0x150c3d782c901ba 0x38429d84ef026a))) (q (q (w 0x4ea03bc14102be 0x3760a0815f02ca 0x37456789810f5d 0xe0a06ec7b90282) (w 0x23404a8acf01d6 0x2a541d987610f5e 0x540a0815f01ba 0x37603b805f00ca)) (q (w 0x51452580e90ec1 0x39c54c805b093a 0x3742f48a9f09f2 0x1ef4033806500be) (w 0x5c0a0815f0f66 0xb0c18f405b80ee 0x13d456b80f080bf 0x2cfa039c15f00e6)))))) (q (q (q (q (q (w 0x4a402f807300da 0x57c2f4805b002a 0x17c403b8017153e 0x17e3de81410f66) (w 0x2a7c05380e71779 0x127c27c4073802e 0x5c54f802d00d6 0x51402f813c80d7)) (q (w 0x1ef454f807300d6 0x5c0a0815f0f66 0x2a540aa405f80ee 0x57c56787af0766) (w 0x16c03b80150282 0xd640a0407380be 0x1a426a40a780b6 0x1ebc06f80db0706))) (q (q (w 0x57c02f80a70766 0x36e03b814100e6 0xe9421683f1081d 0x16c54c812d0a16) (w 0x5c3de81410f36 0x16e06d87b300ee 0x2940728bb50705 0xe0a06dc14102be)) (q (w 0x5140158069151e 0xecc3d780db00b6 0x1dc02f8073014e 0x4c202dc14102be) (w 0x17e02d86cf0be2 0x16c02f84f70695 0x1ebc0b5873a80b7 0x16c37885f109ee)))) (q (q (q (w 0x16c37884f71596 0x1ebc52981f680b7 0x1ce267812c80bf 0x2a7203bc5810f41) (w 0x82c5c840a7899e 0x37611f858081b7 0x29c2e280db0f6d 0x29e54c893f0f92)) (q (w 0x99c29681d90c91 0x355c0c28c4e81b7 0x5e400640df99d6 0x71c10a8cb481c3) (w 0x39e0058bdc81cb 0x4a63bc81710019 0x1fba098c1830b7d 0x4c60808131178e))) (q (q (w 0x20f209ac49513bd 0xdea0a0c72302ce 0xf8a0aac4fb0b32 0xccc091843d011e) (w 0x5c63de834d02cb 0xd45dc82210f19 0xf5c3da82df0efe 0xef423383a507a6)) (q (w 0x11f41e88231074e 0x45404680930e76 0xf3407c87610802 0x1ecc02d84490966) (w 0x6ea0bcc20b0f7a 0x29b449f8185864a 0x7663de817902e2 0x1f0427285750f7d))))) (q (q (q (q (w 0x107425c87c90b86 0x1ed43d98bb70f72 0x1ef40bc839d08fe 0x1f0c0ec84970f8e) (w 0x7c2f7805e83b3 0x2bc3788149029a 0xfc41f189611172 0x1ec43af87bb095e)) (q (w 0x1a1c30c862b0cc6 0x1ef45db87b909ce 0x12e423f805b0f66 0x76427b873b02f2) (w 0x17e0b8893f030a 0x6ec05780cb1a55 0x18ac0b884af07c6 0x2edc3dc84e70d0e))) (q (q (w 0x11fc02d87b30f7a 0x61601a81790972 0x52c0dd81150e75 0xd40c282a501f2) (w 0x18ac4488171045a 0x2edc3dc84e70d0e 0x11fc02d87b30f7a 0x17e02f81790972)) (q (w 0x276c28088930ec1 0x17c1e881710416 0x17c56b83d082f3 0x1e34281893e830b) (w 0x6ec065873b0cea 0x16c0c282a5079a 0xc5c1d381710f66 0x1ed402f83d1015e)))) (q (q (q (w 0x2f4a02fca6902f2 0x291c3b441719762 0x61617a837282f3 0x766185846f0705) (w 0x1ffa0fbc1150ec9 0x50a110c95f06a2 0x17144364267815a 0x133c5c842c99082)) (q (w 0xb24671837a8667 0x7440e585130a1a 0x133c49641cb839e 0x34043bc411b8236) (w 0x8844af87ca839f 0x1b7464084e883a3 0xb2668787768443 0x66c09e434b8122))) (q (q (w 0xd3609486688337 0xf640db81bb0ab9 0xd2e04883910696 0x21141a584a90415) (w 0x19f4667434b8696 0xd662f68b6486a3 0x109c4dd89e918d5 0xef61a58a8a8767)) (q (w 0x24821f8c34b08e9 0x1294096440186be 0x10b629f87dc881f 0x22e21d2c1cb0749) (w 0x72c3cb44678396 0x125e0e589aa88df 0xaf224ec1cb13a5 0x72c00442bd8396))))))) (q (q (q (q (q (q (w 0x127e0e589608013 0x1e6a257c1cb1121 0x72c56c44d58396 0x13d60e58b1289df) (w 0x29b2286c1cb16fd 0x72c5f245138396 0x14b60e58bf88a4b 0xf8a29dc1cb138d)) (q (w 0x72c60c43e38396 0x74e0e581d28a7f 0x10622a1c1cb1169 0x72c53544198396) (w 0x10ee0e5843a8a8b 0x31ea2b1c1cb17d9 0x72c22745698396 0x15ce0e58a9e889f))) (q (q (w 0x2f4a236c1cb08d9 0x72c3ba45758396 0x161e0e58bca8b0b 0x329a116c1cb0459) (w 0x72c5f345898396 0xa560e582948b17 0x299a2c6c1cb1891 0x72c21f45918396)) (q (w 0x13960e584e4887f 0x14e222fc1cb08bd 0x72c2ac45398396 0x4ae0e5812a8ab3) (w 0x1aa071c1cb01c5 0x72c073406b8396 0x3f60e580fc81cf 0x2eda0b2c1cb02c9)))) (q (q (q (w 0x72c0b845938396 0x72e14b83dc82e3 0x25122cbc5c31049 0x1714402449f893e) (w 0x43c09f459b904a 0x11ac095459d89aa 0xafc50d837b074a 0xe142cd812b847e)) (q (w 0xdee2e08824857f 0xafe2cb8815057e 0x11ae0b285d31009 0x19622d0c5c70f99) (w 0x171440283d10182 0x208423f84890dee 0x20942f688090bce 0x15a420f86d48b47))) (q (q (w 0xd1455785830102 0xabc2aa85511002 0xcf41528c63030e 0x44425c84d509a2) (w 0xe141c483871722 0x171440285a10416 0x168c41289c50e3a 0x20242f787e70bce)) (q (w 0x94c0b240818bda 0x171440281878246 0x20941c280810a02 0x208441282f50b82) (w 0xb3c2f785e70fce 0x2bc3c24081857e 0x14a44ec42bf88de 0xe2c1c3899a867b))))) (q (q (q (q (w 0x11be4be88f8883f 0x1d040b985e91011 0x251440044d18fce 0x25541c483871a66) (w 0x1546346841f1022 0x171440281170b21 0x202444788251002 0x19dc12680350bd2)) (q (w 0x107c34a86930c16 0xe141c4838703be 0x15a604088190f26 0x171440283ed0cb1) (w 0x204411f83ed904a 0x107448d45698ad2 0x16441088801008a 0x20641c283891622))) (q (q (w 0x11fc2a8865a8b43 0x44438e8a0302b6 0x9ac2f488090b42 0x56e41280811032) (w 0x56a2a8c0af07c5 0xec402a415b847e 0xb3c268815b03d2 0x205411f87410fce)) (q (w 0x20141bd87930b2e 0xdec2b488250b8a 0x1f9c1358597102a 0x56e04088190f26) (w 0xbb417882271521 0x238c268837706ea 0x107c34a86630c16 0x20342b4815b1022)))) (q (q (q (w 0x9ac19480030ed6 0x205404088190fce 0x56e1bd87930b2e 0x34f4471834712fd) (w 0x1a54331860b0cae 0xe2c1c381df147e 0xbd4040881904d6 0x15dc45985ac85db)) (q (w 0x122c2fd85290572 0x1dac40681d503ae 0x1d20ebc0811032 0x122c3d081fb03fe) (w 0x105402c85290daa 0xd44b885790aee 0xb3c237824d0ca6 0x8fc040881904d6))) (q (q (w 0x20440fa855f02be 0x33420fdc79305da 0x181434e82d30a66 0x75c0fd86431176) (w 0x7d4109855f0c72 0x1dac4068211044e 0x9ac19480050006 0x204417a80811032)) (q (w 0xd1c3c9881505da 0x1bdc0fe8ca28007 0x11fc06a848b0f42 0x16642d685af0a52) (w 0xb4c05782910326 0x57c11f82cf05ae 0x2092002c605115a 0x75424585290bc6)))))) (q (q (q (q (q (w 0x22ec456869d000a 0x75e04088190c86 0x3d416a80d50ded 0x10140c984730522) (w 0x16b42d8859908fe 0x57c11f88ad0c0a 0x16403a86d481ab 0x35434f857b082a)) (q (w 0xaec294820d040e 0xd402b848b145a 0x75c124824b03aa 0x20440c826b0006) (w 0xbb4408823f05ea 0x57c40a87931042 0x14a410680d48007 0x75402b848b0576))) (q (q (w 0xc1b8865d000a 0xbd4040881904d6 0x20841768811047e 0x2092001c8150f26) (w 0x20642d685770bae 0x2f42002c8210102 0x7540e38c9f0422 0x14294848b0f42)) (q (w 0x197c45d88ad12e2 0xc1bb865b0cba 0xbd41768811047e 0x9ac167815b1042) (w 0x205404088190fce 0xe1bd87930b2e 0x20141ec83250cb1 0x170c2e085c5102a)))) (q (q (q (w 0x141415e4005904a 0x107c40a8811047e 0x223c33989bd0b86 0x170410585f11012) (w 0xe1c2cd85eb104a 0x200404088190712 0xe3c98003000a 0x163e685c71049)) (q (w 0x17343e640038006 0x1d6249894480b3 0x196206ac23f1619 0xe1400285031752) (w 0x14041f640f58006 0x3d607a815b8cca 0x2541188a0d15ed 0x86c281865904a6))) (q (q (w 0x20820ebc003070a 0x8c42cc88c90086 0x20441c583870126 0x75c23f80811032) (w 0x318c14d80f502b6 0x1f342e988050536 0x196407a815b03ae 0x12941ec8ac881eb)) (q (w 0x164001815b8952 0xb6a02cc0f50556 0x82c1998663000e 0xbd451f88050d2a) (w 0x20943f388210b8a 0xe141c385f10bd2 0x2b404088190716 0x165c40a40f58006))))) (q (q (q (q (w 0x3d640880f503af 0x3d415585810951 0xb6a07ac0030102 0x1f9c268885305a2) (w 0xe1447085eb006a 0x19e433187410006 0x20440c8389111e 0x20840eb81d5070e)) (q (w 0x19cc4de8a3f0a36 0x2b407a8809111e 0xc1c58389070e 0x200404088191022) (w 0x1f32002c00500b2 0xb3c11f80dd08d6 0xdec0eb80030102 0x30741e84003800a))) (q (q (w 0x17b41c285e9162e 0x1962002c0030f62 0x1424e89cf0a22 0xc3d8820b070a) (w 0x1141628c94800b 0x19643a08801021e 0x112407c8cf907a6 0xe1424e8593139e)) (q (w 0xc3d887930416 0x1641c0865880b3 0x1600187b1000a 0xdd202cc5e91041) (w 0x2ce41a3825f000e 0xfa41d68b3d0b0e 0x1f3410d829d096a 0x28fc34a86630b8e)))) (q (q (q (w 0x75c2f48821104a 0xe141c385ed1032 0x1ec418587e70716 0x20600288110006) (w 0x1d040cb8a250cb1 0x20042108d330daa 0x19dc34e85d10af6 0x28fc29586930d1a)) (q (w 0x20441c58389070e 0x1ec418587e704d6 0x206402c87930006 0x1600280810bda) (w 0x1ec411f84250cb1 0x2bac32c40598006 0x2061ff80030f62 0x166040805903ad))) (q (q (w 0x20625c8415057d 0x188423f867d09cd 0xd432c814b063a 0x1d040b980811746) (w 0x318c25c80f919f2 0x1ec418587e711a2 0x82c00288090006 0x1962002c0591002)) (q (w 0x1644008005054e 0xf8a001c0030f62 0x167a002c0cf19f2 0x34445f140598ace) (w 0x96a02cc0590aba 0x30241b740f584fe 0xdec001859a832f 0x12ac1848d0a8007)))))))) (q (q (q (q (q (q (w 0x8fc53f84d683af 0x15e2f485ed00ae 0x8fc01483af0749 0xa340fdc057071a) (w 0xb8403b83c283ff 0x71c23c8a2d0a92 0x13940fa85ed0ade 0xe7c02b838d0052)) (q (w 0x17a411f81fb0582 0x71c5cc407783fe 0x17b42b78bff04b2 0x1dc15183db0816) (w 0x15c01483f303ea 0x8fc0fd82c1073e 0xa6c0e240778bd2 0x17a415e864d031e))) (q (q (w 0x7d602b838d047e 0x8740e98171157d 0x17a4151822f1736 0x17b4205825306b2) (w 0xe7c1d182c1154e 0xe3411f82ff03ea 0xcd20b8c07700ae 0x5c42a983a30bda)) (q (w 0xa6c0db417180ee 0xe342f482bd03eb 0x15e0b8807700ae 0xf601e81030295) (w 0x319203bc1e301e9 0x343c48f40f59186 0x218a081c10d0652 0x250c0b589e5015e)))) (q (q (q (w 0x34dc1c886ed036a 0x19a43b4843302fa 0x42408680f912ae 0xeb41a3829d0616) (w 0x7ee08c892482e3 0x7fe0b582f3026d 0x170420381fb0949 0x114406684f4840f)) (q (w 0x170425289250d96 0x83612282070ba2 0x8340a18cff1249 0x170420384a9040e) (w 0xaa429d8ce0840f 0xd145578491011e 0x12941eb8207080e 0x129420381fb0952))) (q (q (w 0x268c41441fb8b82 0x7ee252840703f6 0x216a106c4470749 0x6da113c7ff0be2) (w 0x170441384a51346 0x21da117c40703f6 0x92e0ea81df0a4e 0x92a12cc16b1251)) (q (w 0x11430d8675074e 0x5b412c885a8497 0x92e05a824b04b3 0x92c3878c4b0a75) (w 0x209c4928ce108a2 0x50c10882070f92 0xf5c1e684070436 0xf6441d81fb0aaa))))) (q (q (q (q (w 0x170425484a5045e 0x11440718ae883f7 0x12a411783d9124a 0x17040fd8759094a) (w 0x81e065892481c7 0x17040fd875901c6 0x19a457a8a7a81c7 0x7b20fdc0350ee6)) (q (w 0x15d20f6c8e101ee 0x86c07b8b63155e 0x8be1ec82a481ef 0x1182125c1891785) (w 0x832151c47908ca 0x85a106c53b1292 0x5a439f4217838e 0x5a60ee86f50da6))) (q (q (w 0x7763a18d310df1 0xc25e84bb1479 0x5dc0ba8226854f 0x81c0ab42278e66) (w 0xae6490815f0212 0xae412cc2590eb1 0x42c4fa4227844e 0x17c43ff81750e66)) (q (w 0x249215cc2590416 0x60c39987ff0316 0x96415c885b02ee 0x12720c5c22701c6) (w 0xae61058121132a 0x211215ec1a30fb9 0xcf40c942bf80ae 0x7541b1823f0916)))) (q (q (q (w 0x22b416a82d70522 0x24c0dc42c58c0a 0x2524422836307c6 0xe9427289f685a3) (w 0xa3423c42db9292 0xb6e4a484e505b6 0x25241f18d5d0245 0x248425681b685c3)) (q (w 0x8fc16d802905c2 0x17c3db40299292 0xb86280816485b7 0xbb614885990325) (w 0xbc616a89370291 0x12a41b1829d10f1 0xc261058c9c85ff 0xa414e82b713b9))) (q (q (w 0x330c64782ff05ba 0x327408c822e85bb 0x24f217fccc30d0a 0x1fe44608345196e) (w 0x50c4388c2b03fe 0x3043a98aad0e12 0x69c05780cb011a 0x8fc34282ff106a)) (q (w 0x1f0c661830902fa 0x17c43fc41ff85ba 0x82407842dd90aa 0x28424a819d1506) (w 0x1fe40198b6e833b 0x82608c8c8e8067 0x1d4c1d0816705b9 0x82421d42dd8e5a)))))) (q (q (q (q (w 0x21544528b5085ff 0x2ca401943099106 0x12e418484cf0be2 0x1c2444182f90ea6) (w 0x5b426788548067 0xca16ec75305ba 0x8c42cc82dd0086 0x32c060808f0e12)) (q (w 0xa5c10484b307c6 0x5f2019c2ff0f86 0xcc00582531416 0x68c1048297096e) (w 0x12ca019c0330016 0x2c56f89cf0a76 0x68a104c0970412 0x68e104800b03fe))) (q (q (w 0x33ba0ffc0c10a75 0xa2019c0330346 0xcc64e41a38196 0x4ce27881328067) (w 0x67400d83c11545 0x11e20cec0c11506 0x30423c40f381e6 0xa5e00186008413)) (q (w 0x18ca16ec0030729 0xc05c42ff8006 0x41600181048173 0x7ca041c0030105) (w 0xc44d41f38006 0xc7600187808613 0x182137c00304dd 0x5c422d40038006)))) (q (q (q (w 0x188432d837280c3 0x2bc1ef8991068e 0xce019868482e3 0x314219ac6e31a05) (w 0x151c2b5433d8616 0xdee612816486e3 0x2af40dd8c6d0605 0xe0610584b28607)) (q (w 0x1a54108860b049d 0x13ec280851b0ab6 0x71c11e8370870b 0x31cc493821d0bce) (w 0x8f61ea839d0856 0xdc666b80f91141 0x1ffa1c3c5150b51 0x21321c4c30b02e2))) (q (w 0xe2415985cf05be 0xe1c43b823f10fe 0xdc41fa85e71116 0x1ffc14e82eb07ce) (w 0x1f9419380450616 0x5bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14315123814493904920648),(2,120408805466226),(3,864778000343646241),(4,98967590600851),(6,9799073808),(8,69823841746828046554751146),(9,127005874454574),(14,62871485144761566481203340),(17,123707944271896),(18,15704719384),(19,15100739608),(20,129208119640178),(24,111611974123661),(25,1966192),(28,34155069282443883503075345),(30,10551947481160811274251),(33,2039994),(35,1277980),(43,1058472921126355058),(44,72846451511323793389117610),(45,12214255649),(46,542281209391555010140188172302),(47,120408737988662),(48,842273747042017394),(53,557131656484337686070504300681),(55,120407194837145),(56,128658296512614),(57,1013431426018943090),(58,136904701649103),(59,1085494515534733454),(61,8855274878243026100282),(62,708186330525489717430808944659),(63,13023694082454073901085),(64,66800900107524870496313370),(65,34456525915544701768908806),(76,842260551828660338),(77,1008926723255050264),(81,35893050571880007484490012111953641619),(83,123707273224246),(86,12550791327),(88,1080969475833340048),(92,14351814606019314769930),(93,59822521789457141373682874577469112358),(105,8523238035801190350995),(106,8671010159969080557682),(109,4169428075403597389838),(110,8855495628299160641650),(111,8265123235306245586977),(112,657604714795638813),(113,115),(114,8486344547104082747565),(115,7526992244335807979656),(116,134150821666930),(117,945857636842258569),(121,4381475899887696226134034614501523),(122,10588994101595125514272),(123,1058448728514576526),(125,1597626),(126,7822351844538922033297),(128,1008911879848075288),(129,12550643867),(130,222846737750257574251306500102),(131,864779100056952896),(141,8302021228702559617179),(143,544759510679549847462653173900),(144,990912329041854578),(145,124259512238194),(146,9150517408498885935224),(147,36572404390318332344320032),(148,1008886590543765535),(149,8892389116448727384178),(150,121510666289266),(151,8523269560998783475883),(152,1008911880117485601),(153,557139817803616813334603636872),(154,123709152288921),(155,195611453197918226425913270294),(160,8265123215508592926751),(161,1425454),(168,10201333784),(169,85222285762590),(170,120404375912547),(172,86441110935733452277014553),(173,1017927327789998195),(176,864778000343957537),(177,1013393482733314071),(178,1017933924792713330),(180,864778000075456545),(184,31074416456322225949736260743421231135),(188,864776900160790561),(189,1008893188419747873),(190,124258908258418),(192,1040455772629549103),(194,11806461178467179749408),(195,1017933925329584242),(197,8321769497),(198,1013412731167154326),(199,1117016964482875506),(201,134155586650226),(203,614074783593735162487037575282),(204,136355885293757),(205,66498041229166870657138828),(206,68010047067424995914440848),(207,127008224460978),(208,8301958157414907936913),(209,1058472916696588402),(210,842266599142613106),(211,1035941174060408946),(212,1117016964952383602),(213,1085494518957351078),(216,247723820377620494),(218,13020487826),(219,13020520594),(220,13020586130),(221,1859730),(222,15705047104),(223,12483526684),(224,13020504210),(225,13020536978),(226,13020602514),(229,8634062628074497925234),(230,56826413324833400894414988),(231,1008911880251654177),(232,105565599793213),(233,98967590625448),(235,71032730817071915745009831),(236,58337607614447471222325363),(238,878307491057958945),(244,1040455772025569454),(245,1035943376841859225),(246,8671005645374336917646),(247,886437612163849164542370693178),(248,1085496714558021798),(249,8782530966035846037480816169443342),(250,116011497250930),(251,986390583647100986),(252,927848736225615887),(253,927848186470613007),(255,995410980061257875),(259,10671546492),(260,118761349914771),(261,14698569842),(262,995415927863967894),(265,10994736881380184383498),(267,8671005642625155195053),(270,102266259734699),(271,128654538801323),(272,106393737249296278226206736),(273,128655344124075),(275,119855089197081),(276,100617462112370),(277,102816485367922),(278,995414828620832910),(279,1058466322848104562),(280,134154512908402),(282,842273747243212914),(283,1058472919582482546),(285,657604714795638809),(286,8892389103253648261294),(287,129208120270962),(288,130307833036989),(289,792352958149339777467081490464),(291,3288653839),(293,100615985537169),(297,106665178718322),(300,86869740363801),(307,12550660142),(310,15705333875),(311,1010265462141132823407404638240),(312,9150296712868308394014),(313,70729097265501268822294642),(320,123705662242846),(324,134705409581170),(325,124808731189362),(326,14295916658),(327,120410819158130),(329,864778000343892001),(330,72844680538322124993282214),(331,1841990940500246534),(333,14161174642),(334,102816619585650),(335,136905641074802),(336,102816350888050),(337,9150593988386597568662),(338,120410080493682),(339,2515308503280075556285756197109812),(340,950359589014364275),(341,15436898419),(343,1117016966630621298),(345,842273746773524594),(346,1916979),(347,1080966727188471920),(348,8670983145520625107058),(349,9150666051479267647654),(350,1917122),(351,127008694288498),(352,124259109585010),(354,127247965455200005283831830),(355,15705260215),(356,1786002),(360,15704703090),(365,100063209275446),(366,1805998431794724936),(367,3752698900210844180194217607561247),(368,8634112174819372351602),(369,102816686727334),(372,842273745968218226),(374,124252666609715),(376,16926990841650492131721238),(382,136904366006386),(383,1747451636638908488),(385,1058466873409659082),(388,15052993577442018426905),(389,1581239),(390,10671546392),(395,120411020378226),(398,8782530970267713599941270992846879),(400,1116998273120780440),(401,69520134538887693346340978),(402,986399381619105906),(403,102816619053134),(406,990912325082046578),(409,1013430326775996573),(410,864793943195000865),(411,56524071293057989585592434),(414,1116999372498002066),(420,878307490922766367),(421,14161666199),(422,1008893187748659233),(423,121510196109427),(424,15200626076827051622417),(428,129207717347474),(429,1098981675721973874),(433,1917106),(436,1117016964818419826),(439,9150602976892477169778),(440,3793251322183958784928602422239246),(445,1053966572316999862),(446,1099002566443196530),(448,120960977158258),(450,4787218187493858706623236904632334),(466,116561924391106),(468,1058466873409683661),(470,846779546565165170),(473,309519165923789312967666040849),(474,842274297670320242),(475,16644595826),(477,1035946675645587662),(478,118761148981399),(479,1098993770350174322),(482,842273747109036146),(483,842274297670189170),(484,8670816494190054449266),(485,1080993118353334442),(488,120411019985010),(494,1053962723422486682),(495,846779546565009522),(496,128657491869899),(497,120406859235442),(499,1017916332539568242),(503,113813212414094),(504,118761148956823),(506,1080969472007086127),(508,8670987648019868377263),(512,119859720986781),(513,100617461899378),(515,1523827),(516,9150621011632421527616),(518,13960241230),(519,14832845006),(521,299616552525263421529146122272),(524,581901340000777805130947379314),(525,995408780903792754),(529,8486344547653704138866),(532,136352462159986),(534,1917109),(535,113811198828690),(536,132505044336841),(538,8892344068353730928655),(542,124255217016946),(543,986388384623804530),(544,1008911880251703329),(545,1058472916629209118),(546,72543814313632103021019278),(548,120960977551474),(550,7158183480145871085682),(551,8523382169133691535474),(553,1042382087290659613793833115686),(554,107214867447922),(555,118757927313522),(556,8633950027639795433586),(557,842273747041992818),(558,7859263322892843270280),(559,9187564043223227007144),(563,119310703411353),(564,119858982264886),(566,36723858606824665919647665611294736520),(568,6936818044912748806259),(571,1121511768352768114),(577,16376160370),(578,12987052816778052313120),(579,1058472920119394418),(583,136355885293683),(584,6899902032168378056819),(587,945868085222645907),(590,123709622419650),(591,1121523314701467842),(592,15772180650),(593,765690009562390577),(594,1785971),(595,1069686582993772866731728175118),(596,1917043),(597,129205704024239),(598,124257364500594),(599,121510599205058),(600,13087752307),(602,8670811988390866919538),(608,869297544567668850),(609,123159933321309),(610,96722736381154319414001696),(618,995415927595483293),(620,463043376060961994285355622414),(621,873798944970596518),(622,869297544567799922),(623,1058472916428152946),(630,1040456322385174642),(631,98968060395688),(634,1040451924539949206),(635,12215115830),(638,194621209395299),(639,8670956108524597166144),(640,15705358563),(641,8670843515787281645682),(643,8265006138415116664865),(645,117108257243250),(646,1013426478418247825),(647,69823288434587174737920102),(649,121510599155912),(654,1117015863091757145),(656,1080990919330308294),(657,873801694353506418),(658,842273747646120104),(662,6899906535768945041562),(664,13208413748962376736809),(666,1053962723153625202),(667,14757953769650516557876),(668,869298643206906003),(671,65893098771575330949005467),(673,1040450825162973326),(674,986399382491603098),(676,1117024664621220008),(678,842273747041968252),(679,66195846811884692344004763),(680,120406858940439),(684,8671005648673207345294),(688,1080992567254687822),(689,1013430327245922507),(694,16644915320),(697,1013431425616593053),(698,810744151738220686),(703,129207784317098),(704,1080993118353318063),(706,65893357062023359596052636),(707,8080516178031825715357),(708,98967926169768),(709,98967590600871),(710,1085466478256726191),(711,31131869222130632009891854),(712,8670956116774357254286),(713,1013431426891849922),(714,102816485187731),(718,542278190656160757165270925459),(723,136355885252788),(724,126456119107681),(744,1695927),(748,37783396393906147640672288),(763,1008926723725811808),(766,2312442300355490579888528234397714),(769,15089887040847405711394),(770,3449143),(772,3514655),(774,12886425664),(779,3514649),(781,14206428078128464511811598),(784,3383583),(788,8265118726203019632697),(789,3547423),(791,14647165183078376472610),(795,136355885252793),(802,3481903),(805,98967590600828),(807,3383607),(811,3547447),(817,3547457),(820,10604396574),(821,15436234854),(836,10470178844),(838,3383655),(840,3481959),(848,299615645646426766220542205984),(849,15704670314),(856,36573843403009611417452576),(857,7158178970498392891547),(860,871584749101432061770966245408),(865,869298093518168209),(869,1035941176275222675),(870,1053945129088696474),(876,1080987069696835665),(879,1121523314097250473),(887,8855495625551522644155),(920,1121524412870746278),(923,34156139261156903793066016),(941,102815008792729),(942,14295441555),(944,12215009334),(946,12483444794),(948,12886097984),(950,96718529974000387191210001),(951,873804443132616861),(955,14630928474),(956,15033581664),(959,23879015370781403396653070),(963,123617277192009961460531234),(967,932347937874485393),(972,1040451924406165709),(975,1080993118353596618),(978,124806851977367),(980,19647258394225192691089440),(981,12323397862743259406350),(1006,1917114),(1022,15705260227),(1029,1835104),(1033,1917111),(1044,1196147),(1049,15705161806),(1058,1917146),(1063,1008905284121591904),(1065,279803768244540444497489870862),(1068,1917074),(1072,4422040710329475402731867395538966),(1073,19647258430245742634549270),(1080,8855473083357954695207),(1082,9150621011629736509529),(1085,1040455772025577647),(1086,1945611670450126886),(1097,1058466322848080019),(1098,8670987630975357657242),(1100,299616551934913580619228512281),(1103,9150621011627119288416),(1104,19647110820264355939172366),(1105,986391133402898577),(1108,1058459725644046478),(1109,10551974489564368805902),(1110,3449209),(1111,36573843362462369485094944),(1117,3383599),(1118,299615645461932311582196629529),(1122,105563787812928),(1126,11437445227251558137903),(1128,1058466873409683663),(1131,1085496717980852429),(1132,12483493912),(1134,539799891397208676114737872910),(1136,1058448728514674830),(1140,11806425149669892284448),(1141,96768164479022),(1143,2398324453952106733582),(1146,1008911880251637793),(1149,1040456322586566806),(1152,810742502202245148),(1155,1445681871819423758),(1157,1044962122311065775),(1159,106113543651481),(1160,87971601784974),(1162,3514721),(1164,2398328957002448101393),(1166,128655343992862),(1167,86322065391674),(1168,1786042),(1170,1196156),(1174,14765744323),(1175,36574286084320138514333728),(1176,36572404367797585294180384),(1177,19647073926779507122053142),(1181,1040432131183337622),(1183,12483739702),(1184,14631256189),(1186,15503917263),(1188,1597590),(1189,4464548965583463874585),(1192,19647258394225192422604814),(1193,120407261962387),(1194,3383631),(1195,124807120396443),(1201,14630977560),(1202,19647110820264355939139598),(1205,11437274089914821189654),(1207,842274297670213779),(1208,3481969),(1210,8043600154838469697559),(1212,14497112214),(1213,1035947773276839975),(1219,9150449853955188408377),(1220,13872496542762679066649),(1221,55616786528941771532173456),(1224,10551893420373096783894),(1227,13872496542762075086873),(1228,87421510336535),(1229,13208332681418425950255),(1231,1058448728581857422),(1232,544751652587908354480348020884),(1233,120410080764051),(1234,6899798441680232259617),(1235,279794095952431733781381193750),(1236,19647258430258388293386262),(1239,103915594293390),(1241,14698438810),(1242,118761148981398),(1243,123708951306390),(1246,3449191),(1250,4612122915974116999197),(1252,123705729687694),(1254,14094508182),(1255,120410617782426),(1258,1116998273120706712),(1263,118761349963929),(1272,1013412731167121555),(1273,1058466322915647686),(1274,1013430326775750810),(1277,66796730598392923030765590),(1282,16926990841650492131688462),(1283,11806479192865420607517),(1287,279803768576604364068803043350),(1289,127007687565462),(1290,932332544308986001),(1294,2292152473388800892537029227970585),(1295,1058470170803519662),(1296,1085494518957400233),(1307,14094090329),(1308,8486331036855090659496),(1309,864776896872423488),(1311,13208413754460270772294),(1313,7121285486749087408281),(1314,116010826260627),(1316,136905641050262),(1317,136355885252797),(1319,14093443095),(1321,1116998272919207993),(1323,102816619479187),(1327,299615645461932312131952443417),(1329,119859653353536),(1332,15704965174),(1339,851282596369686674),(1342,127007485812883),(1350,16926990841650492131713038),(1355,1040455770481967273),(1357,12214558774),(1358,14631223350),(1364,986403780672577695),(1365,1116992773347090489),(1366,1058448728716075162),(1367,102816485294234),(1369,1085481321395208337),(1370,1058449279075868826),(1373,124807925784691),(1376,12214255646),(1377,1932165742687092768),(1380,1058470170803527855),(1384,8117414157133615882380),(1385,1040428282691272873),(1386,103366643761299),(1389,102266662387880),(1391,13020586135),(1393,864795044317896860),(1395,1121496924475826326),(1396,126457931743382),(1397,1035948324644380819),(1400,931005871429635980159749652510),(1401,14631305280),(1402,106664373141646),(1404,119857438974042),(1405,12986944727088460570656),(1406,131957301944492),(1407,102815075917971),(1409,87421376192536),(1410,127008761307302),(1411,1612398074918617126),(1412,13893132430),(1421,8486511180284925698087),(1424,927844338112880718),(1427,2398324453952576544793),(1429,12987070831177165439005),(1430,136355885293748),(1431,1085496717980573866),(1432,12322934001327489499150),(1433,8855365002462174257199),(1434,7600923336362504347663),(1436,986391134678106271),(1438,873795096478564498),(1440,16644522104),(1441,837768498281513018),(1444,465521978694990563564387024926),(1445,810742502202261534),(1448,36574286124867380446691360),(1449,8855301933380122583070),(1454,1008893188419584033),(1456,127008760971335),(1458,131957167505554),(1459,119857237205085),(1460,9150566928848098377817),(1461,87971601817747),(1464,12282224786),(1472,1085496717980590253),(1473,12987016787981905813536),(1474,6789108968389117878408),(1475,8265010643666361106462),(1479,65289410719586457463455889),(1481,1117024664621359272),(1482,1008926173902381086),(1483,1085496716705767622),(1487,14631026718),(1488,119861063303371),(1491,12483543070),(1493,842260551761551505),(1494,12483428368),(1497,109412682432649),(1500,7600878300365559554063),(1510,1117019159747502185),(1511,1062978719843836079),(1515,986394433817034909),(1516,981871590655615127),(1521,124806650757288),(1531,990912328102273181),(1533,195611453197918226425913270297),(1537,1040432681274720431),(1538,13208413754460270772262),(1540,8375664084311025746090),(1541,66195846802871445708161179),(1545,810742502202212376),(1546,1053941280395296874),(1547,846779546028318867),(1551,8486430115490425069607),(1552,1769667),(1556,69518842685763405895426071),(1558,38219483530618670629929661365341126678),(1560,2398328957001978265617),(1563,15436824678),(1565,15705309280),(1566,15034171488),(1574,23878056036510077672480790),(1579,14496981139),(1581,873798944500736151),(1583,842260552030011537),(1584,986393882181984320),(1586,12987070831177367224352),(1593,1085496716705767594),(1598,57128054056024804384047118),(1604,15571148995),(1605,72846340961464289745772680),(1607,16107651184),(1608,4543769840547211261093262703976465),(1612,16108044400),(1614,16107913328),(1618,1008911880251736097),(1621,15704768542),(1625,14630912016),(1628,13825949774),(1630,34154552728566677006180377),(1631,1085494515534741673),(1634,711654513232846881),(1636,9150422813660022513722),(1640,2312442301262406305528384630046738),(1642,106665178751155),(1644,8634062628076712738963),(1645,127005942538415),(1648,120960977428627),(1654,15033909344),(1658,14631256210),(1661,56825306493165181198278796),(1666,34154552733070276633559054),(1667,16644784248),(1668,12987016787981637378080),(1672,1085468127255675049),(1674,60148524160373325248086104),(1677,9150666051479267721362),(1678,1053962723153625235),(1690,8265123235304366096417),(1692,279803768724178321057532600345),(1693,16926990787607296603275286),(1698,129205167022126),(1699,747675611052908593),(1705,14631419982),(1706,15436562534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75430d82110a99 0xb7c1e383b5015e 0xb7e3f28327008a 0xc041e380c70e1d) (w 0xfd4445837105d6 0xb7c42d85ed0bd2 0x11418587ff053a 0x6da16fc7e5064e)) (q (w 0xdc6030882712de 0xc3c32582330899 0x1c3c0308371060a 0x51c413816b000e) (w 0x50a119c30b0ffe 0xa7449d837185be 0xc9a1c3c7e50466 0xd44cf8143008a))) (q (q (w 0x44c49243898296 0x7f452b8b708717 0xe5613982c30c96 0xe7e0088c5b1275) (w 0x30c17481130375 0x209c1cf839513aa 0xdbc280829d0616 0x27540638386872b)) (q (w 0x1d641b785010616 0x42063c7e5072a 0x140414e8827025e 0xacc0b88326825f) (w 0x9cc161864b03fa 0x1d64063812f0286 0xbac18587ff072a 0x2372063c7e506de)))) (q (q (q (w 0x153c07c89af006a 0x2ab40cb83470472 0xb7c0a1821b067e 0xa741858827028e) (w 0x31e06382eb0fca 0x1e94097c38b05d1 0x1f941b780c70eb2 0x5c61c5845a818f)) (q (w 0x18840b883890eb1 0x8e407c83730cb6 0x8641e4845b068e 0xdc20b8c30b0ffe) (w 0xf7c17241978652 0xcdc2a641fd853a 0x65e0cb829d05ca 0xc44325817106c5))) (q (q (w 0x65c17580c7060e 0x1d62063c29d0652 0x2492097c0c7025e 0x31c3ac812f0192) (w 0xd1462d82e8818f 0x8cc3ac829d104e 0x8cc3ac838b018e 0x3c08240c7818e)) (q (w 0x3e00f80d900fa 0x1f63e581730e79 0x3263ac81730ffd 0x6da082c455036d) (w 0x287c111412f8962 0x88c11b821c82e3 0x6ec097810510f6 0x4160db838f071a))))) (q (q (q (q (w 0x4141e282190951 0x11d42be8520825f 0x32241c785570722 0x6ec1c6887b043e) (w 0x162a097c12f036e 0x322429382150402 0x1720b9c38d03d2 0x65e022805d883a)) (q (w 0x7242f485ed0a91 0x13841cb81731912 0x6ec4d9892d0222 0x41409783990736) (w 0x17143bb4105836e 0x4164928105025f 0xd8c3fe833b0549 0x6ec0db838f02e2))) (q (q (w 0xa442c741739052 0x7e44a4817d015e 0x50c3b083910376 0x2aa416441e987fe) (w 0xf141c8821103d2 0x6ec0db838f02e2 0x416082866b1052 0x10e44038aa9009d)) (q (w 0x5cc49286ef0b8a 0xe641c8840d1612 0x200c0dd838f02e2 0x6da082c1b7020a) (w 0xcec25b417181f6 0x5c425583630ffa 0x4140db838f0722 0x46e08d89b2820b)))) (q (q (q (w 0x5c626d800b0209 0xa0b9cc8b0285 0x245401e84850172 0x12fc3c4886b0c12) (w 0x332444c86f28007 0x336c0a141e98fc6 0x7ce0f9868683f3 0x1de2100c48105fd)) (q (w 0x170412c421b8182 0x2e7c1298bd6843b 0x8743a18cc5174e 0x6ec0b2416d82da) (w 0x1a244a9830b0ede 0x8760af8953076e 0xedc2e2876f0e45 0x5dc10e82271242))) (q (q (w 0x5b62f580e302da 0x138c0b6809b12c5 0x5b65b587788137 0x2b7a0bbcaff0ef1) (w 0x17c4405421d9366 0x172c41e409b8136 0x126c07183b6843f 0x2e140e042239842)) (q (w 0x26c11180150632 0xd941b3864a844f 0x2f8c20381648467 0x17040b242378616) (w 0xd941b3823317c6 0x8da119c2270616 0x8cc1c18315044e 0x88c0e1809b02be)))))) (q (q (q (q (q (w 0x12645c742738136 0x9cc06080a10b3a 0x57c04d82230466 0x11b404a80ea8467) (w 0x24015811f19f6 0xc5467a80c10142 0x57c04d82230706 0x63a075c233044e)) (q (w 0x2d0c5f185cd0bd6 0xd941b3853914ee 0x3ae113830b01d6 0x74c27781d906d1) (w 0x7340e1411f97c6 0xd7c18a811f0056 0x88c0758a430bd6 0xae113815f0136))) (q (q (w 0xa1c2c484ef067d 0xac1138223038a 0x165400440eb8136 0xac143822701d6) (w 0x123c116812c81d7 0x2b4409d8093059a 0x1a4036849b0b3a 0x2e14078801700ca)) (q (w 0xc540e280a50182 0x2411b8cf480d3 0x26c11180eb00d2 0xac143822702be) (w 0xd7c1b28ada80d3 0x89c015828700d2 0x2d2c0b3884e8057 0x17140a040699202)))) (q (q (q (w 0x24e0b3880a80db 0xac02340eb8be2 0x2d245d340eb81d6 0x2bc40aa8b9e823f) (w 0x193c34886af0a32 0xcfc14882d30ca6 0x14ac2e3873d0432 0x1d5c221874f03be)) (q (w 0x47c0a180e31956 0xbac2f7875316ba 0xe0c18d830b00b6 0x1a40af80eb050e) (w 0x17c4015809b0d86 0x16c1ae8ba680b7 0x17c45c3836a81d7 0x3ae075805b0056))) (q (q (w 0x17c401585c116b9 0x5060b38046823f 0xac0a085f119d9 0x464055414181d6) (w 0x86c28580ed07c6 0x11c0b3801500da 0x1a40af809b0632 0xac0a0835d16ba)) (q (w 0x47c075805b0be2 0x33b40b38ba680b7 0x1a62f8802b037e 0x130426e81190209) (w 0x16c03480e3173e 0x17c401580470126 0x2c09487428057 0x262c06081c480b7))))) (q (q (q (q (w 0x29418a80698392 0x16c0bd809b02be 0xd32036c5f10056 0x17c4015809b0182) (w 0x3b410283828127 0x2ecc24b40a58632 0x294004802f01ce 0x514049834d012a)) (q (w 0x5ec04d815f027e 0x100403685f10056 0xbe2f8802b02f6 0x1b60bd810f0699) (w 0x1b40cd80310a89 0xde44c580ed0032 0x26c0af83670126 0xbc2f8802b02f6))) (q (q (w 0x64036813e8033 0xac0bd815f005e 0xf0423d40198be2 0x126404980ef005f) (w 0x5ec04d815f09aa 0x642f8802b00b6 0xbe24c802e8063 0xc641028a431241)) (q (w 0x5ec04d802f0036 0x24c01885f10056 0xbe02784448037 0xc401786b31241) (w 0xff409d84990a26 0x6402d80ef08ce 0x6c076837902f6 0x26c2f8802b0126)))) (q (q (q (w 0xc42c1840f02be 0x3bc23383fb095e 0x24c00d801900b6 0x26c2f8802b02be) (w 0x642f78b928033 0x3bc076831b0632 0x26c049815f0036 0x24c00d80ed06fe)) (q (w 0xd3200cc09b02be 0x5ec04d80190142 0x63a00cc02b0be2 0x169c07481bb0372) (w 0x2524285890f0bd6 0x6e04d8019018a 0x1a416580650705 0x71404380e901da))) (q (q (w 0x244400d83151292 0x64062890f02be 0xb4200cc0e30136 0xd3c0ab401b8052) (w 0xbe03e87d48057 0x96c12e82030b11 0x13e064885a8063 0x27d402381751189)) (q (w 0x57c0ab80c5004e 0x4d4011405b8032 0x42c630868902ea 0x57c4a9801900b6) (w 0x82c2e681f680b7 0xc340ab406580b6 0x57c4a9868902ea 0x57c4a980190ed2))))))) (q (q (q (q (q (q (w 0x133c05489a080d3 0x19403481c500de 0x6402d8391088e 0x17da02dc15f12a6) (w 0x2c0a032c10b02f2 0x1b5c4a4813502fe 0x1a600c83910fd2 0x545b881c5063d)) (q (w 0x118c22e844b01e2 0x17a400c850d13be 0x31424a897902be 0x4b40158134802b) (w 0x125400a84f9142a 0x1da200ac15f018a 0xae334800d02de 0x26da036c28d08e9))) (q (q (w 0x2acc0a1406f877a 0x12e025814280fb 0x50a043c0c1034d 0x133c15c4093850a) (w 0x58420389210fba 0x26e00c844103ba 0x26c02dc05b1241 0x141c2e3818a8137)) (q (w 0x26e00c809b0202 0x57c4a9806507c5 0x22a407e40658032 0x21c67a40498092) (w 0x19442280df0092 0x64285801b1292 0x16c203809b018a 0x248426781208093)))) (q (q (q (w 0x12400c80071842 0x13a003c09b092a 0x101c003802f0b8e 0x73a003c0190092) (w 0x82c1c089cf03fe 0x6465284410222 0x1714027402f800e 0x38c00c802f1a6a)) (q (w 0x1254610806a805f 0x13e61081c48093 0x57c016804901ce 0x13a024c02f092a) (w 0x57c1b08049039a 0x1260178495000e 0x3ca027c3490e85 0x13c0e280c10532))) (q (q (w 0x1c00c815f0092 0x15ca024c02f092a 0x13e407780a3002e 0x143404a80970116) (w 0x57c060875d08f2 0x125461080070032 0xd642e18c14802f 0x308400b81c3124a)) (q (w 0x126024802f092a 0x12461080170381 0xaa00bc02f092a 0x125400b8293033a) (w 0x5e017801902be 0xae23c85c10535 0x74099825100a9 0x15cc09c806f0782))))) (q (q (q (q (w 0x24423a834509f2 0x43462b83410056 0x57c0138259000e 0x5840b4802f03ba) (w 0xeea00ec019002e 0xccc00e8437033e 0x1c62b802b0122 0x640b0816904b2)) (q (w 0x760178017004e 0xae334816b0ed1 0x22c04480e30461 0x7424e8b2d0342) (w 0x17a4015810d0b2a 0x7740b08169004e 0xbc0038019002e 0x5fc4e48c12802f))) (q (q (w 0x14c0e281c10386 0x1da40568069001a 0x57c003801715fe 0x228c00a400d8032) (w 0xe0200ac017000e 0x17140718af900e6 0x26940c68109040e 0x643b4800d002a)) (q (w 0x1c00b815f15fe 0x1e3c11d830c801b 0x2bfc0068769031a 0x640af8007002e) (w 0x1a2400a80e0801b 0x643b4800d134a 0x57c003801715fe 0x5dc19a8156801b)))) (q (q (q (w 0x640af8131018a 0x560068007002e 0x4040b68183020d 0x5c00680150eb6) (w 0x1e0af8019000e 0x4bc006c21d1671 0x2bfc08282070212 0x33d200acc5f0312)) (q (w 0x5e0dd840702ca 0x54125818916d6 0x6619487dc802b 0x14da00ec8170579) (w 0x2741dc83eb05ba 0x2cac4cb85b1013e 0x35c06c84eb09ce 0x193c30b89150d5e))) (q (q (w 0x12a414882d50caa 0xae24482f906c6 0x50a017c2790285 0x1b7c0a14049842a) (w 0x14e07b8142809f 0x50a02ac0dd0285 0x9d410b405b898a 0x2b240a140658616)) (q (w 0x1ae13c80e480d3 0x1be0d781ad049d 0x1a2a039c62b0299 0x2c12044c4fd052e) (w 0x131c274408b836a 0xc241374091882e 0x24417d86030137 0x24841db812a813b)))))) (q (q (q (q (q (w 0x48a04fc5f3080e 0x28611f802915be 0x51c490809f0236 0x6ec091409f880e) (w 0x29f40dd40a38372 0x13342c9844e814b 0x27c3ee40a98996 0x2a42b184488157)) (q (w 0x17b442d40a9928a 0x32644580ad8b52 0x17cc267832d1249 0x101c05580c90e66) (w 0x3263f280ff1242 0x24fc17a85511351 0xcc419780c91116 0x101c07c89210fca))) (q (q (w 0x35e229865c8193 0x366431832b05e1 0x1f742e88aeb06b1 0xedc44580ad0be6) (w 0x2b649084070156 0x2e0c23f84b90241 0x1fc0df40dd9a12 0x112425c84d309ce)) (q (w 0x1254233885b07ae 0x2d438783d108fe 0x1f2417a80d9015e 0xb843f2888b104e) (w 0x2ac0648921015a 0x2b64a0807f880e 0x2b42e88aeb0ec9 0x32603f85c70156)))) (q (q (q (w 0x252a00bc087002d 0x5c46c81e90bb6 0x12e43d687e30faa 0x1a342f681ee81b3) (w 0xc5c0c283a70cb6 0x364267859303a2 0xe0427d8501045e 0x2b403f80ab02ca)) (q (w 0x1eb43f187cf080e 0x10a206cc0f90192 0xd5c0ed85fd00f2 0x218c69d82f106a6) (w 0x1d8c3eb87cf00fe 0x3644c387ad0fb6 0x1e605580c9080e 0x271422484d30e31))) (q (q (w 0x125423387d507ae 0x2d41e886f308fe 0x5942808079015e 0x2b403f84070156) (w 0x3244c387ad0f9e 0xe9203cc07f0b8e 0x13ba03fc467136a 0xb94173822903c2)) (q (w 0x1e603c860c8157 0x2b610589cd0831 0x10c03cc00700f1 0x1ee03d87d08193) (w 0x532066c0cd034d 0x2554343862b0f56 0x8fc3ee40d98cfa 0x2484203830b02ca))))) (q (q (q (q (w 0x22e0dd808a81bf 0x14544a2848d0a1d 0xd403940e19612 0x119427385430d0e) (w 0x11fc05283810972 0x82c50980af128a 0x296060808a80e7 0x3961a58adf02f9)) (q (w 0x2d0445e801711b1 0x8bc41d8d55191e 0x3e402180df0616 0x171c2e680191242) (w 0x5e185880b127e 0x145c1d48ac30d25 0x28dc46c83a708ce 0x2bc05a83d108fa))) (q (q (w 0x20446840e78416 0x3741d38cb913e6 0x18844de867d147e 0x2d0407381490c4a) (w 0x13ec6aa8c8f179a 0xc2c0b2820b0726 0x202c490804301be 0x174c2e3801705b6)) (q (w 0x5e00c830b0b9a 0x2c1a040c1b30111 0x1c00b408983be 0xab404140178bde) (w 0x77c02082d905ae 0x13ec073401f803e 0x1f3c203892102ca 0xc2c3d680df0fb6)))) (q (q (q (w 0x27ea020c0170faa 0x1d9407c808d146e 0xf64117820b0892 0x1f5402084071242) (w 0x91c2bd4041802e 0x17434689710a32 0x82c33e868109f6 0x1f3c49080dd02ca)) (q (w 0x1043e887d50616 0x1f8c06f87db0a56 0x1ec07180170086 0x1f7c29587d50082) (w 0x10c3f180df0fb6 0xdec4224017802e 0xc2c06f80170a02 0x119c1f8807e802f))) (q (q (w 0x532020c3a50756 0x18ac32b8149003e 0x17bc0038016803f 0x301442340178be2) (w 0x55a03dc8431096 0x17bc5b281151126 0x5c5d389210fba 0xf4c1fb844880ff)) (q (w 0xc2c49f40838f32 0x39e4a98b6481bf 0x1d92075c4510411 0x5c5d340ed92a6) (w 0x236410581ea81df 0x2d046478d55117a 0x101c03f8cb91242 0x1fe2f58ced01de)))))))) (q (q (q (q (q (q (q (w 0x8fc2f581a31a35 0x17bc077840700fe 0x245406e407f8fba 0xc2c03f8ac081e3) (w 0x4142504017802e 0x6400b807f8016 0x21d200bc0170f9e 0x180a00cc47f128a)) (q (w 0x297c46c40f385de 0x2eb207bcd551682 0x65464780f7084e 0x5e00b80ef0322) (w 0x5c11f81651241 0x33b42f584070616 0x346a00bc5ef0fba 0x7840a140ef8376))) (q (q (w 0x3f612b814281ef 0x50a07fc27f0285 0x9740a141018506 0x43e0f38142820f) (w 0x50a08dc27b0285 0x1340a1411f84aa 0x4860f18142809b 0x50a094c27d0285)) (q (w 0x914191412b84ee 0x4be57a8142825b 0x50a098cad30285 0xfe40a14133967a) (w 0x4e65c08142826b 0x50a09dc8e10285 0x91451c413f9216 0x51660b81428283)))) (q (q (q (w 0x50a0a3cc090285 0x91421141559816 0x57e688814282af 0x11620b2c2450d99) (w 0x9143654167848a 0x5ae2ba814282d3 0x50a0b6cab50285 0x22540a1416f955a)) (q (w 0x5de15b814282eb 0x33620bccbcf0285 0x32fc0a1417b848a 0x5fe2a7814282fb) (w 0x50a0c1cc030285 0x16340a14185852a 0x62e54b81428313 0x50a0c6c4b50285))) (q (q (w 0x16040a1418f8a06 0x6562ac81428323 0x50a069c0d30285 0x4940a140118022) (w 0x66e0f88142824b 0x50a035c06b0285 0x91406a419d885e 0x56e0ad814281ab)) (q (w 0x50a02cc0590285 0x1dc0a1419f83ae 0x6860f6814280ef 0x50a0d6c2450479) (w 0x1940a140318062 0x2ae055814280cb 0x17c406f8007002d 0x5c03c8ba6802f))))) (q (q (q (q (w 0x37e078866080f3 0x102078c0170be5 0x5c30641438a16 0x164408a819c835f) (w 0x7dc117404d809a 0x112208ac921080e 0x81c0d68431041a 0x13408a85c707b2)) (q (w 0x1e420380fb1242 0x32c214404d81e2 0x6fa065c07f07c6 0x53c0858a37138a) (w 0x101c076820b0196 0x266a065c7e51242 0x193c34682d7149e 0x32c03c40ed83be))) (q (q (w 0x2ba2065c1af05ea 0x248420382070416 0x1e402680cb0b8e 0xae2026cb4119da) (w 0x3ec20380e709e6 0x1e402685ed1242 0xf643cf8302809b 0x136021804c80f3)) (q (w 0x10a2065c1430e1d 0x27c22180e78346 0xb3c0268455002e 0xbb42d7404d880e) (w 0x19fc32b88ad05a6 0x5c064409f8d0e 0x10e021804c81e3 0x13611f80e50051)))) (q (q (q (w 0x1f72072c49b01d5 0x13b40c040438086 0x3ee24d894481d7 0x1d641f7803511dd) (w 0x3ac24f83b10e1e 0x3ae41382cf01f6 0x38624f839d01c1 0x174407dc043127d)) (q (w 0x6ec0dc81928217 0x32439d41158906 0x372021c043002e 0x334334414f8cfa) (w 0x10c06484430216 0x17200bc017080e 0x3c448e40438416 0x24404d4017802e))) (q (q (w 0x3ec20380048123 0xca4002c921002e 0x141558190802f 0xc940dd80688137) (w 0x1a4155800507b2 0x12034c00507b2 0x4645b240c9831e 0x26e002809b0192)) (q (w 0xaa41ee40cd8952 0x3c60028aaf068a 0x1207dc22b0009 0x3514002410b8432) (w 0x64e1298004831f 0x1208cc1190009 0x45c00241118222 0x67619d8004822f)))))) (q (q (q (q (q (w 0x12084c1090009 0x43400241138226 0x6b619f8004821b 0x120d7c3430009) (w 0xd1400241b38682 0x70600b8212837f 0x120e6c29d0009 0xa8400240498092)) (q (w 0x74619c8004839f 0x120ebc017123d 0xacc00241d993e2 0x4b6096800483b7) (w 0x120eec3250009 0x2b5400241a5834a 0x4d609a800483c3 0x120f1c35b0009))) (q (q (w 0xdbc002413b8276 0x7a6292800483cf 0x120f5c52d0009 0xeb400241ed86fa) (w 0x7c61da800483df 0x120fbc3bf0009 0xf9c0024145828a 0x51e0a3800483ff)) (q (w 0x120aac1550009 0x2eac002415782ae 0x81659080048407 0x12103c9570009) (w 0x594002420d8ede 0x59e0b3800482cb 0x12109cbf70009 0x1614002421588b6)))) (q (q (q (w 0x8662388004842f 0x120b6c16d0009 0x5d4002416f82de 0x86e2c3800482eb) (w 0x120bbc1770009 0x5ec002417982f2 0x87666a800482f7 0x12111cce10009)) (q (w 0x5fc0024227864e 0x8a6171800482ff 0x120c2c1850009 0xf7c002422b85d2) (w 0x8be2488004845b 0x12119c0170bf9 0x16c002423789b2 0x8ee256800480b7))) (q (q (w 0x1211ac2350009 0x1374002418d831a 0x6460c88004847b 0x120cac1950009) (w 0x34c00242458e62 0x6a60d4800481a7 0x12008c0110009 0x4940024247955e)) (q (w 0x1ae0358004824b 0x12125c5230009 0x99c00240998132 0x56e0ad800484a3) (w 0x1202ac0550009 0x40c002419f833e 0x18603080048207 0x12129c9a30009))))) (q (q (q (q (w 0x14c00241a18342 0x31e063800480a7 0x3a0fec1fd0009 0x34002400f802e) (w 0x3600b8cd0800b 0x61a00bc017003d 0x33404d801f8a02 0x8a2066c09b1026)) (q (w 0xd8a07bc31101ee 0x63c2544255831e 0x95412cc19304af 0x96e0e2836c84ab) (w 0x44408c817f0202 0x4ca080c1ad037e 0x40407d81cf0312 0x954066806b01c6))) (q (q (w 0x614155819e80d7 0x4060c7816f042a 0xbc0f4825b0359 0x86c080811902aa) (w 0x204c185818f02be 0x1294035c06b019a 0x6940dc81be819b 0x1ac0c788448203)) (q (w 0x1ac5b2884482bf 0x57e066815f034a 0x6b20bfc19d06c5 0x2d9c1a841898326) (w 0x52c1038cb30c42 0x32745cf80350096 0x3e44228191032a 0x1c035815f0be6)))) (q (q (q (w 0x4cc04681a6832b 0x8f40328be30236 0x1ac2f98135031e 0x2114066819502be) (w 0x682032c80b00d6 0x2f620afc14b006a 0x29240744195840e 0x63c0808b65012a)) (q (w 0x63c0c88101032a 0x19603280cd00d6 0x2d92074c0b512c5 0xd4029419d834e) (w 0x5260a4814d01f2 0x19603580651089 0x524057814312e9 0xbd402d865b0c42))) (q (q (w 0x31cc3db85ef0fda 0x2d4065419f831e 0x196c3108149015e 0x17bc3ff82f500b6) (w 0x12940cf85c50f92 0x494035806518e6 0x179c0358b9f031e 0x1f447a40cb80ca)) (q (w 0x63c03280cb0bde 0x32e155813480fb 0xc05c820109cd 0x52401e848515f6) (w 0x196c3308621122a 0x222c3ff82f500b6 0x1e24426886b1076 0x69c3bb40038f92))))))) (q (q (q (q (q (q (w 0x196c3108149015e 0x212c3f682f500b6 0x2e7c00185c50f6e 0x19403e85ef0196) (w 0x1ac2f38c3d00d6 0x81c064400380ca 0x17bc0018ca5026a 0x194035807d0196)) (q (w 0x492001c06b108a 0xf60c781350b52 0xaac01e806b043d 0x16201ec00300d6) (w 0x7dc16186371742 0x10a45ec809505ca 0x7bc03083ff0be6 0xf411381cd042a))) (q (q (w 0xc185806b031e 0xf6001806b058e 0x47c0e983070451 0x128a02cc0f70092) (w 0x1fb40a58375006a 0x198c31585c50e8e 0xd1c2618b830d0e 0x7bc03080c701f2)) (q (w 0x89c185818f02de 0x21142f38177039a 0xc01e80cd00d6 0x20f42e280c6807b) (w 0xc066806b007a 0x56a001c251000e 0x34740db403d8556 0x17b457e405b831e)))) (q (q (q (w 0x8bc0bc81750446 0xaac001805b01e2 0xa3c259403d807a 0x324280405b8996) (w 0xc02d820b055e 0x17b40c8403d807a 0x32401e84a480b7 0x55201ec03d108a)) (q (w 0x95c25482ab0afe 0x57a032c4a5007a 0x14fa035c03d01f2 0xdb203ec23d0236) (w 0x8e4081807d0162 0x75409d80fd0096 0x30dc64e852b0a32 0xf40358625137a))) (q (q (w 0x63c092806900ca 0x2d92025c19109f6 0x2e7c0c7804b03c2 0x12e00185ed00d2) (w 0x12c2808065030d 0x2d92025c04b108a 0x69a034c03d0232 0x4d40c78133032a)) (q (w 0x6540d3811c80d7 0x19401e8135040e 0xc2f680690096 0x2114032801f007b) (w 0xc2f48007007a 0xaac02d401f84a2 0x7c00183ff044e 0x7c10e816e807b))))) (q (q (q (q (w 0x100c11c82168097 0x63c0f7820700d6 0xf409a82ab031a 0x218202dc01f0096) (w 0x17143f6884b0602 0x9c0a380ab015e 0x31c035805b0472 0x81c0f785e9068e)) (q (w 0xc2c04d81350556 0xf40c7801f0006 0xc2f6804b01f2 0xc409801e8007) (w 0x5bc1b1400384a2 0x284a013c259003f 0x8bc04782470552 0x8e447d80fc807b))) (q (q (w 0x91c154816d0012 0x9c0c8822f011e 0x4c2004c003003e 0xf402880090252) (w 0x9c00f800300a6 0x69409940098952 0x2401381af0472 0x6941448114807b)) (q (w 0x3ec01e84ef0316 0x9c0018009003e 0x66c47d81388013 0x8bc04b808f09de) (w 0x240be816f048e 0x1fb200fc2570006 0x1fdc3ff86d31922 0xf60578a04804f)))) (q (q (q (w 0x8c200fc01f0951 0x64c14d89450332 0xc00f81b70496 0xb2c0fa82308097) (w 0x160c033817280a7 0xe8c3ae82410642 0x6dc14d82311496 0x1dc29e80ff00a2)) (q (w 0xc2f7805303a6 0x7c0d980490012 0x7c0c9804b031e 0x5fc004c01f0202) (w 0x3bc001401f831e 0x14e004804b8232 0x16e046809508f9 0x22a029c0530949))) (q (q (w 0x24032c00314fa 0x24c028812e80cf 0x14c004811902aa 0x142034c067003e) (w 0x2aec08380fd0126 0x4d4103811d00b6 0x14c004806700d2 0x16a029c4a9003e)) (q (w 0x3f4099843d0a3e 0xc029801f00b7 0x12c42240698012 0x14c00180550012) (w 0x8fc2bf81328097 0x5aa035c00309be 0x24c0178051085a 0x12c035817d00d2)))))) (q (q (q (q (q (w 0x2400f80530006 0xaec0fc400980ce 0x874008401f821e 0x2400f826d031e) (w 0x7340b8404b8006 0x5c40084053821e 0x43c00f804b039a 0x5c200fc0030012)) (q (w 0x1241368a2103d2 0x2400f810f031e 0x51c0d5404b8006 0x3f40c2802f0306) (w 0x2400f810f0096 0x14c008401f8006 0x7c0e681f903ce 0x13d2004c0030012))) (q (q (w 0x8bc0df808f0552 0x4612b8003048e 0x1d443a383b30d91 0x1d4c3ac8b530e92) (w 0x4600884a4803f 0x8640e185eb06d9 0x712017c1110232 0x1dfa017c02f0232)) (q (w 0x1a8c0fd83cf16c2 0x75c10281b50cd2 0x12e07c8003021a 0x95c008802f0949) (w 0xec402740118012 0x4f2017c0030012 0xb410788eb00c6 0x2454110402d8252)))) (q (q (q (w 0xdd42b086610072 0x1b640138d470e6e 0x2140168051003e 0xa7c23c83a5015e) (w 0xebc11884770b66 0x17a4019841b0536 0x1504090804f0bd6 0x72c1f080030012)) (q (w 0x64c1a3836d005e 0x1542f581b70496 0x2402481d30022 0x7e00881010006) (w 0x23404a8a4903c5 0x4400481d1036e 0x19400f4027803e 0xbe103804a805b))) (q (q (w 0xa01cc36d0311 0x514097404980b6 0x124095823900a2 0x242f5802f0072) (w 0x9c00f800300aa 0x7e0038011005a 0xc00f80550859 0x4600485e70022)) (q (w 0x5bc0b681eb15c5 0x91409f401f8616 0x3dc07e801f04da 0xc1c0188059042a) (w 0xc004810f0452 0x2284334401f8022 0x17a42204027806a 0x4c185810d004e))))) (q (q (q (q (w 0x3f412f831305d6 0xc400f80f900b2 0x43c0048229060e 0x19a2013c0030022) (w 0x584450815301a6 0xc2c00f80f9004e 0xd418982eb0026 0xc402c80fd04be)) (q (w 0x43c0048229060e 0xe12880030022 0x263e488cd10ed 0x105421a84390441) (w 0xd400185910822 0x214c1f283088023 0x1c5a009cd39141e 0x13241e684b90426))) (q (q (w 0x1a1c33c8b311706 0x2743c38372803f 0x9e048826104ca 0x1022016c65b0cfa) (w 0x25ac37d402f8616 0xf641294031983e 0xa411d80d08073 0x77c09b4049847e)) (q (w 0x1ebc3f587f5016a 0x307c65e404b8e7e 0x12c37a404f82b2 0x2ee402280308097) (w 0x9ac32d89650c9e 0x3e4115403191d2 0xc4c8814b015e 0xc02280e3044e)))) (q (q (q (w 0x1ed2028c0e3044e 0x122029c6fb05e6 0x7c3e4404981c6 0x3414614897b1636) (w 0x7e4748663008a 0x7c37d804f0f69 0xc4474865b0c42 0x1d2406e8b9e803f)) (q (w 0x198448a801f0e8a 0xc024804b11d2 0x7e07180330882 0x28ec57981110701) (w 0x1fac37a8d390972 0xc39f87ef0f5e 0x2c6a027c0e30066 0x3134310897b029e))) (q (q (w 0x15607180031322 0x82c1e8805d0c51 0x25d41798a9a80b3 0x154057805912c6) (w 0xc022826b01c6 0x1cea029c0530066 0x13c02986e905e6 0x7e2208049003e)) (q (w 0x19f411286030121 0x77c3108c2d0c36 0x22ac17b82ef016a 0x1ffc59a87f50096) (w 0x1fbc3d787eb0dea 0x110439f87670fe2 0x21740138876809f 0x4dc58d81df0e0a))))))))) (q (q (q (q (q (q (q (w 0x19f432d804512ca 0x1f22029c9910c42 0x1eec3dc86f1004e 0x196c33e806f00a6) (w 0x264431386210c8a 0x1b9a013c04512ca 0xf8c23f8111138a 0x1bfc387896307a2)) (q (w 0x14e05780e3016a 0x1f2402f85c512e9 0xc01380e300a6 0x1a644c480ba80a7) (w 0xdcc3c385db0d16 0x99434a86b70cb6 0xb5c59380170c9e 0x307c418883b016a))) (q (q (w 0x1dc441586fb0f6a 0x152c0718053105a 0xb2029c5710006 0x16649982d70c9e) (w 0xa4407684fb0245 0x193c5cf82d30416 0x1d2c39a80e3005a 0xb600181df0eb2)) (q (w 0x934048803f052d 0x196c33088bb122a 0x2cc05b802d06ee 0x1d3c3ac81df00b2) (w 0x1ba43a287490e76 0xc02987350e96 0xb42f38aaa805b 0x1240278441003e)))) (q (q (q (w 0x40e0401f8006 0x18bc16c863b0466 0x189430d82250c0a 0xbbc0ac81df185a) (w 0x1fd402582f702c6 0x1ebc3f586f5166a 0x38c39f87670fe2 0x281c38b40018006)) (q (w 0x21c2016c7c9014e 0x196c01681370bda 0xb64c880310c42 0xc63e4805f08d1) (w 0x38c001802d02c6 0x2c9c2f68b32805b 0xb437d87b5183e 0x12400f80010006))) (q (q (w 0x9ac140402d8a96 0x2e7a01fc0031266 0x77c01f80af015a 0xb4374873b0e9e) (w 0x7c000800301c6 0x2aaa016c54b0092 0x124000802d0bd2 0x6003801f0a96)) (q (w 0x292c1e58b2f08bd 0x7f40db81e50596 0x7fc1608a4503e2 0x73411f848703da) (w 0x5a43b4401f81c6 0xb6000801f0006 0xdb4127821100c1 0x7f40e481c703aa))))) (q (q (q (q (w 0xc071812d03e2 0x75411681da807f 0xd1c0f78211049e 0x196c01f82eb06e6) (w 0x14431386210c8a 0xc0718227008a 0x37c5cf404b803e 0x13e071800311d2)) (q (w 0x1d4c2f385a90ead 0x7c0718227009e 0x8443d4404f8e92 0x1d4c1b6826b00c2) (w 0x7240e381d5068e 0x4b40f881fd0bce 0x12c02782eb04e2 0xc0718441005a))) (q (q (w 0xca025c001003e 0x196c01f82eb11d2 0x14431386210c8a 0x38c1138003008a) (w 0xc0b48668809f 0x7c016804f003e 0x1c000804b0bda 0x17a016c1bd0003)) (q (w 0x211400d8291007a 0xad44d3401b86c6 0x94179801a807b 0x38c001804514d2) (w 0xb422080011066 0x9c17980248037 0x9c05a8024804f 0x44198a690006)))) (q (q (q (w 0x6e00d802d0882 0x6e00d80011955 0x58c01e85ed0065 0xc00081bd14d2) (w 0x32ac003801b0046 0x600088130002 0x38c2f381a316c9 0x45c46283e28037)) (q (w 0x9e071800115e6 0x2641f181050009 0x24cc54e4005822e 0x1c057897b12c6) (w 0xd463e402d84d6 0xc0ae81b3037e 0x400d819c8097 0x9c001802d01c6))) (q (q (w 0x4002801b0066 0x14d200dc5f301c6 0x4016c845022e 0x6e2f380e30036) (w 0x130a027c0e301cd 0x32cc2738015802a 0x24cc32a8269122a 0xa9a029c00705ae)) (q (w 0x252c45782b10a5e 0x6ca02cc92f024e 0x3202dcae90516 0x195c34680090a62) (w 0x139c1aa86870cfa 0x16c0848b67008e 0x1c071800309f6 0xd1c3c4886b09ee)))))) (q (q (q (q (q (w 0x139c00a86b88013 0x2cc02c8009013e 0x213428e8053015e 0x38c003888b10d6) (w 0xc4bd8c3709ee 0x176c5a8400992c6 0x212c5b485d91296 0x1c4b180090b8a)) (q (w 0x30f40718005009e 0x38c01680e3000a 0x6c52980270002 0x8fc0d484288013) (w 0x38c002400d81c6 0x17a400440158002 0x14642e28bcc8037 0x2dc010808100f6))) (q (q (w 0x24cc1248d050166 0x22ec346897b186e 0xcc13588e90cb6 0x38c00180570a96) (w 0x2401380230bda 0x1c00a801b14a6 0xf200ac00109ee 0x17c01983e3015e)) (q (w 0x2401380e30046 0x45c0018015000e 0x2600485ed0002 0x2600480151089) (w 0x38c00180cf02ad 0x44c0da4015803e 0xc067816503b6 0x400a80e3039a)))) (q (q (q (w 0x1cc42240018012 0x89c0c0873f0fde 0xc071800107fe 0x2d407a814c8013) (w 0x1ebc3f787ed0ffe 0x319200ac73f0dea 0x1bac37e801b83e6 0x3ac47786ff0e02)) (q (w 0x127c04180750006 0x11fc070803501c6 0x6c3e44021928a 0x1d7c3dd87b70f72) (w 0xffc11380030042 0x38c24f808300ea 0x251423f80e1006a 0x2e5450e87488037))) (q (q (w 0x9ac00d86e90e76 0x20c01a847f002a 0x127c07089450066 0xffc113800300ea) (w 0x562f380e30002 0x38c1ec81dd16c9 0x48a010c0010037 0x8428080e30326)) (q (w 0x2bcc010c5e7002a 0x9ac4bd8b268047 0x9e54e800312c6 0xb607183ff044e) (w 0xf64ba80e91535 0xcc00080210059 0x845cf80150046 0x2a415f40158bce))))) (q (q (q (q (w 0x89c00180d50012 0x2600080e307fe 0x1fb4010c4ff0b21 0x6f469d85c501f2) (w 0x2d400487f503be 0x1cfc37a87af0ffe 0x89c00a8a530006 0x26071800107fe)) (q (w 0x89c00180d50579 0x8e071800107fe 0x38c016c0390851 0x22400840478002) (w 0x182411d814d09f6 0x1a5432a80f90852 0x5c16b8d3b0d0e 0x89c0018c3712f6))) (q (q (w 0xc61880e307fe 0x9c0198a9d0023 0x8c0048a53008e 0x41ff8227002a) (w 0xa8c468400981c6 0x89c02f820b02c6 0x2401e80af07fe 0x41ff8227002a)) (q (w 0x61c422400981c6 0x8c00480158a02 0x38c00083ff044e 0x2e7c01c86688013) (w 0x1c00080091956 0x38c08b80208013 0x6ea010c7ff14c6 0x38c1ec807903ba)))) (q (q (q (w 0x26640898b64804f 0xbcc6828933006a 0x32744b1897b04d6 0x89c27b80230006) (w 0x2401380e307fe 0x42f380210002 0x45c0b340018012 0x8e07180218006)) (q (w 0x442280090002 0x38c01088448003 0x38c04c84288043 0x9c0898428804f) (w 0x1c07180010012 0x20c40cb88508003 0x122004c0030e9e 0x1bea01cc0010616))) (q (q (w 0x3ca01ec151032e 0x4c0d880db04c6 0x1074022805517f6 0x2009c0b50006) (w 0x4c41c40478bd6 0x1464284852b113e 0x38c05a80170d2a 0x13ec01e800303be)) (q (w 0xc2c1058009030e 0x17bc01980030072 0x2602380e30002 0x354c68382f9026d) (w 0x258c00180b512f6 0xc2c01c80470012 0x22f43a440098002 0x1ba43a2874f0eae))))))) (q (q (q (q (q (q (w 0x17bc01980390012 0x38c01880470002 0x42f880010616 0x4e2f880008013) (w 0xe642280431875 0xca01ec07110ed 0x407185ef0072 0x20cc0048003008a)) (q (w 0x2465580130012 0x4e071804c8013 0x189432a8617001d 0x2a3416a82f10056) (w 0x2d44358789058a 0x173c2e182f90522 0x15b41b180251876 0x145400c8013003a))) (q (q (w 0x2400085eb0be2 0x240098cab01c6 0x418580e30062 0x16c400b86b6801f) (w 0x14ac17c8489016a 0x6c61b8d0712c6 0x3c02380031016 0x400485ef0066)) (q (w 0xc2c071801501c6 0x42f8800f0002 0xf640ee8668801f 0x38c0078cab173e) (w 0xc2c07180310012 0x6a407740098002 0x407185ef047e 0xbe424486b0801f)))) (q (q (q (w 0x258c2618c3d0a56 0x17bc64e8c371a0e 0x4071820d000a 0x840048047001e) (w 0x3e00085f10012 0x2200ac45716c9 0x3c000830b09ee 0x38c0504001800e)) (q (w 0x407280a28013 0x662f9800f81c6 0x7607180870851 0x242f380258002) (w 0x642f3802d0032 0x364253401981c6 0x20ec022841d063a 0x9ac4358789109a))) (q (q (w 0x2e0c2f089508057 0x11420e80d912f6 0xc0158d5304d6 0xcc57980010936) (w 0x2d92015cb9f187a 0xb6071823f0476 0x8da018c01915e5 0xe600180e30326)) (q (w 0x13ec1d3801710f9 0x50c17e806d015e 0xdc65988a90082 0x25ec61b8039006a) (w 0x424d80e30006 0x640158a9d0066 0x645cf8031005a 0x30dc29580d6802f))))) (q (q (q (q (w 0x341c17a88e912f6 0x2a7457980e30006 0x6400b802d0066 0x71c030836c802f) (w 0x8b40a081b70392 0xc5738313017e 0x7c07181cd0002 0x179c00bc0170be6)) (q (w 0x94018c00d0057 0xe9c1c240378056 0x22a45cb83d5006a 0x32cc0a1856511ae) (w 0xbd40088919015e 0x341c07180010006 0xc4bd8a9d186e 0xc400b801915e6))) (q (q (w 0x645cf80370056 0x159c121802e8023 0x7fc5f182350216 0xfc175830f060a) (w 0x189c31086450cb6 0x40018051008a 0x38c00f85e7044e 0x645cf8011002e)) (q (w 0x414d82088023 0x424a8b6501c6 0xaf400380110bda 0x38c06280288023) (w 0x10fa00bc0110002 0x211400080e3018a 0x6da00bc0170022 0x402581bf017a)))) (q (q (q (w 0x6608b80e30326 0x44000849b0029 0x211400ac5f301c6 0x5600880150046) (w 0x179c00082030851 0x7e008801501c6 0x25ec3b6803b120d 0x32cc1348d071aa6)) (q (w 0xc00284f715e6 0x7c00880e30bce 0x6ea002c017002a 0x50c01388d70226) (w 0x38c2f38001018a 0x8400280150022 0x1da2002c0070022 0x17a4006401583b2))) (q (q (w 0x7e2f48004801b 0x104c35085d71249 0x30dc683852b05ea 0xcc1358019153a) (w 0x5400681d90006 0x7c0008011000a 0x24c2006c0050bda 0x15b40ef829104d6)) (q (w 0xf41b18c9914d2 0x400180150bd2 0x5c00680050022 0x1600380050bda) (w 0x8ac57381130679 0x4400281cd0186 0x17ac002c00101c6 0xc2c0dd8186800f)))))) (q (q (q (w 0x14001817b01c6 0x3c000801d0012 0x142f7802c8013 0x340038024801b) (w 0x284a004c009108a 0x6c0c38501014a 0xc2c00080e30416 0x59a006c009000a)) (q (w 0x38c00180ef14fa 0xe00380090026 0x11f451b85991a29 0x8ec060823109f6) (w 0x40c984290536 0x1c61b8d0701c6 0x17bc00680330006 0xe0058001800a))) (q (w 0xc42c807f0001 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h67 h69 h95 h107 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576201 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4079,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),Z3327⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1216,Z2235,Z3761⟩,⟨Z622,Z1413,Z2537,Z3932⟩,⟨Z795,(R u128 Z1651 128),(R u128 Z2903 128),Z4010⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4099,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1074 u69 69),Z2021,Z3460⟩,⟨Z486,Z1274,Z2269,Z3829⟩,⟨Z671,Z1443,(R (R Z2641 u119 119) u123 123),Z3949⟩,⟨Z818,(R u98 Z1737 98),Z2994,Z4028⟩⟩,⟨⟨⟨Z317,Z4126,Z317,Z317⟩,(R u82 Z1120 82),Z2056,Z3536⟩,⟨(R u107 Z542 107),(R u82 Z1323 82),Z2333,Z3875⟩,⟨Z721,(R (R Z1496 u95 95) u125 125),Z2682,Z3967⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),(R u63 (R u61 Z3125 61) 63),Z4045⟩⟩,⟨⟨⟨Z383,Z4144,Z383,Z383⟩,Z1184,(R u98 Z2151 98),Z3618⟩,⟨Z601,Z1381,(R Z2381 u126 126),Z3915⟩,⟨Z778,Z1532,Z2755,Z3984⟩,⟨Z948,(R Z1904 u69 69),(R u61 Z3187 61),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1010 82),Z1988,Z3337⟩,⟨⟨(R u65 Z440 65),(R Z4166 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,Z2242,Z3765⟩,⟨Z647,Z1425,(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨Z805,(R u34 (R u1 Z1666 1) 34),Z2946,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z261,Z4104,Z261,Z261⟩,(R u18 Z1082 18),Z2039,Z3465⟩,⟨(R Z509 u66 66),Z1285,(R u61 Z2296 61),Z3847⟩,⟨Z703,Z1447,Z2647,Z3955⟩,⟨Z822,Z1752,Z3071,Z4032⟩⟩,⟨⟨⟨Z335,Z4130,Z335,Z335⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2093 107),Z3543⟩,⟨Z550,(R u82 Z1331 82),Z2345,Z3897⟩,⟨(R (R Z747 u31 31) u47 47),Z1501,Z2699,Z3972⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),(R u63 (R u61 Z3135 61) 63),(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z391,Z4150,Z391,Z391⟩,Z1190,(R u98 Z2158 98),Z3637⟩,⟨Z607,(R (R Z1393 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3919⟩,⟨Z782,(R Z1548 u126 126),Z2789,Z3988⟩,⟨(R Z964 u67 67),(R u34 Z1912 34),(R u128 (R u127 Z3296 127) 128),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R (R Z2009 u111 111) u119 119),Z3395⟩,⟨(R u65 Z447 65),Z1235,(R u107 Z2254 107),Z3789⟩,⟨Z654,Z1429,(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨Z809,(R u98 (R u65 Z1694 65) 98),(R (R Z2960 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4108,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1103 82),Z2043,Z3491⟩,⟨Z513,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3860⟩,⟨Z713,(R u61 Z1466 61),Z2656,Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1789 107),(R (R Z3096 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4135,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1158,(R u107 Z2103 107),Z3575⟩,⟨(R Z559 u67 67),Z1349,Z2362,Z3902⟩,⟨Z752,Z1510,Z2732,Z3976⟩,⟨(R u82 Z914 82),Z1877,(R u63 (R u61 Z3139 61) 63),Z4053⟩⟩,⟨⟨⟨Z401,Z4154,Z401,Z401⟩,Z1200,(R u107 Z2198 107),Z3680⟩,⟨Z614,Z1399,(R u128 Z2475 128),Z3923⟩,⟨Z786,(R (R Z1628 u31 31) u64 64),Z2859,Z3993⟩,⟨Z970,(R u98 Z1936 98),(R u128 (R u127 Z3300 127) 128),Z4071⟩⟩⟩,⟨⟨⟨⟨Z187,Z4095,Z187,Z187⟩,Z1058,Z2014,Z3439⟩,⟨Z455,Z1267,(R u107 Z2258 107),Z3800⟩,⟨Z663,Z1437,(R (R Z2616 u55 55) u59 59),Z3945⟩,⟨Z814,(R u98 Z1731 98),Z2965,Z4024⟩⟩,⟨⟨⟨Z309,Z4112,Z309,Z309⟩,(R u82 Z1113 82),Z2047,Z3517⟩,⟨Z524,(R u18 Z1306 18),Z2329,Z3865⟩,⟨Z717,Z1481,Z2678,Z3963⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),(R u128 Z3114 128),Z4041⟩⟩,⟨⟨⟨Z362,Z4139,Z362,Z362⟩,(R (R Z1179 u95 95) u119 119),Z2117,Z3613⟩,⟨Z590,(R (R Z1367 u31 31) u59 59),(R Z2376 u126 126),Z3906⟩,⟨(R (R Z774 u95 95) u111 111),Z1516,(R (R Z2748 u119 119) u125 125),(R Z3980 u126 126)⟩,⟨Z924,Z1892,(R u61 Z3183 61),Z4058⟩⟩,⟨⟨⟨Z406,Z4158,Z406,Z406⟩,Z1212,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3688⟩,⟨Z618,Z1404,(R Z2483 u111 111),Z3927⟩,⟨Z791,(R u128 Z1645 128),(R (R Z2883 u55 55) u64 64),Z4000⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),Z3319,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4080,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),Z3328⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1217,Z2236,Z3762⟩,⟨Z633,Z1421,Z2538,Z3933⟩,⟨Z796,(R Z1653 u95 95),(R Z2908 u119 119),Z4011⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4100,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1075 u69 69),Z2025,Z3462⟩,⟨Z488,Z1277,Z2275,Z3830⟩,⟨Z680,Z1444,(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨Z819,(R u98 Z1739 98),(R Z3012 u126 126),Z4029⟩⟩,⟨⟨⟨Z318,Z4127,Z318,Z318⟩,Z1126,Z2057,Z3539⟩,⟨Z544,(R u82 Z1325 82),Z2339,Z3881⟩,⟨Z722,(R (R Z1497 u95 95) u125 125),Z2694,Z3968⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),(R u63 (R u61 Z3126 61) 63),Z4046⟩⟩,⟨⟨⟨Z384,Z4146,Z384,Z384⟩,Z1186,(R u98 Z2152 98),Z3619⟩,⟨Z604,(R (R Z1389 u95 95) u123 123),Z2435,Z3916⟩,⟨Z779,Z1534,Z2768,Z3985⟩,⟨Z950,Z1905,Z3195,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1011 82),Z1997,Z3339⟩,⟨⟨(R u65 Z441 65),(R Z4167 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,(R u107 Z2250 107),Z3774⟩,⟨Z648,Z1426,(R u34 (R u18 Z2561 18) 34),Z3937⟩,⟨Z806,(R u34 (R u1 Z1669 1) 34),Z2947,(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,(R u18 Z1083 18),Z2040,Z3467⟩,⟨(R Z510 u66 66),Z1286,Z2307,Z3848⟩,⟨Z705,(R u61 Z1454 61),Z2652,Z3956⟩,⟨Z829,(R u107 Z1777 107),(R (R Z3092 u59 59) u64 64),(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z336,Z4131,Z336,Z336⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2094 107),Z3559⟩,⟨(R u107 Z551 107),(R u82 Z1332 82),Z2356,Z3899⟩,⟨(R (R Z748 u31 31) u47 47),Z1502,Z2700,Z3973⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),(R u63 (R u61 Z3136 61) 63),Z4050⟩⟩,⟨⟨⟨Z392,(R Z4151 u126 126),Z392,Z392⟩,Z1191,(R u98 Z2160 98),Z3639⟩,⟨Z611,Z1394,(R (R Z2460 u47 47) u64 64),Z3920⟩,⟨Z783,(R Z1551 u126 126),Z2795,Z3989⟩,⟨(R Z966 u67 67),(R u34 Z1916 34),(R u128 (R u127 Z3297 127) 128),Z4067⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4092,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1048,(R (R Z2010 u111 111) u119 119),Z3397⟩,⟨(R u65 Z449 65),Z1260,(R u107 Z2255 107),Z3791⟩,⟨Z656,Z1430,(R u98 (R u82 Z2587 82) 98),Z3942⟩,⟨Z810,(R u98 (R u65 Z1695 65) 98),(R (R Z2961 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4109,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1107 82),Z2044,Z3493⟩,⟨Z515,(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3861⟩,⟨Z714,(R u61 Z1467 61),Z2665,(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u67 67),(R u128 Z3109 128),Z4037⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4136,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1161,(R u107 Z2106 107),Z3577⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),Z2364,Z3903⟩,⟨Z761,Z1513,Z2736,Z3977⟩,⟨(R u82 (R Z916 u66 66) 82),Z1880,(R u63 (R u61 Z3140 61) 63),Z4055⟩⟩,⟨⟨⟨Z403,Z4155,Z403,Z403⟩,Z1202,(R u107 Z2211 107),Z3683⟩,⟨Z615,Z1400,(R u128 Z2477 128),Z3924⟩,⟨Z787,(R (R Z1629 u31 31) u64 64),Z2878,Z3994⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R u128 (R Z3316 u126 126) 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4096,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1064,Z2016,Z3445⟩,⟨Z459,Z1268,(R u107 Z2259 107),Z3823⟩,⟨(R Z665 u69 69),Z1439,(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨Z815,(R u98 Z1732 98),Z2977,Z4025⟩⟩,⟨⟨⟨Z310,(R Z4113 u126 126),Z310,Z310⟩,(R u82 Z1114 82),Z2052,Z3521⟩,⟨Z529,(R u82 Z1316 82),Z2330,Z3866⟩,⟨Z718,Z1490,Z2679,Z3964⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),(R u128 Z3115 128),Z4042⟩⟩,⟨⟨⟨Z374,(R Z4140 u126 126),Z374,Z374⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3614⟩,⟨Z593,Z1369,(R Z2378 u126 126),Z3908⟩,⟨(R (R Z775 u95 95) u111 111),Z1527,(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨Z926,(R Z1900 u69 69),(R u61 Z3184 61),Z4059⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3756⟩,⟨Z619,Z1406,Z2488,Z3928⟩,⟨Z792,(R u128 Z1647 128),(R (R Z2884 u55 55) u64 64),Z4004⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z3321,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1008 82),(R (R Z1983 u47 47) u55 55),Z3333⟩,⟨⟨(R u65 Z434 65),(R Z4164 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,Z2240,Z3763⟩,⟨Z643,Z1423,Z2539,Z3934⟩,⟨Z797,Z1659,Z2912,Z4012⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4101 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1077 18),Z2028,Z3463⟩,⟨Z497,Z1280,Z2276,Z3831⟩,⟨Z694,Z1445,(R (R Z2645 u119 119) u123 123),Z3952⟩,⟨Z820,(R u98 (R Z1745 u66 66) 98),(R Z3013 u126 126),Z4030⟩⟩,⟨⟨⟨Z320,Z4128,Z320,Z320⟩,Z1129,Z2063,Z3540⟩,⟨(R u107 Z545 107),(R u82 Z1328 82),Z2341,Z3895⟩,⟨Z723,(R (R Z1499 u95 95) u125 125),Z2696,Z3969⟩,⟨(R u82 Z903 82),(R u98 Z1838 98),(R u63 (R u61 Z3127 61) 63),Z4047⟩⟩,⟨⟨⟨Z385,Z4147,Z385,Z385⟩,Z1187,(R u98 Z2154 98),Z3620⟩,⟨Z605,(R (R Z1390 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),(R Z3917 u126 126)⟩,⟨Z780,Z1538,Z2782,Z3986⟩,⟨Z952,(R u34 Z1910 34),Z3197,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4087,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),Z3341⟩,⟨(R u65 Z443 65),Z1227,(R u107 Z2252 107),Z3784⟩,⟨Z650,Z1427,(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨Z807,(R u98 (R u65 Z1689 65) 98),Z2958,Z4017⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,(R u18 Z1087 18),Z2041,Z3488⟩,⟨(R Z511 u66 66),(R u18 Z1290 18),Z2309,Z3854⟩,⟨Z707,(R u61 Z1456 61),Z2654,Z3957⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R (R Z3093 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨Z346,(R Z4132 u126 126),Z346,Z346⟩,(R (R Z1154 u31 31) u55 55),Z2096,Z3560⟩,⟨(R u107 Z554 107),Z1337,Z2357,Z3900⟩,⟨(R (R Z749 u31 31) u47 47),Z1503,(R u61 Z2708 61),Z3974⟩,⟨(R u82 Z910 82),Z1852,(R u63 (R u61 Z3137 61) 63),Z4051⟩⟩,⟨⟨⟨Z398,(R Z4152 u126 126),Z398,Z398⟩,Z1192,(R u98 Z2161 98),Z3641⟩,⟨Z612,Z1395,(R u128 Z2473 128),Z3921⟩,⟨Z784,(R Z1552 u126 126),(R Z2804 u126 126),Z3991⟩,⟨(R Z967 u67 67),(R u34 Z1922 34),(R u128 (R u127 Z3298 127) 128),Z4069⟩⟩⟩,⟨⟨⟨⟨Z184,Z4093,Z184,Z184⟩,Z1051,Z2011,Z3434⟩,⟨(R u65 Z450 65),Z1262,(R u107 Z2256 107),Z3792⟩,⟨Z657,Z1432,Z2594,Z3943⟩,⟨Z811,(R u34 (R Z1729 u2 2) 34),(R Z2962 u123 123),Z4021⟩⟩,⟨⟨⟨Z300,Z4110,Z300,Z300⟩,(R u82 Z1108 82),Z2045,Z3495⟩,⟨Z518,(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3863⟩,⟨Z715,Z1478,Z2670,Z3961⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R u128 Z3110 128),Z4038⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4137,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1167,Z2109,Z3578⟩,⟨Z572,(R (R Z1364 u31 31) u59 59),Z2368,Z3904⟩,⟨(R Z772 u111 111),Z1514,Z2745,Z3978⟩,⟨Z917,Z1881,(R u61 Z3149 61),Z4056⟩⟩,⟨⟨⟨Z404,Z4156,Z404,Z404⟩,Z1210,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3684⟩,⟨Z616,Z1401,(R u128 Z2478 128),Z3925⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z3997⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),Z3317,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4097,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1070 u69 69),Z2019,Z3452⟩,⟨Z471,Z1271,Z2262,Z3826⟩,⟨(R Z666 u69 69),Z1440,Z2624,Z3947⟩,⟨Z816,(R u98 Z1735 98),Z2978,Z4026⟩⟩,⟨⟨⟨Z315,Z4124,Z315,Z315⟩,(R u82 Z1115 82),Z2053,Z3524⟩,⟨Z539,(R u82 Z1319 82),Z2331,Z3868⟩,⟨Z719,(R Z1494 u95 95),Z2680,Z3965⟩,⟨(R u18 Z890 18),(R u98 Z1827 98),(R u128 Z3116 128),Z4043⟩⟩,⟨⟨⟨Z377,Z4141,Z377,Z377⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3616⟩,⟨Z594,Z1370,(R Z2379 u126 126),Z3909⟩,⟨(R (R Z776 u95 95) u111 111),Z1528,(R (R Z2752 u119 119) u125 125),Z3982⟩,⟨Z934,(R Z1901 u69 69),(R u61 Z3185 61),Z4060⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1214,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3758⟩,⟨Z620,Z1407,Z2513,Z3930⟩,⟨Z793,(R u128 Z1648 128),(R u128 Z2896 128),Z4006⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),Z3324,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R (R Z1984 u47 47) u55 55),Z3335⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2241,Z3764⟩,⟨Z645,Z1424,(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨Z804,(R u34 (R u1 Z1663 1) 34),(R u61 Z2919 61),Z4014⟩⟩,⟨⟨⟨Z249,(R Z4102 u126 126),Z249,Z249⟩,(R u18 Z1081 18),Z2031,Z3464⟩,⟨Z498,Z1282,(R u61 Z2284 61),Z3832⟩,⟨Z702,Z1446,(R (R Z2646 u119 119) u123 123),Z3954⟩,⟨Z821,Z1746,(R Z3017 u126 126),Z4031⟩⟩,⟨⟨⟨Z334,Z4129,Z334,Z334⟩,Z1135,(R u107 Z2091 107),Z3542⟩,⟨(R u107 Z548 107),(R u82 Z1329 82),Z2343,Z3896⟩,⟨Z724,Z1500,Z2697,Z3971⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R u63 (R u61 Z3128 61) 63),Z4048⟩⟩,⟨⟨⟨Z386,Z4148,Z386,Z386⟩,Z1189,(R u98 Z2157 98),Z3632⟩,⟨Z606,(R (R Z1392 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z781,Z1540,Z2783,Z3987⟩,⟨Z961,(R u34 Z1911 34),(R u128 (R u127 Z3295 127) 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4090,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1021,(R (R Z2008 u111 111) u119 119),Z3352⟩,⟨(R u65 Z446 65),Z1234,(R u107 Z2253 107),Z3787⟩,⟨Z651,Z1428,(R u98 (R u82 Z2583 82) 98),(R Z3939 u126 126)⟩,⟨Z808,(R u98 (R u65 Z1692 65) 98),(R (R Z2959 u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,(R u18 Z1094 18),Z2042,Z3489⟩,⟨Z512,(R u18 Z1293 18),Z2311,Z3858⟩,⟨Z709,(R u61 Z1457 61),Z2655,Z3958⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1780 107),(R (R Z3094 u59 59) u64 64),Z4035⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4134,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1155 u31 31) u55 55),(R u107 Z2102 107),Z3572⟩,⟨(R u107 Z557 107),Z1341,Z2359,Z3901⟩,⟨Z751,Z1504,(R u61 Z2720 61),Z3975⟩,⟨(R u82 Z912 82),Z1866,(R u63 (R u61 Z3138 61) 63),Z4052⟩⟩,⟨⟨⟨Z400,Z4153,Z400,Z400⟩,Z1197,Z2166,Z3670⟩,⟨Z613,Z1397,Z2474,Z3922⟩,⟨Z785,Z1606,(R Z2805 u126 126),Z3992⟩,⟨(R Z969 u67 67),(R u98 Z1932 98),(R u128 (R u127 Z3299 127) 128),Z4070⟩⟩⟩,⟨⟨⟨⟨Z185,Z4094,Z185,Z185⟩,Z1053,Z2013,Z3437⟩,⟨(R u65 Z452 65),Z1265,(R u107 Z2257 107),Z3794⟩,⟨Z660,Z1436,(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨Z812,(R u98 Z1730 98),(R (R Z2964 u123 123) u125 125),Z4022⟩⟩,⟨⟨⟨Z308,Z4111,Z308,Z308⟩,(R u82 Z1109 82),Z2046,Z3496⟩,⟨Z520,(R u18 Z1305 18),(R (R Z2328 u111 111) u125 125),Z3864⟩,⟨Z716,Z1479,Z2673,Z3962⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z3113,Z4040⟩⟩,⟨⟨⟨Z353,Z4138,Z353,Z353⟩,(R (R Z1177 u95 95) u119 119),Z2115,Z3579⟩,⟨Z588,(R (R Z1366 u31 31) u59 59),Z2370,Z3905⟩,⟨(R (R Z773 u95 95) u111 111),Z1515,(R (R Z2747 u119 119) u125 125),Z3979⟩,⟨Z922,Z1886,(R u61 Z3182 61),Z4057⟩⟩,⟨⟨⟨Z405,(R Z4157 u126 126),Z405,Z405⟩,Z1211,(R (R u107 Z2218 107) u111 111),Z3686⟩,⟨Z617,Z1402,(R u128 Z2480 128),Z3926⟩,⟨Z790,(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3998⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),Z3318,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4098,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1072 u69 69),Z2020,Z3458⟩,⟨Z472,Z1273,Z2267,Z3828⟩,⟨(R Z670 u69 69),Z1442,Z2636,Z3948⟩,⟨Z817,(R u98 Z1736 98),Z2990,Z4027⟩⟩,⟨⟨⟨Z316,Z4125,Z316,Z316⟩,(R u82 Z1119 82),Z2055,Z3525⟩,⟨Z541,(R u82 Z1322 82),Z2332,Z3872⟩,⟨Z720,(R (R Z1495 u95 95) u125 125),Z2681,Z3966⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R Z3121 u123 123),Z4044⟩⟩,⟨⟨⟨Z380,Z4142,Z380,Z380⟩,Z1182,(R u98 Z2148 98),Z3617⟩,⟨Z599,Z1375,(R Z2380 u126 126),Z3914⟩,⟨Z777,Z1529,Z2753,Z3983⟩,⟨Z935,(R Z1903 u69 69),(R u61 Z3186 61),Z4061⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4161 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1215,Z2223,Z3760⟩,⟨Z621,Z1411,Z2525,Z3931⟩,⟨Z794,(R u128 Z1650 128),(R u128 Z2900 128),Z4008⟩,⟨(R u82 Z999 82),Z1958,Z3325,(R Z4078 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
