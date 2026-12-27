import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14295916693) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 84628054252200188107210772) (lf 68727060930605) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15906250925) (lf 3473755) (lf 15906250925) (lf 15906250925)) (node (lf 450607) (lf 128653464518686) (lf 450607) (lf 450607))) (node (node (lf 22541666230281) (lf 1558296054712647706) (lf 22541666230281) (lf 22541666230281)) (node (lf 120409073868947) (lf 132506990543024) (lf 120409073868947) (lf 120409073868947)) (node (lf 106114751783081) (lf 3441009) (lf 106114751783081) (lf 106114751783081)) (node (lf 56630151012359) (lf 16912769148) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 113809185431691) (lf 1585320401054597152) (lf 113809185431691) (lf 113809185431691)) (node (lf 1400995) (lf 1711436585663037500) (lf 1400995) (lf 1400995)) (node (lf 3825655833) (lf 3391869) (lf 3825655833) (lf 3825655833)) (node (lf 15906480331) (lf 548918) (lf 15906480331) (lf 15906480331))) (node (node (lf 5570207763) (lf 7584161865) (lf 5570207763) (lf 5570207763)) (node (lf 12416589993) (lf 3178789) (lf 12416589993) (lf 12416589993)) (node (lf 68723839311901) (lf 10603446300) (lf 68723839311901) (lf 68723839311901)) (node (lf 62128917192721) (lf 12483076154) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 1335435) (lf 1777875) (lf 1335435) (lf 1335435)) (node (lf 972878684850667668) (lf 139104127639757) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97318524510375) (lf 3408225) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115490054320) (lf 11677319203) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1138699) (lf 68725987057755) (lf 1138699) (lf 1138699)) (node (lf 10671571094) (lf 8389566579) (lf 10671571094) (lf 10671571094)) (node (lf 106114751733905) (lf 3539313) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027399305) (lf 113261375242286) (lf 14027399305) (lf 14027399305))) (node (node (lf 113810124972175) (lf 15101264080) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482915) (lf 139104597278908) (lf 1482915) (lf 1482915)) (node (lf 105565532881048) (lf 3383707) (lf 105565532881048) (lf 105565532881048)) (node (lf 1695823) (lf 827446) (lf 1695823) (lf 1695823))) (node (node (lf 14161240211) (lf 1080992018976014504) (lf 14161240211) (lf 14161240211)) (node (lf 1400875) (lf 3547567) (lf 1400875) (lf 1400875)) (node (lf 139100906021037) (lf 14630469660) (lf 139100906021037) (lf 139100906021037)) (node (lf 132506252353741) (lf 131953878499386) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 9597689991) (lf 1777753) (lf 9597689991) (lf 9597689991)) (node (lf 50029859676187) (lf 9298240007367613317292) (lf 50029859676187) (lf 50029859676187)) (node (lf 96768768688270) (lf 3514795) (lf 96768768688270) (lf 96768768688270)) (node (lf 614467) (lf 12482723875) (lf 614467) (lf 614467))) (node (node (lf 13624270987) (lf 123709890978005) (lf 13624270987) (lf 13624270987)) (node (lf 18144022470681) (lf 7852597337) (lf 18144022470681) (lf 18144022470681)) (node (lf 102816485367955) (lf 3408249) (lf 102816485367955) (lf 102816485367955)) (node (lf 50033081294923) (lf 15369355310) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 113810124955783) (lf 1876195) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482925) (lf 3482023) (lf 1482925) (lf 1482925)) (node (lf 103916399583387) (lf 9664118800) (lf 103916399583387) (lf 103916399583387)) (node (lf 114912858300559) (lf 16107044918) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 116560313360530) (lf 1630362445917274154) (lf 116560313360530) (lf 116560313360530)) (node (lf 129204361715851) (lf 3293509) (lf 129204361715851) (lf 129204361715851)) (node (lf 1135011022429913260) (lf 10603642910) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1728595) (lf 138551351017536) (lf 1728595) (lf 1728595)))) (node (node (node (lf 11208417415) (lf 15101272277) (lf 11208417415) (lf 11208417415)) (node (lf 120407194820755) (lf 1657386792259289136) (lf 120407194820755) (lf 120407194820755)) (node (lf 62126769446959) (lf 3244397) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745101) (lf 14631067738) (lf 1745101) (lf 1745101))) (node (node (lf 15944059559947) (lf 1135028616763703500) (lf 15944059559947) (lf 15944059559947)) (node (lf 53328528777241) (lf 206715971371064) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685090997) (lf 3506553) (lf 12685090997) (lf 12685090997)) (node (lf 129206509461643) (lf 11677876270) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 82209907429036952849072136) (lf 1612345848116297766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 92370185240710) (lf 3522833) (lf 92370185240710) (lf 92370185240710)) (node (lf 103366643761306) (lf 10939990040) (lf 103366643761306) (lf 103366643761306)) (node (lf 1712209) (lf 12482797626) (lf 1712209) (lf 1712209))) (node (node (lf 10671562903) (lf 129207784521898) (lf 10671562903) (lf 10671562903)) (node (lf 7315234829) (lf 3457359) (lf 7315234829) (lf 7315234829)) (node (lf 532511) (lf 119857371365406) (lf 532511) (lf 532511)) (lf 1744981)))) (node (node (node (node (lf 1138823) (lf 14832836821) (lf 1138823) (lf 1138823)) (node (lf 84628054252200188107210760) (lf 110016824868412175078228012) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992653) (lf 3539291) (lf 12684992653) (lf 12684992653)) (node (lf 450591) (lf 131951999451166) (lf 450591) (lf 450591))) (node (node (lf 40133852274697) (lf 1558296054712582170) (lf 40133852274697) (lf 40133852274697)) (node (lf 981886983751221386) (lf 132506722107568) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106114751783057) (lf 3457393) (lf 106114751783057) (lf 106114751783057)) (node (lf 7047028807) (lf 11677384750) (lf 7047028807) (lf 7047028807))) (node (node (lf 87420906365063) (lf 12986944727638820388896) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466531) (lf 1711436585662906428) (lf 1466531) (lf 1466531)) (node (lf 106115288703129) (lf 3416479) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832771277) (lf 13825065014) (lf 14832771277) (lf 14832771277))) (node (node (lf 10134659219) (lf 7584161833) (lf 10134659219) (lf 10134659219)) (node (lf 11879653513) (lf 3260709) (lf 11879653513) (lf 11879653513)) (node (lf 106115557187765) (lf 11677319196) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709085573321) (lf 15369453626) (lf 123709085573321) (lf 123709085573321)))) (node (node (node (lf 1335443) (lf 1777863) (lf 1335443) (lf 1335443)) (node (lf 972878684850667656) (lf 9298240007368016167084) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97318524510351) (lf 3440993) (lf 97318524510351) (lf 97318524510351)) (node (lf 12953551032) (lf 11678277678) (lf 12953551032) (lf 12953551032))) (node (node (lf 5033271307) (lf 53332555816989) (lf 5033271307) (lf 5033271307)) (node (lf 10671571086) (lf 8389566549) (lf 10671571086) (lf 10671571086)) (node (lf 132504104607913) (lf 3424627) (lf 132504104607913) (lf 132504104607913)) (node (lf 15638143177) (lf 119858445107246) (lf 15638143177) (lf 15638143177))) (node (node (lf 96217938911371) (lf 63229100089443) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417385) (lf 139104060407996) (lf 1417385) (lf 1417385)) (node (lf 101716906541208) (lf 86871082516496) (lf 101716906541208) (lf 101716906541208)) (node (lf 1504246261309063238) (lf 1876022) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 15944596496403) (lf 128108407095464) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816082665643) (lf 3178821) (lf 102816082665643) (lf 102816082665643)) (node (lf 139101174472885) (lf 16912449564) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506252353737) (lf 12483182650) (lf 132506252353737) (lf 132506252353737)))) (node (node (node (lf 10134610055) (lf 5973385241) (lf 10134610055) (lf 10134610055)) (node (lf 50029725442067) (lf 1657386792527921232) (lf 50029725442067) (lf 50029725442067)) (node (lf 96768768655502) (lf 3539297) (lf 96768768655502) (lf 96768768655502)) (node (lf 11953940565911115726914) (lf 12483584058) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 11476885643) (lf 139103322218715) (lf 11476885643) (lf 11476885643)) (node (lf 53328528793629) (lf 7852597305) (lf 53328528793629) (lf 53328528793629)) (node (lf 98968060313746) (lf 3424633) (lf 98968060313746) (lf 98968060313746)) (node (lf 58829979639883) (lf 11677777966) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 113811198828687) (lf 1908965) (lf 113811198828687) (lf 113811198828687)) (node (lf 1876149) (lf 3547567) (lf 1876149) (lf 1876149)) (node (lf 846779546229620890) (lf 102264245534736) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 114363102478534) (lf 933942) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 1237015) (lf 129758144512202) (lf 1237015) (lf 1237015)) (node (lf 8633859947400709554314) (lf 3359055) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 532539) (lf 102265185058846) (lf 532539) (lf 532539)) (node (lf 63228026200147) (lf 138553095848026) (lf 63228026200147) (lf 63228026200147)))) (node (node (node (lf 13355901063) (lf 15101272265) (lf 13355901063) (lf 13355901063)) (node (lf 102815008776331) (lf 132507057660081) (lf 102815008776331) (lf 102815008776331)) (node (lf 62125695688721) (lf 3285391) (lf 62125695688721) (lf 62125695688721)) (node (lf 125358554317000) (lf 1876131) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 24740957921293) (lf 1585320401323098192) (lf 24740957921293) (lf 24740957921293)) (node (lf 53328528777233) (lf 206715166064696) (lf 53328528777233) (lf 53328528777233)) (node (lf 16443187381) (lf 3539321) (lf 16443187381) (lf 16443187381)) (node (lf 981897982156300426) (lf 138550143057966) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 97316511015049) (lf 1908841) (lf 97316511015049) (lf 97316511015049)) (node (lf 7046766601) (lf 3277077) (lf 7046766601) (lf 7046766601)) (node (lf 102816283967642) (lf 95667712540696) (lf 102816283967642) (lf 102816283967642)) (node (lf 62128917192783) (lf 113262180548666) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 10671546515) (lf 1941613) (lf 10671546515) (lf 10671546515)) (node (lf 11879686315) (lf 3539279) (lf 11879686315) (lf 11879686315)) (node (lf 483383) (lf 123155906297886) (lf 483383) (lf 483383)) (lf 7852433491)))) (node (node (node (node (lf 1204359) (lf 16443482325) (lf 1204359) (lf 1204359)) (node (lf 828746454143238280) (lf 139104396091627) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15906349229) (lf 3318163) (lf 15906349229) (lf 15906349229)) (node (lf 385055) (lf 10604134430) (lf 385055) (lf 385055))) (node (node (lf 900812294115631238) (lf 121510733439131) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 85837127663781805736280084) (lf 64329148424243) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 132504104607919) (lf 3482023) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564335817) (lf 102266258800686) (lf 14564335817) (lf 14564335817))) (node (node (lf 113809185431687) (lf 15101296856) (lf 113809185431687) (lf 113809185431687)) (node (lf 1859747) (lf 1711436585126035516) (lf 1859747) (lf 1859747)) (node (lf 106115288604825) (lf 3441021) (lf 106115288604825) (lf 106115288604825)) (node (lf 15906513101) (lf 14630469686) (lf 15906513101) (lf 15906513101))) (node (node (lf 10403111059) (lf 62129453998121) (lf 10403111059) (lf 10403111059)) (node (lf 15637815465) (lf 3309861) (lf 15637815465) (lf 15637815465)) (node (lf 106115557187757) (lf 442396) (lf 106115557187757) (lf 106115557187757)) (node (lf 132506252353743) (lf 12483084346) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 89070240874630) (lf 1777815) (lf 89070240874630) (lf 89070240874630)) (node (lf 972878684850651272) (lf 8855504637150434525356) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 792729753094504590) (lf 3473761) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12953551024) (lf 442403) (lf 12953551024) (lf 12953551024))) (node (node (lf 10403045515) (lf 68725718605853) (lf 10403045515) (lf 10403045515)) (node (lf 10671538318) (lf 138554908639412) (lf 10671538318) (lf 10671538318)) (node (lf 8855234388183685070992) (lf 3252619) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564270217) (lf 123156980039726) (lf 14564270217) (lf 14564270217))) (node (node (lf 113810124955787) (lf 15302680738) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482921) (lf 3162371) (lf 1482921) (lf 1482921)) (node (lf 1531963) (lf 10939924496) (lf 1531963) (lf 1531963)) (node (lf 1504246261309063182) (lf 835638) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 46731190542357) (lf 1925227) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816082649227) (lf 3227973) (lf 102816082649227) (lf 102816082649227)) (node (lf 139101174472877) (lf 10940039198) (lf 139101174472877) (lf 139101174472877)) (node (lf 132506252353681) (lf 138550948364346) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 11208351879) (lf 6510288921) (lf 11208351879) (lf 11208351879)) (node (lf 50031738724379) (lf 1657386792527921200) (lf 50031738724379) (lf 50031738724379)) (node (lf 96218677297294) (lf 3359079) (lf 96218677297294) (lf 96218677297294)) (node (lf 1679561) (lf 12886237248) (lf 1679561) (lf 1679561))) (node (node (lf 13624369291) (lf 139103322218709) (lf 13624369291) (lf 13624369291)) (node (lf 18144022437905) (lf 206715971502168) (lf 18144022437905) (lf 18144022437905)) (node (lf 1482805) (lf 3449251) (lf 1482805) (lf 1482805)) (node (lf 50033081278475) (lf 128654538260526) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 7600842263877932630150) (lf 1941733) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1026919682631073954) (lf 3375377) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 103366643826858) (lf 105562780467216) (lf 103366643826858) (lf 103366643826858)) (node (lf 114363102478478) (lf 16912449590) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 87421443301523) (lf 129758144512170) (lf 87421443301523) (lf 87421443301523)) (node (lf 8633913990596238000266) (lf 3408207) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 532535) (lf 105563719991326) (lf 532535) (lf 532535)) (node (lf 63228026183699) (lf 16913309820) (lf 63228026183699) (lf 63228026183699)))) (node (node (node (lf 7305658333200028598407) (lf 15101272217) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 120407194820747) (lf 132506990739664) (lf 120407194820747) (lf 120407194820747)) (node (lf 62126769446929) (lf 3375473) (lf 62126769446929) (lf 62126769446929)) (node (lf 1630279) (lf 15704809578) (lf 1630279) (lf 1630279))) (node (node (lf 1171471) (lf 1585320401323098144) (lf 1171471) (lf 1171471)) (node (lf 53328528744465) (lf 2072701) (lf 53328528744465) (lf 53328528744465)) (node (lf 12685058197) (lf 3187075) (lf 12685058197) (lf 12685058197)) (node (lf 1679437) (lf 12482723894) (lf 1679437) (lf 1679437))) (node (node (lf 936845489248256140) (lf 7584161895) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879653543) (lf 3522841) (lf 11879653543) (lf 11879653543)) (node (lf 1548349) (lf 10200989720) (lf 1548349) (lf 1548349)) (node (lf 53331750412305) (lf 119859250413626) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 10671546503) (lf 68727060930667) (lf 10671546503) (lf 10671546503)) (node (lf 12684992683) (lf 3359067) (lf 12684992683) (lf 12684992683)) (node (lf 483375) (lf 15369224222) (lf 483375) (lf 483375)) (lf 7852433429)))) (node (node (node (node (lf 1335431) (lf 14832803989) (lf 1335431) (lf 1335431)) (node (lf 972861642219094152) (lf 132507057873101) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1433647) (lf 3375457) (lf 1433647) (lf 1433647)) (node (lf 106115557171377) (lf 138549069316126) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 900812294652559497) (lf 1810525) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 87421577519247) (lf 1666395641519816754) (lf 87421577519247) (lf 87421577519247)) (node (lf 106114751766673) (lf 3506545) (lf 106114751766673) (lf 106114751766673)) (node (lf 15638077641) (lf 105564793733166) (lf 15638077641) (lf 15638077641))) (node (node (lf 96217938927759) (lf 15101296848) (lf 96217938927759) (lf 96217938927759)) (node (lf 10773348927599370633250) (lf 139104597409980) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 105565532881064) (lf 3473789) (lf 105565532881064) (lf 105565532881064)) (node (lf 15906611405) (lf 15033172022) (lf 15906611405) (lf 15906611405))) (node (node (lf 12013756563) (lf 131957033566376) (lf 12013756563) (lf 12013756563)) (node (lf 15637881001) (lf 3522875) (lf 15637881001) (lf 15637881001)) (node (lf 139101174472891) (lf 12482723868) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709085573265) (lf 128655343566906) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 1105927) (lf 118761350283414) (lf 1105927) (lf 1105927)) (node (lf 1269787) (lf 9298226494919463764140) (lf 1269787) (lf 1269787)) (node (lf 96768768688294) (lf 3490145) (lf 96768768688294) (lf 96768768688294)) (node (lf 12953518256) (lf 1335350) (lf 12953518256) (lf 12953518256))) (node (node (lf 11476787339) (lf 68725987057693) (lf 11476787339) (lf 11476787339)) (node (lf 87421510402190) (lf 134705476960436) (lf 87421510402190) (lf 87421510402190)) (node (lf 1466419) (lf 3375481) (lf 1466419) (lf 1466419)) (node (lf 1663051) (lf 11677769774) (lf 1663051) (lf 1663051))) (node (node (lf 96217938911367) (lf 860261) (lf 96217938911367) (lf 96217938911367)) (node (lf 1876137) (lf 3449251) (lf 1876137) (lf 1876137)) (node (lf 11584825526706189451290) (lf 95667175669776) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1504246261309030414) (lf 15704342582) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 10182981059645284720658) (lf 1630362445917470762) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 129205167055019) (lf 3260741) (lf 129205167055019) (lf 129205167055019)) (node (lf 9298023808194401697964) (lf 95668115193886) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8855378520966094717072) (lf 15369502784) (lf 8855378520966094717072) (lf 8855378520966094717072)))) (node (node (node (lf 13355835527) (lf 5973286937) (lf 13355835527) (lf 13355835527)) (node (lf 102815008776339) (lf 1657386792527724592) (lf 102815008776339) (lf 102815008776339)) (node (lf 1450033) (lf 3359083) (lf 1450033) (lf 1450033)) (node (lf 1745097) (lf 13825761358) (lf 1745097) (lf 1745097))) (node (node (lf 13624500363) (lf 139103322218701) (lf 13624500363) (lf 13624500363)) (node (lf 18143888220177) (lf 206715971502136) (lf 18143888220177) (lf 18143888220177)) (node (lf 12416622771) (lf 3473785) (lf 12416622771) (lf 12416622771)) (node (lf 129207314800843) (lf 131953073193006) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 82209907429036952849072140) (lf 2007269) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1368103) (lf 3490065) (lf 1368103) (lf 1368103)) (node (lf 103366643826842) (lf 86871619387416) (lf 103366643826842) (lf 103366643826842)) (node (lf 113813011087502) (lf 105565599039546) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 87421443301511) (lf 129758144315562) (lf 87421443301511) (lf 87421443301511)) (node (lf 7315267629) (lf 3440975) (lf 7315267629) (lf 7315267629)) (node (lf 532527) (lf 113260301500446) (lf 532527) (lf 532527)) (lf 119860996235410))) (node (node (node (lf 13745036271623) (lf 1794139) (lf 13745036271623) (lf 13745036271623)) (node (lf 120409073901723) (lf 132506990739632) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751783085) (lf 3408241) (lf 106114751783085) (lf 106114751783085)) (node (lf 56630151028807) (lf 16107462768) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 43431850270727) (lf 1585320401323032608) (lf 43431850270727) (lf 43431850270727)) (node (lf 1368227) (lf 1711436585663037532) (lf 1368227) (lf 1368227)) (node (lf 1515577) (lf 3375485) (lf 1515577) (lf 1515577)) (node (lf 7315628109) (lf 12885426230) (lf 7315628109) (lf 7315628109))) (node (node (lf 1204243) (lf 7047274569) (lf 1204243) (lf 1204243)) (node (lf 12416524455) (lf 3522845) (lf 12416524455) (lf 12416524455)) (node (lf 68723570860061) (lf 102264782405656) (lf 68723570860061) (lf 68723570860061)) (node (lf 62127843434513) (lf 123157785346106) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 1253401) (lf 68727060930637) (lf 1253401) (lf 1253401)) (node (lf 12685025453) (lf 3391835) (lf 12685025453) (lf 12685025453)) (node (lf 483359) (lf 10604036126) (lf 483359) (lf 483359)) (lf 14832804051)))))
set_option maxRecDepth 65536 in
private def p1872411 : Prog := (q (q (q (q (q (q (q (q (w 0x46e08d811d074d 0x46c1a7811906a9 0xd2418a41198532 0x47619a83328237) (w 0xc5619983350641 0xc860bb81750745 0xd5619983350615 0x97415a43f78482)) (q (w 0xbc418282e487f3 0xc72172c193018e 0xcb418c42f18692 0xa0e0c9828305da) (w 0x45216bc31105ad 0x19405542ed81de 0x3bc1b94305815a 0x1dc056431986de))) (q (q (w 0x78405e8240865b 0xefc0c1837487f7 0x5cc0ba83bc86eb 0x46612e811887fb) (w 0x97415d83150529 0x50c06a429584fa 0xd041a18308862b 0x100603c80a887ff)) (q (w 0x14c055440386de 0xe8c02983c2880b 0x1026025800c880f 0xeea205c3a3071e) (w 0xc3a204c3a10812 0xc9417c440d8622 0xc960bd837285f3 0xc1c17ec34905f9)))) (q (q (q (w 0xe661cc800c881f 0x32208c2fd067d 0xe4c0064395872a 0x8d40f1819a8827) (w 0x78e1228249046e 0xc5211bc1010319 0xe6c0064315828a 0x10561c7800c8737)) (q (w 0x3521a0c3430681 0xe3c1d181630242 0x105e07f83bd0796 0xe841dd811f01a9) (w 0x59418a43a187ea 0xe3e1de83cb071e 0xc540c0811f0749 0xc561c983e3077a))) (q (q (w 0x6041d081210775 0x5d41b8439387aa 0xe9c02580aa8743 0xefc1ca81810136) (w 0x1d405443f587ae 0xfd420dc0970833 0x106c1ca43f587ae 0x59c0c5441d87ae)) (q (w 0x26c04b8398883f 0x3bc0874421813e 0x10960c083a68847 0x25c1ca81750829) (w 0x3bc13b44278136 0x10ae04c80a88853 0xbfa216c34905e5 0x81c03842ff8686))))) (q (q (q (q (w 0xe92031c063027a 0xdca103c36f02fe 0x81e103818502fa 0x5861b181610775) (w 0x321a1c38b0019 0xb44191438b872e 0x9540e2829085a3 0x52c070818c8647)) (q (w 0x52609d8149072f 0x52a18bc349062d 0xcaa1a4c0cb01a2 0x70c147432b866a) (w 0x51a19ac2a3053e 0x2a2217c0cb01a2 0xd54121443180f6 0xb0c16783448487))) (q (q (w 0x95414742cf8666 0x4dc09c8156851f 0x10ce1a083308667 0xb32215c07b0855) (w 0x417082cd867a 0x85415c42e1818e 0x10d61548386867b 0x3d221bc341063d)) (q (w 0x454089843981f6 0x2fc06081148877 0xb9a21dc43b087b 0xaa416142d385a6) (w 0x10fe03e80ac85cf 0x90c19ec1410679 0x9441264243842a 0x1440564251818a)))) (q (q (q (w 0xbc01882788883 0xbc617882f28063 0x9a179c0ef0221 0x82c00e81ad01c6) (w 0x9e062824c803b 0x6b607e80ff0221 0x362105c0dd0221 0x44408a80dd0032)) (q (w 0x10ec019811481bb 0x81610282ca849b 0x10ee02880530685 0xa5a028c0510659) (w 0x86c0cd444384fa 0x111e10784458432 0x8da224c15707ad 0x75a11bc323020a))) (q (q (w 0xd6400641d780a6 0xd6609c818c8647 0xb34175444b831e 0x7c000c1930002) (w 0x20c036806b0046 0x66a036c0b70102 0x70c122408183d6 0x19405640838492)) (q (w 0x91c0d282448387 0x69e0d38248834b 0xc9a0f5c1e10481 0x6d400042cd8622) (w 0x7a404040018362 0x8541fb82ba8103 0x82c08a41b184ba 0x884207823c83d3)))))) (q (q (q (q (q (w 0xb36166830e8417 0xd8a018c03100a9 0x60c1d140558172 0x246048836e85d7) (w 0x74e0ea801703a5 0xc3e1498437057d 0xe9207bc0f70505 0xdc0dd428382f6)) (q (w 0xdba188c27504e6 0x80c12443f785d6 0x79c08c4203848e 0x95c157411983b2) (w 0x4ce061813283cf 0x3ca07ac0c101e9 0x2fc06c40f38182 0x95e12b82ac81b3))) (q (q (w 0x99a146c2550519 0x94c134426784a6 0xa4612a829084d3 0x9aa12ac2550515) (w 0x13421d425384a6 0x9ae0608438809b 0xdd206ec43d01b9 0x83400e428b87ea)) (q (w 0x60c88000803b 0x64a063c2e3018d 0xba416c419185de 0x83617482dc8327) (w 0x31a156c2e905bd 0xc6c0c840c78636 0x2fe05f800c8323 0x32064c0c90019)))) (q (q (q (w 0x30400640c5818a 0x30e061800c8183 0x32157c36d0019 0xe7400642d9873e) (w 0x361a6800c85bb 0x352003c00701a9 0x2c06a40098012 0x35617f82f48017)) (q (w 0x3ca16fc08f0155 0x55c0ad8165005e 0x10dc16042e38156 0x1c1a142e9852e) (w 0x632177c0090016 0xa64161811702ba 0xc0417e82d1067e 0xb7e16f82228637))) (q (q (w 0x9cc18881af03a2 0x744048822283a3 0xc6c13981af0756 0xed41288363046e) (w 0x8c40ec830f04fa 0x8d41dd83b7044e 0xb0a048c3b10336 0x4640b0831f0682)) (q (w 0x24413d8311074e 0x974187827d076a 0xaa41188227076e 0x66c11a83bb0772) (w 0x76412883b30762 0x46619582f68123 0xfe01f81a1039d 0x88c0b0c1f50001))))) (q (q (q (q (w 0x1f401841a18442 0x68404780a90156 0xe8c0c1836f007e 0xbf408e82b704be) (w 0xcfc1a2813f085a 0x9ec14d82bf031e 0xaa41c483af0622 0xd3c0ec82510772)) (q (w 0x7941d483b303da 0x4640e640318756 0x2ac097803d054e 0x6740e5403f85c6) (w 0xc0403e82f9088e 0x25c04d82230686 0xdbc1d2803f011e 0x6cc1d1818302f6))) (q (q (w 0x7e401883b50496 0xee415481ff044e 0xecc0ec82350776 0xeac04881e50752) (w 0xc61d8819b0462 0xc60188321074d 0xfe1d882030335 0xfa048c4110441)) (q (w 0x2fa018c2450062 0xb3c15c403f802a 0x66c10c80308233 0x86412240318762) (w 0xa0413f82e4825f 0x63c08b82988337 0x4b20d0c13f0566 0x72e0c7818b01fe)))) (q (q (q (w 0xc7419781a10575 0xbba0d0c32f056a 0x9f415f41d18762 0x7b612e83b283cb) (w 0x3da0fac22f06c5 0x3de1498299037e 0x6fe16183ff0479 0x91a0f2c2a903c9)) (q (w 0x18c04641f98102 0x7e2031c18b0116 0xffc162408d825e 0x4be117815f047e) (w 0x4ca0fcc2870539 0x80e0aa815900ce 0xc60cb81990061 0x7e20b0c1f302c1))) (q (q (w 0x1041a141998102 0xb3414b4041808a 0x7e61aa823c808b 0x1041a181b903a9) (w 0x6e616682988083 0x1160f0804503d5 0x6fe11780bb037d 0x75608e83f90765)) (q (w 0x7ae1d2817b0745 0x8bc16181d50689 0xee40ae82a906c6 0xeb40c5821103ab) (w 0x7d40f24231876e 0xaa415c83310682 0x1440204237827e 0xdbc1ad83a90836))))))) (q (q (q (q (q (q (w 0x7640ed83a5069e 0x57c05d80b30172 0x8bc161823d0476 0x103411b83b506c6) (w 0xae419883390682 0xee409f82110552 0x14615481188083 0xc2c08e81ed0575)) (q (w 0xedc02082308233 0x9a2020c3ad0776 0x62a072c1ab01ca 0xac4161415f83aa) (w 0xc2416883410532 0xd3c0f0823f061a 0x7441b181290166 0x45c1b7820702c6))) (q (q (w 0x57c0ae818f01fe 0x72a059c18b03ea 0x22c05680e300b6 0x2cc10a835b00f2) (w 0xeec1db818f02be 0xd6a02dc041075a 0x7440a1805580aa 0x8ec0f0834f024e)) (q (w 0x6340708119047a 0x40c02e408b827e 0xea40a2804903a2 0x76c1b7834f06b6) (w 0xbac05d80b903b2 0xd8c08c823d0476 0x4fc04581870272 0x1c2024c3b703ea)))) (q (q (q (w 0x4410780870402 0x2b404d8343002e 0xdbc03c84030836 0xe8c0bd8183074a) (w 0x12410a835b0286 0x1041d683bb00b6 0x85403c835c8023 0x984131819a8083)) (q (w 0x2c00484148093 0x8ac105405b8796 0x16e003805a80bb 0x7a403cc0d90229) (w 0x26c04b8414810f 0x9d40e081ba8117 0xf2c02d40b384f2 0x2e60b2816300b7))) (q (q (w 0x19e0ac806702a9 0x40e1e881df06a1 0x4660a1814500b5 0x49e06080bf0229) (w 0x4ca0afc0df01b1 0x66e0ac815b02c6 0xb020d5c27b04ed 0x92c13741bb8866)) (q (w 0xe401d82e08397 0x24c03580a48073 0x9d40e082788077 0x24e0ef829880d7) (w 0x7061908425077d 0x6160c2818106e1 0x756090811f000d 0x2400380c1021d))))) (q (q (q (q (w 0x2fe0048007017e 0xf8c00480070825 0x7a60bd841283b7 0x2ac03b804b0816) (w 0x2b20f6c1070152 0x10520fac077009e 0x5ec1e241e983d2 0x2740f4420187ba)) (q (w 0xdc204ec1ed03ea 0x26420c4207864a 0x604141409d813a 0xe3c0be83a28417) (w 0x3540e642318416 0x36408740d58446 0x51407e81f5046f 0x8ee0c681650462))) (q (q (w 0x24088804b06f9 0x7d41be423f81da 0xe6c05f4247800e 0x16c0c18247047e) (w 0x2c20d837c847f 0x8fe02d8183047e 0x444087801501b1 0xb401f401581d6)) (q (w 0x8fa016c111021e 0x560a28143002a 0x2e40b2818103a1 0x50c00a818d007f) (w 0x8c40c64015828a 0x5fc1de40b9802a 0x106410342318306 0x4620f6c1ed0462)))) (q (q (q (w 0x5411882070476 0xb400282368477 0x81c0c680fd03da 0x2c0ed40058462) (w 0x5ec1f18005005b 0x50c00a80b90476 0x47c1d14005828a 0x560bd817d0232)) (q (w 0x42c02580c302a5 0x2e620d81f50156 0x26c06080c302a9 0x2e620d80b903ea) (w 0x754004800b055d 0x16c0c180b906fa 0x61c0a28143023e 0x2e60028015062a))) (q (q (w 0x55207ec18507ed 0x54e07d841b0266 0xf520c2c0fd03a2 0x746113822d0596) (w 0x6140c081530231 0x5418a80b901fa 0x5140a18005030e 0x561188206800b)) (q (w 0xe8205cc00b017d 0x7da05fc37502f2 0xaba08cc22503fe 0x50e1be80070012) (w 0x110c0a2c2f10399 0x50a0a9c1df0366 0xada0a1c37d0016 0x2c1ca41798376)))))) (q (q (q (q (q (w 0x3ac0768007030b 0x240c240eb87de 0x5e2003c3ef000e 0x2fa004c27d04ba) (w 0x13c1ca4179800a 0xa8c0e2828e830b 0x13c20e4187853e 0x6ee08780ed0226)) (q (w 0x5ec07080df02de 0x7041df8147085e 0x1409c82bd02f2 0x13c033839482df) (w 0x70407581150096 0x7161df817b07ae 0xf5c0e081bb02f1 0x1407083bf02f6))) (q (q (w 0x1d404b80ae8377 0x3241968178815f 0x6ec0e2811501da 0x5ec1eb817902de) (w 0x7b600281c1077e 0x7b4025804f0191 0x5bc0dd81c50382 0x55a064c00502f2)) (q (w 0x71409b80c9012e 0xefc0bd83d70376 0x3260b7800502f2 0x3620b7c04b0309) (w 0x140bc81c103ea 0xae2064c0c901be 0x26c1ca40d983f2 0x4e42244185812e)))) (q (q (q (w 0xefc0a3817b026e 0x6ee0548178828f 0x7161eb817b077d 0x43a0f6c13902a9) (w 0x7e607081f781be 0x45408980e101d5 0x3ac0b4820283ff 0x1e0ff80df000e)) (q (w 0x5ec0e0804f0515 0x7d40c240eb877e 0x7040bc80cd028e 0x141df817b07ae) (w 0x51c0758006828f 0x70406483f102f2 0x141df817b07ae 0x1e10281e6800b))) (q (q (w 0x32607782510165 0x1dc03a840b0155 0x5d40bb81790376 0x4dc0f64075800a) (w 0x22c0fa832080ef 0x1d40bc8173077a 0x432002c00502ea 0x95a03ac0e101be)) (q (w 0x8ac1b54007800e 0x85402e40eb8452 0x4361d5836306b6 0xa8a0a3c1df0361) (w 0x8401c40818102 0xe60f081b08043 0x7a20b4c3fd0389 0x16a0bbc04f0096))))) (q (q (q (q (w 0xf8a0c2c1db02f6 0x6c6005805b02f6 0x7a4019807500f1 0x2b4055807b00fa) (w 0x1d60bd817d0746 0xf3c14c81b30289 0xf3401380b304ba 0xf440ef803d0796)) (q (w 0x63408b81250216 0x12c02981690272 0x102c2158201080e 0x1d40238351009e) (w 0x5160bd817d0746 0x6741398289088d 0x6760e681cf035e 0x85c15280f70441))) (q (q (w 0x6840a782b70426 0xb4c17f811d063a 0xbec17a82f7085a 0x9740a383c7033a) (w 0x9b415e83c90782 0xf341e983cb004e 0xa1414f402782f6 0xf440ef802681ef)) (q (w 0x5ec07480f501ee 0x7dc0b4818d02ba 0x484073818d02e2 0xd9405b81450296) (w 0x2a4100808f00d2 0x101c03d842b06a2 0x13c20580470096 0x5a409f8075007a)))) (q (q (q (w 0xe8c002835d0692 0x442013c17b02fa 0x57c0874075809e 0x3dc1f6407580ea) (w 0xcf415d82a904b6 0x774120830b023a 0x14c02583db01ea 0x52a087c2150416)) (q (w 0x43c08980df06b2 0xf9401c83e900ea 0xd240b4813f07d6 0x9c1af83bd0416) (w 0xe41f2410f800a 0x4fc087812507d2 0xd7c1de820b02d2 0x23201cc005004e))) (q (q (w 0xfaa087c125066a 0x9c09f82b90552 0x23411a8080823b 0x9741f48081824a) (w 0x4741f6808d87ca 0xf8c09f82bb04b6 0x5a401383bd0416 0x51612e83e4823b)) (q (w 0x2361f1825b0119 0x7320a3c24d0155 0x14c1ed81df0366 0x96406b8147007a) (w 0x46c21683e70496 0x2a4034819c81af 0x5dc1ed807b03be 0x82c1f1803d00a6)))))))) (q (q (q (q (q (q (q (w 0xcc06e4069877a 0x2ac03d807d03d2 0x35c10040dd815a 0x3740bb80690856) (w 0xfa41f283eb04a2 0xf8c1de820b0102 0x99a034c169085a 0x52c09c818d024a)) (q (w 0x14046806901ce 0x5a401383bd0416 0x9a407281a680d3 0x52c09c818d024a) (w 0x51414c40d781ce 0x39609c818d022e 0x52c09081710319 0x9240ec80e50237))) (q (q (w 0xef410580050692 0x46a072c02702d2 0xef410580050692 0xb8208dc169004e) (w 0x6d41318281003e 0x80414c829700b2 0x17c21581df039a 0xf4029817707b6)) (q (w 0x82c1c883e107b2 0x1b41b34145877a 0x1ec03e84130052 0x6f40a280ad00e6) (w 0xf6409f80e5088a 0xd7c1c883e107c6 0xcec1068193000a 0xfb419b82d1085a)))) (q (q (q (w 0x4e40c68117026a 0x47419780690236 0x5a4013803907be 0xa409283e88053) (w 0x1a408d8139031a 0xef4105811d065e 0x5a4013803907be 0x104c01980788053)) (q (w 0x2b4055807b00fa 0x734000820080db 0xf6c02f842b003e 0xf4029817700b2) (w 0xc740c9842d00da 0x4941f480e50652 0x33409c818d022e 0x82c1c883e10236))) (q (q (w 0xd7c10b8213077a 0x84412481d9000a 0xe41ef81690052 0xc4407a406d804e) (w 0x12c08b827b00ea 0x94406e82990526 0x78c119831d07d2 0x1b404680690102)) (q (w 0x914041824903b2 0xf7c06b80290422 0x141a481690072 0x9c1de820b07c6) (w 0xa405b83668053 0xa6013800506be 0x1f420980330221 0x11c05680ab00f6))))) (q (q (q (q (w 0x82c01483530246 0x9e0b48027077a 0x32014c0970861 0xe602780470096) (w 0x8bc0ee82a90485 0x5bc0ba840a80d3 0x109a036c107009e 0x1b405680ab00fa)) (q (w 0x13c06040738052 0x30203cc0ed0052 0xa403c80ad00fa 0x1d203cc02701da) (w 0x1e403b814b0242 0x56a03ac027000a 0x1ca03cc3330266 0x70403ac02700ea))) (q (q (w 0xeac0c083c48103 0xd0c0c08414811b 0xeb40c083c6819b 0xda411783f281cb) (w 0xaa406c40eb81d6 0x2ac017815881b3 0x4ec003411b8136 0x3cc0968285058e)) (q (w 0x52a003c0e101f6 0x2b4021800700ee 0x38408d80cd00fa 0x1d40028167031a) (w 0x1e01380290102 0x2040028077072d 0x154086411b804e 0x85405b805c821b)))) (q (q (q (w 0x6041a8835d06ca 0x46412280e5021a 0x23404781f10412 0xf4c05b80d8821b) (w 0xd441ae836507aa 0x1a206cc005027e 0xeec1dc83a900aa 0x6041ad834f06c6)) (q (w 0x15600280eb01b2 0x86c22282530331 0x84402a80e50432 0xe5c069810d041e) (w 0x3cc0c680e1000a 0x63407080fb025a 0xa404080750236 0x10c2208003000e))) (q (q (w 0x2a404f80ad002e 0x142001c02700fa 0xf541e98051845a 0x1441dc405586ca) (w 0x1540c083630776 0x434046820f0422 0x5c04f800302ba 0x1f405680a90086)) (q (w 0xa403a8005027e 0x1e2001c007004e 0x33404d80ab005e 0x9c01480750006) (w 0xf440c083b68007 0x5e00180fc800f 0x704066802f0335 0x2a405580130052)))))) (q (q (q (q (q (w 0x58c01f401381fa 0x5841e9403f8382 0x10e1e183c9071a 0xc0416881ab052d) (w 0x54c1e780430442 0x6bc0e0818f022e 0x1c1a881df01aa 0x3f4056803d0786)) (q (w 0x1460cf83cc8087 0xbd41a081ab0589 0x6bc0218051039e 0x54c0ef83cf01aa) (w 0xd941a883c3045a 0x1c0e0818f022e 0x10e07e80ad007a 0xc9c0e781a30531))) (q (q (w 0x16416a82d7085a 0xee2011c1df0046 0x1461c483af02c2 0x29416181fd0001) (w 0xbf4156833f0076 0x8c02882210606 0x354042835b016e 0x8b401881df00e2)) (q (w 0xd8c008834f0752 0x10c0c083af0712 0x3f40568441007a 0xe4c08b800f011a) (w 0x1f400381c1031e 0x63c071812b0252 0x25c066808f002e 0x57407e809f0136)))) (q (q (q (w 0x5440e0816302ce 0x5c0c5803f0026 0x13c21f40018382 0xa32007c001000f) (w 0xb1c0778011838e 0x4ec009c0770592 0x62c20b818e802f 0xc61ae81790047)) (q (w 0x2fc0008107029a 0x58c0c5403b801e 0x63c1be81d5007f 0xec0c1835702f2) (w 0xee000800f017e 0x10e0bc818f017d 0x48408f803f0285 0x41ab81790086))) (q (q (w 0x60c018403f817e 0x41c0a680bf007e 0x26c05540318002 0x10e0008127007f) (w 0x30c0ad4051815e 0x102202ac04b0216 0x2cc16e8153083e 0x45c092810b05b2)) (q (w 0x100404f8421031e 0x1b401c80c50716 0x12c01e8005020e 0x144014800100a6) (w 0x12c01483228073 0xec01880390002 0x1a606f811280a3 0xc8a036c0970155))))) (q (q (q (q (w 0xec0188039007e 0xc4028806d00a2 0x50c0c1805a8063 0xee03980008073) (w 0x13c03a8055031d 0x403980ab0002 0x2b400c82ec807f 0x134093404f809e)) (q (w 0x3bc02780c50166 0x1c16e404d820e 0x27c04d8001009a 0xc0c5404d807e) (w 0x3c0538042809f 0x5240c54043807e 0x102411381670592 0x6cc0ef815301aa))) (q (q (w 0x2b401e80530716 0x48c092800d05b2 0x1fc0008107022e 0x13401d808f0062) (w 0x26c04f800f0732 0x2e2006c043007e 0x5440b2816303f2 0x26c1cd818f031a)) (q (w 0xfc01d800f001a 0x8e2006c0290002 0x10a2007c195032e 0x3c0d2402984f6) (w 0xf440c18382801f 0x340c680be8077 0xd0417383d2807f 0x57410a823d0612)))) (q (q (q (w 0xf5411780310162 0xfc0c1836502ce 0xea021c00d017e 0x2fc1e6810f0012) (w 0xf4c15483cf07aa 0x60c1ea8039019e 0x59c0ae80010846 0x63c07380df027e)) (q (w 0xe40c18043078e 0x2fc01f816502c6 0x241bf4043801a 0x3bc1c081870076) (w 0xe1c1c2843503f2 0x2607383710282 0x59c0ae80310002 0xfc0b281630072))) (q (q (w 0x63c021800d017e 0x6e201fc00d017e 0x1141fd82ab0092 0x13605b81e1037e) (w 0xafc0d780290701 0xde4116822303ca 0xcbc17e808f0142 0xa619983310682)) (q (w 0xa415b825d06fd 0x4fc1c2843506c2 0x49401d818b070e 0x47c090803902c6) (w 0x3400080bf007e 0xb1c00882c88053 0x19c0c580ef0276 0x72c1e6401182c6))))))) (q (q (q (q (q (q (w 0x74415f833f062e 0xf3c12a83c504fa 0x55c07480ef0142 0x60c1ea82a900ce) (w 0x58c01d83d306ca 0x4401481830262 0x47c09281210072 0x400680bf007e)) (q (w 0x41c0a680228023 0x60c00680bf0002 0xa610a80448047 0xc3a01fc2950799) (w 0x89c1e682a904ba 0x92412283d303b2 0xa41e3803f0422 0x1dc07783cf04fa))) (q (q (w 0xd4408b813f0062 0x2fc092803b0246 0xf52014c00d0002 0xd4405a80290026) (w 0xc40008123024a 0x8c09d80d10306 0x63400680bf02c6 0x4e00680bf02c6)) (q (w 0x10c08f81210071 0x3405f80010026 0x58c00b818a8027 0x77c0e98376802f) (w 0x9c414b81af03b2 0xcfc1a3831705a2 0x89c0f283848047 0x2f402240298702)))) (q (q (q (w 0x74122403f842a 0xfc1bd807f0052 0x8c084810b0062 0x3a407680110182) (w 0xe0400b838704fa 0xec08f81210072 0x2fc091834b024a 0x3400981170002)) (q (w 0x58c0c5813702aa 0x408f81210072 0x552008c00d017e 0x62c09b80110632) (w 0x58c0098107029a 0x408f81210072 0x50a008c00d017e 0x5940b381630012))) (q (q (w 0x440c6818f02ba 0xc400680bf0026 0xbc07a40018002 0x37c06581f90226) (w 0x14044400981c2 0x7bc0b5800e801b 0x49407f842b0016 0x5dc02980470242)) (q (w 0x92406e818b031e 0x85401383c70106 0xd741df83cb002a 0xe8c0b9814d0422) (w 0x622005c17d02f6 0x2e2007c11f02da 0x1040064011820a 0x8441e3805b027a))))) (q (q (q (q (w 0x62c0c78121023e 0x5f40a683a302d2 0x36005800502f6 0x48409181a90049) (w 0x924122818f00c6 0x5e00281f502d2 0x534108800d0746 0x81c005817b02fa)) (q (w 0x8c2005c14d02fe 0x5dc00a400d8026 0x760d881848027 0x52011c24f0091) (w 0xf8c016402581ba 0xf3412e81a0804f 0xf4a014c17b0016 0x3dc1ea402d82f6))) (q (q (w 0xae405c82a90012 0x1406b83490272 0x4940c7818d027e 0x5f41d181690016) (w 0xf42004c17b0796 0x5a40bd80090052 0xd92004c02d065e 0xd4400582410176)) (q (w 0x540be83a3008e 0x63a014c17b029a 0x241e3402d8006 0x534183817b0052) (w 0x5f401283a28013 0x24017c14d02f6 0x5401681688013 0x64413280c6805b)))) (q (q (q (w 0x1840fd806f05b6 0x2c04a805d014a 0xf441e4838d0782 0x48400e8135024a) (w 0x48c1a880bb023e 0x5f41d1814d02d2 0x274100403182f6 0xab416882990062)) (q (w 0x9fc1208313061a 0x2ec097822f0502 0x5ac1b283d5037e 0x1fc002818b02ba) (w 0xd4408b80150016 0x7409283d10246 0x5f41d1811f0242 0x160a6816902f6))) (q (q (w 0x5ac1b2804d07a9 0xf241c683c102ba 0x47c090801d026a 0xd44005811706ba) (w 0xe8c09283d10246 0x5ec0a6816902fa 0x540b48005009e 0x6b400e400b829a)) (q (w 0x63c0c6813900d2 0x5f41d181690016 0xb2005c17b029a 0x3e41704031829a) (w 0x15c00f80db0056 0xa6409a80bd00b2 0xf4400e835d052e 0x49408f8121000a)))))) (q (q (q (q (q (w 0x64c1688031022e 0x17c1a88313061a 0x4c0238029039a 0xf1c005803d080e) (w 0xe8c0a6801502d2 0xf241c683c102fa 0x16004842d02f6 0x5f41d1810b04ed)) (q (w 0x10b40e681af02f6 0x52005c27b0012 0x82014c14d00f6 0x64c02c8057003e) (w 0xf3c00582970652 0x2a404c83c50366 0xe341e081cd0052 0x45c004842d0792))) (q (q (w 0x17c09a812507a2 0x741b280b7060a 0xd4400a811f0242 0xe8c0a681690246) (w 0xc1401e817b02fa 0x52004c14d002a 0x4c012400b8006 0x5f41d1835d0012)) (q (w 0x21a004c17b029a 0x101c06e401f8066 0x5ec0be83a30012 0x5a004c14d002a) (w 0x5f41d18009043a 0x53400a800502f6 0x40a002c14d005a 0x42004c123024a)))) (q (q (q (w 0x112c15082a301ce 0x77c1e8818f031a 0x101c023800906a2 0xf2c00281d9005e) (w 0x5340b480150746 0xa42002c17b02fa 0xdca004c27500d6 0x34008c0050002)) (q (w 0x8b404882e6802f 0x2408082748043 0x140c083bc8013 0x1400083da804b) (w 0x9601281ea8053 0xb44049402b8002 0xf741168366805b 0x1400083ea805f))) (q (q (w 0x1400083d68063 0x1400083bc8067 0x22c00283bc8073 0x2a403d840a8077) (w 0x1c083803b0156 0x6c00f8126800f 0x14c20280ad00ca 0x110200dc01103ae)) (q (w 0x104a00fc4130032 0x101405680350032 0x101200cc053000a 0xdc13581b70146) (w 0x660298019022a 0xd602981c30809 0x6602983050031 0xdc0898005003d))))) (q (q (q (q (w 0xd402980190222 0xa4008801b0002 0x1400083a48023 0x3401c80110302) (w 0x442008c153001b 0x5d400340098012 0x1e0e080170066 0x10fc04380f10825)) (q (w 0x2200cc0050026 0x3bc179812504a2 0x2402580c88013 0x2600681c9002e) (w 0xd1c0f980230059 0xaa4173802105d2 0x77c00283d90722 0xc1400c401b801a))) (q (q (w 0x87c003802b0012 0x5a00cc2bd002e 0x23c218401f8006 0x4d41b3802f0036) (w 0x47c0ae83e9004e 0x62c08b81250242 0xfac1a9801f031e 0x6400b80470026)) (q (w 0x1c0158009000a 0x1a004c2bd043e 0xbc16f4013831e 0x110c01e831d05fa) (w 0x48c1a981df0022 0x5c10f8013022e 0xf9c0d9802b000e 0x2600680050012)))) (q (q (q (w 0x241f48125031d 0xc00280070056 0x1410083ed002e 0x494005818e8007) (w 0x72004c02b0002 0x62c0c7816b0242 0x2c015800f801e 0x27400a40118002)) (q (w 0x48c04983528027 0x141f4800d022e 0xcdc168818f0012 0xaa412e8141056e) (w 0xd7c1de800907d2 0xfb4005800507ca 0x400980050022 0x3c00140058056))) (w 0x4012800b000a 0x70062 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872411 : (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) p1872411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h55 h60 h61 h78 h80 h95 h97 h107 h123
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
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
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z2152 98),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z588,Z2768,Z588,Z588⟩,⟨(R u82 Z1115 82),Z3738,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3976,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨Z158,(R (R Z2299 u47 47) u61 61),Z158,Z158⟩,⟨Z663,(R (R Z2909 u119 119) u128 128),Z663,Z663⟩,⟨Z1213,Z3828,Z1213,Z1213⟩,⟨Z1765,Z4016,Z1765,Z1765⟩⟩,⟨⟨Z330,(R (R Z2460 u47 47) u64 64),Z330,Z330⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z3199 u61 61) u64 64),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u60 Z1404 60),Z3874,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u98 Z1937 98),(R Z4036 u91 91),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u1 Z415 1),(R u60 Z2664 60),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 Z1007 82),Z3488,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1516,(R Z3940 u78 78),Z1516,Z1516⟩,⟨Z2031,Z4057,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u123 (R u107 Z2199 107) 123),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z614 u80 80),Z2787,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1156,Z3759,Z1156,Z1156⟩,⟨(R (R Z1654 u95 95) u128 128),Z3981,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z194,Z2332,Z194,Z194⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u60 Z2966 60),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1225,Z3832,Z1225,Z1225⟩,⟨(R u98 Z1838 98),Z4022,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z335,(R (R (R Z2486 u80 80) u111 111) u128 128),Z335,Z335⟩,⟨(R u82 Z903 82),(R (R Z3226 u125 125) u128 128),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1443 u91 91) u124 124),Z3881,(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨Z1958,(R Z4042 u91 91),Z1958,Z1958⟩⟩,⟨⟨(R u65 Z450 65),(R Z2696 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1023,Z3620,Z1023,Z1023⟩,⟨Z1535,(R Z3951 u78 78),Z1535,Z1535⟩,⟨Z2051,Z4061,Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2223,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z622,Z2805,Z622,Z622⟩,⟨(R (R Z1179 u95 95) u119 119),Z3763,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3985,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z233 65),Z2356,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z778,(R u60 Z3085 60),Z778,Z778⟩,⟨Z1267,Z3859,Z1267,Z1267⟩,⟨Z1854,Z4027,Z1854,Z1854⟩⟩,⟨⟨Z344,(R u98 (R u82 Z2577 82) 98),Z344,Z344⟩,⟨(R u82 Z910 82),Z3335,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1481,(R Z3901 u91 91),Z1481,Z1481⟩,⟨Z1988,(R Z4046 u91 91),Z1988,Z1988⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R (R Z2724 u55 55) u61 61),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1065,Z3639,Z1065,Z1065⟩,⟨(R Z1551 u78 78),(R Z3964 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2064,Z4078,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u107 Z2250 107),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z657,(R (R Z2884 u55 55) u64 64),Z657,Z657⟩,⟨Z1191,Z3813,Z1191,Z1191⟩,⟨(R u98 Z1739 98),Z3998,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z249,(R Z2380 u78 78),Z249,Z249⟩,⟨Z790,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z790,Z790⟩,⟨(R u82 Z1325 82),Z3863,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1894,(R Z4031 u121 121),Z1894,Z1894⟩⟩,⟨⟨Z378,(R (R Z2616 u55 55) u59 59),Z378,Z378⟩,⟨(R (R Z967 u91 91) u115 115),Z3399,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3921,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2011,Z4051,Z2011,Z2011⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z2752 u119 119) u125 125),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u18 Z1095 18),Z3684,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3971,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2154 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z590,Z2778,Z590,Z590⟩,⟨(R u82 Z1119 82),Z3741,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3977,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z159,(R (R Z2300 u47 47) u61 61),Z159,Z159⟩,⟨(R Z669 u78 78),(R (R Z2910 u119 119) u128 128),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1216,Z3829,Z1216,Z1216⟩,⟨(R u34 Z1802 34),(R Z4017 u91 91),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z331,(R Z2461 u64 64),Z331,Z331⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z3200 u61 61) u64 64),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1432,Z3875,Z1432,Z1432⟩,⟨(R u98 Z1942 98),(R Z4038 u91 91),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u65 Z434 65),(R u60 Z2665 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1008 82),Z3493,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1527,(R Z3943 u78 78),Z1527,Z1527⟩,⟨Z2042,Z4058,Z2042,Z2042⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u123 (R u107 Z2204 107) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z616 u80 80),Z2801,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1158,Z3760,Z1158,Z1158⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3982,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z201 1),Z2333,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u60 Z2977 60),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1226,Z3837,Z1226,Z1226⟩,⟨(R u98 Z1839 98),Z4024,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z340,Z2499,Z340,Z340⟩,⟨(R u82 Z906 82),(R (R Z3227 u125 125) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1444 u91 91) u124 124),Z3897,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z4043 u91 91),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨Z460,(R (R Z2697 u115 115) u124 124),Z460,Z460⟩,⟨Z1051,Z3632,Z1051,Z1051⟩,⟨Z1539,(R Z3960 u78 78),Z1539,Z1539⟩,⟨Z2054,(R Z4062 u121 121),Z2054,Z2054⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z2239 60),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z625,(R (R Z2880 u55 55) u64 64),Z625,Z625⟩,⟨(R (R Z1180 u95 95) u119 119),Z3764,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3986,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z237 65),Z2358,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z781,(R u60 Z3086 60),Z781,Z781⟩,⟨(R (R Z1285 u91 91) u121 121),Z3860,(R (R Z1285 u91 91) u121 121),(R (R Z1285 u91 91) u121 121)⟩,⟨Z1866,(R Z4028 u115 115),Z1866,Z1866⟩⟩,⟨⟨Z346,(R u98 (R u82 Z2583 82) 98),Z346,Z346⟩,⟨(R u82 Z914 82),Z3339,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1494 u95 95),Z3902,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2005 u111 111) u119 119),(R (R Z4047 u91 91) u121 121),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z512,(R (R Z2747 u119 119) u125 125),Z512,Z512⟩,⟨Z1072,Z3680,Z1072,Z1072⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3965,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2070,Z4132,Z2070,Z2070⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u107 Z2254 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z658,Z2901,Z658,Z658⟩,⟨Z1192,Z3823,Z1192,Z1192⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z4004,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z261,(R (R Z2456 u47 47) u64 64),Z261,Z261⟩,⟨Z792,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z792,Z792⟩,⟨(R u82 Z1329 82),Z3864,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z1900 u97 97),Z4033,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨Z385,Z2647,Z385,Z385⟩,⟨(R u18 Z986 18),Z3417,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3922,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2019,Z4053,Z2019,Z2019⟩⟩,⟨⟨(R u107 Z551 107),Z2753,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u82 Z1103 82),Z3688,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3972,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,(R u34 Z2125 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z2160 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z612 u80 80),Z2781,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u82 Z1120 82),Z3756,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u63 (R u31 Z1573 31) 63),(R Z3978 u121 121),(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨(R Z190 u66 66),Z2309,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z694,Z2922,Z694,Z694⟩,⟨Z1217,Z3830,Z1217,Z1217⟩,⟨(R u98 Z1836 98),Z4018,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z333,(R (R (R Z2484 u80 80) u111 111) u128 128),Z333,Z333⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z3201 u61 61) u64 64),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1437,Z3876,Z1437,Z1437⟩,⟨(R u98 Z1943 98),(R Z4040 u91 91),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2666,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1009 82),Z3495,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1528,(R (R Z3944 u78 78) u91 91),Z1528,Z1528⟩,⟨Z2045,(R Z4059 u115 115),Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u123 (R u107 Z2206 107) 123),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z617 u80 80),Z2802,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1176 u95 95),Z3761,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3983 u91 91),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z231 65),Z2339,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z3013 u121 121) u124 124),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1231,Z3854,Z1231,Z1231⟩,⟨(R u98 Z1840 98),Z4025,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z341,(R (R (R Z2538 u97 97) u115 115) u121 121),Z341,Z341⟩,⟨(R u82 Z907 82),Z3317,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1447,Z3899,Z1447,Z1447⟩,⟨(R (R Z1982 u47 47) u55 55),(R (R Z4044 u91 91) u115 115),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨Z472,Z2700,Z472,Z472⟩,⟨Z1063,Z3635,Z1063,Z1063⟩,⟨Z1541,Z3962,Z1541,Z1541⟩,⟨Z2057,Z4064,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 Z2242 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z628,(R (R Z2881 u55 55) u64 64),Z628,Z628⟩,⟨(R (R Z1181 u95 95) u119 119),Z3784,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),Z3988,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z238 65),Z2367,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z782,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z782,Z782⟩,⟨Z1288,Z3861,Z1288,Z1288⟩,⟨Z1867,Z4029,Z1867,Z1867⟩⟩,⟨⟨Z349,(R u98 (R u82 Z2586 82) 98),Z349,Z349⟩,⟨(R u82 (R Z916 u66 66) 82),Z3392,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3903,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4049 u91 91),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z539,(R (R Z2748 u119 119) u125 125),Z539,Z539⟩,⟨Z1074,Z3682,Z1074,Z1074⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3966,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2083,Z4152,Z2083,Z2083⟩⟩⟩,⟨⟨⟨Z139,(R u107 Z2256 107),Z139,Z139⟩,⟨Z659,(R (R Z2906 u119 119) u128 128),Z659,Z659⟩,⟨Z1202,Z3826,Z1202,Z1202⟩,⟨Z1746,Z4008,Z1746,Z1746⟩⟩,⟨⟨Z300,(R (R Z2458 u47 47) u64 64),Z300,Z300⟩,⟨Z795,Z3177,Z795,Z795⟩,⟨(R u82 Z1331 82),Z3866,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1905,(R Z4034 u91 91),Z1905,Z1905⟩⟩,⟨⟨(R Z403 u80 80),(R u60 Z2652 60),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u82 Z997 82),Z3439,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1500,(R Z3923 u91 91),Z1500,Z1500⟩,⟨Z2020,Z4055,Z2020,Z2020⟩⟩,⟨⟨(R u107 Z556 107),Z2755,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u82 Z1107 82),Z3733,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3974,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,(R u34 Z2137 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z2161 98),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z613 u80 80),Z2782,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1129,Z3758,Z1129,Z1129⟩,⟨Z1643,Z3980,Z1643,Z1643⟩⟩,⟨⟨(R Z193 u66 66),Z2329,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z761,(R (R Z2934 u59 59) u61 61),Z761,Z761⟩,⟨Z1222,Z3831,Z1222,Z1222⟩,⟨(R u98 Z1837 98),Z4019,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z334,(R (R (R Z2485 u80 80) u111 111) u128 128),Z334,Z334⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z3225 u125 125) u128 128),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1442 u91 91) u124 124),Z3877,(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨(R u98 Z1948 98),(R Z4041 u91 91),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2695 u115 115) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1011 82),Z3596,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1530,(R Z3945 u78 78),Z1530,Z1530⟩,⟨Z2046,Z4060,Z2046,Z2046⟩⟩⟩,⟨⟨⟨Z88,(R (R u107 Z2218 107) u111 111),Z88,Z88⟩,⟨Z618,Z2804,Z618,Z618⟩,⟨(R (R Z1177 u95 95) u119 119),Z3762,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3984 u91 91),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z2345,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z3015 u121 121) u124 124),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1235,Z3858,Z1235,Z1235⟩,⟨Z1852,Z4026,Z1852,Z1852⟩⟩,⟨⟨Z343,(R u34 (R u18 Z2557 18) 34),Z343,Z343⟩,⟨(R u82 Z909 82),Z3333,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1472 u61 61),Z3900,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4045 u91 91),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨(R Z483 u2 2),(R (R Z2722 u55 55) u61 61),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨Z1064,Z3637,Z1064,Z1064⟩,⟨Z1548,Z3963,Z1548,Z1548⟩,⟨Z2060,Z4072,Z2060,Z2060⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 Z2243 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z656,(R (R Z2883 u55 55) u64 64),Z656,Z656⟩,⟨Z1182,Z3801,Z1182,Z1182⟩,⟨(R u98 Z1736 98),Z3994,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2369,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z788,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z788,Z788⟩,⟨(R u82 Z1316 82),Z3862,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1892,Z4030,Z1892,Z1892⟩⟩,⟨⟨Z377,(R u98 (R u82 Z2587 82) 98),Z377,Z377⟩,⟨Z917,Z3397,Z917,Z917⟩,⟨(R (R Z1496 u95 95) u125 125),Z3919,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2010 u111 111) u119 119),Z4050,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z543,(R (R Z2750 u119 119) u125 125),Z543,Z543⟩,⟨(R u18 Z1089 18),Z3683,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3969,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,(R (R Z2115 u97 97) u121 121)⟩⟩,⟨⟨⟨Z146,Z2276,Z146,Z146⟩,⟨Z660,(R (R Z2907 u119 119) u128 128),Z660,Z660⟩,⟨Z1210,Z3827,Z1210,Z1210⟩,⟨Z1752,Z4010,Z1752,Z1752⟩⟩,⟨⟨Z307,(R (R Z2459 u47 47) u64 64),Z307,Z307⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z3198 u61 61) u64 64),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1394,Z3873,Z1394,Z1394⟩,⟨(R u34 Z1922 34),(R Z4035 u91 91),(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z406,(R u60 Z2655 60),Z406,Z406⟩,⟨(R u82 Z998 82),Z3458,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1510,Z3924,Z1510,Z1510⟩,⟨Z2021,Z4056,Z2021,Z2021⟩⟩,⟨⟨Z565,Z2767,Z565,Z565⟩,⟨(R u82 Z1113 82),Z3735,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z3975 u115 115),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,(R u98 Z2148 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872411 ok1872411)
