import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2082559 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101717107957911) (lf 4353927054535982366758) (lf 10469769244)) (node (lf 114909770817679) (lf 12685107357) (lf 132507057856689) (lf 138550679928886)) (node (lf 102814874558603) (lf 1679437) (lf 13946297033705831350330) (lf 16643981408)) (node (lf 1400973) (lf 1777753) (lf 3162451) (lf 1400973))) (node (node (lf 10134610055) (lf 66524279136281) (lf 136355549880550) (lf 786462)) (node (lf 12013707411) (lf 106115557105825) (lf 134156727894226) (lf 12885606464)) (node (lf 2080587798) (lf 61028197523471) (lf 139104597409980) (lf 133057014022256)) (node (lf 792729753094504590) (lf 136354006204568) (lf 3342715) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 67624059232307) (lf 68727060930667) (lf 16107044899)) (node (lf 47830836387863) (lf 1646787) (lf 138554908754132) (lf 15704342595)) (node (lf 1368103) (lf 132505178546321) (lf 8658034785) (lf 1368103)) (node (lf 106114751783057) (lf 68725987057693) (lf 128652524994576) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 103366643826842) (lf 7584210991) (lf 133052584837166)) (node (lf 119307817394325) (lf 5436416071) (lf 4722911483303528562744) (lf 16241279054)) (node (lf 1400875) (lf 14832804051) (lf 3326245) (lf 1400875)) (node (lf 102266796662930) (lf 63229100089443) (lf 126454038577176) (lf 102266796662930)))) (node (node (node (lf 1204363) (lf 101167352135830) (lf 127008828350631) (lf 131951865233436)) (node (lf 7674566190327676371080) (lf 16980123837) (lf 132506990543024) (lf 12482887738)) (node (lf 12550627467) (lf 7315628109) (lf 68727731888189) (lf 16241279077)) (node (lf 1941681) (lf 66526963769431) (lf 3293533) (lf 1941681))) (node (node (lf 13355901063) (lf 66524816023593) (lf 1925227) (lf 16241279006)) (node (lf 14161207443) (lf 106115489988768) (lf 133605831098546) (lf 131954281152576)) (node (lf 106113677893785) (lf 495439394686681102) (lf 1056891) (lf 138554706460786)) (node (lf 96218677297294) (lf 1810587) (lf 9663963152) (lf 96218677297294))) (node (node (lf 13624500363) (lf 67623924949019) (lf 132507057873101) (lf 100067235512366)) (node (lf 30238650327047) (lf 1745097) (lf 8121147479) (lf 16241279043)) (node (lf 88858040197222780681601030) (lf 131955422724240) (lf 8657838145) (lf 88858040197222780681601030)) (node (lf 16174817457) (lf 16980353229) (lf 138548129792016) (lf 16174817457))) (node (node (lf 43432789794823) (lf 35738222026805) (lf 7449927759) (lf 105565330604086)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 136905641238713) (lf 827478)) (node (lf 11745452171) (lf 16443449557) (lf 3211577) (lf 11745452171)) (node (lf 3825639475) (lf 128658297348290) (lf 136349643374616) (lf 3825639475)))) (node (node (node (lf 1543626759) (lf 35737953558581) (lf 127008761233574) (lf 11677319198)) (node (lf 7674638256168252833928) (lf 1581121) (lf 67627817787475) (lf 126456320278586)) (node (lf 121506840682637) (lf 14832771277) (lf 4722929499901061333052) (lf 131956831289446)) (node (lf 1062952877965000844) (lf 66526963769429) (lf 3342701) (lf 1062952877965000844))) (node (node (lf 83572548509830) (lf 136902151184567) (lf 130307900334251) (lf 12214255651)) (node (lf 86321931657363) (lf 614467) (lf 112434528969722038816768052) (lf 639043)) (node (lf 105563922071704) (lf 53331750412361) (lf 1007727) (lf 105563922071704)) (node (lf 35737416622097) (lf 1728667) (lf 105562780467216) (lf 35737416622097))) (node (node (lf 13758472331) (lf 549472143847800858) (lf 15906726093) (lf 13087653934)) (node (lf 100615582834823) (lf 47834058006599) (lf 7986896951) (lf 16912449603)) (node (lf 127005338427527) (lf 16309199059) (lf 3293443) (lf 127005338427527)) (node (lf 32439284441139) (lf 139103053652125) (lf 100065759117336) (lf 32439284441139))) (node (node (lf 783705509597364358) (lf 68723570860061) (lf 62129856913489) (lf 12214517814)) (node (lf 1269787) (lf 15638143177) (lf 136905573990584) (lf 16241279062)) (node (lf 15771984011) (lf 65426915254343) (lf 3195205) (lf 15771984011)) (node (lf 65424767508519) (lf 860261) (lf 95667980976156) (lf 65424767508519)))) (node (node (node (lf 4765048839) (lf 35737953558553) (lf 136905372803303) (lf 548894)) (node (lf 3422773267) (lf 70373106745392) (lf 134706483716307) (lf 136351925076026)) (node (lf 8117414157133615939732) (lf 8707854109071898132620) (lf 139104664527037) (lf 131957099724906)) (node (lf 495422350444281894) (lf 136903762026649) (lf 3252619) (lf 495422350444281894))) (node (node (lf 2885804043) (lf 136352328261814) (lf 129758144512170) (lf 639011)) (node (lf 1237015) (lf 1663171) (lf 139104664576213) (lf 786499)) (node (lf 352291) (lf 53331750395921) (lf 8658067569) (lf 352291)) (node (lf 62126769446929) (lf 68725987057749) (lf 9664380944) (lf 62126769446929))) (node (node (lf 1171471) (lf 103916399583387) (lf 16980484301) (lf 11677769774)) (node (lf 88520954929301) (lf 127007083520135) (lf 2039929) (lf 827470)) (node (lf 126456052375686) (lf 6241820755) (lf 3178789) (lf 126456052375686)) (node (lf 102816619585683) (lf 70375254491224) (lf 13087473688) (lf 102816619585683))) (node (node (lf 95667109314694) (lf 11658900734477227950108) (lf 4722875450107926216752) (lf 128655075131446)) (node (lf 32437673615371) (lf 12175328511995280900106) (lf 8389615675) (lf 15435874400)) (node (lf 129205167022219) (lf 531473140380483654) (lf 3342661) (lf 129205167022219)) (node (lf 531455546046693398) (lf 61029808365607) (lf 10469531676) (lf 531455546046693398))))) (node (node (node (node (lf 1138823) (lf 101717107859607) (lf 4353927053985891008550) (lf 10469810204)) (node (lf 114909770817677) (lf 16980091067) (lf 132506789224625) (lf 105565599039546)) (node (lf 10537361547) (lf 6241755211) (lf 2072701) (lf 16912449632)) (node (lf 1941675) (lf 53332287348821) (lf 3277139) (lf 1941675))) (node (node (lf 11208351879) (lf 35737953542169) (lf 131957033582792) (lf 15435874334)) (node (lf 14161191059) (lf 106115288670369) (lf 134156727894194) (lf 12885688384)) (node (lf 2080587790) (lf 495439944778072134) (lf 139104597278908) (lf 136355548954736)) (node (lf 96768768688294) (lf 136354006106264) (lf 83572547584016) (lf 96768768688294))) (node (node (lf 13624270987) (lf 67624059232299) (lf 68727060930637) (lf 16241279011)) (node (lf 47832447000599) (lf 1679555) (lf 138555110105300) (lf 15705071722)) (node (lf 30239724216359) (lf 131955422757064) (lf 8658034753) (lf 30239724216359)) (node (lf 132504104607919) (lf 12839492372788570325020) (lf 131951059927056) (lf 132504104607919))) (node (node (lf 25840603750411) (lf 103366643761306) (lf 7449960551) (lf 136351119769646)) (node (lf 101715094446217) (lf 5973286983) (lf 4722911483303528431672) (lf 16643981390)) (node (lf 58827831894059) (lf 16443416787) (lf 3162407) (lf 58827831894059)) (node (lf 133053390700723) (lf 106993846205060452603936802) (lf 128653061865496) (lf 133053390700723)))) (node (node (node (lf 1597579) (lf 101167352037526) (lf 127558852821190) (lf 133051376877596)) (node (lf 7674638247921714299016) (lf 139101174472861) (lf 132506722107568) (lf 12482953274)) (node (lf 837755303000948874) (lf 14027432139) (lf 68727329366109) (lf 16643981413)) (node (lf 1548429) (lf 53332287348761) (lf 3318163) (lf 1548429))) (node (node (lf 13356032135) (lf 66524816023577) (lf 4501501009324950700074) (lf 16643981342)) (node (lf 12013756563) (lf 106115221553312) (lf 2007157) (lf 133053792796736)) (node (lf 106113677893777) (lf 1712209) (lf 1056887) (lf 138555109113976)) (node (lf 1450033) (lf 14832787659) (lf 95667175669776) (lf 1450033))) (node (node (lf 7453250302387237781643) (lf 67623924883483) (lf 16175177963) (lf 102266258800686)) (node (lf 47830836371463) (lf 1745101) (lf 8121147447) (lf 16241942642)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3162371) (lf 88859811120682653817520134)) (node (lf 16174686353) (lf 14832738461) (lf 85772107743256) (lf 16174686353))) (node (node (lf 43433863667727) (lf 35738222026781) (lf 7449927727) (lf 12214362166)) (node (lf 7969822186296669536392) (lf 14564335817) (lf 136905641107641) (lf 15435874390)) (node (lf 15772016811) (lf 14564368533) (lf 3277117) (lf 15772016811)) (node (lf 7852171315) (lf 133056343859394) (lf 138548666662936) (lf 7852171315)))) (node (node (node (lf 2617368583) (lf 31339772813337) (lf 1908841) (lf 12214255646)) (node (lf 1204243) (lf 35738222010417) (lf 67627817787443) (lf 128655343566906)) (node (lf 121508719763613) (lf 15906513101) (lf 4722929499901061201980) (lf 133056342933606)) (node (lf 1433647) (lf 66526963769417) (lf 3285391) (lf 1433647))) (node (node (lf 109960827576454) (lf 136901614297241) (lf 130307900137643) (lf 12482723875)) (node (lf 117108525703317) (lf 680003) (lf 112434676543674628493180980) (lf 1597518)) (node (lf 105563922071696) (lf 62128917192783) (lf 974959) (lf 105563922071696)) (node (lf 62126769446959) (lf 1663131) (lf 9664225296) (lf 62126769446959))) (node (node (lf 10537279629) (lf 549471593488007194) (lf 139104396091597) (lf 11677581358)) (node (lf 83573018345606) (lf 56630151028807) (lf 7986798679) (lf 16913031292)) (node (lf 127005875298439) (lf 16309182611) (lf 3326211) (lf 127005875298439)) (node (lf 32439284424723) (lf 1135028616360984732) (lf 102264782405656) (lf 32439284424723))) (node (node (lf 79174434898054) (lf 35738221977629) (lf 62129856716849) (lf 12214599734)) (node (lf 17044376608779) (lf 15638012041) (lf 136904768684216) (lf 16643981398)) (node (lf 102816082649227) (lf 48934106488855) (lf 3227973) (lf 102816082649227)) (node (lf 65424767508503) (lf 893029) (lf 100066027552796) (lf 65424767508503)))) (node (node (node (lf 9597689991) (lf 66524816023607) (lf 132506789404873) (lf 1597470)) (node (lf 5570256915) (lf 70373106712624) (lf 134706483716275) (lf 138550948364346)) (node (lf 8117414157133615939724) (lf 61028331806791) (lf 139104664395965) (lf 133056611369066)) (node (lf 495422350444281870) (lf 136903761928345) (lf 3187075) (lf 495422350444281870))) (node (node (lf 5033287691) (lf 136351858475160) (lf 129758144315562) (lf 704547)) (node (lf 17044108140563) (lf 1728707) (lf 139104933028053) (lf 1597536)) (node (lf 417827) (lf 53331750363153) (lf 8658067553) (lf 417827)) (node (lf 12953460911) (lf 53332555767837) (lf 9664462864) (lf 12953460911))) (node (node (lf 43431850270727) (lf 102816351084699) (lf 7584211051) (lf 126455514972206)) (node (lf 119307280507029) (lf 109964519030918) (lf 66528440393785) (lf 15435874382)) (node (lf 3825541159) (lf 7852433491) (lf 3195173) (lf 3825541159)) (node (lf 133603213631667) (lf 70375254491216) (lf 10201186328) (lf 133603213631667))) (node (node (lf 88520417992841) (lf 12953559227) (lf 4722875450107926020144) (lf 131953610063926)) (node (lf 10404224881745549475850) (lf 15772262603) (lf 8255332459) (lf 15704342624)) (node (lf 1053944579064422538) (lf 531473140380483606) (lf 3162443) (lf 1053944579064422538)) (node (lf 531455546046595094) (lf 61029808136231) (lf 13087506460) (lf 531455546046595094))))) (node (node (node (node (lf 1204359) (lf 100617327796375) (lf 128108608643239) (lf 126454307012636)) (node (lf 114910844690577) (lf 139100906021021) (lf 132506990739664) (lf 12482797626)) (node (lf 12550643867) (lf 7315497035) (lf 68727732084797) (lf 15704342629)) (node (lf 1548465) (lf 48934106603545) (lf 3342675) (lf 1548465))) (node (node (lf 13355835527) (lf 66524816023605) (lf 136355080093896) (lf 15704342558)) (node (lf 10403111059) (lf 106115490054320) (lf 134156727763122) (lf 126456722931776)) (node (lf 2080555022) (lf 495439944778072078) (lf 139104060407996) (lf 138554572243056)) (node (lf 96768768688270) (lf 1810643) (lf 85771570872336) (lf 96768768688270))) (node (node (lf 11476885643) (lf 67624059232283) (lf 13429788193594314358860) (lf 16643981347)) (node (lf 30238650327059) (lf 1745091) (lf 8121147507) (lf 16107044931)) (node (lf 30239724199943) (lf 114912656949392) (lf 8657969249) (lf 30239724199943)) (node (lf 132503030849681) (lf 16980353237) (lf 133050571571216) (lf 132503030849681))) (node (node (lf 43432789794827) (lf 102816283967642) (lf 7449960527) (lf 138550143057966)) (node (lf 119307280490633) (lf 14027399367) (lf 4722911483302723125304) (lf 16912449614)) (node (lf 10994736874783047434250) (lf 14295916693) (lf 3309867) (lf 10994736874783047434250)) (node (lf 133053122240658) (lf 106994141370980030466244642) (lf 131951596797976) (lf 133053122240658)))) (node (node (node (lf 1597587) (lf 100617260679318) (lf 127558852821158) (lf 136349911810076)) (node (lf 7674638256168252850316) (lf 16980091037) (lf 1085497268139327664) (lf 12483035194)) (node (lf 51131384569883) (lf 14832738507) (lf 68727329235005) (lf 16912449637)) (node (lf 1941693) (lf 48934106505241) (lf 3342691) (lf 1941693))) (node (node (lf 84122371432583) (lf 94300641405253634983526424) (lf 4501501008774590709802) (lf 16912449566)) (node (lf 14161436819) (lf 1597507) (lf 68727597867123) (lf 136352327729216)) (node (lf 106113677861009) (lf 53331750412365) (lf 1056879) (lf 106113677861009)) (node (lf 35737416622121) (lf 14832787611) (lf 100065222246416) (lf 35737416622121))) (node (node (lf 9731940491) (lf 549472143847866410) (lf 139104127639757) (lf 105564793733166)) (node (lf 47832447049751) (lf 116561924391106) (lf 7986896999) (lf 16643981379)) (node (lf 100617059360903) (lf 63227757764691) (lf 3187075) (lf 100617059360903)) (node (lf 132504104607889) (lf 16980353181) (lf 10200793112) (lf 132504104607889))) (node (node (lf 96216999387275) (lf 68723839311931) (lf 7449731119) (lf 13087719478)) (node (lf 7969822190145161576584) (lf 15638077641) (lf 136905574121688) (lf 15704342614)) (node (lf 12550758539) (lf 16443482325) (lf 3350935) (lf 12550758539)) (node (lf 7852236853) (lf 133056612294850) (lf 10469228572) (lf 7852236853)))) (node (node (node (lf 4764852231) (lf 66524279136309) (lf 66528037642343) (lf 12482723870)) (node (lf 1812127763) (lf 576496490458316848) (lf 64329148555315) (lf 131953878499386)) (node (lf 6936696433977169445004) (lf 14027432077) (lf 4722929499900524331068) (lf 136354877866086)) (node (lf 26941189316623) (lf 66526963769369) (lf 3309941) (lf 26941189316623))) (node (node (lf 109961364447366) (lf 136902151184537) (lf 129207851638955) (lf 12885426211)) (node (lf 116558434312338) (lf 811075) (lf 139104933028083) (lf 704579)) (node (lf 105563922038928) (lf 53331750412305) (lf 70376932425838) (lf 105563922038928)) (node (lf 62125695688721) (lf 120960373571738) (lf 13087408144) (lf 62125695688721))) (node (node (lf 13758603405) (lf 103916399648939) (lf 16980517101) (lf 11677646894)) (node (lf 100065692762246) (lf 56630687948871) (lf 7986798647) (lf 704590)) (node (lf 100067236438150) (lf 1089987672217763986) (lf 3350935) (lf 100067236438150)) (node (lf 63225878470707) (lf 53332555800657) (lf 105563317338136) (lf 63225878470707))) (node (node (lf 95667176464522) (lf 68723839311925) (lf 70926084186161) (lf 12214640694)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 8389615731) (lf 16912449622)) (node (lf 129205167055019) (lf 65426915254295) (lf 3260741) (lf 129205167055019)) (node (lf 65424633258023) (lf 958565) (lf 102265050841116) (lf 65424633258023)))) (node (node (node (lf 10134560903) (lf 31339772715033) (lf 136904835915977) (lf 639006)) (node (lf 10134659219) (lf 106115557171377) (lf 134706483585203) (lf 13087801408)) (node (lf 8117414155484147122316) (lf 44535523106831) (lf 139104127525053) (lf 136355146301546)) (node (lf 495422350444249102) (lf 136354006204616) (lf 3219847) (lf 495422350444249102))) (node (node (lf 2885902347) (lf 136352328261784) (lf 129207784521898) (lf 786467)) (node (lf 17044108140551) (lf 1859779) (lf 138555110105330) (lf 15435874371)) (node (lf 811043) (lf 62128917192721) (lf 8658067521) (lf 811043)) (node (lf 11879702673) (lf 68725987057741) (lf 9664503824) (lf 11879702673))) (node (node (lf 25840603766799) (lf 846779546229620890) (lf 7584211047) (lf 128654538260526)) (node (lf 119307817394327) (lf 126457193447558) (lf 66528440164409) (lf 15704342606)) (node (lf 3825606697) (lf 7852499029) (lf 3260709) (lf 3825606697)) (node (lf 133602945163411) (lf 70375254458448) (lf 10201251864) (lf 133602945163411))) (node (node (lf 114908697059465) (lf 106115557187741) (lf 4722875450107657584688) (lf 133053121708086)) (node (lf 102814874558611) (lf 15772246155) (lf 8255332411) (lf 16107044960)) (node (lf 1450155) (lf 531473140380385302) (lf 3244363) (lf 1450155)) (node (lf 531454995955236886) (lf 4353927054535982596166) (lf 10469621788) (lf 531454995955236886))))) (node (node (node (node (lf 1597575) (lf 101167352135846) (lf 128108608413863) (lf 128653330300956)) (node (lf 6493974569610265067656) (lf 12953559197) (lf 132506990739632) (lf 13087752250)) (node (lf 12550627475) (lf 6241787981) (lf 68727732019293) (lf 16107044965)) (node (lf 1450125) (lf 53332287348809) (lf 3211609) (lf 1450125))) (node (node (lf 11208417415) (lf 35737953443865) (lf 136355549880520) (lf 16107044894)) (node (lf 12013723795) (lf 106115490054304) (lf 1099011914909499570) (lf 128655746220096)) (node (lf 88521223381137) (lf 495439944778039310) (lf 1139544861982818492) (lf 136355683172466)) (node (lf 96768768655502) (lf 1810635) (lf 9663922192) (lf 96768768655502))) (node (node (lf 13624369291) (lf 67623924949035) (lf 139104396091627) (lf 16912449571)) (node (lf 47830836371475) (lf 1679561) (lf 8121147495) (lf 16107724912)) (node (lf 56628540203047) (lf 131955422757008) (lf 8657969217) (lf 56628540203047)) (node (lf 12953460881) (lf 14832803997) (lf 136349106503696) (lf 12953460881))) (node (node (lf 25840603750407) (lf 1548349) (lf 7449960495) (lf 102266795671606)) (node (lf 6789122479188201341064) (lf 14564270279) (lf 136905641238745) (lf 786518)) (node (lf 12550791339) (lf 14832836821) (lf 3162419) (lf 12550791339)) (node (lf 133053390676114) (lf 133606435250403) (lf 133051108442136) (lf 133053390676114)))) (node (node (node (lf 106662426919046) (lf 1515577) (lf 127558852591782) (lf 138548935098396)) (node (lf 7674638256168252850312) (lf 1135012671898730652) (lf 1990771) (lf 12483076154)) (node (lf 121506840682651) (lf 15906480331) (lf 68726792364093) (lf 128658296356966)) (node (lf 1941645) (lf 66526426882073) (lf 3211625) (lf 1941645))) (node (node (lf 110511187435657) (lf 106115288719513) (lf 130307900334283) (lf 11677319203)) (node (lf 7748434236364146507923) (lf 581699) (lf 68727597867093) (lf 138551351017536)) (node (lf 88521156264080) (lf 62127843434573) (lf 1007735) (lf 88521156264080)) (node (lf 62125695688745) (lf 1728715) (lf 102264245534736) (lf 62125695688745))) (node (node (lf 10537246859) (lf 549472143847866394) (lf 16980484331) (lf 11677491246)) (node (lf 100615582834835) (lf 1630279) (lf 7986896983) (lf 16644595832)) (node (lf 127005875364007) (lf 12470512450370236071954) (lf 3227907) (lf 127005875364007)) (node (lf 1466419) (lf 139103053717661) (lf 95667712540696) (lf 1466419))) (node (node (lf 96216999387271) (lf 68723570860085) (lf 1974385) (lf 12214452278)) (node (lf 7969822190145161560200) (lf 14027399305) (lf 136905574121656) (lf 16107044950)) (node (lf 15772115115) (lf 16443416725) (lf 3178821) (lf 15772115115)) (node (lf 1499191) (lf 827491) (lf 10469269532) (lf 1499191)))) (node (node (node (lf 2617434119) (lf 35737953558569) (lf 108807456308923179341512744) (lf 12885426206)) (node (lf 5570224147) (lf 70373106745400) (lf 4501537042520553046066) (lf 133053390143546)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 139104664527069) (lf 138553901154406)) (node (lf 61026184060943) (lf 103972048106303450790821912) (lf 3342709) (lf 61026184060943))) (node (node (lf 1138699) (lf 105565532897432) (lf 129758144512202) (lf 1597475)) (node (lf 116558702747794) (lf 1630403) (lf 136905641320661) (lf 1597526)) (node (lf 319523) (lf 62127843434513) (lf 8658067577) (lf 319523)) (node (lf 62126769446953) (lf 1810525) (lf 9664315408) (lf 62126769446953))) (node (node (lf 918820095555379338) (lf 103916399648923) (lf 16175177933) (lf 11677728814)) (node (lf 1253401) (lf 56630151012359) (lf 7986667575) (lf 786510)) (node (lf 126455515504774) (lf 1744981) (lf 3244315) (lf 126455515504774)) (node (lf 92487031319405306755432466) (lf 576514084792107088) (lf 10201096216) (lf 92487031319405306755432466))) (node (node (lf 95667176464518) (lf 68723839311901) (lf 4722875450107926216784) (lf 126456051843126)) (node (lf 32437673615379) (lf 1663051) (lf 8389615723) (lf 827488)) (node (lf 129204361715851) (lf 65426780905495) (lf 3293509) (lf 129204361715851)) (node (lf 531455546046693414) (lf 1892455) (lf 105563585773596) (lf 531455546046693414)))) (node (node (node (lf 11208302727) (lf 66524279136297) (lf 136905372803273) (lf 704542)) (node (lf 10403094675) (lf 106115557171361) (lf 133605898215603) (lf 12885540928)) (node (lf 8117414157133615890572) (lf 61028331806735) (lf 139104597410012) (lf 138554169589866)) (node (lf 495421800352890894) (lf 119311240331416) (lf 3309947) (lf 495421800352890894))) (node (node (lf 10403045515) (lf 1531963) (lf 1941613) (lf 15704342563)) (node (lf 30238650343447) (lf 11953940565911115726914) (lf 136355885498580) (lf 15436636262)) (node (lf 1315106070263562274) (lf 132505178579089) (lf 8658034801) (lf 1315106070263562274)) (node (lf 16174686383) (lf 53332555702301) (lf 126453501706256) (lf 16174686383))) (node (node (lf 43432789811215) (lf 103366643826858) (lf 7584211023) (lf 131953073193006)) (node (lf 101715631349909) (lf 1646665) (lf 4722911483303528562776) (lf 16107044942)) (node (lf 7046897705) (lf 14564368595) (lf 3309861) (lf 7046897705)) (node (lf 133603213598867) (lf 1859683) (lf 10201333784) (lf 133603213598867))) (node (node (lf 97317584773263) (lf 139101174472891) (lf 132507057856721) (lf 136351656640566)) (node (lf 10537361555) (lf 1053954476615417994) (lf 8255266875) (lf 16241279072)) (node (lf 1548459) (lf 531472590289027094) (lf 3342667) (lf 1548459)) (node (lf 101717107957927) (lf 4353927054535982596134) (lf 10469687324) (lf 101717107957927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cb62dd81b50cad 0x1cbe0da81b90c99 0x1cbc2d581b30b61 0xccc22f83228e5f) (w 0x117422f86da8e63 0x1cd617582cc8e67 0x196a39bc4c707f9 0x197a39cc71108c2)) (q (w 0x1ce639c845d08d6 0x100a39dc1b10535 0xf9c205473d828e 0x105426384de8e7f) (w 0x189c19e85a68e83 0x1d1610d81f68e87 0x1d1e15c82bd086d 0x1cd23a4c20f0411))) (q (q (w 0xc64166474b8616 0x1d3e0ba81a88e9b 0x98a3a8c1470331 0x534105475382c2) (w 0xcac1ee475581a2 0x1d6607882628eaf 0x18223adc1b30535 0xe24271475d84d6)) (q (w 0x18440ba86148ebf 0x1d8e10784e28ec3 0x137a3b2c0cf0411 0x132437547678826) (w 0x118c3884769898e 0x134c379476b88b6 0x19523b6c7690e2a 0x19fa3b7c6630992)))) (q (q (q (w 0x19c23b8c4c909ae 0x1dce3b886f30996 0xf723bac1630335 0x77c00747778712) (w 0x159e2cd85668ef3 0x10ea3bdc4150801 0x112c3bec1a50086 0x4923bfc16b037e)) (q (w 0x60c2904781817e 0x9b414b478382fe 0x12123c3c53b0f0b 0x53c2064789888e) (w 0x1a943c6c4190f17 0x1ab4354864d0cd2 0x1e4625a84a48f1f 0x1e4e357827d0d35))) (q (q (w 0x1e4c14582850d05 0x1e5620f84ec8f27 0x3a3cbc6b7001d 0x1a323ccc0ff0206) (w 0x1c0a3cdc6830a92 0x1b4c007479d8a7a 0x1e8634e800e8f3f 0x3a3d1c6bb001d)) (q (w 0x61415547a58d0e 0xaa23d4c2a70f4f 0xa2429287ab8312 0x1ebe0a781a28f5b) (w 0x1ec6005800d0215 0x1ece37a84c90e55 0x1ed635084d70cd1 0x1ede30984d70c3d))))) (q (q (q (q (w 0x6923dcc66d001d 0x6ec15447bb82d2 0x1bca3dfc2890f7b 0x1f0635086710436) (w 0x8323e1c4d70d01 0xf2416647c5829e 0x19c41c4867e8f8f 0x86c38047c98ce6)) (q (w 0x156a3e5c6730d46 0x15a609f85690b3a 0x1f3637384c90e01 0x144a3e7c1bb0cc9) (w 0x15bc15f47d189ea 0x1f5614482a88fa7 0x1f5e34584c90d31 0x1f6630f84c90c55))) (q (q (w 0x1f6e30984cb0c55 0x1f76313845f0c39 0x155609f85550ac1 0x13c22b0c03f0351) (w 0x42413147df896a 0xa940be825e8fc3 0x9fc13047e384f6 0x984022825e8fcb)) (q (w 0x195c0b987a28fcf 0x1fae0ba843a8fd3 0x1fb635684c50d55 0x1fbe33984cb0e01) (w 0x1fc635084cf0d55 0x128a3f9c1c30549 0x11f42f247f5896a 0x1fe61f384388fef)))) (q (q (q (w 0x1fee38b84190e49 0x1baa3fec4b509d9 0x1c023ffc6ef0832 0x18aa400c53b0a6e) (w 0x1c02401c6210a82 0x1ab2402c53f0a8a 0x1c02403c6a30a82 0x201e40385490a86)) (q (w 0x202633985410cfd 0x202e38187bf0cad 0x203632d84190cbd 0x203e14481c90551) (w 0x1b1a408c1250c4d 0x1892409c6bf08ba 0x103a40ac62708b6 0x53c0d44817829e))) (q (q (w 0x188c234861c9033 0x187423286249037 0x18a40ed8614903b 0x207e31684f509f2) (w 0x2086136826b0c1d 0x1a5a411c4f50a69 0x1992412c60b04d6 0x1a7a413c5f104ee)) (q (w 0x1042414c64d08da 0x1f72415c2b7057a 0x8b2416c81b0832 0x1584131422d8ad2) (w 0x1944007456182e6 0x20be1be86a08ad3 0x20c636a84690dd5 0x45a419c6b3001d)))))) (q (q (q (q (q (w 0xbb421248358796 0x1c6241bc489090e 0x1bc241cc46308ba 0x181241dc4d3099a) (w 0x20f6348862301ea 0x201437e85410e45 0x33c0ec8208900b 0xbac178848a907f)) (q (w 0x1c64233865e9083 0x118422d865c9087 0xe2433148439086 0x119c37d48458caa) (w 0x63421d48478cae 0x12b4271484982fe 0x213613b82969097 0x93a427c38f09c5))) (q (q (w 0x1104215485183aa 0xf0413b87d090a7 0x215e1ca84e290ab 0x66a42cc1d5092d) (w 0x1224390485b8356 0x9c428a485d8656 0x2186130868a90bf 0x992431c163033d)) (q (w 0x152a432c26102fe 0x42ac88678b36 0x104c2704869827e 0x21b6256862a90d7) (w 0x18b2201c1410805 0x6c40cd486d90da 0x15342a5800090df 0x153611088568a97)))) (q (q (q (w 0x144228ac4410a29 0x75412648578956 0x21ce11081fa90e3 0xa6243ac7c1052d) (w 0x73c0fc48778356 0x21ee133829690f3 0xa6a43ec14103f5 0x86c2f4487f8356)) (q (w 0x58c33148818432 0x99c3a948838d32 0x221611084e28ea7 0x11e02280470879) (w 0x121c24482ed0689 0x104021843c910f 0x222e10d829a9113 0xa5a446c4470871))) (q (q (w 0x7540fb488f84d6 0x224e13385229123 0x185a44ac4470a3d 0x86c36748978436) (w 0xf143e348998d3a 0x226e0a3819c8f8f 0x7e244ec0bf03f1 0x1742dd489f83aa)) (q (w 0x6140d248a18c42 0xd8c1aa48a382fe 0x229e20d8484914b 0x1492454c2670531) (w 0x166c2c048ab86da 0x166c2bd45818ade 0x22b625686e48af7 0x982457c41309c9))))) (q (q (q (q (w 0x9fc29148b190f6 0x197c0d885c29167 0x22de0c981b3116b 0x66245ac72f1169) (w 0x88435648b982c6 0x22f6220847a9177 0x121245fc2710bed 0x130427648c1884a)) (q (w 0x231620a84789187 0x11da463c42309d9 0x176400748c98882 0x4433856e9197) (w 0x74c434456f857e 0x146c26141d183a2 0x219e0ed820c83a7 0x16e4466c1b50339))) (q (q (w 0x23460ed8264919f 0x144a469c27b04c5 0x99c29248d58956 0x23661b4851e91af) (w 0x1aba46dc4b50a3d 0xb6a46ec53b0a92 0xcf41ee48df85ce 0x238e1b684a091c3)) (q (w 0xa5a472c26b0531 0xe2c1ec48e78a52 0x1742d648e98a52 0x63428f48eb8c92) (w 0x482477c52311db 0x132c2a648f181e2 0x23ce06081208a9b 0x93a47ac1db0951)))) (q (q (q (w 0x131429a48f784da 0x23ee29d853491f3 0x23f617682e5081d 0x213247fc0f511e5) (w 0x150c14b49018a7a 0x24162a385349207 0x241e22f83330649 0xa9a484c4190915)) (q (w 0x104c245490b8252 0x243e22b82cc921b 0x48a488c841090e 0x3d4090491380be) (w 0x10541ca84e4922b 0x24662368534922f 0x10da48dc4c70a69 0x76c251491d889a))) (q (q (w 0x12dc2258426923f 0x248e19984769243 0xf9c492c2fd0879 0x24a6061837c924f) (w 0x492495c8790949 0x111c332492d80be 0x24c622588c6925f 0x14dc497c92f0cbd)) (q (w 0x3341be49338a7e 0x151429d892e926b 0x24de47985ce925f 0x234249cc0cd0241) (w 0x5c4493493b82f2 0x24f619883dc924f 0xed249fc41307f9 0x12dc4a0c93106ce))))))) (q (q (q (q (q (q (w 0xcd41ee4943924e 0x251e1db83d8928b 0x195c4228949876a 0x18424a1c9431297) (w 0x24c41cc85cf11e6 0x253649380f1096e 0x15b42c2834f06f1 0x32c06380010aa6)) (q (w 0x484269862f0c9e 0xb5407880370c22 0x195c42286550ca6 0x249c32d8357091e) (w 0xde32a8943129a 0xdc317c92f0cad 0xb541be403785fa 0xf9c0558940924f))) (q (q (w 0x3c25b84a1094a 0xf62497c651006e 0x1e642f889418782 0x199432b8651108a) (w 0x252c05584a50972 0x24bc3288037001e 0x11a429a492f8c5e 0x132c4a5c65b1287)) (q (w 0x13e400781dd0c92 0x12dc33189330ca6 0x199425487790c96 0x194421784a10972) (w 0x102a01bc037125e 0x128401b82db1242 0xde328892f085e 0x1844497c0f111e5)))) (q (q (q (w 0xd9c2e78655076a 0x24c625b89310732 0x97a13ec27d1215 0x76c21889339092) (w 0x15e415f443191ea 0x253627c85348af3 0x253e26384b90cca 0x49c424818f023d)) (q (w 0x244c2e785ab0166 0x3c408583a911e6 0x184400280031292 0x194c32a86490862) (w 0x2526145890a8863 0x211421889350c21 0x195416a8663098e 0xdc49886570ca6))) (q (q (w 0x253c32544318cb6 0x128425b866311ea 0x253e49a86489263 0xb5442284691262) (w 0x195432b86530c22 0x128425b8663098e 0x10c632d8431085e 0x102c498c02b0819)) (q (w 0x24861f384a11242 0xdc490862f0861 0x1ce420a8736806f 0x192a218c65b0cbe) (w 0x164092462f8f0a 0x254619583da9243 0x254e23484151245 0x10c24aac41507f9))))) (q (q (q (q (w 0xcac1eb443187be 0x256611984f092af 0x195a4adc38f1109 0x14ec32b495d8a8a) (w 0x2586199847a92bf 0x14d24b1c38107ad 0x9c0ab496589a6 0xdf24b3c2070412)) (q (w 0x25ae2e789698182 0xdc4b6c4510599 0x151449140378ca2 0x25be16a83789247) (w 0x25c632d84d30ca9 0x11444b9c3510599 0xf5a01bc0370ca2 0xa410649758666))) (q (q (w 0x18bc32649778822 0x18be107823103b6 0xb6a2b9c573057d 0x25e6205840d0056) (w 0x13b24bdc4270815 0x2fc090497d8832 0x26063e388da92ff 0x13ca4c1c2310fc5)) (q (w 0x8cc1cf49858846 0x5bc325498789de 0xbec21d853509f2 0x134c39c8651059a) (w 0xdc32f895d0caa 0x25d432949898cb6 0x231c1db83810cae 0x262433284b511b6)))) (q (q (q (w 0x262632f803712ba 0xf5a2bbc577057d 0x12824c5c3330a7e 0xb5439b498d8986) (w 0x131c29f84de8e6f 0xf7c39b498f882a 0x195417d84370ca6 0x1ce44c48663082a)) (q (w 0xb3432d80370cbe 0x17c19247378ca2 0x264649f84849313 0xcfc2d5805f064d) (w 0xb5423489910656 0x1954329861109a6 0x264617d843707be 0xafa4c9c38107b1))) (q (q (w 0x264439b45818b02 0x196c01b8651059a 0x264649f84ec8e6f 0x12224cac2d50e61) (w 0xb541fe499792a2 0xe644b5499988d2 0xb544c884d30702 0x194c30884d308d2)) (q (w 0x12dc25083df0caa 0x11da4b5c7370cb6 0xf1428f44438886 0x266e0b0824c9323) (w 0x262c4a9850b0e81 0x1d062a086568a17 0x196c16a84310941 0x131c49f84868863)))))) (q (q (q (q (q (w 0xd140e5865b0cc6 0x11a416a84311182 0x198c32d82cb0ca6 0x25ac25083df0caa) (w 0x2302218c0370e6e 0x194c285865f0eae 0x199432b88450cb6 0x198c3a084310972)) (q (w 0x10c64b580370e6e 0xc8a285c3b707b5 0xbec166473785ee 0x25e442287669183) (w 0x12dc33186510ede 0xf9c25084ab0cae 0x10dc32888c10862 0x25ae218803707ce))) (q (q (w 0x19924c5c4190909 0x150429d8663096a 0xf9c250896b0cae 0x14e429a44318862) (w 0x2676115890292d7 0x81a4cfc2190535 0x13c24d0c209004e 0xaf41f549a38462)) (q (w 0x269605080b687d7 0xb6a16ec2b705b9 0xaec1aa42db856e 0xbfe15c82fe86ab) (w 0x22d23a5c2b90e95 0xaec45248b58522 0x237e15b88de914b 0x5920e9c36d03a5)))) (q (q (q (w 0xfc420b41398272 0xfc61fa84b282cb 0xbe220bc54907b9 0xfd425842f98562) (w 0x4ee09d81d687eb 0x11120a4c1370291 0xacc1a741d787e6 0x4de09b814a869f)) (q (w 0xf920a5c13d07c5 0x15042a643e3827a 0x11162a288e087cb 0x23da258c54907b1) (w 0x15144a944b389f2 0x23862a284768a9b 0x208a47bc4d71269 0x150448b49358a7a))) (q (q (w 0x24a61c5892892a7 0x24d3c4d70a69 0x154c00045518aa2 0x62a780008aa7) (w 0x4fa2a7c559027d 0x157409f45598ab6 0x4fe2af813e8ab7 0xafa2aec571057d)) (q (w 0x167c28042bf8aea 0x14062d085008abf 0x15622b1c59b0ac5 0x16742ae45598b3a) (w 0x62cc80008abb 0x156a2b8c5990ae5 0x164c15f455b8b26 0x15ce2c58588857f))))) (q (q (q (q (w 0x15da2a8c58b0aa1 0x15b42a945758b16 0x52e15a814a8aa7 0x52a1f1c2b507c5) (w 0xfbc1f1414b87de 0x15b615e83e887c7 0x3a2bbc2bd001d 0x186c00742ad855a)) (q (w 0x162e35f800e8b13 0x3a2c9c6cb001d 0x17ec00745998d8e 0x1676367800e8b37) (w 0x3a2cfc6c3001d 0x132c3a245a18b6a 0x1d1626389528bf7 0x25ca494c4d71251))) (q (q (w 0x10da4a9c4310ca2 0x54c0f049a985f6 0x26b623185349357 0xa624d7c3170911) (w 0x3341bd49b184da 0x26d6061837a9367 0x12a21b0c36111c5 0x7e2471c4a306c6)) (q (w 0x119429a49b7819a 0x26ee3b785349373 0x122a4dec4c90a69 0xa5a4dfc4850312) (w 0x63429149c18456 0x32c06385529387 0x12dc4be49c5824a 0x272614382a8938f)))) (q (q (q (w 0x12924c4c3371311 0x54c10549cb8986 0x273e13b8298939b 0x14d24e8c87f0911) (w 0x101410349d38996 0x1d260e7874893ab 0x275e20c88770915 0x42410381530ad1)) (q (w 0x9fc29249d983b6 0x2776066812493b7 0x13fc29a49df80be 0x278e27b853493c3) (w 0xc9a4f2c2671205 0x16e234805b05ae 0xb5e1c780c106f5 0x10f24f3c0b30231))) (q (q (w 0x117c29a49e98306 0x27b6011800e93d7 0x196a425c4c51095 0xd2c1bc496f92de) (w 0x27c627d853493df 0x23e24f9c34b06f5 0x83c14d49f589ea 0x27e627e853493ef)) (q (w 0x197a4fdc4410a21 0x9ec15449fd93d6 0x492500c1c913ff 0x133c29a4a038182) (w 0x13c2503c655140b 0x12ec4774a0993ee 0x283625d851e9417 0x25e2507c0f11271)))))))) (q (q (q (q (q (q (q (w 0x112c2434a118832 0x285605c81209427 0x2d250bc1cf04c1 0x286608f811b013e) (w 0x147a50dc7670909 0x57c0b24a1d897e 0xf3c1e882cc82bf 0xf3e2aa859082cb)) (q (w 0x102a46cc36711b1 0x7341544a1f8836 0xba417284849443 0x122417684869447) (w 0x289e1f3898c944b 0xd12514c3e7086d 0x28ae24284870396 0x104c50e82c90596))) (q (q (w 0x198c28f84ab09be 0xec0088552945b 0x250a517c3270646 0x25c1a74a318ede) (w 0x1cfa04bc37906fa 0xbfa519c0370836 0x5fc3fc4a35861e 0x28e62238525146f)) (q (w 0xb2416789ef1319 0x1dbc32a80371466 0x197451c83e7108a 0x160404b4a3b88ca) (w 0x28f618d83310b03 0x160c21882df057d 0x19641bc80970696 0x15a204bc6610c9e)))) (q (q (q (w 0x1cfc1a982bf85b2 0x254c164841b131a 0x1fe4514804905f6 0xedc1f38a391476) (w 0x28b216fc4650cba 0xedc2c1c665088e 0x138a516c8450ede 0x163c0afc4df02be)) (q (w 0x112c32e4a3b8aba 0x286a51fc9bb08ca 0xf7250dc4ad0656 0x21143b78a1b108a) (w 0xb7c51686630cc2 0x196c4dd84650cba 0x1dbc4fe8a3f1462 0x26ee2568a3a85bf))) (q (q (w 0xbe24d4c4491351 0x286e19383230076 0xcb44dd834d06f1 0xf5c234831b0662) (w 0x119432e8583069b 0x197c331864f0cb2 0x27ac32a8535091e 0x1e222c1c2df0ede)) (q (w 0x19943e3841b12ae 0x11941a6865b0cba 0x193c32c865108d2 0x27ac32f86550cc6) (w 0x14d42c182df0ede 0x11a451d434d8ede 0x289a2c1c32d0662 0xc6c2c1835713de))))) (q (q (q (q (w 0x160c2578a3c8b07 0x198c3278659065a 0x197451c86650caa 0x1dbc4f5865f08ca) (w 0x11a432d834d0cc2 0x160e17d8952895f 0x1cfc519841b1452 0xb7c25783d692af)) (q (w 0x12be16789ee85bf 0x289c21884471445 0x255c16f8361095e 0x119432d865d07ce) (w 0x27ac32f865508d2 0x14d41a686610ede 0xb2421842df8ede 0x211416f434d944e))) (q (q (w 0x12240e585aa85bf 0xd86223832b066a 0x13ec32e84f51459 0xd841eb82df0cc2) (w 0x197427a8665108a 0x1dbe16f866109f6 0x26ee08482fd0769 0x2114513c33307b9)) (q (w 0xafa3b7c76f0cbe 0x28a421e803702f2 0xafc4a94a2d87ce 0x192c51682fb05fa) (w 0x19941a684f906a6 0x28a215fc9571472 0x28c61f38a2d93d2 0x28ce0a982d90821)))) (q (q (q (w 0xb7c15f8a270cbd 0x28c215fc76f108a 0x10321a6c34d0756 0x28a251cc41105d2) (w 0xf9c2508517074e 0x104c491865e9477 0x28a439f8957087e 0xd3451d83ab095e)) (q (w 0xb7c2978531057e 0xafe3b788450caa 0xc3c1a6c2830a49 0x1d8c4ec43ab85fe) (w 0x12ac1d583b5020e 0xed2257c1db094a 0x3341d5876391e2 0x199429784af0c92))) (q (q (w 0x197427f864b09ee 0x21143b782bf0c22 0xeae33182df0caa 0xed4024828304c5) (w 0x13dc33283ab0212 0xafc32e84ff0c96 0x9fc13143ab85be 0x76c1418260895f)) (q (w 0x255c4d9864892af 0xeac1a583b10c22 0x1dbc42286550a5e 0x13fc32584f70cca) (w 0xafe16f82bf0cba 0xafc1db884507b1 0xeae1078296857f 0x14944abc1851449)))))) (q (q (q (q (q (w 0xf74199865f088e 0x199432e84311367 0x276632584f909fe 0x10c416489b30985) (w 0x76c47a84a507d2 0x1dbc15f89d90ca2 0x18444a782df108a 0xb5442282df0a5e)) (q (w 0x1dbe32a82bf0cb6 0x1dba4a7c10504c1 0xb544f78845128e 0xb7c29782bf0cb6) (w 0x99215fc8450caa 0xbc43c442df83ca 0xbdc398476f85d6 0x5e40808262908b))) (q (q (w 0x2be05880ae9367 0x10f24ecc73f0cb5 0x5bc1314a3b82de 0x110a51fc27b147b) (w 0x106c4df432f865e 0x290605c81248887 0x1e22521c1db040d 0x27405b4a458836)) (q (w 0x195a04ec0ed01de 0xf041ed42bf857e 0xf2c1e382cc948f 0x292e0e682aa9493) (w 0x275a4f4c9e9086d 0xccc1ed49d792a2 0x286c2bd87d2949b 0x196c26689428af7)))) (q (q (q (w 0x197c20f87888fa7 0xa92527c32b0666 0xac0aa4a518462 0x832529c40d0816) (w 0xe042784a5583ce 0x2966078812294af 0x105a52dc41f0599 0x3c449b4a5d8702)) (q (w 0xb2c2258a2a926f 0x27f420c88c30592 0x198432a84cf057e 0x102c17389789457) (w 0x10bc3ab848494bf 0xb32530c3810cae 0xed2531c39b0732 0x24de1af8399126e))) (q (q (w 0x192411984c109dd 0x299606080cd0b9e 0x29944f9c9f30ec5 0x198432a84cf126e) (w 0x297c53084190702 0x27f415f86510832 0x198432a84cf1456 0x8d415549378c22)) (q (w 0x198449b87d29457 0xf1c4c988c2926f 0x73432689d7104e 0xcac19a848b0b56) (w 0x16ae15f8419076e 0x10644be836d1185 0xd9c1888734904f 0x16ac4b188268e6b))))) (q (q (q (q (w 0x230a2d5c2bf076e 0x252a413c2c9083e 0x133c32a45ab8b56 0x16ae33085ab1297) (w 0x16ac32f83330a15 0x130427845ab8cae 0x16ae2d5893692c7 0x149449bc185090d)) (q (w 0x1492530c4470832 0x299e2278a659092 0x252c15f8a6113f9 0x8d4279494b8cc2) (w 0x19844a587d293fb 0x293c1ed47d38b56 0x1f4c4a5c3b70f8e 0x195c15f86510b56))) (q (q (w 0x119450386608b57 0x281e20c8a5e8fa7 0x16ae2d587d30cb9 0xd323e9c2fb1239) (w 0x192c32e834d889e 0x2ac0f2491d8cca 0x29a612f8a6184c6 0x13ec48e45198a32)) (q (w 0x252c33084f509fa 0x13ec32e86570ca2 0x19842d584f50cca 0xbb446145ab857e) (w 0xcac484491d8592 0x29ae1408a3c9297 0x113c536c28d0a49 0x11a422f880c94df)))) (q (q (q (w 0x197c19988c8901b 0xe0425848c98832 0x134c514865a94e3 0xd7c16682fb0caa) (w 0x19441788431006e 0x19441f38a5e94e7 0x16ac539897114eb 0x10742c18a3092e3)) (q (w 0x1954269865b0b07 0x15a40b8843c94e7 0x7fc2548353075e 0xd4c254456989e6) (w 0x10340a9856894ef 0x134c324865b07ce 0x25c4539865509ae 0x26024b8c5ab057e))) (q (q (w 0x2382539c651006e 0x275a53cc3330882 0xbac2214a7b84da 0x26fe19589be94fb) (w 0x236c199843f11c1 0xbc420c87c70cbe 0x195a470c6510826 0x129253fc38107b2)) (q (w 0xafc2d584ef0c5e 0x273606889cc8c5f 0x2407f82ff0769 0x2a061cf80d3058e) (w 0xccc541c38107b9 0x61c08f4a858cae 0x244406d80dd030a 0x82410381531502))))))) (q (q (q (q (q (q (w 0x18bc25b84eb0936 0x106452f84d70c92 0x134c32d8a850cbe 0xedc1e085f10caa) (w 0x16ac32b897114fe 0x36e3328651057e 0x36c1af8499130d 0x197c20c8a5f14fa)) (q (w 0x134c324865b150a 0x16ac328865509ae 0x270c46d40db857e 0x36c4c3c4b50c5f) (w 0x16ac15f8a7f076e 0x270e1c583dc81b7 0x232253ec2330b9e 0x232632d82bf0826))) (q (q (w 0xafa53fc1db04c1 0xccc2798a7d94fa 0x134c26b86491192 0x197433282bf0caa) (w 0x26fc53e4a818a66 0x2324540865f09e6 0x195426b84d30c92 0x197429982bf0cca)) (q (w 0x10743e3862e9193 0x1954269865b137f 0x36c46484b509da 0xafc2d5865112e2) (w 0x13dc4dc40db8cae 0x25ba4b8c65d1193 0x254c1a582fb1452 0x19724b7c431006e)))) (q (q (q (w 0xbc4406896f13c6 0x16ac1c080db057e 0x25a4308496f8caa 0xe04218839b0b9e) (w 0xb541c080db13de 0xafc4b78a750cb6 0x19944b886550b56 0x36c29a443181b6)) (q (w 0xedc22788da92df 0x195c5398a4f07ae 0x16ac21882bf0702 0x197c22a848492e3) (w 0x23841eb832b0666 0x16ac21883810cae 0x25c432e8465057e 0x18be1db862e87af))) (q (q (w 0x16ac21884b507ae 0x27bc25043d7857e 0xf5c32d83e905aa 0x10c425a89710caa) (w 0xafc2d586510702 0xb544ec43d781b6 0xb642b44431859e 0xf9c4bc840d14a6)) (q (w 0x203432d865d0e7e 0x15a6328846908ca 0x25c2be83870ae1 0x196421484311436) (w 0x25a2b8c48f0c9e 0x123c218857107aa 0xf5c2b4896e812f 0x15ea218c2bf0b56))))) (q (q (q (q (w 0x25d41c38383065e 0xccc2c1865b05aa 0x15a4332864f0cb2 0xcbe32e86550826) (w 0xdc17d816f0875 0x11da01bc41f12a6 0x197c199832f0a0e 0x19742b48413006e)) (q (w 0x199427c864b09ee 0xcbe0298086806f 0x97a283ca4d0cad 0x10e4243849b030a) (w 0x197c276844b02de 0x192c27b865d0a0e 0x10c401b866509f2 0xafc2d5865707ae))) (q (q (w 0xee42b480968ae3 0x19742b88655077a 0x10c401b866509ee 0xafc32b80db07ae) (w 0x115429040378b56 0xb3422988da812f 0x128406dc3510f8e 0x107c1ed836107d2)) (q (w 0x1944283865f0832 0xdc25a84ed0cae 0x18bc15f85ab07ae 0xafc2d58037096a) (w 0xafe13d82a4806f 0x14d21b0c1db12cd 0x114c53143d789aa 0xb2425d88c687d3)))) (q (q (q (w 0x141e20c81568863 0x14822b4c4bb0599 0x72c2444571889e 0x26d22bec44b0af7) (w 0x8cc52945838716 0x282c16645ab89e6 0x1f1c50682cc8c5f 0x197627d89ac8cb3)) (q (w 0x203609180f31389 0x111c3b788d90739 0x1f4625687d0918f 0x97a470c1b70aa9) (w 0xcac3c4495384fe 0x25c611882a692df 0x12824dac1091275 0xd4425049b9896e))) (q (q (w 0x1dbc46c82cc93b3 0x63415448d9888e 0x9924f7c1c90912 0x10642d54a0b83be) (w 0xb2c2298a1c941b 0x28763b685349437 0x15a201bc0370ca5 0xa24292852308a6)) (q (w 0x12222b4c651083e 0xa92527c4550392 0xdb41664a738512 0x15a414483110a42) (w 0x15a632882ed08fe 0x13b253ac1c9090d 0x121253ec51f0e6a 0x2a06229851f09ce)))))) (q (q (q (q (q (w 0x148253ac45514e9 0x257401b4a858312 0x19944af803692bb 0x293c2b48a7492bf) (w 0x19342a486568ad3 0x257432f895f0ad2 0x1d043314569806e 0x130201bc0370ad2)) (q (w 0x1d06277856986d2 0xf6a4aec3df07fd 0xf9c4bd495f867a 0x9c054800e92f7) (w 0x19e4232866e8153 0x29d60b98262949f 0x14d2543c1610335 0xf042584a898ee2))) (q (q (w 0x2a36115867e9517 0x10f2547c17504c9 0x5840d24a9187ce 0x2a5622d88bc9527) (w 0x199a54bc1b90531 0x13dc28a4a9989f2 0x2a6e27b86788a2b 0x48a54ec8770349)) (q (w 0x6cc14c4a9f80d6 0x3dc07c85529543 0x89413a82969547 0x2a9e0d6854e954b) (w 0x27e2554c1ad027d 0x25143374aab899a 0x2abe0828262955b 0x2ac60e289450b59)))) (q (q (q (w 0x14b41c086731082 0x11b4324845f0cf6 0xd7c1da4ab38cde 0x244c16680f106ce) (w 0x102c2d68449085e 0x242420c81c5090a 0x184c5278ab30cda 0x11b432484690cee)) (q (w 0x3c44894ab58cde 0x71421785ad076a 0x184c24584850816 0x11b432484690cee) (w 0xd9c1af87670cde 0x2ad433f839d095a 0x2acc299852d0702 0x231a217c67d149e))) (q (q (w 0x10bc3408a4f156a 0x1d9e234866e885f 0x231e1b4835f0941 0x2ad61f389a9059a) (w 0x19b455a87670ced 0x10be2178a4f1566 0x10bc33d845f0cdd 0x1d9e02c8122885f)) (q (w 0x284a559c06f034d 0x14b41ee4ab58832 0x10bc1958673156f 0x7140d2442f8702) (w 0x2aee0ba82629573 0x231a55ec1b11361 0x6fc0d24abf87ce 0x69c0be81a89583))))) (q (q (q (q (w 0x1d5e3ab898a9587 0x122a562c1c5034d 0x19ec29683811562 0x19bc236864908be) (w 0xcac1c08ab6958f 0x9446f4ab7958e 0x2adc5588407034e 0x19dc217852d0702)) (q (w 0x192422f867b08d2 0x10be339866f08da 0xe861d082c90745 0x9821d1c1c71391) (w 0x3f408c48df83be 0x152429a4ab1850a 0x46c04f811e956f 0x297c17882cc813f))) (q (q (w 0x29da563c3e7157e 0x2b2633687b90ef2 0x2b2e13180ab04bd 0x1bfa566c1850911) (w 0x13e427a868d03b6 0x2b460b1842a959f 0x1042569c1410339 0x6fc41b487d90fa)) (q (w 0x2b5e209847c95ab 0x3a56cc30b0689 0x7842544adb814e 0x2b7e0dc89b095bb) (w 0x2182570c14f0415 0x7f2430c26704da 0x60c2434ae38282 0x2b9e0aa841095cb)))) (q (q (q (w 0x2ba634681630df5 0x17f2575c2f1081d 0xcf42dc4aed879a 0x2bc63e0829a95df) (w 0x662579c3cd0bfd 0x6d42d74af5836a 0x2be6209847895ef 0x6cc4cf4afb89e6)) (q (w 0xad41f7886895fb 0xfbe0e482be856b 0x932434c3e107fd 0x942084aff82c6) (w 0x6cc0cd4b018046 0x2c16273851e9607 0x662583c8e50bfd 0x9dc4814b098282))) (q (q (w 0x2c360e7824c9617 0x1032439c0c310e5 0x11642924b0f95f2 0x2c4e1f084969623) (w 0x121248fc4b5123d 0xe942914b15883e 0x7841d7843d04aa 0x12d425184a1015a)) (q (w 0x10e4187843c962f 0x2c6629c894c861f 0x2c6e030806b0b4d 0x2c6c30e805d0b6d) (w 0x2c7619b847c9637 0x49258fc2f10845 0x15145134b2180d6 0x33426b837a9647))))))))) (q (q (q (q (q (q (q (q (w 0x160e26b8582964b 0x784593c3af1475 0x2ca625184a1015a 0x1a2430e80f50bf9) (w 0x248e22f89229657 0x1a5431380f50c11 0x1b944a085fc965b 0x2cc62258438965f)) (q (w 0x1882599c9390c4d 0x189c311861d132a 0x63413149958c3e 0x1ac30b4b358872) (w 0x211421e4b378d3e 0xfc0838588908b 0x98c0d281a30046 0xfc4f64b3982ce))) (q (q (w 0x2b2c4f6c1a50346 0x2cf60b38b3b84c6 0x2cfe290836d097d 0x6fc4f64b418a4a) (w 0x534068820c9687 0x128c47184c2968b 0x2d2608389ec968f 0xb6a5a5c33507b5)) (q (w 0xf9c2084b4d9472 0x1a9416a86a0969f 0x2d4e1f3840c96a3 0xa0c2278b3f0699) (w 0x2d5619a8776967f 0x12fa5abc28314d1 0x115456a48ab9156 0x2d6e227843896b3)))) (q (q (q (w 0x228c1314b5d82d6 0x22ac25e4b5f82ce 0xcd419e86de897b 0x2d8619b83269157) (w 0x121a5b1c335148d 0x22b43704b65888e 0x2d9e0208262915b 0x10f25b4c4b50a41)) (q (w 0xf7c2154b6b82ea 0x2c040a881a68857 0x133c46d862896db 0x69a5b7c61f0fb2) (w 0x2b6c5b8c021004e 0x14925b9c20b040e 0x5fc0c18b758f8e 0x18940b7861496ef))) (q (q (w 0x2ce25bcc4f709f2 0x2cc259cc18d0312 0x7741f58b7b82d6 0x13bc58f84f096fb) (w 0xda4164898496ff 0x11f24c2cb7f0982 0xb1c1a44b8188c2 0xb2c1a24347868e)) (q (w 0x2dde5bb81a28693 0x2e0e0c181890345 0x1f6426b82330c25 0x2da43154b858c3e) (w 0x2e1e26684c70c52 0x231623581b31189 0x2aba5c4c49b07d5 0x9fc1524aaf850a))))) (q (q (q (q (w 0x2e3629483dc9717 0xa6a5c7c5410eed 0x11b40ce4b918a92 0x2e4e0a0861d1636) (w 0x18ac0c2841f0919 0x229c31184c7170e 0x12d453e4b8788aa 0x131c266862b0c52)) (q (w 0x2e4c3084b958c36 0x103c51281ab037e 0xb941a08b950c46 0x2e1e22a8b8705da) (w 0x2dba5c9c419090d 0x146e30d8b750a36 0x146c5b7c7c70a3d 0x2b3228dc4550c36))) (q (q (w 0x2e1c28d4acd88aa 0x2e1e2a483da8a37 0x185c4fe812f0551 0xf6c31085491006) (w 0x2e1c30b4b958c42 0xedc1e68b950392 0xbac19584550a4a 0x255c1a0862105da)) (q (w 0x20744f0495788aa 0x15241888a670c4a 0x146c310834515b2 0xa2430b82830c2a) (w 0x186c22a895716ea 0xf741c4861e8a37 0x18842a486590c56 0xa2430b851b067e)))) (q (q (q (w 0x186c195895716ea 0x107c3e3451b88aa 0x2e1e4f8862492af 0x267a5cac4cf0c3d) (w 0xd04166499f8a92 0x134c20c8622972f 0x1cfa5ccc61f0fb2 0xb6a5cdc2f105ce)) (q (w 0x7740b58a5305d2 0x1842174c3e7000a 0x207c29b816b1232 0x128425c81e10c5a) (w 0x1f6417d82cd06a2 0x186c174858905b2 0x124315861d07ce 0xd4c2c442e982de))) (q (q (w 0x12a447188c105b2 0xf9c30d804905d2 0xd4c17e858885d3 0x189c4228620973b) (w 0xb645ce898d088e 0x10e430e82cf0592 0x109a422c3e705d2 0xba442289791662)) (q (w 0x28a2174c3e70c36 0xba451648458306 0x2e7451642e987ce 0xc3a516c3e705b2) (w 0x28b416688c1108a 0xba425b83e70c36 0xac0ee8588908b 0x782015c40d14a6)))))) (q (q (q (q (q (w 0xb6c00280290416 0x5ac015840709d2 0x186c166830f02de 0xf9c25482e9096e) (w 0x189c3ee896a880f 0x13e41f3802b16f6 0x77430a861309ae 0xb6430f85890ef2)) (q (w 0x21142548407083a 0x18b417483e70c36 0xb6627c89a68057 0xf9c25083af13d1) (w 0x1e0c3fc402b8056 0x2492203c4b5089e 0xba4203802b02e2 0x7fc279402b87ce))) (q (q (w 0x1622174c41d1472 0x211605684079356 0x238c261841d1181 0x5c430d88450946) (w 0x140c0b781831452 0xac39f83e70822 0x140ee8ae6908b 0x29dc203c411080e)) (q (w 0xf9c0b7817102d6 0x146c24448c18056 0x22c57a85a69357 0xbb417985891602) (w 0x189c21388c108c2 0x211431684b51356 0x184420384a30952 0x5f40c0816b02de)))) (q (q (q (w 0x5040b081710306 0xac39f83e70822 0x23061f38b5b108b 0x28b60a78b3903c1) (w 0x22c2d38b1b1199 0x10440a084071112 0x184423083e70056 0x169c0da8478880f)) (q (w 0x76c5738b010116 0x28b43088461080e 0xbb417984c30946 0x104420984270592) (w 0x14e421f802b0e7e 0x63c0c4862d0c4e 0xf9c42284391182 0xb3425b89d8880f))) (q (q (w 0x1cfc30d8407083a 0xf9c422830f0056 0x101e1f388451662 0x23061f388451661) (w 0x25ee16484b712f5 0x25ec4c6841d0599 0x186c05684a1089e 0xc3c21c802b0e7e)) (q (w 0x230420383e7108a 0x107422784c2880f 0x101c25188e3059a 0x1cfc4228439061e) (w 0xae30d83e70056 0x1854203c4f90c59 0xe24279862a908b 0x8c415f48c18702))))) (q (q (q (q (w 0x1c0c2a0872a92f7 0x1e7435148019002 0xa34293479d91ba 0xe3c2e9452782ca) (w 0xbb421348dd8d32 0x2bd611884f2945b 0x2ce61c4838f0bbd 0x2ce42f4838b0e01)) (q (w 0x1b9c1ca85dc9673 0x127405681e6973b 0x2e8616a8400973f 0x1bca5d1c43f0a21) (w 0x1b5259ccb39173a 0x22a5cec5db0716 0xe2c2f14ba585e6 0xe2c37f4ba78df6))) (q (q (w 0x6ec5394ba98bce 0x2eb602081a29757 0x82c10380a703cd 0x2ec60dd82aa975f) (w 0x8bc5d9c287054d 0x1df60bb877c976b 0x18a25d6cbad034d 0x2ee63118bb78056)) (q (w 0x2eee1c084f31671 0x984131817315b5 0x2efe07a85f2977b 0x14d25e0c4c513f1) (w 0x2f1627c8bc38ee6 0x9c45e3c0f5049d 0x2f2e23385349793 0xe7a3bac4670ee9)))) (q (q (q (w 0xaf41f64bcd8596 0x2a615d80a887db 0x26c24c8c4b91321 0x14e454a49b18a7a) (w 0x1f4629b87d0952b 0x2a925e7c16b1581 0x4f415a4aa58a6e 0xad62a28a4c827b)) (q (w 0x2b4258ec45f1639 0x14fc4624ad189fe 0x212e29b884a918b 0x36a4b4c38b12d1) (w 0x151c56f40db8576 0x256e26b895a95bf 0x144a5e8c53711f1 0x15044e04bd38a7a))) (q (q (w 0x14562a285149383 0x27425eac54107b9 0x14e457d4bd78a86 0x21f6265887c97b3) (w 0x1d603a800300ed 0x29e203bc46715a1 0x14f455e4a7988ca 0x2bf62a38afc95a3)) (q (w 0x26225e8c4f517a1 0x132416b498988be 0x2f6e29e894c85af 0x1d6a32ec4cd0cb9) (w 0x152453d4bdd8a8e 0x275e2a489d694f7 0x27c25efc5450a69 0x8ec15f4be1899e))))))) (q (q (q (q (q (q (w 0x29560a68a5497c7 0x42e00180050215 0x24025e9c27717a5 0x24c416d4be5841e) (w 0xd12498c73f07ce 0x8ec1524be78626 0x6600c814897d3 0x52637283350b91)) (q (w 0x2fae2d283350bf9 0x18725f6c1830345 0x1e825f7c5a7066a 0x69a5f8c00b001a) (w 0xffa5f9c0590282 0x2f341a24bf58826 0x79c0028156979b 0x1b9416a871683cf))) (q (q (w 0x2fe60a7883697ef 0x2dfa5fdc0210415 0x5a40074b7f829e 0x82a5f8cbf103ba) (w 0x1144f64b7f96fe 0x103451c842697fb 0x30060be87f897ff 0x300e2dd83370dad)) (q (w 0x10e25a6cb4d0821 0xbf421d4c0587d6 0x1bc425686f4980f 0x22be45788169813) (w 0x148a605c1671595 0x138c2558c0d879a 0x26ae22a89aa981f 0x98a608c16b0345)))) (q (q (q (w 0x7fc12f4c13807e 0x305e00687a4982b 0xe7a4bdc1c912f5 0x2941304c199082) (w 0x307622a85249837 0x25a60fc3c10c41 0x97a25ec455097a 0x2be42774c218306)) (q (w 0x308e19b8a9495f3 0x68223cc44108f1 0x6ec15f4c15982a 0x171419b86e0984b) (w 0x1c942568720984f 0x156e2ad856a9853 0x98a2b5c2cb05fd 0x5d459d4c2b82ce))) (q (q (w 0xaf415c8a3a985b 0x30be1e082b49477 0xa9a05ec0bd0aa5 0x53c6024c3184f6) (w 0x30ce1b689ba980b 0x162261ac10904c9 0x98a61bc83f0eaa 0x4a45da4c398502)) (q (w 0x30ee0808c38976b 0x1bc0d44c3d82e6 0x31060ed825e987f 0x82207ec0fd04b9) (w 0x9e0ed8a43004e 0x149212ecb3907b1 0xecc21d4c438752 0x5bc6208b3e988b))))) (q (q (q (q (w 0x2e3c30f4c4784f6 0x1c00585889893 0x313606880ea9897 0x4ba627c3a904c5) (w 0x8c5fd4c51838e 0xbb417584f297f7 0x31560ed84c098a7 0x315e132803f1145)) (q (w 0x68a62cc14d0351 0x25042f64c5b837e 0x315e62b825e98bb 0x99262fc1851759) (w 0x7641048c61814a 0x31960c281a298c7 0x10e2633c1891681 0x6d42d34c698312))) (q (q (w 0x212e1c7884a98d7 0x2bd2636c14f040d 0x11b430e4af58e82 0x1872638c61118df) (w 0xe241ec4c7385aa 0x18a4015862498eb 0x13ca63bc4f509ee 0x125a63cc4ef0ad2)) (q (w 0x114c1a24c7b89ea 0x15a63ec4870916 0x14940c881110106 0x27a422a817b0912) (w 0x15e00582b90586 0x15c166845316e9 0x15e25a84bb07d6 0x20e23584670e1d)))) (q (q (q (w 0x44610580d1025d 0x294a0bdc3e100ed 0x7241524c7f8832 0x672641c2891903) (w 0x12d42774c8580ba 0x214627e8850990f 0x2242644c33f0599 0x1482645c4d5028e)) (q (w 0x13a404b4c8d84fe 0xa240e48c83090e 0x134444e4c8f88aa 0x324637885dd0ce2) (w 0x1a4a649c4e9090d 0x1c4a64ac4fd09f6 0x2fc2ee4c9789aa 0x13440fc4c99819a))) (q (q (w 0x150429a4c9b83aa 0x22462688890993b 0x174c30a80c10d15 0x17440608670993f) (w 0x51c38a4c999932 0x24643254ca18cfe 0x328e03583288c97 0x7ea652c46b05aa)) (q (w 0x3d44bf4ca7819a 0x2d6e0b78b5a9953 0x3102655c1610331 0x51c4394cad82de) (w 0x32c61f183fe995f 0x86414b4cb38b1a 0x93c01e8138996b 0x11b436b4139849a)))))) (q (q (q (q (q (w 0x11b4035819c996f 0x32ee23585349973 0x2c8265ec9190dad 0x330636b8cbf819a) (w 0x1b9a661c05d0249 0x17fa662c621019a 0x1bc2663c6f5181a 0x1aa2664c4d109ae)) (q (w 0x1b72397c8b70e5e 0x1da45bc46d08ce 0x7fc0d14ccb8882 0x2632667c25f199b) (w 0x334615e82bb058a 0xaa2669c1db0949 0x11a41934cd5838e 0xcdc45e4cd785aa))) (q (q (w 0x326409043378a72 0x33660a78b82917b 0xf7266dc3b70235 0x17430f4cdd9672) (w 0x338648085fe99bf 0x1552671c3b90ae9 0x9a414b427584ea 0x63459d4ce5844a)) (q (w 0xfc4470859699cf 0x1394270839103da 0x20ec41143f1852e 0xee42bc45978de2) (w 0xe4c49e4ce9877a 0xef61de8ce28727 0x14d249ec48f175d 0x53c5ff4ce388b6)))) (q (q (q (w 0x66c009813699d7 0x75409c40138332 0x4e622d89e0826f 0x85610f82150aa9) (w 0x315a676c4f719c5 0x158c0094c5782e6 0x302442c40138a9e 0x216637a84f90de2)) (q (w 0x1f82677c3330da9 0xf9c3754cf182f2 0x1bc2679c4d51992 0x1bcc3b684c507ce) (w 0x33de06880e899eb 0x10544aa801907fd 0x66112854f0ac6 0x6921ffc16b0ff1))) (q (q (w 0x10541f8456382ee 0x660db81b30032 0x11f21f8c45b1631 0x2c045a6495599de) (w 0x33ee2a98ce899f3 0x17fa67ec4131701 0x278c3764cff8782 0x136e26d82969a03)) (q (w 0x136e26d852f0a25 0x152a28ac3c10a29 0x6ac4d84d0381f2 0x341e20c84ee9a0b) (w 0x240a438c8710de1 0x9b4684c6f30f82 0x14f414b4d0b8d42 0x5ac3764d0d84da))))) (q (q (q (q (w 0x19c465a85dc9a1f 0x344e07a85fe9a23 0x1bbc68ac1831725 0xfc468bc6ef037e) (w 0x3466214856d1a16 0x345c68dc53310a5 0x15b468c877302c2 0x10a427c84a307be)) (q (w 0x1baa68cc68b1a1e 0x26b629e84f9135a 0x342c4d68ce31a2d 0x343c350853d09f2) (w 0x27ec68b49ad8d16 0x26b43b984d50dd6 0x13e43388d190956 0x343c350826d0a7a))) (q (q (w 0x19c40b088710d16 0x1a2c350826d09f2 0x112417d843a90e3 0x2f6a4fdca63135b) (w 0x215c5944d0b9062 0x342c3fc83e7087e 0x1a84136853d09f2 0x12ac5d14d0b8dda)) (q (w 0x342c6798b290872 0x9b429e84f90ce2 0x16325d1c6ed0d42 0x216400b814b1546) (w 0x1ad42fd889f049e 0x9b427c85030c76 0x1f0437881d51992 0x52e33886a10de6)))) (q (q (q (w 0xf42a88565026d 0x9341278017018a 0x1ad40ea81f7113e 0x1bc413684f90c76) (w 0x27ec27941379992 0x1b522b2c6b70832 0x1594377885988be 0x4dc10782190bba)) (q (w 0x1a8441883f70296 0x2f6c09bc6710dda 0x19c4664861f0d42 0x1b520a5c1931746) (w 0x13545ed456588ca 0x159435086710dd6 0x2e8e27c8ab693f7 0x115c4c54d0b8dce))) (q (q (w 0x343c3a587629a1f 0x12dc5318a5f0932 0x275c68384f3076e 0x1b523b1c6b70832) (w 0x215c27784131246 0x7cc3b186ef0882 0x14f427c86e71a16 0x8642ee820f04da)) (q (w 0x15944fd8d0d0f82 0x52c30f86a10ce2 0x33245ed86a08ec7 0x1d8c2b288578ce2) (w 0x52e34588710296 0x2a4a3b1c21b1a19 0x21c6091825100b2 0x27224fdc7810bb9)))))))) (q (q (q (q (q (q (q (w 0x4ac4e44a938252 0x343e02f85b91a17 0x6ec54985dd0f02 0x1a2c33880f50bfe) (w 0x244c2dc4d178296 0x1b5468b88710382 0x1a2c0a5861f09f2 0x6ec687812290e3)) (q (w 0x17fc0a586d51a2e 0x187c438868b04e2 0x21c65e385fe8297 0xa94549820f1921) (w 0x1a2c33886f103aa 0x2a4e0dd8a929923 0x1bb437783e716f5 0x1b54418846508be))) (q (q (w 0x17ee0a085fa9a1f 0x343c2b2899b026d 0x52c0e784f90326 0x187c34586a104da) (w 0x266e064854a826f 0xb94276849b0815 0x1064189834514c6 0x1bba687c9091726)) (q (w 0x13543758d0f152e 0x14f435b8bdb0ee6 0x2f6e33885b904da 0x343e136853d1a21) (w 0xb32688cd050d15 0xcfc1a08a63138e 0x1a42a54d179212 0x48409280f701f2)))) (q (q (q (w 0xa5c10881f30a9e 0x345c37789b1036e 0x1dcc26a86eb0daa 0x1ba435a8bdb1746) (w 0x14f433886b70c76 0x34440a5861f04da 0x1b9c35081370d16 0x215c350868b1a1e)) (q (w 0x2f2209bc68b026e 0x17c3c041f389f2 0x70468548578daa 0x2f6c42b85b897b7) (w 0x17fc54985dd0ce2 0x1a2c0a581cf03e6 0x1bba09bc61f026e 0x12d42788b6907d2))) (q (q (w 0xa6410787c10372 0xa3435086b7052e 0x1b9c2a481270b72 0x1594376414b8d42) (w 0x6245b48af087d3 0x1a8437385490356 0x1494512816490af 0x113c1ff4bdb88aa)) (q (w 0x116c22e86ed0dd6 0x215c35b8bdb0dde 0x4dc37a814b04ce 0xffe2a488a88297) (w 0xc5c53148578356 0x12d42788b690a46 0x342e14d820f0f82 0x1bd435b81ab10ae))))) (q (q (q (q (w 0x215e3508549026e 0x343e09b828d0de9 0x1dcc688c9e10dd9 0x148c29284b5088e) (w 0xf3409b86f50d16 0x1a842a481370dea 0x52e373814b1a1e 0x52c37781b91a15)) (q (w 0x1b9c2dc85491a1e 0x1bd435086b7024e 0xbbc245414b826e 0x215c3734d0b85e6) (w 0x46c04f89ec90af 0x149435b8183031e 0x15e204fc1370dea 0xf3404f43918722))) (q (q (w 0x1bd40a588571a1e 0x152414c409f826e 0x1bd2687c6e70297 0x21d2476c13711da) (w 0x4dc37a8d19896a 0x151c34585ff04d6 0x33bc1ed4d1d8d42 0x295c1ec4cef8a8e)) (q (w 0x23b41db8cee94af 0x23b635086e71a3a 0x148a677ca250f8d 0x1a8437385491a32) (w 0x347e1d284a49a3b 0x1a842ff826b1a3a 0x9ac37385491a32 0x56268cc6a10bfe)))) (q (q (q (w 0xc442444d1d8046 0x15b45318447112a 0x12d43fa841909e2 0x1adc10787c1190e) (w 0x9ac09b86f5052e 0x1b9c2a4868b0bfe 0x23b43774d218d42 0x346442b809f1a42)) (q (w 0x4dc37a868b013e 0x215e2a4887a813f 0x1bca476c6a10dce 0x19c425584b507ca) (w 0x23b460686e70bba 0x177410c81370dea 0x14d2476c6710d42 0x27c4764c0d848a))) (q (q (w 0x23b465485fe91db 0x19c4345809f0bba 0x343c350409f8c3e 0x29bc37648ed8356) (w 0x1bac20687ff08b6 0xfe61ef814107f2 0x3e412980390245 0x7f406280c9027a)) (q (w 0x13f4664849707f2 0x148c25586f103aa 0x19c414d87c1042e 0x9a413381ab0dea) (w 0x2adc35086e70a92 0x1bc427e8cc90dce 0x14d201cc6a10ce2 0x1bc427e80c99992)))))) (q (q (q (q (q (w 0x23b401c861e827b 0xa345ed86ee8073 0xfe637a86b710b2 0xfe2476c4630dd5) (w 0x1f0443543f9826e 0x34662a486e690d7 0x1a2c33886a1027a 0x1a2c01c83f9027b)) (q (w 0x93a01cc09f026e 0x2f1c30f4d2189fa 0x19c437881d509fa 0x2f1a691c6a104d6) (w 0xe42ff8bc784d6 0x75427e861f0d42 0x1a2c338809f0de2 0x14b443b86a08073))) (q (q (w 0x21d643a86a09a4b 0x14c469283f910e1 0xe40e7861f0d16 0x12d4146852287f3) (w 0xfe437a813d10ea 0x261c43a413d826e 0x1bd409e85ff1a46 0x1a8468c868b026e)) (q (w 0xfe60c7811c827b 0x2e7c56e80ab0142 0x78c29185250936 0x4f4133826b0bfe) (w 0x4dc37a868b0072 0x27c37840398d42 0x19c434581cf03aa 0xe041ec86e6813f)))) (q (q (q (w 0x4f61db84b509e2 0x1f0409e8d210de1 0x3d43508297041e 0x1a841e685ff1a32) (w 0x9ac579413d8c3e 0x27c01c86a1027a 0xe609b86f50d16 0x1bb204fc0b10231)) (q (w 0x12d4291413d89fe 0x21d657783da90e3 0x1dcc22781390dd9 0x1bbc37986e70a82) (w 0x4dc37a852508aa 0xedc12e41398d16 0x2bbe37986e70a82 0x34661db8455132d))) (q (q (w 0x16e468c895f0ddd 0x13f4378495f825a 0x348614486f49a33 0x4e609b80390272) (w 0x2bbc144895f0551 0xe409c81bb076e 0x1b9c2a081370dea 0x4dc69041398de6)) (q (w 0x32442ff495f8072 0x21c411a88bd01ea 0x6ec30f895f054a 0x4dc37a81390d16) (w 0x70443a4aef8072 0x323c3778545076e 0x24542ff48758dce 0xa9411a8c99079a))))) (q (q (q (q (w 0x4e4345887512be 0x1bd4577861f0072 0x113c5b44039826e 0x13f437686f1026f) (w 0x6cc4d8413989fe 0x257e23686d490eb 0x664577c1f50499 0x341668286f49923)) (q (w 0x14f6136853d0755 0x341c27983691221 0x1bac35b86ef0ffe 0x348e4af86549a43) (w 0xb32692c41d09e5 0x349e2448841062e 0xf9c600848114a5 0x34a601c8d228903))) (q (q (w 0x1bd4373853b1789 0x1a2a5e2cd290d16 0x34ae37a853b129a 0x1bd427c8aef033d) (w 0x34b603586d495df 0x1a2c01c865515de 0x340a577c6711a56 0x50c2a7825301ee)) (q (w 0x1ad40cf814503ea 0x13e432a863b0dd2 0x2bbc696826f0ce2 0x1bd401c86551a56) (w 0x14ec4a641438d16 0x7d634586e70dea 0xc3c166841d14a5 0x1bac137cb29096e)))) (q (q (q (w 0x1bb40fa84d519e6 0x1adc0a1816102c6 0xe432a86710d16 0x34a45e280c90dce) (w 0x13e433886e70a76 0x50e30f868b0dea 0x7d613880f510a1 0x266a577ca950dd9)) (q (w 0xf7c63d40c5818a 0x2f1668486a09337 0x135463dcab70dcd 0x2602681c67108d6) (w 0x1bbc2238b65083e 0x342635b81ab0366 0xe6c531844d1301 0x8643ef85dd1a57))) (q (q (w 0x1bc46848295041e 0x340c27f84fd0dda 0x19c434586b7178a 0x15240a180390caa) (w 0x14d214ac6e70d42 0x12e44ec4d039a52 0x27660a08a39059a 0x21041af84530599)) (q (w 0x6cc377897d1726 0x1bb40b18c910356 0x73c3fa84a519e6 0x2c5a648c4b50d6e) (w 0x1bb2679c67119e6 0x14d46488cf315fe 0x152469486eb0ce2 0xe432a81430dce))))))) (q (q (q (q (q (q (w 0x257c29a4c918d16 0x3244679ccc912bf 0x152401c86550ce2 0xf9c58b4c918dce) (w 0x13f437686f11a13 0x1bac5e28c9109fe 0x1a840a1868b052a 0x1dcc2a48d02852b)) (q (w 0x28e25e2c6e70d42 0x231437583e70bf6 0x111c22686ef059a 0x148c29284b9087e) (w 0x90437686f1079a 0x1bcc5e284ff09fa 0xe432a86710d6e 0x9ac2ff82670286))) (q (q (w 0x17ee350868b052a 0x33cc5e2c3cd10e1 0x17fc13386e70a92 0x12d43784c9184d6) (w 0x17ec64884fd198e 0x1a8414a826704d6 0xe432a86710d16 0x229a14ac1430a06)) (q (w 0x1dcc68145fb91fa 0x324637386f30a82 0x2894644c9911911 0x33ce2238489198f) (w 0x20da694c0630c3d 0x7440d786ef088e 0x66400881ab1a52 0x18ec37486b5033e)))) (q (q (q (w 0x2d92008c14707ee 0x104c20a86ef0392 0x51c00881fa835f 0x19c30f40118dda) (w 0x1ad40cf8d2903a2 0x1bcc10f863b0dd2 0x13fc1238011028e 0x19540a187730a62)) (q (w 0x46338868b0072 0x19c40a3877303ed 0x324400880390caa 0x1ba410a8cb28023) (w 0x6bc00881470c76 0x50c01c86550ce2 0x14c43b986f3052a 0x324427e84ff0dda))) (q (q (w 0x34b432a40118d16 0x87e48386d483a3 0x2a4444682f70dde 0x14c4373819f02c2) (w 0x1bc427f86ed07ce 0x50c32a824789fa 0x44375861f03a2 0x276401c8c910d16)) (q (w 0x4437583e70fa6 0x13fc27e86ed0de2 0x50c34586b71922 0x87e17b821e8023) (w 0x151423083d70ce1 0x1da1ebcc8f0dde 0xf7c1448b69087e 0x32ce37687f513b3))))) (q (q (q (q (w 0x1bb4586c1631619 0x195434581431a12 0x1bac6848cb30072 0x50c373829507ae) (w 0x4434580390caa 0x195423086710192 0x323c37785450072 0x1b9c14a81430022)) (q (w 0x19c03185508193 0x4e6144813880cf 0x50c34580110192 0x6bc6584011852a) (w 0x1bca064c48f0852 0x11ac26a86e7193a 0xf5e05681e0835f 0x32ce3fa8cb18942))) (q (q (w 0x6bc6478bdf0ddd 0x135414a86e70286 0xe432a867108d6 0xb3425c8522835f) (w 0x27646594bdf8f8e 0x1a2c68484b50dda 0xa540a180390caa 0x6be0d786eb1922)) (q (w 0x323c37785451a05 0x1b9c14a81431922 0x27640d78cc893b3 0x163406441af8ce2) (w 0x1ba40a381f7042a 0x1bc437686710c76 0x50451c8bde8193 0x1f4c30f81d1048e)))) (q (q (q (w 0x1adc06486eb07ce 0xa540a180390caa 0x904297853104ce 0x1bc427f86ed0022) (w 0x4634581af09fa 0x6bc00881390de5 0x460a1868b052a 0x187a01cc4470911)) (q (w 0xd9c69340c99932 0x1bd4686868a8273 0x3441f38b4c835f 0x11940a78ae10dda) (w 0x7de00886d51062 0x206210ac4db0a69 0x127c1da80490086 0x34456d8b4d0206))) (q (q (w 0x1db40a78ae118da 0xedc1e085ff1746 0x152435b81f7042a 0x83c345826d09f2) (w 0x44379822b0bba 0xef455441f78dce 0x1bbc22587f8842b 0x5840b181b30dda)) (q (w 0x73c0a0824d033a 0x49405c82090416 0x1b540358ba30eda 0x187c0fb86551a46) (w 0x1bd413684f90dce 0x440d7820f0d16 0x9062628ba283ef 0x3440e7899b1699)))))) (q (q (q (q (q (w 0x20c40a78ae118da 0x1bcc37884c50022 0x1a2c37382411a46 0x7dc60486f10de6) (w 0x6bc107822b0bba 0x1e2a0fbc6f50de6 0x11943ff86ed07ce 0x1b54418845f08d2)) (q (w 0x90600881f71a46 0x69421d8059043d 0x112c244421f82d6 0xa560b5843a848f) (w 0x12dc23f82cd05f6 0x314c35b84f109e6 0x83c123832b1506 0x15244d881ab035e))) (q (q (w 0x7dc34586e70dea 0x13c425b890e88ff 0x136c463890e89b7 0x1adc244848b083e) (w 0x2a8c0f484b289b7 0xc9c1698ce90aaa 0xcfc2dc805f00b6 0xe0427884b7059a)) (q (w 0x1ba435a83db07ba 0xcac0ae86b70c76 0xfdc2b684db18a6 0x6ac23f846f1a42) (w 0x152412086d51362 0x83c34586e70dea 0x13c202dc1f7035e 0xe5a0aec4b7118e)))) (q (q (q (w 0x87a0f4c55d0b0e 0x13cc2098477087e 0x6bc10783dd0702 0x7dc12089b10356) (w 0xccc34586f50a92 0x1b54373805b0dde 0x104c54184f285a7 0xb4c376844108ee)) (q (w 0x83c02d86ef0666 0x1bd42a486d5035e 0x1b9c30f824103ee 0x6be682868a80b7) (w 0xb4e0be81890875 0xe5e2a4826d1541 0x296a23fca8309e1 0x136e244848b08ae))) (q (q (w 0x136c2aec33f172d 0xfdc2b6815d0b0f 0x2a84377415d9a42 0x9b42a483aa8f17) (w 0x243e373868b0dea 0xcfc16684b708fd 0x314c14c81b10b72 0x1adc123832b121e)) (q (w 0x9b40fb805b0caa 0x1a2c37385490dea 0x83c0ae4247835e 0x58c43787870b72) (w 0x1adc23782470dda 0x195436a806b0482 0x1bd40fb861f00b6 0x1e2c0d7868b0dce))))) (q (q (q (q (w 0x1b9c2a4805b0caa 0x16e34586f504da 0x34841fb88311555 0x15240d78297041e) (w 0x1a2c37a826d0dce 0x11bc02d86f103ee 0x1bd41368d0e82bb 0x2eb45b942418d16)) (q (w 0x1bac23fc14f048f 0x1a2c35b88591556 0x243c12081ab0022 0x16c37886e70a92) (w 0x5760ae86ef0caa 0x2aaa0d7c1af0d41 0x6bc4878d2108d6 0x7dc34586e70a92))) (q (q (w 0x1a840ae805b0de2 0x9b437385491542 0x1a840ae868b0dea 0x57641d8bca80b7) (w 0x6fc5128bf916ed 0x6be00886b708aa 0x1bba0fbc8f90de1 0x152443f41af835e)) (q (w 0x1e1e10786e70483 0x16a3c5ca2516e9 0x223c2ff41af835e 0x121c51284e90a4e) (w 0x1adc10781bf08aa 0x196247cc5490d16 0x2854104490f9352 0x17fc5be80f51337)))) (q (q (q (w 0x2dd40a6828d0f2e 0x11fc3be8a2516e6 0x1a2c35b8447037e 0x14d24ecc8f90022) (w 0x6fc3774a5b9076 0x128442080da9547 0x296c5b9c4b50fbe 0x118c2b6868b09fe)) (q (w 0x1adc008847f0dd6 0x15244ec8aa30dda 0x6bc30f86ef11f2 0x6be02d86a10dce) (w 0x1e1c373844f043d 0x23e626286f0843f 0x32724ecc14f1821 0x1e5a5bbc6f30eda))) (q (q (w 0x126c1068b45019e 0xfb411e817f0a42 0x2eb40d18bed17fe 0x28725bec011029e) (w 0x1a2c27f8b978a92 0x1e1c5be4bcb88b6 0x1a8410f86ed1796 0x6bc237805b0dce)) (q (w 0x15244aa421f8caa 0x33944704787882a 0x13f400c83e30b1a 0x1bac3b6878716ee) (w 0x7bc345863b0dd2 0x10a437980110a92 0x1bc427e8c7a8033 0x6467583e719ea)))))))))) (q (q (q (w 0x1954373868b10b2 0x66281846f0022 0x11121f1cbcb0dcd 0x6f42dc829b09ba) (w 0x1adc23f81ab1a22 0x116c37985490d16 0x1bb41f180110dda 0x1b9c350821f0032)) (q (w 0x6632a81af00b6 0x5ac21d83a711b5 0x21fc0d1421f889e 0x10e410f83eb029e) (w 0x1524107844f02d6 0x216455b43e38022 0x1f7c58f8c8689bb 0x20ec27e84dc8b1b))) (q (q (w 0x11bc345858d0de2 0xbc40b244dd8dd6 0x1e1e3ef8c8710e2 0x137242cc16b0349) (w 0x87c5d744dd87c6 0x1b9c1f184dd029e 0x1e0c666421f8022 0x1bc21f1c4b50fea)) (q (w 0x21fc1f184dd9556 0x152422d820f0022 0x1bb4375856d0d16 0x2da41f68cf887c7) (w 0x69c0d18bed02fe 0x83c1f1814f0482 0x2418022 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(8,12483739734),(9,18278953995426495997129024461418594338),(12,1116998273187102766),(19,1094477526137757831),(21,133606435250206),(27,1425454),(28,1139543212648169648),(35,129207784136843),(43,344407132515145640045688213124936304541857),(45,138551351525462),(51,122406174417886809864421391),(58,11678122127),(59,486447590205251631),(65,128658296397871),(75,139104597450940),(78,65289816507427531120648328),(79,66497856775238581778325651),(84,116009685147786),(87,63475173277808086433841299),(94,1012654900665982928595003260938),(98,117570471175457090184601610),(100,100065759379479),(109,9335174031211086110920),(126,6936818042713054355603),(133,102265051635847),(136,55617339958289979032076423),(155,1139547611231772860),(156,8892326058356624605360),(157,11289920815357093109778),(158,128651115544635),(159,1819509228529057826),(161,138550948839510),(164,1134986279256858705),(165,53330676514864),(174,8928800659505117192239),(175,7301984406539018407394448899768392),(178,1139532215182966941),(189,4243237584543737667631),(215,864793394781487190),(232,95663283232783),(233,136355885326525),(235,1639378441600868428),(243,8929260061856313491623),(244,2434136767347830231678982132613144),(249,562982392370028573),(250,4612203964823819771933),(251,8928800659506056773718),(266,170157800778040553344717729201773397532706),(271,626472924181480910154113925185),(278,297135834677153679077911314456),(288,42041886266101434008772009392591257665),(291,7158165463547868733606),(302,1116976279062323292),(311,5050921701201273946418165000290474),(314,123617277192009961460531234),(318,869297544769020057),(330,129758144315567),(342,80273610948675),(346,62128917282895),(351,106115422945456),(361,15772238001),(363,544983389170819097),(364,4722929493302045007927),(365,13423403142),(366,15436669062),(367,8929066404872709161106),(372,75264155684704996470218931),(380,1486246156249423882),(383,128656552321162),(391,129207784546474),(407,6493974576207536177288),(411,37783101322572608253067281),(419,16107839632),(420,117112015749264),(422,139103993299131),(423,1522279351851835410),(426,133055135768722),(432,8966153550553824026798),(456,1010195645752699359689353789506),(457,576527279267110985),(459,4612194978515957276719),(464,16644776088),(465,106113610784913),(469,101713416036412),(478,122408351372412926619615298),(487,1643868843061608482),(491,116010960470195),(498,544999333096251417),(500,15704383574),(501,16242229475),(502,16242262243),(503,132504104689848),(504,563014832191529019),(506,13724918087124272185396),(508,8744747586220979339412),(511,103910358917168),(513,6161744005855072501830),(515,138546719973406),(523,53332220182593),(533,8375371309099063795754),(535,119309226336310),(536,9335174029561080512725),(545,132506654998729),(546,62128917250065),(572,38690238422653799192395824),(575,8523269561548874842287),(576,73451135930705168607617198),(599,1139516821147566234),(600,53332488683585),(601,562985691509047322),(606,1139547061408899260),(621,9187564032779745771696),(622,8928800652907778850875),(640,15053101678128404447290),(643,9187564044322335940742),(645,121504625598544),(650,4612194984015662907421),(652,76473598085222827482857642),(653,139104395862046),(659,9335151509361906958493),(670,101713214709819),(677,14351864145614343323654),(678,4464621031976145264719),(679,1747451634491129890),(680,14942159955973048975366),(681,15089733908562725388294),(682,1842027226665910306),(684,1769969632627982370),(685,1427696060947824674),(686,1085484072456175761),(687,14905527725538728034362),(688,846779546028261515),(689,1058442681200525451),(690,7449960534),(691,3186995),(692,138554908754137),(693,128657156300938),(694,15705358563),(695,2028448957264014187361744988487686),(696,139104597401788),(697,3318109),(698,14942313105852063088706),(699,124804368777350),(700,15052993570294320398402),(701,132506990542993),(702,132506923434129),(704,19608425380136932850978873927885439042),(705,436896998114123801),(707,9187564032778806100113),(708,80273610948638),(709,1035908187906162790),(710,9335174031211019157688),(713,1089951383434608754),(715,8928800661154585960534),(716,1080944184179867760),(717,702641815480746012),(718,1116972981198831736),(719,1053922586415644778),(720,657604719695413264),(725,75264192600716640590872729),(765,1085497268072161446),(791,9335174018564219273410),(805,56221470655545737980010554),(812,9335174027360312295618),(814,70376462573671),(918,783705507583754289),(919,8855301942176215605295),(920,508960089509019718),(921,15435964527),(922,121510599205058),(923,914291202865094726),(924,131956831797359),(925,576496490189807633),(926,35667370426252419142180911),(927,1094503917638443206),(928,9298280542513307263160),(929,1080943081916342302),(930,4464621029226963206169),(931,15839617219),(932,100615380738099),(933,119311240405195),(934,584374197285134641396436189324),(935,1058448728514674830),(936,4058747597217511890986),(937,102814672461867),(938,828762948495417479),(939,75264524664630708372512856),(940,103366643761179),(941,576522879072927791),(942,8855139778499468304443),(943,38690090871222505516490808),(944,1058439924568932382),(945,563016478237351991),(946,828762948696744083),(947,9596821530),(948,15436030071),(949,131956831281259),(950,16644882551),(951,1139543212648243401),(952,136351656632407),(953,16644489335),(954,481917598943272974),(955,576527279267176528),(956,8965991420966902775942),(957,36574359983911165934223398),(958,1062978716488294539),(959,132506923163787),(960,30238650343438),(961,16980541611),(962,576529476142719032),(963,76473745663655377353769117),(964,1139543212648366288),(965,9335137998562622144688),(966,9187564043226314105007),(967,559606930624056423382736355374),(968,1139547611231568050),(969,851266649557827642),(970,1121530463808848073),(971,80273610948694),(972,106663165255814),(973,105565599572026),(974,16913006721),(975,1134987379708313724),(976,864771402066083904),(977,80273610948704),(978,837749804301860922),(979,106115557163168),(980,12953518240),(981,130305081442464),(982,139102986444960),(983,1040432131049119914),(984,107214867234971),(985,138555109113975),(986,105565331054656),(987,12214788126),(988,819735405792378934),(989,96768768458891),(990,106115489980576),(991,139101174358176),(992,1116998272918667321),(993,1135007169977966679),(994,1040432131183337622),(995,139103053611202),(996,136351656386614),(997,1116998272918749241),(998,16643973216),(999,1135013220848730158),(1000,563016481593065532),(1001,139103993348301),(1002,139101174366368),(1003,136351925067834),(1004,16643973150),(1005,136351656632350),(1006,16107036702),(1007,1139547611231617208),(1008,103366643761291),(1009,106115422945458),(1010,1139516821147631770),(1011,103366643826827),(1012,6899852479376994861102),(1013,1062978718233223343),(1014,1117025761380720704),(1015,136351656632416),(1016,133053792837696),(1017,1085473625686343855),(1018,1139547611231699122),(1019,594257162760989823868848177176),(1020,1094504467595583658),(1021,9298280537558256320614),(1022,1139547611231748312),(1023,1121524407836917846),(1024,16913465473),(1025,16644055070),(1026,16644964481),(1027,16644571265),(1028,136351656714294),(1029,869282697335013422),(1030,123615875086320927760424974),(1031,139104395731104),(1032,131948911706126),(1033,131956831969391),(1034,131957099716638),(1035,1044962120432017583),(1036,1040432130981970062),(1037,15435948062),(1038,15704383518),(1039,1135007723424800798),(1040,1134992872366907451),(1041,576529479699947630),(1042,8929061886975671803965),(1043,9298280542513911234761),(1044,105564794118208),(1045,15503745190),(1046,136904834932766),(1047,7084081197443707306006),(1048,15435948118),(1049,80273610948686),(1050,7563885732483294199948),(1051,1117025214578606256),(1052,131957099716711),(1053,16241320039),(1054,1035930179346415643),(1055,842274297670213779),(1056,132505715417264),(1057,131957100232815),(1058,138550948356126),(1059,128654538301536),(1060,15772238013),(1061,4612231017210057261081),(1062,576529476142694429),(1063,38690090871222504845148185),(1064,517946946456313882),(1065,37783433377478385054007338),(1066,38690238436167346182168605),(1067,103910358917176),(1068,129204428857486),(1069,797197610338566158),(1070,8929287077952156991569),(1071,38690238463185095320100893),(1072,6567734513308464062525),(1073,4058765613814977445902),(1074,12550815898),(1075,1094477526070509718),(1076,35667554925223303713710118),(1077,5030614519799075785219332650205270),(1078,1135043453391888414),(1079,4058576456033222402062),(1080,1139547611231649980),(1081,4464643538426188316697),(1082,563012080190840879),(1083,97315369525308),(1084,806209208243904534),(1085,103912439291960),(1086,69823804902845401987997718),(1087,97315369525304),(1088,1116976274834137143),(1089,9150422825756194070571),(1090,38690090871222504912248857),(1091,1085497266260017296),(1092,129207784038539),(1093,576527277119430704),(1094,1139543212648317098),(1095,576496490391207965),(1096,517946396499173414),(1097,139104597278781),(1098,1139544862318485724),(1099,864757652734271518),(1100,1116999922856960055),(1101,4058747597217511890958),(1102,4353683833214512390169),(1103,4353949547791953354774),(1104,79171280035855),(1105,12685009038),(1106,134706416476306),(1107,1085497268072218825),(1108,103912439291952),(1109,131947905556497),(1110,1135040155125456974),(1111,4685726898013906062843038862606392),(1112,6899884008972030058552),(1113,1139544860908855483),(1114,1080959577744744497),(1115,15704383535),(1116,4058765613815044628518),(1117,9150449786876590481433),(1118,100065758928922),(1119,7084252354570109820987),(1120,8560117965864955469854),(1121,9298280542513307254996),(1122,4464621031976145002543),(1123,133605831155925),(1124,576529479699882063),(1125,684627416971264024),(1126,4169459582458442948622),(1127,43525498965730549813264398),(1128,1094477526070542490),(1129,106115422830746),(1130,9039481125597648486460),(1131,139104060407869),(1132,9335137998014409965762),(1133,1139547611231781084),(1134,9150422813659485626426),(1135,1094478076094660755),(1136,123616834470152191827386402),(1137,133605831123122),(1138,576496490391142429),(1139,67624327675960),(1140,553996086655246361),(1141,6715398548333900587023),(1142,126451287154774),(1143,16980541660),(1144,10402127894),(1145,47830836396057),(1146,1094498968359362743),(1147,396364600662482975),(1148,133049028108374),(1149,563017031550353505),(1150,127007620407462),(1151,391845605254864921),(1152,68723839270941),(1153,66524816048184),(1154,549504033309442113),(1155,508960089509019662),(1156,1121528813870252208),(1157,869298094524833945),(1158,132505111232617),(1159,626472924403067052012930138306),(1160,8892375597952794116272),(1161,43432789884945),(1162,32437673631766),(1163,316949224417041257691416559641),(1164,576527830432210991),(1165,576527830633791591),(1166,9298280542512233455817),(1167,9335174031210079281335),(1168,9596821526),(1169,508966138500882511),(1170,129207784259723),(1171,4353895520541424082966),(1172,436896997308817433),(1173,73753441059932999191552022),(1174,43432789852177),(1175,85217989877785),(1176,1094503917638443208),(1177,1058456975657287850),(1178,563014832325771329),(1179,132506990739645),(1180,47832447049754),(1181,8966176068551893532811),(1182,837770698042949747),(1183,8596714223584733315142),(1184,576529478290440221),(1185,576527830432407631),(1186,576514084523597841),(1187,121504625598552),(1188,1139516820946133145),(1189,1121528813869989969),(1190,576529479699906619),(1191,103366643826845),(1192,114907555831900),(1193,1139516821147631786),(1195,9335174030111037694146),(1196,1121530462130856089),(1197,4722911482202070376473),(1198,8375353294700285845542),(1199,576527830432268335),(1200,38689795687284131098124336),(1201,9298280542512233480376),(1202,576527829895536727),(1203,1035929081647349934),(1204,4353868498392762802201),(1205,563017031550378094),(1206,1067482318531788994),(1207,1139543212648366161),(1208,1121502422705299616),(1209,1094490721619607746),(1210,4722875442960026763343),(1211,8523413676186859257991),(1212,1044962122311205058),(1213,1121528811319943351),(1214,1121530463808970968),(1215,30238650351641),(1216,9335174031210750476482),(1217,1121502422638190770),(1218,9298280542513844240568),(1219,139104933011676),(1220,508950193568473105),(1221,1121528814205984976),(1222,9298276039463033012434),(1223,544999334170386520),(1224,139104530301141),(1225,119305602343004),(1226,131956830978078),(1227,8892393589805677289564),(1228,4353900032388126924879),(1229,828762948695744538),(1230,66524816048153),(1231,436884901674221593),(1232,101167352135815),(1233,1121530462130938039),(1234,116560246309013),(1235,576527829895405623),(1236,132506923581645),(1237,139104395591710),(1238,132506923409578),(1239,1085489020191482032),(1240,68723839295536),(1241,1058449279075721355),(1242,1094503914618151051),(1243,4353823445353052389407),(1244,1121529913046376658),(1245,1058466872805515403),(1246,576527830633791575),(1247,76473745668185918036304066),(1248,544988885588344857),(1249,576514084456497177),(1250,123615875086320927760302090),(1251,9187573055923462799573),(1252,106114684551325),(1253,9298276039462093471922),(1254,1040432681274515591),(1255,576529476142628893),(1256,8892393607397863071800),(1257,576527830633791543),(1258,8597223194669492920498),(1259,75264524642039040540418108),(1260,1058472918307438767),(1261,1139540462862344379),(1262,47832447049742),(1263,391856601981771793),(1264,576525630872313915),(1265,576529479699906667),(1266,103911969529912),(1267,66498779238544706291056793),(1268,15772434634),(1269,576527830432489551),(1270,7158129430352400441490),(1271,132505111371936),(1272,576525631207882859),(1273,66498373094883523647758358),(1274,576529479901274222),(1275,101713416036400),(1276,576525631207882811),(1277,684594426051551246),(1278,1121523865061171353),(1279,106115422879904),(1280,132504104689824),(1281,47830836387854),(1282,576527830231138391),(1283,9187564043226314383554),(1284,9187577545772281372720),(1285,1094477525197996179),(1286,75264524642109967362801817),(1287,85217990074399),(1288,9187564043226314244290),(1289,132506923630768),(1290,10133692442),(1291,103366643630131),(1292,66498742345056558871937164),(1293,9335169527061703000269),(1294,1117019160016011374),(1295,1085494518957547718),(1296,1085473625686147217),(1297,132506990485703),(1298,132506990485680),(1299,576522881220673615),(1300,1094504467595583690),(1301,1121502421899804825),(1302,136355549880529),(1303,8295777898883607280199393268129810),(1304,133606435250378),(1305,1040455772226904199),(1306,130307833028746),(1307,1094504467595583677),(1308,127008761258150),(1309,15772180667),(1310,129205234262170),(1311,129205569806490),(1312,10133692430),(1313,1094477526137757862),(1314,9335137998015349522633),(1315,576529478290374685),(1316,121509458231453),(1317,1085473625417711761),(1318,576522881220706383),(1319,128655075172406),(1320,1121502422705299632),(1321,1044962122311057582),(1322,73146875099735434166681735),(1323,9187577528180095590492),(1324,10402127886),(1325,1089941486756020327),(1326,119303521828929),(1327,1044962122311344322),(1328,8929070911221921112234),(1329,1121515617918664857),(1330,1139540463869198538),(1331,139103993299146),(1332,1089974476467519658),(1333,129205166907546),(1334,139104060407965),(1335,139103993299101),(1336,119303521927233),(1337,139101174431920),(1338,846779546028163211),(1339,133605830836371),(1340,4612194984016132972623),(1341,616566985867709923647262564411),(1342,76473745668182069678317762),(1343,1094478076094898330),(1344,76473745654662473696542925),(1345,119305602342992),(1346,139104597016753),(1347,770176012641493006),(1348,9150404786069051392087),(1349,563003285641371677),(1350,9150404751430072582169),(1351,1058448728716075162),(1352,1094503917571096746),(1353,106114617417881),(1354,563012083009585200),(1355,576522879072960529),(1356,837769594638655542),(1357,1053942376752439350),(1358,6457126115808912089148),(1359,43433863667738),(1360,576522879072960559),(1361,97318524026966),(1362,68727597441077),(1363,117269494144196338226946082),(1364,122105197422654854925770786),(1366,6715191356914800181265),(1367,139100771664029),(1368,76472675500278829288685715),(1369,792729752825897095),(1370,1121528814138876080),(1371,549504033108009025),(1372,1085463728873414798),(1373,1058449279075868826),(1374,4722929468561154236433),(1375,1094503917571219669),(1376,132502896590990),(1377,11745411214),(1378,1085463728604979342),(1379,8966176092743431454914),(1380,73450582312183234219262006),(1381,103366643761299),(1382,139104395854013),(1383,824257146489102432),(1384,562985691509022737),(1385,752161614132011022),(1386,1117025214578606255),(1387,8596759261230744076336),(1388,114912589840528),(1389,873796744135131270),(1390,8966135548799832473746),(1391,563012080190840849),(1392,1040432681274695830),(1393,752166012648308758),(1394,132506721845419),(1395,8523413684433464967302),(1396,1053944573828915243),(1397,1040450824424702118),(1398,139103052611612),(1399,8633639238577670455344),(1400,74960485185556819997106224),(1401,139103052677148),(1402,76171514204269011489194167),(1403,6862837375892594237487),(1404,616567890828094211286629187632),(1405,616559428347356908882406244400),(1406,508942495712141337),(1407,4501487472134567903279),(1408,127008760782983),(1409,4169459592354651783182),(1410,9335174027362258616537),(1411,5755960659033046081584),(1412,752161614132011050),(1413,563016478237327389),(1414,6604483876370457780271),(1415,571996608583549468905430679600),(1416,139102986543292),(1417,36876591452328371157786674),(1418,1121528814205796553),(1419,9335174031210683580598),(1420,563014832191553595),(1421,9664061455),(1422,4722875446807444717585),(1424,43433863667734),(1425,62128917250127),(1426,396364601467789343),(1427,129207784595643),(1428,1099011915513610422),(1429,102265051004955),(1430,1080966175620202523),(1431,9297861645066738270286),(1432,132506923581610),(1433,1080925489058996250),(1434,1058470169796755610),(1435,105557411618831),(1436,16644243545),(1437,7158183480145401471146),(1438,873801694353686703),(1439,1139547061408850107),(1440,1139547061408858300),(1441,8892204438074390962322),(1442,824256600088977543),(1443,1135043461848514738),(1444,7158178970498392998043),(1445,576514084792033297),(1446,127008760971398),(1447,1094503917571063974),(1448,1035933472713662528),(1449,1094503917638443174),(1450,4722911471756710109201),(1451,1139543759182545066),(1452,1139547061341700271),(1453,139103993348283),(1454,139103993348271),(1455,102816082509966),(1456,4169459600052776476686),(1457,4722929486154682310673),(1458,1139543212648366256),(1459,846779544618786955),(1460,1139547611231781052),(1461,1058470170803527855),(1462,1040455770549117063),(1463,1139544861982654658),(1464,96768768532615),(1465,76473745663681218427158704),(1466,1139540461520175292),(1468,94016633790494),(1469,132506923581615),(1471,75264635363083714307678358),(1472,4722875446807511826479),(1473,15906234534),(1474,101715094200350),(1475,8633652752127278039070),(1476,134705611301043),(1477,1139516821147680944),(1478,67626475389008),(1479,66526963753040),(1480,53330676482096),(1481,1121528814205984944),(1482,7986896926),(1483,9150620955551824879681),(1484,132506788487198),(1485,1094503917571219657),(1486,83569393999950),(1487,134704335896755),(1488,35667370430758768689668134),(1489,4612217503663067242555),(1490,70427603743407104456769676),(1491,1053925882802675799),(1492,1089954680358510679),(1493,139101174431919),(1494,96768768655499),(1495,1089973376754573478),(1496,106115221545120),(1497,106115221422237),(1498,106115154288793),(1499,129208119345182),(1500,129200267509790),(1501,127555698098265),(1502,58639839069350577686372486),(1503,6715317436811363737627),(1504,576527280475324475),(1505,1116992771736944750),(1506,1139547611231387805),(1507,4501298320399858393117),(1508,4612235490020875821085),(1510,977396031527518352),(1511,132506923163790),(1512,68727597850734),(1513,4612235521359776063517),(1514,66526963761232),(1515,8892393607397393309752),(1516,616559428347343398083524132912),(1517,9335137975472475209885),(1518,62126769504303),(1520,576523981604872279),(1521,9150454358104572559512),(1522,101713214709789),(1523,130306155282576),(1524,9150454358654328373400),(1525,702640713217220636),(1526,130303940485286),(1527,79171347423262),(1528,601696894284350887331099623488),(1529,96768767614991),(1530,8596714223584733315110),(1531,1135033558256771143),(1533,101167351849095),(1534,7158129430351393734795),(1535,1117024664487215270),(1536,1094504467595583665),(1537,79172421288017),(1538,73148720008334385469538471),(1539,129758144053387),(1540,1135040155125456982),(1541,103366643802259),(1542,4722897968102908583963),(1543,626454485184778473095643725880),(1544,129204428857510),(1545,846779545692528779),(1546,465521978879489530049099808910),(1547,878304191180750906),(1548,1085486821436424344),(1549,846779546229465235),(1550,139104395952316),(1551,68725718106141),(1552,130304745889970),(1553,4612194984014454849553),(1554,106115422945455),(1555,1089950282312196177),(1556,9298249016208954138736),(1557,103366643802266),(1558,8670843516337842946223),(1559,563012082338488349),(1560,106115422945440),(1561,9039963059142195110027),(1562,102816283967627),(1563,56524071293057988377526302),(1564,102815746990234),(1565,102815746990219),(1566,102816082534539),(1567,788223404419457159),(1568,1094478076094898346),(1569,139104060145819),(1570,129758144053403),(1571,9335169523210190807223),(1572,66526963695646),(1573,13087424542),(1574,65288783485251954930679943),(1575,121508652867754),(1576,869292045667369112),(1577,136903225057464),(1578,9298262511619103187123),(1579,102816284008587),(1580,824254950485901447),(1581,132502896591014),(1582,5755960680475670544414),(1583,103915594236043),(1584,842270998262898835),(1585,842274297670353043),(1586,103915594268838),(1587,1139547061408465073),(1588,129207784317098),(1589,648580472037040158),(1590,1040432681274720431),(1591,7449468958),(1592,11677851678),(1593,56630687883294),(1594,576527279267217495),(1595,127001982623774),(1596,1135044011537268920),(1598,9335137996364001443984),(1599,9187564043226314096814),(1600,132504104698040),(1601,139104395731128),(1602,4058499894839288782865),(1603,1139547611231748280),(1604,626471111014337615773772038289),(1605,4243215040154167599151),(1606,1139544861982597307),(1607,139104932995265),(1609,9187582063123052830896),(1610,128655343706227),(1611,1089997561647743031),(1612,100065758928919),(1613,517946396499173398),(1614,549505682912428129),(1615,102264782405655),(1616,9150620988537844391975),(1617,4058639521273291857951),(1618,3800421135787424604191),(1619,4353823445353052291103),(1620,265742616665235481),(1621,770176012641493030),(1622,1094503914685292727),(1623,36574359938862522055385113),(1624,9003105606937009897651),(1626,576496490458308633),(1627,7449870383),(1628,355810761995763743),(1629,576527830432407599),(1630,576527830432350255),(1631,391856601981902879),(1632,432393396674748447),(1633,25840603807761),(1634,6442901527),(1635,626471111014337615773369237649),(1636,16241319991),(1637,4612194984015730008111),(1639,56826413437437686773571754),(1640,138555110088899),(1641,1099011913835569335),(1642,106115489857681),(1643,463918595744325646),(1644,130307631538351),(1645,6936696433977169379421),(1646,1116976279062323280),(1647,47282154250255),(1648,702630267118428216),(1649,576527830432489579),(1651,8744630492082187133098),(1652,123315045737123898500644930),(1654,576529479699931243),(1655,9335137998564434133168),(1656,129205234262155),(1657,76473524293741833975365777),(1659,65288783485255803557019783),(1660,127008760971407),(1661,20771215915288153484462596383238602758),(1662,8596759261228730548271),(1663,702630267856855126),(1664,8633652755975770062934),(1667,1121530463808970936),(1668,9335174031210683621558),(1669,132504641470601),(1670,68723839295544),(1673,702608824829468699),(1674,1121528813869990059),(1675,616567590700032047328494035089),(1676,133049162055739),(1677,37783433404501632085671978),(1678,126456052375695),(1679,134156727853234),(1680,9187307307803333148758),(1682,1121523315305423032),(1683,72845935070059668730036400),(1685,76473745663677919288377497),(1686,47282154364943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082559,get4 s2082559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c237858d09b9 0x16e21f1c6eb08b6 0x1f7c0de8381088a 0xf8c0a7847f175e) (w 0x6410f86ed0482 0x4435b8655035e 0x16c35086e70a92 0x6be1ff86e68033)) (q (w 0x2394579421f8d42 0x1a2c10f82418a4a 0x111c35086e70a92 0x111c41b81ab00b6) (w 0x594583421f80b6 0x5fc5ba43e38d6e 0x30043fc858d944a 0x257a4aac4470d6e))) (q (q (w 0x131427e86e70a92 0x1a2c10f89550de2 0x1a8402d80190de6 0x99c1db8522843f) (w 0x6be0d981ae92ab 0x902555c0190d42 0x2312120c6e70a92 0x6cc5558241087e)) (q (w 0x1bbc37986eb0d16 0x87c00c86a100b6 0x1fe40a08caa8483 0x11841f3844f17fe) (w 0x1bc2555c6ef0366 0x11841208aab1782 0x1524345821f0dde 0x6402d86a10dce)))) (q (q (q (w 0xf3c0eb421f8de6 0x13fc5cb86e68483 0xf3e37684670d16 0x1dc216830503ad) (w 0x16e466f819a80ef 0x9ac2ff8bdb0396 0x152435b829904ce 0x1a2c0b184670dce)) (q (w 0x106c1a0848a83af 0x11546448488860b 0x16e40fb83050d6e 0x15240eb81ab0362) (w 0x119c27f86f30dce 0x75e1e7868b0dda 0x4a0fbc9470a49 0xa6a009c16308ce))) (q (q (w 0x9a40d980130452 0x1bbc2a483f71542 0x1a2c00881ef0de6 0xf3c0eb86e90c76) (w 0x1b9c350821f0dda 0x2da2009c01900b6 0x137422385491152 0x75e37585490d16)) (q (w 0x28942dc833f0cb1 0x75c0d581b10072 0x1bac23586b7088e 0x87e25a809683af) (w 0x11ac14c826714b6 0x2dca182c68b09fe 0x1a2c27f815d0756 0x1da0aec3050356))))) (q (q (q (q (w 0x87c2c886f107c2 0x57413382690aaa 0x13fc0b18305035a 0x11ac0eb86ed0ada) (w 0x1a2c31d86e90dd6 0x1de23785030a92 0x6140aec50b0a49 0x111c3c48b650656)) (q (w 0x75e03b84190a92 0xa640d584551725 0x11545118978843f 0x17fc5e283ed0816) (w 0x75c10f826704d6 0x1a2c35b80770832 0x1bba03bc6e70a92 0x1a840098077035e))) (q (q (w 0x13720d7c05b0032 0x1a2c375844f16d2 0x1bbc23086e70a92 0x15244fb41d780ee) (w 0x264c279421f8366 0xedc1f1841d043e 0x6bc0eb844f0a4a 0x6cc37385490d16)) (q (w 0x16c00980770dde 0xffa0d7c0190d42 0x2f1426e41d78366 0x1bac14c826b0bfe) (w 0x87e37781b308c2 0x1032182c1b30295 0x1bbc0d984611612 0x2c245d743cf80ee)))) (q (q (q (w 0xf3c20e852709d2 0x6cc23080110d6e 0xf3e5e280770dde 0x10fc0cc8141161d) (w 0x17fc5e283ed079e 0x75c10f830504d6 0x6cc0d786ed02c6 0x4c03b86ef08c2)) (q (w 0x1b9c2a4868b0032 0x2e02009c05b0d42 0x279c1664019882a 0x10741cd84f280b7) (w 0x77453b40778466 0x6be030819a8333 0x183a0ebc3a30025 0x1c3a10fc60b095a))) (q (q (w 0xa5a182c76b1072 0x1abc34083cf8436 0x1c6c23286e087c7 0xe245a586e2881b) (w 0x133c39344dd87b2 0x251434f45278992 0x1dae0b381a48b23 0xcd433789dd0c39)) (q (w 0x20e602c879d07ba 0x19fc4f3c9dd0c55 0xe244f387c893ef 0x20e63b580591072) (w 0x185a4f3c1b11115 0x66a53bc9e713ba 0x2ab23a9c2990ea6 0x279c30b4aab8f3a)))))) (q (q (q (q (q (w 0x1e745558a7700ba 0x18ac02e89f694ef 0x1744ee4a7794ee 0xe243e4862b1557) (w 0x20e641c803714ee 0x6ac556888b0b21 0x2ab602f86e294ef 0x29de53b862b13ee)) (q (w 0x1f243158aad13b9 0x1e7441c8a770712 0x3c40b38c389073 0x143414c4af38246) (w 0x22ac245841309be 0x6c41ec83dd0656 0x14362648af3006e 0x143628689450c39))) (q (q (w 0x5cc419805f186d 0xdc0d381a5029a 0x20fc28680591636 0x2514371450d8b22) (w 0x534123450d8a1a 0x5241ee4591800e 0x30e2286c79d0a1a 0x2c260828b0782fa)) (q (w 0x1432587c33517a9 0x30f42ce450d9612 0x142414c4b1f8b22 0xf6c19383710a6a) (w 0x174371833508da 0x18ac58f80370362 0x1cac5848b1f8712 0x20fc28683890d5a)))) (q (q (q (w 0x20e63ce81331072 0x2dce4ee8bf3194d 0x3c40e789e504c1 0x169c066893903f2) (w 0x13242d885ad0436 0x12240c18c3893cb 0xf7419583330b86 0x4cc58481050b6e)) (q (w 0x1e7441c85c70712 0x19fc49c862a9073 0x2dde107887e9613 0x30e24f2c9e50b8d) (w 0x2e060b38b7d820a 0x2e5e61c81810239 0x4cc0828bc18502 0x1ee241cc83901be))) (q (q (w 0x2a2c2f94bc580da 0x2f7e1c4821b1797 0x1822585cb0b0be5 0x2a2c3a7860719da) (w 0x329c02c81c50282 0xe2458589dd16e6 0x1e745ef89410bda 0xf8a585c3890ee2)) (q (w 0x484078826104ce 0x86c06681f9039e 0x1e7458586810c5a 0x2a2c39543e38ee2) (w 0x2b6c05080ea9617 0x1bc036807b0b3a 0x2f7e367886516be 0x5d437188c90e39))))) (q (q (q (q (w 0x21dc4ee8059034a 0x1cac13b867f0ee2 0x49c1f1860d0c56 0x2502464c79d1072) (w 0x1abc35685f70712 0x2fe61c48bca97e7 0x6000855701f5 0x17bc0a280630132)) (q (w 0x7e409281210bf2 0x86c0668941194e 0x3174031c38917f2 0x2c8437240fb8712) (w 0x3ec340862d019a 0x1ac3714145847e 0x19fc31589dd0aaf 0x232401b814517f3))) (q (q (w 0x49c3ce877117e6 0x6f40d248c99072 0x30f60b9806d1803 0x1d5441f8a8b0b36) (w 0x317461e879e98bb 0x31763aa883f0712 0x9dc0b9806d1539 0x3174395860d0b3a)) (q (w 0x2a7641f879d0eaa 0x182a62eca410411 0x31740ed8c7b9046 0x1e742fe806b08da) (w 0x132454e85ed006e 0x98a648c3891516 0x32ce0c68ca78306 0x2122666c46717c1)))) (q (q (q (w 0x33960bc826305fa 0x15e2675c79d07b1 0x1b940358393101a 0x1e7467583bb077e) (w 0x1b441c48a9d006e 0x18b430786470e1a 0x119c4f14c919922 0x3c49d871d19d7)) (q (w 0x1cac3678037004e 0x1c5423589349277 0x24d6068820b02a6 0x16746728ccd0e39) (w 0x1e7449d8727126a 0x1cac54e8037107e 0x317249ac1271922 0x24d429381db0aae))) (q (q (w 0x32443158a9d006e 0x76c4cd4935824e 0x2854315493b81e2 0x197438e4a9d81e2) (w 0xecc38a83eb087a 0x424393859d02a6 0x2a74104820b04b6 0x324431589351276)) (q (w 0x2fcc41f81270f3a 0x49c3ce88c9126b 0x2ddc5b948c99072 0x8fc07d85f30be2) (w 0xe244a085ed0992 0x87c27145f1841e 0x87e4a0886503b6 0x17f4032833119f5))))))) (q (q (q (q (q (q (w 0x32c06383d907ba 0x87c07881210246 0x180c2f785ed0be2 0x83c3ce89410bf2) (w 0x1e745f983890992 0x72c6598488843f 0xcac37283330e4a 0x48a2f8c79d07ba)) (q (w 0xcc42bc855300ca 0xf741dd83bf0dca 0x48406580c707b2 0x183c31685f101e2) (w 0x87c368870d0c8e 0x183210fc79d0712 0x87c356872b1202 0x49c46485f1841e))) (q (q (w 0x21e445846039072 0x283c3e68621019a 0x18843ce86730f96 0xa0413048398d46) (w 0x11b457980369163 0x1f3429a86d700be 0x16ec31088b1159e 0x1d540a78b4c9193)) (q (w 0x11b423480370df2 0x24ee24b83df0dae 0x1e7441c81051191 0x240254ec6030e06) (w 0x2a740994af38f96 0x1a8c5798600953b 0x24ec29a4af38e06 0x2b3c37f893b895a)))) (q (q (q (w 0x21945b9c1cf03b6 0x18045f287030f3a 0x266a5bbc7030d46 0x2f943818b7301e2) (w 0x18043108af316ee 0x1c043818a9d024e 0x1e7430187cd0d46 0x235453884f08c07)) (q (w 0x16b419a866e94e3 0xabc159837e953b 0x6540d3803686ff 0x6560d580590282) (w 0x2bce01b88eb10dd 0x17045b9c1b10531 0x98c0b3816f006e 0x1b72676c4f70502))) (q (q (w 0xdc0ba85c100be 0x2a741ed4cf59636 0x277433c4cfb93ba 0x98c67a8cfa9a07) (w 0x13dc67682670a12 0x210c63f808299db 0x126c67dc53519eb 0x38405984f10982)) (q (w 0x5bc0c08037023a 0x22c4140826302ce 0x1e74301812719da 0x119c3124ced820a) (w 0x34160b3816f006e 0x13bc279802b0ad1 0x14d440e882d1036 0x343e67686030f3a))))) (q (q (q (q (w 0x13c424e87370769 0x1cde30e83350702 0x5843b08b1b10dd 0xb541ee873704ca) (w 0x188c082861d066a 0x13d463b86250c52 0x169c687853109ee 0x180c3ce823f19da)) (q (w 0x119c33c4737824e 0x33b60b3816f006e 0x37c082887b172d 0x37e3ce8737041e) (w 0xf7439bc3750249 0x2a74337805f172f 0x184c687c4d70b5a 0x1e7406f8d1189ae))) (q (q (w 0x156c13c40df824e 0x156e555803684f3 0x1b92691c3811649 0x49c694c5c913be) (w 0x37e06f86810c5a 0x133c38989cd0b25 0x54c0414d2f89a6 0x82c61c803702de)) (q (w 0x2f02698c0d10eaa 0x38611984f101c2 0x38462a80b31781 0x37c08288b101c3) (w 0x12dc4d240df8c06 0xc3a699c4f101d6 0x22dc36d830f87ce 0x10ea69ac46d08d6)))) (q (q (q (w 0x2a2c3034d3788a2 0x34d429a84f71a6e 0x34ca69ac38114c6 0x3345e54d39942a) (w 0x3c469c83810242 0x2f2e01680ab03ca 0x34e64eb82b50cf5 0x19bc33b83c104ee)) (q (w 0x34ee26b84d30be6 0x3c45e589390f71 0x133c33e4bcb8156 0x4245e54d3d89ae) (w 0x2f2e30180df0266 0xdc69a8a1501d5 0x12dc4f6802d016e 0x12a425282bd0aee))) (q (q (w 0xda50ac0f11a76 0x27743dc4cfb99f6 0x2d24451800700b2 0x41c084818519f6) (w 0x1c6a69ac3b31092 0x34d469dc4f709ea 0x212450a8d3d07da 0x4241d983b1020e)) (q (w 0x28563ce825f030a 0x17f269ac9390be5 0x9dc5384d3f84ee 0x350649c85f314e3) (w 0x119430283e70c0d 0xf042fe853508d2 0xad438c4d419a82 0x5bc2c386dd1a87)))))) (q (q (q (q (q (w 0x351e27b8d4582fa 0x34d26a4c2d50e79 0xaf46a08d470782 0x19e468d867a9a6b) (w 0xf0413b83e713ae 0x135c26985f30cee 0xf7c25b8d350a5e 0x34d60b084a9094a)) (q (w 0x59c0b783ed19f5 0x24e433e4cfb9a7a 0xec469a8cfb09ea 0x2f2c078879d142a) (w 0x285606f81330c06 0x11b438f81750cc9 0x24e4340466588ca 0x28560788a151797))) (q (q (w 0x24e467dc9010be5 0x28541078bcb01e2 0x206a50ac0df01e2 0x189a5e5c81d0056) (w 0xe0453189750892 0x10f421d849b09e2 0x1126312861b04b6 0xf7c499873d0ec1)) (q (w 0x188c16a84490952 0x14d427b8c770c4a 0x17b460f823f1796 0x112630e84d70c5a) (w 0x2354277882d0a69 0xec4224862909ea 0x9dc60f879d0766 0x112626b862d0bda)))) (q (q (q (w 0x18b42f6861317ca 0x1cf606f8603142a 0xda416c1730b35 0x25d602c806b16be) (w 0x34d62fe8a1593ba 0x2c8401b4d4194e2 0x1ac21c86dc9a8f 0x2d7c1318037031a)) (q (w 0xed415c80591a8a 0x13c425b849b093a 0x13dc4ee899310ca 0x1a40004d459a82) (w 0x24c092800180ca 0x33411f886503ca 0x24e42fe85ef0bf2 0x285437045ef94e2))) (q (q (w 0x17be6a285ef09ea 0x34d22fcc175187d 0x1cf43ce85ef0782 0x29c630180df0266) (w 0x2354278842f0a69 0x134c69c8676885f 0x9dc1e0866f085e 0x127c594442f8be6)) (q (w 0x298c17d83b5093a 0x25d409280b91a66 0x77c3dc8007005a 0x13dc33c886519ca) (w 0x10bc33784f50cfa 0x180c53888d58f3a 0x29c606f81330e7a 0x73c61fc4d7136d))))) (q (q (q (q (w 0x34e64328cfb1a6b 0x1cf406f8a71041e 0x1b6c4eb86de94e3 0x189a6a2c46b08c2) (w 0x11ac230862313ae 0x1f744eb881a9a97 0x135c2f682770a6a 0x11b46a24d4d8f3a)) (q (w 0x126c53184f09a8b 0x634424843905f6 0x2de46a7c86504c6 0x18a427b86250c36) (w 0x37c3018d4d09ea 0x17b26a8ca710e7a 0x35441078d539202 0x17b26a8ca7101be))) (q (q (w 0x35443094d558782 0x29c606f8a711aaa 0x35460c681851725 0x117c13187170e4a) (w 0x1b9429a866508d2 0x285650a86e49aaf 0xb46168838706f9 0x1a026acc2fb14c5)) (q (w 0x1cf45388a15942a 0x261239eca710c5a 0xda538c14f1572 0x1d546978d5b9232) (w 0x20fc2fe859b004e 0x14d46a280369abb 0x76c12d8d2f14e2 0x2e402c82090416)))) (q (q (q (w 0x8cc41f81210246 0x357413b83c101e2 0x14d26aec2330212 0xdc013846d1a5e) (w 0x18740848c370b12 0x20fc3ce81331aba 0x1d544164c378466 0x76c432482d907e)) (q (w 0x1c4c4eb87209abb 0x3c0168c4c9abf 0x13c462a82c506de 0x356a626c233107e) (w 0x17f4305882d099e 0x1e74133827704c6 0x11946728606905b 0x6a26adc5fd0b36))) (q (q (w 0x29c6036817314e2 0x11a406e8ae10b15 0x1d545388833189a 0x8cc41f8d45006e) (w 0x1b8415a8d5e9ac3 0x358429a84d3099e 0x356c3aa80369abf 0x14d42fe883f08da)) (q (w 0x357c1e0860b099e 0x8cc3ce882d0266 0x20b661b88651aba 0xe6c1cc800712d9) (w 0x313438d85930876 0x8cc41f81db04b6 0x344090858892db 0xecc4b682090172)))))))) (q (q (q (q (q (q (q (w 0x20fc07881330212 0x20b427a84f70466 0x1c6ac884892db 0x5bc2c98c4d04c6) (w 0x219438d813319ca 0x13dc27a896d1aba 0x20b6119883f105a 0x161a4b6c9931899)) (q (w 0x54c2118c378396 0xe642b4820b09de 0x313400380d10736 0x20fc0ed81090f3e) (w 0x8cc4cd4d5b8466 0x356c416862d01e2 0x355a4cdc82d0266 0x3574394879d099e))) (q (q (w 0x37c39e882d1336 0x5bc69b4d578c06 0x31340038a6305f6 0x1c7c67281330f3e) (w 0x21943948d5709f6 0x20fc416899b1aba 0x180c06f873d0466 0x1cf610789b681bf)) (q (w 0x19a4066892d0d3d 0x20b609386170b62 0x4ca4cdcb5f1051 0x2ae4354482d905a) (w 0x1e8422f882900de 0x96c05581090a6a 0x2cdc092425b8d3e 0x24226abc617006e)))) (q (q (q (w 0x1a94354807f0102 0x1a7c234845f1336 0x96e12d807f8a6a 0x266e09080f110c9) (w 0x96e30b80cd04b6 0x1cf46adc16f1a9d 0x283c67287a1000e 0x266c30b81cf03be)) (q (w 0x13dc27a86a70d56 0x20b430b80cd04b6 0x180c3ce86690f6a 0x2f0239ec0df0d5e) (w 0x36406887a10202 0x366119883f0412 0x4cc06c810501c1 0x36606f873d0c06))) (q (q (w 0x1fc44b6810900fd 0x49c2fb83c103b6 0x2e4478407f8d5e 0x1fc070c20910ca) (w 0x1e8203fc6170466 0x1aac0138d5d0212 0x20fc06c807f09ea 0x37c357873d0466)) (q (w 0x195a03fc6030f3a 0x277c36b40d99986 0x37e33986210b76 0x20455c473d80fe) (w 0x10640e281750916 0x119437c86fd0df6 0x1b5c29a846908be 0x206660803709ae))))) (q (q (q (q (w 0x83c6a781bd1691 0x180413b86bb11ce 0x5d427a86ff0d46 0xdc38184f70df6) (w 0x20604086d7197e 0x19cc39e81270c42 0x1cf603f86030f3a 0x82408080d10f45)) (q (w 0x32f2458c83f1162 0x23c60ed86ff099e 0x1d543d187e91875 0x1e7445888f1006e) (w 0x180c119883f00fe 0x4ca4b6c1330e7a 0x1c0c4b68acf1162 0x180c39e823300fe))) (q (q (w 0x1d5453887a29163 0x20fc0ed88f1006e 0x1e74070896d8466 0x1e8a070c6210466) (w 0x219437f8109004e 0x22c407084f5159e 0x8cc41f807f0e06 0x19ba03fc73d0c06)) (q (w 0x14d4236860393ba 0x1cf601b8d0f1636 0x694458c05913b9 0x1cf411a8c2494e3) (w 0x34a4340473d825a 0x4b439e853b1783 0x11b43f980368e7b 0x135c30e85350fba)))) (q (q (q (w 0x18b413d86130a76 0xf6239ec2350e7a 0x11b464e4cc18f92 0x2c6c4ee867f0cde) (w 0xe242e34d298ee2 0x1b7a6afc4dd07b2 0x1dda6b0c46508b6 0x1dda6b1c60d17d6)) (q (w 0x358c1e0872b0292 0x4b409487779abe 0x19ea39ec73d1002 0xda6b1c6770832) (w 0xccc2e14d299a52 0x291a455c8ab0b6e 0x2c6c4ee85f3153a 0x291c6128036948f))) (q (q (w 0x4a45e082350a52 0x1872523c73d025a 0x18b46aa85a71696 0x14a40968129148e) (w 0x14a43bb4a478e7a 0x4b4094873d148e 0xafc0be88d28e7b 0xf6c4bd88aa948f)) (q (w 0x182254ec53b025a 0x133c29d897b13d6 0x17f40ed83c10c16 0x2a760948a9d0782) (w 0x1c5c01b87cf0f5d 0x1996234846d0cca 0x14d42a2897b0e49 0x1b9439484cf0cca)))))) (q (q (q (q (q (w 0x8bc3f181db153a 0x2d8c2e246658e7a 0x14a427a86e10c16 0x54c4c247cf83b6) (w 0x22944dd879f0222 0xf741c089a312f6 0x52439484fb0e3e 0x4b409481db0f9e)) (q (w 0x14a439e822f107e 0x8bc3f1807f0cca 0x1b6a332c07f0e7a 0x1dda3e7c46d08d6) (w 0x4b409486651002 0x13dc37d466580fe 0x4b433280de9377 0x2b3c65e4a9d80fe))) (q (q (w 0x76c37f84cf0e06 0x1bf25e0cc250cae 0x1c0c5e0853912f6 0x200449d87009783) (w 0x2b3c0e7822f1782 0x76c37f84cf0e06 0x2a7411787e31277 0x341a03fc07f0cca)) (q (w 0x33d442180830936 0x66c332ccf507da 0x5bc01b805d0362 0x278a3f1c16102ce) (w 0x5bc01b85c10cca 0x1f8c2d684d702ce 0x17245a586e48ccb 0x1e741db882d0cca)))) (q (q (q (w 0x4cc089810f04c6 0xe24371466580fe 0x2d2c02c876b14ee 0x1f8e3ce807f076e) (w 0x1f8c4db821b13ed 0x2d2c34f855b0ee2 0x33043ce807f076e 0x1fc0e7879d076e)) (q (w 0x86c0fc455b8cca 0x1abc340872b019a 0x156c4f247e38ee2 0x350412d455b8cca) (w 0x19a212dc12709ae 0x96e093825b085e 0x334092805916bd 0x1acc6ad86dc8ccb))) (q (q (w 0x13dc1d4812500d6 0x2c8437049e5819a 0xea4332803713ca 0x19ea332c0cd09ea) (w 0x1cd40d581b31a4e 0xdc699819b06ce 0x4940b081750172 0x1c01689751a9e)) (q (w 0x19bc0ef8ce50f72 0x1994334867d0cf2 0x96c29884f709ea 0x49c1d4879d076e) (w 0xea450a807f0ab6 0xe045ef425b80fe 0xea41f1860d1616 0x96c2ad812717e6))))) (q (q (q (q (w 0x1b8a4bac07f0f3a 0x25d401b80fb1642 0x49c5f9823f019a 0x96c3f187710ab6) (w 0xda07dc79d039e 0x2fcc11f806307c6 0x19fa031c7710f3a 0x96c3f1806301f6)) (q (w 0x18e0e7855b024e 0x98c6828b790a69 0x4cc07dc113021e 0x96e26b862d0f3a) (w 0x2a2a1f1c4d703f9 0x2e4699855b8702 0x1d84016814707c6 0x77c6a78ce50b12))) (q (q (w 0x31dc31286290c46 0x17b46a684f709ea 0x8fc12d81270892 0x18b40e7807f076e) (w 0x18c309861b0c2e 0x96c63a862a84b7 0x1e7403f83b700c6 0x96e1d4886480c7)) (q (w 0x1a02031c07f00c6 0x59c57943e389ee 0x58469a85ad19da 0x20b4089810f04c6) (w 0x18c107807f0266 0x34d467d86688893 0x1d8461f86808ec3 0x83c0e78449024e)))) (q (q (q (w 0x112603f825b00c6 0x354c5c280fb0c59 0x83c224862d0c2e 0x18e3ce807f00c6) (w 0x295a07dc36d18a9 0x3ec3ce83b70466 0x171a224c07f00c6 0x5f41ec8389163e)) (q (w 0x1f8e1c4850c8ec3 0x49c3ce83b71abd 0x1f8c395482d80fe 0x112441647e38b92) (w 0x18c3ce8934905b 0x17c4224882d0266 0x96c224882d0266 0xea4523406380fe))) (q (q (w 0x1fc031873d045e 0x16ec0b380d880c7 0x44c093810f04c6 0x1fc0318621019a) (w 0x1e74040813281b3 0x20606c80630c42 0x98c01b814d0fd1 0x44c08788f10416)) (q (w 0x384278813301ba 0x76456780fb0466 0x1e7438180810ce6 0x20e2040c07f00c6) (w 0x43c46440d980c6 0xea45bb40e1824e 0x1f3438080d901c2 0x18c3ce87030102))))))) (q (q (q (q (q (q (w 0x20603f825b00fe 0x1bf206cc93b01bd 0x277433940df8a72 0x36413d826081c3) (w 0x18c040812d0752 0x134c33b406380fe 0x11b455b407f89ae 0xd9c178839e8103)) (q (w 0x300206cc4f109de 0x314c5d240fb82ce 0x96e591867a8227 0xd9e23684610dbd) (w 0x11264408a8d0ba1 0x17c644088bb0ba9 0x1cf664c80c30b99 0x14d23f4c16f1661))) (q (q (w 0x20e601b882d916e 0x341c279836918a9 0x29ac45b48818832 0x30459048bb820a) (w 0x22a478c62d1193 0x60c292493592a2 0x25d60b682629277 0x8cc41f8d2f0202)) (q (w 0x12224fbc1db13cb 0x11ac44d4a1588aa 0x18ac4f385a69137 0x1c8c223871c94af) (w 0x189c223862494d7 0x111253bc46108ce 0x6540924a8d8712 0xa0c61041959116)))) (q (q (q (w 0xf34142893a953b 0x2c2e0998af3955e 0x111c242808516c9 0x11ac1b386db0832) (w 0x2be2042c46d116e 0x23ba57cc4b5087e 0xa0c58fc183189e 0x2be60d98af8974b)) (q (w 0x29825e0c4b51749 0x2f041418a618306 0x298a5efc0631783 0x2da25f9c4a1057a) (w 0xbc49a4c218506 0xedc3e3817d0302 0x24d6141852504c6 0x313e36e84fb0dc1))) (q (q (w 0x2408380791269 0x30840f28005001a 0x24d60318b0b17be 0x2f7e49a8a9d00c5) (w 0x1494660c3a904c1 0x12d468f88da99db 0x33ee1418cec99eb 0x24d6031893517be)) (q (w 0x19a25efc2831479 0x349e59b8d0593ba 0x1b5c699ccbf0ce5 0x24d601b89351a83) (w 0x18a40838bdf170d 0x2145e08c2103ca 0x6cc4b04b87806e 0x33ee54e8cfa9783))))) (q (q (q (q (w 0x24d430984d7170e 0x329a49ac0631616 0x111c36f4b0b8506 0x2e1e23688b708c2) (w 0xf6a653c8ab07b9 0x6c40d74d4d9156 0x353e1958038835f 0x98c6a9c17d0f15)) (q (w 0x30726adc2831616 0x356c1d48d5f8506 0x151434e86a91acb 0x359437e4d678a92) (w 0x1aec3518d698a8e 0x18c49a8d6b9ace 0x171c10d85ac926b 0x86c0ca81fa9adb))) (q (q (w 0x187433786e3019a 0xccc33d41958ee2 0x35c61998b8c9adf 0x35c431389390cf5) (w 0x14d2544c3891512 0x99c1e7867b1ae2 0x2a260788a889ae3 0x86c3ad89b70c4d)) (q (w 0x19ec0358b029ae7 0x5840e78d730c26 0x2a246b8826304c2 0x1dc45fc8a898712) (w 0x35c619584169607 0x2e1c0ca84551605 0xedc46b4b03806e 0x1c8c0d982b50532)))) (q (q (q (w 0x1dc41b381951512 0x2a266b8848891af 0x2fe41c4828303ed 0x185a6b9c0371606) (w 0x349e01b8d731a4e 0x349c6b9cd410c41 0xdc0318935100e 0x1242198a34926b)) (q (w 0x21c429288a5076a 0xf3414281050a46 0x10fc57d4049955e 0x10cc22c8a628867) (w 0x10ce35982330366 0x1acc2198d650dbd 0x18a2219c037010a 0x2a7c51ac62513e2))) (q (q (w 0x113c0c180f11882 0x1ac52c4afb9616 0x4246208d2e9a4f 0x35d641f8b0b0306) (w 0x10cc57dc23315f6 0x10ce1418037010a 0x3ac068816d15b5 0x8cc53182cd005e)) (q (w 0x164c4f8859e9aef 0x2c21b8d2f1af3 0x2dc6bb82bd000e 0xea41e4836d04c6) (w 0x14845b48ced074e 0x8cc41f80490a4a 0x1c844f887189af7 0x35fe1418d7a9afb)))))) (q (q (q (q (q (w 0x10ce01b80850866 0x1a9c62089f10d55 0x8cc22781831aea 0x360649186a89aeb) (w 0x10cc6bf82831ae9 0x44a042c037010a 0x18bc3d184f317f6 0x6241d4810914c6)) (q (w 0x20fc585818f08b2 0x1bea219c6bb0466 0x2dc6bb462f93e2 0xea41e4836d04c6) (w 0x10cc292852119da 0xdb635d8233107e 0x20fc02480850265 0x35ac03189350466))) (q (q (w 0x1842d8408580c6 0x2c2c5a044338d3e 0xa0c585c26103b6 0xb45fd808a9ad7) (w 0xb241628343001e 0x11640c48c41097e 0x20fc0c18d5f031e 0xea408485250a46)) (q (w 0x35d66278534897f 0x317225fc4bf1615 0x19742cf4d7780d6 0x249a32ec5930b16) (w 0xa0c25f4d7f8712 0x214579813300c6 0x35f225fc93500c6 0x1d7c3564d7d8a4e)))) (q (q (q (w 0x1d7e2938d7d0eb6 0x1c0437e88c50df1 0xfb45ff875f0d46 0x60c54e8c4103fe) (w 0xd34255843f170e 0xea429185251abe 0xa0c10788071616 0x24d404284bf0ebf)) (q (w 0x187a042c063006e 0x21407886d5153e 0x21bc2dc44bf806e 0x5840b788b70d42) (w 0x2141408b1b04c6 0x21be09984bf006e 0x1bba462c36f1349 0x15ee15a89510af6))) (q (q (w 0x24d60d985870ddd 0x1bd42ff83c10af5 0x49c65986e70daa 0x1e7404284bf10de) (w 0x12241888344897f 0x338437a457b944a 0x9dc3924d838d42 0x99c5b94d858c12)) (q (w 0x7a617181e89b0f 0x3382171c4f50de1 0x338635086f50f82 0x48a6c4c6b71ac9) (w 0xa645268d8b821a 0x1bbc526c1b300d6 0x1b5430f85ff1b12 0x72c5c94d898d42))))) (q (q (q (q (w 0x11ac5c383670db6 0x359c0938d889b1b 0x33bc6af4d678dce 0xe426c7c4550396) (w 0x363c3774391865a 0x293601b86b7149a 0x36461df83bb0af1 0xe461ed839107b1)) (q (w 0x1b5430f8a4d0bfd 0x293640386e70d42 0xdc25f8d6710dd 0x83c6bb4085810a) (w 0x1f4437881db1202 0x1bcc37a82770782 0xe4c1c844bf806e 0x9cc14d82290aaa))) (q (q (w 0x1ac6c543918532 0x199a6b3c29910df 0x146c4c54d8b93ba 0x11ac53b86270c46) (w 0x9dc4eb451b88c2 0x1a6c2fa86950d22 0x15246a585349b27 0x16dc55e86e49a97)) (q (w 0x2c6c4ee4abd8d12 0x16b456886809b2b 0x4c58d8d8b1b2a 0x184c16c862c9b2f) (w 0x11b44d34d9998de 0x365c6cc86149b37 0x362a6ccc0130f3a 0x361c2924d8b9636)))) (q (q (q (w 0x361e2368b870b6e 0x22541338aa10cf5 0x19e433e84b510e2 0x365429a84ff09fa) (w 0x343e1e68d871a1e 0x343e6878d950ce5 0x362c687854901c1 0x366400981331636)) (q (w 0x13fc537862481c3 0x184c1e684d70a6a 0x38430a851b0266 0x21401b80131b32) (w 0x36642a486209b33 0x386042803701c2 0x199c3448cbf0c29 0x17f41e08d449b33))) (q (q (w 0x1b926a2c46d0dca 0x25343164d9d929a 0x351426b8d9d197e 0x2f942174d9f9042) (w 0x367c34085f309f2 0x24542fe4d9f9b32 0x368e0668b211b43 0x6ac0d989ab0c4d)) (q (w 0x17b413582991b4b 0x3d40914da39b46 0x17cc6d4c06b1b4f 0x368c33786131b57) (w 0x49c01b8d9f1b32 0x24526b9c0371ae6 0x19cc3108601198a 0x49c6b9879b0a92))))))))) (q (q (q (q (q (q (q (q (w 0x386042801301c2 0x14d4489824b035d 0x361c6ca866f0b5a 0x365c6c58133079a) (w 0x35ce0098771100e 0xdc6b98a570c25 0x295e0708807010a 0xf3a6b9c1970245)) (q (w 0x18ac309861504d6 0x2c840ca43cf8bda 0x331c01c4d87819a 0x1c8c38e8a6b0e4e) (w 0x331e4038d8694d7 0x331c3378dab0ccd 0x295c09383cf0026 0x21401b80e1100e))) (q (q (w 0x184682861681c3 0x4c2d880370d3e 0x24e21e7c08501c2 0x17dc30b8a5781ea) (w 0x19a434183cf024e 0x386042801301c2 0xf3e55085090569 0x26a421b82b90599)) (q (w 0x107c4b3844b0936 0x12dc1e786950832 0x1a5c01b84f309e2 0xf3e27b869309ea) (w 0x1a5c27d8a6f0d25 0xf3c34d84b5079a 0x14d40998a5d09e2 0x1a2419a846d0466)))) (q (q (q (w 0x21401b85af01c2 0x331c39b8416998f 0x1a2419a80610c2a 0x21400980370b5e) (w 0x14d42ad83ce998f 0xf3e01b846d0466 0x674139815b0459 0x2e820adc2990536)) (q (w 0x10645d786910282 0x8cc27987df0826 0x12844ae8690845b 0x321c06d8d070826) (w 0x10641f540db896a 0x13ec3498b65111a 0x67c0b080db0d2e 0x3741cd820b0282))) (q (q (w 0x6ac0d98695045a 0xf3c34d864b02b6 0x8cc26c81ef01ae 0x49c2fa868f0c66) (w 0xdc30a806b08da 0x9dc5508d9281b7 0x8b62fa869b0782 0x341c0ad81b30d29)) (q (w 0x1a4434b822d096a 0x1ac06d84d3099e 0x17d430a868908da 0x18cc3478cc7024e) (w 0x214009803701ae 0x38411984d903de 0x1064146805681b7 0x8cc27984f1083e))))) (q (q (q (q (w 0x8b625a8d0680af 0xa621e7c4cf13f1 0xbec532455b9ae6 0x298c26083c908a6) (w 0x341c27989310732 0x1acc36d80770832 0x11b445b846b06ce 0x11143fd464b8466)) (q (w 0x49429a84d306ea 0x244c52e824509e6 0x9b437285c90292 0x297658d82330532) (w 0x2424532cbe71725 0x253426985bf00ee 0x6ac45a81b10b92 0x208414c4a5d94ba))) (q (q (w 0x134c53d86da9743 0x36742fe86df0782 0x2cb40914be78dca 0xdd46b88908998f) (w 0x331c0918125107a 0x1ac0d5853509a6 0x34165d081b317ce 0x13e46b9cda70c1d)) (q (w 0x6cc5f3806b1a0a 0x192c52e81271742 0xdd420b4a5d806e 0x244c12281250a6a) (w 0x1b842e28be7866a 0xa641e7826710e2 0x139c4774d879636 0x22d402b839b18fa)))) (q (q (q (w 0x4cc1e68d870356 0x36c52e80370c96 0x361e042801301c2 0x12d41d283c917e5) (w 0x99c41288710fbe 0x20961198299079e 0x133c36d8d170dc1 0x26025f9c6b309a6)) (q (w 0x1b743ef84470736 0x14d427e84ff0dc2 0x1ac35986df17e6 0x48a5f9c1b30356) (w 0x8b43054d939656 0x133c09180f5107a 0x8cc663853509a6 0xe6c0038980845b))) (q (q (w 0x1f7c64384470a0e 0x2e430586070416 0x331c091812501ea 0x2fcc11684fd09fe) (w 0x361c09388250366 0x4c01b864b14ba 0x36c0708233010a 0x1f7c1c084448c97)) (q (w 0x20f45028628907b 0x361e4d8862c94bb 0x361e6c381b10b4d 0x189c2698a7b0c45) (w 0xf0455084f90a6a 0x49c41085ed0c5a 0x307253dcc6f1b0e 0x29743138d87851a)))))) (q (q (q (q (q (w 0x297609985a7079a 0x29726cac4cf0c15 0x192c1198a7b18de 0xdc00980e101b6) (w 0x22543134a5d810a 0x18941e684b5107a 0x13fc09985a70c52 0x8cc53d8a5d09fa)) (q (w 0x4c07080db0c96 0x26aa52ec085006e 0x9ac55086270396 0x29ec52e81270bda) (w 0x4c01b80db0c96 0x369c30040db810a 0x16ec52ec1270c97 0x9b414c8a7b8362))) (q (q (w 0x99c3c386fe9b3b 0x4cc0d88299079e 0x1c0c52e86bb0b76 0x1b5c236806b1b3a) (w 0x3841198013006e 0x188404280db0d1a 0xcd420b40db81b6 0x36441ec4a5d8b5e)) (q (w 0x9cc1148d9d8aaa 0xf626d5c2990536 0x3672437c38910de 0x6b44378297044a) (w 0x297409385f51b56 0x1a3c34483890726 0x4c34c86330d0a 0x36761e68a6e94bb)))) (q (q (q (w 0x4cc2db8ad10dca 0xdc23688b714ba 0x156a568c08501b6 0x49c2fe8b2b04d6) (w 0x36c52e846d15a2 0x1b8a2adc085006e 0x48a568c5c717ce 0x30362648be7981a)) (q (w 0x2b4614c8b1b15a2 0x36ae01c832b17a9 0x17244de84ff0b82 0x171c26483891746) (w 0x2b440d581b1116a 0xdc06d8a5d0026 0x2f9a568c55b010a 0x18342fe84c900d6))) (q (q (w 0x48a6d6c29904d6 0x33cc36e4daf848a 0x13f427f86e50dc2 0x1b7c264853509f2) (w 0x6ac03586e30d66 0x36ce6d3860c9b63 0x36d636f80390db9 0x35c430480390c0d)) (q (w 0x13fc6b9812301ea 0x36cc1c489bd09f2 0x36b40d581b31b62 0x29742ad8ad1024e) (w 0x36c0428013006e 0x14d4121819a8ab7 0x29ec14c806b08da 0x1f3434686d700d6))))) (q (q (q (q (w 0x36c04280370ab6 0x18ac5aa85a68487 0x4c06d82430c3a 0x23942f6455b810a) (w 0x90c30a855b024e 0xd04644455b810a 0x33cc31248e5888e 0x14d427e84ff0c52)) (q (w 0x1f643138ba30c5a 0x6cc0d885a70c36 0x11b430a855b0356 0x36c04280370c3a) (w 0x36e12186210486 0xf341468c1d0f39 0x141c27942438f3a 0x82410389a101ba))) (q (q (w 0x2f1c30040dd8466 0x2143cd85290486 0x151c37e80dd039e 0x38406d88070a92) (w 0x36e06d85490c42 0x12d41e688950d51 0x13fc35786a7107a 0xf3c355853509f2)) (q (w 0x16c40998335172e 0x34ac3ef42438d46 0x156e6d385f6879f 0x2cdc121883d824e) (w 0xdc119869f1052 0x36c34180e10026 0xe245874243810a 0x297441e85b094bb)))) (q (q (q (w 0x90c356869f166e 0x1a0c3518013006e 0x36c30b808501b6 0x31f42298b048487) (w 0x6ac02b839b14c6 0xf3453786a70eea 0x1e74341869d0266 0x201c35185450d52)) (q (w 0x36c59b80e10486 0x2cdc41e8085006e 0x36c0428683006e 0xe45128ad880af) (w 0x185a042c4470876 0x82a02bc0db00ae 0x83c10540db95a6 0x90e20c84f281c3))) (q (q (w 0x210c4d989cd0b31 0x162a229c83f0e72 0x2204698870f1366 0x11ac230845304c2) (w 0x8cc41f803708ce 0x20f626b8ab688a7 0x180a440c1b10295 0xa0422946039636)) (q (w 0x27944114453820a 0x22040ed82670dc2 0x124372845318ba 0x1b542a48233107e) (w 0x2c1c4864453806e 0x83c36f832b09ca 0xe242868445082e 0x114c3718af30992))))))) (q (q (q (q (q (q (w 0x2c6c2db81050c06 0x114e2a480370daa 0x143601b86030da9 0x105c19d880d1b21) (w 0x105a26ec4dd0712 0x24c41c0856912de 0x1dc20c8d0709e6 0x22dc23583670db6)) (q (w 0x35c26c815b0466 0x6c436c863903de 0x1b8a301c0370a92 0x16dc2fe860309ba) (w 0x1ac431c86d91636 0xdc229850d0daa 0x298454e44538a92 0xaf415b840a89bb))) (q (q (w 0x180e0e580388a1b 0x13ca406c16f14d1 0x24361c083d519fa 0x5f4007802d010d) (w 0x14c13188df02da 0x142448149318502 0x15240cb829a92df 0x351413b86e49367)) (q (w 0x22ec6c689e58bfa 0x86c4d989dc9177 0x26ce36a88bb0dc6 0x20f427a89310dc1) (w 0x16437286b3020a 0x29864d986d513ba 0xa141e6809f0091 0x17ba04fc10514c2)))) (q (q (q (w 0x83c49c80f10cca 0x14d414b83c10a92 0x135c2a486e504ee 0x19ba2f7c5fd0cde) (w 0x30846274665941e 0x2adc3328bdf1966 0x26cc04f85ef09ae 0x1b5402b80370cde)) (q (w 0x152436a819508a6 0x6561418974813f 0x36122f7c0530235 0x10e2332c2970eb6) (w 0x1c723adccb302de 0x26924d9c6ed1922 0xdae07680e706d6 0x298601680d11342))) (q (q (w 0x30e4029817d010d 0x30e2537c02d17f6 0x29bc4198a7b82da 0x46a568c83f020a) (w 0xe240bf8181128e 0x2b4411986e31872 0x251e08286d50a92 0x8cc371875f043d)) (q (w 0x41c419475f94c2 0x28143704ad18212 0x219436e81db09ee 0x1b9436a854919ca) (w 0x20cc56888bb032a 0x1b544a3875f107e 0x15c01b8453013e 0x1b8c0ca8c909177))))) (q (q (q (q (w 0x2b4441f88331176 0x27c36a89470ebe 0x22ee02b803708a6 0xe246b589410dc9) (w 0x2b4445d82330dc6 0x1b544a385fd0ebe 0xdc02b8453013e 0x314c26d409f8a92)) (q (w 0xedc1e38a491a9a 0x98c0c0817d0236 0x114e08280070502 0x1d7e3dc89dd0f2d) (w 0x7a619381e9082d 0xa0413181810229 0x29245128d4c9177 0x6040be811b076e))) (q (q (w 0x4141408cb304c6 0x28162a48007128f 0x15243af800d128d 0x281453d803700d6) (w 0x1d7e04f8057020a 0x5f45248c530121 0xa0402982630236 0x28160828007005a)) (q (w 0x1e7c2cf84d713c5 0x98c058816f0f72 0x152414088bb14f6 0x4145028ad188da) (w 0x29ec058800e960b 0x41435b8a051176 0x1ac236819a940b 0x2812583c26302c2)))) (q (q (q (w 0x19ea502c037160a 0x5f40d98587187e 0x98c14d80b3039e 0x152414088bb04c2) (w 0x24d2568cad1000e 0x98c14d80b302fa 0x2b4435b82811176 0xdc2a48a05041e)) (q (w 0x2c45584935820a 0x24d649a83cd0092 0x8c2b688fd0121 0x24c44c682cd005a) (w 0xe941e58cd10ef2 0x2c40f2816f02fa 0x984131811b0166 0xa0402988bb14f6))) (q (q (w 0x14142714931820a 0xf624c6c5490526 0xef62a48aa9077a 0xef4502c2251205) (w 0x24d45798930877b 0x1d7e04f80570ebe 0xd0419f8a4900b5 0xa6c0d986ef0916)) (q (w 0x16e35b81050a92 0x29ec3cf88230b25 0x20fc082854908a6 0x35dc4fb81db0466) (w 0xa0401b846d0466 0x24c635b894688a7 0x20fc024854908a6 0x39404344538466)))))) (q (q (q (q (q (w 0x29ec0be8c4d00f2 0x29bc61c80531176 0x12422980e58466 0xdc119883f1aee) (w 0x336c3b04453820a 0x152402b87e30302 0x9840ec826315e6 0x2f442e34181820a)) (q (w 0xa6c0d885c90b8a 0x9840ed8181041e 0x2bcc0828549006e 0x24c401b846d0502) (w 0x15c3af84530a92 0x13dc48c4181813e 0x29ec0b78a6f0b3e 0x76c293883f0a92))) (q (q (w 0x29ec3cf47619aee 0x30e23f1c83f14de 0x1c823b0c7e30ec2 0x2c0441b853509ea) (w 0x38c1f6808700f2 0x32cc45d8a7b02de 0x149c01b846d00a6 0x46c4158a488fc7)) (q (w 0x14c6598a25106e 0x6ac0d987e30e4a 0x98c14d81db03fe 0x1d84107854904c2) (w 0xa0401b810515e6 0x1f8e4f8871e8ec3 0x35dc0ed89f50de1 0x2922498c46d0a92)))) (q (q (q (w 0x38c048805b05da 0x14c45d817d0236 0x24c41078c390502 0x1d8435b86f30dea) (w 0x1d7c2298af30302 0x27c01b8057020a 0x38e693803680b7 0x6c40c0c9dd0b59)) (q (w 0xbb44548b0685db 0x152401b806b01c6 0xefc1dd81e885db 0x16e42ff83351696) (w 0x35c17686b50dd2 0xdc035846d0a92 0x7a626c805b013e 0x10ba176c0e3013d))) (q (q (w 0x32fc217c5491536 0x2122229c26302de 0x10bc28188d5074e 0x19f2217c453197e) (w 0x5bc5b4867913e2 0x1a04131846d1966 0x1d7e2a48cbf08a7 0x1a0464383331ac5)) (q (w 0x135c69e8b9709a6 0x1d7e2a4806b0ebe 0x1d7c14189dd0d01 0xdc03582ed085e) (w 0x7a60f4805b013e 0x9840e789b708a5 0x2e5c4a5867a885f 0x6ac0d984d700fe))))) (q (q (q (q (w 0x34e442b829b085e 0x15240f4820f14b2 0x16c04f803700d6 0x3cc062812483d3) (w 0x85c108854f153e 0x19c42ff8d891b06 0x7a435a86e90c76 0xdc04f806b0a92)) (q (w 0x32fc01b40c580b6 0x235c0d58a8883d3 0x19fc0a28b030ea6 0x152417681e90f92) (w 0x27c01b806b08da 0x516062877300b6 0x16e40d88d671695 0x51467085ff149a))) (q (q (w 0xdc04f8549018a 0x7c1b540c580b6 0x7e06889a10416 0x16840a2c2771101) (w 0x29644ba41e98b36 0x1e7a10bc03700d6 0x2b6424441e983d2 0x22d402582ed944a)) (q (w 0x52c0c681850316 0x7a410b826704aa 0x1ac52c8d7700ea 0x2f7c6bc4075806e) (w 0x6546978549032a 0x35dc0ed8075107e 0xdc035846d14b2 0x8cc00f883f013e)))) (q (q (q (w 0x1d602b805b018a 0xae416183d30769 0x14d20f4c2bb058a 0x1ca210bc5491a76) (w 0x85e2a482170fc6 0x85c5cb84cf10b9 0x99c550818d030a 0x3c672816d04c6)) (q (w 0x76c41f854903d2 0x1ac00f8a591aee 0x35ea10bc23308da 0xdc236854915f6) (w 0x15c03a82170506 0x31402d809f006e 0x85e2a4877680eb 0x32444d989e30e55))) (q (q (w 0x3c2938ce5042e 0x20fc00f8d7703b6 0xdc236854900ae 0x31403a80e303d2) (w 0x1caa161c09f00b6 0x85c10f860d109a 0x1d42a482c3041e 0x1d40718d6b00b6)) (q (w 0x348203ac0c5013e 0x52c55085970356 0x11b42a486f504ee 0x87e0d8815a842f) (w 0x35dc0ed8195042d 0x20fc00f87970212 0xe4210bc5ff0466 0x3b2161c5491ace)))))))) (q (q (q (q (q (q (w 0x363c2dc42c58702 0xb0c0d981b10dde 0x17fc10b86f3097e 0x1ad4374863b0d6e) (w 0x27c02d80c500ea 0xda02dc03700ae 0x19ba03ac549157a 0x99c0c8409f9272)) (q (w 0x1c9427c8694818b 0xb0e0e58a12842f 0xd9c45b86db0832 0x16c01b846b00ea) (w 0x19bc16c86e486d7 0x4c2a4836b0d12 0x363468742d980b6 0x4c2a480370d12))) (q (q (w 0x3521b5c2d900b6 0xe4607680890042 0x1e441e9c4fd0dc1 0x3fc1d8853503c2) (w 0xa342f7442f8d12 0x343c26b842f08a7 0xdac344866f079a 0x152401b805705b2)) (q (w 0x298a16cc05b0026 0x840c480ed0632 0xc6601680890122 0xdae26b8d6f172d) (w 0x298c166841f09e5 0xdc69382d8885f 0x841628416897f 0xb404880870656)))) (q (q (q (w 0xbc021874c858b 0x3b22cbc091011a 0xc2c1c0804b00fa 0xcac6298343082e) (w 0xb1406a800f0b2e 0x6340c2817f0166 0x1f6029811b022e 0x298c0178c530721)) (q (w 0x161a06ac3cb1492 0x45c03e81850166 0x1f602980d50236 0x614524811309e5) (w 0x20d408a811714c6 0x1400480b100f2 0x46a03ec05300fa 0x83c029854910f6))) (q (q (w 0x1c944a6869481ab 0xad461b854906d6 0x1f406a83b7078e 0x1f601b806b08da) (w 0x27a456e8ae70cb9 0xadc005800d0572 0x35615e80070576 0x15c6cb84bf00f9)) (q (w 0x4c16c80d5006e 0x362a03ec54900b6 0x114a06ac5491a1e 0x1f41e680d501c6) (w 0x4c01b805705b2 0xcc077407d80b6 0x298c21782c90166 0x38e055876481ab))))) (q (q (q (q (w 0x10bc06a80b319ed 0x2a0a06ac23314c6 0xb418c80ed0656 0xea41d9883301a2) (w 0x1acc119810301fe 0x21d436f40ef80a6 0xb1634480370227 0xb661e380b3022d)) (q (w 0x1acc119842f0589 0x6142c382c48633 0xb6418c83cb0236 0x1acc2a4805301de) (w 0x16c02b86e500ea 0x814076407580fa 0xb3403b82f312ce 0x298c27984f10976))) (q (q (w 0xf4458840ef8466 0x1e1c5d742c5851a 0x8cc14682c501de 0x15c03a86b30633) (w 0x3b203ac07d00b6 0xb3400782f301a2 0x46408d80b3009e 0xe462a48d4c86d7)) (q (w 0xedc08c80b106d5 0x52c1338a590722 0x298c06a84f30e5e 0x35601b806b0466) (w 0x2e4c2df84d31299 0x220445a85af0b92 0x99c0c681850296 0xdae01b846d0a92)))) (q (q (q (w 0x349c1e580550235 0x1561b5803701aa 0x1e943cf826d1101 0x1c005800d0b42) (w 0x3b202ac03700aa 0x298c166802f1482 0x35601b806b0466 0xcac4e68597001d)) (q (w 0x25342698b970e22 0x2a842c387250d2a 0x46c133818d030a 0x35441a83cb0162) (w 0x8cc2a48a5905b2 0x14c01b806b08da 0x16640d5890881ab 0xe5c0a5858b0656))) (q (q (w 0x253413684d3172e 0x2c00687a50f3e 0x1ac2368549000e 0x35402a42d9806e) (w 0x29641da405585b2 0xf3418c82bb0572 0x1f403a806b00aa 0x16c009803700ae)) (q (w 0x15246cf803680ab 0x2cac04f40758026 0x368c6d385f280fb 0x1d403e806b1b32) (w 0x16c0098549006e 0x5142fa407580aa 0x169203ec69b0b5e 0x2084440809f9b4e)))))) (q (q (q (w 0x1f601b8b1b00fa 0x279437284f91a09 0x2eba06ac5490d12 0x13cc2788507096e) (w 0x51611985870732 0x2a840a586950356 0x152434d85f504ee 0x1c921b5c2d9006e)) (q (w 0x2a840d584f9028a 0xdac4108ba11a0a 0x1f406a846d05b2 0x364a03ec549006e) (w 0x87c2fa40d588da 0x1524319868f0b5e 0x51658d80d503de 0x2e4c4c08157175d))) (q (q (w 0xb661198455144a 0x51441281b1013d 0xdc06b8b1b01aa 0x363204fc4d90a92) (w 0x2c60b414588da 0x6ac0d9869505b2 0x1a242fa806b02b6 0x152406b86330d1e)) (w 0x27c0a281ef09b2 0x15b806e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1602473784304346536324238242103311),(8,12483739734),(9,12886425686),(12,38690090848697359412887599),(15,6789226065828324253831),(19,1094477526137757831),(21,133606435250206),(27,1425454),(28,1139543212648169648),(35,129207784136843),(36,1139547607473037458),(42,616552174423634966011720507423),(43,105564794527897),(45,58035339207496222070284319),(49,1135009921240342615),(51,122406174417886809864421391),(58,616552174718859432384738631711),(59,1121523314298642585),(62,2810232847160574784350159747748320529447657503),(63,126456051982423),(64,4501537032072776392751),(65,128658296397871),(66,9335137998011658223760),(75,139104597450940),(78,65289816507427531120648328),(79,2821383219759840095920927606929680706474352671),(84,116009685147786),(87,63475173277808086433841299),(94,1012654900665982928595003260938),(98,1062946280492335165),(100,100065759379479),(106,6862891417987872710670),(108,1121530462466408600),(109,55617339886204340199088142),(110,75264524425910794151272601),(111,131950053400672),(112,100616455241785),(113,828762947153240211),(114,343046001870938512720717169099291522965649),(119,5132066185525811697936642084176025),(125,102816082436238),(126,6936818042713054355603),(133,102265051635847),(136,55617339958289979032076423),(137,8855000148219322130479),(155,1139547611231772860),(156,8892326058356624605360),(157,11289920815357093109778),(158,128651115544635),(159,1819509228529057826),(161,138550948839510),(162,1139547604654088239),(164,1134986279256858705),(165,53330676514864),(173,23112771336272610065784238955599009465963706269727),(174,9335115454171776294992),(175,7301984406539018407394448899768392),(178,1139532215182966941),(189,4243237584543737667631),(192,6715263409007454453774),(202,139100771532939),(204,133605830877331),(215,4058639516323945988113),(232,95663283232783),(233,136355885326525),(235,837757502158413910),(243,8929260061856313491623),(244,138551552606362),(249,562982392370028573),(250,4612203964823819771933),(251,9335115454171776295000),(266,170157800778040553344717729201773397532706),(267,1135039059975954544),(271,1427411046520995275472234148542118680410071054),(278,189339822786745218668080585878767228278396419307724814),(288,307042983687564127608225726498),(289,1121528813870317752),(291,7158165463547868733606),(301,8855256863844986380342),(302,1116976279062323292),(311,5050921701201273946418165000290474),(314,123617277192009961460531234),(316,307039355139028688265290203164),(318,869297544769020057),(330,129758144315567),(342,80273610948675),(346,62128917282895),(351,106115422945456),(353,132506923630737),(354,16980222109),(360,4353868498393367126038),(361,15772238001),(363,544983389170819097),(364,42041886283435012447336114083750682758),(365,13423403142),(366,15436669062),(367,8929066404872709161106),(369,133049296576598),(372,75264155684704996470218931),(374,1085497266192908432),(380,1486246156249423882),(383,128656552321162),(386,131957100691567),(391,1094503917571121322),(396,5132066182503202000994889324798105),(407,6493974576207536177288),(411,37783101322572608253067281),(419,16107839632),(420,117112015749264),(422,139103993299131),(423,1522279351851835410),(426,133055135768722),(432,8966153550553824026798),(435,16107036719),(438,5132066180689850165051196907331680),(447,64877025058838),(457,576527279267110985),(459,4612194978515957276719),(464,16644776088),(465,106113610784913),(469,101713416036412),(478,1393961288191071239504511302922207108285194274),(487,76473745663677917744791705),(489,133049161990203),(491,116010960470195),(497,1135007169910759478),(498,544999333096251417),(500,15704383574),(501,16242229475),(502,16242262243),(503,132504104689848),(504,563014832191529019),(506,13724918087124272185396),(508,8744747586220979339412),(511,103910358917168),(513,6161744005855072501830),(515,138546719973406),(518,133056611369071),(523,53332220182593),(533,8375371309099063795754),(536,9335174029561080512725),(537,864770297587687439),(545,132506654998729),(546,62128917250065),(548,1116992773347090489),(553,9335043381186522202257),(572,38690238422653799192395824),(575,8523269561548874842287),(576,73451135930705168607617198),(599,1139516821147566234),(600,53332488683585),(601,562985691509047322),(606,1139547061408899260),(621,9187564032779745771696),(622,9335142502711602667702),(640,15053101678128404447290),(645,121504625598544),(646,15571148995),(650,4612194984015662907421),(652,76473598085222827482857642),(653,1139547602371862558),(659,136355683164247),(670,101713214709819),(677,14351864145614343323654),(678,4464621031976145264719),(679,1747451634491129890),(680,14942159955973048975366),(681,15089733908562725388294),(682,1842027226665910306),(683,1116958681439920143),(684,1769969632627982370),(685,7084252321034669383694),(686,1085484072456175761),(687,14905527725538728034362),(688,846779546028261515),(689,1058442681200525451),(690,7449960534),(691,3186995),(692,138554908754137),(693,128657156300938),(694,15705358563),(695,2028448957264014187361744988487686),(696,139104597401788),(697,3318109),(698,14942313105852063088706),(699,124804368777350),(700,15052993570294320398402),(701,1085497267400867984),(702,132506923434129),(704,19608425380136932850978873927885439042),(705,436896998114123801),(708,80273610948638),(709,1035908187906162790),(710,9335137998562622046379),(712,828762948562706567),(713,1089951383434608754),(716,1080944184179867760),(718,1116972981198831736),(719,1053922586415644778),(725,75264192600716640590872729),(760,1116998270905163831),(764,8670811983992216232071),(765,1085497268072161446),(769,1139543212648169617),(791,8633652752127278039136),(805,702614322387607566),(812,9335174027360312295618),(818,76171181775508933567774767),(918,783705507583754289),(920,508960089509019718),(921,15435964527),(922,121510599205058),(923,535977289763250190),(924,131956831797359),(925,576496490189807633),(926,819738700904062999),(927,1094503917638443206),(928,9298280542513307263160),(929,1080943081916342302),(930,4464621029226963206169),(931,15839617219),(932,100615380738099),(933,119311240405195),(935,1058448728514674830),(936,4058747597217511890986),(938,828762948495417479),(939,75264524664630708372512856),(940,103366643761179),(941,129207784399002),(942,8855139778499468304443),(945,563016478237351991),(947,9596821530),(948,15436030071),(949,102816149790862),(950,16644882551),(951,1139543212648243401),(952,136351656632407),(953,16644489335),(954,481917598943272974),(955,76171476923422913241817175),(956,8965991420966902775942),(957,36574359983911165934223398),(958,1062978716488294539),(959,132506923163787),(960,30238650343438),(961,16980541611),(962,576529476142719032),(964,1139543212648366288),(965,9335137998562622144688),(966,9187564043226314105007),(967,559606930624056423382736355374),(968,1139547611231568050),(969,851266649557827642),(970,1121530463808848073),(971,80273610948694),(972,106663165255814),(973,105565599572026),(974,16913006721),(975,1134987379708313724),(976,864771402066083904),(977,80273610948704),(979,106115557163168),(980,12953518240),(981,130305081442464),(982,139102986444960),(983,1040432131049119914),(984,107214867234971),(985,138555109113975),(986,105565331054656),(987,12214788126),(988,819735405792378934),(989,96768768458891),(990,106115489980576),(991,139101174358176),(992,1116998272918667321),(993,1135007169977966679),(994,1040432131183337622),(995,139103053611202),(996,136351656386614),(997,1116998272918749241),(998,16643973216),(999,15435948079),(1000,563016481593065532),(1001,139103993348301),(1002,139101174366368),(1003,136351925067834),(1004,16643973150),(1005,136351656632350),(1006,16107036702),(1007,1139547611231617208),(1008,103366643761291),(1010,1139516821147631770),(1011,103366643826827),(1012,132506923581627),(1013,1062978718233223343),(1014,1117025761380720704),(1015,136351656632416),(1016,133053792837696),(1017,1085473625686343855),(1018,1139547611231699122),(1019,594257162760989823868848177176),(1020,1094504467595583658),(1021,9298280537558256320614),(1022,1139547611231748312),(1023,1121524407836917846),(1024,16913465473),(1025,16644055070),(1026,16644964481),(1027,16644571265),(1028,136351656714294),(1029,869282697335013422),(1030,1090000315057922230),(1031,139104395731104),(1032,131948911706126),(1033,131956831969391),(1034,131957099716638),(1035,1044962120432017583),(1036,1040432130981970062),(1037,15435948062),(1038,15704383518),(1039,1135007723424800798),(1040,1134992872366907451),(1041,576529479699947630),(1042,2821383219759840051354178575800948266382090288),(1043,9298280542513911234761),(1044,105564794118208),(1045,15503745190),(1046,1053912689737121839),(1047,7084081197443707306006),(1048,15435948118),(1049,80273610948686),(1051,1117025214578606256),(1052,1053937978907246710),(1053,16241320039),(1054,4501501003276294299703),(1055,842274297670213779),(1056,132505715417264),(1057,131957100232815),(1058,138550948356126),(1059,128654538301536),(1060,15772238013),(1061,4612231017210057261081),(1063,38690090871222504845148185),(1064,517946946456313882),(1065,37783433377478385054007338),(1066,38690238436167346182168605),(1067,103910358917176),(1068,129204428857486),(1069,797197610338566158),(1071,38690238463185095320100893),(1072,6567734513308464062525),(1073,4058765613814977445902),(1074,12550815898),(1075,1094477526070509718),(1076,35667554925223303713710118),(1077,5030614519799075785219332650205270),(1078,1135043453391888414),(1079,2596448040076582091233265522565149),(1080,1139547611231649980),(1081,4464643538426188316697),(1082,563012080190840879),(1083,97315369525308),(1084,806209208243904534),(1085,103912439291960),(1086,69823804902845401987997718),(1087,97315369525304),(1089,9150422825756194070571),(1090,38690090871222504912248857),(1091,1085497266260017296),(1092,129207784038539),(1093,576527277119430704),(1094,1139543212648317098),(1095,576496490391207965),(1096,517946396499173414),(1097,139104597278781),(1098,1139544862318485724),(1099,864757652734271518),(1100,1116999922856960055),(1101,463901001410535438),(1102,4353683833214512390169),(1103,4353949547791953354774),(1104,79171280035855),(1105,12685009038),(1106,134706416476306),(1107,1085497268072218825),(1108,103912439291952),(1109,131951059804241),(1110,1135040155125456974),(1111,4685726898013906062843038862606392),(1112,78620920307743),(1113,1139544860908855483),(1115,15704383535),(1116,4058765613815044628518),(1118,100065758928922),(1119,7084252354570109820987),(1120,8560117965864955469854),(1121,9298280542513307254996),(1122,134702188167317),(1123,133605831155925),(1124,391856601444900889),(1125,684627416971264024),(1126,4169459582458442948622),(1127,43525498965730549813264398),(1128,1094477526070542490),(1129,106115422830746),(1132,9335137998014409965762),(1133,1139547611231781084),(1134,9150422813659485626426),(1135,1094478076094660755),(1136,123616834470152191827386402),(1137,133605831123122),(1138,76473524293741834982146193),(1139,67624327675960),(1140,553996086655246361),(1141,6715398548333900587023),(1142,126451287154774),(1143,16980541660),(1144,9297717507337465749529),(1145,47830836396057),(1146,1094498968359362743),(1147,396364600662482975),(1148,133049028108374),(1149,563017031550353505),(1150,127007620407462),(1151,391845605254864921),(1152,68723839270941),(1153,66524816048184),(1154,549504033309442113),(1155,508960089509019662),(1156,1121528813870252208),(1157,869298094524833945),(1158,5050775591933518584233117515907119),(1159,626472924403067052012930138306),(1160,8892375597952794116272),(1161,43432789884945),(1162,32437673631766),(1163,316949224417041257691416559641),(1164,576527830432210991),(1165,576527830633791591),(1166,9298280542512233455817),(1167,9335174031210079281335),(1168,9596821526),(1169,508966138500882511),(1170,129207784259723),(1171,4353895520541424082966),(1172,436896997308817433),(1173,73753441059932999191552022),(1174,43432789852177),(1175,85217989877785),(1177,1058456975657287850),(1179,132506990739645),(1180,47832447049754),(1181,139102986404011),(1182,837770698042949747),(1183,8596714223584733315142),(1184,576529478290440221),(1185,576527830432407631),(1186,576514084523597841),(1188,1139516820946133145),(1190,576529479699906619),(1191,103366643826845),(1192,114907555831900),(1193,1139516821147631786),(1194,139104596238397),(1195,9335174030111037694146),(1196,1121530462130856089),(1197,4722911482202070376473),(1198,8375353294700285845542),(1199,576527830432268335),(1200,38689795687284131098124336),(1201,9298280542512233480376),(1202,576527829895536727),(1203,1035929081647349934),(1204,4353868498392762802201),(1205,563017031550378094),(1206,343046001870938512719942338278256244686935),(1207,4612240027708249612344),(1208,1121502422705299616),(1209,1094490721619607746),(1211,8523413676186859257991),(1212,1044962122311205058),(1213,1121528811319943351),(1214,1121530463808970968),(1215,30238650351641),(1216,9335174031210750476482),(1217,1121502422638190770),(1218,9298280542513844240568),(1219,139104933011676),(1220,508950193568473105),(1221,1121528814205984976),(1222,2535605770280482918382506313490481),(1223,544999334170386520),(1224,139104530301141),(1225,119305602343004),(1226,131956830978078),(1227,8892393589805677289564),(1228,4353900032388126924879),(1229,102816282828822),(1230,66524816048153),(1231,436884901674221593),(1232,101167352135815),(1233,1121530462130938039),(1234,116560246309013),(1235,576527829895405623),(1236,132506923581645),(1237,139104395591710),(1238,132506923409578),(1239,1085489020191482032),(1240,68723839295536),(1242,1094503914618151051),(1244,1121529913046376658),(1245,128651250065504),(1246,576527830633791575),(1247,76473745668185918036304066),(1248,544988885588344857),(1249,576514084456497177),(1250,123615875086320927760302090),(1251,9187573055923462799573),(1252,106114684551325),(1253,9298276039462093471922),(1254,1040432681274515591),(1255,576529476142628893),(1256,8892393607397863071800),(1257,576527830633791543),(1258,8597223194669492920498),(1259,75264524642039040540418108),(1260,1058472918307438767),(1261,1139540462862344379),(1262,47832447049742),(1263,391856601981771793),(1264,576525630872313915),(1265,576529479699906667),(1267,4722911454162376318993),(1268,15772434634),(1269,576527830432489551),(1270,7158129430352400441490),(1271,132505111371936),(1272,576525631207882859),(1273,66498373094883523647758358),(1276,576525631207882811),(1277,684594426051551246),(1278,1121523865061171353),(1279,106115422879904),(1280,132504104689824),(1281,47830836387854),(1282,66524816048181),(1283,9187564043226314383554),(1284,9187577545772281372720),(1285,1094477525197996179),(1286,75264524642109967362801817),(1287,85217990074399),(1288,9187564043226314244290),(1289,132506923630768),(1290,139104395854000),(1291,103366643630131),(1292,66498742345056558871937164),(1293,9335169527061703000269),(1294,1117019160016011374),(1295,1085494518957547718),(1296,1085473625686147217),(1297,132506990485703),(1298,132506990485680),(1299,576522881220673615),(1300,1094504467595583690),(1301,1121502421899804825),(1302,136355549880529),(1303,8295777898883607280199393268129810),(1304,133606435250378),(1305,1040455772226904199),(1306,8929278044364891602974),(1307,1094504467595583677),(1308,127008761258150),(1309,15772180667),(1310,129205234262170),(1311,129205569806490),(1312,10133692430),(1313,1094477526137757862),(1314,9335137998015349522633),(1315,106115422945434),(1316,121509458231453),(1317,1085473625417711761),(1319,128655075172406),(1320,1121502422705299632),(1321,1044962122311057582),(1322,73146875099735434166681735),(1323,391845606865494045),(1324,10402127886),(1325,1089941486756020327),(1326,544988887064895505),(1327,1044962122311344322),(1328,55617339931265632287465607),(1329,1121515617918664857),(1330,75264524642100620440240272),(1331,139103993299146),(1332,1089974476467519658),(1333,5132063706622754324186389594112106),(1334,139104060407965),(1336,6494042137344879288351),(1337,139101174431920),(1338,846779546028163211),(1339,1139541005302095902),(1340,4612194984016132972623),(1341,102814874550411),(1342,76473745668182069678317762),(1343,1094478076094898330),(1344,76473745654662473696542925),(1345,119305602342992),(1346,139104597016753),(1347,770176012641493006),(1349,563003285641371677),(1350,544997683829071889),(1351,1058448728716075162),(1352,1094503917571096746),(1353,106114617417881),(1354,563012083009585200),(1355,576522879072960529),(1356,837769594638655542),(1358,139104127246514),(1359,43433863667738),(1360,576522879072960559),(1361,97318524026966),(1362,68727597441077),(1363,117269494144196338226946082),(1364,122105197422654854925770786),(1365,391843407305367569),(1366,1116958680366063631),(1367,139100771664029),(1369,792729752825897095),(1370,1121528814138876080),(1371,549504033108009025),(1372,1085463728873414798),(1373,1058449279075868826),(1375,1094503917571219669),(1376,132502896590990),(1377,11745411214),(1378,1085463728604979342),(1379,8966176092743431454914),(1380,73450582312183234219262006),(1381,103366643761299),(1382,139104395854013),(1383,824257146489102432),(1385,752161614132011022),(1386,1117025214578606255),(1387,8596759261230744076336),(1388,114912589840528),(1389,873796744135131270),(1390,8966135548799832473746),(1391,563012080190840849),(1392,1040432681274695830),(1393,752166012648308758),(1394,132506721845419),(1395,8523413684433464967302),(1396,1053944573828915243),(1397,1040450824424702118),(1398,139103052611612),(1399,8633639238577670455344),(1400,74960485185556819997106224),(1401,16980074653),(1402,76171514204269011489194167),(1403,6862837375892594237487),(1404,42041886288399768483003783533719724079),(1406,508942495712141337),(1407,4501487472134567903279),(1408,127008760782983),(1412,1116992771199787034),(1413,9335169497371264868506),(1414,6604483876370457780271),(1417,36876591452328371157786674),(1418,1121528814205796553),(1419,9335174031210683580598),(1420,563014832191553595),(1421,9664061455),(1422,4722875446807444717585),(1423,1139544862049665211),(1424,43433863667734),(1425,62128917250127),(1426,396364601467789343),(1427,129207784595643),(1428,1099011915513610422),(1429,102265051004955),(1430,1080966175620202523),(1431,9297861645066738270286),(1432,132506923581610),(1433,1080925489058996250),(1434,1058470169796755610),(1435,105557411618831),(1436,16644243545),(1437,7158183480145401471146),(1438,873801694353686703),(1439,1139547061408850107),(1440,1139547061408858300),(1441,8892204438074390962322),(1442,824256600088977543),(1443,1135043461848514738),(1444,7158178970498392998043),(1446,127008760971398),(1447,1094503917571063974),(1448,1035933472713662528),(1449,1094503917638443174),(1451,1139543759182545066),(1452,1139547061341700271),(1453,139103993348283),(1454,139103993348271),(1455,102816082509966),(1456,4169459600052776476686),(1457,4722929486154682310673),(1458,1139543212648366256),(1459,846779544618786955),(1460,1139547611231781052),(1461,1058470170803527855),(1462,1040455770549117063),(1463,1139544861982654658),(1464,96768768532615),(1465,576496490458243089),(1466,1139540461520175292),(1467,41874576552913639922248701828848861280),(1468,94016633790494),(1469,132506923581615),(1470,12550750365),(1471,75264635363083714307678358),(1472,12550791325),(1473,15906234534),(1474,101715094200350),(1475,139104126623791),(1476,134705611301043),(1477,1139516821147680944),(1478,67626475389008),(1479,66526963753040),(1480,53330676482096),(1481,1121528814205984944),(1482,7986896926),(1483,38690016989654674443591694),(1484,132506788487198),(1485,1094503917571219657),(1486,83569393999950),(1487,134704335896755),(1489,4612217503663067242555),(1490,139104597418171),(1491,1053925882802675799),(1492,1089954680358510679),(1493,139101174431919),(1494,96768768655499),(1495,1089973376754573478),(1496,106115221545120),(1497,106115221422237),(1498,106115154288793),(1499,129208119345182),(1500,129200267509790),(1501,127555698098265),(1502,58639839069350577686372486),(1503,6715317436811363737627),(1504,316946806270231601955834699823),(1505,1116992771736944750),(1506,55012581810496695578968118),(1508,4612235490020875821085),(1509,16308363294),(1510,977396031527518352),(1511,132506923163790),(1512,68727597850734),(1513,4612235521359776063517),(1514,66526963761232),(1515,8892393607397393309752),(1516,616559428347343398083524132912),(1517,9335137975472475209885),(1518,62126769504303),(1519,139103993028762),(1520,576523981604872279),(1521,9150454358104572559512),(1522,101713214709789),(1523,38689980154699027119857678),(1524,9150454358654328373400),(1525,702640713217220636),(1526,130303940485286),(1527,79171347423262),(1528,601696894284350887331099623488),(1529,189339822764403637757323851100844038630557553581613071),(1530,8596714223584733315110),(1531,1135033558256771143),(1532,1116992771199787055),(1533,101167351849095),(1534,7158129430351393734795),(1535,1117024664487215270),(1536,96218677125262),(1537,79172421288017),(1538,73148720008334385469538471),(1539,129758144053387),(1540,1135040155125456982),(1541,103366643802259),(1542,316949224121776235829457575950),(1543,626454485184778473095643725880),(1544,129204428857510),(1545,846779545692528779),(1546,465521978879489530049099808910),(1548,1085486821436424344),(1549,846779546229465235),(1551,68725718106141),(1552,1139547611231781051),(1553,4612194984014454849553),(1554,106115422945455),(1555,1089950282312196177),(1556,9298249016208954138736),(1557,103366643802266),(1558,8670843516337842946223),(1559,563012082338488349),(1560,106115422945440),(1561,9039963059142195110027),(1562,102816283967627),(1563,1121528812595069073),(1565,102815746990219),(1566,102816082436235),(1567,391843957598208031),(1568,1094478076094898346),(1569,139104060145819),(1570,129758144053403),(1571,9335169523210190807223),(1572,66526963695646),(1573,13087424542),(1575,133056611442766),(1576,869292045667369112),(1577,136903225057464),(1578,9298262511619103187123),(1579,102816284008587),(1580,824254950485901447),(1581,132502896591014),(1583,103915594236043),(1584,842270998262898835),(1585,842274297670353043),(1586,103915594268838),(1587,1139547061408465073),(1588,129207784317098),(1589,648580472037040158),(1590,1040432681274720431),(1591,7449468958),(1592,11677851678),(1593,56630687883294),(1594,576527279267217495),(1595,127001982623774),(1596,1135044011537268920),(1597,73145768047365542149734428),(1599,9187564043226314096814),(1600,132504104698040),(1601,139104395731128),(1602,4058499894839288782865),(1603,1139547611231748280),(1605,4243215040154167599151),(1606,1139544861982597307),(1607,139104932995265),(1609,9187582063123052830896),(1610,128655343706227),(1611,1089997561647743031),(1612,100065758928919),(1613,517946396499173398),(1614,549505682912428129),(1615,102264782405655),(1616,9150620988537844391975),(1617,4058639521273291857951),(1618,3800421135787424604191),(1619,1080943083996848216),(1620,265742616665235481),(1621,770176012641493030),(1622,1094503914685292727),(1623,36574359938862522055385113),(1624,9003105606937009897651),(1625,15906332826),(1626,576496490458308633),(1627,7449870383),(1628,355810761995763743),(1629,576527830432407599),(1630,576527830432350255),(1631,391856601981902879),(1632,121508652867762),(1633,25840603807761),(1634,6442901527),(1635,8855274910680699101198),(1636,16241319991),(1637,4612194984015730008111),(1638,576523981403381807),(1639,56826413437437686773571754),(1640,138555110088899),(1641,1099011913835569335),(1642,106115489857681),(1643,463918595744325646),(1644,130307631538351),(1646,1116976279062323280),(1647,47282154250255),(1649,576527830432489579),(1651,8744630492082187133098),(1652,123315045737123898500644930),(1653,576529479699882031),(1654,1139540460714811570),(1655,9335137998564434133168),(1656,129205234262155),(1657,76473524293741833975365777),(1658,1139547611231781042),(1660,127008760971407),(1661,16980074674),(1663,702630267856855126),(1664,8633652755975770062934),(1665,8633895939908206583822),(1667,1121530463808970936),(1668,9335174031210683621558),(1669,132504641470601),(1670,68723839295544),(1672,6715263431553349066839),(1673,702608824829468699),(1674,1121528813869990059),(1675,616567590700032047328494035089),(1676,133049162055739),(1677,37783433404501632085671978),(1678,126456052375695),(1679,134156727853234),(1681,977328953398583327),(1682,1121523315305423032),(1684,614073272030456605051399626783),(1686,47282154364943),(1689,6715047236228562149407),(1690,806192165813674015),(1691,129206375235754),(1693,133056611459195),(1694,133053121749079),(1695,702630266581557309),(1696,819707914578419743),(1697,8855491055974016057423),(1699,95662813470742),(1700,292187098531859826960205537327),(1701,5050622084345742329698705136279582),(1702,1080943083996848220),(1703,1139543212647907409),(1704,136905372786877),(1705,9335137998562622144683),(1706,702630267856855070),(1707,105564793733142),(1708,9187537013930425073817),(1709,1139543209896534170),(1710,133603213631642),(1711,139104395952315),(1712,16107036779),(1714,139104395739323),(1716,9334926302437738020929),(1717,1139547057717436570),(1718,9150404794861318774800),(1720,114905475383361),(1722,8929278044364891603022),(1723,6789226075718760652831),(1726,614091408353126369484686082135),(1727,36574359938868021761269782),(1728,72542633213047995821056064),(1729,1135012669683318840),(1731,139104395952285),(1736,123314123386407213708361757),(1737,837755297832624142),(1738,1089956879717294108),(1741,4722915969858242273327),(1742,16980467869),(1744,702604426782957590),(1746,1139446443141357598),(1747,32437673631758),(1748,355816809309659165),(1749,76473450479711500880322648),(1750,41209232242176460447727142556427214879),(1751,553976293230895118),(1753,9150287688076464742414),(1754,9334989346784066486350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0a1b5c1b3198d 0xb6415e82b913d2 0x2fcc11684ff06d6 0x56c41281ab0366) (w 0x7c03e809f028a 0x15c02a80750466 0x16c0098549006e 0x1d63678a6a80ab)) (q (w 0x1c7203ec5491379 0x914090409f9106 0x15440658124828b 0x3dc50281971552) (w 0x26c40cb812301f2 0x2bb429240cb84da 0x3520adc26704d6 0x6ac0cb878b051a))) (q (q (w 0x1b945c3815b0296 0x1b6435986e30196 0xd9c34486b10c72 0x32e009803708da) (w 0x52c48c850907b1 0x263448c40d58a92 0x3541de83890a92 0x3562a483930712)) (q (w 0xccc29284550d29 0x99c1ec8417076e 0xe240a5869b0a92 0x18cc342868f01aa) (w 0x9e40f684e282b7 0x18cc2a4886f0526 0x65e0d683890d1e 0x15d4209835d09bd)))) (q (q (q (w 0x105c195832d0916 0xe241128aa907b2 0xa5c0d585490726 0x6cc34a819703db) (w 0x1f5c34c80d502b6 0x18cc342868f0d12 0x36bc0a540d58a92 0x1ac2a4815b8a6a)) (q (w 0xf342294197806e 0x3c40a5826d0e56 0x2e5c19a85c70246 0x1ac2a48dad032e) (w 0x1d20a5c0370dc6 0x1cac29a84fd09fe 0x6cc0d585491746 0x1d601b81b10b8e))) (q (q (w 0x3e44e28ce907b1 0x65e2a487370246 0x12240cb84550e55 0x1d45cb832b0662) (w 0x52c0d581b30e46 0x1c2c32286e300d6 0xdc06a85490d9a 0x31c0a2853480eb)) (q (w 0x18e4358854900ce 0x2e44114813f17ce 0x18e4264854904d2 0xdc2a482990db2) (w 0x19c035815a80cf 0x19e2648549006e 0x36d20a2c4c91745 0x13fc37086dd11ca))))) (q (q (q (q (w 0x514372807d09fa 0x6ac35986df0b6e 0x30320a2c1b10366 0x1c920a5c06b0a92) (w 0x191c38686d103da 0x56e0d984c90a92 0xd741bc82d502bd 0xcb46c883c306b2)) (q (w 0x15cc2c7841707b2 0x89455485590aaa 0x6b40d983890992 0x152414b85490726) (w 0x1904679864282bf 0x65e31b85a90c7e 0x1b143608d4f07b9 0x1c1c6d58704835b))) (q (q (w 0x56c0cb81ad02be 0x1f427e84ff09f2 0x6cc0d881450296 0x1d41c480670356) (w 0x4c02a80cb01aa 0x152401b805700b6 0x16e0f88cb880ab 0x14c40cd824b0245)) (q (w 0x1b5c6628b2080cf 0x76c3f387a280eb 0x133c37c86ff139a 0x1e7203ec83f09a6) (w 0x1f448c80cb9ad2 0xdc03a86730466 0x15436b82670d76 0x1d602a87010dce)))) (q (q (q (w 0x1543738d41006d 0x1240728d7680fb 0x1b5c119883f020a 0x6544b640d5806e) (w 0x29843d181091aee 0x1b9c5b985bb01aa 0xdc36b8233107e 0x1aec02b807d0196)) (q (w 0x1d603a80550e02 0xda03ec0f11965 0x268400740cb997a 0x150c06540d58fce) (w 0x15437380750992 0x2b3c579870280eb 0xdc1308cbf0ce6 0xa0408286d70dce))) (q (q (w 0xda065c05500ea 0x16ea072c0551a66 0x35c26c836d043e 0x1c0c0f7863d0dee) (w 0x65206bc60104ee 0x7c3d181458212 0x6cc14d820f107e 0x111c37d414b8dfa)) (q (w 0x76c37f8b4109f6 0x57e54e8cec82b7 0x1c0c06b814b02b6 0x1804298852904ee) (w 0x13ec0bc86fa81af 0x76c08486ff04c6 0x20fc00f80d50f46 0x39406b83ab0d76)))))) (q (q (q (q (q (w 0x1ac294805500ae 0xa0c38140d7806e 0xdc1198d77159e 0x13dc49986fa81cb) (w 0x1c0c1d9825704b2 0x1c04141852f16ee 0x32c06b8d3301ca 0x15437380370dae)) (q (w 0x201c29a407580ea 0x35e3ce89188197 0x192a072c8071231 0x1aec06b80e50632) (w 0x1a3436b8d3300d6 0xdc02a86e700ea 0x345c2dd40d780ae 0x6ac0d981b10dfa))) (q (q (w 0xc6438140e58d76 0xa64135826d0c02 0x133c37c86ff01ca 0x35c29587cd09a6) (w 0x1a3436b8d330d76 0xdc02a86e700ea 0x33cc2dd40d780ae 0x6ac0d981b10dfa)) (q (w 0x1ac03340e58d76 0x1c0c07286d700cf 0x1bec27e86ff09f2 0x1d434680d709fe) (w 0x13c202ac055006e 0x274c380407598aa 0x3962a489ce81af 0x366a0a5ca5f1419)))) (q (q (q (w 0x184c0adc61d0a92 0x32ac13141978c3e 0x11b407285ed020a 0x188c0a3862d0c3a) (w 0x184c316819718ee 0x65e02a86110c2a 0x21c429281e51539 0x2da20d6c3a9020e)) (q (w 0x187a0f6c4b5174a 0x86c5c8415b82b6 0x13ec31441f18c56 0x18940ad81ed043f) (w 0x7c40d68bdf03e2 0x15430980550c22 0x1c006859282b7 0x65c0ad8614835b))) (q (q (w 0x33ac312415b80aa 0x3540ed8628832f 0x20fc30f861b099e 0x20430e41f18466) (w 0x186c06a881f0103 0x7c60f88233107e 0x7c43ec8549032d 0x41451e41978c5a)) (q (w 0xe2454585ed032e 0x7c430f862d0c56 0x149c47c86f283e3 0x8a60ed815e844b) (w 0x18941148ccd0c51 0x1622114c61f0a92 0x20fc024801f19e2 0x2f0430e401f8466))))) (q (q (q (q (w 0x10fc53b84470c4e 0x8a400f8cad1682 0x15430881f10a92 0x54c2bb401f80ae) (w 0x7c30a40498ada 0x18b200fc05502b6 0x187c26b854913c6 0x56e31284670c26)) (q (w 0x6cc31381ab1356 0x8a602a8c7083e3 0xb5420084130585 0x135c0158623028e) (w 0x20f4309422d8c3a 0x112c6228262848b 0x187c114824516f2 0x189c0f880550c5a))) (q (q (w 0x91602a86110366 0xe4223834116e9 0x189c2d381f1048a 0x6cc0d586150c36) (w 0x154308801f0362 0x1c9427b871883e3 0x92e1c484e4848b 0x3522134c5490436)) (q (w 0x13d4040427989ae 0x65c6568629099e 0x184430f86150c5a 0x18446d281f100aa) (w 0x17b200fc01f00aa 0x18b407280818502 0x65e19a8cd681cb 0x3920f8c5a71636)))) (q (q (q (w 0x8b431440e580aa 0x18b41148ab709ea 0x169c30f861309ae 0x6cc313815b0362) (w 0x185407280550c22 0x1b8a072c01f00aa 0x1bd20adc66f0436 0x135433842298f86)) (q (w 0xffa03fc07f0dd6 0x7c02a86111b4a 0x31dc4b340e581ca 0xa046aa8d4b103e) (w 0x394119862d04ce 0x39602a8611003e 0xe243168a8b0101 0x154072861f0c56))) (q (q (w 0x185400f8283003e 0xe045ec408180aa 0x189c0d984410962 0x18941408d5513ae) (w 0x133c31186290056 0x18b43ec8b8509a6 0x39629982670c3e 0x20ec37584cf0e25)) (q (w 0xa4e6ca85fe845b 0x15414180e50c21 0x15430a8081003e 0x31bc5d1862c803f) (w 0x13f409b86288103 0x146c4f085350c4a 0x152460740e58a92 0x4de30983890436))))))) (q (q (q (q (q (q (w 0x4a16cc4470f15 0x4de315823f026e 0x86c09b888f0bd9 0x184c04080e50c56) (w 0x7c02a86110a92 0x154040861081cb 0x186c18c4081803e 0x2da42238626826f)) (q (w 0x13f431286291542 0x17b41358ab713c2 0x4de11f8549026e 0x12c200cc3330031) (w 0x189c2238525076e 0x18741c485490032 0x1894314802b0c46 0x6cc16c86268683))) (q (q (w 0x13f431283410356 0x4dc3158ab709fe 0x154308861b18de 0x7c11f801300ae) (w 0x121a072c08101ca 0x62c08b4137831a 0x188c1ef827885b3 0x1874314802b162e)) (q (w 0x2adc27f84fd0c4a 0x8fc0098c6f0c26 0x1543088081003e 0x18941e7862884f3) (w 0x8cc55b84ff09fa 0x204637861b04f2 0x9e602a8611003e 0x6431381851355)))) (q (q (q (w 0xac311861d0a92 0x169a00cc6250c52 0x6cc0d8862719e6 0x189431480190356) (w 0x18ac55b84ff09fa 0x184430d8c6f04f2 0x204072801f00aa 0xae0bf84388033)) (q (w 0x20625083d70945 0x3965c98b690459 0x6c615e82b913d1 0x341c3138af91301) (w 0x186c2998549096a 0x1edc3ec8077170a 0x144421f875684f3 0x2e6468388c10956))) (q (q (w 0x188c5c287d90a5e 0xe5c313434189a6 0x9e4316826d0682 0x134c26786230c52) (w 0x15430885490026 0x6600c801f047e 0x7e36b846d1171 0x10e20a5c4190295)) (q (w 0x643104279831a 0x354404b401980aa 0x27743504055896a 0x193459b86170cd2) (w 0xedc1da43418032 0x20a429a435d85ee 0xdb652f85aa86d7 0x193423584cd13e1))))) (q (q (q (q (w 0x2cdc32643918032 0x193465d86a4872f 0x1a0c48f86ae877b 0x134c1de84ff09ee) (w 0xd041c886ab0d42 0x642b686a70d4a 0x193423589f08723 0x11ac48d43c3898e)) (q (w 0x23d41d88d6a878f 0x13fc27b86830d5e 0x15b41e186ab078e 0x1a9c1c886ad0682) (w 0xe4600c86a50c9a 0xccc21b844b0d51 0x11ac652832705ee 0x1a7c30b86a305aa))) (q (q (w 0xe5c35080190c9a 0xfac00c83910d4a 0x1a0c59f86ae872f 0x1e821e1c4fd09ea) (w 0x1a0c013883f136a 0xf3c1e3c6af09f2 0x11ac34e84d30a6a 0x6432686a10466)) (q (w 0x2e441743cf8682 0x1e2417780ec87a3 0xb3435484130ede 0x12ac25c898f09be) (w 0xf441bc834b0942 0xb54263869d0fa6 0x3b61c4869f0d4a 0xf4634f89270d49)))) (q (q (q (w 0xf4405c84030415 0x131c23580ed07be 0xe2434f86a505aa 0xe9c29240ed878e) (w 0xf5e21b802b078f 0x1e0c28f83a70875 0x1abc22784e30956 0xe2435284c709f2)) (q (w 0x21241d9826487ff 0x76c656840182de 0x3b410783ff0d06 0x131c3518057077a) (w 0xe441cb83cf0d5a 0x6432683410d4a 0x156a076c0190d42 0xc6634e823f0632))) (q (q (w 0x2cdc18c8d650d05 0x193434e80570c2e 0x1aa41a088070f3a 0x6435180ed0a8a) (w 0xc665f086aa81db 0xe4635086a71052 0x154209843f1b01 0x1a743518c871302)) (q (w 0x24440d58cb8872f 0x13cc20784b70282 0x1a7432684191a0e 0x1a7c1a0823301da) (w 0x29e21dec0190c2e 0x1a7c34e836d0826 0x4240b6826486db 0x1a0c0ed883f0f42)))))) (q (q (q (q (q (w 0x1aa41b683df1996 0xe441cb86af077a 0x1dc32686a305b6 0xd040768233139a) (w 0xdb600c86a70d3e 0x1aa402a83ed0295 0x1a8c1b6879d0a8a 0x15607680190d3a)) (q (w 0x81c56d82fd14cd 0x1f1c11989cd0416 0x299a1b6c69d00ee 0x1f1c1b680ef05f6) (w 0x208a077c0770d3a 0x1abc41486ab0fe2 0xe4659388f486db 0x1a0c27c8b9706d5))) (q (q (w 0xef435483330722 0x3bc357836d07ce 0x19343518617166e 0xb6c02a869f0d42) (w 0x273403b80570032 0xdae1a080ed0466 0x1541b580ef0f39 0x15c00c834101da)) (q (w 0x1a9c233831880ab 0x1a0c0ed8cfa80af 0x132402b853509fe 0x1ab440383410d42) (w 0x1934353846700aa 0x26f435040578032 0x154356880701df 0x1abc27b864d08ce)))) (q (q (q (w 0x15e00c86a700ae 0x1fb4065c8290195 0x15c1e1801900aa 0xc6600c80550d56) (w 0x3a1b5c4fd0d05 0x1324065436d83ba 0x6402a86ad0d42 0xf9c22783d680ab)) (q (w 0x13e41c886828197 0x6402a80cb0d5e 0x3b418c83e70682 0x133433b401980ae) (w 0x325c33e405589a2 0x15e41c805580aa 0x325434b84ff0e35 0x3b60be8a688197))) (q (q (w 0x32c13f83199716 0x188a1a0c01900ae 0x1bb21c8c61f03e2 0x7f21cbc6f109f6) (w 0x4431383bd819a 0x19ec0a3869503aa 0x335c37743c38a8a 0xa9c0968b1b1156)) (q (w 0x1c8438883c304fe 0x151402a8c8f0dbe 0x441de862a8787 0x1504404869903aa) (w 0xf3e58d819c877b 0xf5e5c581ab039a 0x20146508727077a 0x22dc00c85410786))))) (q (q (q (q (w 0xef61a08055006e 0x51c00f847502f5 0x7e64786fd0ce6 0xf3a1e1ccc503f9) (w 0x2e2c15381ab025a 0x51c00f868d04fe 0x7541e1401f8ce6 0x1a321e1c673028e)) (q (w 0x7c40283c307ae 0x19cc37f86f9028e 0x641a083bd0df6 0x7e02a8037116e) (w 0x15445b80cb0a69 0xef626e8b408683 0xa2425e43c384fe 0xd041ebc805079f))) (q (q (w 0x6400f82350786 0x1d044fe401f806e 0xf0e27d871e8683 0x278c39443ff89ea) (w 0xffc02b44038e36 0xdc45b8403003e 0xd0202bc01f00aa 0xd060a383e117ea)) (q (w 0x1a0438b87290e3e 0x8d402a88b70a76 0xd0437c43ff9002 0xffc37d86730dfe) (w 0x7c02b8801046a 0xdc45b801900aa 0x1560658838803f 0x15602a8d3d0021)))) (q (q (q (w 0xaa4153823518cd 0x2774376405784fe 0x31221a0c6790c4a 0xffe2d3862b066a) (w 0x100e69e84d10ce1 0x2c6c1a084fb0a6a 0x22dc00c8057025a 0x208a02ac055006e)) (q (w 0x22dc33c871f09a2 0xdc45b805513e2 0x32fc31440558806 0x1b8433e80370de2) (w 0x323c38e405580aa 0x94a1a0c71f0e32 0x58c0ea8949165a 0x8d4647867b0d2a))) (q (q (w 0x10be14584bc8807 0x3d4452889304a1 0x10bc085860d076a 0xc0028a1b05fe) (w 0x50451c8b4d0f8e 0x75400880cd03fa 0x1a6436788051106 0xdc20188030cfe)) (q (w 0x14ec1a0852b0a52 0x7c02a85450a82 0x1c92085c01907da 0x151436988010296) (w 0x323c39342518a76 0x1504128810b0e42 0x7c1f680190a8a 0x3d4129410b80aa)))))))) (q (q (q (q (q (q (q (w 0x2524300862105ff 0x7540b18529046a 0x10bc17f86008807 0x14a420188050c42) (w 0xbfe37f81d502c6 0x200429c814b0df9 0x1a3417f814b8e06 0x42c35d86fb0ce6)) (q (w 0x7c1f680370032 0x334408410b80aa 0x323c33d86270dde 0x2fe437942ff9636) (w 0x94402b812d05fe 0x15401b85450a82 0x641f6801f0216 0x9fc11a831880af))) (q (q (w 0x94425e880484a3 0x15c35d814b04fe 0xfb400f80550216 0x12d4040401f8032) (w 0x18946d4860680ab 0xa9a02bc6930dba 0x277430a410b8512 0x52e02b84ff0cce)) (q (w 0x94634484ff0db9 0x2c6c29a814b0021 0x4a41e687ac85ff 0x100e0668d7e8633) (w 0xdc217c7731059 0x1f7a21bc019191e 0x22ac21782351506 0x8d40854453825a)))) (q (q (q (w 0x10dc229842f08eb 0x10be00f80370032 0x10de34c84ff0e39 0x114e31284ff0c29) (w 0x33520a5cb1b0295 0xdc0a584b18512 0x4b40a544bf8632 0x10bc18c8011097e)) (q (w 0x201218cc0370032 0x200a217c80f08ea 0x11d634c860d1b4e 0x15401b8b1b0a82) (w 0xdc58d847480ab 0xa241e4887088eb 0x11d411a87df14c6 0x4a40968055057a))) (q (q (w 0x6418c8541085e 0xea44694055803e 0x9fc15487ad02fa 0x11542bd8d5e8633) (w 0xea44ed442f8392 0x2e2c23aca470312 0x137600c8055097f 0x1872283cc6b0c4d)) (q (w 0x32cc07881230722 0x22ac58d850b13b6 0x142628589da8723 0x142e13f8b1f1919) (w 0x10fc23b84e10e45 0x126c52984130a12 0x57c3b9850b0956 0x137410782350722))))) (q (q (q (q (w 0xc64096842f1156 0x9fc00f8037116e 0xaa21c8c01900aa 0x9fc0e4842f025a) (w 0x10bc0f68804885f 0x6402a827f0722 0x7245154055803e 0xe463d4801883db)) (q (w 0x1dcc416824b086d 0x63424384130022 0xe4410781c90552 0x92e01b801903da) (w 0xbfa217c4f90d25 0xa946a8807f116e 0x4b409482350392 0xbfe01b80190496))) (q (q (w 0xbfc26ec7770021 0x641258129025a 0x3d4489424b80aa 0x183c2e4862d05ff) (w 0x1b940f68129025a 0x92c29d88010d36 0x1a6a0f6c0550032 0x28aa125c4ff09ee)) (q (w 0x6411a82a7030a 0x151429d872489c3 0x142e5d980188a13 0x144608a83a9023d) (w 0x272c1d883a50235 0x144405980b103c2 0x2724285829d030e 0x142441c450b8032)))) (q (q (q (w 0x199c27f86788a23 0xdec1a5892a8a37 0x114c1c4851b019a 0x14461078511086e) (w 0x103c004856d15b9 0x6c0aa82db00f2 0x109c1a1808d0122 0x130c1b182c90596)) (q (w 0x5563b980110a22 0xb6e01b814b1071 0xaa4155818b02a9 0x1424008877305b6) (w 0x1dcc28582db038e 0x138400f80190022 0x55602a81ed0a12 0xb6e34a81630e31))) (q (q (w 0x142445b814b0a69 0x4b428480111a22 0x640f681550252 0x620a5c055006e) (w 0x8d415f41559402 0xd8e68086f483db 0x7b440084278ee6 0x640aa81c900c6)) (q (w 0x52c02a8037116e 0x7b611a8c3082ab 0x18b2270c777084d 0x1382285c62509ee) (w 0x71c0be8263020a 0x644ff81ed04f6 0x14240a58037116e 0x1bb20f6c05502aa)))))) (q (q (q (q (q (w 0x8a437785ff0a2a 0xd8c11a82a504ce 0x142421388b70a12 0x2bbc3774427916e) (w 0xd8c21381ab0452 0x4a409680631156 0x52c0aa850903da 0xdc45b801900aa)) (q (w 0x28ac40080d680ab 0x1843ba40d78ce6 0x6ac0e6814b8b76 0x1a3427f880f01ae) (w 0x188458d8da681af 0x556094812d0c02 0x1c0440284cb1059 0x1f54144818916d2))) (q (q (w 0x1bec346815509fe 0xfc426b86e683db 0x35c37e81ed0e06 0x22dc00c868d02aa) (w 0x1bec36b801f006e 0x16ea00fc0550ce6 0xaa40d581c7066e 0x1c0c50086fd04f6)) (q (w 0xdc45b80190632 0x7c02a86fb0dae 0x19cc6628124803f 0x4b458d80550c42) (w 0x7e01b8019003e 0x42a02ac0630dcd 0x89429a40d7845e 0x7c1178a7282ab)))) (q (q (q (w 0x7b600c81c90032 0x57218cc2890031 0x22ac18c82a50312 0x8bc06b812d03da) (w 0x1a5219bc01f0032 0x6ac19b85450eea 0x7b402b8319054a 0x252406b812d1636)) (q (w 0x6400f822f006e 0x7b60968a4a81af 0x185418ccb970a69 0xcde01b8aff0d16) (w 0x73c0c684890656 0x92c58d88b701ba 0x4a4152826700ae 0x7c11781ed0556))) (q (q (w 0xd8e06b80370032 0x109e1038405168d 0xcac21381cf066d 0x5540c68489090e) (w 0x99c01b88b7143a 0x35c02b83630496 0xaac58d82a50252 0x6400f822f03da)) (q (w 0x2c3406e4337806e 0x14ec40083410d36 0x99c19b85290a82 0x35c01b82ab054a) (w 0x6400f822f08de 0xcde1ff861c81bb 0x37600c81c901b9 0x7c117812d0f51))))) (q (q (q (q (w 0x2a5431343638032 0x2bdc34a43ff8c5a 0x2904105814110c6 0x36a213cb1b0a0e) (w 0x22ac21383ff1482 0x2ed402b88b71636 0xd8c00c801f045e 0x15e01b80d701ba)) (q (w 0x7c0e4822f057d 0x2b6a06bc0570032 0x9fc06a80d1028a 0x36c06ac22f107e) (w 0x2e2c0d588b70d86 0x9fc153812d1636 0x151418c40dd845e 0x23d40d6859909f6))) (q (q (w 0xaec00586b71896 0x22dc06880d5057a 0x4b458d88ab107e 0x374117827f054e) (w 0x6ac0968b1b01b6 0x22dc13f8b8b054e 0x6400f822f006e 0x1b5206ac0d700ae)) (q (w 0x36e37a85ff185e 0x15a06ec0630dde 0xa9a0d6c01904f6 0x35c06a81ad01ba) (w 0x7c117805704fa 0xbfc31040578032 0xaaa06ac1290c02 0x3542dd405580aa)))) (q (q (q (w 0x8bc155812d01ab 0x1a340e380d78dae 0x1a3406b81ab0296 0x7c36b86fb0032) (w 0x15206bc057006e 0x1ea202ac0191716 0x18a06ec019045e 0x15437380dd08ea)) (q (w 0x7c117805701ae 0x120438b401f8032 0x13e427e872919ae 0x1560c083350a6a) (w 0x16bc2fa8b630d35 0x1b8424086da80af 0x17f40f981d51136 0x1a2433786e50c3a))) (q (q (w 0x18a206bc1ab006e 0x364c30e40dd89fa 0x2140bf82a48297 0xbb442441818392) (w 0x15c34441ad8896 0x4b415081ac85db 0x14d402a84068543 0x2c6c06b801100ae)) (q (w 0x4a4096801f006e 0x4b40088d110032 0x60415082a50032 0x6400f8391025a) (w 0x183c6d3862c80ab 0x15429d80578d36 0x2c6c094801f0302 0x6401b8391025a))))))) (q (q (q (q (q (q (w 0x7c427e8bb880ab 0x14d206bc61d0c2a 0x6409680111a22 0x48c5df86668303) (w 0x2c6c09480d713ba 0x6040088037025a 0x244a06bc019003e 0x1b7c2e18627165a)) (q (w 0x15409480d70a8a 0x15600c8391025a 0x4a402a846d0295 0xdc1c8812d1636) (w 0x35434640558032 0x4b402a80d58dae 0x21202ac0190722 0x203c09682a30b1a))) (q (q (w 0x1f4206bc1b1088e 0x17b43158629183e 0x2144370414b8c5a 0xc920c0c66f1656) (w 0x60434441f180d6 0xbdc1f3814b03e2 0x212459888370656 0x2724225857d02fe)) (q (w 0x7341548267046a 0x13e43944181825a 0x13d434b41cd89fa 0xaa2150c1cd0d36) (w 0x9c40a54319835a 0x50a0a5c62d0bda 0x32720a5c14b1a52 0x199c34c83638996)))) (q (q (q (w 0x20dc56c8a290296 0x4a42258489144a 0xdc11a81810632 0x6400f805501ae) (w 0x28a40e682ec8297 0x1224512883715b2 0xc64094814b0896 0x35c11a88010302)) (q (w 0x6400f803700aa 0x1b820a5c0190392 0xa1c3fc85fd03ea 0x27740a1418182fe) (w 0x604154812d1636 0x1b9436d81c90896 0x11ac344866f0c3a 0x35c01b814b08da))) (q (q (w 0x50e00c801f00aa 0x1c0423684f913a5 0x1c0c36b86730d1a 0x7c06b88010286) (w 0x6402a8235006e 0xc2c017834281af 0x272a017c08d010e 0xd0c1f583af0592)) (q (w 0x244516830b081e 0x8c00d802503c2 0xbc0218079000a 0x6340c588490056) (w 0x7c09682a90512 0x6402a823501ae 0x3544028d4c8037 0xaa42278525076e))))) (q (q (q (q (w 0x8d406b801f0512 0xbe00d801900aa 0x7c433783630dc5 0x26243164143866e) (w 0x13e437287250b92 0xd9c455814305da 0xbfc2dd4143900a 0x1b5c34686210c02)) (q (w 0x212417b81430297 0x13720c0c037050e 0xaa4094814b100a 0x7c00d802f0302) (w 0x6402a823501ae 0xdc1b385348037 0xe9c1d9811a805f 0xb4c0c3829d0546))) (q (q (w 0x7c00d801900aa 0x7361d387ac8303 0x1c0c26584f9005d 0x50c339868d0e02) (w 0xb4c17b8181039a 0x201400d82a3038e 0x7c02a823501ae 0x20da00dc019006e)) (q (w 0x112c1d98a691522 0x8d413d8a3f02de 0x6400f81c9057e 0xecc169402f8036) (w 0x15613d82a5147e 0x35e00d8019003e 0x1bcc373854d0dd5 0x10fc03186ef0daa)))) (q (q (q (w 0xb4c548843b0552 0x29a41d483b3069a 0x8d413d8a3f02de 0x6c00c801f01ae) (w 0x6140d6401b805e 0x7c00d822f03da 0xc9430e402f8032 0x3a031c12d1156)) (q (w 0x35e10489a1019e 0x446105811115b5 0x2caa0a1cb1b0245 0xbdc0318143064a) (w 0xbc1b388ab1092 0xaac0968b1b0252 0x6c1178037030a 0x4b406a8019003e))) (q (q (w 0x6c11781850556 0x344c345402f8032 0x8bc0178c8080c7 0x44206ac0190036) (w 0x301c15c80d715a6 0xd9c0be818905a6 0x4b40d58b1b01aa 0xbc153890b054a)) (q (w 0x6c117801f006e 0x8bc00f80550032 0x335200cc0190036 0x24e4310401b84f6) (w 0xbe06c8522803f 0x15625a80d910e1 0x18a206ac1411909 0x1f64267823100aa)))))) (q (q (q (q (q (w 0x1a2202ac2890c3e 0x44606088c91b42 0x172c2ed8da90ba5 0x64c00c81110287) (w 0x1b540318a9e8223 0xa920c0c27f0222 0x6040d6c2a718a2 0x1c420c0c1930032)) (q (w 0x10542f041cd85aa 0x35d446489230bd2 0xfb421f8d7d17fe 0x14946af834d044a) (w 0x57c1d481ff03b6 0x64c00c81111616 0x4460c082310512 0x311c0ed839702a9))) (q (q (w 0x18c091415582be 0x44436a806b02aa 0x4460c082310512 0x1acc14481c90f15) (w 0x5561b38b8708da 0x76c0c0c21f0c49 0xa24118815f188e 0x114c22781f683db)) (q (w 0xa2402a853503da 0x1734118862b072a 0xa2400c81ac80ab 0x640aa811100aa) (w 0x4ac3d640558326 0x64c00c8b39194e 0xa2c1e6852508aa 0x5560958cd48223)))) (q (q (q (w 0x55422a81c9110d 0x4420d6c28b058a 0x1492088c0550462 0x22ac0ae41ed821e) (w 0x4ac14581ad0312 0x44414582a5054e 0x2324350405580aa 0x185c2ea869f0223)) (q (w 0x64c00c805502bb 0x6b60aa85a680ab 0x16e20f8c1550b45 0x7d636a894502aa) (w 0x7c20fbc8f10bd5 0xf7419a81ad1192 0x6b60c9801903ea 0x5540f8cb1b0249))) (q (q (w 0x6b430e85db0182 0x5560c9801903ea 0xf640d6ccff0de9 0x176c59588f283eb) (w 0x355446485ca843f 0x64c00c81f70782 0x1c7c2be872483ef 0x17f41e086e48517)) (q (w 0x7d41ec81f7053b 0x6459c815503ef 0x16e20aac2310326 0x168a151c6d5066a) (w 0x64c00c83351192 0xbb450185da85db 0x4ac15181930032 0x2ce41ee8bef054e))))) (q (q (q (q (w 0x4ac58d81930032 0x72437742ed854e 0xa8c1ee83db121a 0x72445542a38356) (w 0x22ac3fb431987ba 0x2eec0e4846d0826 0x6418c838b173a 0xbb415181ab0326)) (q (w 0x55415282a70256 0x1c941e086088547 0x50c464829c85db 0x355415a414387b2) (w 0xc66316861d0c4e 0xa9c15282a318a1 0x5560c9801902aa 0xa8e2f5838b0de9))) (q (q (w 0x7d2192cb9d165d 0x50e0c980190286 0x7d62e58c2f0bc9 0xe2c37781ad0569) (w 0x7a20fac2a303ea 0x12dc63d41e98f62 0xb340d683c106e2 0xcfc0f483db064e)) (q (w 0x7d42448a250656 0xc94236806b0546 0xe044d181930032 0x64155812f0286) (w 0x35544cb41438326 0xa1c0a1862d0632 0x50e0aa818d030a 0x64c00c8b3903ed)))) (q (q (q (w 0x5540a181e9850e 0x7a20a1c15504f6 0x50e0aa81430462 0x1c8a0aac38b0bc1) (w 0x1b6a0f4c6ef0992 0x176c37186df0e8a 0x64c00c815c83eb 0x10ba02ac0550286)) (q (w 0x13fc34a41438496 0x84433415d8e32 0x34ec1e1872883ef 0x92c0a1871e8633) (w 0x1a4427f870e8287 0x4840358b2a864b 0x4ac0eb4337824a 0xa1c027811c83af))) (q (q (w 0xcfe09583a2809f 0xd0e26284c70e25 0x17121b1c4cd0e4d 0x1c7a1c8c6e1066a) (w 0x1c521d1c69b02c6 0x258a1b1c34306c6 0x2bd421182c905e2 0x133438843c38462)) (q (w 0x133437043ff8e42 0x4f434544078db6 0x1bbc59186d4827b 0x10be1448570884f) (w 0x79e4b381e7175d 0x1bd223acd190d15 0xa4402a448189ea 0x1c3c26986ec89bb))))))))) (q (q (q (q (q (q (q (q (w 0x5241e08bea89c3 0x17941c586ee8a23 0x15365d386ec8a2b 0x154638884d30ddd) (w 0x155630284d30bfd 0x15662e9838b0d15 0x156e2e5838b0bfd 0x21c04682ef0069)) (q (w 0x171c03086e2806b 0x21e0f7873c80c3 0x4a046c10114f5 0x323c1e7410183ae) (w 0xbbe0538c1a83af 0x9a21e7c4c9109d 0x13fc57f42698996 0x15ce27c885e8ae3))) (q (q (w 0x6ba2bdc4cb10e5 0xfcc12041af88da 0xfce2a084e28483 0x25aa2bec46710c5) (w 0xf9c250458789ea 0xe4e2a083928b13 0x279a175c2eb1239 0x150c445458d8a86)) (q (w 0x165e1468bda8b1f 0x171a1a4c2c90691 0x188a2cdc5b90992 0xb5434445a198e6) (w 0x13f42d745a98d22 0x174a2f7c5c50b57 0x18ce2f3861189fa 0x1b9c31bca030bbd)))) (q (q (q (w 0x178c27f85d28c83 0x191e15d84a08c8b 0x1ad2325c8dd0d15 0xe3c2f1437f86fe) (w 0x764007465d8dda 0x1a2c1c4868c8d1f 0x1c4423486de8d17 0x28ec59d46d18e66)) (q (w 0x23fc304470782ea 0x11fa385c5e50c4e 0x1bb2386c14f1056 0x11a436b472f91da) (w 0x11a437247378df2 0xce68580328e7b 0x1a523a0c05f1405 0x1bd2385c6ef0e16))) (q (q (w 0x1ef23a6c7030712 0x13d43924753850e 0x13d439547578e42 0x6ec152475f8e4e) (w 0xaaa3b2c2870ec3 0x119436d4787845e 0x1cf639e87168f4b 0x185210fc21f0c39)) (q (w 0x13f434840dd81ba 0x1a3427e86fe8f5b 0x1ef627e86948f63 0x1c8c37783890df9) (w 0x1f4627e86988f87 0x346434547d58e4e 0x1f563d887d50712 0x19723ebc68b0d31))))) (q (q (q (q (w 0x192e325843709fe 0x1a3432ec4ff0df5 0x1f8e0dd847e8fb3 0x1d122b1c06d0ac5) (w 0x1a3c13047e78456 0x1fde08385988fdb 0x1b6a1e9c3d30d11 0x5dc492480f9646)) (q (w 0xf74239829a9023 0x1a9c27d86aa88e7 0x15b40cc80ca9047 0x20a627e8688904b) (w 0x2ae2239c4730a69 0x118c2cf482d80da 0x112c56a482f8b16 0x20e653a87ec906b))) (q (q (w 0x85228ec51d19dd 0x11a43444215954a 0x2d4434f483d8d22 0x1e963d2870e909b) (w 0x179a171c2e30de9 0x16a2427c5e309f6 0x1b72428cbf709f2 0x1e963d2846308d2)) (q (w 0x1a94341817b0d55 0x13e4372417b8d4e 0xa5c3a4824e90bb 0x217e0b381a88e93) (w 0x7ec043c0870191 0x16b456f86668193 0x1a6456f872283f7 0x112414d48638b8e)))) (q (q (q (w 0xaec0068adc90df 0x326c3444873857a 0x220e2f886689103 0x222e29f85370e49) (w 0x224e6b0845f0e31 0x1c8a45ac05f0b49 0x185a45cc5370a72 0x22ee31385a715be)) (q (w 0x21f2460c05f0b91 0x58c0d748d58442 0x1a7c23286a6835f 0xc4618889ae91af) (w 0x237634f84690d49 0xc3618682d30621 0x1b72472c1cf1139 0x184a476cd611126))) (q (q (w 0x1884283889b09ba 0x222c39545078c46 0x1b5c23286fa9117 0xeae1d58ae091e3) (w 0x189a47cc4471449 0x1aa2486c61d0666 0x19ca488c5450a92 0x1504371491b89aa)) (q (w 0x150437d491d8dae 0x8fc01b8163013e 0x1d763ae86a8923f 0x222a491cd3f0dc9) (w 0x544559488b9172 0x246e48d86f89173 0x249636b853b0dc9 0xa5c0d582671675)))))) (q (q (q (q (q (w 0x142406f87029257 0x142615a869481bf 0x1b5a495c92b0535 0x49430e41f583ea) (w 0x29fc0228c409263 0x22b645686e2808b 0x132e26584d10e4d 0x132c33e84c50cfd)) (q (w 0x1b8c232871c8997 0x1b94232871e89a3 0x3c01081a88e3f 0x3162499c1d9040a) (w 0x317c2b049358042 0x1c8464787288ac3 0xda4a3c5450a76 0x69401b494990be))) (q (q (w 0x191e15e86469297 0x21e64c80870c25 0x258e152827b03c1 0x18724b6c1c909b5) (w 0x25d636a866f187e 0x26360d18d1d0349 0x29a24c7ccdf0b71 0x17c66b499784fe)) (q (w 0x1c843708713184e 0x268631485c50de2 0xf724cbc167132d 0x14ac14d49a38a56) (w 0x26ce3c28696935f 0x83c0d5847f006d 0x26de14c8aa1052e 0x68c5a6816b07d9)))) (q (q (q (w 0x53c4dec1bd1172 0x4c24e2ccc90cfa 0xfb2045c08b00a6 0x34456d8b4d02ee) (w 0x53c40c8ae1040e 0x1b2c370806b006e 0x1641168cc90cfa 0x8cc1ba8629024a)) (q (w 0x149c664867d1752 0xdc36587e28a4f 0x8c437f852b09ba 0x8b4664867d0d56) (w 0x11fc11647e3844a 0x272e52086289393 0x19f24e7c333082d 0x27263658cc91392))) (q (q (w 0x273c1c08ad709e5 0x6ac299852b0666 0x1b8437f87e31392 0x171402f89ca93a7) (w 0x1b844e98721038a 0x8b24e4c6291392 0x332433e89c915c2 0x27164e2822c9393)) (q (w 0x2ea44e284450b89 0x19f437f82330de2 0x3922e2c9c91992 0x1c82072c1bf08aa) (w 0x8b2072c0e50b8a 0x215c07245c5829e 0x1f8c37f89c9041e 0x83c295887e81cb))))) (q (q (q (q (w 0x68a43fc7e31392 0x332433e81690b8a 0x76407e45c590fe 0x164c01181a281fb) (w 0x1a5c133816701fa 0x1e1414b81ab0c16 0x83c295829b1202 0x1f8c664867d1392)) (q (w 0x3f62e280e50e52 0x83c3f188570dfd 0x305434b45c59392 0x14ac14d87850356) (w 0x332433e89c9041e 0x3f407287290fc6 0x59c4d940fd8b8a 0x14ac072872901fa))) (q (q (w 0x8943f189c9041e 0xd6404d856e81cb 0x3f64d186fe8137 0xd660d589090459) (w 0x1c9c10a8a150e51 0x1b2438483d906b2 0x19843f1852b0c86 0x1b84198832b01ca)) (q (w 0x8560d586ff01fa 0x25400b803d0aa5 0x2c84091819d0336 0x11543948ce900d6) (w 0x14cc32186c90e12 0x1b8419880e50cc2 0x5e10a86ff01fa 0x9d411380190bcd)))) (q (q (q (w 0xa6407286430e12 0x33a43f1852b0536 0xa6413385250e52 0x1bfc29586c90e12) (w 0xcc400b83b70fc6 0x85437f80fd0dc2 0x18a437f852b07b2 0xf6045808e802f)) (q (w 0x5c045c5270de1 0x23e25d897c802f 0x2564c581891211 0x1bfc07e83330dc1) (w 0x1ca200bc0170e42 0x99c21f850f0a4a 0x22c00b40fd876e 0x22e0048bfc802f))) (q (q (w 0x1c9a0cdc2771541 0x179a0cec541128e 0x18a433080191192 0x25045be860a842b) (w 0x5d437f8ba904eb 0x5d429482748663 0x9d669d85030542 0x22942c98c330981)) (q (w 0x8cc2788755107e 0x1bc41c083890e4e 0xa84378833104ea 0x9d629485031a76) (w 0x1aaa198c233167d 0x12bc23f826710ee 0x204408483eb04c6 0xcc43aa883f0b26))))))) (q (q (q (q (q (q (w 0xcc60ba85290d96 0x23a41df83bb0ae9 0xcc42f380c105a2 0x157c37886290c16) (w 0x5c3648709155e 0x10a411f82750e52 0xea45ef427582ea 0x310a198c34d05a3)) (q (w 0xa0c59d82630312 0x1bfa1acc1670d96 0xd6418c86e104ea 0x113c60281a284eb) (w 0x9d415080cb02d6 0xb4c0c283c686b3 0xa841ac83bb889e 0x318213ac2750196))) (q (q (w 0x7fc62b435983b2 0x76c61a43bf8ac2 0x12be1c58b22878f 0x1a8a287c14f0821) (w 0x54c4bb452780aa 0x13a40df81e68abf 0x15be244898b090a 0x6fc01b84330ee9)) (q (w 0x15745ba8a250356 0x1a8c488869d0ade 0x201c3ce85210976 0x6fc00c44338d06) (w 0x2dd45128c53046e 0x874120456f8d3a 0x322c0bd85d50426 0xc340df80370032)))) (q (q (q (w 0x2c5435282cd0602 0x19a42b784891316 0x1aac31a869d0a06 0x149435189110a8a) (w 0x201c3ce85210976 0x10cc353417b8d06 0x2dd451283bb02f6 0x1e7435189110d3a)) (q (w 0x5ee403879d16d2 0x1a740bd83a91ab5 0x1e7429286a31222 0x75458986a682f7) (w 0x12d42ae86ab010a 0x14ac29484ab0976 0x244434e879d100e 0x34740d142138d46))) (q (q (w 0x13c411b80191582 0x7bc109851f0e6a 0x1a0c0c2817f0d3a 0x24446a886a50506) (w 0x1e740bd88070d46 0x289434e8b6e8427 0x5ec3518911030a 0x21a4353421d8f3a)) (q (w 0x1aac5d780850282 0x12ec25a84e90aba 0x104c1098669043a 0xa0c6a884870d4a) (w 0x14b4295817f030a 0x1a740bd86a31222 0xe7a042c8070f3a 0x21456642138032))))) (q (q (q (q (w 0x1e74351891102f6 0x2c540c28b74810b 0x1aec3ce88070912 0x2142a485470dfa) (w 0x180417f879a82f7 0x120c5ba85970506 0x1aec3ce8807083e 0x18840bd85470dfa)) (q (w 0x2142a485bb0dae 0x6fc00c8636843b 0x16ec02f821d090e 0x188437385470dfa) (w 0x157404285490dae 0x151c37e86bb0976 0x1524403879d02f6 0x61428e417b810a))) (q (q (w 0x1bf40bd85210a3e 0x2142a485470d76 0x1ac4a440858f3a 0x103c37c417b80b2) (w 0x1b9a10ec2cf05aa 0x115437e42419406 0x1e7404286a30a8e 0x10ce49685b085ff)) (q (w 0x21417f84551221 0x2b9456040858f3a 0x34941f542ff837e 0x147e20c850c8a3b) (w 0x1b0a224c4491105 0x14344bc456f8e8e 0x111c48745c58832 0x6fc39d86528c6b)))) (q (q (q (w 0x115461b8b930b6e 0x143404780850d3e 0x23e121820f0832 0x14d231bc0830a69) (w 0xa5c4114775810a 0x2dd23c2c20f010a 0x25a3cdc4470e8e 0x1e76278820f10f6)) (q (w 0x1e943e78b7b0ca5 0x1f8e0df8b3c8ca7 0xfac20386530a69 0x2232403c79d096a) (w 0x201c627885782de 0x1b8420389f90d12 0x1e7425a83eb0ca6 0x23e042808f0d3e))) (q (q (w 0x782203c7a50a69 0x2e944c0479d8506 0x21a64b286da900f 0x102a43dc1751255) (w 0x1a7a172c97905ca 0x754337415b82b6 0x23b41f386d08817 0x220e0b58c0090ff)) (q (w 0x21a2452c1bb034d 0x30449847338e66 0x8cc40c85db00b2 0x5ac13c48698c3a) (w 0x1d063a085ca84f3 0xda487c9eb0da9 0xa44042873b10f6 0x120c20281a28e77)))))) (q (q (q (q (q (w 0x68c2028a128907 0x242488c175037e 0x42048c6ef0396 0x3ec0084931820a) (w 0x252615a86d4928f 0x4524a3c9470031 0x44140812700a6 0xcac1998090822b)) (q (w 0x24601686d507b6 0x2140488b670f2d 0x14c08d83b7067e 0x251c49881150162) (w 0x4409386e70502 0x110461086f48123 0x16c4d74115887e 0x16e30f86710daa))) (q (q (w 0x110637683e70eb5 0x1f8a498c9490dcd 0x24224a3c29904ce 0x1bbc1ed832b037e) (w 0x1dcc03f852b1262 0x24c6373805b006e 0xdc29586b7128d 0x110202dc01100b6)) (q (w 0x8a40d68a95020a 0x14ac23d843f11b6 0x1b5419983b70a66 0x332403f80110ee6) (w 0x24c402d86ef0ce2 0x6ec59d405b8dce 0x1adc220c16704f6 0x45608a89609263)))) (q (q (q (w 0x2e4c043807d0241 0x1dcc03f81c90032 0x454377407d8022 0x14ac36a86e700fa) (w 0x19c466487730a66 0x24c402d86a10022 0x187c008805b0d42 0x5bc18782cc822b)) (q (w 0x24c435b8a53083a 0x12dc008805b0d42 0x1bb403f83e71652 0x1dcc3388cc9022a) (w 0x45611b84f280b7 0x2192187c1671255 0x1b43cb8779020e 0x6e42dc88b901f6))) (q (q (w 0x1a8402d81ab0d6e 0x1fc3388cc91262 0x35443f141b98022 0x1bba4a4c6b7128f) (w 0x1dcc03f89490372 0x2c8436a41b98022 0xafc11a8949810e 0x1a8430f87730356)) (q (w 0x6e401b805b0366 0x1f430f49778022 0x25f42778a63046e 0x60c22b825f0936) (w 0x1ffc63f8b931aa2 0x1fc35b89770dde 0x19c466484d50ee6 0x6e402d81ab0022))))) (q (q (q (q (w 0xa0c4f186f480b7 0x24c404286ed08b6 0x1f41f3827880fb 0x28da03ec01100b6) (w 0x13dc48241b9831a 0x241627b896a89ab 0x1a824b5c27f0dea 0x1bb44b580851542)) (q (w 0x1f432a84610372 0x1f6008805b04ce 0x24120dccc230da9 0x25ae32a846100b6) (w 0x1774338897f0c3d 0xa94131823501e2 0x1bd425a8a850f06 0x1f400886ed12d6))) (q (q (w 0x31a4274896292d7 0x2ca4529825f1596 0x444b583e702de 0x5bc137496b80fa) (w 0x118426a426f87ce 0x1f7c53180d889ab 0x25e625a86b712ef 0x25e45048a63046d)) (q (w 0x12d44388b69062e 0x9bc37684d50dea 0x25ac04286a10366 0x16c35b80110caa) (w 0x6e437a426f80fa 0x1fe40dccb690dda 0x6ac0de81890b72 0x30ac605816713da)))) (q (q (q (w 0x4435b807d04de 0x14fc02d853480fb 0x13dc22d807d0de6 0x42137c6f50dda) (w 0x5f45f144d59262 0x88444e81cf12a6 0x1bcc02d86710bba 0x25ae30f80190022)) (q (w 0x25aa4bcc4ab07e5 0x9be137807d09aa 0x13565ee8167006d 0x19524b5c6b71255) (w 0x13544b5897f97ba 0x1a8400886f30a7e 0x9be03e826f0f82 0x177226ac3e716b5))) (q (q (w 0x73c44e853f8032 0x187c26a83e7168e 0x9bc03e805b0ce2 0x88429f44d58022) (w 0x1f4379867109aa 0x6340c4870680fb 0x1f40ba87f909ab 0x24aa03ec01104de)) (q (w 0x1a8404281670f82 0x9be00886b70882 0x6242dc84390371 0x26340d58185037a) (w 0x1f4008816704de 0xb4c1d98c2a8373 0x6e4008856d030a 0x15b40ba898d00fa)))))))) (q (q (q (q (q (q (w 0x6e603e80110372 0x9be32a8d2d0c3d 0x14d229fca630fbd 0x6cc44d492b872e) (w 0x25ae32a86710d42 0x30c409689fb0c3d 0x9bc338801112d6 0x19c40a3826f119e)) (q (w 0x14d2137c65508c2 0x16c2c348cf85c6 0x1bac03e86f108c2 0x29a24b5c65504de) (w 0x25ac37a827f150e 0x11842dc898f036a 0x1bac008807d0caa 0x4b44a441b584de))) (q (q (w 0x195400881b51862 0x267c2ee41b58c3e 0x6cc33886e70032 0x6d632a81b50d42) (w 0x9be0da820f12fd 0x23324a4c12d0035 0x2524466c5b9131e 0x1bac0a380c908c2)) (q (w 0x195402d867100fa 0x9bc35081b5041e 0x74409249498022 0x8d41de41d1810e) (w 0x9fc0da894903a2 0x746008826f0d42 0x9be0c48b6914d1 0x23320e8c1d10c3d)))) (q (q (q (w 0x226a1dec461025a 0x6c0d5889b931e 0x6e32a83bd0552 0x1f6375807d119d) (w 0x118402d86710036 0x74437a85390caa 0x51c03e401b8022 0x16c338801b00fb)) (q (w 0x1bd429c865508c2 0x1f4338401b83a2 0x14e432a846100b6 0x6c06481d10dea) (w 0x6d4107805b0ce2 0x1a8200dc01104f6 0x6d4107801b17ba 0x6e4378401b8caa))) (q (q (w 0xbec3f5407d8036 0x147432c40c9889a 0x146427841b58872 0x5d40648a63036a) (w 0x1adc22f8535072e 0x123c042801b00b6 0x8642ee87c1041e 0x32600886a10ce2)) (q (w 0x6e6376839719c5 0x243a064c0c90da9 0x21402d80c905c6 0x21ea064c07d091e) (w 0x123c06481b90d6e 0x16c04286a100fa 0x1b9a03ec0110036 0x116c48240c98a8a))))) (q (q (q (q (w 0x6c498807c83a3 0x3240dc401b8022 0x3260ba888c80fb 0x1b9a0dcc5651256) (w 0x16c0dc43bd8a82 0x6c37780c90dda 0x14d20dcc3bd0022 0x21402d85198e5e)) (q (w 0x251c00d86ef191e 0x3241cb81b90de6 0x6c37780110d6e 0x1adc52f897c8193) (w 0x28420dcc6f30832 0x1bcc35b84eb104e 0x14e62b482428a3b 0x1bcc06481b90a3a))) (q (q (w 0x1a820dcc01b0dde 0x339c243451d95e2 0x70c2c786a08acb 0x6c37786710356) (w 0x159413d886a8ad3 0x16c35b85691676 0x136400d86ef0022 0x240229bc6f50a6e)) (q (w 0x15a626c86a10f82 0x6e460481670a6d 0x26320dcc0c90022 0x146229bc1670386) (w 0x214551898d02ea 0xb8c00d801100b6 0x2632064c1b90192 0x14dc064451982ce)))) (q (q (q (w 0x6e400d86ef0022 0x1bbc48883ea8193 0x4406483ed0036 0x5bc5ab80108193) (w 0xfb20dcc3ed0022 0x4413d8011101a 0x14e629c8d068a6f 0x16e22c7c21b1205)) (q (w 0x246048858d8b1a 0x214171895f0ca9 0x16c06481b90a6e 0x1bbc42b82e28373) (w 0x14d400881b90036 0x195436a846d00b6 0x1b54236892b0192 0x326064865500b6))) (q (q (w 0x1bca0dcc53b0dcd 0x6e437a8c8f077a 0x324042801b0dde 0x320c00c823a8193) (w 0x4413f86b70fc6 0xef600d86ef191e 0x1adc4e8855d0b19 0x12e432a86f30f82)) (q (w 0x115404b87e316d2 0x1bbc33886b70506 0x21400880c90036 0x360a1dec3bd0d42) (w 0x250437345378502 0x83c3e084f10702 0x6e414085ff0a6e 0x9ec00883bd0dea)))))) (q (q (q (q (q (w 0x33ac32a45378022 0x1cbe67586ec8b1b 0x9ec14085690bfd 0x6c00887ff0de6) (w 0x10923f5c3bd0dea 0x14dc1de84c30592 0x136a212c7eb07ee 0xb340c288490616)) (q (w 0x1bb4212841f096e 0x32400d86ef0d6e 0x6e402d8ceb0a6e 0x1462212c3bd0dea) (w 0x1bbc2128037037e 0x1fac1fb80110036 0x1adc3f18018884b 0x44212801b0dde))) (q (q (w 0x146621282a50476 0x14de1de85690de9 0x19c429b80910bfd 0x26409d40918d42) (w 0x2a9c2b38121113a 0x1ba464c8aa510de 0x16c11f86710c76 0x1bd40dc80c9091e)) (q (w 0x1a843798011077a 0x26630f85dd0f82 0x1bac37683e70fd1 0x26209dc46b08ce) (w 0xda048c6f30122 0x146404880998fc6 0x4400d86ef0d6e 0x25745944519884a)))) (q (q (q (w 0x136c18a81908a6f 0x12dc166816f0896 0x32402d85370d6e 0x107c21284130022) (w 0x19c40a3846b0dde 0x1cbc00d85190ffe 0xef437a81b900b6 0x6c37786b70132)) (q (w 0x257204cc4250022 0x340218ac14708d6 0x11ac0be83151662 0x19c43ff81bf0caa) (w 0xef437a81b900b6 0x6c37780990826 0x10962358750862b 0x6c37781c90121))) (q (q (w 0x1472048c3150132 0xc5404880370386 0x1bd40dc80990356 0x24600d86ef077a) (w 0x163404cc01b1545 0x16c1de86f50372 0xf9c52943158dda 0x26404880c90dd6)) (q (w 0x72c44d4315862a 0x6ac04c8655062a 0x26600d86ef0ce2 0x16c09d844b1a01) (w 0x441de86f50372 0x6c37784870192 0x159202dc0990122 0x26435b809102ce))))) (q (q (q (q (w 0x16c32a801b0dde 0xe1c2bc40118022 0x5f4154401b8706 0x24629d894080b7) (w 0x166204ccc8f0d01 0x20e456580c98212 0x1fda09dc14d0d8e 0x1b1c41c813b02e6)) (q (w 0x14d209dc283029a 0x2f9410441b9860a 0x1aa409d872504ae 0xc56140860904f6) (w 0x10e43ab83ff0371 0x21418a88d107d6 0x53c13d818d02fe 0x1b1c41c413b8276))) (q (q (w 0x3220dcc13b029a 0x6e60a681b90156 0xc5604282311115 0x4ec0b381b904bd) (w 0x15820dcc20b0277 0x1b1c22043bd8276 0x147658088188a33 0x13ec28e83ff0a69)) (q (w 0x1c8438c83ed11da 0x59c28c808510ce 0x4ec1de81d90b32 0x17e439d85c287ff) (w 0x1aa40dc820f07fe 0x1b1c0ec85990a32 0x4ec10683bd0276 0x59c632825e8277)))) (w 0x81c09d82030402 0x373 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1602473784304346536324238242103311),(8,1491030),(9,12886425686),(11,16241320050),(12,1425561),(13,123314123386405015691821122),(15,52782397055002),(19,1094477526137757831),(21,129758144512189),(23,9335174031757284933784),(25,1085464276884332678),(26,53198639705774138227523718),(27,1425454),(28,1139543212648169648),(30,62871226962402128585408648),(34,1094478076094898315),(35,129207784136843),(36,8634098644228005576842),(39,8117436673482283974795),(42,824229107063062575),(43,1135009371148746766),(45,106115489947808),(48,1116971880478531599),(49,837755298369495067),(51,4538254858941926596639),(58,623997043402050974995499638963),(59,1121523314298642585),(62,1089999760603881558),(63,15436529783),(64,1099011914909302966),(65,128658296397871),(66,1572993),(67,12215058455),(69,873795096478441611),(70,12550643851),(71,9335174030109896605774),(72,68725987016733),(74,136905372786896),(75,139104597450940),(76,9187564022332639903798),(77,16617236416925606785221221818539524102),(78,65289816507427531120648328),(79,9150639005139001606187),(84,116009685147786),(87,63475173277808086433841299),(94,1012654900665982928595003260938),(98,1062946280492335165),(100,8855279413732853203056),(101,133056611958907),(106,6161707942969434431505),(107,7158165463548002771082),(108,1121530462466408600),(109,1134992875588427862),(110,133053390217246),(111,16913399937),(112,100616455241785),(113,828762947153240211),(114,133052651987058),(118,1089974476467519665),(119,7084126252135101612096),(125,102816082436238),(126,1089933789302071357),(128,102265118662742),(133,139101174431904),(136,7083905543862556549145),(137,8855000148219322130479),(138,9187523502581048852632),(155,132506721951920),(156,8892326058356624605360),(157,8855279429127962280048),(158,128655343706198),(159,1819509228529057826),(161,138554170097787),(162,16980074635),(164,1134986279256858705),(165,102265051545696),(170,8486186877131357364311),(173,1116998272918601785),(174,1080992565912625264),(175,139100838912178),(178,1139532215182966941),(189,842264395085242383),(192,133056611442718),(202,139100771532939),(203,3800466176182080118798),(204,133605830877331),(205,4722929494949835956253),(206,1089977221353717857),(214,1134992874514653270),(215,3947959051882494025745),(216,1925315),(218,42041886285923588054942381645627850922),(220,72542449083417917943758960),(230,8855473044873370263623),(232,68727396507755),(233,136355885326525),(235,139104463233217),(243,8929260061856649109678),(244,136355548946544),(246,9335115454173991379099),(248,79167991570454),(249,562982392370028573),(250,9150666050924544901176),(251,8965959893569615552647),(253,56221765875510160302546998),(265,119311240331438),(266,1089966774986399823),(267,1135039059975954544),(270,8560036900521772703815),(271,837755302799138894),(274,16644980855),(276,138550679928951),(278,16242229367),(288,52778638712846),(289,1121528813870317752),(290,1135039063197180016),(291,7158165463547868733606),(293,138550948356203),(296,128655343706190),(301,8855256863844986380342),(302,1116976279062323292),(308,4464580493531110973495),(311,76473745415953549154984106),(314,1089971726882660466),(316,129207784415407),(318,869297544769020057),(325,9298095841595022508138),(329,133051376918556),(330,129758144315567),(334,1134992874514653262),(336,138554706968699),(337,1134990677303369817),(342,80273610948675),(346,62128917282895),(351,106115422945456),(353,132506923630737),(354,16980222109),(360,139103993307323),(361,15772238001),(363,544983389170819097),(364,8117418660733243310228),(365,8855491099955487432747),(366,15436669062),(367,8929066404872709161106),(369,138554706452566),(370,1044962122311278786),(372,75264155684704996470218931),(373,1135044011537080521),(374,9298239962829606887517),(375,103366643605651),(380,1486246156249423882),(383,132506721837198),(386,131957100691567),(390,132506923540685),(391,7158178969945482207288),(392,132505983885488),(394,1135039059909337217),(396,138554707361915),(402,1053968769125146726),(407,6493974576207536177288),(408,16980467899),(411,837755295752249366),(415,12953297041),(416,8633945489401927565418),(417,133056342990967),(419,16107839632),(420,14295900304),(422,139103993299131),(423,1522279351851835410),(426,133055135768722),(428,842273747041968275),(430,115459056443467),(432,8966153550553824026798),(433,136355684073591),(435,16107036719),(437,864793391291850816),(438,8965991418767879520390),(447,7919394838),(456,1089950282312065105),(457,66526963687497),(459,133056611442774),(464,16644776088),(465,9298212957725321977899),(469,69822218379288219287560252),(477,16980467889),(479,842274847426207883),(481,76171514204273412018806967),(483,1094477526070542475),(487,4722911482202070384665),(488,69520318709038622393761814),(489,133053390217294),(491,1139547061408505985),(497,1135007169910759478),(498,544999333096251417),(500,15704383574),(501,16242229475),(502,16242262243),(503,132504104689848),(504,563014832191529019),(505,4464643554371925901368),(506,13724918087124272185396),(508,8744747586220979339412),(512,129205301371058),(513,299617156619206834268322324511),(515,1053968765232824438),(517,819718359335002163),(518,133056611369071),(523,53332220182593),(530,463901001410535466),(531,131947905613910),(533,8375371309099063795754),(535,139104597401793),(536,9335174029561080512725),(537,7084198286085813690390),(539,1117021362931589240),(544,106665581437103),(545,132506654998729),(546,62128917250065),(548,1116998272919207993),(553,128655343706142),(569,316949526648496158049571446840),(570,133053390217302),(572,38690238422653799192395824),(575,8523269561548874842287),(576,138546720432214),(577,72846377854976078946623658),(599,508960090045931545),(600,139101174235281),(601,562985691509047322),(606,1139547061408899260),(607,139101174456504),(613,136355683680375),(616,136355146301551),(618,130307900006575),(621,9187564032779745771696),(622,869295341987176495),(624,128658296463466),(640,15053101678128404447290),(643,594280739212702174299252047886),(644,8855274878243764297786),(645,138554169581598),(646,15571148995),(647,1040455772025577647),(648,9297861653862831333457),(650,1080947480969617497),(653,1053944579600900150),(655,136905372786883),(659,864791742359535663),(668,9298280542513911357624),(670,101713214709819),(671,76473745663660875314561177),(677,14351864145614343323654),(678,128653061865561),(679,1747451634491129890),(680,131956831346800),(681,15089733908562725388294),(682,126454307151900),(683,1116958681439920143),(684,837753100084912186),(685,702645111263797276),(686,1085484072456175761),(687,1040455771018903687),(688,102816082608267),(689,1058442681200550027),(693,128657156300938),(694,15705358563),(695,15839289450),(696,481918149437308975),(697,4722929492202868924445),(698,14942313105852063088706),(699,124804368777350),(701,544983387358937113),(702,481917598876090382),(704,19608425380136932850978873927885439042),(705,436896998114123801),(707,563014832325795950),(708,1099011915513651410),(709,1035908187906162790),(711,66524816048183),(712,828762948562706567),(713,1089951383434608754),(715,1139543209896444061),(716,1080944184179867760),(717,136349106495504),(718,1116972981198831736),(719,1053922586415644778),(720,126449676247070),(724,1035930174715650106),(725,837748703783444496),(738,1121528813870399688),(759,1089973374069727248),(760,1116998270905163831),(765,1085497268072161446),(769,1139543212648169617),(776,837753101829955608),(791,8633652752127278039136),(793,1089973374606598168),(794,76473745654670720637665474),(795,8634112124787297796143),(800,83569326415886),(802,1053944577587634200),(803,16376553667),(805,9150639005137525235801),(809,1085493969200996430),(812,9335174027360312295618),(814,128651115626555),(818,76171181775508933567774767),(837,102262702284858),(839,7158178974346951868550),(872,16108011631),(899,1058449279075877039),(901,1080966175620530288),(902,1040432681274704047),(911,138554169589871),(918,783705507583754289),(920,508960089509019718),(921,8486078801736490475598),(922,121510599205058),(923,15435948128),(924,131956831797359),(926,138553901154415),(927,1094503917638443206),(928,47153715167025545888366609),(929,1080943081916342302),(930,4464621029226963206169),(931,15839617219),(932,453131393819600686969470279706),(933,119311240405195),(934,138546787590233),(935,1058448728514674830),(937,106114617442461),(938,828762948495417479),(940,103366643761179),(941,129207784399002),(942,8855301932278463569979),(943,1135043461780562040),(944,106115490054319),(945,563016478237351991),(946,106115221545117),(947,9596821530),(948,15436030071),(949,102816149790862),(950,16644882551),(951,1139543212648243401),(952,136351656632407),(953,16644489335),(954,105561304514670),(955,76171476923422913241817175),(956,8965991420966902775942),(957,36574359983911165934223398),(958,1062978716488294539),(959,132506923163787),(960,30238650343438),(961,16980541611),(962,8929278079553760092220),(963,869295345208918169),(964,1139543212648366288),(965,9335137998562622144688),(966,9187564043226314105007),(967,559606930624056423382736355374),(968,1139547611231568050),(969,851266649557827642),(970,1121530463808848073),(971,80273610948694),(972,106663165255814),(973,1139543212648104124),(974,1139514621788840082),(975,1134987379708313724),(976,864771402066083904),(977,80273610948704),(978,15705358447),(979,106115557163168),(980,12953518240),(981,130305081442464),(982,1035930177131929702),(983,1040432131049119914),(984,133053390217312),(985,138555109113975),(986,105565331054656),(987,12214788126),(988,819735405792378934),(989,96768768458891),(990,1080966173405634672),(991,139101174358176),(993,136355548889177),(994,1040432131183337622),(995,139103053611202),(996,136351656386614),(997,1116998272918749241),(998,16643973216),(999,15435948079),(1000,1116994970424639603),(1001,139103993348301),(1002,1117025760978100313),(1003,136351924822074),(1004,128655343706208),(1005,136351656632350),(1006,16107036702),(1007,1139547611231617208),(1008,103366643761291),(1009,1085474175442182319),(1010,1139516821147631770),(1011,4464621029226963279897),(1012,132506923581627),(1014,58639839069354975732777094),(1015,136351656632416),(1016,133053792837696),(1017,1085473625686343855),(1018,1139547611231699122),(1020,1094504467595583658),(1021,9298280537558256320614),(1022,1139547611231748312),(1023,1121524407836917846),(1024,16913465473),(1025,16644055070),(1026,16644964481),(1027,76473745668185915821408443),(1028,136351656714294),(1029,869282697335013422),(1031,1035890043548082264),(1032,129207784300683),(1033,131956831969391),(1034,131957099716638),(1035,1044962120432017583),(1036,1040432130981970062),(1037,15435948062),(1038,15704383518),(1039,1135007723424800798),(1040,1134992872366907451),(1041,1089999765570019392),(1042,8634112156677228879995),(1043,9298280542513911234761),(1044,102262836715598),(1045,15503745190),(1046,1085463728873414795),(1047,8634112134683976319087),(1048,15435948118),(1049,80273610948686),(1050,1117025214511497391),(1051,1117025214578606256),(1052,58639839069354977142194310),(1053,16241320039),(1054,126456320352314),(1055,842274297670213779),(1056,132505715417264),(1057,131957100232815),(1058,138550948356126),(1059,128654538301536),(1060,15772238013),(1061,4612231017210057261081),(1062,126456722677824),(1063,1089999762885664792),(1064,9298194943326745714759),(1065,37783433377478385054007338),(1066,38690238436167346182168605),(1068,129204428857486),(1069,797197610338566158),(1070,138546720129083),(1071,102816082608270),(1072,6567734513308464062525),(1073,74962256091011093334261825),(1074,12550815898),(1075,1094477526070509718),(1076,616563961856321683957622693966),(1078,1135043453391888414),(1080,1139547611231649980),(1081,133603750527158),(1082,563012080190840879),(1083,97315369525308),(1084,806209208243904534),(1085,71031550081329409496195128),(1086,69823804902845401987997718),(1087,133606770761839),(1088,6862706752261812838422),(1089,129204361502862),(1090,38690090871222504912248857),(1091,1085497266260017296),(1092,129207784038539),(1094,1139543212648317098),(1095,576496490391207965),(1096,517946396499173414),(1097,131957099716687),(1098,1139544862318485724),(1099,864757652734271518),(1100,1116999922856960055),(1102,4353683833214512390169),(1103,4353949547791953354774),(1104,79171280035855),(1105,12685009038),(1106,106114617491598),(1107,1085497268072218825),(1108,103912439291952),(1109,131951059804241),(1110,1135043461780512846),(1111,4685726898013906062843038862606392),(1112,78620920307743),(1113,1139544860908855483),(1114,5756032712776511356943),(1115,15704383535),(1116,1040428282691068039),(1117,8855301925682266202142),(1118,100065758928922),(1119,7084252354570109820987),(1120,9297807599670978142223),(1121,9298280542513307254996),(1122,134702188167317),(1123,133605831155925),(1124,391856601444900889),(1125,684627416971264024),(1128,1094477526070542490),(1129,106115422830746),(1130,69823804902845401920643094),(1131,128655746261056),(1132,9335137998014409965762),(1133,1139547611231781084),(1134,126456723005504),(1135,1094478076094660755),(1136,123616834470152191827386402),(1137,133605831123122),(1138,6604465833934066016281),(1139,67624327675960),(1140,553996086655246361),(1141,6715398548333900587023),(1142,16108044399),(1143,16980541660),(1144,15704383584),(1145,47830836396057),(1146,1094498968359362743),(1147,396364600662482975),(1148,1139543212648112304),(1149,563017031550353505),(1150,127007620407462),(1151,391845605254864921),(1152,68723839270941),(1153,66524816048184),(1155,508960089509019662),(1156,1121528813870252208),(1157,869298094524833945),(1158,131947905556510),(1161,43432789884945),(1162,32437673631766),(1163,316949224417041257691416559641),(1164,576527830432210991),(1165,126456051982432),(1166,16644055118),(1167,9150638998538911440939),(1168,9596821526),(1169,1134992873239355453),(1170,16912490574),(1171,4353895520541424082966),(1172,436896997308817433),(1174,43432789852177),(1175,85217989877785),(1177,480377259277109102104450097290),(1178,824254950485975175),(1179,132506990739645),(1180,47832447049754),(1181,139102986404011),(1182,837770698042949747),(1183,8596714223584733315142),(1185,576527830432407631),(1186,576514084523597841),(1187,9187564043224166654127),(1189,96768432914478),(1190,576529479699906619),(1191,103366643826845),(1192,114907555831900),(1193,1139516821147631786),(1194,139104596238397),(1195,9335174030111037694146),(1196,1121530462130856089),(1197,4722911482202070376473),(1198,8375353294700285845542),(1200,38689795687284131098124336),(1201,7121271974850895151250),(1202,576527829895536727),(1203,1035929081647349934),(1204,4353868498392762802201),(1206,9187564032779745771713),(1207,4612240027708249612344),(1208,1121502422705299616),(1209,1094490721619607746),(1210,100060793077810),(1211,626472924513779033954521202872),(1212,9039449596550288441400),(1213,1121528811319943351),(1214,1121530463808970968),(1216,9335174031210750476482),(1217,1121502422638190770),(1218,9298280542513844240568),(1219,139104933011676),(1220,508950193568473105),(1221,1121528814205984976),(1222,1035927981665935530),(1224,139104530301141),(1225,119305602343004),(1226,131956830978078),(1227,9335142478522279706799),(1228,4353900032388126924879),(1229,102816282828822),(1230,66524816048153),(1232,1090003066655211634),(1234,116560246309013),(1235,576527829895405623),(1236,132506923581645),(1237,139104395591710),(1238,132506923409578),(1240,68723839295536),(1242,1094503914618151051),(1243,69822624243674542282121276),(1244,1121529913046376658),(1245,128651250065504),(1246,1089998115162079377),(1247,76473745668185918036304066),(1248,544988885588344857),(1249,576514084456497177),(1251,9187573055923462799573),(1254,1040432681274515591),(1255,508960090113040449),(1258,8597223194669492920498),(1260,1058472918307438767),(1261,1139540462862344379),(1262,47832447049742),(1263,391856601981771793),(1268,15772434634),(1270,7158129430352400441490),(1271,132505111371936),(1272,576525631207882859),(1273,66498373094883523647758358),(1276,576525631207882811),(1278,1121523865061171353),(1280,132504104689824),(1281,47830836387854),(1283,9187564043226314383554),(1285,1094477525197996179),(1287,85217990074399),(1289,132506923630768),(1290,139104395854000),(1291,103366643630131),(1292,66498742345056558871937164),(1295,1085494518957547718),(1296,1085473625686147217),(1297,132506990485703),(1298,132506990485680),(1299,576522881220673615),(1301,1121502421899804825),(1303,8295777898883607280199393268129810),(1304,133606435250378),(1305,1040455772226904199),(1306,8929278044364891602974),(1308,127008761258150),(1311,129205569806490),(1312,10133692430),(1313,1094477526137757862),(1314,9335137998015349522633),(1315,106115422945434),(1316,121509458231453),(1319,128655075172406),(1320,1121502422705299632),(1321,1044962122311057582),(1322,73146875099735434166681735),(1323,391845606865494045),(1324,10402127886),(1325,1089941486756020327),(1326,544988887064895505),(1329,1121515617918664857),(1330,75264524642100620440240272),(1331,139103993299146),(1332,1089974476467519658),(1334,139104060407965),(1336,6494042137344879288351),(1342,76473745668182069678317762),(1343,1094478076094898330),(1344,76473745654662473696542925),(1346,139104597016753),(1349,563003285641371677),(1350,544997683829071889),(1351,1058448728716075162),(1352,1094503917571096746),(1353,106114617417881),(1355,576522879072960529),(1356,837769594638655542),(1365,391843407305367569),(1366,1116958680366063631),(1370,1121528814138876080),(1371,549504033108009025),(1373,1058449279075868826),(1375,1094503917571219669),(1376,132502896590990),(1377,11745411214),(1378,1085463728604979342),(1379,8966176092743431454914),(1380,73450582312183234219262006),(1382,139104395854013),(1386,1117025214578606255),(1388,114912589840528),(1390,8966135548799832473746),(1391,563012080190840849),(1392,1040432681274695830),(1393,752166012648308758),(1395,8523413684433464967302),(1396,1053944573828915243),(1397,1040450824424702118),(1401,16980074653),(1406,508942495712141337),(1408,127008760782983),(1412,1116992771199787034),(1418,1121528814205796553),(1420,563014832191553595),(1421,9664061455),(1422,4722875446807444717585),(1424,43433863667734),(1425,62128917250127),(1426,396364601467789343),(1428,1099011915513610422),(1429,102265051004955),(1430,1080966175620202523),(1432,132506923581610),(1433,1080925489058996250),(1434,1058470169796755610),(1435,105557411618831),(1436,16644243545),(1438,873801694353686703),(1439,1139547061408850107),(1440,1139547061408858300),(1441,8892204438074390962322),(1442,824256600088977543),(1443,1135043461848514738),(1444,7158178970498392998043),(1446,127008760971398),(1447,1094503917571063974),(1449,1094503917638443174),(1451,1139543759182545066),(1452,1139547061341700271),(1453,139103993348283),(1454,139103993348271),(1455,102816082509966),(1456,4169459600052776476686),(1458,1139543212648366256),(1460,1139547611231781052),(1461,1058470170803527855),(1462,1040455770549117063),(1464,96768768532615),(1468,94016633790494),(1469,132506923581615),(1470,12550750365),(1471,75264635363083714307678358),(1472,12550791325),(1473,15906234534),(1475,139104126623791),(1476,134705611301043),(1477,1139516821147680944),(1478,67626475389008),(1479,66526963753040),(1481,1121528814205984944),(1482,7986896926),(1485,1094503917571219657),(1486,83569393999950),(1487,134704335896755),(1490,139104597418171),(1491,1053925882802675799),(1493,139101174431919),(1494,96768768655499),(1495,1089973376754573478),(1496,106115221545120),(1499,129208119345182),(1502,58639839069350577686372486),(1505,1116992771736944750),(1506,55012581810496695578968118),(1508,4612235490020875821085),(1509,16308363294),(1510,977396031527518352),(1511,132506923163790),(1512,68727597850734),(1513,4612235521359776063517),(1514,66526963761232),(1515,8892393607397393309752),(1518,62126769504303),(1520,576523981604872279),(1524,9150454358654328373400),(1525,702640713217220636),(1526,130303940485286),(1528,601696894284350887331099623488),(1531,1135033558256771143),(1533,101167351849095),(1535,1117024664487215270),(1537,79172421288017),(1539,129758144053387),(1541,103366643802259),(1544,129204428857510),(1545,846779545692528779),(1548,1085486821436424344),(1554,106115422945455),(1556,9298249016208954138736),(1557,103366643802266),(1558,8670843516337842946223),(1559,563012082338488349),(1563,1121528812595069073),(1565,102815746990219),(1566,102816082436235),(1567,391843957598208031),(1568,1094478076094898346),(1575,133056611442766),(1576,869292045667369112),(1577,136903225057464),(1578,9298262511619103187123),(1579,102816284008587),(1581,132502896591014),(1585,842274297670353043),(1587,1139547061408465073),(1590,1040432681274720431),(1594,576527279267217495),(1596,1135044011537268920),(1599,9187564043226314096814),(1601,139104395731128),(1602,4058499894839288782865),(1603,1139547611231748280),(1607,139104932995265),(1609,9187582063123052830896),(1613,517946396499173398),(1614,549505682912428129),(1615,102264782405655),(1616,9150620988537844391975),(1617,4058639521273291857951),(1619,1080943083996848216),(1620,265742616665235481),(1622,1094503914685292727),(1623,36574359938862522055385113),(1624,9003105606937009897651),(1625,15906332826),(1626,576496490458308633),(1627,7449870383),(1632,121508652867762),(1633,25840603807761),(1634,6442901527),(1639,56826413437437686773571754),(1640,138555110088899),(1641,1099011913835569335),(1643,463918595744325646),(1644,130307631538351),(1646,1116976279062323280),(1658,1139547611231781042),(1660,127008760971407),(1665,8633895939908206583822),(1667,1121530463808970936),(1668,9335174031210683621558),(1670,68723839295544),(1674,1121528813869990059),(1677,37783433404501632085671978),(1679,134156727853234),(1681,977328953398583327),(1690,806192165813674015),(1691,129206375235754),(1697,8855491055974016057423),(1699,95662813470742),(1704,136905372786877),(1705,9335137998562622144683),(1706,702630267856855070),(1707,105564793733142),(1708,9187537013930425073817),(1710,133603213631642),(1711,139104395952315),(1714,139104395739323),(1718,9150404794861318774800),(1720,114905475383361),(1727,36574359938868021761269782),(1731,139104395952285),(1742,16980467869),(1747,32437673631758),(1753,9150287688076464742414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9940dc814d0191 0x1aa2064c13b06b2 0x6ac0dd80850532 0x99c06482050346) (w 0xfc49940c98276 0x97c13182050352 0x59c09d86c70192 0x21440a85348193)) (q (w 0x2141eb88008277 0x80e22a88368373 0x346a1dec4550f15 0x1e9c4b843d78a5e) (w 0x9ec66743ff8462 0x146661281bb02ce 0x1a52283c1250a0d 0x104c134451d9646))) (q (q (w 0x14de29488a884d3 0x3a22b2c2191139 0x256a03dc0eb00f6 0x50a074c5290926) (w 0x1cd409c40eb8efa 0x159e2a38a968273 0x5f40e38c1300e1 0x8415f8c2504f6)) (q (w 0x6145de40718402 0xfc005802108fe 0xb2417880748ad3 0x1d60ed8c790846) (w 0x8042b48c5b0402 0x15ba2b4c173040a 0x204c4178463088e 0x2144f845798b16)))) (q (q (q (w 0x17e65b586508b1b 0x2dac2c6c58d0b3d 0x20ec2c9857700f2 0x11ac2fc40798b16) (w 0x20ac2c58079105e 0x15dc10281db00e2 0x1c60ec800f0572 0x20bc235874f0ca1)) (q (w 0x6406940798b16 0x16322fcc1d908d7 0x1e42fc8b6b114a 0x814415858b1076) (w 0xae40ed85930aee 0x1c603881d9001e 0x164403cc17d1269 0x18822c6c20100e2))) (q (q (w 0x228428345938c82 0x1514310450789ba 0x141c0f886418c4e 0x4c20f8cc8f006e) (w 0x98c2928089021e 0xf40be8189030e 0x71c5c5403d8506 0x7b4097403d807a)) (q (w 0x291c5c587a90312 0x49451a40898506 0x21401b80831636 0x8b45ad803d0112) (w 0xbc42078c7907d6 0x2fec10280b903b6 0x314c2c68029003a 0x43e03880d10402))))) (q (q (q (q (w 0x1c645d38a270df5 0x1dd41cb8c4f09f6 0xf404480851342 0x1ce41f5822d16b6) (w 0x13cc62a841f083a 0x2fec0ed810f09e2 0x804629858d003a 0x7603880d10592)) (q (w 0x179c37888c90cc1 0x25ec313403d8c52 0x18844a180850a8a 0x76c11680b91642) (w 0x43c5908622821f 0x43e2c680370172 0x7b6310806b0b25 0x189c2f288c90ddd))) (q (q (w 0x10c41c089cf0a0f 0x289a218c7d3059a 0x15421887250546 0x23242f5405583da) (w 0x10c631686f503db 0x156218863500a9 0xe5c2c9c8c9109d 0x14a427a80550302)) (q (w 0x1c01e8037021e 0xfac068801d0b1a 0x18da01ec1db00e2 0x76c116803d189e) (w 0x2e2c0e381f080ab 0x2e4042897b01be 0x15602a858d0402 0x1b92087c4f511f5)))) (q (q (q (w 0x1b843e7810f16b6 0x76c11683eb0dae 0x163401b8055007a 0x2e2c0e38088807b) (w 0x2263e3834c80ab 0x43e3108b210dad 0x1b820f8c1ed0dc9 0xb8c0f884f5042a)) (q (w 0x36c3ff41f1903e 0x7c429a8017099e 0x37c5be8367021e 0x10640b780370112) (w 0xfdc208840f07da 0x76c2c6801d007a 0x34400382050172 0x168a00ec0710052))) (q (q (w 0x13d42f340298716 0x133c00b403d8bd6 0x1bfa044c53500e3 0x51400e40db8c5e) (w 0x8560b98c5a83e3 0x84a171ca6301a5 0xc0ec82e30596 0x107c10282150016)) (q (w 0x8040ed81f118f2 0x20c3ba42e3803a 0x1be442a8604881f 0x20ec00b86a50e2e) (w 0x25ec01b8085081e 0x12ac1f58b310632 0x5b41718c3b09e2 0x8540ed81f10a72)))))) (q (q (q (q (q (w 0x7c6102801d0402 0x20e2102c5150df9 0x7400580030212 0x206403a42e3806e) (w 0x5cc0f882010ad2 0x95c0ca4075803a 0xdc03a801d05c6 0x7400185f880eb)) (q (w 0x137200ec0750326 0x5b40c840758a8a 0x1b940cd869e8323 0x1bf20cac6df0bfa) (w 0x1be20cdc8ab1806 0x6cc23c41f194b6 0x80637a86ef0dda 0x11e0bc80471669))) (q (q (w 0xd6001804d0069 0x136105853902ad 0x21410782970a4d 0xc0268231006e) (w 0x98c13381db003a 0x1f82020c041007e 0xb8e0b68179830a 0x14402582570321)) (q (w 0xd41a28ad908ae 0x10417582e30262 0x8cc118808d02da 0x76c00e8003009a) (w 0x12240848cb2806b 0xd60b6803502f2 0x269427880e7073d 0x74099834918aa)))) (q (q (q (w 0x32cc019841f0912 0xfbc5a181bf18f2 0x20b410a808d03fe 0x7640ed803502e6) (w 0x2612019c00b0006 0x76c2b083bf029e 0x1c42098200806b 0x21447680710d42)) (q (w 0x21418c88ed0a6a 0x1060ed8c79006e 0xffc15f801918a1 0x31e420280470082) (w 0xc0ed81ff02ae 0x1060198035011a 0x199430b81110ba9 0x8c418a8037032a))) (q (q (w 0x104105820f0466 0x740198035011a 0x54c26e87a28067 0xcc105803701be) (w 0x8c400e897b0786 0xd628c81d903b6 0x1bfc3818cb717a1 0xdc40084dd0e02)) (q (w 0xd628c81db006a 0x173c32f89170cb5 0xd8c00c86630cae 0x10426e80da8083) (w 0xfb44218bff06c6 0x7fc1188b3f0372 0x76c0eb8519041e 0xd428c801900aa))))) (q (q (q (q (w 0x1060ba8438806b 0x57a023c0351305 0x14d2025c03504f6 0x12c38184f70f9a) (w 0x5bc26e88470df6 0x11c28c827b04be 0x12c4004035806a 0x146401b8047006a)) (q (w 0x2ce42a083d8806b 0x14941db8bab045e 0x12e1d284a0808f 0x3272023c289008d) (w 0x13618283430196 0x238c28b80b5009d 0x24045804d0946 0x113c2b684550016))) (q (q (w 0x1cc3df81bb025e 0x1360dd8183034a 0x150441287690a69 0x1d142cc4051860a) (w 0x1b4028858b1196 0x7fc0a681a5009a 0x113c0c1820f045e 0x6ec5c1845519b2)) (q (w 0x11e01a80471756 0x13602c833f1b65 0x1342e3833d19b9 0x201439181a50c56) (w 0xd434c84550306 0x11c5d5822f0376 0xedc40283d8809b 0xa2402685251672)))) (q (q (q (w 0x1343c58bab045e 0x11c36781bb0512 0x1bcc47f85e8808f 0x4b43c3404d8c56) (w 0x244c2e381c1009a 0x136371862b01ea 0x4a42e38b391289 0x13430687530256)) (q (w 0x200401a86990dc6 0x8bc12e404d808e 0x33443b4847f00a3 0x1560dd84c501ca) (w 0x11c4008c750099 0x20c427c8c9c811b 0x13402a808d0dea 0xf6202ac0471002))) (q (q (w 0x11c40080550fae 0x1441234055806a 0x200402a814f1056 0xed2028c0470376) (w 0x129405284c30ad6 0x1561a981dd041a 0x91c1078025115d 0x26f2046c14f1056)) (q (w 0x234007807300aa 0x5ac4158bad076e 0x53c45281bb0346 0x6ec123822f1672) (w 0x166a02ac14f1056 0x6b419f86d5128a 0x8bc59c80550992 0x6ec0a7882b048e))))))) (q (q (q (q (q (q (w 0x11444b983b480ab 0x22c3be804305ea 0xc603983470062 0x1792046cb230e15) (w 0x23414e40b59406 0x2ce41d08031067e 0x10841f582bd076e 0x68c0a682dd106a)) (q (w 0x1540dd856d02d6 0x11c400804d00a2 0x1df40394031806a 0xaac152812d031a) (w 0x68c0a68031045e 0x1540dd856d02d6 0x11c400804d00a2 0x6b409687768063))) (q (q (w 0x6ec11787650556 0x39641b8ca681b7 0xd941aa40e79002 0x7fc0978b47009e) (w 0x39c0c682a50552 0x2eb40458043076a 0xedc0dd800b0012 0x13e023880101b6)) (q (w 0x1cc0a68b8301c9 0x36c59c81bb009e 0x13402880550062 0x232018c0471002) (w 0x6b414e838901b6 0xd4023804d00a2 0x53c41a8805067e 0x13e0dd816b0346)))) (q (q (q (w 0x131c3bd82d50dcd 0x1c0436b86f90dfa 0x53c41a86d1009e 0x6ec0b581a30282) (w 0x2360a18406809f 0x5ac0d2804f0061 0x1543b481bb011a 0xd4023880100a2)) (q (w 0xdc41934031809a 0x8141998b9c808f 0xcac244890c809b 0x6340dd8da707b6) (w 0xf0429d88a300b2 0x1cc07588fa809f 0x18c64f84d3025a 0x185441e8123024a))) (q (q (w 0x6ec155804f0d22 0x228c02c8057031a 0x14d2027cbab0eca 0x17f427c84690aaa) (w 0x14ec02785f50c0a 0x1d94451805900ae 0x5fc0d1814f1756 0xd41188a510b22)) (q (w 0x369a018c0310376 0x1804310804f80b2 0x29443b280519146 0xc434681bb0462) (w 0x1441524055806a 0xd434681bb0eca 0x23fc37340518062 0x367437d40578d1a))))) (q (q (q (q (w 0x14d427c84ff0e06 0x117431080570c02 0x1c0434686f9098e 0x90431040578bbe) (w 0x15c0a788a500b2 0x1bf4028822f0bbe 0x15401a8031100a 0x1cdc4ec88f080a3)) (q (w 0x18e14483bc80af 0x1f3402b85351002 0x14401886bb0376 0x18c381405580aa) (w 0x1a34028805509f2 0xd40dd80310d76 0x14649686d68063 0x15634884f90e2d))) (q (q (w 0x1b9c06080510b75 0xc400c85df0c42 0xa240f9870280a3 0x71c19f82a50c02) (w 0x1a34118862100a2 0x1cb46424051806a 0x180202bc4610b76 0xdc02b833f122a)) (q (w 0xc437e80350d1a 0x82405c82070282 0x18841188051039e 0x73c5e4862080a3) (w 0x354427c860112ce 0x320c1528703050e 0xd434680510392 0x1b92028c2310062)))) (q (q (q (w 0x14ec00c8c830862 0xc401b805109ba 0x3545d740578462 0x6240e38b690b86) (w 0x37c1448a510356 0x1374296807500ae 0xd4018803700a2 0x1d431340d58462)) (q (w 0x35402b8031006e 0x200c26e405180a2 0x1ac12040578c42 0x1d600c85df0dae) (w 0x15c40284dd006e 0x356018803700a2 0xdc028807500ad 0x72403140578062))) (q (q (w 0x150406a86cf1002 0xc401b805709ba 0x1504346403180a2 0x2492028c09f123e) (w 0x18b202bc91d191e 0x188464780638a76 0x341c1cc823680eb 0x27e61b84b7138e)) (q (w 0x53c5a68b011585 0x36e28f86c681ab 0x341c12183691831 0x39e47f85a481cb) (w 0x93a075c4b51509 0x741054111965a 0x4ae01181f68253 0x4be1ac817f05dd)))))) (q (q (q (q (q (w 0x4c614b81210c2d 0x3c2bb82bb11e9 0x6020b6c2ef02af 0xdc62780190b26) (w 0x254422a8b1482f3 0x1b2c3e383b70a52 0x32c6af83190dfe 0x357c06541918632)) (q (w 0xa0c29141958632 0x14a463a83968373 0x1bfc1db81910e4e 0x5e41cb4191832a) (w 0x6560c18b5682f3 0x2f720fbc1511471 0x1b2c22040e181c2 0x19f40668d470196))) (q (q (w 0xe5c62780cb006a 0xc2423b42018302 0x13cc47084130036 0x14c4294820f0422) (w 0x14a41ed830f0702 0x1c2436486430196 0x2e341c487270d96 0x208c0bc82750cfa)) (q (w 0x64439083330402 0x6e37f8397189e 0x1c9c27980fd0f09 0x11ec1c083890826) (w 0x6c1ed83dd08fa 0xe5c37f83330402 0x14a40c88721189e 0xedc6a1401b8a62)))) (q (q (q (w 0x170207ec523012e 0xcd420f848d0396 0xad41ed87190656 0x1b0c1db87c70a2e) (w 0x11544b0871882f3 0x3f40bc8525087e 0x14c429482830df6 0x6c27d80cb0632)) (q (w 0x1bec1db8c7481fb 0x13ec18c85290a46 0x71424541798036 0x17042f180190323) (w 0xcd411584130e32 0x138c26f832b0666 0x14bc294838907ba 0x12ac00d84fb0e3a))) (q (q (w 0x13ec38e81790df6 0x3f607e85370036 0x17040e08a51132d 0x13ec035805f006e) (w 0x32c18c827f0036 0x5e40188d0282f3 0x6c27d80fd0d4e 0x84413988e682f3)) (q (w 0x24c000854b0a9e 0x24e4078826103ca 0x6dc4ee806500d2 0x32c11f89971046) (w 0x1c64360863f0e0a 0x13ec33c831902f2 0x19e40668d470036 0x2cf2000c01b09f6))))) (q (q (q (q (w 0x32c00d84fb0d86 0x294441181b3006e 0x5e438c81ab0002 0x81a000c01b09f6) (w 0xa0c18c40698252 0x65418c40938196 0x354c00041298196 0x14941d48b4104c6)) (q (w 0x32c18c812902f3 0xe5c62780930d86 0x4a600d84fb0302 0x24c36181790631) (w 0x13ec0658397189e 0xda0bcc1810036 0x3f463381b3167a 0x1b0c18c87190002))) (q (q (w 0x208c1cb8c4f0126 0x13ec0658129006a 0xc6422a81810036 0x964432400182f2) (w 0x24e0e983b48037 0x83c473827b0d4d 0x424083859f004e 0x400d88d104ce)) (q (w 0x6c0b38c408037 0x24bc2f140cb8002 0x5b431280d10dda 0x3f6000804514fe) (w 0x14c40cf806b0db9 0x3f4433814102c2 0x6c06580371882 0x5b200dc6250002)))) (q (q (q (w 0x4bc2bb4045808a 0x32e00080a911ea 0x32c0b9800908d5 0x401382091486) (w 0x290c10480cb078e 0x1e82065c001004e 0x4243cf827f052e 0x4c207ec2670a52)) (q (w 0x4a6133820f04fe 0x142c37a88f30bd5 0x13dc2948129025f 0x3f406880cb0036) (w 0x3104468835901e2 0x83c00d84f70002 0x4ba07ec0b90196 0x3c4068801b09ee))) (q (q (w 0x32c01a823c8253 0x60c5b4403581a2 0x412c8129006a 0x34a01ac86501fa) (w 0x5fc02240cb86a6 0xd600080fd006a 0x54c2b683b111e9 0x1b4c0848107001e)) (q (w 0x3574433801b09ee 0xfca00dc001006a 0x24ec62040fd8712 0x12447a83ad0506) (w 0x219c6ae8109020e 0x6e00d8001006a 0xd634184ff0d4d 0x4c1c4865d0fad)))))))) (q (q (q (q (q (q (q (w 0x14bc1bd404989b2 0x10da097c0c10253 0x129425584b509c6 0x14bc294812f0696) (w 0x6c22981430002 0x6c32280130263 0x10743e3416d841e 0xaf42b688ef02e7)) (q (w 0x192c3fa84b50ffa 0x4018816d0702 0x15b20b6c01b0286 0x5e664387f513aa) (w 0x5b400d81430002 0x192c115813082db 0xd421b8645027a 0x4c600d816d0062))) (q (q (w 0x50c000823302f1 0x620b6c1310036 0x13fc2e0417998da 0x24840d441818b5e) (w 0x2e4067800f02d2 0x640a787c5168a 0x4c422982bd0ada 0x1f1419241698036)) (q (w 0xdec1bc80b905aa 0x64018804904a2 0x5b421b81310a5e 0x5a409e84a90696) (w 0x181a00dc01b0002 0x253a098c5f509fe 0x13dc3cf4169850a 0x674042416d8b3e)))) (q (q (q (w 0x6760188084832b 0x23a0d9c4b50941 0x15c042408f991e 0x22e005808a80af) (w 0x15e20dbc46d1945 0x6742934201800e 0x81e22f8b60833b 0x102105c6530da1)) (q (w 0x147c4a3404189aa 0x84629d8512841b 0x250a10ac50d05c9 0x147c04f422f89a6) (w 0x8c62a389b6813f 0x11ca04dc2b30135 0x150c29a42418a92 0x9660ba81a484af))) (q (q (w 0x281a100c00b0401 0x24e4008425d8a3e 0x6c33c82618036 0x984340427381e2) (w 0x3c400d827309ee 0x9ce1f1867884c3 0x98613088650285 0xa1629785291109)) (q (w 0x1caa16ec9bb0e05 0x142a171c71d09ee 0xe24094426184c2 0x9844c3800085cb) (w 0x1294110897885df 0x146c000852f086e 0xbd61a5838b0036 0xbbc43983c90a7d))))) (q (q (q (q (w 0x98400d8001046a 0x12ac3d58520860b 0x2c92184c3f30512 0x114c00d851b05ea) (w 0x14bc18442f589b2 0xc2610787d904c2 0x414480eb0551 0x10dc1c48308861f)) (q (w 0xc263ec8261061e 0x12d4177830501b1 0x42a182c2610002 0x254a085c2610612) (w 0x984085827f00b6 0x98413f8cc08217 0xc240c189da8613 0x2c22184c26112a6))) (q (q (w 0x12ac68f430f81fa 0x4297843701fa 0xc5610783090fb2 0x418a84b51a3d) (w 0x31d421b431584c2 0xedc3ec8315060a 0x942182c3090a52 0x4b40c080cd125a)) (q (w 0x10dc1c482f4862b 0xbbe184830505de 0x1912094c0cd0251 0x146c08582ef062a) (w 0x1f6418484530036 0xe3c097410b8612 0xd2c17287d8825f 0x6c28d8453019a)))) (q (q (q (w 0x138c085804885cb 0x86c17284a50956 0xd4000852f0a52 0x42e00d851b0216) (w 0x4a41c089bf0ff9 0x21cc252856d0696 0x42c21b87f5096a 0x6c000851b08a6)) (q (w 0x283c615410b84c2 0x148c18b8b688253 0x12d420e8283059a 0x984141810a85cb) (w 0x42e130810b02be 0x184a130c33317a9 0x2c8c33942ef912e 0x3c43b342f58cf6))) (q (q (w 0xc260358780860b 0x6e00d810b0021 0x1640358859006d 0x6ec45182a8862b) (w 0xc66460862c862f 0xa8a19ec4131639 0x1a321a1c3dd11f6 0x187a1a2c70309f2)) (q (w 0x1b0a1a3c62309a6 0x259c0e786870ae2 0x6bc36d4355806e 0x138426986910b7e) (w 0xd542ae80130a6a 0x2cc40ce81430106 0x99c0428b89096e 0x6340c2848902fe)))))) (q (q (q (q (q (w 0x35444b381e7006e 0x231c10941af8062 0x25941ee86f886ab 0x21441fe43598f9e) (w 0x1f3c1ac852f00aa 0x15b421d8ad90202 0xcac042835507be 0x5fc1c080370062)) (q (w 0x6340c284890826 0xc46a881e7051e 0x40620f81af09e2 0xd0a0d7c00103e1) (w 0x21404181af045a 0x6401b80010062 0xfac3f48d5106c2 0x1224195810106c2))) (q (q (w 0x20e6a8818d030a 0x20e041818d126d 0x321c46d864712ad 0x20c14181e7096a) (w 0x4e2041c18d1aa2 0x12d43ef88db0c8e 0x1e3c20b86f88203 0x23401881ef09a6)) (q (w 0x1d2c21d856d0026 0x13642378031010a 0xcac0c9817f1aa2 0x6340c284890702) (w 0x1294036836c811b 0x191c046835f0692 0x61424384e70912 0x335c419408d831a)))) (q (q (q (w 0x53404641398b16 0x4040bf8ac10346 0x2360c2818d0106 0x406006855d00e5) (w 0x40400781390d6d 0x13c425b832b00b2 0x335c3114101829a 0x82405c81250c3a)) (q (w 0xc4400983b5173e 0x2c0458043059a 0x23427884b70202 0x68c5128d510062) (w 0xcac0bf8ac100b2 0x6140c680830912 0x15dc05488f48117 0x76c631820918ae))) (q (q (w 0x5fc0d1814d0116 0x1dd2041c083030a 0x8b401880830002 0x35443d280831aa2) (w 0x63404183eb0872 0x14d2041cd5102fe 0x22e26983fd10a2 0x462046cd0d0d11)) (q (w 0x6411e40a985b2 0x40601887c50412 0x1ca08cc16b1319 0x188209cc0050012) (w 0xc242f5406380c6 0x79e177862a835f 0x19ec354821b0e45 0xa3e591872283e3))))) (q (q (q (q (w 0x130a16cc6e30e02 0x6f42b142ef86d2 0x189c03586de8613 0xd0e49685ba8623) (w 0x20842fa82770d35 0x1b8c234871484ef 0x7360e686de86ab 0xd6633384fd0cf9)) (q (w 0xd7e17d83c914cd 0x1ec21b0c0010542 0x84a1b1c3811646 0x1dbc16589ad02d6) (w 0x415086cb11b2 0xd941b1872086cb 0x446c851c86c7 0x13f434383810542))) (q (q (w 0x41af87b106c6 0x1b2a1afc3d30542 0x21b1c68709fa 0x2324319436582d6) (w 0x3741e980370032 0x2e343d8436988ea 0x1a5430185ee86db 0xa840008333066a)) (q (w 0x6d21c7c7b107a6 0xe5e11981b5889e 0xdb61b6832b071d 0xccc1c886030e41) (w 0xdb427e8b8d0656 0x1ec41e982a10002 0xa840da800086db 0x6d61b1836106be)))) (q (q (q (w 0x4821c7c9070d29 0xbdc0fc838f0492 0x299c2748b65062a 0x6d410788ef0776) (w 0x18cc1cb8359019a 0x4297836d0716 0x3741e9836306c2 0xa841af87b108ea)) (q (w 0x10ea0dac36906ca 0x41b48365089e 0x6d60da83a70542 0x1f6432288e90279) (w 0x6d43fe88d90736 0x107c16382c1076e 0x92654c8680827b 0xb0616482c1186d))) (q (q (w 0xb321afca6313f9 0x50c0da84b7061a 0x4c0188010861b 0x12d432387c68027) (w 0x6c2b68cb086c3 0x13e42e94363836a 0xff402a43658bd6 0x14bc29883df07ce)) (q (w 0xccc34f43698286 0x2144009436d8d52 0x6d4167873f071f 0x217434443918286) (w 0x1b4c27c8686872f 0xea647483648743 0xd141db85291325 0xefe24d89e8877b))))))) (q (q (q (q (q (q (w 0x13cc209836913d1 0xe9c0a181b506d3 0xb4c4c643bd877a 0x50c00c823302d6) (w 0xea61d480128787 0xef41d48a310785 0xd140a181b5076e 0x28c442843a9874e)) (q (w 0x50c1d383a9077b 0x9421d4c1b50026 0xd84346813d0a12 0x12d402583b707ce) (w 0x2da209ec1b50752 0x16a21e3c44f1092 0xd8a09ec013027a 0x1ff4119841d078e))) (q (q (w 0x25a42e9839b0a7e 0xf241b0868d0c2a 0x1a1c009852f027a 0xe9c0da83a9096a) (w 0x6d41d383c6827b 0x298c060864486c7 0x107407a87fd0242 0xd8c2b684530262)) (q (w 0x12c1e683c906c2 0x6d400984b50c8e 0x25a41b24131827a 0xd1442283618a5e) (w 0x50c2c4836390a2 0x4c40da8013074a 0x13bc209808a8753 0x14c429483a90786)))) (q (q (q (w 0x12c1ef83a70026 0x50c0da858900aa 0xf62045c131074a 0x13e41db85290546) (w 0x4f60988345027a 0x28c442883c306d1 0x4c41d381430026 0x85a1b4c13d036a)) (q (w 0xe6c1c0830d144e 0xd14045813d06d2 0x14a409883a1072e 0x9241df82088117) (w 0x4c0a180b9019a 0xbec1be81b5108a 0xe840a184eb14c6 0x4c4b483650702))) (q (q (w 0x4c6422852f068a 0x4c42778d590785 0x21141a2896906ca 0x50c297801310a2) (w 0x5ac69b41318742 0xbec1cc839b0426 0x4f60a183a114c6 0x4f41cf8abf06c5)) (q (w 0x172209ec1b50286 0x4c2109c5af09f2 0x6d40a182f11736 0xd92098c013027a) (w 0x4f61a285291386 0xccc10982c1042d 0x4c1a2813d066a 0x10741c8413d872e))))) (q (q (q (q (w 0x2112160c01310a2 0xd8400942f19a8e 0x84a186c345108a 0xd8642281bd125a) (w 0xbc41b083150651 0xbdc0098531019a 0x50c1608845072e 0x924119813c85e3)) (q (w 0x4f609884f305e2 0x4f420f8731042d 0xd141cb82f70582 0x1541c7893e827b) (w 0x12dc1ef83e709da 0xebc09e82cd1372 0x4c4297853105f6 0x4f60da81430742))) (q (q (w 0x50c00983bd0619 0x2632160c13d036a 0x5ac16989ed01c6 0xf0c2788499076a) (w 0xb0400c89e907ce 0x50c1d08131027a 0x6d44c3808b036a 0x429a408b8116)) (q (w 0x1bc016832e81c7 0x4c60e7801a805b 0x4f62fe826b0d3d 0x6d602c806b1295) (w 0x4a160c15b12e9 0xbc6038822500d2 0x10e2186c2331399 0xcbe24384890906)))) (q (q (q (w 0xeac3b683550a69 0xd8601886ad010a 0x171c1b08883086d 0x1ab413586e31226) (w 0x3d409080b90062 0x183434c8da700b2 0x19fc49c801286c3 0x183434c80f506c2)) (q (w 0xd842ab803686c3 0xd8630686991b4e 0x5d415e82b90879 0x209a1b4c87b06c7) (w 0x16c131438f891e 0x2e4c189890880b7 0x77405287c48627 0x7e00f86728723))) (q (q (w 0x22721ccc98d0031 0x1aa423885350926 0x12b420986af0f12 0xe5404283e509ca) (w 0xe5404283dd0656 0x112433486ad0baa 0xe7e46b8534872b 0x1a8404289650d49)) (q (w 0x1bc0cb85b08743 0x16450185d50032 0x1a7c35286a10c2e 0x1a8c0118025169e) (w 0xfc07f87a0804b 0xc161828616807f 0x1a0c4ee8d5d0cd1 0x17dc1828da70753)))))) (q (q (q (q (q (w 0xea2182c61700b2 0x367435743a980b2 0xfc30b83a909f2 0x23741d08025060a) (w 0x334571403f87ee 0x19a43da8b4d039e 0x1e841a981990952 0xfc35283e71112)) (q (w 0x963508617004a 0xde201fc4b512ed 0x17431343058712 0x1452a43a18b86) (w 0xa5c0d580c48753 0x14ec1a040c58536 0x26321a0c0850a82 0xef63f981c302fe))) (q (q (w 0x161a1dfc2cf1251 0x5445ff43c3898a 0xea606883a887a7 0x18341e1845f0bf9) (w 0xf8e26b80108787 0x21d43d043e583de 0x1be21fec79f0b32 0x884472415582aa)) (q (w 0x1bfc0ca853487ff 0x101e06686f0880b 0x18a2202c0170809 0x198437086f11192) (w 0x1e6a207c0190bce 0x4202441191f2 0x822210c71b08b6 0x101c33e44318466)))) (q (q (q (w 0x48413ac40f04ea 0xdcc1934407880a 0x455d82a0887b 0x16413a81248543) (w 0x5c29a840f1146 0x10f200bc6ff032a 0xa820cacb230666 0x182c20280011b3a)) (q (w 0x1b2c59e869701ea 0x5c20380f1081e 0x1ca41dd842084eb 0x1aac13186971362) (w 0x6fc0dd817d0e42 0x3c400b82750356 0x1b8200bc40f080e 0x103c0df872108be))) (q (q (w 0x112c1974275802e 0x5ac39087130543 0x1b84206845f08d2 0x5e00b8275081e) (w 0x9d604a84190429 0xfe200bc0170c51 0x21465a440586de 0x53c62d42918522)) (q (w 0xbdc4c485b0880f 0x1a7c30b82d3037a 0x101c354814f0346 0x68a203c03102ea) (w 0x2064021814f05a6 0x1ca206c0310f42 0x1034004840f837a 0x5ac0a788190346))))) (q (q (q (q (w 0x10340108ac2881b 0x27e2206c14f0f8a 0x1aa434f801708be 0x101c3418085037e) (w 0xc43f880310c9a 0xc4326814f1822 0x68c5b68bf0880f 0x1fe2210c14f0062)) (q (w 0xf9c210817d0312 0xc43268407081a 0x4042839e880f 0xc43f88031080e) (w 0x3c067823c873f 0x6fc5d6440d8062 0x3ba010c02100e6 0x2140108867006a))) (q (q (w 0x53c1cf840711ae 0x8601886ad0c9a 0x2992077c1bf0e19 0x8404a81bf11fa) (w 0x86018864d029e 0x1aba1ebc3d707e1 0x126c0bf83d70a42 0x1f141ef868317da)) (q (w 0x1e845b88b6d0256 0x53c0d18bad02c2 0xe7c20386a70c9a 0xcf21ebc0310d52) (w 0xcf62d886a9010a 0xcf440b82cf040d 0x84354864d0356 0xf5c01885b10d3e)))) (q (q (q (w 0x69a010c0210272 0x53c010881902fa 0x1a7a010c0310c9a 0x16c4018861700be) (w 0x1932010c0310042 0x81e0108031037a 0x2da435488530d5d 0x10340c1817f1726)) (q (w 0x235c0b0870d0d4e 0xf7c3e284070036 0xe7c3d081dd169a 0x53c34e81a3175a) (w 0x193401082071172 0x2c8430b40218062 0x17a464785e4840f 0x14ec2f585410a8a))) (q (q (w 0x16b402f866e867b 0xf5e55685c6873f 0xeb61d6849d1165 0x30ac07889390c35) (w 0x4422080310cda 0x19ca1f8c27f0062 0x7e4203c67b0a8a 0x210c00880710a6a)) (q (w 0xfc43f281cf0002 0x5bc0eb8031010e 0x83c0c18b41046a 0x9fc5ab817d054a) (w 0xcf42ef44218062 0x101c49c8640867b 0x11462a28b32887b 0x101a22bc10f006d))))))))) (q (q (q (q (q (q (q (q (w 0x115c29a803108a2 0x210c0088071010e 0x5bc00083f103ae 0xa940c18b41046a) (w 0x1084078827f02fa 0x2fa2038c03116ae 0xc43c1817d096a 0xc3c00f442184fe)) (q (w 0x1dcc29084ab061f 0x83c11a818901e2 0x4415382a900b6 0x48a02dc03104fe) (w 0xc3c00842a791d6 0xc411a8773041e 0x19cc61f8620861f 0x3c43f281cf01fa))) (q (q (w 0x1dcc1078011061e 0x7a187c031046a 0x201446980f118ea 0x22cc04b8783076e) (w 0x9fc008830f0956 0x171a187c2350062 0xc3c33f862b1556 0xc401b8011046a)) (q (w 0xc3e02d812d07e2 0xa9e0188939054d 0xa9c310874307b5 0x2da407883b7100a) (w 0x5f40c488d313b6 0x4b41878b8b1906 0x9fc018801100b6 0x13b202dc07107e2)))) (q (q (q (w 0xedc1e282e51326 0x10bc2b6843d0c8e 0x21c41d681b3096a 0x234c078823b191e) (w 0x16c210825f097e 0xc4008827f00e2 0x108446980f1003e 0xc4008807100b6)) (q (w 0x16e1078c3e803f 0x323c16d854515d1 0xd02028c03700a2 0xe8a038c6fb0a8a) (w 0x214028868d0a76 0x14603881630326 0x1b8c0308cd70e29 0x58e43c825e80c3))) (q (q (w 0xaa2153ca010109 0x37c402827f04de 0x2140188051054e 0x7c06f426f82c2) (w 0xb9602882a7810a 0xc3e37c853b0e2d 0xb9402883ef0109 0x83c14f81628683)) (q (w 0x144042852b0682 0x262028c26f02c2 0xc433988090a76 0x3340084099810a) (w 0xc4172809900a2 0x2664018051810a 0x2620b1c27b0109 0x21402882e500ea))))) (q (q (q (q (w 0x1d619e808480a3 0xc4339853b0d01 0x7240424099810a 0x3b2172c0df04df) (w 0x78c07580850062 0x214018880501d6 0x10aa076c2e504de 0x30fc401426f887e)) (q (w 0xc464788090022 0x214152820f039e 0x10ac0d942e581da 0x10fc15381e1015a) (w 0x1c4296852916d2 0x2b604288050062 0xb94056801f03c5 0x2b604280510062))) (q (q (w 0x18c04c852b1139 0x83c400823500ea 0x3b40e78085054a 0x1ac02b40ad815a) (w 0x3b60428c8f1006 0x6ce031806b1249 0x150434c40ed81da 0x14412642e58d1a)) (q (w 0x14a40e780ad04ce 0x21413f8c8f05ca 0x3544187424d815a 0x264400857d028e) (w 0x1a3429d869a84ff 0x58e0b180ac85cb 0x9340b1827f05c9 0x3b603880ad01da)))) (q (q (q (w 0x3b4042828901bd 0x9bc24340ad815a 0x14a420c8c7f0392 0x3b604280310a5a) (w 0xc3c0a381b3033d 0x1c4400809901da 0x1c602881930a5a 0x492076c4a9002d)) (q (w 0x15043674163810e 0xa24042419f8d76 0x93600f80848367 0x200a137c48f1681) (w 0x1154038427f80d6 0xcf442d878a867b 0x1440d9819f0a5a 0xcf60388085191e))) (q (q (w 0xcf20ebc48f03ad 0x2140388c8f04fe 0x5f44a9405780ae 0x1a542a2868c80e3) (w 0x18242a2860084ff 0x16ec2a283a0867b 0x21202ec64100ba 0x15143884341838e)) (q (w 0x3d432043a18df2 0xeb63c080748747 0xd04485864100ba 0x2a1402b808509d2) (w 0x1c413f83a3067a 0x94c02b8085015a 0x75421283a114a6 0x144018852904fe)))))) (q (q (q (q (q (w 0x3ac1f680170356 0x64c056807100ae 0xe944384051810a 0x227c00b405d8f22) (w 0x9fc00880c300ba 0x83c11a8075049a 0xc42958051054a 0x101c02b80ad010a)) (q (w 0xa2402b80850062 0x37c02b8805010a 0x1e4400b405180ae 0x1aec29d86d280af) (w 0xfac01582a480bb 0xb3425b81c90896 0x14420f841909d2 0xae0428c8f00ba))) (q (q (w 0x1c604281c91425 0xa92015c0510056 0x25b4274830b1092 0xb2c04281c900e2) (w 0x323c02e80510056 0x5fc598402b810a 0x2140e48051054a 0x104c296852b12ba)) (q (w 0x2e4c187814700e2 0x264028844b0392 0x2572056c085191e 0x5a061c52d0a56) (w 0x1fa459482e51122 0x51c056820f0186 0x1c45c98413061e 0x26401581c90896)))) (q (q (q (w 0x1440428031191e 0xcf452b86408057 0xc40088407079a 0x113c292801f04fe) (w 0x37c04280510512 0x724208402b8056 0x14440080850366 0x1e2a015c02b100a)) (q (w 0xdc40281c3033e 0x201422a80850056 0x1d4654827e80a3 0xac01b8bab046a) (w 0xc40288c8f080e 0x326c00b4071810a 0x1c419e83cd130e 0x1d405f82a704fe))) (q (q (w 0x101c5d5820f046a 0x323c01580370062 0x323c320808500a2 0x214144808500a2) (w 0x1c6040801680a3 0x18a056c0511001 0x14406f40c380a2 0x70c018898c81d7)) (q (w 0x51e042802b006e 0x1064189835f0759 0x16406180ad028e 0xac01b81c3034a) (w 0x14402e8099010a 0x20202ec05101be 0x121c27481670062 0x2e4c2b6817f0fe6))))) (q (q (q (q (w 0x3ac04281c30306 0xac01b816b015a 0x326c172408180ba 0x1d405f820f02ce) (w 0x1740bf87f3046a 0x264042802b006e 0x5a015c051015a 0x18c075802b0102)) (q (w 0x1465e1802b80a2 0x167202ec02b0a69 0x206411283910256 0x18e3b981090eda) (w 0x18c3b988d10449 0x1ab42b3872280c7 0x1b40dd81bf0b8e 0x98c13381a90346))) (q (q (w 0x20606686f280eb 0xc468815900e9 0x1d60d581a28007 0x8c12c828305c5) (w 0x20604081248047 0x19fc01181a100b2 0x17443b826311a2 0x98c315826700c6)) (q (w 0x98c13d86ad0056 0x1b3c13280030ef2 0x1d414c400386aa 0x794018814d0d5a) (w 0xac002800304ce 0x18c29a402384c6 0x1d7a03ac02b06aa 0x764001807516ae)))) (q (q (q (w 0x38a011c0230b3a 0xd5403180231022 0x994015800307d6 0x19fc040862a8007) (w 0xc0c281a3029e 0x2d7c02c817504c6 0x164091862a8007 0x2011c00301e2)) (q (w 0x24002801b0ef2 0x19fc0ec886480c7 0x41c3798125019a 0x5a03ac0590c56) (w 0x1b42ce408197c2 0x20438e408580de 0xac379802309a2 0x3346ae867e8047))) (q (q (w 0x1bcc0118a59125a 0x16403a80850b8e 0x5a011c6e30c56 0x24e433440759416) (w 0x17401a801b03b6 0x3ec2d840818c2e 0x16459b805f006e 0x6c0ed866913ba)) (q (w 0x1a0c29a869f0c2e 0xac30b808101ea 0x1a92040c6a10bee 0x1ed4269819d0042) (w 0x235c04040858d42 0xdb41ee4081810a 0x1a8c012802b179e 0x2660ce8081006e))))))) (q (q (q (q (q (q (w 0x9404e88830265 0x13cc25b82cd05e6 0x1ab42ea823309e2 0x2641c083890716) (w 0x1a8434e819d006e 0x19a204ec0810d46 0x16c2056c6a113be 0x9434f80ad1106)) (q (w 0x1a7c4418432815b 0x19a40668d57004a 0x185c040809d0187 0x264061409d8d42) (w 0x26630b80810d42 0x8cc2798bcf0845 0x9417d80ad1462 0x1ab42ea8019058e))) (q (q (w 0x2641c083890716 0x1a8430b86a30102 0x2a3c01b4081813a 0x27601589188133) (w 0x2b604588070a15 0x30e25a804b130d 0x37e2f184f70bd5 0xd2c691805b09e1)) (q (w 0x4428581cf0942 0x22c0ed80c304e6 0x81c34f405b8036 0x16dc0e3896281c7) (w 0x2bf4590844501c6 0x294c27480df0716 0x33416e80370032 0x38e00d82730a16)))) (q (q (q (w 0x2d7c0a8810902d9 0x3ae45881670352 0x77c13a824501c6 0x30c139850b0022) (w 0x16c00d808b03b6 0x38e075850a80b7 0x73c2858c3f04e5 0x3ae10780110036)) (q (w 0x1482095c019046d 0x13bc0758283174a 0x16c24d808b03b6 0x1f1c0dc40eb8036) (w 0x13dc36e4133857a 0xdc59081478dca 0x4cc13980cd01c6 0x77c075841d015a))) (q (q (w 0xaf404581db0022 0x16e00d805b0936 0x116459e812b007d 0xa0c0dc85210312) (w 0x1c3a01fc01f057a 0x51c16a8bf709ee 0x26340c28128815b 0xe2c06f801902ce)) (q (w 0x76c008827305ba 0x6c04580c30a16 0x3341be805b0ada 0x30c056850b04e6) (w 0x4402d856d0a5e 0x16e00d808b03b6 0x269a056c1c11455 0x330c2db40c38056))))) (q (q (q (q (w 0x2e4c22583ec81c7 0x61450c40eb8b8a 0xc841be4129830e 0x3041c5812b824a) (w 0x77421841338a66 0x2dec2258ad507d6 0x1cdc09985e1019e 0x119438786d11062)) (q (w 0x11b401b814d001e 0x30420a3c4690d7e 0x1b440a38159837e 0xdc23484650e1e) (w 0x1dfc387414788da 0x11b401b86d108ca 0x5a0a3c469028e 0xac4fc416d8ff2))) (q (q (w 0x68645683f2833f 0x5a0d4c4a3002d 0x129c00b41b3894a 0x71e1f380168373) (w 0x5a0f2c48f0981 0x123c1f642078ef2 0x93624d8016848b 0x5a129c49f002d)) (q (w 0xac14d42598932 0x99601583dc84c7 0x5a139c02b07b1 0x12e400b427f896a) (w 0xa6e01584e28533 0x5a152c02b09c9 0xd4c00b42a786a2 0xb2e01583da858f)))) (q (q (q (w 0x5a172c02b0a25 0x123c0f141db83b6 0xbce25b801683c7 0x5a0efc1df002d) (w 0xac14b41dd83ba 0xc2e24787f0852f 0x230a187c48f07d5 0x23d400b4321891e)) (q (w 0xd0639f8016867b 0xbaa1a8c991002d 0x2ca400b42eb891e 0xd7e564801686a7) (w 0x2cfa1b6c8df002d 0x2d1c00b4391891e 0xe8e24784bc8743 0x5a1d6c48f1851))) (q (q (w 0x310400b4027804e 0xf665b48016878b 0xf3a1edccd1002d 0x334c00b43cf8056) (w 0xf9e56e801687bb 0x5a1f5c981002d 0x1f7c00b43ed995a 0x101e684801687df)) (q (w 0x5a210c02b1299 0x2f2c00b44239522 0x10ae67a8016884b 0x29a2112c48f0449) (w 0x123c116442f891e 0xa4e2478292845b 0x5a219ca31002d 0xac2b9443d8b12)))))) (q (q (q (q (q (w 0x114624787b0888b 0x1d220ccc199002d 0x123c06e44578056 0x116624787d481bb) (w 0x132a1d5c02b0755 0x21cc00b445d891e 0x11c624788ac88d7 0x5a239c8d1002d)) (q (w 0x1ff400b44758c8e 0x11e6015888e88ef 0x1f223dcb53002d 0xac4e1407d891e) (w 0x11fe015873288fb 0x21ea117c02b045d 0xac63a44938056 0x123c01580888933))) (q (q (w 0x27e04f80168113 0x5a025c04b002d 0x357400b415782ae 0x11602280168937) (w 0x216fc48f05bd 0x123c01e4001891e 0x32e0658016807b 0xbc224ec9b9002d)) (q (w 0x261c00b42f1891e 0xda60158368893f 0xd621e3c3c7002d 0x2b1c00b4359891e) (w 0x9601280168943 0x5a1d4c48f0751 0xac06244a3936a 0x20604080168057)))) (q (q (q (w 0x5a01fc03f002d 0x123c075405b80b6 0x5e43f8016818b 0x16c2075c48f0341) (w 0x1d7434a41a19ada 0x1296232805c891f 0x129e34484650d25 0x172233c467006d)) (q (w 0xedc13944a987ca 0x1a345918688896b 0xcd413244b78d2a 0x12f61db82ca8973) (w 0x1a0225fc24900b9 0x11a402e44c19632 0x132e0e38040898b 0x2f540ad83350341))) (q (q (w 0x2f5a0d0c38901fa 0x6860d086a30f96 0x171c371833500c1 0x68645381a10e02) (w 0x11b40e3810b00b9 0x17c2030c6e300c2 0xaa085c0fd0032 0x42c26ac6a30f96)) (q (w 0x440d0832b00c2 0xdc29084ab049a 0x6fc0be8185030e 0x7bc51281cb0392) (w 0x1863e3845507ca 0x42e24c81ef09a9 0x32140a085fb1941 0x171c38e84670c56))))) (q (q (q (q (w 0x61c01b888d0216 0x72c0e481bf02fa 0xedc22a81ef0356 0x11540f78011144a) (w 0x6e2030c0610f8e 0xaec15e80970f3a 0x226407e4097801a 0x25c255846b003e)) (q (w 0x18436786bb0022 0x80a030c3e503de 0x11540308525030a 0x1f640248bd4812f) (w 0x2e3c268410b886e 0x4408584a911e2 0x25c0b68acd0656 0x14946af828902fe))) (q (q (w 0x18622a81ef00c2 0x196420f8a7d0919 0xf641e48475030a 0x1154030849f04fe) (w 0x80427d805c80c3 0x11bc00680db0ade 0x43f4808a812f 0x42e030830f0952)) (q (w 0x4520d0c08b00b9 0x2e4c39a81bf0032 0x107c0f7810b1316 0x11541f280970f8e) (w 0x23a085c06103ae 0x6fc39a803708da 0x107c0858a25090a 0xf9422a80970f8e)))) (q (q (q (w 0x1e9402e409780c2 0x22c187888d0217 0x14946af8d5102fe 0x1841f28455012e) (w 0x228c4588010812f 0xe8c0c281ef1356 0xcda08ac061012e 0xa3414189ab019a)) (q (w 0xdc04b83a3030a 0x7bc0088061022a 0x456141826e812f 0x18320dcca23143d) (w 0x75e315869914ae 0x80602e82a509a1 0x11f2101c4130549 0x107423b426f8656))) (q (q (w 0xaee1738aea8513 0x231405b80a301d9 0xc0c15a40a386de 0x28bc01d857f05f2) (w 0x19ac3188731064e 0xee199845f0852 0xee41668a450d01 0xc1c195858106ae)) (q (w 0x19d424c839304ca 0x26a4008866d0cd6 0x6e416640b7838e 0x71c4d4844706a2) (w 0x1dcc3e480b68373 0x2de0e382750cfe 0x19dc234807f097d 0x31c01d867b016e)))))))) (q (q (q (q (q (q (w 0x1dbc3ca42e78022 0xbe622383eb04fe 0x6ac0e280670c91 0xcac19a80390b5a) (w 0xbe43e484c504ca 0x2dc33b807f05ce 0x199c336803b0cf6 0xe63398011018e)) (q (w 0xee22f84c10ccd 0x101c33f82610ce5 0xdcc1bb867b0076 0xe400882d50cee) (w 0x145bd8ae68077 0x106c16682a707ce 0x71c1a0803b1352 0xe416782d50cee))) (q (q (w 0x1ee201cc0110cda 0x23ba01dc0ff0206 0x3ac371406781b2 0x1c0c0a482ca816f) (w 0x3ae17a866e818f 0x104448482450429 0x5ac12241038832 0x9860d381a319f2)) (q (w 0x3aa081cd510205 0x53c13042e78f92 0xbd659185e484c3 0x5243fd81910e49) (w 0xe2426841918656 0xc4c166430391e2 0x12da189c39d0a3e 0x1b5a19bc68d0ab2)))) (q (q (q (w 0x6740104341973a 0xa601485ba86af 0x69c0ba824519f1 0xd2418941a78346) (w 0x11f2189c8411212 0x254026436f866a 0x72c07243738656 0x171412e838e8397)) (q (w 0xb2420e832084bb 0x9dc45f86ae8593 0xdde231805c8643 0x1caa098c13103f1) (w 0x9dc34143938e9a 0x73c0d442778642 0x5060a0840903fa 0x6a0d4c0c30021))) (q (q (w 0x1f6402e41e183c2 0x9ec654868c83fb 0x6ec3a982a90c02 0xc433982350bbe) (w 0x172190c6211762 0xc843f787bf05ba 0x1bec37e845b0062 0x73c0ea83a08643)) (q (w 0x120c30080f5049e 0x19cc11d88371526 0x1a3413386210062 0x12240c9880b0a06) (w 0x5fc3ec818d090e 0x70c15482ab1402 0x2e4c4c6424f8642 0xaa40c6817f049e))))) (q (q (q (q (w 0x93e01883210386 0xc8637c891b06ed 0xc8468a89211581 0x1bec11a85df017e) (w 0x70c31080310ce6 0xef205fcc8f05ba 0x2fc3f981370832 0x180205fc1c30062)) (q (w 0x1d94451868d009e 0x13e3f98621184a 0x93c14f86bb1679 0x4209bc04f0386) (w 0x2a4c300867314ae 0x188409b868d0476 0x13e0278031017e 0x1c0c37d81d10df9))) (q (q (w 0xc41f140bf809e 0x4dc1f880be826f 0x19ca05fc0310ce6 0x1bf422d80310352) (w 0x13c05f87d90df6 0x2fe30d8440809f 0x1ac209bc0cd06fd 0x21c0fc424f894a)) (q (w 0x6dc327429f8892 0x4de26b8136836f 0x163c0d582670821 0x1ad20d5c21b04c6) (w 0x9ec3834137826e 0x4de09b861884c7 0xb7615982af0609 0xac415787310d61)))) (q (q (q (w 0xa52182c6c50d72 0x23242eb42958896 0xc86358864f0032 0xab21bbc1c70f19) (w 0x8cc218875503ba 0xdfc1c580b90bae 0x1af417e84d306f2 0xacc1578377052a)) (q (w 0x1ae409b866b0642 0xab635a8619060a 0xab402d824f0d81 0x6fc68a87ae849f) (w 0xc8412784d30d7a 0x19ac30c83050d6a 0x132416e424f826e 0x1b32156c6b90d6a))) (q (q (w 0x1b12127c2ad049e 0x2b84121864f08c2 0xe2c36685d70466 0xde416e80b90702) (w 0xacc15786b506fe 0xab629981370cd6 0xace35e84690d61 0x13f400080410d09)) (q (w 0x1334187805d049e 0xace159824f0d7a 0xacc30c83210d69 0xb7626786b48567) (w 0xab615982ad0d71 0x1643628ac50b65 0x93c16e805c860b 0xcd4182424f855a)))))) (q (q (q (q (q (w 0xabc19183290e62 0x14c435c814f0562 0x19ac12782b30d62 0x186435881b7026e) (w 0x273a09bc2b1055e 0xc4341845108b2 0x104414808b09fa 0x2020dbc3f7061e)) (q (w 0x22f2127c277052e 0x199c2f9823501ea 0x4c26b87710f6e 0x71c5bd42ad8062) (w 0x119433d86770cf2 0xc4337845f08d2 0x19bc04e864900ba 0x1ca156c2ad0062))) (q (q (w 0xbf40a882a9025a 0x108c0d181a5031a 0x6ec0b5898d02da 0x8ee018823b0032) (w 0x2ee09b80bb0179 0x122205ec1bd0369 0x23cc36a41b58aba 0x32434a42a98bb6)) (q (w 0x13f400081b70193 0x53c0ac41b78f5a 0xc5409242af8002 0x19ec06680128563) (w 0x8fc158803108be 0x5ac53842b18fba 0xac433780110567 0x16c02e42b18062)))) (q (q (q (w 0xc1636881a085bb 0x1c0c37e8adf0d19 0x50a18ac6a30b76 0x5c02e432180c6) (w 0xecc55d81a08647 0x1fc08c82d3030a 0xc0618082cc8653 0x1fc00c832905b9)) (q (w 0x10e41fc824e85bb 0x5ac13c820f0142 0x7dc2798207001e 0xbcc16680ed083a) (w 0xbec1d383af0766 0x10cc1a988110572 0x1baa0fbc407038e 0xbcc0d9415582aa))) (q (q (w 0x289418781dd059a 0x53c0a6800f106e 0x5640df82fb075e 0x1d1c3bf829516f6) (w 0x2a3436f424f8896 0x18aa194c5b70dc6 0x6540924353971e 0xe243e183d708be)) (q (w 0x4c0cd835304ca 0x6560a580130652 0xeaa194c3610c55 0x8601080b904d6) (w 0x4c1948b8f0295 0x48401085ac84d7 0x64c23485bf1272 0x6e40c0402181ea))))) (q (q (q (q (w 0x132402e85ab0426 0x84a07ac5b50026 0x8407a805d16b2 0x2fac19a85af0b4e) (w 0x4c19484c904d6 0x860ca814b0032 0x4f422b824f04a1 0x33433780310d3e)) (q (w 0x187400c80130172 0x6540908b2b0d12 0x860108b2b0c3a 0xb2c1c0808f0539) (w 0x102c1fa40f584ca 0x7cc25581eb12b2 0x31c2ca827105ca 0xe0c1ea808f0aea))) (q (q (w 0xce436c84d90702 0x48609b85b70676 0xedc0478a8114c5 0x48404882730dca) (w 0x1acc2fe80f50656 0x54409c800e81eb 0xeec60381a3034a 0x23b4090c16b089e)) (q (w 0xa7424f84cf00ba 0x1b7c165847f076e 0x1a2435980f50336 0x52c00c80130c3a) (w 0x48207ac0210116 0x1b44449845f01b6 0x6424f84cf00ba 0xf0445a8d548243)))) (q (q (w 0xdc4193813d8632 0x484176845f00ba 0x66c13282cb076e 0x17402382648243) (w 0x6060df8ab4808f 0x181a0c9c71f0e7a 0x64c1e086050302 0x144466b804708ca)) (w 0x6fc0814047827a 0xc3c5bd870e8207 0x11a400c849f0206 0x40e07a802108ca)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704481907),(1,9150643509288452178040),(8,1491030),(9,1523798),(11,131956629979247),(12,1425561),(13,15704932475),(14,1121499123834839191),(15,16980123835),(16,1116994972639502480),(17,1116995523670302840),(18,1058451475145834560),(19,842274297670066290),(20,684626314170916880),(21,1062942979943571512),(22,53199193144131744341041287),(23,9335174031757284933784),(24,1581239),(25,9298280512273448853643),(26,1053947878404218944),(27,1425454),(28,581888040229869106081342677015),(29,819741454247182390),(30,1134990677236408344),(31,76473745668177118855872626),(32,129207784399023),(34,6936818045460558168178),(35,343046002966168817324848367309729095671887),(36,8633941019887362056281),(37,134155587002482),(38,1080947479962918993),(39,128655813894240),(40,136351656657006),(42,1135033562417815654),(43,1139547609016713330),(45,136904902140018),(46,8188248174),(48,139104395083831),(49,1053948977983152251),(51,1139547611298463896),(52,1121499123901980838),(56,1099002566376079474),(58,842266599142613106),(59,1121523314298642585),(60,824256050333147271),(61,65288783350142316842197135),(62,1053907191709179990),(63,15436529783),(64,105563586183232),(65,1121528811051483319),(66,12885876800),(67,12215058455),(68,67077927714903),(69,16711630971),(70,837738255402672184),(71,1139547611097399374),(72,68725987016733),(73,9150688557930921828506),(74,136905372786896),(75,16980516919),(76,1058448728715903022),(77,2028471242300489109506482273075206),(78,67078128787503),(79,75264524642091273383190642),(81,1103506163989913714),(84,990879889489084564),(86,9187347839653445312657),(87,63475173277808086433841299),(90,8855121764102434971662),(91,623996737554597334242812346424),(93,15089589791725851959306),(94,6457126117454890917903),(95,106115422871582),(97,67077591982135),(98,9187564043224569217139),(99,138548129792092),(100,1080964527627829306),(101,950343094393421938),(106,127008761110703),(107,7158165463548002771082),(108,1121530462466408600),(109,136904701403248),(110,102262836715550),(111,1135035759159369752),(112,6752256010986795311151),(113,648561230449205270),(114,9187564043223495475352),(115,47153420019109371419238416),(116,37178933583177474428526617),(117,131953609867318),(118,124258908258418),(119,1085494516138827951),(122,837755302866714702),(125,102816082436238),(126,4464643554371925893176),(128,1117019713463271574),(129,626470505776439348241802330223),(133,128658296488054),(135,6442835990),(136,594267439663528263936800940082),(137,8855000148219322130479),(138,1139547061005803635),(140,1058472368484516015),(144,5050914249681875235337333147099215),(148,8117522252870723018904),(149,35667407252180525440557078),(151,4538444025521720516633),(152,8633630234125181313046),(153,4095614081361433059353),(155,67),(156,9866182799),(157,8855491103254693986334),(159,1819509228529057826),(160,604184561979904626338621218838),(161,138554170097787),(162,16980074635),(163,1035928527058886687),(164,1134986279256858705),(165,102265051545696),(170,126454038577241),(171,6899906522572792053874),(172,132506923163814),(173,1116998272918601785),(174,1080992565912625264),(175,139100838912178),(177,100065758928910),(178,1139532215182966941),(180,139100771729565),(182,1062978720179241074),(185,9335174025712856965314),(188,1040432681274720409),(189,842264395085242383),(192,1121528814138876079),(200,623997041889021602946918129745),(201,9298280541959725482095),(203,3800466176182080118798),(204,124257096065138),(205,16107307089),(206,105565397712943),(207,64878904459323),(208,136901680873582),(211,8523238031952899784819),(212,100063746310199),(213,9335137998007966375991),(214,1134992874514653270),(215,76167935004409833904791583),(216,1925315),(217,134154512908402),(218,8892393609601316421777),(219,72544035516921804626026611),(220,9335137998015349407858),(227,129208120270962),(229,9187564043223495278737),(230,1080990361923018823),(232,68727396507755),(233,136355885326525),(235,9150422815860589256759),(237,102816619585650),(238,100617327632498),(239,102816350888050),(240,1053944579601088635),(241,102266796662899),(242,138554908508275),(243,1116998272918429726),(244,136355548946544),(246,76167935004414233561915423),(248,9150666030035837517881),(249,562982392370028573),(250,9150666050924544901176),(251,616565172479390381502434238578),(253,56221765875510160302546998),(254,1053944575305826400),(256,74962034441837537607221304),(257,1049405241550372920),(258,131951596798041),(259,7158178972145177116786),(261,126459004706894),(262,1121528813870080175),(264,4612235521360111829052),(266,127558852821201),(267,1135039059975954544),(270,8560036900521772703815),(271,837755302799138894),(274,16643973235),(276,138550679928951),(278,15436013683),(279,67077122220111),(280,8523269560994420498492),(285,1117021913157673074),(288,36876591438807675395645496),(289,1121528813870317752),(290,15705333875),(291,7158165463547868733606),(292,1135009372893569078),(293,138550948356203),(294,134705409581170),(295,132506923229359),(296,128655343706190),(297,124808731189362),(299,549505682912428097),(300,134705409843314),(301,8855256863844986380342),(302,9298280541963484414067),(304,1040432131049119859),(305,1058452027854946479),(306,6510280784),(308,8596727727235715833911),(311,114905475375129),(313,6510313560),(314,136905372786914),(315,1135012671697158205),(316,129207784415407),(318,869297544769020057),(319,139104933027954),(322,4538444041465041969177),(324,9335174024612338540658),(325,9298095841595022508138),(327,9150665990447714467919),(328,35738154885145),(329,85769893863452),(330,132506923385007),(331,4362567736),(332,139104664330354),(333,545000433883217976),(334,1134992874514653262),(335,74960485185570016284041266),(336,8892389116445841547434),(337,1134990677303369817),(338,545000433077911608),(339,14295916658),(340,83568118456346),(342,58337533818452978791497782),(343,8892371075658985463923),(344,594282250370120833616614744095),(345,8670762444391012818975),(346,62128917282895),(349,127008157278374),(351,106115422945456),(352,1116998272918601778),(353,132506923630737),(354,16980222109),(355,14161174642),(356,9298280536464919437427),(357,6510313552),(360,139103993307323),(361,15772238001),(363,544983389170819097),(364,136355548954712),(365,8855491099955487432747),(366,9187514476687478636654),(367,6899902032168378056819),(369,1135043461243691128),(370,563017031415988284),(371,136355549462582),(372,75264155684704996470218931),(373,1135044009322422387),(375,138555110105305),(376,828762947891159155),(377,136905641074802),(378,8855121755856165265432),(380,9335174030111171690610),(383,132506721837198),(384,116561655906381),(385,1117021357898145879),(386,1121528264047149174),(388,129204361502859),(389,105561103163456),(390,1121523313090437255),(391,15436898419),(392,131948911910927),(393,9187564043225710067856),(394,9298239982625782628448),(395,106114617442446),(400,1135035761978138747),(401,1080988713326919794),(402,1053968769125146726),(407,72846488553457116522078378),(408,16980467899),(411,131953878827066),(414,1017928977057505394),(415,12953297041),(416,10201276494),(417,648571128201338902),(418,138550948356192),(419,15436013598),(420,14295900304),(422,139103993299131),(423,1522279351851835410),(424,139104060350578),(425,1116946039740956702),(426,136354877866095),(427,127006479409216),(428,837769594504372278),(430,115459056443467),(431,68311208710241123220471862),(433,129205704024239),(434,1135009370880303128),(435,16107036719),(436,1058448728513847352),(437,864793391291850816),(438,846779544618819698),(439,436896997912551441),(441,9187518963790673289297),(455,9298280541962477576307),(456,1139547060938694771),(457,138555109113945),(458,41210834711013237021287824053617819679),(459,138550948356174),(460,1035927981665894553),(463,819734300642762767),(468,6863013050369298194547),(470,9298239943588489093232),(477,16980467889),(479,896269657999597593),(481,9150287690829002579996),(482,846779546565165170),(483,1139547610694631538),(487,544999332425170969),(488,69520318709038622393761814),(489,9150666051479267565703),(491,1116971880478400527),(493,138555109695602),(494,1098993770350174322),(500,15704383574),(501,9335174027360043810930),(502,1058449279075934322),(503,1139547609419415666),(505,4464643554371925901368),(506,13724918087124272185396),(510,623994322433215862025000280111),(511,6604479378817808588825),(512,129205301371058),(513,299617156619206834268322324511),(514,74055451198996003905839258),(518,74960558986074154649862278),(519,797233350909706374),(523,53332220182593),(528,68727396483131),(529,1058472919582457970),(530,7651319838),(531,131947905613910),(533,1139547610761543794),(535,846779546498056307),(536,1121496924475826326),(539,1117021362931589240),(542,1099007517198532722),(544,106665581437103),(545,132506654998729),(546,563009333223710749),(548,1116998272919207993),(552,102262836715616),(553,128655343706142),(556,1116994970424598617),(558,136351656632435),(565,107214867447922),(568,1135043453391888462),(569,842273747041992818),(570,16376160370),(571,1139547610493419634),(572,35738087784477),(573,1058473471284396146),(574,53332153073689),(576,138546720432214),(583,8855301948774091194429),(585,8670843515787280916536),(589,102816619380850),(590,1121520566325100658),(591,139104932823154),(592,8671010165468115255410),(593,1058448729051324530),(594,67078129016911),(595,128655343607866),(599,508960090045931545),(600,139101174235281),(601,562985691509047322),(602,14831853656),(603,131953878302778),(604,53332220174353),(606,14831853648),(607,9297996782743782801462),(613,1058472918575865970),(616,136355146301551),(621,9187564032779745771696),(640,15053101678128404447290),(643,1080947480969469999),(647,1040455772025577647),(653,1053944579600900150),(654,8855274878243495862330),(655,136905372786883),(670,101713214709819),(678,128653061865561),(680,131956831346800),(681,15089733908562725388294),(685,702645111263797276),(686,1085484072456175761),(687,1040455771018903687),(690,4353724365611158724633),(694,15705358563),(695,15839289450),(698,14942313105852063088706),(699,124804368777350),(701,544983387358937113),(705,436896998114123801),(709,1035908187906162790),(715,1139543209896444061),(718,1116972981198831736),(720,126449676247070),(738,1121528813870399688),(765,1085497268072161446),(769,1139543212648169617),(776,837753101829955608),(802,1053944577587634200),(837,102262702284858),(839,7158178974346951868550),(872,16108011631),(902,1040432681274704047),(911,138554169589871),(922,121510599205058),(923,15435948128),(926,138553901154415),(928,47153715167025545888366609),(930,4464621029226963206169),(934,138546787590233),(935,1058448728514674830),(938,828762948495417479),(940,103366643761179),(941,129207784399002),(944,106115490054319),(945,563016478237351991),(949,102816149790862),(950,16644882551),(952,136351656632407),(969,851266649557827642),(971,80273610948694),(972,106663165255814),(975,1134987379708313724),(977,80273610948704),(978,15705358447),(982,1035930177131929702),(983,1040432131049119914),(985,138555109113975),(986,105565331054656),(987,12214788126),(989,96768768458891),(990,1080966173405634672),(991,139101174358176),(993,136355548889177),(994,1040432131183337622),(995,139103053611202),(996,136351656386614),(997,1116998272918749241),(998,16643973216),(999,15435948079),(1000,1116994970424639603),(1001,139103993348301),(1003,136351924822074),(1004,128655343706208),(1005,136351656632350),(1006,16107036702),(1009,1085474175442182319),(1011,4464621029226963279897),(1014,58639839069354975732777094),(1017,1085473625686343855),(1031,1035890043548082264),(1032,129207784300683),(1036,1040432130981970062),(1037,15435948062),(1038,15704383518),(1044,102262836715598),(1045,15503745190),(1048,15435948118),(1050,1117025214511497391),(1051,1117025214578606256),(1055,842274297670213779),(1058,138550948356126),(1060,15772238013),(1061,4612231017210057261081),(1062,126456722677824),(1064,9298194943326745714759),(1071,102816082608270),(1072,6567734513308464062525),(1073,74962256091011093334261825),(1074,12550815898),(1076,616563961856321683957622693966),(1078,1135043453391888414),(1086,69823804902845401987997718),(1088,6862706752261812838422),(1089,129204361502862),(1091,1085497266260017296),(1097,131957099716687),(1098,1139544862318485724),(1100,1116999922856960055),(1103,4353949547791953354774),(1105,12685009038),(1109,131951059804241),(1112,78620920307743),(1115,15704383535),(1116,1040428282691068039),(1117,8855301925682266202142),(1124,391856601444900889),(1125,684627416971264024),(1130,69823804902845401920643094),(1131,128655746261056),(1134,126456723005504),(1139,67624327675960),(1140,553996086655246361),(1142,16108044399),(1143,16980541660),(1144,15704383584),(1145,47830836396057),(1147,396364600662482975),(1149,563017031550353505),(1151,391845605254864921),(1152,68723839270941),(1153,66524816048184),(1156,1121528813870252208),(1158,131947905556510),(1162,32437673631766),(1168,9596821526),(1169,1134992873239355453),(1171,4353895520541424082966),(1172,436896997308817433),(1174,43432789852177),(1175,85217989877785),(1180,47832447049754),(1182,837770698042949747),(1194,139104596238397),(1204,4353868498392762802201),(1207,4612240027708249612344),(1214,1121530463808970968),(1221,1121528814205984976),(1226,131956830978078),(1228,4353900032388126924879),(1229,102816282828822),(1230,66524816048153),(1248,544988885588344857),(1262,47832447049742),(1268,15772434634),(1270,7158129430352400441490),(1271,132505111371936),(1273,66498373094883523647758358),(1281,47830836387854),(1290,139104395854000),(1291,103366643630131),(1296,1085473625686147217),(1305,1040455772226904199),(1311,129205569806490),(1312,10133692430),(1316,121509458231453),(1319,128655075172406),(1323,391845606865494045),(1326,544988887064895505),(1329,1121515617918664857),(1334,139104060407965),(1336,6494042137344879288351),(1349,563003285641371677),(1351,1058448728716075162),(1353,106114617417881),(1371,549504033108009025),(1377,11745411214),(1378,1085463728604979342),(1386,1117025214578606255),(1388,114912589840528),(1392,1040432681274695830),(1393,752166012648308758),(1401,16980074653),(1424,43433863667734),(1425,62128917250127),(1436,16644243545),(1442,824256600088977543),(1444,7158178970498392998043),(1446,127008760971398),(1452,1139547061341700271),(1454,139103993348271),(1455,102816082509966),(1461,1058470170803527855),(1468,94016633790494),(1469,132506923581615),(1470,12550750365),(1471,75264635363083714307678358),(1472,12550791325),(1473,15906234534),(1475,139104126623791),(1479,66526963753040),(1482,7986896926),(1490,139104597418171),(1494,96768768655499),(1499,129208119345182),(1506,55012581810496695578968118),(1510,977396031527518352),(1512,68727597850734),(1513,4612235521359776063517),(1515,8892393607397393309752),(1518,62126769504303),(1525,702640713217220636),(1535,1117024664487215270),(1539,129758144053387),(1541,103366643802259),(1554,106115422945455),(1557,103366643802266),(1558,8670843516337842946223),(1559,563012082338488349),(1563,1121528812595069073),(1566,102816082436235),(1567,391843957598208031),(1577,136903225057464),(1579,102816284008587),(1581,132502896591014),(1585,842274297670353043),(1590,1040432681274720431),(1607,139104932995265),(1609,9187582063123052830896),(1613,517946396499173398),(1615,102264782405655),(1623,36574359938862522055385113),(1633,25840603807761),(1634,6442901527),(1644,130307631538351),(1670,68723839295544),(1674,1121528813869990059),(1690,806192165813674015),(1699,95662813470742),(1714,139104395739323),(1718,9150404794861318774800),(1720,114905475383361),(1727,36574359938868021761269782),(1731,139104395952285),(1742,16980467869),(1747,32437673631758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082559 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c02e84cf093d 0x48400c83b7008e 0x52c010808b01ea 0x6fc50a40478026) (w 0x133c24a89988207 0x12141fa85bf0826 0x10fc17281eb1316 0x31c222827103e6)) (q (w 0x16f42ba85950206 0xcd419685af0b4e 0xe1c1c1832b17d6 0x48402382730596) (w 0x13640a580190026 0x4dc07a80210116 0x11e3a085ec8043 0x17c4968da7193d))) (q (q (w 0x18841b785cc818f 0x4c10f8047018e 0x39c2d340478042 0x8402385a30b5e) (w 0x4b405640478026 0x31e0a3805c815b 0x39e1af81990f2d 0x3d602c80f116bd)) (q (w 0x108a081c9dd1272 0x5bc21741218766 0x52e3e28036827b 0x1bba0cac9390ddd) (w 0x83c23c41a3899e 0x29401886a90412 0x182408386950156 0x3c40ca40ab81fe)))) (q (q (q (w 0x2ae055867b0c4e 0xdc40c840f0f5d 0x24002816105b6 0x7ae26b86ee832b) (w 0x654216835d05c9 0x9fc38c872504da 0x7a41ef81c70956 0x7740cc86a90366)) (q (w 0x14bc29980ab0062 0x65616386950aa2 0x68c0ca81eb0cf5 0x7a61038864832b) (w 0x2400680050346 0x1740cac1950156 0x6418880b48347 0x1741908a8f006e))) (q (q (w 0x189c377819500ae 0x81c05580ed002e 0xb1c00680050012 0x1c64031842c816b) (w 0x74c1da82f7086a 0xf7c00b8161016a 0x3b403a836d0366 0x240068005040e)) (q (w 0x3b200bc2c70156 0x1d616381950646 0xe9c08e818f0871 0x2d3205ac27902d6) (w 0x8bc388832315c6 0x73c0ee867b019a 0x1b7c0ca800500ea 0x6203ac6270dde))))) (q (q (q (q (w 0x1c8c11085e516ba 0x93433d8c3f0cf6 0x189c37781cf03ba 0x1d410b808b02ba) (w 0x100c3914161802e 0x8ac06b85e483a7 0x1aa4004800d041e 0x74c33d80fd0062)) (q (w 0x58407681c70e22 0x1b7c16381950956 0x57431386fd0dde 0x5c03a808b0e46) (w 0x1c440e9867a82c3 0x5840d9843d03ba 0x5c03a808b02ba 0x1b7c37786fd0c4e))) (q (q (w 0x1c9200bc195058e 0x9f400f86090122 0x8842f281e30dfa 0x7bc00b820f03e2) (w 0x73c61f87c30e46 0x189a03ac6ef0c4e 0x78a0b0c6ef187e 0x170c02c81c10ed6)) (q (w 0x3340f7892d13ba 0x6ce37780cd1a8e 0x9940cd88b101f5 0x8642f280190dde) (w 0x1bf431381b30d52 0x73c0b080170dbe 0x83c278838103c6 0x5c0f7807502c2)))) (q (q (q (w 0x8cc5bf4075839e 0x4cc04441618032 0x6ce37e86ef0bca 0x53c0de81391585) (w 0x6406381d384c2 0x19ec34787bd0366 0x65436f862700ea 0x14004800d002e)) (q (w 0x1a54247811080eb 0xc444ee41118062 0x11b404c41eb8c4e 0xeb439140999126) (w 0x78e0f1801683e3 0x64313831102c5 0x1400680090fda 0x58e60580ab006e))) (q (q (w 0x2ac36f80990345 0xdc00c85068133 0x3404c8063151e 0x170a031c0ab0dbe) (w 0xdc4ee805f017a 0x1bbc31386df03d6 0x18c34782550cf6 0x24006800502c6)) (q (w 0x1c6405a89e8800b 0x1c44187849707c2 0x6cc00c811103a6 0x1ef436f81950156) (w 0x2840e78627002e 0x140f180750956 0x1b441b3814a8013 0x189c0d986de80c7)))))) (q (q (q (q (q (w 0x49418f826480eb 0xdf2050c0cd0133 0x2d606682650636 0x1bf437786270dbe) (w 0x24b42e14111832a 0xb2452480a9024e 0xe043e18d9d0153 0x2ac00680b10222)) (q (w 0x1b443de80750dbe 0x33400b800511da 0x1822055c6270dde 0x1a5406680ab122a) (w 0x2ae00286ef0c4e 0x2ac33d80cf00c5 0x143de80750012 0x1ef40ca805d002e))) (q (q (w 0x154a004c017000a 0x4dc2ba4017826e 0x2ae476805c80c7 0x44636884cb11d9) (w 0x67209bc23f0025 0xc41ab414b8062 0x65626480fc82c7 0x32ba0cec4c71afd)) (q (w 0x132402e41a3898e 0x74e22e83948367 0x17209dc7db0275 0xd1c02e41e389a6) (w 0x8a40fd867a83d7 0x7ce00884d70f6a 0x1720fdc0890021 0x23ec31642138ee2)))) (q (q (q (w 0x37402e421f8c42 0xcac199828a84ab 0x1c0c11f824b04ca 0x92c0a482648497) (w 0x1d3402e87030dca 0x92e11f801309a6 0x8fc00984d30341 0x49418e837c84d7)) (q (w 0x351a138c0c10f66 0x9c4045822f0322 0x30415186e50666 0xa8c20b80130bd6) (w 0x64601886af047e 0x8cc40c817d0e19 0x164520427d8032 0x8cc00c827d15c2))) (q (q (w 0x1c5c39e826a8517 0x3c0198c5684d7 0x641198755107e 0x1a6c145826a85b7) (w 0x9ae31686d305b6 0x8a6045822900b9 0x8a422f81930e49 0x3343728d470dca)) (q (w 0x64e37a862d0d02 0x7b601b801903d9 0x16a114c6f50c5a 0x40c114428b8002) (w 0x1b9437a862d0d02 0xb6e59187248453 0x280a0c9c2290325 0x8a637a88f301ea))))) (q (q (q (q (w 0x8a4172c8c9006d 0x9ac2f581910d36 0x1b9431686f50326 0x7b437a41918e06) (w 0x17ac138847c8327 0x1b920f6c6e50dea 0x1c0c0c883931646 0x2b540c687e28453)) (q (w 0x1cac369824b0d36 0x1cf438b82290e4a 0x18b437281910326 0x17240e28bac8497) (w 0x33c068892d0f3e 0x76c0a140d18172 0x1f140df826102b2 0x344372426b829e))) (q (q (w 0x1740ac871e81a3 0x92c0a780d104d6 0x64c0f682290e4a 0x1ecc38186e50c5a) (w 0x122a068c1910726 0xcac0a481c504d2 0x34434087030dea 0x1c0c13281910e56)) (q (w 0x28820acc1910726 0x524244812d031a 0x70c38182650656 0xcac101848a8293) (w 0x5242f5822104ca 0x1c0c0ac86af0386 0x6441c987b30e56 0x6ba0a4c0d10d02)))) (q (q (q (w 0xb6a0acc0370032 0x1b9431681590292 0x1a040c883930e06 0xa2c02e40d181a2) (w 0x56610782968293 0x76c01380450411 0x6143ac8122808b 0x2e5436a817d02f6)) (q (w 0x6460a981a7099e 0x47a04ec09d006d 0x17208fc053051a 0x1fc02e419389ea) (w 0x5de0bb8c06835f 0x7b6238845f03e1 0x7c619580951219 0x240a101c1ab1039))) (q (q (w 0x23c402e422984da 0x9a605982cc8497 0x1822135c84500b9 0x47a138c60f0786) (w 0x2a4c00c411f8162 0xbb610781f885b7 0x17f461f8105142d 0x86464d8a8b0d12)) (q (w 0xc4636a80c10dae 0xc6645b82c306cd 0x136237804d0bbd 0x13418dc4bd0bbd) (w 0xa2c1a6808a809b 0x176c22f805d063b 0xa8c13f84cf009a 0x1362ee8b390bbe))))))) (q (q (q (q (q (q (w 0x30dc01483350635 0x23c2ee85d90976 0xa62ef83811672 0x14940c28c930105) (w 0x25c22a85d10052 0xa8c59c804d040a 0x22c04440298bbe 0x20e15a8204809b)) (q (w 0x17643e385db083e 0xa447783b709da 0xe0459c85df0546 0x23e0d08b388053) (w 0x148401f81830789 0x1a3a01fc04b0506 0x30c2e840338066 0xc6e04485dc856b))) (q (q (w 0xc7e0148503007a 0x5541c781bf0189 0x11b42348205006e 0x140c59c838108be) (w 0xc7e18f85db0052 0xc861c0853d0485 0x55419082310409 0x2ce42ee85d909a6)) (q (w 0xa401885d504da 0x174c59c808b00ba 0x2ce42ee808b056a 0x17741ba899a856b) (w 0xc8618f81db0b9a 0x17402d884907d9 0xc8e0ed88650766 0xad418f8b390642)))) (q (q (q (w 0x168c61b80828643 0x176c2ef85d9125a 0xc840438b390b9a 0xa046158d468107) (w 0xbcc0414281820a 0x156c1e0823709e2 0xc8404383810502 0x176c2e6831f056a)) (q (w 0xa62ef80291672 0xa4041c4411a8d 0x21c2e685db0bb2 0x1532014c2b50642) (w 0x81401b81550302 0x117c236846908ca 0x2ce42ed8029056b 0x54c07080368053))) (q (q (w 0xc4350822d0322 0x1adc6b28205003a 0x57c0ec81450f2e 0x4c1518b390506) (w 0x76014838b0022 0x81400e833100f9 0x4c35b82a31aca 0x3a00ec0290716)) (q (w 0xcc43281070212 0x8b41b982ca8067 0x3454102407d9672 0x6b45be817d17ba) (w 0xdc034820f00fa 0x1a84116819102a6 0x7428180330062 0xe2c00880130d6e))))) (q (q (q (q (w 0x13d402e8b390052 0xcc40a4401d803a 0x2ce437384cf011e 0x5340bd407d803a) (w 0x43c0198037024a 0x1884060808f00fa 0x1aec0148b390dae 0x1f600e86e7099e)) (q (w 0xa2a070c04d0dcd 0x1c0c141805d027a 0x3840c986e7099e 0x1b9c2678b3900fa) (w 0x9fc01f401d803a 0x1f6009803f893e 0x156c0d684ab17a5 0xec4082852f07ba))) (q (q (w 0x219403e82a30646 0x4c01881db0d42 0xa459c838b0022 0xc04031407d803a) (w 0x13c409f841d05e6 0x83c113822309e6 0x38606186e680c7 0x43e24f817308ed)) (q (w 0x18c0878d0d01a1 0x23c35184d302aa 0x7459c83810062 0xe3435d86f70c7a) (w 0x1a343738029070a 0x22c070406380fa 0x23c0318672811f 0x266a031c07d1672)))) (q (q (q (w 0x2402047c62103b6 0x20c35140e18432 0x19cc140860101c2 0x1aec01f80d1011e) (w 0xa431080c10dae 0x74031807d0dce 0xad41a0401d9672 0xda00ec01d1672)) (q (w 0xfe59080298206 0x18e2ee81b30bd1 0xdc2dc81750179 0x4c590892d024a) (w 0x203ec61f0daa 0x1bd412b80838722 0x1bcc00986a117a2 0x172047c031044a))) (q (q (w 0x3c400140e1844a 0x4f646488f3006e 0x4fe371862b0d32 0xfca0a2c4fd0002) (w 0x374097814d8922 0xdea0aac22b08a2 0x536115801d029a 0x1aec310849305c9)) (q (w 0x5361158001029a 0x2bcc474810d0bf9 0x53436b861d0552 0x8ac0aa810d852e) (w 0x89400e8163028a 0x1eb20a2c4f501a2 0x5362288829033a 0x427a839101a1)))))) (q (q (q (q (q (w 0x40a2813f029a 0xe4464f414589fa 0x13d427e80d1028a 0x23e04780e10002) (w 0x13f4000813f0021 0x3a41108c3e828b 0x185a074c35901ba 0x112408686a303a6)) (q (w 0x3440a280e9003e 0x21c044800109ea 0x23e112808f0022 0xdc0a7817518b5) (w 0x1b541f4883108da 0x1a8411582410dde 0x89437980130dce 0x2f5a074c0310a62))) (q (q (w 0x43623e84470656 0x51637181330c55 0x9143d282cf0a1d 0x2e1c223837d006e) (w 0x514137822b17ae 0x212c068414d844a 0x5360a2822b029a 0x11b40aac24f006d)) (q (w 0x534060861d103a 0x894115824100ea 0x7407481450a62 0x58c46e414d811e) (w 0x104c10e415f8062 0xdc0a7837d054a 0x1cdc060822b08da 0x53431087010dae)))) (q (q (q (w 0x89400e80e902be 0x23fc33340e9811e 0x1fcc143827b0be6 0x184c075846d006e) (w 0x83c11084490cde 0x23c0748011028a 0x2204337414d803a 0x5ce04380110266)) (q (w 0x5ca0bdc1330d11 0x5ce0a6808f01d2 0x9141df88d50f49 0x99c188417d8356) (w 0x19bc0be80d11206 0x14c4120813300ea 0x3a40088145010e 0x53400e8225011e))) (q (q (w 0x1a7c00f80b682fb 0x740b9817d0266 0x3a4008808f044a 0x70c61640b7829a) (w 0x1854249861704f6 0x207423680371936 0x184c30d861d0fba 0x21c047814d016e)) (q (w 0x40c34640b781d2 0x8842368037113e 0x188438086730dae 0x3a40088087016e) (w 0x5b2047c08f044a 0xf7205bc44f02e2 0xb5c1e784ab0696 0xf4c01b40e98456))))) (q (q (q (q (w 0x6642ce814d9642 0x1b3c0e380b70372 0x25a20b6c62b0dc6 0x5ce38a817185aa) (w 0x304371816d0eda 0x3ba0b6c6f30c56 0x1c54077c031047a 0x5f63798437045e)) (q (w 0x304371816d1a8e 0x7416c86f30c56 0x93c5ff41ad811e 0xa3a0d9c14f038e) (w 0x232401b81b302fa 0x34427c822f0e2a 0x23c00e8699035a 0x5f6379862b0dc6))) (q (q (w 0xb94011814f10bd 0x6c0d6c22f0e2a 0x1bcc31586e302da 0x4f4371416d83b6) (w 0x74e379862b027b 0x5b40e982e30359 0x1bcc371862b02fa 0x157c073416d811e)) (q (w 0x128c0ed81ef038e 0x3cc09140e78026 0x140403e80bb00ca 0x140c0b485ff04ae) (w 0x187c31d81370026 0x2672032c4290daa 0x2a2c2ff810510c2 0x39c3b6806501a2)))) (q (q (q (w 0x23c00981db003a 0x1960b680310d42 0x1f6018823d18d9 0x1ac09280b90201) (w 0x1b5430f807d006e 0x1ae047801303b6 0x6c035876d04ad 0x4c35081db00ca)) (q (w 0x1960b68031011e 0xd2c21e84ab0535 0x17411584c9025e 0x132400e8163176e) (w 0x12ac1e6889480d7 0x2f5c2ae83f3008e 0x10a4223856f06a2 0x13240e6837c80fb))) (q (q (w 0x12bc0fa40bb8182 0x8ac03e806b0176 0x23c0b680650992 0x1f9c31140bb803a) (w 0x8ac03e80bb0c4e 0x19403584c9003a 0xf4203ec08f02da 0x7403e86170182)) (q (w 0x19403584c90062 0x65203ec08f02da 0x17411589c10a0a 0x13e411740bb8992) (w 0x2ec341869f0d4a 0x23c035807d01a2 0x1ae032816d0062 0x188c3a2810d0c4d)))))))) (q (q (q (q (q (q (q (w 0x2ec07480d1176e 0x4145af407d8456 0x52c0408025006e 0xc4047806b00fa) (w 0xb92012c06502da 0x2c8c0ae406b81de 0x76c00e806b00fb 0x674192406b8036)) (q (w 0x114c12880c100d6 0x132412b801b03b6 0xd43c98c2a80d7 0x8bc27f80f109ee) (w 0x1a94353803711e6 0x2040b186170d3e 0x194012806b0296 0x96018808f02da))) (q (q (w 0x20c201ac1450de5 0x652032c3e901ce 0x5c2c2834f06b6 0x3dc16b837d002a) (w 0x1a24479812501f2 0x30409980e90c72 0x109401a822b00ca 0x74012853302be)) (q (w 0x28cc1664017811e 0x6643e982990f46 0x1aec0e380b7087a 0xd61be86e6804b) (w 0x1f6416a80250df1 0xd14097834b006a 0x188406080e900ba 0x1b9c047801d0dae)))) (q (q (q (w 0x5c35187010f9a 0x55437e40258062 0x23c436b845f08da 0x17200bc017004a) (w 0xefc46a40258f9a 0x71c43e4065838e 0x2ee1fd857a80d7 0x19bc23581b904b5)) (q (w 0x184c04781710cee 0x443b884bf0cde 0x172073c01d002e 0x443b880e70a36) (w 0x16841be40e7802e 0x1b8c0dc828e81d3 0x5cc02e84f901a2 0x3be34c86e30c56))) (q (q (w 0x203a079c1cd1251 0xa9404b80f3082a 0x24a204bc22100ca 0x17404b806510a2) (w 0x443b8801d01de 0x5c047846b010e 0x10dc02e409781ce 0x3ce098805c81df)) (q (w 0x1742298d350035 0x39c04b80ef0442 0x25e00b80110ee2 0x280c02c80fb073d) (w 0x19bc00888c9006e 0x39e04b80170c26 0x4404780650279 0x39c04b8017010e))))) (q (q (q (q (w 0xa4464801080cb 0x68c36d40ef8022 0x19409f80ef0052 0x25c11f80170022) (w 0x1684494402981ce 0x23c0148bb700cb 0xa607380170022 0x7c0e7844903f1)) (q (w 0x1dc402e82e30036 0xffc00d40ef8022 0x443b880ef00ba 0x39c04b8017010e) (w 0x88407940978052 0x39c01480970c56 0x5c04380110ee2 0x44099866e8053))) (q (q (w 0x2ec36d4097884a 0x2ee11082cf00d6 0x3e400a809b0b05 0xb84183893913ba) (w 0x24a4139817b08fa 0x109409986d90c72 0x5c0088029012e 0xa7200ac01d011e)) (q (w 0xdc00a80611702 0x2ec47688b704e6 0x51404b81331252 0x23c00e8029084a) (w 0x5600b80870022 0xa6035814108f5 0xa437c82d50069 0xa1415284ab0826)))) (q (q (q (w 0x1c04110805d0dae 0xa407d87d88053 0x27745908059006e 0x188436b805d0686) (w 0x1bf45bd80368053 0x1cdc22f846d038e 0x19cc36b802911e2 0x23c00e8087002a)) (q (w 0x5600b80110ee2 0x168a00bcae10139 0x24b40a78059158a 0x17940a38037024a) (w 0x74591805d1642 0x177c2ee85e90992 0x249c2f04029802a 0xa41c88610806b))) (q (q (w 0x18600a85db0b9a 0x26402e803f0c21 0x18401e406b8992 0x7403585d10052) (w 0x176c2e685e90bba 0x232a030c0150bbe 0x6e405b8199029a 0x17640ce85e1038e)) (q (w 0x177c2ed85e90bba 0x10d4049406b802a 0xcf41ee80a518c6 0x11410480cb1196) (w 0x128c0ed8015004e 0x83c4b78272804f 0x1ac0688365004e 0x17342f4801d0052)))))) (q (q (q (q (q (w 0x18400a85df0bb6 0x17840dc82f4804f 0xd92014c5d9033a 0x1740148045807e) (w 0x18401385d10132 0x17742f484c9003a 0x17542ef85db0b9a 0x180c2f24027802a)) (q (w 0xcac19a83330b46 0x177c2ed801d04ca 0x83c00b4029802a 0xf4256829b018e) (w 0x17742f484c9003a 0x6cc04e4017802a 0xf626480c70992 0xf41b281050935))) (q (q (w 0x34400b8a8b0b96 0x9c05c80870052 0x742e685db0bbe 0x542ea85e90bba) (w 0x9e05a805c802f 0xc42e885e90992 0xc42e880450b9a 0x742ef80870b9a)) (q (w 0xa400b80310bba 0x5e00a85db002a 0x17742f484c90949 0x5c00080298bc6) (w 0xf600a85db002a 0xa600a80170051 0x73c0ed829f0ba1 0x132401486450036)))) (q (q (q (w 0xf400b85dd0bd2 0xa600a85db002a 0x18c06f801f0c89 0xa600a80170052) (w 0x178c01484650bb5 0xa4a00ac015002e 0x74545816f16fa 0x5e26786e70026)) (q (w 0x743738d65084d 0x133c014c6b70026 0x11654585fe807b 0x2f74122825d0ddd) (w 0xdc034820f002e 0x1bd4019819102a6 0x4400986b7007a 0x5411684cf0616))) (q (q (w 0xa4240805c802f 0x68400a4029802e 0xc7201ec0170067 0x224030c28b05a2) (w 0xa601e8029002a 0x34201ec0f5006d 0x5c01480638326 0x494464803c802f)) (q (w 0x10aa014c0c111e6 0x76c00a827f174a 0x11201ec0110026 0xf40688865020a) (w 0x4c0ed801d0dce 0xf600b86a10022 0x43a022c92f10c9 0xf1c0ff856d0576))))) (q (q (q (q (w 0x1f1c06c804b00ae 0x11d424f83a5074e 0xb32025c01504fe 0x1cd4094405785d2) (w 0x90c02381350692 0x540e5809501ca 0x29c03c80d280d7 0x1e6570870d18da)) (q (w 0xdc46481130d11 0x15da03cc06b00f2 0x354561806d00de 0xccc01b8009029e) (w 0x25404688ab1192 0x1e4107847d0656 0xda03cc03d002a 0x1a1c28f80d507fa))) (q (q (w 0xaf4003800b001a 0x1e068801500f2 0x1bf2005c53d00d5 0x1a34136800b0462) (w 0x1e06880070d76 0xcac26d82a70939 0x93c0df856d08fa 0xdc00a86bf002e)) (q (w 0x1be401e86db1192 0x2c59185508017 0x7400386f90db6 0xf4269804b010a) (w 0x76c0224007802e 0x1e01e8017000e 0x72c1218c531799 0x96c005c015012a)))) (q (q (q (w 0x1fc339866f046e 0xf400e84d7000e 0x541918033000f 0xba006c007002e) (w 0xbe00a827f0506 0x2192019c0290cdd 0x30fc2fe81cf020a 0xa434f82191516)) (q (w 0x8dc01780d10066 0xf4003800d0342 0x3600b8015003a 0x68400680290dad) (w 0x1e00a803d000e 0x1a7a006c9211585 0xcdc22f81d50aca 0x14cc298807501d6))) (q (q (w 0x360a7800c802f 0x5c28f823700d5 0x1c00a801d001a 0x38a006c0130182) (w 0xd9c00a84190586 0x3401b846d116e 0x3600380130182 0x5e0a7886900d1)) (q (w 0x5c014c1030cdd 0x23b422f81750daa 0x14c400a820d00ea 0x16da006c007001a) (w 0x10640608cc30632 0xdc23683670daa 0x360038015001a 0x1cdc099830f0415))))))) (q (q (q (q (q (q (w 0x36003800d1062 0x1274076805703ed 0xae417d83af0942 0x21a200bc1c713d2) (w 0x2c0df82371a2a 0x5c47888ed0266 0x5400b83e9002a 0xd9c0e382748017)) (q (w 0x540058037116e 0x19ba005c00d000e 0x93c3d2402f8522 0xf63e780370da2) (w 0xbe4068826d005e 0x20c439b81330d66 0xbe3d286d1002a 0xf433782190925))) (q (q (w 0xdc359802f0d12 0x1e9446e87cf0266 0x3400588310e6e 0x1840684007800e) (w 0x7c4132400b89ea 0x363108015003a 0x32017c181006d 0x2c045400d800e)) (q (w 0x8b400a805d0017 0x34003881b001a 0x12e0618672808b 0x5400e84b5093d) (w 0x11cc1d9884880af 0x16c0458b7907da 0xd1c02b862d00ba 0x11400380150c42)))) (q (q (q (w 0x1943104045801a 0x1c02280110c26 0x1c006881b001a 0x360df8118800f) (w 0x4400a801f0099 0x4426780630062 0x13600380458062 0x23bc06183cd0559)) (q (w 0x9fc00f808b00ce 0x1c0188011002a 0x7404885f280af 0x16b419f80070062) (w 0x1edc26b866f125a 0x1c01880870022 0x13402b805d01a2 0x16ec441804e80af))) (q (q (w 0x2c8402c805f006e 0x15c31086d7024a 0x15e0038031010e 0x71c0b781210eb5) (w 0x15c02fc05b0116 0xafa026c015009a 0x97c16981cf05da 0xcc13d816f0766)) (q (w 0x54045805b147e 0x21c03f804500ba 0x1c02680310022 0x21c008801d01d2) (w 0x1c026803100fe 0x72417580c48067 0x1a22022cc8f012a 0x6ec35982b10882))))) (q (q (q (q (w 0xd9c03a803708be 0x5402288ed0fba 0x11600380330a62 0xcac0e3847d11e1) (w 0x136008809504ea 0xdc0b581bb14e1 0x134476836701d6 0x5400e8045084a)) (q (w 0xcc00380310022 0xdc0e18118808b 0x1143d286d10f9e 0x1e01980070062) (w 0xc6a019c00b0029 0x178a019c033000e 0xcc232846d005e 0xbd400385db002a))) (q (q (w 0x1c2ef801d0bb6 0x176c005822e805f 0x177400a802f0bc2 0x35c404a402f800e) (w 0x1c2ea85df003a 0x177c00e82f5002a 0x52019c0070bb6 0x10041f6403780be)) (q (w 0x5402e808b03b6 0x178423484d3005e 0x1c2ed85dd0066 0x134c0a48014808b) (w 0x1c2ee85e108d2 0x11447b85d0802b 0xcc2f082d5002a 0x177400e85db0b9a)))) (q (q (q (w 0xdc0134015800e 0x17742e884d7003a 0x5401885cd0bb6 0xd400385df005e) (w 0x174426b85db010e 0x177400e80150062 0xe441c94007800e 0x38422c800109ea)) (q (w 0x4240a8800e802b 0x8c001874f020e 0x20c009401d86c6 0x20a2013c4f501a2) (w 0x20c06484511646 0x13f40038019055e 0x1472017c4f501a2 0xd643e8836b0356))) (q (q (w 0xe7a019c4fd0002 0x5d4092803f017a 0x3440008033006b 0x40c414403389ea) (w 0xd62019c0330cde 0x401980cd0722 0x1a32019c4f501a2 0xcc35187cb06d2)) (q (w 0x540038019005e 0x38401384fd0002 0x41c880dc802b 0xda2013c4f501a2) (w 0x54013402f83ce 0xbc402e401581c2 0x1c00c8233029e 0x8544844027802a)))))) (q (q (q (q (q (w 0x7ea019c419037e 0x2e00a800b004e 0x1a24591824f0d29 0x1c00c84a70fae) (w 0xc0c1c4801c802b 0x117c0df80c8803b 0xde66c8114804f 0x34414e89230421)) (q (w 0x59c01b81ed16fa 0x58c2988027037e 0x1c00c814f034e 0x5dc0394015802a) (w 0x9845618cd9037a 0x8fc1d48b4d048a 0x1bf2013c14f000e 0x1a3422f817518b6))) (q (q (w 0x9c00a86d711e2 0x2c0038019029e 0xde299812a802b 0x3ac0df816b0541) (w 0x1c00c87c9149e 0x1a2201fc0150016 0x11606687d70132 0x1c00c81030021)) (q (w 0x2772026c015007e 0xaca02bc38907ae 0x117c3918057038a 0x6418183890dc6) (w 0x2c00a8011000e 0x2641604057807e 0x15c0ea8011019a 0xfc005804d008a)))) (q (q (q (w 0x42022c0150022 0x326c3464035806a 0x1b5c3e588f1006a 0x4401f80cd008a) (w 0x2c0038019002a 0x53c034893c802b 0x1a5201fc0070466 0x129c344845f0302)) (q (w 0x293c0c0867a808b 0x6144f682de809b 0x5d40c0842f0012 0xcc449400981b6) (w 0x117c0048057848a 0x10bc0c282b28013 0x24337801102ea 0x2410688ec8013))) (q (q (w 0x9142e288ec8013 0xfc004804480bf 0x1c01380188013 0xb4c1d980a8804f) (w 0x13c40f282b30166 0x18246ce8c9b041e 0x117c06d8181122a 0x2409b80cd000e)) (q (w 0x117c1c0804d00ae 0xfc050804c807f 0xfe004813708be 0xe9c16482690239) (w 0xb4c1dd83b305f6 0x1acc1598185030e 0x1360038137008b 0xce122803311d9))))) (q (q (q (q (w 0x24542fe8381009a 0x17f2026c137019a 0x4dc0668915008a 0x27ca019c033000e) (w 0x2924026853305f6 0x33448a85fd0736 0x640198a63026e 0xe6c02f80070d66)) (q (w 0x9c01f866f0066 0x2c00380190012 0x60437e4009802a 0x2436b88f108be) (w 0x2c0038019002a 0x185c127802e8013 0x9e10187dc802b 0x184c013822901a1))) (q (q (w 0x5430a824f03ce 0x1f7440e86170c56 0x2440e87dd0302 0x2600580070032) (w 0x1a34005c1030ce5 0x640048834802b 0x1cdc02e4027800e 0x1a240db822e805f)) (q (w 0x6402080130d22 0x1472019c30f000e 0xfe34c86890d16 0x73c0028b230581) (w 0xc54782df0712 0xfc0ba8b6b0766 0x4418780070032 0x5400480270066)))) (q (q (q (w 0x1c00c80330022 0x1b440cf80270012 0xe004822d004e 0x162d6839f032d) (w 0xc3c0038b7b0031 0x8b40d040158012 0x2400180150da2 0xc3c00380190082)) (q (w 0x206c12a40038012 0x9e0018009045a 0x9c5b582f71329 0x1c00c8003002a) (w 0x42a001c009061e 0xc0008009045a 0x2649685c68007 0x28840c6816b065d))) (q (q (w 0x560e18007025a 0x70c00a82630041 0x5600180071526 0xb9c52b87d7096d) (w 0x4b405684b104e2 0xc400880070042 0x2a4c00340278006 0x9c1b184408067)) (q (w 0x5600180150066 0xc413d8167085d 0x75c3e4403f8006 0x27bc1958265171e) (w 0x1c010812d015a 0xcc02780310022 0x23ea01fc03f0006 0xc0188011099e))))))))) (q (q (q (q (q (q (q (w 0x23b4013801f01a2 0x13c0008033007e 0x1c00c80150006 0x20dc11a87608003) (w 0xc41cc818302fe 0xc00380190386 0x2a4c01340158002 0x5400380190006)) (q (w 0x4427a8088804f 0x34400a86d10062 0xc0008027003e 0x21b410780fc8003) (w 0x2b415587bf0c56 0x2a4c01081c1025a 0xc400884cf0c42 0x1c00c80010006))) (q (q (w 0xc0038019017e 0x78c37c40018002 0x5666c8a6c8007 0xb140b28a630511) (w 0x9e0008007093e 0x1c0c37d84d703a1 0x4a019c6730dfa 0x7140da403f8426)) (q (w 0x19cc47880c28083 0x110411a83da808b 0x7c0008007184a 0x3b4053807a803f) (w 0x2d7405182ef001e 0xae41d788830472 0x2dec038881107a6 0x40e389e901aa)))) (q (q (q (w 0x13600380210032 0x3c20681dd0f89 0x6f45d682471172 0x13e000814f1056) (w 0x422a83510081 0xa72020c0070032 0x293c13980cd0132 0x50c01f84250606)) (q (w 0x2c8a02bc0130002 0x10dc128815d0092 0x15c02088ed007e 0x64026804f08d6) (w 0x10600080070042 0x27a024c2330e19 0x640de80490002 0xf245314057800e))) (q (q (w 0x4003810f093e 0x17cc617867a80bf 0x17c06880c30cde 0x124235805711da) (w 0x6f4020808b002e 0x1c01080130032 0x1f6412540418002 0x13602087cd009a)) (q (w 0x12402f80570065 0x1aec0de804d002e 0x6400080210082 0x129a019c013000e) (w 0x235c2688a4f0ec6 0xfe0a180d1007e 0xecc1d384050985 0x1c413c8b5d0872))))) (q (q (q (q (w 0x71c4f4816b01aa 0x10600380190002 0x3c45c784b30d31 0x2d140e78253076a) (w 0xcac56c80d100e6 0x17ec2cb8bad0796 0x40df88870912 0x336406a81630026)) (q (w 0x640a78ac31056 0xf3400a4049800e 0x218a00ac0070032 0x66c00a80d1171e) (w 0x640b1804f0092 0x560198013000e 0x78417389dd0275 0x12602c80130272))) (q (q (w 0x49c08f89ed0235 0x1242928183000e 0x60c0c4818f034a 0xf341468d870a4a) (w 0x423580070032 0xb2c19584428093 0xfa026c3b71492 0xcc02080150092)) (q (w 0x1f644788024802b 0x560198041002a 0x94c3cc80430769 0x20ac52481dd001e) (w 0x1dc06a827d02f2 0x4119830d029e 0xed2012c0070032 0x9640398043009a)))) (q (q (q (w 0x2e0c4be89ed02a2 0x121c1898d150272 0x9d420c81bf05fe 0xfe00080070032) (w 0xfc47681f300b9 0x1c00c80170116 0x4012846b004e 0x2f12013c0150066)) (q (w 0x46c08b88a30162 0x19ec01d8333097a 0x49c00c84d70cde 0x23b402e8053000e) (w 0x9c0de88b900ae 0x6400b808b0026 0xcc0008025000e 0x5c0128045002a))) (q (q (w 0x6400080150116 0x560198013000e 0x35c0c5820f0055 0x15dc1d381dd0a4a) (w 0xc2415e843b00de 0x5ac5ae844f1106 0x6400080210102 0x35a00bcd9d000e)) (q (w 0x1bc00781dd02b2 0x20413b88830612 0xf6c00380190042 0xba012c001002e) (w 0x1f5c5914027868a 0x17410b839709f2 0x6441a86d1062a 0x34400a876d000e)))))) (q (q (q (q (q (w 0x3fc057402b802e 0x3c16381dd019e 0x49c0de8309005a 0x1c00c80250056) (w 0x5e000801707b6 0x9606680390cdd 0x1c00c83bb0231 0x1b8a015c015002e)) (q (w 0x8ba016c6890ec6 0x4c33786770492 0x1a641aa8420805f 0x1740ce80548067) (w 0x4c0198389006e 0x34401680d10eda 0x1ab41c488f6805b 0x94017802d109a))) (q (q (w 0x5c00a80130002 0x109413540178056 0x543b68001002e 0x1db401580270056) (w 0x11341f54017802a 0xfbc23a839b14c6 0x96000800704fe 0x51c49681e30b7d)) (q (w 0x1b6c01e81e2804f 0x540458013004e 0x77406b402b802e 0x1d540008309001e) (w 0x1c1198019000e 0x5841268810805b 0x10c40ee824f001e 0x8cc3aa81b10002)))) (q (q (q (w 0x1852017c0070032 0xbf414a802b1176 0xbc05c80cf001e 0x1d5401280d1005a) (w 0x5c00380190466 0x3400c400f8362 0x3c03f8305000e 0x42c006c015002e)) (q (w 0x1f2007c0150eda 0x9440a1838916b2 0x1c00c800f086e 0x7f400a800d0026) (w 0x54006876d0f4a 0x1b40de87ba801f 0x16fc1ba84b8802f 0x1b6c2c58017004e))) (q (q (w 0x664045801309a6 0x400a800d0ada 0x6400782330eaa 0x22c3d2805d000e) (w 0x7ac0078015001a 0x54006808b0f4a 0x1e940098003001e 0x3c0458015001a)) (q (w 0x5400687a5035e 0x55a001c00f0116 0x41c24d400d8002 0x76c62b8b45001a) (w 0x3600380190002 0x235a007c00300a2 0x1c00c80010996 0x426540138006))))) (q (q (q (q (w 0x122a00ac0070032 0x994209832b037e 0x293c268821b0402 0x3c00e81110026) (w 0x1dc400380190002 0xc00a800d0022 0x8c07d8008801f 0x4400380190712)) (q (w 0x24b42d64013801a 0x239c4aa8272802f 0x6c12685b11ada 0xb3c43e401d8002) (w 0x13dc068801d06fa 0x24b42e085b11ada 0x443b880170012 0x3c0098015001a))) (q (q (w 0x1bc5e240098006 0x8c07d401381f6 0x1bc0368206803b 0x21f2011c00101f6) (w 0x8c15e82b71132 0x640048013003a 0x6c0ef800d000e 0xc0008015001e)) (q (w 0x19bc0ad81f88013 0x3400887710012 0x54007801b039e 0x29742d640098006) (w 0x334337867f0026 0x3c00d81df0012 0x4400380190002 0x260018015001a)))) (q (q (q (w 0x4400084250425 0x169c19a8352801f 0x3c009c01b0046 0x64004861b0c3a) (w 0x540068011000e 0x8c1a140098006 0x19cc662805d0036 0x1aec31086d711e2)) (q (w 0x643b880150012 0xc0068011000e 0x5e26b80168013 0x17400dc20d0221) (w 0x5402d80070032 0x4400b801d8002 0x5e0048003001a 0x6f40378b4903d1))) (q (q (w 0x40b38c3d01f6 0x19b4011c0070032 0x74006801109ae 0x5e0048003002e) (w 0xcd455b837504c9 0x293c01180cd0b5a 0x5c06686690cda 0x5402d800d0022)) (q (w 0x5e00080090006 0x6a00ec00d0351 0x6e00380190002 0x3400b801d0cdd) (w 0x6c000801500b6 0x2aa00bc0030012 0x6400b87b7041a 0x5402d800d000e))))))) (q (q (q (q (w 0x12c00180090002 0x2400a805b0036 0xc00680110002 0x19b401180048013) (w 0xc00680110cee 0x40c00c40058012 0x340088005000e 0x1c00c80290006)) (q (w 0x16001800d0022 0x4c00383690031 0x185c0f3861d001e 0x1c00c80050c36) (w 0x3e001800d0022 0x331402e80350261 0x1b5c33987cb0e6e 0x1c00c800f0c42))) (q (q (w 0xc006800900fe 0x1421282dc801f 0x340048001000e 0x1882002c00f0006) (w 0x1c00c80050016 0xe001800d0022 0xab44ee8425043d 0x1efc18b814300b2)) (q (w 0x70409682ab0476 0x1c00c80010042 0xc01880110ee2 0xc16d80068003) (w 0x2a4c02340018002 0x1c00c8001015a 0x7c00140018006 0x80070032)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h31 h86 h95 h109 h111 h125 h128 h136
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2082559 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1370,(R Z2619 u179 179),(R Z3952 u112 112)⟩,⟨Z388,(R u86 Z1534 86),Z2898,Z4049⟩,⟨Z652,Z1905,(R Z3149 u45 45),(R Z4139 u112 112)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2223,Z3697,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u65 Z125 65),Z1404,(R (R Z2695 u84 84) u114 114),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u65 Z440 65),Z1646,(R (R Z2959 u123 123) u125 125),(R Z4068 u107 107)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z1977,(R (R Z3225 u125 125) u128 128),Z4162⟩,⟨(R Z1176 u95 95),(R (R Z2272 u107 107) u112 112),Z3872,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z1454,Z2755,Z4009⟩,⟨Z519,(R u98 Z1730 98),(R (R Z3016 u90 90) u114 114),Z4093⟩,⟨Z917,Z2056,(R u63 Z3270 63),Z917⟩,⟨Z1216,Z2345,Z3913,Z1216⟩⟩,⟨⟨Z310,(R (R Z1496 u95 95) u125 125),(R u63 Z2815 63),Z4031⟩,⟨Z604,(R u34 Z1800 34),(R Z3093 u188 188),(R Z4111 u103 103)⟩,⟨Z1023,(R u98 Z2148 98),Z3496,Z1023⟩,⟨(R (R Z1282 u81 81) u90 90),Z2499,Z3934,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),Z2636,Z3957⟩,⟨Z401,(R u86 Z1541 86),(R (R Z2909 u119 119) u128 128),(R Z4053 u103 103)⟩,⟨(R u109 Z664 109),(R u34 Z1922 34),Z3187,Z4147⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2229,Z3747,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u65 Z129 65),Z1412,Z2700,(R Z3978 u79 79)⟩,⟨(R u65 Z447 65),(R (R Z1656 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z4075⟩,⟨Z815,(R (R Z1984 u47 47) u167 167),(R u63 Z3232 63),Z4166⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 (R u109 Z2306 109) 111),Z3898,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1466,Z2782,Z4017⟩,⟨Z529,(R u98 Z1736 98),(R u63 Z3024 63),Z4097⟩,⟨Z938,(R (R Z2062 u103 103) u112 112),(R u63 Z3274 63),Z938⟩,⟨(R u86 Z1223 86),(R u109 Z2363 109),Z3917,(R u86 Z1223 86)⟩⟩,⟨⟨Z318,Z1501,(R u63 Z2823 63),Z4035⟩,⟨Z614,(R u98 Z1828 98),Z3112,(R Z4116 u107 107)⟩,⟨(R u86 Z1052 86),(R u98 Z2157 98),Z3582,(R u86 Z1052 86)⟩,⟨(R u18 Z1290 18),(R (R Z2537 u81 81) u114 114),Z3938,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1395,(R (R Z2646 u119 119) u123 123),(R Z3963 u79 79)⟩,⟨Z405,Z1606,Z2918,Z4059⟩,⟨Z712,(R u98 Z1942 98),(R Z3199 u190 190),Z4154⟩,⟨(R u86 Z1126 86),Z2235,Z3817,(R u86 Z1126 86)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1427,Z2733,Z3983⟩,⟨Z486,(R u34 (R u1 Z1666 1) 34),Z2989,(R Z4079 u103 103)⟩,⟨(R (R Z826 u79 79) u112 112),Z2016,(R u63 Z3238 63),(R (R Z826 u79 79) u112 112)⟩,⟨Z1190,(R u111 (R u109 Z2315 109) 111),Z3903,Z1190⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1471 u31 31) u157 157),(R u86 Z2789 86),Z4021⟩,⟨Z546,Z1751,(R u63 Z3031 63),Z4101⟩,⟨Z962,(R u109 Z2096 109),Z3325,Z962⟩,⟨Z1236,Z2375,Z3923,Z1236⟩⟩,⟨⟨(R Z347 u79 79),Z1510,Z2865,(R Z4039 u107 107)⟩,⟨Z618,(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),(R Z4121 u107 107)⟩,⟨(R u86 Z1059 86),Z2178,Z3633,(R u86 Z1059 86)⟩,⟨Z1350,(R u34 (R u18 Z2557 18) 34),Z3943,Z1350⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1400,Z2678,(R Z3967 u79 79)⟩,⟨(R u1 Z423 1),(R (R (R Z1630 u16 16) u31 31) u160 160),Z2946,Z4063⟩,⟨Z720,Z1955,Z3221,Z4158⟩,⟨(R (R Z1151 u31 31) u151 151),Z2265,Z3854,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1442 u84 84) u90 90),(R (R Z2748 u119 119) u125 125),(R Z3993 u103 103)⟩,⟨Z512,(R u98 (R u65 Z1692 65) 98),Z2997,(R Z4085 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,(R u63 Z3266 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1202,Z2341,(R Z3907 u107 107),Z1202⟩⟩,⟨⟨Z300,Z1481,(R u86 Z2799 86),Z4026⟩,⟨Z592,Z1782,Z3071,(R Z4106 u103 103)⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z2122 34),Z3488,(R (R Z967 u81 81) u84 84)⟩,⟨Z1273,(R (R (R Z2458 u16 16) u47 47) u176 176),Z3927,Z1273⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1525 u22 22),(R Z2881 u184 184),Z4045⟩,⟨Z632,(R Z1877 u45 45),(R u63 Z3128 63),(R Z4135 u112 112)⟩,⟨Z1069,(R (R Z2191 u47 47) u171 171),Z3641,Z1069⟩,⟨(R (R Z1364 u31 31) u155 155),Z2607,Z3947,(R (R Z1364 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1375,(R Z2620 u179 179),Z3953⟩,⟨Z394,(R u86 Z1535 86),Z2904,Z4050⟩,⟨(R u109 Z653 109),(R u34 Z1910 34),Z3177,(R Z4140 u112 112)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2224,Z3703,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u65 Z126 65),Z1406,(R (R Z2696 u84 84) u114 114),(R Z3975 u79 79)⟩,⟨(R u65 Z441 65),Z1649,(R (R Z2960 u123 123) u125 125),(R Z4070 u112 112)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R Z1979 u47 47) u167 167),(R (R Z3226 u125 125) u128 128),Z4163⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2274 u107 107) u112 112),Z3895,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1456,Z2767,Z4011⟩,⟨Z522,(R u98 Z1731 98),(R (R Z3017 u90 90) u114 114),Z4094⟩,⟨Z922,(R (R Z2058 u103 103) u112 112),(R u63 Z3271 63),Z922⟩,⟨Z1217,(R Z2354 u45 45),Z3914,Z1217⟩⟩,⟨⟨Z314,(R (R Z1497 u95 95) u125 125),(R u63 Z2817 63),Z4032⟩,⟨Z605,(R u34 Z1801 34),(R Z3094 u188 188),(R Z4112 u103 103)⟩,⟨Z1038,(R u98 Z2151 98),Z3498,Z1038⟩,⟨(R (R Z1283 u81 81) u90 90),Z2511,Z3935,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3958⟩,⟨Z402,Z1542,(R (R Z2910 u119 119) u128 128),(R Z4054 u107 107)⟩,⟨(R Z665 u79 79),(R u98 Z1932 98),Z3194,Z4149⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2230,Z3756,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1413,(R Z2722 u181 181),(R Z3979 u79 79)⟩,⟨(R u65 Z449 65),(R (R Z1657 u95 95) u128 128),Z2965,Z4076⟩,⟨Z817,Z2011,(R u63 Z3233 63),Z4167⟩,⟨Z1182,(R u109 Z2307 109),Z3900,Z1182⟩⟩,⟨⟨Z244,Z1467,(R u86 Z2783 86),Z4018⟩,⟨Z530,(R u98 Z1739 98),(R u63 Z3025 63),Z4098⟩,⟨Z941,Z2064,Z3317,Z941⟩,⟨(R u86 Z1224 86),(R u109 Z2364 109),Z3918,(R u86 Z1224 86)⟩⟩,⟨⟨Z320,Z1503,(R u63 Z2824 63),Z4036⟩,⟨Z615,(R u98 Z1836 98),Z3113,(R Z4118 u107 107)⟩,⟨(R u86 Z1053 86),(R u98 Z2158 98),Z3602,(R u86 Z1053 86)⟩,⟨(R u18 Z1297 18),(R (R Z2538 u81 81) u114 114),Z3939,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1397,Z2647,(R Z3964 u79 79)⟩,⟨Z406,Z1617,Z2919,Z4060⟩,⟨Z713,(R u98 Z1943 98),(R Z3200 u190 190),Z4155⟩,⟨Z1129,Z2240,Z3823,Z1129⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1430,Z2736,Z3985⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),Z2990,(R Z4080 u103 103)⟩,⟨(R (R Z827 u79 79) u112 112),Z2019,(R u63 Z3241 63),(R (R Z827 u79 79) u112 112)⟩,⟨Z1191,(R u111 (R u109 Z2317 109) 111),Z3904,Z1191⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1473 u31 31) u157 157),Z2793,(R Z4022 u103 103)⟩,⟨(R (R Z560 u79 79) u107 107),Z1752,(R u63 Z3035 63),Z4102⟩,⟨Z963,(R u109 Z2109 109),Z3327,Z963⟩,⟨Z1247,(R Z2381 u112 112),Z3924,Z1247⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1512,Z2869,(R Z4041 u112 112)⟩,⟨Z620,(R u98 Z1841 98),(R (R Z3122 u123 123) u128 128),(R Z4122 u107 107)⟩,⟨Z1063,Z2179,Z3635,Z1063⟩,⟨Z1351,(R u34 (R u18 Z2560 18) 34),Z3944,Z1351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1401,Z2679,(R Z3968 u79 79)⟩,⟨(R u1 Z424 1),(R (R (R Z1631 u16 16) u31 31) u160 160),Z2947,Z4064⟩,⟨Z721,Z1964,Z3222,Z4159⟩,⟨(R (R Z1153 u31 31) u151 151),Z2269,Z3866,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1444 u84 84) u90 90),(R (R Z2750 u119 119) u125 125),(R Z3995 u107 107)⟩,⟨Z513,(R u98 (R u65 Z1694 65) 98),Z3003,(R Z4086 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2029,(R u63 Z3267 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u86 Z1210 86),Z2342,(R Z3909 u112 112),(R u86 Z1210 86)⟩⟩,⟨⟨Z307,Z1490,(R u63 Z2808 63),Z4028⟩,⟨Z595,(R (R Z1794 u103 103) u107 107),Z3075,(R Z4108 u103 103)⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3489,(R u18 Z972 18)⟩,⟨Z1274,(R (R (R Z2459 u16 16) u47 47) u176 176),(R Z3928 u103 103),Z1274⟩⟩,⟨⟨Z384,(R u86 Z1528 86),(R Z2883 u184 184),Z4046⟩,⟨(R Z643 u45 45),(R u109 Z1886 109),(R u63 Z3135 63),(R Z4136 u112 112)⟩,⟨(R Z1075 u81 81),(R (R Z2193 u47 47) u171 171),Z3661,(R Z1075 u81 81)⟩,⟨(R (R Z1366 u31 31) u155 155),Z2613,Z3948,(R (R Z1366 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1381,Z2624,Z3955⟩,⟨Z399,Z1536,(R (R Z2906 u119 119) u128 128),Z4051⟩,⟨(R u109 Z654 109),(R u34 Z1911 34),Z3184,Z4143⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2227,Z3706,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u65 Z127 65),Z1407,(R (R Z2697 u84 84) u114 114),(R Z3976 u79 79)⟩,⟨(R u65 Z443 65),(R (R Z1654 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z4073⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R Z1982 u47 47) u167 167),(R (R Z3227 u125 125) u128 128),Z4164⟩,⟨(R (R Z1179 u95 95) u119 119),(R u111 (R u109 Z2303 109) 111),Z3896,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1457,(R Z2779 u22 22),Z4013⟩,⟨Z524,(R u98 Z1732 98),(R u63 Z3019 63),Z4095⟩,⟨Z934,(R (R Z2059 u103 103) u112 112),(R u63 Z3272 63),Z934⟩,⟨Z1218,(R u109 Z2361 109),Z3915,Z1218⟩⟩,⟨⟨Z315,(R (R Z1499 u95 95) u125 125),(R u63 Z2820 63),Z4033⟩,⟨Z606,(R u98 Z1826 98),(R Z3096 u188 188),(R Z4113 u103 103)⟩,⟨(R Z1046 u22 22),(R u98 Z2152 98),Z3524,(R Z1046 u22 22)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2513,Z3936,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3959⟩,⟨Z403,(R u86 Z1546 86),(R Z2911 u128 128),(R Z4056 u112 112)⟩,⟨Z681,(R u98 Z1936 98),Z3196,Z4151⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2232,Z3774,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z172,Z1418,(R Z2726 u181 181),(R Z3980 u79 79)⟩,⟨(R u65 Z452 65),Z1659,Z2966,Z4077⟩,⟨Z820,Z2013,(R u63 Z3234 63),Z820⟩,⟨Z1187,(R u109 Z2309 109),Z3901,Z1187⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1469 u31 31) u157 157),Z2787,Z4019⟩,⟨Z531,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3029 63),Z4099⟩,⟨Z960,Z2067,Z3318,Z960⟩,⟨Z1228,(R u109 Z2365 109),(R Z3919 u79 79),Z1228⟩⟩,⟨⟨Z329,Z1504,(R u63 Z2826 63),Z4037⟩,⟨Z616,(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),(R Z4119 u107 107)⟩,⟨(R u86 Z1057 86),(R u98 Z2160 98),Z3613,(R u86 Z1057 86)⟩,⟨(R u18 Z1306 18),(R (R Z2539 u81 81) u114 114),(R Z3940 u79 79),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1398,Z2652,(R Z3965 u79 79)⟩,⟨(R u1 Z417 1),(R (R Z1628 u31 31) u160 160),Z2921,Z4061⟩,⟨Z718,(R u98 Z1944 98),(R Z3201 u190 190),Z4156⟩,⟨Z1135,Z2242,Z3848,Z1135⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1439,Z2745,Z3987⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1669 1) 34),Z2992,(R Z4081 u107 107)⟩,⟨(R (R Z828 u79 79) u112 112),Z2020,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R (R Z828 u79 79) u112 112)⟩,⟨Z1192,(R (R u109 Z2327 109) u125 125),Z3905,Z1192⟩⟩,⟨⟨(R u86 Z293 86),Z1478,(R u86 Z2794 86),(R Z4023 u107 107)⟩,⟨(R (R Z564 u79 79) u107 107),Z1763,(R u63 Z3036 63),(R (R Z4103 u103 103) u107 107)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2114 u107 107),Z3328,(R (R Z964 u81 81) u84 84)⟩,⟨Z1248,Z2446,Z3925,Z1248⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1513,Z2874,Z4042⟩,⟨Z621,Z1850,(R u63 Z3125 63),(R Z4123 u107 107)⟩,⟨Z1064,Z2180,Z3637,Z1064⟩,⟨Z1356,(R u34 (R u18 Z2561 18) 34),Z3945,Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1402,Z2681,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u65 Z434 65),Z1643,Z2948,Z4066⟩,⟨Z722,Z1965,Z3223,Z4160⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2270 u107 107) u112 112),Z3868,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1446 u84 84) u90 90),(R (R Z2752 u119 119) u125 125),(R Z3999 u112 112)⟩,⟨Z517,(R u98 (R u65 Z1695 65) 98),(R (R Z3013 u90 90) u114 114),Z4091⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,(R u63 Z3268 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u86 Z1211 86),Z2343,Z3910,(R u86 Z1211 86)⟩⟩,⟨⟨Z308,(R Z1494 u95 95),(R u63 Z2811 63),Z4029⟩,⟨Z598,(R (R Z1798 u103 103) u107 107),Z3081,(R Z4109 u103 103)⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3493,(R u18 Z981 18)⟩,⟨Z1277,(R (R (R Z2460 u16 16) u47 47) u176 176),(R Z3929 u107 107),Z1277⟩⟩,⟨⟨Z386,Z1529,(R Z2884 u184 184),Z4047⟩,⟨Z650,(R u109 Z1898 109),(R u63 Z3137 63),(R Z4137 u112 112)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2195 u47 47) u171 171),Z3665,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1367 u31 31) u155 155),(R Z2615 u179 179),(R Z3949 u103 103),(R (R Z1367 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1389 u95 95) u123 123),Z2630,Z3956⟩,⟨Z400,(R u86 Z1540 86),(R (R Z2907 u119 119) u128 128),Z4052⟩,⟨(R u109 Z663 109),(R u34 Z1916 34),Z3185,Z4145⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2228,Z3726,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u65 Z128 65),Z1411,(R (R Z2699 u84 84) u114 114),(R Z3977 u79 79)⟩,⟨(R u65 Z446 65),(R (R Z1655 u95 95) u128 128),(R Z2963 u125 125),Z4074⟩,⟨Z814,(R (R Z1983 u47 47) u167 167),(R Z3229 u128 128),Z4165⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 (R u109 Z2304 109) 111),(R Z3897 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1465,Z2781,Z4015⟩,⟨Z525,(R u98 Z1735 98),(R u63 Z3023 63),Z4096⟩,⟨Z935,(R (R Z2061 u103 103) u112 112),(R u63 Z3273 63),Z935⟩,⟨(R u86 Z1222 86),(R u109 Z2362 109),Z3916,(R u86 Z1222 86)⟩⟩,⟨⟨Z317,Z1500,(R u63 Z2821 63),Z4034⟩,⟨Z612,(R u98 Z1827 98),Z3111,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u86 Z1051 86),(R u98 Z2154 98),Z3553,(R u86 Z1051 86)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2525,Z3937,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1394,(R (R Z2645 u119 119) u123 123),Z3960⟩,⟨Z404,(R Z1549 u90 90),Z2912,Z4057⟩,⟨Z701,(R u98 Z1937 98),Z3197,Z4153⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2233,Z3794,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z185,Z1426,Z2732,Z3981⟩,⟨Z455,(R u34 (R u1 Z1663 1) 34),Z2977,Z4078⟩,⟨(R (R Z825 u79 79) u112 112),Z2014,(R u63 Z3237 63),(R (R Z825 u79 79) u112 112)⟩,⟨Z1189,(R u111 (R u109 Z2313 109) 111),Z3902,Z1189⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1470 u31 31) u157 157),(R u86 Z2788 86),Z4020⟩,⟨Z541,Z1746,(R u63 Z3030 63),Z4100⟩,⟨Z961,(R Z2089 u45 45),Z3321,Z961⟩,⟨Z1235,Z2374,Z3922,Z1235⟩⟩,⟨⟨Z332,Z1507,Z2859,(R Z4038 u103 103)⟩,⟨Z617,(R u98 Z1838 98),(R (R Z3119 u123 123) u128 128),(R Z4120 u107 107)⟩,⟨(R u86 Z1058 86),(R u98 Z2163 98),Z3632,(R u86 Z1058 86)⟩,⟨Z1341,(R u34 (R u18 Z2551 18) 34),Z3941,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1399,Z2670,(R Z3966 u79 79)⟩,⟨(R u1 Z421 1),(R (R (R Z1629 u16 16) u31 31) u160 160),(R Z2934 u185 185),Z4062⟩,⟨Z719,(R u98 Z1948 98),Z3220,Z4157⟩,⟨Z1139,Z2247,Z3849,Z1139⟩⟩,⟨⟨Z194,(R (R Z1441 u84 84) u90 90),(R (R Z2747 u119 119) u125 125),Z3990⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 (R u65 Z1689 65) 98),Z2994,(R Z4082 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,(R u63 Z3265 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1200,Z2329,(R Z3906 u103 103),Z1200⟩⟩,⟨⟨(R Z295 u66 66),Z1479,(R u86 Z2795 86),(R Z4025 u112 112)⟩,⟨Z565,Z1765,(R u63 Z3037 63),(R (R Z4105 u103 103) u112 112)⟩,⟨(R (R Z966 u81 81) u84 84),Z2117,Z3445,(R (R Z966 u81 81) u84 84)⟩,⟨Z1260,(R (R Z2456 u47 47) u176 176),Z3926,Z1260⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1516,(R Z2880 u184 184),Z4044⟩,⟨Z630,Z1852,(R u63 Z3126 63),(R Z4133 u112 112)⟩,⟨Z1065,Z2190,Z3639,Z1065⟩,⟨(R (R Z1363 u31 31) u155 155),Z2594,Z3946,(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1403,Z2690,(R (R Z3970 u79 79) u107 107)⟩,⟨(R u65 Z437 65),Z1644,Z2958,(R Z4067 u103 103)⟩,⟨Z723,Z1968,(R (R Z3224 u125 125) u128 128),Z4161⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2271 u107 107) u112 112),Z3871,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1447,Z2753,Z4007⟩,⟨Z518,(R u34 (R Z1729 u2 2) 34),(R (R Z3015 u90 90) u114 114),Z4092⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2053,(R u63 Z3269 63),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R u86 Z1212 86),Z2344,Z3912,(R u86 Z1212 86)⟩⟩,⟨⟨Z309,(R (R Z1495 u95 95) u125 125),(R u63 Z2814 63),Z4030⟩,⟨Z603,Z1799,(R Z3092 u188 188),(R Z4110 u103 103)⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3495,(R u18 Z985 18)⟩,⟨Z1280,Z2488,(R Z3931 u112 112),Z1280⟩⟩,⟨⟨Z387,Z1530,Z2897,Z4048⟩,⟨(R u109 Z651 109),(R Z1901 u103 103),(R u63 Z3139 63),(R Z4138 u112 112)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2196 u47 47) u171 171),Z3670,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1369,(R Z2616 u179 179),(R Z3950 u107 107),Z1369⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
