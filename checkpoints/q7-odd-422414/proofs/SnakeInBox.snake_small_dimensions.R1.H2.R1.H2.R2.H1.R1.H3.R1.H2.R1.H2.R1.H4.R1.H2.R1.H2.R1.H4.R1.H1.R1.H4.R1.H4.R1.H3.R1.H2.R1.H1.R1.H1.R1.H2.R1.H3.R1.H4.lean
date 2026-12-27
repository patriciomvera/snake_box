import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139104127639757) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 126456052375686) (lf 131951059927056) (lf 126456052375686) (lf 126456052375686)) (node (lf 136901614297241) (lf 16241279054) (lf 136901614297241) (lf 136901614297241)) (lf 1712209)) (node (node (lf 13624270987) (lf 134156727894194) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 12885426206) (lf 1433647) (lf 1433647)) (node (lf 68723570860061) (lf 131956831289446) (lf 68723570860061) (lf 68723570860061)) (lf 136903762026649)) (node (node (lf 954848893111279762) (lf 136904768684216) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 132504104607919) (lf 105565330604086) (lf 132504104607919) (lf 132504104607919)) (lf 811075) (lf 133056343859394)) (node (node (lf 121506840682651) (lf 925761) (lf 121506840682651) (lf 121506840682651)) (node (lf 1548473) (lf 12885688384) (lf 1548473) (lf 1548473)) (lf 14027399367) (lf 136905372803273))) (node (node (node (lf 1597579) (lf 138554573168844) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 100065759117336) (lf 32438747504683) (lf 32438747504683)) (node (lf 136902151184537) (lf 16107044950) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192721)) (node (node (lf 24740957921293) (lf 16712114419) (lf 24740957921293) (lf 24740957921293)) (node (lf 26391433494542) (lf 16107044894) (lf 26391433494542) (lf 26391433494542)) (node (lf 16980091067) (lf 136355146301546) (lf 16980091067) (lf 16980091067)) (lf 1810635)) (node (node (lf 47832447049751) (lf 139104597410012) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (lf 1859779) (lf 893029)) (node (node (lf 88521156264080) (lf 3293449) (lf 88521156264080) (lf 88521156264080)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (lf 15638077641) (lf 59380809351210))) (node (node (node (lf 11208351879) (lf 132507057856689) (lf 11208351879) (lf 11208351879)) (node (lf 58827026554891) (lf 131951596797976) (lf 58827026554891) (lf 58827026554891)) (node (lf 32989308600346) (lf 15435874400) (lf 32989308600346) (lf 32989308600346)) (lf 14564368595)) (node (node (lf 43433863667727) (lf 16712114389) (lf 43433863667727) (lf 43433863667727)) (node (lf 96768768688294) (lf 16643981347) (lf 96768768688294) (lf 96768768688294)) (node (lf 139101174472861) (lf 138554572243056) (lf 139101174472861) (lf 139101174472861)) (lf 16980353237)) (node (node (lf 1253401) (lf 1024121) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 12482887738) (lf 12550856883) (lf 12550856883)) (lf 1745101) (lf 127558852821158)) (node (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (node (lf 101167352135846) (lf 1597536) (lf 101167352135846) (lf 101167352135846)) (lf 58829174300683) (lf 129758144512170))) (node (node (node (lf 9740205152083657170950) (lf 132506722107568) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128654538793098) (lf 10469769244) (lf 128654538793098) (lf 128654538793098)) (node (lf 103366643826842) (lf 16643981408) (lf 103366643826842) (lf 103366643826842)) (lf 14832803989)) (node (node (lf 10403094675) (lf 136905641107641) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 11677728814) (lf 1450033) (lf 1450033)) (lf 106115490054320) (lf 63229100089443)) (node (node (lf 12550643867) (lf 991345) (lf 12550643867) (lf 12550643867)) (node (lf 102816619585683) (lf 138550948364346) (lf 102816619585683) (lf 102816619585683)) (lf 56630151012359) (lf 108807751488355205353373736)) (node (node (lf 100617059360903) (lf 3187075) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526455) (lf 16913031292) (lf 12953526455) (lf 12953526455)) (lf 15906513101) (lf 68727060930667)))) (node (node (node (node (lf 1138823) (lf 139104396091597) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 136349106503696) (lf 2751782921) (lf 2751782921)) (node (lf 12953526425) (lf 16643981390) (lf 12953526425) (lf 12953526425)) (lf 62128917192783)) (node (node (lf 11476885643) (lf 134156727763122) (lf 11476885643) (lf 11476885643)) (node (lf 216198623455920142) (lf 1597470) (lf 216198623455920142) (lf 216198623455920142)) (node (lf 12953559227) (lf 136354877866086) (lf 12953559227) (lf 12953559227)) (lf 136903761928345)) (node (node (lf 30238650343447) (lf 1121530463204868280) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849681) (lf 12214452278) (lf 132503030849681) (lf 132503030849681)) (lf 1630403) (lf 133056612294850)) (node (node (lf 1318945) (lf 794689) (lf 1318945) (lf 1318945)) (node (lf 2007225) (lf 126456722931776) (lf 2007225) (lf 2007225)) (lf 14564270279) (lf 131957033582792))) (node (node (node (lf 106662426919046) (lf 1974385) (lf 106662426919046) (lf 106662426919046)) (node (lf 58827026571307) (lf 105563317338136) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531963) (lf 16643981398) (lf 1531963) (lf 1531963)) (lf 132505178546321)) (node (node (lf 25840603766799) (lf 16980549875) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841342136334) (lf 16643981342) (lf 25841342136334) (lf 25841342136334)) (node (lf 139100906021021) (lf 138554169589866) (lf 139100906021021) (lf 139100906021021)) (lf 1810587)) (node (node (lf 100615582834835) (lf 139104597409980) (lf 100615582834835) (lf 100615582834835)) (node (lf 32439284424723) (lf 136351656640566) (lf 32439284424723) (lf 32439284424723)) (lf 1745091) (lf 57181517660198)) (node (node (lf 352291) (lf 3178789) (lf 352291) (lf 352291)) (node (lf 30790016974870) (lf 138551351017536) (lf 30790016974870) (lf 30790016974870)) (lf 15638143177) (lf 58830449360938))) (node (node (node (lf 11208417415) (lf 132506990739664) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (node (lf 32438948806682) (lf 15704342624) (lf 32438948806682) (lf 32438948806682)) (lf 16443416787)) (node (node (lf 1187857) (lf 16980549845) (lf 1187857) (lf 1187857)) (node (lf 96768768688270) (lf 16912449571) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115557171377) (lf 136355683172466) (lf 106115557171377) (lf 106115557171377)) (lf 16980353229)) (node (node (lf 119307817394327) (lf 1024113) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282388627) (lf 12483035194) (lf 12282388627) (lf 12282388627)) (lf 116561924391106) (lf 127558852591782)) (node (node (lf 30239724216359) (lf 3342691) (lf 30239724216359) (lf 30239724216359)) (node (lf 101167352135830) (lf 16107724912) (lf 101167352135830) (lf 101167352135830)) (lf 15772246155) (lf 129758144315562))) (node (node (node (lf 2730307288387953983499) (lf 63779392733234) (lf 2730307288387953983499) (lf 2730307288387953983499)) (node (lf 128655344099466) (lf 131951865233436) (lf 128655344099466) (lf 128655344099466)) (node (lf 103366643761306) (lf 16912449632) (lf 103366643761306) (lf 103366643761306)) (lf 48384350666774)) (node (node (lf 10403111059) (lf 136905574121688) (lf 10403111059) (lf 10403111059)) (node (lf 26941189333009) (lf 131953073193006) (lf 26941189333009) (lf 26941189333009)) (lf 106115490054304) (lf 106994141370980030466244642)) (node (node (lf 12550627475) (lf 991329) (lf 12550627475) (lf 12550627475)) (node (lf 1515699) (lf 13087801408) (lf 1515699) (lf 1515699)) (lf 109964519030918) (lf 136905372803303)) (node (node (lf 127005875364007) (lf 9663922192) (lf 127005875364007) (lf 127005875364007)) (node (lf 16711622839) (lf 786510) (lf 16711622839) (lf 16711622839)) (lf 15906611405) (lf 110016824881924623227781164)))) (node (node (node (node (lf 1204359) (lf 131957302051020) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 138548129792016) (lf 7046897705) (lf 7046897705)) (node (lf 16711688377) (lf 16912449614) (lf 16711688377) (lf 16711688377)) (lf 53331750412305)) (node (node (lf 13624500363) (lf 2007157) (lf 13624500363) (lf 13624500363)) (node (lf 26391433527334) (lf 639006) (lf 26391433527334) (lf 26391433527334)) (node (lf 106115557187741) (lf 138553901154406) (lf 106115557187741) (lf 106115557187741)) (lf 119311240331416)) (node (node (lf 47830836387863) (lf 2072701) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607889) (lf 12214517814) (lf 132504104607889) (lf 132504104607889)) (lf 1663171) (lf 827491)) (node (node (lf 106113677893785) (lf 3162371) (lf 106113677893785) (lf 106113677893785)) (node (lf 2007229) (lf 131954281152576) (lf 2007229) (lf 2007229)) (lf 15638012103) (lf 136355549880520))) (node (node (node (lf 2617319431) (lf 7584194609) (lf 2617319431) (lf 2617319431)) (node (lf 32438747488267) (lf 10201251864) (lf 32438747488267) (lf 32438747488267)) (node (lf 32989308665898) (lf 16912449622) (lf 32989308665898) (lf 32989308665898)) (lf 114912656949392)) (node (node (lf 43432789811215) (lf 139104933028053) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510375) (lf 16912449566) (lf 97318524510375) (lf 97318524510375)) (node (lf 12953559197) (lf 133057014022256) (lf 12953559197) (lf 12953559197)) (lf 1728715)) (node (node (lf 100615582834823) (lf 139104597278908) (lf 100615582834823) (lf 100615582834823)) (node (lf 63225878470707) (lf 138550679928886) (lf 63225878470707) (lf 63225878470707)) (lf 1679561) (lf 56631426072614)) (node (node (lf 811043) (lf 3309861) (lf 811043) (lf 811043)) (node (lf 30790016876566) (lf 1597518) (lf 30790016876566) (lf 30790016876566)) (lf 1663051) (lf 130307900334251))) (node (node (node (lf 13355901063) (lf 132506990739632) (lf 13355901063) (lf 13355901063)) (node (lf 129204361715851) (lf 138548666662936) (lf 129204361715851) (lf 129204361715851)) (node (lf 103916399648939) (lf 16107044960) (lf 103916399648939) (lf 103916399648939)) (lf 14832836821)) (node (node (lf 2951695242168969052172) (lf 2039929) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 96768768655502) (lf 105564793733166) (lf 96768768655502) (lf 96768768655502)) (node (lf 106115557171361) (lf 138554706460786) (lf 106115557171361) (lf 106115557171361)) (lf 16980353181)) (node (node (lf 119307817394325) (lf 1024097) (lf 119307817394325) (lf 119307817394325)) (node (lf 16308953267) (lf 131953878499386) (lf 16308953267) (lf 16308953267)) (lf 1630279) (lf 127008761233574)) (node (node (lf 30239724199943) (lf 3342697) (lf 30239724199943) (lf 30239724199943)) (node (lf 101167352037526) (lf 16644595832) (lf 101167352037526) (lf 101167352037526)) (lf 1053954476615417994) (lf 129207784521898))) (node (node (node (lf 10403045515) (lf 134706483716307) (lf 10403045515) (lf 10403045515)) (node (lf 3020251149) (lf 136349911810076) (lf 3020251149) (lf 3020251149)) (node (lf 1548349) (lf 16643981413) (lf 1548349) (lf 1548349)) (lf 1777753)) (node (node (lf 12013723795) (lf 136905574121656) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688721) (lf 136351119769646) (lf 62125695688721) (lf 62125695688721)) (lf 106115489988768) (lf 133606435250403)) (node (node (lf 12550627467) (lf 991297) (lf 12550627467) (lf 12550627467)) (node (lf 1548467) (lf 12885540928) (lf 1548467) (lf 1548467)) (lf 7047028807) (lf 132506789404873)) (node (node (lf 100067236438150) (lf 9664315408) (lf 100067236438150) (lf 100067236438150)) (node (lf 106115288719513) (lf 15435874382) (lf 106115288719513) (lf 106115288719513)) (lf 43985767317518) (lf 139104396091627)))) (node (node (node (node (lf 1204363) (lf 138554371817676) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 10200793112) (lf 1400875) (lf 1400875)) (node (lf 16711622809) (lf 786518) (lf 16711622809) (lf 16711622809)) (lf 62127843434513)) (node (node (lf 15944059559947) (lf 139104933028083) (lf 15944059559947) (lf 15944059559947)) (node (lf 26391433527310) (lf 786462) (lf 26391433527310) (lf 26391433527310)) (node (lf 139101174472891) (lf 131957099724906) (lf 139101174472891) (lf 139101174472891)) (lf 1810643)) (node (node (lf 47832447000599) (lf 139104664527069) (lf 47832447000599) (lf 47832447000599)) (node (lf 131953275027600) (lf 12214599734) (lf 131953275027600) (lf 131953275027600)) (lf 1728707) (lf 860261)) (node (node (lf 106113677861009) (lf 3350935) (lf 106113677861009) (lf 106113677861009)) (node (lf 1098981675520901268) (lf 133053792796736) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 14564335817) (lf 1925227))) (node (node (node (lf 10134610055) (lf 508966138500743216) (lf 10134610055) (lf 10134610055)) (node (lf 58827831894059) (lf 10201333784) (lf 58827831894059) (lf 58827831894059)) (node (lf 32989308665882) (lf 827488) (lf 32989308665882) (lf 32989308665882)) (lf 1089987672217763986)) (node (node (lf 43433863553039) (lf 16980582645) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 786467) (lf 97318524510351) (lf 97318524510351)) (node (lf 16980123837) (lf 136355548954736) (lf 16980123837) (lf 16980123837)) (lf 120960373571738)) (node (node (lf 83573018345606) (lf 139104060407996) (lf 83573018345606) (lf 83573018345606)) (node (lf 63225610002451) (lf 105565599039546) (lf 63225610002451) (lf 63225610002451)) (lf 1745097) (lf 127558852821190)) (node (node (lf 1315106069726691362) (lf 3326245) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 30239925518358) (lf 786499) (lf 30239925518358) (lf 30239925518358)) (lf 58829174317131) (lf 129758144512202))) (node (node (node (lf 13356032135) (lf 132506990543024) (lf 13356032135) (lf 13356032135)) (node (lf 102266259726474) (lf 10469621788) (lf 102266259726474) (lf 102266259726474)) (node (lf 103366643826858) (lf 16241279072) (lf 103366643826858) (lf 103366643826858)) (lf 16443449557)) (node (node (lf 2951695242168969052168) (lf 136905641238745) (lf 2951695242168969052168) (lf 2951695242168969052168)) (node (lf 96218677297294) (lf 13087653934) (lf 96218677297294) (lf 96218677297294)) (node (lf 106115557105825) (lf 138555109113976) (lf 106115557105825) (lf 106115557105825)) (lf 1859683)) (node (node (lf 32437673631771) (lf 1024065) (lf 32437673631771) (lf 32437673631771)) (node (lf 16308986035) (lf 136351925076026) (lf 16308986035) (lf 16308986035)) (lf 56630687948871) (lf 1908841)) (node (node (lf 56628540203047) (lf 3342701) (lf 56628540203047) (lf 56628540203047)) (node (lf 1515577) (lf 16912449603) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 1941613))) (node (node (node (lf 11476787339) (lf 134156727894226) (lf 11476787339) (lf 11476787339)) (node (lf 4094042157) (lf 138548935098396) (lf 4094042157) (lf 4094042157)) (node (lf 33539064438813) (lf 16912449637) (lf 33539064438813) (lf 33539064438813)) (lf 53332287348761)) (node (node (lf 14161207443) (lf 136905573990584) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 138550143057966) (lf 106114751783057) (lf 106114751783057)) (lf 106115221553312) (lf 128658297348290)) (node (node (lf 837755303000948874) (lf 925793) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 2007219) (lf 12885606464) (lf 2007219) (lf 2007219)) (lf 4899528713) (lf 136904835915977)) (node (node (lf 126455515504774) (lf 9664462864) (lf 126455515504774) (lf 126455515504774)) (node (lf 136902151184567) (lf 16107044942) (lf 136902151184567) (lf 136902151184567)) (lf 43985767284750) (lf 132507057873101)))))
set_option maxRecDepth 65536 in
private def p1640691 : Prog := (q (q (q (q (q (q (q (q (w 0xce613f80bd0571 0x7ba19dc16702a5 0x3d219ec1450292 0x29a19fc04d00f2) (w 0x98c1694341811e 0x95c18d4343859e 0xd16178800a84af 0x9ba1a3c1b302a5)) (q (w 0x8fa133c06f04ce 0x8c08b426f844e 0x30409c43498232 0xd360de81f08697) (w 0xd3e19281db0661 0x94612a82510631 0xd46153825b0555 0xd4e12c825f0631))) (q (q (w 0xba6170825b05d1 0xba4131825d0631 0xb1c12d82ca84bb 0xd560bf82fe85d3) (w 0xd5e03d80dd01e1 0x7521acc07b03a5 0x2a1adc1430292 0xbb4005435d856e)) (q (w 0xc4412d832285db 0xc5412d832e86bf 0x34408b432f86a6 0x36407943618246) (w 0x5ac10c404b8096 0x33408740d982ce 0x7e60fc81e886c7 0x4621b2c0b9014d)))) (q (q (q (w 0x9921b3c0db01c2 0x1bc000826b04f2 0x24604580910003 0x3aa132c0cd0219) (w 0x23c15e426b8192 0x1dc055427985ae 0xdae0fe81f086d3 0xd1a1b6c11d0499)) (q (w 0x1dc05441b18362 0xdbe02180ea868f 0xdc612780e50491 0x84a0c9c193031d) (w 0x49c126437383ba 0x29604780a486eb 0x54a1bbc19502a5 0x38c120437982c6))) (q (q (w 0x1dc0e5437b8476 0x2da1bfc1d706fb 0x38409e4381812a 0x32c0004383827e) (w 0x95413182ea870b 0x5a40b081d285d7 0xe1e02b811082c3 0x4ea1c4c1db0431)) (q (w 0x39408b438b80ca 0x67c0cd438d81be 0x36c11f438f808a 0xe4e0ab819a8723) (w 0x66a098c1310715 0x5c0ad419b808a 0xae21cac1cf03a2 0x97c15c439784aa))))) (q (q (q (q (w 0x5f6016817c8733 0x3aa1cdc02d02fd 0x96c15c439d8092 0x3cc00980f0873f) (w 0xe8e07f823e8743 0x56a0e0c1490381 0x51c0c7415b8286 0x5d60a28174831f)) (q (w 0x7620c9c1470325 0x7240fd41c7838e 0x1b603681ba8393 0x242099c13306ad) (w 0x9b4037409180d6 0x6ee138826880df 0x1b60e2814100d9 0x2a0a0c149037d))) (q (q (w 0x8c04c41bf8546 0x2660c3817c8047 0xe320bec07103a5 0x49c12741c5810e) (w 0x7ee133827683b3 0x852134c0df0231 0x7ba0b4c21702d2 0x99c13a426d837a)) (q (w 0x9d60d8837084e3 0x5960ea816503a1 0xdc213bc1270235 0x31409f42a38406) (w 0x73c00b807c86af 0x58c1ca401783a2 0x6840a94395839e 0x42409f41a18346)))) (q (q (q (w 0x6540bb833a874b 0xcee0f0837a82ef 0x9321bdc1090481 0x8f2094c22f0252) (w 0x35c11143a78452 0x38412643a98452 0x41e083823e8757 0x54a1d6c0e10495)) (q (w 0x8c411f41ff83fe 0x1fe0ed807e8463 0x5a1d7c22d02a5 0x45a1d8c2410202) (w 0x76c1d843b3824e 0xed606480f08763 0x9321dbc22f047d 0x92a1dcc12f045e))) (q (q (w 0x8dc0a9812f02f6 0xeee0ca82b702d6 0x84c12381050479 0x98c15a83b90776) (w 0x97c15d825b057a 0xeba123c255057e 0x4bc127824d0406 0x90a1d7c2b703c2)) (q (w 0x92a121c105045e 0xeee09783b9845e 0xeec10881050271 0x91c121c243025e) (w 0x96c15e8263056a 0x95415f825f0576 0xeee097824e848f 0x54c08281970479)))))) (q (q (q (q (q (w 0x5dc1d783bb0406 0x98c15a82b702ce 0x97c15d825b057a 0x59e1238255057e) (w 0xae2123c22b0495 0xe5c15f416782ce 0xad413182b8856f 0xe6415d82b70486)) (q (w 0xe7c15e416782ce 0x2e409c416782ce 0xad606381388487 0xfe009803f0015) (w 0x87a04ac09503e5 0x46a15bc1970322 0x37412640938126 0xaee04d80b68237))) (q (q (w 0x4b415ec1030275 0xe5e0b58152857f 0xe6606b82290441 0x7520f4c08f03d1) (w 0xf4005439f80e2 0xebe0dc81cc807b 0xc4a1ddc07b01e9 0x7d21dec2d3011e)) (q (w 0x75c0e541f5812e 0xed603883b4877f 0x7fa1e0c0c90219 0xa400041ff81b2) (w 0x7841094001804e 0x36c1cb823c804f 0x80406e824a8053 0x84c0a380288427)))) (q (q (q (w 0xadc1138221043e 0xa611382210722 0x84e017803104f5 0x84c152802b04f9) (w 0x87e0b581e28427 0xb5415480570535 0xb2412f82c684f7 0x8640bc82068537)) (q (w 0x5940ad4207842a 0xb8c0ab82de82b7 0xb8e0708116856f 0xb8a1c8c15503a9) (w 0x62417f42e381b6 0xbc0bf4189830a 0xf0e091813a872f 0x4ea102c17b0409))) (q (q (w 0x81412643c585c6 0x4c05a42058496 0x93a009c03d001e 0x87c11f43c78362) (w 0x6ec037421f847a 0x2d400f809a80df 0xf2609381388377 0x9221e5c1db0429)) (q (w 0x6d403442498362 0xf3e0fe824a879b 0xcda1e8c1bd0051 0xcde128831b04b6) (w 0x95e175825705c1 0x3c207fc0ff0481 0x7c05842eb81be 0x65c0ff401f816a))))) (q (q (q (q (w 0x2d61208207047a 0x43a0ffc0f90271 0x70a103c12100ae 0x51c01f41c38292) (w 0x51e03282be807f 0xafe0ab8185072d 0x17e001800500bd 0x3e41cbc12f0271)) (q (w 0xc140c2828487a7 0x6ee0dd80b087ab 0xf5e18281570649 0x87a1ecc00f01e9) (w 0x7921edc0f500f6 0x25a0e8c1d102ca 0x7c40f78025804a 0xd34012826c83cb))) (q (q (w 0x7be0ed823c804b 0x9b613f818705f5 0x752069c0d301e1 0x5cc0f9415b82b6) (w 0xd36091834a82e7 0x1a21eec12500d1 0x6c412643df80c2 0xee01d811887c3)) (q (w 0xd841f1c0230231 0x2b409c43e58246 0xf92056c12306c2 0x441ec436181a2) (w 0x1e603c80b687b3 0xdf205bc07b01e1 0x84411e437d8372 0x13403443e58496)))) (q (q (q (w 0xf9409c43e781ea 0xfa60dc81e887cb 0xf921f5c1db002d 0x2a21f2c12f045e) (w 0x89c11e43ed8056 0xf9608283e487df 0xa3602480430519 0xc008809b0165)) (q (w 0x114162409b8102 0x4ea022c28d0512 0x1dc1914289825e 0x124077428d8596) (w 0x95c117825c858b 0xfc601880a88647 0x4e405c82a705f6 0x1c415c80e50646))) (q (q (w 0xfce07180df01e2 0x6dc043836b0625 0xcbc10d80a70682 0x33419181390172) (w 0x894115822f062e 0xb1c15c80e301ca 0x6dc1f5436b87e6 0x33403b821b0622)) (q (w 0xc5405c831707e2 0xcdc12981390452 0x38c072822504ae 0xdac18d83f3058e) (w 0x29a1b5c2b90062 0xc41b582d3038a 0x38c09c80b90572 0x71615382fb01ca))))))) (q (q (q (q (q (q (w 0xdae1e581db0169 0xc1a1f9c1c50645 0x5fa1fac2a70092 0x1ec0e843f782ae) (w 0xb7c131830683a3 0xfee11481ee87f3 0x8fa1fec255060d 0xd2a1ffc229020a)) (q (w 0x202200c0dd01b6 0x89c12640118022 0xc2c12d83068103 0xc2412f83068617) (w 0xc341fc830b07ca 0x5740e3430b87fa 0x5a0aec1cb039a 0x6f401280178422))) (q (q (w 0x71e1fe830c804b 0x23403a80730709 0x41409d41cb8112 0xff601880aa87f3) (w 0x85a1e0c08f0781 0x7c009421783fa 0x4e03d83bb01e2 0x72200fc0e30759)) (q (w 0x62c10c41c983f6 0x58c0e9418b83ba 0x7ee117820482c7 0xeb606e80e101e1) (w 0x28a05ac0b50429 0x63c0d740a380e2 0x45608a80b0831f 0x2d210ac2550559)))) (q (q (q (w 0x1c40a480a90172 0xd3c0aa81d3039e 0xf5415f817f064a 0xcc4142802b060a) (w 0xafc1a68166857f 0x19c12a825f0662 0xafe19b82150212 0x62413e81830501)) (q (w 0x62615f82568307 0x2b606880ad01e1 0x45606081150695 0x1dc18881c503dd) (w 0x94c18a81150572 0x12418d80ef00e2 0xcdc06482a7058e 0x45407b839c822b))) (q (q (w 0x45616382a70192 0x71411f805501cd 0x94418a81230696 0x62408a831b04a6) (w 0x15612b810304ae 0x1341a281230691 0x3f402580d101e6 0x13612b818900aa)) (q (w 0x69202ac2530629 0x8fc11e819502d6 0x1140238286822b 0x11e0ed8240808b) (w 0x45a083c22f020d 0x6ac08c418987c6 0x6840834195849e 0x41c0d181b0838b))))) (q (q (q (q (w 0x932083c2f10252 0x6d4095805904d2 0x4ae0db837e80b3 0xe84029807f0481) (w 0x1fe08080f301e2 0x4060a48143039d 0xbb206bc0d70311 0x62202dc05d00b6)) (q (w 0x6cc151405d81be 0x9e41944143838a 0x9840a183148313 0x98c178825704ba) (w 0x4341da80aa836b 0x9061ca83b0821b 0x7d2128c3f70649 0x260a48009028a))) (q (q (w 0x92a0a2c1db0481 0x1c41c841f587e6 0x95c16d81428483 0xb8412f82e504ba) (w 0xb141544143836a 0x1dc16a80cd0616 0xc220dac25f0592 0x19c109818307ee)) (q (w 0xc840da81270276 0x97c1f282ff065a 0xc2c16282aa836b 0x96c17482d7019a) (w 0x9f610980a884d3 0xa061e480b9018a 0xcbc146833304d2 0x59c0a1825b036a)))) (q (q (q (w 0x29410683e8836b 0xf9418a82c700ee 0x8361fa80ee814b 0x4ec05c806704f9) (w 0x29416981270792 0x832052c2c700ee 0xb1c106c077019a 0x9a414082d284d3)) (q (w 0xc4403b80a5065e 0x6d418982c7062e 0x50c08181670286 0x8f4072805c814b) (w 0x71c16282ac80bb 0xb3403b82d9019a 0x1761df805c836b 0xcac03b81b9036a))) (q (q (w 0x9541668325066a 0xb4a0dac3370212 0x1dc0dc820d00ba 0xc4c16383170622) (w 0x29419b8109036a 0xaf202ec1670286 0x40c12140a5824e 0x49c13b8087014e)) (q (w 0x5541cf80aa836b 0xc9c1f28328841b 0x9ec08942698656 0xb5404780cd0262) (w 0x4c608483e50592 0x15c0c9836d0221 0x51c02f829d035e 0xc00282a302ea)))))) (q (q (q (q (q (w 0x1c40b2815b0362 0x334185804901de 0xb5c17a832f04f2 0x59c09883510596) (w 0x97c12d825504d2 0x160a181c300ba 0xbe419b81450661 0xcca02fc25504be)) (q (w 0x17c002832d07ca 0x70c0a1825f04b6 0x15c089400580ba 0x23c15381470532) (w 0xc52077c317019a 0xc6c19b8253028a 0xb1c07782d28263 0x59c0a180050626))) (q (q (w 0xd5412080a8800b 0xf941e481830172 0xf22077c2130212 0x7640e782110206) (w 0x6d40bf81ab02aa 0xc0c1978283030a 0x294033821301de 0x59c12f825b00be)) (q (w 0x50c0e1805d000a 0x40c00b83c880bf 0x49c083832f03ea 0x17c17881310386) (w 0x50c0e1805d000a 0xfbc0d181e2800b 0x5e08483e504de 0xd4202ec1030511)))) (q (q (q (w 0xca4181827907fa 0xd7c12d82e900ee 0x140b38143002e 0x17e0978142802f) (w 0xd440c2820d0735 0x96c18182790506 0x812052c1670426 0xf9411380ef825e)) (q (w 0x91412d8269014a 0x2ec0e440a584be 0x7ac053811f02de 0xd4402b811103d2) (w 0xac414e82790506 0x84c16b8303063a 0x6cc040410782ce 0x42413781a1025e))) (q (q (w 0x2940a481b7020e 0x9a402e806500ce 0x50c00b825f04b6 0x35a00bc245000a) (w 0x1400b8081824e 0x37411040178286 0xfec0a040a58452 0x296084813b014a)) (q (w 0x41e06e80e50441 0xf5c05581db02f9 0x84c1cd81550616 0x19c14283d5055a) (w 0xc14195808f014a 0x50c12a833705b2 0x29600b800502ce 0x42612f82550661))))) (q (q (q (q (w 0x47e16a808f064d 0x5e00b80a50211 0x140a1812301ad 0x48c15e4017802e) (w 0x35e1d28336814b 0x31413f802f0681 0xb4c02e80d70172 0xe140b8801a81af)) (q (w 0x32c05d80750002 0x44c05380ab013e 0xa9c10980570222 0x194033829904fe) (w 0xbec17782af061e 0xb4c02e8001811e 0x6dc0fc401b8626 0x50c081813b020e))) (q (q (w 0x35c18a801b0636 0x50c169808f0002 0xc4c17d800502ce 0x50a000c017058e) (w 0x1200dc001014a 0x160a180010102 0x14040c04d060d 0x600b80010036)) (q (w 0xe5a002c25b0651 0x5e0a1800101fa 0x2e412d834105ad 0x84c1f28005002e) (w 0x50c0b3805d00ce 0x1402f82b4800b 0x50c07e805d00ce 0x19c1ab40058002)))) (q (q (q (w 0xb641e0807e802f 0x96c12a833704d2 0x59c09f8139023a 0x407e820b000a) (w 0x1c413e401b8286 0x9a41a082d880bf 0x2e4109825b04aa 0x59c10580170036)) (q (w 0x140a1800101fa 0x27e047810c8037 0x16002801b0211 0x140a183610001) (w 0x6e03380c6800b 0x29606380670149 0x27c08e82430681 0x5c017c27f005e))) (q (q (w 0x20409f409f81fa 0x27c1b082d28103 0x27e189814302ce 0x19c02e82530635) (w 0x50c07e82d3005e 0xbec04f83150626 0xbe00281670002 0x2940a183c90101)) (q (w 0x1417d809f005e 0x60a1800101fa 0x95419b81ef04a1 0x39412a83d50616) (w 0x1740b380170426 0xbf2002c1430276 0x3341a38301004a 0xc141528297040e)))))))) (q (q (q (q (q (q (q (w 0x2e40b382d10586 0x84c09f8147000a 0x402e8167002e 0x72c05440058286) (w 0xa6402b8111021e 0xb1c16982a7028e 0x1418782af05de 0x4740b380170426)) (q (w 0x50c09f80b90276 0x961448142800b 0xbe01280050211 0xbc02ac0550635) (w 0x632002c005004a 0x85c0b481b10546 0x582012c1fd0012 0x25c1b9800300fa))) (q (q (w 0x6c411581f30382 0x4dc127824b0352 0x7f40f28009004a 0x76c1eb830a804b) (w 0x1bc00c402f816a 0x274006808302be 0xd401b80a70152 0xab41cd802f0172)) (q (w 0xc7c182828507aa 0x9412a83370566 0x18c00080510012 0x59c00280670426) (w 0xe5c0a1400d8286 0x6400d81428033 0x340848005001a 0xc440ac81cc801b)))) (q (q (q (w 0x9cc083806d037a 0x2ec09c838504ce 0x72c18b80a90172 0x43c1b1808d0112) (w 0x9418d81210222 0xbbc157830f03ce 0x9fc14c82d3058e 0x75c107401985f6)) (q (w 0xc440fb81d3004b 0x1c403b815503e6 0x2a41cd816d010e 0xce41368099014e) (w 0xa9c02b8019062a 0xb1c169829904fe 0x19c109800d05f6 0x59c000800500ca))) (q (q (w 0x160a181030286 0x48c09d804d038d 0x37c0ca400d87ca 0x1409381fd0496) (w 0x3419b81430002 0x50c0818143000a 0x4ec00d8138801b 0x3400281430246)) (q (w 0xcda002c1430206 0x4bc09f800d80fe 0x50c00280fd01ba 0x3f400b827c8033) (w 0x3c403880190172 0x140b380fd01ba 0xf9c01e40178286 0x5c084401981ea))))) (q (q (q (q (w 0x4bc02a8143025e 0x28a00bc143002e 0x37c0f980f1010e 0x7f4127824b0352) (w 0x6e09c80b902ce 0x4ec0338213001a 0x1407e801702ce 0xcda006c1430002)) (q (w 0x21c0b9821101fe 0x19c10980b9014e 0x3f407a801900a6 0x6c006805f00ce) (w 0x4e405c838b0012 0x5c09d80670426 0x50c000800501fa 0x4e403380c702ce))) (q (q (w 0x1407e80170276 0xfc40df40018286 0xd24038805b06ba 0x2607883a10232) (w 0x48c09c80b901a2 0x1407e80010096 0x45412640018286 0x36097822f000b)) (q (w 0x344079803b0011 0xeda004c1390172 0x67c186401781f6 0x55c0cd4019852a) (w 0xb64047832a8037 0xd60748044805f 0xde14a83d70335 0xe0a01dc18707ed)))) (q (q (q (w 0x1160b3803d8182 0xb72025c0df0235 0x30c0c5404d856e 0x16e0fe816880af) (w 0x17612f826305c9 0x18e17d825b0605 0x23c0c4825b0625 0xc12036c10b02ce)) (q (w 0x29a037c2fb04aa 0x42402a407d810e 0x1fe081834a80ab 0xcd2007c00f00f1) (w 0x97c12a832d07ca 0x206082823080f3 0x4605880110165 0x2e405e801302cd))) (q (q (w 0x3ec175823e8107 0xc003804e8113 0x96c03c83328007 0x3e007804e800f) (w 0x1e602e81ef04b9 0x23612e83b904ad 0x3841b88177047d 0x40d2409781ca)) (q (w 0x95c04b825c8133 0x9d2046c08d05b6 0xb8402e808d004e 0x23612b825d05b6) (w 0x9c12b82f10491 0x2341318261062a 0x95c12e822f04ba 0xc8c04b824a804f)))))) (q (q (q (q (q (w 0x98c178825704ba 0x712013c027011a 0x7841f0408d85e2 0xbc411f823b01c2) (w 0x276066839c812f 0x4641118343062e 0x93416381ab034e 0x3dc07080db01f6)) (q (w 0x27e191825d04ae 0x27c0f7801b0621 0xc8c04b819d060e 0x80c046828f054e) (w 0x95c0138261062a 0x23617d82e104ba 0x88c167809d05cd 0x98c0d581a70232))) (q (q (w 0xb7c12b824d011a 0x3ec16080db01ee 0x384046826304ba 0x23413182a10646) (w 0xa84026838e812f 0x1e40d082df0516 0x9741918097047e 0x9c02e82db0406)) (q (w 0x9e046826304ae 0xf1a026c1db0201 0x88a02ec1fd067a 0xe9a03cc0e501ba) (w 0x48c013408d820a 0x2761c681ee812f 0xb8c1b381fd0045 0xf94166401f803e)))) (q (q (q (w 0x27e07c80ac8047 0xa3a02dc05b00b9 0xc4415383070036 0xaa412f82a68037) (w 0x6401b830c80bb 0xde18d8019855a 0x1a2051c1510131 0x48c004405980b2)) (q (w 0xcba004c0f9013e 0x27e09780f90696 0x25401f40a5866e 0x41c03c8141035a) (w 0xc441d78312807f 0x7c40438386812b 0xfc18b81c1012a 0xa9c17d830702ae))) (q (q (w 0x4b414c811d05a6 0x2dc18883ad00e2 0x2407c80dd01e6 0x92c1178352807f) (w 0x15204ac31500aa 0xd2c04a40ad8496 0x74201fc0f9007e 0x2241c080d50386)) (q (w 0x25607c807b016e 0x1a402983a3066d 0xd2c1e9812d01ca 0xd62059c0f90182) (w 0xc440aa8083004a 0xc54136803b02fe 0xbec183802d0166 0x3e401f81f704fe))))) (q (q (q (q (w 0xe8a012c2a705e2 0x55c19b819b033a 0x39418882fb060e 0xf4c09c8013051e) (w 0xa9c01280bf00ce 0xc62012c2f101f2 0x4cc10f802d84b2 0x4fc09d831501ca)) (q (w 0xee07c80a1008a 0x37c18a83db0059 0xec01280f30802 0xf6c052402581f2) (w 0x3e4079840101be 0x8bc0298004805b 0x3040528055002e 0x1601680f9026e))) (q (q (w 0x6200bc2550649 0x2941d1805304aa 0x3941e9802d004a 0x1607c80050272) (w 0x8240a8817b031d 0x2bc01081c303e6 0x25400e809f03a2 0xcfc029800b0112)) (q (w 0x4c06080d3005a 0x2dc06a807b06b6 0x2b2005c0f9000a 0x5415d81d503da) (w 0x13c001800f07b2 0x30406981330012 0xb400580b701be 0x1403d835b0026)))) (q (q (q (w 0x87c052400381f2 0x4fc09d80e50266 0x28407c8003008a 0x37c02f80f08007) (w 0xf4c1e780b9018a 0xc07c8167025e 0x2e41f882ac800b 0x7fc12a806f00e2)) (q (w 0xfcc06f80e501e2 0x2e07c800302ce 0xdc0ce82550035 0x2c19b81ef0746) (w 0x2e001800101f2 0x624036825b05a5 0x1405c80a7001f 0xc400583d307ca))) (q (q (w 0x16001800902ce 0x2603183e500dd 0xd4415383e50429 0x152002c009000a) (w 0xc000832f001a 0x3ba001c00501f2 0x96c1414005845e 0x8b41f0400b84fe)) (q (w 0x1c013400d829e 0x260048026800f 0xdaa006c14b0019 0x8541534013809a) (w 0x660d0837a802b 0xf0a00dc0e30755 0x5e41c4401d820a 0x95413440218796))))))) (q (q (q (q (q (q (w 0xc5a012c02704b6 0x8cc1264007800e 0xa4c1f28290805b 0x95414a825b04be) (w 0x8140d58092806f 0xee060812706ea 0xec060822f065d 0xd9c0d5801a8077)) (q (w 0x6e093803b0272 0x45201dc037051d 0x10201fc22f01b6 0x39a01cc1990072) (w 0xfe40308039020a 0x49c117803f0232 0x7c09c40398252 0xe4197403f818a))) (q (q (w 0x16400d8127007e 0xe400f832e807f 0x6c093803f0276 0xef200dc01b0002) (w 0x3c1f2811f04be 0x97c012400f82ce 0x954017401f8626 0x284013800f05a6)) (q (w 0x45a007c01f011e 0x33c048402584d6 0x3b4075807300ea 0x7600e8026805f) (w 0x7419b81270789 0x76043800f004e 0x3c013801b00a9 0x3241ee81168073)))) (q (q (q (w 0x9c007808706de 0xfe028801d0066 0xecc13b83df0095 0xcc00e8087066e) (w 0x106013800f00a2 0x27400bc0170621 0x4e405c80a900ee 0x1041f28069024a)) (q (w 0x74043803f01ee 0xcc013800f0072 0xbba015c0510056 0x9c1f282f704aa) (w 0xc7c12a830e8067 0x284000828e807f 0x214138815c8083 0xc9403b837d0372))) (q (q (w 0x1c0e1802f07d6 0x22c03580a10006 0xfc11a820b003e 0x7e013803907ca) (w 0x2840208001006d 0x2a000c02b004e 0x3ac07b83c9018a 0x9c1d983e50192)) (q (w 0x70c10e83a88017 0xcdc00181ef07d6 0x95413f402b804e 0x4e400f80c5005f) (w 0xcc01381230732 0x28401581410072 0x3c000800b066e 0x92000c0870072))))) (q (q (q (q (w 0x9c00080f7026a 0x600e8087001e 0x8a005c02f0509 0xc16382e904aa) (w 0x124185400f804e 0x601c800f0002 0x400a400f86a2 0x9c01c800f07ca)) (q (w 0x3e01d80268003 0xc16382550599 0xc4037401d804e 0x96c16b401f802a) (w 0x95416c402385a6 0x2340e1402585a6 0xae00181db07d6 0xbe14f82550531))) (q (q (w 0x2aa015c02b004d 0xac00b8077003e 0x740508001066e 0x54c097802c803f) (w 0xd7a015c0270406 0xc174800106d2 0xbc412d82f4805b 0xde09780268067)) (q (w 0xd4201cc01b004d 0x6c401540318062 0xf9401b8033078e 0x2aa01dc0270057) (w 0xd7a01fc16100e2 0xec185803f07ee 0xf9400480010302 0xb201dc01f004e)))) (q (q (q (w 0xb600f802707ca 0x40ee83650431 0x7a000c02d0076 0xc400080270056) (w 0x24013801f07ca 0xb5412f82d28003 0xc4412f8320803f 0xb600081fa8057)) (q (w 0xee179825f05e1 0xb6013812f0059 0x1540168001065d 0x1f40f840018002) (w 0x20419d8152805b 0x5ac1008376807f 0x8bc11e824b049a 0x1060138105025e))) (q (q (w 0x74a022c39300dd 0x5c026804706f2 0xf9400e807100ee 0xfb400a4049804e) (w 0x13601383e50097 0x13e178825505f1 0xfe01383e5007e 0x132028c105004d)) (q (w 0x2e4062800b0092 0x8e40cb8237016a 0x9c1f2804f007e 0x5340508098807f) (w 0x12a01fc03f02a2 0x74023801700ee 0x4e405c80c50016 0xfc01383e500a2)))))) (q (q (q (q (q (w 0x14411e400b81ca 0x11400b403f8016 0xf94005805103de 0x5e185819d004e) (w 0x28401f81e10145 0x68401a830a807f 0x13c00e8017007e 0x14411f802707ca)) (q (w 0xedc02a400b8016 0x4ac015401780a2 0x41e8802907de 0x9c02a80030536) (w 0x172014c00b00a2 0x1c066830b058a 0x15400d801f0052 0x9c001800b0536))) (q (q (w 0xa6c0158077003f 0xa601380030016 0x5c04c81df02c5 0x7c03880a1001a) (w 0x4bc00580550052 0x2e013800b00aa 0x8a006c0330361 0xba410d80cd0036)) (q (w 0x1c1e782250006 0x7f40138037048e 0x2c1978001066e 0x5c0db802c802f) (w 0x16c05c80090062 0x419b81fd006e 0xf32000c00b065e 0x30409e800d00ae)))) (q (q (q (w 0x40b3802700fe 0xd2c071824d065e 0xcbc0008167004e 0xc04d81ba8013) (w 0xe4013800102ce 0x9c060805b0012 0x26197800102ce 0x9c00483e50009)) (q (w 0x2e0288008800b 0x140048041076d 0x241f2800b0076 0x16013812f004e) (w 0x1400a4009866e 0x3606080548017 0x14013800102ce 0x6e0028054802f))) (q (q (w 0x59c06080030021 0x4a001c0270002 0x3c02180ed01ee 0xc0ed80210032) (w 0x2c4038800b0012 0x9c00081670182 0x154002804f003a 0xf40134003800a)) (q (w 0x9a005c00102ce 0x992007c00907fe 0x1400e8003010e 0x4404b80248023) (w 0x4e408e800f000e 0x9c060800500a2 0x2400d800102ce 0x14403c8138801f))))) (q (q (w 0x9c06c81a50322 0x92007c009001e 0xbc08e8097070e 0x5402880650272) (w 0x1400d800b001e 0x9c00180870012 0x994012400b802e 0x7409c811d012e)) (w 0x24002802700a2 0x2c0038003010e 0x40b38005001a 0x4e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640691 : (runProg 5 (evenMask 217) (s1640691,get4 s1640691 0) p1640691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h64 h86 h90 h95 h109 h111 h123 h125 h128 h143
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u55 := (R u64 (R u63 Z3234 63) 64)
  have u31 := (R u64 (R u63 Z3236 63) 64)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2787,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z967 u81 81) u84 84),Z3914,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1430,(R Z4111 u103 103),Z1430,Z1430⟩,Z2011⟩,⟨⟨(R u65 Z233 65),(R (R Z2960 u123 123) u125 125),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R Z3966 u79 79),Z1129,Z1129⟩,⟨Z1510,Z4154,Z1510,Z1510⟩,Z2265⟩,⟨⟨(R Z507 u66 66),(R (R Z3122 u123 123) u128 128),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1217,Z4035,Z1217,Z1217⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨Z701,(R u64 (R u63 Z3273 63) 64),Z701,Z701⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z4070 u112 112),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,(R u98 Z1826 98),Z2690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2805 u86 86) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z3923,Z1025,Z1025⟩,⟨Z1439,(R Z4120 u107 107),Z1439,Z1439⟩,Z2031⟩,⟨⟨Z261,(R u90 Z2995 90),Z261,Z261⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z3977 u79 79),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R u90 Z1533 90),Z4160,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u111 (R u109 Z2304 109) 111)⟩,⟨⟨Z531,(R (R Z3224 u125 125) u128 128),Z531,Z531⟩,⟨Z1235,Z4046,Z1235,Z1235⟩,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R (R Z825 u79 79) u112 112),Z3357,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1341,Z4077,Z1341,Z1341⟩,(R u98 Z1837 98),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2898,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z3936,Z1039,Z1039⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z4135 u112 112),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩,(R u98 Z2145 98)⟩,⟨⟨Z320,(R u90 Z3007 90),Z320,Z320⟩,⟨(R (R Z1177 u95 95) u119 119),Z4013,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1542,Z4164,Z1542,Z1542⟩,(R u109 Z2361 109)⟩,⟨⟨Z565,(R u64 (R u63 Z3265 63) 64),Z565,Z565⟩,⟨(R u90 Z1262 90),(R Z4053 u103 103),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z917,Z3756,Z917,Z917⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z4086 u112 112),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z1868,(R (R Z2748 u119 119) u125 125)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z2910 u119 119) u128 128),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z3952 u112 112),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4139 u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u98 Z2161 98)⟩,⟨⟨(R u65 Z437 65),Z3113,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1182,(R Z4025 u112 112),Z1182,Z1182⟩,(R (R Z1654 u95 95) u128 128),Z2499⟩,⟨⟨(R u109 Z654 109),(R u64 (R u63 Z3269 63) 64),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1273,Z4064,Z1273,Z1273⟩,Z1765,Z2673⟩,⟨⟨Z960,Z3866,Z960,Z960⟩,⟨(R u90 Z1421 90),Z4102,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u98 Z1943 98),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z973 18),Z3916,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u90 Z1432 90),(R Z4112 u103 103),(R u90 Z1432 90),(R u90 Z1432 90)⟩,Z2019⟩,⟨⟨(R u65 Z237 65),(R (R Z2961 u123 123) u125 125),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1150 u31 31) u151 151),(R Z3968 u79 79),(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩,⟨(R u90 Z1527 90),Z4156,(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2269⟩,⟨⟨Z518,(R Z3123 u128 128),Z518,Z518⟩,⟨Z1218,(R Z4038 u103 103),Z1218,Z1218⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2539 u81 81) u114 114)⟩,⟨⟨Z777,(R u64 (R u63 Z3274 63) 64),Z777,Z777⟩,⟨(R u90 (R u82 Z1329 82) 90),Z4073,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,(R u98 Z1827 98),(R (R Z2696 u84 84) u114 114)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2859,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1027,Z3925,Z1027,Z1027⟩,⟨Z1447,(R Z4122 u107 107),Z1447,Z1447⟩,Z2056⟩,⟨⟨Z308,(R u90 Z2998 90),Z308,Z308⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z3979 u79 79),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1536,Z4161,Z1536,Z1536⟩,(R u111 (R u109 Z2306 109) 111)⟩,⟨⟨Z541,(R (R Z3225 u125 125) u128 128),Z541,Z541⟩,⟨Z1247,Z4048,Z1247,Z1247⟩,(R u98 Z1732 98),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z3488,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z4078,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,(R u98 Z1839 98),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2906 u119 119) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,Z3938,Z1064,Z1064⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z4136 u112 112),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,(R u98 Z2151 98)⟩,⟨⟨Z353,(R u90 Z3010 90),Z353,Z353⟩,⟨(R (R Z1179 u95 95) u119 119),Z4015,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1643,Z4165,Z1643,Z1643⟩,(R u109 Z2363 109)⟩,⟨⟨Z598,(R u64 (R u63 Z3266 63) 64),Z598,Z598⟩,⟨(R u90 Z1264 90),(R Z4056 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z922,Z3774,Z922,Z922⟩,⟨(R (R Z1390 u95 95) u123 123),Z4096,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u109 Z1898 109),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R Z218 u133 133),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z218 u133 133),(R Z218 u133 133)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3957,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4140 u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨(R u65 Z443 65),(R (R Z3118 u123 123) u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1188,Z4030,Z1188,Z1188⟩,(R (R Z1655 u95 95) u128 128),Z2513⟩,⟨⟨(R u109 Z663 109),(R u64 (R u63 Z3270 63) 64),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4066,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R (R Z1794 u103 103) u107 107),Z2678⟩,⟨⟨Z961,(R Z3897 u79 79),Z961,Z961⟩,⟨(R u90 Z1424 90),(R (R Z4105 u103 103) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u98 Z1948 98),Z2779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2802 u86 86) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z985 18),Z3917,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u90 Z1433 90),(R Z4113 u103 103),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2020⟩,⟨⟨(R u65 Z239 65),Z2965,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z3969 u79 79) u103 103),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1529,Z4157,Z1529,Z1529⟩,(R (R Z2271 u107 107) u112 112)⟩,⟨⟨Z519,Z3177,Z519,Z519⟩,⟨Z1228,(R Z4039 u107 107),Z1228,Z1228⟩,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z815,Z3317,Z815,Z815⟩,⟨(R u90 (R u82 Z1332 82) 90),Z4075,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,(R u98 Z1828 98),(R (R Z2699 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z2874 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,(R Z3929 u107 107),Z1037,Z1037⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z4123 u107 107),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩,(R (R Z2059 u103 103) u112 112)⟩,⟨⟨Z309,Z3003,Z309,Z309⟩,⟨Z1156,(R Z3980 u79 79),Z1156,Z1156⟩,⟨(R u90 Z1538 90),Z4162,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u111 (R u109 Z2313 109) 111)⟩,⟨⟨Z546,(R (R Z3226 u125 125) u128 128),Z546,Z546⟩,⟨Z1248,Z4049,Z1248,Z1248⟩,(R u98 Z1735 98),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z3495,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z4080 u103 103),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,Z1852,Z2733⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2907 u119 119) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1065,Z3939,Z1065,Z1065⟩,⟨Z1478,(R Z4137 u112 112),Z1478,Z1478⟩,(R u98 Z2154 98)⟩,⟨⟨(R Z377 u136 136),Z3071,(R Z377 u136 136),(R Z377 u136 136)⟩,⟨(R (R Z1180 u95 95) u119 119),Z4019,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1644,Z4166,Z1644,Z1644⟩,(R u109 Z2365 109)⟩,⟨⟨Z604,(R u64 (R u63 Z3267 63) 64),Z604,Z604⟩,⟨(R u90 Z1265 90),Z4061,(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z1746,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z934,Z3800,Z934,Z934⟩,⟨(R (R Z1392 u95 95) u123 123),Z4100,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R Z1901 u103 103),(R (R Z2752 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2946,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u18 Z1082 18),Z3959,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1500,Z4149,Z1500,Z1500⟩,Z2223⟩,⟨⟨(R u65 Z446 65),(R (R Z3119 u123 123) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1192,Z4032,Z1192,Z1192⟩,(R (R Z1656 u95 95) u128 128),Z2525⟩,⟨⟨(R u109 Z664 109),(R u64 (R u63 Z3271 63) 64),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4067 u103 103),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,(R u34 Z1802 34),Z2679⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z3906 u103 103),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1426,(R Z4108 u103 103),Z1426,Z1426⟩,(R (R (R Z1982 u47 47) u55 55) u167 167),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2804 u86 86) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z3919 u79 79),Z1023,Z1023⟩,⟨(R u90 Z1436 90),(R (R Z4115 u107 107) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2021⟩,⟨⟨Z249,Z2992,Z249,Z249⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z3972 u79 79) u112 112),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1530,Z4158,Z1530,Z1530⟩,(R u111 (R u109 Z2303 109) 111)⟩,⟨⟨Z522,Z3220,Z522,Z522⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z4041 u112 112),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z820,Z3328,Z820,Z820⟩,⟨(R u90 Z1337 90),Z4076,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u98 Z1836 98),Z2700⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2882 u55 55) u184 184),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1038,(R Z3931 u112 112),Z1038,Z1038⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z4133 u112 112),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩,(R Z2114 u107 107)⟩,⟨⟨Z310,(R u90 Z3004 90),Z310,Z310⟩,⟨Z1158,(R Z3999 u112 112),Z1158,Z1158⟩,⟨(R u90 Z1539 90),Z4163,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R (R u109 Z2327 109) u125 125)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R Z3227 u125 125) u128 128),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1251,Z4050,Z1251,Z1251⟩,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z3496,(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z4085 u112 112),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩,Z1855,(R (R Z2747 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2909 u119 119) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z3949 u103 103),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4138 u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z2157 98)⟩,⟨⟨(R Z378 u136 136),Z3111,(R Z378 u136 136),(R Z378 u136 136)⟩,⟨(R (R Z1181 u95 95) u119 119),Z4021,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1646,Z4167,Z1646,Z1646⟩,Z2488⟩,⟨⟨Z621,(R u64 (R u63 Z3268 63) 64),Z621,Z621⟩,⟨(R u90 Z1268 90),Z4063,(R u90 Z1268 90),(R u90 Z1268 90)⟩,Z1763,Z2647⟩,⟨⟨Z935,Z3817,Z935,Z935⟩,⟨Z1394,Z4101,Z1394,Z1394⟩,(R u98 Z1942 98),Z2753⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z2959 u123 123) u125 125),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1087 18),Z3960,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1508,Z4151,Z1508,Z1508⟩,Z2230⟩,⟨⟨(R u65 Z447 65),(R (R Z3120 u123 123) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1216,Z4033,Z1216,Z1216⟩,(R (R Z1657 u95 95) u128 128),(R (R Z2537 u81 81) u114 114)⟩,⟨⟨(R Z665 u79 79),(R u64 (R u63 Z3272 63) 64),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z4068 u107 107),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R u34 Z1803 34),Z2681⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z3909 u112 112),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1427,(R Z4110 u103 103),Z1427,Z1427⟩,(R (R (R Z1983 u47 47) u55 55) u167 167),Z2782⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640691 ok1640691)
