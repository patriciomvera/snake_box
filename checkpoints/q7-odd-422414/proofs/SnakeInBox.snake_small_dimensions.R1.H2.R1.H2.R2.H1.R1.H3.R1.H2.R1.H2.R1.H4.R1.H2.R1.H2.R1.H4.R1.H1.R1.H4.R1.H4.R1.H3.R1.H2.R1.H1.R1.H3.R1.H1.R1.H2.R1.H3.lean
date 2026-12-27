import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 12550856883) (lf 68725987057749) (lf 10604027934)) (node (lf 30238650343447) (lf 33539064438813) (lf 1925227) (lf 983107)) (node (lf 88521357582479) (lf 99739700883462732043010058) (lf 134706416615636) (lf 88521357582479)) (node (lf 12416524425) (lf 16309248211) (lf 3285391) (lf 12416524425))) (node (node (lf 112161730035853) (lf 16443154581) (lf 6376054863) (lf 11677491246)) (node (lf 101715094462613) (lf 4228243487) (lf 68727060930637) (lf 15369683030)) (node (lf 53328528777241) (lf 13758980237) (lf 8255332411) (lf 53328528777241)) (node (lf 7315267629) (lf 423386749323591750) (lf 126453501706256) (lf 7315267629))) (node (node (lf 79724190736521) (lf 100617260679318) (lf 128658297356515) (lf 117659958689846)) (node (lf 32437673615371) (lf 1745097) (lf 7449731119) (lf 1876064)) (node (lf 417827) (lf 113813078204559) (lf 778303) (lf 417827)) (node (lf 4058562945784431820814) (lf 66526426882073) (lf 15369175064) (lf 4058562945784431820814))) (node (node (lf 1269909) (lf 833265998702641304) (lf 495453140528414758) (lf 15369453626)) (node (lf 103914386186389) (lf 126458200129735) (lf 67627683307571) (lf 1876092)) (node (lf 127005338443943) (lf 114912791199944) (lf 3195205) (lf 127005338443943)) (node (lf 97318524526737) (lf 4501428942933745877018) (lf 15369207836) (lf 97318524526737)))) (node (node (node (lf 110511187435657) (lf 1089973376620331187) (lf 121510733389981) (lf 10604118046)) (node (lf 10671562903) (lf 12685107373) (lf 4501501009324950700074) (lf 13825212494)) (node (lf 87971601793174) (lf 129207314784459) (lf 66528306077753) (lf 87971601793174)) (node (lf 58827831894059) (lf 7852499029) (lf 3219847) (lf 58827831894059))) (node (node (lf 43432789794827) (lf 279253966913945638) (lf 53332555800657) (lf 11677728814)) (node (lf 119309428007061) (lf 1548449) (lf 110016824868412175078228012) (lf 133055269191766)) (node (lf 88521357631633) (lf 15906611405) (lf 68727732084845) (lf 88521357631633)) (node (lf 11611234445) (lf 119311441748167) (lf 9664659472) (lf 11611234445))) (node (node (lf 114908697059465) (lf 66524279136297) (lf 860261) (lf 15369420854)) (node (lf 120407194837147) (lf 1876181) (lf 62129856913489) (lf 16241279072)) (node (lf 1482921) (lf 113813011087502) (lf 3178789) (lf 1482921)) (node (lf 97318524477583) (lf 66526963769417) (lf 133051108442136) (lf 97318524477583))) (node (node (lf 1466519) (lf 4501284810151336230938) (lf 127008828350631) (lf 133053390143546)) (node (lf 103914386137229) (lf 7047094345) (lf 134156727894226) (lf 15436021862)) (node (lf 126455515512999) (lf 63227757764691) (lf 3342661) (lf 126455515512999)) (node (lf 11879686289) (lf 120410684874907) (lf 133051376877596) (lf 11879686289)))) (node (node (node (lf 2885804043) (lf 7852204085) (lf 121510263619740) (lf 12214255651)) (node (lf 118208171548823) (lf 12685058205) (lf 130307900137643) (lf 128656685744206)) (node (lf 1318945) (lf 128657491853515) (lf 66528238829624) (lf 1318945)) (node (lf 129205167038635) (lf 14832836821) (lf 95667175669776) (lf 129205167038635))) (node (node (lf 113810124972175) (lf 101717107957927) (lf 436900846807679008) (lf 128654538260526)) (node (lf 7969822190145161576596) (lf 1450145) (lf 7584211047) (lf 15369715802)) (node (lf 10805829777) (lf 61028331806795) (lf 563017031416119356) (lf 10805829777)) (node (lf 15906250925) (lf 118761685827734) (lf 95667712540696) (lf 15906250925))) (node (node (lf 114910844690577) (lf 11511308765289616048152) (lf 1908965) (lf 133053121708086)) (node (lf 12550660251) (lf 56630687948871) (lf 62129454063665) (lf 15704342629)) (node (lf 1876149) (lf 53331750412305) (lf 3211559) (lf 1876149)) (node (lf 96768768655502) (lf 119311441764505) (lf 95667980976156) (lf 96768768655502))) (node (node (lf 1728691) (lf 103916399583387) (lf 127558852591782) (lf 14362001475)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 133605831098546) (lf 15704457322)) (node (lf 3825606697) (lf 133605092925651) (lf 3162451) (lf 3825606697)) (node (lf 63225878470707) (lf 120960977551514) (lf 95668115193886) (lf 63225878470707)))) (node (node (node (lf 112710479126669) (lf 16443154611) (lf 6510338079) (lf 1876003)) (node (lf 14429905047) (lf 4228341807) (lf 129758144315562) (lf 13825441870)) (node (lf 18144022437905) (lf 7315628109) (lf 8389615707) (lf 18144022437905)) (node (lf 128655344107691) (lf 16443416725) (lf 117657408552976) (lf 128655344107691))) (node (node (lf 113260302041231) (lf 828762948696850582) (lf 106993846205060452603936802) (lf 11677958190)) (node (lf 1269787) (lf 680003) (lf 7449960527) (lf 133055537627226)) (node (lf 10805780625) (lf 4058707078566841499662) (lf 1007711) (lf 10805780625)) (node (lf 1433647) (lf 66526426882133) (lf 113259898847256) (lf 1433647))) (node (node (lf 7674638256168252850316) (lf 12416639129) (lf 61029942616135) (lf 113262180548666)) (node (lf 1286173) (lf 127008023060679) (lf 508967238012370992) (lf 16241279077)) (node (lf 30239724199943) (lf 62128917192721) (lf 3211577) (lf 30239724199943)) (node (lf 62125695688745) (lf 119311240331416) (lf 113260167282716) (lf 62125695688745))) (node (node (lf 12147990677) (lf 103366643761306) (lf 66528037642313) (lf 15435874371)) (node (lf 8117414157133615890572) (lf 14564270217) (lf 68727597867061) (lf 1015920)) (node (lf 15637749927) (lf 16309199059) (lf 3342691) (lf 15637749927)) (node (lf 133602945179827) (lf 53332555817037) (lf 113260301500446) (lf 133602945179827))))) (node (node (node (node (lf 4765048839) (lf 133603213631667) (lf 68725987057741) (lf 15369224222)) (node (lf 47830836387863) (lf 68723570860077) (lf 61030211084331) (lf 1015875)) (node (lf 87421577519247) (lf 99740291233316286277107722) (lf 134706416615604) (lf 87421577519247)) (node (lf 15637881001) (lf 6241820755) (lf 3309941) (lf 15637881001))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 6376054815) (lf 113261375242286)) (node (lf 101715094462601) (lf 1548473) (lf 68727060930605) (lf 126458199326806)) (node (lf 53328528777233) (lf 14832771277) (lf 8255266907) (lf 53328528777233)) (node (lf 7315365933) (lf 423386749323591702) (lf 128652524994576) (lf 7315365933))) (node (node (lf 97316511015053) (lf 1515577) (lf 133056343867619) (lf 119858981978166)) (node (lf 50031738740763) (lf 1876169) (lf 62129856946281) (lf 15435874400)) (node (lf 811043) (lf 114363102478534) (lf 67077592039486) (lf 811043)) (node (lf 4058562945234340462606) (lf 66526963769429) (lf 126454038577176) (lf 4058562945234340462606))) (node (node (lf 1466517) (lf 1531963) (lf 495453140528185382) (lf 126456320278586)) (node (lf 103914386186381) (lf 5436416071) (lf 549502933931933746) (lf 128658296356966)) (node (lf 127005875314855) (lf 114912656949392) (lf 3227973) (lf 127005875314855)) (node (lf 11879702697) (lf 4501428942933745811482) (lf 126454307012636) (lf 11879702697)))) (node (node (node (lf 110512261243017) (lf 1482805) (lf 121510666338508) (lf 133051511095326)) (node (lf 12282175639) (lf 12685107357) (lf 4501501009324950503466) (lf 13825253454)) (node (lf 87971601793166) (lf 129207314800843) (lf 66528305946681) (lf 87971601793166)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 83572547584016) (lf 90068884532266470469812234))) (node (node (lf 43432789794823) (lf 279253966913945622) (lf 436900847076180048) (lf 11677769774)) (node (lf 119309428007049) (lf 12416589985) (lf 130307900154029) (lf 14362280022)) (node (lf 10805829789) (lf 14832738445) (lf 68727732084829) (lf 10805829789)) (node (lf 15906218155) (lf 118761685926086) (lf 9664692240) (lf 15906218155))) (node (node (lf 97316510998665) (lf 66524279136281) (lf 893029) (lf 126456051843126)) (node (lf 12550643867) (lf 125358554317000) (lf 62129856913457) (lf 983136)) (node (lf 1876137) (lf 1712209) (lf 3195173) (lf 1876137)) (node (lf 96218744414351) (lf 53332287234073) (lf 10201530392) (lf 96218744414351))) (node (node (lf 1728663) (lf 4501284810151336165402) (lf 127558852821190) (lf 12483231802)) (node (lf 121506572181645) (lf 14027399367) (lf 134156727894194) (lf 15436054630)) (node (lf 126456052383911) (lf 63228026216531) (lf 3211591) (lf 126456052383911)) (node (lf 11879653521) (lf 120960977617098) (lf 10469965852) (lf 11879653521)))) (node (node (node (lf 5033517067) (lf 7852236853) (lf 6510338139) (lf 13825064995)) (node (lf 118209782161559) (lf 12684992669) (lf 129207851638955) (lf 13825343566)) (node (lf 18144022470681) (lf 6241755211) (lf 66527433523256) (lf 18144022470681)) (node (lf 129205167055019) (lf 16443449557) (lf 100065222246416) (lf 129205167055019))) (node (node (lf 113811198713999) (lf 101717107957911) (lf 436899747296051232) (lf 11677859886)) (node (lf 7969822186296669536392) (lf 103366442483872) (lf 7584211023) (lf 126458467762266)) (node (lf 88521223381137) (lf 61028331806791) (lf 563017031415988284) (lf 88521223381137)) (node (lf 15906349229) (lf 118211594469526) (lf 100065759117336) (lf 15906349229))) (node (node (lf 6493974569610265067656) (lf 12416639157) (lf 1941733) (lf 12214796342)) (node (lf 14698143899) (lf 98530627489893313900199942) (lf 508967238281003088) (lf 15705350250)) (node (lf 125356406571176) (lf 62127843434513) (lf 3309863) (lf 125356406571176)) (node (lf 96218677297294) (lf 119311441666201) (lf 100066027552796) (lf 96218677297294))) (node (node (lf 945853788618670228) (lf 102816351084699) (lf 127008761233574) (lf 14630469699)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 2007157) (lf 15704490090)) (node (lf 11879653543) (lf 14430150867) (lf 3318163) (lf 11879653543)) (node (lf 11289920815357093109794) (lf 120410617757850) (lf 100066161770526) (lf 11289920815357093109794)))) (node (node (node (lf 112711552868493) (lf 12685090997) (lf 6376087639) (lf 15704342563)) (node (lf 118209782210711) (lf 4228341791) (lf 129207784521898) (lf 119861129461846)) (node (lf 53328528793625) (lf 14027432139) (lf 8389615675) (lf 53328528793625)) (node (lf 1417261) (lf 9003002018649834406036) (lf 119856431841296) (lf 1417261))) (node (node (lf 113261375783055) (lf 101167352135846) (lf 106994141352965631956762658) (lf 102266795671606)) (node (lf 32437673631771) (lf 811075) (lf 7449960495) (lf 14630715482)) (node (lf 725166411895472272) (lf 4058707078566841466894) (lf 1007679) (lf 725166411895472272)) (node (lf 61026049810471) (lf 53332287348809) (lf 117657945423896) (lf 61026049810471))) (node (node (lf 7674638256168252850312) (lf 101717107875993) (lf 61029808365639) (lf 117660227125306)) (node (lf 3394471143134332141588) (lf 127008023109831) (lf 508966138500743216) (lf 16242221170)) (node (lf 56628540203047) (lf 101553901283135817486237712) (lf 3277113) (lf 56628540203047)) (node (lf 62125695688721) (lf 1794139) (lf 117658213859356) (lf 62125695688721))) (node (node (lf 99516339658901) (lf 102816283967642) (lf 66528037642281) (lf 15704342595)) (node (lf 1302559) (lf 15638012041) (lf 112434528969722038816768052) (lf 16241328242)) (node (lf 12416589993) (lf 133605361377491) (lf 3309929) (lf 12416589993)) (node (lf 12550840499) (lf 68725987057755) (lf 117658348077086) (lf 12550840499))))) (node (node (node (node (lf 1122313) (lf 16308953267) (lf 68725987057693) (lf 126454441230366)) (node (lf 47832447000599) (lf 68723570860061) (lf 61030076801099) (lf 117661569302606)) (node (lf 720663361889681550) (lf 120410416455883) (lf 134705476960436) (lf 720663361889681550)) (node (lf 15637749897) (lf 6241853525) (lf 3252619) (lf 15637749897))) (node (node (lf 25840603766799) (lf 1499191) (lf 6375989279) (lf 117659421818926)) (node (lf 119309428007063) (lf 12685025441) (lf 68726792233005) (lf 128657222615126)) (node (lf 53328528744465) (lf 15906513101) (lf 8255266875) (lf 53328528744465)) (node (lf 11879686315) (lf 423386749323493398) (lf 9664593936) (lf 11879686315))) (node (node (lf 114908697059469) (lf 31339772813337) (lf 133056612303075) (lf 12214599734)) (node (lf 10671595675) (lf 1745101) (lf 62129856946257) (lf 15704342624)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 3326211) (lf 10773348927599370633250)) (node (lf 97318524510375) (lf 53332287332377) (lf 128653061865496) (lf 97318524510375))) (node (node (lf 1728661) (lf 67623924949035) (lf 495452590436827174) (lf 128655343566906)) (node (lf 121506572230797) (lf 5973286983) (lf 549502933931802674) (lf 15435956326)) (node (lf 127005875364007) (lf 1728595) (lf 3260741) (lf 127005875364007)) (node (lf 97318524493969) (lf 4501428942383386017818) (lf 128653330300956) (lf 97318524493969)))) (node (node (node (lf 109962438246537) (lf 7852171315) (lf 121510666338460) (lf 10604183582)) (node (lf 14429659287) (lf 103916399665309) (lf 4501501008774590709802) (lf 15369617486)) (node (lf 87971601760398) (lf 119860593524939) (lf 66528238960728) (lf 87971601760398)) (node (lf 102816082665643) (lf 14832804051) (lf 85771570872336) (lf 102816082665643))) (node (node (lf 43433863667727) (lf 279253966913847318) (lf 436900847076180000) (lf 15369355310)) (node (lf 6789122479188201341064) (lf 1515697) (lf 130307430383788) (lf 14362312790)) (node (lf 88521357598865) (lf 15906480269) (lf 68727329366109) (lf 88521357598865)) (node (lf 12685025453) (lf 972895731106496662) (lf 85772107743256) (lf 12685025453))) (node (node (lf 114910844559501) (lf 66524279119897) (lf 958565) (lf 128655075131446)) (node (lf 14698127515) (lf 1630279) (lf 62129722695761) (lf 1015904)) (node (lf 1482925) (lf 53331750412365) (lf 3309861) (lf 1482925)) (node (lf 96768768688294) (lf 66526963769369) (lf 10201563160) (lf 96768768688294))) (node (node (lf 1466523) (lf 4501284809600976371738) (lf 127558852821158) (lf 12483264570)) (node (lf 121508719730829) (lf 14564270279) (lf 134156727763122) (lf 15704391786)) (node (lf 1384489) (lf 12470512453668838203458) (lf 3162443) (lf 1384489)) (node (lf 797232803100295312) (lf 990912328639266970) (lf 10469998620) (lf 797232803100295312)))) (node (node (node (lf 1155085) (lf 12416622771) (lf 6510338135) (lf 14362001443)) (node (lf 12282224791) (lf 851282596235411612) (lf 129758144512202) (lf 133054732320846)) (node (lf 18144022470673) (lf 6241787981) (lf 8389615731) (lf 18144022470673)) (node (lf 102266259734699) (lf 16443482325) (lf 102264245534736) (lf 102266259734699))) (node (node (lf 113811198828687) (lf 101717107859607) (lf 1859683) (lf 133052584837166)) (node (lf 7969822190145161576584) (lf 581699) (lf 7584210991) (lf 128657491050586)) (node (lf 10805813401) (lf 61028197556295) (lf 563017030879117372) (lf 10805813401)) (node (lf 15906218125) (lf 1777753) (lf 102264782405656) (lf 15906218125))) (node (node (lf 7674566190327676371080) (lf 101717107974297) (lf 2007269) (lf 12214829110)) (node (lf 120409073901723) (lf 118211393167559) (lf 508967238281003056) (lf 917605)) (node (lf 1368103) (lf 62128917192781) (lf 3326251) (lf 1368103)) (node (lf 1450033) (lf 119311374647496) (lf 102265050841116) (lf 1450033))) (node (node (lf 1220629) (lf 103366643826858) (lf 1908841) (lf 786499)) (node (lf 8117414157133615939724) (lf 14027399305) (lf 68727597867123) (lf 16241279088)) (node (lf 12416524455) (lf 133605361361107) (lf 3162467) (lf 12416524455)) (node (lf 102816619602099) (lf 1810525) (lf 102265185058846) (lf 102816619602099)))) (node (node (node (lf 112711552966797) (lf 16443187381) (lf 6376087631) (lf 100067235512366)) (node (lf 1253401) (lf 4228309039) (lf 1941613) (lf 14362083414)) (node (lf 53328528793617) (lf 14832738507) (lf 8255332459) (lf 53328528793617)) (node (lf 4094009387) (lf 1761367) (lf 9664462864) (lf 4094009387))) (node (node (lf 1187857) (lf 101167352135830) (lf 106994141370980030466244642) (lf 12214362166)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 7449927759) (lf 14630748250)) (node (lf 319523) (lf 4058707078016750108686) (lf 909407) (lf 319523)) (node (lf 4058562945784431853606) (lf 66526963769431) (lf 119856968712216) (lf 4058562945784431853606))) (node (node (lf 7674638256168252833928) (lf 12416622745) (lf 61029808136231) (lf 119859250413626)) (node (lf 121506840682651) (lf 117661570236615) (lf 1990771) (lf 983141)) (node (lf 88859811084653856798556166) (lf 114912858316945) (lf 3350935) (lf 88859811084653856798556166)) (node (lf 62125695672337) (lf 67626206978131) (lf 119857237147676) (lf 62125695672337))) (node (node (lf 117108525703317) (lf 1548349) (lf 108807456308923179341512744) (lf 917571)) (node (lf 88521357615255) (lf 1663051) (lf 112434676543674628493180980) (lf 16241361010)) (node (lf 11879653513) (lf 14698602707) (lf 3244397) (lf 11879653513)) (node (lf 133603213615283) (lf 53332555816989) (lf 119857371365406) (lf 133603213615283))))) (node (node (node (node (lf 92919001391241) (lf 16308986035) (lf 121510733455517) (lf 128653464518686)) (node (lf 47832447049751) (lf 12685107381) (lf 4501501009324950700106) (lf 119860592590926)) (node (lf 720663361889681550) (lf 129206509478091) (lf 66528306077785) (lf 720663361889681550)) (node (lf 1400875) (lf 7852466261) (lf 3187075) (lf 1400875))) (node (node (lf 43433863553039) (lf 34638441930775) (lf 53332690018385) (lf 119858445107246)) (node (lf 101715094446217) (lf 1548465) (lf 110016382146554406048989228) (lf 14362214486)) (node (lf 88521357631641) (lf 14027432077) (lf 8255135803) (lf 88521357631641)) (node (lf 12684992683) (lf 423386199232135190) (lf 133050571571216) (lf 12684992683))) (node (node (lf 97316511015049) (lf 66524279136309) (lf 827491) (lf 12214640694)) (node (lf 102815008792731) (lf 1876173) (lf 62129856946225) (lf 917600)) (node (lf 1417385) (lf 114363102445710) (lf 3350935) (lf 1417385)) (node (lf 97318524510351) (lf 66526426865689) (lf 10201464856) (lf 97318524510351))) (node (node (lf 1269911) (lf 4501284810151336230954) (lf 128108608643271) (lf 12483166266)) (node (lf 121508719730843) (lf 5973352521) (lf 549502383035138098) (lf 133056342933606)) (node (lf 100067236446375) (lf 50033618231379) (lf 3293509) (lf 100067236446375)) (node (lf 11879702673) (lf 121510733373595) (lf 10469900316) (lf 11879702673)))) (node (node (node (lf 109962438312073) (lf 4094107701) (lf 121510666272924) (lf 10604216350)) (node (lf 100615985504407) (lf 103916399599773) (lf 130307900334283) (lf 126457662455886)) (node (lf 87421510402190) (lf 128656686547147) (lf 66528238960696) (lf 87421510402190)) (node (lf 129204361732267) (lf 16443416787) (lf 86871082516496) (lf 129204361732267))) (node (node (lf 96217938927759) (lf 279253416822489110) (lf 436900847076114464) (lf 126455514972206)) (node (lf 7969714099905612644488) (lf 1515681) (lf 7584211051) (lf 14630518874)) (node (lf 10805829785) (lf 1695823) (lf 563017031416119388) (lf 10805829785)) (node (lf 11879686285) (lf 118761685926038) (lf 86871619387416) (lf 11879686285))) (node (node (lf 114910844559497) (lf 66524279021593) (lf 1876195) (lf 12214730806)) (node (lf 120409073885339) (lf 47834058006599) (lf 62129722695729) (lf 15436914790)) (node (lf 1876141) (lf 62128917192783) (lf 3326245) (lf 1876141)) (node (lf 96768768688270) (lf 66526426767385) (lf 86871887822876) (lf 96768768688270))) (node (node (lf 1728667) (lf 103916399648939) (lf 1044962122311188646) (lf 13825065027)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 1099011914909499570) (lf 133056611369066)) (node (lf 3825541159) (lf 120410953392339) (lf 3244369) (lf 3825541159)) (node (lf 1466419) (lf 120960977617050) (lf 10603487262) (lf 1466419)))) (node (node (node (lf 95118293082253) (lf 12685058227) (lf 6510338127) (lf 786467)) (node (lf 14429708439) (lf 4228341815) (lf 129758144512170) (lf 13825409102)) (node (lf 53328528793629) (lf 7315529805) (lf 8389615723) (lf 53328528793629)) (node (lf 128654538801323) (lf 14832803989) (lf 113259361976336) (lf 128654538801323))) (node (node (lf 95668115996815) (lf 100617327796375) (lf 63229100089443) (lf 11677925422)) (node (lf 7969822190145161560200) (lf 614467) (lf 7449960551) (lf 14630649946)) (node (lf 10805813393) (lf 4058707078566841499718) (lf 1007727) (lf 10805813393)) (node (lf 8707709976289488486540) (lf 53332287348821) (lf 10201096216) (lf 8707709976289488486540))) (node (node (lf 7674638247921714299016) (lf 12416639145) (lf 1892455) (lf 12482797626)) (node (lf 14698373275) (lf 127007486189767) (lf 508967238280806448) (lf 1876080)) (node (lf 56628003282983) (lf 62128917192777) (lf 3309875) (lf 56628003282983)) (node (lf 62125695688749) (lf 119311374549144) (lf 10469531676) (lf 62125695688749))) (node (node (lf 10537345173) (lf 103366643826842) (lf 66528037642343) (lf 1876035)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 68727597867093) (lf 983152)) (node (lf 11342766217) (lf 14698586323) (lf 3309923) (lf 11342766217)) (node (lf 12282405043) (lf 53332555817045) (lf 10603749406) (lf 12282405043)))) (node (node (node (lf 112161729937549) (lf 16443220149) (lf 6376087583) (lf 102266258800686)) (node (lf 84122774184073) (lf 4228309023) (lf 68727060930667) (lf 14362124374)) (node (lf 18143888220177) (lf 15906480331) (lf 8255332443) (lf 18143888220177)) (node (lf 4094042157) (lf 52232641470487) (lf 15369109520) (lf 4094042157))) (node (node (lf 2951695233922430500872) (lf 101167352037526) (lf 133606435250403) (lf 113261912113206)) (node (lf 50031738724379) (lf 1679561) (lf 7449927727) (lf 827488)) (node (lf 352291) (lf 114912858300615) (lf 909375) (lf 352291)) (node (lf 4058562945784431853582) (lf 53332287348761) (lf 10201333784) (lf 4058562945784431853582))) (node (node (lf 1237141) (lf 12416524441) (lf 495453140528414790) (lf 12483035194)) (node (lf 86322065875085) (lf 126457663258823) (lf 67627817787443) (lf 1876088)) (node (lf 100617059377319) (lf 114912858284177) (lf 3178821) (lf 100617059377319)) (node (lf 11879702701) (lf 4501428942933745877066) (lf 10469769244) (lf 11879702701))) (node (node (lf 1237015) (lf 68723570860085) (lf 128108407095464) (lf 16241279043)) (node (lf 88521357615247) (lf 58829979639883) (lf 134706483601589) (lf 1015928)) (node (lf 15637815465) (lf 16309215443) (lf 3309933) (lf 15637815465)) (node (lf 16308936883) (lf 68725718605853) (lf 10603986974) (lf 16308936883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a2380c37b0755 0xcda381c59d03b6 0x1c161a784b3082e 0x1c1e25884b30d1d) (w 0x12d431780330b41 0xbcc16547098962 0xd2417583448e17 0x1b9425a862e8e1b)) (q (w 0x12c425f86328e1f 0x56c232470f8e1e 0x1b0c23b86ca8e23 0x1c561e685c28e27) (w 0x1bdc36383cd0b8d 0x1c6603382768e2f 0x1c6e019835d0689 0x1c5637487150d85))) (q (q (w 0xf6238ec0c30cbd 0x10fc235471f85e6 0x1c8e1e982ca8e43 0x10c2392c4770a19) (w 0x30c33147278832 0x149c2a147298d66 0x1b941ac85a08e57 0x1cbe25885428e5b)) (q (w 0xfaa398c15508c1 0x5e423f47338616 0xd741af82ca8e6b 0x22c102823c8e6f) (w 0x1cee03684f08e73 0x12a42b185850af9 0x80c11e44a9857a 0x1adc1fe85e68afb)))) (q (q (q (w 0x1cfe062810a8e7b 0x42a3a0c4f30e49 0x9da3a1c10d00ce 0x1d1e103874581a2) (w 0x1d262f881930be9 0x9023a5c2430a21 0x10c23a6c46502aa 0x1d461ac874f824a)) (q (w 0x1d4e25784b70dc9 0x1d5620984150d35 0x1aba3abc0d307dd 0x1d563aa869d0836) (w 0x1d6620984190bf9 0x1d64357841f0bfd 0x1d6e0c481be8eb3 0xdc41d7839309d1))) (q (q (w 0x1d7e10e85048ebb 0x1d8627c827f0a61 0x1d8e0ec847b09a9 0x1d9617582f30761) (w 0x144a3b3c47708c5 0xabc086476988ee 0x176418585e48ed7 0x594236476d8bba)) (q (w 0x1dc6048810c8edf 0x18fa3b9c0350215 0x10ba3bac61d006a 0x106c2fe47778832) (w 0x1dee14b85f48ef3 0x1df632e85190cd9 0x1dfe06580cd0cb9 0x153c15e85470ad1))))) (q (q (q (q (w 0x1e0e16d83428f03 0x1a72391c3d10e45 0x18a23c2c4170842 0x18923c3c689006a) (w 0x1e1c20a8685006a 0x189420a86288f13 0x1b3420986bc8f17 0x1e3e0f782688f1b)) (q (w 0x9023c8c1f1045d 0xef4329479382ca 0x152a3cac6450c82 0x15660a285590b12) (w 0x1b8431c81df02a5 0x1e6601a81ce8f2f 0x18e23cdc5150a65 0x54a3cbc79703c6))) (q (q (w 0x157c15e479d8d42 0x1e8637081528f3f 0x1e8e30484b30bf1 0x151e0a285470a9d) (w 0x153e13c806d04e9 0x22408447a5831a 0x17fa3d4c0d10f4f 0x18ea3d5c423082a)) (q (w 0x35408747ad8f52 0x197c20a865a8f5f 0x1ece0c984988f63 0x4223dac035021d) (w 0x10fc24b47b7812e 0x16c401a85b88f73 0x1ef606981088f77 0xf823dfc43f09e1)))) (q (q (q (w 0xa6c30f47c186d6 0xa642fa47c38be2 0x17ea3e1c7c30542 0x107c34d47798ef2) (w 0x181a3bcc7790846 0x17e23e2c609095e 0x181a3e3c605097a 0x150a3e4c5f90972)) (q (w 0x10642fd47cb8a2a 0x18123d5c7ab0d3a 0x181a3e6c6c30832 0x1b123e7c60b086e) (w 0x106436487d1886e 0x106436047cf8f9e 0x115427447d38c06 0xa840e047d5889e))) (q (q (w 0xf441b983ae8faf 0x12dc25886ec8fb3 0x57c0f181d08fb7 0x181405d85e28fbb) (w 0x7d413a47df8cc6 0x80411e47e1850e 0x18ca3f2c08b0fc7 0x18c23f3c6ed0976)) (q (w 0x1f9e3f384b5095e 0x1fa631283bd0c6d 0x1fae31484bb0d89 0x177c36683ff0d5d) (w 0xb0416283628fdb 0x1fc627a85108fdf 0x9aa3f9c0850459 0x177c3fac2850312)))))) (q (q (q (q (q (w 0x2e406a80c90cbe 0x9823fbc5410a72 0x14423fcc147029a 0x7c413447fb8782) (w 0x197c05d82850ffb 0x200624f84888fff 0x200e24f847709a5 0x2016321815b0d65)) (q (w 0x14ba403c3cd0a21 0x7c42714809893e 0x203606281089017 0x200a407c34b068d) (w 0x86c13b48038a7a 0x61c0e14811842a 0x1a2420e86ae9027 0x205e27a860c902b))) (q (q (w 0x14e4272839f0455 0xbe4006439f8a82 0x205e40b860e9033 0xb8240dc2850f35) (w 0xf34219481d85d6 0x20861ac84d6903f 0x14d2403c24b100d 0x7c41334823893e)) (q (w 0x20741a248258d92 0x61c135481d8692 0x662414c1cf104f 0xe34208482b834a) (w 0x20be0f7822a905b 0x18da418c1550459 0x18fa419c66b0312 0xfba41ac645082e)))) (q (q (q (w 0x105c343483781aa 0x144240ac8150826 0x92c2d748398496 0x14e40f8826c9077) (w 0x56c0e1483d8a82 0x21061858494907f 0x177a221c44f0885 0x197c06287ed1036)) (q (w 0x210e3ac86cd01a2 0x1b2c125812f0b7d 0x211e1858348908b 0x1a121cfc4f5073d) (w 0xc2c424c689082a 0x136a425c7850eaa 0x10642fc484d86b2 0x10942ff484f882e))) (q (q (w 0xc2c427c84f0d12 0x64c0e748518eb2 0x21560f8822890a7 0x16fa42bc35909b1) (w 0x17ca42cc5af0832 0x139a42dc6450832 0x1c0c0df485d83e2 0x76c0df485f8d8e)) (q (w 0x218e06983f290c3 0xfca424c7851091 0x20fa432c0d706fa 0x422433c5410a7a) (w 0x21ae1f9886980d6 0x8aa436c15b0381 0x21c6125886f8102 0xeb6391808d0759))))) (q (q (q (q (w 0x21ce31484190be1 0x181a43ac0d707dd 0x20f243bc6c50832 0x21e6364865f0312) (w 0x21ee0d381ad039d 0x119243ec173039d 0xd94273487f8a7a 0x220e0bb846e9103)) (q (w 0x8a2219c3590865 0x14f40df488583de 0x104c32f48878a82 0x222606980d10cba) (w 0x222e36184130d65 0x14422b8c5870ae1 0x161c2b6488d89e6 0x223e27a86988adb))) (q (q (w 0x144a448c30b07e5 0x13cc287489388ea 0x225e03783f0912b 0xbb416f489987d6) (w 0xfca44dc3b3075e 0x127c26b489d86f6 0x5a40ba823c913f 0x228e16d83489143)) (q (w 0xb2a452c4770a1d 0x1d941d788a78722 0xd41a247658646 0x22ae03383ae9153) (w 0x34c08748ad87de 0xeba458c097115f 0xc743ab48b385da 0x22de03383ee916b)))) (q (q (q (w 0x22e61c982f90595 0xfba45dc06f075d 0xe3416548bd863a 0x230627a850e917f) (w 0x1392461c15b08c1 0x11dc26a48c583e2 0x232624f84d2918f 0x1d6a465c16708d9)) (q (w 0xd223adc5410a7a 0x228412048cd806a 0x233e084806d1143 0x1412468c88d09d9) (w 0x80c12048d3843e 0x235e23b84d891ab 0x14ca3c0c7810289 0x108431248d989e6))) (q (q (w 0x236427648db8c46 0x1a6c05f85da91bb 0x189420d862691bf 0x238e1ff853491c3) (w 0x18a2220c44f0881 0x103a472c623082e 0x10c2206c40d058a 0xdec1d748e786b2)) (q (w 0x23ae1ca84e891d3 0xd0a476c37507de 0x22cc1d948ef8616 0x23c629c83a29167) (w 0x13b41d783930a09 0x23d61fa842c91e7 0x13c245ec8bd07e5 0x11a422148f78406))))))) (q (q (q (q (q (q (w 0x23ee0fb823c91f3 0xfaa47ec5270f81 0x35413b48ff861e 0xfcc249827a9203) (w 0xd3c19c490381aa 0x121a483c4b3120b 0x121e28b84af093e 0xf8a484c2f1001d)) (q (w 0x87c13a490b8186 0xd44218490d8432 0x11dc1e68512921f 0x244e09487429223) (w 0x245604183bf0749 0xeca48bc00f00b9 0xfec1f1491985b6 0x21f40e9491b8a32))) (q (q (w 0x2476260854290fb 0x43248fc70f0a85 0x80c2754921825a 0x2496063810a9247) (w 0x134a493c0c90215 0x2141d24929869e 0x24b603f83a49257 0xe92417c82f09d9)) (q (w 0x11dc494492f810e 0x24ce1fe842c9263 0x17c249ac6270ba2 0x146431c4937925e) (w 0x24ee1e6842c9273 0x164249ec3fb0859 0x45c2e8493f86a2 0x250e08d85b09283)))) (q (q (q (w 0xffc13e80f70ba1 0x14ba4a2c52f0a62 0x1014216494787f6 0x17c44a5c1171293) (w 0x15a415e494d8ba2 0x253e28d85428ad3 0x18724a0c9410859 0x24bc30e4951853e)) (q (w 0x255604c83ae92a7 0x1c3c4abc47708bd 0x81427649598c66 0x257603483ae92b7) (w 0x12744a3495f89da 0x251e31c851909e6 0x256431749618c52 0x21be14f886e92b3))) (q (q (w 0x1a41d982cd12b1 0x2584274843509da 0x150a4b0c6270c6e 0xfec21549638a32) (w 0x1fa41a5863912cb 0x238431482e10686 0x24c2470c62712c2 0x12743198931897a)) (q (w 0x4224b0c6290c6e 0x258431149678222 0x150a470c62f11c2 0x1b42764961853e) (w 0x23841f983eb072a 0x123c4a384e891c3 0x25124a3c6270c52 0x1fa431449458a32))))) (q (q (q (q (w 0x25ae03683ee92d3 0x13a42788395128e 0x8aa247c8e1091e 0x2fc13448e18496) (w 0xd2c2694947850a 0x25be1a5842a92db 0x18da4b8c9310c6d 0xb3422f497392ae)) (q (w 0x25de4a7861e92eb 0x17c24bcc3c11071 0x11641d2496192c2 0x11b4102816692f7) (w 0x10fc4bec14708fe 0x13c431682c5095a 0xeaa247c48f087e 0x13cc297497f85be))) (q (q (w 0x25ca4c0c63909d2 0x1c3c3198343059a 0x25c431149738c5e 0x25c6317863312e6) (w 0x25c24b9c2e10685 0xc7c24e8981086a 0x18e41fd8519064a 0x25c6316848f0596)) (q (w 0x8ea4c0c2070329 0x25c4314498382d2 0x261604183a492e3 0x1f0c14f82030c39) (w 0x8ec0a48168930f 0x25c41f586269313 0x123c1658329063e 0x260424d49718c5a)))) (q (q (q (w 0x12ac4b8843f09e2 0x18b424782cb063e 0x25c61bf8972891f 0x188a4c0c0c307c1) (w 0x127419289711252 0x18dc23b870f091e 0x25c631786330c52 0x24a4311896d12e5)) (q (w 0x11dc4b882cb06e2 0x18b4319870f0c6e 0x18a4317848f093a 0x25b616883a09253) (w 0x18e428c83fb07bd 0xd94209892905fa 0x189a494c629091e 0x123c49489718702))) (q (q (w 0x15d42c3855e9253 0x15cc2c1455f857a 0x262e15e84fd0ace 0x10aa4c6c2570475) (w 0x158c15e498f869e 0x264616e846a8ac7 0x1cd6235873508e5 0x18e427584f31289)) (q (w 0xcb4037807100ca 0x127431682cb0652 0xde4494843f091e 0x123e2478971091e) (w 0x258a494c41312c9 0xfec21749458e1e 0x2344a185f092e3 0x8840394943812e)))))) (q (q (q (q (q (w 0x34404b84ed11e6 0x18b414b861f040e 0xf62479c9610a86 0x25d41d583b30126) (w 0x104c28c88f30c3a 0x10d4314863708ee 0x18b41658307092a 0x53428248f3891e)) (q (w 0x35c036819509da 0x12644798627117a 0x18b4165848f060e 0x159e2b382bc91e7) (w 0xfec313830907d5 0x25fc1da898f07ea 0x18a4479862311ca 0x18cc31682cb0c5e))) (q (q (w 0x107c2a148f38e1e 0x264e14f89618a32 0x13a427882190a09 0xc1c4b78972932b) (w 0x1fa41fd898f0c46 0xb2c31486250836 0x265e479862d0c66 0x188c46d87e9131d)) (q (w 0xfd419189730c52 0x265c313830907d6 0x18cc31682cb11e6 0x68425448db8c72) (w 0x23ce04685b08953 0x12641f9827312ed 0x242e293890a92ef 0x265e29380bf07c5)))) (q (q (q (w 0x17c24ccc4a109a5 0xa5c30f4987930e 0x267603481089337 0xc41b1499f818e) (w 0x18724d0c9730692 0x267c30f8297040a 0x261c162840f0256 0x103c031839a881f)) (q (w 0x13b41ed88db128a 0xc3424a439b8c72 0x1fa43928632881f 0x18dc1cd84f30c52) (w 0x1b4084439b8c5e 0x261c097899f8112 0x13b431c83d7128a 0xe6e46d839b0726))) (q (q (w 0x256416680970765 0x17c408d893c87af 0x16c4314863707ae 0x10d44af83b50e46) (w 0x236c162862d09d2 0x25442f843d78736 0xb3421a895892a3 0xe4c4ae83ab09e2)) (q (w 0xe6c31b88db07ae 0x14b4392439b8c72 0x26821ebc98f1262 0x25dc4c38959059a) (w 0x123c1eb86230616 0x10d4276862f058a 0x189c31487e909d2 0x18cc46d86370736))))) (q (q (q (q (w 0x18ca1ebc6390e1e 0x188c16886290e0a 0xe541f5873305fa 0x189c31788db07ae) (w 0x25fa1ebc6250736 0xe444b5452d8e66 0xe444af470592fe 0xf5c27687050e66)) (q (w 0x1c1646d839b0c4e 0x1c141c983950a59 0x236c1cd862707ae 0x189c18588628737) (w 0x239431488730826 0xa2c13b439b8736 0x652296c0c707af 0x1c16316820712fa))) (q (q (w 0x1ee246dc2db0755 0x123c21f84f10e0a 0x5dc007439b8736 0x140622a85008e0b) (w 0x1d7a281c4550a05 0x1154282475f88aa 0x1c2638487068a0b 0x12b223fc45108fd)) (q (w 0x115445c44ad88a6 0x234e1ca88d29173 0x13f223ec44908f9 0x146c3b044fd889a) (w 0xc0e15b83028ec3 0x62a180c2b70601 0x113427d413f827e 0x7ce0a081f28317)))) (q (q (q (w 0xdb2253c44b094d 0x4f40ae436d8572 0xb4e15a82d282bb 0x10e221dc1430875) (w 0x50c21e44398286 0x13ee3c487aa887b 0x246a3c4c08d0fb1 0x146c3fa47d98826)) (q (w 0x239614b822e8feb 0x8aa48dc29f10e1 0x10541d24931853e 0x257e20b843092b3) (w 0x24524bbc4131279 0x12c426949158832 0x261e20983e092fb 0x2495c3bf1255))) (q (q (w 0x15240a240018a8a 0x15262a581448a8b 0xaf20a2c54d0289 0x159415e454b8ac2) (w 0x15362c38574857b 0x152a2a4c5890a91 0x16142b1454b8b12 0xaf62c082bc8ac3)) (q (w 0x15522b1c5730acd 0x157400045558aba 0x10ee15d843a8003 0x10f221cc2bb0871) (w 0x111c21d443d8576 0x10e622384388877 0x111221ec4470879 0x11544694445889e)))))))) (q (q (q (q (q (q (q (w 0x13ee3c284fa8abb 0x1fd22b2c4b50ec5 0x105c48345678532 0x15d620f890a8ae7) (w 0x23f22c0c423125d 0x148c2a145858836 0x162617387808b0f 0x65a3b1c06b1141)) (q (w 0x1e1613d8277034e 0x1c427547f580de 0x23f6182897291a7 0x13c2475c38d11d5) (w 0x24c2483c4eb071e 0xbfc243490b810e 0x26863f38542925f 0xd0a4d1c4b90a85))) (q (q (w 0x121c31949a58622 0x145c2a149a78c62 0x26ae14288e29353 0x65a497c435125d) (w 0x161a4d6c27b0512 0x13b22c3c6310fce 0x25411e49af86ca 0xbf419c49b1840a)) (q (w 0x122400983009367 0x26d628b89a08603 0x134a4dbc37f0765 0x127426949b98966) (w 0xf0404183a29377 0x26fe04a8108937b 0x126c4e0c1ab0959 0x150a4e2c4951387)))) (q (q (q (w 0x12cc2a149c78a3e 0x129c2b1857e9393 0xdac4b641a38346 0x15fe18583f0894f) (w 0xe824b6c4f50e49 0x272431949cb86ca 0x273e2578542939b 0x206a4e8c49f0a61)) (q (w 0x12843c0481b87fe 0xc2c4e247818946 0x274e0f88946938b 0x275605e83ff07c1) (w 0x3d23b1c0710ec5 0x54a07ac0f900c2 0x2441d749d78c5a 0x276e21a84e693b3))) (q (q (w 0x14ba4eec36507bd 0x1ac1d549df89ea 0x111423549e18762 0xebc038823c93c7) (w 0x279e21f899493cb 0x13f24f4c43f0929 0x27ae28685130422 0xe824f6c1110861)) (q (w 0x21a41f7436d86da 0x136418c84a893df 0x22b2254c47709a6 0xb041cd48ad86f6) (w 0xeaa4f8c62d13ce 0xe6c16c872105ee 0x27d627a880893e7 0x273431a85150c71))))) (q (q (q (q (w 0xd3c08d872693ef 0x154e2a9815c93f3 0x12b24fdc38113e1 0x126c24781ab057e) (w 0x27da247c43f13d2 0xbbc23649fb93f6 0xd3c21849fd88e6 0x18c428b863893ff)) (q (w 0x18e24fdc9cd13f6 0x280e30f8a018a36 0x24341cd82c10a09 0x23dc27684410926) (w 0x3542f889530406 0x18bc16883ef07d6 0x1fa44fb89fb1406 0x9da4a9c9cd0c4a))) (q (q (w 0x13b4208855d019e 0xe6c10182bf0582 0x145c28d86310c3e 0x24b40844a038c72) (w 0x4a449f895e925b 0xb4449b892d0222 0x27ec3178a030c3a 0x104406786250fd2)) (q (w 0x18c41cd82bf0582 0x187c4a989f70a2e 0x24b64e686390a36 0x253249bc21f0a09) (w 0x24b249fc0cf01aa 0x27ec31782d11396 0x189a496c7e90c4a 0x273449689399272)))) (q (q (q (w 0x27a418e840e925b 0xdf443a494d887e 0x18d4290861f12a7 0xeca4afc92d139a) (w 0x18c41cd82ed00ce 0x24fc31c49cb8a4a 0xdec1f788ad076a 0x22b41f789cb0c3e)) (q (w 0x24b44e6895f06f6 0x272e103827a92bf 0x33c44e89fb8926 0xafc16089950822) (w 0x18e428b86310736 0x2442501c37b0c5a 0x280c4fb4a058496 0x27344af8a010c3e))) (q (q (w 0x7f4275492d925a 0x2734496893892bf 0x24e603b8072925b 0x27724e6c06d0479) (w 0x277624789f105fa 0x9e23fac0710fe9 0x189a4f8c2890322 0x24b431449f792c6)) (q (w 0x2806101823a925b 0x10ba501c2ff0671 0x101c1654a07880a 0xca44e04a098812) (w 0x10ba4e0c4950936 0x4a44f74a0b869e 0xed421849ef8192 0x126c2558194941b)))))) (q (q (q (q (q (w 0xedc21544ab892a 0xbb44c84a0f8802 0xc8c3854a1188d6 0x804120470b8722) (w 0x28561c084f09427 0x26e23ecc0c30fb1 0xfaa4dcc34f093e 0x10ea50bc329063e)) (q (w 0xc8c1654a198abe 0x2876033823c9437 0x10f250fc9a90c61 0x27ec278455f8abe) (w 0x234e46984e893f7 0x1512510c2031305 0x42a2a2c43d0a9a 0x2262511c0310252))) (q (q (w 0xb6c2354a259382 0xc44a1810c944f 0x46c09285f10b22 0xc408549438222) (w 0x28ae1b583a09453 0x1cca516c1250b61 0x250c2164a2f8716 0x6ac0ca49438b62)) (q (w 0x28ce00b80ee9463 0x28d61ca838f0e65 0xd6451bc123085d 0x28ee16d89e09473) (w 0xfc2512c30b1449 0x1c8c4a14a3d9412 0x188c3168783060e 0x14ba4a1c3b5125a)))) (q (q (q (w 0x28fe27a850d0986 0x28ba520c70f138d 0x14544ef4a2f8722 0x188c4a18a3a93bf) (w 0x23cc1d84943925a 0xd2c21583b5079a 0x24b431182db1286 0x2904479c6370c52)) (q (w 0x6524a1c6350c4e 0x125424d81ab10ca 0x250c47984430616 0x18e20d5c92d0c46) (w 0x147c4e38633147e 0x28244a085f091e7 0xd642c888990062 0x188c1a2862d0856))) (q (q (w 0x225c3994941925a 0x250431948978616 0x189c185834305ae 0x24b4311863511e6) (w 0x289431348f392de 0x1fa447984431482 0x18a449686230356 0x24620d5c6370c6a)) (q (w 0x13d43cd48f38132 0x250619f83ea8f37 0x18e24a1c2f70e69 0x18c428e863313ea) (w 0x6ae31a81ab0c6e 0x14ba2a5c54b0ad5 0x13d4215856b898a 0x27d617e834492df))))) (q (q (q (q (w 0x62e2b185830315 0x277251fc31d114d 0x27762c386390a32 0x269a247c30b091d) (w 0x15342b6843b0602 0xd541ab84f70f3e 0x145c24f842b0a5e 0x189c24786310fce)) (q (w 0x1884315845713ba 0x18cc26e892d0c46 0x18a40d586370c72 0xb0406684108603) (w 0xe6c39983f3057e 0xfca1cdc37b0616 0x146c30f893f0702 0x24b4311830b123e))) (q (q (w 0x26d4318448f8c4e 0x18e41808945091e 0x27ca180c1ab0c52 0x25ac276448f86fe) (w 0x84c1c3818a8c57 0x24fe1bf8954870f 0xe1e29a83870a5d 0x188c312839b13ed)) (q (w 0xe6e31c81ab125a 0x25161c080d707e5 0x123c2c349558616 0x1fa416d87010c4e) (w 0x123e4968623076a 0x123c38783bd0735 0x18a40d583010c6e 0x123c3878639143e)))) (q (q (q (w 0x6ae31481ab0602 0xeba180c3070685 0xb141ea439b86fe 0xc7445f448f857e) (w 0x1fa6166880e8b0f 0x188c407c8971341 0xfec31383f5125a 0x18d428a86290356)) (q (w 0x13d428648bf8c72 0x3341c083ee925b 0x17444d3c3f51343 0x18e41fd8627080a) (w 0x6ae45f86290356 0x246245fc06b11b5 0x11aa4dac06f00ce 0xc9416549439286))) (q (q (w 0x158c2c189ea93bb 0x27ce473859093d7 0x41a4fbc36b0745 0x18c0794107818a) (w 0x81c13b4a1f84ee 0x20e2521c0cb1483 0xa440774a4589ea 0x29261fe83e2948f)) (q (w 0x281a472c1f111c9 0x25242e84a4b86b2 0x293e2028532949b 0x2934088813713e5) (w 0x23c51688e693e7 0x293621a8460945b 0x1222528c0310219 0x13dc3c04489830e))))))) (q (q (q (q (q (q (w 0xc8400f4a5389f2 0x295e1ac842e94ab 0x12b252cc43f0e69 0x10b252dc505029a) (w 0x240c2784a5d882a 0x29861fd865494bf 0x190c531c9770ca9 0x299e47a83f094cb)) (q (w 0x29a609380c50f4d 0x146431d80d50c85 0x61c0df4a6b8a36 0x29be4a485d294db) (w 0x13b43284a718252 0x272a53ac4f314e7 0x19343288a778326 0x145c28a8a6b0c76))) (q (q (w 0x239c3224a798a36 0x29f620a88e694f7 0x44409287ad0b65 0xe743ca864514fa) (w 0x174a53ec2630c9e 0x16cc29684310242 0x4c408487ad00d2 0x1e540688a7d0b26)) (q (w 0x193c1a78415073a 0x16ca3d6c2630c8a 0x105408480890e9e 0x293c1b58a748e9f) (w 0x190c2028285130e 0x34c036806f0ba6 0x239a53ac0b9018a 0x29d43a78a7d8222)))) (q (q (q (w 0xa6430e802f0b26 0x195429d87ad0c76 0xd3c20a839d0f2a 0x27223a7c6450c9e) (w 0x195401e803b14f2 0xcbc32284150c9e 0x146c4e447ad8e9e 0x424034852d0c76)) (q (w 0x193c20a8655018a 0x164c098874f0c8a 0x1014215474f8f5a 0x1e5432a874f0ba6) (w 0x193c1a78415073a 0x1e5453e474f8c8a 0x191420a864f073a 0x1d3c31f80310b26))) (q (q (w 0x2243a885b28f5b 0x193c20a839d0f2a 0x29d431d4a798c8a 0x422535c0d114d6) (w 0x164c3d68a6b14f2 0x19543a7863f0062 0x239c327474f8c8a 0x42406285d28f5b)) (q (w 0xfca535c1110246 0x29d61be83b30682 0x1eb4209864301a6 0x6e401e803b14d6) (w 0x1eb63a78641012e 0x29c408480c514dd 0x193c202898e94df 0x44408480c50ba6))))) (q (q (q (q (w 0xc431f883514de 0x190404b87ad0b26 0x83c0a247ad8e9e 0x1eb63d68654906b) (w 0x4bc32983cd0b65 0xed41d7806f0212 0x1eb43a78641012e 0xff421747ad8c8a)) (q (w 0x105c50683ae931f 0x29be0c9827a941b 0xdf43218a61085d 0x105c1a88a6b141a) (w 0x25c01785930eea 0x1d3c32087ad0c3a 0xf34218474f8c8a 0x32432147758ca6))) (q (q (w 0x10fc24d47ad8ba6 0x19c098810c94c3 0x190a535c5930e9e 0x239a538c41301a6) (w 0xefc52e4a79879a 0x10141fd87ac94bb 0x29f6257889e8f5b 0x1eb45358a570c9d)) (q (w 0x1eb63228a710caa 0x3142e981230c89 0x29ca3d6ca6b0f5a 0x10c2535c4f309ea) (w 0x190a538c3bf082a 0x19141fa83fb0eae 0x1d3c3d6810f00d6 0x10540858111085a)))) (q (q (q (w 0x191404b8641077e 0x1eb408780890b66 0x208a3d6c6550e9e 0x30400048238a2e) (w 0x29ce10885328183 0x1c6a53fc033039d 0x85c13d4a81860e 0x19240a94a8384f2)) (q (w 0x2a1e259864e950b 0x12dc32589a113c5 0x174c1a1830b0c9a 0xbdc1fd84050c86) (w 0x2a1c31f82f305da 0x47447349e387ea 0x278e4f186549513 0xcc2c983590855))) (q (q (w 0x193c29e84b50c3a 0xbcc1da83470c7e 0xbb44f18a870c7e 0xe2c31549e38c8a) (w 0x18ae4d283910726 0x2344d2c37f1231 0x18aa545c3d907aa 0x2a2e545862b858a)) (q (w 0x2a3632684af0c9d 0x2a3e1c9838b09d1 0x193c29e83b514f5 0x29ec08e864494f7) (w 0x193a53dc7ad0be6 0x164c019861d096a 0x18fa53dc34714f6 0x29ee53d8a91950e)))))) (q (q (q (q (q (w 0x2592549c53d12c9 0x9e24b2c53d076a 0x10fc5474a958326 0x19144b28654952f) (w 0x225a4b2ca7b0696 0x18fc3248a7b0e16 0x25943214a7b950e 0x19424b2ca8d14f6)) (q (w 0x5ac0e94a7b9456 0x11a40e94a8790fa 0x2a5c1ea4a998936 0x19041da89e314f6) (w 0x193c258864b05b6 0x29ee29e8965059a 0x29ec3218a2f07a9 0x27043994a9b93c6))) (q (q (w 0xb6c1d48443153b 0x190c18589651536 0x13cc527496594f6 0x174c31d84ed050a) (w 0x33406b806d0caa 0xc2c29b837b113a 0x190c517896507aa 0x259632289e314f6)) (q (w 0x20ae0e8882b03a5 0x17ca4b2c9651519 0x259454849e38f5a 0x29ee01a834692cb) (w 0x9d254dc31b0621 0xc7c1864a9f83fa 0x2a12550c49b092e 0x245a551c2930522)))) (q (q (q (w 0x245e02e818505f6 0x270a552c5390855 0xb2a4e1c9e9087e 0x10fc54b8a1105ee) (w 0x28561038a149423 0x732553c5070a5d 0xa1c5424aa982c2 0x29b413d4aab8512)) (q (w 0x2ab617f83e294db 0x2abe12e825f1509 0x13f2558c2d70595 0x155c2c181f30a36) (w 0x19c1f941f3841a 0x14e42a0826889fb 0x7c446e86c88aaf 0xfd436682850aae))) (q (q (w 0x2e429c83051132 0x1eac427837d00da 0x35c32f80cd0bbe 0x5540e945578eb2) (w 0x21e443f818710e6 0xd0436487cf107a 0xe4c44c887709da 0x155c1658391145e)) (q (w 0x35c05c87d30cbe 0x26d43e683af00da 0x19c1d982d5059a 0x1eac427875906fa) (w 0x20ac439455790b6 0xd0443f815502b6 0x1eac03383b3059a 0x10dc3ac83e9109e))))) (q (q (q (q (w 0x160e131885110ee 0xf9c2c188750be9 0xf9e20c875907d2 0x13a42c1c4f3100d) (w 0x115c22083e70c16 0x216430683e910a2 0x1d6442783050e46 0xf9e20c87d30f56)) (q (w 0x1eac1f389b50c09 0x1eaa1f3c419109e 0x173a1f4c84f136a 0x1d944a048798246) (w 0xdbc27e87658766 0x1eac42787590596 0x1c2c45b487f8fa6 0x1d9443f833f0756))) (q (q (w 0x1f4c165836f109e 0xd741af87590f56 0x19c1f6433f909e 0x1c94213897c86df) (w 0x109e3068477102e 0x12623b2c3f30eb1 0x159c43b8827904e 0xfac1c882cb0652)) (q (w 0xebc2fa85cf050a 0x2e403380d7019a 0xcc439860f0eca 0xdf41a1834505aa) (w 0x1d643e985390a82 0x1d963d5833f109e 0xb2c439c39107dd 0x13b40a4850490ff)))) (q (q (q (w 0x11ac238844502ce 0x250604c87aa91bb 0xeac1d983e710b6 0x109c30543e78f56) (w 0x183c24f806d09e2 0x1f3c243442786fa 0x1104165842711da 0x1f4c16d82d50f9a)) (q (w 0xc1417e85ff0f56 0x1824307884f0eb2 0x109e3b2885110ee 0x18344b684f10c15) (w 0xeac1d983b500d2 0x1eac22b844106fa 0x18243b288510eb2 0x23724bec4270c1e))) (q (q (w 0x11143158a8b05ee 0xecc4a080691286 0xd1c019837d1476 0x1d6442787ab0fa6) (w 0x18ac4be87cc8c57 0xcfc3b28851084e 0x109e1ac8802867f 0x18221b7c36f0eb1)) (q (w 0xcfc2c785ff084e 0xcfe30688770c1e 0xeba1b7c70b06dd 0xdf43d5442789fa) (w 0x1c2c1d544fd8eb2 0x209a315c73311de 0xe4414282cb142e 0x19c06b83af0bea))))))))) (q (q (q (q (q (q (q (q (w 0x18ac16a8a090b9e 0x13f439983f30172 0x1504307833f10a2 0x213c3d587d30a72) (w 0x61c246433f8eb2 0x183440b850c891b 0x11ac23a89e1076a 0x181416d860b088a)) (q (w 0x213c42887ab067e 0xbdc418847089fb 0xe4442d82cb0496 0x1fc4a0860d10b2) (w 0x24641f3872307de 0xc1427e837b0e02 0x17fc3ac87d30a82 0x213c19f860505b6))) (q (q (w 0xdf41f643e78f56 0x1d643e989e10e16 0x213c3d582db0f06 0xcfc30283e707d2) (w 0xf9e4188472867f 0x92c1f3882f0889 0xf441c988590d96 0x216c03f862b0a82)) (q (w 0x106416d88db1282 0x24643e98759067e 0x1b2a1f4c84f0f56 0xed427684f31072) (w 0x2164034894110b6 0xcfc20c88db011a 0xfb642787ab1232 0xb2c182836f0f05)))) (q (q (q (w 0xfb4222846b05ee 0x246446d862b07d2 0x213c3d587d305b6 0x25b4363436f8eb2) (w 0xdbc3e686c90d9a 0x1eac1d586cb076a 0x13c21f4c33f0832 0xecc22083e900d2)) (q (w 0x213c3d587d30c56 0x23621f4c36f0eb2 0x1b432f84ed050a 0xfd450485df01ae) (w 0xc1445e83eb0d9a 0xcfc20c87d30a72 0x1eac42783e905aa 0x22ac44e43ed8eb2))) (q (q (w 0xb2c3ac8851145e 0x213c1f482d507da 0x241a27ec7d30f56 0x1104315ca8f12ba) (w 0x1f4c1f682cb09fa 0x213c1f482d506de 0x21cc1d743ed8f56 0x1ffa27ec06900da)) (q (w 0x1b3436485390a82 0x9ec42d833f0832 0x25041f982fd091a 0x101c1d785df00ce) (w 0x106429c853d0722 0xfb43e78877067e 0x1d6427e836f0f9a 0x14f43a647658f56))))) (q (q (q (q (w 0xfbc03385570e9b 0xb343ac84fd0eca 0xfb43e7833f0832 0x1eac1f4836f0f9a) (w 0x2144517842689fb 0x213c3d5875909fa 0x13f61828a9c884f 0x1f3c3a6c2cd0e99)) (q (w 0x1f341f6844309fa 0x19c2ab806d06de 0x109c165830507e6 0x10643e983e905aa) (w 0x1eac3ac884f067e 0x14f42a081c0867f 0x1d641be833e86df 0x121c366433f8f56))) (q (q (w 0x20541be886287d3 0xcfc0dc84fb006a 0xbb445a887e87db 0x34c04b83af0766) (w 0x20540dc84fb06fa 0xfb4360833f006a 0x109e15881d087db 0xfb440a88b11091)) (q (w 0x222408744fb867e 0x1a413b44fd867e 0xcfc444810a8aaf 0x1d5404b833e8eb3) (w 0x155a27ec3ed09fa 0x3543b2c10f0552 0xcfc32f875909fa 0xe3450d44fd87da)))) (q (q (q (w 0xbac3acc3f307e2 0xd1c02887ee8f57 0x1e463c886c88f9b 0x177c27682851049) (w 0x61c1f78a09072a 0xb0436687cd039e 0x1a436085390a82 0x1914033810b00d6)) (q (w 0xfb427d84fd012a 0x51c0cc47cd867e 0x1f3e4158a8702d6 0xfbc3e9c12b0821) (w 0x42c03587cd067e 0xfb427d830500ce 0x23b43c847cd867e 0x1f3416b84690596))) (q (q (w 0xc1441581550f9e 0x1fc36085411096 0x19c04a8645012e 0xcfc27d84fd04c6) (w 0x19c03583f307da 0x1e461f6833f115e 0x43c220837f0e75 0xfb43c88755067e)) (q (w 0x1bc3a683b28e77 0x1cec364843700da 0x98c4da888b0f9e 0x1b1419f810f09fa) (w 0xfb427d87910eaa 0x1cee54d834689fb 0xaac11e474d919a 0x13ec4da806d150e)))))) (q (q (q (q (q (w 0x43408787910eaa 0x1f361f6833f039e 0x1ffe3f78131067d 0xcfc401c12f07b1) (w 0xb541d7810d0ffe 0xcfc087806f0766 0x1e443aa84fb07da 0x1e3427a884285ab)) (q (w 0x124c27886cb0d92 0x1b403782d5068a 0x1e4427e810f0f9a 0xb5619f83ed09f6) (w 0xb521f6c2850d99 0xcfc3c88755012e 0x2054458833e85ab 0x13f604b87bc89f7))) (q (q (w 0x1e464248815067e 0x13c23e6c37d1135 0x86427847ff86f6 0x21fa412c37b09d2) (w 0xecc1d788bd05da 0x20be04b837d104f 0x22f41038a5f061d 0x34c19f483181aa)) (q (w 0x22f443f4843902a 0x1a34417833e909f 0xb5420a84170d0a 0x10ca417c843102a) (w 0x59411f4433879a 0xd404a810e9087 0x201a428c33f105e 0x216e355885989ea)))) (q (q (q (w 0x1ab2439c155045d 0x1904354885b90b6 0x43c04485bb10a2 0x105419f882f006a) (w 0xe543e9485185aa 0x214427683ef117a 0x42c087806900d6 0x22c419f882f006a)) (q (w 0x34c19f882f006a 0xac40e747d3867e 0xcfc4178035021a 0x21de3b5823c90a3) (w 0x13c441ec83d0d71 0x21dc32187cf0926 0x197405c8851030e 0x1bc4da806d01a2))) (q (q (w 0xcfc4178035021e 0x105420987d30d36 0x2e441e47cf85aa 0x141241ec0d10cba) (w 0x20f4276887f8726 0xb6c321816b0292 0x21dc037806d119a 0xebc2138851030e)) (q (w 0x43c086806d00de 0xcfc3e7869b006a 0xb5420987d3082a 0x281435d4427905e) (w 0x1a6c04b84268f9f 0xb5420a84130fa6 0x26d408442d5867e 0x1d5440a833f012e))))) (q (q (q (q (w 0x11cc0bc8166884f 0x25c086446b88d6 0xcfc04d88ce8fa7 0x20be213875505aa) (w 0x56c35b81db06dd 0x8c018859b0c4e 0x222c16a8815067e 0xdbe4178643084e)) (q (w 0x2442de87cf0d6d 0x20bc321836f021a 0xcfc35784271116 0x1c0c0e0436f8eaa) (w 0x15043a180230062 0x18a40ad88150a7a 0x20bc32286c705aa 0x109c1b784131116))) (q (q (w 0xb34231436f867e 0x126c5188494884f 0xcfc069886a8f9f 0x20be3c8836f0616) (w 0xdbc08587f70d99 0x1b1419f82d50c52 0x62442f47f7905e 0x14f42a087850cbe)) (q (w 0x20bc36282d50c52 0x42403480310046 0xdbc3c887f701a6 0xbdc2384791867e) (w 0x105404b885a8fef 0x160c276482f8f5a 0x25c03586ab0d52 0x1e4441787ad082a)))) (q (q (q (w 0x16ea2c1c069067e 0x40c4df482f812e 0xb6c2394103867e 0x40e0818582907b) (w 0x10540818089105d 0xdba081c33f0f22 0x40e081833f0f7a 0x160e1a487ab0689)) (q (w 0xcfc08180d30215 0xb6c235410386de 0xcfc098870286df 0x1b22381c2d50206) (w 0x10d4232479193a6 0x1e443d5c4f108cb 0xb3429c853d0a82 0x40c19f80fd0766))) (q (q (w 0xb54314815b0d5e 0x222c2ef86450d9a 0xcfc07e82d51142 0x1ff435c47918206) (w 0x15043c682850f56 0x56c05c85390a7a 0x190c16a84130c4e 0xb343c884130bba)) (q (w 0x1bc44588a10766 0x26d444480c500da 0xcfc07e82d501a6 0x1c4c460478d8206) (w 0xad42a582d28f23 0x152e191836285a7 0x1e343d5c097021d 0x104c2cd478d867e))))))) (q (q (q (q (q (q (w 0x104c31347bd8b3a 0x289c367482f8c52 0x20ba428c44f08a2 0x104c35b482f85aa) (w 0xb6c238485b8d8e 0x1a3420b86c090bf 0xbdc17783b090d7 0x13ee3c684fa90ef)) (q (w 0x122a3c6c18904cd 0x4043e64889893e 0x205427d8103067e 0xebc16c884e8f9b) (w 0x22be1be88ab8766 0x3fc40a886b0f9a 0x40c19f84fb0202 0x20561bf84448f9b))) (q (q (w 0x40c08080ff14e9 0x21ae19f84fb0f9a 0x216e41781db10b5 0x8c29e854110d9) (w 0xc43de885b105e 0x21ac19f84fb0f9a 0xecc1a087ce90db 0x80410280710886)) (q (w 0x222c436874f1142 0x1f34081810105aa 0x22d627d886b067e 0x11c41c588771005) (w 0x22d416d89191476 0x1f34081833f0202 0x2054239447189f6 0x8fa401c2db1232)))) (q (q (q (w 0x222c436874f055e 0x40443584711006 0xcfc27d87cd0206 0xdcc1c883ae88e3) (w 0xc442d87bc8e9f 0x7043e6833f09f6 0x554011853d0a82 0x29d427d882f08e2)) (q (w 0x13ec07f81010f9a 0x1e2a238c103067e 0x1aaa27dc47105aa 0x176c2dd8405103e) (w 0x44419f812b025e 0xd6420a84710206 0x1ef6035810e8f17 0x1e2c35647cd81a6))) (q (q (w 0x1a923c5c41508e2 0xabc11e480394fa 0x11ca40ac3f300e2 0x212c2c1481f8682) (w 0x4c42cc482f9092 0x11c4081833f0f16 0xaa413b478b882a 0x11c4417875490b7)) (q (w 0x21ae0aa81bc905f 0x160a436c34b13e9 0x212419f887781a6 0x222e36084710eaa) (w 0x13ec44580230eb5 0x122a3adc78b0e06 0x127c3ad888b85fa 0x13ec29c853d0312))))) (q (q (q (q (w 0xe7e0f8839e8eb7 0x10fc45ac7690d85 0x40c19f88450d96 0x12ac4e248cf8f16) (w 0x212c1cf86c9119e 0x21141e0875b0d8a 0x4bc2df86cd0d96 0x212408182d5067e)) (q (w 0x11c43c5869d0eaa 0xe7e3c5864504c6 0x40c07f81011029 0x40619f84710eaa) (w 0xd1438687ef13b9 0x1e2c36084711092 0x1b1442584990202 0x13ec23881870312))) (q (q (w 0x40c19f8131073e 0x221c27d41018f16 0x40e080878b0e06 0x11c43aa88771091) (w 0x8c19f878b0d82 0x222436641038206 0xbf408085390a7a 0x1d54081830b0d8a)) (q (w 0x4063c584711092 0x8fc081c0690475 0x8c4178196873f 0x9ec0c381a7037e) (w 0x14f42a0820104ee 0x1c0c36084fb05aa 0x1ec419f80d50f16 0x12ae23887550202)))) (q (q (q (w 0x1114433846b0d85 0x61c1f9830b0682 0x9dc13c820700e2 0x1ec406a84fb05aa) (w 0x12ac32287550202 0x11c419f88490046 0x208c36644ab8f16 0xc2c1fa86c50a73)) (q (w 0x35403883f307de 0x21243aa81010f62 0x9f43c58471067e 0x15040118a6d0956) (w 0x1e2c38184fb0a7a 0x4043d8833f01aa 0x26b2255c4710eaa 0x20bc16a806901aa))) (q (q (w 0x12ac087878b0d82 0xcfc08087b101aa 0x43c2ab84710eaa 0x4043d880d50956) (w 0x4062388755067e 0x11c435384150d8d 0x56c36141018202 0xcfe03584ec85ab)) (q (w 0x126a238c0670219 0x163a255c497063e 0x165a27dc027005a 0x13ee27d85f9004a) (w 0x1c0e150829d0be5 0xe8a16ac2d50c89 0x14ec5244755810e 0x79c2d3475b8a82)))))) (q (q (q (q (q (w 0x1ec606a827a8f17 0x1fbe32e82970c85 0x1e9a3bdc77b0be5 0xa744cd47a781a6) (w 0x206e27a881a902b 0x10ba417c2ff0ae5 0xdac4c348458a82 0xa7c14d863a9093)) (q (w 0x1c0e38189509097 0xfec2ea834f146d 0x1fbc06286590b2a 0x1e9c0848035005e) (w 0x205433680890e86 0xa5c3d4865f0cce 0x1dea433c5410f5a 0x1e940a948779096))) (q (q (w 0x1e9455748878c06 0x1c0c43b8887053e 0x97c15182af10ce 0x17ea3d2c25904ba) (w 0x219e1da83bd075e 0x29f2444c36b09c9 0x180c0a948cf86a6 0x23761ff852e91b3)) (q (w 0x250627589070ebd 0x208a4a8c4050f35 0x5ac0e6497d87f6 0x26b6068810e9337) (w 0x11dc46049d38112 0x27861a8842e9183 0x4344fac03502d1 0x14fc1a88a02942f)))) (q (q (q (w 0x27f416e4a1b8a82 0x90403689be9463 0x292621f846c946f 0x5ee0bd81750399) (w 0xc3a52fc2cd08e5 0x29b61f988bd006a 0x29d61a883590d25 0xff42f64a8b885e)) (q (w 0x34432f4a8f87f6 0x150429f833a9537 0x19840a94a9d85a2 0x1dae04d876a9567) (w 0x2ad631482991535 0x19724fac91913e9 0x2ade2a085d51266 0x150455b82991269))) (q (q (w 0x174409085b0926b 0x16d409085d4956f 0xed449a8ab70532 0xebc06980c5156a) (w 0x27d444d81650f4a 0x1b4120876b02ea 0x16b23b5c09b00de 0x16f249ac5eb079a)) (q (w 0x4224fac6bb079a 0x1dae3b5809b055e 0x243a55ac3530675 0x1d44333490f8a82) (w 0x2ae64888666956f 0x2aee32f83fd0ba9 0x54c54282970cc1 0x2afe1e68750957b))))) (q (q (q (q (w 0x2b0614b876b0f59 0x150455bc3cd156d 0x2b0433587a50b6a 0x151c2bc843a9587) (w 0x2b1606287b68877 0x2b0e5608ac30cbd 0x1f4a563c37f1135 0x2b0c2ca8131005e)) (q (w 0x1dac560863b102a 0x1f4e06887b68ed7 0x22f4187476b8ed6 0xabc3b54ac187e6) (w 0xdf453688b08ed7 0x43a458c19301aa 0x190a536c0690076 0x1912561c627053a))) (q (q (w 0x24ea564c629053a 0x101435e4acb880a 0x1a52547ca8f0bba 0x13d42d3488f911e) (w 0xf343f84acd8b56 0x2b3e1e08a448fe3 0x2b46327829d0c65 0x2b4e320829d0c49)) (q (w 0x27da56ac29d0f59 0x15042d88635077e 0x16c193802095af 0x1e6c31b4ad980a6) (w 0x18d4035887507ea 0x2b6e13e87030212 0x25143c2830b1061 0x2b6c084806b040e)))) (q (q (q (w 0x155c56a86390e06 0x2b5a2abc7030212 0x18a412583c111a2 0x1eb414e85b10c6e) (w 0x1f4c56985571586 0x224035806900fe 0x155e38181090e06 0x20c62c8829d0b25)) (q (w 0x155a561c1211275 0x164a2abc70301a2 0x28e252bc1e714ae 0x163c30785ff080a) (w 0x181a56ac1e70c12 0x7343a48ad79046 0x101413e81b904c6 0x29bc56b4adb8c1e))) (q (q (w 0x1014033806915af 0x2b76304860f0bfe 0x2b4031806115ad 0x101456d817715ba) (w 0x182430785ff11b2 0xacc13e8289050e 0x2b543d285cf0aae 0x155c2a085cf0b5e)) (q (w 0x295e2a08a5695ab 0x272c03380610159 0x14d424e84970886 0x64c0e68aa902ee) (w 0x9f42ab86550a76 0x1932555c2b31556 0xacc13e8aab1046 0x191408b840514ae)))))))) (q (q (q (q (q (q (q (w 0x16cc3d2864f0caa 0x155c56a829f0ba6 0x2b5604481049557 0x101453788230b89) (w 0x171c2e685bf00d2 0x344159827d0212 0x78c541815295af 0x9da56dc1c703be)) (q (w 0x34456d8ad70546 0x155c068899d0b82 0x1d0c55587a90b5a 0x267413b4aab9556) (w 0x16bc063828b15af 0x2b7655585b3053e 0x2b7e46c829f1509 0xa2c15981c70a9d))) (q (q (w 0x2b743d28aab0aae 0x2b861ac8970838f 0x3bc079832b003d 0x78c0fd8ade95c7) (w 0x1e9414582b303be 0x2b765558add0aae 0x2b74572c0cb04ed 0x71c4928aab0516)) (q (w 0x64c55041c79556 0x2a860c9849a924b 0x25624d7c4f3135d 0x3440854aab810a) (w 0x2b9e4348ac095bb 0x1fb2574c0d115ad 0x14e436347ed951e 0x49454545398d8a)))) (q (q (q (w 0x20bc2d24a8b8a82 0x1a62417ca8b0b46 0x20bc34986911046 0x14e63f680230a72) (w 0x1ad435e88230d6d 0xbc0e387ed0a72 0x2b9c574828b04fa 0x155c56e80350326)) (q (w 0x267413d453981a2 0x191229cc0d10a72 0x2412417c5ff053e 0x9da482c5410a7e) (w 0x35c1f98a8b80e2 0xbf417f85fd15cf 0x1dd2482c607120a 0xd3c482829f0236))) (q (q (w 0x153c0c981c70a82 0x8c29c882f0aae 0x193c14f8608920b 0xf343a8859295d3) (w 0xa7c31f86530066 0x1d442c74aeb8a82 0x18342fc83cd0066 0x71c2a0890515d6)) (q (w 0x14e4574882f0aae 0xf3440b8510920b 0x1942575c60d0c16 0xa7c32a86530fe2) (w 0x87403784ed15d6 0x5d456f8811042a 0x1fe4417890503a2 0x2742ab82b30486))))) (q (q (q (q (w 0x24ea408c539038e 0x10140e381130a82 0xa2c14f85d30caa 0xa7c32986451022) (w 0x20bc2028ac2920b 0x2414306860f0b9e 0x71c2a088110516 0x1bc27648118a72)) (q (w 0x2afc41749059482 0x2ba40e385410c1a 0x155c40881e70b1e 0x2a3c52b493b8a72) (w 0x9dc41780cb01ae 0x24ec14f85930232 0x2ba456f828703f6 0x20440f381df03c6))) (q (q (w 0x71e29c81c70aae 0x118229cc5411595 0xc542c4455788ee 0x134c0cf8171041e) (w 0x162626a85310a5e 0x5ea408c4b509b1 0x2ba49dc1470332 0xdac2734a578012)) (q (w 0x2b2e06783ee9587 0x60c576c2f708fd 0x2bc61fd85fc95df 0x1e8c25889190c09) (w 0xbb43904af38c12 0x180c4ca42f785ee 0x173a57ac43f152e 0x17f407b851911ba)))) (q (q (q (w 0x141410f838100de 0x265403288d309e6 0x1274194832d0c1e 0x180c162830713d2) (w 0x12d42a148dd887e 0x6cc07b85ce95ef 0x127425689ab036a 0x232a4d5c60f0a32)) (q (w 0x2be60a3818f08fe 0x584236817f03a1 0x1ee457c88d9032a 0x81403685f51356) (w 0x17f44e18341040e 0x13a439984ff0732 0xb2c475890706f2 0x10fc30182d711ba))) (q (q (w 0x2cc41d850e86f3 0x10fc27484f315ea 0x11d40c181850c1a 0x23640ca816108da) (w 0xb144ca4399887e 0xbbc16e88ab061a 0xe640a3818f1196 0x1b403180690be6)) (q (w 0x180c03881ff040a 0xbbe1038379087e 0xb7415f8381081d 0x124417784f106fe) (w 0xc32177c379087e 0x180c16089950702 0x10fc17784ab06f2 0x1a445582dc8733)))))) (q (q (q (q (q (w 0x241c1bc837500da 0xbbc25583990596 0x12ac186843f0c06 0xbbe1bc843f05de) (w 0x8f2186c2c51385 0xc344ca43759282 0xbbc21f860306fe 0x17ca177c37905ba)) (q (w 0x16bc1e08839047a 0x1c403580650166 0x234c27989950ebe 0xbb416c82f10bf6) (w 0x180c30682ef0582 0xafc4e142ef887e 0x11cc0bc849108fe 0xc361778721087e))) (q (q (w 0x2654035823d08d5 0x86410e860309fe 0xde621f82ef11a6 0x146c1ef83fb0bfd) (w 0xe041bf85fd0ef2 0xd941bc81b90e92 0x234c27f89950c1e 0x27a417e843f0c06)) (q (w 0xe3c282430d861a 0x10fc03884eb061a 0xe3e102846a86f3 0x63c1c7837909e1) (w 0x11cc0bc830d11b2 0xc361778721087e 0x29621bcc1b908d5 0x180c03889950582)))) (q (q (q (w 0x296a177c43f05de 0x12ac17784eb120e 0xbbe21f830d092e 0x183a186c30b0689) (w 0x821c7c5f50a36 0xbc402d8057026e 0x1e940584057857e 0x98c3d688768733)) (q (w 0xf042df4491852e 0xefc3654603877a 0x16ea3bcc6030b96 0x16ba41dc69d079a) (w 0x25451b48dd879a 0x27a616884629357 0x28de3bc883b0d55 0x29662e483bf0d91))) (q (q (w 0x279252dc76b146d 0xf342ff49e58136 0x28da57ac5af0c1a 0x2bd41da8a5b13ca) (w 0xe624f2c4910536 0x23c11e812f00c6 0x27943d283b50f5a 0x292c2e74297852e)) (q (w 0x44409c81350b1e 0x5943b386048733 0xec411f82cd02aa 0x18241de85fb0126) (w 0x1dec3e185ff0c1a 0xa6c4f287a5052e 0xa5e13183b50a7e 0x1dee149829111b1))))) (q (q (q (q (w 0x17ec046837d10cd 0xbbc3054867877a 0x5fc0bc81d093cb 0xafc188870c82f3) (w 0xc46168895882ff 0x113c220816102a5 0xfd41f787ec9497 0xc0c00981be94b7)) (q (w 0x10ac3cf83fb0ada 0x112425082b7141e 0xcec167881109ae 0x4e1a784170672) (w 0x2d40dfc2f10019 0x92428942cf8762 0x14d41ab84cd14a6 0x2432181c42b0a66))) (q (q (w 0x227c00944d78326 0x24ca009c34f096a 0xd3c31f456d822e 0x7ac542489f8c9e) (w 0x2ec2b3490d83d2 0xa1405d82688acf 0x283e03d80b69267 0x150a542c02d0c7d)) (q (w 0x13cc1114afb8976 0x9a4299807503de 0x9a628d828501b6 0x2aba425c1c71095) (w 0x180c41d4aaf84b2 0x7ce26f81f28c07 0x27da3aac4230ea9 0x107c4ea483b8836)))) (q (q (q (w 0x251e28c8946883f 0x2652253c41d094d 0x105449549958faa 0x62e226818a9257) (w 0x23f2219c1250865 0x108c4de48fd857e 0x1e062258780937b 0x294a4eac41b07c9)) (q (w 0x108c4c2444b8896 0x232625788c88847 0x25ba1d0c4210741 0x12c4254453d8a7a) (w 0x25be209842c8953 0x28aa20fc519083d 0x105c505441b8836 0x24161038904930b))) (q (q (w 0x2722505c41713fd 0xd43a64417882e 0xe6609783988e9b 0x17b24e4c2870a09) (w 0x13aa515c6cd022e 0x255a529c9070a0a 0x3145714afd8962 0xfba03cc29100f2)) (q (w 0x2fc4244aff87ea 0xc2c2c148498a76 0x2c062a089488b07 0x2c0e34c83510b55) (w 0x2c162c683510bb1 0x54a583c2971601 0x2c2e12b8b0984a6 0x23ea586c2850f35))))))) (q (q (q (q (q (q (w 0x15042154b0f812a 0xb1c229840e9623 0x1c444d440f889e 0x2c563b58b13847a) (w 0x2c5e12b825313ad 0x1baa1d0c2d10741 0x8f258cc69905a2 0x14ec5274b1b842e)) (q (w 0x2c7606289be949f 0x90255ac2d11569 0x243a58fc095040a 0x26c58a4b218222) (w 0x1d340bf82e0962b 0x21261fe88489647 0x11fa592c76b1399 0x1112593c46d13fa))) (q (q (w 0x113c585818f040a 0x8fc1208257164e 0x2342594c1cd0922 0x111414d860d052e) (w 0x94c46c8b27031e 0x254035824304ae 0x73459480690476 0xe7a594c4910536)) (q (w 0x1da43024b2b9616 0xa5c14d86090c1a 0xa5c3b44b2d8486 0x1b0a598c243165f) (w 0x904036810913da 0x1684347809506a6 0x124414b85411662 0x1aac55a85a893db)))) (q (q (q (w 0x14fc4f686970dd2 0x27b63b580230a82 0x1b40848b210d8d 0x169434980950482) (w 0x2cb4017803513da 0x7445948491052e 0x243a4f6c491073e 0x183255ac111052e)) (q (w 0x5943028609165e 0x2c8614d849113da 0xd1402c83210041 0x17e42c7803310f6) (w 0x17fc1a5834f06b2 0x183c2e784050856 0x90c159877b0bfe 0xa6c2a086091642))) (q (q (w 0x12444f6815f052e 0x2c8658781528643 0x2ca637584770dfd 0x2cb604a89cd137d) (w 0x1a22597c3210922 0x8c361869d153a 0x8d43b58a17021a 0x57c0b28321165e)) (q (w 0x10aa54ec9ed0922 0x42406980c50fda 0x15045978235153a 0xc8424889ed052e) (w 0x1a5c1a786ca953b 0xbc3a14b2f8dee 0xd44599c5a51663 0x1da459ac6930d8e))))) (q (q (q (q (w 0x285c5978243052e 0x2cb411a816502be 0xc8454e849113da 0x1a3c1a786c2965f) (w 0x8d450b8b2f166a 0x57c1908a9d165a 0xc8624889ed02ca 0x1a24213c42714f5)) (q (w 0x1c4c361859d06a6 0x27b40b281550a7e 0xd2c19081310922 0x165c23b8426942f) (w 0x1cb41a783590b52 0x5940aa853f142e 0xc84098849113da 0x2c2c4d844278696))) (q (q (w 0x5fc424818f0dea 0x34c17086a70d6e 0x73c04a87b5164a 0x169453a803514f6) (w 0x109c36b85e70d8e 0x12444f681650696 0x109e19081310256 0x44414b84310d8d)) (q (w 0x212621385410642 0x1a74357841b0d91 0x63c58589b10862 0xb3417082c302fe) (w 0xc8408882970a82 0x43c59280d3084e 0x59401a81cf012a 0x2c3a0bfc49113da)))) (q (q (q (w 0x63c16181531616 0x29ec3a6831b06c6 0x2c94069881d02fe 0xd40e78095021e) (w 0x12444f6816502be 0x1a720bfc3210262 0x1c4c361868913d2 0x150458a84310a7e)) (q (w 0x27b40b28155052e 0x109c19081110922 0x2c1a0bfc17f1092 0x1d442d7431b8222) (w 0x173c09b81350b1e 0x15042ff860f0636 0x5fc3048321052e 0x254086417f8536))) (q (q (w 0x188c2c880310637 0x10ac088834f06b2 0x124414b8541085a 0x5fc31982630f86) (w 0x27bc31343218532 0xfd420283fb0ba2 0x109e06489be8837 0xfec2e886270256)) (q (w 0x18a41908849880a 0x12440bf82630f86 0xa640bf86390532 0xc860ca849682ff) (w 0xc44f4c1310e85 0xd3c1ac86230b22 0x27b621586238c52 0x18e24f7c2971621)))))) (q (q (q (q (q (w 0x28b411f441b8836 0x150458b81ed02e6 0x5fc13187c3052e 0x285e14c85910922) (w 0x285c0a688490f2d 0x124431189ef0836 0xa6413187c302fe 0x188e0ea8a7c8837)) (q (w 0x18cc14c841b0c51 0x2cb42c7441b8532 0xa6c0f382ad0562 0xd6420d817f0922) (w 0x4341558b208f87 0x78c3c386c1012a 0xa642ce835303be 0x1f0c20d817f0922))) (q (q (w 0xa6620d817f03ce 0x1e1e2ce83530d11 0x275211cc2530471 0xa642ff49d586d6) (w 0x8ea14cc29b0f86 0x235c30247c383ee 0x754248853f02ca 0x183414c841b02fe)) (q (w 0x236412987c30536 0x5fc0f1849103be 0x12b214cc29b0836 0x1bea255c4970956) (w 0x1bc23e1c6e708ee 0x54a46bc6e308ee 0x54a4f7c1df03c6 0x28c42394a178dbe)))) (q (q (q (w 0x1ed404a89cc945b 0x20ec34e49cd812a 0x432518c6c90d5e 0xab4158823f0392) (w 0xa6420d817f0922 0x14cc2258534953b 0x1aa427a86ac8897 0xa6404a8a9c960f)) (q (w 0x2c241cf42998922 0x5940ef81e30dae 0xa6420d817f0922 0x27bc12989cc953b) (w 0x5fc20d82990dae 0x2ad43634b098922 0x1a4c0f385a50216 0xa640bf841b1612))) (q (q (w 0x54c0fb8238956b 0x124455a81c9012a 0x106c36b81e303be 0x1bd211cc29902fe) (w 0x26c435386b7094e 0x1b9414b8b1501a6 0x94c5848693153a 0xa6436b823913de)) (q (w 0x1824248817f0836 0x122a0bfc29b0532 0xa1c0a9423985fe 0x65c3f042978512) (w 0x24c11e4299829a 0x106e10189408537 0x124652981630881 0xfba253c2031402))))) (w 0x5cc5004a9d8e16 0x1739442 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760032774),(9,20771479586611490352364473812655661070),(43,62871559107391442738356366),(60,6678496061790367228048),(96,123615100291544634567647238),(122,990895282853224588),(128,95),(129,101167352037527),(131,720663362091008142),(159,10994736881380184383498),(162,14905419600110310195234),(174,10847144907794660253702),(185,73450729886136926427553966),(188,128104850071694),(189,101716571013289),(191,516155),(197,297140974714950986839901093940),(209,2271899778577775247328590166507581),(213,95663820357678),(223,109412682432649),(227,102816552321087),(249,1819521877275213875),(284,36876296268389995665547306),(308,31240590312484671468248254063212470298),(331,125357010673832),(332,1053945129424298158),(333,968375087236792473),(350,14794739153262386675778),(359,534855083523247076908274466960),(361,247614002861602096447494873094),(362,1035927976296177703),(375,1094503917570736158),(379,1094503917571219657),(384,1058460275534569670),(385,11419342051820232380133748833328433287274953105442),(390,1058466322915647630),(392,3800466176732373311510),(397,100616052662414),(400,8707921672960638042284),(415,134156727500951),(438,836881924411169340971496931398),(439,8523413693780991590574),(442,1094498966547349654),(444,1040455772025569327),(451,170161456621576387110593497139729249402946),(455,102265185591326),(460,48664909506187461743329310),(461,133605160050838),(463,12349530278),(464,463919145969926223),(470,8412683686993852940441),(491,102816283861146),(499,69823804902812966394978326),(500,508965588342407242),(502,52780652257309),(518,14832844956),(519,129207985979598),(523,549501283456376894),(525,1094498966815842487),(527,562999986703556637),(529,396364600662286361),(531,986388934446801053),(537,4464621025928092524561),(540,194620672491619),(541,282281160255261575416230772770),(542,194621209395299),(544,15705358563),(545,16242229475),(546,16242262243),(549,20771662187726601073905051704949538850),(562,1022377595465416742),(565,1040455772025569454),(568,87971601801358),(574,13282160193960348811304),(575,15638003880),(579,563012083009732682),(580,6309335972843594014818),(582,6309335972843526832202),(583,14564376781),(584,73450877442072918235619495),(595,73450877460089516103991465),(596,168800160858396484364908356664655144878146),(597,129207784276138),(598,15906472108),(619,1103511113872875695),(637,927828394320977935),(638,120410952958111),(640,16443654356),(641,16443654324),(642,16443408564),(662,102816283877533),(668,37783396411906800039993369),(670,2535603294400293739227754827317336),(674,282282369181081190045405478946),(675,15089887040847405711394),(676,14499591230488700059682),(677,121510062260368),(678,3187043),(679,12617998506),(681,14905428604010761609222),(682,3350827),(683,4464621033075656900646),(684,11548112178695171801122),(686,16443482301),(687,282282369181081207639739269186),(688,14647165200672710262850),(689,14942313105852063088706),(690,544997684566941737),(691,4612167936026263937053),(692,15052993570294320398402),(693,37783433390990833471946833),(694,3579091738698310737949),(696,3187027),(697,508960089509019662),(698,414381198463688735),(702,1094477526137757846),(703,1058466873409659034),(704,396364600662482975),(705,8670996655768945770638),(706,4243165518152532975642),(707,1026942225236975816),(708,11419342045014585244566313304051625199407806750754),(769,117657945710681),(785,797205861105492048),(789,1094498968695120082),(896,1094495120471548102),(897,100067236364351),(898,109962371203209),(899,126457662546031),(900,1035906536960811024),(901,125359158403281),(902,113813011112078),(903,15436464239),(904,4058747620858488348719),(905,126451421356128),(906,126454038577241),(907,10201464921),(908,103366643826839),(909,932357836364963985),(910,837722313356206107),(911,119311240405144),(912,1094503917638443206),(913,1026940026482163865),(914,544999334170386520),(915,436897547735531551),(916,8486484160886587252763),(917,495447642164674619),(918,1035907085978312785),(919,549501283859152958),(920,752161617890566242),(921,1058466873409683663),(922,1040456873416392902),(923,1026937277300465809),(924,133603012305049),(925,8634058125027915120782),(926,981870488190722141),(927,87971601817742),(928,1103448436743397464),(929,10738720910),(930,103366643826847),(931,133603280773279),(932,8670739917045080899614),(933,101712946692184),(934,8634058125027579388063),(935,121510465020054),(936,4169401061505165893649),(937,15435948139),(938,396364601467789343),(939,120960977617055),(940,8412701700842472407194),(941,3579078218551902052378),(942,1094498968695120022),(943,16443408569),(944,563016481123033141),(945,126457998663854),(946,842261651675889806),(947,4464621033075656671270),(948,544997684231733304),(949,118209916428351),(950,7490080713748104462364),(951,1044962122311065775),(952,968361891486441614),(953,932341340871843994),(954,55009703884198276164223001),(955,436899746758787103),(956,10201276503),(957,851272699154243614),(958,119859250683962),(959,86322065391674),(960,2535581007851665260734022372622370),(961,1040449725382910154),(962,1053945129088696474),(963,927820695659610193),(964,14430150809),(965,1089968428347703312),(966,36876185380734129878220847),(967,6604483851631446155290),(968,69517846858858389348024376),(969,1040432131183337622),(970,117659958714422),(971,98967925784622),(972,932341891634380959),(973,563016481593065532),(974,963869287847886934),(975,14315123807345938333762),(976,98967590600828),(977,113260301770782),(978,12416393279),(979,120407261962393),(980,102815075917977),(981,118208171557006),(982,12215115830),(983,986391133402873998),(984,986391134678106271),(985,1062978718233223343),(986,932341340804694166),(987,118208238706842),(988,1094504467595583658),(989,5866749241203313983512),(990,116009148301454),(991,1094503917571162290),(992,36876480672772091640733722),(993,1089997561312190569),(994,128653464559646),(995,1035941174596984862),(996,1053955573106466846),(997,563013182722654270),(998,120410684514446),(999,1058470170803519662),(1000,1053905541636317280),(1001,118210050654367),(1002,16309330130),(1003,4058499894839288782862),(1004,4612122917623988445215),(1005,15704383591),(1006,100617059377294),(1007,8486340030308973068315),(1008,102816619602090),(1009,102816686727318),(1010,102816686727321),(1011,15704899695),(1012,113808983597127),(1013,128654538301536),(1014,14631010397),(1015,981886985562701887),(1016,4612231017210728349721),(1017,3210012722792375828505),(1018,128657021952174),(1019,1040450824424702118),(1020,101717040799896),(1021,544999332425170969),(1022,36876480528639309231087642),(1023,1094498968963571890),(1024,37783433377478385054007338),(1025,70730056216931436008702000),(1026,8486484158686758821927),(1027,544999333096251417),(1028,4612235521361185693788),(1029,4501528034770401321015),(1030,87971601817750),(1031,66499000685049677957808190),(1032,508963937866612783),(1033,6309281903255692296206),(1034,102266258841655),(1035,86869271273502),(1036,119308287082633),(1037,4612231017210325721117),(1038,1035945575932575886),(1039,8523413689382676512911),(1040,4169459615997507272721),(1041,563012083009683516),(1042,1094498968963571893),(1043,8412701704141543784598),(1044,435807789572486786967824457754),(1045,1053944579131490446),(1046,121510196510876),(1047,100066162114623),(1048,819750799357239312),(1049,837765196256469035),(1050,122105197404643204859756578),(1051,990912328639144095),(1052,544999332492271641),(1053,517963990832963606),(1054,1040455773166624934),(1055,33249260347934903093248014),(1056,1062978719844098255),(1057,1040432681274695830),(1058,436899746759041056),(1059,1058466322848465038),(1060,55314776430448002405736494),(1061,100066296061983),(1062,4169450606599229276177),(1063,8412701705241055789210),(1064,125908511481958),(1065,1058448728581857422),(1066,4243030392569445408806),(1067,4169459613798484017169),(1068,4612231017210728341529),(1069,102816283893914),(1070,4501523521823851372599),(1071,1044962121573064870),(1072,34156212967058508525740046),(1073,120410617757855),(1074,120410953302203),(1075,66194518484145509484929054),(1076,116009215451290),(1077,6161707950666083065898),(1078,113808983597131),(1079,252231819058208793),(1080,4464391319254533922841),(1081,752135226322731030),(1082,120960977617083),(1083,102266796490815),(1084,5829873742162616893457),(1085,103915594293390),(1086,96218677321870),(1087,16443449524),(1088,950326599302791218),(1089,8560329705973257412745),(1090,806178421918326822),(1091,56826413414915290053197854),(1092,4501528034769931788338),(1093,7489927593561005318186),(1094,134698295296056),(1095,1089984367642452046),(1096,1058466323049865370),(1097,128101225529400),(1098,134698295427128),(1099,129207382008015),(1100,14765744330),(1101,1035946125889749142),(1102,1094495120404332698),(1103,927841585306673206),(1104,1035928531555958934),(1105,1040449725315760270),(1106,544999334170386488),(1107,1026942225639637192),(1108,936862535503962271),(1109,69823878784448976383066262),(1110,1094495670428696791),(1111,8523422703179806228630),(1112,8080642281020750913695),(1113,118211594494102),(1114,8486047271590155714616),(1115,120960977617047),(1116,134704738697353),(1117,118761685475478),(1118,120410617782426),(1119,1040450275608486039),(1120,4612231017211802476600),(1121,4058752127208773836847),(1122,4501528034769327579191),(1123,4464621033075992485936),(1124,563012083009781840),(1125,8560329705972183711912),(1126,932356186829086879),(1127,4612194984014454849553),(1128,8966063473609245655096),(1129,16376553698),(1130,1094477526070509718),(1131,1053968764226060393),(1132,810742502202261534),(1133,1040450275608510671),(1134,5829855740962542395422),(1135,8043744272225300602907),(1136,4464391319254533873686),(1137,4612235516961662402589),(1138,517946396431925270),(1139,4169401061505165950993),(1140,1094495120471548054),(1141,133605831188693),(1142,1094498968963555482),(1143,1058466322915647686),(1144,553991138517336086),(1145,1040449725517127863),(1146,995348850271780896),(1147,1094498968359362743),(1148,133056142303399),(1149,101167352160406),(1150,8486488679886492393677),(1151,8634067138824709456076),(1152,986391685037965471),(1153,71032767710572707816292511),(1154,134156727582907),(1155,133605831123122),(1156,109412682498185),(1157,391843957598208031),(1158,819754100107386934),(1159,3579064710501799034897),(1160,4464621029226963206169),(1161,87421711687822),(1162,436896997308620825),(1163,70427603630808318149271692),(1164,1040449725517127830),(1165,544965794837291033),(1166,549490836887814191),(1167,1035923579994882110),(1168,716156463458951310),(1169,1099011914909311159),(1170,8670987648019868377263),(1171,986376289995956366),(1172,563003285842886736),(1173,436896997308817433),(1174,563016481593163864),(1175,8375384821547146109007),(1176,252231819058208790),(1177,37783433147766762685849629),(1178,702645111263797276),(1179,16443408573),(1180,7748434238013682426006),(1181,1053944579802652841),(1182,4612122919274396975136),(1183,133605160050871),(1184,133605830893746),(1185,1040456873416532166),(1186,133605361270971),(1187,4612095880082298912797),(1188,4612122919274195189789),(1189,4612122919274195181597),(1190,73450951463264434129682638),(1191,563010432869580859),(1192,4612231017210728382493),(1193,120960977658043),(1194,1094503916765831355),(1195,4464621033075656900678),(1196,436897548205604886),(1197,134156727763127),(1198,118761685926067),(1199,1099011914909311157),(1200,563010432668254239),(1201,563010432869818430),(1202,119309226336310),(1203,87421510402081),(1204,117659421843502),(1205,120960977617075),(1206,4612231017211802476632),(1207,436899747497443360),(1208,4612122919274396909600),(1209,8486466158589753508040),(1210,896276805966422114),(1211,563003285842886688),(1212,544999332425162777),(1213,33551565774483883175895062),(1214,4612194984015663161404),(1215,8486475169637500305608),(1216,36875705900513246224801823),(1217,8486331036855090659496),(1218,508960090381475872),(1219,4501442453732627988506),(1220,8486331036855292018862),(1221,2515308503280075497729613917339700),(1222,100617260703910),(1223,3579091738697773875229),(1224,8560329705974331457736),(1225,563010432668196895),(1226,133605831114962),(1227,3468402267055859392541),(1228,4612194985665400275021),(1229,8486322025807343861928),(1230,98417029406874),(1231,98417029406873),(1232,133605428519069),(1233,549497984720166974),(1234,1094501717474140310),(1235,133605360902237),(1236,563010433742258238),(1237,100616455323807),(1238,102815008735374),(1239,133602609111123),(1240,133603012305055),(1241,7489873541567504572430),(1242,127008023109787),(1243,133605092802710),(1244,4612194984016132972623),(1245,1067415241476603984),(1246,544983389170819097),(1247,100616052662426),(1248,129207784677578),(1249,1094503917571113162),(1250,1058470171944542412),(1251,517974436596113470),(1252,134704403030203),(1253,133603213525146),(1254,932346290217803935),(1255,549501284127588414),(1256,4612235521361185693756),(1257,102815008759950),(1258,4501523517975896342554),(1259,810743601982406702),(1260,972895731106177177),(1261,1022384193340588082),(1262,1067478470241165512),(1263,563016481593196636),(1264,3579091739247462580241),(1265,12214255646),(1266,1058472916629209118),(1267,8966176092744169717970),(1268,10671497358),(1269,20605488388510002600252167781001789506),(1270,430851192642043078680024645678),(1271,125356406612143),(1272,129205167038618),(1273,3529537925511141810234006117400608),(1274,981868288160776281),(1275,4243174525351855054870),(1276,4169401058206027079705),(1277,73450914457170900581499034),(1278,127008761258150),(1279,4169401061505166336032),(1280,1094477526137757862),(1281,33249408066022474269712398),(1282,4464621029226963197977),(1283,4612122919273658318877),(1284,1026942225773822109),(1285,508960090113040416),(1286,64987511112390551941013536),(1287,65288783476248604570755208),(1288,601709892008019875145216278732),(1289,102816619479190),(1290,133605831172283),(1291,98967590600824),(1292,282281160255261593010564563010),(1293,32342344752912631104413710),(1294,101167352135835),(1295,8117414171977224265882),(1296,73450729886136926427529384),(1297,932332544577454225),(1298,129207784661199),(1299,1044962122311327951),(1300,932333094467485841),(1301,85770228736031),(1302,1040455773099507878),(1303,1058466323519676623),(1304,8929206034048377094166),(1305,56825896815999337094086801),(1306,1103511116020621519),(1307,14362542169),(1308,4169401061505434361873),(1309,127008090284239),(1310,8412701696994047139994),(1311,1026942225639629000),(1312,133603280773274),(1313,133603280773277),(1314,4612231017210124361753),(1315,6678442016945235722380),(1316,1094503917638443174),(1317,8634098642579275219111),(1318,1022377595532795942),(1319,4612208489314705178653),(1320,932333094467453073),(1321,133605830852786),(1322,111611974123661),(1323,65289410570967669760229521),(1324,1089954680358510679),(1325,115459191160925),(1326,436899747228549145),(1327,127008760971335),(1328,1094503917571096746),(1329,6715051742027816812576),(1330,8043600124601765904416),(1331,66196141802114401211973664),(1332,10671595673),(1333,63475320946320323218677814),(1334,7600864798369817772176),(1335,1058448728716075162),(1336,436896997979717657),(1337,4612235508163488981045),(1338,113256207884305),(1339,1094503914618085530),(1340,36574175444404033942659089),(1341,936862535235526815),(1342,563012083009585200),(1343,932341891634380945),(1344,1058459725644292241),(1345,102816485294234),(1346,7600878243190485016591),(1347,1035927981598785678),(1348,4169401061505165942801),(1349,116011094728858),(1350,128655075172406),(1351,119857237205085),(1352,113261912383542),(1353,4612185971318447603792),(1354,1058449279075868826),(1355,1094503917571219669),(1356,71032915207958055708082318),(1357,87421577068602),(1358,8412701705241055862938),(1359,1094478076094881962),(1360,1058470170803527855),(1361,851280396406726710),(1362,553996086655254608),(1363,37783433413506082427076697),(1364,1040428282691272873),(1365,3579064714900315496473),(1366,36876185524866912287842330),(1367,101716369547318),(1368,8523422699330979070151),(1369,837768498281513018),(1371,56219515161046939129290769),(1372,56219515188070186161209369),(1373,837755298839748666),(1374,6863008549519725232191),(1375,4464621025928226742289),(1376,1053962723422486682),(1377,4501523521824455581746),(1378,118208238706845),(1379,1094501167718318230),(1380,100067235856447),(1381,990912328639144093),(1382,1089950282781990928),(1383,4612231017210057252889),(1384,100067235987519),(1385,963870387493060671),(1386,720663361889706126),(1387,846779545021571226),(1388,53199082463666751791022216),(1389,8412557568060398190735),(1390,102815075917966),(1391,6715425585332479049791),(1392,37783101264018667076845585),(1393,56825859922511189674983568),(1394,103366643826845),(1395,120410080772283),(1396,100066162245695),(1397,8928935753746619809817),(1398,15638143144),(1399,15638143161),(1400,8043492053604476100638),(1401,7933045794488340832286),(1402,86871619870750),(1403,549501283254911023),(1404,71032915316044996990574763),(1405,549497984720027695),(1406,544997684231815238),(1407,120410617364573),(1408,4612122915973982584861),(1409,927820696397815889),(1410,7600761199081552486428),(1411,1089988765688963158),(1413,125356742205612),(1414,4612231017210392829981),(1416,436899747296051263),(1417,8486470661088325591190),(1420,1035941172315086919),(1421,851281496925184150),(1422,100616052662429),(1423,133602945056927),(1425,579425459663930110099156361358),(1427,127008760987814),(1428,126452159619177),(1429,125356607897766),(1430,101167351988383),(1432,96218006151313),(1433,788217906391285776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8255ac44f1615 0x1b8636f86db09ea 0x113c0a94b0982a6 0x2c560fa8152961f) (w 0x2c5e37c84f50de9 0x1ae2590c8230ddd 0x174a592c5e907fe 0x2b2a597c5cf053e)) (q (w 0xfec32180cf1516 0x4442a0842f07ea 0x164c1ac827d038e 0x2cbc417813715d2) (w 0x2112545c877038e 0xa7c2c783590222 0x2cbc41781371516 0x21165748877038e))) (q (q (w 0xfc452a806301ed 0x33c13c8277031a 0x21141fa83fb0bfa 0x4dc4178a8b053e) (w 0x21dc0e38703165e 0xa7c321484584fa 0x61c4454a8b8bfa 0x2cd6202882e9117)) (q (w 0x13d43294845908a 0x205c3054b378ca2 0x2cde59b829f1673 0x21da59dc1930a9d) (w 0x9f42798b37120a 0x2116422853b0a5e 0x2416303829f0c99 0x9f4422849f1676)))) (q (q (q (w 0x2116574870310ee 0x2a2a59bc54f10ed 0x2e406b882f0eb6 0x2cbc55484431396) (w 0xa1c14582a515be 0x64c24b81c70512 0x1c0c43b87b305fa 0x127c48281930a9e)) (q (w 0x2ba443b8703093a 0x2cfe15481c6967b 0x21dc0e382a5166d 0x35c4718a8a966f) (w 0x2cbc55484431396 0xa1c14584ab15be 0x14ec59b854f0512 0x2cf442288770e06))) (q (q (w 0x2414422882291c7 0x2a2a59bcae911c6 0x9e441780cf12fa 0x211457488770516) (w 0x2ba2471c8e3120a 0x2a2e48288451046 0x238c5978b35166d 0x2cde202898491c7)) (q (w 0x21dc47181931515 0xd643ba4a8b8e06 0x4dc09a85930b66 0x15045458405165e) (w 0x21dc57481c70222 0xe644174775905e 0x2ba443b81c70a82 0x239a1ccc775053e))))) (q (q (q (q (w 0x4dc2c7882f15ea 0x2ba40e381110a82 0x2743ba829f10ee 0x2cbc59a8822905f) (w 0x24144228ae9105e 0x1c0c43b88e30326 0x20bc1cc85ae905f 0x28e21ccc775053e)) (q (w 0x1f941cc47758a82 0x16bc3d2817f0bea 0x7a40f58b14905f 0x238e1018274908b) (w 0x2642fd83bf1601 0x23640908257047a 0xa2c14382890b9e 0x5fc2fa83990402))) (q (q (w 0x2bac1e688d0920b 0xe6411e82430c1a 0x17fc13b806f00ce 0x17d41cc8201105e) (w 0x20bc2ff890502fe 0xbb4453482f8c1e 0x183a482c3af0766 0x4845804a398732)) (q (w 0x2ba6033827a9517 0x2bae25581b1092d 0x9da580c1db0b1d 0x26411e4b358402) (w 0x2bfe1b28afe967b 0x8f411f81631629 0x124c4a285fc9683 0x182c0908a5312ee)))) (q (q (q (w 0x22c3cd86030b5e 0x17fc0cb8405167a 0xa2c2e7827d0c1a 0x95c11e815f0c1e) (w 0x2d0e144828711b2 0x26be1f089af0a65 0xa1c46c82571439 0x8ec5a1827b0512)) (q (w 0xa2414388d904ae 0x2d163cd860c9687 0x80c30585ff080a 0xa2c2e7827d1686) (w 0x78c5544b438c1e 0x2d262588604968f 0x14ca5a5c2d10bf1 0x25542fe4b4d8a32))) (q (q (w 0x255628b85190c0e 0x18042f785f70606 0x112a181c79b0c16 0x17dc18183c912aa) (w 0xa1c46c816d0bde 0x182c2f986090512 0x173c202860d0f36 0x5b613e860f0516)) (q (w 0x2a942fe886715e9 0x17e41a784170a32 0x2d0c417860d02da 0x183c2ff84050202) (w 0x5b6304828b0b9e 0xc0e30582ef0c0d 0x2d1a225c5150a2e 0x13d429848678326)))))) (q (q (q (q (q (w 0x92c3f94955893e 0x2a960818b408fe7 0x2d0e0b1846d0306 0x2d3e0bf81c70b69) (w 0x1eea5a8c27d0f35 0x54a3ddc4b50966 0x1b4c0a94b538b82 0x2d5e5878a5296ab)) (q (w 0x1a340a94b5984ae 0x1a3c0ad863e96b7 0x9ae0bf826a96bb 0x2d7e25f84bb0dc5) (w 0x2d860d5817f0c3d 0x2d8e34482ff0d5d 0x2d960bf829d0c75 0x24523fec5210ff9))) (q (q (w 0xefc41d4b6785a2 0x2042dd4b69810a 0x7c41154b6b810e 0x48c090858a96db) (w 0x21560bf885496df 0x2dac2d980830c81 0x46408d859c96d7 0x2dc636081528233)) (q (w 0x54a013c0270671 0x4042a14b738d9e 0x209e1bd882696eb 0xcf25bbc06909d9) (w 0x146c3664b79884a 0x1b1428b86cc96f7 0x1abc28c86cc96fb 0x2e060c381bc96ff)))) (q (q (q (w 0xe0413d849311ed 0x238a5c1c0d7128a 0x94c5ac8b858322 0x56c3f94b878546) (w 0x25141c089fa9713 0x1b24362820701ae 0x146428a85170d5e 0x27ee5bd865f0d9a)) (q (w 0x2dee102833f0479 0x12b219fc069067d 0xb43eb4b8b865a 0xe4c28047d78982) (w 0x3bc00c840a971b 0x12fc2a14b8f81e6 0x2e4e08087ca9723 0x20ba462c36b1189))) (q (q (w 0x12ec3484b958542 0x8c40e64b978982 0x71c32c423184ea 0x80c2764b9982fe) (w 0x2576038895c9737 0x2e7616884bd0675 0x28825cfc52707c5 0x196c20d8299094e)) (q (w 0x28860dc817f15a6 0x26264a0898914a5 0x145c2408a2116e9 0x115c24284350d5a) (w 0x2712242c4370d52 0xd2c1a7868511fa 0x12fc0de48fd8d4e 0x19040ad81b915a6))))) (q (q (q (q (w 0x91c4428a529443 0x7640eb85470416 0x2b4c30a869f1442 0x1aac320815b0372) (w 0x196c1018988910b 0x1ab428a851b0d52 0x196c26b895e9313 0x135e28a851b0d52)) (q (w 0x151627a84f90a89 0x15124afcb3b0cb5 0x68629985350342 0x1aa432d820714a5) (w 0x1ab428a851b09ae 0x1516200856289af 0x1a9c510c4b116e9 0x26661aa89989743))) (q (q (w 0xf0c1e484f50abd 0x125a2afc5130a1e 0x262444281871376 0x15e447e84d70c4a) (w 0x1464354843d0d36 0x1a743568ba10a2a 0x12c43528457086a 0x221635586a708ee)) (q (w 0x125c25581b30a9d 0x4c418d41b38326 0xd6434285990062 0xc6e34e84d9069e) (w 0x23f62798923160d 0x1c9412187e5146d 0x248e35584770a1e 0x101434d84270bb5)))) (q (q (q (w 0x23f4491442787f6 0x196c35581b315a6 0x1a94353888502fe 0x6a40cc4885886a) (w 0x73c44583449247 0x1fd4278488b8066 0x122c0c4865b040e 0x7544458625090a)) (q (w 0xd64342859909aa 0x1a74464834b069e 0x10d43568517093e 0x10dc35484b70902) (w 0x1a9c3558477110a 0x2216035857c890b 0x26ee342888b0b31 0x15a2008c011027d))) (q (q (w 0x221209fc4030802 0x12aa200c8f70836 0x66e0cd8885830e 0x594081c1031085) (w 0x2e860ca84aa91ef 0x460de80110381 0x28622a2c4030a89 0xba418a838909ea)) (q (w 0x29f4411853109aa 0x286628b84af093e 0x10ee27a84f90875 0x59459381471685) (w 0x32c0fd82769747 0xf2418c8562974b 0x1314218842f0786 0x157c1aa84da8633))))))) (q (q (q (q (q (q (w 0x166408e85fa974f 0x2c9a5d4c033006a 0x157a0bcc46d02f2 0x10aa5d3cba70942) (w 0x13242618545154e 0x10e42bb8ba708f2 0xa0c2a344c3895e 0x1aac2618542954f)) (q (w 0x1a7c242869d0d4e 0x404356851b0ce2 0x222e0f3888a8987 0x2eae1ac86850b32) (w 0x2ea42cc83191099 0x11b40bc84750066 0x1a8c21a869f0ce2 0x1aac34e8101090a))) (q (q (w 0x12cc34284b50c4a 0xd5c26d43198d4e 0x14d429885450a12 0x136e28d82830946) (w 0x91e12482470a8d 0x12d418c81650c49 0xc6635384850d46 0x12743b085650a8d)) (q (w 0x5540de8187092e 0xc6447b8625073e 0x15e426d82470c82 0x19c435284390aee) (w 0x1a8c21a86150d3e 0x1a9c356869d090a 0xc6626182430d56 0x51426dc5450a5d)))) (q (q (q (w 0xd5c141847b0a12 0x29f450c876109aa 0x130c18c84af093e 0x185434f86710a36) (w 0x1a9c356869d090a 0x12842b141458d56 0x144428a83c30a5e 0x1aac20088fd0d52)) (q (w 0x19c434f86ad0a8a 0x51c5c084aa8633 0x11b40aa83191196 0x12d45d3847508f2) (w 0x10e40d985770c4a 0x10d434f86710d4a 0x1ab434e84850d46 0x51432d86ab0d4e))) (q (q (w 0x128628b89ce8633 0x213635684c38202 0x128c12349cf8d4e 0xe7c23a864109aa) (w 0x10d430a869f08da 0x1a9c35684850d46 0x4226ac2430d56 0x13540aa81bd0336)) (q (w 0x15e43128555096a 0x1a9421c83190366 0x10d40a2865b139e 0x2c1a008c6a7090a) (w 0x10d428784f311a6 0x271434d41458d56 0x6842cc83fb1502 0x5c42a3819f03ba))))) (q (q (q (q (w 0x6cc32d8761028a 0x10e431286850af2 0x132c25a84b30d4a 0x1a7c29b84af098e) (w 0x1a7424284350c2a 0x4435586a70d5a 0x6f64cc855e8337 0x1aa434d8a150cb5)) (q (w 0x14bc28a85190a36 0x13442a2842b0a0e 0x15dc0de8479099e 0x10d434f86710872) (w 0x1ab434e8101090a 0x66c00886ab0d4e 0x66c35681011352 0x10d426b8542837b))) (q (q (w 0x776352819b0202 0x133c2a283c90a19 0x68628d87610342 0x16ec0d087e50cb5) (w 0x151c320820f049a 0x18940eb82470876 0x10e42bb857903ba 0x121430a869f0ce2)) (q (w 0x1aac35386ad0d3a 0x440de81710486 0x26e41a58baa8343 0x1a9c24f869d1192) (w 0x20d20eec6ad0a2e 0x14bc2988545033e 0x67e0b884790a12 0x10ec29784290a19)))) (q (q (q (w 0x23240ee862503ae 0x68428b849f033e 0x121430a869f0ce2 0x1aac35386ad0d3a) (w 0x440de81710336 0x1e741298b408023 0x125c0c88b43012a 0x121435184350d42)) (q (w 0x2e54569817f0cb6 0x136a0b8c0110c4a 0x12740a2819b88f2 0x1a7435588fd02e2) (w 0x1a7c33881b315a6 0x5fc32d853b086a 0x10e42bb86a50022 0x109c2974145890a))) (q (q (w 0x1ab20cfc5990262 0x14fc18d4145828a 0x6cc5698625172a 0x440bf865b0d4a) (w 0x1a7c338819b086a 0x10e42bb86ad0a76 0x1a740b8849d090a 0x6cc56986ab11fa)) (q (w 0x440bf865b0d4a 0xa245a04171886a 0x4c42dd82b3011e 0x76c2a38599049a) (w 0x5c40ea81d903ae 0x2e5435581450486 0x6cc2bc862515a6 0x1a8434f86a50872)))))) (q (q (q (q (q (w 0x121435184350c2a 0x516008817f0cb6 0x5c62dd8abf0b31 0xe640e3812f0262) (w 0x66e0bf865b0a82 0x5fc32d87a50fc9 0x16ec55f819e8343 0x23f43128b950342)) (q (w 0x10d4350819b1746 0x150429d84850d46 0x1aac008817f0cb6 0x1a743568145093e) (w 0x60c08140118d4e 0x40e3b78165164e 0x29ba0a2caf70c49 0xcc2cc419b80ce))) (q (q (w 0x67e1a58359068e 0x146c3548b071015 0xe0443a41bd8d5a 0x1a8c47b86248633) (w 0x190218dc4b1096a 0xbc0854427837a 0x11cc01982dc88f3 0x176a242c1d113fa)) (q (w 0xfec202869b1342 0x132e21784c787ea 0x133e24f85170a61 0x1aac268c0110379) (w 0x30c51185fa89ab 0x1a6c5cf80b911be 0x2a044e189c505fa 0x1a7435684c70202)))) (q (q (q (w 0x131c20b8684898f 0x135434e86ad0a36 0x1a12263c1030c82 0x29f41a5834f1116) (w 0x131c35284af093e 0x1356356869d0a36 0x145c26dc49f0911 0xa5c352854f095e)) (q (w 0x58426a865b0366 0x1ab400886a1090a 0xb340cf8684890b 0x4426c8957069e) (w 0x1a920cfc4770962 0x1356356851709ae 0x135e355819f0d39 0x2ea408e87430bf5))) (q (q (w 0x132c26844d98222 0x132e259868509b2 0x190435586ad0202 0x12142cc83590206) (w 0x150c34e84d70d46 0x6cc32d84d50202 0x16641ac8a7d0d4a 0x1a8c356869d090a)) (q (w 0x2bac401448589ae 0x2c9c2cc81c506b2 0x1a8c24281e303ce 0x1216356869d09ae) (w 0x64c43382970a9d 0x63c595842689a3 0x1aac00886a1039a 0x59421344d78cb6))))) (q (q (q (q (w 0x10fc355801109ae 0x121435084d10cb6 0xd3c1ac89ba89af 0x145c24f8a7d0696) (w 0x1a7426b86a5095e 0xc6c21344d78d5a 0x10fc15686ab0022 0x14542a182a712be)) (q (w 0x1ab4080843f0d52 0xd6440184d7090a 0x1a7426b81e70b32 0x67c351431b8d5a) (w 0x67e355869d0636 0x150c1ac84cb0d59 0x40c26386410b32 0x146c355869d0202))) (q (q (w 0x1ab435084d10cb6 0x7340c78b0a8637 0x19040f781650476 0x1aa458381bd09c6) (w 0x196c28d831b087e 0x1ab400886a109a2 0x67e0cf81d50d56 0x4040cf84a10d49)) (q (w 0x2884351419f8d5a 0xc6e26a81bd833e 0x64c213c0d71395 0x146428d869b0cb6) (w 0x1ab418d8443037a 0x77435241bd833e 0x1a8c2588477037a 0x5140cfc6ab033e)))) (q (q (q (w 0x10fc50a41458202 0x146c32d85150d52 0x1ab40a285190d36 0x26244618640837b) (w 0x189425a8011028a 0x1aac3518477033e 0x80c5c38a0083bb 0x11840aa815b0c82)) (q (w 0x110c0a2851b0cb6 0x6f4351847703ba 0x12d435586ad0022 0x176a0a2c19f0c4a) (w 0x26a20cfc823080a 0x51435241bd8202 0x153a0a2c6a7109a 0x19c2be41dd8552))) (q (q (w 0xc6e1018b8714de 0x71c18d84d10885 0x7760c981b303ba 0x80c5c380950af9) (w 0x31c0958ad68637 0x12862ed84858516 0x2e5418d8b07149e 0x1a840ee862515a6)) (q (w 0x1a740a2817f0cb6 0x4ac0cf41dd8d56 0x5fc32d8399038e 0x292c0e6419f8d3a) (w 0x238c52982a70512 0x4424482030fc2 0x5fc32d853f0a76 0x774352819f093e)))))))) (q (q (q (q (q (q (q (w 0x14c218dc1450d4e 0x127c29d831b160e 0x1a9c35581dd0d4a 0x2a2c250431b828a) (w 0x2e540d085bb0c06 0x1a940cf831b0c4a 0x1a7435386ab03ba 0x67e0a2817f0cb6)) (q (w 0x1a7435381710d55 0xe640e38131025e 0x5140bf865b0a82 0x2c2c50e41718d5a) (w 0x1a8413a8277031a 0x9f40a2817f0cb6 0x6860b886ad033e 0x80c3548b0709c5))) (q (q (w 0x1aac0d081dd83de 0x5fc32d853b0022 0x196a0d0c171028a 0x67c13e817f0e8a) (w 0x6843128b950d5a 0x5c435581dd028a 0x5140bf853b0cb6 0x5fc4a740118022)) (q (w 0x146c257880082e3 0x6860bf8542833f 0x20a2083c089020d 0x5fc49941dd82fe) (w 0x10644b8431b8a36 0x12860d780ee8833 0x1caa263c4b10d45 0x5fc3fe44cb82fe)))) (q (q (q (w 0x1c342a5834489a3 0x99e0bf826689ab 0x2ec26844d783e2 0x9aa283c28509b3) (w 0x5fc57d45098a36 0x152e2a684388a8b 0x17ea2aac02d0385 0x94430455f96d6)) (q (w 0xfec06189ae804b 0x10fc51645798a36 0x30c3c785788b33 0x25ca2bcc51b02fe) (w 0x6c424c45bb8696 0x11dc40841b1834a 0x18960bf872e8c2b 0x57c1cf46418a36))) (q (q (w 0x1a8617a80ae8d3f 0x1a8e2f484f50bd9 0x1cae3a987db0dc5 0x1d1628b85190d69) (w 0x1aea3a9c5150d71 0x10b23b0c6ff07f6 0x14644d7476f8fda 0xad415c83a68f1f)) (q (w 0x18241778b488fc3 0xf7447847fd8f8a 0xfec5a643dd885a 0x1d4e28c87529007) (w 0x202e28b85150ddd 0xbbe3e482ef0f8d 0x16923e3c4af0d6d 0x12bc34947c9930a))))) (q (q (q (q (w 0xbec00648298972 0x165c1a785a4906b 0xa7c32a484d94ea 0x1bf2430c3991472) (w 0x1d4e3a986bd0a3e 0x222e26084bf0d1d 0x10b41ac83bd0ded 0x10143ba48c9885e)) (q (w 0x23c628b865491bf 0xfec47ec3510d0d 0x73a499c42d0862 0x2a142f9495783c2) (w 0x2dac04285ae92bf 0x21c41d4971873a 0x26263ea86da92e7 0x1a4a4d4c6db02a5))) (q (q (w 0x166a4d7c4c1096a 0x183a4ddc5ab07f6 0x6ec13649cf95e2 0x286604381f1045e) (w 0x222251cc51b1239 0x146c35e4a858a6e 0x2b4e0b1839e957f 0x2bc622684490a19)) (q (w 0x14bc29983170345 0xc5e00380528347 0x2bee387843f0fcd 0x2c1e37c851b0ccd) (w 0x3ca585c0c30c75 0x1f40784b2b872a 0x149c55f4b43880e 0x15842b7835a957f)))) (q (q (q (w 0x10b41c182e307f2 0x2bc43f083a3074a 0x1bc21adc3bd0e4e 0x10a41c343839066) (w 0x9540fc829a870f 0x158623484408853 0x2b22b7c0070159 0x148c379483380d2)) (q (w 0x2ba3a2c7450d7a 0x9da5a4c391072e 0x146435b41fd83fa 0xfec35a4b4d8df2) (w 0x15641284b818de6 0x2e8e08b85d48ab3 0x1a6228ec51d0de5 0xef44ac4ba78f96))) (q (q (w 0x14942fa4ba985a2 0x4742c64bab8c0e 0x2c043044bad822e 0x2ebe28d86649603) (w 0x19b25d8c11d0b29 0x183a5d9c5250a2e 0x1d142a14bb59456 0x181c28b860e976f)) (q (w 0x2eb443c858e9773 0x196401685f490f3 0x183c53e8608975b 0x71c5b28b609777) (w 0x182a5dec703025e 0x2afc3be4bbf8a42 0x2afe22981528efb 0x2f062fa85270bf9)))))) (q (q (q (q (q (w 0x2f0e559851b0f41 0x2f16290851b0df9 0x19b45e3c5150cd1 0x26bc2a14bc9978a) (w 0x2f3628c859a9797 0x1aca5e7c11d0b3d 0x2f342d54bd18a32 0x45608a85de979b)) (q (w 0x24f25e9c4b5129d 0x149c3344bd5823a 0x148435c4bd78a3e 0x16d25ebcbd70cba) (w 0xf725ecc5bd0a4e 0xf760418543077e 0x2f6e08d81170b59 0x2f6c2d781210b9d))) (q (q (w 0x2f7e36b815297bb 0x2f862dc83cd0d2d 0x54a556c5231559 0xf343354be38d62) (w 0x16a41e6858a97cb 0x10b42178be106a2 0x2fa62cf815297cf 0x2dbc2d681250b19)) (q (w 0x17341e686fe96df 0x2f965f285b497d7 0x1a625f6c4050bd5 0x2c0a5f7c5d9080a) (w 0x2fc6218842d07f6 0x2fce37c84050bcd 0x2fbe2168bef13fe 0x2fd65f383fb17d5)))) (q (q (q (w 0x2fde2e683bf0d59 0x1bfa5fcc1e917bd 0x2fd45f84bed97da 0x2f841a7871697e3) (w 0x16ba5fac42d085e 0x162a5fdc11d024a 0x2ff65fd858f0236 0x2ffe2dc81210bb1)) (q (w 0x30062e381210bcd 0x2f2a601c0bb04d1 0x2e5432c8bcb8a36 0x2e5451c8666980b) (w 0x28e62188c05069e 0x4dc602c1e90565 0x302614889a8980f 0x179a5d7cbb3175d))) (q (q (w 0x2e544d385d517a6 0xc2c3e749a7880a 0x2f4e5ca85428f9f 0x203c5e3cbc5178d) (w 0xfd45ca81b9134e 0x12d4304480f9472 0x46c2fa894f134f 0x10b4407cb95101e)) (q (w 0x14bc266850c929f 0x208c2b28aa6899b 0xb344778607093e 0x15a43cf857106da) (w 0x133440b84f709f2 0x10ac1a5835506ae 0x183430484170bf2 0x17bc30085f50a36))))) (q (q (q (q (w 0x203c4a7811b0bee 0x1be21b6c3db172a 0x133608d869913fe 0x150c5d988970de5) (w 0x133437c84b511ea 0x2e541b6860f0236 0x13e64ff86b686db 0x14be149829117c5)) (q (w 0x1ada2b2c93d0d0d 0x2e543be83fb15ee 0x27fc37a457186da 0x18061df811b0d2a) (w 0x13343be891d0ac9 0xefc08d8b9506da 0x19644ff8666901f 0x10b42b886bc91eb))) (q (q (w 0x2f541ad457187ba 0x46c5ca857086b7 0x1ada2b8c3bf06da 0x12d437c86f706b6) (w 0xdb4407832f0ae2 0xd6e04183bf0236 0x10021b6c2d10845 0xa245c24571887e)) (q (w 0x24f61018b82901f 0x2c3c14480d704ed 0x80c49e829914a6 0x260a49ec1b906b6) (w 0x253e1018571170e 0x24f44a787e7176d 0x24f61ad8b950372 0x133430089af0f95)))) (q (q (q (w 0x147437e4601877e 0x202e2a1851d9016 0x2c545a082870e31 0x2b9a4a7c44f161e) (w 0x253e185894f0512 0x110c4a782a315cd 0x202a4a7c30b144a 0x18044a7880b8fce)) (q (w 0x24f41ad8b950372 0x1acc4bb86ea86b7 0x1adc4fb86f4929f 0x2a9e3a98af71473) (w 0xefc5ca893d06b6 0x13e4343435b8106 0xefc08d89af07ba 0x150c28d88f487bb))) (q (q (w 0xefc08d84cd135e 0xb341a588ee899b 0xefc08d89150e4e 0x23d65d786f289f3) (w 0x2ebe2a1893d9766 0x6e426684f90fce 0x2b4c48f44cd972a 0x1df41ad82570372)) (q (w 0x10c2266cb95099a 0xf744e482c10b76 0x2e0c19f87190926 0x294c25380671396) (w 0x80c2be8a0102c6 0xefc1ce811b172a 0x13341ad82570292 0x110c0b18aa487bb))))))) (q (q (q (q (q (q (w 0x202c0a58147144a 0xf743008aa704ae 0x20c1df8b950372 0x1ffa1adc4cd06b6) (w 0x2c9c4f3875d046e 0xf761bd87d5087e 0x25fa266c2051679 0x51227cc2c10726)) (q (w 0x16ee1ad8b95099a 0x226a27cc4f90ebd 0x13e627c84ed0466 0xe5447f460186f6) (w 0xf744ad875f058a 0x16ec0a2837b0c02 0x8fa300c35b172a 0x95c2dd480b80d2))) (q (q (w 0x202c4c145bb8c02 0x28d43af460182d2 0xdec1ee860112b6 0x1d7403487fe87bb) (w 0x23cc300c441132a 0x14121eec37b07ba 0x23cc3008b7b146a 0xdec1ee814904ae)) (q (w 0xd6c0dc85bb0022 0xfec4c286a687bb 0x16ee34d86ad0d0a 0x2f8c3d087d91565) (w 0x1a163f68bf48c03 0x2d6c5aa82ff0c01 0x27d4499460197c6 0x2f9c5f889bb0d7a)))) (q (q (q (w 0x1d7606189868d37 0x1e8455987d987f6 0x1592405c77d17c6 0x18022b2c69917c2) (w 0x75415982930522 0x1a6c09b85650fae 0x16ea2b2c23b02aa 0x46c1ee835b06fe)) (q (w 0x10fc2b286848c03 0xa4c603456589e2 0x23fe23483b291e7 0x1a1634288f30d35) (w 0x15940fc893382a6 0xe4c49f45658faa 0x159410284ed0ebe 0xf742dd809d0c02))) (q (q (w 0x202a2b2c11b06b6 0x1a1608d809d0d0a 0x1a141b287d51265 0x2740dc898303f2) (w 0x1a162b2811b07ba 0x1594342860109f1 0x46c1ad83dd0b76 0x13be1c984ee89f3)) (q (w 0x16ec27c82570999 0xf761ee835b0236 0x13e61ad80990021 0x22822b2c9430761) (w 0x11022ddc375087e 0x8141ba85bb134a 0x2e540dc81450132 0x5121eec3dd06b6))))) (q (q (q (q (w 0xb141ec45bb8132 0x524248898c8c03 0x1a161298b588923 0x203c3428b3d0289) (w 0x11a44db47d58406 0x1104405c09911aa 0x1f5414c814514a6 0x6e41ee87d58406)) (q (w 0x17aa1eec35b172a 0x203e33586ff0636 0x23563be81b9123d 0x24ce37c87cb0de9) (w 0x15924adcba70d29 0x178a2b2c2db10a2 0x24724c1c6a30e4a 0x261e37c8693178e))) (q (q (w 0xd3c32c8bcb0d31 0x261e5ca8431130e 0xb6c4288943117d 0x1f6435d48bf88ae) (w 0xec41c5871f11de 0x1a5c48c82db06ca 0xcea4a1c09d13f2 0xb6c5f0802d069e)) (q (w 0x250c1da83b1059a 0x19ac37f86f7178a 0x46c4c3433b813a 0x13e419d83cd1287) (w 0x2e541ad83dd028a 0xa8c079876e930f 0x1c4032823d055e 0x23bc180840b136a)))) (q (q (q (w 0xb6c1d8838b0e3e 0xcec1e689871232 0x5141ee811b013a 0xcee27c835b172a) (w 0x1c7c47787d90d6d 0xb6c1b283b10716 0x26bc37c86671232 0x27419d8537096a)) (q (w 0x13e41ad8b95028a 0x1f661ee89428677 0x15522b2c4570ac9 0x1f641e68be10706) (w 0x1f9c59381550aca 0x2740dc833b088a 0xd6c5ca814507ba 0x25ac450433b89f2))) (q (q (w 0x10b41fa88d50ec6 0xcec27c8b950236 0x1d8c1d743838372 0x13e419d8383076a) (w 0xd6c5ca81b9028a 0xe0e5e48bd28677 0xcec12b8ad30e1e 0x2d6a19dc1b907ba)) (q (w 0x24ca27ccbdf13fe 0x2e544d7895b13fe 0x153a2aac11b07ba 0x1c7c15183430926) (w 0xec4222838b0fc6 0x51416d85651232 0x2745ca85550b76 0x155619d83dd06b6)))))) (q (q (q (q (q (w 0x2c5458487250d9d 0x1d8e0fa8bdf142e 0x1cb42d28acd0e49 0x80445047d98b52) (w 0x15540a288a18132 0xcec1ad8b950372 0x256c1a789328aab 0xa2c09b82b291ab)) (q (w 0x256e04c87e29287 0x27d43bf89b307e1 0x26141fa83fb17da 0xd3c0168beb04c6) (w 0x2744d786f717c2 0x15541e6833b0236 0x25ae16d83b08677 0x2e5419d8a370b76))) (q (q (w 0xd6c2aa83b5013a 0x2fac3e586fa8677 0x2e540dc833b0e1e 0x15541e683dd013a) (w 0xecc17683d88677 0x2ae4331435b875e 0x2aec32e43d98cd6 0x155609b80f287bb)) (q (w 0x12d4307851b17a5 0xcec2ddc5f50c12 0x5b450e8276930f 0x12d43e5498d8406) (w 0x182c5ca8609134b 0xcec3078987131a 0x10d426d8606931b 0x182c20d857111c6)))) (q (q (q (w 0x2e5430484b50f96 0x95c12988d90512 0x183c225898d130e 0x110420d44db8676) (w 0x1f2c30589b3970a 0xa2426d8605097e 0x2634129825711b2 0x261c19d8b950c1e)) (q (w 0x136e47385aa8677 0x261e5a9829117b9 0xc6a4c6c43f1741 0x23cc52985ad03de) (w 0x239c2c5898d029a 0x17342da81b9087e 0x26842de49b78b8e 0x10b42d683f507f6))) (q (q (w 0x16d44db85c50ace 0x21aa2b3c33b0b9a 0x17140ea823b0312 0x2d4c4c682b303f2) (w 0x16d45ca81b9130e 0x44419d85c7096a 0x17120c4cbdd11e6 0x7bc13e898d0f1a)) (q (w 0x58c0f5823b0566 0x2f742c588f30312 0x146c2b38111023a 0x2e540dc85b50b9a) (w 0xc6c2f341898676 0x1e3637c86670acf 0x17220c4c7390311 0x21ae2e685c7134a))))) (q (q (q (q (w 0x3ca4c6cbc90a85 0x2afc19049a5819a 0xc861488293161e 0x6c45ea830b0d6d) (w 0x6c60dc81ed0b4a 0x1adc021804d0619 0x10b41fa83fb01f2 0x1be40d88bf900f6)) (q (w 0xacc4c684b5135e 0x4d40dc8ad30642 0x2e5419d818910d6 0x7b604588fa8363) (w 0x2fe21c1c1890705 0xe0c25a85a503da 0xc8415981b1023a 0x21ac56981b9026a))) (q (q (w 0x6c65ca833b0312 0x12d437c894b0bcd 0x26320d8c1b10706 0x2e540c481b90fce) (w 0x24c16741898362 0xb3e5ca8af68363 0x171c2da85cd0a36 0x1bda1c1c33b0643)) (q (w 0x257414d486b95ee 0x26de39c838291f7 0x21ac1de88fb0289 0x2e540c48383076a) (w 0x2c20a2c9b71792 0x626049829b00c6 0x11dc1ac81db1021 0x170c28d8b908707)))) (q (q (q (w 0xcec5ca85b50b9a 0x247a408c739028a 0x2e540dc88111792 0xc6c2f14145828a) (w 0x179a408c6630dd6 0xd645dd48fb9306 0x16ea2c7cb010b1e 0x9641904145828a)) (q (w 0x1f920a2c33b028a 0x80c572432184b2 0x247e3e585c88b77 0x2e540a2828b0b76) (w 0x260e19d85c7096a 0x6e43ea87790859 0x1e0a3bcc145172a 0x1de448f47d58616))) (q (q (w 0x12d44c185ad080a 0xcec2e68b950b8e 0x2f6c14585ba8ef3 0x211438c8b408b77) (w 0x211614582b311e6 0x12d42e685bb123d 0xcec5ca87790b8e 0x1f940a245bb828a)) (q (w 0x1e822ddc5bb04b2 0x17840a947798a2a 0x1f641ac8bf2923f 0x1ab24c1c42d0862) (w 0x4d415949b78a2a 0xa2460249bb8516 0x16a441086f69393 0xcec19085ae9043))))))))) (q (q (q (q (q (q (q (q (w 0x2aca0a2c5bb028a 0x2adc33543218342 0x5fc19dc5b50b2a 0x171c1df86a68b77) (w 0x16341ac85e693eb 0x16d41df865a93f3 0x10c44a489f893ff 0x16ac47386f893f3)) (q (w 0x176a51ac9f9143b 0x28d2552c5ad077e 0xe0c2c54aa7946e 0x21ac38a8717079a) (w 0x26c40a243839306 0x260e5b78a3490d7 0x26c60a2812b1639 0xec416d884d140d))) (q (q (w 0x2fac49a8a370136 0x2dbc0a28a35076a 0x2dbc1c14a359362 0x21ac5e48a351362) (w 0x105c5ff43838b76 0x1df42ddc42d1802 0x2c72435ca370fda 0x4c45964a358262)) (q (w 0x2cb21c1c383028a 0xe0e0a28383025e 0x5fc1ecc3d90b69 0x28dc4d889829567) (w 0x13ba4c1c38304b2 0x11a61d9835b08d2 0xea277c2af0705 0x26c084810d136a)))) (q (q (q (w 0x13bc0a281b91306 0x5a60b489aa9307 0x5140dc84ef1306 0x26fa277c38304ae) (w 0x19aa4c1c13101a6 0x13cc435817f0a22 0x1bc08684ed0062 0x90c04a8205137e)) (q (w 0x13bc51a89830262 0xe0c12c8a37028a 0x16417a800e90d7 0x11a44d5400f80a6) (w 0x26c102837f127e 0x4c41c1825910d6 0x4c40b4814509de 0x95c0a281b909de))) (q (q (w 0x5fc3e544698706 0x19a43f8866a90d7 0x1fc60bf85b50cda 0x4343f680310b75) (w 0x2f2404a89bf01a6 0x13bc51a87f10262 0x96451b8243028a 0x10aa4c1c4690706)) (q (w 0xebc4d783b511aa 0x1fb40b4806f136a 0x260c04d810909fa 0x13bc0988a350fe2) (w 0x90c12c825708d2 0x5a60a281b90706 0x2e920dac1b51715 0x8944b8428d851a))))) (q (q (q (q (w 0x11a60f58bf88707 0x251a136c17f04d9 0x1b3c4f744ef82fe 0x10862108b9c8d9f) (w 0x1c62083c127020d 0x53403c412780d2 0x23562098ae080f3 0x2c6a02bc2eb00ad)) (q (w 0x50c21d42eb8436 0x10ee28f88c48287 0x151228fc203170d 0x104c2b648c58a4a) (w 0x1096212891c8adb 0x27da20ac4151191 0xa7411748c98826 0x251e209898e923b))) (q (q (w 0x9a2253c149094d 0x5fc009426982fe 0x25c657889ea8027 0x13a2209c4130af1) (w 0x15045de4579887e 0x1e609580788a83 0x231a4c1c17f16d9 0x107455648c78962)) (q (w 0x50e2268142883b 0x1092226c5370a79 0x145c4aa44258542 0x8f407e885a8a7b) (w 0x1f6242dc2af0406 0x44455347d986b2 0x514095812f0262 0x263e06889be92ab)))) (q (q (q (w 0x25564aa8169028a 0x514157809b0fc5 0x5a43e9895502d2 0x163204dc14512aa) (w 0x16d20a2c59b07fa 0x1b120b4c595024a 0xabc3f14955893e 0x1b24435865f012a)) (q (w 0x1b1c04d86cd096a 0x12d40b8486b8136 0x1b1c435885b0cbe 0xf5a42dc09b0d9a) (w 0x12d4363486b819e 0x2e544fd85429357 0x216e04d89ab10b6 0x19624d8cb4b0c09))) (q (q (w 0x1fea168c66305a2 0x5c432f49eb8486 0x231e24f88c682e3 0x216c2df89eb1659) (w 0x1a7436586cd09ea 0x964596469d8136 0x26c42d86c90d3a 0x27ae5c986cc8d3b)) (q (w 0xc820e0c4b50381 0x1f2c59443219792 0x1fb43cd47cb8a26 0x27de36586c90d9a) (w 0x285a190c2570641 0x27ac3644a358526 0xa241438a1693d7 0xa2414389a8955b)))))) (q (q (q (q (q (w 0x2e5404d89ea956f 0x1a7604d89ab0d3a 0x1b324f5c2910565 0xd4c210417182e2) (w 0x5cc2b8819686a7 0x20020b9c2ad034a 0x147c21a86c50a2e 0x61c0b982b30836)) (q (w 0x26ac36681b911c6 0x26ac0b841738136 0x26c36381730136 0x19c20b9c69d10b6) (w 0x180c45a41978fc2 0xa1c2538b708837 0x197a210c2a30512 0x1b1428b84210a8a))) (q (q (w 0x2932210c09b0d9a 0x10040aa86c30e26 0x26c4d58a010ae2 0x1b1c4d5842102e2) (w 0x26c34e81730546 0x10c43ec8a3882e3 0x25b436141739462 0x108636686c90d8e)) (q (w 0x197a253c165164d 0x5fc333859511ce 0x180e258894e8a8b 0x10c41fd87d90d6d) (w 0x28dc088842d143a 0x196c1de865e8d3b 0x1f860bf85450cb7 0x1dbc1de84c70d4d)))) (q (q (q (w 0x177a263cbc916ea 0x1b24357865f1036 0x1a4a263c4c70d9a 0x1c1e38386e5097a) (w 0x2006512876f8a86 0x19ac37b86250dd1 0x110c400869c8c4b 0xef441d469d9792)) (q (w 0x144c3e587c29003 0x199c46386628f87 0x1ba23e5c6650cda 0x175242dc6f70e5e) (w 0x199c32f859511be 0x150a45ac17f0cda 0x247c58487a1149e 0xa2c143828916e2))) (q (q (w 0x25442ea494f84fa 0x253c33686690cbe 0x9f40bf853b0a7e 0xa240c984aa929f) (w 0x1e844e88bde92a3 0xa1c1448b551612 0x1c1a4e8c51d04fa 0xa244eb4a1d944a)) (q (w 0x197a4ebcb61050e 0x131a518c17f0fe2 0x10845b78b75143a 0x28762218bc9116a) (w 0x21e42ce81150bfd 0x28e62588b72822b 0x2f7a3e1c7c31265 0x95c19089339472))))) (q (q (q (q (w 0x1ba4320866a8643 0x1822320c6ff0dee 0x1be433385e71806 0x1b341de86ac9473) (w 0x1e463c886cc949f 0xb4e230800305a5 0x1bfa55cc5150df1 0x2afe37d8abb8a2a)) (q (w 0x1092089c1130bbd 0x1e443654acd8a2a 0x294a3c8c6c90d8e 0x2b4e10184410532) (w 0x1be437589110b99 0x2d544638bde95c3 0x77c0f181d50d9e 0x143c23b8b72918f))) (q (q (w 0x1e5a572cbdf1612 0x1f2a3cbc1b9118e 0x1cac5d747cb82fe 0x199c4608662918f) (w 0x2c060bf866d0cd2 0x16524c6c17f1319 0x29e62da865f14f2 0xf3c1e387810b11)) (q (w 0x1132126c24f049a 0x25dc35b43c787f6 0x159645f8564879f 0x1b3245fc37b07d5) (w 0x1a3a58dc6390136 0x95c34f4b298972 0x183439286049683 0x1f843354b4b8c12)))) (q (q (q (w 0x12c436147e182fe 0x6640e64b598d8e 0x285c1de8b708333 0x2efc2fa4b5b8f3a) (w 0x197c29086c896db 0x2e163a885a09707 0x2e1e25885c30d86 0x2e2e1b283f50e65)) (q (w 0x1b1a5c8c5210ccd 0x2e7637b86a7077a 0x2e8632f83110cb1 0x1b125d2c65b0cd5) (w 0x1d9a5d3c65f0a4a 0xec411f82cd02aa 0x10725d7c09304b2 0x25b431a441d817e))) (q (q (w 0x25b631b862f0c66 0x2ede58d817112d2 0x16fa29cc5390b61 0x27cc314424d849a) (w 0x2c6c0b889690c66 0xabc4ad49f38222 0x21244f649f393e6 0x212631486331636)) (q (w 0x2a242c8874b1089 0x252c2e884f50c5a 0x17c431b86330c6a 0x25a43148bb71092) (w 0x21264f98b1b02e2 0x10841da8baf0499 0x27ec126c4f50f22 0x1afc33a86170e26))))))) (q (q (q (q (q (q (w 0x1b1c36186c90d96 0x1dac59649698136 0x16c412c818893db 0x25b40c4c3b5079a) (w 0x1c3c4b486370c52 0x25a642489f31636 0x1b2428a82cf0d8d 0x27cc3e98b1b0136)) (q (w 0x2a242c842cf9092 0x18a4319862d108a 0x1d2c0d589ed0be2 0x13d4314894b0ba2) (w 0x27b42f88b1b0c6a 0x18dc31481890356 0x27cc4248969059e 0x280421a87308313))) (q (q (w 0x18bc28f840108ee 0x14fc319863715a6 0x238c21a8488859f 0x18c44eb8a53093e) (w 0xb3c2b884910532 0x6ac319853b0a7e 0x6241018b1b02e2 0x147c04c857c82e3)) (q (w 0xb3e0b8818915a6 0x15c414c880b14a5 0x6241018171059e 0x5fc57b86c682e3) (w 0x2d8404d865f0a36 0xaca0b8cb1b02e2 0xef45a5418983d6 0xa66306860b102e)))) (q (q (q (w 0xabc167c1270fc5 0x12264c784018552 0x25440c98aeb0565 0x1f9408a8aa68923) (w 0x57c4e844898912 0x12240f382b3073e 0x5c422184010922 0x8ec0e282748913)) (q (w 0x7d45ad87628923 0xacc0ef81e30922 0x5c420084890516 0x6345728a1683eb) (w 0xab412b82a30462 0x7d4200c24304a6 0xa245ab41f582e2 0x28040af8719050e))) (q (q (w 0x1a12244c2030afa 0x80c24482a31366 0x80c4ad81f48407 0x80c20041f582e2) (w 0xb3c34f82968407 0x5c410181f50d82 0x2ad40c6823083eb 0x40c47b82ad0546)) (q (w 0x19aa081c17103ea 0x20820fac17f0f96 0x80e37f86f1093e 0x7d639581f50a85) (w 0x8c608d8bfb0b15 0x7d60e284ab03e9 0x5c40ef81d5047e 0x1a422181031792))))) (q (q (q (q (w 0x80e10186f68803 0x75420081f50475 0x40c5e4817103be 0x2ce45a541f58886) (w 0x1e5c50b440195ea 0xe8a244c1e303be 0x1fc1b28203077a 0x12240fc837509e2)) (q (w 0x5c40f381d50022 0x80e395844103ea 0x10a419d817f118d 0x79c08182030912) (w 0x167a101c1f502e2 0x54c23b84b110ae 0x7e43678a1717be 0x78c0f381df03aa))) (q (q (w 0x474047882e83f3 0x5fc3f085950676 0x1be439286ea811f 0xcec5bd851b09e6) (w 0x150c39c8011077a 0x7e411e81e7011e 0x23e0b8810303ea 0x8c43f68b871471)) (q (w 0x19c02f87fd01de 0x2541858a550e72 0x23c29f8707103a 0x440f382b1077a) (w 0x12ac58781c9047a 0x7d40fc823b038a 0x78c0ef82030206 0x23e081864102e2)))) (q (q (q (w 0x7d404781f91679 0x4d445a408f82e2 0x5fc335866714f2 0x4d426341c58222) (w 0x7260e281110d3a 0x7d637b84b10dd1 0x1cac3838a250392 0x110c5e481c50a86)) (q (w 0x10c41da895c838b 0x726333859506b2 0x26320fcc7d90861 0x4440e281c90206) (w 0x80e081808f0566 0x3dc0c781b5092d 0xd6c164874f02a6 0x12c43c640f78276))) (q (q (w 0x2bcc07b81351022 0x1c4031806d03ee 0x1cac38389cd00d2 0x23c15981c50406) (w 0x110c0b881031682 0x252c2ea40f783de 0x28dc2a1817f0cda 0x1c41d9413b9792)) (q (w 0x55411b8463059a 0x11dc258813b073e 0x100440788110f1a 0x3dc09b81310272) (w 0x40c04782b303de 0x19ac53c866681ef 0xacc59e81c48277 0x71607b8103011e)))))) (q (q (q (q (q (w 0x1ac0338a5b0859 0x4e459e81f7946e 0x3dc11e81c5026e 0x3de04782b30222) (w 0x1ac1f941c5840a 0x27e45d0877f0616 0x4403f866d0cc6 0x146c26d420387b6)) (q (w 0x24f41de82030463 0x4443f085430efa 0xacc0e2823d0022 0x150c5838103011e) (w 0xacc08881030fc2 0x25ec2864203811e 0x1ce45c384f30dca 0x3dc1de820316f6))) (q (q (w 0x440e2823d00fe 0x71459e81030c82 0x8f409c81f6838b 0x3dc0e28137040a) (w 0x2cf404782b30222 0x54a047c0f7040a 0x198407bc2930522 0x199a0e2c17f129e)) (q (w 0xdac3ae41f783f2 0x14bc37c86f507f6 0x289414c8603098e 0x2dd43958707165a) (w 0xaa41de81c503ee 0x110c5a08bc90022 0x2fa20e2cbc90c4a 0x45408e82930522)))) (q (q (q (w 0x2d040e28b2d0532 0x5c404782a90206 0x1ce45c341c58022 0x268435b41f78a86) (w 0x27e4216897707ea 0x40c2a281f70df2 0x7de0e28011077a 0x2c1c11888e70b29)) (q (w 0x4408183bd03ee 0x54a0fbc1030c82 0x80e0af877b179e 0x2cb40fb873917f9) (w 0x71604782a9038a 0x4ee09d81c90535 0xf340d8872f0b85 0x2f2415481f9076a))) (q (q (w 0x71409d817f1682 0x6c60b88103011e 0x1e340e4c29302a5 0x182459e81ef042e) (w 0x71459681b10dae 0x40c5a0808f0552 0x4ec0bf885b02e2 0x13340e281031792)) (q (w 0x80c11f413b838a 0x2ff414982910126 0x714596813b022a 0x24e04782a902e2) (w 0x21ec1a3805705c1 0xa4427c40578066 0xd2c02b8bef0526 0x2d0431283bd0862))))) (q (q (q (q (w 0x23c15381031792 0x4ee008809302e2 0x115410f81c917dd 0x10c41a58b7b00ae) (w 0xef4153839f02be 0x22dc11e40578022 0x2dec10283810aba 0x15c09d41b18efa)) (q (w 0x18940b8808f0126 0x23c081813b0362 0x2dcc3928bde80af 0xcc43d813b9612) (w 0x85c4ae8b13076a 0xe7c0af8099167a 0x5c4047809300ae 0x285c149880e8363))) (q (q (w 0x183459e81ef042e 0xaa459681030362 0x23c02b839f02be 0x15e02b84cd02e2) (w 0x4ee4c381ed0275 0x45c09d829311f5 0xaa459682990236 0x5c45a08057011e)) (q (w 0x28d209dc011077a 0x45c2e585eb03da 0x4ec59682990236 0x5c404782a91682) (w 0x2f7209dc01100ae 0x1ce422a821f0392 0x2cb41cf815f16f6 0x5c404782a90276)))) (q (q (q (w 0x1c9450b405780ae 0x21ec5848b7317be 0x257458983b50066 0x57c04c8b3d042e) (w 0x24c02b84cd073e 0x54a02bc171011e 0x1b1424b818f03da 0xee42c4849d093e)) (q (w 0x10843c884f5146e 0x1b045a084430d92 0x1c4c30b86750d7e 0x12c4366865f0a36) (w 0x4436586c30d8e 0x13cc51b8724811f 0x5c40478b7b0e72 0x40c36586c30d8e))) (q (q (w 0x934364408f80ae 0x1c4c30b86750d7e 0x1b2c36186c70962 0x1b34081865f0a36) (w 0x15e02b808f099a 0x15e02b88f702e1 0x2e1c0b980830b8d 0x287458e8bfd0802)) (q (w 0x1f0c3958707144a 0xabc12183d902fe 0x110c12c8a370022 0x2c02047c0570206) (w 0x24e02b82430206 0x1cac383818f14fd 0xc8404780930f86 0x94c121810302e2)))))))) (q (q (q (q (q (q (q (w 0x15c12c8a37055a 0x24e22c8512811f 0x2e1c37285c70846 0x4ee38380350ffa) (w 0x4ec2a1851b15c1 0x63c0e78ab307b2 0x81434289410882 0x9640088a37055a)) (q (w 0x5c408180570486 0x1df41c088d08277 0x4ec01987070a86 0x11040c781cf1566) (w 0x23c10289410d0a 0x90c0818171146e 0x23e02b8259055a 0x2fac38b88c10b91))) (q (q (w 0x4ee3e183cd0e2a 0x5ce3b48b850b85 0x5ce0b98b170a21 0x6c638a84b10e2d) (w 0xcc0e7818f1265 0x1cac38381b102e6 0x40c0b88a310276 0x96415682530486)) (q (w 0xd6a09dc05704ae 0x81404c84ed0726 0x4ec0b9c37f127e 0x23e02b8259011e) (w 0x4ee0e781a9001d 0x23e081808f0c81 0x90451b888d067d 0x964121820502e6)))) (q (q (q (w 0x73455a818f088a 0x23c25382ad02ca 0x6c602b825702e2 0x1bdc335819f0de1) (w 0x61c0c781b10dfe 0x129c0e68435156a 0x40c0b8808f02ca 0x23e02b8257055a)) (q (w 0x90c3c881730835 0x1b2c363805704b2 0x67c3624173811e 0x73421a8187031e) (w 0x2dc40b98165094e 0x23c36686c70cbe 0x15c12982ad04ae 0x1ea202bc1710206))) (q (q (w 0x83c3c0408f825a 0x4b601789208207 0x5ce03b81330159 0xed41de83af0021) (w 0x6c609980ee833f 0x2b20e2c20104f5 0x1ada0e4c0b11032 0x1bfa0f6c6670a4e)) (q (w 0x146c37f41f78a32 0x7dc35d41f98cd6 0x80e185881c83ef 0x8c637885170dfd) (w 0xb4211bcb290dc5 0x1a4211fcb190a36 0x8de11b84b7097a 0x13c2120c8fd0b35))))) (q (q (q (q (w 0x1a62126c06d00de 0x2eb401682598a36 0x23ac2054299871e 0xabe3be81a08537) (w 0xb26185875911dd 0x2262168c31f1131 0xe0c2af42e18612 0x23ac1bf8994863f)) (q (w 0x26542c389c08643 0x35456b433b91d6 0xdd61bf89e686b7 0x1bb21c1c0910259) (w 0x26021cfc8290966 0x4642ff43b98202 0x10ba08ccbfd0b7e 0x4044cb43d98202))) (q (q (w 0x68608081a08803 0xf9a20dc1010859 0x5fc4b143e78496 0xb0420544218202) (w 0x4044f04429857e 0x2c0c01385aa885b 0xa6a013c1010d32 0xa6e4a6843f0652)) (q (w 0xaba231c1ef10dd 0x1a42157c10104c6 0x2612244c829073e 0x255436344918236) (w 0xabe24482ae893b 0x129e343834f0d6d 0x98c3be87070341 0xf82157c2af0536)))) (q (q (q (w 0x10742ef43e18202 0x12ae0808bf4883b 0x131e34484b90d89 0x133603b808d015d) (w 0x1822265c1010995 0xee226dc5f9069e 0x107434443b98a4e 0x241220ec6c50d5e)) (q (w 0x1c0c3b744f996ee 0x1516080869a8a3f 0x1e122afc07701dd 0x4041ef4571840e) (w 0x15f600380b687bf 0xc8224ec49d0d99 0x199c17f8487086a 0xc8632c86650cda))) (q (q (w 0xc842c3c28b1485 0x1972190c40d055e 0x103415783210b0e 0x161e12f89ba8643) (w 0x16d22c4c10100ad 0x2cc42ca843314d2 0x10ce32f86670256 0x10cc2fa839912c1)) (q (w 0x15c33384b30cda 0x19ac32c840d07ea 0x150a02bc101055e 0x130432f809b16ca) (w 0x19643be805716c2 0x272a02bc101055e 0x64c2068a4301ce 0xc743d9409b8642)))))) (q (q (q (q (q (w 0xe444bf40e78652 0x26c02b4399871a 0x1214080851e8137 0xb440982748867) (w 0x1954307815b040e 0x10cc28c86990dd6 0xa2c190829b0e0e 0x15c24287030356)) (q (w 0x1036080809b081a 0x10ce190829b1141 0xe361c683951735 0x15c04d84330819) (w 0x39c461862680af 0xe6423b84350816 0x1c1c35b833b0d66 0xc8435d84290536))) (q (q (w 0x190c157865d0d62 0x39c219409b80ae 0x197404d838d0816 0x15e02b8321055e) (w 0x226a04dc0a101dd 0x223c34b40e78122 0x404198842e8537 0x10c2157c10107c6)) (q (w 0x4043a843218202 0xcee080842a8663 0xe9a1c6c1010749 0x4041d143998202) (w 0xe9608083e48747 0xcda19cc1010671 0x40419e43378202 0xe9e08088e6867b)))) (q (q (q (w 0x281a1f1c101138d 0x4040d543e58202 0x102e0808b9e8357 0x2312206c10112c5) (w 0x4043c7442b8202 0x10c608089a2885f 0x2fc2219c10117cd 0x4043e1451f8202)) (q (w 0x164608087c08a87 0x25222cfc1011405 0x4042dd45f18202 0x65e08081968b77) (w 0x299a0b8c10102e1 0xc7c2f941018202 0xffc200431f96d6 0x185e042838c8c07))) (q (q (w 0x1962301c2ff0c05 0xd2c3bb462589a2 0x18c61fa83d88c5f 0xf161e283cb0ad1) (w 0xf621e5c3fb0df9 0xd2c19046338696 0x1a161be89188c83 0xc821e5c3cb0d71)) (q (w 0xd2c19d469b876a 0x1a7e25a8b748d3b 0x2f22367c80d0bd1 0x1a5437a841704ee) (w 0x105c37a47199446 0x1c641458bc90e5f 0x1a540178635053a 0x19c328810b1446))))) (q (q (q (q (w 0x4942d38069012a 0x1c6608880890b92 0x1cc65ba84b50c69 0x2242e44739839e) (w 0x1c6638c85e90242 0x14c47981eb1351 0x1d2e04f80a100f6 0x1a523a7c25d1351)) (q (w 0x97c3a74751882e 0xfbc49486b88e9f 0x2dc035834b076a 0x26a437e800700b6) (w 0xacc14880e901da 0x88a3aec0170e9e 0x15541c8850100d2 0x26a403d8291141e))) (q (q (w 0x1d3c3ae81eb0096 0xc5a3aec5e9002e 0xa4c14889a903d6 0x17a43ae874b01de) (w 0x3c438580b6862f 0x1b6c02e805f0e97 0xb341a186948ebb 0xbf45ba838d066a)) (q (w 0x1aa435c83fb0aea 0x1ac04683b507de 0x11407480ed016e 0x26a437e80070eba) (w 0x19a4148817f178a 0x1d3c03f89430566 0x26a403d8a46808b 0x116022804303d6)))) (q (q (q (w 0x5c149809b11e5 0x17a40338317008a 0x47408b85c90b4e 0x44438c860b0236) (w 0x5c149855e808b 0x1bd41ae87508137 0x5fc1798bc90596 0x1c33480b500ba)) (q (w 0x1ec4d481eb0b0e 0x26c3a786db00fa 0x3bc0038c0880fb 0x26c3a7807d015a) (w 0x6260c489a880fb 0xc5e3a7807b01d2 0x1c02589eb1351 0x1d3c03e8317015a))) (q (q (w 0x45c2d385e90136 0x444084860b023a 0x12c056407d808a 0x26e07180df0566) (w 0x1d4c34a884b082d 0x282451f834502e2 0x3e40f38047009e 0x244d482910566)) (q (w 0x1b6c05680b1000e 0x62206fc74f0dea 0x26c06f80e100f6 0x1c2c02e409b8e9e) (w 0x63c37740df815e 0x1ce425a84af0356 0x1260f4804916ea 0x12402c80330e61))))))) (q (q (q (q (q (w 0x28243a984170d2a 0x1dc07c80df0012 0xa4c47987a50dea 0x1b6c04d81e9002e) (w 0x26e2b789a88093 0x45c2d380490bd1 0x1f40228111023a 0x2f5c0bf872e8093)) (q (w 0x1a5406880d30cd2 0x17a409185a70062 0x124305810d018a 0x126022811100fa) (w 0x46c09086cf0c15 0x44402280490b92 0x1260728054808b 0x2dd203ec04d01f1))) (q (q (w 0x12cc5ba40e18982 0x5c6018874281cb 0x1b220c4c077015d 0x9544d44045808a) (w 0xc5e097810884ab 0xd7617982ed11dd 0x922b7c3b50c81 0x9607d8b95096a)) (q (w 0xd22320c20115d1 0x1ac56043498e76 0xffc21746cf81ae 0x1cbe27987fa8e33) (w 0x2a2a398c193150d 0x58c5094739877e 0x1cee0b2847282c7 0x242a3a8c069021d)))) (q (q (q (w 0xffc2c8475d83e2 0x108e16684228b23 0x1ed23b1c2fd13a9 0x30c1d2476f8172) (w 0x2fc17e840a8f1b 0x1e3e5e886ea8817 0x1e46244843f0e0d 0x106a3cbc18f12ad)) (q (w 0xd641ec47b387ea 0x634144854e8f83 0xd1c1828ab08f87 0x2dd23e5c737068a) (w 0x12ec5ba47d9895e 0x12e429182388fc3 0x5fc0e3863a8473 0xedc1dd85688973))) (q (q (w 0x10061fe84008a47 0x28fa3f2c4bd16e9 0x1fee1a2834705da 0x8f2405c72b16e9) (w 0x1b5c58a8bdf0436 0x2cd411ec28902be 0x8f40c6827500da 0x2f7c12987e2847b)) (q (w 0x2f7a11ec15f047a 0x86c0e6817b035a 0x8f611e8a12835b 0x8f2129c25717bd) (w 0x86e129821b024e 0x86c0c681ad04e9 0x6b611e82350466 0x54a10dc6410479))))) (w 0x63436b82870fba 0x2338436 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760032774),(7,53198934889711963091353740),(8,1753174),(9,20771479586611490352364472163388219406),(18,508932599234945041),(19,62264992930953464291868719),(34,16241279009),(36,547232367410423296172934414472),(43,1094496220117393614),(60,99516473909392),(62,544756790596415182150296567953),(71,102815008759953),(73,4464612022027104608312),(77,40212879281571180919325734689263722610),(96,123615100291544634567647238),(111,37887480728195765903539943364824760456),(112,67075511402543),(114,67077793243198),(115,8486470663288825045145),(122,990895282853224588),(123,125357010518173),(128,8080583716078418067488),(129,20771479616320841815933116225465679906),(131,87421711753358),(137,702614320642777113),(138,86871888756769),(140,86871620321313),(147,12617998487),(150,788217356233130129),(157,435807790716392139002920181902),(159,123315045737123898500644930),(161,37783396502000237560561704),(162,8043483056850581823504),(174,10847144907794660253702),(177,1040434330542088342),(180,6862873421734660751393),(182,103916399476766),(184,113810192195729),(185,6789108968389319205000),(188,1040455770481934478),(189,101716571013289),(191,516155),(196,7969714102104837243016),(197,297140974714950986839901093940),(203,14361845782),(204,8633913992795529773222),(205,1058448728716075159),(207,945838393240854617),(208,8188182587),(209,170161456540441796331366764112777616883778),(213,11677450286),(214,842274847426207856),(216,56825306493165181198278796),(217,129207784399023),(218,1941645),(222,68726859587646),(223,109412682432649),(224,4169243410226689130510),(226,102816619511962),(227,102816552321087),(228,55616786528941771532173456),(238,53199193063047703353057306),(246,119859250684016),(249,1819521877275213875),(250,15436021871),(251,14630740088),(252,12483256440),(254,1094478076094881946),(257,8671005662968670707854),(269,842273747377668208),(280,15704481912),(281,6973711533609587949680),(283,128658297176175),(284,486447589735653418),(287,8486430117692468551751),(288,8043708236831950323793),(291,123617129618052973334986786),(294,16309305499),(298,73146838206245638688153714),(300,113257952690235),(307,549472143847866410),(308,3813548622129476497587247121670170),(309,549472143847800858),(310,549471593488007194),(326,12550840477),(331,125357010673832),(332,7600896314768699547663),(333,133054732345422),(343,302090920856209824533436432410),(350,14794739153262386675778),(356,71032804604059206840533146),(359,103366643876023),(360,130306893635789),(361,149741523498493934636067505367655941472327),(362,1035927976296177703),(368,129207382008013),(373,103916131229846),(375,1094487969752801310),(379,1094503917571219657),(384,1058460275534569670),(385,1040418382992457758),(390,1058466322915647630),(392,3800466176732373311510),(395,87421510426774),(396,133605428519099),(397,562982392370028573),(399,963870386419859479),(400,53332220182560),(408,508960090112598033),(411,495439944778072134),(412,495439944778072078),(413,53332488683600),(414,495439394686681102),(415,16376553623),(420,1053962173465280654),(425,4169428079254035374094),(429,986391685037818015),(430,1058466323519627465),(438,3800425643785433899033),(439,8523413693780991590574),(442,8966176092744169742548),(444,1040455772025569327),(449,968370137823649937),(451,1393962652643953763209982113036105497252003906),(454,48384350666774),(455,102265185591326),(460,47834259308566),(461,133605160050838),(463,128656685785167),(464,463919145969926223),(465,48384350765078),(466,549489187821797402),(467,508960090112655377),(470,8412683686993852940441),(476,414381199000559647),(482,123314123386405014953541657),(483,309521584070648515997811302488),(485,1089990964242292829),(487,8043343427669947252768),(491,102816283861146),(492,53332488618016),(494,981886983817895994),(495,549489738181656650),(496,549489738181656602),(497,63229301317694),(498,563003285104230429),(499,571996609764109536384212213782),(500,508965588342407242),(502,52780652257309),(512,436899196600541213),(517,914281307998478365),(518,68726859456574),(519,129207985979598),(521,73446855664506345412321311),(522,436899747228549137),(523,549501283456376894),(524,4612122917624390877215),(525,53332488683552),(526,70730204155699235673309243),(527,562999986703556637),(528,68726859456571),(529,896264710197075993),(530,67075511279647),(531,133605361148074),(532,14832845001),(533,7181131823),(534,436899746691678225),(535,73448811145479500027363354),(536,67077390590014),(537,7600743184683043094560),(540,194620672491619),(541,4280162589091381600311),(542,194621209395299),(544,15705358563),(545,16242229475),(546,16242262243),(549,1040418383730794526),(550,309521584070648515997811310680),(561,806175123316138009),(562,1022377595465416742),(564,98967925956720),(565,1040455772025569454),(568,87971601801358),(572,788217906391629969),(574,13282160193960348811304),(575,15638003880),(578,12550660253),(579,563012083009732682),(580,15705161839),(582,6309335972843526832202),(583,14564376781),(584,4169401060405050335257),(590,15704367200),(592,56826044448500371395133588),(595,981897974974726225),(596,168800160858396484364908356664655144878146),(597,927825092632346656),(598,15906472108),(604,100066296062006),(609,68727060914238),(611,128656685785184),(613,7382720571),(614,7969961801733878521992),(615,563013732679901244),(616,517946946456313882),(618,995409330659524750),(619,4501523500931586908202),(620,4243021385370123362333),(621,927828391167139870),(631,562999985160208413),(636,73753441141054428004630732),(637,927828394320977935),(638,120410952958111),(640,16443654356),(641,16443654324),(642,16443408564),(643,4612203964823819771933),(644,562982942729912346),(654,16242262139),(655,7600743184683043086368),(657,123314123386405015691821122),(662,102816283877533),(663,981888633891168346),(668,3529515642590729821277192037072925),(670,4612231017211802509372),(672,100067236323391),(673,73148498133955005420912696),(674,8043708241233151008800),(675,15089887040847405711394),(676,14499591230488700059682),(677,213862125977699),(678,3187043),(679,12617998506),(681,14905428604010761609222),(682,8117414155484147122321),(683,4464621033075656900646),(684,297135834677144667480610062360),(686,16443482301),(687,6936696433977169485964),(688,128658095792295),(689,14942313105852063088706),(690,127008761372879),(691,5755947162527412404255),(692,15052993570294320398402),(693,37783433390990833471946833),(694,436899197539835933),(695,119311038160928),(696,1094503364862263450),(697,508960089509019662),(698,414381198463688735),(700,1099011915513651410),(702,65288783422205408773832849),(703,1058466873409659034),(704,396364600662482975),(705,8670996655768945770638),(706,4243165518152532975642),(707,842269898684211353),(708,183),(711,47757883046036669026656286),(712,37783433386475137605541914),(716,8966176092743230144678),(719,4058765631409378418702),(733,510078449900901334690984296510),(760,563003285641101341),(768,119310770569368),(769,4612167953620597694493),(778,4464621029225822289967),(779,396364600662482969),(785,797205861105492048),(786,62266542416905664578641946),(789,1094498968695120082),(791,941305654608658463),(792,121502545084448),(793,114905475416096),(813,963872582959571002),(834,1040451924875927702),(845,119303521828896),(846,114905475416152),(847,67077793103919),(848,65289705903524282327285908),(849,1089956879851757596),(871,1053962723153895575),(880,16242221173),(896,1094495120471548102),(897,100067236364351),(898,109962371203209),(899,15436726383),(900,1035906536960811024),(901,125359158403281),(902,113813011112078),(903,15436464239),(904,4058747620858488348719),(905,126451421356128),(906,126454038577241),(907,10201464921),(908,73448811145478948190920730),(909,932357836364963985),(910,837722313356206107),(911,119311240405144),(912,1094503917638443206),(913,1026940026482163865),(914,544999334170386520),(915,436897547735531551),(916,8486484160886587252763),(917,15705358447),(918,1035907085978312785),(919,1103448434998181913),(920,8671005645374336917646),(921,1058466873409683663),(922,1040456873416392902),(923,1026937277300465809),(924,4612122915424226746393),(925,1040455772025577647),(926,981870488190722141),(927,87971601817742),(928,1103448436743397464),(929,10738720910),(930,15705260155),(931,133603280773279),(932,8670739917045080899614),(933,37887237359087562859652910133361606792),(934,8634058125027579388063),(935,1089972826193207410),(936,98416962257038),(937,16242131067),(938,396364601467789343),(939,120960977617055),(940,8412701700842472407194),(941,3579078218551902052378),(942,4243142982560129671199),(943,16443408569),(944,119854821285981),(945,7489927596308643373082),(946,842261651675889806),(947,4464621033075656671270),(948,544997684231733304),(949,118209916428351),(950,7490080713748104462364),(951,932341340804661275),(952,968361891486441614),(953,932341340871843994),(954,4169401060403976577041),(955,436899746758787103),(956,810742502201974899),(957,851272699154243614),(958,14631256187),(959,86322065391674),(960,2535581007851665260734022372622370),(961,1040449725382910154),(962,1053945129088696474),(963,927820695659610193),(964,14430150809),(965,1089968428347703312),(966,4501415426636164587551),(967,126458467934310),(968,133605898174575),(969,1040432131183337622),(970,117659958714422),(971,1058442131310518414),(972,932341891634380959),(973,563016481593065532),(974,963869287847886934),(975,14315123807345938333762),(976,98967590600828),(977,113260301770782),(978,12416393279),(979,120407261962393),(980,102815075917977),(981,118208171557006),(982,12215115830),(983,986391133402873998),(984,986391134678106271),(985,121502545149984),(986,932341340804694166),(987,118208238706842),(988,1094504467595583658),(989,5866749241205663326232),(990,116009148301454),(991,1094503917571162290),(992,508960090381090833),(993,12550791341),(994,128653464559646),(995,119854217388122),(996,5313099192975042543632),(997,69823878784447326914224270),(998,120410684514446),(999,8670987648569691291822),(1000,1053905541636317280),(1001,118210050654367),(1002,8671010166568365195471),(1003,355810761995763743),(1004,67077793472574),(1005,15704383591),(1007,8486340030308973068315),(1008,67077390450735),(1010,67077122154558),(1011,15704899695),(1012,113808983597127),(1013,128654538301536),(1014,14631010397),(1015,981886985562701887),(1016,8929061884775507681336),(1017,4464503913093844484121),(1018,128657021952174),(1019,1040450824424702118),(1020,101717040799896),(1021,8412710712440176369806),(1022,133601266884638),(1023,1094498968963571890),(1024,4464630033127280664598),(1025,563013731606028348),(1026,8486484158686758821927),(1027,544999333096251417),(1028,4612235521361185693788),(1029,128658296487998),(1034,102266258841655),(1037,4612231017210325721117),(1038,1035945575932575886),(1039,8523413689382676512911),(1041,563012083009683516),(1042,1094498968963571893),(1043,8966144560948835467414),(1044,13825335403),(1045,1053944579131490446),(1046,121510196510876),(1047,10603716638),(1048,819750799357239312),(1049,6789208051429613404296),(1050,128104380104841),(1051,990912328639144095),(1052,544999332492271641),(1053,517963990832963606),(1054,1040455773166624934),(1055,33249260347934903093248014),(1056,1062978719844098255),(1057,1040432681274695830),(1059,1058466322848465038),(1062,113259362132049),(1063,8412701705241055789210),(1064,125908511481958),(1065,1058448728581857422),(1066,517946396499173414),(1068,4612231017210728341529),(1070,4501523521823851372599),(1071,1044962121573064870),(1072,12215107647),(1073,120410617757855),(1074,120410953302203),(1075,1058472918575866025),(1076,116009215451290),(1077,120409074057373),(1078,113808983597131),(1079,252231819058208793),(1080,4464391319254533922841),(1081,752135226322731030),(1082,120960977617083),(1083,102266796490815),(1084,711654512695975969),(1086,96218677321870),(1087,16443449524),(1088,950326599302791218),(1089,8560329705973257412745),(1090,129207784276011),(1091,56826413414915290053197854),(1092,4501528034769931788338),(1093,126457662529583),(1096,1058466323049865370),(1097,128101225529400),(1098,134698295427128),(1099,129207382008015),(1100,14765744330),(1101,1035946125889749142),(1102,1094495120404332698),(1103,927841585306673206),(1105,1040449725315760270),(1106,544999334170386488),(1107,1026942225639637192),(1108,936862535503962271),(1109,69823878784448976383066262),(1110,1094495670428696791),(1111,8523422703179806228630),(1112,8080642281020750913695),(1113,118211594494102),(1116,134704738697353),(1117,118761685475478),(1118,120410617782426),(1119,1094495670428688586),(1124,4243188036150737166358),(1125,8560329705972183711912),(1126,932356186829086879),(1127,4612194984014454849553),(1129,16376553698),(1130,4612194978517701885969),(1131,1053968764226060393),(1132,810742502202261534),(1133,1040450275608510671),(1134,5829855740962542395422),(1135,4612194978515822813201),(1136,4464391319254533873686),(1138,517946396431925270),(1140,1094495120471548054),(1142,1094498968963555482),(1143,1058466322915647686),(1144,100063813394486),(1145,101166680875153),(1146,128655343706218),(1148,133056142303399),(1151,8523418197380820164758),(1152,986391685037965471),(1153,71032767710572707816292511),(1154,8412710711340798935190),(1155,133605831123122),(1156,109412682498185),(1157,391843957598208031),(1158,819754100107386934),(1159,3579064710501799034897),(1160,4464621029226963206169),(1161,87421711687822),(1162,436896997308620825),(1163,70427603630808318149271692),(1164,1040449725517127830),(1165,544965794837291033),(1166,247725470450499606),(1167,810742502202245148),(1169,128655344099469),(1170,8670987648019868377263),(1171,986376289995956366),(1173,436896997308817433),(1174,563016481593163864),(1175,8375384821547146109007),(1176,252231819058208790),(1178,702645111263797276),(1179,16443408573),(1180,7748434238013682426006),(1181,1053944579802652841),(1182,15704998011),(1184,133605830893746),(1185,842274297200484497),(1186,133605361270971),(1187,436899197002973213),(1193,120960977658043),(1196,436897548205604886),(1199,7600878300365559554063),(1200,563010432668254239),(1202,119309226336310),(1203,87421510402081),(1205,1040450275608486038),(1207,436899747497443360),(1208,2515318406800537372743199611224130),(1209,4243161012903638130719),(1210,896276805966422114),(1211,563003285842886688),(1212,544999332425162777),(1214,4612194984015663161404),(1217,517946396499173398),(1218,508960090381475872),(1220,15369650290),(1221,2515308503280075497729613917339700),(1224,8560329705974331457736),(1225,563010432668196895),(1226,133605831114962),(1228,4612194985665400414285),(1229,8486322025807343861928),(1230,98417029406874),(1231,98417029406873),(1232,133605428519069),(1234,8117553784115428565140),(1235,86868868063262),(1237,7449870383),(1238,102815008735374),(1239,13825335343),(1240,8486430102296889712670),(1242,127008023109787),(1243,117655999504470),(1244,4612194984016132972623),(1245,842274297200484505),(1246,544983389170819097),(1247,100616052662426),(1248,129207784677578),(1249,1094503917571113162),(1250,1058470171944542412),(1252,842274296999182481),(1253,133603213525146),(1255,981871586695684126),(1257,102815008759950),(1260,972895731106177177),(1261,1022384193340588082),(1262,1067478470241165512),(1263,563016481593196636),(1265,12214255646),(1266,1058472916629209118),(1267,8966176092744169717970),(1268,10671497358),(1271,125356406612143),(1272,129205167038618),(1274,963853890657984601),(1275,1089990967060856892),(1277,1007712),(1278,127008761258150),(1279,7896044216647773003834),(1282,4464621029226963197977),(1284,1026942225773822109),(1285,508960090113040416),(1286,64987511112390551941013536),(1288,601709892008019875145216278732),(1290,133605831172283),(1292,20273059687673372149474858573051977754),(1293,32342344752912631104413710),(1295,8117414171977224265882),(1296,67077793439806),(1297,932332544577454225),(1298,129207784661199),(1299,1044962122311327951),(1300,932333094467485841),(1301,85770228736031),(1302,1040455773099507878),(1303,1058466323519676623),(1305,56825896815999337094086801),(1307,14362542169),(1309,127008090284239),(1310,8412701696994047139994),(1311,1026942225639629000),(1312,133603280773274),(1313,133603280773277),(1314,4612231017210124361753),(1316,1094503917638443174),(1317,8634098642579275219111),(1318,1022377595532795942),(1319,117656066662489),(1320,932333094467453073),(1321,133605830852786),(1322,111611974123661),(1323,65289410570967669760229521),(1324,1089954680358510679),(1325,115459191160925),(1326,436899747228549145),(1327,127008760971335),(1328,1094503917571096746),(1329,6715051742027816812576),(1330,8043600124601765904416),(1332,10671595673),(1333,63475320946320323218677814),(1334,7600864798369817772176),(1335,1058448728716075162),(1336,436896997979717657),(1337,4612235508163488981045),(1338,113256207884305),(1339,1094503914618085530),(1341,936862535235526815),(1342,563012083009585200),(1344,1058459725644292241),(1345,102816485294234),(1346,4280162600086766542898),(1347,1035927981598785678),(1350,128655075172406),(1351,119857237205085),(1352,113261912383542),(1353,4612185971318447603792),(1354,1058449279075868826),(1355,1094503917571219669),(1356,71032915207958055708082318),(1357,87421577068602),(1358,8412701705241055862938),(1359,1094478076094881962),(1360,1058470170803527855),(1361,851280396406726710),(1362,7895909108658951888924),(1364,1040428282691272873),(1365,3579064714900315496473),(1366,103916399558776),(1367,101716369547318),(1371,1089975026223218802),(1372,8255332464),(1373,8255373427),(1374,6863008549519725232191),(1375,16241352824),(1376,1053962723422486682),(1377,4501523521824455581746),(1378,118208238706845),(1379,1094501167718318230),(1380,100067235856447),(1381,990912328639144093),(1382,563013180641894431),(1383,4612231017210057252889),(1384,100067235987519),(1386,720663361889706126),(1387,846779545021571226),(1388,53199082463666751791022216),(1389,8412557568060398190735),(1390,102815075917966),(1391,6715425585332479049791),(1393,56825859922511189674983568),(1395,120410080772283),(1397,129207784317098),(1398,15638143144),(1399,15638143161),(1400,8121000024),(1404,71032915316044996990574763),(1405,133605897912431),(1406,544997684231815238),(1407,120406858768467),(1410,7600761199081552486428),(1411,12483256432),(1413,6863008500583537827867),(1414,4612231017210392829981),(1415,124806650757288),(1416,436899747296051263),(1419,133049028092016),(1420,1035941172315086919),(1423,133602945056927),(1424,73148645725924194308030524),(1425,579425459663930110099156361358),(1426,8929206002164486258781),(1427,127008760987814),(1429,74054565611136138632970388),(1431,819742004069523484),(1433,788217906391285776),(1434,103366643867802),(1435,4612194978516896579613),(1437,129205234262191),(1439,103916399673407),(1441,66196547657538609962229900),(1442,5829734140473732726814),(1443,127005338452137),(1444,8154420235271450837128),(1446,14630740080),(1447,819743103312715800),(1448,851249057170874460),(1449,810742502202212376),(1450,1053941280395296874),(1452,15435948128),(1453,963869287847886937),(1454,8486430115490425069607),(1455,128658296397871),(1457,981897975645864011),(1459,3800466176182080233497),(1460,4243188036150669795353),(1462,1089973375009251358),(1463,702645114417979425),(1464,98967590600800),(1465,1035926881885814886),(1466,8188182590),(1467,134156727763095),(1468,4058639521273291726862),(1470,15704481888),(1471,14630740064),(1472,1053962166686457949),(1473,133053390217312),(1476,36573806464468972835561497),(1477,1058466322847604819),(1478,16443654361),(1479,539805937133561809179447034001),(1480,102262836715632),(1481,68727195156542),(1483,128656685785135),(1484,927841589534507071),(1486,14362214489),(1489,6862891410292029530143),(1490,117660227149882),(1491,128655343706208),(1492,4464575989931483717654),(1493,1053944577990287390),(1496,6862837367096501084191),(1497,12483256427),(1498,86871888592929),(1500,128653464657950),(1504,981886983952359454),(1505,837768498281513083),(1508,16241868923),(1510,119856432111632),(1516,981886983549706264),(1518,711654513232846881),(1519,98967590600816),(1520,927825092632322126),(1522,837753100084912186),(1524,810742502202146832),(1526,85769960824925),(1529,85769423954013),(1531,963853891463290969),(1536,702645112270495777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc11981cb0475 0x6b4167821b035a 0x86e25881a0835b 0x9dc119c589167d) (w 0x8ee0348067046b 0x197c11d89fb16e9 0x162c12585a88477 0x94e1e08616847b)) (q (w 0x106a12bc2f306c5 0x21c1cc42cf877a 0xe6614f882e86c7 0x110a1e0c13314ad) (w 0xbe4453458b9552 0x3ba30bc0ad0162 0x37402446418196 0x146028807c8093))) (q (q (w 0x4845da87a70b99 0x1f636685ed0222 0x3761f8882d07e5 0x170a3eec70f16e9) (w 0x1f8e30286c30236 0x1b323e8c7d10d85 0x17fc3648689159a 0x106c57f83a2901b)) (q (w 0x173428a85c8901f 0x204e3a98b749023 0x17fa40bc9f50d8d 0x1e1c3634819939e) (w 0x14745ba4787909a 0x20b60c984969043 0x232435b48458da6 0x24f411b8b749093)))) (q (q (q (w 0x198c28d86ea9097 0x1fb420e865e90af 0x3ec1cc8b74883b 0x21ee04b87b490b7) (w 0x24ac008488d81a2 0x4bc35785bd111a 0x8940bf865d038e 0x218a446c8cd059a)) (q (w 0x1dca447c0350f9a 0x197a238c03508e2 0x44409583dd07b2 0x22a41a5817f08e2) (w 0x2a921eec82f111e 0x25c0088959128e 0x4ac08882cd00fe 0x20bc11281c7025e))) (q (q (w 0xd2c4668035135a 0x20bc447888d1152 0x223e0bf8a9a911b 0x2234447823b0f69) (w 0x20bc29f817f07ba 0x71c15481268477 0x49e01a89ad044a 0x2e4069875b0cb9)) (q (w 0x27fc19043dd82fe 0xf761ee87b5012e 0x17541ee83590ccd 0x4c4095812f0b2a) (w 0x49c238865f0222 0x20bc0bf823b05fa 0x3fc07e89ac824f 0x21345f0832081fb))))) (q (q (q (q (w 0x4bc34481310222 0x20bc09382251732 0x4442a08538824f 0x71c314812b0ba2) (w 0x18e4112817f0c3e 0x49c14e8637053a 0x20bc2c487ad105e 0x8ee06887b4824f)) (q (w 0x21821eec7ed0835 0x49c07d85398b12 0x187e0988a50824f 0xc82314c033068d) (w 0xb3a3adc011077a 0x1cbc275484d87ea 0xdec47f84408e5f 0x97c159488d8ffe))) (q (q (w 0x45c362488f83d6 0x2ee45da85170bca 0x44413b835b019e 0x2ee21adc93d0e8a) (w 0x48408b85c50f4e 0x1d1408885e50d8a 0x228428b807c9143 0x1d1449e835b0516)) (q (w 0xe7e197839e86b7 0x49a447c139111d 0x243c09348a19436 0x1d9e2588766914f) (w 0x49a168c32905a1 0xa840e148b5919e 0x20fe25f883e8543 0x2c8a14fc29f0459)))) (q (q (q (w 0x51c09d48b7806a 0x20fe14e883e8277 0x24f209dc1e10275 0x1932460c74501ae) (w 0x15741f748c391e2 0x147427688c584ee 0x1d52463c745127a 0x231c1b2839d149e)) (q (w 0x162446188c10dfe 0x23265fb8a0a918f 0x17c4467c3bd0de1 0xf5c2f286c511a3) (w 0xd6c46088c70a2e 0x35c462435b927a 0x14743a2837b09da 0xd6e1ad8011127a))) (q (q (w 0x147441b855d09d9 0xd6c5dc893d1202 0x1d1428e83810e8a 0x7ce2b181f286b7) (w 0x20de3278a0b0c89 0x1c3638689dd0689 0x2dd2460c0bf0bbd 0x108435748c78efa)) (q (w 0x197a471c6cd0cbe 0x16f2473c6cd0a36 0xf641df8bf707f6 0x16fa475c39d0642) (w 0x73a089cbdd0226 0x146432a48f195d6 0x2c409c800c91ef 0x63c4cd48fb8166)))))) (q (q (q (q (q (w 0x23fe040829e91fb 0x1a24362849d0471 0x1c5c28842398d5e 0x1b2c50586f6893b) (w 0x2340b949018d2e 0x133639184cc921f 0x1a62490c3210d11 0x23dc402492987f6)) (q (w 0x183a402c78f02b6 0x1a1a47bc5fd0a32 0x12f437449299252 0x8c41f49338d2e) (w 0x126c38681ab030e 0xc1c16284951542 0xf240818802860f 0x12c437541038786))) (q (q (w 0x2c9437e470d8df2 0x173428d85b49007 0x96612c8658907f 0x16aa49fc0cd1121) (w 0x17b24a3c5950a36 0x2dd24a4c5d50a36 0x5b4447494b905e 0x2e4c521860a929b)) (q (w 0x2cec2ff8bdd0f8a 0x253e4a6860f105e 0x25462ff828b17b9 0x1624159828d04c1) (w 0x79c4a8894f0222 0x25465ee85fe929f 0x974443494f929e 0xa2446c49558566)))) (q (q (q (w 0x79c4a68955050e 0x252a4a6c111129e 0x1dc320494b9772 0x253e0f884ee8c83) (w 0x20bc3048a210c09 0x255612e82b2905f 0x255e33384af0cc9 0x190a4adc24b1215)) (q (w 0xb4c22f495d9616 0x92c2c485d285a7 0x2c141fe824088bf 0x16b2120c41b0642) (w 0x10143e443fd88be 0x10c222fc1110b3a 0x162422f81c70a2e 0x10c430185948863))) (q (q (w 0x117e21f824c8863 0xf461b883d1075d 0x1f021b8c3710c55 0xd74165460387ea) (w 0x12fc388462b945e 0x1f262608b928e23 0x11924b1c8ed1329 0xa1c0fe4465897e)) (q (w 0x25a61438a9e83fb 0x2a1241ac1851069 0xb2a4b6c4f503e2 0xc8217bca9705ee) (w 0x314434497b879a 0x1b143e883e890d3 0x6e43ee43e98d8e 0x171c53886a68fa3))))) (q (q (q (q (w 0x16f428c85cc92ff 0x71606b81c49303 0x22420b1c1630885 0x24aa4c3c06b00ce) (w 0x1db44a2498d859a 0x145428c85e90bba 0x1636216858c8edb 0xd8a19fc33f0735)) (q (w 0xe044b1439b859a 0x12bc2f34963849a 0x1d542e7498f8bca 0x25e41de85ad062e) (w 0x17ac2c485d30bbe 0x176c0358365049a 0x1c427584f306fe 0x2be40b0891e8bb7))) (q (q (w 0xd044f781cf03a2 0x17442f187351386 0x12cc25a84b10bb2 0xb0410285e1131e) (w 0x7fc2748505058a 0x2dd42f385db09e2 0x81c2ea852702fe 0x176c27889630bba)) (q (w 0x11b40c18b26840b 0xbec0c2847e88db 0x5dc2c4816a85f7 0xfd444c87ec8ba3) (w 0x28843b689488bb7 0x130c2f2843f0bc6 0x25144a445e1840a 0x109a39ac5190bba)))) (q (q (q (w 0x14642ee87350926 0x178420b82051292 0x179428b8416840b 0x17b42ef85e1040a) (w 0x71c0978b2e840b 0x109e0bf85d50b12 0x16241198747165d 0x179c102817f0baa)) (q (w 0x178c51d85d8840b 0x173c4b084b10966 0x179c21383170bda 0x2341be806f0bba) (w 0x24d4008808d033e 0x177c1da85eb077a 0xff435185108467 0x109c11985eb040a))) (q (q (w 0x1fb418585da884f 0x12bc22685d90bca 0x17ac2ef85e70966 0x8142f485ed0466) (w 0x17a421385ed1726 0xdc41ba4205840a 0xdd604883168467 0x1102213c18704d9)) (q (w 0x1a41d945db930e 0x119e27484ed08ce 0x13a60e388150971 0x2b243f6842d1061) (w 0x13a4088812b0262 0x1624093853907b6 0x1a8e0908a5c8bc3 0x1cd621f899f09e1))))))) (q (q (q (q (q (q (w 0x126c0e5806b0209 0xf7c1f082fd0172 0x28b421f873506ca 0xe740bf85b5025e) (w 0x416093832f087e 0x10fc093832f1249 0xf7c351810487bf 0x178429c851907b6)) (q (w 0x48c20d410587f6 0x20ec03f812d0b2a 0xfec35185b50bc2 0x19a45d2853902fe) (w 0x9e239ac39d02fe 0x219c207829701fa 0x41439a81c70326 0x49c197853907b6))) (q (q (w 0x170a07ec5e10b12 0x198c0e3812f0d46 0x162429c817f01fa 0x4bc28f40fd87f6) (w 0xcbc0e381110262 0x41629c8589024e 0x18ec09788070b69 0x92c3f8451f8b12)) (q (w 0x5fc335863b169e 0x1bc0918a0c8e6b 0x2441c183170b2a 0x13d41a7851f0e6a) (w 0x1624093866b0cce 0x17840bf86690a72 0xe0c21f82328707 0x4408286610cc6)))) (q (q (q (w 0x17a207ec17f01fa 0x174c2d683df16d2 0x71c095812f0bc6 0x8ce2c4853907b6) (w 0x13d428882271075 0x18ec008866b174a 0x5fc334817f0b12 0x42403487be844f)) (q (w 0x4ac11380c510d2 0x4411985d50cc6 0x3f42f0853902fe 0x8ce0958ac4844f) (w 0x89c08283838baa 0x3f629c817f01fa 0xcbc087806f1135 0x41629c8097024e))) (q (q (w 0x49c1fd81230859 0x41401785950706 0x115c2f0853902fe 0xbc4f4410581fa) (w 0xd445d28b10821f 0x178429c810f0b2a 0x49c082817f07f6 0x23c44b48442820b)) (q (w 0x89e0c9885313de 0x249422180ff14ed 0x4140e3840f044e 0x14e41ed80fd08ae) (w 0x17842c48127065e 0x2b6c2c5829681fb 0x3fc4928a951396 0x153a082c40f0326))))) (q (q (q (q (w 0x64c0828853054a 0x49c1978539038e 0xf6c07e865f0b12 0x197a07ec5e102fe) (w 0x3f433281271372 0x50c28f410582fe 0x25f413e819d0566 0x11dc23d84870916)) (q (w 0x14fc28c81050cbe 0x19ac09382ff0a72 0x5fc07e8665093e 0x79c45a8594820b) (w 0x19942f0810503aa 0x5fc333817f01fa 0x1994497872e820b 0x98410a8acf0cd2))) (q (q (w 0x90c09386671276 0x1dac008863b0b6a 0x3f40bf866b0a72 0x4142c487a50bc2) (w 0x3f453e86c4820b 0x49c19781310f0e 0x14e42c48105038e 0x1fb408881d5130a)) (q (w 0x71c09383db0256 0x50e29c8589020a 0x122c0118187039d 0x178429f85190b3e) (w 0x50c19781310f0e 0x14e4093849f05fe 0x50e2c48105038e 0x179436287750b45)))) (q (q (q (w 0x4ac3f680fd0286 0x4140e3813107b6 0x168a0a1c5390b12 0x4c407e81270862) (w 0x14e42c48105038e 0x1fb40888127085a 0x162408281c70256 0x49c2c683db0a72)) (q (w 0x4ac3f681310222 0x14e42c48105038e 0x3f60a186c707b6 0x19142df87f30d95) (w 0xbfe1258462833b 0x1d4a1a8c0e50de9 0x2adc2a7438381ae 0x6cc221819310ce))) (q (q (w 0x5fc11a866887bf 0xf7c0388ac0846b 0x1624328829d0c6a 0x8d437e81430d72) (w 0x5fc3348127065e 0x1ae407e86fc8287 0x1624328839901aa 0x1bd40bf86690286)) (q (w 0x1d4a11acb750287 0x2672207c51d1122 0x29b2216c75301aa 0x10b4098875301aa) (w 0x10c6038840e885b 0x10b63a980d5085a 0x18d437a84b50469 0x8d2216c42d08c7)))))) (q (q (q (q (q (w 0x1d4a23dc4b5081e 0x261421283f510ea 0x11ec34a86c90222 0x1c4036860b0c6a) (w 0x1bd2245c6f5085a 0x92c37d447b88f6 0x1624328849f90de 0x213c12086c88a3f)) (q (w 0xed4006817d1376 0x1b6c05680b105f2 0x1d3c4f888208483 0x11428f85c90482) (w 0x122c23d86950982 0x182c0f786350286 0x1c4034806d085a 0x67c2a1424180c6))) (q (q (w 0x11143f3846d0d92 0x97c4f881670df6 0x16240a182430e9e 0xbe44e4809a85f3) (w 0x127c2e4409b8272 0x1c403182410136 0x1944036806903f6 0x10b430581ef0b12)) (q (w 0x4e61de85f08137 0x1bd425a838316e9 0x12d440942418286 0x50c13b86f5019e) (w 0xbe604d86350516 0xed42d380750af9 0xaa4151802501b6 0x10142f8827d156e)))) (q (q (q (w 0x1bd437e8277030e 0x904022827b0d92 0x26c31a82f90bd2 0xd2c3ea86e680eb) (w 0xf640ad86950d52 0x8c0e189850272 0x1ae40038ad90f0a 0x12d401280bd0b4e)) (q (w 0xaa41538187080a 0x1bd42f48289156e 0xf5c13b827b0d92 0x1d405c86fd008a) (w 0x162432886350286 0xc5a012c6fb0136 0x1d4c06a80758112 0x96012860b08c6))) (q (q (w 0xe241ab835503e5 0xf34403841b0642 0x1bec125886f0d92 0x50c36c867f16ea) (w 0x12d42e485890ca2 0x17a42f886fc817b 0x1bec36483cd0a5a 0x2f430585c90136)) (q (w 0x11437a8635004a 0x1bd45e4869e804b 0x9631a8143004a 0x26e18587b31131) (w 0xfaa05ec8970d71 0x36e19c82fd0c62 0xed41de8a3b0d51 0x94034819a83e7))))) (q (q (q (q (w 0x50c3ec86f48337 0x66c120c6ef0a3a 0x1bbc25786f48337 0xa140ee802485f3) (w 0x2f242f4860b0176 0x1b220eec6690dfa 0xaac1528269080a 0x9436d81dd13de)) (q (w 0x182c05d86fd0222 0x200a0eec6690bd2 0x1b22134c3f5112e 0x12bc37782690f82) (w 0xcc2d386f50222 0x9a6012814316ea 0xa9634a84b30de9 0x7740a18b7504d2))) (q (q (w 0x10143e041dd9792 0x444012878b0d92 0x1ae2134c6fd0bd2 0x1b6c05c80bf0b06) (w 0x10141358b210557 0x9a40e781870d92 0x2f2401280350dea 0x1bf433485e9050a)) (q (w 0x50c1a841dd83ba 0x2f2134c51b0d2a 0xf6405ec3f507f6 0x1bd41ac8a7d0dde) (w 0x1b2401281d50f16 0x1d3c484433984d2 0x73c1a381a90302 0xcc02c805b0566)))) (q (q (q (w 0xd2c1ac85a7026e 0xa142f483d9004a 0xce4364850904fa 0x15fc37741a984d2) (w 0x17a435c80cd0986 0x6a41fa840507f6 0x1bd413486c90286 0x96c12a41438dfa)) (q (w 0x21c2e486511086 0x6a6012807f0106 0x169a000c0010789 0xd3c1ac86950c52) (w 0x9212ac34b004a 0x14745e4825b87be 0xd3c37a4235846a 0x233447c849a84d3))) (q (q (w 0xc2c20086b88673 0xd40e9833905fa 0xbe411a82a5004a 0x1e44f741d3846a) (w 0x17a401286db03ce 0x1140a1818703a6 0x12cc11d869483a7 0x940cd82350dea)) (q (w 0xaac09585e88673 0x2e401280350ee6 0x90419c866903a6 0x1a5413483208557) (w 0x25c3548a590556 0xa92134c0450112 0x8d401282690f6a 0xce433481d30172)))))))) (q (q (q (q (q (q (q (w 0x9a6095877283a7 0x50c05c81dd0ee5 0x1e640c3804504c6 0x66c11d41dd804a) (w 0x2e4134419b804a 0x66c334814303ba 0x1140128799030e 0x66e11a82a503a6)) (q (w 0x940e781870285 0x235437e41d3808a 0x30c0e980330b4e 0x66c3058045004a) (w 0x180c2d341d38dea 0x160c185803307e2 0x77602280250db6 0x1ae40e9825b0cd1))) (q (q (w 0xa9412086f503ba 0x1ccc1e541d3846a 0x77602287c107ea 0x214c0c381430cd1) (w 0x7742d38033039e 0x114012806f0dea 0x8d417c81d30172 0xc820a1c235054a)) (q (w 0x6a41c641d3808a 0xb6c2d386a903c2 0x74c12a8359059a 0x50c0cd860b004a) (w 0x12c437384b30d2a 0xe1a012c2350dea 0x19fc262835506ae 0x7cc37e85370db2)))) (q (q (q (w 0x1b9c2598695004a 0x9611a86f50962 0x182c02280bd0eed 0x12cc34a86fd0336) (w 0xbe401282350dea 0x1fa41904025846a 0x943644045871a 0x3f44c08b74804b)) (q (w 0x2dd205ec5bd0b9a 0x3145114143907e 0xfdc1fc879e8337 0x74e3ff80248353) (w 0x77611080cd0aa9 0x7740f0c9a10a05 0x77414881e083bb 0x79c57d814283bb))) (q (q (w 0x864159882510d6 0x1574282875f0a02 0x16245a781dd080e 0xdec27c41dd8222) (w 0x3942dc41e18b82 0x1714066837d1122 0x9440884f51012 0x171c2e68b4f03c2)) (q (w 0x10241fa85890b96 0x17345a78b9283c3 0x7ce01285890222 0x16e4019830b1145) (w 0x12cc2d885c50b86 0x86625a84af0962 0x7cc1bd8acb0285 0x7742c48b4f03c2))))) (q (q (q (q (w 0x50e08885c70432 0x4440a184fd0231 0x50c27e8bdc8287 0x16e20a1c5bf0222) (w 0xbc01885b101c2 0x1f4c04b8bd9021a 0x4442c48b4f17ba 0x16f2070c1430b7e)) (q (w 0x92086c1430996 0x47436541dd8826 0x6720f0c60d0b52 0x90c485419d85aa) (w 0x171c042864e83e7 0xe9c0a2841a8433 0x1b1c10c8848828b 0x8d65b486bc8443))) (q (q (w 0x1bda11dc4f10049 0xcbc0938b750962 0x17ac08b86ca8483 0x35c0fb824084ab) (w 0x1d4c3df835a8483 0xdac20f86fe84b7 0x1bda134c7bf004a 0x9a4152c6f1095e)) (q (w 0x26d4355825b16ea 0x17ac35d82410dd2 0x34406580d70c1a 0xcbc093806f00da) (w 0x96e55682788483 0x2b6c0e642698482 0x9e643e86df0482 0x1aec37884b707c5)))) (q (q (q (w 0x2cc39188bd060e 0x21c04086ab0b96 0x1c419781270dbe 0x7bc034822f00c6) (w 0x5ec197812704f6 0x55401280350c1a 0x58422186e902ee 0x194c43e82411396)) (q (w 0x57e134827902be 0x2afc0af893316e9 0x2fb4219417b9396 0x4c4145812f0d96) (w 0x5ec0e383990222 0x57c10086530a9e 0x3f4206417b84f6 0x9a625986f68483))) (q (q (w 0x5ec433819304b5 0x7dc5ba417b8326 0x1a5c37b84b301ae 0x14e40bd819302be) (w 0x194a0afc17b01a2 0x1a8a0bdc3990b12 0x2b041be86ab17da 0x17ac2e588a10d76)) (q (w 0x71c095812f0d96 0xcbc37880230b12 0x3442d4817b024e 0x5ee0af817b005e) (w 0x96e56080710f61 0x9e61ad82070a39 0x272c01242ab96ea 0xc1e563802485f3)))))) (q (q (q (q (q (w 0x13ac48389371481 0xa9219cc207049a 0x5ec13c8b7502be 0x29bc0d5415f82be) (w 0x171428b85cc82f7 0x1a6428b869086a3 0x1fbc082866c8707 0x4f448e410582fe)) (q (w 0x235c37641418282 0x279c27f8578870f 0xf2e3dc80248713 0x14421efc29d16e9) (w 0x237430643eb8536 0xdee1bd80248803 0x920ffc1ff0049 0x13ac012440989fe))) (q (q (w 0x107e27680248827 0x1402216c43f0049 0x81c012443389ba 0x10fe26e8444840f) (w 0x921c0c3810049 0x1374104437f86fe 0x111644e80248413 0x92221c4dd0885)) (q (w 0x2654012446391da 0x122e4f3802488f7 0x9224fc7210049 0x234c01244c58e02) (w 0x13b64a2802489d7 0x92278c9a10049 0x284401244f9942a 0x1406520802489ff)))) (q (q (q (w 0x92281c9410049 0x1374370450994a6 0x14b626e8b168a3f 0x922bcc8e90049) (w 0x10bc012457d904e 0x15fe5308024885f 0x9218cc3190049 0x1ff401242ef85de)) (q (w 0x163657d80248b17 0x27da2a1c4dd0a85 0x13745e4459f89ba 0x170626e8b828b4f) (w 0x922e4c4dd16d9 0x15c012424d849a 0x1786521802480af 0x922f4c8bf0049))) (q (q (w 0x137414d45718ae2 0x180e3df80248537 0x2032305ca490049 0x13745c6462989ba) (w 0x18d638c80248c63 0x1d4a328c88d0049 0x137428e466989ba 0x19fe26e88108a3b)) (q (w 0x204a34ac8ad0049 0x7f401246a389ba 0x1aa64b4802483fb 0x9222fc45f0049) (w 0xbdc012446788ce 0x1aae5bb802485ef 0x920b1c4dd02c5 0x29dc012433f867e))))) (q (q (q (q (w 0xdc61b880248d73 0x103a1e8c3d10049 0x258c012440f89ba 0x1b6658f80248d93) (w 0x92218c4dd0861 0x137441045998b32 0xce619c80248db7 0x92370c7910049)) (q (w 0x13741f540258712 0xfae1e786f88713 0x137636384b311c5 0x1b9e35780fd0d99) (w 0x110c35c46ef8a8a 0x2a0c3e18b0f10ce 0x6cc37ac19301a2 0x1bf63838b748df7))) (q (q (w 0x1c0632180fd0ca9 0xfa238cc2a90a01 0xfa625586c516c6 0x12ae37d88b104b5) (w 0x21ec25587ed07d1 0x4bc09581110df6 0x44437743e98e32 0x15942558131025e)) (q (w 0x1c6437d843f07d2 0xfa42b2848916ea 0x1bec38c843f0a3a 0x22ba1f4c0d10fa6) (w 0x134422f44ab81a6 0x1c660888ac48ddf 0x1c8635783bd0d75 0x14fe29f84bb0355)))) (q (q (q (w 0x18e40d580fd0c4d 0x1cbe3e386b48c4f 0x1cd62f281170c0d 0x19523a3c7e716e9) (w 0x4842f8474f9726 0x1dae20d86448ea7 0x18023a7c9650e9d 0x10145864601857e)) (q (w 0x1d3e25c874e8edb 0x7423bac11b13c5 0x7960b081e5005e 0x1e2e322811d13c5) (w 0x1eb432281170be5 0xe5c30b47918ba6 0x4c31f4799858a 0x18741a3863b12be))) (q (q (w 0x79c176864f03fa 0x1d3c00882cb121a 0x2dc1da87230722 0x195402480eb15aa) (w 0x64322805b03aa 0x1924088879100aa 0x2a8c03385548027 0x1e4408880ad03d6)) (q (w 0x15603d890c8093 0x44402d80130092 0x1dc3c840138f22 0xacc0718a9c8093) (w 0xb2c206838b0c86 0x12405b896505e6 0x195408884b90c92 0x1360268791064e))))))) (q (q (q (q (q (q (w 0x144075c2911219 0x44432480b70e16 0x13402980550f22 0x4e3c881110026) (w 0x1243a580670159 0x1e440888649009a 0x17407581b08093 0x772026c7910222)) (q (w 0x17cc32a81110e9e 0x3b431d83ef0c86 0x10c159894304fa 0x1ac0338645009a) (w 0x2dc02487910112 0x1dc0098111015a 0x37c07c40138f22 0x97412f890d1546))) (q (q (w 0x2943c881110c92 0x1b420f40438152 0x2abc00b80428093 0x2aba021c0130f22) (w 0x1360098791002e 0x2a8c028c06701dd 0x2843c8811104be 0x4440c48013009a)) (q (w 0x157a009c7910086 0x1e4455187910222 0x29ac3ca85108087 0xacc12180ab075e) (w 0x19c037806d1546 0x195408886530086 0x10402380070f22 0x2a8c3c840418026)))) (q (q (q (w 0x142021c013000e 0x28c04f82b30096 0x4c3c880430222 0xd2c3ca833a809b) (w 0x2abc0f48059075e 0x1043a7806f0162 0x3bc02683f50c8a 0x14608880430f22)) (q (w 0xc8c16583950091 0x192455781e900b2 0x1e641ea40538222 0x1924037805311f6) (w 0x14e088879101de 0xb2c39b831d0689 0x144029805707a2 0x28240218041000e))) (q (q (w 0x4c00486490f22 0x2abc30b4041809a 0x19240208019002e 0x10602687910222) (w 0x1ec053890d0565 0xaca026c7910222 0x3e400b804b155e 0x4c021804d0082)) (q (w 0x164a009c7910222 0x1912009c0130f16 0x4e00985b30eea 0x10603f896b063d) (w 0x702021c42d0365 0x2dd2026c1d902ae 0x131c5ba40518a52 0x196c2b685f480a7))))) (q (q (q (q (w 0x1562ea865d0cbe 0x14d202cc8c10d5d 0xef4008409f894a 0x97412f81528143) (w 0xbb43fb40a38c2e 0x2a60b4865e814f 0x177a075c1a10b29 0x2dbc2ce85bf023e)) (q (w 0x1754091859482af 0x6ac4d78b7482d3 0x177408b86ae8313 0x766290869e8383) (w 0x74c12680690af9 0x1872179c649049b 0x2de4011895f1056 0xc14184863f0ca2))) (q (q (w 0xbb44b283930596 0xecc2bc841f059a 0x34c033806d0be6 0x17a41f782fd0632) (w 0x1daa176c37b0c92 0xbb41fa83b50026 0xdec46d85da860b 0xd1e182857905e6)) (q (w 0xe2e18280670af1 0xd3401580290001 0x191c19b833d0836 0xfd4009863d0c22) (w 0x192c25e82cd05da 0xd1c262842d0c7e 0x17cc04685b305fa 0xe2c22282f3012e)))) (q (q (q (w 0x632283050af2 0xa1446183f50a65 0xb6432a8a090ba6 0xc1426282f30882) (w 0x1aaa014c2ed0c92 0xdec31d802909e6 0x1b3c00083050af2 0xd1c18285790002)) (q (w 0xa610b82088003 0x1a22015c4b30ccd 0x11444c842ed89ba 0xa7438042c38586) (w 0xc161c4869685e7 0xcde32c80e50ccd 0x4c1a3c8370c7d 0x20ec5c986bc869b))) (q (q (w 0x1f242e64389810a 0xa6c4bc438b8b72 0xe261c484c10d2e 0xd321c8ca630c89) (w 0x282c2e3434d8f2a 0xf564bb86f88727 0x1c12206c44f0585 0x3c56c8021057e)) (q (w 0x1b2a007c1d10276 0xd451642bf8ec2 0x3443b2417982f2 0x2b72252c03508e2) (w 0x44447542b18562 0x344367810b0472 0x61c00889ad0f0e 0x3a25cc853039e)))))) (q (q (q (q (q (w 0x58425c81311226 0xac425281d113a6 0x58421f81788563 0x2c3c161417990ce) (w 0xa1c252817902a6 0xb0e37a843e82f3 0xb0c51681cb0a9d 0x12e650581268587)) (q (w 0x129415881790585 0xb0e09787a68563 0xbc0f280c5001d 0x113c275400f83ce) (w 0x30c26841e588aa 0x114c227884088ab 0xe861d08b72894b 0x2dca25ec42b0355))) (q (q (w 0x5440d588cb097e 0x11440a7814b089e 0x12bc42244518b12 0x2dd4229844f08a2) (w 0x10341d044518dae 0x12943ce8b5b0d1a 0x1ac4369836506fa 0x1de428c85171312)) (q (w 0x53c0a587a108a2 0xc3c06e43a182a2 0x1ac4095882d01aa 0x3f40e3832f0c5a) (w 0x113c0938adf053a 0x16243248453058e 0x5440a7814b0f42 0x130c3d040dd8742)))) (q (q (q (w 0x5440a78abd0dae 0x3f62c480dd0296 0x277c28782490205 0x186442884770e4a) (w 0x1b7c36b86490cee 0xfec2c481e50a3e 0x3f436989c50d62 0x52c3d0844f058e)) (q (w 0x1e72081c151029e 0x271435881031112 0x53c5e182c7089e 0x19240f8814b02a2) (w 0x147c07e86d30cc2 0x3f62c480dd03ca 0x2f0c07e80e50d19 0x54436b80dd157a))) (q (q (w 0x1b042c4814f0296 0x3f652786fe81bb 0x2dd2081cb7d16e9 0x12c4359414b974e) (w 0x4d4078414f8d6e 0x17d408d85b482a3 0x17f408d85bc83cb 0xc3e3f085a2858f)) (q (w 0xe863318a210ccd 0x2dd2206cbb10cbd 0x2994322444f8b4e 0xbcc1c583890026) (w 0x1ad45c0896e8713 0xb2e06e82ca8717 0xeb2228c0dd0e45 0x37424543ad81ba))))) (q (q (q (q (w 0x54e06e815288a7 0x2822245c0dd0e15 0x3743ac44a581ba 0x13ae06e88aa89bb) (w 0x28fa27fc0dd09fd 0x37414b451f81ba 0x14a606e8904852f 0x28f22aac0dd0af9)) (q (w 0x374164455f81ba 0x37e06e80de8593 0x1fea2bec0dd0e95 0x37430b459381ba) (w 0x176e06e87368bab 0x160a308c0dd0f95 0x37417b458381ba 0x3de06e80f685ef))) (q (q (w 0x18aa113c0dd044d 0x374012461781ba 0x12ae06e84aa804b 0x28a266c0dd0999) (w 0x37412640a381ba 0x93610a850281bb 0x12bc32f817f0295 0x3440a5c6c50d8e)) (q (w 0x52c0e382aa8c33 0x18643b984c70b12 0x49c26186cc8557 0x131e36286c7065e) (w 0x61c11c87bd1581 0x188c3664619839e 0x61c06a82388c3b 0x1b1430e81cf0c32)))) (q (q (q (w 0xaac09887870d8e 0x1b0a11cc14b098e 0xe040c682b106a6 0x14c3738ac104b6) (w 0x1b1c0a583e90022 0x131c34481310b3a 0xaac07f802316fa 0x136432f40538472)) (q (w 0x14c1cc810281ff 0x1b1c25785890c8a 0x79c00f41038d8a 0x3bc15980f30656) (w 0x99c05c827d00ee 0x4d40c3818f04da 0x1dec03d8ae2803f 0x78c0f381df11b2))) (q (q (w 0x2aa43bd4239826a 0x19c0e4425b8566 0x8e611c88d900f6 0x96c0f181e703be) (w 0x454167425b826a 0xcc008889907ea 0x261c34285ff0c1a 0x23ba133c0350616)) (q (w 0x129405782d705ea 0x2264133813500ee 0x261c24c82d10c2e 0x10447042678616) (w 0x17d40f882670b5e 0xb4430b832f024e 0x17cc185857f0932 0x10601a860d0b12))))))))) (q (q (q (q (q (q (q (q (w 0x104433829715cd 0x2a6442340418616 0x65a020c30b0082 0x1a0a0cbc671010e) (w 0x157420f42678a2e 0xb460cb85f68557 0x217217ac4a51349 0xd4e15c82bb0a42)) (q (w 0x131e15c82b70f19 0x131a0dec4b70379 0x1dbc2fb44b78a4e 0x109a1d2c4b7074a) (w 0xe9225bc49b0172 0x22521d2c2b9056e 0x1c4431044c788ea 0x175a26cc2bb056a))) (q (q (w 0x19c434185b70e72 0xfa4097812b0cea 0x2bf434043998732 0xaec15b84868a2f) (w 0x19f215bc6830cfa 0xf7a243c29d0d3e 0x145434143df896a 0x121e31084870abb)) (q (w 0x1a0c28c84f90ce5 0x121c26c8679085a 0x188215bc2b70cf6 0xadc1efc67d07be) (w 0x121e28d8682856f 0xade15b865707be 0xdba1efc42d0f9d 0xad428b44d9885a)))) (q (q (q (w 0xad633c867d0576 0xadc1128399038d 0x10c24386568733 0x99c33d4487856e) (w 0x99e15a855d090e 0xe660bf83990cad 0x121e03580690c05 0xe9433944f98f6a)) (q (w 0x65a1d2c89100d2 0xe9411d419786fe 0x99c27c85f7032e 0x19bc15b842d08be) (w 0x12bc33d82b50966 0x99c5ba83530cfa 0x26d416841978732 0x29bc259866f01a2))) (q (q (w 0xad402184e703de 0x12bc33d82b90576 0x19f41cc826716ea 0x65e15b81970cae) (w 0x65e0cb85890c79 0x1e0a133c3f50c5d 0x254a15aca3b0916 0x9ec03480710a52)) (q (w 0x147433483090b4e 0xade33485a701ae 0x219215cc4df1071 0xade33485a7056e) (w 0x35430782b910e1 0x169c28a86690a76 0x169c43286688573 0x56c23986ea8577))))) (q (q (q (q (w 0xcf416682a102aa 0x61c2c486550a6e 0x6ac016849305fa 0x14ec2d382b70326) (w 0x19a415d830b0d32 0x226a150c5150a3a 0xaec185837d0956 0xa8430786690a3a)) (q (w 0xa8430780970a2a 0xc2c22242a18a2a 0xaee0a388fc856f 0xb4637887d90ded) (w 0x65c1fc83f71315 0xb6c2c08010867b 0x10b42844353859a 0x17b409086cc8733))) (q (q (w 0x44406387b6874b 0x46c36640c78efa 0xe9406383f78c1e 0xe9613c893c818f) (w 0x10b430584c70825 0x8b40f7815506b6 0xdc422944738456 0x189a1b8c42d06fe)) (q (w 0xa742d942f385e6 0x194a229c5410b62 0x237c31c44c7853a 0x2b2410287ad053a) (w 0x13a4098812b1062 0xa762c4870315a2 0xa7614e83e90a71 0x137e2c482c310ed)))) (q (q (q (w 0x197c3358be51489 0x18ec33684df0b6a 0xa762c4817f053a 0x137e14e85890209) (w 0x137c29c83e905e5 0x19aa14ec589053a 0x442da866d159e 0x16240bf863b053a)) (q (w 0x14e42c481050586 0x12e459b8aa485e7 0x205c45344b9824e 0x12e446444df8b4a) (w 0x444093805309be 0x71c095812f0262 0xa7429c858905e6 0x27c40bc84428973))) (q (q (w 0x35425c81b3152a 0x5e6179829d0a72 0x20c456483bf0661 0x440bc8ad108a6) (w 0x162417981c70262 0x1b9a0bcc29d0a72 0x4bc3c3817911d6 0xbcc0e381110262)) (q (w 0xcbc14e85390022 0x2fda0bcc589024e 0x4441908aa507ca 0xcbc3c3812b025e) (w 0xfa40e38131024e 0x218437d80530b12 0x131c31b40538b12 0x4c43c38ac912f6)))))) (q (q (q (q (q (w 0x444029870308a6 0x1624093832f038e 0x71e21686c880a7 0xe04560429d82f2) (w 0x34c0bc8127065e 0x16240298877053a 0x92c488865e824f 0x18ec33382c30b6a)) (q (w 0x21dc33581270cc6 0x5fc0298589020a 0x1c9a082cb7500a7 0xccc5ba4127877a) (w 0x1a8a0bcc0531256 0x10dc246417f80a6 0x40214ec5010a9e 0xb0e363839d102e))) (q (q (w 0x106a115c0530455 0x6442a742f38e7a 0xc24432428f851e 0x10de3c981aa8663) (w 0x1824229c5070df1 0x334246c6670bce 0x12e632780d301ae 0x2dd2263c4bf0209)) (q (w 0x126a26fc0531722 0x1c1c1858427884e 0x7c45c880b90e56 0x162432780d70cce) (w 0x35c5c88b750886 0xc8c186449b80a6 0xc1c22086170e66 0x1b403381d30af2)))) (q (q (q (w 0x2c1c5ba41d380de 0xc8e029830d81ae 0x179c30481170d8d 0xed42bc8b9c89d3) (w 0x1ccc1fa86c70836 0x13a4191872b0e0e 0x34c03780670936 0x120c1354323819a)) (q (w 0x13cc37c82850a62 0x2e422f86ed083e 0x35c333806f00da 0x14dc19180cd0bce) (w 0x19c3c984b884d7 0x1a9a241c32300da 0x1624342864f1432 0x2e424181ab135e))) (q (q (w 0x199c069860900ce 0x14c29b832301ae 0x9ae029830d04d6 0x1e12186c35b0209) (w 0x20e437b41ad835a 0x127437b4323876a 0x120e2e386f70496 0x126e304811b0d8d)) (q (w 0x1a420f84f30905 0xe041358555011a 0x1a43af841e8907 0x1dc09b83c1016e) (w 0x5c06f449d8012 0x97c052846917be 0x107a052c13704ba 0x16345ba446990fe))))) (q (q (q (q (w 0xa44159847b03ce 0x2942ea806908d2 0x4dc03b8009093a 0x126c40740a580a6) (w 0x105209bc609010e 0x171c05285a5023a 0x101c2528b07026e 0x9ac1f783f5117a)) (q (w 0x1b1c35386090702 0xb3a052c483173a 0xfd436380a509d2 0x1bdc1c0826b07de) (w 0xfba052c4830d4e 0x1a9c1c0826b109a 0x193c24186c70dee 0x1f9430186e4880f))) (q (q (w 0x105602986931582 0x105444884710e8d 0x2c1c029838104d6 0x294135810900d2) (w 0x193c11284070222 0x231420f40a58b12 0x9ac1c080a5040e 0x89602986fc814b)) (q (w 0x1b1c3c38bf307b1 0x101e0e481350222 0x159a099c1330acd 0x4cc056800905ea) (w 0x1824034806303de 0x18c203812d0df2 0x524014866700d2 0x6240528209042a)))) (q (q (q (w 0x14c0528b910b12 0x171c47086f68053 0x7bc327821900a6 0xa62c480290d4e) (w 0x1c403484eb0e0d 0x9ac0148b750267 0xa602980a51722 0x1a445e852907dd)) (q (w 0x202a203c07104d6 0x105602988911722 0x120e1358071014a 0x12f4421816508d9) (w 0x14c44886ed0cce 0x1bb4215866688db 0x171c09a85d48937 0x1a9c3638b9d026e))) (q (q (w 0x4dc2b38608826f 0x193c1f788bd0cce 0x6ac3da86f908da 0x11b410482150936) (w 0x1a403181ef0906 0x9ac0148891087e 0x14c20380a500e2 0x4de02987468053)) (q (w 0x742104c26b1122 0x101e0f18161103e 0x101c372872b0539 0x1b9214ec6ed05fa) (w 0xa741378aa9037a 0x8243e18bdf03c6 0x7ec21883f30df2 0x224421f86ed0052))))))) (q (q (q (q (q (q (w 0x14c052807104d6 0x2b040c98188837b 0x826029826b00e2 0x110a0c4c0530311) (w 0x8240c4849710ce 0x2944f88bdf095a 0x1c456088bd03f6 0x2ae401481bd04d6)) (q (w 0x13040bd4189814a 0x1d520bdc053073e 0x8263538365173a 0x9be03587b50fe9) (w 0x2945c889db0f9d 0x8040d6429d86ca 0x29413584148403 0x5941a0882a873f))) (q (q (w 0x8041cf87470e76 0x224421f83f3081e 0x80602980a504d6 0x6aa1a0c42b0dd9) (w 0x22421cfc0530936 0x7c4135839f053a 0x1b9214ec0a50cce 0x10d422d815508de)) (q (w 0x2cc273822f106a 0xd8c1d182cd076a 0xd940528053010e 0x18241be86a700ca) (w 0x2ce035826b0f6a 0x1a9c2e389bd0ded 0xe7c0f980b2873f 0x9ac3da860906ca)))) (q (q (q (w 0x2ce1be86a700d6 0xcc2c186110e55 0x7cc29b80b283e7 0x20aa059c26b06ee) (w 0x2cc5ba41f390e6 0x18241be82088167 0x826135806b0f6a 0x82432787931015)) (q (w 0x9ac038858306b6 0x1bda104c05300d6 0x9e4405439f8a5a 0x9e6029826b14de) (w 0x199c5c881f10165 0x14c2c4864f014a 0x72c52f83628167 0x29bc13c827b087e))) (q (q (w 0x8242c4864f0166 0x29413587b50c12 0x1a9c038806b06ca 0xd6c3a340b386fa) (w 0x9ac01b85830397 0x82602980b300e2 0x9bc18583170585 0x1a9c035826b0412)) (q (w 0xe6c477426f86fa 0x1c41b281cb04f3 0xc43d741cb80a6 0x2f7c0b189c08587) (w 0xc2c0e28897034e 0x9ac0d68b3505d6 0x58e038806b014a 0x176c16181cb0c11))))) (q (q (q (q (w 0xdf4353837700d6 0x58e0b1864f0166 0x58c104896704dd 0xa720b1c06b04d6) (w 0x162432781630166 0x2cc44883408167 0x14c33381ab04d6 0xd403f81f282c7)) (q (w 0x9ac05988910f6a 0x29433381f102c6 0x260c05241a780a6 0x1dc2e380810cce) (w 0x9ac059802900e6 0x1bda0d6c1a70c12 0x171c0d681c58496 0x2cc135807300ee))) (q (q (w 0x7142e340738052 0x6bc0f38a54835b 0xfd45a880ef0566 0x4d41f983ef0dee) (w 0x58c0528243035a 0x17c13580b30df2 0x1cc03f898300e6 0x41202fc667014a)) (q (w 0x114c33340738e56 0x69c304805f0bce 0x2cc100405f814a 0x1bda02fc05f0c9e) (w 0x21d41fa80a50f36 0x9dc37c827d0166 0x17e02f826b037a 0x292059c08d0a51)))) (q (q (q (w 0x9ac0bd8b751572 0x624029805f0d26 0x5ee05284df02c7 0x69e38389af086d) (w 0x162432781790641 0x1a4c2e388170236 0x5e636386a70c12 0xfbc17083770595)) (q (w 0xccc1c641ad894a 0x2f7a0d7c0870642 0x2da0dec25f04ba 0x6b409a8009014e) (w 0x63c0de84e900ee 0x4742d281e7039a 0x9ac0aa8b9d035e 0x1b1c35386090d26))) (q (q (w 0x2940b18b9102f2 0x26bc0d584890e0e 0x8bc029805f02f6 0x182433381f1010e) (w 0x14c05281630d4e 0x69e02981a6814f 0x29c327808b16ea 0x58c5c8805f02f2)) (q (w 0x22e0298189014a 0xb641d5839f0645 0x171c327848d094a 0x22f427580b30132) (w 0xdf40bd870707de 0x17c052826b0116 0x12ac353408b82c6 0x1c1c045807f0432)))))) (q (q (q (q (q (w 0x69a04cc05f02f6 0x5ec0b180950052 0x260a014c08b00be 0x2942e380990496) (w 0x1bdc32781630cce 0x9ac04580750052 0x25627786f88053 0xa435b83ff0df1)) (q (w 0x26603a80c50bce 0x199c01481ed0341 0x1f9c4a7845e814b 0xa435b80a50e1e) (w 0x187c2d240a58cce 0x29e36385e70246 0xf641a5840b1151 0x199c35b86f9014a))) (q (q (w 0x193c2f3802901a2 0x1b1c04480c5014e 0x26603a85890132 0x2dd4383845f0911) (w 0x296029802903da 0x29437c876d0ded 0x3142f380d10cce 0x26604c86c700ea)) (q (w 0x2562052c1650db1 0x86436386a713ea 0x1d3416682db0d4e 0x29404c80290912) (w 0x4440928b32814f 0x29c1b886c712fe 0x1a9a053c0990b8e 0xccc1b880b39256)))) (q (q (q (w 0x2642e386930912 0x58e05380a50c9e 0x29ec16682db0165 0x193c04c85c702c6) (w 0x1b1c053834b014a 0x29e38b841a814b 0x1b1c39e86c70222 0x2074249823a8167)) (q (w 0x1ed40358069012e 0x162454380b3018a 0x1c1c3958471006a 0x29604c8029014a) (w 0x27d4088812b05e5 0x1f9c363809906e2 0x2ce01480a50e1e 0x58e39e8c010835))) (q (q (w 0x26fc327898d08d5 0xdc436386a70166 0x1c3c3f3858d08be 0x29604c85c7014a) (w 0x882059c12908f1 0xa435388170b12 0x1be2094c0a50132 0x179c05f84d1050a)) (q (w 0xfa411986670d6e 0x29401489af0356 0x14c2c4864f0252 0x8cc04a85e6817f) (w 0x29401486b703e2 0x2562c4864f0252 0x9ec249871f0f05 0x24641b7837300e2))))) (q (q (q (q (w 0xfa438787e71476 0x4a404b809901a2 0x199a038c0bf0b12 0x2e22038c071012a) (w 0x2d34082409580a6 0x1f72038c0710052 0xa41f540bf80a6 0x1ac03484688253)) (q (w 0x1dc0038173016e 0xf520b2c149026a 0x22e20bcc5a5023a 0x19c0b980b1091e) (w 0x7fc1118409171e 0x5e40b280f717be 0x15b42f3813500ee 0xa435b86c7173a))) (q (q (w 0x12820bcc0710c12 0xa4c0e482b300ce 0x1dc0bc814711e6 0x2e742b685e7026a) (w 0x182401486b70d8e 0x83419e417980e2 0xb8c288841b12ee 0x5ee2c087271216)) (q (w 0x62620f83950a09 0x3e4077806d00de 0x5ec08e85a5002e 0x97c12e81bd01ee) (w 0x1b5409a81790486 0x15b42f380770dee 0xa435b86c7173a 0x182435385890c9e)))) (q (q (q (w 0x92c0bd417980e2 0x2e740bc85c70236 0x1adc36a86a70dee 0x1b1c03886090052) (w 0xcf20bcc5890c9e 0x106c4bb820d05d2 0x1c9c11585110a26 0x4a609486c682f7)) (q (w 0x147c48c871b0fb9 0x22cc5a680f500ae 0x4742d280190052 0xdfc04683af08a2) (w 0x179c08d85c702f2 0x1b1c0388609022e 0x69e02981290222 0xa4c07b81bd02c9))) (q (q (w 0x171c2d285e7034e 0x4a408d811d022e 0x4a636380710c12 0x1c5c0b2c08d075d) (w 0x5e41bf8129076a 0x5e602981c28253 0x8a20d3c0530459 0x14c11741bd80a6)) (q (w 0x7160298b928387 0x12a20e5c053082d 0x65c15e41ed832e 0x8060cb856283e7) (w 0x15a2104c1970f3d 0x14c1f1420d832e 0x62e0cb818a8433 0x6aa110c1970f01)))))))) (q (q (q (q (q (q (q (w 0x65c06041ab80a6 0x8a60cb89708183 0x4fa115c0530fe5 0x65c0d1413f832e) (w 0x8b602985428347 0xf9a117c0530b75 0x65c1e2426b80a6 0xa760cb852284df)) (q (w 0x212a15ec0531441 0x14c26142c380a6 0x39602980e485b3 0x6a2170c0530fc1) (w 0x14c0ce4197832e 0x6a602986da833b 0x132174c0530d3d 0x14c19b404d80a6))) (q (q (w 0xbce029844e85d7 0x76218bc0530741 0x14c02841d980a6 0xc3e029830e80a3) (w 0x231a191c0530fb1 0x14c168433380a6 0xcde029847285a3 0x412029c0530fa1)) (q (w 0x35c2aa433d8912 0xdec3d983ee8683 0x1c1c021848886df 0x254407d81128087) (w 0xac61f482b08227 0x4121b9c53f0209 0x21c47243778f8a 0x1f140438a8c872b)))) (q (q (q (w 0x18242c786068737 0x47447343a1823a 0x6a21d5c947071e 0x18cc13c43c596be) (w 0x17d45d581a084f3 0xf8e50586f887ab 0x2ed21f3c37b07dd 0x1221f5c555019a)) (q (w 0x1dc07c8151126e 0x56c232847a87ff 0x246438d86eb0356 0xffc32a8057063a) (w 0x4742d580190b12 0xb2c16686cd176a 0x4441bf88b30766 0xfdc2e683d10c1e))) (q (q (w 0x72c37c431d87d6 0x1a6418e82a10d9a 0x3e40238592863b 0x97403d80b1015a) (w 0x7ac0f487a10522 0x2ac45d43eb8222 0x3dc15980ef07ff 0xfac02e800700ee)) (q (w 0x6416281110bb6 0x16ac08d85cd176a 0xc7430786cd023a 0xf043c482ca8033) (w 0x11445da83af00ca 0x661fb85cd0032 0x642d5811d0d99 0xb343b340198c1e))))) (q (q (q (q (w 0xba437c42c5898a 0xf0625986f8863b 0x140a1f5cb970209 0x85442a8407885a) (w 0x16d414882b30486 0x214c089815502d6 0x1624009874303a2 0x462204c1110292)) (q (w 0x16e420480350066 0x16ac00780b28813 0x1832007c5ed0c1e 0x21642d486970336) (w 0x5ac203800f040a 0x97425985890292 0x3e25a81ab042a 0x2ce01780350b2d))) (q (q (w 0x16920b5c4710b2d 0x494088816b0966 0x444017873e8337 0x66e09082050336) (w 0x79c0e880330f45 0x1f1400786088817 0x4ec0a9877b0566 0x1e8c019809d02c2)) (q (w 0x12c4304400f83ce 0x4c205800f0fc6 0x66c08c81130b12 0x494090809d0222) (w 0x269c0d5400f8236 0x66e25a80708277 0x3c09d840b8356 0x12d42e3800f8236)))) (q (q (q (w 0x44423881ab14d2 0x103e25985c68277 0x171a083c1070b72 0x4ec0838a690f76) (w 0x12cc2cb4107801e 0x41c3d1811d0b4a 0x169408e86088277 0x19c5958432882b)) (q (w 0x1ac03480250446 0xa4403d825d0392 0x3ba012c1190222 0x215422f83cb036a) (w 0x734121815500ee 0x1f0c0c782b30b2a 0x1624009829303be 0x12c42d084af0b46))) (q (q (w 0x105425a81ab023a 0x6d608381110232 0x73612e825f17d1 0x20ca012c02517d1) (w 0x182c216850905f6 0x165413e807709ae 0x2aa443382b3030e 0x940a481e302c2)) (q (w 0x168c2d081b5039a 0x4c29b8111023a 0x12bc25881190b12 0x41c20a84b50356) (w 0x1d240f8801e804b 0x14dc0f18aa904be 0x7e0d5858b0f8a 0x96c15981a50471)))))) (q (q (q (q (q (w 0x28ec2fd41878ef6 0x273c22683b5077a 0x97446c818f0082 0x1834307801f030e) (w 0x943e2858b0c0a 0x105425a84b10356 0x44408381190276 0x6aa00fc5890026)) (q (w 0x169425a84b302d6 0x9600f88790222 0x7c01281230409 0x96238840a803f) (w 0x54a020c1ef085d 0x41e0ff806d1466 0xb406dc34f01b5 0x5ae04388008277))) (q (q (w 0x64c4338a830ef1 0x14742d382b913e2 0x92c2598304830f 0x12aa0c3c187020a) (w 0x12cc1cf41a5812e 0x1e8c08241b58536 0x1a1c25986b6839b 0xfec1e089288473)) (q (w 0x7c448d425b8472 0xae65d185f48537 0x9f414584550b69 0x3c0e283f6860b) (w 0xf060078104873f 0xe3c47b820710d5 0x46c1cf8bdd0782 0xf2e08884fc873f)))) (q (q (q (w 0x1df428c84850bb9 0x4841e583c1018e 0xdf449f40c7873e 0x98e13182f2873f) (w 0x9f42da81dd0b99 0x16243fc88f28797 0x171426c85c287ef 0x105e0d5853f097e)) (q (w 0x7ac4a183cb0565 0xba40d543cb8b7a 0xa442e382b303ce 0x50c2d783cb16a6) (w 0x2f7408c83f70222 0x31c0a18981018e 0x31c0a189808797 0x103c20b85b88857))) (q (q (w 0x31c21581050b12 0x104c2b08348882f 0x98410e82150812 0x79c01981d102ea) (w 0x50c2c4832f082e 0x8761e58119018e 0x8742dc840f0209 0x86210ec0c70856)) (q (w 0x12c40864261881e 0x31c42f85c70b86 0xcbc13085b8865f 0x60c0a185bd043a) (w 0x2f741fb8b5302ea 0x712130c0c70232 0xd260d5832f896a 0x13d440485c50326))))) (q (q (q (q (w 0x153c2e385cd07f6 0xc14334826103ca 0x16f42d785cb043a 0x2f742c480130286) (w 0x2d4c0f582b3018e 0xc1408c83f70222 0x16f45ee85af043a 0x162400980c70286)) (q (w 0x12bc20485c48287 0x6ac0f3810d081e 0x50c10e811903b2 0x43606385c7018e) (w 0x4340f2828d0285 0x3845b7410d97ba 0x444063810d158a 0xc1c1b8841c818f))) (q (q (w 0x3841f684d081c3 0x197c02c80970c3e 0x47c2ce84fd0fa6 0x4c08887190bbe) (w 0x16606385bf0b12 0x812070c2370209 0x13cc452410d9036 0x1b0c3b483b5067e)) (q (w 0x47e36583710d8e 0x47a0a1c28b1675 0x16fc365824b1306 0x20408181430cbe) (w 0x162400981130bfe 0x87602c80c70b7e 0x1aba130c8e70209 0x17fc130886b1326)))) (q (q (q (w 0x6ac36384b500b2 0x162400986cd043a 0x31c1fb8b71042a 0xfdc5b882910566) (w 0x41210ac0c70222 0x250c47383059356 0xcfe10e81ab018e 0x12fc344885f0d85)) (q (w 0xb540d343cb8982 0xfde4fd810487db 0xcfc0c181750796 0x8740d580c7042a) (w 0x7ac1468b7082eb 0x16241f6418383d2 0x2e9c17042158356 0x92c36542e18d8a))) (q (q (w 0x31c2df85890026 0x8541b882e0867f 0x60c32f833f04c6 0x17fc3638081096a) (w 0x16fc2c4801302ea 0x8740d58059018e 0x5d63a28104818f 0x46402c80c70225)) (q (w 0x97c487405980b2 0x37a063c059000e 0x5c07a81b107fe 0x974046807702a6) (w 0x31c08880590566 0x15a06fc0c701ee 0x1b411186310b26 0x13c17a80f501de))))))) (q (q (q (w 0x2c400480470096 0x97403d808d121e 0x31c088805902a6 0x31c07b80df03d2) (w 0x236408b8b708097 0xa84082404f923e 0x37e0198796818f 0x12bc0d586890d8a)) (q (w 0x1b120c1c4b50966 0x47c08183a506e6 0x1b1c5da8183038a 0x7a415981170486) (w 0x444025888f009e 0x12c102411f80b2 0x37c0d5411f823e 0x18243d187c5096a))) (w 0x181c18182ba81bf 0xae4142876d1046 0x60e2e78405110e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,986406528108871734),(7,61029405171737),(8,1753174),(9,12214255649),(12,968360791370596385),(15,79172287078433),(18,113810192195695),(19,62264992930953464291868719),(20,1794160),(21,102262031114298),(32,37783138134987165011435546),(33,927844339320504431),(34,62567150477271541508997142),(36,134154512719986),(37,118208037265441),(38,508963385896149006),(39,6641602578040927518753),(40,68727329374317),(41,15436038191),(42,65894353213217240289058874),(43,995415378846400626),(44,14429650977),(47,14698537072),(56,1302640),(57,15705358458),(58,10671571097),(60,99516473909392),(62,120406993240097),(69,14698135664),(71,102815008759953),(73,4464612022027104608312),(74,4464575984431777832985),(76,10671562864),(77,8670956116767847153696),(79,4612235508164629856301),(80,117655865139289),(81,66800678579997442506408084),(82,87418825736303),(83,684608722521784352),(84,837753103238774817),(89,788217355561451536),(94,119856968876056),(95,15436464250),(96,15089702383366206349318),(99,14429347950),(109,542281209981985938386473713678),(110,124259512541298),(111,779209606685384734),(112,128658297176186),(114,8188207183),(115,8486470663288825045145),(117,837748703716294672),(122,990895282853224588),(123,12684951709),(126,14362312793),(127,56219293795595763088351261),(128,8080583716078418067488),(129,15704907872),(130,999534),(131,465519560400557409046023512178),(134,5755947167478973161531),(135,11745353873),(137,86871888822305),(138,86871888756769),(140,86871620321313),(143,64986699590792837008203807),(147,4464548962835691208735),(148,934000),(150,788217356233130129),(153,8080642291466379673711),(155,15704899706),(156,4612231007314452414493),(157,4442367672172428807261993669230623),(159,15053106169082507141192),(160,30239724167190),(161,129205167055005),(162,65892213201728762660192288),(165,15704997984),(167,126458467835994),(168,8117274542246364086412),(169,12081004712),(171,85772108693537),(174,10847144907794660253702),(175,102816082419832),(177,8043483061249635000408),(178,118761685926041),(180,6862891436133170233377),(181,36574249231378683204657183),(182,103916399476766),(184,113810192195729),(185,6789108968389319205000),(186,15705260142),(188,495421800352890894),(189,164715609117155299606559870837244823855126),(191,14630674542),(193,1152572851743577588119540189114216700192149871813600747550),(195,4685746702634690682787023051743257),(196,995410978450849906),(197,36272091640008665385730100),(203,14315123814493904920648),(204,8633913992795529773222),(205,10671218735),(206,8486322012607902048303),(207,945838393240854617),(208,8188182587),(209,20771662175346898966231294447360548936),(210,127008291610783),(211,30790016876566),(212,15704416366),(213,1425454),(214,1058466322378367130),(215,274852008419498889359955066911),(216,56825306493165181198278796),(217,129207784399023),(218,113257550340207),(222,30790016974886),(223,109412682432649),(224,981870486713802783),(225,30239925518358),(226,8389550190),(227,129208120205426),(228,55616786528941771532173456),(229,67077793390671),(230,113260301860894),(233,8486488680432690905202),(236,63229502382127),(238,37783138157505163148353567),(240,86871083253793),(242,6862900447730471485473),(246,20605488386034727095325727131915911240),(249,1805998431794724936),(250,15436021871),(251,14630740088),(252,12483256440),(254,102816485163122),(255,12148170866),(256,1824012830304206920),(257,8671005662968670707854),(258,1277980),(259,12550824050),(260,1747451636638908488),(262,1837523629186318408),(268,7718420571),(269,67077793439803),(272,309519165997517732022256468002),(274,15436726394),(275,1058472368820052110),(276,307045703955143722258691358792),(277,544983387358937113),(278,8486047272690606866488),(279,62265435778918619957395544),(280,15704481912),(281,14429708445),(282,65891032479494859290763289),(283,128658297176175),(284,119860592762970),(285,124258908258418),(286,684626312023171088),(287,8486430117692468551751),(288,8389509211),(291,123617129618052973334986786),(294,124257230561394),(297,544983388365709337),(298,85769960300575),(299,119311039037584),(300,113262180917326),(301,981897975914307677),(304,12483149920),(305,7718420539),(307,995410423123804191),(308,8053973071),(309,69823804902845401920643094),(310,549471593488007194),(311,15052993577442018426905),(316,39050514736421599592238033223297531935),(326,12550840477),(327,129205167038621),(331,12685107368),(332,7600896314768699547663),(333,4464630012234143359001),(334,15052993577442018517068),(335,252231818252902422),(336,14429413491),(338,15704457327),(341,995410979054829682),(343,302090920856209824533436432410),(344,8523238031402942586995),(346,1040453024387555530),(347,8670956121173276180594),(348,6862900449929494741025),(349,8671005642625155195053),(350,8188207207),(351,14630715485),(353,128658297176250),(354,542283027133900700311016497190),(355,8043492068447883051041),(356,8670956116774760267930),(357,14228750536),(359,544988887400505376),(360,15704473720),(361,18278994567687247880379334151325188168),(362,1035927976296177703),(364,8389533803),(372,8188207151),(373,113262180909114),(374,119860593377376),(375,927828392308236318),(377,12483190894),(379,1058472920589369458),(380,102815746965618),(381,1908873),(383,806210857444040729),(384,1058460275534569670),(385,1040418382992457758),(386,8188067887),(387,1035946125620854898),(390,15704932462),(391,1053921485829562384),(392,3800466176732373311510),(395,126456320442426),(396,120960977428594),(397,562982392370028573),(398,8322498607),(399,963870386419859479),(400,53332220182560),(401,8188207211),(407,68727195181103),(408,1058466323385393339),(409,14631256174),(411,69820004526785198222139414),(412,15168135282),(413,53332488683600),(414,15705161850),(416,986406528444711026),(419,927841584702472224),(420,95665901166705),(422,117661570089014),(424,128653062004760),(425,8523328116583991533599),(429,15704932475),(430,1058466323519627465),(433,391858252256043039),(438,3800425643785433899033),(439,66196621417469663710478368),(440,129208120172658),(442,118208171557017),(443,128653464649758),(444,1040455772025569327),(445,120410953375858),(447,14430134386),(448,14698569842),(449,128656685883470),(451,128658296356969),(452,539804123523435406459977523247),(453,8634058069495463477280),(454,48384350666774),(455,102265185591326),(456,819705165866516512),(457,5608247095955372113944),(458,4243142982560062423071),(460,1058472918106128498),(461,8633895968497119977495),(463,1058466323385409693),(464,70727990267154774748307473),(465,48384350765078),(466,1917051),(467,508960090112655377),(469,837756401774190625),(470,968389382297403545),(476,414381199000559647),(480,67076719124505),(482,128658296430639),(483,309521584070648515997811302488),(485,8560257615388031582255),(487,8043343427669947252768),(488,968391028141899890),(490,1053944577990180894),(491,102816283861146),(492,53332488618016),(494,981870487184015392),(495,71032915284523648158122098),(496,549489738181656602),(497,558499686014115872),(498,563003285104230429),(499,990912328974418034),(500,118210050777247),(501,128656685875247),(507,901216),(510,702645112874147868),(512,711652310518538270),(515,1058472918441672818),(517,11678244975),(518,837748699420696607),(521,134155586650226),(522,711647913478725665),(524,4612122917624390877215),(525,53332488683552),(527,134154512908402),(528,68726859456571),(529,896264710197075993),(530,67075511279647),(531,71032730740474979629285402),(532,14832845001),(534,129208120270962),(537,16443408499),(540,194620672491619),(541,4280162589091381600311),(542,194621209395299),(543,15705333875),(544,15705358563),(545,15436898419),(546,986406529451376754),(549,1040418383730794526),(550,309521584070648515997811310680),(552,119311441690777),(559,129208119681138),(561,1017933926604423282),(563,9003060573691461648498),(568,113811198836895),(574,13282160193960348811304),(575,15638003880),(578,12550660253),(579,129208119648370),(580,15705161839),(581,14832836817),(583,14564376781),(584,4169401060405050335257),(591,1058473471284658290),(594,121510733349021),(595,981897974974726225),(598,15906472108),(603,71032730740493125799075890),(611,8188125231),(613,7382720571),(614,7933018773990558343304),(615,563013732679901244),(616,517946946456313882),(618,995409330659524750),(621,927828391167139870),(622,986403230916870298),(628,86871888494625),(630,120410080764018),(631,562999985160208413),(632,120960977182834),(636,71032915230462858631528562),(637,927828394320977935),(638,120410952958111),(639,71032915275520298536501362),(640,103366643630194),(641,124257230536818),(642,16443408564),(644,124256894992498),(654,15704481907),(655,121510599155912),(662,66528306159728),(663,981888633891168346),(670,4612231017211802509372),(671,11677851755),(674,8043708241233151008800),(675,15089887040847405711394),(676,14499591230488700059682),(677,213862125977699),(678,3187043),(679,12617998506),(681,14905428604010761609222),(682,986406526230118514),(683,4464621033075656900646),(684,297135834677144667480610062360),(687,986399382491603098),(690,127008761372879),(693,37783433390990833471946833),(695,119311038160928),(696,1053945128820097138),(697,508960089509019662),(698,414381198463688735),(700,986407080079573106),(702,4239479217460481894408915371786376),(706,4243165518152532975642),(707,842269898684211353),(708,183),(709,86869069914142),(712,37783433386475137605541914),(716,8671010163818981802098),(719,981870488392040508),(723,12483256435),(736,102262836715616),(740,837756400364838942),(744,15436406921),(746,66800678634040638034854036),(752,103366643654770),(756,990912328974811250),(760,563003285641101341),(768,14564303000),(769,1058472920119394418),(776,8523382166934332252302),(778,4464621029225822289967),(783,113810125013137),(786,62266542416905664578641946),(788,927828392375222319),(794,53801811172329814988398618),(800,6936818032816577257612),(820,14630740083),(831,83571139043352),(834,1040451924875927702),(842,990912329042026610),(845,119303521828896),(846,114905475416152),(848,65289705903524282327285908),(852,102816485294194),(860,1058448728514576498),(868,15168397426),(880,124808395112559),(887,71032914996212449377968154),(899,15436726383),(900,1035906536960811024),(902,15436054639),(903,15436464239),(905,126451421356128),(906,126454038577241),(907,10201464921),(910,837722313356206107),(912,119852807954519),(915,436897547735531551),(916,8486484160886587252763),(917,15705358447),(918,1035907085978312785),(919,128657491091546),(920,8671005645374336917646),(921,1058466873409683663),(922,8633787881006215995425),(928,1103448436743397464),(929,10738720910),(930,15705260155),(936,98416962257038),(937,563003285641076761),(939,120960977617055),(941,963836847220981792),(942,4243142982560129671199),(943,16443408569),(945,7489927596308643373082),(948,544997684231733304),(950,4612231017210728374301),(952,968361891486441614),(955,436899746758787103),(956,810742502201974899),(958,14631256187),(959,86322065391674),(961,1040449725382910154),(963,13825605713),(964,14430150809),(966,4501415426636164587551),(967,126458467934310),(970,117659958714422),(971,1058442131310518414),(973,563016481593065532),(979,120407261962393),(980,102815075917977),(981,118208171557006),(982,12215115830),(984,986391134678106271),(985,121502545149984),(989,5866749241205663326232),(992,508960090381090833),(993,12550791341),(994,128653464559646),(998,120410684514446),(999,8670987648569691291822),(1001,118210050654367),(1003,355810761995763743),(1005,15704383591),(1007,8486340030308973068315),(1011,15704899695),(1013,128654538301536),(1014,14631010397),(1026,8486484158688973414439),(1027,544999333096251417),(1031,66194370657973198062354454),(1036,119857371389982),(1037,4612231017210325721117),(1041,563012083009683516),(1044,13825335403),(1047,126454441394206),(1050,15637545097),(1053,517963990832963606),(1054,1040455773166624934),(1055,102264782938136),(1060,65890700424590733704093718),(1062,995362044612632608),(1067,126456320450662),(1069,67077591719967),(1071,1044962121573064870),(1073,120410617757855),(1074,120410953302203),(1076,116009215451293),(1077,120409074057373),(1078,113808983597131),(1084,711654512695975969),(1086,96218677321870),(1087,16443449524),(1088,950326599302791218),(1089,8560329705973257412745),(1090,129207784276011),(1093,126457662529583),(1095,103365435662481),(1096,1058466323049865370),(1097,128101225529400),(1099,129207382008015),(1100,14765744330),(1103,927841585306673206),(1105,1040449725315760270),(1108,936862535503962271),(1113,118211594494102),(1115,70730646931632093517963423),(1118,120410617782426),(1121,128655075270710),(1125,8560329705972183711912),(1127,1053900593431257175),(1128,70726772610909126762168349),(1139,12483256416),(1143,1058466322915647686),(1146,128655343706218),(1147,119857371635742),(1151,252231818252902425),(1152,113257751445536),(1153,71032767710572707816292511),(1157,391843957598208031),(1160,4464621029226963206169),(1162,436896997308620825),(1163,70427603630808318149271692),(1164,1040449725517127830),(1168,927789907119292448),(1169,128655344099469),(1170,8670987648019868377263),(1171,986376289995956366),(1172,981897974974750798),(1173,436896997308817433),(1174,563016481593163864),(1176,252231819058208790),(1180,7748434238013682426006),(1182,15704998011),(1187,102264246067216),(1188,102265051373596),(1189,128653464551454),(1190,6899870500373311791134),(1194,846776247560437913),(1195,128655343607866),(1197,4464503909245218185241),(1198,8043618185727237677083),(1202,119309226336310),(1206,309521584070639497802768932919),(1209,4243161012903638130719),(1210,896276805966422114),(1211,563003285842886688),(1216,119856968982552),(1217,517946396499173398),(1218,508960090381475872),(1219,129207314800791),(1222,896269657999597593),(1228,4612194985665400414285),(1234,8117553784115428565140),(1239,13825335343),(1240,8486430102296889712670),(1242,127008023109787),(1243,117655999504470),(1245,842274297200484505),(1248,129207784677578),(1250,1058470171944542412),(1255,981871586695684126),(1257,102815008759950),(1260,972895731106177177),(1265,12214255646),(1266,1058472916629209118),(1272,129205167038618),(1277,1007712),(1278,127008761258150),(1282,4464621029226963197977),(1285,508960090113040416),(1295,8117414171977224265882),(1298,129207784661199),(1299,1044962122311327951),(1300,932333094467485841),(1301,85770228736031),(1307,14362542169),(1309,127008090284239),(1317,8634098642579275219111),(1318,1022377595532795942),(1322,111611974123661),(1325,115459191160925),(1330,8043600124601765904416),(1332,10671595673),(1335,1058448728716075162),(1337,4612235508163488981045),(1338,113256207884305),(1344,1058459725644292241),(1345,102816485294234),(1350,128655075172406),(1351,119857237205085),(1352,113261912383542),(1353,4612185971318447603792),(1365,3579064714900315496473),(1372,8255332464),(1373,8255373427),(1377,4501523521824455581746),(1387,846779545021571226),(1388,53199082463666751791022216),(1395,120410080772283),(1398,15638143144),(1399,15638143161),(1400,8121000024),(1406,544997684231815238),(1411,12483256432),(1415,124806650757288),(1420,1035941172315086919),(1437,129205234262191),(1441,66196547657538609962229900),(1442,5829734140473732726814),(1443,127005338452137),(1444,8154420235271450837128),(1446,14630740080),(1450,1053941280395296874),(1452,15435948128),(1454,8486430115490425069607),(1459,3800466176182080233497),(1464,98967590600800),(1470,15704481888),(1471,14630740064),(1472,1053962166686457949),(1477,1058466322847604819),(1483,128656685785135),(1486,14362214489),(1490,117660227149882),(1492,4464575989931483717654),(1497,12483256427),(1498,86871888592929),(1500,128653464657950),(1504,981886983952359454),(1510,119856432111632),(1519,98967590600816),(1520,927825092632322126),(1522,837753100084912186),(1531,963853891463290969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da42fe83b50589 0x7bc0de42158842 0x8542fa819104ea 0x18344f2860502b6) (w 0x60c0d581c51296 0x17fc1218609176a 0xacc30685890026 0x44408f80df03d2)) (q (w 0x12c02c888f009e 0x18140ad821481bf 0x71414288230606 0x2342aa411f880a) (w 0xdec279841f00da 0x9f421085fd0a66 0x10145a2858b0307 0xa245da838f0572))) (q (q (w 0x17fc06f827d00b2 0xa520c8c04b0b9e 0x64406f804b02da 0x64604680b482db) (w 0x64422883310b3d 0x1b2c363853d0d8a 0x2ed414a8205022e 0x97c088800704fa)) (q (w 0x37c0b6804f00b2 0x1cd436241918096 0x8560aa81c2837b 0x81207fc0ff0bbd) (w 0x5b4025821d822e 0x4c0c8828901fe 0x37c13e804b0b12 0xdc415d40ff82da)))) (q (q (q (w 0x16240f38103052a 0x6ac25a82608323 0x12c06f80ff0322 0x5b4025821d0d8e) (w 0xf9c1bd80488323 0x133c1fa87ed09e6 0xd0213ac27d1046 0x1c2412042c5811a)) (q (w 0x70401e8ad906e2 0x1c0f58129058a 0x6f201ec11100b2 0x2ed4027803d04ea) (w 0x12c0c882890252 0xf607f816d01be 0x1834202876d0305 0x13e2ff85cf0bea))) (q (q (w 0x18d420f837b0d5d 0x177c32f80bb09a2 0x1624009804f043a 0x13e5da827d00b2) (w 0x185412483570441 0x14cc30284f7023e 0x208c3b683030a6a 0xa142f784b50c1a)) (q (w 0x1db430640df880a 0x79c06f81aa81ff 0x162c0c182b303aa 0x17fc2fa840501fe) (w 0x82c2c480130222 0x13a402c803d04ba 0x37e0258bb5040a 0x13a07fc2e909d1))))) (q (q (q (q (w 0x87c10b86c30962 0x79c08182b306e2 0x97408880ff0356 0x45c2748059007a) (w 0x1344025820501be 0x45c32f80bb050a 0x4c1028bb501be 0xe3a027c04b0b12)) (q (w 0x13c4a488e7022e 0x35c0fe404f8096 0x12d408282a111ee 0xa1c15981e70356) (w 0x97402784e90222 0x2ee0258059007a 0x12d405d811707ed 0x13a40f382050356))) (q (q (w 0x97402782870566 0x164088804b007a 0x52404681c8807b 0x44403d825d0097) (w 0x13e01e811500b2 0x1ee08a81111349 0x7440cc88970071 0x72405681e302ee)) (q (w 0x23402c40bb8222 0xa8c14580ba81bf 0x16403d829301be 0x3aa03dc03d022a) (w 0x1b0a05dc01f023a 0x2ec363865f0436 0x1df401c885f105e 0x5dc0c2858703a2)))) (q (q (q (w 0x4440e480ad03c6 0x37c01e811500b2 0x7422883ae8073 0x3cc07c815300de) (w 0x37c01c825f0546 0xf408a80590222 0xaca03dc07b009e 0x2ee12f80ad02fa)) (q (w 0x7426681bf0759 0x37c03780bb02a6 0x16408880f301f2 0x76027803d022a) (w 0xfc1d081db0d8d 0xd1418784fb0f0e 0x2954193832d0932 0x103440c4015802a))) (q (q (w 0xf2a01fc79b09a2 0xfc20f40eb803e 0x3c405c806f00da 0x114443f81e1002a) (w 0x65401b825f0162 0x162400980f70032 0x1df413e807b0356 0xa4c00280df0516)) (q (w 0x13c01e8115003a 0x412002c11100b2 0xa8c056401581d6 0x44400e80df000a) (w 0x33408a400580b2 0x54452a855e803b 0x724056800b003a 0x44414980df0546)))))) (q (q (q (q (q (w 0x1401e811500b2 0x4540888005134a 0xbc41d84005807a 0x12941e980df015e) (w 0xf408a80590222 0x1df400a400b800a 0x5f401c89bb0356 0x10a4006825f02ee)) (q (w 0xf408a8059106a 0x135200ec00b000a 0x1cac1164037806e 0x54c03682bb083e) (w 0xad41a180370752 0xed412f82430b12 0x1d7c0f0851f0916 0xcac0778b4907a6))) (q (q (w 0x45400280af08a2 0x37c00e80ad0546 0x44402c803d009e 0x63c24481c4806f) (w 0x13c0a981b70032 0x6ac0b380148033 0x15c3348019002b 0xca412f800b006e)) (q (w 0x2bc228832b0b12 0x7405682a3000a 0x16401e811101be 0x2bc056825f15da) (w 0x16406f8111003a 0x1b0c3c180568033 0x197c3b481ab03b2 0x2dc406586c703be)))) (q (q (q (w 0x122c1da82430016 0x3bc0f083d30a3e 0x1405784510656 0x97c00c82a3022a) (w 0x44406f801d015a 0x6601e804f00b2 0xad43b4872d0675 0x72c34c403787ea)) (q (w 0x15c33481c50073 0x6400f8415006e 0xed41e9851f03c2 0x7405680af0486) (w 0xf402c811101be 0x183a002c00b000a 0x2e36685ab023a 0x45402c80770009))) (q (q (w 0xdfc0244005807a 0xf441ba85050033 0x7602c80050122 0x12c10f80470565) (w 0x9740308019015a 0xdd40888771003a 0x6602c80050122 0x642c482a10029)) (q (w 0x56577805904be 0x8140e581230165 0x13f4534809905da 0x1dc400a83e9006a) (w 0x44400280190542 0x1a7402e401580b2 0x29a400d87ed05da 0x232c58787d309fa))))) (q (q (q (q (w 0x54096803105be 0x11fc1da84510156 0x1bc45983af0766 0xdd43b8825f055a) (w 0x16400285890122 0x72c31240158222 0xacc00dc2ed04fa 0x2640e481e90062)) (q (w 0x1dc427e806102a6 0xa841ba80b90122 0xa5405d401d8fa6 0x51c3e98a6900c2) (w 0x5400e83750122 0x1400c85890026 0x88a00ac11100b2 0x12c21980310036))) (q (q (w 0x18403687890132 0x5412e87d309fa 0xdd405c81110ee2 0x16240098059000a) (w 0x6aa002c0190542 0xcc0d5401587d6 0x5cc033857c8033 0x7ac003805d00ee)) (q (w 0xa4c1488b5504be 0x20ec35a401b8222 0x1a403583ef083e 0x2b41da807f10fe) (w 0x3b407480e3016e 0x2d5412f80070036 0x4408882910526 0x79c09b4007800a)))) (q (q (q (w 0x5c5aa825d0566 0x1c44783a50222 0x9742c28188802f 0x6c405c806f07ea) (w 0x175424780b08037 0x1b403386b50036 0x3d40d88665019a 0x1c00b80770c82)) (q (w 0x1e00280110222 0xe9400383c10b89 0x1c00f8104800f 0x4b400a4007874a) (w 0x17141d280890c3e 0x1cd409185a30242 0x2e02003c0070bca 0x4bc003841b0f4e))) (q (q (w 0x5e23881aa802b 0x1a944ec806f06e9 0x6e1da86f1077a 0x4fc25182470a1d) (w 0xf240f684d300a2 0x1b4430d86f1070e 0x761c286ed0dc6 0x6a200ac01b0029)) (q (w 0x28ec244401b8e56 0x1a4201bc1a90036 0x1bb42b2803d9416 0xdc1da843f000e) (w 0x1b8c3ed81a8806f 0x3745c04037806e 0x261201fc0070836 0x10f4169834f003a))))))) (q (q (q (q (q (q (w 0xf241e182090a9a 0x1b44379803f1332 0x1bc41ce864d000e 0x1f6c1c386ed0882) (w 0x7601b85890dc6 0xf201fc08d1231 0x2342bc8919076a 0xdc376800706f6)) (q (w 0xed41c54037803a 0xdc3a2833d1476 0x1bca00ec007003a 0x1ad401bc00712ee) (w 0x132c2b58418807b 0x1a94467803c808f 0x27c0f9403d803a 0x9442ac855b0506))) (q (q (w 0x1241078a728093 0x106c0b783b70776 0x7c44c181c3059e 0x1c368861b0093) (w 0x147433286f3013a 0x181c2c4864d010e 0x12e00e86a5002a 0x1624326875d0cc9)) (q (w 0x7435280150c0e 0xe341718320809f 0x146201813f053a 0x21c00188cf0719) (w 0x1624326801d0d4a 0x151a02bc0150c0e 0x304268828304fe 0x70c0b7805100ae)))) (q (q (q (w 0x7c4379804b009e 0x1c368861b0cca 0x193400e86a5010e 0x5600a86070b12) (w 0x33c378884d143d 0x1a9400381350516 0x5601e8015003a 0x1c00a88d10bc9)) (q (w 0x5600e86f30d4a 0x13c2025c0070835 0x5420285e507ea 0x41200ac6f3007a) (w 0x54025403d927a 0x5600e86a5119e 0x171437883cd006d 0x13d4278401d802a))) (q (q (w 0x1bcc20d880707ea 0x1934003801d0d6a 0x171437883cd0b12 0x1bca00ec5e5002a) (w 0xf3420d801d080a 0x1c00a85c50de2 0x761c18104802b 0x6aa01bc7c30355)) (q (w 0x904366404b831a 0x1e3419a8362809f 0x19a435d869706d6 0x15e100857680a3) (w 0x127a02cc8f70209 0x20c1c682cd1126 0x1b64c6826a80c3 0x15ec264845908f9))))) (q (q (q (q (w 0xd9c1fc82010452 0xb8c1d1841b12ee 0x190c2f989150e4e 0x1be125824f0c8e) (w 0x18448a80930c95 0x5ea03dc06f0be6 0x1174115408395e2 0x20c4f2860504a6)) (q (w 0x1be008807b00de 0x24aa03dc24b066d 0x20ec39740839362 0x24602786ae8113) (w 0xaea041c0830bfd 0x1aba049c58903be 0x12bc37840998e3a 0xf8204ecb9d077a))) (q (q (w 0xdac06186dd032e 0x4439083bd0776 0x2741cd8088813f 0x2ae2e481048113) (w 0x2b63478a0b0dc9 0x192a028c0510cd5 0x19aa059c64f0962 0xaf4363405580aa)) (q (w 0x12bc37940b78d86 0xb3c34b40bb8df2 0x2bc436e40df930a 0x19541fd82ae81c7) (w 0x42074c5370c8a 0x2e92075c08706e2 0x42076c3b51476 0x152c04f40ef9476)))) (q (q (q (w 0x441b5897309ce 0x194c0f886cb0cd2 0x3c634d8a3a813f 0x3c4228834b0601) (w 0x242c285843a81e3 0x1b1a07ac01112e6 0x15bc3c140f981ca 0x4207fc30b1476)) (q (w 0xef404d411f859e 0x118a096c0110137 0xd0a09bc42d08be 0x1bda09fc2d706be) (w 0x19b20a3c2cf01be 0x12bc02f4149925a 0x59e4da836e82a3 0x18420b6c93d0679))) (q (q (w 0x147419e41778066 0x5f62e0810482f7 0x68a0c1c1f50209 0x6161ec841b05ce) (w 0x26141da83f50d29 0x26c32241899416 0x63e0468938831b 0xfec20c886d0ae9)) (q (w 0x3e607c86888323 0xfc2060c0c10419 0x25dc25341959382 0x40c0d541978642) (w 0x68e0e381028333 0x70a0d8c1c71279 0x4120bcc17904ca 0x6de19982f30362)))))) (q (q (q (q (q (w 0x59e51d83b502cd 0x26c2c48a8d036d 0x6f62c486530022 0xc18a82010aa5) (w 0xc8420d836905c6 0x38e1d180e3071a 0x4400a84bb013a 0xe8c5c5841a837f)) (q (w 0x2e41b288908393 0x6ec21a826d09ce 0x75629b81ab0f9e 0x22641fa80490dfd) (w 0x26c36e81c9077e 0x4f40b781bf0616 0x14dc22b890b072a 0x7c40088087036e))) (q (q (w 0x16243224049837a 0x6fe08187ea837b 0x15220e4c1b70092 0x154426885df0502) (w 0xfcc0ae80b9019a 0xe8c1c683650006 0xe540b7813d010e 0xe35f81f11216)) (q (w 0xd9421a84b707e5 0xc2c29b84e509c6 0x1b2c2858002827b 0x4f40f8890b0422) (w 0x115c1ca81d50372 0x6f40e4830b03e2 0xe00881b70092 0x544024c0150d89)))) (q (q (q (w 0xe0db8003038e 0x544332809b0cbd 0x6dc00880030cd6 0x7c40a4866a8007) (w 0x11d4342807f0386 0x10fc41e8a2702aa 0xc51d8965076a 0x137209ec1b70b12)) (q (w 0xc2c1ae88ef136a 0xc51d82db027a 0x10b40b381be827b 0x6dc001813d01ba) (w 0xc54060826c8007 0xb3c0dd815905c6 0xda41ca838d0642 0x7c404385370746))) (q (q (w 0x184c31f8697077a 0x3062c484c10d16 0x38a09ec5890699 0x21c498839502de) (w 0x30422b80e383e2 0x1a5a060c1b70006 0x4f406083bd04d2 0x3060088003036e)) (q (w 0x196431d8ba5035d 0xc0db85890182 0x12cc36340c18022 0x6dc060813d8d12) (w 0x1b8436440c18006 0x2484264850c8293 0x334099818e82b3 0x564349413386fa))))) (q (q (q (q (w 0xc4808149036a 0x12cc0144159836e 0x5660db815902bb 0x2f8418d81330409) (w 0x162454881f10d32 0x524060815902ba 0x1962060c1b70006 0x6dc060802b8056)) (q (w 0x6dc001813d0006 0x16243ca8a648007 0x1adc0b586f68183 0x1c841de809e8267) (w 0x4cc25784b501c6 0x27e2c480110182 0x1bdc14d80f10b8d 0x159421f82db1476))) (q (q (w 0x14dc440891881c7 0x1e0c019825681e3 0x217a099ca3b1146 0x124c5a38aed042a) (w 0x1fc04686010266 0x38c25a81ab01e2 0x259421a843f03e2 0x162404f8a3b0aca)) (q (w 0x27e00181b708ae 0x199c071c3c70cd9 0x27c335865d01da 0x30204fc003036e) (w 0x12d409440c18006 0x2744bb40f18356 0x32099c72f0176 0xa8c24f810705ae)))) (q (q (q (w 0x2c417d8181080e 0x3603b8135015e 0x8ea057c48f05ed 0x144a058c06b00d2) (w 0xd6426485a9047a 0x1c9c02280330252 0x2bc04383dd001a 0x3c4099842d0162)) (q (w 0x6dc00180110182 0x84c0c54045813e 0x1064023835503ba 0xeec5ce80fd07f6) (w 0x11439083bd076e 0xc0db85370022 0x12bc0944045813e 0x15942168015008f))) (q (q (w 0x5604f81b7008a 0x2bc2da80b10019 0x3ac2b2805500de 0x18ec4ab80ed085a) (w 0x27c00a866b0cba 0xc0db80fb0b12 0x190c4ae80e8802b 0x1160db85890c7e)) (q (w 0xabc349844d0d31 0x30c29b890104b6 0xc0db80150472 0x1461de805080ab) (w 0x2f841f0836502c9 0x144008825b055e 0x14dc0618055076a 0x6dc00a8239008a)))))))) (q (q (q (q (q (q (q (w 0x540db802b0006 0x1460a38010808b 0x114244825b06e2 0x5600181b7002a) (w 0x6dc0d584b50d8e 0x15940f880f4808b 0x1cbc21f8957054a 0xc4c1c2805680ab)) (q (w 0xee417284470872 0x25cc1b184e70f1a 0x15e0f886af06d6 0xa6c1b2803f0b7d) (w 0x159421a86cb09ce 0x115c0f880570022 0x6f402a84810a6e 0x197c0db8003002a))) (q (q (w 0x92c030403f802a 0x1563658a370b7e 0x1fb418d82850081 0x2c402a800d0bbe) (w 0x6fc36680af085a 0x191400886af0132 0x6dc0018015007e 0x10b408140038b12)) (q (w 0x5402280030aca 0xe00a865f007e 0x6dc00180150279 0x5625a805e8007) (w 0xb2201fc7e70351 0x16541a9813f0efe 0x3b432f82b9023a 0xc2c1ed801301f6)))) (q (q (q (w 0x162400a82630083 0x5601f81ab0006 0x12d435b8b9d1075 0x4c043801502fe) (w 0xc00280110b12 0x248c0e740158356 0x5dc0f380331686 0xae408e85950efe)) (q (w 0x98c32f804103ca 0xc08880fb0b12 0x1a01fc3db002a 0x106512810302a2) (w 0x23bc08c80650d41 0xb5c1ae813f1122 0xc2c08884a5019a 0xe5c0514045930e))) (q (q (w 0xcc540879702ee 0x261c0228113022a 0x44421f830b1132 0x154020803e80ab) (w 0xfe00a800301f6 0x1cbc081809d1075 0x4c0028011010e 0x14bc4aa40418b12)) (q (w 0x1e5c0e8816102a6 0x7c16381e70066 0x125202bc1110d5e 0x2a043cb84ad0ec6) (w 0x18600280110066 0x1840f0896d0015 0x19a402080c301f6 0x162400980050022))))) (q (q (q (q (w 0x2e02080fb00ae 0x70412a810d1769 0x197a005c0fb0016 0x1974076866701c6) (w 0x15c0e040618cd6 0x2c21a8ac301f6 0x5fc03081f10082 0xc00980050022)) (q (w 0xfc33480150b12 0x1ac15181728017 0x11341fa83ef01e6 0x6b403b80090d32) (w 0x176406685b9077a 0x46c04584b30d2e 0x4f4244801f022e 0x4408880fb05e6))) (q (q (w 0x560058003000a 0x162400981b50875 0xac11c80050022 0x2c001801505e6) (w 0x14fc00387ea8017 0xfe00386c4802b 0x682020c52511e9 0x1f9a02bc00b0362)) (q (w 0x4dc0bb406187be 0x1840d1801f000e 0x2c001805702a2 0x87c20940078666) (w 0x54c12681ff0566 0x79c0e8879702c2 0x452030c42d0066 0x2bc0308119001a)))) (q (q (q (w 0x2c078400d8162 0xfe023803e80cb 0x19401f842d0019 0x1408880fb000e) (w 0x2d2003c00b0006 0x7bc121823b00d6 0x240aa81c3034e 0xc2427f82cb13fa)) (q (w 0x15c1994009885a 0x140c0318106801b 0x16640b080f70566 0x7c0d581e7040a) (w 0x4f424489af022e 0x444003800d0dc2 0x1e0058003000a 0x1624009893d10b5))) (q (q (w 0x652006c003002a 0x117c21680870012 0x4408883df026e 0x16542c48013000a) (w 0x3ec32f81e5023a 0x1c005800d0006 0x199c25a83328013 0x2600380090356)) (q (w 0x3600389570079 0x18432e802b0481 0x19b4006842d0d92 0x197c08e85950012) (w 0x2c0018111000e 0x1e02080730007 0xfd41cf82790021 0xc2c44883f106ca)))))) (q (q (q (q (q (w 0x1f7c39481050e0e 0x3ec2c486c30c96 0x2605c80070006 0x4142588029029d) (w 0x2600180c30012 0xc2c22181f1084d 0x1c240cf83a68017 0x11140e9805f130e)) (q (w 0x4b4383830b06f6 0x2cc383800b03ea 0x1c22005c5890006 0xfec0c8877706b2) (w 0x9b2006c4b10dd6 0x7c42218093110a 0x1c00485890166 0x4a201ec003020a))) (q (q (w 0x53c01e8707001a 0x240828b590016 0xeca004c0070006 0xdec29b807f12ea) (w 0x23bc13387328017 0x2bf40c482cd04b2 0x10d442b8b0703f2 0x3600180dd06f6)) (q (w 0x7e45d4809b04b1 0x21c001801110ae 0x27ec3be800d0022 0x26c44f8126801b) (w 0x190c00086530022 0x1484293800d0c8a 0x1c2c48009001b 0x16240068003017e)))) (q (q (q (w 0x216c0094009800e 0x80a006c0090b12 0x7c383803d8066 0x140038003001a) (w 0x2dc00180bf0012 0x2a4c386403f8006 0xef42e8805b0696 0x79c01981d103ea)) (q (w 0x7c383870f029e 0x440018111001a 0x3601f8009000a 0xc0068b5910b5) (w 0x362c480090026 0xf41de823f0719 0x3ec1d581f90d7a 0x4c0028011010e))) (q (q (w 0xf64fd80030b12 0x1df201fc00310ad 0x8c14c80418406 0x3ec01f815b02f2) (w 0x1400880870006 0x6ac29b85890026 0x34293851b007a 0xc5c003c0070012)) (q (w 0x10d400540098006 0x1eca005c77d01ba 0xdec2f48067033e 0xc2c04d8011056e) (w 0x19ac32f85a70efa 0x22006c0070012 0x4400580238b4e 0x11dc2c4863b010e))))) (q (q (q (q (w 0x19ac00186630cce 0x1df2005c0070012 0x3432c865f0312 0xc4201ec0070012) (w 0x8c01e8011174a 0x197c00686590016 0x1c00186630cce 0x1f3a005c009127a)) (q (w 0x102006c77d149a 0x165400280030066 0x24003865f023a 0x6ac0ad800c8047) (w 0x199c23b85370046 0x18ec33580030cc6 0x24003800b0b12 0x345d48658801b))) (q (q (w 0x21c33580030cc6 0x162431d80050022 0x24f4003865f0016 0x261c08440038012) (w 0x1df449e800781a6 0x1f9a004c003071e 0x284226400b88e2 0x3644c83f5056a)) (q (w 0x182418584b10c0a 0x183c2c5860d0f8a 0x2408280030bfe 0x8c003800a8047) (w 0x1812011c009020a 0x12c41da83bd01de 0x18243078819089a 0xc2ff858b0c1a)))) (q (q (q (w 0x8e0118009020a 0x8c00480250209 0x162400189e28013 0x9612086548047) (w 0xbca019c0030155 0x73201ec0090e0e 0x42a01fc0030b92 0x1e9c06980290f76)) (q (w 0x28dc0c389008083 0x6ac3d380290082 0xfc17981a5135e 0x5fc01ec03d0012) (w 0x1a6440d86968083 0x1c411984b3040a 0x73402082390056 0xc004803d0cd2))) (q (q (w 0xef40cb83e28057 0x440a38929057e 0x3e4004803d0056 0xae01e86690012) (w 0x1d6a01ec3c30309 0xbbc0828bc10312 0xc26d86090bf2 0xac00485ff0c1a)) (q (w 0xdec07340418006 0xd3c502883f0eb6 0x1df40fc8b0710ae 0x104015800904b2) (w 0x11e08289fb020a 0x11c22f84870211 0x42023c0410056 0x96c1b880a501be))))))) (q (q (q (q (q (q (w 0x24383813d0292 0xae01580470082 0xac49e80090679 0x26001858913c6) (w 0x1832015c00b0209 0xcc2588605001a 0x18242ff830b0c1e 0x4d4200400d8006)) (q (w 0x273c306810d089a 0x342fe80330c1e 0xc2fa85ff0c12 0xc94454400d8012) (w 0xc2c3e78495138a 0x19ac202844c8067 0x2262020c6670cda 0x11e185803509aa))) (q (q (w 0x3409882f30816 0x5140b140578012 0x17e51b814480b7 0x1c52020cbe50081) (w 0x514030c3b51476 0x17e0bf805f0962 0x1bdc37c881b0d6d 0x5fc102804100be)) (q (w 0x4ac098812f00ae 0xd22020c009001a 0x1b1c09886cd008e 0x1abc27786cc808f) (w 0x197c2ef81f1008e 0x24006812b0082 0x14740018376801b 0x2f941d34041801a)))) (q (q (q (w 0x1c2023c6670b2a 0x3402481a9095e 0xfe01f800d8082 0x1065f080e50e2d) (w 0x14443b6824b0b99 0x6d410280411202 0x4bc2d382eb05e6 0x34004803f0256)) (q (w 0xfc09e817c807f 0x9142a3400d801a 0x17ac1fe8910807f 0xaf2020c5ad0bc6) (w 0xc3048605071e 0x7e4502883e80af 0x1d4a02fc10510ae 0x171c2f386f90e2e))) (q (q (w 0x15c097812b00be 0x29d4190405f8012 0x20fc4a38033079a 0x4c4082877d03f2) (w 0x17c4f2842d025e 0x17e001800d0012 0x12c402083e50dd5 0x1be438b85f08083)) (q (w 0x1cb402040638bce 0x1512020c0630962 0x6ac22f86c909f2 0x1be2031c42d096a) (w 0x18e102806307ca 0x15940198a3700b5 0x10421680630f0e 0x162c09781310256))))) (q (q (q (q (w 0x34004800300be 0x6ac22f84f88067 0x9845ac813d096a 0xc01985ff0d8e) (w 0xc1ea8033801a 0x41429280468083 0x24020812f0262 0x29a020c0330092)) (q (w 0x544097812b151e 0x10425784890b16 0x12400680090006 0x26019814b0066) (w 0x28da006c2350b99 0x64c0d5403380c2 0xee0dc803a8083 0x1c3a023c1d10355))) (q (q (w 0x78c0d5405b8372 0xbe01781aa80bf 0x6aa01ac0350355 0x6e43f3406182c2) (w 0x19643e81aa80c7 0x6aa037c9250355 0x292c0d54071916e 0x1fe0dc857080ef)) (q (w 0x6aa04ccb3b0355 0x25340d5409f94de 0x28e08781aa8143 0x6aa052c6b90355) (w 0x89c0d540a78366 0x2be0af81aa8157 0x6aa058c3e90355 0x1cc40d540b38562)))) (q (q (q (w 0x10e02181aa816b 0x6aa05bcb470355 0x50c0d540938126 0x15602a81aa817f) (w 0x4200ac1b90029 0x44400b40c1800a 0xcca061c0570012 0x444061805b000e)) (q (w 0x1a3a061c0570012 0x4443d340cd8396 0x7e4115883e81a7 0x28c0ad80d3044a) (w 0x30c02b80090182 0x20fc09289468147 0x4443d3822511ce 0x215c06686e481a7))) (q (q (w 0x28c06940cd8d86 0x33406180570012 0x30c38383330186 0x28c00b82c28147) (w 0x15e004811100ae 0x30e25d8bb30209 0x2a60548a6902d1 0x28c02480c300ad)) (q (w 0x2894174805480af 0xc8c30480490606 0x72c2fc40558c12 0x113408240a38c12) (w 0x12bc12040c38606 0x1542fe88190186 0x183c1c783bd0146 0xc2ff86090c1a)))))) (q (q (q (q (q (w 0xe02b80090182 0x72c02ac5a7038d 0x28e33380070cb2 0x44405182d90091) (w 0x197c004800300ae 0x2a2051c66d0cce 0x1df40e5865902e2 0x44432f86670146)) (q (w 0xaa051c0030012 0x240888007127a 0xe437c402b8006 0x21a40e286028073) (w 0x324084803900d2 0xe400787ba8073 0x44449387a70052 0x1e9c51b822e8073))) (q (q (w 0xe4102807d080a 0x12407c80050222 0x15c004804900aa 0x5b201cc02b0006) (w 0xae01580390902 0x1734216808500d9 0x117c514400d801a 0x81409182190b56)) (q (w 0x1bfc35e800d14d2 0x30400180570222 0xe62006c02b0012 0x42403c806902fe) (w 0x4443a180c50062 0x24015800300ae 0xe6210859a8063 0xe451480b90ddd)))) (q (q (q (w 0xc41028123050a 0x15c0048111001a 0x66c01580a30006 0xc0048111002e) (w 0x4440248017060a 0xac3be80030012 0x5e0158332801b 0xc00481110016)) (q (w 0x1d0a005c00d0902 0x5c4d7801f005e 0x2c00180090222 0x8c005802b05da) (w 0x2604b85548007 0x862005c045112d 0x18c082400d896a 0x8e1bd80da802f))) (q (q (w 0x29a012c0250c85 0x13b2015c0030886 0xa017c0030616 0xac06b8031814a) (w 0x6e00d802b8006 0xc43c81170141 0x1160fd80028073 0xa02ac2870005)) (q (w 0x81c00140418082 0x1b606b800280af 0xa03cc0cf0005 0x9cc001409781aa) (w 0x28e06880028143 0xa052c28b0005 0x9dc00140a98196 0x31613d80028187))))) (q (q (q (q (w 0xa025c04b0005 0x1ea400140c984e2 0x33648180028197 0xa067c9f10005) (w 0x153c00140d185f2 0x35656b800281a7 0xa06bc9d30005 0x1bc00140db8a02)) (q (w 0x37e3e9800280df 0xa071c2970005 0xa3400140e595ce 0x3a618c800281cf) (w 0xa047c08f0005 0x161c00140eb8bc2 0x3be242800281db 0xa03fc07f0005))) (q (q (w 0x27c00140998132 0x3c61eb8002813f 0xa01bc0370005 0x1aa400140f383fa) (w 0x29e053800281eb 0xa055c0ab0005 0xce400140f790d6 0x3ee541800281f3)) (q (w 0xa057c0af0005 0x287c00141038f62 0x2c60588002820f 0xa059c0b30005) (w 0x2d4001410b90ca 0x4361478002816b 0xa021c0430005 0x1940a94003817e)))) (q (q (q (w 0x41402b835a80cb 0x6c015c02b0e56 0x2fe06c80388037 0x29c00d872b02fd) (w 0x1d1403940a78886 0x34406cc01b0082 0x3b410240d1814e 0x1f0438440ed80be)) (q (w 0x2a40948a8f020a 0x6c07a809300ca 0x1cc06880d9014e 0x2f3454787c080cb) (w 0x2ac5a680190152 0x6c06880650e8a 0x81405280d28033 0x6606c8019017e))) (q (q (w 0x64383801b02fd 0xc1c547805080cb 0x34400d800300ce 0x6c0ba80650032) (w 0x2c3a001c0190e0e 0x46c07a898101da 0x23dc020806f0126 0x2fc11286690e8a)) (q (w 0xe00d80190006 0x663578b59009d 0x1ba001c01b0006 0xd405a404f8886) (w 0x2c4038404f809e 0x14411b817e80a3 0x6e001801b009e 0x28c018402b8056))))))))) (q (q (q (q (q (q (q (w 0x14400dc01b0006 0x6c07080030056 0x162400d802b0e8a 0x6e1d281048007) (w 0x122015c09f0619 0x22c04f802b095e 0x66404481048057 0x10fc2b2801106b6)) (q (w 0x3c41024031813e 0xc2027c199017e 0xaaa015c0030056 0x119a018c0e90702) (w 0x28ec42f837f10fe 0x2bc01887ed023e 0x3c41538077008e 0x30c04f819901e6))) (q (q (w 0xc04f804f01f2 0xc32015c04b0056 0x31404f802b0912 0x13e02081a88057) (w 0x27425780291091 0x13c1cd81990092 0x10fc00185650022 0x10428e833d0082)) (q (w 0xae01580570053 0x3ec01bc03702a5 0xac027c003016e 0x14605b80e28057) (w 0x1960cc87ed059d 0x41405d85910e5d 0x1b40154067840a 0x4403282d080df)))) (q (q (q (w 0x324075806d136a 0x10401580a106b6 0xc32032c0030052 0x10c020802b0142) (w 0x662021c02900ca 0x10c07582050072 0xac02080c90052 0xc02880988053)) (q (w 0x2a403340398052 0x2e400185650022 0xe428e843f0056 0xe428e833d00de) (w 0x2dc07a80368057 0x1624014802b0006 0xd4414801a8053 0x18402f80470092))) (q (q (w 0xc020804b02a6 0x3ca00dc04f0052 0xc00d814d0166 0xe01480a30052) (w 0x131c302401b80a6 0xfec01e89768053 0xd8c27081c28057 0x195458c815b010e)) (q (w 0xa844db8a250dd6 0xc00d86690a2a 0x145401440358886 0xf1400180350c1e) (w 0x5c00140298006 0x15cc189826e806b 0x31a01bc4911416 0x282a01cc003135e))))) (q (q (q (q (w 0x2ae434c862901fa 0x26bc01c81050a2a 0x112c08240398006 0x26c366403d8c1e) (w 0x1ab428e86691576 0xa020c2a10a2a 0x412021c041063a 0x3fc1e740478082)) (q (w 0x12651d86c7076a 0x12e37b809b0d8d 0x12c35b802b0d8d 0x1bdc29680490022) (w 0x120402384b50daa 0x5c02180410006 0xa401c80410006 0x145442d40178b12))) (q (q (w 0x43402287788053 0x173407b80a5111e 0x45c08e82050b56 0x145400b86cd0236) (w 0x5fc00189af020a 0x26bc0d48003135e 0x12d4014402b8006 0x4c00184e91456)) (q (w 0x5a009c0170b12 0x10fc1bc400b8016 0x41c25282d70016 0xc0098079014a) (w 0xac2c480170222 0x16c51281a88017 0xac001800b0886 0x70400684e88017)))) (q (q (q (w 0x4e005817e801b 0x171c44780e717bd 0x1b1c086800f003e 0x29400984b5002a) (w 0x2c00b8003001a 0x1824197860e8017 0x1d42005c0030016 0x1eaa006c0030076)) (q (w 0x3e00580030076 0x2c6432a8bf71555 0x4428a867f0d9a 0xec06b4013820a) (w 0x28dc1c44017811e 0x4c406f401f8022 0x172007c00b001e 0xb741b089171106))) (q (q (w 0x8420881eb0582 0x22f43ab80cd02a6 0x354035806900aa 0x3bc06781310212) (w 0x1b32010c003002e 0x1e6c4804027804e 0x296c43182fd004e 0xec06187cd04fa)) (q (w 0x3bc4d78021001a 0x5c0078a37003e 0x36001800b0b12 0xc44585890025) (w 0xc00b800f001a 0x2c051817b0016 0x3e185810a801b 0x392009c1311451)))))) (q (q (q (q (q (w 0x1e18580070552 0x1c001819b02fd 0xd2003c00b001a 0x172a003c0070a3a) (w 0x1e6c36585eb0ea6 0x296c00f8a3700fa 0x35400b806b04fa 0x142c4800301de)) (q (w 0x1c088800b0212 0x3bc03a8156800b 0x2c0028013000e 0xb52002c00b0146) (w 0xc3eb88050312 0x2d9c3254007800a 0x22005c6450b66 0x10b407c4009812e))) (q (q (w 0x254361400d800a 0x4e00185bf0d96 0x1fa00bc005005d 0x7e0028003012e) (w 0x1e3c4c0809503ed 0x2604402822a8043 0x4ec361402783ee 0xa600186050d1e)) (q (w 0xae2dc83930b7d 0x10b44f2842304d5 0x24040158347000a 0xdc4008831f146e) (w 0x16e201cc589000a 0xfa01dc5bf0276 0xdc0a0804d03ae 0xc016800711fe)))) (q (q (q (w 0x11dc38986970102 0x222c11284610892 0x10d401d800302b6 0x16241bd802901ba) (w 0x4a400180391116 0x92c14f4007800a 0x204112880503ee 0x222c00380bd0006)) (q (w 0x1e2c480390006 0x18143068a050bfd 0x4a401c80070b5e 0x40124007800a) (w 0x222c2c48005000e 0x18fa003c0030072 0x14ac403400b8016 0x1bac36186e9059e))) (q (q (w 0x8ac34b402586da 0x222c082802516ba 0x2ea42df40258006 0x942dc85cb0b86) (w 0x20c2d740258b12 0x2c2f94025804a 0x4418f8a37004a 0x1e01c8589000e)) (q (w 0x2e3a2802316f9 0x1092011c3830449 0x145cb81290016 0x2402005c003005a) (w 0x28dc212802b00f6 0x1624001800b063e 0x2e5c00e8005000e 0x1092005c003000e))))) (q (q (q (q (w 0x2c31f801d9186 0x252c00180070b12 0x2e0018007172e 0x8c41ad82ff06a1) (w 0xc003801d044a 0x1c01185890016 0x1c5cb894b0016 0x20419b40078006)) (q (w 0xd411883510496 0x18c01e8005001a 0x203a005c003001a 0x403c8011063e) (w 0xe443a986430ba6 0x2c32286550b66 0x162400284570066 0x28144c0400b800e))) (q (q (w 0x27ec007878f03ee 0x1400381290016 0x110406e8744801f 0x3e0058005001e) (w 0xc0138017000d 0x3c2c480110016 0xd440f7895a803b 0x4400e823106b6)) (q (w 0xbc47b400f801e 0x1c002800f1772 0x3c005801a801f 0x40c68010801f) (w 0x1446185190c86 0x3c32a8653000e 0x192c25f81050b12 0x1624001800b001e)))) (q (q (q (w 0x26045028b7e8003 0x245a6878f03ee 0x1e000800d000a 0x21428481ef0385) (w 0x124c02b81028013 0x1404b80f30012 0x40400180ad02b6 0x440068001012e)) (q (w 0x16b2004c007146e 0x242e685cb0272 0x4003801101de 0x1c008800d0026) (w 0x1c0088021002e 0x1e1d28003001a 0x1400182e90251 0x162400087ad000e))) (q (q (w 0x1e02b80f68003 0x2ee45be811b06a1 0x46c4c04009820a 0x16c0ce810511ee) (w 0x14001800d000e 0x408985890182 0x1c00a8008800f 0x8ea003c0010006)) (q (w 0x42402b806b019a 0x2f2004c111012e 0x81402d819d0242 0x2407780c10006) (w 0x142c48001000e 0x7c0034009801a 0xc00a81750012 0x36a000c0010012))))))) (q (q (q (w 0x1b400280570062 0x2609780ca800f 0x1c00687450069 0x107c0cf87408017) (w 0x402b837f011a 0x2c3c781f7000a 0x41400380050252 0x244005800300b6)) (q (w 0x1c005800300b6 0x7dc2ab8b4c801b 0xc02d878f100a 0xef40c1400f8b12) (w 0x1c005800f0836 0x3e2006c00d0022 0x1fb40068435000a 0x2e003800b0032))) (q (w 0x1402b80a901e1 0x162005c00b000b 0xc25a8091022e 0x1c00584e9040a) (w 0x8009000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h67 h69 h73 h95 h96 h126 h128 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u73 Z1273 73),Z2341,Z3973⟩,⟨Z518,Z1508,Z2700,(R Z4099 u124 124)⟩,⟨Z755,Z1874,(R (R Z3012 u124 124) u126 126),Z755⟩,⟨(R u82 Z1010 82),(R u73 Z2109 73),Z3823,(R u82 Z1010 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1334 82),(R u63 Z2399 63),Z4020⟩,⟨Z594,(R u63 Z1573 63),Z2767,Z4117⟩,⟨Z790,(R u98 Z1938 98),(R u63 Z3137 63),Z790⟩,⟨(R u18 Z1089 18),(R (R Z2191 u59 59) u171 171),Z3912,(R u18 Z1089 18)⟩⟩,⟨⟨Z380,(R (R Z1393 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z4039⟩,⟨Z632,(R u98 Z1736 98),(R u63 Z2826 63),(R Z4134 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,(R u63 Z3246 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1154 u151 151),Z2233,Z3933,(R Z1154 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z1444 u124 124),(R (R Z2616 u59 59) u179 179),Z4058⟩,⟨Z703,(R (R Z1796 u67 67) u97 97),Z2931,(R Z4152 u126 126)⟩,⟨Z950,(R (R Z2058 u112 112) u120 120),Z3633,Z950⟩,⟨Z1211,(R Z2299 u173 173),Z3954,Z1211⟩⟩⟩,⟨⟨⟨Z185,(R Z1283 u81 81),Z2364,(R Z3977 u120 120)⟩,⟨(R u73 Z539 73),(R u96 Z1528 96),(R Z2722 u181 181),(R Z4105 u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),Z1886,Z3086,(R (R Z773 u95 95) u111 111)⟩,⟨Z1038,(R u34 Z2134 34),Z3868,Z1038⟩⟩,⟨⟨Z315,(R (R Z1363 u59 59) u155 155),Z2446,(R Z4025 u112 112)⟩,⟨Z607,(R u128 (R u96 Z1648 96) 128),Z2778,Z4121⟩,⟨Z805,(R u98 Z1948 98),Z3182,Z805⟩,⟨(R u82 Z1108 82),Z2198,(R Z3916 u124 124),(R u82 Z1108 82)⟩⟩,⟨⟨Z386,Z1403,(R u34 (R u18 Z2557 18) 34),Z4043⟩,⟨Z648,(R u98 Z1742 98),Z2865,(R Z4138 u112 112)⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3488,(R u82 Z907 82)⟩,⟨Z1161,Z2240,Z3937,Z1161⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1470 u157 157),Z2636,Z4062⟩,⟨Z714,(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),(R Z4156 u124 124)⟩,⟨(R (R Z966 u67 67) u81 81),Z2067,Z3641,(R (R Z966 u67 67) u81 81)⟩,⟨(R u96 Z1222 96),Z2320,Z3958,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u18 Z1303 18),(R (R Z2381 u112 112) u126 126),Z3983⟩,⟨Z545,(R u96 Z1538 96),Z2736,Z4109⟩,⟨Z777,(R (R Z1903 u69 69) u97 97),(R (R (R Z3094 u59 59) u64 64) u188 188),Z777⟩,⟨Z1058,(R u98 Z2154 98),Z3900,Z1058⟩⟩,⟨⟨Z335,Z1369,(R (R Z2460 u64 64) u176 176),Z4029⟩,⟨Z614,(R u128 (R u96 Z1652 96) 128),(R u63 Z2811 63),Z4126⟩,⟨(R u96 Z811 96),Z1961,(R (R Z3199 u64 64) u190 190),(R u96 Z811 96)⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3922,(R u82 Z1115 82)⟩⟩,⟨⟨Z399,(R Z1420 u32 32),(R u98 (R u82 Z2583 82) 98),Z4047⟩,⟨(R u73 Z656 73),Z1763,Z2878,Z4143⟩,⟨(R u82 Z914 82),Z2020,Z3500,(R u82 Z914 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2253,Z3943,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1481,(R (R Z2645 u119 119) u123 123),Z4081⟩,⟨Z719,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125),(R Z4160 u124 124)⟩,⟨(R u18 Z981 18),Z2093,Z3697,(R u18 Z981 18)⟩,⟨Z1248,(R (R Z2326 u111 111) u125 125),Z3963,Z1248⟩⟩⟩,⟨⟨⟨Z288,(R u82 Z1323 82),(R u63 Z2392 63),Z4002⟩,⟨(R u73 Z554 73),(R u63 Z1568 63),(R (R Z2750 u119 119) u125 125),(R Z4113 u126 126)⟩,⟨Z782,(R u34 Z1922 34),(R u63 Z3127 63),Z782⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2163 98),Z3907,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1388 u95 95),Z2511,(R Z4033 u126 126)⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R u63 Z2820 63),Z4130⟩,⟨(R u96 Z820 96),(R Z1982 u167 167),(R u63 Z3239 63),(R u96 Z820 96)⟩,⟨Z1129,Z2226,Z3928,Z1129⟩⟩,⟨⟨Z403,(R u96 Z1426 96),Z2600,Z4053⟩,⟨Z671,Z1780,(R (R Z2884 u64 64) u184 184),Z4147⟩,⟨Z934,Z2031,Z3582,Z934⟩,⟨Z1189,(R (R Z2275 u112 112) u124 124),Z3949,Z1189⟩⟩,⟨⟨(R u73 Z491 73),(R (R Z1497 u95 95) u125 125),Z2664,Z4091⟩,⟨Z723,(R u98 Z1840 98),Z2978,(R (R Z4164 u120 120) u126 126)⟩,⟨(R u82 Z1000 82),(R u73 Z2100 73),Z3774,(R u82 Z1000 82)⟩,⟨Z1265,Z2331,Z3969,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1274,Z2343,Z3974⟩,⟨Z519,Z1509,Z2704,(R Z4101 u126 126)⟩,⟨Z761,Z1877,(R (R Z3013 u124 124) u126 126),Z761⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3848,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,Z1337,(R u63 Z2401 63),Z4022⟩,⟨Z599,(R u128 (R u96 Z1645 96) 128),Z2768,Z4118⟩,⟨Z792,(R u98 Z1942 98),(R u63 Z3138 63),Z792⟩,⟨(R u18 Z1094 18),(R (R Z2193 u59 59) u171 171),Z3913,(R u18 Z1094 18)⟩⟩,⟨⟨Z382,Z1394,(R (R Z2538 u81 81) u97 97),Z4040⟩,⟨Z634,(R u98 Z1737 98),Z2860,(R Z4135 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1155 u151 151),Z2235,Z3934,(R Z1155 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1447,(R (R Z2619 u59 59) u179 179),Z4059⟩,⟨Z705,(R u34 Z1800 34),(R (R Z2934 u59 59) u185 185),Z4153⟩,⟨Z952,(R (R Z2063 u112 112) u120 120),Z3635,Z952⟩,⟨(R u96 Z1213 96),(R Z2300 u173 173),Z3955,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨Z187,Z1288,(R (R Z2376 u112 112) u126 126),Z3978⟩,⟨(R u73 Z541 73),(R u96 Z1529 96),(R Z2724 u181 181),Z4106⟩,⟨(R (R Z774 u95 95) u111 111),Z1892,Z3087,(R (R Z774 u95 95) u111 111)⟩,⟨Z1048,(R u98 Z2145 98),Z3895,Z1048⟩⟩,⟨⟨Z318,(R (R Z1364 u59 59) u155 155),(R (R Z2456 u64 64) u176 176),Z4026⟩,⟨Z611,(R u96 Z1649 96),Z2789,(R Z4122 u124 124)⟩,⟨(R u96 Z806 96),(R u98 Z1949 98),Z3183,(R u96 Z806 96)⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),(R Z3917 u126 126),(R u82 Z1109 82)⟩⟩,⟨⟨Z391,Z1404,(R u34 (R u18 Z2560 18) 34),Z4044⟩,⟨(R u73 Z650 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2866,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z909 82),Z2011,Z3489,(R u82 Z909 82)⟩,⟨Z1167,Z2241,(R Z3938 u124 124),Z1167⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1471 u157 157),(R (R Z2641 u119 119) u123 123),(R Z4063 u124 124)⟩,⟨Z715,(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),(R Z4157 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),Z2076,Z3644,(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1225 96),(R (R Z2323 u111 111) u125 125),(R Z3959 u124 124),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u18 Z1306 18),(R u63 Z2385 63),Z3993⟩,⟨Z548,(R u96 Z1540 96),Z2745,(R Z4110 u120 120)⟩,⟨Z778,(R u34 Z1910 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z778⟩,⟨Z1064,(R u98 Z2157 98),Z3901,Z1064⟩⟩,⟨⟨Z336,Z1370,(R (R Z2461 u64 64) u176 176),(R Z4030 u120 120)⟩,⟨Z615,(R u96 (R Z1653 u95 95) 96),(R u63 Z2814 63),Z4127⟩,⟨Z814,Z1964,(R (R Z3200 u64 64) u190 190),Z814⟩,⟨(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3923,(R u82 Z1120 82)⟩⟩,⟨⟨Z400,(R u96 Z1421 96),(R u98 (R u82 Z2586 82) 98),(R Z4048 u124 124)⟩,⟨(R u73 Z657 73),Z1768,(R (R Z2880 u64 64) u184 184),Z4144⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2021,Z3505,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2258,Z3944,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z455 73),Z1490,(R (R Z2646 u119 119) u123 123),Z4083⟩,⟨Z720,(R u98 Z1836 98),Z2965,(R Z4161 u126 126)⟩,⟨(R u82 Z997 82),(R u73 Z2094 73),Z3756,(R u82 Z997 82)⟩,⟨(R Z1260 u9 9),(R (R Z2328 u111 111) u125 125),Z3964,(R Z1260 u9 9)⟩⟩⟩,⟨⟨⟨Z289,(R u82 Z1325 82),(R u63 Z2394 63),Z4007⟩,⟨Z557,(R u63 Z1569 63),(R (R Z2752 u119 119) u125 125),Z4114⟩,⟨Z784,(R u98 Z1932 98),(R u63 Z3128 63),Z784⟩,⟨Z1076,Z2166,Z3908,Z1076⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1389 u95 95) u123 123),Z2512,Z4034⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R u63 Z2821 63),(R Z4131 u124 124)⟩,⟨(R Z825 u112 112),(R Z1983 u167 167),(R u63 Z3240 63),(R Z825 u112 112)⟩,⟨Z1142,Z2228,Z3929,Z1142⟩⟩,⟨⟨Z404,Z1428,Z2606,Z4054⟩,⟨(R Z694 u142 142),Z1789,(R (R Z2885 u64 64) u184 184),Z4148⟩,⟨Z935,Z2034,Z3585,Z935⟩,⟨Z1192,Z2276,Z3950,Z1192⟩⟩,⟨⟨Z497,(R (R Z1499 u95 95) u125 125),Z2665,Z4093⟩,⟨Z724,(R u98 Z1841 98),Z2989,(R Z4165 u124 124)⟩,⟨(R u82 Z1007 82),Z2102,Z3799,(R u82 Z1007 82)⟩,⟨(R u73 Z1267 73),Z2332,Z3970,(R u73 Z1267 73)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u73 Z1277 73),Z2345,Z3975⟩,⟨Z522,Z1510,Z2712,Z4103⟩,⟨(R Z771 u95 95),Z1880,(R (R Z3017 u124 124) u126 126),(R Z771 u95 95)⟩,⟨(R u82 Z1012 82),(R u34 Z2128 34),Z3854,(R u82 Z1012 82)⟩⟩,⟨⟨Z308,Z1341,(R u63 Z2402 63),Z4023⟩,⟨Z601,(R u96 Z1646 96),Z2773,Z4119⟩,⟨Z795,(R u98 Z1943 98),(R u63 Z3139 63),Z795⟩,⟨(R u82 Z1103 82),(R (R Z2195 u59 59) u171 171),(R Z3914 u120 120),(R u82 Z1103 82)⟩⟩,⟨⟨Z383,Z1397,(R (R Z2539 u81 81) u97 97),(R Z4041 u112 112)⟩,⟨(R u73 Z645 73),(R u98 Z1739 98),Z2862,(R Z4136 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),Z3327,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1156,Z2236,Z3935,Z1156⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1465,(R (R Z2620 u59 59) u179 179),Z4060⟩,⟨Z706,(R u34 Z1801 34),(R (R Z2935 u59 59) u185 185),(R Z4154 u120 120)⟩,⟨Z961,Z2064,Z3637,Z961⟩,⟨Z1214,(R Z2302 u173 173),Z3956,Z1214⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1297 18),(R (R Z2378 u112 112) u126 126),(R Z3979 u124 124)⟩,⟨(R u73 Z542 73),Z1532,(R Z2726 u181 181),Z4107⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1900 u69 69) u97 97),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R Z775 u95 95) u111 111)⟩,⟨Z1051,(R u98 Z2148 98),Z3896,Z1051⟩⟩,⟨⟨Z320,(R (R Z1366 u59 59) u155 155),(R (R Z2458 u64 64) u176 176),Z4027⟩,⟨Z612,(R u128 (R u96 Z1650 96) 128),(R (R Z2805 u120 120) u126 126),(R Z4123 u126 126)⟩,⟨Z808,(R u98 Z1950 98),Z3194,Z808⟩,⟨(R u82 Z1113 82),(R Z2218 u111 111),Z3918,(R u82 Z1113 82)⟩⟩,⟨⟨Z395,Z1410,(R u34 (R u18 Z2561 18) 34),Z4045⟩,⟨(R u73 Z651 73),Z1746,Z2871,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u82 Z910 82),Z2013,Z3495,(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2242,(R Z3939 u126 126),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1473 u157 157),(R (R Z2642 u119 119) u123 123),(R Z4064 u126 126)⟩,⟨Z717,(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),(R Z4158 u120 120)⟩,⟨Z970,(R Z2089 u9 9),Z3661,Z970⟩,⟨(R Z1231 u120 120),(R Z2324 u111 111),(R Z3960 u126 126),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨Z247,(R u82 Z1316 82),(R u63 Z2388 63),Z3995⟩,⟨(R u73 Z550 73),(R Z1551 u126 126),(R (R Z2747 u119 119) u125 125),Z4111⟩,⟨Z779,(R u34 Z1916 34),(R u63 Z3125 63),Z779⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2160 98),Z3902,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z346,Z1375,Z2488,Z4031⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),(R u63 Z2815 63),Z4128⟩,⟨(R u96 Z815 96),Z1970,(R (R Z3201 u64 64) u190 190),(R u96 Z815 96)⟩,⟨(R u82 Z1121 82),Z2223,Z3924,(R u82 Z1121 82)⟩⟩,⟨⟨Z401,Z1423,(R u98 (R u82 Z2587 82) 98),(R Z4049 u126 126)⟩,⟨Z660,Z1777,(R (R Z2881 u64 64) u184 184),(R Z4145 u120 120)⟩,⟨Z917,Z2025,Z3525,Z917⟩,⟨Z1182,(R (R Z2270 u112 112) u124 124),Z3945,Z1182⟩⟩,⟨⟨Z459,(R (R Z1495 u95 95) u125 125),Z2647,(R Z4085 u112 112)⟩,⟨Z721,(R u98 Z1838 98),Z2966,(R Z4162 u120 120)⟩,⟨(R u82 Z998 82),Z2096,Z3765,(R u82 Z998 82)⟩,⟨Z1262,Z2329,Z3965,Z1262⟩⟩⟩,⟨⟨⟨Z293,(R u82 Z1329 82),(R u63 Z2396 63),Z4017⟩,⟨Z565,(R u63 Z1571 63),Z2753,(R Z4115 u112 112)⟩,⟨Z786,(R u98 Z1936 98),(R u63 Z3135 63),Z786⟩,⟨(R u18 Z1081 18),Z2170,(R Z3909 u112 112),(R u18 Z1081 18)⟩⟩,⟨⟨Z353,(R (R Z1390 u95 95) u123 123),Z2513,Z4036⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),(R u63 Z2823 63),(R Z4132 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u167 167),(R u63 Z3244 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1151 u151 151),Z2229,Z3930,(R Z1151 u151 151)⟩⟩,⟨⟨Z405,(R u96 Z1432 96),Z2613,Z4055⟩,⟨Z701,(R (R Z1794 u67 67) u97 97),Z2912,(R Z4149 u124 124)⟩,⟨Z940,Z2041,Z3613,Z940⟩,⟨Z1198,Z2282,Z3951,Z1198⟩⟩,⟨⟨Z498,Z1500,Z2670,(R Z4095 u120 120)⟩,⟨Z751,Z1852,Z2990,(R Z4166 u126 126)⟩,⟨(R u82 Z1008 82),(R u73 Z2103 73),Z3813,(R u82 Z1008 82)⟩,⟨Z1268,Z2333,Z3971,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R u73 Z1280 73),Z2362,Z3976⟩,⟨Z531,(R u96 Z1527 96),(R Z2721 u181 181),Z4104⟩,⟨(R Z772 u111 111),Z1881,Z3085,(R Z772 u111 111)⟩,⟨Z1023,(R u34 Z2131 34),Z3866,Z1023⟩⟩,⟨⟨Z310,Z1347,Z2440,Z4024⟩,⟨Z605,(R u128 (R u96 Z1647 96) 128),Z2776,(R Z4120 u120 120)⟩,⟨Z804,(R u98 Z1944 98),(R u63 Z3140 63),Z804⟩,⟨(R u82 Z1107 82),(R (R Z2196 u59 59) u171 171),Z3915,(R u82 Z1107 82)⟩⟩,⟨⟨Z385,Z1398,(R u34 (R u18 Z2551 18) 34),Z4042⟩,⟨Z647,(R u98 Z1740 98),Z2863,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3328,(R u82 Z906 82)⟩,⟨Z1158,Z2239,(R Z3936 u120 120),Z1158⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1469 u157 157),Z2623,(R Z4061 u120 120)⟩,⟨Z707,(R u34 Z1810 34),(R (R Z2938 u59 59) u185 185),Z4155⟩,⟨(R (R Z964 u67 67) u81 81),Z2065,Z3639,(R (R Z964 u67 67) u81 81)⟩,⟨(R u96 Z1216 96),Z2311,(R Z3957 u120 120),(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1299 18),(R (R Z2379 u112 112) u126 126),(R Z3980 u126 126)⟩,⟨Z544,Z1534,Z2732,Z4108⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1901 u69 69) u97 97),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z776 u95 95) u111 111)⟩,⟨Z1053,(R u98 Z2151 98),Z3897,Z1053⟩⟩,⟨⟨Z334,(R (R Z1367 u59 59) u155 155),(R (R Z2459 u64 64) u176 176),Z4028⟩,⟨Z613,(R u128 (R u96 Z1651 96) 128),(R u63 Z2808 63),(R Z4124 u112 112)⟩,⟨(R u96 Z809 96),Z1958,(R (R Z3198 u64 64) u190 190),(R u96 Z809 96)⟩,⟨(R u82 Z1114 82),(R (R Z2219 u111 111) u123 123),Z3919,(R u82 Z1114 82)⟩⟩,⟨⟨Z398,Z1414,(R u98 (R u82 Z2577 82) 98),(R Z4046 u120 120)⟩,⟨Z654,Z1751,Z2872,Z4142⟩,⟨(R u82 Z912 82),Z2019,Z3496,(R u82 Z912 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2243,Z3940,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1478,(R Z2643 u119 119),Z4079⟩,⟨Z718,(R u98 Z1828 98),(R Z2962 u123 123),Z4159⟩,⟨(R u18 Z972 18),Z2091,Z3691,(R u18 Z972 18)⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z3961,Z1235⟩⟩⟩,⟨⟨⟨Z287,(R u82 Z1319 82),(R u63 Z2390 63),(R Z3999 u112 112)⟩,⟨(R u73 Z551 73),(R u63 Z1566 63),(R (R Z2748 u119 119) u125 125),(R Z4112 u124 124)⟩,⟨Z781,(R u34 Z1917 34),(R u63 Z3126 63),Z781⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2161 98),Z3906,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1381,Z2499,(R Z4032 u124 124)⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),(R u63 Z2817 63),(R Z4129 u120 120)⟩,⟨(R u96 Z817 96),(R Z1979 u167 167),(R u63 Z3238 63),(R u96 Z817 96)⟩,⟨Z1126,Z2224,Z3926,Z1126⟩⟩,⟨⟨Z402,(R u96 Z1425 96),Z2594,Z4051⟩,⟨(R u73 Z663 73),Z1778,(R (R Z2883 u64 64) u184 184),(R Z4146 u120 120)⟩,⟨Z924,Z2028,Z3560,Z924⟩,⟨Z1186,(R (R Z2274 u112 112) u124 124),Z3947,Z1186⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1496 u95 95) u125 125),Z2652,Z4088⟩,⟨Z722,(R u98 Z1839 98),Z2977,(R (R Z4163 u120 120) u124 124)⟩,⟨(R u82 Z999 82),(R u73 Z2097 73),Z3773,(R u82 Z999 82)⟩,⟨(R u73 Z1264 73),Z2330,Z3967,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1332 82),(R u63 Z2398 63),Z4018⟩,⟨Z593,(R u63 Z1572 63),Z2755,Z4116⟩,⟨Z788,(R u98 Z1937 98),(R u63 Z3136 63),Z788⟩,⟨(R u18 Z1087 18),Z2183,Z3911,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z376 u136 136),(R (R Z1392 u95 95) u123 123),Z2525,Z4038⟩,⟨Z628,(R u98 Z1735 98),(R u63 Z2824 63),(R Z4133 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,(R u63 Z3245 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1153 u151 151),Z2230,(R Z3931 u112 112),(R Z1153 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u96 Z1437 96),(R (R Z2615 u59 59) u179 179),(R Z4056 u112 112)⟩,⟨Z702,(R (R Z1795 u67 67) u97 97),Z2919,(R Z4150 u124 124)⟩,⟨Z948,Z2044,Z3632,Z948⟩,⟨(R u96 Z1210 96),(R Z2297 u173 173),(R Z3952 u112 112),(R u96 Z1210 96)⟩⟩,⟨⟨Z512,Z1507,(R (R Z2699 u120 120) u124 124),Z4097⟩,⟨Z752,Z1866,Z3001,(R (R Z4167 u124 124) u126 126)⟩,⟨(R u82 Z1009 82),(R u73 Z2106 73),Z3816,(R u82 Z1009 82)⟩,⟨(R u73 Z1271 73),Z2339,(R Z3972 u112 112),(R u73 Z1271 73)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
