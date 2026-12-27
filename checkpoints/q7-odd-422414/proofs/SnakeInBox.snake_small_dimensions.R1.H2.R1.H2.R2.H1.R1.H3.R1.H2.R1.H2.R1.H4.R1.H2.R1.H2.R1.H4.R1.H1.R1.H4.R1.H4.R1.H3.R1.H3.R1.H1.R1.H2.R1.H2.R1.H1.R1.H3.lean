import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (lf 1138823) (lf 130307900334283) (lf 1138823) (lf 1138823)) (node (lf 53328528777233) (lf 105563317338136) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953526455) (lf 16107044950) (lf 12953526455) (lf 12953526455)) (lf 15906611405)) (node (node (lf 13624270987) (lf 1990771) (lf 13624270987) (lf 13624270987)) (node (lf 15503646887) (lf 786462) (lf 15503646887) (lf 15503646887)) (lf 102816283967642) (lf 16443482325)) (node (node (lf 12013723795) (lf 138555110105300) (lf 12013723795) (lf 12013723795)) (node (lf 128654538793098) (lf 11677769774) (lf 128654538793098) (lf 128654538793098)) (lf 450591) (lf 1810525)) (node (node (lf 102814874558603) (lf 139104664527037) (lf 102814874558603) (lf 102814874558603)) (node (lf 102816619585683) (lf 13087752250) (lf 102816619585683) (lf 102816619585683)) (lf 1745091) (lf 133056612294850))) (node (node (node (lf 1597579) (lf 129758144512170) (lf 1597579) (lf 1597579)) (node (lf 53330676293657) (lf 10469228572) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622839) (lf 16643981408) (lf 16711622839) (lf 16711622839)) (lf 62128917192783)) (node (node (lf 86321394720907) (lf 134156727894226) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005875298439) (lf 16241279006) (lf 127005875298439) (lf 127005875298439)) (lf 139101174472891) (lf 53332287348821)) (node (node (lf 47832447000599) (lf 66528238829624) (lf 47832447000599) (lf 47832447000599)) (node (lf 792729753094504590) (lf 136351119769646) (lf 792729753094504590) (lf 792729753094504590)) (lf 106115557105825) (lf 16980353229)) (node (node (lf 12550627467) (lf 3293509) (lf 12550627467) (lf 12550627467)) (node (lf 102266796662930) (lf 12885688384) (lf 102266796662930) (lf 102266796662930)) (lf 1630279) (lf 127558852821158))) (node (node (node (lf 10134610055) (lf 132507057873101) (lf 10134610055) (lf 10134610055)) (node (lf 106113677893777) (lf 10469687324) (lf 106113677893777) (lf 106113677893777)) (lf 136902151184537) (lf 132505178546321)) (node (node (lf 96216999387271) (lf 133605831098546) (lf 96216999387271) (lf 96216999387271)) (node (lf 1908903) (lf 100067235512366) (lf 1908903) (lf 1908903)) (lf 532539) (lf 66526426882073)) (node (node (lf 83573018345606) (lf 136905574121656) (lf 83573018345606) (lf 83573018345606)) (node (lf 96218677297294) (lf 13087719478) (lf 96218677297294) (lf 96218677297294)) (lf 106115489988768) (lf 53332488618016)) (node (node (lf 53328528793629) (lf 9663922192) (lf 53328528793629) (lf 53328528793629)) (node (lf 100617327796375) (lf 1597526) (lf 100617327796375) (lf 100617327796375)) (lf 15638012103) (lf 1908841))) (node (node (node (lf 13356032135) (lf 138554573168844) (lf 13356032135) (lf 13356032135)) (node (lf 12282355879) (lf 12885426206) (lf 12282355879) (lf 12282355879)) (lf 102816351084699) (lf 1089987672217763986)) (node (node (lf 95667176464518) (lf 139104664576213) (lf 95667176464518) (lf 95667176464518)) (node (lf 102816082649227) (lf 13087653934) (lf 102816082649227) (lf 102816082649227)) (lf 483383) (lf 119311240331416)) (node (node (lf 119307817394327) (lf 68727262249020) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607919) (lf 131953610063926) (lf 132504104607919) (lf 132504104607919)) (lf 1728707) (lf 106994141370980030466244642)) (node (node (lf 35736342749201) (lf 9664462864) (lf 35736342749201) (lf 35736342749201)) (node (lf 101167352037526) (lf 16241942642) (lf 101167352037526) (lf 101167352037526)) (lf 1053954476615417994) (lf 16712016103)))) (node (node (node (node (lf 1204359) (lf 130307900334251) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 10201251864) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288719513) (lf 16241279062) (lf 106115288719513) (lf 106115288719513)) (lf 15906480269)) (node (node (lf 11476885643) (lf 63779392733234) (lf 11476885643) (lf 11476885643)) (node (lf 15503515783) (lf 15435874334) (lf 15503515783) (lf 15503515783)) (lf 1548349) (lf 48384350765126)) (node (node (lf 14161207443) (lf 2039929) (lf 14161207443) (lf 14161207443)) (node (lf 128655344099466) (lf 126455514972206) (lf 128655344099466) (lf 128655344099466)) (lf 385055) (lf 68725987057693)) (node (node (lf 10537361547) (lf 139104597409980) (lf 10537361547) (lf 10537361547)) (node (lf 133603213631667) (lf 13087801408) (lf 133603213631667) (lf 133603213631667)) (lf 1679561) (lf 57181517660230))) (node (node (node (lf 1597587) (lf 129758144315562) (lf 1597587) (lf 1597587)) (node (lf 53330676293649) (lf 95667980976156) (lf 53330676293649) (lf 53330676293649)) (lf 136901614297241) (lf 53331750412305)) (node (node (lf 1171471) (lf 134156727894194) (lf 1171471) (lf 1171471)) (node (lf 1450151) (lf 16643981342) (lf 1450151) (lf 1450151)) (lf 139100906021021) (lf 53332287348809)) (node (node (lf 47832447049751) (lf 66527433523256) (lf 47832447049751) (lf 47832447049751)) (node (lf 96768768688294) (lf 138550143057966) (lf 96768768688294) (lf 96768768688294)) (lf 106115288670369) (lf 16980353181)) (node (node (lf 121506840682651) (lf 3318163) (lf 121506840682651) (lf 121506840682651)) (node (lf 133053390676114) (lf 126456722931776) (lf 133053390676114) (lf 133053390676114)) (lf 56630687948871) (lf 1044962122311188646))) (node (node (node (lf 11208351879) (lf 139104127639757) (lf 11208351879) (lf 11208351879)) (node (lf 106113677861009) (lf 11677319198) (lf 106113677861009) (lf 106113677861009)) (lf 16711622809) (lf 1728595)) (node (node (lf 783705509597364358) (lf 2007157) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515697) (lf 102266258800686) (lf 1515697) (lf 1515697)) (lf 532535) (lf 66526963769369)) (node (node (lf 100065759912082) (lf 136905573990584) (lf 100065759912082) (lf 100065759912082)) (node (lf 12953460911) (lf 12214452278) (lf 12953460911) (lf 12953460911)) (lf 106115221553312) (lf 53332220182560)) (node (node (lf 18144022437905) (lf 95667175669776) (lf 18144022437905) (lf 18144022437905)) (node (lf 828762948696850582) (lf 1597536) (lf 828762948696850582) (lf 828762948696850582)) (lf 14564335817) (lf 66528037642343))) (node (node (node (lf 10403029131) (lf 1974385) (lf 10403029131) (lf 10403029131)) (node (lf 11745419399) (lf 1597470) (lf 11745419399) (lf 11745419399)) (lf 103366643826858) (lf 16443416787)) (node (node (lf 114909770817679) (lf 139104933028053) (lf 114909770817679) (lf 114909770817679)) (node (lf 129205167055019) (lf 11677581358) (lf 129205167055019) (lf 129205167055019)) (lf 483375) (lf 1810587)) (node (node (lf 7969822190145161576584) (lf 68727262117948) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953460881) (lf 136351656640566) (lf 12953460881) (lf 12953460881)) (lf 1859779) (lf 133606435250403)) (node (node (lf 53328528793617) (lf 10200793112) (lf 53328528793617) (lf 53328528793617)) (node (lf 100617260679318) (lf 704590) (lf 100617260679318) (lf 100617260679318)) (lf 1679437) (lf 16712081641)))) (node (node (node (node (lf 1597575) (lf 130307900137643) (lf 1597575) (lf 1597575)) (node (lf 35736342700049) (lf 10201333784) (lf 35736342700049) (lf 35736342700049)) (node (lf 136902151184567) (lf 16643981398) (lf 136902151184567) (lf 136902151184567)) (lf 43985767284750)) (node (node (lf 13624500363) (lf 134706483716275) (lf 13624500363) (lf 13624500363)) (node (lf 100617059360903) (lf 15704342558) (lf 100617059360903) (lf 100617059360903)) (lf 68723839311901) (lf 48384350666774)) (node (node (lf 12013756563) (lf 66528238960728) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (lf 1581121) (lf 16980353237)) (node (node (lf 12550643867) (lf 139104597278908) (lf 12550643867) (lf 12550643867)) (node (lf 133602945163411) (lf 12885540928) (lf 133602945163411) (lf 133602945163411)) (lf 1745101) (lf 56631426072614))) (node (node (node (lf 106662426919046) (lf 129207784521898) (lf 106662426919046) (lf 106662426919046)) (node (lf 88521223381137) (lf 100066027552796) (lf 88521223381137) (lf 88521223381137)) (lf 12953526425) (lf 62127843434513)) (node (node (lf 43433863553039) (lf 134156727763122) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515687) (lf 16912449566) (lf 1515687) (lf 1515687)) (lf 138551150198940) (lf 66526963769431)) (node (node (lf 100615582834835) (lf 136905641238745) (lf 100615582834835) (lf 100615582834835)) (node (lf 96768768688270) (lf 102266795671606) (lf 96768768688270) (lf 96768768688270)) (lf 106115490054320) (lf 53332488683600)) (node (node (lf 1318945) (lf 3309923) (lf 1318945) (lf 1318945)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (lf 109964519030918) (lf 127558852591782))) (node (node (node (lf 11208417415) (lf 131957302051020) (lf 11208417415) (lf 11208417415)) (node (lf 88521156264080) (lf 12214255646) (lf 88521156264080) (lf 88521156264080)) (lf 1531963) (lf 16309199059)) (node (node (lf 79174434898054) (lf 68727597867123) (lf 79174434898054) (lf 79174434898054)) (node (lf 1908913) (lf 105564793733166) (lf 1908913) (lf 1908913)) (lf 532527) (lf 136903762026649)) (node (node (lf 100065759912070) (lf 136904768684216) (lf 100065759912070) (lf 100065759912070)) (node (lf 11879702673) (lf 12214517814) (lf 11879702673) (lf 11879702673)) (lf 1630403) (lf 1859683)) (node (node (lf 35736342749209) (lf 100065222246416) (lf 35736342749209) (lf 35736342749209)) (node (lf 101167352135846) (lf 15436636262) (lf 101167352135846) (lf 101167352135846)) (lf 15638143177) (lf 16175145191))) (node (node (node (lf 10403045515) (lf 132506990739632) (lf 10403045515) (lf 10403045515)) (node (lf 15503581351) (lf 639006) (lf 15503581351) (lf 15503581351)) (lf 103366643826842) (lf 14832836821)) (node (node (lf 6493974569610265067656) (lf 136355885498580) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 129205167022219) (lf 11677646894) (lf 129205167022219) (lf 129205167022219)) (lf 483359) (lf 1663131)) (node (node (lf 102814874558611) (lf 68726725247036) (lf 102814874558611) (lf 102814874558611)) (node (lf 16174817457) (lf 138550679928886) (lf 16174817457) (lf 16174817457)) (lf 11953940565911115726914) (lf 128658297348290)) (node (node (lf 53330676293663) (lf 95667712540696) (lf 53330676293663) (lf 53330676293663)) (node (lf 1515577) (lf 16107044942) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 16712016073)))) (node (node (node (node (lf 1204363) (lf 129758144512202) (lf 1204363) (lf 1204363)) (node (lf 53328528744465) (lf 136349643374616) (lf 53328528744465) (lf 53328528744465)) (node (lf 12416639129) (lf 16912449622) (lf 12416639129) (lf 12416639129)) (lf 1712209)) (node (node (lf 7453250302387237781643) (lf 134706483585203) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127005875364007) (lf 16107044894) (lf 127005875364007) (lf 127005875364007)) (lf 106115557187741) (lf 1777753)) (node (node (lf 1237015) (lf 66528238960696) (lf 1237015) (lf 1237015)) (node (lf 97318524510351) (lf 133052584837166) (lf 97318524510351) (lf 97318524510351)) (lf 106115557171361) (lf 14832803997)) (node (node (lf 12550627475) (lf 139104060407996) (lf 12550627475) (lf 12550627475)) (node (lf 133603213598867) (lf 12885606464) (lf 133603213598867) (lf 133603213598867)) (lf 116561924391106) (lf 127558852821190))) (node (node (node (lf 11208302727) (lf 68727060930667) (lf 11208302727) (lf 11208302727)) (node (lf 106113677893785) (lf 105563585773596) (lf 106113677893785) (lf 106113677893785)) (lf 16711688377) (lf 62128917192721)) (node (node (lf 96216999387275) (lf 1099011914909499570) (lf 96216999387275) (lf 96216999387275)) (node (lf 1368201) (lf 11677319203) (lf 1368201) (lf 1368201)) (lf 138551351550108) (lf 53332287348761)) (node (node (lf 100615582834823) (lf 136905574121688) (lf 100615582834823) (lf 100615582834823)) (node (lf 96768768655502) (lf 105565330604086) (lf 96768768655502) (lf 96768768655502)) (lf 106115490054304) (lf 53332488683552)) (node (node (lf 18144022470681) (lf 83572547584016) (lf 18144022470681) (lf 18144022470681)) (node (lf 101717107957911) (lf 138551351017536) (lf 101717107957911) (lf 101717107957911)) (lf 14564270279) (lf 127008761233574))) (node (node (node (lf 13355901063) (lf 138554371817676) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 12482723870) (lf 1368103) (lf 1368103)) (lf 103916399648939) (lf 14295916691)) (node (node (lf 95667176464522) (lf 136905641320661) (lf 95667176464522) (lf 95667176464522)) (node (lf 1908921) (lf 11677491246) (lf 1908921) (lf 1908921)) (lf 532511) (lf 136903761928345)) (node (node (lf 100065692762246) (lf 2072701) (lf 100065692762246) (lf 100065692762246)) (node (lf 16174686383) (lf 12214599734) (lf 16174686383) (lf 16174686383)) (lf 1663171) (lf 63229100089443)) (node (node (lf 53328528793625) (lf 105562780467216) (lf 53328528793625) (lf 53328528793625)) (node (lf 101167352135830) (lf 15705071722) (lf 101167352135830) (lf 101167352135830)) (lf 15772246155) (lf 136904835915977))) (node (node (node (lf 11476787339) (lf 132506722107568) (lf 11476787339) (lf 11476787339)) (node (lf 12282290311) (lf 704542) (lf 12282290311) (lf 12282290311)) (lf 103366643761306) (lf 16443449557)) (node (node (lf 10403111059) (lf 138554908754132) (lf 10403111059) (lf 10403111059)) (node (lf 102266259726474) (lf 11677728814) (lf 102266259726474) (lf 102266259726474)) (lf 450607) (lf 120960373571738)) (node (node (lf 10537361555) (lf 139104664527069) (lf 10537361555) (lf 10537361555)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (lf 1679555) (lf 133056343859394)) (node (node (lf 53328528777241) (lf 100065759117336) (lf 53328528777241) (lf 53328528777241)) (node (lf 66524816023577) (lf 786518) (lf 66524816023577) (lf 66524816023577)) (lf 15906513101) (lf 1925227)))))
set_option maxRecDepth 65536 in
private def p1779136 : Prog := (q (q (q (q (q (q (q (q (w 0x81a185c01f0065 0x342186c15702b6 0x29407c430f8176 0x2ec14b4311809e) (w 0x21c0e943138526 0x50414c4315831e 0x1e413c42cf859e 0x39c006407980fa)) (q (w 0xc5e05381e881cf 0xa5a18cc2f10019 0x18c006431b8272 0xb8c006405f80be) (w 0xbce179800c80c7 0xa62170c2e10019 0x32098c131027a 0x7240b3431d85a2))) (q (q (w 0xb540d682da8393 0x34c158431f85ae 0x4ce09982948643 0x46a191c0b104a9) (w 0x82a192c11d0046 0x3640a643278176 0xa4c09e82b28653 0x50c09d82968657)) (q (w 0x61414e413b8656 0xcb605381ec8657 0xa4a197c0a701a1 0xad209ac299026a) (w 0x4d609a81370286 0xad60aa815b03dd 0xa92198c2b90019 0x87a199c2a903ae)))) (q (q (q (w 0x34c06743358162 0x13407080f6866f 0x5cc0ba821e8673 0xaf40d682c882e7) (w 0x8740bf821682eb 0x38408e4217843e 0xcf611a82aa8677 0xab204bc09703c9)) (q (w 0x83c12e41e5867a 0x7c010820c84bb 0x7160e281c8867b 0x5320ccc19b0331) (w 0x2dc12941c98202 0x2d412a424f849e 0xd061198248867f 0x4821a1c0e301f5))) (q (q (w 0x5bc0b6434581c6 0xd260c781d2868f 0x8f21a5c0e30461 0x37410e4227844e) (w 0xd3e047814e869b 0x7cc125c1b30495 0xd4e091811e86a3 0x6940da804904f9)) (q (w 0x93c0d382bd02d6 0x6d616182b1046e 0xd12025c04b0349 0x7d40f44345817a) (w 0xd5e0d981ce86ab 0x78a1acc0db02a5 0x6740df435b83e2 0xd7611b819d849e))))) (q (q (q (q (w 0x73a1afc18b03a5 0xafc0ba81bf0382 0x71c038828a8383 0x70415f81bf0526) (w 0x4ea0e3c35d0383 0xd86116835d81c6 0x5dc0e380690275 0xd8e0b581a4838f)) (q (w 0x8dc11680450339 0x67615c81c7001a 0x1c41b2c1c3039d 0x5d402f828b0526) (w 0x8e416582bf0572 0x340e08045045a 0x17e0ce82b9038e 0x3407281390561))) (q (q (w 0x80411880e70566 0x17e0e3805f0572 0x3960f380b103dd 0x8dc15d83610369) (w 0x27c08380f8833b 0x49c1a741b5809e 0x71e04f83428383 0x3d40328101025d)) (q (w 0x5408d81210472 0x38c0e38203045a 0x71e158813b0696 0x5d40e3804b0525) (w 0xafc15d82bd02d6 0x676161805f033a 0xd520e3c1410561 0x8a411c82190146)))) (q (q (q (w 0x17c0ce816503b6 0x28e0c381d080bf 0x39a0cec1f303c5 0x1c05f40e7817a) (w 0x4340a940e981d2 0x8de0b5819c8403 0x3d205fc119017d 0x2fa04bc109012e)) (q (w 0x2fe118820d0046 0x69c025835d0561 0xaf41498225049e 0x44c1ad8254844b) (w 0x12c0d381af04fa 0xb2411280970562 0x5ac05f81d5033a 0xaf415f82bb0526))) (q (q (w 0xb140c0817d037e 0x17c0b382110586 0x6240e6404b8572 0x28407380e8812f) (w 0x7e40f381e90032 0x8a4118820d0482 0x5f4109804b03b6 0x6615c805f02ce)) (q (w 0x9b412a81d906b5 0x574134826b0226 0x6ac0d781a904fa 0x17e0ca81668097) (w 0x68c0d3804b02e9 0xadc0bd82bb02d6 0x7fc11082c1055e 0xaf416180190326)))))) (q (q (q (q (q (w 0x4d4094813a8097 0xae4025805e817f 0x2cc07c404b8032 0x12e02582be80bf) (w 0x7e40f480ad04a9 0x7e40f340e783b6 0x76c0c981a302d2 0x39a074c0190096)) (q (w 0x12c15e80e9034e 0xaf40ba81a281cf 0x3940b480190326 0xafc02581db01ce) (w 0x12e0a082928033 0x9ca04bc0970575 0x90411440e5831e 0x3a60f9824481cf))) (q (q (w 0x912089c16b03c5 0x71c149415d8362 0x64e093811c82f7 0x12c15881050269) (w 0x3dc00a80f48097 0x6760828252832b 0x5b20d1c15b03bd 0x55c0bc416d82aa)) (q (w 0x6660ac819882f3 0x7720aac155068d 0x66c11341a982b6 0x71e0ad800c8357) (w 0x320e6c29b0019 0xbe400641d985ea 0x77617b800c83b7 0x66e115819b0461)))) (q (q (q (w 0x320efc10304f9 0x83c12c41e38026 0x7fe11a82ca83cf 0x6fa0eac1d50445) (w 0x7a2107c06902ee 0x47a0b8c1ef02e2 0x18408f41e98252 0x81e10c82068443)) (q (w 0x742112c0e301e9 0x6240e842278386 0x916082814c8473 0x95212cc11102a5) (w 0x38407d41118222 0x9a6084825481f7 0x8440b3426b83f2 0x9b611982508423))) (q (q (w 0xabe0c7808103a1 0x85215bc23504b5 0xd24139416582ca 0x944130814c8583) (w 0x7ec1a680dd021e 0xbd60c782268587 0xa2a17bc1270275 0x1b417b82f986ca)) (q (w 0xd1e0cf823e8687 0x70c12d434b84a2 0x1b404882c0869b 0xbe603682f90583) (w 0xd3e0d382c5029e 0x36c13980810691 0xaea1aac2bf034e 0xd5414542bb8312))))) (q (q (q (q (w 0xd0c0a9435585ee 0xafc162834f06aa 0x4041584343834e 0x4e609382b30272) (w 0x25a159c0b302a1 0x25e09c828b0386 0xd0c04b82f90565 0x69c15f82cb058a)) (q (w 0x1dc0ef82b0812f 0xbdc14541398282 0x63c0e841df8386 0xa2c06d807104e6) (w 0x54c149813b024e 0x1c6162814f03be 0x7420c7c06d039d 0x94a158c06d0576))) (q (q (w 0xb1212dc25b0466 0xb2c15f80710562 0xb240d982f88563 0x9f40a680b504aa) (w 0x70c145808f05ee 0xb2c16280710562 0x73a038c097057e 0xaca04bc2930272)) (q (w 0x5d204bc09703be 0x5ea025c0970096 0x63c02540978206 0x4e616582bf00e2) (w 0x4e40e182c10515 0xafc038804b058a 0x43c164404b8596 0x25c13e804b0366)))) (q (q (q (w 0x32025c2bf00e2 0x74a038c0150086 0x6cc16d40978366 0x63e0d781d28273) (w 0x33a0efc065023d 0x36c10042b18062 0x27604e80ca8403 0x11608f80450235)) (q (w 0x32127c23f049d 0x5cc10842b38082 0x8240be820c8423 0x50c09f829482fb) (w 0xa6403d8276827f 0x86410442bb85d2 0x50416b417d82fa 0xb0618d82948413))) (q (q (w 0x4c00e80670399 0xbe608f80cd0196 0x334065801d03c5 0x50409e82cc83c7) (w 0x5ea160c2c1059b 0x1140f1413f827e 0x4dc099417b823e 0x68411e4133859e)) (q (w 0x4820f1c26704c6 0x79412342cf80ce 0x91e15580e30552 0x66e115819b0481) (w 0x41e08681070265 0x5b20e8c18b03a1 0x5ac173417182e2 0x2b4065422b85d6))))))) (q (q (q (q (q (q (w 0x6340c242418166 0xc6e0c5822685d7 0x6121a1c1c306ad 0xb60b5818d005a) (w 0x54a0c0c1810429 0x61613f81070642 0x34c08381530265 0x636099813f04f6)) (q (w 0x4cc0c681410309 0x7320c2c13f018a 0x73a0c6c31d0282 0x2ec106431d835e) (w 0x82610482a08643 0xb6616c8141054d 0xd5a1a7c1510265 0xb740e1818500de))) (q (q (w 0x49c0a0828d0252 0x54a037c133069e 0x1bc16b434f821e 0x4cc1a7814105b6) (w 0x98c0c0826480df 0x32c05d82168303 0x4fc069806e84c7 0x34c099406f8266)) (q (w 0x26c1584355827e 0xac614d80b9001a 0x334018802f0019 0x272158c29b0562) (w 0x97415182a50626 0xa8406281c306a2 0xab407e8123022a 0x2dc13182d90556)))) (q (q (q (w 0x4a4144834f015a 0xd540a88153024e 0x4fc0c2813300de 0x6c097811e82a3) (w 0x324057803d0052 0x32200dc0d5005e 0xa606a809b0062 0x3540e681530035)) (q (w 0x54067401b8052 0x3d415980298022 0x2c4128402f81f2 0x8fc0cf8322807b) (w 0x35c09a40af807a 0x77a0a2c145025f 0x4a40a641858256 0xc4e0d6829e83bf))) (q (q (w 0x88a1a7c10f03bd 0x8bc15443518666 0x6b412a82aa845f 0x5d415f4355834e) (w 0xb6c0d8827e82eb 0xd6e08a82c086af 0xa121aec10504a9 0xc221b0c1ad0362)) (q (w 0xa1e1b08287035e 0xa0e17f81b30505 0x34c184c10102a5 0xa1c141830486c3) (w 0xa1e0d7829e8507 0x32a118c1a90461 0x104075401f803e 0xaaa075c0f901ea))))) (q (q (q (q (w 0xbd414443138626 0x1b4049808f04e2 0x2d41aa829e85eb 0x33a1aac10302a6) (w 0x67c108401f803e 0x84612a821704a2 0xd9e05a80b1019d 0xa0a1b4c1fb042d)) (q (w 0xa82141c1a704aa 0x1e603c82710116 0x1c2045c15b03c1 0x1bc166407182b2) (w 0x1e603c82ba80df 0xe20f0c0930401 0x15201bc0370002 0x74a01cc0530006))) (q (q (w 0x4040984053863e 0x4407c405586b6 0x734005802e8403 0x154067801f0402) (w 0x45409e835b0276 0x45409d835b0132 0x80402081cc80ab 0xa8209ec0f901ea)) (q (w 0xd7c13b42bb869a 0x45608a813a859b 0xa8a09ec13d019d 0x5ae0b4816b065a) (w 0x4c402a80d30229 0x4560b881ee80ab 0x264065811701e5 0xa5c06c81010652)))) (q (q (q (w 0xd0c13d40f380aa 0xc10480350126 0xa2415680f300da 0xaac00f80cf024e) (w 0xca40ef826303f6 0x4c606c8055052e 0x9c414e831b0411 0x1b409881718562)) (q (w 0xa240ef82ad01e6 0x15414b8329024e 0x89c104413181b2 0x4c4058821f030e) (w 0x77c09382ad0512 0x15414b80d90652 0xbe2098c0f300da 0x7c412541ef8176))) (q (q (w 0x3f408782170556 0x51c0f7810704f6 0x82406c8055052e 0x1ac1a0826483df) (w 0xa5c07e82b1012a 0x82415581b300aa 0x992035c10704f6 0x25412482330396)) (q (w 0x43c15581b30562 0x41c13d80fd0006 0x7bc10480d9028e 0xd2001c055052e) (w 0x2b410f80cf0076 0x6ce08f80b9016e 0x1ac01d805d0129 0x2dc056821f019e)))))) (q (q (q (q (q (w 0x6cc0838055052e 0x7bc0a380d9021e 0xe0018055052e 0x542035c0f30262) (w 0xa079c0d90612 0x15414b80f30202 0xab403681708007 0xca4093828903be)) (q (w 0x15414b80f30006 0x794117413181b2 0x7d40d4834d0466 0x2ec104821706d2) (w 0xfc02080430242 0x48c079806b0262 0xa2406c81df055a 0xa5c0018329024e))) (q (q (w 0x45c07a404380aa 0x10c035c0990196 0x15414b80030652 0x264017400381b2) (w 0x2c06c81c9028e 0x51c08e4043800e 0x2ec1b4805281e7 0xe408381df0242)) (q (w 0x10401f80d9030e 0x10c16b82c100da 0xd9201cc0030282 0x77c16e81fb063e) (w 0x14e16b80d9020e 0xb740fd813906c9 0x3cc098c0d903be 0xe410f805304fe)))) (q (q (q (w 0xc0a0828d05ae 0x1b4020803f01b2 0xb040c980430582 0xe6020803f0086) (w 0x3640a9810100dd 0x14e04c801e8087 0x364014805505c2 0x1ac00180430072)) (q (w 0x15c06c81010652 0x10c06c80290072 0x74416940298006 0xb74047828d0386) (w 0x9d416b810703be 0x10c03682c10126 0xe606c80030282 0xe402181270129))) (q (q (w 0xb5a02bc0030582 0xb6c10f8187012e 0x15c194810f016e 0x36404d80cf0062) (w 0xe413f804300da 0x99202bc0030282 0x87c10b8191038a 0x1740d9832880d7)) (q (w 0xc02180d9024e 0x15c16080b9031a 0xb5c05b813080bb 0x9fc160804300da) (w 0xc0a0828d0072 0x19c0cb81be80df 0x1ac0c8825f02ce 0x87c0bf800b012a))))) (q (q (q (q (w 0x5e41608217043a 0x87c10b817f0252 0x10c06c806f043a 0xb0405c818d0072) (w 0x17602e800300ae 0x19e160801d023d 0x49c03380450319 0x36406680570582)) (q (w 0x7a4058821680cf 0x33406582c1003a 0x87a035c0d900ba 0x1ac01a803b00de) (w 0x36402e80cd00ce 0xd602b80030086 0xc021803b0669 0xd405d80cd0196))) (q (q (w 0x19c04a80d90582 0x10c16080350176 0x264001c0390006 0x404014800301f2) (w 0xd2c1ae40038006 0xd3c01ac1fb0053 0x4fc08280e301ba 0x6e201cc0030276)) (q (w 0x9440cf805902e6 0x374082815306ba 0x41401c80f703f6 0x47201cc003027e) (w 0x3740e4403b807e 0xa241a182a08087 0x50c156827b0556 0x1b404a81910032)))) (q (q (q (w 0xc184813e8033 0x2840d4405781ba 0x17607182250336 0x19e15681430595) (w 0xaea035c1ad0541 0x50c14482a903ca 0x53417b81230072 0x4ec06e81df00ce)) (q (w 0xd3415f406f8006 0xb2414582c7046a 0xbdc091803900de 0x4ec0ef8067029a) (w 0x32033c00301ba 0x64090833900d2 0x56c10e821f0406 0x1740cd809f0162))) (q (q (w 0x4fc03380e3044a 0xbdc09d81df0072 0xc02b80dd029a 0xc080813e8033) (w 0x6c41b140038032 0xe604c80ca8033 0x19e069814d022e 0x1be14481410519)) (q (w 0x9ec13882870691 0x24400182d900da 0x5440998209011e 0x6bc16a40938582) (w 0xb6413a827f062a 0x82404780910006 0xb040a8813300de 0x2440a080928123)))))))) (q (q (q (q (q (q (q (w 0x70c104406f80de 0x34c0a6406f80de 0xb4c0a0829c8123 0xa8c19981128127) (w 0x12400c4097853e 0x9ec14a82ab053e 0x12605d817a8033 0xb040a8806d0471)) (q (w 0x1bc099800305b2 0x81a037c0930412 0x26e0ad815702be 0xc16c81890411) (w 0x70c11c40cd8266 0x36c12c831281b3 0x20c1ac829881e7 0xbd4079411380da))) (q (q (w 0xa64092825c81e7 0x9c408981cf01e6 0x68a079c107055e 0x95c071817d0142) (w 0x15414b80bd00de 0x16a089c21b054a 0x294007813505ea 0x69c0788113039a)) (q (w 0x1bc13d81070672 0x83a007c055052e 0x94c11f81990342 0x6b41558055052e) (w 0x3e402781cd053e 0x69c12b80e3001e 0xa5c083806f0672 0x9ec07982a500aa)))) (q (q (q (w 0x1a4090400f8542 0x3dc02781cd017a 0x41c0378339001e 0xa8413d80f3054a) (w 0x9c2007c055052e 0xa64036808106b2 0x3c0e7805b8106 0x3e13d81070542)) (q (w 0xc14c8083039d 0x6b412d82aa8103 0x20e0d38107053e 0xa6409282a10102) (w 0xc440e640818006 0x20415340f38672 0xa72007c27b001e 0x79c15240818472))) (q (q (w 0x1841a980828227 0xa8402a82970172 0x186007828904f6 0x18409a808f06a9) (w 0xa2413d82a100de 0x70414b4061801e 0xd22041c10700aa 0xa9c150827100f2)) (q (w 0x2e4003801a80f3 0x49606b80388037 0xa5c09a80b900f2 0x6a03cc06f00aa) (w 0x20c09a8079011a 0x15414b825700c2 0x3c144827b020e 0xa5c079806e8037))))) (q (q (q (q (w 0x6c13d810700aa 0x6c0e081348037 0x9ec083800f0512 0xa7a007c055052e) (w 0x38c08d401b863a 0x53c080806e80c3 0x1b403f8289024e 0x6c09a8055052e)) (q (w 0x4ba007c2a1001e 0x5ac14e401b8006 0x11c14f81b1034a 0x4cc083827b01f6) (w 0xaac09a8055052e 0xd7c1504079816e 0xac41388085053a 0x42415580790362))) (q (q (w 0x41c13d81330532 0xa7c09a8055052e 0x2cc09a81330132 0x6404940798202) (w 0x24a00cc079020e 0x5a4015832b019a 0x6415181ed019e 0x54408780b70296)) (q (w 0xa5c03c8133027e 0x8f200cc0ad00aa 0x1e60c081e302ca 0x1bc15680d303bd) (w 0x15414b8133027e 0x240e640838032 0x6ec08f4009800a 0x252042c055052e)))) (q (q (q (w 0x84c1a8409381b6 0x33606f82a9015b 0x95406681fd02cd 0x46c04180610032) (w 0x8ec11980450012 0xa5c042826704ca 0x852066c2a300aa 0x5ec0a281bd041a)) (q (w 0x2408f8299026a 0x4be02a8297008a 0x4bc0a780930489 0x99c0418163036e) (w 0x59a049c019010a 0x37c1548093015a 0x8cc02280090236 0x21413382650476))) (q (q (w 0x20c03081a30546 0x24e0668055052e 0x24a009c0130401 0x24e02a8297030a) (w 0x1b406d834904e1 0xc0a78245054e 0x5bc150832d026a 0x59c0fb8255034e)) (q (w 0x5b2056c0830032 0x28407c81eb002e 0x58c109808b03f2 0x99c11d8093015a) (w 0x114004808504ca 0xa5c041801900c2 0x5540f6404580aa 0xcbc0fc826b0022)))))) (q (q (q (q (q (w 0x11405f809901f2 0x32a042c0190106 0x2b612a8093816a 0x11405f80990125) (w 0xc9c1a840cd8106 0xaa402a82970042 0x8418783508043 0x10411282a9039a)) (q (w 0x26407a80df01f2 0xa8c02a8297017e 0x9441308233010a 0x1140418019019a) (w 0x20c00980d08043 0x2fc04c80210032 0xd2a010c083008a 0x6402a8297044a))) (q (q (w 0x882022c0210106 0x3c0e18289024e 0x4d402a82970542 0x73401082ad010b) (w 0x4be071823e819b 0x20c02280990199 0x67c0978194808b 0x15414b804504a2)) (q (w 0x11601080830032 0xa2415081c3001d 0x4d405a814d024e 0x3e02a82970032) (w 0xf400780b50191 0xab404180190026 0x3e022824d0042 0x112066c0d70195)))) (q (q (q (w 0x8415680850126 0xf2007c00f039a 0x114007824d0032 0x26400c80ad001f) (w 0x5f408940458106 0x89412281a30246 0xa5c13580b1016a 0x84156801900aa)) (q (w 0x6741198003054e 0x20c022813506ba 0x1a40e6400f801e 0x11600c80ae8043) (w 0x3dc042c03f0241 0x15414b800f01c2 0xb3a007c0830032 0x15414b808301c2))) (q (q (w 0x3dc00a80208127 0x24c00c808301ea 0x2b602a82970242 0xa7404b833d061d) (w 0x20c04c8055052e 0xaac15181f30346 0xccc11b4097801e 0xc3c14f829d0243)) (q (w 0xa8c04b81cd0026 0xa5c049800f0556 0x20c04c801900aa 0x9c40b482ea812f) (w 0x2d406a829d065a 0x25c197809d0056 0x26406682a70106 0xa5c056808301c6))))) (q (q (q (q (w 0x7540be402b80aa 0xaa40f281350006 0x7941538113001e 0x4d405f8003055a) (w 0x37c07182a90056 0x20c02a8297015a 0xa9a015c123001e 0x8d4091800303ce)) (q (w 0xa5c06b817a812f 0x4d4015800900aa 0xa7a004c0930006 0xaac035c0e900d6) (w 0x2600482a7001e 0x7ac13d81f102b9 0x3e400b804f053e 0x3c15580190152))) (q (q (w 0x2604180090546 0x8204ec0190299 0xa5c049811f0012 0x37c0ea802b00aa) (w 0xac03082a90236 0x2602a82970106 0x47c11981bb04c9 0x184154800903ca)) (q (w 0xa5c00780830056 0xfc0e6400980aa 0x46407a80f7002a 0x6402a82970046) (w 0xd9a007c0090106 0xcec0e640158026 0x2e40418019002a 0x2402a8297026a)))) (q (q (q (w 0xcec0414015801e 0x860078055052e 0x64015c26d0445 0x3fc03c8246807f) (w 0xa9c01f82ab03e6 0x3d406780df0036 0x840e680a50026 0x5418b82a30666)) (q (w 0x20c00c80f304f6 0x22c15480b90532 0x15414b81350176 0x26407a40158012) (w 0x45c04180190037 0x15414b8135002a 0x1c411840158012 0x38c11280f7014e))) (q (q (w 0x4d405c80bb002a 0x20c00c8055052e 0xaec15640158012 0x49c09482330512) (w 0x1c408e822d0246 0xa5c112800f01ee 0x54041801900aa 0xa5c09480448043)) (q (w 0x3c08e801500aa 0xfe0108055052e 0x15414b800f0239 0x28403582a2801f) (w 0xaac007812903ca 0x20c02a8297007e 0xaa400a8003054e 0x20c00c80f50042))))))) (q (q (q (q (q (q (w 0x64069813c801f 0x3840e6809f002a 0x15414b8083001e 0x45c04e80148043) (w 0x2402a8297001e 0xa9c016829c807f 0x9c401082930006 0xa8c14f801501b6)) (q (w 0x6407c801703da 0x3c07081cd013e 0x2d402a82970106 0x45c0a6400f807e) (w 0x17404b82a8802f 0x6408e8129055a 0xa9401180150106 0x15414b800f017a))) (q (q (w 0x452010c2430012 0x48415140238142 0xa9c045829d0046 0x401080bd01c6) (w 0x2400a8003001e 0xa7c02a82970106 0x8e02c80508043 0x2d4055835d01f2)) (q (w 0xf2016c245029e 0xa2415682bb0466 0x45c093812901ea 0x84155802d0246) (w 0x540078001000e 0xa5c00c80830012 0x43413d400780aa 0x49c144807f00b6)))) (q (q (q (w 0xab40e180a28013 0x2409382890252 0x6b40e7400f8542 0x87c0fd82ab053e) (w 0x4a415681c3001e 0x2406e81270512 0x24040400f8542 0x4a415682a10386)) (q (w 0x3c15381270512 0x1cc03b82788013 0x560c18218801f 0x1a00cc137000d) (w 0x58407340218286 0xba01ec15b02b2 0x264075402f803e 0x11604c80ce807f))) (q (q (w 0xba02dc2110439 0x18a002c005014a 0x4d400c800500a6 0xbf202ec33900a7) (w 0xd240e9818b01ae 0xbb202ec05d026a 0x4cc02e81ad0032 0x6413b405d80da)) (q (w 0xd9202ec10700ba 0xbbc176828f035a 0x174046806d0032 0x17400c82e880bb) (w 0xb740a082ac80bb 0x16405880f880c3 0x1ae085825304a2 0x3dc07a80590645))))) (q (q (q (q (w 0x16e0fd805a80e3 0xcfa038c10b00e1 0xce4029806b068e 0x17403880e30216) (w 0x37402d40538266 0x176037806080b7 0xc02580670035 0x14c02e81030042)) (q (w 0x11606a80448037 0x14e04c805f019d 0x6fc01282050181 0x99408e82670356) (w 0x6140e5812b00ca 0x17e0bb820a804b 0x1860ab81770019 0x19608f80bd00f1))) (q (q (w 0x19e19281950019 0xb2032c06900c9 0xb619c8129009e 0x36417d406b8206) (w 0x1be18083070522 0x12a038c0ab01f1 0x77c039c0210006 0x84025407f820e)) (q (w 0x53c09480570103 0x1c202bc13b020e 0x19c071807900d6 0x8400182b90096) (w 0xce403f80570292 0x4d4083813f0276 0x16e178805a80af 0xc141a282b70605)))) (q (q (q (w 0xc6402d81c300d2 0x6c148830705fe 0xce40da80dd02a6 0x4a409181030382) (w 0x17c00a802680b7 0x26c0068069017a 0xce4030812900b6 0xd2200ac1b50206)) (q (w 0x8413982c502ea 0x9c03282f2804f 0x6c03782fe804f 0x3e402c8111004e) (w 0x37405a80ab044a 0x540a7814d00da 0xdc09d83390382 0x4fc08181b503c2))) (q (q (w 0xa0200ac13500ae 0x9ea00dc07d00ee 0x9ea013c07d0112 0x9ba01bc07b010e) (w 0xde01b827100ee 0x77a01ac1010069 0x10401d405780e2 0xd616180348077)) (q (w 0x8a2014c1050051 0x2d4014404182b2 0x6c01382988053 0x16605980ce804f) (w 0xa8202dc1ff058d 0x3e01b8285001e 0xde04c824101f1 0x26413480b5003d)))))) (q (q (q (q (q (w 0x1060ad804080bf 0x4d4099805901e9 0x9dc141835e80b3 0xc440228367004e) (w 0xb8c02c80ef0566 0x2e417282e90266 0x4d402a82df01a2 0x116099813500a6)) (q (w 0x2e400680310599 0xb9402a82df05c6 0xa0401381af006e 0xb7c07c80fb020e) (w 0xba4099813500aa 0x212018c04505ce 0xcb4115403781c2 0x17c176405382d2))) (q (q (w 0x14c0d281a7035a 0x32c01b8063016a 0x4cc09a805505be 0x11c17282e705d2) (w 0xde01880450022 0x6bc05b80530349 0x34017804d0502 0x4401b80b9018e)) (q (w 0xb8c0228031008e 0x4cc09a805505be 0x26417282e705d2 0x6600c8133026a) (w 0xa7a018c1010121 0xba01bc2d50282 0x26406980458202 0x6e00d82e8808f)))) (q (q (q (w 0x12a022c1610089 0x114004c0090286 0x2d40ef814d049e 0x3bc07880e3006a) (w 0x740f4404586ba 0xd3c06d830b0066 0xa4004814c803b 0x4401a80ef003a)) (q (w 0x8c1b0400981c6 0x4407080450012 0x142008c0190013 0xaa00ec0e1002a) (w 0x33c0ee81d7016a 0xad40ec801d0642 0x71c07880ef01be 0x340ab80e303b6))) (q (q (w 0x62006c01101c2 0x3400980f1066e 0x1d400d401181de 0xd6401382850542) (w 0x63a007c06d001e 0x77c16280db01ca 0xaf409a80350096 0x38c01082bf04fa)) (q (w 0x34027800f0022 0x5c064400d81de 0x2e4092400f81a6 0x4e000801c8023) (w 0x142008c00d0022 0x6006800101c2 0x24007802d0095 0x4077801101e2))))) (q (q (q (q (w 0x4c00640018032 0x3e2000c001018a 0x2ba004c0010212 0x26071800901da) (w 0x36c00080250129 0x540a7814d00ae 0x609480310202 0x401080310095)) (q (w 0x16c1a6400d8086 0xb2c15f828b0592 0x48c00080e30042 0x3e08b8125024e) (w 0x3c04080d30071 0x24000800d022e 0x8419840018002 0x65407b83250076))) (q (q (w 0x4a403940098002 0x407a80990012 0xc3406140018202 0x40400f80cb005e) (w 0x4004c0d30132 0xfc020802e801b 0x98406980990202 0x340008031001f)) (q (w 0xfc01e802e801b 0x3406980990202 0x23c028400d8002 0x4b400280f90016) (w 0x2640048047001e 0x34082803101a6 0x4ea002c00106c2 0x62000c0050002)))) (q (q (w 0x416040038006 0xd040c040058032 0xc094814d01fa 0x43c0a0835705b6) (w 0x4094814d006e 0x4340948049000e 0xa6a001c129029a 0xc00082d10282)) (w 0x409f400381a6 0x1402e80190006 0x190002 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779136 : (runProg 5 (evenMask 217) (s1779136,get4 s1779136 0) p1779136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  intro h31 h84 h86 h90 h95 h109 h111 h125 h128 h184
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z792,Z3925,Z792,Z792⟩,⟨(R u84 Z1425 84),(R Z4120 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u98 Z1948 98)⟩,⟨⟨(R u65 Z233 65),Z2912,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z952 84),(R (R Z3972 u79 79) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z1499 u95 95) u125 125),(R u98 Z2160 98)⟩,⟨⟨(R u65 Z446 65),(R (R Z3017 u90 90) u114 114),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4026,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u63 (R u31 Z1572 31) 63),Z2329⟩,⟨⟨Z652,Z3221,Z652,Z652⟩,⟨Z1273,Z4052,Z1273,Z1273⟩,(R u98 Z1732 98),(R (R Z2539 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2748 u119 119) u125 125),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z796,(R Z3940 u79 79),Z796,Z796⟩,⟨(R u84 Z1429 84),(R Z4139 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2019⟩,⟨⟨Z275,(R (R Z2959 u123 123) u125 125),Z275,Z275⟩,⟨Z963,(R Z3978 u79 79),Z963,Z963⟩,Z1530,Z2224⟩,⟨⟨Z522,(R (R (R Z3094 u59 59) u64 64) u188 188),Z522,Z522⟩,⟨(R Z1176 u95 95),Z4032,(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z1646,(R u109 Z2363 109)⟩,⟨⟨(R u109 Z664 109),Z3639,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4070 u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z1746,(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2782,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z817,(R Z3950 u107 107),Z817,Z817⟩,Z1439,Z2056⟩,⟨⟨Z332,(R (R Z2964 u123 123) u125 125),Z332,Z332⟩,⟨(R u84 (R u82 Z1000 82) 84),Z4017,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,(R u63 (R u31 Z1557 31) 63),Z2233⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R Z3119 u123 123) u128 128),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),Z4037,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R (R Z1656 u95 95) u128 128),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨Z781,(R Z3897 u79 79),Z781,Z781⟩,⟨Z1381,(R Z4082 u107 107),Z1381,Z1381⟩,(R u98 Z1828 98),Z2647⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2805 u86 86) u114 114),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z948 84),(R Z3966 u79 79),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1490,(R Z2114 u107 107)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2997,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1063,Z4021,Z1063,Z1063⟩,(R u63 (R u31 Z1566 31) 63),(R (R Z2271 u107 107) u112 112)⟩,⟨⟨Z598,(R (R (R Z3199 u61 61) u64 64) u190 190),Z598,Z598⟩,⟨Z1217,Z4046,Z1217,Z1217⟩,(R u98 (R u65 Z1694 65) 98),Z2513⟩,⟨⟨Z785,(R Z3909 u112 112),Z785,Z785⟩,⟨(R (R Z1392 u95 95) u123 123),Z4098,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R Z1901 u103 103),(R u84 Z2682 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,(R Z3929 u107 107),Z793,Z793⟩,⟨Z1426,(R Z4121 u107 107),Z1426,Z1426⟩,(R u98 Z1950 98)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z953 84),(R Z3975 u79 79),(R u84 Z953 84),(R u84 Z953 84)⟩,Z1500,(R (R (R Z2191 u47 47) u59 59) u171 171)⟩,⟨⟨(R u65 Z447 65),Z3071,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4028,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u63 (R u31 Z1573 31) 63),Z2345⟩,⟨⟨(R u109 Z653 109),(R (R Z3225 u125 125) u128 128),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1274,Z4066,Z1274,Z1274⟩,(R u98 Z1735 98),(R (R (R Z2615 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2750 u119 119) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,Z3943,Z797,Z797⟩,Z1430,Z2020⟩,⟨⟨Z300,(R (R Z2960 u123 123) u125 125),Z300,Z300⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z3979 u79 79),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,Z1536,Z2228⟩,⟨⟨Z531,(R (R (R Z3096 u59 59) u64 64) u188 188),Z531,Z531⟩,⟨(R (R Z1177 u95 95) u119 119),Z4033,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1649,(R u109 Z2365 109)⟩,⟨⟨Z701,Z3756,Z701,Z701⟩,⟨(R (R Z1286 u81 81) u90 90),Z4073,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z1763,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2787,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z820,(R Z3963 u79 79),Z820,Z820⟩,(R u84 Z1440 84),Z2064⟩,⟨⟨(R Z347 u79 79),Z2965,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z4018,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,(R u63 (R u31 Z1560 31) 63),Z2242⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R (R Z3120 u123 123) u128 128),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨(R u84 Z1213 84),(R Z4038 u103 103),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z1657 u95 95) u128 128),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨Z782,Z3900,Z782,Z782⟩,⟨(R Z1388 u95 95),(R Z4086 u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u98 Z1836 98),Z2652⟩⟩,⟨⟨⟨(R u65 Z225 65),Z2859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z949 84),(R Z3968 u79 79),(R u84 Z949 84),(R u84 Z949 84)⟩,(R (R Z1495 u95 95) u125 125),(R u98 Z2151 98)⟩,⟨⟨Z388,Z3003,Z388,Z388⟩,⟨Z1064,(R Z4022 u103 103),Z1064,Z1064⟩,(R u63 (R u31 Z1568 31) 63),(R u111 (R u109 Z2306 109) 111)⟩,⟨⟨Z616,(R (R (R Z3200 u61 61) u64 64) u190 190),Z616,Z616⟩,⟨(R u84 Z1225 84),Z4048,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u98 (R u65 Z1695 65) 98),Z2525⟩,⟨⟨Z786,(R Z3919 u79 79),Z786,Z786⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z4103 u103 103) u107 107),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z1905,(R u84 Z2691 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2736,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z794,(R Z3931 u112 112),Z794,Z794⟩,⟨Z1427,(R Z4122 u107 107),Z1427,Z1427⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨(R u65 Z239 65),Z2947,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z960,(R Z3976 u79 79),Z960,Z960⟩,Z1516,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1129,Z4030,Z1129,Z1129⟩,Z1606,(R u109 Z2361 109)⟩,⟨⟨(R u109 Z654 109),(R (R Z3226 u125 125) u128 128),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1277,(R Z4067 u103 103),Z1277,Z1277⟩,(R u98 Z1739 98),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z2752 u119 119) u125 125),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z814,Z3944,Z814,Z814⟩,(R u84 Z1437 84),Z2021⟩,⟨⟨Z310,(R (R Z2961 u123 123) u125 125),Z310,Z310⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z3980 u79 79),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,(R (R Z1551 u86 86) u90 90),Z2229⟩,⟨⟨Z541,Z3111,Z541,Z541⟩,⟨(R (R Z1179 u95 95) u119 119),Z4034,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R (R Z1654 u95 95) u128 128),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,⟨⟨Z777,Z3773,Z777,Z777⟩,⟨Z1369,Z4077,Z1369,Z1369⟩,(R (R Z1794 u103 103) u107 107),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2802 u86 86) u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z3964 u79 79),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,Z1447,(R u109 Z2096 109)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z2966,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z4019,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,(R u63 (R u31 Z1562 31) 63),Z2265⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R (R Z3122 u123 123) u128 128),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨(R u84 Z1214 84),(R Z4039 u107 107),(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u98 (R u65 Z1689 65) 98),Z2488⟩,⟨⟨Z783,Z3901,Z783,Z783⟩,⟨(R (R Z1389 u95 95) u123 123),Z4092,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z1839 98),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2907 u119 119) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z950 84),(R (R Z3969 u79 79) u103 103),(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z1496 u95 95) u125 125),(R u98 Z2154 98)⟩,⟨⟨Z400,(R (R Z3015 u90 90) u114 114),Z400,Z400⟩,⟨Z1069,(R Z4023 u107 107),Z1069,Z1069⟩,(R u63 (R u31 Z1569 31) 63),(R u111 (R u109 Z2317 109) 111)⟩,⟨⟨Z650,(R (R (R Z3201 u61 61) u64 64) u190 190),Z650,Z650⟩,⟨(R u84 Z1226 84),Z4049,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2537 u81 81) u114 114)⟩,⟨⟨Z787,Z3922,Z787,Z787⟩,⟨Z1394,(R Z4110 u103 103),Z1394,Z1394⟩,(R u98 Z1937 98),(R u84 Z2693 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2747 u119 119) u125 125),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z795,Z3938,Z795,Z795⟩,⟨(R u84 Z1428 84),(R Z4123 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2011⟩,⟨⟨Z244,Z2948,Z244,Z244⟩,⟨Z961,(R Z3977 u79 79),Z961,Z961⟩,Z1529,Z2223⟩,⟨⟨Z512,(R (R (R Z3093 u59 59) u64 64) u188 188),Z512,Z512⟩,⟨Z1158,Z4031,Z1158,Z1158⟩,Z1644,(R u109 Z2362 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z3227 u125 125) u128 128),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1280,(R Z4068 u107 107),Z1280,Z1280⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2755,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z815,Z3946,Z815,Z815⟩,(R u84 Z1438 84),Z2031⟩,⟨⟨Z329,(R Z2963 u125 125),Z329,Z329⟩,⟨(R u84 (R u82 Z999 82) 84),Z3981,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,(R (R Z1552 u86 86) u90 90),Z2230⟩,⟨⟨Z546,(R (R Z3118 u123 123) u128 128),Z546,Z546⟩,⟨(R (R Z1180 u95 95) u119 119),Z4035,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R (R Z1655 u95 95) u128 128),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨Z778,Z3895,Z778,Z778⟩,⟨Z1370,Z4078,Z1370,Z1370⟩,(R u98 Z1827 98),(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2804 u86 86) u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z917,(R Z3965 u79 79),Z917,Z917⟩,Z1478,(R u109 Z2097 109)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z2994,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z4020,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,(R u63 (R u31 Z1563 31) 63),Z2269⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z3177,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u84 Z1215 84),(R Z4041 u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u98 (R u65 Z1692 65) 98),Z2499⟩,⟨⟨Z784,Z3903,Z784,Z784⟩,⟨(R (R Z1390 u95 95) u123 123),Z4094,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u109 Z1898 109),Z2681⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z2910 u119 119) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z951 84),(R (R Z3970 u79 79) u107 107),(R u84 Z951 84),(R u84 Z951 84)⟩,(R (R Z1497 u95 95) u125 125),(R u98 Z2157 98)⟩,⟨⟨(R u65 Z443 65),(R (R Z3016 u90 90) u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4025 u112 112),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u63 (R u31 Z1571 31) 63),(R (R u109 Z2327 109) u125 125)⟩,⟨⟨(R u109 Z651 109),Z3220,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1235,Z4050,Z1235,Z1235⟩,(R u98 Z1731 98),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨Z790,Z3923,Z790,Z790⟩,⟨Z1413,(R (R Z4115 u107 107) u112 112),Z1413,Z1413⟩,(R u98 Z1943 98),Z2700⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779136 ok1779136)
