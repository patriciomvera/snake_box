import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16644014200) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747504683) (lf 15906513101) (lf 16712007864)) (node (lf 96216999387275) (lf 35737416605713) (lf 48934106488855) (lf 3350935)) (node (lf 117657945956486) (lf 531454995955236886) (lf 133606435250403) (lf 136349911810076)) (node (lf 53328528777241) (lf 35738222010417) (lf 7449960495) (lf 1015862))) (node (node (lf 11208302727) (lf 6862972516324592599178) (lf 53331750363153) (lf 1056887)) (node (lf 114910844559501) (lf 106114751733905) (lf 53332287348761) (lf 3219847)) (node (lf 828750302635278472) (lf 136902151184553) (lf 127558852821158) (lf 16643981342)) (node (lf 123708011454617) (lf 630851) (lf 4501537042520553046066) (lf 128655746220096))) (node (node (lf 900812294652502150) (lf 15906349229) (lf 132505178546321) (lf 8658034753)) (node (lf 14161191059) (lf 133603213615283) (lf 68725987057741) (lf 136349106503696)) (node (lf 121506840682651) (lf 103916399648939) (lf 132506789159081) (lf 16107044899)) (node (lf 1482915) (lf 127008023044231) (lf 68727597867093) (lf 128657222615126))) (node (node (lf 1155085) (lf 11879702699) (lf 16309182611) (lf 3227941)) (node (lf 954862087519248530) (lf 12685090997) (lf 4722803383716721393744) (lf 131951596797976)) (node (lf 423355959239458830) (lf 68723839311901) (lf 129207784521898) (lf 128654538260526)) (node (lf 2751782921) (lf 15772262603) (lf 7986896983) (lf 16643981413)))) (node (node (node (lf 1204363) (lf 58827831894059) (lf 14027415751) (lf 8389615675)) (node (lf 11745239183) (lf 62126769446929) (lf 4353854988144777674774) (lf 3342661)) (node (lf 48929945346057) (lf 35737953558569) (lf 827491) (lf 11677319198)) (node (lf 35736342700049) (lf 576496490189815840) (lf 62129856716849) (lf 123157785346106))) (node (node (lf 13355835527) (lf 1417261) (lf 14027432081) (lf 1007727)) (node (lf 7674638247921714299016) (lf 7084346957107568115856) (lf 14832787659) (lf 10939924496)) (node (lf 32437673615379) (lf 1116994424494424216) (lf 1908841) (lf 442403)) (node (lf 319523) (lf 1745101) (lf 134706483716275) (lf 12885917760))) (node (node (lf 2885902347) (lf 61026184060971) (lf 63227757764691) (lf 3162371)) (node (lf 12013756563) (lf 1089973376486105250) (lf 15101305037) (lf 10200834072)) (node (lf 103914386137229) (lf 102816351084699) (lf 1117024664621220008) (lf 16643981347)) (node (lf 98967590600866) (lf 5973286921) (lf 136905641320629) (lf 14362312790))) (node (node (lf 112710479093899) (lf 11879702671) (lf 6241820755) (lf 3309863)) (node (lf 30238650343447) (lf 16443220149) (lf 4722803382616941264928) (lf 10469228572)) (node (lf 18144022470681) (lf 106115557187741) (lf 132507057873101) (lf 11677958190)) (node (lf 11879653543) (lf 1663115) (lf 7986667575) (lf 133056342933606)))) (node (node (node (lf 1105927) (lf 90068884532266470469812234) (lf 114362766901390) (lf 68727732084797)) (node (lf 1187857) (lf 97318524493969) (lf 118211594469526) (lf 3318163)) (node (lf 101715631349911) (lf 66524279136281) (lf 4353927054535982596166) (lf 548894)) (node (lf 88521223381137) (lf 12953526449) (lf 132506789224625) (lf 133053390143546))) (node (node (lf 7305658333200028598407) (lf 11879686315) (lf 16175079633) (lf 909407)) (node (lf 1812127763) (lf 1466419) (lf 14765670602) (lf 105562780467216)) (node (lf 102814874558603) (lf 67624059232283) (lf 108807751488355205353373736) (lf 14362001443)) (node (lf 1368227) (lf 14430052551) (lf 134156727894194) (lf 15704342595))) (node (node (lf 13624254603) (lf 25841409253391) (lf 133605092925651) (lf 3326211)) (node (lf 1220629) (lf 3825639475) (lf 123709890928797) (lf 102264782405656)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 4501501009324950503466) (lf 11677384750)) (node (lf 56628540203047) (lf 15638077641) (lf 136355885498548) (lf 131956428636256))) (node (node (lf 918820095555379338) (lf 1450033) (lf 14295916693) (lf 3211569)) (node (lf 47830836371475) (lf 31339772698647) (lf 123709823778976) (lf 102265050841116)) (node (lf 18144022437905) (lf 106115557073053) (lf 131957302051020) (lf 14362001462)) (node (lf 12416589993) (lf 6241787981) (lf 4722911483303528562744) (lf 133056611369066)))) (node (node (node (lf 4764852231) (lf 129205167038635) (lf 1712209) (lf 4722929499901061201980)) (node (lf 97316511015053) (lf 132503030849681) (lf 118211594469526) (lf 3285391)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 128108608643271) (lf 15435874334)) (node (lf 123705863938193) (lf 869298094524989600) (lf 132506722107568) (lf 117660629778496))) (node (node (lf 110511187370119) (lf 12685025453) (lf 123709085556881) (lf 8658067553)) (node (lf 5570453523) (lf 63225878470707) (lf 14094516378) (lf 126453501706256)) (node (lf 12550627467) (lf 549472143847866394) (lf 136904835915977) (lf 15435874339)) (node (lf 368681) (lf 118210990497927) (lf 2007157) (lf 1015875))) (node (node (lf 11476885643) (lf 495422350444281894) (lf 133604958691475) (lf 3244301)) (node (lf 99516339626131) (lf 12416622771) (lf 6510338079) (lf 123155503644696)) (node (lf 18144022454287) (lf 68723570860061) (lf 129207851638955) (lf 117659421818926)) (node (lf 127005338427527) (lf 1663051) (lf 8121147495) (lf 15435874405))) (node (node (lf 17043571204103) (lf 62125695688745) (lf 1098999269653364884) (lf 3326259)) (node (lf 118207768879251) (lf 252231819058266134) (lf 63229100089443) (lf 126454307012636)) (node (lf 53328528793617) (lf 1581231) (lf 7584211051) (lf 15704342582)) (node (lf 15637881001) (lf 14832738507) (lf 16712106216) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 58827026571307) (lf 14027432077) (lf 136905574121656)) (node (lf 9731956875) (lf 62126769446957) (lf 52232641470487) (lf 3178821)) (node (lf 117657878806662) (lf 1515577) (lf 128658297348258) (lf 10469998620)) (node (lf 35736342732817) (lf 35737953509409) (lf 7449927727) (lf 105565599039546))) (node (node (lf 13355786375) (lf 8633913991695816810658) (lf 62128917192721) (lf 1056879)) (node (lf 114910844559497) (lf 132504104607913) (lf 66526426882073) (lf 83572547584016)) (node (lf 828750302635262088) (lf 136902151184537) (lf 1044962122311188646) (lf 1015838)) (node (lf 123708011454609) (lf 11953940565911115726914) (lf 4501537042520552914994) (lf 131954281152576))) (node (node (lf 1138699) (lf 15906218125) (lf 132506252353681) (lf 8657969249)) (node (lf 10403111059) (lf 133602810945683) (lf 53332555702301) (lf 9664692240)) (node (lf 86322065875085) (lf 12550824107) (lf 136904835670185) (lf 16107462768)) (node (lf 1417385) (lf 1035945575462789254) (lf 68727597867061) (lf 131955757547606))) (node (node (lf 9887797121271134789642) (lf 97318524510351) (lf 1089988771796639890) (lf 3260709)) (node (lf 1237015) (lf 12416622741) (lf 4722803383716721393696) (lf 133051108442136)) (node (lf 423355959239426062) (lf 68723570810909) (lf 1941613) (lf 131953073193006)) (node (lf 7046766631) (lf 13758980235) (lf 7986896951) (lf 1015909)))) (node (node (node (lf 1335435) (lf 58827026554891) (lf 14027382927) (lf 8255332459)) (node (lf 11745222795) (lf 91882494582086001678942224) (lf 4353854987594686316566) (lf 3162451)) (node (lf 3246879176145877778452) (lf 35737953558553) (lf 860261) (lf 442398)) (node (lf 53328528744465) (lf 12953559225) (lf 132507057856721) (lf 126456320278586))) (node (node (lf 11208417415) (lf 3288703019) (lf 15101206729) (lf 1007711)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 14832787611) (lf 95667175669776)) (node (lf 32437673615371) (lf 1531963) (lf 66528037642343) (lf 1335350)) (node (lf 352291) (lf 14228750536) (lf 134706483585203) (lf 14362001475))) (node (node (lf 9597722763) (lf 26941189316623) (lf 12470386349580669698066) (lf 3187075)) (node (lf 14161240211) (lf 1089970077883973778) (lf 15101304989) (lf 10939990040)) (node (lf 121506572181645) (lf 846779546229620890) (lf 1925227) (lf 16644333688)) (node (lf 1368103) (lf 14027399367) (lf 134706483601589) (lf 15033213024))) (node (node (lf 95118293082253) (lf 11745452199) (lf 6241853525) (lf 3162411)) (node (lf 47830836387863) (lf 16443154581) (lf 15101296848) (lf 10940022812)) (node (lf 18144022470673) (lf 103916399665309) (lf 132507057873069) (lf 12482723894)) (node (lf 12416524455) (lf 15772246155) (lf 2039929) (lf 136354877866086)))) (node (node (node (lf 2617319431) (lf 102816082665643) (lf 13960298638) (lf 68727731888189)) (node (lf 2951695242168969052172) (lf 132503030849705) (lf 14430126230) (lf 3162467)) (node (lf 101715094462601) (lf 66524816023605) (lf 4353927054535982596134) (lf 14362001438)) (node (lf 106113677893785) (lf 12953526433) (lf 132506990739664) (lf 136351925076026))) (node (node (lf 9740205152083657170950) (lf 12684992683) (lf 15101206673) (lf 576527830432464990)) (node (lf 3422740499) (lf 32439284441139) (lf 120960373571738) (lf 9664225296)) (node (lf 10537361547) (lf 32439015923739) (lf 136905372803303) (lf 14362632278)) (node (lf 1400995) (lf 15503794375) (lf 134156727763122) (lf 16107044931))) (node (node (lf 10403045515) (lf 61026049810471) (lf 118211795902611) (lf 3350935)) (node (lf 10182981059645553156114) (lf 4094107701) (lf 123709890863261) (lf 105563317338136)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 4501501008774590709802) (lf 102266258800686)) (node (lf 88859811084653856798556166) (lf 14027399305) (lf 134706416484532) (lf 133055940280416))) (node (node (lf 918828891648401546) (lf 35737416622125) (lf 16443482325) (lf 3244337)) (node (lf 47832446984211) (lf 65424767508519) (lf 15101198496) (lf 105563585773596)) (node (lf 35736342749209) (lf 864795044787683500) (lf 1080994218401956012) (lf 15033172022)) (node (lf 11879653513) (lf 7315529805) (lf 4722911483303528431672) (lf 136355146301546)))) (node (node (node (lf 2617434119) (lf 129204227498123) (lf 62128917192781) (lf 4722929499900524331068)) (node (lf 97316511015049) (lf 106114751766673) (lf 53332287348821) (lf 3309941)) (node (lf 720660063086346376) (lf 136902151184565) (lf 128108608413863) (lf 15704342558)) (node (lf 123708011454621) (lf 581699) (lf 1990771) (lf 123158187999296))) (node (node (lf 92919001391241) (lf 11879686285) (lf 132505178579089) (lf 8658067521)) (node (lf 10134659219) (lf 92487031301390908245950482) (lf 1810525) (lf 128652524994576)) (node (lf 837755303000948874) (lf 549472143847800858) (lf 136904835915945) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 15503909063) (lf 68727597867123) (lf 123159664394326))) (node (node (lf 13624369291) (lf 495422350444281870) (lf 16309215443) (lf 3178773)) (node (lf 99516339658901) (lf 12685058227) (lf 6376054815) (lf 10201374744)) (node (lf 17044242358287) (lf 35738221977629) (lf 129758144512202) (lf 123156980039726)) (node (lf 783718705347707014) (lf 1679563) (lf 8121147479) (lf 15704342629))) (node (node (lf 25840603766799) (lf 35737416622097) (lf 1761367) (lf 3211577)) (node (lf 118207768879239) (lf 531455546046693414) (lf 106993846205060452603936802) (lf 128653330300956)) (node (lf 53330676293663) (lf 1532079) (lf 7584211047) (lf 16107044918)) (node (lf 15637749897) (lf 15906480331) (lf 136905574121656) (lf 16107143280))))) (node (node (node (node (lf 1204359) (lf 58827831877675) (lf 15906611405) (lf 8389615731)) (node (lf 96216999387271) (lf 35737416572945) (lf 4353854988144777773126) (lf 3260741)) (node (lf 1253401) (lf 35737953558581) (lf 133056343859362) (lf 286750)) (node (lf 53328528777233) (lf 576496490458316832) (lf 1974385) (lf 12482797626))) (node (node (lf 10134610055) (lf 8633859947400709554314) (lf 15101206733) (lf 1056863)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 66526963769417) (lf 85771570872336)) (node (lf 1269787) (lf 136901614182553) (lf 127558852591782) (lf 11677319203)) (node (lf 864779649611399312) (lf 1679561) (lf 4501537041969656250418) (lf 133053792796736))) (node (node (lf 1812062219) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 8657969217)) (node (lf 12013723795) (lf 133603213598867) (lf 68725987057693) (lf 85772107743256)) (node (lf 103914386186389) (lf 12550824091) (lf 1080992019110232232) (lf 16241279011)) (node (lf 1482921) (lf 1646665) (lf 112434528969722038816768052) (lf 133055269191766))) (node (node (lf 86321394720907) (lf 11879702695) (lf 1744981) (lf 3309861)) (node (lf 17044108140563) (lf 16443187381) (lf 4722803383716721328160) (lf 136349643374616)) (node (lf 423355409148067854) (lf 106115557187765) (lf 68727060930667) (lf 133052584837166)) (node (lf 3825606697) (lf 129206375243915) (lf 7986798679) (lf 128658296356966)))) (node (node (node (lf 1335443) (lf 58827831861259) (lf 13624729743) (lf 8255332411)) (node (lf 11745222791) (lf 91882494649641645356941328) (lf 118211661586583) (lf 3277139)) (node (lf 84122774184073) (lf 66524816023607) (lf 958565) (lf 12482723870)) (node (lf 53330676293657) (lf 12953559217) (lf 132507057856689) (lf 128655343566906))) (node (node (lf 13355901063) (lf 4094009387) (lf 16174948553) (lf 974959)) (node (lf 7674638256168252850312) (lf 8855301943827497320592) (lf 14832722075) (lf 9664118800)) (node (lf 102814874558611) (lf 33539064487979) (lf 62129454243913) (lf 12483584058)) (node (lf 417827) (lf 1630279) (lf 133605898215603) (lf 15033172035))) (node (node (lf 10403029131) (lf 61026184060967) (lf 12470512450370236071954) (lf 3195139)) (node (lf 14161436819) (lf 8929061900174174208146) (lf 14832803997) (lf 95667712540696)) (node (lf 121508719730837) (lf 1548349) (lf 4501501009324950700106) (lf 1015843)) (node (lf 30239724216359) (lf 15638012103) (lf 136905641074869) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 11745452175) (lf 14832804051) (lf 3244331)) (node (lf 47832447000599) (lf 9002857885867424759956) (lf 123709823778976) (lf 95667980976156)) (node (lf 35736342749213) (lf 103916399599773) (lf 130307900154029) (lf 12885426230)) (node (lf 11342766217) (lf 15772246155) (lf 66528440164409) (lf 15436054630)))) (node (node (node (lf 1543626759) (lf 129204361732267) (lf 13960265870) (lf 4722929499901061333084)) (node (lf 2951695242168969052168) (lf 106114751783057) (lf 118211594469526) (lf 3342691)) (node (lf 101715094446217) (lf 66524816023577) (lf 4353927054535982366758) (lf 15033171998)) (node (lf 123705863938201) (lf 12953460897) (lf 132506990739632) (lf 12483264570))) (node (node (lf 84122371432583) (lf 11611234445) (lf 16174948497) (lf 8658067577)) (node (lf 3422773267) (lf 63225610018867) (lf 14765670554) (lf 117657408552976)) (node (lf 12550643867) (lf 67623924949019) (lf 132506789404873) (lf 15033172003)) (node (lf 1466531) (lf 13490512007) (lf 1099011914909499570) (lf 16241279043))) (node (node (lf 11476787339) (lf 61026049777679) (lf 16309199059) (lf 3211529)) (node (lf 86321931657363) (lf 7852204085) (lf 1008927826794610844) (lf 10201096216)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 130307900334283) (lf 105564793733166)) (node (lf 127005338443943) (lf 15638012041) (lf 136355885252788) (lf 136354475212896))) (node (node (lf 918828892453707914) (lf 62125695688749) (lf 14832803989) (lf 3162419)) (node (lf 30238650327047) (lf 65424767508503) (lf 123709823778976) (lf 117658213859356)) (node (lf 53328528793625) (lf 851282596235411612) (lf 130307833036972) (lf 827446)) (node (lf 15637815465) (lf 6241755149) (lf 4722911483302723125304) (lf 15704490090)))) (node (node (node (lf 9597689991) (lf 129204361715851) (lf 53331750395921) (lf 4612235521360850026556)) (node (lf 97317584773263) (lf 132504104607917) (lf 53332287348809) (lf 3252619)) (node (lf 828750302635278484) (lf 136901614280857) (lf 127008828350631) (lf 16107044894)) (node (lf 106113677861009) (lf 680003) (lf 64329148424243) (lf 12885729344))) (node (node (lf 110511187435657) (lf 15906250925) (lf 132506252353737) (lf 8658034801)) (node (lf 10403094675) (lf 92487031319405306755432466) (lf 68725987057749) (lf 131951059927056)) (node (lf 51129237069837) (lf 549471593488007194) (lf 136905372803273) (lf 15704342563)) (node (lf 1384611) (lf 14430036103) (lf 68727329415253) (lf 14362124374))) (node (node (lf 13624500363) (lf 495422350444249102) (lf 14430134419) (lf 3178789)) (node (lf 117108525703317) (lf 12148170901) (lf 1843297) (lf 126454038577176)) (node (lf 52228882915351) (lf 68723839311925) (lf 129758144512170) (lf 11677769774)) (node (lf 1035920284480454790) (lf 15772262603) (lf 8121147447) (lf 16107044965))) (node (node (lf 25840603750411) (lf 62126769446959) (lf 48934106587207) (lf 3277113)) (node (lf 83573018345606) (lf 531455546046693398) (lf 106994141352965631956762658) (lf 131951865233436)) (node (lf 18143888220177) (lf 12886425774) (lf 7584210991) (lf 16241279030)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 16712106168) (lf 136355683172466))))) (node (node (node (node (lf 1335431) (lf 32438747488267) (lf 14832738445) (lf 8389615723)) (node (lf 9731956871) (lf 62126769446953) (lf 4353854988144777773078) (lf 3293509)) (node (lf 31338296188951) (lf 66524279136309) (lf 133056612294818) (lf 1335326)) (node (lf 53330676293661) (lf 576496490458251296) (lf 62129856946257) (lf 117660227125306))) (node (node (lf 11208351879) (lf 8633913990596238000266) (lf 16174948557) (lf 1007735)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 66526963769369) (lf 9663922192)) (node (lf 32437673631771) (lf 864792845361676440) (lf 127008761233574) (lf 11678277678)) (node (lf 1008911880453062800) (lf 1745097) (lf 134706483716307) (lf 136352327729216))) (node (node (lf 2885804043) (lf 1433647) (lf 1728595) (lf 8657838145)) (node (lf 14161207443) (lf 837768498751226002) (lf 15101305045) (lf 10200793112)) (node (lf 103914386186381) (lf 12550758555) (lf 1117020816129196200) (lf 16241680498)) (node (lf 1482925) (lf 5436416071) (lf 136905641320661) (lf 136353804124246))) (node (node (lf 112709673787531) (lf 97318524477583) (lf 5973385299) (lf 3326245)) (node (lf 17044108140551) (lf 12685058197) (lf 4722803383716452892704) (lf 10201563160)) (node (lf 1318945) (lf 106115557187757) (lf 68726792233005) (lf 136351119769646)) (node (lf 7046897705) (lf 1925323) (lf 7986798647) (lf 131956831289446)))) (node (node (node (lf 89070240874630) (lf 90068884478223274941366282) (lf 13960298694) (lf 8255266875)) (node (lf 783705509597364358) (lf 132503030849709) (lf 14430126278) (lf 3342675)) (node (lf 101715094462613) (lf 66524279136297) (lf 1892455) (lf 12885426206)) (node (lf 53330676293649) (lf 12953559201) (lf 132507057660081) (lf 131953878499386))) (node (node (lf 13356032135) (lf 4094042157) (lf 14027399313) (lf 974943)) (node (lf 7674638256168252833928) (lf 8855301943827497287824) (lf 14161633435) (lf 102264245534736)) (node (lf 10537361555) (lf 33539064422427) (lf 62129454243881) (lf 12886237248)) (node (lf 811043) (lf 56630687883271) (lf 134156727894226) (lf 15435874371))) (node (node (lf 11476770955) (lf 61026184060943) (lf 14430150867) (lf 3293443)) (node (lf 7748434236364146507923) (lf 1089973376418857106) (lf 14832738461) (lf 10200989720)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 4501501009324950700074) (lf 1335420)) (node (lf 30239724199943) (lf 13490512009) (lf 136355885498580) (lf 128657893703776))) (node (node (lf 112711552966797) (lf 792729753094504590) (lf 16443416787) (lf 3309867)) (node (lf 30238650327059) (lf 31339772796951) (lf 15101296800) (lf 10469425180)) (node (lf 53328528793629) (lf 106115557138589) (lf 132507057627309) (lf 548918)) (node (lf 15637749927) (lf 1679437) (lf 4722911483303528562776) (lf 131957099724906)))) (node (node (node (lf 2617368583) (lf 102815948431499) (lf 13557612686) (lf 4722929499901061333052)) (node (lf 79724190736521) (lf 132504104607919) (lf 14430027926) (lf 3309929)) (node (lf 101715631349897) (lf 94300641436780481642561560) (lf 4353927053985891008550) (lf 827422)) (node (lf 106113677893777) (lf 106115288670369) (lf 132506990543024) (lf 12885450816))) (node (node (lf 92919001325703) (lf 15906218155) (lf 132506252353741) (lf 8658067569)) (node (lf 5570256915) (lf 32439284424723) (lf 14765605018) (lf 123154966773776)) (node (lf 12550627475) (lf 549472143847866410) (lf 132506789404841) (lf 15033720928)) (node (lf 1859747) (lf 127008023060679) (lf 133605831098546) (lf 16643981379))) (node (node (lf 13624270987) (lf 216198623455920142) (lf 14295916691) (lf 3227913)) (node (lf 117108257235091) (lf 4279914871868140961812) (lf 6510338135) (lf 117657945423896)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 130307900137643) (lf 11677491246)) (node (lf 127004935774343) (lf 1044949476249747592) (lf 8121147507) (lf 15033401440))) (node (node (lf 1171471) (lf 35737416622121) (lf 16443416725) (lf 3309875)) (node (lf 47832447049751) (lf 65424633258023) (lf 1859683) (lf 123155772080156)) (node (lf 35736342749201) (lf 1581243) (lf 131957301805228) (lf 15435874358)) (node (lf 12416524425) (lf 14027432139) (lf 136905641238713) (lf 133057014022256)))) (node (node (node (lf 10134560903) (lf 129205167022219) (lf 62128917192777) (lf 1056891)) (node (lf 97316510998665) (lf 132503030833297) (lf 66526963769431) (lf 3187075)) (node (lf 828746454143238280) (lf 106115288604825) (lf 127558852821190) (lf 16241279006)) (node (lf 123705863905425) (lf 811075) (lf 4501537042520553046098) (lf 126456722931776))) (node (node (lf 900812294115631238) (lf 12684992653) (lf 123709085524113) (lf 8658034785)) (node (lf 12013707411) (lf 102816485367955) (lf 53332555767837) (lf 133050571571216)) (node (lf 3394471143134332141588) (lf 12685107355) (lf 136905372803241) (lf 15704809578)) (node (lf 1417379) (lf 15503777927) (lf 68727329415221) (lf 126458199326806))) (node (node (lf 7453250302387237781643) (lf 495421800352890894) (lf 133605092909203) (lf 3195173)) (node (lf 117110136348821) (lf 16443154611) (lf 53332555800609) (lf 128653061865496)) (node (lf 423355959239458838) (lf 35738221912093) (lf 129758144315562) (lf 126455514972206)) (node (lf 3825541159) (lf 13758980235) (lf 7986896999) (lf 16241279077))) (node (node (lf 25840603750407) (lf 62125695688721) (lf 52232775721031) (lf 3309881)) (node (lf 117657945956498) (lf 531455546046595094) (lf 106994141370980030466244642) (lf 133051376877596)) (node (lf 35736342732825) (lf 1581121) (lf 7449960551) (lf 16643981366)) (node (lf 1400875) (lf 14832771277) (lf 136905574121656) (lf 16241361010))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a401c45b091d 0x1d52402c6b704fe 0x1ac2403c27f0512 0x201e40386ab04fa) (w 0x202620b83cb0825 0x1d7a405c5d90a21 0x1d8a406c7e70afa 0x2036406857b0b06)) (q (w 0xe22407c07b04b5 0x74428b481184f6 0x205621484129027 0xa241c448178112) (w 0x206e18685f09033 0x139a40ec5010a3d 0x18ca40fc17b09b2 0xc3417d48218af6))) (q (q (w 0x20961f384b09047 0x1052413c1ef0a91 0x10bc1d54829804a 0x74412c482b8852) (w 0x20be20c84e6905b 0xe22418c5a70ab5 0xeb420a483384fa 0x20de29485ee906b)) (q (w 0x1f9a41cc0fb092d 0x1d6241dc5790afe 0x1dfa41ec7670bb6 0x1dc241fc5db0bd2) (w 0x210641f87c70bba 0x210e2ec85dd0eed 0x210c3bf85e70fd5 0x2116104825a9087)))) (q (q (q (w 0x211e0bd81770d6d 0x21260da82c5001d 0x19d2425c4330829 0xb942ea46758d3e) (w 0x213e1e58496909b 0xeaa428c52b0a29 0x58a429c3cb084e 0x215e0ba885581d2)) (q (w 0xe1242cc2d9058d 0x18e40bd885b86a6 0x217e1f386fa90bb 0x21863d483690f29) (w 0x1c22431c43109e5 0x1ccc007486586f2 0x21a621e84f290cf 0x21ae0978133001d))) (q (q (w 0x21aa436c63b0fad 0x3a437c1350e5a 0x1cbc00748718e9e 0x21ce39b800e8e5f) (w 0x1a22396c72d001d 0x21d633383a30ca6 0x103a43bc42b0755 0x132443b48798776)) (q (w 0x21ee21283aa90ef 0x21f639184db0f91 0x21fe38784db0f31 0x40a440c2b10671) (w 0x17a43b648838186 0x17a438948858f32 0x1cac00748878e16 0x1dc418687c68e57))))) (q (q (q (q (w 0x17a43c048898f32 0x1dc424f877e9117 0x15f412e488d8ee6 0x22461918122911f) (w 0x1dcc3cd830d0fa9 0x19ec350865e9127 0x181430c467b8376 0x1cce39981c8912b)) (q (w 0x72244bc6830745 0x1774390474f8e9e 0x199a44dc70b1133 0x12da329c1bb0ca6) (w 0x135c38a466787d2 0x175c3d2489d89b6 0x17743d3489f8f4e 0x17743ea48a18eda))) (q (q (w 0x32400748a38ee6 0x229e280855c914b 0x1e9a454c6350e45 0x1052455c63b0c6a) (w 0x14cc3df48ad8762 0x18d43ea48af8f86 0x18fc3bf48b18c72 0x18dc37048b38ee6)) (q (w 0x53407048b58dce 0x1c220a6c2e708ea 0x136c3ac48b782c6 0x15c04748b98e12) (w 0x12c245dc415081e 0x15e438d48bd87d2 0xd4438148bf8e3a 0x181431948c186a6)))) (q (q (q (w 0x1bb41b087689187 0x1bec1b087f4918b 0x1c8426d87c6918f 0x232e393800e9193) (w 0x22743dd84d90e25 0x1f3426c8718913b 0x233e27c871a919b 0x13e43e748d18e3e)) (q (w 0x234e46884d90fa6 0x1cde39b84d90e0d 0x124a46ac8530b31 0x7bc2cc48d788a6) (w 0xf442a348d983d2 0x1fba46dc5970b2a 0x1f1246ec57f0af6 0x1d8a46fc5e50bbe))) (q (q (w 0x1d82470c7ef0b02 0x2386470857d0af2 0x238e3ac849f0ecd 0x1d6c472c5810f9d) (w 0x10b429a83d691cf 0x8cc120855e91d3 0x23b6200857691d7 0x23be1d383a90889)) (q (w 0xe12478c3bf0829 0x82419d48f386c2 0x71c19448f586b2 0x189440843298386) (w 0x74403d825e91ef 0x23ee15c833891f3 0x23f63c4812706b2 0x23fe02780550149)))))) (q (q (q (q (q (w 0x15d2480c5650a9d 0x16642ca89038802 0x241e0f882a8920b 0x1682484c4a70be5) (w 0xef420b490b8572 0x243e0fc83d6921b 0xcea488c4190829 0xd6430d491386b2)) (q (w 0x245e15c8300922b 0x197448cc69f0c91 0x17c248dc1bb0002 0x16ec390491d8a52) (w 0x168c24182fc923f 0xc343d044838c56 0x247c39149218fe6 0x248e1b08386923f))) (q (q (w 0x2496318827b04b5 0x2493c3591129 0xf0a324c64b0c92 0x129c274464b8796) (w 0x2426188890889d3 0x1052494c5650c35 0x16e430b492b805a 0x24be2dd85a2925b)) (q (w 0xbfa498c2b9066d 0x192c20949338616 0x59c1c2464b882e 0x24de4448384926b) (w 0xe1a49cc46d09a9 0xac417e493b84e2 0x24fe0e582fe927b 0x1b924a0c2710711)))) (q (q (q (w 0x1d9a4a1c30b061a 0xbfa4a2c7930412 0x10b41d5494783a2 0x94061800e9293) (w 0x253615c833c9297 0x18624a7c1d104bd 0x18ac31284c506b2 0x14160db850492a3)) (q (w 0x254e02c805b0ac1 0x185a493c9270ded 0xf9c20b49558ac6 0x157c2b1861a92af) (w 0x15402b856092b3 0x120e2dd848292b7 0xe224aec1d104b9 0xd441c2495f861a))) (q (q (w 0x258e15c82fa92c3 0x259636384d90db1 0x1c2a4b3c30d0e1d 0x16924b4c77309b2) (w 0x9fc12d496b8572 0x1cde39b800e92db 0xbf24b7c0e905f9 0x25ac3c449718572)) (q (w 0x1d6c26c870892e7 0x25de09b84b492eb 0x25e63e784d90e35 0x118a4bdc4550961) (w 0xa84052497d88de 0x2606216841492ff 0x148a2b9c58f0ae5 0xd341c349838396))))) (q (q (q (q (w 0x1a0c34f868a930b 0x21de26388768d17 0x13aa4c3c4ef09e6 0xf9c25c49898862) (w 0xf3c1e681fc9317 0x1d8c13d86bc931b 0x2646123827d131f 0x1e9a4c7c807131d)) (q (w 0xecc20a49938622 0x265e1d88496932b 0x11b42758409092d 0x26664cb84930756) (w 0x105a4cdc45b0971 0x10ac43d499d8776 0x267e029841290f7 0xeaa4d0c3b10755))) (q (q (w 0xd6437949a38992 0x269e29585f0934b 0x21ec4d4c3b1081d 0x26b606184929357) (w 0x123a4d7c3db0755 0x21ec20a49b188ba 0x165c0fa85469367 0x26643cd49b58b26)) (q (w 0xf6c387887f09b2 0x26de1de84989333 0x1c3a4dcc4af0925 0x12d24ddc79b09b2) (w 0x158c30a49bd87f2 0x12462548490937f 0xeaa4e0c49710fd 0xb942e949c388da)))) (q (q (q (w 0x21fa4e2c5f90c02 0x32c24949c7932e 0xa4029872f10fe 0x27064e089990826) (w 0x13ac4d1c4c71345 0x13244e383aa9393 0x26644e084b7098e 0xabc0e182ac9333)) (q (w 0x21ec2278492855b 0xeaa157c99910fe 0xabc4dd4999898e 0x27060e88512855f) (w 0xec424784a91355 0x26ec26484c70756 0x1cbc016848e9357 0x102424749c78186))) (q (q (w 0xabc4e384b49397 0x26ac25a49c79356 0x273402d84b0939b 0x10424e3c9ab138e) (w 0x199c02d805310f6 0xabc24689ab1376 0x26ca4d5c9c7089e 0x113c4d5872f004a)) (q (w 0x26ec4e3848d018e 0x7e42a242af855e 0x186a4d5c5f90bfa 0x21fa4d9c62b0c4a) (w 0x10c420742af855e 0x1b2e365800e90ff 0xe8c00089190d05 0xacc15b891a8d07))))))) (q (q (q (q (q (q (w 0x26ee29589c09233 0x13ba4e3c2e90ba9 0x3a4e6c49308da 0x10f41d541bd837a) (w 0x27461e883aa939f 0x274e27983ff09dd 0x6ea4eac27f04b9 0x16e430c487590ea)) (q (w 0x27660e8830093af 0x1ea24edc1d10db9 0x139a4eec6390c8e 0x116c24949df8846) (w 0x278e23985ae93c3 0xe1a4f2c455096a 0xf9c207435186a2 0x27a61d6887b13cf))) (q (q (w 0x18ac30f84a109c5 0x17e40fc85fc93d7 0x27be03d86ac93db 0x26f425c49f18ea2) (w 0x24262ee8908937b 0x27ce26d80eb02bd 0xce228ec51d0a09 0x175c31949f586a6)) (q (w 0xf441e5852493ef 0x27ee28085ae93f3 0xe12479c63b11e5 0x10142ba49fd8c82) (w 0x2806151859493ff 0x181c2bc85650a99 0x8c1e780409407 0x1662503c1f7140b)))) (q (q (q (w 0x27c40b14a098a66 0x273e21b89ce9417 0x16642c9823d13fd 0x283e093815e941b) (w 0x284629584a70be9 0x284e351816b0d89 0x2bc055801d0081 0x28561dd8498803b)) (q (w 0xfa4cfc05b133d 0x17643194a1783ee 0x152250cc80d0ebe 0x172c2e381c90ad6) (w 0x287607684889437 0x26ac16c856b0391 0x1da250fc5fd13da 0x3dc2444a218c6a))) (q (q (w 0x28960ba89f29447 0x1482513c0f702bd 0x14a42884a298a6e 0x28b625d84e29457) (w 0x1b32517c16f0dd9 0x1a241d14a3182ea 0x28ce30486328d13 0x57a51ac0350231)) (q (w 0x28de0928135145e 0x7242bb81d71451 0x28ee01785209473 0x28e40e18a1b0a3e) (w 0xea428085af0b96 0x28f6295880a9437 0x28fe3af8763101a 0x1392520c8650ea9))))) (q (q (q (q (w 0x162c2fc4a438832 0x291610f88488b17 0x1824523c3590671 0x32400781390ea6) (w 0x21ac37681250562 0x11cc3b485b30e4e 0x18ca435c4b90962 0x229425a4a49901a)) (q (w 0x16bc2db847307da 0x21ae43585550e4e 0x292e247802d0925 0x29362098029081d) (w 0x2934527c41909c1 0xef4012841694a3 0x28cc3a94a53936e 0x29562f28769068a))) (q (q (w 0x29463ad84d714a1 0x295626b8a550ebd 0x2954406858b1499 0x16cc3ac8a5111c6) (w 0x131c239875b1496 0x21ac25c84b10976 0x10c4526486b87ce 0xd261a4822094a3)) (q (w 0x2794258805b1149 0x286c2d785b708e6 0x21ae393886b0a02 0x16bc2d98501143d) (w 0x21ac51087670b8e 0x16e430a486b8e4e 0x286e31b8632914b 0x287e2078a4d0785)))) (q (q (q (w 0x295602a8a450441 0x12c21a4c0590691 0x21ac1d5840507f6 0x295e1a9833690d7) (w 0x1aac52cc1790e11 0x100422d8a1e94b7 0x21ac22a83ab07f6 0x297e22a83aa94bb)) (q (w 0x59c0b781510dd9 0x298e47184e294c3 0x14ec29081eb0c01 0xeac2b681c894cb) (w 0x1d42533c46f0b92 0xd2425b4a698bd2 0xfec202856d0ac2 0xd2628084550756))) (q (q (w 0x16429081d7001d 0x299c2b084b70a76 0xeac2d883fb080a 0x1c9c22a84610692) (w 0x299e52e850110d6 0x149a535c3bf0a4d 0x28ea413c51f104e 0x1640e2800f0a92)) (q (w 0x16c42b084b70baa 0xeac1a483fb080a 0x299c413845508c2 0x2974280886b0e4e) (w 0x28ee29985f88693 0x149c52ec0270829 0x15a452f4a67877e 0x1c221a4c86b0692)))))) (q (q (q (q (q (w 0x3c07c886b9462 0x252c2494a318e4e 0xffc3938413133e 0xeac4de83e10962) (w 0x29b6074815e9297 0x29a537c6370ed1 0x3dc51b4a71806a 0x18cc30487530e12)) (q (w 0x20341d584d7137a 0x1d443af87590bca 0x29ce1ee8a1e946f 0x1d6c53ac3ab10f6) (w 0x1d8c537894b146e 0x1a1c1d1494b8ed2 0x16dc16f85d48d0f 0x18f42f74a378b5e))) (q (q (w 0x16ca53bc52b0bb2 0x8c40e48a550b92 0x29342c985970a7e 0xf74213855f0826) (w 0x5d40c68a4094ab 0x145c0f185309483 0x1c9c52a41e38a22 0x14c64a583ab0692)) (q (w 0x26d252ac17b0e11 0x252c1d58349084e 0x1a2c1d145318a62 0x252e2e389aa8d17) (w 0x5e43aa82a70d55 0x29642724a7982f6 0x10d453ec6ab14f7 0x3dc17e4a7f8832)))) (q (q (q (w 0x2a0e09c84b89503 0x14c629884731049 0xb1a542c0dd08f1 0x1640648221038e) (w 0xf9c2af84b90686 0x14c42d983490e4e 0x1c9e0ff83368a63 0x1392543c0f70ea1)) (q (w 0xac419b4a898976 0x2a3626388249517 0x882547c16f02bd 0x1d521a0c3410466) (w 0x13aa548c60913ea 0x2a561fc8a9387ee 0x156a54bc3bb091d 0x14c41a4850107ce))) (q (q (w 0x2a6629985928a63 0xe2254dc6390ed1 0x6dc2814a9d8616 0xb360da82cc8a07) (w 0x141a0edc1b103b5 0x6d41654507836e 0x8860d982208597 0x89a111c1b30445)) (q (w 0x6cc11242278366 0x7760d881dc844b 0xb22167c1b5059d 0x6d416342c9836a) (w 0x21660da8858858f 0xd024c7c37f131d 0x6ac1074341836a 0x207e323881e841f))))) (q (q (q (q (w 0x1712108c1ab0421 0x6b415e45c58a1a 0xaee0d682ba857b 0x112a226c39d0899) (w 0x6a40e9444b873a 0x13f60d784fc83a7 0x13fa27dc1af09f5 0x136442b44ff835e)) (q (w 0x235e07c88d690af 0x2422474c3b311d1 0x190c4ef49098c7e 0x120e2ed848293bf) (w 0x122247ac60911e9 0x191c2714a9f89ae 0x27d630489f49543 0x1442551c4d902bd))) (q (q (w 0x17a45114aa58af6 0x284631f8a109447 0x18ca50ec4a11439 0x22e445b4aa78bd2) (w 0x28e60038a389553 0x2327c64f0001 0x193400046518ca2 0x193632e81ba8003)) (q (w 0x6ea32ec65f0375 0x198c0dd465f8cc2 0x6ee33281ba8cc3 0x1a4a1d1c6850745) (w 0x1a7c33546638d3e 0x635080008ccb 0x195a32ec6a10cb9 0x1a7432f46578d3a)))) (q (q (q (w 0x198634c86608cbf 0x193a1d1c6990745 0x1a44343464f8d22 0x19e634086788cd7) (w 0x3a328c6810ca1 0x70400741b18362 0x6de0db800e8383 0x3a0d9c1b3001d)) (q (w 0x6fc00741b5836a 0x1a06383800e837f 0x3a342c73b001d 0x1d0c00746878e8e) (w 0x1a4e375800e8d23 0x3a34cc74b001d 0x1aa4007469d8e7e 0x1e00381c8801f))) (q (q (w 0x722005c00b0391 0xe7c27e400d801a 0x13ee1cf84fa8393 0x72227ec39f09fd) (w 0x142427d41c98a12 0x13f628484fc89f7 0x208a27fc4010ae5 0x136c51345738bba)) (q (w 0x1a8626d8a228d3f 0x2872354c5d91421 0x297c29846eb8bd2 0x104c02a88ca8e0f) (w 0x14c422d8a748e77 0x216239fc7070752 0xefc41385fd0686 0x11bc0d985b11312)))))))) (q (q (q (q (q (q (q (w 0x1741d5846d08b2 0x156c29888a7152a 0xd0e39f83490a02 0x166239fc57f0c65) (w 0x15d411e81c30a8e 0x262445c8a188e87 0x6d430386351496 0x171c1f487690ece)) (q (w 0x16dc2d780c90962 0xeac22a89e5098e 0x1d1e1a187610a06 0x1d2e00580070369) (w 0x13aa411c4050b2d 0xd4c1c34a11884a 0x28762f387509433 0x19da510ca210ecd))) (q (q (w 0x2a4c25846778c9e 0x13245084a238992 0x289e1ed8a1e9423 0x1d8a3a3ca110e8d) (w 0x297e21b8a1194de 0x181c3194a9389d6 0x278e23689e2952b 0x2aae2d8846f0b6d)) (q (w 0x1c22556c8e10c65 0x29a43194aaf82c2 0x2ace41e86329563 0x164c2cc823d0ae9) (w 0x2ade18a8384956b 0x2ae63b08a030ec5 0x13c409d819b1521 0x1d4c0928ab90862)))) (q (q (q (w 0x2aee16d82c69523 0xd140648a910ed1 0x12c425a88bd07b2 0xeac26385b30562) (w 0x2aca548c4f70686 0x1da44708607152e 0x2a44559c5c71312 0x1d1c1d584c70ec2)) (q (w 0x2acc2d74a918686 0xeac26387611522 0xeac22a83430e8e 0x115454b88b89523) (w 0x2a461d587471522 0xe1a559c4f71405 0x171c51d48c5918a 0x2afe2288a96957b))) (q (q (w 0x13c2560c3bf1195 0x1541124ac38332 0x2b1e4a08596958b 0x2c00680071195) (w 0x2b2e2ee86329593 0x2832566c07702c1 0x24ec2cc4acf8a66 0x3dc0b1493b8a66)) (q (w 0x2b4e307863295a3 0x27f2543ca8710c9 0x4d43a94ad5869a 0x23cc1c286ed06a6) (w 0x10dc4708ab095af 0x104a558c7610c0e 0x3ac0b1807707b6 0x59c0d087090d9a))))) (q (q (q (q (w 0x2ac62648ab109e2 0x4940c489f30e11 0x59c0ca88c493e7 0x263c4f986cd13a6) (w 0xfdc21b86ab096e 0x2ab221bc4c90872 0x10dc275498f8c0e 0x1da42648ab10eaa)) (q (w 0x116c1fb84b0886f 0x1d624f9c4c909d6 0x2a441a189f3086e 0x116c1ed84b0886f) (w 0x2a4421b84c91172 0x2882548ca11086f 0x10dc1d58a91157a 0x2b3c3b34a918e8e))) (q (q (w 0x29bc3b487630c6a 0x2a4452f87470686 0x2a4c5484343886e 0x167a1a1c343086e) (w 0x11cc4d5443789f2 0x1d442f186328e8f 0x29be075848694bf 0x1b343848a918946)) (q (w 0x8dc2bb4a93832a 0x156c56cc5611563 0x2b764cc84ee95b7 0x262256fc0270361) (w 0x15c4654ae19332 0x2b961f384b695c7 0x20d2573c5bb14ed 0x182c556483580ee)))) (q (q (q (w 0x175c4128ae98ec2 0x1da40b3892295d7 0x1d5440386ed15db 0x1b340d0819f032a) (w 0x232a577c7630946 0x16c2498a4b0186 0x2bc622784b1096a 0x18ca579c9990756)) (q (w 0x201c5764af58c16 0x1bb421981a10eaa 0x1d8c57584471526 0xeb44ab4a938bae) (w 0x1b34537870895db 0x2bbc57584471526 0x13bc2758af30eb2 0xd0c3b285d71332))) (q (q (w 0x2a4e181838894df 0x12bc4cf8a4d1195 0x2b84537876695d7 0x2b86306863294df) (w 0x185a577caf11171 0x2bbc5374af38aca 0x27f2537c9990756 0x178c3a84af786a6)) (q (w 0x2bee54985fc95f3 0x12d257ec5df0c65 0x2b5c3aa4aff824a 0x1da42fe83030726) (w 0x2a341f3846f096e 0x17844c48ae902ce 0xd0c3b28af10eb2 0x29bc1d5899915ba)))))) (q (q (q (q (q (w 0x2b5e1f38ada94df 0xeaa56dc1250d3d 0x26664cc8a6f15de 0x1692537c0290931) (w 0x7ec0904add89ee 0x2bbe2dd861495d3 0x125a580c3b70a3d 0xf2c2c94b03876e)) (q (w 0xf442ca4b05879a 0x11442494b078b2e 0x2c2e2808a369613 0x232a586c5010ab5) (w 0x13dc28f4b0f825e 0x2e42254b118b3e 0x156a05cc5a10b3e 0x232a589c56907c2))) (q (q (w 0x12c425b845d0266 0x2c5e1b7800a962b 0x21aa58cc3fd014d 0x76a435ca3101f6) (w 0x5ec1c24a318056 0x2e634580b89637 0x266a345c1e903b5 0x18143b44b1d8266)) (q (w 0x4e41f684b6963f 0x8dc1d285769643 0x140458685610692 0x2c9616f82c69647) (w 0x2c9e29383cd0a41 0x2ca611b805d0449 0x2a3a595c3c1092d 0x3e44654a8f824e)))) (q (q (q (w 0x32c2314b2d81f6 0x273c2754b2f896e 0x16cc09288809663 0x8642bb4881896a) (w 0x2c8c2548b0a9667 0x1584599855a966b 0xe9429a8ab49667 0x2ce61ec84b6966f)) (q (w 0x1d84470860b13ed 0x2cf626284e49677 0xe9c59fc53d1389 0x2d0e18183849683) (w 0x2d1626784cd0755 0x2d145a3c5391389 0x61c5a4c6ed099a 0x2ac25a5c8650eaa))) (q (q (w 0x2ac62ad8561080a 0x83a49dca431275 0x2712521c65f0cda 0xbc0ed4b4d879a) (w 0x27125a7c5210a3e 0x2d462998a3b08de 0xeaa5a9ca65169d 0x14f41d54b5587c2)) (q (w 0x15b402c822096af 0x147a5acc55b0ac2 0x14e45804b5b8a72 0x111c57f869e9603) (w 0x2d7623989c495ff 0x2d225afc5331476 0x49c19d4b4982de 0x2d8e2e985fc96c3))))) (q (q (q (q (w 0x12c25b2c1f11591 0xc8c3004b2f965e 0x254084816296cf 0x2dae09784b496d3) (w 0x2c541f188cb08ba 0x2a1e543848896db 0x27125b7c53316a5 0x27125b8c3a707a2)) (q (w 0xba42e94b738a66 0x2dde01d812096eb 0x2de61d383a91331 0x26ac2a281c50ba5) (w 0x287650e875e96f7 0x16da5bec50116a5 0x6345504b7f88c2 0x2e0e1a9893a9703))) (q (q (w 0x1d62564c56f1591 0xd141634b8594d2 0x2a8a5c3c2d90192 0x22942fc4b8981c6) (w 0x2e2e1ff83aa914b 0x16ca54aca950ec1 0x2925c6c5c90582 0x15ac5b24b8f80d6)) (q (w 0x2c025b2c5930b32 0xea45974b018a02 0x14645c8cad71562 0xf9c50f840f0a66) (w 0x2384299875e9727 0x147a5cac7610afe 0x1dc5574b978776 0x2e661ed8b2e955f)))) (q (q (q (w 0x17f25cdc2370441 0x19743384b9d8b9a 0x20a424b428b8516 0x2e5c3af465d877a) (w 0x1d842838b950afe 0x20a623783aa8ce3 0x2e7e04380831195 0x103c20b841914fa)) (q (w 0x19c457a4a7d87ce 0x117453e86718ec2 0x2be43ac8a970776 0x11bc4124ba18eca) (w 0x17e44e28ba388e6 0xf9c20783b31726 0x2d265a48b4a9727 0x17e45cf8519082d))) (q (q (w 0x11bc22b88ef15ae 0x20945978b510752 0x2e4c20c84e51692 0x1d6c5d0847b07ce) (w 0x1d843058a5e9693 0x12c422b8b9e94bf 0x2d4a5a5c413165e 0x2d242838a5f172a)) (q (w 0xd1c25c4a5f8eca 0x154465822108ba 0x2bc25a4c65d0826 0x2dc42c583ab08e6) (w 0x8dc5a4840111da 0x19c41f3855b0ac2 0x19c63b28af90eb2 0x287c20783a71699))))))) (q (q (q (q (q (q (w 0x2e8c2c54b4987ce 0x2dc447683ab169b 0x158411b8b490802 0x2d2628283e70ab6) (w 0x1d845c9c60b0e7d 0x1414338847b1692 0x1d9457c8a5f0ebe 0x197457184148ce3)) (q (w 0x2e4252fc3bb10f2 0x8c08f4af987ce 0x12da5a4c3c3005a 0x31c24b4b91968a) (w 0x297e54b83bb14be 0x104a435c86b092d 0xfac2b08b9580aa 0x2a5c22e8a7c9743))) (q (q (w 0xecc2074a7d8776 0x21945a28a2e974b 0x295435587551696 0x103c1d984e314b2) (w 0x1d6a5d3ca4f145f 0x18145774a7d94fa 0x156c2b187691753 0x19c43b38a7d0a0a)) (q (w 0x2e9a53ec3e70eca 0x2bbc3b44ba787ce 0x2e9c282855b0ac6 0xf9c53e88e3163e) (w 0x1d9433887670eb6 0x125c59686cc94fb 0x32c5754aef894e 0x2bae1f38825096e)))) (q (q (q (w 0x297c20c84e10eb5 0x2bbc00181da963f 0x149c0f78b1f15df 0x1d9c3ad83bb172e) (w 0x2c7e53e85070ce2 0x76a596c5d71559 0x10540f78ba7804e 0x20da5d5c5270a3e)) (q (w 0x20de3b48ab50b76 0x20da06bc0d7019d 0x28bc1ed8b3b0bae 0x16ec44a48378eca) (w 0x238c5278836912b 0x19c43b3875b163e 0xfa4435483794fa 0x1cfc3af486b881e))) (q (q (w 0x1d843058837145f 0x19c43b385d714fa 0x161c30a46718eca 0x2c422c3c5bb09c2) (w 0x14c241bc485075a 0x11641d54a7d8762 0xecc46585311623 0x1a6c2e24b1f877e)) (q (w 0x2afc1d545c58cd6 0x297c3558429085e 0xf9c591469b94b2 0x263e4c787609647) (w 0x1d8259dc461173d 0x2eb63b486071646 0x297c20c869b09c9 0x2eb45918aad170a))))) (q (q (q (q (w 0x2ebe1e6840e8d37 0x232c5d8c3eb0825 0x171c2d74bb3973e 0x123a5dbc451176b) (w 0xed45d94a7d94fa 0x2ece5cf842f082a 0x2ecc20984290e0d 0x29225d9c3e7173e)) (q (w 0x4dc25c4a49943a 0x108c53d4bb988c2 0xf9c5dc8bb30d56 0x1d8c52486090ea6) (w 0x1d6c33887690d36 0x1a6c4068a1d152a 0x1a6e338875b0ed2 0x164a40ac3dd1029))) (q (q (w 0x109c4a44a1d87f6 0x2a5c2d38b969293 0x2ad2524c5331476 0x29ee1d5842d0a7a) (w 0x157c213865d0e75 0x117c22883490756 0x10b44d4434994fa 0x2a5622f84928e77)) (q (w 0x2eee3b086070e7d 0x29ca5bec53316f9 0x17245b24a73874a 0x2b225b2c5f90c02) (w 0x166455a85c903e2 0x14cc51d86010b26 0x1d843038a2f1593 0x14f41f58348977b)))) (q (q (q (w 0x117c32e8b651196 0x29f4228894914fa 0x181c5248a2e977f 0x2efe3b38bbf0ec2) (w 0x2efa5e0c0c510b1 0x1d7c3b487510bce 0x1c1a524c7671492 0x2df45398b650a7a)) (q (w 0x1d645348769177a 0x1922383c7671492 0x29fc3834a49816a 0x1c1e34d86710eb6) (w 0x149a53fc1f10b31 0x14c25dec8cb004e 0x25225dfc3ab08a2 0x2f0e54b8a5f08a2))) (q (q (w 0xd261a483dd177d 0x197420a8ae3081d 0x117c1a4842d0762 0x1d7c2ec8bbb14fa) (w 0xfec3a143499786 0xd261a487688e87 0x2c7c22c8bbd0829 0x14045898ba10756)) (q (w 0xf9c50f45318a62 0x238c527853114fb 0x90c53045318bd6 0x3542ba8b45025e) (w 0x5bc2cb86ed07f6 0x2e7c3aa8709054e 0x298620a840f14aa 0x2ad2543c3ad150d)))))) (q (q (q (q (q (w 0x29543aa4a1d943a 0x1aac3668a61150e 0x1d642718a591482 0x14c42f588e3107a) (w 0x1d0e3a189b48a63 0x14c241ec5371401 0x14c62f588e3149e 0x298a500c5b90b65)) (q (w 0x1c22527c3490bd6 0x279c1e688d514f2 0x105252ac42d074e 0x140c1e68a371676) (w 0xf44748a55156a 0x296452086ab0d9a 0x293c21683a7074a 0x19c43ad83490a62))) (q (q (w 0xd2638385eb0d36 0x29ea298c3f91385 0x2af45648671884e 0x23843028afc8d37) (w 0x23a62998b968e0f 0x175c2ef87670ebe 0x14442948ab49387 0x105420983ad07b6)) (q (w 0x149c29b8aee949f 0x2b5a52ac3bb172e 0x94595850516b2 0x2c5409a83bd082e) (w 0xeaa530c3e7096e 0x149c1e8802b16da 0x2e5c5788a5f092e 0x141c383875f0776)))) (q (q (q (w 0x131437684bb14c2 0x1d943ad83490ed2 0x298e1df841694c3 0x4cc47788cb173e) (w 0x12dc59785050196 0x2bac41283e715f2 0x29843ac85e1155a 0xd2426286ed0976)) (q (w 0x1da43b286050eb6 0x1064273875a94c3 0x2a1e1a484bb15d6 0x156c2b0856b0441) (w 0x2a1c4718a3b0a0a 0x4d4099844f1746 0x109c21684b70756 0x12ec575882507ce))) (q (q (w 0x1d6c1a484c50dda 0x1d9c2dd85ee9593 0x270c5cb88e90a52 0xf6c2278a7a95c7) (w 0x58409284b7096a 0x28ba577ca4f00ee 0x1d843b4860515c6 0x1d9a571c7591386)) (q (w 0x19c2474c8e914aa 0x1d842bf8aef15e2 0x16ec25280b88ce3 0x1d7c27c86710ece) (w 0x1d644e18ae311d2 0x12f425d87570eba 0x18143ad83490982 0x2dba05cc7610ed2))))) (q (q (q (q (w 0x2c3c25a44a58a0e 0x20dc1df8447117a 0x17842f785290a3e 0x181426286ed0976) (w 0x1d9c3ad83490b76 0x2b2428380b9094a 0x28bc3b28a610ed2 0x2e42f087610c0a)) (q (w 0x29843b48ac90a0e 0x11452444a58eca 0xebc2d2816302be 0x15fc0f1847d0902) (w 0x1a5c5b7875f09f2 0x238c24e88970cd6 0x11ec2f084a5093e 0x2b243b085070172))) (q (q (w 0x1d5c3ae8a610b0a 0xd2426084bd0e4a 0x1da43b286050eb6 0x78e3028aac8173) (w 0x26da05cc0b90e11 0x4bc38488cb1712 0x116c45e84b5024a 0x2e426286ed0976)) (q (w 0xebe3ad83490ed2 0x11845b54481970a 0x19ae1df8524894b 0x10b429a8a5d0a49) (w 0x115446583ab077e 0x12dc25a83e907b6 0x49455784148ce3 0x19c409988cb077e)))) (q (q (q (w 0x12942408a87131e 0x1da426286ed0172 0x20bc1a484bb0eb6 0x2a1c5dd44818eb6) (w 0x1d64240875f0bca 0x2ae2240c769075e 0x12dc33883d907ce 0x2c8c55646718ed2)) (q (w 0x1a5c5be869a8d2f 0x19c409a87530c12 0x12942cd850f0392 0x1d6c3b484c50dda) (w 0x2eea338c3490976 0x1a5e3b484b707ce 0xcf419d83550575 0x3c40b08651008e))) (q (q (w 0x182433c815f01ee 0x1d4c46587090022 0x1a5c09281350266 0x198c53486710ebe) (w 0x238c24e8689112e 0xebc3ac84a50902 0x130437680b90b36 0x1d743b484c5097a)) (q (w 0x12ec3ad87250eae 0x31c54b40b98692 0x2852078c3bb092e 0x28c215dc0cb0186) (w 0x149c28f849703de 0xc9430043af8776 0xecc5ad44818a76 0x19c60928aae8cc7))))))))) (q (q (q (q (q (q (q (q (w 0x105233cc4010755 0x297c3ac4697876a 0xeec435469b8bc2 0x12ec57581e28e4b) (w 0x2daa0f1c3490d36 0xf6c46583ab08ae 0xefc3558b4b07d2 0x141c3928bab14b2)) (q (w 0x2bac0f18b3715d6 0x2e426286ed0976 0x1d943ad83490ed2 0x15340978b3883c7) (w 0x165c5278563173e 0x13e42bf870914f2 0x1d843af85df0e0e 0x181425d8aeb03c6))) (q (q (w 0x1bb452c86ab0eca 0x2e41a48769098a 0x10d453041e38eb6 0x2e452c86ab03c6) (w 0xfa456041e38eb6 0x1d6234dc413082a 0x10244658839154e 0xeac22a84b1117a)) (q (w 0x1d4434d8429085e 0x1b3452c86ab173e 0x1bb425280b91482 0x23845d684bb098a) (w 0x78c3ad83491646 0x2e7c52d47078ed2 0x1c1c21a8a5a8e4b 0x78c25287250d36)))) (q (q (q (w 0x12ec3b484c50dda 0x1a6e3ad80b90692 0xb41d580dd0235 0xf6c46583b50046) (w 0x59c209841507d2 0x12943928a410d9a 0x1da426286ed03c6 0x1d6c05c83490976)) (q (w 0x179441c87588e0f 0x22f420488cb0c66 0xeac30384550962 0x2ecc214842f0ec2) (w 0x2e452086cd0d56 0x131437681e3094a 0xd2425d875b0ed2 0x2ecc3b0857f0e0e))) (q (q (w 0x129405c8a590d56 0x78c25d84c50dda 0x1d7c3ad83490ed2 0x25c08d40b98d36) (w 0xec422f848e83c7 0x1a6e0758aa88693 0x2de4355c87b09d5 0xdbc0a747078172)) (q (w 0x2e426587068e4b 0x103c1f38b2c8e0f 0x13245cc47538ece 0x1dc07188b68ebb) (w 0xec420a840f0922 0x26640b38b7910f6 0x2ab2248c0b90992 0x17842cd850515f2))))) (q (q (q (q (w 0x13cc27584910eb2 0x181405c8b7910f6 0xecc3a9482f8ed2 0x18142cd882f168e) (w 0x13ac26489990ed2 0x1d4e05c8b7910f6 0x2d023aac8c50ea9 0x26fc582482f8b36)) (q (w 0x2de443d83e7081e 0x17ba41bc5bb0c0a 0x13e4405859f08fa 0x28343af85290afe) (w 0x16ec41b8761166e 0x1d642f0882f0ece 0x13244cc87530922 0x21ec27984eb0976))) (q (q (w 0x1da430280b916f2 0x17be1d9850488fb 0x21ec275849109e5 0x12e2248c0b916f2) (w 0xf342fc85a70ce2 0xf9c56b840f0826 0x21ec2798167074a 0x1d9405c834316f2)) (q (w 0x12445c28aad08fa 0x13dc4f48a3e8ce3 0xd0c1d28b3515ae 0x21ec275847d0eca) (w 0x19c43b380b916f2 0x19c62488b85155a 0xe9429e8b6514f5 0x1b3434d87088ea7)))) (q (q (q (w 0x1d543ac81670342 0xf3403b859904e2 0x2de443d840f0826 0x140c51b469b82ce) (w 0x1a6c1f384a9166e 0x1c1c24886710ea6 0x13cc23e87650686 0x2e45bc887b09d6)) (q (w 0x1c2456887588923 0x104c3a883b100ee 0x181c3b083e7081e 0x21ec27981670922) (w 0x1d941a1876916f2 0x123a05cc0b908fa 0x18021a1c45b0762 0xc84300447d8726))) (q (q (w 0x1d8c3a98b3e8923 0x13243b483ab0c6e 0x2a6c3ad84eb098e 0x19c42188a108ce3) (w 0x2e45108a9b0eb6 0x19c627b85128173 0x209a34dc3fd00e5 0x31c0d847078a02)) (q (w 0xef424b47538056 0x1d6e51684b68eab 0x1d7e42083bb1085 0x1df23b0c55f0ef1) (w 0x131455047638b66 0x1da618a877e8ecf 0x1d8a405c5010ac1 0x139a3b1c5b90b76)))))) (q (q (q (q (q (w 0xe1a41bc4a109ae 0x18243b5486b8512 0x23163038928916f 0x1942465c27d070d) (w 0xe12471c1290256 0x1932189c31306ba 0xeaa139c27304ee 0x13ac13bc4d309a2)) (q (w 0x134e2ef8ae086bb 0x1802474c3dd102d 0x24a65028a0703f6 0x263e006800b0e55) (w 0x99e01382670d15 0x263a345c2690b2d 0x22c20b498f800e 0x26fe1a6833a9333))) (q (q (w 0x12c228ec59b0a39 0x13c24e1c4b70196 0x7cc50249e98866 0x263a0f9c0a70156) (w 0x55a503c37106de 0x72508c155017a 0x288605781fb07aa 0x1caa516c1ef03b9)) (q (w 0x2b62517c0870106 0x2dfa51fcb0d0a02 0x16c2520c72b1092 0x138a524c2c10b92) (w 0x8fc0394a558c72 0x1caa52cc15102a6 0x263a52dc0c3133e 0xeaa52ec319063e)))) (q (q (q (w 0x11744d64a5f8766 0x25b2534c89d14c3 0x10042af871d03fe 0x25d41d58507084e) (w 0x113c42785270d4e 0x9c043808d08b6 0x14c39b8a53004a 0x21e41dd841700ee)) (q (w 0x136444e86310576 0x29e60e8896892db 0x22720c2c1850dd1 0x23c2094a878eaa) (w 0x256446289789537 0x4e402c870d06b2 0x292c39186e90e6e 0x12e425d8b450186))) (q (q (w 0x1c7431586250962 0x22741d5844f0926 0x22741d5844f1396 0x2566214842f086a) (w 0x104a550c0c30e6d 0x1042554c9590106 0x12e2556c3bd010e 0x2ae622e8aaf935a)) (q (w 0x2aa439b4ac1913a 0x256444e8aad1582 0xef404384149553 0x2ab45308736955b) (w 0x2aa41f4889d12b2 0x18bc3188a4e9583 0xeac4f288d3149f 0x23341f3850307b6))))) (q (q (q (q (w 0x10541d88ac10776 0x2b0644e8aa912b2 0x1174560840d091d 0x256444e8aad0e6e) (w 0x972560caa907d2 0x2ab439b4ac98396 0x2b86247889c95b3 0x29844f288d31405)) (q (w 0x233428187370756 0x22741dd83bd0762 0x1c8c1f483db07b2 0xf9c4bc8ac10e3a) (w 0x279451b4a619552 0x129c573871f08b6 0x2b62560c7230e42 0xfa44ac889d1362))) (q (q (w 0x25424acca611552 0x2abc39b4951923e 0x26c644e8ae1077a 0x2544530cb5d0bf1) (w 0x18bc31885110a52 0x2d1437483ad0e46 0x1c7c38a889d0762 0x1c341d589e311a6)) (q (w 0x12e44cf813907fe 0x2b841d8850f0a06 0x26c445e89b1113a 0x1c744d58ac092a3) (w 0x11cc4698a4f0a1e 0x143c28184ad13c6 0x235c4b2840d0812 0x1cdc1d883db0756)))) (q (q (q (w 0x2b841de895107d2 0x12d24d8c715113a 0xfa439b89b1135a 0x227457083bd12a2) (w 0x26c65bd89c492a3 0x18bc527c91f0b3d 0x16f443a4aa98c56 0x153c2cf82050b7e)) (q (w 0x16fe315862f0c62 0x21d6045808d0e6d 0x14b6297852d0b7d 0x2832297c42d081d) (w 0xf7c4cf84b71456 0xec439b88530756 0x18bc31883ad077a 0x116c469844f08ba))) (q (q (w 0x293a2dfc89d12a2 0x18bc20783db14f6 0x111c2df89490c56 0x116c469871f089e) (w 0xeaa2dfc89d12a2 0x945434a0d96e2 0x28341d289b0949f 0x283644e845b089e)) (q (w 0x283450183d9081d 0x25e43918aa90a1e 0x1c7c46985bf0e3a 0x2544223889d08b6) (w 0x28341d889b0941b 0x1c7c46985bf1552 0x2544223845b089e 0x2e822dfc50f113a))))))) (q (q (q (q (q (q (w 0x1cdc1d589518802 0x156c44e83bd0762 0x1cec1d54a0d87ce 0x28344f3840111da) (w 0x14142ad8561046e 0x227422e845b089e 0x158c48a4a8787ce 0x16409c855f0e1a)) (q (w 0x189424980c30e6e 0x12e425d8a530c56 0xec45a286e907ce 0x2a1c412889d091e) (w 0x16fe28787230b7e 0x125a554c9d50e39 0x149c557c48f0ea6 0x1c641dd8ac18a0e))) (q (q (w 0xfa41f3889d0b7e 0x16fc38c83bb1006 0x117439b4ad9913a 0xeec20b848f149e) (w 0x227456c85bf0e32 0x10145a284d4949f 0x123c2af84b7089e 0x21e44fc85270a0e)) (q (w 0x15438a896d1336 0xeec56c8417149e 0x2b8e2df8719113a 0xffc1d5873b1551) (w 0x105c03b8879096e 0x256435386310776 0x22c4ba871512da 0xeec56c8417149e)))) (q (q (q (w 0x72c2df8719113a 0x113c54b495995c6 0x16fc38c895912db 0x24fc29345bf913a) (w 0x256654b889c927f 0x1e242d9835913ad 0x1bdc39b81370192 0x12ec1ff8b45133e)) (q (w 0xf6c4de84b10fae 0x16fc26c862b0c4a 0x227457083b1077a 0x4e4523878893af) (w 0x1bdc06182b10e6e 0x133424985b3024a 0x20945d1899b0fae 0xeac1de862b07ce))) (q (q (w 0x227457083b113ae 0x1cda527c5bf09b2 0x278c24980c5117a 0xeac52785031556) (w 0xec41de895913ae 0x23f24ebc89d15c2 0x13643eb87d30c56 0x24ca47ec9690b7e)) (q (w 0xddc4ba82af03a2 0x233431788fd06f6 0x124c37b80e312d2 0x275c2df84d9099a) (w 0x1cdc46b896512b2 0x23f644e8ae1077a 0x12d2527c2090aa5 0xef439b88fd14d2))))) (q (q (q (q (w 0x236a47ec89d15c2 0x249a554c1c3051e 0x1802493c4bb099a 0xeb431786311456) (w 0x256446689d711a6 0x18945794ad995c2 0x2492571c3590c56 0x25d4157820900f6)) (q (w 0x7c4005828f053a 0x1adc30b85630b2a 0xd6457187d1086a 0x12cc099899f0dee) (w 0x17e453085b90b9a 0x1f5c4eb862b0c4a 0x16fc26c83e915b2 0x18c4515897911fa))) (q (q (w 0x275c46983ad0c5e 0x24965708959119a 0x16fc26c8625124d 0x24943ea88bd0b76) (w 0xfa43eb8a830f12 0x13644eb87d311fa 0x16455048fd8b7e 0xf9c2b084b90926)) (q (w 0x227457083bd11fa 0x23f64ac89d70a0a 0xffc4cf8a690e6d 0xf6c25c83bd0962) (w 0x2b841d888fd0756 0x14c25b48fd913a 0x105c01289258e6e 0x23f422e8927892e)))) (q (q (q (w 0x14b45524959913a 0x1f2c3d6862f0aca 0x116c3e984470e6a 0x16fc26c889d11fa) (w 0x1e243eb88cd07de 0x25e446984b70272 0x23342828737141a 0x25641d683bb077a)) (q (w 0x116c22e84270fa2 0x227447e844f0756 0x104a1f7c5bf09b2 0x11741f7865d124a) (w 0x249a1f7c89d11fa 0x23f422e83ef0762 0xc2c47b43ef913a 0xdec1bb8975055e))) (q (q (w 0x10bc35b817112d2 0xfa439b883912ca 0x113c1d583b108ba 0xfbc1ed84d911fa) (w 0x18bc4b985bf113a 0x25a43e984470c56 0x2abc4fc88cd11a6 0x113c1ed83ab0762)) (q (w 0x116c2df84d907d2 0xfbc1f3889d11fa 0xfbc1f487370cba 0xfbe44e88fd08ba) (w 0xeb4045881312e9 0x293420784130e6e 0x233422e862f0c62 0x23f41f784a910f2)))))) (q (q (q (q (q (w 0x2a1c4698969113a 0x12a443c88cd08b6 0x14b644e88fd07de 0x97239bcac913f1) (w 0x1ec39b88cd14f2 0x25d421788050d6e 0xffc1d5842d0fa2 0x23f41f7852d089e)) (q (w 0x18c42df84d9113a 0x16fc43a84168b7f 0x14b41ff83ab0762 0x117422783ef0952) (w 0x6d21f7c89d11fa 0x11b45c5452d818a 0x16ba2dfc4b9096e 0x16da39bc5b7164a))) (q (q (w 0xb7c2db487588b6 0x246a44ec45b0b5e 0xb1c2db422d845a 0x2862466c45b113a) (w 0x7bc0ed48d38512 0x125a47ec51f0a4e 0x60c1a849258776 0x249e1e8860086a3)) (q (w 0x156a4acc4f712d5 0xeaa4b2c5611736 0xae439649699606 0x25d61dd852692e7) (w 0x46a4bcc8890711 0xf4c08d49d7879e 0x28ae1d68516941b 0x105c20983cb0b7d)))) (q (q (q (w 0xede1db83aa94d3 0x158253cc3bb11f9 0x9fc3574a8787ce 0x2a9649685fc9543) (w 0x2a72332c6650c99 0xffc2224ad984fa 0x2b8e138825895c3 0x14261cf85091235)) (q (w 0xeaa573c3bb0a49 0x82419b4997932e 0x9c014852695d7 0x118c23684b695df) (w 0x27e42224af19506 0x2c3e1f38a689607 0x118a241c2b90905 0x7443e64b1588da))) (q (q (w 0x26061da8980963f 0x10b455a83cd0829 0x2c9629985209647 0x13cc596c4d110f5) (w 0x10cc2794b3589de 0x2cee13d83869673 0x10da59fc4ef07dd 0xf0a21bc62b0c5e)) (q (w 0x14f42c94b47879a 0x15741fd85609697 0x2d7631b8a3296b7 0x232a58fcb1f0ee5) (w 0x2dae31b8b6586c2 0x2db607b85e9090d 0x1e6c38781790d61 0x1c7409386fc96e3))))) (q (q (q (q (w 0x15ac2ae4b798f1e 0x2dfe32287fa96f7 0x8645bd8b5b15ad 0x17f416c874b10b2) (w 0x16c42d780cd13da 0x295e3048a56970b 0x2e2e00580070d0d 0x3400580070e59)) (q (w 0x1c00586809733 0x343974b9b801a 0x149a5d5c0070016 0x14042904bad8a02) (w 0xe601c811a9767 0x2eee38084a70d89 0x7225dec9cf0b31 0x16ec35f4bbf8d2a))) (q (q (w 0x13dc2a74bc38d86 0x2f162b2871a8a9f 0x2f1e2498a4b01f9 0xeaa5e4c52b0a25) (w 0x2dea21cc439087e 0x4cc25b4bcb842a 0xca5e7c3ed179b 0x1a02009c3c90026)) (q (w 0x13aa019c083010e 0xf2c46c4bd193c6 0x15062a085210a3e 0x6745e9c03d0235) (w 0x2f5e0d184f297ab 0x2cda5ecc53916a5 0xe225edc3a7139e 0x2aac1d54bdd8c8e)))) (q (q (q (w 0x2f86299859497bf 0x4ea5f1c519091d 0x191c3194be580b6 0x13741f78b8097cf) (w 0x11041d54b818942 0x2fae09a84b497d3 0x2592288c5df0a21 0x2e6c0ea82c70012)) (q (w 0x16bc2db85c9148a 0x29945cd4bed8a02 0x25425f7c5010b92 0x28fc1f58b0d0a02) (w 0x28ec066868107d6 0xefc2808bef0b62 0x1a041ee8b1092a3 0x254411b821b161a))) (q (q (w 0x1a0210dc3b3077e 0x2d6c1f583ab08b2 0xefc280821b0ac2 0x14ec290421b8766) (w 0x15b45f68b9b08b3 0xeac5ad83dd161a 0x86c2d785c70b92 0x86e1d983bf0a02)) (q (w 0x28dc2308ba10d01 0xea41ee8b0d0802 0x1154412456d8a02 0x86c2b683ab13c6) (w 0x86e28083bf0766 0x15b623083ed0d01 0xfba4a8c0cd058d 0x14d41d54b1189d6)))))))) (q (q (q (q (q (q (q (w 0x28fa5f7c56917db 0x2fc65f78549074a 0x1404001821d11f9 0x7643404bf38436) (w 0x16bc2d88221019a 0x8825fac5c91492 0x334160868103b2 0x2fc25fbc5af0b62)) (q (w 0x2e6c5fa8bf70b96 0x149c0f782370aae 0x2fcc10d881d0a02 0xddc40d870e97e3) (w 0x16e440e85290442 0x1c2c39087230c6a 0x71c5fa8bf71136 0x140410d852717e6))) (q (q (w 0x206c0ec856c9037 0x2fd45fb85cb146e 0x86c2808527038e 0x15b65f88b0d17e6) (w 0x2d5240dc00511f9 0x16c455585d50a72 0x8645f88b0d12a2 0x149c0f7856d1736)) (q (w 0x254610d881d0a02 0x16da40dc81b058d 0x85410c881b12a2 0x149c0f7856d1736) (w 0x15b610d881d0a02 0x25460e3837b058d 0x206e280821b1035 0x844183830f0cc9)))) (q (q (q (w 0x96412e82fb008e 0x2bbc05486a704fe 0xcac385889b11fa 0x2544384857d1036) (w 0xf542ea85b10562 0x1c842a483a707a2 0x72c2a587170e0a 0x86c40e852703de)) (q (w 0x8f411481c70e3a 0x15745ad85770486 0x2e12108c5010ada 0x207429c83ab0b8e) (w 0x14042b68b5b0436 0x11542d742118422 0x2dec5f78b9b0b96 0x207429381ef0422))) (q (q (w 0x14042b6855d0436 0x2e6c1618aaa8423 0x149c0f78b7b17de 0x15b42ae821b103a) (w 0x1c1a114c2110a02 0xeaa332c3a70b8e 0x199451b87058a72 0x86c40e80cd0b5e)) (q (w 0x844280856d16b6 0x71c2bb42118452 0x2aac1d585390baa 0x2d6c11482110b62) (w 0x86c40e856d0aba 0xf9c20942118a02 0x10cc04484128437 0x1c3430487228453))))) (q (q (q (q (w 0x19962b28aa48adb 0x18fc40047098c6e 0x1e6a38bc8b10fae 0x152240dc9dd10da) (w 0x128c36c486d87a2 0x12843ea48b1893e 0x1b5a4a8c8b10dca 0xb324eec7bb094e)) (q (w 0xb3616f85ab019a 0x2fc637184a10fa5 0x2fce1b8836f1735 0x2fd6151829d1735) (w 0x2fde190831b1735 0x1c645fcc2110e3d 0x2c8e1d28b2297f7 0x29b25fec53f1209))) (q (q (w 0xf343004a6d82d2 0x63c38a4bff891e 0x48a0c7c8470d4e 0x15f45194847813e) (w 0x7c0518a5a9803 0x211c0a7811d0246 0xa744c74a5b8732 0xff42094c038546)) (q (w 0x301603b89f1014e 0x1052603c12702c1 0x27c460282a1140a 0x1c2c1bc839500ee) (w 0x302621489f0980b 0x96c0ff82090ec1 0x30242be83f70802 0xa6c22247618ea2)))) (q (q (q (w 0x11cc2e684ef131e 0x16443bd87610756 0xde41ca827107a2 0x17f41bb876b0e16) (w 0x1d861c8860103ea 0x55c0bc8c070ddd 0xa6c11d89f10d5a 0x11cc2e68477131e)) (q (w 0x301e0aa86ee88ef 0x8ec0b08125024e 0x27c435682ab02f2 0x1724269877c9813) (w 0x15f41bb876b131e 0x1dec32183790ea2 0x108c5444c0b8eee 0x1ab460481791513))) (q (q (w 0x14e46058c0d8536 0x1dec32184770756 0x1dac3858379071a 0x18040fa85fd06ee) (w 0x13cc3b983ef0722 0xeaa23bc3950ec2 0x300c29e8c0b8b9a 0xe4430085fd08ee)) (q (w 0x18e43048afc88ef 0x1ddc3c0877d0b06 0x1d4460185330b92 0x1bbc5a2815295fb) (w 0x303e0b08125024e 0x296c0718a0f0ddd 0xe346078c05023a 0xaac1758477074a)))))) (q (q (q (q (q (w 0x1dcc57e81f5038e 0xe543b084f307de 0x1dac1c885fd0c02 0x11de1bc870b06ee) (w 0x5d43778a5b0d9d 0xbac155847702de 0x2bf40fa838d038e 0x1d8427983ef0ee6)) (q (w 0xe442fe8601072a 0xde438583770ed6 0xbac606898e85d7 0x1dcc57e877b0c86) (w 0x7d43b084f307de 0xe441ca85fd0c02 0x1dac3858379071a 0x2a2460442eb86ee))) (q (q (w 0x1dec4c7829b0d5a 0x11ac34444779806 0x6c47183f50792 0x24c04a89df09ca) (w 0x108c12e8a0b02c2 0x11dc15089f10d5a 0x9c43ba87290ede 0x1d44601877b0afa)) (q (w 0x49c25d8c068793 0x5842728061024a 0xa844c740618126 0x18f41e443f58536) (w 0x1bba1e4cc030ef6 0x584093846b966a 0xe341ca83c90ee6 0xbac3bf83770ed6)))) (q (q (q (w 0xfd41bc870b13e2 0x5ac23587728793 0x1c2c1ca83c902f2 0xfba1e4c3f50d5a) (w 0x49c47a446b930e 0x1d861ca84f288ef 0x28c505c01f007d 0xaaa051c123023a)) (q (w 0xce2544c9cf0872 0x18241ac8afd824e 0x1e0437782b1180f 0x11cc23a84d105da) (w 0xe441bc87611512 0x7141bb876b071a 0x1c2c23583c9038e 0x5d42744761872a))) (q (q (w 0x13a405186ce89d3 0x106425d83a708ea 0x2a2606d81228147 0xf4c54484e90d9d) (w 0xe4405183ab09aa 0x11ac1e481c50efe 0x1dcc25d83950e16 0x106417587611166)) (q (w 0x14c420940a387fe 0x58407180770926 0x11ac271888d02be 0x1dcc25d83950e16) (w 0x28c17587611166 0xac42dc82ec89d3 0x4fc19c861901a2 0x28ba09fc60906b2))))) (q (q (q (q (w 0x123c24b88bb018e 0x22341d8865d082a 0xe54235837909c6 0x1d8445987730976) (w 0x13a4051c0a305d6 0x1bbc0518b4489d3 0xddc3b584e9024e 0x36c52d40a38e16)) (q (w 0x5bc35686cf0dde 0x1dcc051817902ea 0xf241c683910ec2 0x28e1ca870b08d6) (w 0x55c08e88471415 0x13a60e280db1512 0x14c61bc8a4d1535 0x1a6c0ab80df135d))) (q (q (w 0x1a6e0e3899f0a62 0x37c1d58c0502c1 0x1dcc367812502ea 0x11ac1e480a309e2) (w 0x19423b0c3950e16 0x39c0b0868900fa 0x57c1f8841f01ca 0x11940ba84e309ce)) (q (w 0x1d840ab806d0756 0x49434d82a70ef6 0x1d443ba87290ede 0x1b3c25388b306f2) (w 0x1c2c23583c909d2 0x13c43b98391071a 0xbac3bf83950146 0x1b4034853081cb)))) (q (q (q (w 0x55406f83ab07fa 0xf241c680e502a6 0x37e1ca80a308d6 0x1e04072c4c5027d) (w 0x11ac1e4838d0722 0x1dac09382eb1166 0x1dcc385816f06ee 0x39e1ca80a309e2)) (q (w 0x1e040b7812701c9 0xe341c880df0dde 0x11ac1e483770ed6 0x13c445987730e16) (w 0x37e17583950146 0x10541d88a250ee1 0x26442386cf01cb 0x55c092804d00e6))) (q (q (w 0xe4407386ef02a6 0x11ac1e481c7071a 0x28c27887730e16 0x4fe06f83a5072a) (w 0x5d406f8acd01c9 0x39c37780db0d9e 0x1dcc09f846b0792 0x1c2c1ca80a309e2)) (q (w 0x1cc04c869681cb 0x55425b80510382 0x1bbc06c80e5024a 0x37c1d2813f01ce) (w 0x11ac1e481c7071a 0x1dca06cc0a3072a 0x37e385817909de 0x182051c0a3072a))))))) (q (q (q (q (q (q (w 0x28c21887731166 0xe3413886ad0556 0xbac1bb876b06f2 0x11ac1e481c7038a) (w 0x36420c83950e16 0x1d7c383877c80c3 0x18cc3bc85d71086 0x15f43c08609108a)) (q (w 0x10bc219877b1166 0x1d441388061054e 0x1dfc1bb876b06f2 0x3641ca846b05d6) (w 0x2494518852480c3 0x18cc42188410ebe 0x22cc2be87810c12 0xa9c219877b10da))) (q (q (w 0x71406c806113e2 0x1dac175846b0792 0xde41bb87510e16 0x11cc2774061872a) (w 0xc7454440a38bfa 0x151c1ea812281b3 0x39e11e84fe81cb 0x2dc209fc089173d)) (q (w 0x22c44ee418f831e 0x4e0f080128557 0x1d2a0f0c63b1431 0x10b45a542eb801a) (w 0xf2631a8894871b 0x2db21f8c6371189 0x18d418943fd89b6 0x107e26d8ad08627)))) (q (q (q (w 0x1baa232c1af0a11 0x14342e2446b89ae 0x13fe32288d289d3 0x2ff2284c1870ecd) (w 0x18d44fb450d8386 0x171631b86148a63 0x2a4234dc3a5144d 0x18ec30c46eb89b6)) (q (w 0x1d2e31b8a188e0f 0x286a3b0c63f156d 0x18fc27347678af2 0x161e3188586908b) (w 0x2a92423c6350c65 0x177449f48958c6e 0x22ce31b8c009163 0x3fe07f80050201))) (q (q (w 0x14c2080c64515b1 0x176c37545318c0a 0x231631c8b3c8dd7 0x1d9a3b0c18d0ec1) (w 0x177c5c947678c0e 0x24fe322883291a7 0x2e0a2c3c6230b0d 0x191c49d49af8c8e)) (q (w 0x22ce26b88b29277 0x1c0a4eec5e115e9 0x16c24fbc7d702de 0x29ba50ccaab0baa) (w 0x1409d4a25804a 0xf9c1144a278006 0x28c61b087068453 0x12d251ec57b1479))))) (q (q (q (q (w 0x146c5164a5b8976 0x8dc113402f805e 0x15d228dc55700ba 0x192a2a3c547074a) (w 0x2c9c2a44a6f80ba 0x1741104a918a42 0x88254dc55d0ab6 0x229c586805d0462)) (q (w 0x2ade17485fa954b 0x2b36046808b0d01 0x15da568c08d1255 0x1ff256cc55d16b6) (w 0x1a6257ac7e90a56 0x2cf6003800b001a 0x2db600183eb0c95 0x2dc63e285bb0f91))) (q (q (w 0x123a020c3d50081 0x16ec5c54b838952 0x2c006869910e2 0x340db4b93800e) (w 0x6c25cfc0070016 0x11bc2e94bfd801a 0x30162dd877e9803 0x17124d8c4731361)) (q (w 0xf445d74c098b72 0x2345314baf8a8a 0x303622d85ae94c7 0xfc2607c45b1495) (w 0xfac2b04c1186c2 0x30561f68a829827 0x305e01280530d01 0x241260cc27f0d4d)))) (q (q (q (w 0x111c52d45478a8e 0x306e1e4872094b7 0x1c6a60ec57b0e31 0x181c60fc71f0422) (w 0x14ec3004c218c0a 0x18142d04c238642 0x266a613c2b9184b 0x103a614c05900ba)) (q (w 0x30ae1d8848f0952 0x1a72616c5bb1461 0x30be006800b000e 0x30c600680070365) (w 0x2702619c53f0c01 0x27062c084f90bce 0x30d62c185810fc9 0x97261bc533169d))) (q (q (w 0x183c19d4c3980f6 0x30f630688fa9877 0x30fe306860b0f19 0x1b5a620c5e70fd1) (w 0x1452621c0f701d2 0xbf2622c1d10bce 0x1de2623c2b90bc6 0x1392624c76b0412)) (q (w 0x1c4394c4b8c7e 0x1ca626c00b001a 0x1360ab8153009a 0x1dc2627c5e312c5) (w 0x3ae62186cf01d6 0x310e0b881750d6d 0x1a12628c00b001d 0x314e005800d000e)))))) (q (q (q (q (q (w 0x16625c5c00d1715 0xf344014c55886a 0x3141f481b498af 0xeac2398c0f0b66) (w 0x26f44f0899b18ae 0xbfa62bc45b096a 0x11c1164c5981ee 0xe6262dc25d04b2)) (q (w 0x49c5364c5d8606 0x317e296849294db 0x318618581730709 0x83a631c2b70601) (w 0x83e19b83390092 0x2fb65a78b1317d9 0x1802632c07b02c5 0x31a61728c678a66))) (q (q (w 0x31a42e7850117d9 0x1f125f6c379038a 0x18ca634c5e30bd2 0x201c3d14c6b87de) (w 0x2416348079322 0x1c621a0c3411323 0x42a636c6dd02e6 0x1f0a069c65b01a6)) (q (w 0x8f4055410b8af2 0x7843cc465b8486 0x13cc13881670336 0x31be43f83cd0b32) (w 0x1f1c3cc83970c05 0x187431a863b0b72 0x31bc37a83590c36 0x12ec58285630c12)))) (q (q (q (w 0xf342cc84f31662 0xe5e4e7887f0756 0x17c230ec07b0e25 0x237c4614b3196e2) (w 0x12f434448c38f8a 0x9f43ac44bd8982 0x31be2bc863291bf 0x74a535c1d914d5)) (q (w 0x258c00d820f0372 0x194a0dcc9710572 0x219a0e9c30f060e 0x4d45724c71825a) (w 0x1f145b8890a98e7 0x86a63ac7c90c12 0x14043df4c778112 0x105263cc5e718d2))) (q (q (w 0x11844bb4c7b80ee 0x31fe04388f098fb 0x1bd2107c66d041d 0x19b625d84c5094a) (w 0x2d72107c65f041d 0xf9c4e14c818af2 0x32160e38a189907 0x321e046808b10cd)) (q (w 0x2932644c3e90ea5 0x14045144c8b87ce 0x28a60e581d10f7e 0x20c646c3e90825) (w 0x32460958648991f 0xa1c15b833b0c9a 0x1eac0f08a570506 0xd4c30487310f7a))))) (q (q (q (q (w 0x9c40f042b782f6 0x32561f38a509927 0x29d264bc5330bf5 0x12da64cc80908aa) (w 0x295c3cc4c9b8996 0x24c649887c4993b 0x327e18185fd1111 0x27f2650c79910ba)) (q (w 0x5ec1a987c71112 0x75422c4ca38f32 0x18ec1c241d58a02 0xadc3e1445986a6) (w 0x86c32589490022 0x217418283e704da 0x1ccc0ea87c103fe 0x328465185c90b8e))) (q (q (w 0x1f0410a87990ee2 0xd4c30487711262 0x1b5a15bc1ff0f32 0x32963b88ca198c2) (w 0x4940938c9b0de9 0x18242d885590676 0x7fc389879906a6 0x9b410d4c9b8f82)) (q (w 0x1f042e5887b194f 0x14040ea8a189953 0x11cc49a84ee83ab 0xd4c31d88890baa) (w 0xc946504cab8f32 0x10544c68a749943 0x32ac2e38ca110f6 0x1dc4135826104da)))) (q (w 0x1ccc3cc83530c76 0x1ccc0ea87c1042a 0x1eec64d82151952 0x24c43e08713056e) (w 0x1e641a986090ee2 0x1d583fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1188999232510689289),(14,515043509127709532471063355532),(23,15637995687),(25,80274080784414),(28,7416311777694326096007),(32,1049431082355728518),(38,544755279439118145865691332752),(48,12953460790),(81,1121520016569073824),(92,11677712430),(105,64469342855604394662855955021918552082),(107,64383048328715367900954771),(108,9187293788211378331784),(111,990879882575880209),(114,614088687900872197106937569428),(115,130307833077937),(117,117657944973335),(120,15503909011),(127,14362542231),(128,4169256924873861890073),(133,1080981565763051606),(159,80274080784430),(166,121508719665298),(194,702614870398582801),(199,123158188392481),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,3323211226917682416533302243319319422405369902),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(228,194621209362531),(233,123617129618052973334986786),(234,4340911077960199160211332527734843),(237,95668787273862),(238,126455112851590),(240,562985691509030944),(241,48362678163893039809028237),(249,62871485144761566481203340),(263,166075409356751651308898597802683834630178),(264,133606435250206),(269,15772287118),(272,837765199746654346),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,129207717191825),(278,16616688737389691836617105506075492358),(307,11879637135),(313,117269494144196338226946082),(315,123709890822301),(325,2271877479334687806636249575604240),(341,1008923974476701785),(342,1080969475564880016),(343,12885680192),(349,127008022683795),(350,11289920815357093109778),(355,102266662445202),(356,133053390684339),(357,133052988022930),(358,134704335896755),(359,133053390676114),(373,98968060395688),(393,563016478237302816),(404,136351858401432),(416,6973707028360961835179),(417,16309215433),(420,133605092827283),(424,4722659249284238778385),(430,123709018407069),(454,136905372827849),(459,4888617852183084681010288909795387),(465,14794739153262386675778),(471,127008761372846),(475,1040449725651321031),(484,563016481593065532),(503,1835103),(504,563012083009683516),(506,869293696008462390),(510,396364601467789343),(527,391843406298734606),(539,4280162597888548659282),(540,123709286916241),(549,1522263958689046546),(550,1522279351851835410),(556,562985691509096480),(562,29922832695026112912244742),(565,436896997308817433),(571,4612167936026263937053),(574,136904768495777),(576,136904701190297),(577,309521584070567438007828676663),(584,136904768495785),(594,133605428011155),(606,123315045737123898500644930),(617,4722884457306845331515),(628,297140974714950986839901093940),(637,194620672491619),(638,194621209395299),(639,4612194960923368357905),(641,15705358563),(642,16242229475),(643,16242262243),(644,4612122919274195460125),(646,1121528814071316649),(648,4243246590093725286470),(653,130305752514731),(654,124807925784691),(662,98416425255046),(663,132504708784326),(664,563016481593213022),(672,1085494518957547689),(675,614091106010991057464523587752),(679,8375371309099063795754),(694,12483256350),(697,544971292731129894),(707,2535603294400293739227754827317336),(709,1121530463809020113),(735,114912522731674),(738,4612235521361185701980),(759,133056142319815),(782,963817602411536399),(804,14351864145614343323654),(805,1035945575596540038),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(811,3252489),(813,8744693534779314937998),(814,14430109831),(815,14647165183078376472610),(816,14794739135668052885538),(817,136904701657289),(818,616549754874751149742660345916),(819,14765211787),(821,127558852329607),(822,73450139410150141262012502),(824,8375353294700285845542),(826,3186995),(827,11326598117525976858630),(828,130306356682952),(829,11548112178695171801122),(832,80273610948638),(833,2028448957264014187361744988487686),(834,1035908187906162790),(835,1089951383434608754),(836,15052993570294320398402),(837,1085497266528444559),(840,1080944184179867760),(841,702641815480746012),(843,114362699333767),(844,1116972981198831736),(845,126458200195277),(846,1053922586415644778),(847,391843406298734618),(848,396364600662482975),(852,4464621029226963206169),(853,15101296852),(869,684627416971264024),(885,544983389170819097),(898,1121524415823773900),(899,4612235521359776063548),(900,75262421235846822455238716),(907,16644833409),(914,58337349238422802915295372),(915,770182610516664370),(917,80273610948662),(918,837749804301860922),(919,864771402066083904),(921,963869287847886934),(923,1094498968359354514),(925,132505581207753),(927,4722915986902551945310),(929,74962293200719307437859016),(931,9187559539076595622088),(933,4612194960923368488992),(935,98967590600828),(937,116009685147786),(938,14429634695),(941,61056436064227560790884384),(942,1089994819244818637),(943,16644628599),(944,544988885588344857),(945,7748434220419281494070),(947,563014832191529054),(948,1116928445541433369),(1025,16309215430),(1026,8264925050529462878257),(1027,8855301942176215605295),(1028,13557637262),(1029,1094503917571096746),(1030,131956831797359),(1031,4058499894839557218321),(1032,4722659247634904252433),(1033,35667370426252419142180911),(1034,129206374768782),(1035,112713499271313),(1036,4722875425365424341009),(1037,15033958529),(1038,1094503917638443206),(1039,436897547735801887),(1040,4722915986902954598494),(1041,1085489020191482032),(1042,15772385490),(1043,9150666051479267770566),(1044,134704336044232),(1045,14228791441),(1046,4058747597217511890986),(1047,136905372541043),(1048,9039999100585275711690),(1049,4722875425365424463904),(1050,13959225359),(1051,4722803379867624931353),(1052,118210788794503),(1053,131956831281259),(1054,1085497268072095913),(1055,16643973207),(1056,16644751479),(1057,16644882551),(1058,4464548966684519170080),(1059,4612235524110300332126),(1060,1094477525801844870),(1061,123708346867854),(1062,136355885252793),(1063,118211527385238),(1064,36574359983911165934223398),(1065,132505379938503),(1066,3468235601431167705102),(1067,436879402505281550),(1068,102266997989522),(1069,4722929468561154310176),(1070,4612122903329330626591),(1071,111610900070428),(1072,851266649557827642),(1073,16175079584),(1074,12952387614),(1075,963850593868234838),(1076,132506252288160),(1077,4722875425365692776465),(1078,1117024664621293736),(1079,86322065752122),(1080,80273610948732),(1081,1008886590141939808),(1082,133605831139506),(1083,15101305041),(1084,127008023118026),(1085,15101231313),(1086,14362312799),(1087,132506252296390),(1088,73753441105019577429360699),(1089,117658147283078),(1090,117660630048832),(1091,14362271774),(1092,1117010368217661497),(1093,8322474071),(1094,1117015867252219958),(1095,508933149326360590),(1096,9187347831406638301320),(1097,1117015865775882297),(1098,75262421235846822455246908),(1099,14315123807345938333762),(1100,136347428249630),(1101,16643973150),(1102,133605831139509),(1103,1117025761380720704),(1104,136352327721024),(1105,136354475204704),(1106,75264192136790347325735004),(1107,1094504467595583658),(1108,8658034718),(1109,136352327803005),(1110,118211460276366),(1111,9187528005075795230806),(1112,69823804902845401987997718),(1113,37783285803518647209517103),(1114,131951596937240),(1115,102262970998838),(1116,117659421892654),(1117,936857585822335110),(1118,14765670539),(1119,131957099716638),(1120,85766269542459),(1121,599227661268402929015141941334),(1122,4612122919273658318877),(1123,1053928081825734717),(1124,136353804124255),(1125,4722875425365692899360),(1126,1094498968694898834),(1127,1053905541636317214),(1128,1089999759597133854),(1129,576523981403512926),(1130,1085495067773821104),(1131,118211795427475),(1132,132505111175335),(1133,9150670557827942449320),(1134,131957099716711),(1135,7895990152011029422129),(1136,131957100232815),(1137,123615100291544634567647238),(1138,1053965465556877359),(1139,1053965469784858720),(1140,129206375014545),(1141,129206173802669),(1142,131957301846188),(1143,1080987070167130256),(1144,127007552815239),(1145,562985691307573277),(1146,4612167936026263920666),(1147,3505174138770073845777),(1148,33249260316405307319509009),(1149,4501523500931586908186),(1150,1040455772025503878),(1151,6494024117452704669832),(1152,37783433377478385054007338),(1153,130307833077932),(1154,1085496168627437740),(1155,7084382987553988771984),(1156,544999333096251417),(1157,36876591452328370553446455),(1158,118211057139847),(1159,7674750867052342616200),(1160,13288718417),(1161,4612235490020338933786),(1162,38690238463185095320100893),(1163,4353949547791886106646),(1164,16616688732438838669006218255830958086),(1165,2028404384168011861222355525255174),(1166,8596759265629327753272),(1167,136347294523422),(1168,9150639008432972570679),(1169,4722929468560415916061),(1170,15503909014),(1171,136903225057464),(1172,136902553567369),(1173,114359343890567),(1174,9039481125597648617532),(1175,37783433413511580656222258),(1176,599227661046866332254416068650),(1177,4353724365610353369110),(1178,725149913113395256),(1179,614082944101024231350946201632),(1180,1008927826727501980),(1181,5050916748227246663339448310661152),(1182,806209208243904534),(1183,508942495779250208),(1184,797207507151290400),(1185,1116976274834137143),(1186,9150422825756194070571),(1187,4353895502947090292758),(1188,16174973137),(1189,9187573055373639852232),(1190,4501523500381562552346),(1191,4058747597217444741134),(1192,1117015863091470423),(1193,129207784136843),(1194,8744333220418295857212),(1195,15772205198),(1196,68611041800172174246895671),(1197,129207784038539),(1198,4058747597217511890958),(1199,4722911454162376327200),(1200,4722659249284775673885),(1201,4353949547791953354790),(1202,8670987639222433071242),(1203,864757652734271518),(1204,1040449725651320982),(1205,36876591447815424003498039),(1206,15503909077),(1207,4353683833214512390169),(1208,4353949547791953354774),(1209,56220437682920203387068467),(1210,127008761372838),(1211,120960373448851),(1212,614082944101024231350946103328),(1213,133605428469962),(1214,1103514963975757970),(1215,58336906516558436010918024),(1216,132504641192071),(1217,1044962122311188519),(1218,851250702679670816),(1219,1843360),(1220,16175079644),(1221,15772303514),(1223,98967590600758),(1224,102266662445195),(1225,9150449786876590481433),(1226,127007553298574),(1227,118211728736406),(1228,111063963394187),(1229,133605092835482),(1230,127008023068814),(1231,13959913611),(1232,118211728736455),(1233,15101305032),(1234,7084252354570109820987),(1235,38690090871222506590363704),(1236,118211460284617),(1237,1121530463741853896),(1238,118211594117267),(1239,41377110001486067257503549450413891616),(1240,75264672265609850461593800),(1241,563009333425307708),(1242,9150670557827942711496),(1243,118211594076295),(1244,118211124355222),(1245,299617156988200271335037263919),(1246,14094540954),(1247,851247403742085146),(1248,4243233079294842822703),(1249,14765605011),(1250,136905439903956),(1251,136355885252797),(1252,15101198536),(1253,118211594559691),(1254,1013428127953846422),(1255,132506252378321),(1256,128107333427404),(1257,15101173920),(1258,4169459582458442948622),(1259,7416487421928285585556),(1260,4353895502396998934550),(1261,8486186851289478258712),(1262,4722884457307113766999),(1263,4169401061505165950993),(1264,16309215382),(1265,133605831188693),(1266,133605831123098),(1267,15772287174),(1268,123709823385745),(1269,4538335941879778246681),(1270,16712106153),(1271,648548036309671951),(1272,783705503623798799),(1273,133605764030669),(1274,562985691509047322),(1275,1008892086759727135),(1276,127007620407462),(1277,1099011915513651410),(1278,544971293066723360),(1279,130307833176236),(1280,133604757094517),(1281,563012083009732682),(1282,109412682498185),(1283,869298643206905910),(1284,1121528813870252208),(1285,900812294585450633),(1286,7711644334306893152404),(1287,3468253615829677219862),(1288,8117414157133615882380),(1289,5756068777307792465944),(1290,127008023134358),(1291,900821639964467334),(1292,1117026313418735794),(1293,4612235522460697346142),(1294,1085496168627699915),(1295,1035945575999684808),(1296,70427603630808318149271692),(1297,15101214925),(1298,118211594018951),(1299,102265051635847),(1300,4929222291818579336290314859438119),(1301,7342335626572483805222),(1302,128108541042822),(1303,80274080784438),(1304,4612235521359776063517),(1305,4722929497701635309627),(1306,55616491349509745386070151),(1307,1117026313418997970),(1308,71637378225854510466957447),(1309,136905574195431),(1310,544997684231815238),(1311,8966198612941531087050),(1312,8966135536152227135542),(1313,2150183021712667094620374800023562),(1314,8966176068551625236614),(1315,4612235490020875804698),(1316,1121529913046163637),(1317,14430126215),(1318,13960298631),(1319,36876296263881447094837295),(1320,132506252296327),(1321,118211594502279),(1322,4612122919274464084000),(1323,562985691509047338),(1324,544755278406032920444406988938),(1325,10335526995),(1326,869296444452053046),(1327,127007821758663),(1328,136905439903965),(1329,127007150432391),(1330,136904701657257),(1331,127008761315463),(1332,13557252238),(1333,127008761045127),(1334,3468253628474060939289),(1335,8486466138244425801862),(1336,62870046267194771252543623),(1337,1058472370632261837),(1338,8671005666267205632200),(1339,544999334170386520),(1340,1040455773166354566),(1341,1121528814071611596),(1342,1058472370632261832),(1343,1085495067505270953),(1344,4353823445353052389407),(1345,115462278439051),(1346,9003002017000365203609),(1347,15772434602),(1348,6789217058629136621704),(1349,806211407535628330),(1350,129207717503186),(1351,3579091721102299471894),(1352,9150666051479267508390),(1353,833236304170188832),(1354,133605092409491),(1355,15503909074),(1356,1121528814205984976),(1357,8707921672960638042284),(1358,4722659247085215547417),(1359,4353868498943659786262),(1360,6862837375892594237487),(1361,436866758121570326),(1362,73450951463264431780536494),(1363,4722915982503632887863),(1364,9150670557827942441133),(1365,133605831123122),(1366,118211459817607),(1367,118210788909194),(1368,1080993118353596618),(1369,1022385842474016842),(1370,1085496168627699916),(1371,1121523863249158325),(1372,14430060691),(1373,103916332540050),(1374,1121529914053157077),(1375,133606166683861),(1376,8929278100996250714250),(1377,1013430876397346961),(1378,1053937981860438159),(1379,72846488431803294284185632),(1380,752161614132011022),(1381,4722915988552020639799),(1382,96217066496030),(1383,9187564044875917402320),(1384,114360954577031),(1385,4722897968105995878459),(1386,851246854389039136),(1387,131957167767756),(1388,1080993118353195178),(1389,698105774689484831),(1390,8375371313497579864114),(1391,91819019985034),(1392,8855446083207178027152),(1393,797197610338566182),(1394,15772385434),(1395,127558852731046),(1396,8597011493599558443158),(1397,4501487472134567903279),(1398,15771746375),(1399,127008760782983),(1400,73147908202978552159813771),(1401,38690238463189494776291388),(1402,9150675058121249792105),(1403,4612230989720387518496),(1404,1090003066991427798),(1405,9187577497389541752864),(1406,4501275802401721540637),(1407,8116959251233207746591),(1408,9187573052624927908041),(1409,72544072581561033482879120),(1410,132506990485703),(1411,132506990485680),(1412,133605092925590),(1413,9150679564477508780242),(1414,1094504467595583690),(1415,15771844750),(1416,14765654111),(1417,132506923581645),(1418,1089992620221554834),(1419,7121294487350735511691),(1420,62871706699349633019265160),(1421,4722803367771655045151),(1422,1094492920508293259),(1423,1035951066040360999),(1424,129207381745803),(1425,132506856267918),(1426,1121528813870399654),(1427,127008761258150),(1428,1067481768171782315),(1429,127008022642823),(1430,123709890896029),(1431,1089992070465749194),(1432,599227661268384919014746013752),(1433,8855495625551522644155),(1434,15100805277),(1435,1085496168560591049),(1436,15100805265),(1437,4722659249833927507985),(1438,1116991675178483832),(1439,14765260895),(1440,136905439977673),(1441,833236304170287136),(1442,14832697501),(1443,1049465171377447046),(1444,69521130735134064464044180),(1445,1121528814205796553),(1446,9187564046525453213905),(1447,1044962122310992040),(1448,1121529364297343187),(1449,1121523866068074670),(1450,129206845006024),(1451,1121528814004502732),(1452,71032730754029767500349595),(1453,129207784546474),(1454,4612217505313207337019),(1455,1121529364297343197),(1456,4501275802401184669725),(1457,1121529362350801076),(1458,38690238422629056153649181),(1459,136904768495769),(1460,1906766880250537241395865460023310),(1461,4612194960922563051549),(1462,1058472370631721099),(1463,1121528813870399662),(1464,1089988765688963158),(1465,1121529364297343188),(1466,134706416484541),(1467,6789163015433339715729),(1468,1080966175620202523),(1469,1085496717980573866),(1470,9187573055923731357870),(1471,131950053392449),(1472,436899747228819481),(1473,121510464938182),(1474,1121530463943221474),(1475,12416606363),(1476,680096872194629658),(1477,1089970077414260850),(1478,1121529911972421813),(1479,53199119357155448965939336),(1480,111064097464474),(1481,9150675030637351862389),(1482,114362766680203),(1483,127558852821207),(1484,837768498281513018),(1485,98967590600734),(1486,136903493353653),(1487,124806650757288),(1488,129207784571019),(1489,16443597013),(1490,127007553306825),(1491,95668787273871),(1492,4722929499351238410332),(1493,864790096045736000),(1494,1094503917571063974),(1495,1080992019110248616),(1496,129206576070795),(1497,1094503917638443174),(1498,1121529913046376658),(1499,1121529913046393045),(1500,133604220297363),(1501,9150287705671201398812),(1502,1085495068646342832),(1503,224308023312483),(1504,102266997989527),(1505,1089950282781990928),(1506,1053911039865626654),(1507,118211594092690),(1508,36574359983911165934452774),(1509,1085496717980590253),(1510,120959836332171),(1511,129207381500043),(1512,1094498969366208720),(1513,7416311777694326096017),(1514,7416460396482029322385),(1515,123709018349713),(1516,1121523315976511662),(1517,1085496168560730313),(1518,436884901741330464),(1519,1094498967956816050),(1520,1121528814205984944),(1521,1049465722005807314),(1522,914332989407846546),(1523,4501537039220810170433),(1524,1085484072456257681),(1525,120960373448861),(1526,74055598840512485208367285),(1527,8892398125847945208020),(1528,8929233021562488823895),(1529,869298643206905886),(1530,1085473625149415454),(1531,1121502422503882782),(1532,129208119345182),(1533,129200267509790),(1534,6641602578041531351174),(1535,1121514518809747640),(1536,134706416476340),(1537,1085473625149415478),(1538,1116961434917298230),(1539,562982392370028573),(1540,9039467613148895084636),(1541,1121531011081502901),(1542,134156727894231),(1543,16309215367),(1544,4612194984015327404061),(1545,129207784259723),(1546,129206710657163),(1547,698140965169389598),(1548,648580472037040158),(1549,9150148073741452017694),(1550,126451421405214),(1551,127001244287006),(1552,127001982623774),(1553,136904701386921),(1554,4612217506962810355762),(1555,37783285817039342434476087),(1556,133605092581515),(1557,121510464979145),(1558,37783433413509929845137437),(1559,1053941280395296874),(1560,810742502403670154),(1561,136905372401833),(1562,128658296397871),(1563,9187564043226314031272),(1564,4058499894839288782865),(1565,481918149437243418),(1566,517946946456313882),(1567,128655343706227),(1568,1089997561647743031),(1569,1008885483583037465),(1570,4058752127206894788655),(1571,517946396499173398),(1572,1053944571010342955),(1573,4464548966684787605536),(1574,1008905284121591904),(1575,517946396499173414),(1576,54408008319304680359378960),(1577,1035926881885814886),(1578,132506721845393),(1579,133606300901530),(1580,4353823445353052291103),(1581,1226677109833320969141501487879933566155636742),(1582,869298093987987513),(1583,968389380619190406),(1584,4722659249834464370713),(1585,4353697344012589121555),(1586,3468199572634148716561),(1587,136905372786872),(1588,133055269232695),(1589,1008876693463416942),(1590,1035911484024561697),(1591,4722915986902954631262),(1592,64684431138816591129526358),(1593,129207381745821),(1594,599227661010116980187605721143),(1595,129206576341137),(1596,8670992149414633193527),(1597,13960265743),(1598,133605428256915),(1599,127007552839815),(1600,4612217505313006010427),(1601,15772385427),(1602,1117026313418719405),(1603,963866537323782230),(1604,116012101197975),(1605,15772287111),(1606,13959807115),(1607,13959831691),(1608,963137300016918435382201303046),(1609,797205857883873312),(1610,132506923573383),(1611,1121530463808970936),(1612,601709891971112874549446262926),(1614,64684615462104201695739946),(1615,1098995969708179513),(1617,614082944101010726600787320863),(1618,64683139736089104216457247),(1619,129206576341163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241215bc93509e5 0x1f0c4578be1046e 0x28ec3e149358a1e 0x263626c8ca31902) (w 0x10c42cc85190829 0x328622185969937 0x140c130826d1935 0x32a664087c30a96)) (q (w 0x104c478805d10cd 0x118422a826d10f6 0x140c389898d0f76 0x98449a498d8a96) (w 0x18b442089011957 0x16cc27b8503131a 0x152c0ff86090b62 0x1efa4c6c78703aa))) (q (q (w 0x136431d86090e7e 0xa4c14787328e7f 0x31bc49ac7c3126a 0x136465185c90e7e) (w 0x152c3cc863b0c12 0x31be25d87068e7f 0x89c02e8059096e 0xd4c3048a19038e)) (q (w 0x24043e14ca38f0e 0x18c4130826d1936 0x328c27b85031952 0x152c0ff87990c12) (w 0x263439f87bb0b72 0x24063c3871303aa 0x273c64dc69b14f5 0x328c57987c29947)))) (q (q (q (w 0x152c1a9863b0c12 0x328c5798caa9947 0x1cfc3dd89010b8e 0x1e641a9863b0c12) (w 0x1e1c0ea854b0e26 0x24d239fc98d0b72 0x179c2e487bf15e6 0x26342dc873f1082)) (q (w 0xd4c31d86090ee2 0x1e1c0ea854b0f32 0x18243b881ff1262 0x7563c3879906a6) (w 0x1a2c4da8b050829 0x287c1d383968d17 0x24b42d843978862 0x182445385010ac6))) (q (q (w 0xe5a39fc3530c76 0x10c4539868b0aaa 0xd4c3898b1b0f76 0x240639f85b10c76) (w 0x182421889550d15 0x2c6c3dd83530c76 0x16e431d83530e26 0x2b62345c73f1202)) (q (w 0x321c64c473f990a 0x2804480c3e708c2 0x14ac58d87bb0be2 0x1f0c39f85010f7e) (w 0x18ec3e388890d16 0x1a2e389879906a6 0x21743dd8431056d 0x15ec3e183530c76))))) (q (q (q (q (w 0xf742af42b78f7e 0x171c5ab473f8ad2 0xc0c39f85fd0c02 0x1efc2bd87c3056e) (w 0x1eec48085b2856f 0x18ec1a987131636 0x21ec63784ea90bb 0x21742dc85c71203)) (q (w 0x18ec3048b1b0f76 0x31aa42ec71306a6 0x263631d89358c12 0x21ec500c3cd13cd) (w 0x18042e3898d14ea 0xadc42e83030bfa 0x2e1215bc7c10e26 0x229c2808563125a))) (q (q (w 0x18ec304868b056e 0xade3e0879906a6 0x2552345c4bb0961 0x31e45c2855d0b72) (w 0x18243b882b71082 0x1f043cc83530c76 0x21762828a86856f 0x6c27d88e30d29)) (q (w 0x15cc4b8833918ea 0xd4c30487310f56 0x22243e282b918d2 0x24b63b887990f8e) (w 0x193c334866f0371 0xce400d80ef0092 0xae417d8971066e 0xd4c30487310f56)))) (q (q (q (w 0x21742878c690f8a 0x111c4c541b98f82 0x168e19c85a3024a 0x6e418185fd0b72) (w 0x182442e850f125a 0x31a43e0879906a6 0x6e63b887c50572 0x5764b8815d0671)) (q (w 0xd4c31d86091186 0x19a63e282b918d2 0x5ec0f0822b041d 0x1cc43de87bb14ae) (w 0x1c4a107c3530c12 0xade12382b70372 0x5dc3dd8b390d69 0x1164337c16702f6))) (q (q (w 0x1cca461c79910bb 0x2a642cc856f0526 0x17242e38a7b1292 0xc0c4448c97115e) (w 0x15fc3e187bf1186 0x2402149c54b0af2 0x18242d88aab0b72 0x230e2a5850306a6)) (q (w 0x13cc27784d10871 0x2c6c46187ba89a3 0x230e38983530c76 0x24063df85e71319) (w 0xeac2548543175d 0x21ec34d84eb14f6 0x16dc55589010c02 0x140c46183031112)))))) (q (q (q (q (q (w 0xa4c2a587990ee2 0x59c27942938e26 0x24060bb84fe9187 0x1f0a42ec85d0e25) (w 0x18ec3048c670cca 0x22ba332c30306a6 0x2222384c6010e12 0x1e64149885d0cca)) (q (w 0x1a342254293856e 0x16842d286610b7a 0x295c19c82050252 0xc14225c3530c12) (w 0x15fc27c86690612 0x1e6439887bd0f7e 0x1f1415c8c690e26 0x22bc30045bd8ee2))) (q (q (w 0x19bc22c83031112 0x198628787990af2 0x182431982b902b9 0x1c4c3cc83530c76) (w 0x5763b887c518d2 0x3d4180801702c5 0x834102812908ca 0x295c19c844b02f6)) (q (w 0x1cc43de83ef0f76 0x83615c83530c12 0x57418187091111 0xa4c2de850f0cc2) (w 0xd4c30481d5056e 0x75638987870f32 0x273a149c30d08b1 0x66c27742b7957a)))) (q (q (q (w 0x1bd4232c4cb0897 0x1b5a334c1270ccb 0x109434d468d90ae 0x217630483388e13) (w 0x1d72496cafd0de9 0xc6c2fe475d8752 0xde40ea49558b92 0x1c4c33085bc83ab)) (q (w 0x9c433783868b7b 0x1e1c3cc83530c76 0x50441246618e26 0xf9c2b085ad1316) (w 0x241445789368283 0x1e641a9863b0b0a 0x42c4b8c7c10afe 0x32740ff81410f82))) (q (q (w 0x2cda085c2b1038e 0x1f0c3df8141885a 0x2d143e085790afe 0x33409784a51316) (w 0x24b43c3810b058e 0x1e641a982b10c12 0x19bc3cc410b8f0e 0x219c568811c939f)) (q (w 0x262c5a28133085a 0x7fc2b085ad104a 0xb0c16e82d9193a 0x1e6431d8353194a) (w 0x262a50fc3e70562 0xb1c0668a57825e 0x287e0ea8787143e 0x2d124b8c1c712e1))))) (q (q (q (q (w 0x25c416384a50282 0x287c3e0857f0f7e 0x1e1c0ea89cf0216 0x15842008ca68217) (w 0xf9c2808a3f161a 0x15e42bd87c10f7e 0x40a085c10b0f86 0xb6408e8a89003e)) (q (w 0x42a0a0c2c305ba 0x182449687130cc2 0xac4389879906a6 0x13ca085c78703aa) (w 0x1c9c0dc42dd8872 0x1824123810b0b7a 0x1e641a981d50562 0x1922085c7130f0e))) (q (q (w 0x1e40b141b981ea 0xc14326864901ea 0x78458d82850502 0x4a409583530c76) (w 0xfbc3dd86b513ea 0x1ef43d581950322 0x75415887710e62 0x32922dec1670f0e)) (q (w 0x24b2324c3530c76 0xac430486490b7a 0x1c4c3cc835303aa 0x26343cc45bd8f0e) (w 0x504163466189ba 0x13643c389af0cda 0x13fc3c3466d8e26 0x46c01e8b448e4f)))) (q (q (q (w 0xb1c06280bf094a 0x75439386b50282 0x1c9c33687c28e4f 0x198442085e70f7e) (w 0x1e1c2de81d50ee2 0x182449687990216 0x1e641a981d50562 0x24b2330c7870e26)) (q (w 0x182433087bb166a 0x1e641a981d50562 0x19bc2de87870e26 0x1e1c32487130f32) (w 0x83a2dec7130f32 0x67c01f420d841a 0x47c08e860307aa 0x2fc0e282df041a))) (q (q (w 0xc241828005018a 0xb2465283031112 0x1f14634815d059e 0x1dc4389810b0b7a) (w 0x18ec0ea82b1048e 0x42e3c3879906a6 0x42a0aec8410c65 0x19044af410b86f2)) (q (w 0x8360ca84ee83ab 0x83e1d5842f0d2d 0x30ca2dec6450711 0x110c27a4649864a) (w 0x198649b879889eb 0x1f22336c53d1779 0x2b84209410b8216 0x9f40f046979012))))))) (q (q (q (q (q (q (w 0x24b617b83368e4f 0x18ec5a1497184b2 0x2af45de498d86a6 0x26be3df87c3115e) (w 0x25c24e7c10b06f9 0x287e1a989718c12 0x2c4c47e8bd114bd 0x13ca53ac4310a02)) (q (w 0x18245b04ad18886 0x16c45f68a1895c3 0x1f14579c5011556 0x2bf617e82b10572) (w 0x1e1c3048a8b15e5 0x15f43e187c9139e 0x160c3df85810f82 0x1dc4498810b0eb2))) (q (q (w 0x24c63e487870c12 0x1f12545c3e71015 0x94c3168a8b12c6 0x1e1c3b8893103fe) (w 0x160c3df85810f82 0x1bd25dec10b0eb2 0x31d2570c19315c2 0x74c34a84fb1516)) (q (w 0x2ef449881ff0402 0x1e1c3b887310f7a 0x1efc2c087c10c5a 0x1f1c08587590b06) (w 0x3ac1888afc9263 0x18b43b881930dae 0x16043e0857d0f86 0x2bf63e385830f7e)))) (q (q (q (w 0x1ccc0ab823516f5 0xbf20a0c14101ba 0xeac4f1814101d6 0x95c0e58a29164e) (w 0x2c4c31687130ee2 0x1f0c2c187bf0a02 0xac42c087c10afa 0x196c02782208283)) (q (w 0xa9c21a80ab0b2e 0x1dc03d86b51516 0x15f43e18af30282 0x160c3df85810f82) (w 0xd6437a8afd069a 0x273c38987c91262 0x13e3c3810b0eb2 0x194c34a84fb18e9))) (q (q (w 0x160431687310f7a 0x1f241aa83570b06 0x5040e682fa8283 0x1e1c02787c50572) (w 0x42c3ac862d0ee2 0x2d3a027c9310f8e 0x31d42808aa50b1a 0xe6434a82a309f6)) (q (w 0x1ef4027830303a6 0x1f0c31687710e62 0x1efc2c087c10afa 0xd5c1a687c70b06) (w 0x24c41ac86f515fa 0x1d644e787130f92 0x246a027c7870216 0x258c07780f5061e))))) (q (q (q (q (w 0xcb454587c50602 0x13c0ff8253040e 0x1eac498835706aa 0x1dc43c387310f7a) (w 0x1f0431687130f92 0x1d642c187bf0b02 0x1bd2027c7c70216 0xac417d414186b2)) (q (w 0x18b44e7877115e6 0x16043e0857d0f86 0x42c3ac85830f7e 0x2bf40a08ae083a7) (w 0xd0454541418f92 0x504579839905b6 0x74c18183110dae 0x1f0c4e787710f0e))) (q (q (w 0x1efc2c087c10afa 0x1f1c08587590b06 0x934316896283a7 0xd342d142358f8a) (w 0xc4436b81410732 0x2dc415c82350606 0x92412681d30f8a 0x1dc43e3804f04e2)) (q (w 0x1c4c4e787870c12 0x16043e0862d0f92 0x3152027c10b0eb2 0x2d9c3464141854e) (w 0x50435a875900f6 0x13c45787710f76 0x1d642be85830f86 0x13e38989cf0216)))) (q (q (q (w 0x1eec31c860902b9 0x5763c383ef0f92 0x56e12f815b0601 0x1e1a0aec04f02b9) (w 0x74e3e486391466 0x1f24304892d04bd 0x1f0c4578c54846b 0x9e448c83368493)) (q (w 0x1eac138824904ea 0x25c430487310f7a 0x1f403f807b0d6a 0x1f240858759046a) (w 0x1dc40e985e70f0e 0x9360948c90846b 0xbdc0e6864d067a 0x1eac12f81cf04a7))) (q (q (w 0x18243ac87310f7a 0x95e1aa83570ee2 0x9e4075891905f1 0xe6412483030646) (w 0x1ef43d5825904e2 0x94a13ac7710e62 0x182439887bd0f56 0x1ad40cb827500fe)) (q (w 0x95c03e807f00f6 0xd641ab83550dea 0x74c2f38235069a 0x1f2408587590ee2) (w 0x24d20e9c9cf0f0e 0x1e1c3e487bb0c72 0x2d6c5ec83aa846b 0x31e43df8b850b8e)))))) (q (q (q (q (q (w 0x8243e082350bce 0x1dc43c381d303fe 0x1eec1f7810b0eb2 0x74c6348a3283a7) (w 0x1eec31c804f02ba 0x1e1c3e4877107de 0x299c53a404f8e26 0x13ca0aec4310a02)) (q (w 0x10c437a81d38336 0x8d63ac857d0f86 0xd64129c1271879 0x1f1438987c9046a) (w 0x1f0c3e087bf02ba 0x1dc42be85810b06 0x182419d415d8eb2 0x273c389804f0cd2))) (q (q (w 0x199211ac7c90f0e 0x1f243c3823506b2 0x6e211ac04f139e 0x2f243e140ef81de) (w 0x1c2427b81d1072e 0xf9c40585610f7e 0x8d40ff82090f82 0x1d643b887c71082)) (q (w 0x273c027815d0f92 0x26ba0dcc7870216 0x96c12f827103a2 0x95e0d18b38846b) (w 0x8d612d827f0469 0x9d60cd84cb167d 0x95c35a807b0469 0x246211ac7130ee2)))) (q (q (q (w 0x80410381cf039a 0xbde2218bd684f3 0xbe603d82570d69 0x7441cb89d50f85) (w 0x202c35a87bf0e12 0x1f0417c83e704ae 0x6e411a81ff0412 0x1c4c3e487590ee2)) (q (w 0x42c4e7804f02ba 0x19a419e415d8f0e 0xae438987c90c12 0x30920dcc7c50ee2) (w 0x2dc41f3856109ee 0x1f1415c8c690f92 0x1c4c3348338846b 0x36c06e8b6285f7))) (q (q (w 0x38c0758323023a 0xcbc37a81650336 0x1f2430482fb06b2 0x1dc43e282b90e26) (w 0x7fc11a87c705f2 0x6e410487c10ee2 0x30f20dcc7590e26 0x9d433486f506b2)) (q (w 0x13c0ae87c50372 0x42c3b887870e26 0x2c6a027c9cf0f92 0x14a42fc410b8c8e) (w 0x1fc03e864e82bb 0x8d607587128373 0x17f213ac4310b31 0x68427742f98646))))) (q (q (q (q (w 0x256c02c8a6885f7 0xf9c4b2830f8ac2 0x8c411e855e865b 0x16642b78b56865f) (w 0x10ec5f443418b2e 0x1cca27dc341072f 0x2aa2d1c2a5053e 0x175c3e2464f80d6)) (q (w 0x14d422085988cb7 0x19960cf84f28883 0x1802334c4cb1585 0x10cc334468d9686) (w 0x9f412486b48e13 0x24c60cf84ee925b 0x20ee41d88dd0fc9 0x1ff246ec30d0709))) (q (q (w 0xaf249ac5db0bc2 0x9ec4af46778cee 0x258e03d841e92b7 0x31524b8c69f0e41) (w 0x16044ee49af8a6e 0x275622383fc939f 0x28a61cd839d0915 0x19de0d680b50ced)) (q (w 0x3072533c41f0ef1 0x84645f871d0422 0x29d630386050fe1 0x1c1a545c69f0f01) (w 0x17a45404aa58b72 0x2f82561c2b11503 0x107a570c2410472 0x1ec3524af380ee)))) (q (q (q (w 0xf561ea803e95fb 0x138c211849f0ff1 0x181c3e74b1b89ca 0x2d8e3038780964f) (w 0x1dca5dec6370fa1 0x17943bb4bc9883e 0xa942cc4bd18bd2 0xeaa5ebc4350a7e)) (q (w 0x4043fb4bd980da 0x1c2c080871c97d3 0x250c3b486ce97db 0x250c4c986d28ed3) (w 0x3ac07686c69287 0x8645bd499388f6 0x30960058c30983b 0x1ac2618c31d0bf9))) (q (q (w 0x1db24b1c76d12c6 0x160c4ae4c6b8d3e 0xa7c15282ea92bb 0x31d6186883298df) (w 0x1dea63cc41f0ed9 0xd843fd4c858d3e 0x18143e24c878dfa 0x130c25f86889923)) (q (w 0x1c2c46e8720897f 0x3266093869e8987 0x196264ecc1f0e31 0x177438046578cae) (w 0x77c12c46598dde 0x193e14f864e9947 0x27f25eec17b17b9 0x4c46384ca58c26)))))))) (q (q (q (q (q (q (q (w 0x329e01d80a498e3 0x20ce1c28833190d 0x3146003800d18a1 0x2382643c2df05d5) (w 0x193a654c80d0a02 0x18243c7464f886a 0x302c2fe4cab8ff6 0x32b623981529817)) (q (w 0x32be26680dd02a1 0x1fca658c0db0231 0x14dc2cc4945928a 0x32d61868bdc9967) (w 0x31d265bc0db0239 0xa944d74c758c82 0x32e632288ca935f 0x1f1a65dc03b0231))) (q (q (w 0x171232dc9350cb6 0x178c5fd45c58aca 0x17242fe49358bce 0x181c3f74bfb863a) (w 0x11d408d4cbd8ff6 0x33061b58732997f 0x1dc2445c88b0f91 0x2f465e887bf0bce)) (q (w 0x2c003800d0d25 0x1c00686909987 0x8fc0a84cc58016 0x33442c423f86e6) (w 0x292663c5af0b62 0x19ec18b4cc9847a 0x332e45086328cf7 0x1bca666c5c90bf5)))) (q (q (q (w 0x18343c14ccf82de 0x334e1188c2499a3 0x33562f185df0eed 0x310666a8c410ef9) (w 0x1fc266bc16f0de1 0x336661f87910c1e 0x2e7a305c60b0fe9 0x177459e4cdb853a)) (q (w 0x337618c831f14ba 0x337e3c9860f0fe5 0x338638d860f0e19 0x338e0b781790d49) (w 0x1c72672c1db1521 0x11dc3904c199832 0x11de3c988010e02 0x1e52673c6090f19))) (q (q (w 0x1fea674c60f0c0e 0x1c8a675c6430c72 0x183c3bc49f793ee 0x8243f74ced8ed6) (w 0x181c3914cef8f1e 0x6143534cf18e36 0x2a843c7418599c6 0x338e306871e9543)) (q (w 0x1d3a49ac9350e15 0x1ffa679cb990c12 0x1e4267ac60d0c12 0x33de67a87950c0a) (w 0x33e63b585dd0f25 0x1b4a67dc16b0ded 0x1b1a67ec17b02ea 0x1b7267fc17b031a))))) (q (q (q (q (w 0x1b12680c6cf0bce 0x1ba2681c17502de 0x60668186c70302 0x1aba681c4a70f25) (w 0x340c3684d0580f6 0xa6c1538cc49a07 0x5e40c586c69a0f 0x1a9c0ba86a28317)) (q (w 0xa6c1cc418b8316 0xdbc5c54d09832e 0x339e6748ce69a17 0x2a8a686c3e712c9) (w 0x182c3ff4d0f824a 0x339c3fa460b94ea 0xfe402f4a7599d2 0x34261b88d0899d3))) (q (q (w 0x34462eb85d90fd1 0x1fca58bc371162d 0x177c3fe447788ee 0x200460387008bbf) (w 0x8243fa4d138f26 0x322443c4d158f2a 0x2a445cb886d152e 0x34442ef87ea9913)) (q (w 0xda40cb83988bbf 0x345e10f85609a23 0x2ff6005800717f9 0x241268cc19702a5) (w 0x346e0e182a30a6e 0x305268ec3e710f1 0x347e3058b21162a 0x1f22690c1b30ac1)))) (q (q (q (w 0x12843e14d238c0a 0x7ec0204d258dc2 0x201e12388068083 0x341a66ec32319b9) (w 0x13645474d078542 0x2a3e2f48c5889b3 0x245262cc0091a3d 0x183c57549158c12)) (q (w 0x347e0c88b3895d7 0x287a336c3a70cd9 0x6b413c4a1f8c5a 0x2cee0bb8b3a84f3) (w 0x17ca632c17718c9 0x6b448c4d278c7e 0x135e26b8b1a9233 0x2da22fac5d90be9))) (q (q (w 0x181450d4b1b82e2 0x2da60618c169437 0x256a60bcc5919ed 0x18a42c3495b8c82) (w 0xa7e14f84fa8b0f 0x1f3a27dc2371849 0x128c3514c598aca 0x18343684d298d82)) (q (w 0x9fc35d4d2b8dc6 0x1a92677c20919de 0x284c3634d2d82e2 0x1c8c0b487029427) (w 0x1c740b486fc9a5f 0x34ce1b78c4c9a63 0x34b269ac36f0731 0x1eaa696ca1302d2)))))) (q (q (q (q (q (w 0x127c3c44a299452 0x344c3904d378f0e 0x1fc42bf87e89a27 0x1fd42bf87ec9a73) (w 0x151e2a388da9a77 0x1c5269ec9c30d0d 0x33ee0c286b719f6 0x34fe3eb849f0f91)) (q (w 0x35063c6857f0f15 0x1b826a1c07b0d75 0x20143e84d319a62 0x351e0b486f69a8b) (w 0x104a5ddcbbb0ded 0x3222131c55f04c6 0x2e5c4ba892503de 0x2e5e22d84b083df))) (q (q (w 0x10e2644c27f101d 0x5f435349cd939a 0x284e6968a130dd2 0x34b63c7857b0f15) (w 0x35263e8857b0f99 0x1e3a671cce30e19 0x127c3e84d4b8c1a 0x1e4a6a6c7f90f86)) (q (w 0x34dc3c94d4f8c1a 0x1e2430787ce9a6f 0x354e06181b29aa3 0x1faa6aac2a10731) (w 0x2b626abc7f90af6 0xc5449f4ad98366 0x33f467f870e9ab3 0x1a442bd86849ab7)))) (q (q (q (w 0x357e23985b29abb 0x2ec26b0c1331721 0x17b449f4bb18106 0x64408c45ed8c66) (w 0x333c3874d6381aa 0x304e609883a999f 0x53a6b2c3ad10a1 0x16241c44d678322)) (q (w 0x1ba22c4c63309ce 0x333c0c3c18702f6 0x1e7c0bd8718999f 0x1cbc0bd86809ad3) (w 0x35b601e80a69ad7 0x35be3cf857f0f41 0x28625cac05d1729 0x35c60db81c1036a))) (q (q (w 0x21326b9c3cf023d 0x32443e44d7588e6 0x35de4a4840e9923 0x35e63d484c50de5) (w 0x1c6a6bdc4c50e0d 0x192a6bec7190afe 0x16da6bfc05b00a6 0x2ec26c0c0c90196)) (q (w 0x4bc6b54d83886a 0x323e21a8c8e9b0b 0x248a6c3c45510f5 0x1c74491c27d0c4a) (w 0x248c3e14d898dd2 0x248e6c484db0dea 0x362638d84db0f81 0x362e1f385bf13cd))))) (q (q (q (q (w 0x255c4b283bf0a09 0x14426c6c00307ce 0x247c53b863108fe 0xaba23fc71f11a2) (w 0x8243f845119462 0x363e02b841494ef 0x1a026c8cb0910f5 0x1c626c9c86709b6)) (q (w 0x1c726cac7bf09b6 0x22e26cbc7c309b6 0x11fa491c2af1246 0x11fe46484db0a56) (w 0x2bc6004813915e1 0x10da4e5c9cb0961 0x10de1ec84b1088e 0x366631586250c29))) (q (q (w 0x15326cdc4710235 0x2cba6cec62b0c62 0x12da6cfc3a907f6 0x25d26d0c3e9133e) (w 0xeec0788aaf036e 0x368e20a8057155f 0x21ea4bbc45d12ed 0x136c35a4da5889e)) (q (w 0x369e6cb827f1832 0x1e1e3c384db0e19 0x311a6d4c1a1055d 0x36a43634dab81d2) (w 0xfbc2418311061a 0x1dc2241c4db0e16 0x1c7a6d4c70b09b6 0x120c38f4dad89b6)))) (q (q (q (w 0x120e027878709b6 0x36762b284f91b39 0x2c446d289cb1621 0x16ec6d64daf87de) (w 0x209a6d6c87d16e2 0x141c21584b10812 0x36c61f78b110862 0xefc2048af11b25)) (q (w 0x36c422b882715e3 0x10c4283887b0856 0x209e6d783ef1622 0x11fc3e284371b39) (w 0xfbc58884311b2e 0x36244648dad10fa 0x120c27744379b5e 0xfbc21b8d95104e))) (q (q (w 0x10de6d788c910fa 0x18941bb895f055d 0x255c04688b91b4e 0x120c5908af1036e) (w 0x36a421984ef02ce 0x270c1f78b110862 0x2be42828daf07ce 0x2c4421888c9086e)) (q (w 0x10de6d7887d07de 0x1a9c43284ff055d 0x13c3c384db0412 0xc0c5ce800688ff) (w 0xab4157893f048a 0xcfc03888b911fa 0x11fc09a837b06ee 0xf64204855103fe))))))) (q (q (q (q (q (q (w 0x18c445e84b50962 0x21ec21284330c56 0x365c2b28b3f02ce 0x1c61f78a650862) (w 0xab635a84db0d4d 0xc0c1c98819055d 0x115c4be833f8bfa 0x21ec6cb862500e2)) (q (w 0x59c43e8433055a 0x36242838437167e 0x10c421285711b5e 0x280a038c3ef1622) (w 0x362402784db11a2 0xdec1bb89228727 0xf641c98135084b 0x10c46cb84b50962))) (q (q (w 0x2cfc0b38b1110fa 0x36bc0388d9507de 0x115c4be89aa8727 0x10c421580710726) (w 0x10dc6d78b1110f6 0x2e8c19f407187de 0x10dc59f816700e2 0x21ec2188d970c4a)) (q (w 0x2c442198daf055a 0x136c36b407187de 0xc3415781a10d8e 0xcfe6d483ef0622) (w 0x36844e18a4d1b25 0x11fc1a28aaa8727 0x18c4501855109ee 0xf646cb85650c56)))) (q (q (q (w 0x59c22a84b50962 0x13ac277843310f6 0x21f41f7898900e2 0x22e221bcdaf1b12) (w 0x9a415782ad11ee 0x8d204ec395013a 0x116c41242359326 0x20946c38392855b)) (q (w 0xfbc21b8daf07ce 0x840ed407180e2 0x14941eb88d904ca 0xeaa132c5350b32) (w 0x1c426384c91856 0x21dc1f7439387de 0x1ba21c9c39300e2 0xfbc26586f509b6))) (q (q (w 0x144221bc39300e2 0x18ac431848306ee 0x36b421b887d0976 0x11fe1c9807107de) (w 0x1c443b833f09e5 0x365219fc3ef0726 0x36b43178625134e 0x147a241c3931b2e)) (q (w 0xecc4f38507123a 0x36b423f833f0906 0xeac43b862f0c4a 0xfbc03884c70992) (w 0x136c027447f8726 0xf64501842511a2 0x150c43e84cb175e 0x13cc0b38b411b2e))))) (q (q (q (q (w 0x279c6c485391b2a 0x11fc46489c5079a 0x21dc26384c90756 0x10961c983ef00e2) (w 0xf3451b84a910fd 0x13245ed8ab50a06 0x27446a447f898e 0x11fc4f3821b079a)) (q (w 0xeac43b886302ce 0xfbc03884c70992 0xe4c464833f084a 0x1e1c1bb82ae813b) (w 0x12ec4d9835906c2 0x2746cb8565086e 0x3624038839310fa 0x28f46ca42af8726))) (q (q (w 0x279c51f84f7075a 0x365c15783e715ae 0x1c443b84c9013a 0xe4c464842507de) (w 0x45c0fb8326813b 0xf5c30085f905ca 0x13cc1d9853908fa 0x2292157c3ef022f)) (q (w 0x21f425d862b0c4a 0xcfe1c98071013a 0x12a42d785b91b31 0xabc28184bb081e) (w 0xcfc1e68877084a 0x362453d8d970aca 0x13241d5809d10fa 0xe4c1f78071098e)))) (q (q (q (w 0x11f42dc8510855f 0xabc4f383cd0bf2 0xeac21b809d09e6 0x131c1c9887d10ee) (w 0x12ec1f7862b0992 0x26c44d5407180e2 0xabe1318596813b 0x124c2fe8bc10b65)) (q (w 0x11cc54b89aa867f 0xe4e215887b08da 0x1e0435684ff0ed5 0x10960df8ad887df) (w 0x109221bc9410b31 0x1da41c44425836e 0xede1db880288ff 0x1daa241caa50bf1))) (q (q (w 0x136e3bc86ef11ea 0x143227fc555081d 0x30dc299852103d2 0x154613b84ee8a23) (w 0x3822b8c3bf12ad 0x38608d812105c6 0x156a312c87709dd 0x1c4319462b8802)) (q (w 0x18c64a1876c8c5f 0x18ce31e86350ff5 0x1e1e0148025092d 0x206631a86370ff1) (w 0x1a960bb816d0d49 0x209e3b685e70f3d 0x21f63b98acb0fa9 0x62c36c8c430e29)))))) (q (q (q (q (q (w 0x1f3c0bd87a08317 0x1c3a45cc71b114b 0x5a637986d302d2 0x2d72464c1730d89) (w 0x1c427148d180e2 0x235618888b089c7 0x165a47bc5c91475 0x179c3b949239926)) (q (w 0xffc41149418f9a 0x250e1fc832f1047 0x257e3d385d90f3d 0x1de24c9c27f12b9) (w 0x1e8a4d3c7e50bce 0x16ba4d8c6370c76 0x1c724d9c5f90a32 0x179c3bd49c5978a))) (q (q (w 0x1e1c5384a038fce 0x18ce319880094e3 0x2322272c07109c9 0x31643e848c982da) (w 0x2b2e21f84f2954b 0x20e256cc43f0cc9 0xffc2c948398772 0x1bdc0b6871495e3)) (q (w 0x16da588cccf0f36 0x2cfe2498737018a 0x46a0afc07102bd 0x2f9a5aec0d501f2) (w 0x38c0af4baf80e2 0x2b2e0d18aca978b 0x22ac40086410f51 0x22ae0388ccb0c83)))) (q (q (q (w 0x2324363817f0dd1 0x5b43d4416982d2 0x206431948c98e06 0x206603888208c67) (w 0x357a410c8311355 0x1c443e483188da 0x586038816090fb 0x2f9e1e081d90a4d)) (q (w 0x582552caa50fad 0x2dfc3d44c2b824a 0x7443bd49b19362 0x2ef43eb4b7f8fce) (w 0x43c0a74bbd99d6 0x21560388854986f 0x1a9a62cc27103a9 0x1c82665c6e90306))) (q (q (w 0x1c2a667c7d502f6 0x332a675c77302f6 0x178c3fe46a58d4a 0x175c3bf4ccb8bba) (w 0x9ba665cccb0efa 0xbfc13880770396 0x357e038838902c6 0x12120b1c07102c5)) (q (w 0x1c4273448580e2 0x596038816489cf 0x1222270c07109c1 0x1c4245448980e2) (w 0x121e03884868917 0x14c24efc07113bd 0x1c4507453180e2 0x2a9e0388aa6941f))))) (q (q (q (q (w 0x2312423c071108d 0x1c449d48c580e2 0x134e03884d29277 0x142205cc0710171) (w 0x1c43b3450980e2 0x234e03888d28ecf 0x2772422c0711089 0x1c456949dd80e2)) (q (w 0x29b60388a6c95a7 0x3202625c0711895 0x1c450d4c8180e2 0x28ce0388a329437) (w 0x29524e7c071139d 0x1c46324a5580e2 0x2c6e0388b1a98cb 0x1622514c0711451))) (q (q (w 0x1c42f6458980e2 0x1c6038875a8bdb 0x26223adc6390ffd 0x36265a08d879346) (w 0x2e72248c53f0921 0x49c0b04b9d8636 0x1c2a6cac16b1b27 0xd02075c0eb046a)) (q (w 0xcbc2cb4235853a 0x18ec3a74d978ad6 0x2d2c0f8823d1756 0x58a21ec43d0cda) (w 0x172421e4bab81c6 0x268c29e85f90c02 0x1e2a21ec9891b12 0x21a26c4c6f906b2)))) (q (q (q (w 0x366621e853d08fa 0x361a6cec56b0a05 0xde405c4d999b32 0x36a603d81629b4f) (w 0x21e230ec61d0d69 0x20c5574dad87b6 0xf9c5604daf933a 0x31a40018ac18776)) (q (w 0xfa45574db19882 0x36c66d88c691882 0x2aba560c3e91581 0x9fc5644db38f0e) (w 0x35dc6c587f713f2 0x1d9453c844f0a0e 0x36bc4cc80530d7e 0x1dc54b87871b66))) (q (q (w 0xeec6d88879133a 0x2b266208c690c5a 0x1392109c2130489 0x12ec2724daf898a) (w 0x36ce03281509b63 0x232a6dac37b0171 0x18841c448cb869a 0xc9e17283269b6f)) (q (w 0x57a6dcc17102c5 0x1dc0b14dbb824a 0x36fe47986fe9b7b 0x1d926e0c93f0ec9) (w 0x20c20a4dc39022 0x17f429e88289b8b 0x17345c548298c02 0x10642724dc78756))))))))) (q (q (q (q (q (q (q (q (w 0x372e64987fe9b93 0x2de23480b70d05 0x12400d81df0459 0x58412e825b0162) (w 0x2852116c2d302c6 0x8b41c3446988ba 0xc0c633422d8712 0x285629e85988d07)) (q (w 0x2822518c4c51461 0x1f126e6ca99047a 0x17b42734dcf924a 0x17b6313862d0c42) (w 0x18ba6e8cac90ef9 0x37563fb8dd38afa 0x1c7a6ebcdd10c5d 0x127c2704dd982f6))) (q (q (w 0x25fc5c54ddb8c7e 0x25fe1b8836f028e 0x2e2a6eecdd11ba5 0x36c0528d090542) (w 0x2e2a086c10d021e 0xa840918ddf8632 0x434052829b1bc3 0x50c0358de09bc7)) (q (w 0xc7c6ef4de18dfe 0x1ac6f083991bbf 0x9400f897f1bc6 0x1e9406181330d0e) (w 0x7e37f86bf0dc6 0x5245c5803b0245 0x1ac6ef839906de 0x27c5448b8a92ff)))) (q (q (q (w 0x1ac6ef897f0542 0xa84653497f8dfe 0x53c1b8836f1716 0x43637f897f021a) (w 0x48c05d80830d0d 0xdbc5c5803b004a 0x1c9205dcddf0732 0x2641508b8b01b6)) (q (w 0x30dc68440998176 0x43404c806b06e2 0x1b8c35f86ff003e 0x1c7c0ba817902de) (w 0x7e6ec87a502ce 0xeac4278ddb0f89 0x1ff4057841907fe 0xc8c25d8475022a))) (q (q (w 0xdc46848155029e 0x2e2a04cc29b00d6 0x2646ef80db16ee 0x53c01d8d0a8177) (w 0x2646ef80bb0232 0x5246aa8b8a8177 0x2e2a086cddf01b6 0x46401d809f1a6a)) (q (w 0x2646ef80bb021a 0x5e40b786bf0dfe 0x37643d281670e3e 0x2bd42fa4099803e) (w 0x1f14292849f0fd2 0x1a1c3c38029004e 0x294057805310da 0x1fdc181811501aa))))) (q (q (q (q (w 0x10646ed40bb8ffa 0x17d603b8164821b 0x3dc08681250156 0x12ec25584930f8a) (w 0xe5c057410d82ae 0x43408a80dd0176 0x342419187fd0c7e 0x70c14d806b06e2)) (q (w 0x32ec5c540bb8efa 0x4366ef836f028a 0xe641508cb71715 0x1bfc05d8ddf021a) (w 0x59c0bc816f0d7e 0x26400f8dd90f4a 0x5d438f401f8e3e 0x59200fc01f0dc6))) (q (q (w 0x5ac38f4099824a 0x7c46187d28177 0x9dc05d86fe821b 0x43422186bf09de) (w 0x7c3e9816710d2 0x374446887fe8177 0x1d942be83770f22 0x2ee05d87f706f2)) (q (w 0x4363ff863b1bad 0x5dc38f47258f4a 0x21b635f80bb0f4a 0x347c37f816d0e3d) (w 0x2ec3d2801f0fa6 0x19146e9401f90da 0x1b8c0b9871e8c8b 0x7e05d87a5003e)))) (q (q (q (w 0x1fda05dc1c50a91 0x3dc3be4549927e 0x215c38f486d8f8a 0x2bd62be8c8892ff) (w 0x21125bbc1710da5 0x10f43204c378832 0x1bca21ec81b1362 0x8cc612464189b2)) (q (w 0x206e2fe82e113da 0x89c001808b14dd 0xc53742238446 0x29fa4d8c225158a) (w 0xae45404a6f8a7e 0x29be537860094ff 0x180a644c0eb02bd 0x1da43184603863a))) (q (q (w 0x18ba3b4cc470c63 0x1ec0b04ca7887a 0x32ee66c862e996f 0x1bda685cdbb0969) (w 0x10f43cd878912c2 0x106421e84e492c3 0x35562bf87ce9a6b 0x2a726ecc60d0c5d)) (q (w 0x6bc2a94a9d82e6 0x10d42cb4ddf8356 0x378e420862e9bc3 0x1064389817b09c9) (w 0x20446da4de58c8e 0x5826f3c37f087a 0x1c4a6f4c7130c3a 0xddc027466f8cde)))))) (q (q (q (q (q (w 0x19be33787991bd7 0x4626f6c8690aa1 0xdc5e2866f1686 0x51421e87990e66) (w 0xd341b4836d06d6 0x31c409287130cde 0x1c4c3378bc4828b 0x37a46da4369824a)) (q (w 0x50c08d4b438cde 0x58403b8b43014a 0xdc09287130cde 0xda40f8804f18e2) (w 0x2f1603b81609687 0xdc1b48b430241 0x1cca01bc04f18e2 0x46c06d81431992))) (q (q (w 0x5840af807701c6 0x46a1b4c1250cde 0x2bc0568143004a 0x237c3e14b43806a) (w 0xdc1b4871291bf 0xda60278c71006a 0x19bc5c48a930241 0x1c4c6388035024a)) (q (w 0x10f468f87bb009e 0xe5c46f4a938f32 0x50c39980af0426 0x31c401a80dd01b6) (w 0x2e2408d421384e2 0x1e641b48a930426 0x51409287130cde 0x13c6388035006e)))) (q (q (q (w 0x13c1bb8d1f0f76 0x51663a87c2806f 0xda109c36d1981 0x2eac08d43698322) (w 0x237e03b87130cde 0x1f1c0a2c3970289 0xc940f880af0eb2 0x6f409080650102)) (q (w 0x1e643b8866f0206 0x35406e804f06ee 0x2060c8803b11be 0x51405783d717b1) (w 0xc940f881f90f8e 0x9401487590242 0x237c06e8081010a 0xec0c887710cde))) (q (q (w 0x20602783770f32 0x516036843b015d 0x19bc49f86011111 0x10ee0fa87590f32) (w 0xe141a68db102a5 0xc0c0f880ad0832 0x1eec0c8866f0246 0x1e6421e803b1a3e)) (q (w 0x2041b4804f06ee 0xeac1e5803091bf 0x294032806d037a 0x64408781f103d6) (w 0xc606a80dd0076 0x2940fe806d13a1 0x7f4148843a83fb 0xc409081030056))))) (q (q (q (q (w 0xddc0c883970f86 0x374040803b009e 0xf5a018c8df01aa 0x4840de83ab005a) (w 0x7c40fa806500da 0x35401880ad014e 0x64404088df01ba 0xdec02740318076)) (q (w 0x7f641580a68103 0x17c1fc83ab007a 0x37406a8867042e 0x84c035814f02aa) (w 0x64401b804f0062 0x9c46f280ac8523 0x19bc06c88890712 0x10f40a984bb0f76))) (q (q (w 0x1ccc06d83770f32 0x84c0c88d1f006e 0xf5e148804f0062 0x11b41768113019d) (w 0xf5c01e83ab08e6 0x101c0328867057e 0x1ccc06d8153029e 0x13c01882130522)) (q (w 0x1392148c191006e 0x12ec016866f1222 0x1ccc06c87c70c7e 0x54c148803500d6) (w 0x84c0c88037029e 0x347c3dd804f0062 0x1ccc03581fc806f 0xdc0fec0dd01b6)))) (q (q (q (w 0xa4401a81910062 0x46c0c881fc806f 0xc41488035006e 0x19bc5d540378322) (w 0x7f601b80770e26 0x84c0c881e3029d 0x7f401b804f0062 0x21c04188668063)) (q (w 0xdc1b4803101aa 0x1f042f487788063 0x78e1708ab6806f 0x1ccc4d78b3b0d69) (w 0x18841a68ae103c6 0x1c4c2f388af0f86 0x7f63378de883c7 0x168c5c680cb0381))) (q (q (w 0x92421a899f18fe 0x1f0c2f3812503fa 0x17e20fec37b0172 0x2b1402e84170a32) (w 0x71c2e48a49044a 0x171c2fc424986f6 0x2e54612882b0a76 0xbcc12c4291842e)) (q (w 0x9f431686210712 0x8c411b8be10f86 0x1dc44208bd10cde 0xdec05c83770f32) (w 0x36da118c04f03fe 0x1ad413d8da905ea 0x92411882250522 0x31a44208bd10cde))))))) (q (q (q (q (q (q (w 0xddc3cc87130ee2 0x8c6027837b0172 0x926138827b1259 0xd2c51d85a916dd) (w 0x21045e887c303c6 0xddc3cc877118d2 0x8c4027837b0172 0x9663378afa83c7)) (q (w 0x1874148c0310dad 0xd8411686f50202 0x2d4c2b285f7112a 0x1ef412c85a91116) (w 0x188433787ab0e62 0x21045e886270c5a 0x2e41bb87990e26 0x1dc4634804f06f6))) (q (q (w 0x1b5c01886f484b3 0x8b40808b650c3a 0x19bc3d587310f7a 0x1c4c31686210ee2) (w 0xdec05c83770f32 0xbce12482e1809e 0x2e412482590695 0x13c1bb879906f6)) (q (w 0xdc42087710bce 0x78c46581e30462 0xdec05c86210cde 0x78e02783770f32) (w 0x2df444582e10f85 0x2e41248c6917a2 0x13c1bb879906f6 0x8c642087710bce)))) (q (q (q (w 0xdec05c85e705e5 0x78c0fe83770f32 0x31a45e888410462 0x78e3e4804f0ee2) (w 0x13920fec3bf0365 0xc6c66642318846 0xd941b387328493 0x17e4193860084b3)) (q (w 0xbce303862e85c3 0x8c217ac6370c5d 0x78c31742318c86 0xd963378978864f) (w 0xda633781010dad 0x18ba1ebc4330cc9 0xc2c14844078c0a 0xda43b842918dea))) (q (q (w 0xda63ac8deb0f32 0xda40188b650de9 0x37ac3cc843d0cde 0xf6c52f43698eb2) (w 0x10ee4158413082a 0x279a1b4c3690f91 0x8b22fbc3ab0766 0x1e6413e83690c3a)) (q (w 0x1ef43898deb087a 0x15f433787ab0e62 0xddc3cc43698eb2 0x13c1bd83688c7f) (w 0x1e6444488f286d3 0x37b2321c5eb0cde 0xc446934665832a 0x22560928de890cf))))) (q (q (q (q (w 0x1ad2465c30d13f9 0xaac018c03112b6 0x78c33787bb1a4e 0x1dc418680810eb2) (w 0x1bd45b88deb0f32 0x110c40886b48557 0x28c415548df8cde 0xda43e188df0f76)) (q (w 0x32443e480810eb2 0x1e643b8830d087a 0x32ca155cb711bd6 0x2b1c2b5873318b2) (w 0x1414337830d0556 0x37ac3cc843d0a0e 0x237e3b883690f86 0x1e643378de70d69))) (q (q (w 0x1a2a496c04f1bd6 0x15542cf8615088e 0x24b42d18be10ac6 0x141c28284f70f8a) (w 0x37ac21e8c910f92 0x1f1c0f183690f86 0x16e451d468b91be 0x1f1c63383030d16)) (q (w 0x14141b487c311be 0x10f40f1891c8d17 0x22245b882ab086e 0xda43e1866f0f8e) (w 0xaae6f58799087a 0xe1c1c483610521 0x28ea148c7710cde 0xaac299860105ca)))) (q (q (q (w 0xda43e185050d16 0x10de5a28c728557 0x16043e0804f085a 0x1f0c0408759064e) (w 0x36bc37a432786d2 0x106433787c9064e 0xda43e184310f76 0x324431743279922)) (q (w 0x1e623ddc1e30d17 0x1efc6f58b6f06ca 0x166413887bb0b06 0x2043ac83690f86) (w 0x18ba155c3270556 0x222459843278b02 0x14cc3e3852903c6 0x37ac1b487c30556))) (q (q (w 0x1efc2c1868a8557 0x2043ac81e30556 0xd961bb843c8557 0x12d2155c04f0556) (w 0x24da345c5ab068a 0x1f0c1b2866f0a7e 0x1eee3cc804f06d2 0x23ca46fc607064d)) (q (w 0x1bd43cc87c90cde 0x13c3dd8c9f0426 0x1d623ddcdeb069a 0x237c3e0492d91be) (w 0x84c32186f4926f 0x22bc29b87c704b2 0xda43e1804f0f7e 0x19bc33042138f92)))))) (q (q (q (q (q (w 0xd346f5804f06ca 0x23ac1fb834084b3 0x171c39983ab0472 0x1f0412c853f0a7a) (w 0xba415583690f86 0x1d642c182f30f76 0xd940f1821306f6 0x1f22109c04f0f92)) (q (w 0xc437a42598c86 0x1e643b8866f04b2 0xc6027837b0eb2 0x57c4b780b50579) (w 0xc4c23f82730cea 0x1d6401886d701d6 0x1cc43de837b0e26 0x78c19587710cde))) (q (q (w 0x1f241b282ab0b36 0x22243cc87c7009e 0x1f042808c1c8063 0x2d62c185810f7e) (w 0x2e12018cdeb0061 0x100c12242598ce2 0xeac10c856b0682 0x9642e485c70e66)) (q (w 0x14a402782ab03c6 0x1f0c29e853f0426 0x22bc3b881d10b06 0x78c49b83690062) (w 0x36d402787c906ca 0x19c45244213809e 0x160c33842598b06 0xbcc3e0427383a2)))) (q (q (q (w 0x334c1398b7b057b 0x160c0e882590e66 0x1dc4457837b0eb2 0x1f241b282ab03c6) (w 0x84c0fa8529009e 0x20b20fac3690f86 0x7d401842138b06 0xd94040892c8063)) (q (w 0x1f040f187c9009e 0x1efc2808b4e83eb 0x7d404080310556 0x71c14882a884b3) (w 0x13c3e48365038a 0x37ac3cc808104e2 0xbce44a834a84e7 0x7fc10943138cde))) (q (q (w 0x1f0c2d182710626 0x14040f485208627 0xc415587bf04b2 0x261418941e983ea) (w 0x1e6413883650cde 0x37ac027836904e6 0x2043ac877103d2 0x31bc30e895c83eb)) (q (w 0x1d640f481f50582 0xaac3b882710102 0x20602783690f86 0xd944ae82910c39) (w 0x7a63b8804f0f92 0x9ec0facc550d69 0xc41b487c303d2 0x7a6027863f0102))))) (q (q (q (q (w 0x71c5a785011209 0xf2c5ef4259838a 0xbca139c81d0a02 0x9cc48282370482) (w 0x16642ca84010cde 0x2d42b582bc84e7 0x13c3e4836503c6 0xda43e185950556)) (q (w 0x158205ac0810062 0x140451c8409148a 0x9cc05a8905103a 0x1654200804f0122) (w 0x7a43df82590b32 0xaac0188081048e 0x1f0c0fa83690f86 0xc6040803106d2))) (q (q (w 0x13c018837b0eb1 0x20645487208063 0x12e44fc846115bd 0x11cc41540b58b7e) (w 0x6dc064808f0b66 0x105c05a84ab11fa 0xd142d941e3881e 0x2d141d58a2708e6)) (q (w 0x12ac0f1802713f2 0x103c1ff8417016a 0xddc403825c816b 0x97c6778aa083c7) (w 0x32a40e581e304ba 0x16fc05c842d13f2 0x20c02988fd1016 0x103c05a800300aa)))) (q (q (q (w 0xe1205ac41700ee 0x81448d41e38c62 0x58461d8047002a 0x1274344401582be) (w 0x1cec5c840478936 0x7d61bf8ca683d3 0x186a12cc40302a1 0x225a139c3530c12)) (q (w 0x12d2148c41d0842 0x1e0a155c4b117ca 0x18ba15ec793061a 0x329a179c43d117e) (w 0x33f43cd43138b02 0xda622d8c408683 0x18ba20ec24113fd 0x1d9c3ff44218bc6))) (q (q (w 0x235c1d588150fe2 0x10545ca83b10d0e 0x87465d45a39ba2 0x168c41588d70d0e) (w 0x1aa413886e304de 0x22400f8dd10712 0x1ff43d2830d06f6 0x1df41bc843d0396)) (q (w 0x3ec35486e28b47 0xfa4534463f8eaa 0x19860af81250c87 0x3bc326834f0215) (w 0x235c34380430cc2 0x1d143ef87b51056 0xde43d28089003e 0x1c7c1bd87910efa)))))))) (q (q (q (q (q (q (q (w 0x10c6b284148087 0x37442d186a90dc6 0xe2414382830112 0x15ec00f877d061a) (w 0xde43d287fd087a 0x42e10d8cd88087 0x2246e884330c5e 0xa0e1bc843d06f6)) (q (w 0x15ec14180430fa5 0x15ec14187d30c7e 0x1e943be87fd061a 0x38c6af404386f2) (w 0x267449285070ab2 0xc3402187e903de 0x22400f8dd10ffa 0x1df41bc87a5087a))) (q (q (w 0x2672021c5850e3e 0x272a141c0891582 0x20ac4d5809d08de 0xbd43ff409d885e) (w 0x42c3f4857b1ba2 0x16140218283013a 0x89a021c37b0112 0x9bc5ca82370aae)) (q (w 0x165c1dd8a2d013b 0x2ab420984150b32 0x10c3fb84350532 0xdf2021c08906f6) (w 0x2a40558041033a 0x74457180a998aa 0x14405c85830efa 0x1fa402183bd0826)))) (q (q (q (w 0x2b2113c4150776 0xeac0cb88d70082 0x2a41fd824300ea 0x1c9415385991bc2) (w 0xec41de84130d0e 0x10c05c85830216 0x10620a83bb0fd2 0x1045d08a77044d)) (q (w 0x1e4420a83bb0a0a 0x1c92020c0430172 0xe4405640758b06 0x235c300847d1252) (w 0x1ff429483db0756 0xeb46e888510a2a 0xef464686870b06 0x1fdc03a877d03a2))) (q (q (w 0x104c1d8810b0082 0xeec3f480430172 0x1ec4c94041882a 0x122c233844c80eb) (w 0x160c28a40a98912 0x319c29487e903a2 0x42e6e8832316ce 0x2d040858d8717e1)) (q (w 0x42e1bc80b90efa 0x1f4c113c1a110c5 0x1ff4251849f0dc6 0x127c271410b8216) (w 0x9ec0f087fe846f 0x1e441a987fe8487 0xdfc21e801f070e 0xa1e0928b0e8507))))) (q (q (q (q (w 0x10c04487c50d3e 0x1df408685790fe2 0x9f414487650d7e 0x10e38f801f0506) (w 0x104c20a802f0139 0xa640448c551bc2 0xdfc189402f886a 0x14646e58c54813b)) (q (w 0x7c68689e70a0a 0x323c01784350f22 0x43404e87f0821b 0x1fdc6e8802f0172) (w 0x319c3fe409d8086 0x373a086c303061a 0x58c141c0e301ee 0x7c6e881f51a72))) (q (q (w 0x2a43e242998e3e 0x72c2938975075a 0x238c347810d05fe 0x1d143da815f0252) (w 0x1c7c141801f1ba2 0xa6403c81f51a72 0x141c3fb871f1ba2 0x1afc02187910efa)) (q (w 0x8742b040a9813a 0xeac46b868707d6 0x1d5458984970762 0xa0c3e286e30a0a) (w 0x57c34f80e301d2 0x1d943be871f003e 0x584143871f00f6 0x2a438f801f050e)))) (q (q (q (w 0x10c3fb809d0d7e 0x7c12180b88533 0x14fc6e342438f22 0x18042fe8bcb1682) (w 0xc3408687fd0a0a 0x1cfc3ff885b0606 0xa64121826d0efa 0x7c04e86bf0152)) (q (w 0x1fdc1bf843d0f22 0x3dc24540438086 0x1fdc6cc87fc813b 0x218a054c6370c6a) (w 0x29b4371410d8336 0x43437f88630342 0x1c7c6eb857d0fee 0x1e941bc80b90efa))) (q (q (w 0x1ffa086c7910086 0x2e2054c10d0152 0x1f4c3ad83791baa 0x374402187a50152) (w 0xeb408586a08153 0x10d402084150f8a 0x1c7c03b807b0d7e 0x1e941bc80b90efa)) (q (w 0x1a1a020c0a90086 0x25240f483e90cba 0x1f14249844f08ba 0x1bfc0b180e301ee) (w 0x1c7c00f8125024e 0x1df4054804102c2 0x1063c8871f003e 0x368401489c30379)))))) (q (q (q (q (q (w 0x10e4f3821b07ce 0x1e42054c07b02c9 0xc3a020c04119ea 0x107c3e2410b87ce) (w 0xfdc58c410d88ba 0x90e1bb804083d3 0x202214cc19117a5 0x1ec11642f587ce)) (q (w 0xc4e096814e861f 0x24ca1a7c82b1329 0x139a226c62701d2 0x6740574467893e) (w 0x12dc49c84b888fb 0x1456406862e8947 0x1c643e681750db9 0x1c540b983408aaf))) (q (q (w 0x121a1a0cd5b0db2 0x1b8a2acc4e314b6 0x2cea2d1c6e70c0a 0x1fb437c86b906c2) (w 0x1f4231fc43d0f3e 0xf942af46619a4a 0x63c0988db28ceb 0x1c52344c1671622)) (q (w 0x364c391468f82be 0x2062354c7950e06 0x18243f646b58bb2 0x18e439146d78f16) (w 0x1cce55e829e8e63 0x35fa15bc2b71b99 0xfdc20a47598006 0x2014447475b882e)))) (q (q (q (w 0x18d43a747718fa2 0x34a430e47bb967a 0x4e4343461d80f6 0x187c46e47bd826e) (w 0xd2c1bd8b288f7f 0x1f2624f8d268f8f 0x20163c1860f0f41 0xe6240ccdc51175)) (q (w 0x1ac2416c2a1063e 0x1a94379870f02d6 0x21461bb8a748d4b 0x216e34e860710e1) (w 0x181c3d4817b0fad 0x178c5644889914a 0x45e2158116911f 0x3112416c19d1059))) (q (q (w 0x10146cf48958b06 0x22a62eb892e912f 0x252a457c17310a9 0x160c4a748dd874e) (w 0x246e0d58a42920b 0x2d0a494c0cd0925 0x179c4ec492d8322 0xd3e1d3834e925f)) (q (w 0x2da40cc0031031 0x191c2c440b7873a 0x191e6ae862e8b13 0xe1e1bf843d070d) (w 0x1ad2454c6051151 0x31449446b58c7a 0x24ce31a8ba89253 0x261a139c63b04e5))))) (q (q (q (q (w 0x33c4444893782ce 0x1a7c018493990a2 0x12641e085029297 0xc4071845b10ea) (w 0x24e4305869f02be 0x216c09287790933 0x256e53a8139026e 0x256c30384990f01)) (q (w 0x4e409b885b024a 0xc64003449994ea 0x2d8c3bc495b863e 0x264e56a880092f3) (w 0x1742ea81c70449 0xdec25a84b908e6 0x1ea418689930696 0x24e430585b306ee))) (q (q (w 0x264e400897914ea 0x3194361819f05b9 0x3dc3d4837b0172 0x1bac373499586ee) (w 0x11ec1fe8d3f132a 0x20044c9844708aa 0x25e424c8a750c16 0x9c1a786c29327)) (q (w 0xecc2928da903b6 0x24e402e82250386 0x29d41bd80b901ee 0x26f41d585390972) (w 0x16cc2e389790932 0x182c4c985b70a06 0x58c03b834e844b 0xd2c1a68b3b0d86)))) (q (q (q (w 0x140c2e383ab044a 0x187c2db85b3137a 0x25e407b84991272 0xdec05c860b1326) (w 0x89653a83770f52 0x10ec63f808310b5 0x32e465e49959056 0x20ac4ca869b14f6)) (q (w 0x11ec30f8b3b0d86 0xddc3d4837b0172 0xf6c10749cb94ea 0x1dc03d8a690d86) (w 0x26c410b81bf02c6 0x36a4361899506f6 0x11544e5834d0696 0xdec05c822508c2))) (q (q (w 0x29d449c860b1326 0x25e407b849908f6 0x216c1da83aa841f 0x26545ca84150d36) (w 0x11840b180771056 0xd2a112c60b08aa 0x24e430f8225130a 0x3dc24c847b14ea)) (q (w 0x1dc21d422592f2 0x12d42398503130b 0x182c11285b30b6e 0x25e424c80f702c6) (w 0x1ccc48142259272 0x58a399cbe11412 0x240e4bc80f71272 0xf6c3e382410ae9))))))) (q (q (q (q (q (w 0x1dc21a8de10826 0x9c413e8cbd1206 0x126453a87a1044a 0x29d41bb820f0c0e) (w 0x8946d486ba844b 0x25e407b820f0c0e 0x83e53a8db51272 0x26f425a8473076d)) (q (w 0x16cc43a85030932 0x182c107803108b6 0x89659387d6841f 0x12663f986071001) (w 0x1e12107c20f19e1 0x1c2a2bac7b10c1e 0x2bfc1fe47c792ce 0x24e60928bc49207))) (q (q (w 0x1d524b3c82b1559 0x1e1c0df499381f6 0x202433c8412932b 0x197c339828c8cf3) (w 0x1b0c31a86c0851b 0x1e4c31a87948cbf 0x1c0c31b86fc8ce7 0x1f5c30487889363)) (q (w 0x12dc43786f09397 0x16fa4fec4bb098a 0x26ca516c05300ae 0x351c36c49b38b8e) (w 0x8fc0a94a318302 0x1b4418a8792847f 0x29162ee862e9487 0x24a622f89290b6d)))) (q (q (q (w 0x16da4c8c9910441 0x1c5252dc45f058a 0xb4433b47318e62 0x29de66787a694bf) (w 0x1daa549c7c70e41 0xc343fc42bd857a 0x2a8a550c77b0f46 0x179c3c54ab781d2)) (q (w 0x257438c4ac18ed6 0x2b1e07c8d62958b 0x1e52564c0f9019d 0x230646086f106c2) (w 0x2b5625b8b150971 0xf9c43d887712f5 0x13ec2b0497b93ce 0xfa46b044fb8ab6))) (q (q (w 0x1e8c2bc8ca695bf 0x1e8c2bd879e95c3 0x1fec2bd87ec95c7 0x22de45b878095f7) (w 0x7c4679823d0719 0xe9c4a485990c02 0x17242fc438d8a7a 0xe3667b853d071a)) (q (w 0x171c26a840515e1 0x33dc2fc89a3168a 0xeac4a18cf295e3 0x29d467b85c70b92) (w 0xaa257fcaf10a7e 0xe441308221191e 0x14fc41189430e7e 0x9861c68a7515e2))))) (q (w 0x16cc42c80c91315 0x17f413083ab08aa 0xe3467b8a7515fe 0x1b9c30486d084c3) (w 0x29d41e88a008553 0x208e1f68b1c871b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1188999232510689289),(10,1193225992035504769351963476334033625973735442),(14,515043509127709532471063355532),(15,16241279009),(23,132503634829457),(24,1753174),(25,80274080784414),(27,128657222721642),(28,7416311777694326096007),(32,16241868914),(33,129207381917865),(35,123314123386405015691821122),(38,544755279439118145865691332752),(39,14362820694),(48,12953460790),(56,7453178230496528367648),(58,4169428061659701960721),(64,16644055070),(76,85214231707662),(78,4353823459647710224415),(81,1121520016569073824),(84,211686226661654545),(90,8966158072846357151918),(91,2028471242300489109506482273075206),(92,1425454),(93,1117024664621220021),(105,64469342855604394662855955021918552082),(107,64383048328715367900954771),(108,9187293788211378331784),(111,990879882575880209),(112,64078972100324597892792456),(114,614088687900872197106937569428),(115,130307833077937),(117,14362542103),(119,117570471175457090184601610),(120,15503909011),(127,14362542231),(128,4169256924873861890073),(133,15772434571),(134,599226755274964923006987788302),(139,136904701649097),(159,80274080784430),(160,132506721984657),(162,72845344589573134576918664),(166,121508719665298),(173,2393596696664114799487050347438107),(174,16712106089),(175,17594266632214),(176,17594266632206),(177,17594266599438),(178,17044175241230),(180,105563586494497),(192,85772108308513),(194,85771571437601),(195,85768417058849),(197,123155504037921),(199,123158188392481),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,122406174417886809864421391),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(228,194621209362531),(233,123709018349725),(234,544971292731113504),(237,95668787273862),(238,126455112851590),(240,562985691509030944),(241,74960485050448829766664224),(244,7564079388915934544008),(247,1117024664487215319),(249,62871485144761566481203340),(250,67078129041473),(254,1040440926806360202),(262,123709823361177),(263,15704932475),(264,133606769811486),(265,463901001410535466),(269,15772287118),(272,837765199746654346),(273,8634112172070593200299),(274,128657893843040),(275,132506252222617),(276,129207717191825),(278,174242850776866923983668606799832529756174),(280,508960090381090833),(282,9187564032779745763501),(283,4722911471757045719072),(287,544751652587908354480348020884),(289,16241926258),(292,1121529913448865973),(294,117570471193471488694116358),(297,4243021385370123362333),(299,15101075601),(300,66498631741153310279942292),(304,1121528813198983291),(305,8707921663066107158703),(306,1085494517749588166),(307,11879637135),(313,563009333223759931),(314,132506722246832),(315,123709890822301),(316,247607957310063223079140941863),(321,8929264525865199591447),(323,15771746331),(325,2271877479334687806636249575604240),(326,2271877482961575959455378239143952),(328,117269494288329120636485649),(329,4612230989720387510304),(332,7416298266895443984529),(335,1121528812594897041),(340,102264782938136),(341,990907379225952402),(342,133606435160279),(343,8892393622246639878319),(347,9187573055923462873261),(349,127008022683795),(350,1116998273186873401),(355,102266662445202),(356,133053390684339),(357,133052988022930),(358,134704335896755),(359,133053390676114),(366,123709286514833),(368,1121523863450353816),(373,98968060395688),(377,8855491103254693986334),(378,15772229774),(379,132506252222609),(380,136905573802137),(381,123709823656089),(391,174242850776866923983668606799832529756177),(393,56826413324833400558870668),(403,576527830432440367),(404,136351858401432),(406,129207784390830),(407,129206173704365),(415,9187577560621528006842),(416,123158188458017),(417,16309215433),(420,133605092827283),(423,127007083077774),(424,4722659249284238778385),(430,123709018407069),(434,1532033),(436,126458267328631),(451,35738154827808),(454,128106595041403),(457,9187559536327816569041),(459,132505379938449),(465,14794739153262386675778),(471,127008761372846),(475,1094501717474181324),(484,563016481593065532),(490,1049431081818857606),(491,15100747921),(503,6862837375893064040480),(504,563012083009683516),(506,869293696008462390),(510,396364601467789343),(515,576529479699947630),(526,130307833176253),(527,391843406298734606),(528,576527830231138359),(530,1080993112984207494),(539,129206039568541),(540,123709286916241),(541,127007821275278),(542,1572993),(544,1085494517279621265),(549,123709823656093),(550,4538191806347448934425),(556,562985691509096480),(562,15101075613),(563,4722911471756710117408),(564,127008022642835),(565,436896997308817433),(571,9150639005137793646639),(574,62871263855890825760309384),(575,9150269678076404564000),(576,136904701190297),(577,75264192123277897162563644),(578,531473140380483654),(579,531473140380483606),(580,531473140380385302),(581,531472590289027094),(584,136905372475561),(588,136355146326136),(593,1008918480274292890),(594,133605428011155),(606,123315045737123898500644930),(607,123314123386407213708361757),(609,9150161557050395721758),(616,123705796829329),(617,576523981604839483),(619,614090799757528876717321748497),(620,436881601528569878),(621,70729023338881491644309530),(624,576514084792107088),(625,576514084792107040),(626,576514084792041504),(627,576514084523606048),(628,297140974714950986839901093940),(634,1085491220019675281),(637,1058470170803470504),(638,194621209395299),(639,1067482319538487494),(641,15705358563),(642,16242229475),(643,16242262243),(644,563003285641371677),(646,1121528814071316649),(648,9187564044875917443246),(650,8855473078960982540406),(653,130305752514731),(654,124807925784691),(662,98416425255046),(663,132504708784326),(664,68727597850734),(672,1085494518957547689),(675,74962293200719305290121384),(676,73148867037286541061120032),(679,8375371309099063795754),(680,123708481208477),(683,1035951069798907937),(684,381324222079993291746180333590),(694,12483256350),(696,129208119574663),(697,544971292731129894),(698,128655343706179),(707,309521584070648515997811310680),(708,302093037066712476841127903264),(709,1121530463809020113),(721,133051108515864),(734,508942495779258400),(735,114912522731674),(738,4612235521361185693788),(751,136355684073591),(758,299617459219596615550576746528),(759,133056142319815),(762,78617161973782),(763,1058472920253857996),(769,1121530463204581529),(773,16242262139),(782,614082942625356764696279244815),(786,15101206688),(789,1058470171273437386),(791,70376932425838),(792,136352327991353),(793,16644964481),(799,69520318880206195565912095),(800,58034195162537549952704534),(801,10335928459),(802,549504033309073455),(803,594280737478681213076761428086),(804,136905372278937),(805,1035945575596540038),(806,14315123789751604543522),(807,8892109854235006476430),(808,15089733908562725388294),(809,15089887040847405711394),(811,2203913),(812,136349911801884),(813,136355683942519),(814,14430109831),(815,136349106577424),(816,8855446079355061403737),(817,136904701657289),(818,132506251927705),(819,14765211787),(820,123709018054801),(821,127558852329607),(822,1121528813467541680),(823,14362001441),(824,8375353294700285845542),(825,136351925149754),(826,1062978718434410635),(827,282270278373146871828672757766),(828,130306356625550),(829,2434136759790973803798492227059736),(832,80273610948638),(833,136905372786745),(834,1035908187906162790),(835,1089951383434608754),(836,67707963330605608711839777),(837,1103515514134028467),(838,9187523454194013405216),(839,1008859095236821014),(840,1080944184179867760),(841,702641815480746012),(843,8855446083206707806350),(844,1116972981198831736),(845,126458200195277),(846,1053922586415644778),(847,391843406298734618),(848,396364600662482975),(850,105563586428961),(852,837755300919640078),(853,15101296852),(858,67078330392679),(869,684627416971264024),(875,126456320450662),(885,544983389170819097),(898,1121524415823773900),(899,4612235521359776063548),(900,15100780689),(907,16644833409),(914,1089976671128141934),(915,4612194960923368480800),(917,80273610948662),(918,837749804301860922),(919,864771402066083904),(920,15033442334),(921,75264598474126657527873681),(923,1094498968359354514),(925,132505581207753),(927,132506923409578),(929,74962293200719307437859016),(931,9187559539076595622088),(933,4612194960923368488992),(935,98967590600828),(937,116009685147786),(938,14429634695),(940,126458199761035),(941,13758939278),(942,133056008208589),(943,16644628599),(944,544988885588344857),(945,7748434220419281494070),(947,68727396507755),(948,74960485050441682538389526),(952,594278925122996459962341048334),(963,14429577351),(989,1116991675178483841),(990,1089973924563828850),(991,4538444013425616412704),(995,105561236906014),(996,4464643554371925893176),(1025,16309215430),(1026,1053947878404218944),(1027,1080969473349263407),(1028,13557637262),(1029,1094503917571096746),(1030,131956831797359),(1031,4058499894839557218321),(1032,4722659247634904252433),(1033,35667370426252419142180911),(1034,129206374768782),(1035,112713499271313),(1036,114362498269323),(1037,136905573769387),(1038,1094503917638443206),(1039,436897547735801887),(1040,5050921702712615728929378366210248),(1041,1094503916496986251),(1042,15772385490),(1043,126456723071040),(1044,1121528812528042168),(1045,14228791441),(1046,869298093518168209),(1047,136905372541043),(1048,133605495578802),(1049,72541305137525238052282400),(1050,13959225359),(1051,4722803379867624931353),(1052,118210990121095),(1053,131957100691567),(1054,1085497268072095913),(1055,16643973207),(1056,16644751479),(1057,16644882551),(1058,544988887132012576),(1059,563017031751745646),(1060,1094477525801844870),(1061,123708346867854),(1062,136355885252793),(1063,118211527385238),(1064,15705055355),(1065,132505379938503),(1066,247715573772001294),(1067,436879402505281550),(1068,102266997989522),(1069,1053922586415644795),(1070,562982942729977882),(1071,111610900070428),(1072,851266649557827642),(1073,16175079584),(1074,12952387614),(1075,36574359997414816983998489),(1076,132506252288160),(1077,4722875425365692776465),(1078,1089988765218496535),(1079,86322065752122),(1080,80273610948732),(1081,1008886590141939808),(1082,133605831139506),(1083,15101305041),(1084,127008023118026),(1085,15101231313),(1086,9150593937253400952928),(1087,132506252296390),(1088,73753441105019577429360699),(1089,117658147283078),(1090,117660630048832),(1091,14362271774),(1092,8634085138373972074527),(1093,14362312823),(1094,1117015867252219958),(1095,16241319991),(1096,9187347831406638301320),(1097,1117015865775882297),(1098,468430990793433135),(1099,133056813514957),(1100,136347428249630),(1101,16643973150),(1102,133605831139509),(1103,1117025761380720704),(1104,136352327721024),(1105,136354475204704),(1106,8634085138372831223839),(1107,1094504467595583658),(1108,563016481592983602),(1109,1116998268892332096),(1110,118211460276366),(1111,292764214429425678),(1112,69823804902845401987997718),(1113,37783285803518647209517103),(1114,131951596937240),(1115,12483256374),(1116,1053965470992777249),(1117,936857585822335110),(1118,14765670539),(1119,131957099716638),(1120,102265050898493),(1121,15101198369),(1122,563003285104230429),(1123,1053928081825734717),(1124,864776898683871263),(1125,544971293066715168),(1126,1094498968694898834),(1127,1053905541636317214),(1128,563014832191553595),(1129,70376462573671),(1130,69823804902845401920643094),(1131,118211795427475),(1132,132505111175335),(1133,9150670557827942449320),(1134,1121529913986040021),(1135,576529479699882031),(1136,131957100232815),(1137,123615100291544634567647238),(1138,1053965465556877359),(1139,1053965469784858720),(1140,129206375014545),(1141,129206173802669),(1142,131957301846188),(1143,1080987070167130256),(1144,127007552815239),(1145,562985691307573277),(1146,4612167936026263920666),(1147,1121529914053157045),(1148,33249260316405307319509009),(1149,4501523500931586908186),(1150,1040455772025503878),(1151,6494024117452704669832),(1152,4612194960923368349713),(1153,8116963757031858372639),(1154,463901001343385614),(1155,7084382987553988771984),(1156,544999333096251417),(1157,36876591452328370553446455),(1158,118211057139847),(1159,7674750867052342616200),(1160,13288718417),(1161,4612235490020338933786),(1162,4722929492202868924445),(1163,4353949547791886106646),(1164,2028404386284037923462673126735878),(1165,262473513392659557448776220682),(1166,8596759265629327753272),(1167,136347294523422),(1168,9150639008432972570679),(1169,72846488431801645016768544),(1170,15503909014),(1171,136903225057464),(1172,133605831139475),(1173,114359343890567),(1174,62870636581025026764054663),(1175,463901001544753174),(1176,123709823328401),(1177,563016481593196636),(1178,15771557918),(1179,1843233),(1180,85221747982367),(1181,616566985867583820107105140768),(1182,806209208243904534),(1183,508942495779250208),(1184,126458870554720),(1186,9150639005139001606187),(1187,4353895502947090292758),(1188,16174973137),(1189,963800558974787610),(1190,4501523500381562552346),(1191,4058747597217444741134),(1192,1117015863091470423),(1193,129207784136843),(1194,136905506693301),(1195,15772205198),(1196,68611041800172174246895671),(1197,869296444452053127),(1198,463901001410535438),(1199,1117019164310954048),(1200,67706930285898837292154912),(1201,58033752395643783844462623),(1202,8670987639222433071242),(1203,118211728253063),(1204,1040449725651320982),(1205,36876591447815424003498039),(1206,15503909077),(1207,4353683833214512390169),(1208,9150125540347669119002),(1209,56220437682920203387068467),(1210,127008761372838),(1211,120960708993171),(1212,15704481846),(1213,133606435201222),(1214,1103514963975757970),(1215,8928737595362948358158),(1216,132504641192071),(1217,1044962122311188519),(1218,127007821275151),(1219,1843360),(1220,16175079644),(1221,15772303514),(1222,833234654902837280),(1223,98967590600758),(1224,6862999541770848927915),(1225,14429659271),(1226,968369037439525002),(1227,118211728736406),(1228,111063963394187),(1229,133605092835482),(1230,127008023068814),(1231,13959913611),(1232,118211728736455),(1233,15101305032),(1234,7084252354570109820987),(1235,128658296463466),(1236,118211460284617),(1237,1121530463741853896),(1238,118211594117267),(1239,132506654679185),(1240,131951865372700),(1241,9187573050424696651975),(1242,9150670557827942711496),(1243,118211594076295),(1244,118211124355222),(1245,299617156988200271335037263919),(1246,14094540954),(1247,851247403742085146),(1248,4243233079294842822703),(1249,14765605011),(1250,1080992561818869790),(1251,136355885252797),(1252,15101198536),(1253,123157785567328),(1254,8302003221998886633617),(1255,576523981403381807),(1256,128107333427404),(1257,15101173920),(1258,950307905725718559),(1259,7416487421928285585556),(1260,4353895502396998934550),(1261,8486186851289478258712),(1262,576523981604872279),(1263,508960090112655377),(1264,16309215382),(1265,133605831188693),(1266,133605831123098),(1267,15772287174),(1268,123709823385745),(1269,4538335941879778246681),(1270,16712106153),(1271,648548036309671951),(1272,783705503623798799),(1273,133605764030669),(1274,562985691509047322),(1275,123155772309537),(1276,127007620407462),(1277,1099011915513651410),(1278,61057616682885269330567226),(1279,130307833176236),(1281,131956831346800),(1282,109412682498185),(1283,869298643206905910),(1284,1121528813870252208),(1285,900812294585450633),(1286,7711644334306893152404),(1287,265729972281516054),(1288,8117414157133615882380),(1289,85772108693537),(1290,1121528812326690992),(1291,900821639964467334),(1292,1117026313418735794),(1293,563014832325795950),(1294,1085496168627699915),(1295,309520977762821076142776508458),(1296,70427603630808318149271692),(1297,15101214925),(1298,118211594018951),(1299,102265051635847),(1300,117655663566870),(1301,7342335626572483805222),(1302,114912388046987),(1303,80274080784438),(1304,1008892088638775327),(1305,576529479699906619),(1306,55616491349509745386070151),(1307,1117026313418997970),(1308,71637378225854510466957447),(1309,136905574195431),(1310,544997684231815238),(1311,8966198612941531087050),(1312,8966135536152227135542),(1313,9150422813657874776121),(1314,576527830633791543),(1315,4612235490020875804698),(1316,1121529913046163637),(1317,14430126215),(1318,13960298631),(1319,36876296263881447094837295),(1320,132506252296327),(1321,118211594502279),(1322,563003285909995552),(1323,129206710411411),(1324,544755278406032920444406988938),(1325,1094498968694907027),(1326,869296444452053046),(1327,282270278373169389826809610246),(1328,136905439903965),(1329,127007150432391),(1330,136904701657257),(1331,8633553655887474974734),(1332,13557252238),(1333,127008761045127),(1334,265742616665235481),(1335,1121528813937361065),(1336,64987437370481044064665735),(1337,1058472370632261837),(1338,15704998011),(1339,1117015865776078881),(1340,1040455773166354566),(1341,1121528814071611596),(1342,1058472370632261832),(1343,4243142982560129671199),(1344,391843957598208031),(1345,115462278439051),(1346,9003002017000365203609),(1347,15772434602),(1348,6789217058629136621704),(1349,558494184697487386),(1350,129207717503186),(1351,391843957598109727),(1352,9150666051479267508390),(1353,136352327213086),(1354,133605092409491),(1355,15503909074),(1356,1121528814205984976),(1357,8707921672960638042284),(1358,4722659247085215539225),(1359,4353868498943659786262),(1360,1117024661869035577),(1361,436866758121570326),(1362,1080992568462647392),(1363,576527829895405623),(1364,9150670557827942441133),(1365,133605831123122),(1366,118211459817607),(1367,127008022544518),(1368,1080993118353596618),(1369,1022385842474016842),(1370,1085496168627699916),(1371,3578916065873425023001),(1372,14430060691),(1373,103916332540050),(1374,1121529914053157077),(1375,133606166683861),(1376,126456320417850),(1377,806192165813674015),(1378,8485749998277332549646),(1379,64986551913254707258335368),(1380,64987511238522682488291475),(1381,123708548587665),(1382,96217066496030),(1383,9187564044875917402320),(1384,132506251952273),(1385,576525630872313915),(1386,1089988771125084306),(1387,131957167767756),(1388,123708548259985),(1389,698105774689484831),(1390,8375371313497579864114),(1391,13423059083),(1392,8855301913587168927808),(1393,1080990367291924544),(1394,15772385434),(1395,127558852731046),(1396,8597011493599558443158),(1397,481918149437308975),(1398,15771746375),(1399,127008760782983),(1401,644062579161038879),(1402,508932599234945041),(1403,4612230989720387518496),(1404,1090003066991427798),(1405,131956831387759),(1406,5756032695184325312527),(1408,9187573052624927908041),(1409,72544072581561033482879120),(1410,132506990485703),(1411,132506990485680),(1412,133605092925590),(1413,9150679564477508780242),(1414,1094504467595583690),(1415,15771844750),(1416,123158188490785),(1417,132506923581645),(1419,869298643206905995),(1421,26901551181667118887346190),(1423,1035951066040360999),(1424,129207381745803),(1425,132506856267918),(1426,1121528813870399654),(1429,127008022642823),(1430,123709890896029),(1431,1089992070465749194),(1433,8855495625551522644155),(1434,15100805277),(1435,1085496168560591049),(1436,15100805265),(1438,1116991675178483832),(1439,1094498968695095482),(1440,136905439977673),(1442,14832697501),(1443,1049465171377447046),(1444,69521130735134064464044180),(1445,1121528814205796553),(1446,9187564046525453213905),(1447,1044962122310992040),(1448,1121529364297343187),(1450,129206845006024),(1451,1121528814004502732),(1452,71032730754029767500349595),(1453,129207784546474),(1454,7932820613957418115208),(1455,1121529364297343197),(1456,4501275802401184669725),(1459,136904768495769),(1460,85222285762590),(1461,4612194960922563051549),(1462,1058472370631721099),(1465,1121529364297343188),(1466,134706416484541),(1467,7084234306634415071249),(1468,1080966175620202523),(1469,1085496717980573866),(1470,9187573055923731357870),(1471,1080990361922691111),(1472,436899747228819481),(1473,121510464938182),(1474,1121530463943221474),(1475,12416606363),(1476,680096872194629658),(1477,1089970077414260850),(1479,53199119357155448965939336),(1480,111064097464474),(1481,9150675030637351862389),(1482,13960044683),(1483,133605428486346),(1484,837768498281513018),(1485,98967590600734),(1486,136903493427381),(1487,124806650757288),(1489,16443597013),(1490,127007553306825),(1491,95668787273871),(1494,1094503917571063974),(1495,549504033108009025),(1496,129206576095371),(1497,1094503917638443174),(1498,1121529913046376658),(1499,1121529913046393045),(1500,133604220297363),(1501,9150593952648576835612),(1502,16107962497),(1503,224308023312483),(1504,102266997989527),(1505,1089950282781990928),(1506,78617229123610),(1507,118211594092690),(1508,8264573738417010237454),(1510,120959836332171),(1511,129207381500043),(1512,15436791927),(1514,7416460396482029322385),(1515,136905372278929),(1517,1085496168560730313),(1518,436884901741330463),(1520,1121528814205984944),(1521,1049465722005807314),(1523,1040455773166362759),(1524,599235518769451343822939488281),(1525,120960373448861),(1526,8854729915197034840089),(1527,8892398125847945208020),(1529,869298643206905886),(1530,1085473625149415454),(1531,1121502422503882782),(1532,129208119345182),(1533,136905506594969),(1534,98967590600871),(1535,1121514518809747640),(1536,134706416476340),(1537,1085473625149415478),(1538,1116961434917298230),(1539,562982392370028573),(1540,9039467613148895084636),(1541,1121508470824566965),(1542,134156727894231),(1543,16309215367),(1544,4612194984015327404061),(1545,8855473107551103574127),(1546,129206710657163),(1547,133055269396603),(1548,1080943078694838302),(1549,9150148073741452017694),(1550,1085496717980688557),(1551,127001244287006),(1552,127001982623774),(1553,136904701386921),(1554,98967590625448),(1555,37783285817039342434476087),(1556,133605092581515),(1557,85214298890254),(1558,37783433413509929845137437),(1559,1053941280395296874),(1560,136905573703833),(1561,136905372401833),(1562,128658296397871),(1563,941318849084194848),(1564,4058499894839288782865),(1566,517946946456313882),(1567,128655343706227),(1569,1008885483583037465),(1571,517946396499173398),(1572,1053944571010342955),(1573,544988887400448032),(1574,1008905284121591904),(1575,517946396499173414),(1576,810742502202146832),(1577,1035926881885814886),(1579,133606300901530),(1581,1226677109833320969141501487879933566155636742),(1582,869298093987987513),(1583,968389380619190406),(1584,4722659249834464370713),(1585,4353697344012589121555),(1586,292759816382890001),(1587,136905372786872),(1589,7083941572658568880154),(1590,1035911484024561697),(1594,4464621008333423632416),(1595,129206576341137),(1596,7083941572658568880142),(1597,13960265743),(1598,133605428256915),(1599,127007552839815),(1600,563014832191529019),(1601,15772385427),(1602,8854941606369753817114),(1603,134702188298408),(1604,963853885288734746),(1605,15772287111),(1607,16174424203),(1609,797205857883873312),(1610,132506923573383),(1611,1121530463808970936),(1612,3209999211442194341917),(1613,75264524655622965134262480),(1614,62679277158430),(1616,1085497267669303441),(1617,4058540427786295001129),(1618,37783470306985980824322080),(1620,1094506666081501295),(1621,131953878589552),(1622,74054565611136138632970388),(1623,7859033637662647066764),(1624,55617266144289887205113992),(1626,4464548950739385712671),(1627,211686776753045521),(1630,131957099815024),(1631,8154420235271450837128),(1633,810742502202245148),(1634,1080962878159519856),(1635,1099011914909302969),(1637,16644980855),(1640,864793391291850816),(1641,98967926169768),(1642,15436013683),(1643,6862891410292029530143),(1645,8892353066758370107560),(1646,869296444452053111),(1647,1117021362931589240),(1648,128655343706142),(1649,133053390217246),(1650,74962256293718159831400582),(1651,128655343722619),(1652,66800715464475091397607563),(1653,123149664829473),(1654,128655343706166),(1656,15704481822),(1657,837768498281513083),(1659,16241868923),(1660,136351925067834),(1661,123155772473377),(1663,83569393803297),(1664,126454038716440),(1665,9150422813660022513722),(1666,6862837345655286128655),(1667,869293696008462448),(1668,869295894763380881),(1669,990907368890163222),(1670,1058470169729679498),(1671,698111270704111638),(1672,7121285486749087408273),(1673,1116994972639232050),(1674,1053944575707963435),(1675,1058470170803527819),(1676,66498041368780108440174737),(1677,1085496168560468137),(1678,129208120172752),(1679,123705595469969),(1680,8670987639219748421766),(1681,117655999504470),(1682,8855401009271242760281),(1685,1089973374606598168),(1686,1080990366889271354),(1687,85770228736025),(1688,1080949682677350433),(1689,67706967192906584519057504),(1690,941357881747013664),(1691,9150593984536695742522),(1693,128658296504431),(1694,8929215034653381017714),(1695,1008923972597653593),(1696,1053968769125048378),(1697,8633724803119682150415),(1698,8855446057364291846193),(1700,1080990369439408224),(1701,1080966173405634672),(1702,9150666047630171045977),(1703,1116994970424639603),(1704,1053965470590263392),(1705,770200758566076550),(1706,1053965465556934752),(1707,1117024664419237999),(1708,4464621008332886638617),(1715,56825306493165181198278796),(1716,1035933474257379361),(1717,7084207325725359611937),(1718,62871558931738411075223692),(1719,1053968769527701568),(1720,1117026308049682566),(1721,7416487435122425118868),(1722,136355885326521),(1723,132505379881158),(1724,864776896872423488),(1725,37783433390982034291654685),(1726,128658296397854),(1728,133605830647955),(1729,132506922918027),(1730,58034232317275162723229729),(1731,16175079624),(1732,8486340029207381065789),(1733,129206039658650),(1734,8929282579854114537607),(1735,114362834010251),(1736,1094498418939273366),(1737,265729972281516046),(1738,265729422391386126),(1739,1085496716772851885),(1740,136905372737665),(1741,7859263322892843270280),(1742,1085497817761079469),(1745,8523364150336531513478),(1746,123709488259281),(1747,1581102),(1748,211686776753012753),(1749,4243016880121228550169),(1750,127008023118029),(1753,66496823744058005491163275),(1754,1531950),(1756,139625333820366862),(1757,85214298890262),(1758,78617229123606),(1759,73145768033848692396458016),(1760,73146432067095200283426848),(1761,599215572010157218385327554577),(1764,941322697374924832),(1766,1121528813870252205),(1768,16241320050),(1769,576527830432489519),(1770,73148867100368276086997039),(1772,576525631207882811),(1773,544988887400505424),(1774,8928800659505587036207),(1775,549499634859982883),(1776,132506990280849),(1777,1117010363922989166),(1782,132506251952285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1a1c6c38d0c01 0x16cc2a280c9038a 0x128c22a84730bfe 0x2ac45a285010756) (w 0x354c249454587ce 0x29345ca845b1336 0x10141ff8a730abe 0xf9c55885010a8a)) (q (w 0x29d41308cf70a8b 0x27ec4d54943871a 0x33dc26a845508e6 0x268c5a2826114ea) (w 0x266c4d684249357 0x29342af845b1852 0xaa2500cb0d14fa 0xffc5004a738646))) (q (q (w 0x33dc4d583e1080a 0x15b24d5c26114ea 0x280619182a902ea 0x28043d4817b0ad9) (w 0x59c3544a019396 0x1824265887b09e6 0x26ac4048077074e 0x1b0a578ca7507ce)) (q (w 0xe2405c82890112 0xaa257fc61f127e 0x2bfc3d4832313d6 0x280402783030c12) (w 0x20241a18af11396 0x18244d5838d07ce 0x32ac53a84bb19ee 0x372410d426184c2)))) (q (q (q (w 0x27ae53987829357 0x26aa500c17b02ea 0x38c4f049ab80ee 0x107c0b1804f14e7) (w 0x2804578ccf7116e 0x9844e589430ada 0x250c2b68a011356 0x29d425d861f1396)) (q (w 0x341405c494384c2 0x1e0a4d5c3791596 0x15b43ca89ab11e6 0x23cc578856c91e7) (w 0x132c378838d0606 0x23ce13089431346 0x1abc0c1817d13d5 0xe34479816705ba))) (q (q (w 0x132c26389a30de2 0x13ea0bec2611286 0x1212130c50114ca 0x17245c2438d875a) (w 0x1abc30486c291e7 0x26ae1f38a749287 0x27ae37886090e05 0x6ca500c5c70755)) (q (w 0x254c5ac852703b2 0x2074299880b147e 0x5e465b49538a02 0x2344a180b90ada) (w 0x35dc41589cb084a 0x29d44f3841712f6 0xa433c882094cb 0x1d645328425076a))))) (q (q (q (q (w 0x12c422a8a75055a 0x5f44e184b7024a 0x33ca1daccf71356 0x365c52680430382) (w 0xab43ac83b51292 0x12c422a89c3096e 0x29d467b817d1356 0x254c08581fc8087)) (q (w 0x33dc02185011016 0x26ac4e184b714ea 0xab4281404382fa 0x49419c82b110ea) (w 0x6d20bec45b096a 0x27841f680c5181e 0xac419c81251336 0x16e42d785b30a06))) (q (q (w 0x116c0be84bb0c32 0x120a0bec6210c12 0x246a0fec3530c12 0xce419b80490456) (w 0x25246c7873a8093 0xde41a043b58762 0x20863b3871a8907 0x2e3a189c0d50625)) (q (w 0x216042891b806a 0x36d248ec91d0b31 0x9a405c49538b06 0x1e3c2bc878c84d3) (w 0x484171811a9357 0x29960f8800c85c7 0x2bc63b681770d59 0x201c35e81770459)))) (q (q (q (w 0x1d043ee87b3087a 0x5b437e4aff8f46 0x1ec6d34b158e3a 0xae43774b1982c6) (w 0x368c43c4b1d9152 0xec45aa4b278cba 0x207c24e84be9653 0x3cc63144bf89ca)) (q (w 0x182c160820e81e7 0x79c0ef85128583 0xeac4a48a1483cf 0x16cc5c385fc942b) (w 0x25242df85c708aa 0x364a598c3e7085a 0x14046c04b3b80f6 0x114462f8aaa9687))) (q (q (w 0x2d5668d8cda96a7 0x287e1048a1f0c5d 0x18525acccc70bf9 0x82410946158c72) (w 0x3e407d872e96c7 0x2dbe24f848696cb 0x31e2512c45b1449 0x28943cc870f00ee)) (q (w 0x25ec043818e944b 0x1cba014c029144a 0xa44c58053025e 0x20c0c78c78944b) (w 0x11843978bcf0996 0x1c3c0148077144a 0x5a456c89a2944b 0x1db420f86a51622)))))) (q (q (q (q (q (w 0x1c3c03b8057096e 0x11844c54b71944a 0x2dc60148b710e5e 0x5a44bd89d71345) (w 0x364c41281671622 0x4dc05e80c30f06 0x2dc4029872f08c2 0xa403b8a250de6)) (q (w 0x132c0b440bd8e1e 0x15c5b281630682 0x27844cd84b501c6 0x1e6422d870f00ee) (w 0x30c4f0497b817a 0xa44bd80530e5e 0x5a2014c0bd0f32 0x2f60b3834109a2))) (q (q (w 0x145e0e885830a2d 0x9e619c82790675 0x1ae456c87470871 0x16140bf81830dba) (w 0x1be45b587ec82ff 0x2daa0c1c4f302ce 0x1be43f6818302fe 0x59c346417f8996)) (q (w 0x5fc3f388690a7a 0x268c3f686f906c2 0x5fe1bf843d0996 0x1c720c1c1fb07a9) (w 0x7ee3d186bd02ee 0x2dda1eacaf10e15 0x1a8a3a3c6b10cca 0x1d1c0b981770cca)))) (q (q (q (w 0x1e661f589988e8f 0x1e9a4bdcaaf0776 0x30da233c43d08ce 0x201431749d7893e) (w 0x289c5a28824944b 0x289e1d38b0f08aa 0x2112512c43d1449 0xc3c35f4845893e)) (q (w 0xc3a557c7b50e3e 0x132c276427b84f6 0x121624f8484861f 0x2b6635e807b0e39) (w 0x1f42578c43d1ba5 0x2bc45b2c71d02f6 0x2dc61ee896495e3 0x5a22dec3030b79))) (q (q (w 0x24aa5bbc167166a 0x10140aa492b804a 0x157a037c06f048a 0x262a122c3eb172a) (w 0x1fd25c3c0c70186 0x2e5402f4b8d8c72 0x20c4cf83df00ce 0x5a41eb8b1080cf)) (q (w 0x59c59c4b958d4a 0x11ae1d6846a9673 0x286a2f6c5ed0c89 0x7e45484a1b8bae) (w 0x15ec46845218a42 0x1bec4bd86f89523 0x1bc25d0c5790af6 0x2094223837b163a))))) (q (q (q (q (w 0x15f42bc86ed0df6 0x2c7638084bb1436 0x1be449280fb1741 0x18bc2be857b0dda) (w 0x18f45dd849f0dea 0x1bdc30287010bae 0x1bd42c3862e8deb 0x175c31e86f7163a)) (q (w 0x17da2c3c7010c0a 0x167c2238a8d10f6 0x166c3ae8af909ee 0x17de50d87008b3f) (w 0x1bbc1bd890b0de1 0x1c042eb81ef09ee 0x1be42c2857d0dda 0x175c2cf46ed8af6))) (q (q (w 0x1be42c285bb0c0a 0x1bb42bc86fb0af6 0x18142dd85870bee 0x1dbc00a45878e02) (w 0x6ac05982ef0eea 0xce40af828505a2 0x183c0f083850676 0x116200ac63b06a6)) (q (w 0x249401840b38c62 0x1aec14487a0850b 0x2ff45cf8b2485df 0x17de0ff833c8b3f) (w 0x252231dc3bb164d 0x17a4018863b157e 0x2992376c5e31ba2 0x2d2c2cc8685047a)))) (q (q (q (w 0x303c59f85031046 0x14f45ff85f905ca 0x4ea11ec45b168a 0x86c4c58b8700a6) (w 0x116c4f08b3f0a06 0x210c2f3832b047a 0x37442f480310dda 0x2cc4281423d8bc6)) (q (w 0xc422d823d167e 0xcac2f18dd10bd2 0x1e7a11ec6ed1086 0xa3c14e80b9143e) (w 0x179c313862d0c42 0x16d2147c2710dda 0x2e5a2dac5fd1782 0x37442f4803107be))) (q (q (w 0xcfa11ec23d0bc6 0xeac19fc4510b8e 0x124a1f5c3eb0e76 0x16d622885c70b6a) (w 0x8f41f5850314f6 0x178c6e885e90062 0x8f637688430656 0xeac32e83490d09)) (q (w 0x8821f5c33f1292 0x15a46cb859704c6 0x1bd6213873f07ba 0x109c52689290d09) (w 0x179c1f586f50a06 0x17a4018832b047a 0x1bb442185e31ba2 0x314c2e48b588ebb))))))) (q (q (q (q (q (q (w 0xfec29f8597051e 0x109c3f6875d143a 0xfac37a8503134e 0xcac421823d0bce) (w 0x178c6e885e90062 0x14fc537423d8dda 0xffc4cf8684851f 0xeac412898b170e)) (q (w 0x303c59f83430a06 0xc4195845b13c2 0x179c2f18dd10bd2 0x2f042a2882487d7) (w 0x2edc4f085b30a06 0xcac1f583a70b8e 0xc422d8843047a 0xfae2f18dd10bd2))) (q (q (w 0xab42658d8902f9 0xfac59f85030fda 0x37442f4803108b6 0x5f62f3832b0bc6) (w 0xfae2288be30b69 0x14fe1b783710019 0x15161d589b3091d 0x16d62478519167d)) (q (w 0x123c2da851914b5 0x1e4c64087f28b6b 0x57c03c824c8ddb 0xdec020407982c6) (w 0x208e4c5860a8ebb 0x1952485c0e91b51 0xc9c3f840018002 0x3702494c7650cab)))) (q (q (q (w 0x90c3d28315031a 0x1df403b897e9437 0x34f24bfc60b0436 0x195450fc3e71916) (w 0x323c4bf84e30976 0x10f43b28dd1086a 0x129c12187a5031a 0x19563718a1b0fee)) (q (w 0x215c226824b0711 0x1d943be871f0616 0x90c3d2818d087a 0x37743b2424b8dc6) (w 0x2252226c243087a 0x123c29487e9075a 0x26f44c58ab5159e 0x1ef43be897708ba))) (q (q (w 0x10d46478aad0d0e 0x11343fb87fd0eca 0x1f12125c6550496 0x1e94371824b1702) (w 0x24a2125c0410486 0x11366e88243087a 0x215e5908435143d 0x92c25d844d0082)) (q (w 0x10f43b28dd11baa 0x12ec42b40418486 0x92c02080430c16 0x1df45f486550ffa) (w 0x1e94371818d0eca 0x90c39240418486 0x1136185877c8497 0x10f440882430f4a))))) (q (q (q (q (w 0x90c3d286e3031a 0x10602086bf0eca 0x1afc0c4843d1b85 0x113412187a50dc6) (w 0x63612187a50dc6 0x1f4a0ccc1991b7d 0x1ffc0cc804109e6 0x1043e9801f0886)) (q (w 0x15240c682430f4a 0x90c3d2801f0eca 0x90c3d286e3089a 0x1df41418c648083) (w 0x1fa412187a50e3e 0x1d941eb86bf0b06 0x9ec38f418d8082 0x1e943a287b50fbe))) (q (q (w 0x67c35f8243087a 0x63400f804110c6 0x2dac37f41998eca 0x6643fb801f0996) (w 0x1ffc3b282430f4a 0x67c4988aae833f 0x7c21e87df0e8a 0x1fdc13e8041031a)) (q (w 0x1d9412187a50332 0x7c69a87d2831b 0x66625d8243031a 0x1ef4343810d1045) (w 0x141414184d8833f 0x6343e98791065a 0x2f72141c77d0c16 0xef42388b490606)))) (q (q (q (w 0x6643de8825077e 0x255c2098b0f0756 0x6343e982f5102a 0x90c3d2827d0082) (w 0xa0c30583e70eca 0x21c041819e8333 0x1df4141819900ee 0x17bc5994199803e)) (q (w 0x10dc1d2842f13ce 0x1bfc67b860b07ce 0x48a0ccc5850332 0x664317419f8296) (w 0x10f43b28dd10afa 0x2d140a841998486 0x35408d8299012e 0x249443641518322))) (q (q (w 0x1d942c187e901c6 0x113607c89248507 0x7c127828302c5 0x12ec50f42838eca) (w 0x90c00f843d046e 0x11343e2818d0fa6 0x360c21a8c7f0d0e 0xb94300444d8082)) (q (w 0x37342998b8b0bf2 0x160c3f4843517ae 0x32d43be45498eca 0x1f4c14185490ffa) (w 0x1fdc0c682430f4a 0x11343fb42838332 0xa0c125860b0332 0x1ef40a884a2889b)))))) (q (q (q (q (q (w 0x113428289651626 0xf9c6458687170e 0x1040c68d830436 0x1fdc141824b0c16) (w 0x6643fb84350332 0x322c3de88228083 0x182c0cc87f7086a 0x92c02087fd0086)) (q (w 0x43434340418506 0x360c10d8c8b00ee 0x182c3be801f086a 0x6643fb82830496) (w 0x49465b40418082 0xf9c216810d8b7e 0x10435f801f0eca 0x1fc42c0827a82a3))) (q (q (w 0x1d943ef87b50e8a 0x90c3d2801f087a 0x9ea0c6c0410d7e 0x1d140a887f70afa) (w 0x7c21e87df0f6a 0x10435f82430f4a 0x9ea0a8c18d0eca 0x1d943ef87b50e8a)) (q (w 0x90c3d2801f087a 0x2b5200fc0410d7e 0x21e40478009133e 0x1fa410d83e71916) (w 0x1d940a8801f0b06 0x1d7438f818d0082 0x10618e82ec803f 0xf9c1de808d082d)))) (q (q (q (w 0x6361d9852e82a3 0x6661bf843d18c1 0x1a8a121c1a109e5 0x175c3b3424b8e12) (w 0x11362ec88468507 0x1b7c2bf86070dca 0x2ee2251c6e70dba 0x2c145e38a370aaa)) (q (w 0xab44d1845b098e 0x1134302801f1006 0x128c4a986e50dce 0x160c51942ad8dba) (w 0x176431a83790d9a 0x59c25d84ee889b 0x18c41a984590c32 0x113437286350da6))) (q (q (w 0x1b7437386d10dca 0x1b12226c2ad0552 0x26d413b8563122a 0x12ec15686d10c6a) (w 0x1b9437389890862 0xd241da86ca855b 0x197415683a7076b 0x11342dd801f0862)) (q (w 0x2d02156c6e50dce 0x19744e483a7076a 0x18ea156c2ad0862 0xab615683b58862) (w 0x2e2226c57915a5 0x15f436f86dd12f6 0x1b3a251c5790af6 0x292c5f3844712b2))))) (q (q (q (q (w 0x15f425186dd0172 0xab43708dd90af6 0x1b3a297c01f087a 0x34ac00f852f0bc6) (w 0xaa4317452f8da2 0x5a40bb824a8a93 0x2f9a125c6c70da6 0x1b7c36e80b90a02)) (q (w 0x15e42bd857d0946 0xeac1ff863a8947 0x12ec0fe83eb0a72 0x92c21e868c83fb) (w 0x14e636986d106a6 0x1d2c21c82890d45 0x7f4275853907d6 0x92c36886d30dce))) (q (q (w 0x7f615686e10a5e 0xd4c369843d03c5 0x92c36886d30dce 0x340431741e383fa) (w 0x1b84251843d03fb 0x14bc15481e3055a 0x1b34447864483c7 0xab4370837b0d9e)) (q (w 0x92e2d181e30da6 0x92c40183b11345 0xfae13d8db48497 0xfaa297c57d1b69) (w 0xfae36d86d50d92 0x1c243628b6b1b69 0x1b4c21e83eb0d46 0x1b840f1852f0d8e)))) (q (q (q (w 0x13bc0b386e7055a 0x92e1bb81e38496 0xfae15c8a470dcd 0x10c367852f803e) (w 0x74c36286c7024e 0x14e612586d103c6 0x1b9c31b863b03f9 0xab437085390946)) (q (w 0x14ba0fec24b0086 0x21ec02186cf11ba 0x112c36286c7024e 0x78c15681fd0726) (w 0x21ec4b6824b0da2 0x25b443d41fd83fa 0x283c0718d908727 0x59c0cd86c50d8e))) (q (q (w 0x18940f1824b0da2 0x128c269801e8947 0x1b441c986dd0af6 0xab4370863d0496) (w 0xfaa0fec1fd0dca 0x1b1c09386cf0c1a 0x78c279819b0d8a 0xab60fe824b0da2)) (q (w 0xab400f8a7302bd 0x1b14363812702ce 0x78c0fe84f30336 0x7a0f1c24b0da2) (w 0x1b40f941fd975a 0x1b620f9c4290eb6 0x160451942ad99fe 0xddc51986d08727)))))))) (q (q (q (q (q (q (q (w 0x1b3c3738639111e 0x1b9c31c854887d7 0x34042808b3e8947 0xddc1f5845b0946) (w 0x1b7421a8d1c87d7 0xfac2be85830dc2 0xeda1f5c3790d9a 0x2f1a251c4cf099a)) (q (w 0x223c22d84a3094a 0x1b7a251cd010d9e 0x1b9c1f586390726 0xddc36883790d9a) (w 0x21d400f43eb8946 0x28c41f5818a8947 0xab436986d90d8e 0x1b6431c86e6855b))) (q (q (w 0x1b040bc87d487d7 0x3b43bd452f8e42 0x1ec3b840ed8dc2 0x341229ccb1f0d6e) (w 0x2bf40af8163024e 0x36643e7454982c6 0x34522ebc7ef171a 0x91c2eb89450c6a)) (q (w 0x1fd22ebc43d06ee 0x1e3a2ebc5d70c6e 0x17be68a863710c6 0x8243c486391a29) (w 0x8242f786258bae 0x17be21e83770bae 0x1af231ec94718a5 0x1dea322c6c30c6e)))) (q (q (q (w 0x1d3a32ac7810c6e 0x1c72343cc4d0c72 0x92a346c7230c6e 0x92e6d480eb01d2) (w 0x1b44357890b0e19 0x312431281a10346 0x175c104843d06ca 0x1fb22ebc5ef02ce)) (q (w 0x1b922f7c7cd0c72 0x684312c6e70c6a 0x1ada35fc43d0e2e 0x1f3a364c6c30c72) (w 0x18e43c046cb971a 0x84c62946cd8ee6 0x300c5cf87bb0a22 0x9c42eb824705b2))) (q (q (w 0x1b5621e829d0546 0x1b6e3c086350efd 0x20432f8da901d2 0x1afe0b38d990d7e) (w 0x188c040880f0cbd 0x321c36a85fd0bae 0x10f415182a7053a 0x203c32246d584e2)) (q (w 0xb7434682710c46 0x10f41ca83910146 0x1b542eb8633177a 0x153e2b1854e8dab) (w 0xfac366862112dd 0x1c5c15883030646 0x141a371c43d0e62 0x1bfe2888c970b52))))) (q (q (q (q (w 0xc42fe82cd0925 0x17bc49780e301ee 0xac412386e30dfe 0x1b3438b8bbd06ee) (w 0x1b8e21e82cd8e62 0x366459187430825 0x281237fc0770862 0xe6420a81f70646)) (q (w 0x19140d18433015a 0x10f4319868d00f6 0xbdc32f41f780ee 0x1bfc504808100f6) (w 0x7de21e81f70862 0x28da17bcbdb1391 0xe9c16482c7019a 0x13ac4ff89a3038e))) (q (q (w 0xddc2cb82f70a06 0x112c21e42f7887a 0x366421882f68dff 0x3a40f180ea85ef) (w 0x59c0d081630e3f 0x1c963468655087a 0x3342498a810061 0xe6418188591782)) (q (w 0xbdc32a868d0e4a 0x1b541bb86e303ee 0xeaa17bc2b1087a 0x13cc493827704b2) (w 0x19140b5816284b3 0x26c416e864500f6 0x124c01880f704b2 0x18cc32a868d0146)))) (q (q (q (w 0x2fc21e838b071e 0x2aec06280c9019a 0x96617b843d06ee 0xcdc339438f9b32) (w 0x10f430f87bb06ce 0xb6c1a682b10bae 0x296236ac38f05ee 0x28dc4f183a909ea)) (q (w 0x32406680bf0336 0xb6c55d83750012 0x10f468d85030386 0x10f436a82f706ee) (w 0xb2212cc38f04b2 0xbdc16d825906ca 0x1e2431c879484b3 0x10f412c82cc85ef))) (q (q (w 0x1444124850684b3 0x56c19e42cd8a66 0xae431186210c3e 0x10f400f837705ee) (w 0x1b340e887310bae 0x1a1c4a4823482b7 0x16c4555850d0b92 0x140c38b8259087a)) (q (w 0x1bda0adc15b0a1e 0x84a12cc7030c72 0x1b342eb815b04e2 0x2d542a7859482b7) (w 0x187c2998511059a 0x17ba109c43d0c46 0x1b2c38b821302b6 0x2020adc5d7048e)))))) (q (q (q (q (q (w 0x188c36d865f11f2 0x188c4a742138bae 0x56c6cc8212867b 0x1fb431a87ea8427) (w 0x153e6cc815a871f 0x202311c86302b5 0x188c0cd870116c2 0x175c21e861f0c6a)) (q (w 0xd942a78673069a 0x1ec6ca461f82b6 0x188e33987030102 0x188c1b783710f75) (w 0x197c1c78d1b0c3e 0x10f410983650a9e 0x13c420e8ca08427 0x84c221843d0346))) (q (q (w 0x68c35f421382b6 0x1c0a20ec43d02b6 0x7dc23b86351b2a 0xddc339821302b6) (w 0x11de32f843d0102 0x2f6c23b82770dfd 0x13cc221815b071e 0x1b6c19e815b083a)) (q (w 0x84c0ad81f70bae 0x104a0fbc15b1b32 0x16dc00f42138862 0xa9c35f8862867b) (w 0x56e21e815b03ee 0x1aa46c986370f1d 0x59c0cd868d1362 0x1fba0fbcbbd087a)))) (q (q (q (w 0x1a321c7c7f50c6e 0x7dc20ec64500f6 0x10f40ad8bbd0346 0x68c322868d0496) (w 0x195421e81670342 0x1e3a0fbc15b177a 0x92e3fd8b7911ea 0x18dc3738a6d0f29)) (q (w 0x5c4485424b8496 0xe3c12586548887 0x26c421e868d06ee 0x56c5de81f709a2) (w 0xc8c05182dc8497 0x2ef4319843d0496 0x2742125c1f702b6 0x2d9c4e984f30146))) (q (q (w 0x22d2051c43d0646 0x92c32280a30886 0x19545de81f70d1a 0x58a0adc15b0c66) (w 0x19140b880e9083a 0x1e520fbc6550d1a 0x26c2125c78f0c6e 0x92c0fb84d114da)) (q (w 0x195421e868d06ee 0x27620fbc863116a 0x3ac6d4424b8c42 0x59c0f186a30d8e) (w 0xb760fb843d0346 0x59c20e88550d19 0x7dc6cc843d0346 0x364c3b542dd85ba))))) (q (q (q (q (w 0x1bbc38589f106ca 0x68c0b3824705ba 0xb760fb843d0336 0x68c32f890b0101) (w 0x1b6c31281f702ce 0x2a6a040c2dd087a 0x89c04041f786ee 0x6840518633087a)) (q (w 0x7da040c43d0102 0x28e0e389550a0a 0x2dec1fb8a010a09 0x165c1cc823311d6) (w 0x2040518687053a 0x1244123815b0bfa 0xeaa0fbcc67087a 0x15ac2b48687173a))) (q (q (w 0x204248853d03ee 0x2d9c5de815b087a 0x7de21e83230102 0xbdc3648b3b04b1) (w 0x59c0ce81930e62 0x10f41bb808103ee 0x2e745a083aa833b 0x10d436441f792aa)) (q (w 0x16ca12cc08100f6 0xae400f85c708aa 0xeac2f7824b0562 0xa742b58b0717c2) (w 0x12440ad81f70d0e 0x1cc4074837705ee 0x6741f5843d0d9a 0x310c0b141f78102)))) (q (q (q (w 0x1a1c11a829f04b2 0x1244123850f0146 0x10f4366873101d2 0xea4040819d07d6) (w 0x28e0ad81f70ad2 0x28c2f78b7d16e5 0x56c12381f70752 0x1c5c0408bbd0102)) (q (w 0x20621e8da70102 0x20431740a39bc6 0x83c424860a82b7 0x7a0cec009000a) (w 0x20451941f7952a 0x373447b859e846b 0x1c8c410871c8497 0x21a44d1893084b3))) (q (q (w 0x1b7c30386e685bb 0xd9630387e485ef 0xe3e35c81770f3d 0x36c1e98a0b0239) (w 0x1a8a1f5c1c51512 0x1b1a1fbc6a702e6 0x6261fb818902ee 0x27ea1fbc3531879)) (q (w 0x12220ecb0b0b96 0x1260f282b9060a 0x108221ec16f1189 0x1d9c36144218102) (w 0x11de453801e8887 0x101a2a7c0811bb1 0x20452244078102 0x116e22d801e8b6f))))))) (q (q (q (q (q (q (w 0x7a161c2c3003d 0x16c400f45c98b92 0x16be2d7801e8b63 0x7a2d9c5b3003d) (w 0x166c2e745018a02 0x173e2cd85d28b97 0x141a2e9c849003d 0x16a400f45078b36)) (q (w 0x16b62d6801e8b53 0xe222d3c5a7003d 0x166c16543898102 0x139e04084e68597) (w 0x17ca271c08109c5 0x2042f845d78102 0x1146228801e8bdf 0x118a22ac455003d))) (q (q (w 0x118400f44638b36 0x117e22f801e88c3 0x186a2d5c5ab003d 0x20430b45f18102) (w 0x139604084e48be7 0x1862270c08109c1 0x166c16746178102 0x17462cd85d0859f)) (q (w 0x7a164c59b0591 0xb1400f45c78b8e 0xe160408384858b 0x7a30cc59b113d) (w 0x166c4be461b9336 0x14162cd85048c3f 0x2a9a310c9e5003d 0x27cc00f46238102)))) (q (q (q (w 0x18be585801e8c4b 0x7a319cabd003d 0x278c00f4635903a 0x18e6555801e8c6f) (w 0x2d7a322cbb7003d 0x2c0400f46558b36 0x19ce5be801e8cbf 0x7a343cb0d003d)) (q (w 0x220400f468d9006 0x1aa62cd8b2e8d47 0x134a35fcbb9003d 0xd2400f44d38102) (w 0xd0e1a1801e8693 0x7a252c4a5003d 0x227400f46c9919a 0x1b365c2801e8d97))) (q (q (w 0x7a36aca3f003d 0x166c5ba46db9492 0xd4604083508dc7 0x298237fca41003d) (w 0x20446947178b36 0x1cc62cd8bc28e4b 0x27723a2ca19003d 0x204569474b8102)) (q (w 0x1d96607801e8ebb 0x2e4a3b8cc0d003d 0x1cdc00f477d8b36 0x1e4662b801e8e6f) (w 0x7a3d2c9e1003d 0x31f400f47b59016 0x1ef604089ce8f77 0x130a108c211003d))))) (q (q (q (q (w 0x32a400f44c38102 0x135e04084d68f8b 0x177a32dc59b0cb5 0x20432345df8b36) (w 0x1f4e2cd8cf68c8f 0x7a3efc59b182d 0x20403847e991ba 0x1fc62cd889680e3)) (q (w 0x338a3fbcd71003d 0x166c6c647fd8b36 0x200e2cd8cca8fff 0x7a23fc08108fd) (w 0xedc00f480b972e 0x203e2cd8b50876f 0x2a72116c0810459 0x255400f48118102))) (q (q (w 0x20862cd8c00903b 0x20da423cbb3003d 0x92400f48378102 0x2d605a801e8493) (w 0x237a345c68b003d 0x20411b48498102 0x15660408558846f 0x7a399c733003d)) (q (w 0x166c30542b7856e 0x168e2cd85a28c17 0x7a419c0811065 0x2ed400f48579366) (w 0x21b62cd8ad490d3 0x7a130c261003d 0x204435487591e6 0x21e6040891c90d7)))) (q (q (q (w 0x21f2193c081064d 0x20425f487d8102 0x2206598801e897f 0x9ea447ca5b003d) (w 0x2d0c00f427b8102 0xa6014801e912b 0x145244bc0811ba5 0x151400f45158102)) (q (w 0xcfe19f801e8a8b 0x7a44ecb53003d 0x166c411489f9612 0x208e513801e8b37) (w 0x7a2dac5b5003d 0x20422648319062 0x2060408392889b 0x7a125c24b003d))) (q (q (w 0x107400f439397f6 0x1076305815a803f 0x1392453c5e702b5 0x23041c248b58832) (w 0x234e2c080b8919b 0x23763bc85790ef5 0x244246fc1a10e3d 0x20ec0ad48eb80ee)) (q (w 0x1e844e0876c91e7 0x5bc38d48f78f3e 0x23840ad48f98df6 0x24462b185f29217) (w 0x1c2a48accd502b5 0x684075491d82de 0x101e2038780924f 0x225a030c0610731)))))) (q (q (q (q (q (w 0xc8c03049298bc2 0x5d40bd86cf0eda 0x374415847c9263 0x281c01d81230292) (w 0xe64385816f0dde 0x1bba23ec1670646 0x5d4385494596d6 0x1bbc48e8772928f)) (q (w 0x5ac21986ac923b 0x1bbc0b3891d09e6 0x11d408e491d8e16 0x67e0cf84ec929f) (w 0x1db2459c8b30ed5 0x5241cc895399d6 0x48a4aac91d02ce 0x374415495982ce))) (q (q (w 0x1caa4b7c91d12db 0x25de02980c3004a 0x25be0b3896f0245 0x25ee3b68d1f19d5) (w 0x25524bec91d07ea 0x24740b380af033e 0x25f20cfc95912de 0x25640cf891d01b6)) (q (w 0x255606485b2833f 0x25ea4acc8b702b5 0x67c48e806b14ba 0x24740b384d092df) (w 0x8e611c837292f7 0x53a1b9c97b19d5 0xfd450380a512ee 0x24740b38319063e)))) (q (q (q (w 0xdcc3b64977821e 0x25de4b7819f12ee 0x21041bb88b30f01 0x2143c387510062) (w 0x2940cf8a5d0646 0xe5c3bd84390ee6 0xdcc3b683f5015e 0x46c06e896f05c6)) (q (w 0x21648e816712ee 0x12ec4278ddb0061 0x14c03781550756 0x1dcc042872b00aa) (w 0x2bc05284190872 0x29741fa877f140e 0xdcc3b68323063e 0x46c17180dd01aa))) (q (q (w 0x59c0cf896f12ee 0x1540374085923a 0x37406a83ab0e56 0x1be48e8167029e) (w 0x1bc0cfca0712a5 0xdbc4a9406f923a 0x1bc4c780db1ace 0x21042eb406f923a)) (q (w 0xc0c2498763111a 0x32c0648a070732 0x33ac395876d0186 0x59c3bf806f00a6) (w 0xd401e891d0f02 0x21404b809b0076 0x1bc23e895280df 0x347c042809b0ee6))))) (q (q (q (q (w 0x347c48e406f923a 0xec0cf891c8137 0x182064c09b010a 0x26c675876d0226) (w 0x32e04280c902ce 0x124c20c888d09c1 0x47452e829b0156 0x33ac3b6806f0956)) (q (w 0x26c3b9870b1262 0x24740a780cb0976 0x472037c1670192 0x59c037806b14ba) (w 0x26c675876d123a 0xfd41cc406f8196 0x24740b380db022a 0x27c52e83988197))) (q (q (w 0x32c037815700d6 0x26c0648ceb0eda 0x1be48e8167010a 0x1bc356816701bd) (w 0x26e03783d4810b 0x3263b981790e15 0x1bc48e8b2d0d5a 0x90c0644085810a)) (q (w 0x1bc356809b010a 0x1ab40b8870a80df 0x13bc2798277087e 0x1bc367891d02ce) (w 0x2144a38772810b 0x56a037c06f0d9e 0x2cc3b6408597a2 0x1bac385409b80de)))) (q (q (q (w 0x132c4ac8beb088e 0x2ce367877f0062 0x132c5f5844f0d55 0x32e22c87808193) (w 0x1db4318876b00de 0x2cc26580c90896 0xdec2c187508167 0x36d2064c63b0eee)) (q (w 0x1c2c06480eb18ca 0x32404d876a8193 0x1ab413b87810856 0x3aa04dc76d0e12) (w 0x11fa064c0e3124a 0x26243b6877b0512 0x1c24356806f0896 0x26c21581d281bf))) (q (q (w 0x21ea04dc0df04ee 0x1d7c2478b2708a2 0x2cc42088431006 0x3354203409b8136) (w 0x2ce3bb877b0af6 0x1daa06fc6050f01 0x26c1bd866d1926 0x9dc48a85830ea2)) (q (w 0x6543b687811312 0x37c3bb806f0336 0x2ce0598ded0166 0xd740ca81170135) (w 0x16f2089c0b309e6 0x11bc3bd85fd0512 0x1bc54b83b50d56 0x132c356844b0eda))))))))) (q (q (q (q (q (q (q (q (w 0x200c2f080310e12 0x32a0cfc0b3080e 0x44a065cc670606 0x1dc14341138862) (w 0xa260b1815f050f 0x1bc59a81950192 0x44c46e80b30e16 0x9dc35540b3833e)) (q (w 0x140436686630b8e 0x2cc2bd88dd0eee 0x240438540b38ef6 0x1e043bd87090d5a) (w 0x44e3b584650eda 0xd74147853d05c1 0x11940cfc4310cca 0x65459a41138226))) (q (q (w 0x1ab204dc09b032b 0x44c04d42e19202 0x66c0cf809a8227 0x1dd413d419f966a) (w 0x1c2c037876f0e52 0x66c3b687090d5a 0x1d440cf80b3166a 0x2ce089809b06f6)) (q (w 0x1f22089c23d19f1 0x66e3c98789057a 0x30f20cfc04302b5 0x16e42f7435d824a) (w 0xed661a815a86e7 0xe121eac8d302b5 0x285c65f42bd857a 0x17c21fac475023a)))) (q (q (q (w 0x106441b44078ace 0x256c01a81228857 0xc6418f800a8873 0x21cc0bc800e887f) (w 0x11f644b871c88eb 0x2e423fc57d0841 0x16f644b86e08acf 0x1c5231dc57d10c9)) (q (w 0x182c210466d8302 0x1bae306847e8d57 0x105a3a8c7fd08f9 0x146e046826f0a36) (w 0x1d8e25180c50f49 0xd0c1d546c98d92 0x140c22d8621137a 0x128c34587708f93))) (q (q (w 0x30543e4468b8d92 0x26f43b283b70e56 0x1b2425182c508b6 0x4e43b286fe8f93) (w 0x18dc3e448378d92 0x1e92345c68b106e 0x1d9439587c98186 0x116c40584b500b6)) (q (w 0x494551870a80b7 0x268c28187731316 0x116c0378343152e 0x1e94071805b0d16) (w 0x1a2e50786ee80b7 0x56a41bc3af19a9 0x26943d448b38af2 0x1ef405c491d9182))))) (q (q (q (q (w 0x251e2bd815a9263 0x2da24a9c57f02b5 0x26603b80e30132 0x256635282431425) (w 0x20c4b7cd6b10e5 0x160c0ad4977831e 0x20c415841092f7 0x25fe6aa87cc92fb)) (q (w 0x141c4fc84550755 0x149c4ab892b0eb6 0x234c6a1498f804a 0x6446d9499b8172) (w 0x26c656c8162934b 0x255c41d84311255 0x11524d9c025005a 0x24ac43d89b5883a))) (q (q (w 0x2104012802d12ae 0x26ce06381031366 0x104620884a909d5 0xb4015898f1365) (w 0x17f24d9c0c70206 0x21ec277846f0222 0x3fc4d9841110ee 0x31c0818025005a)) (q (w 0x1ae44e086ba8823 0x270438c446f8d5a 0x11bc632870b0e36 0x576071815d11ee) (w 0x258427288cd1af1 0x1041818111047e 0xdec40d85fd10b2 0x2e42fc859104de)))) (q (q (q (w 0xac07f818f02ba 0x10620c8103004a 0x12bc02083231051 0x187c07f84170952) (w 0xe9c222847112ae 0x1d6c208892b08c6 0x31c081802d004a 0x10421a88f28083)) (q (w 0x2f4449589570c16 0x31c081802d004a 0x1ec2218ad88083 0x33c40ad411182c6) (w 0x1f9403a87ee82bb 0x57408887790d76 0x4460c7883b0172 0x4440ad837b14e9))) (q (q (w 0x25241e8883b16ce 0x10422a83ab1056 0x10444ab80ff01c6 0x94016892b0eb6) (w 0x1065e880c70206 0x56a221cd3f1001 0x20ec5e8844594ea 0x2f44071811106f6)) (q (w 0x119e233879a8223 0x24ac22a89490221 0x40c012802d12ae 0x3502088c411018e) (w 0x56c69d8d6f03c2 0x2aa4111826f04e2 0x39e073851a8447 0x11be48e88c10f05)))))) (q (q (q (q (q (w 0xac1bd80e70445 0x24c44958025005a 0x444231860b11de 0xb449589570062) (w 0x2f440638103004a 0x39e208818f0082 0x39c3f98b6f0f9d 0x255c018844701c6)) (q (w 0x40c2088025005a 0x39e0208bd1018e 0x4463908b190d81 0x1c5435b80e31631) (w 0x38c0888487093e 0x2f442088031088e 0x110a073c0e70082 0xc42438d4d0ece))) (q (q (w 0x1aec0bc87ce8223 0x3744a481110e36 0x39c0b38cfb14b2 0xc07f844701c6) (w 0x12bc495875b0822 0xb44ab84170952 0x2f440638103004a 0x20ec4da40418082)) (q (w 0x2f4402084351056 0x94016892b12ae 0xac4c780c70206 0x1060638103005a) (w 0x1b42073c4750d01 0x23b207fc70d02ea 0x157c4fc81db0386 0x1e6402a8a2d0a0a)))) (q (q (q (w 0x279c4ab83e70216 0x6cc0db85608223 0xf9c0128d770222 0x31c22d844f12ae) (w 0x25ca088c041091a 0x13e46b585a506ee 0x1cac439868502c6 0x1dc012869d0d02)) (q (w 0x182c063844701c6 0x25d420b822399aa 0x44422d85070ea6 0x56a208c041091a) (w 0x10444cc88e1106e 0x182c227848d1aee 0x444020845b0a0e 0x141c4ba88f28823))) (q (q (w 0x1d4c4ba8cd50c16 0x444283841107d2 0x36f228dc04108b6 0x2524495841508ea) (w 0x123406380e30a36 0x10420883e9089e 0x20ac11184148a37 0x25d4227848d0a36)) (q (w 0x141c20883e90ea6 0x88e020845b0222 0x26042a689c50e45 0x1a0438c8025119e) (w 0x25d4111871b1afa 0xf6c1f483ab0ea6 0x182c283841107b2 0x104063845b089e))))) (q (q (q (q (w 0x229c38c41118222 0x2e460c895c8447 0x104603b808b0066 0xeaa28dc3270d75) (w 0x25f41ef80511ada 0x2b02028c82b0106 0x252449543df82fa 0x1cbc23286928a9b)) (q (w 0x3c0b1817702d6 0x1dc0128089159a 0x187e08880c701c6 0x187c349cda50829) (w 0x187e0888041091a 0x9407e83d7011d 0x1234063861f0d26 0x206207ec1110082))) (q (q (w 0x44407e848d1b4a 0x22c349461f8082 0x123408880fd0c3e 0xda45e840418082) (w 0x446261870e81fb 0xda61f481330971 0xda230fc041091d 0x33a40aa43698082)) (q (w 0xf7c0ad406980d2 0x1d4e3e9815a8d27 0x40c4ba895d18a5 0x1c5fe8b9f00f6) (w 0x300c5fa80b918a2 0x9c414b82a7053a 0x40c4ba863c8eb7 0x337452e8bfd173e)))) (q (q (q (w 0xc6418180e3000e 0x1e6607d81be8c7b 0x1cdc2e884cd08f1 0x206e6ce88da8ba3) (w 0x17bc3bf852f12e1 0x16cc0a985b9024a 0x14a44ab8507099a 0x218c2e8881b0a4a)) (q (w 0x153432788410062 0x40c015802d004a 0xdc41bb8bc10f32 0x1d6c1bc80b90c7a) (w 0x43c19183190082 0x149618183690326 0x15bc46d85690a8d 0xb0453a454791b6))) (q (q (w 0x15be45987d08583 0x160c64e45d18f9e 0x18a31ec0b911a6 0x18e0498161027a) (w 0x6c05880010025 0x58c0b080950352 0x9fc4ef8b1b04ba 0x234c105825a8003)) (q (w 0x18a00dc27f048e 0x139408480130cae 0x80c04a816313be 0x41d0825d15ea) (w 0x6c13f824711a6 0x3dc514400180ee 0x10449240138f56 0x181c3dc401b952e))))))) (q (q (q (q (q (q (w 0x17a400d87aa80c7 0x25600d80128127 0x2c65a2812f02a5 0x252084c3790f2d) (w 0x18344b5413d8126 0x2362101c39d073e 0x1ed429b88470812 0x28e44c882eb11fa)) (q (w 0x15ac2b485010e8a 0x4f609e87108417 0xf9c412873b1689 0x18243dc427f88b6) (w 0x5dc22c87b8873b 0x1e5c388802f0d66 0xe861bd878506f2 0x4ea327cb890925))) (q (q (w 0x9fc4c5899f135a 0x80c3c2465788b6 0xdce29483728407 0xe843adc5170ead) (w 0x1ebc2f3839f0736 0xe6c28b43a1827a 0x1ebc2f38517873e 0x1d5a414c13d1037)) (q (w 0x1d5a414c82906f6 0x309c2e348379026 0x14f41d585fd0b72 0x1ebc2f3839f0c02) (w 0x1e141d08303027a 0x42229ec7b91052 0xe8429e87b7061a 0x15a41ee82ae8213)))) (q (q (q (w 0xe6c3ad8109084e 0x4f43d785e7073e 0x254c1bd85748213 0x1ec409e87af0bce) (w 0x1ec42bf88370212 0x4f43d785e70212 0x1eda084c39f0736 0x18c0ad413d947a)) (q (w 0x18e08487b30afa 0x5ec35984d10f59 0x1e5c3888b9502ee 0x6c3d742af82ce) (w 0xe862f487ab0bce 0x2543d7406380c6 0x1d5c38885e30a2e 0x145e28b87ae812b))) (q (q (w 0xd1c19e84af0f69 0xd1e5878501068a 0x107c47e83bb0f55 0xabc1a3807715de) (w 0x18c3d885010e22 0x1d5c28b80950eae 0x225c3ab42af8c4e 0x7f21a3c1090f66)) (q (w 0x6cc61283c103ae 0xeac5ad821f0432 0x1b6c32f8645111e 0x17742f487b70f56) (w 0x206c3d88501068e 0x1d5c0318095055e 0x1404196406386ee 0x18c04983de812b))))) (q (q (q (q (w 0x24c46887b88127 0x4243d987570afa 0x4f2031c0630f0a 0x4c38840938086) (w 0x1ecc4a387ae8027 0xe7c1cd80930212 0x20a408487b30f5e 0xdec1ce87848127)) (q (w 0x22cc3d8413d80c6 0x80e414820283af 0xdec28086c90025 0x75c03180930406) (w 0xe8408487b3027a 0x18e1d98d868027 0x1dba049c43113ce 0x7145a740138026))) (q (q (w 0x166a084c2c70a02 0x4f63058d8b091a 0x141409e83a515ad 0x21c209ec01b0c16) (w 0x4f4249845d0eaa 0x18ac645413d8c0a 0x21c40ebcad707ce 0x1f4c305813d026e)) (q (w 0x4f6302801b0a0a 0x182c016802512ad 0x12542278d76805b 0x182c01683bd07ce) (w 0xb609e860510e2 0x1f4c09b845d0b35 0xfb468b402d805a 0x14143e9860b005a)))) (q (q (q (w 0x2cd43eb402d8036 0x12dc4e1813a827b 0x8661bb87a28407 0x35a157c3e70c35) (w 0x10d455640d788a6 0x2a3c0228a5e868f 0x4c34f841f0602 0x1ac40b8870e8737)) (q (w 0xc20b8c1890da6 0xe761d683bb0d42 0x59c39181750279 0x19cc3f6413d9a5e) (w 0x91c46985830fea 0x211c1b985b0873f 0xac40e5820f0a02 0xdce2ee82fd05fe))) (q (q (w 0x2422f889d0c5d 0x2ec08443a18a02 0x71467240bb858e 0x2d6c10e80bb0e8a) (w 0x1cdc2288969074a 0x2cac1d084250a02 0x42644f89688177 0x10941fd8d170175)) (q (w 0xe8408485010ad2 0x6cc02e86871656 0x4245ad8b2b0742 0x21d4130405d8a02) (w 0x174280810907ca 0x76c0e1899080bb 0xcf442382c304d6 0x6cc22f888f0b6a)))))) (q (q (q (q (q (w 0x4245ad8b2b00ba 0x91c28a405d8a02 0x42612783888177 0x70e07180f70509) (w 0x7d408481630ef6 0x87605d837f1542 0x98637081730e39 0x144a135c5bb0be5)) (q (w 0x198403842858bca 0xcf21d0c7d108f6 0x1742808635091a 0xf964158bb0877b) (w 0x2cac01583c103f9 0xfee20c84e08783 0x1f0a228c4691075 0x17dc2b044538d3e))) (q (q (w 0x352c092883b07ce 0x1dec09b878f0572 0x4dc6a584210a0a 0x1f24229447b8ef6) (w 0x11ec3bd871d024a 0x1f441eb86bc88f7 0x1c74698816f02d6 0x4bc23d84958dfa)) (q (w 0x3dc15d87c288f7 0x125438e812502be 0xaee23d877b025e 0x1dec2f480f10f85) (w 0x132c3e8447b9406 0x12be38e849502ea 0x16cc23983490755 0x12d44de87a5018a)))) (q (q (q (w 0x1562270c4610576 0xaec23d80ed1a4a 0xa42076c4e10f86 0x3312148c01300f2) (w 0x36409181f10476 0x64401e80ad014e 0x2d1406a82910d7a 0x106424d807716f2)) (q (w 0x1394271816302be 0x1e3c25d87dd0e82 0x3b438e80f70e3a 0x118415d84b50fa2) (w 0x3663bd84e10f86 0x132c37e8c990e39 0x118415d84b501b2 0x1dec27087c30f1e))) (q (q (w 0x1e8c01e889081b3 0x3540bc817b0d7a 0x2d1426586e10fa2 0x59c38e8495095e) (w 0x118415d84b501b2 0x31442685b281b3 0x3540cb82990246 0x12bc2ac40ed807a)) (q (w 0x135a0c8c71d01ee 0x1b8407686bd02f2 0x11ec2668b450322 0x118415d84b50976) (w 0x35343e887c30e3a 0x125450740ed89c2 0x1e3c07681978dfa 0x13843e1871d01ee))))) (q (q (q (q (w 0x1bf424a8c9881db 0x8ee38e878f0996 0x5ec46583530ff5 0x8ec3e880ed0f46) (w 0x118415d84b50e3a 0x1fe427087c30f1e 0x8ee11b87f881db 0x3663bd80d901d9)) (q (w 0x3b615d84611315 0x2e44d8898502c5 0x3dc38e850306f6 0x11cc3bd80f10f86) (w 0x3b428184b50b66 0x3642e98461067a 0x1c7415d80050012 0xdec3e2855281e3))) (q (q (w 0xa4627b834b03fe 0x2d92257c17b0e39 0x3c414889c7022e 0x11cc1d583770f46) (w 0x1fbc0ce85030b66 0x3642e9833d01da 0x26f425c84b507b2 0x118415d8009000a)) (q (w 0x11ec228815a81b3 0x352c00280090a5a 0x33415d898b01b2 0x352c23d815a81db) (w 0x3344c5883b01b2 0x64c08e40f18576 0x1f446a681910dc2 0x1f0c5a284cb0cc6)))) (q (q (q (w 0x65e0cb871c8323 0x1f443d1817b0475 0x2d1426581910cc6 0x12d425d878f032e) (w 0x1f0c3bd871d01ee 0x11ec07882c905b2 0x14004852d017e 0x33415d898b0a0e)) (q (w 0x2e205fc0ed01b2 0x5ec10c40ed9092 0x1f4420f80f18e3a 0x103c534887b00ee) (w 0x115c24583ad0e3a 0x11ec15d84b9088e 0x10520c8c71d01ee 0xdec076419795e6))) (q (q (w 0x11ec1f387ef0ff6 0x3b63bd87c30322 0x11ec0048add1a19 0x64622380d91a96) (w 0x166c10cc47b1215 0x86211dc98b01b2 0x262a10cc0d91a96 0xae415d82190322)) (q (w 0x103a0c8c0d90f1e 0xc0c6b9811f07a6 0x1af40bc8a810742 0x132c53487d10112) (w 0x47e38e84a9168a 0x1f4210cc5230fcd 0x107c0fd817905f6 0x1af438e845d0f86)))))))) (q (q (q (q (q (q (w 0xa446dc86e08523 0x1f0c38e80f70d7a 0x10ec41d429188ba 0x107a164c089161e) (w 0x304148811f092a 0x31c38e845d0f86 0x31e15d84570592 0x260a08fc4a914d1)) (q (w 0xecc20a830107a2 0x47c25b83db0756 0x1dc58785071076 0x115c06c847b018e) (w 0x1f0c15d871d01ee 0xf4410c40c788ba 0xc0420a84f90396 0x3dc24583ad0b4a))) (q (q (w 0x11743e1844708f6 0x33410787ef0e3a 0x36415d8b0f0a0e 0x115c1ed83ab0ef6) (w 0x86639287e6819b 0xa4615c837b0f1d 0x36403b80cd0ef6 0xaec03b811f096e)) (q (w 0x47c06684b68593 0xa4406c40cd8576 0x56a066c77b019a 0x1e3c6a582b9018e) (w 0x31e3bd80d908f6 0x31c20f837703f5 0xb2406680890ef6 0x31e22e87c30e3a)))) (q (q (q (w 0x2c3c470837715fd 0x1438e808f15b2 0x31c05c82bb0012 0x47e5798b0e819b) (w 0x3dc0b188350915 0x347c3e84291888e 0xa44078849504c2 0x20ac1bb87a30e3a)) (q (w 0x11743e1845708f6 0x1dea066c0cd0ef6 0x31e06680c70322 0x1f42066c2bb0476) (w 0x3c60fd817b0e12 0x934180801702c6 0x1d0418483050c9a 0x1e3c3d1871d0fba))) (q (q (w 0x81415c8c470026 0xcdc3c7898b0fde 0x166c23d80e30672 0x1e8c1a980d90572) (w 0x1e3c15d80c70ff6 0x6461858daa802f 0x5c06780d50dc2 0x1c743c780d90f46)) (q (w 0xde415d80c7017e 0x6c2294017819a 0x2de44c5859b11e6 0x11ec38e8017092a) (w 0x1dec06c82bb018e 0x2fe07c8492802f 0x5a066c37b002d 0x29e410c401781da))))) (q (q (q (q (w 0x3642838005019a 0x31c15d898b0fde 0x111c56e4017802e 0x33607c81f6818f) (w 0x33e3c783530331 0x4c05c880d04f5 0x13cc2e3887a81b3 0x2b22076c1a105f2)) (q (w 0x4c328420588be 0x8ee00983a28433 0x238a130c01309d1 0x4c62d42918026) (w 0xb2600984bc8577 0x3ba0dcc0130371 0x4c48c40ef8026 0x936009824c85f3))) (q (q (w 0x8b219bc0130ced 0x4c023422d8026 0xe8600984be808f 0x9e213dc01304f5) (w 0x4c03c42798026 0x1e625787a28027 0x22c34843a38fa2 0xbe1bd802e87a3)) (q (w 0x3ca228ca310cd9 0x17a418040f38bd2 0x11ee5aa850288a7 0x2062257c5e3064d) (w 0x1d1c35244bd8766 0x6c02744bf831e 0x13862ef815a89af 0x84c227864f12fd)))) (q (q (q (w 0x56c6098d7d1292 0x3354282810b187e 0x2e541bd81250826 0xfa44ce805906f2) (w 0x9ba274c1330116 0x71c0ee85770b1e 0x157c41882c7038a 0x268c1ff850309aa)) (q (w 0x4cc274880b0d92 0x2024004800300b2 0xfa44ce837b0826 0x22c1f48a690116) (w 0x56c34f88dc83bb 0x11542f082f30bc2 0x268c43d8a750962 0xc420988090426))) (q (q (w 0x4941f4808b03ba 0x4cc1bc8b950272 0x26ac47d88dc86f7 0x11bc021812502b6) (w 0x215a274c1390266 0x178427444f988aa 0xbca274c03109f2 0xfbc3b642f3910e)) (q (w 0xbcc34f83ef8ef6 0x104c4cc84e91056 0x22c0ee864b0062 0x2e5409283e90006) (w 0xde409c81330086 0x195440784b085e7 0xbcc4a484f909d3 0x77432584131332)))))) (q (q (q (q (q (w 0xbce1f480030116 0x1ba448f8d7b0e29 0x47227cc70f0e46 0x32242388d9b142e) (w 0x11c60d3845509f2 0xfd407589510911 0x25240d38471117a 0x26641d68809191e)) (q (w 0x4941f4808b0826 0x2e5400180090206 0xc4179883f06f6 0x4cc2378a7503ba) (w 0x1a3a0d3c3790272 0x57c38d43f5953e 0xfd46a6844307e2 0x1e021fac031107e))) (q (q (w 0x321407b877907e2 0xfd601883f50222 0x1bbc3c0843d0ee5 0x111c088883f013a) (w 0x69c1fa84bb0962 0xeb41bd82f308de 0x22c20984191332 0x4940ee803107d2)) (q (w 0x4cc1bc8b950272 0x163c1978576813b 0x1ed428e840104de 0x266404e810b0abe) (w 0xfa4045864b0826 0x2760ee800300b2 0x2372088c0f7122d 0x1bea0d3c8bf01ee)))) (q (q (q (w 0x27453441dd8af2 0x1ab2045c3e90116 0x1db4394877501b2 0x1dcc11886ac813b) (w 0x14e438a40d98ef6 0x1d43e6426f8172 0x12143e886b70e2a 0x1d629785e90172)) (q (w 0x10fc03a829d0b31 0x25dc0c581210646 0xc403781670116 0x102c5a383ad0206) (w 0xf0c0048447079e 0x1d632180830006 0xbce0b380e11425 0xbcc18780750971))) (q (q (w 0x102c1e183a7079e 0x40c0b3808307d2 0x1d632180030012 0x250c2b681791395) (w 0x17a41bb851505e7 0xc4bb806f0062 0x33ec6578d770012 0x190c02580830316)) (q (w 0x22c03a83e902ce 0x1d61e988188097 0x12c187c1671669 0xdee43b8242865f) (w 0xfd650982fb85f6 0x20c025832f0d4a 0x21dc25e404b8c86 0x12dc197c08b1346))))) (q (q (q (q (w 0x2e9c4fc443d87d2 0x103c03a8121063e 0x62c67d8adf0766 0x40c025843d12ee) (w 0x22c1f480090006 0x12e0b386430106 0x6c282832d0769 0xc4bb83770fa6)) (q (w 0x190c04580b90012 0xfa4025861b0bc6 0x21dc4ac407580de 0x3694278443d8996) (w 0x12c03a843d0966 0x190c04183e902ce 0x249c07b809c8097 0x1c6203ac03102c6))) (q (q (w 0x21fc03a870b0822 0x1dc04583e90012 0x199c197804b0106 0x3064562409d8c86) (w 0x13cc04180750e16 0x190c03b804b065e 0x199c43b808b0172 0xd2c0a68d7280eb)) (q (w 0xe540d2837d120e 0x9d40858d970b5a 0x2741e68075156a 0x22c1f4846309e6) (w 0x268c26580550106 0x199c26484c710ee 0x190c00180090206 0x21dc4d483e90972)))) (q (q (q (w 0x1d61f486671346 0x42c04ecc350839 0x335404580b90a0a 0x53600d83e90c36) (w 0x1de4000c4230001 0x1a9a197c6ad0ef6 0xcba118c71d0462 0x2234271432f95e6)) (q (w 0x252434d8a7b083e 0x190c0418077065e 0x53401880750096 0x12e425b846d0976) (w 0x2f2404580b907d2 0x1d4025864300ee 0x1dea197c14d0062 0x21243af8a990002))) (q (q (w 0x1dcc3568779080a 0xecc20f83ab0f02 0x2e419780b50816 0x190c04180770116) (w 0x21b401880750096 0x12dc236814d0012 0x1c6a000c3e90972 0x1c8c44380b59092)) (w 0x53404580b90002 0x7445158d768003 0x1c5431e87190462 0x118c0b90e16))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704735883),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,117570212826463366564462609),(10,309517350985362219609727647761),(11,16107331696),(13,1892567),(14,515043509127709532471063355532),(15,9150643533480057020530),(20,1058451475145834560),(22,14429413491),(23,16174669969),(24,1753174),(25,80274080784414),(27,128657222721642),(28,7416311777694326096007),(32,1728663),(33,16711630971),(35,15052993577442018517068),(36,166076904860040403977992385416869901115438),(37,10335903777),(38,544755279439118145865691332752),(39,14362820694),(40,7822311287950268309643),(45,14429339702),(46,1058472920454709362),(48,869298094524858422),(49,132506655137991),(51,114362967793803),(52,507612241893141447603477659787),(55,442401),(56,909811793634459680),(58,15100756107),(60,1080969471202172961),(64,563014831788482607),(66,126458199490670),(69,1433739),(73,132506923622625),(74,1058472918508748914),(76,10403111055),(77,136354542624822),(78,1053968764561678383),(81,136353804140654),(84,211686226661654545),(88,7379544394185233825939),(89,15100780598),(90,1053911040200663070),(91,2028471242300489109506482273075206),(92,1425454),(93,1080990362594361391),(94,105563318001697),(95,118211594100883),(99,8375772136063640690738),(100,15503392791),(101,75264524642021446139691040),(102,118207768846450),(103,594267438519785069531676008473),(105,64469342855604394662855955021918552082),(107,64987621918987124745617555),(108,8855446040868127424544),(111,8255332406),(112,64078972100324597892792456),(114,614088687900872197106937569428),(115,8264798949741574537249),(117,14362542103),(118,1121520015226642546),(119,14351814606019314769930),(120,72542633433728773460860959),(121,391845606865551379),(126,15436767351),(127,837753100084658209),(128,4169256924873861890073),(132,4095469949128779497487),(133,15772434571),(134,63173827460215919182340113),(136,35667554821614120716255263),(137,1117025211222253623),(139,136904701649097),(143,8670663316818551373855),(158,8321769497),(159,80274080784430),(160,132506721984657),(162,72845344589573134576918664),(166,14429667467),(168,129207046103175),(173,8188248174),(174,128650780196894),(175,17594266632214),(176,17594266632206),(177,17594266599438),(178,17044175241230),(180,105563586494497),(184,105563317993505),(190,126451823632439),(191,75264118786715991558070319),(192,85772108308513),(193,128102769434758),(194,85771571437601),(195,85768417058849),(196,83572547919905),(197,123155504037921),(198,132506654949577),(199,123158188392481),(200,4243043903368260214809),(202,15100780697),(203,7674737295221839888415),(204,292766964819157017),(205,614085966415834494297879273530),(206,128655411011707),(207,136901680873582),(211,1080992560879165463),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14942074387581001416719),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(225,126997284249623),(228,194621209362531),(233,123709018349725),(234,544971292731113504),(235,131957167767687),(237,95668787273862),(238,1053928082295873564),(240,562985691509030944),(241,123709487775768),(243,4353927053985890902057),(244,7564079388915934544008),(247,1117024664487215319),(249,7563885732483159957646),(250,67078129041473),(251,118207567519858),(253,1080969473349779489),(254,1058472919313989746),(257,990902981179441290),(258,64986330538815023928729714),(261,5030634340442075640746622372397170),(262,123709823361177),(263,15704932475),(264,131949046652958),(265,132506252296334),(268,1841990940500246534),(269,15772287118),(270,5030631829801062681957350729056287),(272,837765199746654346),(273,1035894991886934046),(274,128657893843040),(275,132506252222617),(276,129207717191825),(278,2231312664056356490545854004060174),(280,2564890626060422188026738409142872830097227806),(282,68727396483131),(283,544988887400505376),(284,864795044787683505),(285,1805998431794724936),(286,132499137585207),(287,544751652587908354480348020884),(289,123709018349721),(290,129758144364683),(292,1121523863517569138),(293,9187564043225106022514),(294,14351832620417824284678),(297,4243021385370123362333),(299,15101075601),(300,131957099773982),(304,36272091640008665385730100),(305,8707921663066107158703),(306,1085494517749588166),(307,11879637135),(308,11879440430),(309,4612235524110098989116),(311,8855473106451860422752),(313,563009333223759931),(314,132506722246832),(315,123709890822301),(316,302087594944998184267639218202),(317,272377034186562443665748516881),(319,1085496717242245234),(321,563016481593237611),(322,4058752127208774098982),(323,15770804239),(324,129194764001302),(325,2271877479334687806636249575604240),(326,2271877482961575959455378239143952),(327,136905372598441),(328,15089702383366206349318),(329,4612230989720387510304),(332,7416298266895443984529),(335,1121528812594897041),(340,102264782938136),(341,990907379225952402),(342,1008924524231794712),(343,129207045931122),(347,9187564043226246914162),(349,149740858032515981467977709750960246636550),(350,74960485203536582145425440),(352,15704957051),(353,99517816004722),(354,102816350888050),(355,102266662445202),(356,15053106169082507141192),(357,98968060182643),(358,75264524655623513480536238),(359,102266595065971),(366,1085491215993086097),(368,43525941701087573657960479),(369,815239503753166984),(373,98968060395688),(375,8633940996796946661425),(377,1008908580777058337),(378,15772229774),(379,128653062004760),(380,247605841542286926641138581510),(381,15101075609),(391,15100780577),(393,56826413324833400894414988),(403,67078129016879),(404,136351858401432),(406,129207784390830),(411,34456525915544701768908806),(414,124258908258418),(415,1121514519010951282),(416,123158188458017),(417,14430052466),(419,132505580740743),(420,118210990071922),(423,127007083077774),(424,292766414593564689),(430,698121168188039223),(434,1053968765031506022),(436,10537328779),(441,69820004526785198222139414),(445,123709890764953),(450,35738154893344),(451,35738154827808),(452,35737886392352),(454,896281202939060306),(455,8486367044206531452959),(457,136901345615986),(459,132505379938449),(461,19608425347941423705113066569419898886),(462,1040440921235578911),(463,9187563984394925236271),(464,8275470735617399828472747763425309),(465,1080987068757049377),(471,127008761372846),(474,1053968764830138415),(475,1040449725651320946),(478,8671014676765062086770),(480,1058472920454586482),(484,563016481593065532),(488,8855225365589321105520),(490,95665699864683),(491,15100747921),(495,126456320417847),(498,129206844530827),(501,63173163291923003515019408),(503,8855301948773285412896),(504,563012083009683516),(506,1013416029500604449),(507,4612203968122623287322),(509,114905475416152),(510,396364601467789343),(515,4612235508164629856301),(526,128650780237934),(527,391843406298734606),(528,67077927714871),(530,1080993112984207494),(533,941305654273114137),(539,129206039568541),(540,58337017197027276717432967),(541,127007821275278),(543,869296444452053131),(544,1085494517279621265),(546,128655343665262),(549,123709823656093),(550,64878770217019),(552,123155772538913),(553,391843407506751510),(554,14295916658),(556,562985691509096480),(557,14430134386),(559,118211661160562),(560,14161174642),(562,15101075613),(563,74961665822190993291083808),(564,127008022642835),(565,896269657999597593),(567,105565599793213),(570,67705232996282978609143839),(571,1062978720179241074),(573,8892384610648331813041),(574,1080930988697444382),(575,549502384041549871),(576,136904701190297),(577,123157047607329),(579,531473140380483606),(580,531473140380385302),(581,531472590289027094),(584,136905372475561),(586,131951865233441),(588,136355146326136),(593,124259243802738),(594,120956816351346),(599,549502383638896687),(607,1085473072976502815),(609,1116928445742579742),(616,123705796829329),(617,63229301415995),(619,15503671382),(620,436881601528569878),(621,70729023338881491644309530),(624,1117019159613300846),(625,53332488683552),(626,53332488618016),(627,53332220182560),(628,1121528813870202995),(634,1085491220019675281),(637,1058470170803470504),(638,194621209395299),(639,1067482319538487494),(640,129208120270962),(641,15705358563),(642,15436898419),(643,15705333875),(644,563003285641371677),(646,1121528814071316649),(648,9187564044875917443246),(650,1080990366084055158),(653,8633724811920540033040),(656,9150666051479267647654),(658,596745436432401696690921463954),(662,98416425255046),(663,1117015862554853409),(664,68727597850734),(671,869298643206906003),(672,1085494518957547689),(674,75264155635162102235725938),(675,9150670554527729844392),(676,56220806644775441016283158),(678,132505379463303),(679,64878904459323),(680,123708481208477),(683,1035951069798907937),(684,46547997923662166885662742),(691,783693413090205751),(694,12483256350),(695,8855446028775244783712),(696,129208119574663),(697,544971292731129894),(707,9150287690829002579996),(708,302093037066712476841127903264),(709,1121530463809020113),(719,9187564043223227007144),(721,83571139043352),(723,134705409843314),(724,134705409581170),(725,134704335839346),(727,134155586912370),(728,134155586650226),(729,134154512908402),(731,67078330368055),(734,8855121769602073616408),(735,114912522731674),(738,4612235521361185693788),(739,136905641074802),(740,136905640812658),(741,136355885252723),(743,134704402956403),(744,8855491120846880030816),(745,842271545871089778),(747,545000433883217976),(751,136354877857907),(758,302093943761077183414962348064),(759,545000433883349048),(760,563017030879117372),(761,563017031416119356),(762,78617161973782),(769,1121530463204581529),(773,15704481907),(778,4612235521360850067548),(779,563017031415988284),(780,1116998268691046464),(781,118211057238130),(782,614082942625356764696279244815),(783,14430027927),(784,124259109388402),(785,67077591982135),(786,123709488210034),(791,9150643533480191475826),(792,136352327991353),(793,1121528813870293106),(794,1058473471284658290),(795,124259646742642),(796,124259109585010),(797,106110456291358),(798,95665162936350),(799,69520318880206195565912095),(800,58034195162537549952704534),(801,10335928459),(803,72544035336753077768110198),(804,136905372278937),(805,1035945575596540038),(806,14315123789751604543522),(807,7933045760945316683802),(809,15089887040847405711394),(810,1121528813870358643),(811,8892389107651896098930),(812,136349911801884),(813,136353804116083),(814,14430109831),(817,136904701657289),(818,132506251927705),(820,123709018054801),(821,127558852329607),(823,14362001441),(824,8375353294700285845542),(825,9187564045425672831090),(826,1062978718434410635),(828,130306356625550),(829,2434136759790973803798492227059736),(832,80273610948638),(833,136905372786745),(834,1035908187906162790),(835,1062978720179503218),(836,67707963330605608711839777),(837,5755649893064356651030),(838,14430027890),(840,1080944184179867760),(841,1035930177064779831),(843,8855446083206707806350),(844,1116972981198831736),(846,1053922586415644778),(847,391843406298734618),(849,73752592509707811467788347),(850,105563586428961),(852,990909579994415219),(853,128650578870327),(858,67078330392679),(863,111063224967282),(868,124259243868274),(869,124259243827314),(870,1121530463406276722),(874,8855495628300301713522),(875,126456320450662),(881,134704403030131),(885,517976083514449967),(886,74962034730071763123617905),(890,1085496716571394186),(895,8338770570322331451446),(898,1121524415823773900),(899,4612235521359776063548),(900,15100780689),(907,136904768725107),(911,1013393482733314071),(914,7718396007),(915,4612194960923368480800),(917,80273610948662),(918,837749804301860922),(919,864771402066083904),(920,648584874647511056),(921,75264524655623512339390578),(923,1017928976990093426),(925,132505581207753),(927,132506923409578),(929,74962293200719307437859016),(930,1117016964482875506),(933,63229301448791),(935,98967590600828),(936,8855274889790179631134),(937,102262501171310),(938,14429634695),(940,126458199761035),(942,64878568890427),(944,544988885588344857),(945,124259243548786),(946,14429511794),(947,68727396507755),(948,74960485050441682538389526),(952,134155586953330),(958,9150395803062139527283),(963,14429577351),(968,128107534303346),(972,7932879158553416450186),(978,14429634674),(986,1058472919582457970),(989,120958829617266),(990,63229099958319),(991,4538444013425616412704),(994,1080988716816547951),(995,105561236906014),(996,118207903064178),(1001,12483256435),(1007,117657073311859),(1012,1121528264047370354),(1016,130306490867827),(1019,1116972981198831730),(1022,102262836715550),(1023,8670807479841222353011),(1025,16643973235),(1026,1053947878404218944),(1027,1080969473349263407),(1028,13557637262),(1029,120960709116018),(1030,131956831797359),(1031,1121528813870276723),(1032,292764215570325529),(1033,35667370426252419142180911),(1034,129206374768782),(1035,112713499271313),(1036,114362498269323),(1038,136902151151730),(1039,436897547735801887),(1040,134704335847539),(1041,8670929083628231123058),(1042,15772385490),(1043,126456723071040),(1045,14228791441),(1046,869298093518168209),(1047,136905372541043),(1048,121510330515570),(1049,8855139752660340957216),(1052,118210990121095),(1053,131957100691567),(1054,1085497268072095913),(1056,16644751479),(1057,16644882551),(1058,544988887064903712),(1059,1058473471284396146),(1060,68727396458543),(1061,123708346867854),(1063,118211527385238),(1064,15705055355),(1065,132505379938503),(1066,247715573772001294),(1068,102266997989522),(1069,1053922586415644795),(1070,562982942729977882),(1071,111610900070428),(1072,851266649557827642),(1073,16175079584),(1074,12952387614),(1075,36574359997414816983998489),(1076,1121520566325100658),(1077,508942496047562769),(1078,963881381267652723),(1079,86322065752122),(1080,80273610948732),(1083,15101305041),(1084,72845455270016133740003384),(1085,15101231313),(1086,1117015861078376544),(1087,132506252296390),(1088,1121528814138695794),(1089,117658147283078),(1090,117660630048832),(1091,14362271774),(1092,8634085138373972074527),(1093,14362312823),(1094,1117015867252219958),(1097,1117015865775882297),(1098,1058472916428152946),(1099,67078129066031),(1100,136347428249630),(1101,16643973150),(1103,118211795402866),(1104,136352327721024),(1105,136354475204704),(1106,8634085138372831223839),(1108,563016481592983602),(1109,1116998268892332096),(1110,118211460276366),(1111,292764214429425678),(1112,69823804902845401987997718),(1113,67078129066091),(1114,114905475416096),(1115,12483256374),(1116,1053965470992777249),(1117,936857585822335110),(1118,14765670539),(1121,15101198369),(1122,563003285104230429),(1123,1053928081825734717),(1124,864776898683871263),(1125,544971293066715168),(1128,563014832191553595),(1129,11677851755),(1130,69823804902845401920643094),(1131,118211795427475),(1134,131957099716662),(1135,8301904116411758010391),(1136,131957100232815),(1138,1053965465556877359),(1139,1053965469784858720),(1140,129206375014545),(1141,13288218639),(1142,131957301846188),(1144,127007552815239),(1145,1080992568865407094),(1146,4612167936026263920666),(1148,1053928081825996833),(1150,1040455772025503878),(1151,6494024117452704669832),(1152,4612194960923368349713),(1153,8116963757031858372639),(1154,463901001343385614),(1156,544999333096251417),(1157,1080992565107310710),(1158,118211057139847),(1159,7674750867052342616200),(1160,1067421839351775292),(1161,4612235490020338933786),(1162,126452025417838),(1165,435807185773817442327222927495),(1167,136347294523422),(1168,9150639008432972570679),(1169,72846488431801645016768544),(1170,15503909014),(1172,549502384041812015),(1173,13959880839),(1174,62870636581025026764054663),(1175,463901001544753174),(1177,563016481593196636),(1178,15771557918),(1179,1843233),(1180,85221747982367),(1181,616566985867583820107105140768),(1182,806209208243904534),(1183,508942495779250208),(1184,126458870554720),(1185,102264246067216),(1186,47152719159931460846477344),(1188,16174973137),(1189,963800558974787610),(1190,4501523500381562552346),(1191,8154420248466060157078),(1194,1098993768202395762),(1195,15772205198),(1197,869296444452053127),(1198,463901001410535438),(1199,1117019164310954048),(1201,58033752395643783844462623),(1202,8670987639222433071242),(1203,118211728253063),(1206,941338644052091025),(1207,8265006116423945207841),(1210,127008761372838),(1211,8265006116424280752161),(1212,15704481846),(1213,67078128984111),(1215,1053968771675185248),(1219,1843360),(1220,16175079644),(1221,15772303514),(1222,833234654902837280),(1225,14429659271),(1226,968369037439525002),(1227,118211728736406),(1229,8633859932003519160335),(1230,127008023068814),(1232,118211728736455),(1233,15101305032),(1234,66496713050082214595928203),(1235,128658296463466),(1237,1080992565912526906),(1239,132506654679185),(1243,118211594076295),(1244,118211124355222),(1245,299617156988200271335037263919),(1246,14094540954),(1247,851247403742085146),(1249,14765605011),(1250,1080992561818869790),(1252,15101198536),(1253,123157785567328),(1254,8302003221998886633617),(1257,15101173920),(1258,950307905725718559),(1259,941318849084186656),(1261,8486186851289478258712),(1263,508960090112655377),(1267,15772287174),(1268,123709823385745),(1269,102265051373596),(1270,16712106153),(1271,648548036309671951),(1272,783705503623798799),(1274,562985691509047322),(1275,123155772309537),(1276,127007620407462),(1278,61057616682885269330567226),(1283,869298643206905910),(1284,1121528813870252208),(1286,7711644334306893152404),(1287,265729972281516054),(1288,8117414157133615882380),(1289,85772108693537),(1290,1121528812595151024),(1294,1085496168627699915),(1296,70427603630808318149271692),(1297,15101214925),(1298,8633941019887026421824),(1303,80274080784438),(1306,55616491349509745386070151),(1309,136905574195431),(1313,9150422813657874776121),(1317,14430126215),(1318,13960298631),(1319,36876296263881447094837295),(1320,132506252296327),(1321,118211594502279),(1322,563003285909995552),(1323,129206710411411),(1329,127007150432391),(1331,8633553655887474974734),(1332,13557252238),(1333,127008761045127),(1336,64987437370481044064665735),(1338,15704998011),(1339,1117015865776078881),(1340,1040455773166354566),(1341,1121528814071611596),(1342,1058472370632261832),(1343,4243142982560129671199),(1344,391843957598208031),(1345,115462278439051),(1346,9003002017000365203609),(1347,15772434602),(1348,6789217058629136621704),(1349,558494184697487386),(1350,129207717503186),(1351,391843957598109727),(1352,563014832191496251),(1353,136352327213086),(1357,8707921672960638042284),(1360,1117024661869035577),(1362,1080992568462647392),(1368,1080993118353596618),(1369,1022385842474016842),(1370,1085496168627699916),(1371,3578916065873425023001),(1372,14430060691),(1376,126456320417850),(1377,806192165813674015),(1379,64986551913254707258335368),(1380,64987511238522682488291475),(1381,123708548587665),(1383,9187564044875917402320),(1384,132506251952273),(1389,698105774689484831),(1392,8855301913587168927808),(1393,1080990367291924544),(1394,15772385434),(1395,127558852731046),(1396,8597011493599558443158),(1397,481918149437308975),(1398,15771746375),(1399,127008760782983),(1400,594278925786980179519918694433),(1401,644062579161038879),(1403,4612230989720387518496),(1405,131956831387759),(1409,72544072581561033482879120),(1415,15771844750),(1416,123158188490785),(1417,132506923581645),(1418,1080949679992610849),(1419,869298643206905995),(1423,1035951066040360999),(1425,132506856267918),(1426,1121528813870399654),(1428,1058464124160794823),(1429,127008022642823),(1434,15100805277),(1435,1085496168560591049),(1436,15100682273),(1438,1116991675178483832),(1442,14832697501),(1443,1049465171377447046),(1446,9187564046525453213905),(1447,1044962122310992040),(1451,1121528814004502732),(1454,7932820613957418115208),(1457,3948067134974747607087),(1459,136904768495769),(1461,4612194960922563051549),(1462,1058472370631721099),(1464,8670987640871700512906),(1467,123707944271905),(1471,1080990361922691111),(1473,121510464938182),(1475,15771820179),(1479,53199119357155448965939336),(1480,111064097464474),(1482,12886179873),(1484,837768498281513018),(1485,98967590600734),(1487,124806650757288),(1489,16443597013),(1490,127007553306825),(1495,549504033108009025),(1503,224308023312483),(1506,78617229123610),(1507,118211594092690),(1510,120959836332171),(1511,129207381500043),(1512,15436791927),(1514,7416460396482029322385),(1515,136905372278929),(1517,1085496168560730313),(1518,436884901741330463),(1523,1040455773166362759),(1525,120960373448861),(1526,8854729915197034840089),(1527,8892398125847945208020),(1529,869298643206905886),(1530,1085473625149415454),(1531,1121502422503882782),(1532,129208119345182),(1534,98967590600871),(1538,1116961434917298230),(1539,562982392370028573),(1540,9039467613148895084636),(1541,1121508470824566965),(1544,4612194984015327404061),(1549,9150148073741452017694),(1550,1085496717980688557),(1551,127001244287006),(1552,127001982623774),(1553,136904701386921),(1557,85214298890254),(1558,37783433413509929845137437),(1559,1053941280395296874),(1560,136905573703833),(1561,136905372401833),(1562,128658296397871),(1563,941318849084194848),(1564,4058499894839288782865),(1566,517946946456313882),(1567,128655343706227),(1571,517946396499173398),(1572,1053944571010342955),(1573,544988887400448032),(1574,1008905284121591904),(1575,517946396499173414),(1576,810742502202146832),(1577,1035926881885814886),(1582,869298093987987513),(1586,292759816382890001),(1587,136905372786872),(1589,7083941572658568880154),(1590,1035911484024561697),(1594,4464621008333423632416),(1595,129206576341137),(1597,13960265743),(1599,127007552839815),(1600,563014832191529019),(1601,15772385427),(1605,15772287111),(1607,16174424203),(1609,797205857883873312),(1610,132506923573383),(1612,3209999211442194341917),(1613,75264524655622965134262480),(1617,4058540427786295001129),(1618,37783470306985980824322080),(1622,74054565611136138632970388),(1623,7859033637662647066764),(1624,55617266144289887205113992),(1627,211686776753045521),(1630,131957099815024),(1633,810742502202245148),(1640,864793391291850816),(1641,98967926169768),(1642,15436013683),(1643,6862891410292029530143),(1646,869296444452053111),(1647,1117021362931589240),(1648,128655343706142),(1651,128655343722619),(1654,128655343706166),(1656,15704481822),(1661,123155772473377),(1665,9150422813660022513722),(1667,869293696008462448),(1668,869295894763380881),(1669,990907368890163222),(1671,698111270704111638),(1672,7121285486749087408273),(1673,1116994972639232050),(1676,66498041368780108440174737),(1677,1085496168560468137),(1679,123705595469969),(1680,8670987639219748421766),(1681,117655999504470),(1686,1080990366889271354),(1689,67706967192906584519057504),(1691,9150593984536695742522),(1693,128658296504431),(1696,1053968769125048378),(1698,8855446057364291846193),(1700,1080990369439408224),(1703,1116994970424639603),(1704,1053965470590263392),(1707,1117024664419237999),(1708,4464621008332886638617),(1715,56825306493165181198278796),(1716,1035933474257379361),(1717,7084207325725359611937),(1719,1053968769527701568),(1722,136355885326521),(1723,132505379881158),(1724,864776896872423488),(1726,128658296397854),(1729,132506922918027),(1730,58034232317275162723229729),(1731,16175079624),(1733,129206039658650),(1737,265729972281516046),(1739,1085496716772851885),(1741,7859263322892843270280),(1747,1581102),(1750,127008023118029),(1754,1531950),(1757,85214298890262),(1766,1121528813870252205),(1775,549499634859982883),(1776,132506990280849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1c2fc82370efd 0x8c40188d77023e 0x42c27b85a701fa 0x11b400080550f6a) (w 0x21b425c84b70976 0x12c03a814d0012 0xfa404586430106 0x47c06c432f8006)) (q (w 0x3f41188031065e 0x1543da810b09ee 0x12dc25d846d0002 0x534004886d0972) (w 0x190c041804b00ea 0x1dca197c3e90116 0x3f4118832f023e 0x408587b509ee))) (q (q (w 0x12dc43684bb08da 0x1d40a680310972 0x190c04180550096 0x604583e90012) (w 0x12e32780a90d6d 0x344c0258c4b0e29 0x23b4647858b19f6 0xac416380e3038e)) (q (w 0x2a3441884bb0926 0x1064405845b1746 0x86c5b685050cf2 0xfa4004810b0abe) (w 0x164092808b0172 0x409c80530266 0x1ba446287228097 0x1c9435c40758e2a)))) (q (q (q (w 0x1b2403a8cb70d76 0x33ec209864b0832 0xfa40018c8f0426 0x4e40298133024a) (w 0x2e402585030002 0x27c40b040758116 0x2f4207ec0f70107 0x1daa0a6ccd50d92)) (q (w 0x8c63bc877b089a 0x1b24018815f01ee 0x140c0a68075024a 0xb1e00081390096) (w 0x494197c4db0f01 0x12c00081390266 0x30fc210808b0172 0x22c05c8c35058e))) (q (q (w 0xb1e00081390096 0x30d41cacce102b5 0x1d62202c503029a 0x4e402585030d92) (w 0x30fc23f440b8002 0xb1c03784950816 0x2e40258075080a 0x409c81330116)) (q (w 0x323c1098cfa8097 0x4029813307d2 0xb1e3e9842080eb 0x1d424a857d0272) (w 0x1bc04580b90266 0x21642d940758002 0x115445e8473129e 0x2467d84510876))))) (q (q (q (q (w 0x267444181390266 0xfa40b3800300a6 0xfd2202c04b0002 0x4cc5ca84050866) (w 0xfa400080530826 0x231438a407580ea 0x16942238a8d0e46 0x42c2af84f70cf2)) (q (w 0x1ff425782b90e36 0x106402c808b0172 0x221c38580750826 0x14c1f4804b133a) (w 0x4e438681330dd2 0x338419343f58002 0x221c1fa87b5183e 0x4e402c808b0172))) (q (q (w 0x4029804b133a 0x3f40af43f587d2 0xc4092808b0876 0x14c1f4804b133a) (w 0x3f61fa80750002 0xc9c3bc8c990df5 0x1e2452a8794880b 0x21642ff84051a6e)) (q (w 0x12ec4d184730b66 0x115439b88bd0a32 0x22c05c800901fa 0x105c40481390266) (w 0x1d4029899d0062 0x1641f487b507ea 0xcba07ec04b0002 0x49404580b90bd2)))) (q (q (q (w 0x267401881390266 0x1641f487b500a6 0x33b2197c04b0002 0x1ed419780fd0d3e) (w 0xc409c8059024a 0x14c1f4804b133a 0x3f61fa80750002 0x1bbc3b589130f01)) (q (w 0x30fc34f80b91892 0x4e409981250116 0xc407e83f500ea 0x14c1f4804b133a) (w 0x1d456d40fd8002 0xfa44ce803107ea 0xcbe025800100a6 0x1dfa041c4330105))) (q (q (w 0x20c3b988450bf2 0x146433c8ba3065e 0xfd407e810b0abe 0x104c018841900ea) (w 0x14c025899d082e 0x22c000812500b2 0xcb461a400187d2 0x320c690404b8172)) (q (w 0x270c00081b70002 0x1d622d84b480b3 0xa6c3a7895b1961 0xd403680a50542) (w 0x5e40bd86c30f52 0x1c8c0b387d713ee 0x20e41d589d30107 0x1b9c44f816710e2)))))) (q (q (q (q (q (w 0x21c2045c1f7027a 0x22e04581f70f0e 0x284207ec16713a5 0x294438803b0a7e) (w 0x5ec3d481670106 0x1b0c03681750dce 0x27dc39187d702f2 0x1b40b380ab07fe)) (q (w 0x1c8c3eb81790d86 0xddc3ca408393ee 0xa543fd80b90dd6 0x42e3d48781054e) (w 0x28440a784ab0925 0xec43880d50a7e 0x42c04180af010e 0xea404581671056))) (q (q (w 0x27dc0bd87a900da 0x5e436181750dce 0x20e39180fd0fae 0x3041d583b910e1) (w 0x235c438408b81ba 0xa6408d83ab0046 0x27dc24b84930116 0x90a041c08302ce)) (q (w 0x20e0b38083139a 0x23240bd87090fad 0x1b9c39180830f52 0x11943eb4083827a) (w 0x5dc0bc87030f52 0x1c8c04186c302d6 0x15a412286f48107 0x167417e408b884e)))) (q (q (q (w 0x56a07ec30d0bae 0x3c458a410b9a76 0x252a078c7a30e3a 0xf9c02c416b8036) (w 0x120a121cc8b03ef 0x21e2122c10509ba 0x282448f87210622 0x155c21a82a700de)) (q (w 0xd0431e818b0e3a 0x160c2be81050c5a 0x13740ba82450172 0x1af40bc871c848b) (w 0x30c65685ca85fb 0x14b423a801f05da 0xc6408e83690082 0x62c0b3836f01b6))) (q (q (w 0xfd629485ee865f 0x1c842b5891f0b2a 0xc8c1c88b9b07ff 0x62c31683030632) (w 0xde431e88d30e36 0x30c039814e880b 0xda411086810e7e 0xa745fa80db023a)) (q (w 0xddc0b384050732 0xde4469871b0316 0x153408e407397e6 0xbb439f804d08e6) (w 0xa745fa822101b6 0xffa026c0030732 0xc0c191895b0722 0x1cc00282cf009a))))) (q (q (q (q (w 0x62c316816717e6 0x18f41bb88d30e36 0xd342f9404d86f2 0x1c8c48f85630732) (w 0xa8c41e831f0922 0x59c31e8719009a 0x2e42c1818b0c52 0x18a4135404d86f2)) (q (w 0x14bc1a6820b0d86 0xc7c30085630732 0x7141518537107a 0x1aec0c5837702ce) (w 0x2e42c186b911a6 0xdbc628407386f2 0x24ac08e40c386e2 0x163454d85191176))) (q (q (w 0x2934197420b8b22 0xfac2c9855516ce 0x314406d820b169e 0x62c0b38399053a) (w 0x1cc42d040c38186 0x18a427b85010572 0xc8c297832d0c5a 0x1ae435780730186)) (q (w 0xbf402681790d76 0x234c0c5857d0b06 0x13741bc83770172 0x63c026c18500de) (w 0xec08d407389ba 0x61628087368187 0x35aa105c4350435 0x9ae6c1843518fe)))) (q (q (q (w 0x255c1df80011ad5 0x9ac03c857d027e 0x5ec386413f80e6 0x5ec3d4426b8f06) (w 0xc9409142cf8e46 0xbf65cf84fa85db 0x1e4c68188670da1 0x3ec01a82e2864b)) (q (w 0xcbe1e48a7685c7 0x15b21c8ccd70e19 0x9141ffc15b06ee 0x101603781751132) (w 0x295a205c56d02b5 0xd24019441188ba 0x20aa1a4c0ab003a 0x155a1a4c349067e))) (q (q (w 0x313c211c1d10036 0x1ac14d88650692 0x1bc181832117ee 0xd260b3818b06ee) (w 0x178c62781070601 0x56a083c4230572 0x150c1d5442382fa 0x17f43008b9b0b8e)) (q (w 0x17242d9443d903a 0x2b9c21142c38586 0xa840578a2103da 0xcc22f82c31736) (w 0x10f4214806d03e6 0xd246848865020e 0x6041bb804301fe 0x137403781670316))))))) (q (q (q (q (q (q (w 0x41e2028175048a 0x17ca0bac32b058d 0x14ec2fd81818b72 0x7ce375806e83db) (w 0xab2161c56b1bc1 0x3422083c10709ba 0xb642d942ad8652 0x13dc4dd432985ca)) (q (w 0x10160f98da68693 0x56a0f1c1e30db1 0x81c17c44239132 0xbe619c833b0402) (w 0xca219ccb1f05fd 0x1e24473817508b6 0x16c428083388653 0x13fc53c433b82ea))) (q (q (w 0xd1c6f083bb086a 0x15f42c187d10f9a 0xca419d843d8172 0xdbc1cc82e505b2) (w 0x1f541568311189a 0x1c5407480b91146 0xab61bb878903c6 0x259c1f28411037d)) (q (w 0xc6c0ba8c4d067e 0x10f415683770f12 0xe646848d3285b3 0x20ac1a1801c85cb) (w 0x239c0358175067e 0xb9418d82d9189a 0x59c1bb8789055a 0x76037810706f2)))) (q (q (q (w 0x239c1bb8d5110f9 0x7b44a042ad8642 0xd342868aa5064e 0x1f5c3e781670732) (w 0xab46888d5110fa 0xde405c810711ce 0x14ec1de41ed803a 0xac415c815b1282)) (q (w 0x250458f8300855b 0x21f41568c2305b3 0x1c5407483790172 0x10f4037810703c6) (w 0x41c68887891396 0xab60f6801d06f2 0xb962c18ae70f99 0xb940ba88470671))) (q (q (w 0xb941bb878885cb 0x7e40f583211146 0x740f682ad0606 0x78c037871501d2) (w 0x1c241bc80b9020e 0x228c19c80b8803b 0x1f3c6a8832683d7 0x228c0f583c103db)) (q (w 0x1f442be878902ea 0x15f40ba881d0172 0x313405c82a70fa2 0x7e63c4829b0542) (w 0xc443ea81f31039 0x3a43e881f9055b 0xddc3c48c4d0e2a 0xa9c150829b0e12))))) (q (q (q (q (w 0x78c1bc80b9003a 0x1ba0fcc06f020e 0x2e43e881e3055a 0xab6083878906f2) (w 0x7c02e848d03f9 0x207445181eb03da 0x7e40ed82ad02ea 0x3a42be83770f12)) (q (w 0x1c2438a87d1189a 0x7415382a10536 0x2e408381e300de 0x14045a7401d86f2) (w 0x7459c845080bb 0x62c2328a12803b 0x161c37e401d803a 0xda40de41078e06))) (q (q (w 0x3bc0b241db81f6 0x2b1c0ed812081df 0x59c00e803b063e 0xdbc1b8874e83c7) (w 0xe5c290864683d7 0x55c06e8115015e 0x50c04c811a83db 0x1b243e981ed012e)) (q (w 0x2e7c4ad8cdd17fa 0xe6418c8323132a 0x259204bc133025e 0x1a4434e85251372) (w 0x1f4c05c81f3095e 0x256c5cc86c906f2 0x7418c806f173e 0x6fa04cc133025e)))) (q (q (q (w 0x4cc04b80991236 0xe6425d81e3025e 0x265a04bc01d02ce 0x346403680dd021e) (w 0x741cc809702aa 0x175a04bc4bb02ce 0xc0c1918b3d0efa 0xae44548b3c8133)) (q (w 0x43e22388210bfa 0x264087835d0969 0x313436484df0bc6 0xdc40f58b9f1732) (w 0x12ec04b834d06de 0x78c49b801d00de 0x1b8c5d1869c812f 0xc8c05c85fd0102))) (q (q (w 0x2662f1800706f2 0x1b2404c83c91679 0x14fc0f58b9f1732 0xd341b78371162e) (w 0x25c0f1806f003a 0x204196869c812f 0x2e40038b99173e 0x10fc66e83790e9e)) (q (w 0x25c1cc831903c6 0x2e3a04cc01d02ce 0x43e0df8035132a 0x2d1408a884f015d) (w 0xda40998155029e 0x7404c806b021e 0x2660b380970732 0x3e406a8bd50161)))))) (q (q (q (q (q (w 0x59c00e80970132 0x26641580ae812f 0x28d204bc377012d 0x3e408e410f81f6) (w 0xda408e414381b6 0x36c08781430382 0x1bac364410f8632 0x341c5cf8b9900de)) (q (w 0x59c00e8377021e 0xa5405c829b03c6 0x5bc6264097812e 0x124a087ccc31736) (w 0x16ca070c0e11b36 0x217415882b908be 0x1f5c09383590baa 0xe64191806f11ae))) (q (q (w 0x1e2400e81670536 0x239a0a1c16f06ee 0x35d42d941e3887a 0x217415c845b0556) (w 0x50c42c89f706b2 0x5bc1bb8789024e 0xa6c1cc832300de 0x24dc04b882d021e)) (q (w 0x8d20a1c01d02ce 0xa6c1cc83230cb2 0x43c0b383770de2 0x25c49b801d105a) (w 0x50c04b87030286 0x1bf416188f883d7 0x2e40f5857d0b02 0xa6c0a186f706f2)))) (q (q (q (w 0x25c00e882d021e 0xb0c38e4143926e 0x2e4469857d0e36 0x22641ff829b06f2) (w 0xa6c1cc83230286 0x1bc0b3882d021e 0x43e04b8937003a 0x208424741438716)) (q (w 0x306c5b385fd0a32 0x2bac38d855d0a0a 0x18f20f5c2b910ca 0x30242fe41ed86f2) (w 0x24d411e871d138a 0x7ac0f6815b1132 0x27dc2b68391098a 0x1bc1b382330482))) (q (q (w 0x1c54087834d003a 0x50c04b86e9126e 0x7ae1bb83748287 0x50e08780970286) (w 0x7ae04b81eb021d 0x369a0fcc8f90f9d 0x1bc2f183910102 0x1bdc129878883fb)) (q (w 0x1bc0fc81fd047b 0x90414d8de083fb 0x1bf2129c10f03d6 0x25c0b78391080a) (w 0x43c0f583670286 0x7ac1b3823d04a6 0xd3404b893700de 0xdd20f5c143021e))))) (q (q (q (q (w 0x7e211ec10f012e 0x94e4fb86f711ea 0x94c23b894111a1 0x8f4119824113ee) (w 0x49c1bc80b90afa 0x25c37b87d10f12 0x7ac0a1810f126e 0xf7c40688d0847b)) (q (w 0x1bf4037847706f2 0x6042fe42ab82de 0x15943b386590646 0x27dc4f582ab03f2) (w 0x24dc00e82330482 0x5bc37e8391069a 0x43c04b823d06ea 0x50e1bb81eb0286))) (q (q (w 0xa9c08782411bc1 0x43c1bb83750286 0x116c2d9410f812e 0x1c8426289328287) (w 0x2fbc0fe87150dd2 0x165c2cc856301ca 0x27dc2fe8143072e 0xd3417482e705b6)) (q (w 0xe6449b8097038a 0x59c00e8319054e 0x113c23c40e5821e 0x5bc38041818976) (w 0x6041e487d50e42 0x27dc2fe814301ca 0xd3417482e705b6 0x25c0b382a70732)))) (q (q (q (w 0x740878319126e 0x5bc083814281cb 0x49c61e81428303 0x108c0c086f70f12) (w 0x50e49b834d00de 0x60638e816f0df9 0x2e40a1857d03c6 0xba416d83790bfa)) (q (w 0x25c49b81670732 0x39400e810f0632 0x6060c087d08287 0x16bc0e2c3490df1) (w 0xc9c47c845b003e 0x17f408387010cb2 0x3940c0857d00de 0x5bc0a182950172))) (q (q (w 0x24dc00e810f0632 0x71419e41e3812e 0xc9c47c845b003e 0x1bc08387010cb2) (w 0x7e0b781810afa 0xb7c00f81f30b91 0x24dc072818103c6 0xe440a182950172)) (q (w 0x70200fc10f012e 0xf9c157890d0f92 0x9e412e80770002 0x27dc1ac8c3d04a6) (w 0x1f2c37b8789024e 0x9c4087806f003e 0x25c07281810afa 0x50c14a80b9126e)))))))) (q (q (q (q (q (q (q (w 0x41e2be8422803f 0x1bc08381750725 0x7c386857d003a 0x43c0a182950172) (w 0x24dc04b80e50302 0x272c0b7856c803f 0x24dc04b801f13d6 0x934077401f86ee)) (q (w 0x8040e681cf0c9a 0x25e12d825d040e 0x197407c83690381 0x36c18c83eb023a) (w 0x7449b801f19f6 0xda407340e582ce 0x7c67d801d01f2 0xc7c08e40ef926e))) (q (q (w 0xe607d8038820f 0xfa087c3cf092d 0x740b3810f020e 0x59c08d80ef003e) (w 0x744c9801d01de 0x20e42a383aa807f 0x3ec1cc831f1656 0x31440bc8c4c81df)) (q (w 0x41e151829d17ea 0x43e003800b01cd 0x17740a1c04d02b5 0x20620c0c06f02df) (w 0x160c3e689490776 0x16dc03741c58172 0x7143aa80e6839b 0xde408781db039a)))) (q (q (q (w 0x7401f80dd01aa 0x39449b801f19f6 0x39c0e2815a839b 0x6040e6837101de) (w 0xfc06a80dd02ce 0x33ec072810706f2 0x17ac00e8937003e 0xddc179806f0bba)) (q (w 0x1c8a073c937003e 0x3be3eb86c302f2 0x30cc1cc8371021d 0x41c073852f0646) (w 0xfc06a80e502ce 0x24dc00f8cfb003a 0xc8c0ed8ae881cf 0x8c0c1410796ce))) (q (q (w 0x1e62011c121092e 0x41c087802306d2 0x3940b3832316ce 0x33ec00e803f01aa) (w 0xb5a00ec937003e 0xc1c15985c306aa 0x1f443c4857d012e 0x1ec39a87cb0e2a)) (q (w 0x17740a187150d6e 0x5ba011c2f300de 0x74297806f05e6 0x351449b801f06ee) (w 0xde405c852f0046 0x344073801d06ee 0x3bc49b801f007e 0x255200ec937003e))))) (q (q (q (q (w 0x6d43a2401f88be 0x100c0524023836e 0xee4487403f815a 0x1b403583ab000e) (w 0x25e0b38a70800f 0x59c04b84f3031d 0x13cc1a04097803a 0x740b3809701a3)) (q (w 0x740b380d0812f 0x9dc0a5803881a3 0x374003403989da 0xd417181210236) (w 0x34407d8039031e 0x1e00e8167012e 0x59c00384f31621 0x35a43e64007803a))) (q (q (w 0x25e13587888073 0x1a92068cb770681 0x740b3818f0aa2 0x2f2072c00707a6) (w 0x2f600e80e5006a 0x21ea072c01d16ed 0x3ec08d800701ba 0x38405e816701ca)) (q (w 0x140b380e501f6 0x179c0374005817a 0x157c45c40e18ece 0xe4001808301c2) (w 0x334c20081e91656 0xfc171812103e2 0x3c43c388390756 0x3ec08d80dd072e)))) (q (q (q (w 0x1c5888341017a 0x140b3801d031e 0x117409784b28007 0x145e6896e800b) (w 0x1600e8b110006 0x74001800112dd 0x35414c8b44800f 0xd04002800701f2)) (q (w 0x1600e818f1622 0x8e2003c2cf0fad 0x1944d2815501b6 0x29c05283cb1706) (w 0xf8c65783ab007a 0xd040b3806500ae 0xfe00e818f1622 0xf65a2803d16b9))) (q (q (w 0xf40a982db047d 0x25bc06a845d1592 0xd040018167007e 0xf600e818f1622) (w 0xf4099812f12dd 0xc00e8b11000a 0x1a9201ec30f000b 0x7401fc16907ae)) (q (w 0x1c8a002c005007a 0x1bb4400403d9192 0x2f60ef83008107 0x2e2070c0890171) (w 0x5d403740e5805e 0x4b406a820481cf 0x14001896f0ba6 0x3be00e8b110682)))))) (q (q (q (q (q (w 0x24001897700bd 0x3bc03280050262 0x17e00e818f1622 0x41e06d836b029d) (w 0x43e0f8896d0245 0x2c01d88ff014e 0x194083821700aa 0x2c440778131031e)) (q (w 0x59c002801d0682 0x29c08780a480ab 0x268402840a78076 0x53c034805181ba) (w 0x15c053800b06da 0x194083805500be 0x140b380ef0262 0x740c78b110682))) (q (q (w 0x15e165834a80ab 0xc4c4b78131042e 0x59c0e3806b06da 0x2c441a080050006) (w 0x17e02a801d031e 0x59c002810700ad 0x1a6152814480af 0xa0c45c89110ce9)) (q (w 0x27b453b40a78b76 0x1a41d18055014e 0x17c00583410076 0x740b38b11031e) (w 0xb400383a90b9e 0xcba034c01d00aa 0x59c34482ed0976 0x1440c783410076)))) (q (q (q (w 0x15c1a6800700d2 0x2c0048055031e 0xd045888131020e 0x17c0b38005003a) (w 0x178c3b380068013 0xe8c02a801d00de 0x87c47f88b9054a 0x41c005803b0012)) (q (w 0xd0400281670262 0x17c00e818f1622 0x41c061800c8013 0x25bc09680f901aa) (w 0x1400181670012 0x740c78b110682 0xafc06b400980be 0xa6401d83ab001a))) (q (q (w 0x2d7409680f901aa 0x24032806d12de 0xd04588818f00be 0x14001801d02ce) (w 0xc21988c30007 0x1459a86a4800b 0xe00e81670006 0x160db87d30d91)) (q (w 0x2626e88511171 0x48a005c4dd1171 0x94081400d81aa 0x744b68118803b) (w 0xc05280af001a 0x30bc18f82a10076 0x59c005837106de 0x340a48122801b))))) (q (q (q (q (w 0xdc4617831f0076 0x36005816706de 0xc641cc809f1511 0x20b40b3806b185e) (w 0x47200ec00b001a 0x36c68484390206 0xc0b38d09185e 0x96005800d105a)) (q (w 0x2ac49680530d39 0x359c0ab84bb07f6 0x1fcc24f801d02ce 0xa6c001866f0646) (w 0x20b40128319185e 0x26201dc00b001a 0xa6c01d80dd022a 0x59c0128319185e))) (q (q (w 0x74005800d105a 0x3540978d668017 0x2e006801d0016 0x914006c03702b5) (w 0x2c36f80030012 0x2c039815a8017 0x23e400180370012 0x269c00d80368013)) (q (w 0x761bb878c8017 0x56a012cc351b4d 0x6c012860b0016 0x941bb86c8804b) (w 0x8ea012c01b0a06 0x19ec33e8357080e 0xb5430b4037862e 0x121a01bc03705a6)))) (q (q (q (w 0x138a01dc4490936 0x943e08009093a 0x14405e803680a3 0x1fd401d837f020a) (w 0x3dc305878d0572 0x1c6c00580250f82 0x8dc39e87db0ef2 0x2a0400480250f82)) (q (w 0x1c6c3bc878d0572 0x369a01bc0250f82 0x1cf4023829100fe 0x1c6c01287c10fb6) (w 0xf1c00c80b68077 0xec34f401989ce 0x1f0438d87790012 0x13043c6803b804a))) (q (q (w 0x1222023c7f5006e 0x1a7c09583fd0032 0x3dc0058009008e 0x1cf438d80250f82) (w 0x13043bc878d0fb6 0x2420f87f5006e 0x1c6c3bc80250f82 0x6600484e28017)) (q (w 0x1a7a005c3770015 0x441e282c90522 0xfa41ed869d0756 0x129425a84b708aa) (w 0x1f0400487db0e7a 0x1de426286fb0976 0xddc3c680250e36 0x3dc0048dbb0016))))))) (q (q (q (q (q (q (w 0x1c6c3bc80250f82 0x4609285588017 0xea005c00b0fe9 0x58c272861507e6) (w 0x3dc004878d14ea 0x1fd4005871b0ef2 0x1fcc19185fd0b72 0xddc01287c1093e)) (q (w 0x940058018804b 0xae407483008017 0xddc3c686c90e36 0x140c3f289a703a2) (w 0x2c36f87790036 0x3400cc3790172 0x961bb8042801b 0xb3423d842b1411))) (q (q (w 0x344708c350a22 0xde405c8009004a 0x2c36f80190f82 0x661d383b6801b) (w 0x24243f940258a8a 0x2c36f8779001a 0x1fc12680d2806f 0xde405c80090e7a)) (q (w 0x343f984a70622 0x2c36f877901d2 0xdc2e185c10252 0x1fcc55b81630fea) (w 0x1de438d80e9001a 0x74004800b0dbe 0x7426287f4803b 0x343f984a709c6)))) (q (q (q (w 0x2e004800b0dbe 0x56a00ec1e51945 0x11ac46a4037910e 0x2b0c107403b8a02) (w 0x14607e8486808f 0x21a2029cca509c5 0x4240b1405588aa 0x18cc14f40578616)) (q (w 0x3600687ce80bf 0x311c024c3810091 0x3dc028406583c2 0x1a63fe815a80a3) (w 0x1c3c54985890e39 0x1b6696815a80d7 0x2663f5857f0fe5 0x97a04fc57f0ef1))) (q (q (w 0x1dda053c1ab0352 0x1bf2055c77b0af6 0x15e43fa40af83ba 0x17a43b340b78ff6) (w 0x1dcc3e887d70f9e 0x30e1a984c2817b 0x1162069c70d0e1e 0x1d9c3bd40db9526)) (q (w 0x30c39140ef8ef2 0x13f410c86948187 0x40e311866e81fb 0x41e3b982930fad) (w 0x1e9c3bf83f71001 0xd4c48889228213 0x456218810f8b76 0x135a08cc01b1a6d))))) (q (q (q (q (w 0x29fa08dc589093e 0x19bc04b806f1126 0x1b82091c00302f6 0x135a095c1fb07ae) (w 0x26ac0ad412d81ee 0x4ce00d88408263 0x2dc20a1c08d07a1 0x2eba033c42900ce)) (q (w 0x1ffa0a2c0b90afa 0x49408441499272 0x3dc26c87011722 0x1dfc3ea801b009e) (w 0x4261f3818d0f26 0x1dac00d8051009d 0x53e401814b8232 0x11bc3c08adb1721))) (q (q (w 0x232c3c0415586a6 0x5560aa83c902d3 0x13c53180590976 0x5be1f3818d0036) (w 0x12ec02c8149096d 0x5bc00d804f02aa 0x4241f3818d029e 0x52653f804e8213)) (q (w 0x1364380812f023d 0x1a6400d804f01ee 0x1f543fc814514c6 0xf9c6a787930efe) (w 0x13a0a2c8030002 0x53e25d801b046e 0x1f4c05c85ed0439 0x90c02c841914c6)))) (q (q (q (w 0x53e40183e7029e 0x1dcc449801b0291 0x4240a2814f0f12 0x118444a898a8213) (w 0x1ed41968a6b0366 0xf9c00081090a02 0x3dc68780708213 0x1db400d804f093e)) (q (w 0xf9c084879b0f4e 0x42623788ca80e3 0x131c55884a90c5d 0x22540c241458a02) (w 0x526280862108aa 0x53e4d188771749 0xefc0928bc5082d 0xf9c0a78059096e))) (q (q (w 0x283c379407180e2 0x48c03841558996 0xecc217840e8247 0x5d601a8d9a82df) (w 0x209402c86a90082 0x6061f3816f168a 0x5bc5318b4500b1 0x48c28083e7065a)) (q (w 0x48e0388b11031e 0x60e0b384f5097d 0x1bc53185670255 0x5cc3e983e700b2) (w 0x48c01f84cb0306 0x115443d412b80e2 0x132c09588250486 0x48e0388123007e)))))) (q (q (q (q (q (w 0x2e5400181670301 0x4ae038818f0682 0x1b545f7838d0c69 0x18bc22384a90d0e) (w 0x127c2ed84cd099e 0x6063d380030cde 0x127c03789d50309 0x12943d380030cde)) (q (w 0x48c5ca879b0302 0x159a095c0710256 0xf9c02c806f14c6 0x132c0c187a30fa6) (w 0x48c038812b172a 0x12942b8872e8303 0x132c5e781810052 0x1c40918b950256))) (q (q (w 0xc32d875280e3 0x182c40181f48247 0x3e43b4412b80e2 0x2f9c0d8846901c6) (w 0x3e63bf800112ea 0x606140802f0d81 0x60432680130515 0x3dc3a487e10b0a)) (q (w 0xe1c3bf83050612 0x3dc623880106a6 0x160446980f9009e 0x141c3c987f30efe) (w 0x52a07cc0710256 0x52e07c812b0c5a 0x1dca0c0ca7f0ef1 0x275c08741a994fe)))) (q (q (q (w 0x224c18687810c16 0x3e40a5801b009e 0x1443c0410f80e2 0x6a4028c49f15ee) (w 0x52c00d804f021e 0x3e6095862d01f2 0x43e3f985790ff1 0x6042bc80170d21)) (q (w 0x13c535810f061a 0x23740f789ab11c2 0x1c4283812b01f2 0xbc46940f98002) (w 0x1c445c818f0246 0x15e4091412b81f2 0x22e40bd812b0fa2 0x31ea07cc07101f2))) (q (q (w 0x127c20f8419073a 0x1e9c00d804f08ce 0x3e4091c76d0f36 0x109c57984128257) (w 0x20405c414b87b6 0x4ac0c787a9005e 0x186403887a10f06 0x1e8430c8ae101f2)) (q (w 0x206038860b01f2 0x65a07cc0f709b1 0x4ae3bf83b3085a 0x23c44a484551a15) (w 0x2d142528699011a 0x1c040ad88d30256 0x6c02780f701f2 0x1fcc66f87930226))))) (q (q (q (q (w 0x4ae000877f00e2 0x4ac3fc81330105 0x2040388a770faa 0x60607187a48257) (w 0x25a0cbc7a5009d 0x440af41a98eba 0x44c02d88408023 0x44e0408071088a)) (q (w 0x6ae42085dd00b5 0x7161d9842d04c9 0x1cac0468c3711e1 0x12ec26286ef094a) (w 0x1e0402788d3046e 0x402d8779111a 0x12ec24f8902838f 0x71c00d804f046e))) (q (q (w 0x20409580710226 0x44c08387888227 0x1c411841078256 0x2040d581070227) (w 0x127c00841c78256 0x71c0e7c0f7039b 0x4ac0d5801b009e 0x35442e841c78102)) (q (w 0x6ac0388107038e 0x6a2083c0810256 0x22e40c7802f11ce 0x5ec307856f02f6) (w 0x6ac08380971172 0x20604080710256 0x13a083c3330601 0x48a095c01b039e)))) (q (q (q (w 0x1c451241238102 0x1e20d4c0811142 0x6a44698579005e 0x1e843cd8123031e) (w 0xeda017c0710102 0x2e5203cc4c70992 0x2060b3802f166a 0x361a091c6690df5)) (q (w 0x23743a541a997b6 0x22421d41c78ef2 0xbc03881a883b7 0x774401811283bb) (w 0x1e3c14187948227 0x1c40ee87930f1a 0x2a84186808283bf 0x44c07b81df188e))) (q (q (w 0x200c0ee81ef009e 0x28a041c0710a0e 0x6a453a805b11ba 0x20e038802f0106) (w 0x7d40878293016d 0x20c00d88410262 0xbc0388a750352 0x1e8c2bc88aa8107)) (q (w 0x13c07b81551312 0x20143c1802f0036 0x20c3b680710f42 0x20e64087a2805f) (w 0x5c2017c081005d 0x132c0b3819513d2 0x1e8404187a88103 0x35040ad40838f06))))))))) (q (q (q (q (q (q (q (q (w 0x2643ae87f28227 0xbc27041558bbe 0x27e04f877682e3 0x13a036c5df00d9) (w 0x1f4c0b841dd8d3e 0x78e25d85f083bf 0x11640f080490efd 0x1fac3c988010b06)) (q (w 0x152c3e9802f0fc2 0x10440a8872c83d3 0x66c02741eb8002 0x27f461686f08337) (w 0xf9c0cd815103d6 0x1e2c2dd85830172 0x1f4c01785df0f2a 0xd720cdc1df03d2))) (q (q (w 0x1174208898b08de 0x14402781510366 0x17ca028c001061a 0x1443c08c0506a6) (w 0xf9c2ad85610ac6 0x14140f4819b0096 0x77c3e9802f0bbe 0x1f5c449845880a3)) (q (w 0x44a028c0510f12 0x42a089c7d30bbe 0xbc02887d30bbe 0x1440aa81128217) (w 0xa4c04f4155805e 0x42c0aa815b0337 0x14408987d30bbe 0x199436e4051805e)))) (q (q (q (w 0x1c7c623410b8df2 0xc5433287950f02 0x1e02089c6650dce 0x11bc3818127187a) (w 0x14440087950226 0x44c57d81708227 0x5c2089c7d3005e 0x7da0aac1130c0a)) (q (w 0x6443bf41718996 0x26220c8c7930dca 0x9c42cb856303c6 0xf5c38086c106a2) (w 0xd4c21881910cca 0x14408986050f26 0x9c41fa82748323 0x77e2dd8a430712))) (q (q (w 0x77c332846f0579 0x644028802f0bbe 0x181408a41df8226 0x644028811303be) (w 0x1fe46ab88d080a3 0x1b208ac5df0f26 0xc34055406d8c0a 0x1b40aa8af7022a)) (q (w 0xbc0898051022a 0x144668815a80a3 0x13a036c02f0bbe 0x1cec3b68113883e) (w 0xf9c37980771722 0x1e0c0928127161e 0xbc0368d6f15c6 0x25343b6411580a2))))) (q (q (q (q (w 0x4541f3856103fe 0x35bc66887830a0a 0x146017805100da 0x1fb2036c493009d) (w 0x42c3e641158bb2 0x200408a815a8217 0x3dc0cb4115805e 0x1efc45b415581c6)) (q (w 0x2cc3b941919002 0x1e541988190832f 0x22b41d54115822a 0x210c0ad41919056) (w 0xeaa0f1c02f03bf 0x125c04583b1113e 0xcf445e81b483d3 0x12ec20c8242836b))) (q (q (w 0x57a0f5c237108a 0x14408a878102aa 0x2c8c3a18212822b 0x33400241ef8862) (w 0x18443b0400581f6 0x56c00282a9064a 0x1dac3c988430f12 0x142658108800b)) (q (w 0x186c03a850307da 0x45401786c90f4a 0x4943b5879300a2 0x1e2469b8010800b) (w 0x2b92066c04f01ee 0x56c67381090996 0x4540928005019a 0x1dac01787931086)))) (q (q (q (w 0x1440c0815f000b 0x8d43b5800503ba 0x1601781151086 0x2c3c230808d0e59) (w 0x350409280011316 0x3363c585830172 0x1dc24b8b290825 0x38c44f894902c2)) (q (w 0x3343b581dd02be 0x1440028d2d1a82 0x16e400f40cd805e 0x1f2409d40fb8e0e) (w 0x413f82af0213 0x5c42378168822b 0x13c0f587d7192a 0x34ec2bd87fb022a))) (q (q (w 0x14401788010fda 0x232c04f4115800a 0x45414980aa813f 0x1a6209dcd57019a) (w 0x262c5878461011a 0x9fc084408d8002 0x4943bf81dd0002 0x2642c180b9011a)) (q (w 0x1dc587408d8fd6 0x1fdc25d80fa8213 0x415781511016 0x7ac44940fb87ce) (w 0x1a7c143841e82c3 0x13c0b0845882d3 0x2341a9862901f6 0x14400280cd022a)))))) (q (q (q (q (q (w 0x43435c40fb805e 0x1b2086c435085a 0x6dc11b8461170e 0x4341218c8b0976) (w 0x41f3804b0f9a 0x23407d80b90b06 0x66c0178051000a 0x454002802f011a)) (q (w 0x9d2036c051019a 0x21fc32b8b471926 0xbc1f38431192a 0x1b40288115019a) (w 0x1b404f809880db 0x4541a98005005e 0x14017813b019a 0x192c00f872e800b))) (q (q (w 0xf9c00088231746 0x13a00fc029161e 0x20ac34b880b18d6 0x86c092801f1292) (w 0x14401483e7161e 0x21ea036c02f000a 0x1b4014821b003e 0x1460028051005e)) (q (w 0x257c0288d6f1449 0x31b2002c02f000a 0x25ba028c38f07ae 0x5ec4e5406d82ea) (w 0x2002046c00503c6 0xaa204cc7930c12 0x2345ca89431a3e 0x140bb817303c6)))) (q (q (q (w 0x10d463b80b8811b 0x63c6a4897f0b06 0x8a40fd40398072 0x60c2bd880d1076) (w 0xe401f84cb00a2 0x14017817b011a 0x7c415821a8073 0x78c3e988050052)) (q (w 0xe4002802f031e 0x14646887a8803f 0x145ca8081003d 0x160c07284be803f) (w 0xe43cf801f15c6 0x92a002c02f000a 0x1724301401f851e 0xe6053822c805f))) (q (q (w 0x62046cac102b5 0x5340ad4019874a 0x116c3128024813f 0x29e0058d50804b) (w 0x1d44de84cd076d 0x23ac27340cd88b6 0x187207dc39d02c6 0x43612b89870342)) (q (w 0x4561ce884b0a35 0x494587887d021a 0x58c0af807700f6 0x2e42f1812d0036) (w 0xc5a09dc7d306f2 0x740dc82d30cfe 0x4a4104874915d6 0x127c25082b9188e))))) (q (q (q (q (w 0x3ec26e804f1a6e 0x1dc0928b0f0016 0x6c1bf816302be 0x4ec1bc80b9025a) (w 0x1daa00ec5e3033e 0x6c02785e10a9e 0x64c030401d803a 0x252030c323140e)) (q (w 0x740518ced06f2 0x65a051c0e3124a 0x57c09386ef039a 0x1dfc3b5804f1082) (w 0x28e00e80a300b6 0x1bbc030853b16cd 0x186051876b1b26 0x27c207dc5c70bf9))) (q (q (w 0x184096c0770876 0x28c19180fb06f2 0x38c49280eb003a 0x1bbc5a284b480c3) (w 0x49409383a708aa 0xde40b1815f025a 0x18600e876b00c2 0x1b0427b86210875)) (q (w 0x183c104812b0aa6 0x29a458783d90016 0x1a7c03b807b024a 0x13c00e8061083e) (w 0x1e4a051c0b91082 0x21041bc80a3039a 0x28e030804f01ee 0x35443e781c9149d)))) (q (q (q (w 0xa4458783d90d2a 0x1dc03f812514d2 0x2e439a841f0d3e 0x74030850f06f2) (w 0x452095c0a3009e 0x4340928b0f14ea 0x107c34f807700f6 0x2e4420804f00c2)) (q (w 0x4ac3c4410d86f2 0x28e00d80a3021a 0x377c2a98219177d 0x119442f410d8412) (w 0x4a4093810d001a 0x13dc434410d87b2 0x94421d855308aa 0x4341cd86af0f1a))) (q (q (w 0x4945348b0f07b2 0x1dc022807f00f6 0x3dc2f4816302be 0x2e402180610a1e) (w 0x135c00e80a306f2 0x1861bc88d2803b 0x13c0f5801d0ef2 0x43608980a38efe)) (q (w 0x2a088c1cb0221 0x2c3a089c01d00c2 0x43403b81131a1e 0x28e02780a301ee) (w 0xbec04d80c90d15 0xde4473409b8ee6 0x13c20f809a8193 0x10c4091410d8146))))))) (q (q (q (q (q (q (w 0xde447088d31336 0x32404d80f7141e 0x434051804f003a 0x13c051809b02d2) (w 0x74030878c8137 0x53c22582028147 0x28c1f381eb0f12 0x26c3c9804f0002)) (q (w 0x28e49c85be8137 0x17204dc01b0135 0x54a02ec5350a82 0x3261c58859112a) (w 0x31602080c50309 0x64c06e80c90239 0x32628086370c72 0x31606480c50c71))) (q (q (w 0x322c01389f90145 0xcb400b81b70ffe 0x2e4470857d07ce 0x741bc80278002) (w 0x195440788248147 0x141c1bc85108193 0x28e04d80a30192 0xde43e2832d11c1)) (q (w 0x44e00e80a3021b 0x3468d82b7185d 0x14cc12488d30ce6 0x44c051801d06f2) (w 0xc081400d8136 0x26e006806f003b 0x153a051c8e10c16 0x21c43741038bd2)))) (q (q (q (w 0xe740b789571b16 0x1e241c881790d5e 0x40c1f3806f0232 0x44e03780030cde) (w 0x13408ac0870ffd 0x15f400b87d10d22 0x449b81130233 0x28e05180b9001a)) (q (w 0x54a089c0e70019 0x1cb406a8c230a7e 0x4760068167077e 0x23f401580210241) (w 0x21bc08e40218a4e 0x198c5a28021077e 0xc8c000800d02ce 0x2e4408a886e8043))) (q (q (w 0x8428383e702de 0x3fc1c881790d5e 0x8600681130f12 0x34010811911c1) (w 0x261c00080a30172 0x2832010c00d02ce 0x262c4f3818b0182 0x2d1409783b302de)) (q (w 0xae5c383e702ce 0x239a010c3790041 0x279a051c8d30012 0x30621a81410a32) (w 0x2e4435b81250151 0x6340608cfb00e6 0x19bc07b83e7065a 0x28c05c806f0006))))) (q (q (q (q (w 0xde4010800d01ce 0x35429f80b08153 0x10d44d78c7f0e5a 0x2c615384410002) (w 0x5e435780ff02ce 0x2a43c483910042 0x59c43140a9801a 0x84073c00d01ab)) (q (w 0x6dc47e40218152 0x122c21d83ad010e 0x129425a844708aa 0x256c1cc40a98002) (w 0xd40528b8f028e 0x2600487ce814b 0x26c053c60f014d 0x4340108379012a))) (q (q (w 0x17a419340958042 0x21c20688fc8137 0x31628080c4821b 0xeac4b2810d069d) (w 0x22033c06707ca 0x2e4001866f0136 0x26e006806f014e 0xeaa02ec50100b9)) (q (w 0x17428081491626 0xde404d80950042 0xf64559810c812b 0x2d1421d879502de) (w 0x26e3c680a9099a 0x3743b3886102ad 0x105c41580a1095a 0xefc63f8087014a)))) (q (q (q (w 0x1e341bf809b10de 0x1bc07b85e902ce 0xe4401080030cde 0x1e240bc86af01fe) (w 0x2543c7800d012a 0x3fc1c881670162 0x343c481790d5e 0x314033409b812a)) (q (w 0x1abc010809b0a02 0x1e241c880ff02f2 0x19e1bc8095001a 0x19bc2f48a751215) (w 0xde4006806f0006 0x3b40a284ee812b 0x2cd412b8a128137 0x340b380950136))) (q (q (w 0x19c07380670042 0x2e00587ce801b 0x27a010ccd50a9d 0x3441d80a70a06) (w 0x9c462e82fe80cf 0x1a4a04acb6303a2 0xc042409b9076 0x2860f5804e813f)) (q (w 0x341bc880d0d25 0x2a60848162814b 0x3f2058c12502aa 0x203401040c5835e) (w 0x16c04240dd801a 0x29406e80e7801a 0x2960068379101a 0xabc02781eb0131)))))) (q (q (q (q (q (w 0xb6430681250086 0x266306833502aa 0x57c052860d02a9 0xde405c80670132) (w 0x28204cc0a5001a 0x2643b9877f00b6 0x19c052860d0086 0x296006809f0133)) (q (w 0x241204fc00d013d 0x3dc0ac81d1020e 0xaea06ec0030cde 0xde440640fd845e) (w 0x1b5a052c00d014a 0x341bc80b9125e 0x1bc001866f01ee 0x3fe05283350132))) (q (q (w 0x41e04c82f30149 0xf0a086c00d0dad 0xbd44ab83ab1046 0x59403b88150227) (w 0x19bc07b800d020e 0x183407f806f0006 0x19e0338099014a 0xde405c814d064d)) (q (w 0x26600685030016 0xde4052c5050659 0x13a07fc00d0132 0x41e07180f703d2) (w 0x3fc08381250151 0x193a054c0670132 0x2a40af411588b6 0x19c04c80ff020e)))) (q (q (q (w 0x1ddc2c180208133 0x1ddc2c180e70172 0x341bc80b90132 0x2c1bc83d48043) (w 0x84001800d17a2 0x27e04f80208133 0x5044f383cd14f9 0xc04f804d086a)) (q (w 0x3403380210132 0xf3401a83c2809b 0x10d40a08415015a 0x59c2ab86b9054e) (w 0x3f417c40358006 0xa140dc850b0376 0x3140d682b303ce 0x744079830105fe))) (q (q (w 0x1dc03f807d006a 0x19bc07b8bd102ca 0x25201ac06f0006 0x2e410480dd137e) (w 0x2f440b3800b06f2 0x1bc001866f01ee 0x37405c407d8f9a 0xc5e8806f06f2)) (q (w 0x34010804d0f9a 0xae403d8034812b 0x2e42c182d902ca 0x1f42a5809506f2) (w 0x1bc07b804d0f9a 0x3401080030cde 0x3dc45b402180ce 0x38c3d28035809e))))) (q (q (q (q (w 0x1b5c49788b6809b 0xcd402680b9001a 0x45401a404d8c1a 0xde4026815f0c1a) (w 0x272c01040358042 0xcd4497810c809b 0xc33780f70042 0x2e4026803500de)) (q (w 0x17d4089404f86f2 0x3dc027808b0c1a 0xd4001866f00de 0x19c01080a7009a) (w 0xb4419b4021801a 0x74403f830105fe 0x340464035808a 0x160c6d340458042))) (q (q (w 0x84006878b008a 0x1366dd82ae808b 0x1daa027c7d30089 0x13e010804f02aa) (w 0x265a033c6710659 0x1f61d583b10c3e 0xd60af803502c5 0x13c3c580b9014a)) (q (w 0x843b583791582 0x744033404f801a 0x18a456083790172 0x343c5878f0a56) (w 0x843b580430f26 0x1fe0228a75008a 0x18a40a0852900cd 0x1abc3b580b903a2)))) (q (q (q (w 0x1e2c027817906f2 0x1143c4800d1582 0x11453a807f0042 0x8446f89868043) (w 0xa24027c76b008b 0x33541bc851480cf 0xdec075407f801a 0x114059805b0406)) (q (w 0x57a046c0210002 0x1a2a04ac07f0162 0xf9c04680950166 0x1fe03f80670042) (w 0x82046c3e70119 0x49c4f5409588ca 0x1834046815f012a 0x9d2033c07f00ce))) (q (q (w 0x2b2c1e6808f052e 0x86c4f382431346 0x1fe2188001192a 0x82033c02100ce) (w 0x1522033c067126e 0x23604a802104ae 0x140c0a68a7511e5 0x364a006c00d00ce)) (q (w 0x13c02286ef13e2 0x68c21881d3011a 0x341bc80b9130e 0x261c0d18a130042) (w 0x34113843103a6 0x14144b2400d8042 0x2c3c019808908c2 0x8600083e71316)))))))) (q (q (q (q (q (q (w 0x15b2019c4730b65 0x17a426b4045801a 0x284390404f87be 0x3431d871c80cf) (w 0x2e030800a8113 0x23638c858310c9 0x7ac390408f801a 0x6c0648066812b)) (q (w 0x7b40068089011e 0x13c0ad800b001a 0x2e0068715008a 0x1c2a022c419003d) (w 0x2fa005c00d0016 0x29ac348404f88ba 0x226021869280cf 0x1a4a047cd7d02b5))) (q (q (w 0x4101409994ea 0x2a44391409f87ce 0x34386871d0e32 0x1fc00540a187be) (w 0x34047407f8142 0x1fe03f8a7507be 0x23e1f3814f013d 0x2e2052c2150171)) (q (w 0x91c11040a783b2 0x2b6123837c8153 0x2032058c26d0171 0x91c47040bf848e) (w 0x37640b80b8818b 0x2e2073c2470ce5 0x98c05c40f391d2 0x3fe123832c81fb)))) (q (q (q (w 0xeba083c2470a21 0x54405c410d848e 0x466123899a822b 0x12a08ec2470c79) (w 0x91c137404b848e 0x28e12380a28243 0x9a091c1430171 0x91c02e4027848e)) (q (w 0x19e03380b880bb 0x2e2094ca630171 0xc33740b983b6 0x4b62f4840a8257) (w 0x4b209dc57b0256 0x2c096c12b001a 0x3fa046c00d011a 0x31c41240c18182))) (q (q (w 0x30438e40c781fe 0x1c8c298857d00e6 0x1c546d3800b0e42 0x306006808d17f2) (w 0x31c1f3816f1689 0x2340348bf8818f 0x2c09585e9001a 0x1c74299814080d3)) (q (w 0x304034857d00e6 0x1c546d3808d0016 0x28c1ca4069801a 0x4ac2f4800d00d2) (w 0x2a034cda70016 0xc2005c06900de 0x1ce25080698036 0xf9c0a7844b013d))))) (q (q (q (q (w 0x221c3b3408d8016 0x1c6c38e809f8036 0x1c8c0d4808d001a 0x1fc005808d001a) (w 0x3fe00d80368183 0x282060c12d0181 0x2e005807f01aa 0x2a03fc1cb08a5)) (q (w 0x18438d400b811a 0x2e00580c1001a 0x2ac3bb84d30ed5 0x34005870a80c3) (w 0xd4c09d83848017 0x2c387870d0e46 0x2c00280d2801b 0x846458d84811b))) (q (q (w 0x2340c3818f086a 0x1438787150002 0x1438e87230016 0x1c64549800d0016) (w 0x142006c00b000a 0x2c3c187a315c6 0xa4c391402187be 0x14387870d00a3)) (q (w 0x1ad438c408d8016 0x284431871c8143 0x34046856d02ce 0x1c3a006c00b000a) (w 0x34390408d8186 0x224006c00b000a 0x1c642bd871c8113 0x75c55880588143)))) (q (q (q (w 0x30628280ab87ce 0x30e38e87270e45 0xc2069c1690061 0x4b607180f70f4a) (w 0x4ee0188dbb023d 0x304108812d009a 0x2bb4409404d8112 0x282014c79f0052)) (q (w 0x2246a48ae302f6 0x2e52050c04d0016 0x13405080818102 0xcfc03e404d8016) (w 0xf7407e85968143 0x29f207ec569084e 0x156c41783ab169a 0x124a0a0c50507ce))) (q (q (w 0x113c2b081b3170e 0x45600083e7022a 0x13407e882f0756 0x3f40a08505001a) (w 0x224025800d009a 0xe9c50a404b8a0a 0x22040898a7d04d2 0x2d5c30040898116)) (q (w 0x2220a1c98d01f6 0x134025808b0142 0x3940c7400d801a 0x2c056800c8097) (w 0x12602481e0801b 0x13600580710e19 0x1c8438a849f00d5 0x2264026860d0062)))))) (q (q (q (w 0x6c005800d00e2 0x4a40b8404d801a 0x34047806b87ce 0xac641404d809a) (w 0x1c540ad813f0057 0x1ff402688991622 0x226005800d00e2 0x34044806b1729)) (q (w 0x175a026c04d0016 0x4ac24f806b923e 0x1f1c44c8715011a 0x14439040898e42) (w 0x59c568818880a3 0x199416e86a48117 0x22402881670116 0x34038870d0e1e))) (q (q (w 0x13602680518016 0x1c402688990ea1 0x21b2026c00b001a 0x2c04b408987ce) (w 0x2fe4028804c8117 0x136005800d00e2 0x14602188970f1d 0x3402680c90155)) (q (w 0x1c3404b816880e3 0x2a42af408d8016 0x2c4204bc00107ce 0x146438b40a18056) (w 0x4a4058805912ae 0x1c42bb83e70abe 0x15dc04b800d009a 0x1c6006804d0192)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139),(1,1761313),(2,136352328269855),(3,123158188228641),(4,128657893703713),(5,1581242),(6,129208052826167),(7,657604719695413264),(8,35666890743346458418995222),(9,117570212826463366564462609),(10,309517350985362219609727647761),(11,16107331696),(12,127008023060594),(13,1892567),(14,67077591719969),(15,1121528813870252146),(16,1080990366888886327),(17,9150395788766475239538),(18,1121523315909517426),(19,594281041185772047189569437727),(20,39050737805795386254364596030602141743),(21,8671010169313251450913),(22,14429413491),(23,1121523862712033394),(24,1753174),(25,995412629731557490),(26,2393606614691834101841524385112086),(27,117655932354590),(28,272377034186566954412201467918),(29,4766938221730504733202942062174230),(30,105563586265121),(31,123707944304673),(32,1728663),(33,16711630971),(34,1121528813869482065),(35,8633630217082751082527),(36,170161456520144529632563518984795290189856),(37,1085490668383879201),(38,136355213951031),(39,14429659283),(40,9187559514880426328111),(41,309522188754847181956343857184),(42,136904366006386),(43,274842335795276693636498268182),(44,129207381868678),(45,14429339702),(46,8892389116447518769199),(47,9187564043222757023858),(48,1080990366889304118),(49,132506655137991),(50,170161456520144529632563518983695174467606),(51,72544072590533593691717678),(52,1892438),(53,74957865459660830397628446),(54,304928395736612480356565921492215864049697),(55,442401),(56,8670888551233597890615),(57,127000103297049),(58,120960708722802),(60,1040455223813529714),(62,14430142668),(63,752148970218078230),(64,15101067297),(65,8855491103258988953664),(66,126458199490670),(68,1058463570512199795),(69,123157785034785),(70,8670978623220440580151),(71,1058472921126092956),(73,132506923622625),(74,9150643459804522348574),(75,1062978717159358511),(76,1053968769125040183),(77,8855491124149709914167),(78,1053968764561678383),(79,1040400240983498782),(80,8671010169315600261153),(81,1053965465556475937),(82,129204227498030),(83,127004801294382),(85,16108052706),(86,12886425647),(87,1080992563899260956),(88,11476787246),(89,15100780598),(90,1053911040200663070),(91,131957099823215),(92,127007821275182),(93,1080990362594361391),(94,1080992568462540887),(95,131956831281199),(96,131957167800435),(97,8854729921795111256094),(98,131957099716655),(99,39050758073361497605103886077576757295),(100,1121528814138876019),(101,75264524642021446139691040),(102,1040449721959923826),(103,594267438519785069531676008473),(104,12886147105),(105,1058463563867488287),(106,16175079457),(107,64987621918987124745617555),(108,8855446040868127424544),(109,74960484928817004808503326),(110,112713499025454),(111,8255332406),(112,9731956782),(114,16174424110),(115,9187564045425672339503),(117,14362542103),(118,1121520015226642546),(119,1080992561818943542),(120,131954281152545),(121,129206374768686),(124,3579060195906518507549),(125,136903493353586),(126,132506923409454),(127,127001781190686),(128,4169256924873861890073),(129,517974436126089271),(131,9187564044875917443119),(132,15771844623),(133,8892366527523834789912),(134,127008761372719),(135,1117024664687673455),(136,50477006918473953361453087),(137,71032878368515853334462578),(138,1058470171676155950),(139,136904701649097),(140,8633724805868461219855),(141,38385231208569668986412974146278850592),(142,62679612252190),(143,8670663316818551373855),(144,8855473106449846763567),(145,1080944184515231790),(148,127007150104622),(149,704545),(150,62675854024727),(152,8855491099956159103034),(153,16644890743),(157,8670933515202464047126),(158,8321769497),(160,75264524660126564761567347),(161,616566984871585753010983624736),(165,8892253929284061888543),(166,126459005321335),(167,127008694313162),(173,8188248174),(174,128650780196894),(177,17594266599438),(180,1058393744879124511),(181,1040361752640086042),(183,127007150645393),(190,126451823632439),(191,75264118786715991558070319),(199,123158188392481),(200,968390481808597134),(202,15100780697),(204,292766964819157017),(206,128655411011707),(211,1080992560879165463),(212,132506856513761),(213,136347562991730),(216,91819019944070),(217,94018043199622),(218,8338919228693258748018),(219,124804368777350),(222,92918531571846),(223,95117554827398),(224,99515601338502),(225,126997284249623),(226,16175128777),(227,1080992561147600950),(230,36574359911840922747527190),(231,36574359911840924291039263),(234,544971292731113504),(239,136354877882478),(240,562985691509030944),(245,1058412439395819552),(247,9150670556728431222926),(250,67078129041473),(261,132506922918030),(262,123709823361177),(263,15704932475),(265,132506252296334),(269,15772287118),(273,1035894991886934046),(274,128657893843040),(294,14351832620417824284678),(299,15101075601),(300,131957099773982),(304,36272091640008665385730100),(307,11879637135),(313,563009333223759931),(317,272377034186562443665748516881),(321,563016481593237611),(323,15770804239),(326,2271877482961575959455378239143952),(347,9187564043226246914162),(352,15704957051),(354,102816350888050),(355,102262299803703),(368,43525941701087573657960479),(373,98968060395688),(375,8633940996796946661425),(378,15772229774),(379,128653062004760),(382,1058456975187476648),(416,123158188458017),(419,132505580740743),(434,1053968765031506022),(441,69820004526785198222139414),(450,35738154893344),(451,35738154827808),(452,35737886392352),(463,9187563984394925236271),(464,8275470735617399828472747763425309),(465,1080987068757049377),(474,1053968764830138415),(491,15100747921),(495,126456320417847),(503,8855301948773285412896),(504,563012083009683516),(526,128650780237934),(527,391843406298734606),(528,67077927714871),(530,1080993112984207494),(533,941305654273114137),(539,129206039568541),(541,127007821275278),(546,128655343665262),(553,391843407506751510),(554,14295916658),(556,562985691509096480),(557,14430134386),(560,14161174642),(567,105565599793213),(574,1080930988697444382),(575,549502384041549871),(576,136904701190297),(588,136355146326136),(593,124259243802738),(594,120956816351346),(607,1085473072976502815),(616,123705796829329),(620,436881601528569878),(626,53332488618016),(628,1121528813870202995),(640,129208120270962),(641,15705358563),(642,15436898419),(643,15705333875),(644,563003285641371677),(674,75264155635162102235725938),(697,544971292731129894),(719,9187564043223227007144),(721,83571139043352),(724,134705409581170),(725,134704335839346),(729,134154512908402),(734,8855121769602073616408),(738,4612235521361185693788),(739,136905641074802),(745,842271545871089778),(760,563017030879117372),(773,15704481907),(784,124259109388402),(785,67077591982135),(786,123709488210034),(792,136352327991353),(793,1121528813870293106),(794,1058473471284658290),(795,124259646742642),(796,124259109585010),(799,69520318880206195565912095),(800,58034195162537549952704534),(804,136905372278937),(806,14315123789751604543522),(809,15089887040847405711394),(810,1121528813870358643),(817,136904701657289),(818,132506251927705),(821,127558852329607),(832,80273610948638),(833,136905372786745),(834,1035908187906162790),(838,14430027890),(840,1080944184179867760),(843,8855446083206707806350),(844,1116972981198831736),(849,73752592509707811467788347),(853,128650578870327),(863,111063224967282),(868,124259243868274),(869,124259243827314),(870,1121530463406276722),(895,8338770570322331451446),(898,1121524415823773900),(914,7718396007),(918,837749804301860922),(919,864771402066083904),(921,75264524655623512339390578),(945,124259243548786),(946,14429511794),(947,68727396507755),(952,134155586953330),(963,14429577351),(968,128107534303346),(989,120958829617266),(990,63229099958319),(1007,117657073311859),(1012,1121528264047370354),(1016,130306490867827),(1019,1116972981198831730),(1027,1080969473349263407),(1032,292764215570325529),(1039,436897547735801887),(1043,126456723071040),(1045,14228791441),(1047,136905372541043),(1049,8855139752660340957216),(1053,131957100691567),(1056,16644751479),(1057,16644882551),(1060,68727396458543),(1061,123708346867854),(1065,132505379938503),(1066,247715573772001294),(1069,1053922586415644795),(1073,16175079584),(1077,508942496047562769),(1079,86322065752122),(1080,80273610948732),(1085,15101231313),(1088,1121528814138695794),(1090,117660630048832),(1091,14362271774),(1092,8634085138373972074527),(1093,14362312823),(1099,67078129066031),(1100,136347428249630),(1101,16643973150),(1104,136352327721024),(1106,8634085138372831223839),(1111,292764214429425678),(1112,69823804902845401987997718),(1113,67078129066091),(1114,114905475416096),(1118,14765670539),(1123,1053928081825734717),(1138,1053965465556877359),(1142,131957301846188),(1144,127007552815239),(1145,1080992568865407094),(1152,4612194960923368349713),(1154,463901001343385614),(1162,126452025417838),(1168,9150639008432972570679),(1172,549502384041812015),(1181,616566985867583820107105140768),(1182,806209208243904534),(1183,508942495779250208),(1186,47152719159931460846477344),(1188,16174973137),(1195,15772205198),(1198,463901001410535438),(1201,58033752395643783844462623),(1211,8265006116424280752161),(1212,15704481846),(1213,67078128984111),(1215,1053968771675185248),(1219,1843360),(1221,15772303514),(1233,15101305032),(1237,1080992565912526906),(1243,118211594076295),(1246,14094540954),(1252,15101198536),(1261,8486186851289478258712),(1263,508960090112655377),(1271,648548036309671951),(1274,562985691509047322),(1284,1121528813870252208),(1287,265729972281516054),(1289,85772108693537),(1290,1121528812595151024),(1294,1085496168627699915),(1297,15101214925),(1303,80274080784438),(1309,136905574195431),(1317,14430126215),(1318,13960298631),(1320,132506252296327),(1321,118211594502279),(1331,8633553655887474974734),(1338,15704998011),(1339,1117015865776078881),(1341,1121528814071611596),(1344,391843957598208031),(1345,115462278439051),(1346,9003002017000365203609),(1347,15772434602),(1349,558494184697487386),(1350,129207717503186),(1351,391843957598109727),(1353,136352327213086),(1369,1022385842474016842),(1370,1085496168627699916),(1372,14430060691),(1376,126456320417850),(1383,9187564044875917402320),(1399,127008760782983),(1400,594278925786980179519918694433),(1409,72544072581561033482879120),(1415,15771844750),(1416,123158188490785),(1417,132506923581645),(1426,1121528813870399654),(1434,15100805277),(1435,1085496168560591049),(1442,14832697501),(1461,4612194960922563051549),(1471,1080990361922691111),(1480,111064097464474),(1482,12886179873),(1487,124806650757288),(1507,118211594092690),(1512,15436791927),(1515,136905372278929),(1518,436884901741330463),(1525,120960373448861),(1526,8854729915197034840089),(1539,562982392370028573),(1541,1121508470824566965),(1544,4612194984015327404061),(1550,1085496717980688557),(1551,127001244287006),(1552,127001982623774),(1557,85214298890254),(1560,136905573703833),(1562,128658296397871),(1564,4058499894839288782865),(1567,128655343706227),(1577,1035926881885814886),(1586,292759816382890001),(1587,136905372786872),(1594,4464621008333423632416),(1599,127007552839815),(1605,15772287111),(1613,75264524655622965134262480),(1630,131957099815024),(1642,15436013683),(1648,128655343706142),(1656,15704481822),(1681,117655999504470),(1693,128658296504431),(1696,1053968769125048378),(1708,4464621008332886638617),(1716,1035933474257379361),(1719,1053968769527701568),(1724,864776896872423488),(1726,128658296397854),(1729,132506922918027),(1739,1085496716772851885),(1750,127008023118029),(1754,1531950),(1766,1121528813870252205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4a402c80b10d2d 0x1c41f0855f01e6 0x23b46d640a9801a 0x3405480b18fe2) (w 0x34058809700e2 0x1c41f084e900e2 0x132038c00d009a 0x167a028c5e300a2)) (q (w 0x25e6338481063a 0x47c603812f0de5 0x1e0c3d4870f0572 0xf9c09481bf0016) (w 0x2a6000800d00e2 0x3dc09784d90e05 0x2c61398723023e 0x2c43eb83530be1))) (q (q (w 0xc425d80a9011a 0x158c00d81bf00b2 0x41f3855f0252 0x2940268043001a) (w 0x15f4081408d80e2 0x40a052c00b0f46 0x14400d8031004e 0x294061800d011a)) (q (w 0x234028801b0062 0x3402680c9001a 0x4a405081be804f 0x2c42028c3e70002) (w 0x10c005818f018e 0x14404582b90bc6 0x340388027009a 0x2b409440278016)))) (q (q (q (w 0x2c1f3814f00b2 0x7d2013c00d004e 0x140405540518bd2 0x22e006802700e3) (w 0x171c1d583cb003d 0x14cc36686351626 0x13401385010116 0x178c479400d801a)) (q (w 0x1e82013c00d187e 0x1e82026c7a31166 0x192045c7a30af2 0x19a032c5790fb6) (w 0x69c0328001002e 0x141c61f801b0062 0x22c4d580b7004e 0x9e005800d058e))) (q (q (w 0xf40bb84d10d85 0xe8a032c1670e46 0x204033c0090af2 0x9c163808b8016) (w 0x3140ad4027801a 0x3461f8027011b 0x3409840278bc6 0x296002870c8143)) (q (w 0x28600580a10086 0x2b02052c00b0149 0x28605085e900d2 0x1a2054c00b0159) (w 0x3447940b18bd2 0x338400580051132 0x30e0058005001a 0x1444c800d0099))))) (q (q (q (q (w 0x46c3e7404d8016 0x56c0878579061a 0x1444c800d009a 0x1c72026c0c30016) (w 0x136026800b000a 0x2c00288991165 0x1c74006804d0012 0x14670800b000a)) (q (w 0x72026c00d0016 0x14387406780ce 0x3404140c38016 0x6c44240838016) (w 0x8600580210106 0x171c26684551509 0x26a063c0b90107 0x56a04dc00d14ea))) (q (q (w 0x3ce0068a75016e 0x3ca081c00d0889 0x43e050802108b2 0x3ee07080fb0875) (w 0xc0c07d82ef03c1 0x40c2bc800b021e 0x134010809b01e6 0x3ee00680270142)) (q (w 0x23c406383db1605 0x1a440578129014e 0x5c00080f90246 0x134013801b0062) (w 0x3ec08180a10136 0x33c3704027801a 0x3cc0108027009b 0x9e07d871d01f6)))) (q (q (q (w 0x17a4018801b0135 0x6c0be4027804e 0x2f43b3809b8062 0x9c3e887cf0fae) (w 0x262013c00d0142 0x2660068027018a 0x29d404c80b102b5 0x9e0068027018a)) (q (w 0x19a041c0830875 0x9c0068a750016 0x65450780ae804f 0x15e40cc86de80cf) (w 0x2dc02680b706a6 0x6c01881a700ce 0x8412c81031076 0x8600680a1004e))) (q (q (w 0x28401085e90135 0x3453a801d0043 0x7600680210116 0x34ea010c3df0205) (w 0x35040058d6f08b2 0x1f6c0244027801a 0x4c3264049986a 0x13614081e08027)) (q (w 0x27d2009c2f10025 0x4c18080f5049a 0x1f6435c804d0c9a 0xae4024857f0e72) (w 0x9c6be8309060a 0x35bc6a0801d01ca 0x29d41ef8d3b0016 0x4e010800d186a)))))) (q (q (q (q (q (w 0x844bf857f1ad1 0x3400580130012 0x2406a80128013 0x252464d4009803a) (w 0x2c0028d7c8027 0x4a010c00d0042 0x140c00e86c900aa 0x26010800d0012)) (q (w 0x8600480b10205 0x12a013cacf09d5 0x1439140498146 0x1406d404d8016) (w 0x30c052804d0016 0x740068049009b 0x132024c00b0042 0x12600e804901aa))) (q (q (w 0x2c92026c4090965 0x3dc28382b900fe 0x19e00d80310e1e 0x129203fc0a70cd5) (w 0x439781c5168a 0x1e6c07b80670c82 0x3400587830e1e 0x14cc03f801b0062)) (q (w 0x19e004801d0092 0x2ad4026c4570099 0x21bc396814b14f6 0x147c00d80310002) (w 0x3428386550a66 0x1c34004801d0092 0x141c0888b248117 0x13602689488133)))) (q (q (q (w 0x282450e82670825 0x4bc026409b8a66 0x22c04c80010d02 0x6c01880210c5a) (w 0x1954299851f00fe 0x1242838b250136 0x86006801d0012 0xe12026c4c51275)) (q (w 0x2c010846f0d06 0x19c004801d0092 0x6dc0d88b248043 0x7c319894880cf) (w 0x2400e80490042 0x74005804a803f 0x7e00580ad003e 0x1240068431004d))) (q (q (w 0x2600f801d0012 0x3600580050e16 0x44a00ec00900c1 0x16c1f386ad01ba) (w 0x2c3b6801d1202 0x1e04385877b0ed6 0x534077401d8012 0x243c0801d0a06)) (q (w 0x7407082e0803b 0x1dac3bd870b0f02 0x76004800b0eda 0x16425d88b50435) (w 0x38406c401f87ce 0x4a402c84bb003e 0xc40e3877307ce 0x7e004801d0036))))) (q (q (q (q (w 0x301c3778b450d45 0x171c22a85b30562 0x2c1f74021874e 0x8405c40278012) (w 0x10c3c08353004e 0x7c3b5800b0eda 0x1c2c004800d003a 0x36004806f0012)) (q (w 0x3400e80b3011d 0x10cc4e4401f8012 0x45c3c080150d5a 0x743858005024e) (w 0x1db400680b30dde 0x7c3bc876b0016 0x36004806f0012 0x141408a80fd0281))) (q (q (w 0x1407e882f0756 0x24385800d0016 0x1e043b5876d0286 0x2c385800501fa) (w 0x3200ec009001a 0x1dac005876d0196 0x1c2a00ec01d0012 0x2c00e801f800a)) (q (w 0x1c943bc401d8012 0x4a010c0090eee 0x54092862100b6 0x39435680210f02) (w 0x2c3b6800d000a 0x2428187790ed6 0x16004870b003a 0x1db400680cb003d)))) (q (q (q (w 0x14004876b0016 0x2e4178c0a800b 0x16004806f0009 0x1ea2004c97b0e31) (w 0x56a006c7a11092 0x2a4002401591ca 0x7650e8412800b 0x1200fc63314f5)) (q (w 0xddc00240218656 0x10e2e98004804f 0x12024c1390009 0x4d4002404b826e) (w 0x1866da800480b3 0x1203fc3450009 0x84437408b858a 0x26635f8004811f))) (q (q (w 0x1204dca830009 0x2fac00240a18dfe 0x29e3dd8004814b 0x12054c4370009) (w 0x67400240ad983a 0x860108034800b 0xd6303830d0f51 0x1d8c3658a4b0045)) (q (w 0x18dc45e402388b6 0x1dc422d80230baa 0x181c3d440238d96 0xd601a8920815f) (w 0x2e5412b80ed1425 0x182058c167166a 0x107205bccd50176 0x18405f8cd50182))))))) (q (q (q (q (q (q (w 0x1ea403280068173 0x1b72032c0b70c0a 0x215436e40bd8c92 0x30e4bd87768183) (w 0x422e87870365 0xc44c58a87161e 0x1a12063c505083e 0x360c1a3819101ae)) (q (w 0xac401880e30dba 0x2a3c17f88110d72 0x954127807b0ae6 0x1e7c18680c700ee) (w 0x24542c18b130fd6 0x2e42828cd500c2 0x33540308009004e 0xed466a80610186))) (q (q (w 0x182065ccd500c2 0x3a405e40cf92f6 0x2f5c35c40bd82c6 0x33c62980bd00f6) (w 0x32c0568cd500c2 0x22056c5050172 0xed403080ad19aa 0x1840618cd500c2)) (q (w 0x1e7414640ad99aa 0x24141c181e50456 0x12fc048810912ba 0x6b417f8585004e) (w 0x4ac07b8301056a 0x1bc03081d119aa 0x2f666a80ce8123 0x35a40b681730215)))) (q (q (q (w 0x2f401380cb8f3e 0x18400480ad0172 0x107c69140ad99aa 0x182c08480bd805a) (w 0x35606f80ac819f 0x181406a80cf0e45 0x19942d140d5815a 0x181409e8007007a)) (q (w 0x2b406a8027007b 0xc7400540ad8172 0x141458988110dba 0x2dc3cf8719015a) (w 0x30c4060400b804e 0x93c5898a150b9a 0x56c03082710a0a 0x2dc0568cd50016))) (q (q (w 0x7543f5400b8e32 0x2e013879f0016 0x2c0ad824f018d 0x25ec38c8cd500c2) (w 0x1840618cd500c2 0x335403083b519aa 0x181439180cf0017 0x2c30287810016)) (q (w 0x9c04880ca8017 0x9c01e80090016 0x2740058cd500c2 0x19201eccd500c2) (w 0x2e01e800b004e 0x1dc03d820b0d71 0x25ec00580611856 0x1840048cd500c2))))) (q (q (q (q (w 0x335403080bb19aa 0x348c545872280cb 0x4940328605005a 0x7ac3bf40658016) (w 0x272056c7730123 0x19666a806100ca 0x1dea04ec1c302c5 0x21c205bc0311252)) (q (w 0x2c3c4ab804b077e 0xb43ef80bd00ee 0x182016c6050c16 0xb421040b988fe) (w 0xefc0db40bb80ca 0x4055801712ae 0x1dc03080bb0afa 0x1840468065013a))) (q (q (w 0x5e032802d0bc6 0x5aa016c09d00c9 0xb60168065050e 0x23604b84351b99) (w 0x1b0434c843518fd 0x10d4025800e812f 0x255c10d8b0f077e 0x24845ee400f8002)) (q (w 0x160412788e50f42 0xc407b81630d56 0x1842838107021a 0x19401680170352) (w 0x308405c4017804e 0x1c7400b80650e46 0x25438a402d802e 0x6c04980c90e26)))) (q (q (q (w 0x2d4016801700ca 0x1842f180170e46 0xb613d86ac802f 0x1e04302801b016d) (w 0x12e00b806500c2 0x6c01880c90121 0x1de2048c0930ee6 0xc402580910f7a)) (q (w 0x18403280170036 0x1b9c1eb86c2802f 0x1640b78b908097 0x115c020806c80cb) (w 0x59c5a283ab014a 0xd04588818f0002 0x3c41418a768083 0x141c45280410cc6))) (q (q (w 0x63c03283e707b6 0x2c00b8b11000e 0x1e00b8b1100b2 0x59c59a8017007e) (w 0x222003c007002e 0x16400b80030056 0x1e01380068007 0xc1ed8b370081)) (q (w 0x1c25f843500ca 0xf2001c0171622 0x5c0018b1100b2 0x5c0b38863000e) (w 0x1c8a001c027000e 0x2bc2003c0030c0a 0x1c387812b0bc2 0x2e0308003002e)))))) (q (q (q (q (q (w 0x127c2f08a9300d5 0x63c1a0808d0e42 0x1c5400b812b0016 0x178403080090006) (w 0x1c00180170256 0x178423e80608013 0x1c00180170256 0x5c0b3800910c6)) (q (w 0x13146084003804e 0x1b845b586c4800f 0x26419830b0dce 0x2ae2005c10700c1) (w 0xbdc0ad401787ce 0xf642487228057 0xfe3b982250c45 0x1d2020c97902b5))) (q (q (w 0x82035c00300f2 0x1db43cf80e90bce 0xc030870f0da6 0x2214039801080db) (w 0xc438786d30f36 0x1cc015407581d6 0xae0628031007e 0x3140808cbd03e9)) (q (w 0x1b6203cc5e900c2 0x17a401580790022 0x18400180710062 0x18042e387048057) (w 0x282044c0030bfa 0x207c20c8c7f1566 0x1bbc356806507b2 0x1e04039850913be)))) (q (q (q (w 0x1b3c3bd87730ef2 0xc03880010056 0x2365f686c68057 0x6c07580750056) (w 0x212c358402b80c2 0xefc0b1807700f6 0x16f2048c70f0e5e 0x1842f4807905ee)) (q (w 0x2cc4a2878080f3 0x24403080790ef6 0xac08b89a3014e 0xc4030800100e2) (w 0xae001801b01d6 0x10c400ec0770039 0x3ac387807502c6 0x2462d48a3a80eb))) (q (q (w 0x39c00581f5041e 0x192049c00300c2 0x1ab43778435143a 0x1dcc0398c650a12) (w 0xc42f4888b0d9e 0x58c21a801c80cb 0x19404985810d76 0x39c299801b18ca)) (q (w 0x19a00ec00300c2 0x268c50e80a714a2 0x39c0e285330862 0x196000800300c2) (w 0x7408e888702b9 0x3ac299807500ca 0x18401580e70036 0x4740ad401d8006))))) (q (q (q (q (w 0x1ce22d8a528057 0xc03080290ed9 0x18405480088053 0x97445789da8013) (w 0xbd42178077100e 0x322c03080bf0012 0xc1f38099084a 0x2cc0d240098002)) (q (w 0x10ac3b989870866 0xc464580090d9e 0x10940398bd10052 0xc1f380010132) (w 0x18405f80ab09ee 0x2f44014808d003a 0x26427b842500e6 0x400183e70156))) (q (q (w 0x2600e8061017e 0xc22d8763178d 0x1de442487808053 0x2f44036807900eb) (w 0x2428180290062 0xbf2004c01d00c2 0x26464581c1037a 0x41f388811b2e)) (q (w 0xa400940798006 0x2403c850300aa 0x1db2004c01d0006 0x1e6a00ec00306e6) (w 0x140401d88b100c6 0x16042be87a10f46 0x6c018801d02b6 0x22843d3863100c2)))) (q (q (q (w 0xc3b680e90012 0x76036870f0da6 0x3c04c8aef0fed 0xc280807107ce) (w 0xdcc24c400f8002 0x10400181f50053 0x6c0758c65001e 0x74004863100c2)) (q (w 0x18e00481328077 0x160436f80570ef1 0x6c0758c65001e 0x2403080630076) (w 0x226c01e400f803a 0x24030800f183e 0x1cc3fb400f8006 0xc00083e7002e))) (q (q (w 0x8a01ec0090077 0x24007803d0a06 0x84c3bd403d8006 0x7ac6ac8a2f0ee6) (w 0x4ec367877f0d5a 0x319401883e70132 0xf407580610006 0x7d2031c01d0012)) (q (w 0x18c0208843008e 0x74318803d0062 0xf6004800f1086 0x1ddc36e80e900ad) (w 0x74030803d0b06 0x26dc340401d801e 0xf6000845b002e 0xae001802b00c1)))))))) (q (q (q (q (q (q (w 0x3ac015803d19e1 0x1c640e882ff01c6 0x3c421801d0e16 0xc03080090c62) (w 0x1fb2004c02701a2 0x1cc212400f86ca 0xc00083e7002e 0xc0108060802f)) (q (w 0x116c4de8544803b 0x18e200cc0030032 0x1c201ec62100fe 0x1741d540478006) (w 0x140401e80611626 0x139201ec0470006 0x1a9c44b886b0c26 0x4840b4870f0e46))) (q (q (w 0xc403087e91056 0x106401e801717a2 0x2ac00081b7149a 0x5e1f380030132) (w 0x1c745bf8c390d79 0x20ac40380bf002e 0x6dc526803d0fd2 0xc04c80ab0002)) (q (w 0x1db200bc06107ce 0x1c2c394877504f6 0x1fa441580170d5a 0x404c81b7149a) (w 0x2fc00180ab07ce 0x5e03c803d00c2 0xaa023c03b01a5 0x1c84391849f00a6)))) (q (q (q (w 0x11c3878a930e2a 0xec018803d1086 0xec01880ad002e 0x3dc0104017802e) (w 0x83431f403b8062 0x241eb806102fe 0x1ca43ba802c807b 0x14e22a8a8c808f)) (q (w 0x322c0d981b7150d 0x404c805310f6 0x5e00b800307ce 0x25da029c3d70011) (w 0xf9c5878099010e 0x63c0018b9500b2 0x5e00b8081002e 0x126c1b1841b04c1))) (q (q (w 0x17141f884e5093a 0xc444280f70022 0x1ea46bc86070036 0x1e842f580030f46) (w 0x19a008c6f3002e 0x1d9402780190092 0x139200cc0030012 0xc0088d79008a)) (q (w 0x16400180cc8023 0x18400b800c808b 0x1e6c0088045110a 0xc096801c801b) (w 0x36006879f104e 0x463fa8b6b0df5 0xe2418486530741 0x10641c3835b06be))))) (q (q (q (q (w 0x1c0c20f807711e2 0x4430387e30e9a 0x32f413e80010086 0x56c0308003041e) (w 0x31400d80310bd2 0xfc034401180c2 0x4603080c50022 0x13201fc0030121)) (q (w 0x16041cf86fb118e 0xc4001806100a2 0x2c01f820f0032 0x17a401f820f002a) (w 0x4400580190062 0x20c361401180c2 0xc20f807700f6 0x1aea00ac0610012))) (q (q (w 0x58c03b807b0106 0x2400180150c0e 0x3142f481f500c2 0xc4001812d00c2) (w 0x7a00ac011008a 0xc400a80030296 0x1352008c011008a 0x560da809b07f2)) (q (w 0x1543b2845b10b6 0x3c01d80050006 0x18428180030c4e 0x5402140198022) (w 0x1d9422d804f0946 0x5600180550012 0x30d42818019010a 0x1f200cc01100c2)))) (q (q (q (w 0x140c02a845b137a 0x84007401f8006 0x1f9a010c0610006 0x2f44010801d112e) (w 0x6402c812d003e 0x66008800300c2 0x26f442987911569 0x116c3468015011e)) (q (w 0xc28180550eca 0x140c02a80190026 0x5c001800d0022 0x1dc04189ee801b) (w 0xe4004800300c2 0x9f43c080070dde 0x1de42c087750ef6 0xd8449d400780c2))) (q (q (w 0xa945cf4011898a 0xbc005873300be 0xb400480030a66 0x1db43ba8729000e) (w 0x1e03087790b02 0x16040038bd10081 0x343b9877900b6 0x1e00b800300c2)) (q (w 0x1c8a005c82702b5 0x1c38d871d013e 0x11401b400d802e 0xc6788061023a) (w 0x3439180110dd2 0x5c00387150e1e 0x1c642f3815c801b 0x1c08e870b001a)))))) (q (q (q (q (q (w 0x1e00b800300c2 0x1e9c00d81cf0061 0x32f2006c79b1142 0x7d4008c49918ea) (w 0x314006801b1082 0x210444b400d80c2 0x343bd89790036 0x36003801700c2)) (q (w 0x2a04009c0350931 0x83c158801b0062 0x1e6c0e687a6802b 0x118401980a68033) (w 0x1b0404b843b0116 0x7d2000c0010006 0x6400081cf11ca 0x3dc0b1807700f6))) (q (q (w 0x5400d80311082 0x34003801700c2 0x16040d5815a8003 0x43bc877f12f2) (w 0x1c00b800300c2 0x83c009893c8003 0x3dc00c81f501ee 0xc403a8061186a)) (q (w 0x18428180030046 0x1c0008843002e 0x2264678802a8003 0x1c00080170e16) (w 0x400b88888003 0x5c03080a302b6 0x4095806f0bd2 0x4ac03785e902ba)))) (q (q (q (w 0x5c03080010146 0x1e05787a08003 0x17f404485ab1445 0xadc40383890606) (w 0x18424083d705d6 0x216a006c0030012 0xc03587650092 0x181c4634005800a)) (q (w 0x4463286650096 0x1401880f7070a 0x414030800d0026 0x83c16080010012) (w 0x1600b800712f2 0x3602a862500f9 0xc01d80030a06 0x1400786270002))) (q (q (w 0x46030801712f2 0x32f420f807703dd 0x4c011893f0062 0x1c00285030022) (w 0x4001806112f2 0x1600b8cf1002e 0x7d4003c9630061 0x30d40ef401180c2)) (q (w 0x194062401580c2 0x144023401980c2 0xf5c01880070032 0x1400b8061004a) (w 0x1e00080090006 0x299a00cc0530001 0x6400885810232 0x1c00d80311082))))) (q (q (q (w 0x1e002801700c2 0x1c61a80050015 0x32005c01700c2 0x7401e400d8006) (w 0xc45e8804701ee 0x30d42818001001a 0x6400b8061000e 0x5c00a400b8016)) (q (w 0x1e00280070016 0x184001811d01fd 0x1c08e870b0446 0x160018061000a) (w 0xc00280b10001 0xc0098028800f 0x1bc09585e902b6 0x145ca8665018a))) (q (q (w 0x5c03080010012 0x4ac03780f7000e 0x7442294003800a 0x184107800f0562) (w 0x4ac03780f7002e 0x17a40ad8003000a 0x2e5433280c500de 0x4ac00b80010012)) (q (w 0x3140ae8061000a 0x2e5403785e90cca 0x2403080050256 0x138001002e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h79 h91 h95 h97 h103 h108 h109 h114 h126 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4167 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1025,(R u98 Z1943 98),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z329,Z1196,Z2179,Z3613⟩,⟨(R (R Z563 u79 79) u91 91),(R (R Z1367 u31 31) u155 155),Z2525,Z3959⟩,⟨Z790,Z1617,(R u63 Z2821 63),(R (R Z4049 u91 91) u126 126)⟩⟩,⟨⟨(R u65 Z117 65),Z1070,Z2029,(R u63 Z3233 63)⟩,⟨Z395,Z1225,Z2230,Z3868⟩,⟨(R Z616 u108 108),Z1438,(R (R Z2642 u119 119) u123 123),(R Z3979 u79 79)⟩,⟨Z822,(R u34 Z1715 34),(R Z2934 u185 185),Z4074⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1120 82),Z2056,(R u63 Z3271 63)⟩,⟨(R u65 Z441 65),Z1268,Z2343,Z3916⟩,⟨Z701,Z1478,Z2692,Z4009⟩,⟨(R u82 Z903 82),Z1792,Z2977,Z4119⟩⟩,⟨⟨Z247,(R u95 Z1157 95),(R u109 Z2109 109),Z3491⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),(R Z2456 u176 176),Z3936⟩,⟨(R (R Z748 u31 31) u143 143),Z1516,(R (R Z2752 u119 119) u125 125),Z4029⟩,⟨(R u18 Z973 18),(R u109 Z1886 109),(R u63 Z3030 63),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1038,(R u103 Z1985 103),(R u63 Z3128 63)⟩,⟨(R u103 Z336 103),Z1202,(R Z2195 u171 171),Z3641⟩,⟨Z574,Z1399,(R u34 (R u18 Z2551 18) 34),(R Z3963 u79 79)⟩,⟨Z794,(R (R Z1631 u31 31) u160 160),Z2869,Z4056⟩⟩,⟨⟨(R u65 Z127 65),Z1076,(R u103 Z2041 103),(R u63 Z3238 63)⟩,⟨Z402,Z1229,(R u109 Z2307 109),Z3899⟩,⟨Z630,(R Z1444 u91 91),Z2647,(R Z3983 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2947,(R Z4078 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),Z1133,Z2067,Z3317⟩,⟨(R u65 Z449 65),(R Z1283 u91 91),(R u109 Z2357 109),Z3920⟩,⟨Z714,Z1490,(R Z2699 u114 114),Z4013⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1814 34),Z2995,(R Z4123 u126 126)⟩⟩,⟨⟨Z282,(R u95 Z1163 95),(R u34 Z2122 34),Z3505⟩,⟨Z518,(R u82 Z1332 82),(R Z2461 u176 176),(R Z3940 u79 79)⟩,⟨Z778,Z1529,Z2782,(R Z4033 u126 126)⟩,⟨(R u82 Z997 82),(R u109 (R u103 Z1893 103) 109),(R u63 Z3037 63),Z4155⟩⟩⟩,⟨⟨⟨Z88,Z1048,(R (R u103 Z2006 103) u111 111),Z3184⟩,⟨Z353,Z1214,(R (R Z2218 u108 108) u111 111),Z3756⟩,⟨Z597,Z1404,(R Z2615 u179 179),(R Z3967 u79 79)⟩,⟨Z814,(R u95 Z1637 95),Z2904,Z4062⟩⟩,⟨⟨Z139,(R u82 Z1103 82),(R u103 Z2045 103),(R u63 Z3244 63)⟩,⟨(R u1 Z417 1),Z1235,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3903⟩,⟨Z652,Z1457,Z2673,Z3995⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1777 103),(R (R Z2960 u123 123) u125 125),Z4093⟩⟩,⟨⟨(R u65 Z227 65),Z1141,Z2093,Z3327⟩,⟨Z459,(R u18 Z1290 18),Z2368,Z3924⟩,⟨Z719,Z1503,(R Z2724 u181 181),(R Z4017 u91 91)⟩,⟨Z935,(R u98 Z1837 98),(R (R Z3013 u114 114) u126 126),Z4137⟩⟩,⟨⟨(R Z295 u66 66),Z1182,(R u98 Z2152 98),Z3546⟩,⟨Z525,Z1349,(R (R Z2485 u111 111) u128 128),Z3945⟩,⟨Z782,Z1540,(R (R Z2800 u114 114) u126 126),(R Z4039 u91 91)⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),(R Z3093 u188 188),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1058,Z2011,(R Z3200 u190 190)⟩,⟨Z382,Z1218,(R (R Z2222 u111 111) u123 123),Z3823⟩,⟨Z612,Z1432,Z2623,(R Z3975 u79 79)⟩,⟨Z818,(R Z1658 u128 128),(R (R Z2910 u119 119) u128 128),Z4068⟩⟩,⟨⟨Z176,(R u82 Z1113 82),Z2052,(R u63 Z3267 63)⟩,⟨(R u1 Z426 1),Z1248,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3912⟩,⟨(R u109 Z664 109),(R (R Z1470 u31 31) u157 157),Z2681,Z4005⟩,⟨(R u18 Z890 18),Z1781,Z2965,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1151 u31 31) u151 151),Z2100,Z3375⟩,⟨Z491,(R u82 Z1316 82),(R u63 Z2392 63),Z3931⟩,⟨Z726,Z1510,Z2745,Z4023⟩,⟨Z962,Z1852,(R u63 Z3023 63),Z4141⟩⟩,⟨⟨Z305,Z1189,(R Z2166 u108 108),Z3561⟩,⟨Z542,(R (R Z1362 u31 31) u155 155),Z2499,Z3955⟩,⟨Z786,(R u127 (R u95 Z1588 95) 127),(R u63 Z2808 63),(R Z4045 u91 91)⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1027,(R u98 Z1944 98),(R (R Z3123 u108 108) u128 128)⟩,⟨(R u103 Z330 103),Z1197,Z2183,Z3632⟩,⟨(R (R Z564 u79 79) u91 91),Z1394,(R (R Z2537 u97 97) u114 114),(R Z3960 u126 126)⟩,⟨Z791,Z1623,(R u63 Z2824 63),Z4050⟩⟩,⟨⟨(R u65 Z118 65),Z1071,Z2031,(R u63 Z3234 63)⟩,⟨Z398,Z1226,Z2233,Z3895⟩,⟨(R Z617 u108 108),Z1439,(R Z2643 u119 119),(R (R Z3980 u79 79) u126 126)⟩,⟨Z823,(R u34 (R Z1729 u2 2) 34),(R Z2935 u185 185),Z4075⟩⟩,⟨⟨Z194,(R u82 Z1121 82),Z2057,(R u63 Z3272 63)⟩,⟨(R u65 Z443 65),Z1271,Z2344,(R Z3917 u126 126)⟩,⟨Z702,(R u95 Z1484 95),Z2693,Z4010⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),Z2978,Z4120⟩⟩,⟨⟨(R Z272 u2 2),Z1158,(R Z2114 u97 97),Z3493⟩,⟨Z512,(R u82 Z1328 82),(R Z2458 u176 176),Z3937⟩,⟨(R (R Z749 u31 31) u143 143),Z1519,Z2753,Z4030⟩,⟨(R u18 Z974 18),(R u109 Z1887 109),(R u63 Z3031 63),(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1039,(R u103 Z1991 103),(R u63 Z3135 63)⟩,⟨(R u103 Z342 103),Z1205,(R Z2196 u171 171),Z3697⟩,⟨(R Z588 u140 140),Z1400,(R u34 (R u18 Z2557 18) 34),(R (R Z3964 u79 79) u91 91)⟩,⟨Z795,(R u95 Z1633 95),Z2897,Z4059⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1077 18),(R u103 Z2042 103),(R u63 Z3239 63)⟩,⟨Z403,Z1231,(R u109 Z2309 109),Z3900⟩,⟨Z632,Z1447,Z2652,(R Z3984 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2948,Z4081⟩⟩,⟨⟨(R u65 Z221 65),Z1135,(R Z2086 u45 45),Z3318⟩,⟨(R u65 Z450 65),(R Z1285 u91 91),(R u109 Z2359 109),Z3921⟩,⟨Z715,(R Z1498 u125 125),Z2700,Z4014⟩,⟨Z917,(R u98 Z1826 98),Z3001,Z4133⟩⟩,⟨⟨Z287,(R u95 Z1166 95),(R u34 Z2128 34),Z3517⟩,⟨Z519,(R u82 Z1334 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3942⟩,⟨Z779,Z1532,Z2783,(R Z4034 u91 91)⟩,⟨(R u82 Z998 82),(R u103 Z1894 103),Z3071,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1051,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3187⟩,⟨(R Z377 u136 136),Z1215,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3765⟩,⟨Z599,Z1407,(R Z2616 u179 179),(R Z3970 u79 79)⟩,⟨Z815,(R u95 Z1638 95),(R (R Z2906 u119 119) u128 128),Z4063⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1107 82),(R u103 Z2046 103),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨(R u1 Z420 1),Z1236,(R (R u109 Z2324 109) u111 111),Z3904⟩,⟨(R u109 Z653 109),Z1464,Z2678,Z3996⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1778 103),(R (R Z2961 u123 123) u125 125),Z4095⟩⟩,⟨⟨(R u65 Z231 65),Z1142,Z2094,Z3328⟩,⟨(R Z484 u2 2),(R u18 Z1299 18),Z2370,Z3925⟩,⟨Z720,Z1504,(R Z2726 u181 181),Z4018⟩,⟨Z940,(R u98 Z1838 98),(R (R Z3016 u114 114) u126 126),Z4138⟩⟩,⟨⟨(R Z296 u66 66),Z1184,(R u98 Z2160 98),Z3547⟩,⟨Z528,Z1350,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3946⟩,⟨Z783,(R Z1548 u126 126),(R Z2802 u114 114),(R Z4041 u91 91)⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),(R Z3094 u188 188),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1059,Z2025,(R Z3201 u190 190)⟩,⟨Z385,Z1222,Z2224,Z3848⟩,⟨(R Z613 u108 108),Z1433,Z2630,(R Z3976 u79 79)⟩,⟨Z819,(R u34 (R u1 Z1663 1) 34),Z2912,Z4070⟩⟩,⟨⟨Z184,(R u82 Z1114 82),Z2053,(R u63 Z3268 63)⟩,⟨(R u65 Z434 65),Z1259,Z2329,Z3913⟩,⟨(R Z665 u79 79),(R (R Z1471 u31 31) u157 157),Z2682,Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1789 103),Z2966,Z4115⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1153 u31 31) u151 151),(R u109 Z2102 109),Z3412⟩,⟨Z497,(R u82 Z1319 82),(R u63 Z2401 63),Z3932⟩,⟨Z735,Z1512,(R (R Z2747 u119 119) u125 125),Z4025⟩,⟨(R Z964 u91 91),(R u109 (R u103 Z1880 103) 109),(R u63 Z3024 63),Z4143⟩⟩,⟨⟨Z308,Z1190,Z2170,Z3582⟩,⟨Z547,(R (R Z1363 u31 31) u155 155),Z2511,Z3956⟩,⟨Z787,(R u127 (R u95 Z1594 95) 127),(R u63 Z2811 63),(R Z4046 u91 91)⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),(R Z4164 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1032,(R u98 Z1948 98),(R u63 Z3125 63)⟩,⟨Z332,Z1199,(R Z2191 u171 171),Z3637⟩,⟨Z565,Z1395,(R (R Z2538 u97 97) u114 114),(R Z3961 u79 79)⟩,⟨Z792,(R (R Z1629 u31 31) u160 160),Z2859,Z4051⟩⟩,⟨⟨(R u65 Z125 65),Z1072,(R u103 Z2039 103),(R u63 Z3235 63)⟩,⟨Z400,Z1227,Z2240,Z3896⟩,⟨Z618,Z1440,(R (R Z2645 u119 119) u123 123),Z3981⟩,⟨(R Z824 u79 79),(R u98 Z1735 98),(R Z2938 u185 185),Z4076⟩⟩,⟨⟨(R u1 Z205 1),Z1126,Z2063,(R u63 Z3273 63)⟩,⟨(R u65 Z446 65),Z1280,Z2345,Z3918⟩,⟨Z703,(R u95 Z1485 95),(R Z2696 u114 114),Z4011⟩,⟨(R u82 Z907 82),Z1799,Z2989,Z4121⟩⟩,⟨⟨Z275,(R u95 Z1160 95),Z2117,Z3495⟩,⟨Z513,(R u82 Z1329 82),(R Z2459 u176 176),Z3938⟩,⟨(R (R Z750 u31 31) u143 143),Z1527,Z2755,Z4031⟩,⟨(R u18 Z981 18),Z1888,(R u63 Z3035 63),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1043,(R u103 Z1997 103),(R u63 Z3137 63)⟩,⟨(R u103 Z345 103),Z1208,Z2211,Z3703⟩,⟨Z593,Z1401,(R u34 (R u18 Z2561 18) 34),(R Z3965 u79 79)⟩,⟨Z796,(R u95 Z1634 95),Z2898,Z4060⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1081 18),(R u103 Z2043 103),(R u63 Z3241 63)⟩,⟨Z404,Z1232,(R u109 Z2311 109),(R Z3901 u91 91)⟩,⟨Z650,Z1452,Z2653,Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2958,Z4085⟩⟩,⟨⟨(R u65 Z225 65),Z1136,(R Z2089 u45 45),Z3319⟩,⟨(R u65 Z452 65),Z1286,(R u109 Z2362 109),Z3922⟩,⟨Z716,Z1500,(R Z2721 u181 181),(R Z4015 u126 126)⟩,⟨Z922,(R u98 Z1828 98),Z3007,Z4135⟩⟩,⟨⟨Z288,(R u95 Z1169 95),(R u98 Z2148 98),Z3521⟩,⟨Z522,Z1337,(R (R Z2483 u108 108) u111 111),Z3943⟩,⟨Z780,Z1534,Z2789,(R Z4035 u91 91)⟩,⟨(R u82 Z999 82),(R u109 Z1898 109),Z3081,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1053,(R (R (R u103 Z2009 103) u111 111) u119 119),(R Z3198 u190 190)⟩,⟨(R Z378 u136 136),Z1216,(R (R Z2220 u108 108) u123 123),Z3774⟩,⟨Z605,Z1413,(R Z2619 u179 179),(R Z3972 u79 79)⟩,⟨Z816,(R u95 Z1640 95),(R (R Z2907 u119 119) u128 128),(R Z4064 u126 126)⟩⟩,⟨⟨Z172,(R u82 Z1108 82),(R u103 Z2047 103),(R u63 Z3265 63)⟩,⟨(R u1 Z423 1),Z1239,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3907⟩,⟨(R u109 Z654 109),Z1466,Z2679,Z3999⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1779 103),(R Z2962 u123 123),Z4097⟩⟩,⟨⟨(R u65 Z232 65),Z1148,(R u109 Z2096 109),Z3352⟩,⟨Z486,(R u18 Z1303 18),(R Z2381 u126 126),Z3926⟩,⟨Z721,Z1507,Z2732,Z4019⟩,⟨Z950,(R u98 Z1841 98),(R (R Z3017 u114 114) u126 126),Z4139⟩⟩,⟨⟨(R Z298 u66 66),Z1186,(R u98 Z2161 98),Z3553⟩,⟨Z529,Z1351,(R (R Z2487 u108 108) u128 128),Z3950⟩,⟨Z784,(R Z1551 u126 126),(R (R Z2804 u114 114) u126 126),(R Z4042 u91 91)⟩,⟨(R u82 Z1009 82),(R u34 Z1923 34),(R Z3096 u188 188),(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1065,Z2026,(R Z3202 u190 190)⟩,⟨Z387,Z1223,Z2228,Z3854⟩,⟨(R Z614 u108 108),Z1436,Z2636,(R Z3977 u79 79)⟩,⟨Z820,(R u34 (R u1 Z1668 1) 34),Z2922,Z4071⟩⟩,⟨⟨Z185,(R u82 Z1115 82),Z2054,(R u63 Z3269 63)⟩,⟨(R u65 Z437 65),Z1260,Z2341,Z3914⟩,⟨Z680,(R (R Z1473 u31 31) u157 157),Z2690,Z4007⟩,⟨(R u82 Z901 82),(R u103 Z1790 103),Z2971,Z4116⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1154 u31 31) u151 151),(R u109 Z2103 109),Z3488⟩,⟨Z498,(R u82 Z1322 82),Z2435,Z3934⟩,⟨Z737,Z1513,(R (R Z2748 u119 119) u125 125),Z4026⟩,⟨(R Z967 u91 91),(R u103 Z1881 103),(R u63 Z3025 63),Z4145⟩⟩,⟨⟨Z314,Z1191,Z2172,Z3585⟩,⟨(R (R Z559 u79 79) u91 91),(R (R Z1364 u31 31) u155 155),Z2512,Z3957⟩,⟨Z788,(R u95 (R (R Z1600 u79 79) u91 91) 95),(R u63 Z2815 63),(R Z4047 u91 91)⟩,⟨Z1021,(R u98 Z1938 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1037,(R u98 Z1949 98),(R u63 Z3126 63)⟩,⟨(R u103 Z333 103),Z1200,(R Z2193 u171 171),Z3639⟩,⟨Z571,Z1398,(R (R Z2539 u97 97) u114 114),(R Z3962 u79 79)⟩,⟨Z793,(R (R Z1630 u31 31) u160 160),Z2862,Z4054⟩⟩,⟨⟨(R u65 Z126 65),Z1074,(R u103 Z2040 103),(R u63 Z3237 63)⟩,⟨Z401,Z1228,Z2242,(R Z3897 u79 79)⟩,⟨Z621,(R Z1441 u91 91),(R (R Z2646 u119 119) u123 123),Z3982⟩,⟨(R Z827 u79 79),(R u98 Z1736 98),Z2946,Z4077⟩⟩,⟨⟨(R u1 Z206 1),Z1129,Z2064,(R u63 Z3274 63)⟩,⟨(R u65 Z447 65),(R Z1282 u91 91),(R u109 Z2356 109),(R Z3919 u79 79)⟩,⟨Z705,(R u95 Z1487 95),(R Z2697 u114 114),Z4012⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2994,Z4122⟩⟩,⟨⟨Z277,Z1161,(R u34 Z2119 34),Z3496⟩,⟨Z517,(R u82 Z1331 82),(R Z2460 u176 176),(R Z3939 u126 126)⟩,⟨Z777,Z1528,Z2773,Z4032⟩,⟨(R u18 Z985 18),(R u109 (R u103 Z1892 103) 109),(R u63 Z3036 63),Z4154⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1046,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3139 63)⟩,⟨(R Z347 u79 79),Z1212,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3706⟩,⟨Z594,Z1403,Z2594,(R Z3966 u79 79)⟩,⟨Z797,(R u95 Z1635 95),Z2901,Z4061⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),(R u103 Z2044 103),(R u63 Z3242 63)⟩,⟨Z405,Z1233,(R u109 Z2320 109),Z3902⟩,⟨(R u109 Z651 109),Z1455,Z2654,Z3988⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,(R (R Z2959 u123 123) u125 125),Z4091⟩⟩,⟨⟨(R u65 Z226 65),Z1139,(R u109 Z2091 109),Z3325⟩,⟨Z455,(R Z1287 u91 91),(R u109 Z2364 109),(R Z3923 u91 91)⟩,⟨Z718,Z1501,(R Z2722 u181 181),(R Z4016 u126 126)⟩,⟨Z934,(R u98 Z1829 98),(R (R Z3012 u114 114) u126 126),Z4136⟩⟩,⟨⟨Z293,(R Z1178 u119 119),(R u98 Z2151 98),Z3524⟩,⟨Z524,Z1344,(R (R (R Z2484 u108 108) u111 111) u128 128),(R Z3944 u91 91)⟩,⟨Z781,Z1538,Z2795,(R Z4036 u91 91)⟩,⟨(R u82 Z1000 82),Z1905,(R Z3092 u188 188),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1057,(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z3199 u190 190)⟩,⟨Z380,Z1217,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3799⟩,⟨Z608,Z1420,(R Z2620 u179 179),(R Z3973 u79 79)⟩,⟨Z817,Z1649,(R (R Z2909 u119 119) u128 128),Z4065⟩⟩,⟨⟨Z175,(R u82 Z1109 82),Z2051,(R u63 Z3266 63)⟩,⟨(R u1 Z424 1),Z1247,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3909⟩,⟨(R u109 Z663 109),(R (R Z1469 u31 31) u157 157),Z2680,Z4000⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,(R (R Z2964 u123 123) u125 125),Z4099⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1150 u31 31) u151 151),(R u109 Z2097 109),Z3353⟩,⟨Z489,(R Z1311 u154 154),(R u63 Z2388 63),Z3929⟩,⟨Z723,Z1509,Z2736,Z4020⟩,⟨Z953,(R Z1850 u108 108),(R u63 Z3019 63),(R Z4140 u126 126)⟩⟩,⟨⟨Z300,Z1187,(R u98 Z2163 98),Z3560⟩,⟨Z531,Z1356,Z2488,Z3952⟩,⟨Z785,(R u127 (R u95 Z1583 95) 127),(R (R Z2805 u114 114) u126 126),(R Z4044 u91 91)⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),Z3112,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1069,Z2028,(R u63 Z3232 63)⟩,⟨Z391,Z1224,Z2229,Z3866⟩,⟨(R Z615 u108 108),Z1437,(R (R Z2641 u119 119) u123 123),(R Z3978 u79 79)⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),(R Z2933 u185 185),Z4073⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1119 82),Z2055,(R u63 Z3270 63)⟩,⟨(R u65 Z440 65),Z1267,Z2342,Z3915⟩,⟨(R Z694 u142 142),(R u95 Z1476 95),Z2691,Z4008⟩,⟨(R u82 Z902 82),(R u103 Z1791 103),Z2972,Z4118⟩⟩,⟨⟨Z244,(R (R Z1155 u31 31) u151 151),Z2106,Z3489⟩,⟨Z504,(R u82 Z1323 82),Z2448,Z3935⟩,⟨(R (R Z747 u31 31) u143 143),Z1514,(R (R Z2750 u119 119) u125 125),Z4028⟩,⟨(R u18 Z972 18),(R u103 Z1882 103),(R u63 Z3029 63),Z4147⟩⟩,⟨⟨Z317,Z1192,Z2175,Z3586⟩,⟨(R (R Z561 u79 79) u91 91),(R (R Z1366 u31 31) u155 155),Z2513,Z3958⟩,⟨Z789,Z1606,(R u63 Z2817 63),(R Z4048 u91 91)⟩,⟨Z1023,(R u98 Z1942 98),(R (R Z3121 u108 108) u123 123),(R Z4166 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
