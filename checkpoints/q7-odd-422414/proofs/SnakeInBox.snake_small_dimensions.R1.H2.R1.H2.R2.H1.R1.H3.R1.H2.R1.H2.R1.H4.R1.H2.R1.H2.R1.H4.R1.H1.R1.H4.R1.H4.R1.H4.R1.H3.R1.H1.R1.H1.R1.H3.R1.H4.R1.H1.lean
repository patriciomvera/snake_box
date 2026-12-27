import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568070 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131951865233436) (lf 155655) (lf 155655)) (lf 7046766601) (lf 58829174317131) (lf 132507057856721)) (node (node (lf 25840603750407) (lf 105565330604086) (lf 25840603750407) (lf 25840603750407)) (lf 132503030833297) (lf 63227757748243) (lf 139104664527037)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 119311441666201) (lf 3522871)) (node (lf 12953313433) (lf 175926223011896) (lf 1908965) (lf 3506545))) (node (node (node (lf 4764852231) (lf 126454441230366) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 15906513101) (lf 134156727894194)) (node (node (lf 10035389090457605750796) (lf 117660227125306) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133603213598867) (lf 5973385237) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 16241279077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405433594024) (lf 14832787611) (lf 3293509)) (node (lf 1008911880251736216) (lf 1679561) (lf 127558852591782) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 14362001443) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 113813011087502) (lf 9298276040563618513076)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 1540279456911474758) (lf 3391773)) (node (node (lf 12550660251) (lf 136355548954736) (lf 12550660251) (lf 12550660251)) (lf 1548349) (lf 16980386013) (lf 3342675)) (node (lf 1482921) (lf 127007486189767) (lf 136905372803273) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 100067235512366) (lf 11476787339) (lf 11476787339)) (lf 35737416622125) (lf 123709085573321) (lf 136904768684216)) (node (node (lf 47832447000599) (lf 123159127523406) (lf 47832447000599) (lf 47832447000599)) (lf 12416639143) (lf 66526963769431) (lf 3326247)) (node (lf 14832607389) (lf 139100905906333) (lf 193520556802136) (lf 3342691)) (node (lf 127004935774343) (lf 5973352521) (lf 1941613) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 10603487262) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 13758980235) (lf 132506990739632)) (node (node (lf 96216999387271) (lf 123157516910646) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607889) (lf 16309199059) (lf 139104597409980)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297269) (lf 136903762026649) (lf 3350935)) (node (lf 15101075615) (lf 12953559217) (lf 57731273482311) (lf 3342709))) (node (node (node (lf 10134560903) (lf 136350046027806) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 1695823) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 126456320278586) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639475) (lf 14564368595) (lf 3547567)) (node (node (lf 32437673631771) (lf 16912449637) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 14765670554) (lf 3293511)) (node (lf 417827) (lf 1876181) (lf 62129454243913) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 1876131) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 62128917192783) (lf 2039929)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (lf 12685058197) (lf 119311441748167) (lf 3473695)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 16980353229) (lf 3490135)) (node (lf 1876149) (lf 127007083520135) (lf 9150666052579048063176) (lf 10200834072))) (node (node (node (lf 1155085) (lf 113261375242286) (lf 1155085) (lf 1155085)) (lf 62125695688721) (lf 123709085573265) (lf 1024059)) (node (node (lf 30238650327047) (lf 13825294414) (lf 30238650327047) (lf 30238650327047)) (lf 828762948696850582) (lf 66526963769429) (lf 3457327)) (node (lf 17044242358287) (lf 1581239) (lf 15101305049) (lf 3506535)) (node (lf 6715398561535624495238) (lf 5973286921) (lf 139104396091597) (lf 136349643374616)))) (node (node (node (node (lf 89070240874630) (lf 102265185058846) (lf 89070240874630) (lf 89070240874630)) (lf 15637881001) (lf 6241787981) (lf 1990771)) (node (node (lf 113810124955787) (lf 12214681654) (lf 113810124955787) (lf 113810124955787)) (lf 1466419) (lf 133605092909203) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 136354475212896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 136903761928345) (lf 3473729)) (node (lf 12953297041) (lf 12953526449) (lf 1612345848116068390) (lf 3449251))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 1504246261309030414) (lf 139104933028083)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 3825639445) (lf 14832836821) (lf 3326217)) (node (node (lf 10671595675) (lf 133056342933606) (lf 10671595675) (lf 10671595675)) (lf 3959840795) (lf 68725987057749) (lf 3359055)) (node (lf 1466531) (lf 56630687899719) (lf 108807456308923179341512744) (lf 9664225296))) (node (node (node (lf 1812045835) (lf 16107044899) (lf 1812045835) (lf 1812045835)) (lf 26941189316623) (lf 53331750395921) (lf 1693419988130136120)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 31339772698647) (lf 972895731106496662) (lf 3195173)) (node (lf 33537051025421) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3375457)) (node (lf 56628003282983) (lf 127008023044231) (lf 9150666052578913616040) (lf 102264782405656))) (node (node (node (lf 918828892453707914) (lf 15369355310) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446953) (lf 132505178579089) (lf 1702428836518248506)) (node (node (lf 100615582834835) (lf 138552290541646) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 66526963769369) (lf 3277107)) (node (lf 1302683) (lf 1532079) (lf 106994141370980030466244642) (lf 3342697)) (node (lf 3288670247) (lf 15638012103) (lf 1080994217999302828) (lf 100066027552796)))) (node (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (lf 58827026571307) (lf 14832738507) (lf 134706483716275)) (node (node (lf 113811198697607) (lf 138550679928886) (lf 113811198697607) (lf 113811198697607)) (lf 133603213615283) (lf 6241820755) (lf 3260675)) (node (node (lf 10330573028832560988168) (lf 868453) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 136902151184553) (lf 9150562459341049888920) (lf 3178821)) (node (lf 15100747921) (lf 811075) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 114363102478534) (lf 139104664576181)) (node (node (lf 5570256915) (lf 117660629778496) (lf 5570256915) (lf 5570256915)) (lf 7852171285) (lf 16443416725) (lf 3424537)) (node (node (lf 102815008776339) (lf 16241279082) (lf 102815008776339) (lf 102815008776339)) (lf 12685107355) (lf 68725987057693) (lf 3539279)) (node (lf 1384611) (lf 98530627489893313900199942) (lf 132506789404841) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 101553901283135817486237712) (lf 136905574121688)) (node (node (lf 1237015) (lf 16241279043) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 1777753) (lf 3326245)) (node (lf 10537361557) (lf 139100906021021) (lf 139103053717661) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 7181459531) (lf 117657945423896))) (node (node (node (lf 43432789811215) (lf 133052584837166) (lf 43432789811215) (lf 43432789811215)) (lf 97318524493969) (lf 132506252353681) (lf 8389501021)) (node (node (lf 100615582834823) (lf 126458199326806) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136281) (lf 123709622509769) (lf 3359031)) (node (lf 10671595665) (lf 1433759) (lf 860261) (lf 3285391)) (node (lf 3288670217) (lf 14027399305) (lf 1657386792527921232) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051376877596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 58829174300683) (lf 132507057856689)) (node (node (lf 43432789794823) (lf 12214362166) (lf 43432789794823) (lf 43432789794823)) (lf 106114751733905) (lf 12470512450370236071954) (lf 139104664395965)) (node (node (lf 118208171532423) (lf 138552827412566) (lf 118208171532423) (lf 118208171532423)) (lf 66524816023577) (lf 136903762043033) (lf 3326265)) (node (lf 15100797081) (lf 175926223011888) (lf 1941733) (lf 3539313))) (node (node (node (lf 2617434119) (lf 10604068894) (lf 2617434119) (lf 2617434119)) (lf 837765199746654370) (lf 15906611405) (lf 134156727763122)) (node (node (lf 10035389090457605750792) (lf 123157785346106) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 6863008549520194945170) (lf 7852499029) (lf 3449251)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 9150449853405433594008) (lf 14832722075) (lf 3342661)) (node (lf 1008911880251736208) (lf 1745097) (lf 127008761233574) (lf 83572547584016))) (node (node (node (lf 110510650499207) (lf 14362632278) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 1712209) (lf 9150688575524852891828)) (node (node (lf 10403111059) (lf 12885770304) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 1540279456911474710) (lf 3359007)) (node (node (lf 12550627475) (lf 138554572243056) (lf 12550627475) (lf 12550627475)) (lf 35738222026781) (lf 15101304989) (lf 3359063)) (node (lf 1876137) (lf 113812943986823) (lf 136905372803241) (lf 138548129792016))) (node (node (node (lf 13624270987) (lf 102266258800686) (lf 13624270987) (lf 13624270987)) (lf 35737416622121) (lf 132505178595529) (lf 1121530463204868280)) (node (node (lf 30238650327059) (lf 13825253454) (lf 30238650327059) (lf 30238650327059)) (lf 12282388647) (lf 53332287348761) (lf 3162411)) (node (lf 121508719730837) (lf 7084401006900703232156) (lf 193520556802128) (lf 3359079)) (node (lf 127005875364007) (lf 7047094345) (lf 68727060930667) (lf 10201415704)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 13893197963) (lf 132506990543024)) (node (node (lf 113809185431687) (lf 12214640694) (lf 113809185431687) (lf 113809185431687)) (lf 7084346957107568115856) (lf 14295916691) (lf 139104597278908)) (node (node (lf 7895918115861830975622) (lf 15033253984) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719513) (lf 136904298930377) (lf 3375425)) (node (lf 10537345169) (lf 12953526449) (lf 57731273252903) (lf 3252619))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 44535523106831) (lf 66528306159669)) (node (node (lf 1204243) (lf 12483117114) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 14832804051) (lf 3383707)) (node (node (lf 32437673615379) (lf 16913309820) (lf 32437673615379) (lf 32437673615379)) (lf 4094124083) (lf 14765605018) (lf 3342663)) (node (lf 811043) (lf 125358554317000) (lf 66527500754985) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 15436374118) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 53331750412305) (lf 66527500640313)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 16443220149) (lf 119311441748119) (lf 3490079)) (node (lf 15944730714125) (lf 35738221912093) (lf 14832738461) (lf 3539287)) (node (lf 1026919682631073954) (lf 127008023109831) (lf 9150666052579048063144) (lf 10939990040))) (node (node (node (lf 42333143965709) (lf 117659421818926) (lf 42333143965709) (lf 42333143965709)) (lf 35737416605713) (lf 132505178595473) (lf 942187)) (node (node (lf 47830836371463) (lf 131955220676686) (lf 47830836371463) (lf 47830836371463)) (lf 1515577) (lf 53332287332377) (lf 3506479)) (node (lf 157232243359766) (lf 1581231) (lf 15101305041) (lf 3539303)) (node (lf 8486322024707362447522) (lf 7047028745) (lf 139104396091565) (lf 138548666662936)))) (node (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 5436448781) (lf 7852679251)) (node (node (lf 113811198697611) (lf 131953610063926) (lf 113811198697611) (lf 113811198697611)) (lf 92487031319405306755432466) (lf 16309182611) (lf 3187075)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 9150593986187843240136) (lf 3506497)) (node (lf 15100780689) (lf 581699) (lf 1612345298024710182) (lf 3506553))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 1504245711217672206) (lf 136905641320661)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 16443449557) (lf 3457297)) (node (node (lf 10537361555) (lf 136354877866086) (lf 10537361555) (lf 10537361555)) (lf 3959775259) (lf 53332555767837) (lf 3440975)) (node (lf 1859747) (lf 56630687948871) (lf 108807751456828358694338600) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 16107462768) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417126) (lf 62128917192777) (lf 1693419987324829752)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 118761685926038) (lf 3227941)) (node (lf 51131384569877) (lf 139101174472891) (lf 139103322218701) (lf 3440993)) (node (lf 56628540203047) (lf 963883583378350214) (lf 7315742819) (lf 105563317338136))) (node (node (node (lf 1171471) (lf 126455514972206) (lf 1171471) (lf 1171471)) (lf 62126769446929) (lf 132506252353737) (lf 2072701)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558553) (lf 123709622509781) (lf 3309875)) (node (lf 1302679) (lf 1532063) (lf 126459139874978) (lf 3359083)) (node (lf 3825541159) (lf 13490512009) (lf 1135037413527748780) (lf 102265050841116)))) (node (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (lf 58827831894059) (lf 15906480331) (lf 134706483585203)) (node (node (lf 113811198828687) (lf 105565599039546) (lf 113811198828687) (lf 113811198828687)) (lf 133602810945683) (lf 7852433491) (lf 3285391)) (node (node (lf 12416393367) (lf 1876074) (lf 12416393367) (lf 12416393367)) (lf 136902151184537) (lf 9150593986187843141784) (lf 3195205)) (node (lf 15101075609) (lf 696393) (lf 127558852821190) (lf 3277179))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234829) (lf 936862535504150670) (lf 139104933028053)) (node (node (lf 5570453523) (lf 123158187999296) (lf 5570453523) (lf 5570453523)) (lf 93091568025198314593337364) (lf 9003002018649834406036) (lf 3490073)) (node (node (lf 10671579283) (lf 16643981418) (lf 10671579283) (lf 10671579283)) (lf 103916399648923) (lf 12839492372788570325020) (lf 3211601)) (node (lf 1417379) (lf 98531217785703672605851654) (lf 136904835915977) (lf 9664544784))) (node (node (node (lf 5033385995) (lf 16644333688) (lf 5033385995) (lf 5033385995)) (lf 11879702695) (lf 123709085573325) (lf 136905574121656)) (node (node (lf 17044108140563) (lf 16643981379) (lf 17044108140563) (lf 17044108140563)) (lf 1396146124410372118) (lf 53332287348821) (lf 3162407)) (node (lf 12684861595) (lf 139101174472885) (lf 9298167940976408625308) (lf 3539297)) (node (lf 127005338443943) (lf 5436416071) (lf 7181459499) (lf 123155503644696))) (node (node (node (lf 43433863553039) (lf 136351119769646) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849681) (lf 8265082710607389065360) (lf 8389500989)) (node (node (lf 118207768879239) (lf 14362165334) (lf 118207768879239) (lf 118207768879239)) (lf 35737953542169) (lf 136904298930391) (lf 3424567)) (node (lf 12953313437) (lf 864793395251757214) (lf 893029) (lf 3375473)) (node (lf 7046832169) (lf 15638143177) (lf 1657386792527921200) (lf 123155772080156))))) (node (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 12175328511995280900106) (lf 132507057660081)) (node (node (lf 43433863667727) (lf 113261912113206) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607913) (lf 14430150867) (lf 139104127525053)) (node (node (lf 118209782210711) (lf 15033213024) (lf 118209782210711) (lf 118209782210711)) (lf 94300641436780481642561560) (lf 136904298930389) (lf 3244349)) (node (lf 12953313425) (lf 175926222979120) (lf 2007269) (lf 3277173))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (lf 783720904639398026) (lf 14832738445) (lf 1099011914909499570)) (node (node (lf 11879456911) (lf 12483076154) (lf 11879456911) (lf 11879456911)) (lf 8929043885775664726162) (lf 6241820693) (lf 3482023)) (node (node (lf 17044376608787) (lf 16643981413) (lf 17044376608787) (lf 17044376608787)) (lf 9150449853405433495704) (lf 14161633435) (lf 3162439)) (node (lf 319523) (lf 1876169) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 15033172003) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 53331750412365) (lf 9298262528114529304756)) (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 1540279456911376406) (lf 3408159)) (node (node (lf 12550627467) (lf 136355683172466) (lf 12550627467) (lf 12550627467)) (lf 68723839311931) (lf 16980353237) (lf 3424599)) (node (lf 1482925) (lf 127008023060679) (lf 132506789159081) (lf 85772107743256))) (node (node (node (lf 13624369291) (lf 105564793733166) (lf 13624369291) (lf 13624369291)) (lf 35737416622097) (lf 114912858284177) (lf 1024115)) (node (node (lf 47830836371475) (lf 15369617486) (lf 47830836371475) (lf 47830836371475)) (lf 12282388631) (lf 66526426882121) (lf 3359023)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 193520556769360) (lf 3424615)) (node (lf 127005338427527) (lf 5436416009) (lf 62129722712109) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 113263389532298) (lf 132506722107568)) (node (node (lf 113810124972175) (lf 15369420854) (lf 113810124972175) (lf 113810124972175)) (lf 8855301943827497320592) (lf 16309215443) (lf 139104060407996)) (node (node (lf 7896026205551489900690) (lf 131956428636256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 136902151184567) (lf 123709622395033) (lf 3408193)) (node (lf 12953297049) (lf 1581233) (lf 1612345848116297798) (lf 3375481))) (node (node (node (lf 13355786375) (lf 11677319203) (lf 13355786375) (lf 13355786375)) (lf 3020251149) (lf 1504246261309063238) (lf 66528305913909)) (node (node (lf 1812111379) (lf 131953878499386) (lf 1812111379) (lf 1812111379)) (lf 7852171315) (lf 16443416787) (lf 3178761)) (node (node (lf 32437673615371) (lf 15435907174) (lf 32437673615371) (lf 32437673615371)) (lf 4094124075) (lf 14094516378) (lf 3162443)) (node (lf 1368227) (lf 1630279) (lf 66528037642313) (lf 102264245534736))) (node (node (node (lf 110512261243017) (lf 868387) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486540) (lf 62127843434513) (lf 1693419988130267224)) (node (node (lf 14161436819) (lf 13825065027) (lf 14161436819) (lf 14161436819)) (lf 16443154581) (lf 118211661586583) (lf 3522847)) (node (lf 33537051025429) (lf 68723839311917) (lf 16980353181) (lf 3244381)) (node (lf 1368103) (lf 118211393151111) (lf 8855486620552901755048) (lf 95667712540696))) (node (node (node (lf 918820095555379338) (lf 123156980039726) (lf 918820095555379338) (lf 918820095555379338)) (lf 62126769446957) (lf 132506252353741) (lf 942139)) (node (node (lf 47832447049751) (lf 133054732320846) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558581) (lf 66526963769417) (lf 3522863)) (node (lf 157232243359758) (lf 1581215) (lf 123709823844560) (lf 3211625)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 132507057627309) (lf 86871887822876)))) (node (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123400) (lf 7315628109) (lf 7852679219)) (node (node (lf 96217938911367) (lf 133053121708086) (lf 96217938911367) (lf 96217938911367)) (lf 133602945179827) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 48929945346057) (lf 15435874405) (lf 48929945346057) (lf 48929945346057)) (lf 136902151184565) (lf 8265118743802991411352) (lf 3522881)) (node (lf 15101075613) (lf 614467) (lf 128108608643271) (lf 3539321))) (node (node (node (lf 11208417415) (lf 12482723875) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 114912858300559) (lf 136905641320629)) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (lf 4094074901) (lf 16443482325) (lf 3490065)) (node (node (lf 10537361547) (lf 138553901154406) (lf 10537361547) (lf 10537361547)) (lf 12685107379) (lf 68725987057741) (lf 3457359)) (node (lf 434211) (lf 47834057990151) (lf 136905372803303) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 16241279011) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417102) (lf 53331750363153) (lf 136905641238745)) (node (node (lf 954862087250813074) (lf 868419) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501828646) (lf 118761685827734) (lf 3260709)) (node (lf 10478164998020038606868) (lf 139100906021045) (lf 123709890863261) (lf 3473761)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 7315742795) (lf 10201096216))) (node (node (node (lf 17043571204103) (lf 11677810734) (lf 17043571204103) (lf 17043571204103)) (lf 97318524526737) (lf 123709085524113) (lf 8389566557)) (node (node (lf 87421443301511) (lf 14362124374) (lf 87421443301511) (lf 87421443301511)) (lf 66524816023607) (lf 136903762043093) (lf 3326259)) (node (lf 10671546511) (lf 1499311) (lf 133056209641634) (lf 3539307)) (node (lf 2751782921) (lf 14564335817) (lf 1974385) (lf 105563585773596)))) (node (node (node (node (lf 1543626759) (lf 10604027934) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 13758980237) (lf 133605898215603)) (node (node (lf 6420178585566483398790) (lf 12482797626) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133603213631667) (lf 6241853525) (lf 3293443)) (node (node (lf 14563877015) (lf 16107044965) (lf 14563877015) (lf 14563877015)) (lf 136901614182553) (lf 9150593986187708924056) (lf 3227973)) (node (lf 15101075601) (lf 696397) (lf 127558852821158) (lf 3342715))) (node (node (node (lf 1122313) (lf 13825064995) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 114363102478478) (lf 139104933028021)) (node (node (lf 10403094675) (lf 12885729344) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 1761367) (lf 3522841)) (node (node (lf 102815008776331) (lf 16912449642) (lf 102815008776331) (lf 102815008776331)) (lf 12550824091) (lf 15101305045) (lf 3162451)) (node (lf 1482915) (lf 98531217821732469624815622) (lf 136904835915945) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 16912449571) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 132505178595533) (lf 136905573990584)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 12416639155) (lf 66526426882133) (lf 3211559)) (node (lf 12684861589) (lf 139101174472877) (lf 1843297) (lf 3260771)) (node (lf 100616656707719) (lf 7047028807) (lf 7181262891) (lf 10201374744))) (node (node (node (lf 25840603750411) (lf 138550143057966) (lf 25840603750411) (lf 25840603750411)) (lf 106114751766673) (lf 1728595) (lf 8389369917)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 123709622509721) (lf 3473719)) (node (lf 15100797085) (lf 1581121) (lf 958565) (lf 3457393)) (node (lf 3825541129) (lf 8560262142083443769480) (lf 1657386792527724592) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 13893214411) (lf 132506990739664)) (node (node (lf 113809185431691) (lf 117659958689846) (lf 113809185431691) (lf 113809185431691)) (lf 132503030800529) (lf 133605092925651) (lf 139104597410012)) (node (node (lf 118209782145159) (lf 15369764960) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974297) (lf 123709622493337) (lf 3277117)) (node (lf 15100797073) (lf 12953559225) (lf 1892455) (lf 3309941))) (node (node (node (lf 9597689991) (lf 133051511095326) (lf 9597689991) (lf 9597689991)) (lf 837765199679471754) (lf 15906480269) (lf 133605831098546)) (node (node (lf 11879456905) (lf 15369453626) (lf 11879456905) (lf 11879456905)) (lf 1482805) (lf 7852433429) (lf 3514795)) (node (node (lf 17044376608779) (lf 16644874360) (lf 17044376608779) (lf 17044376608779)) (lf 9150449853405299277976) (lf 14765670602) (lf 3211591)) (node (lf 352291) (lf 1745101) (lf 66528037642343) (lf 86871082516496))) (node (node (node (lf 110511187370119) (lf 15033720928) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 53331750412361) (lf 9298276040562678857908)) (node (node (lf 14161207443) (lf 133053792796736) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 1540278906820018198) (lf 3440927)) (node (node (lf 6862900449933387776138) (lf 138554706460786) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 35738221977629) (lf 14832803997) (lf 3473751)) (node (lf 1876141) (lf 118210990497927) (lf 136904835670185) (lf 86871619387416))) (node (node (node (lf 13624500363) (lf 11677491246) (lf 13624500363) (lf 13624500363)) (lf 62126769446959) (lf 132506252353743) (lf 1024107)) (node (node (lf 47832446984211) (lf 126457662455886) (lf 47832446984211) (lf 47832446984211)) (lf 12282290327) (lf 66526426882073) (lf 3440943)) (node (lf 1302559) (lf 1581243) (lf 1585320401323098192) (lf 3457383)) (node (lf 127005875298439) (lf 7047159881) (lf 110016824868412175078228012) (lf 133051108442136)))) (node (node (node (node (lf 1335443) (lf 100066161770526) (lf 1335443) (lf 1335443)) (lf 12416524425) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 113811198713999) (lf 126456051843126) (lf 113811198713999) (lf 113811198713999)) (lf 8855301943827497287824) (lf 14430134419) (lf 1139544861982818492)) (node (node (lf 7896026205551489900678) (lf 133055940280416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107875993) (lf 136904298930329) (lf 3440961)) (node (lf 15100780697) (lf 12953559225) (lf 1612345848116297766) (lf 3424633))) (node (node (node (lf 10134610055) (lf 11678277678) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 1504246261309063182) (lf 112434676543674628493180980)) (node (node (lf 3422724115) (lf 133053390143546) (lf 3422724115) (lf 3422724115)) (lf 4094107701) (lf 14295916693) (lf 3293449)) (node (node (lf 10404224881745549475850) (lf 131956831289446) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 4094124059) (lf 1810525) (lf 3342667)) (node (lf 1400995) (lf 47834058006599) (lf 66528037642281) (lf 105562780467216))) (node (node (node (lf 1138699) (lf 1335402) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 62128917192781) (lf 1693419988130267192)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 118761685926086) (lf 3178789)) (node (lf 51129237069845) (lf 68723839311901) (lf 139103322218709) (lf 3318163)) (node (lf 30239724216359) (lf 127007486173319) (lf 9150634525732254580904) (lf 100065759117336))) (node (node (node (lf 918828891648401546) (lf 11677769774) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416572945) (lf 123709085556881) (lf 876603)) (node (node (lf 47832446984199) (lf 136353267253326) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136309) (lf 53332287234073) (lf 3162419)) (node (lf 157232243326990) (lf 1532087) (lf 1859683) (lf 3309929)) (node (lf 1384489) (lf 14564270279) (lf 139104127393965) (lf 95667980976156)))) (node (node (node (node (lf 1543577607) (lf 113260301500446) (lf 1543577607) (lf 1543577607)) (lf 1400875) (lf 14027432139) (lf 134706483716307)) (node (node (lf 113810124955783) (lf 136351656640566) (lf 113810124955783) (lf 113810124955783)) (lf 102816485367955) (lf 1744981) (lf 3227907)) (node (node (lf 10330573028832560988180) (lf 15436914790) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136901614280857) (lf 9150593986187843240088) (lf 3547567)) (node (lf 12953264273) (lf 680003) (lf 128108608643239) (lf 3187075))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (lf 4094009357) (lf 113813078204559) (lf 139104664576213)) (node (node (lf 3422773267) (lf 113262583201856) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 14832803989) (lf 3522833)) (node (node (lf 12550643867) (lf 16107044970) (lf 12550643867) (lf 12550643867)) (lf 12685107371) (lf 53332555702301) (lf 3490127)) (node (lf 10773348927599370633250) (lf 56630687883271) (lf 132506789404873) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 16241680498) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 62128917192721) (lf 136905641238713)) (node (node (lf 954862087519248530) (lf 16107044931) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828630) (lf 118211594469526) (lf 3309861)) (node (lf 10478164998020038606860) (lf 139100906021037) (lf 139103322218653) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 1035945575462789254) (lf 7315742763) (lf 113259898847256))) (node (node (node (lf 25840603766799) (lf 131953073193006) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849709) (lf 132505178546321) (lf 8389566525)) (node (node (lf 118208171548823) (lf 15369683030) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 119311441764505) (lf 3424565)) (node (lf 10671595673) (lf 1499295) (lf 827491) (lf 3342701)) (node (lf 3825606697) (lf 15638077641) (lf 62129454063665) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 15369224222) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 14832771277) (lf 134156727894226)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 7852466261) (lf 3326211)) (node (node (lf 14564139161) (lf 16108003440) (lf 14564139161) (lf 14564139161)) (lf 7084382990303170461848) (lf 14832787659) (lf 3260741)) (node (lf 864778000343957648) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3416479))) (node (node (node (lf 9740205152083657170950) (lf 13825761358) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992683) (lf 114363102445710) (lf 139104664330421)) (node (node (lf 12013707411) (lf 15369502784) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 48934106488855) (lf 3244315)) (node (node (lf 10671579275) (lf 133057014022256) (lf 10671579275) (lf 10671579275)) (lf 846779546229620890) (lf 15101305037) (lf 3277139)) (node (lf 1417385) (lf 118211393167559) (lf 128108608430249) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 16912769148) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 114912858316945) (lf 1121530463204868280)) (node (node (lf 47830836387863) (lf 117661569302606) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957911) (lf 53332287348809) (lf 3309863)) (node (lf 14832345237) (lf 139100905971869) (lf 1585320401323098192) (lf 3309923)) (node (lf 127005875314855) (lf 4899528713) (lf 13355929156955920744490) (lf 15369175064))) (node (node (node (lf 43432789794827) (lf 102266795671606) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607917) (lf 63227757764691) (lf 139104664527069)) (node (node (lf 118208171532435) (lf 133055269191766) (lf 118208171532435) (lf 118208171532435)) (lf 35737953443865) (lf 136903762043081) (lf 3506487)) (node (lf 10671562897) (lf 35738222010417) (lf 1876195) (lf 3482023)) (node (lf 7046897705) (lf 1663051) (lf 1657386792259289136) (lf 10469851164))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21b24a5c48d099d 0x179a4a6c7b704d2 0x9cc43245e78af6 0x99c3d7494f84d2) (w 0x10b24a7c94f0f52 0xfd41d549518892 0x11041f6843c92a7 0x255e03b825492ab)) (q (w 0x1b0a3b1c7a10ec5 0x256638586c38f42 0x24424adc7910dcd 0x1c2a4aec9090b4e) (w 0x13c43f2495f8f42 0x1c524b0c941121a 0x25961c289638d52 0x1b2c1c286a70e25))) (q (q (w 0x25a63c8878e92cf 0x25b6327896b8e1e 0x1aa43ca496f870a 0xeaa4b8c6cd0ca2) (w 0x1e8437249738a02 0x25de361878c92eb 0x25e63c787910ea5 0x19324bdc6510aca)) (q (w 0x1b0c3a8497d8b4e 0x15944c0c16f12ff 0x26163d0878c9307 0x1e3e351878f0ca1) (w 0x15924c3c7a10ea1 0x1d8c3c6498992fe 0x1c843a786d69317 0x263e1cf898d836e)))) (q (q (q (w 0x2646328896b0709 0x5aa3b3c6a50ecd 0x257c37249939312 0x257e4c286f88dcb) (w 0x149a4c2c2070ba1 0xbc21f4995891a 0x266620b8952932f 0x1e843bd499b887e)) (q (w 0x117c23283aa933b 0x1b3635486cc88bf 0x94a35ac7590d69 0x99c1c2499f83a6) (w 0x1ba43bf86c89343 0x26961a188009347 0x15924d3c3ad087d 0x117c21c49a988ae))) (q (q (w 0x26b607d84d49357 0x17fa4cdc99b0881 0x1dec1c285650c96 0x424d7c70b0ea2) (w 0x1bba4d8c1b10542 0xbd416a46ef8f2e 0xfb41fa84d49367 0xf5422e83aa936b)) (q (w 0x268c0b649b787da 0xcb419782591373 0x26f606e816e9377 0x1a224dfc2bd0545) (w 0x232a11fc23f0482 0x95a4e0c8bb0a82 0x1b244e1c6a50dd2 0x78c2ce49c582de))))) (q (q (q (q (w 0x271e281866083c7 0x5ba4e4c6310c45 0x19624e5c38312b2 0xdac40649cd8b82) (w 0x210c00849cf86da 0x274e3ac875693a3 0x275e2b189d58e26 0x1dfc39a49d98706)) (q (w 0x1cde3ac873693b7 0x1a8c37d49dd8dd6 0x277e4bf85628d47 0x20dc09981350021) (w 0x217c00849e1826e 0x20ee41d801093c7 0x42423c8470021 0x11841d54837906e))) (q (q (w 0x279e1e5843893cb 0xeaa4f2c53f13c9 0x14aa4f4c5530a9e 0x25ca4f5c549080e) (w 0x27541c144f789ee 0x1ba635286e892e7 0x1a224e1c9c30e21 0x7242c1858506c6)) (q (w 0x116c1d549ed838e 0x2126424801093df 0x1e8437c49f18756 0x27d64af82d893e7) (w 0xe0a4fbc96b0ca1 0x27cc38549f992c6 0x1bfa4fec2d913f7 0x1b2c16c89ff8d4e)))) (q (q (q (w 0x160c2c286869403 0x1d163c887449407 0x281e2628a058d8e 0x1e343a1c7a10e85) (w 0x282e35186c69413 0x28362ff86a90f05 0x27fc16d47158e2a 0x1aa43a54a0f8d96)) (q (w 0x20ce41980109423 0x95c354c6a90dd9 0x28563a287329427 0x22e444382f51201) (w 0x28662a483aa942f 0x222444384e1112d 0x28763a187509437 0x1972353c6a70d95))) (q (q (w 0xbd448846cb8a06 0x1bc250fc8891176 0x1a6e36a82930d36 0x210e47b88430395) (w 0x1a22510c719073d 0x72a511c5830b0a 0x1b6242fc92b10be 0x2632350c1b70d42)) (q (w 0x10c236cc39f0562 0x18c432e498d8e62 0x15fc2c28620944b 0x28a624784d2944f) (w 0x1c2c4c6c6ab1319 0x26364c687509457 0x1882516c64b0b21 0x270c1c14a2f8c62)))))) (q (q (q (q (q (w 0x28ce3d087309463 0x16d44a14a358ea2 0x18c432c4a37926a 0x28ee4ed86c89473) (w 0x17a43054a3d8862 0x29062dc85a0947f 0x284426241db83b6 0x1d9c3a34a118e02)) (q (w 0x1bee4ad86fa9487 0xb2425b816301ad 0x21a451e816e82c7 0x18c04e42c9901a) (w 0x5ba4adc43f0872 0x1e443994a3d940e 0x291e2058526948b 0x292645483430ff9))) (q (q (w 0x292e3ff834f1279 0x42526c96702dd 0x20fc008482f905e 0x293e16080d6907f) (w 0x29462bf85850c3d 0x7b2529c9b70c19 0x81c30641ed835a 0xfdc2e74a558406)) (q (w 0x1ff252bc60b0c12 0x1ff645488210252 0x29662c085850cb5 0x296e1fa83fb0c19) (w 0x21ea52ec6a50ef9 0x1dca52fc86b09c2 0xf3c21f47738f42 0xc940e083228f43)))) (q (q (q (w 0xc9613283848647 0xea530c20503d5 0x13dc2684a63879a 0x299e24283aa94cb) (w 0x10fa2b3c9790acd 0x160c2f94a698886 0x29b6385838094d7 0x1a4237dc6fb04b1)) (q (w 0xc3678a6f8f2e 0x86410e8a71836e 0x204404687ac843b 0x13c43284a73913e) (w 0x24ec17a88c294eb 0x954372838294ef 0x1a4c348800294f3 0x1a4e1f683d68d23))) (q (q (w 0x194a53dc037087d 0x10f253ec2d912be 0x29b2349c4410d26 0xe02355c6f90d56) (w 0xbd43f44a6d8682 0x6b40f54a7f85e6 0x218417a886483d7 0x2a0e0a085289503)) (q (w 0x1942542c4630755 0xbe453a4a8785f2 0x159e278856714eb 0x26ca544c1d30b25) (w 0x2a361c28a8b93f6 0x194a547c2f50709 0x26743984a918b4e 0x1a9635287108e63))))) (q (q (q (q (w 0x298a4cec6290d0d 0x1df2531c2030416 0xd0434546a58d4a 0x115c2ff4a938c52) (w 0x2a5e17a8812952b 0x149c50cc5451431 0x2a6e25986429533 0xe0454ec9fb05ad)) (q (w 0x2a86161868a953f 0x14a24cec5e11339 0xefc50c4aa38286 0x1a341658686954b) (w 0x2aa62568494954f 0x17c2555c463087d 0x178434646058c0a 0x2abe2db8606955b))) (q (q (w 0x1cf2558c4b50d19 0x2ace38c873d8f2e 0x1cb255ac6290ca1 0x14f44f2472d8f2e) (w 0x2ade233856c93cb 0x2ae604b809b105d 0x2aee43b82650f79 0x2aea55ec24f04ce)) (q (w 0xbe44644abb929e 0x2b061e0843e957f 0x13e4561c3bf09a9 0x2b1e246852c958b) (w 0x1102564c7910ec9 0x14fc1d54acb8796 0x27d64fa864e959b 0x2b3e01a803909ad)))) (q (q (q (w 0x10e2568c4b10755 0x10642944ad3877e 0x182c10685ce95ab 0x12cc1d54ad78c0e) (w 0x13cc27c83aa95b3 0x2b6e1e684d689e7 0x2b761d584b10a51 0xeaa56fc50b0755)) (q (w 0x6fc1934ae187de 0x2b8e29e8acc864f 0xa32572c4e70ca1 0xc7a146c28f037e) (w 0xaf418f428f8412 0x197410885cc95cf 0x11844f745cd8cb2 0x2ba6233843893df))) (q (q (w 0x42376ca0d0dd9 0x29bc38c47cb8f96 0x191a38cc39f0006 0x42506c6830596) (w 0x11cc1d541b98372 0x2bae2b7862094df 0x1a1a576c5a50cb5 0xb2c1b24aef8966)) (q (w 0x15fc2b943658d06 0x25ce4b985608ae7 0x134a3c0c7590f01 0x13dc4d64af1891a) (w 0x2bce25a861e935b 0x158257ac4890a52 0x15043454af789c6 0x171c27f865895f3))))))) (q (q (q (q (q (q (w 0x1964108865c95f7 0x135c1f784d295fb 0xb5c4fd838495ff 0x2c0e03b87aa9603) (w 0x1a6c0db4b0590c2 0x2c1e15686150d37 0x2c260b58a050985 0x158211dc23b131d)) (q (w 0x14bc0b5898f92fe 0x123456385270246 0x2b5656a852c9617 0x2c36064833b028d) (w 0x189a587c0df02d5 0xfb42d04b11853a 0x1942064b1387ee 0x5ba58ac5290a4e))) (q (q (w 0xe0258bc2d71416 0x186c3214b19869e 0x27dc1c04b1b8586 0x17ce21185f293ef) (w 0x2c762d286290c99 0x159258fc5b50c19 0x2c8e2628b21943a 0x141e28685070755)) (q (w 0x2c9612f85a50c19 0x2c9e18183850ca6 0x29ba56fc50515bd 0x91c2f94a6f88da) (w 0x5b2594c60d0c0e 0x2cae03c844b1312 0x135a596c12902d5 0xc44ad4b2f8796)))) (q (q (q (w 0x17c21e4b31887e 0x1e043ab4b3380ca 0x1e0614e86208eaf 0x16a62d484530bf1) (w 0x10b259ac2910c45 0x27fc3a44b37946a 0x2cd259cc2d713ff 0x2cd632882d70c52)) (q (w 0xb5a59dc29105ad 0x2cfe0b58b3d9416 0x2d062618a0502dd 0x3b45a1ca0702d5) (w 0x77c2dc859c968b 0x2d262238564968f 0x2d2e2b087570bf1 0x5aa391c723073d))) (q (q (w 0x14bc2b04b4d8246 0x1be64c386f8969f 0x218454082d70ac2 0x2d463008658930f) (w 0x1d225a9c0ed02dd 0x3b416447498eb2 0x110c3d4880d00f2 0x21a42b681990306)) (q (w 0x1d6c4b18b188593 0x1c0638b87009633 0x2a7a5aacb2710c9 0xb243e64b5781da) (w 0x133c01b84d28593 0x10f4019843896b3 0x2c6658c856096b7 0x2d6a5aec0ed1019))))) (q (q (q (q (w 0x27a43454b5f88ce 0x136427382c896c3 0x2d641ea84ce8593 0x2d96224856296c7) (w 0xf5e21c8b5b07ad 0x17f25b3c97f02d9 0x13ec2e64b698892 0x2db627d856c96d7)) (q (w 0x2dbe211841b0a4d 0x158a5b8c4570ac5 0x17e43be877f0eaa 0x1dfc3aa856496e7) (w 0x3b40b5477d8efa 0x108c210856c96eb 0x1c843a7878696ef 0x16325bcc39f0c5e))) (q (q (w 0x1d142614b7b8b4e 0x8143304b7d8ea6 0xe7a5bfc5bd0b3a 0xe41e9471d8e3a) (w 0x168a5c0c59b0b3a 0x26142d14b83879e 0x16d432c49858b36 0x2e1e018843e970b)) (q (w 0x2a0417c819b0f99 0x18c43434b8990c2 0x1f325c6ca191717 0x3f428e4b8f81be) (w 0xe7a5c8c4cf09ae 0xb0c32347218e42 0xe025c9c61f0c4e 0x25e43264b959502)))) (q (q (q (w 0x134c07987cc972f 0x21925ccc4d909e2 0x28d42b14b95972a 0x112c03c8b9b885e) (w 0x1dfc364816c973b 0x1e421887358e6a 0x120c559839e973f 0x26364c685649567)) (q (w 0x20325d0c1450a59 0x14bc2b14ba386e6 0x2e9e1ae8864974b 0xb5a5d4c0df1645) (w 0x34c25d4bab81da 0x12ee2a2868681a7 0x2eb64398b7b10ed 0x2ebe329896b0701))) (q (q (w 0x2eb44a88a450ec9 0x153c343476590ee 0x2eb60768860948b 0x133a5d8c9e90d0d) (w 0x16d43034bb38796 0x2ede50484c0976b 0x5b25dcc30313ed 0xbcc1c24bbb80f2)) (q (w 0x2fe05f8a4e977b 0x7a22b9c1b30ae5 0x161432141e9835a 0x19162c286448c87) (w 0xa922bac1b30ae9 0x6bc11142a58362 0x8960d782248447 0xa8a320c5850c81)))))) (q (q (q (q (q (w 0x161432342a38362 0x89e0d782268c8f 0x172a2f8c5830be1 0x16042e445cb8b02) (w 0x17462c085d08b93 0x26fa2e7c5810b9d 0xdf455d49bf8362 0x2ae60488ab8949f)) (q (w 0x2a6a530c1ad14c1 0x161458d4a9b8b0a 0x283625a8a0c9577 0x18ba2d8c5790b61) (w 0xe4c1de462f8afa 0x10161ca8404877b 0x16ca10fc1a7043d 0x6a414945b38af2))) (q (q (w 0x75e0d281d68527 0x762241c3970905 0xe4c1dd41d9834a 0xee61c983b88777) (w 0x18120d5c1ab0ae1 0x15f458345718b06 0x8760d3821c8c0b 0xa34ec69d0005)) (q (w 0x1a54001469f8d3e 0x1a5e34b80028d2b 0x6da001c6990005 0x1b440db46998d9e) (w 0x1b4636981b68d9f 0x6da369c6d5036d 0x1bdc15d41b78dae 0x1b5638d839e8577)))) (q (q (q (w 0x19c21cfc71f073d 0x1e7433846d78f36 0x1b063cf86c08ce3 0xaea35cc7910d71) (w 0x1dfc35942bb8f22 0x1aee3ac86ba8d67 0x1af235bc7170d6d 0x1e5c39246bd8e2e)) (q (w 0x1b6e3cb86da8def 0x1a52371c7970dc5 0x1e6436746958f32 0x1b563cc86d48d9f) (w 0x1b4234bc78b0d2d 0x1e2c38e46d18f16 0x1c6e3bc875c8e2f 0x1b4a001c7790005))) (q (q (w 0x1de41cf46d38ef2 0x1abe3a786ae873f 0x1a7238ec74f0e51 0x1d3c390469d8e9e) (w 0x1ac638486b08e3f 0x1bd2370c7090dc1 0x1c2438146f58e12 0x1a7e384869e8e07)) (q (w 0x420d6c1ad0021 0x6cc00841bd837a 0x6be0d780108367 0x420d8c1b10021) (w 0x202c00841bb8376 0x1c8642580108e13 0x42392c8570021 0x216c008472990a6))))) (q (q (q (q (w 0x4642780108e9f 0x72a004c0090395 0x3c0e5400d801a 0x15dc1cc81aa801f) (w 0x72e2bf85748357 0x28322bac4ad1575 0x10842b845778b0a 0x18160d486048ae3)) (q (w 0x1c7a3acca430b19 0x25f226ec4e509ba 0x173c306475d976e 0x173e5358247037e) (w 0x21f216fc2df137d 0x1dfe31b87798cce 0x21c41d584890c3e 0x6c23c5c8750ae6))) (q (q (w 0xe023c8c00d0012 0x1a942fe47978686 0x1a7437947998706 0x21945dc87cc8f37) (w 0x56c0a381890306 0x2e4c34683410676 0x189c064887110f6 0x1de23cec61f0c52)) (q (w 0x15b426c879d0c62 0x149c204841b082e 0x21d42b98ad50c3e 0x14aa3cec53f074e) (w 0xcf4295479f8812 0x130a405c53f082e 0x60c40680ed1672 0x15b45c484d90a32)))) (q (q (q (w 0xa4414e88611016 0x11f43c5853f074e 0x202e43d848d10d6 0xecc43082c90eb9) (w 0x116c43b886906de 0x130a164c87308da 0x3b43aec6511412 0x20341b788611712)) (q (w 0x15b426c85190306 0x202c31086290592 0x11f429f83a70ae6 0x1e2c3ce848d10d6) (w 0x19bc43142c990f6 0xb2643a82c91017 0xecc0b88b9f1019 0x1ea429588690246))) (q (q (w 0x110c237841708b6 0x212e29f88730ada 0x21f4432835315f1 0x1c0416b866705e6) (w 0x218407084c30e96 0x1884427c291053a 0x199c431887d0c62 0x136428787cd0cde)) (q (w 0x123443582c91096 0x15cc43a879d08fa 0x101c1eb42c98f16 0x137626e81b68f17) (w 0x2bca3cec5e915ad 0x12b4313484b8956 0x1cd421948538c42 0x216e0b6880c90af)))))))) (q (q (q (q (q (q (q (w 0x181c306824714d5 0x283640588749413 0x14f43118529067a 0x21d43bf88710756) (w 0xeac24488710756 0x9242f8477f90e2 0x2aee5228a438d16 0x5bc07580e50d3d)) (q (w 0x2c1e1a686a095e7 0x17f258dc6331709 0x1841124b3994ba 0xe144b58652976f) (w 0x181c12f85a512d7 0x244174bb98c16 0x188a5dfc00d001e 0x16825e0c29108fa))) (q (q (w 0x10ba5e1c5a5039a 0x1e422687358e6a 0x2c7658e8606978b 0x1a32575c29115d5) (w 0x199c43e8bc786a6 0x273c1b48bac9793 0x21d45e4880a975b 0x29325e4c77f0a7e)) (q (w 0x2184540807901da 0x21940a0836f101a 0x21d45e4894f1016 0x21a4246886b0f52) (w 0x116c293852b10ee 0x11bc20b842108da 0x2f2643d877f0a7e 0x2f1443b838d0c15)))) (q (q (q (w 0xffc203841b10d2 0x123456a85270246 0x66c3d4880d0a32 0x15b41d3819d0312) (w 0x1de443a438d8a7e 0x2f1620d868c8ef3 0x1a342dc82430515 0x2f2e2f486070c16)) (q (w 0x113421785d50bf9 0x29743858a3300f2 0x51404e4bcd8e22 0x101c4f5843d16b6) (w 0xe141b78a80979f 0x218c5e78869179a 0x2f2c43b8a4f0cde 0x66440687a90ef2))) (q (q (w 0xb2443a85190306 0x14fc2b6887b074e 0x1dfc5e4838d10ca 0x404083882e8593) (w 0x18a41a089f6979f 0x106c3bc8bb10d1a 0x12343e685270606 0xe3443282c909fa)) (q (w 0x14fc438856d09b2 0xb265e4887b0efe 0x48c1c6c47d0a51 0x105c2934bc98986) (w 0x2f4629f8b6d091a 0x202a5e9c0df1611 0x21d45e9880d0282 0x136428787cd0246))))) (q (q (q (q (w 0x149c295856d08fa 0x1de45c5841b0842 0x14fc1648bd110d6 0x124c55c42c98efe) (w 0x2f561e884d68eff 0xe025ebc5051635 0x3843ae4bd992c6 0xc5418c8bbe8ebb)) (q (w 0x1cc42164bdb90e2 0x12b43454bdd8bf2 0x2f861ac868a97bf 0x130a5f1c0d909a9) (w 0x17842fc4be581c2 0xc40d64be78d0e 0x1d7617c875c97d3 0x2d025f5c71f0edd))) (q (q (w 0x19425f6c4e701be 0x1e345f7c3811526 0x1d2c3a1896317e3 0x1b3c3b685b097e7) (w 0x2fde273878e97eb 0x269e2628073134d 0x20ba5fcc66b10e9 0x1942698b590186)) (q (w 0x1e3a5fdc5270a52 0x2c3c5e986c70c26 0x2ff603984408f1f 0x14945998b5b105d) (w 0x203403c8bec97ff 0x30060cd81890f9a 0x2c9a601c66d10c5 0x1b1c36189690e16)))) (q (q (q (w 0x4fc09d882e980b 0x30265218686980f 0x48c2944c0b8c76 0x303e091852a981b) (w 0x2fe443c4c1187fe 0x1a1a609c2c917f3 0xffc2934c158c76 0x1c541c24c1788fa)) (q (w 0x306616586428e2b 0x1a3260dc03309ad 0x187a60cc6871832 0x274c2b24c1d8c6e) (w 0x21c45df4c1f8e26 0x30864b98864977f 0x97c1218bbf06b6 0xd04303860b0b72))) (q (q (w 0x17a43438689083e 0x287650e84c09847 0x16c2612c0210779 0xe044324c2783fe) (w 0x182c121868c9853 0x2bbe2588aee9857 0x7dc3274c2d9832 0x166a2d7c5af0bfe)) (q (w 0x181a617c3c50b6e 0x1822618c3f107da 0x482619c60b07ee 0x30942164c35859a) (w 0x97c1c24c25885e 0x30e6144860c986f 0xed4262801d0865 0x194c159862e803b)))))) (q (q (q (q (q (w 0x30ee243861e876b 0x30ea61ec1df0b41 0xed43264c3b8c6e 0x30fe31c8620876b) (w 0x2822620c1d70b25 0x120a621c3a10b6e 0x311626084c5016a 0x309e3268c270ca1)) (q (w 0x14ee38b874d0a75 0x1c5e1e880fb09ad 0x10c421680570809 0x10b6224856480af) (w 0x2fea3a6c10717a9 0x1a843b84bd5891a 0xe044ea856097f7 0x2bfc17385a0988f))) (q (q (w 0x1a42624c3c50b6e 0xdbc4314c4b809e 0x313e1ff842e989b 0x130a628c6770701) (w 0xfc42ce4b219642 0xce43464c538b46 0x315e1b7886098ab 0x149c58a841b18a9)) (q (w 0x199c43e84290a52 0x316643a866f10c6 0x316e06c86cd02d5 0xd9c4328a8117e5) (w 0xdcc40680ed0986 0x21ac43d836f10c2 0x218c333887d14be 0x316423e88750cde)))) (q (q (q (w 0x20344c78b7498b3 0xb6a62ec1230282 0x16bc17781d90526 0x120c24d8c270ca2) (w 0x1d043b886f10dbe 0x10ac34f80030d3a 0x130c00e84c5024a 0x29744b4816b02de)) (q (w 0x1b343808a330e86 0x1d6c3a887550ea6 0xdcc40680ed0ac2 0x14b41ff840d009e) (w 0x219c1b7886118ba 0x21ac43d8429105a 0x2fe42c3861114be 0x1524297866f10c6))) (q (q (w 0x1fbc4388a1907b2 0x199c43e8c590a9a 0x2df42b045af90ea 0xdcc40680ed16fb) (w 0x16bc23e836f10c2 0x19bc4318c590a5e 0x16be52f886b10ea 0x218262ec66f10e9)) (q (w 0x504406836f168a 0x21cc1d985290246 0x21ac52f85af141a 0x317e0338224941b) (w 0xd0c4b94c618482 0x313662e8c4c98c7 0x20340768291130d 0x21841b383730c4e))))) (q (q (q (q (w 0x313462e88630ae6 0x2fe42d78a0d0a5e 0x261e43d886b14be 0x30e2506c5390ac1) (w 0xd4c5ca4c658b4a 0x2d3c62c4b958682 0x11f426087450ea6 0x16bc43983b3130e)) (q (w 0x135a2d7ca5f10d6 0x1b6c0eb498781b2 0x26b41e383aa8db7 0x319e19d868c98b3) (w 0x135c1e885730c4e 0x106c43e851d01f6 0x2c5433383a1074e 0x218c0a1882f10ea))) (q (q (w 0x14a4293806518ba 0x10a45fc848d17aa 0xed2634c5af0aba 0x1ddc3c485e7073a) (w 0x8d40fb82b30d42 0x25a42ff897d0ca6 0x2d2c3aa875314ba 0x5aa11ac5a70abe)) (q (w 0x1c0459d439d93be 0x218417c82d68bcf 0x2cee148829d0eef 0x2cec311867f0c0d) (w 0x1f342b0875b0e02 0x14041fa83fb01b2 0x31ae29784cf09ae 0x15cc30f867f1861)))) (q (q (q (w 0x31aa618c48d078a 0x286461884cf09b2 0x123443d88710ef2 0x18a42b38c569863) (w 0x1d6c3808b3b0c46 0x140406c855f0f9a 0x14bc26784d709b2 0x174c3b245678892)) (q (w 0x21bc11a8b4b0baa 0x21cc2d38449105a 0x174c43a4b3b90ee 0x2b1c1ff876517ba) (w 0x2cec5cc882f028a 0xf1c1e288730b4e 0x19cc50c8567075a 0x30c443b84490ef2))) (q (q (w 0x218c5fc8611091a 0x21c4634852f18ba 0xe122b3c5af10f6 0x3cc41745af8e16) (w 0x32c24a476581f6 0xecc2604b3b8a56 0x15b42398c129733 0x30c61b3886297bb)) (q (w 0x21b262bc5e91831 0x2e2262ec5671826 0x258c634c38506de 0x21944a785fd0f06) (w 0x31ae2b3886d10f6 0x32c636c40d0a55 0x31be58a84950016 0x31741d183a10852))))))) (q (q (q (q (q (q (w 0x21e46358c0298e3 0x300c3368c309807 0xe8c43c8c190bc2 0x11d45ee88770886) (w 0x1de463884f90ada 0x15042b3886d18ba 0x21e62b3886d0ef2 0x13642868b8f0985)) (q (w 0x300e1ab8bbe971f 0x213a549ca930701 0x2d52427c47d0c36 0x1034033833f06a6) (w 0x1d0c29589630f1a 0x2f4c5c781230e96 0x11f44278373101a 0x21d43378863162a))) (q (q (w 0x13e4286886b0f9a 0x10a42398bdd09b2 0xb241d0877910f6 0x2d562b3886d10f2) (w 0xdcc4068bcd18d1 0x218c6008865129e 0x21d458a866f08fa 0x10a42b684750f52)) (q (w 0x21e416483a110f6 0x2d5443b856710da 0x2f345ea886a979b 0x26742fe4bcd90f2) (w 0x1c444b48a5d0ca2 0x113418183850e1e 0x6243d48865129e 0x2fcc432499d830e)))) (q (q (q (w 0xcfc1b783531712 0x48c295840d00ce 0x11f45c78bd3109e 0x21ac26c83a1162a) (w 0xb2428687cd09f2 0x21d4337886310ea 0x14343e6899d101a 0x2d5443b8bcd09b2)) (q (w 0xb243bc887b0852 0x213e2b3886d10f2 0x213a43cc6a10f11 0x159c43687790a82) (w 0x152c2a383aa8acf 0x15c3968a20909f 0x1cb65f585b280af 0x1a1a4cec03903d1))) (q (q (w 0x26742cd4b558bd2 0x12a44cc499d8b3a 0x1984170899c971f 0xeaa5e6c59d16fe) (w 0x13d41d54bdd8b82 0x16ec2cd4beb89fe 0x166c1f78b809803 0x144428483aa9703)) (q (w 0x30366068b749833 0x107c4a94c3188fa 0x2cec29349538962 0x31761628bbe9677) (w 0xe02634c31b0cc1 0x4cc2944345868a 0x31c62da8bcc98d7 0x2f9e2d2865517cd))))) (q (q (q (q (w 0x31ce31e83550d15 0x76263ac143105d 0xb2c3224c778dba 0x19161b0868c8597) (w 0x304a63cc3110cc1 0x10645b64c138746 0x3844304c7b882e 0x31f6188831d0f9a)) (q (w 0x31fe1af8361177d 0x133a640c4430c19 0x124c3134c8387e2 0x310e1fa8c42990b) (w 0x2f62643c2490d15 0x3740b54bd98682 0x322e2a48b8a9913 0x2e2c22485e11695))) (q (q (w 0xfec2da8a1910ee 0x323626c88710b4a 0x323e2468b6f17d5 0x21dc224877d17cd) (w 0xeaa3bec4d90b6a 0x14bc6074be7883e 0x12346418a189923 0x2032641c87117aa)) (q (w 0x38406f886106ee 0x188a649c5110f9a 0x322a64ac6350532 0x2e8a645cbeb191e) (w 0xa7443082d701da 0x2efa5d1c2eb0522 0xeac5c58c730bde 0x31f464988711432)))) (q (q (q (w 0x188c23e84a90986 0x1d4438087431746 0x21ac31884d90eb6 0x218c2b088711916) (w 0x21b4646865b0cde 0x2fe43bc863109b2 0x130a646c8750ace 0x27cc3a182d71782)) (q (w 0xc4443083810e16 0x2f6c5df886518fa 0x1df432d82eb058a 0x2e2c34583410492) (w 0x13644368c8d0a5e 0x1de4645886b0c62 0x1df6438856717f2 0x2e2c2f4895110ed))) (q (q (w 0x163450c83ab0bb2 0x2e8c32d85a507f6 0x276c3b3866f10c6 0x13043a587470e02) (w 0x187c310847d0952 0x1df443985730766 0x18c443a8c8b10d6 0x2fe443884d90ef2)) (q (w 0xe023bec86d0ace 0x17845b94bc18692 0xe045d38bbe96e7 0x258c3448341058a) (w 0x157c5a5875b0bc2 0x275c1c04b4b85d6 0x1a225d3c2eb0682 0xc6c4328ba716e6)))))) (q (q (q (q (q (w 0x21ac5a584e30f9a 0x2bf443684491906 0x18c432c85a50cba 0x159c3bc8bf90efa) (w 0x2dce2f586889697 0x2e2a5d3c2c51805 0x28645edc3ab0bd2 0x15cc30f8c038912)) (q (w 0x21dc2da85c118fb 0x18c432c88711696 0x159c5fc877d0ef2 0x1a2c1248c5c9697) (w 0x19745a5852f1716 0x1df43bc863115fa 0x4223bec56717f2 0x15042b64b4b800a))) (q (q (w 0x18c432c83f718bb 0x1df4164850b0ef2 0x166a2b3c56717f2 0xfbc1eb477d8796) (w 0x2ae442d43d78872 0x101c59d4c8380e6 0x48c603885a991b 0x1cc260847d0a5a)) (q (w 0x10e421e8b5b075a 0xf344cb84d490b7 0xe8c31d85cc932f 0x323e25683aa980f) (w 0x324e0458087105d 0xeaa5f2c4e317c9 0xe9c6464c0b9816 0x286460a83aa991b)))) (q (q (q (w 0x325e0b7880c982b 0x2bce0b6812715e5 0x130c26080250775 0x3640ba8c969933) (w 0x18421e417580e6 0x13543b287cc992f 0x2ffa3b2c4d909e2 0x25e42b04bff8196)) (q (w 0x9b413886a092f3 0x7a264ec3851937 0x5d44cd4c9f8062 0x21c45d98b2f09ea) (w 0x1d6c366848d0796 0x3286246861e89eb 0x159c43484f50ae6 0x2fe443d87790c62))) (q (q (w 0x2ffa27ac86d0ac2 0x266c32e4ca38842 0x1cc31185451746 0x5bc23e83ad0a52) (w 0x3b426184c5169a 0xdbc1b98861101a 0x18c4438866f10c6 0x1d6c38086cd10ea)) (q (w 0x159c43487510e86 0x2e8e20c8ad0969b 0x101c28f8a431715 0x2d342b04a438c62) (w 0x21ec3bc84f510d6 0x203227acbf910da 0x2f3c082840b1616 0x2c2e06c856710d2))))) (q (q (q (q (w 0x218c1b38a811669 0x1d4c38089690cde 0x158459ac8610eb6 0x123459780d91616) (w 0x2fe427a886d10ea 0x320a5a6c56710d2 0x2cd25e7c1230286 0xa7404b886116ba)) (q (w 0x2cd62b388691362 0xdbc3148a810ca1 0x25a459a8b5d8c46 0x19bc43183670ea6) (w 0x16842d28a94994b 0x324c01887a9129e 0x102c6528493105e 0x1d6c366885b087e))) (q (q (w 0xd9c3aa8a5d0e86 0x21d43a8866f10c6 0x168242dc56710d2 0x2f0c3294a958b4a) (w 0xa744308a811366 0x1fba5e1c8650522 0x1534050897302a2 0x320c29587a9129e)) (q (w 0x11040398bcf1926 0x2a041c24bcf90ca 0x2c4c23281e7129e 0x105c20583ab105e) (w 0x2d742498489179e 0x21c442d84431786 0x1c0435b86cd12c6 0x21943a989690eb6)))) (q (q (q (w 0x21d4337886306ce 0x14a25aec56710d2 0x286423e8a4718ea 0xeb41e783c10982) (w 0x1d0c337886316ba 0x21a443a88710ea2 0x3242944b5d8ace 0x21ac5ae8560979f)) (q (w 0x13d443b886d169a 0x187a5a6cbf90ef2 0x25a44be86290ae6 0x2d7643988770ea6) (w 0x1b6a63ac48d0ac2 0x7dc2c7869905a2 0x17e42ff85d30bca 0x169c416886f046a))) (q (q (w 0x10fc64987a8846b 0xedc11a844308ae 0x130c26082b3075a 0x11f4249897d0ca6) (w 0x1d0c3b18a5d12d2 0x1d443aa875316ba 0x169c308856710d2 0x19cc2b0887710e6)) (q (w 0x1de45a68c7510d6 0x8d65fc886d09ea 0xace248810109a5 0x14b21dbc6330c3d) (w 0x1a2a27ac4930286 0x19bc4318a19174e 0x196432e88710b76 0x18c411a84d915fa))))))))) (q (q (q (q (q (q (q (q (w 0x21d443d8bf90ef2 0x187c52184388ba7 0x17342b983f107ee 0x1de431886590ba6) (w 0x159c434887110f6 0x173611a84d917f2 0x21c44a58aa517a9 0x17343248a5f0ef2)) (q (w 0x159c434823509b2 0x181a11acbf910da 0x16d44f385cd8836 0x117454245d388ba) (w 0x118c2e08a088db7 0x118c569486f8756 0x290e244861e90e7 0x97c1a083891841))) (q (q (w 0x11742f4860b0d12 0x2a1626c887117d6 0x2a961d08c230f15 0x21944b2c9650eb5) (w 0x1f34175838b15ee 0x296c288865b04be 0x824306438b8b82 0x2efc2da865b15a7)) (q (w 0x187c2f582bf0ae6 0x12a4577868b0c46 0x21c455283ab0962 0x2bbe3188a8509b2) (w 0x196c17583871851 0x1d6c300834112c6 0x254c2af8b8b0d16 0x21ac1c58aef0886)))) (q (q (q (w 0x18c443884d9150a 0x31f21c3c56710d2 0x17045c2863110e2 0x1de41c386310cb2) (w 0x8d45fc886d10f6 0xe841d38512870f 0x1a540f88c768717 0x13c07789b3070a)) (q (w 0xdbc4d888611502 0x2194148882d10ce 0x20b61fd85128abf 0x173a542c3671785) (w 0xafc15145cf8836 0x17362e68a0895df 0x14a22e7c5cf15ad 0x48c3f7847d109e))) (q (q (w 0x2dd44318b2d0986 0x21841b389cf175a 0x188a5a6c87106d2 0xdbc5428a81156a) (w 0x2eb44d3816e950b 0x123426b49cf939e 0x15843ad86cd02ea 0x10fc21c80630eca)) (q (w 0xeaa5aec56710d2 0x2b5c2f485731876 0x21a44388b5d0796 0x1f325aec6490ace) (w 0x13dc06c82e50eee 0x15cc1488bb3165e 0x121c61d87010c46 0x158c1d5875b0c6e))))) (q (q (q (q (w 0x21c45ae844308ba 0x2a923bbc56710d2 0x159c43485e9163a 0x320a552c64914be) (w 0x14a431181230192 0x18dc21f84891432 0x1a2a58ec8710756 0x318c1a087ef0ab2)) (q (w 0x157c12f88630706 0x16542c383cf0c1a 0x2d430f86230ae6 0xeb426084c508fa) (w 0x2a941d58637163a 0x21a443889cf10ca 0x1b344b1886b0ace 0x1d443a1875b0e02))) (q (q (w 0x297c2b0875312d2 0x202a2acc6490eee 0x21ac5a68489150a 0x1d0c3ad87010d9a) (w 0x15843a989690ea2 0x21d4324877714be 0x21a42ac845d0756 0x290a3f7c8710ace)) (q (w 0x202a542c6370ae6 0x11f405a86230abe 0xeb41e784c1098a 0x2a142c38b4d0fde) (w 0x11741d5863710ea 0x1b3438087430ab2 0x15843ad875112c6 0x21c43bb886b14be)))) (q (q (q (w 0x2d62b388690c92 0x1b340ba848d15fd 0x18c3b285610eb6 0x118c1df843f0872) (w 0x5d62b38869016a 0x20bc31c829b0c45 0x17ac52a8031177e 0xa6e2db86070b42)) (q (w 0x15cc3138b351015 0x10fc21c80630536 0x21d42b3886908c6 0x157e1b7880a8ab3) (w 0x2ae440680ed10c2 0x156423e84930986 0x1d443a1843f10ea 0x297c05a84630ac2))) (q (q (w 0x21a40ba886b0c92 0x157c54045598ace 0x294c43a825f070a 0x15641e083f10786) (w 0x1b343a189cf10ca 0x15843ad875112c6 0x21c40ba886b14be 0x2d423183a30c92)) (q (w 0xe1c3bc856710d2 0x2d65fc886d046a 0x1a2c312833b0a51 0x1e1a0bac6370912) (w 0x13842b242358e3e 0x15661d68a68870f 0x13142b2855f80e6 0x1b343a189d302de)))))) (q (q (q (q (q (w 0x18963ca878d0f26 0x2e0a3b2c48b0a51 0x124c635477783ce 0x79c1e785a08f27) (w 0x16dc5c385a08fdf 0x20bc1d583cf08c6 0x14a420584070912 0x2eca432c8710a56)) (q (w 0x273e1e584d5018e 0x294e06580c3165d 0x2a162cd83fb1309 0x315a552cb970ac9) (w 0xc743304ab9874e 0x300259ac5bd163b 0x4ec4064b4d8782 0x1cc0918c8302da))) (q (q (w 0x2e0e30b898496bb 0x10fc5cbc4431325 0x20bc081802f101a 0xf2c5978a5301b2) (w 0x25dc53a4bad8246 0x2c2c406886102d6 0x20bc26b810301b2 0x147431480c9077e)) (q (w 0x15cc61d861f0c4e 0x48c27b87cd175a 0x291c294887b080e 0x123426c8c8b0a4e) (w 0x14bc436887117aa 0x21a43bc8bf9016a 0x328c5b749778ace 0x1a2c12485f113d6)))) (q (q (q (w 0x2eb63188b8b1617 0x149a585cb0b0d0d 0x2f0e20389eb17fe 0x124c29481431015) (w 0x216c4d487a91926 0x2f0c1d583c1087e 0x2d4297886d10e2 0x1de443a897710d6)) (q (w 0x1ea62b3886917f2 0x218c1b783671501 0x1d4c4b4866f0ca2 0x18dc3d484430aca) (w 0x2eb443d8b0b0c52 0x2d4297886d10ee 0x21a45fc877910ea 0x79c52047a98ace))) (q (q (w 0x20bc1518bbf079e 0x188c19c80c9057e 0x2ffa417ca470a52 0x124c1d5886508c6) (w 0x17ac2f4882f0912 0x20be43886870d16 0x166c20586170535 0xf042db8439087e)) (q (w 0x18dc4388bc30756 0x1ea441786370db6 0x1de405a852f10e2 0xa6e5fc856710d2) (w 0x297c3188b851759 0x159c434829b09b2 0x1de405a852f10da 0x202a14dc97717f2))))) (q (q (q (q (w 0x1a2c43a8621066a 0x2fe42b980b50a5e 0x189214dc29b0ef2 0x2a04406865101da) (w 0x19bc431836706e6 0x21a44368c4d10c2 0x25dc43588750ace 0xa6c318887b0c52)) (q (w 0x17fa14dc77917f2 0x115c4d486258eae 0x20be1e1843e8f53 0xc6c5d3824906c5) (w 0x1f343458c7f062e 0x18c45c58afd0cba 0x21ac26c8a5f09c6 0x1de45fc89770536))) (q (q (w 0x2d605a852f10da 0xa6e1df8491099d 0x2b7c27d853f1675 0x12341df84ce90b7) (w 0x2e543148af890c7 0x1b0c4b4870b0ca2 0x1dfc40648658d8e 0x21945ae816f0a52)) (q (w 0xdbc4308b8901c2 0x13e4435887b09b2 0x1cc28687cd0a16 0x2fe416483ef087e) (w 0x27bc3bc85410ada 0x159c43480b51826 0x2d643a880b10e2 0x1962164c63d0cb9)))) (q (q (q (w 0x37458b456792a6 0x1dfe31c868a8ef3 0x1f361d584230c0d 0x17a430386550d0d) (w 0x202e20b8b3a8cab 0x1592406c541156d 0x107403746258c4a 0xd406381ac80df)) (q (w 0x21b61e684d490cb 0x1b62438c6671121 0x7dc11984130942 0x2c62119c15702aa) (w 0x14e44b946d98a72 0x10dc2964875869e 0x225a21bc48f09ae 0x149422048778606))) (q (q (w 0x1354254899a90f7 0x21fa4bbcadb079a 0x102c21e4a418cd2 0x13c41818c4694bf) (w 0x2c2e37282549503 0x2c66095812d0d3d 0x1a625aec2fd1781 0xeaa5c4c26104c6)) (q (w 0x15b42a8c5550aa2 0x28fe2388a3e8aab 0x2e561308263036d 0x2234007800d1065) (w 0x5f44074ba78012 0x2efe283819e975b 0x2f0625984a90c3d 0x11025e1c1691645))))))) (q (q (q (q (q (q (w 0x12c45664bd58126 0x14ac0658526959b 0x2ffe1af868a97f3 0x10fa51ec0df1479) (w 0x21e43174c018136 0x28d651a842e90f3 0x145e28b83a30a35 0x2e9a11ac2350769)) (q (w 0x169c4b543b5911a 0x262c2c8451b84ce 0x262e2d3896b8ca6 0x2e9e12182470d19) (w 0x304e04580871065 0x308641989b11909 0x308e14c86350c41 0xeaa614c2430c15))) (q (q (w 0x315e4f58c4d8782 0x1e1c14986690c5d 0x10fa635c2ad0de6 0x14a263ac3cd0116) (w 0x118c21c4c779432 0x31fe16182a498fb 0x320e267886509a9 0x168c2d281cd14f9)) (q (w 0x9dc52b4c938b36 0x1bb412b4ca3837e 0x329620b847a8ddb 0xe1256ecad515b9) (w 0x3140d849fd93fa 0x14ac2558be6994f 0x32a61f68be78a5a 0x189c30f82c30545)))) (q (q (q (w 0x10fc5c784d49957 0x134c1f783d4971f 0x189a1eac48f09ae 0xb0c3134cad891a) (w 0x29c2161c48d0c3e 0xa8c3134caf8456 0x27f2658c48d0586 0x81c0f449fd85e6)) (q (w 0x1eda659c59b0b46 0x99c132890d08d6 0x32de1fd85a0996b 0x2b762698aff15b9) (w 0x10f265cc3cb0b45 0xeaa654c4411952 0xf2c6594cbb878a 0x7540e88a70997b))) (q (q (w 0x32fe13487ac83ab 0x1a62660ca59124d 0x1df448b46e38dc6 0x2ef2661c57f0b02) (w 0x2e3c5974bbd84ce 0x94a5c7c3cb1596 0xf2c2d046e58dca 0xfec1f884d4998b)) (q (w 0x1c2c4f982d4998f 0xb141c7831e9993 0xb2a665c65d15fa 0xcc2d142cb8d06) (w 0x15342954ccd8062 0x12ac2954ccf8262 0x25f2668cba1092a 0x74c4844cd38c52))))) (q (q (q (q (w 0x2aae1e18aaa99ab 0x335e1d5848918ed 0x118c50483f1087d 0x15145ef8c7699b3) (w 0x16d42ce4bdf8746 0x337604b87a099b7 0x1a3266fc3c1196d 0x17043034ce18bde)) (q (w 0x22b4334894299c7 0x339e33488f099cb 0x1e9a5cfc44d173d 0x1eca674c07b010a) (w 0x33a6674881700ee 0x17fa675c3b30861 0x33544444ced889a 0x112451a856499ab))) (q (q (w 0x33be1d98a3c946b 0x1fda678c0ed0985 0x33ce44f88170252 0x22b441281291001) (w 0x33de0768b1699eb 0x22da67cc449085d 0x17e42fd844904ce 0x22dc042881299f7)) (q (w 0x34004872499fb 0x2441b4cff9246 0x340600788a7001a 0x207c004800d0e11) (w 0x190a681c81f001e 0x34163468689096a 0x24006800f1075 0x10845354d07917e)))) (q (q (q (w 0x342e304860d1a13 0xea686c9790ca1 0xecc45c4d0f879e 0x2ac43214d119182) (w 0x321e64386869563 0x1902651c5eb1945 0x29bc30646419562 0x344e519842e9563)) (q (w 0x34562968ad50819 0x345e18a83190011 0x1a2268cc41b09e5 0xecc4424d1b8c62) (w 0x1a2c21185f09a3b 0x2d640844d1f8d12 0x11d41d54d2189a6 0x28643464d2388de))) (q (q (w 0xfa400c803e9a4b 0x349c35781b69a4f 0x8b605080a3045a 0x1abe043808b0e11) (w 0x34a613385a70bf5 0x34ae14082871a05 0x10c41f4801b007d 0x6e22580a30aca)) (q (w 0x51a1f4c5b50c11 0xd543444d2d80ca 0x170450c4d2f8c7a 0x31cc40f860d1a63) (w 0x34d633588269a67 0x159e40f86010acd 0xc5440989650ac1 0x196432d84d905d6)))))) (q (q (q (q (q (w 0x19624b2c52f0c7a 0x259440d89e90a16 0x159c699825f0c06 0x207c31e8c731a5e) (w 0x25963188d348acf 0x34d657e8d339046 0x254c69bc5c315a5 0x259432d4d39903e)) (q (w 0x170c69a88231a72 0x34e6335882292cb 0x15b269dc359033d 0x32042b24d3d94de) (w 0x204c1c0871313a6 0xbac18c82090682 0x13642e1865b0d16 0x34e669c88269903))) (q (q (w 0x32064b28d331901 0x1a345e38d2b1a75 0x143c23685e90c1e 0x207c640881b15be) (w 0x340c69a89650b86 0x286434545678ace 0x208a640c2c512cb 0x159c695c8110cde)) (q (w 0x34ce18c865a8acf 0x14a269ac4770755 0x15243434d3b826e 0x35061fd85d09a7f) (w 0x1d724eec9dd04ad 0x14bc346475d89ce 0x22c427387d09a87 0x225c27387ce9a8b)))) (q (q (q (w 0x35261fb85d09a8f 0x352e27084e70fb5 0x352c3f484e31221 0x23cc27887d88fd3) (w 0x237a3f4c7e91202 0x2d8a6a5c7d709c6 0x1f8a6a6c4cf07e2 0x189a6a7c90b09c6)) (q (w 0x11e46744d518ae6 0xe8466c4d5388ce 0x35562e18d0a99b3 0x345c006800f0021) (w 0x345e18c83151236 0x355e26783f10cc1 0x19626acc6cd02dd 0x16141d485810a2a))) (q (q (w 0x14bc2944d5b874a 0xe4c1d7872c9abb 0x2ab42fe472d8af2 0x22126b0c52f1abf) (w 0x1c26b1c8930892 0xa0c1da4d6580ba 0x214442427d84fa 0x18fe31f83aa8507)) (q (w 0x3494345842115b1 0x2b3256cc3f512a6 0xe9c28a4acd89f2 0x91c2b84d678742) (w 0xb2e25a82ca8ae3 0x17ca037c05d00dd 0x7d469345f38b06 0x23604686ae83eb))))) (q (q (q (q (w 0x1e4225dc6370975 0x185463546af801e 0x31ae2318ce28f23 0x355a651c1c71945) (w 0x29445c94ce389fe 0x301e1d48c069727 0x2f7a5d4c4e31751 0x6fc6aa4bdf8752)) (q (w 0x1cb61d9872c9a4f 0x5d23c5c3a10f15 0x6940ea41758a8a 0x216e282885a83ab) (w 0x4360868007021d 0x10c2087c2410be1 0x35561d9844b00f6 0x1882680c8a71a01))) (q (q (w 0x306a6abc8530c8e 0x1c0a34c1b805e 0xdc2d04d69800a 0x35b620186909ad7) (w 0x18222c8c3b30b21 0x24d26b7c5810b06 0x1a4a6b8c8f10766 0x314c2e84d7380ce)) (q (w 0x28643cf4d758b3a 0x2fec2d9479f99ae 0x35625c80d497f7 0x24ea6bbc0971555) (w 0x14b26bcc92d0b4e 0x1c26bdc1cb0c3a 0x19045b94427884e 0x1b412646418bd6)))) (q (q (q (w 0x3400781b280db 0x6b26bec57f0012 0x1b4c3834d7f801e 0x36066a388868e0f) (w 0x2d626c1c5a70c9d 0x49434f4d85891a 0x4dc2954d87824e 0x135c1f78ad09b13)) (q (w 0xf442d04ad189a6 0x12c432e4d8b8ae6 0xecc2634d8d8c76 0x357623e8d5c9b1f) (w 0x10c26c8c6671045 0xecc40b4d938886 0x139c0708a7c9b2b 0xc546be4a7d85f2))) (q (q (w 0x35f2699c65b1a66 0x426cbc3090622 0x246c007800d0012 0x3c00481ae9b33) (w 0x34004883e835f 0x221241fc8e5001e 0x23a26cdc8e703a6 0x18326cec89f0cde)) (q (w 0x170c6cfc66115b2 0x367a6d0c1c3050a 0x34926cfc6491982 0x368e31d83ab0bd2) (w 0x1a2c2f48d8d0755 0x367c2e08da30d12 0x196a6c6c6491982 0x36626cfc6890c06)))))))) (q (q (q (q (q (q (q (w 0x36966808da38cde 0x243a6d3c66b115d 0x36326d4c66b0ac2 0x16d44ce4d9f9b3e) (w 0x33fc3358d989b57 0x18c431e8dad801e 0x9fc6d08d9f0b0a 0x19b46804d8d9b1a)) (q (w 0x28bc67f83531b3f 0x33040078d7d0d5e 0x36341ad835d0c92 0x36be318865a9b43) (w 0x36c6337866d1271 0x369e6d88da71155 0x36342e18daf06a6 0x19b441b4d8d9b42))) (q (q (w 0xe3c6c64da18e4a 0x36ce32b86889b63 0x1a341c8856b0c1d 0xe466c68db11b66) (w 0x196431d867f1a79 0xe442c185e915be 0x17041c78b609b63 0xe442c18db10cae)) (q (w 0x28bc6d643919b1a 0x35f42c18b618d5e 0x363418a83190bd6 0x33fc3358d169b5b) (w 0x35f40d88d17945e 0x36c66c683150632 0xca468bc9bf1a2d 0xc5418c8d7d061a)))) (q (q (q (w 0xd4c3444db39b1a 0x16146d988a71b6b 0xc6418a8db10012 0x345a453cdad1b1a) (w 0x229c00685851b6a 0xc646be830d1b5a 0x248a186cd8d062a 0x35f46cc866b1942)) (q (w 0x160432c83a90a2a 0x161418d8391074a 0xc5418c830d001e 0x195c5b9430d9b1a) (w 0xd7413f8d8d0c12 0x1b2186cdad061a 0x19b4498406d844e 0x3b406e87d8844f))) (q (q (w 0x3c00488468723 0x37c45048a7801a 0x221a68bc7d11022 0xe461c887cf01be) (w 0x33fa453c907114d 0x74c4e24cff801e 0x225c0e989329b1b 0x36c6235860c9b5b)) (q (w 0x252a6d9c48d15b9 0x252a6dac3f107f6 0x35326dbc3ed07ea 0x165406281b10816) (w 0x212c6c2894b0c46 0x36d41d58ba3096a 0x14a456a8db3158e 0x2144c04db9891a))))) (q (q (q (q (w 0x214219498196ca 0xb626dec3b31b77 0x1546574dbf81da 0x2baa6e0c25704a6) (w 0x193c4d9858f0c52 0x163e4b486a31592 0xe02575c2670705 0x2144e24dc385e6)) (q (w 0x371e042816e9b8b 0x372613280771499 0x196237ac6f50f11 0x23126e5c5850b02) (w 0x20fa4a7cabd129e 0x2ef255ec317063a 0x134a54ec2f3153a 0x12cc28c4dcd818a))) (q (q (w 0xc9e0e283269b9f 0x20626e8c07702d9 0x14c438f4dd380ee 0xd261a48b069bab) (w 0x240a583c1990fb1 0x15410f4dd78cce 0x14d4298872280ab 0x94c02a8256843f)) (q (w 0x14c62768b4880ab 0x23ea5a4c5351ba9 0x1cc21f4dd58cce 0x376e2498aa29bb3) (w 0x2d6a6eec08b0f41 0x102c4324ddf8db6 0x297e0438a5e9bc3 0x196a6f1c18f11e5)))) (q (q (q (w 0x143c32e4de58b6a 0x18342ca843e9bcf 0x9cc6764de988ce 0x37ae0cd88f299db) (w 0x1a426f6cbd714dd 0x17846a14def81d2 0x29744e985fd0ac6 0x23ea6f8c7110e26)) (q (w 0x30cc50c4df38cde 0x37cc4504df58d0a 0x1b0c3858dc29be7 0x16f42b94df79912) (w 0xeac232882e9bf3 0x37f64f7856c9bf7 0x37fe18e85c30cc5 0x2a82700c1cd05a9))) (q (q (w 0x152460c42bf857e 0x1a2a550c6310cba 0x19fc32c4e038c62 0x170452d8c331c0b) (w 0x296c21183aa9c0f 0x6743da4e098c16 0x38c6f7419d80ee 0x290e31b8a429bdf)) (q (w 0x1b6a705c5e90755 0x2c4c5574e0d8c76 0x38463c2862e9c1f 0x384e040807d0d39) (w 0x206270ac0cd0545 0x67440c4e178722 0x12c4704419d8312 0x386626c856c9c13)))))) (q (q (q (q (q (w 0x386e30f84930545 0x2f7270ec9a304a9 0x17b6305860d0bda 0x17b4238c4711a69) (w 0xa1c14088428bdb 0xb1c162868897bb 0x387e07889d09a6b 0x2aba61fc295187d)) (q (w 0x127c3174e2188ee 0x183224fc64f0ca6 0x347a711c5b708ee 0x17141d54e258c7a) (w 0x321614f8c849c4f 0x2522714c4ad1629 0xe02715c93b0cce 0xbd43f84e2d85ea))) (q (q (w 0x1e6e3cd82929c5f 0x27da718c8711131 0x199c4614e338cea 0x2a3e1328a8e9c6b) (w 0x36c271bca0b1b7d 0x1afc0974e398b72 0x268c12c412f8d2e 0x1afe10b869782de)) (q (w 0x24f24d1c4430151 0x199c4854e3b8cd6 0x38fe03b89c49c7b 0x131a4acc95902d9) (w 0x1e6a720c393072e 0xe1205bc1a9016e 0x390e178879b84de 0x2cf60768b3d16e9)))) (q (q (q (w 0x272a383c70706a1 0xbb45ca4e4580ee 0x392602580a89c8f 0x392e33386651271) (w 0x33c2544c3b31511 0x171c3304e4d8e86 0x92412183e89c9f 0x39161328e449ca3)) (q (w 0x394e44785b51125 0x2a7a72ac4e1131d 0x145272bc2f301c2 0x197432d84b107f6) (w 0x396e143860c9cb3 0x203a72ec46b0b86 0x199c3f142838506 0x33da730c7eb1cbf))) (q (q (w 0x36444154e63810a 0x29fc43b87ce9b23 0x29fc55f87d290ef 0xe4407087c6957f) (w 0x19943f34e65897a 0x39a606f8dc69ccf 0x6ba733ce670fd5 0x293c71f41af801a)) (q (w 0x18f418b865c9cd7 0x39be0408d869cdb 0x39c6024831d0241 0x229a739c5eb0c15) (w 0x2672453c35706aa 0xd2c0db4e758406 0x26841c1830105fa 0xa1c3574e7784ce))))) (q (q (q (q (w 0xab405b4e798502 0x39f652889229cf7 0x23b273fc66b0e49 0x33fa476c8e90cd6) (w 0x36643358cff9246 0x99403d8a789d03 0x1f0417a87aa9d07 0xe0c1c082651d0b)) (q (w 0x2ce659c86c89d0f 0x42744c26716d1 0x230a745c7250cd6 0x19ac48d4e8d8cd6) (w 0x24c4335892c9d1f 0x3a243ab8b649d23 0x2f425c80d69d27 0x20041a78942817b))) (q (q (w 0x2d944ea89a08973 0x10542ea840493ab 0x10167448cf916ca 0x3a5629b85330e45) (w 0x288274bc3470701 0x19ac47d4e9989d2 0x74c4ee8cea9d37 0x138417a8c4693bb)) (q (w 0x3a7e05d86049d3b 0x3a862be85790c99 0x1a62751c5b50cc1 0x36fa0fec69103fa) (w 0xd2c34c49fb93f6 0x3a9e4fd83849d4b 0x343a719c67d1c65 0x10407c808b03ce)))) (q (q (q (w 0x9361a0824c9a1f 0xe02754c3db0779 0x37bc5c44e479c8e 0x38e61438e389d57) (w 0x3ab614385c51b61 0xb6a757c2ab016d 0x177421746fb8df6 0x15cc0f381b29d63)) (q (w 0x16460e985909d67 0x3ad64a18667126d 0x3ade17a84e10ca5 0x23ba717ce2f1009) (w 0x196a75cc88505ea 0x1ca275dc31d0b7a 0x3af60068009001e 0x196a75fc29105b5))) (q (q (w 0x11fc38c4ec18c6a 0x3b0e11e81ae88ff 0x243a762ce9b11fd 0x1ffa763c90b0cd6) (w 0x199471d4ec9831a 0x24e433389468ccb 0x4a40b646658cca 0x24b46aa87ba928f)) (q (w 0x22a46aa87ac9c77 0x22c26aace3b0cde 0x360e45488ad1b06 0x38ee1ae835b1af9) (w 0x3b2e458866f1275 0x1aa45198eb104a9 0x15ca766c75b0ea2 0x19a44554ecf8b6a))))))) (q (q (q (q (q (q (w 0x199c4594ed18cce 0x19bc4484ed38cde 0x86c49b4ed590fe 0x19bc4514ed7915a) (w 0x19a449e4ed99216 0x2042769ced31156 0x22b276dc89f010a 0x339c44f4cbf997e)) (q (w 0x3a54358801a99cf 0x247e48f8ebc8037 0x22b275ec66f0fa1 0xecc4974edd8cde) (w 0x1f5c27888ee9dbf 0x3b8e27888b09dc3 0xb22746ce8d118d 0x3b8c3e842c98612))) (q (q (w 0x204473487d08613 0x3b9606f8b2c9dc7 0x1eb2773c07702dd 0x42414ee98cd2) (w 0x1fac27189029dd7 0x1ed46e888189ddb 0x3b8422489609ba3 0x3bbe2ae85610ac6)) (q (w 0x28ba778c46b0f7d 0xd6c71d8ef38d5e 0x38ee3188e03190e 0x28945e085c70a29) (w 0x3b7449b4ef59b5e 0x25e629789789def 0x24b2677c08519dd 0x33ca77cc8a90cde)))) (q (q (q (w 0x3bee0b7816b010a 0x135a77ecbc11725 0x2a1426a4eff8b32 0xf2c661861d1e03) (w 0x1472781c587165e 0x41c0d94f05874e 0x21451a4f078202 0xf2c6618f009e13)) (q (w 0x2ecc6f089e69e03 0x330c3be8a851a92 0x2a166ba85870796 0x14aa661c5871e01) (w 0x11244c14de18836 0x344a780c0851307 0x14aa689c7510896 0xf2c26a4c4f989e))) (q (q (w 0x340048d7e9e17 0x3c362248d9c9aff 0x134c26b83ef0a39 0x3c461e5899a9e1f) (w 0x2e42789cd9f19fd 0x65c3dd4b91875a 0x3c5e01c81ec9e2b 0x1ea278cc66f0ffd)) (q (w 0x26e412a47a984d2 0x12be25781209373 0x3c6e02c80b1025d 0x23ea78ec66b0fcd) (w 0x199c0084d4f9a9e 0x29446d949e393c6 0x109a78fc48d027e 0xb3405e424b8496))))) (q (q (q (q (w 0xb36127894e817b 0x3992213c5811b71 0x35bc52b494f859e 0x153e2a78aba94af) (w 0x190255dc57917f5 0x71c2f64641838a 0x8d675082348bdb 0x153a116c1a70459)) (q (w 0x35bc704454f8c6e 0x17b614085ec97f7 0x31b26dcc44b085d 0x345424a84ab074e) (w 0x399612081ae9c13 0x28643458ab90c7d 0xeb41fe463f8392 0x8f611e82249e43))) (q (q (w 0x1cc62ff873119d5 0x2082791c66f1215 0xecc44f4d959b2a 0x18a45b94f259152) (w 0x3af675e87e29e4f 0x14a4293829f1a59 0x276c6754f298c4e 0x3b5c13487ba9e57)) (q (w 0x3514450421b8436 0x390672088ce9e5b 0x3cbe47d84e70fc5 0x228a798c5411405) (w 0x1f82450c8a109c2 0x2d2799c8f909ce 0x13844814f3586ea 0xeb45f14f379226)))) (q (q (q (w 0x13c422b87a297c7 0x330c1038a849e73 0x244a542c77d1972 0x212c5c94cc39c7a) (w 0x3b6271ec48d1e52 0x13844864f298312 0x2c8a79dc94111fa 0x227c79ec3b30892)) (q (w 0x3cf44854f3f9146 0x3cf679f866f11d2 0x3cba450c8a11161 0x3cb67968ecb0cde) (w 0x3b4a514c1011451 0x124c6a84f3f86de 0x19d44b94f41853e 0x119421d4f438cee))) (q (q (w 0x14b429584cd1432 0x1e8a266c0870816 0x169c28d87a90606 0x20841818dc89e8b) (w 0x3d167a287e10f72 0x26bc7a3c6c302dd 0x3d261338449010a 0x1f1c7a484cd0fad)) (q (w 0x36428d83030fbe 0x3d2426688e69e97 0x3d147a589171042 0x3d162f0868e922f) (w 0x1e8c4d780771e8d 0x26be27882671e72 0x3d2477087df0999 0xeaa4d7c7c7135e)))))) (q (q (q (q (q (w 0x248a770c3bf13d6 0x3f470f4e8f9d1e 0x1b9637283829c3f 0x3ce60a281430e51) (w 0x3d1e44d866f1185 0x3be428d83031d79 0xda408287e91e8e 0x4161b780b50aba)) (q (w 0x133445b8cfd1305 0x169c27887a90f5e 0x22fc46087d31026 0x13c44d7498381b2) (w 0x42c4c1891701b2 0x2d479f8369020a 0x1e92082c0d90016 0x14ac297854d18c6))) (q (q (w 0x42e3d687b30816 0x1e9623e852f16f9 0x3cf248bc52d0a56 0x102c77c84e10aba) (w 0x3f46f984e1122e 0x4161b780d9020a 0x37ca4c1c9631341 0xeb45638561143a)) (q (w 0x10ec6d3847d0a5e 0x102c043852d0a56 0x110c224810b1b3a 0x169c13387a90c4a) (w 0x134c2468da68217 0x13642708df3135f 0x25ca085c0b50216 0x2876297854d1492)))) (q (q (q (w 0xffc2058f0911cd 0x29261338a1d0a56 0x37cc269848d044d 0x208452484d909c2) (w 0xddc7a3810b1152 0x2d479f8369020a 0xda47a3410586de 0x368a113c36f0217)) (q (w 0x20dc0dc81bb037a 0xba25bec0f11493 0x369a6d1c1b1035a 0x2df46d18f3d9e82) (w 0x146c17583031d7a 0x36cc7894b7d816a 0x6e40dd81bd1c3e 0x37cc51487cb1092))) (q (q (w 0x2df426c84e109e2 0x13841598df29093 0x124c2948a1d09b2 0x22a4390866d1262) (w 0x4141b78f3f1092 0x41605a822704ce 0x136427084d31be5 0x1c8633787ba8cdb)) (q (w 0x110c224843d1b39 0x19413385a70c4a 0x2d41b78f4700be 0xdbc77c810506d2) (w 0x26bc07e8ebc9093 0x136427084f11be6 0x2922424c36f1092 0x35446d349af8186))))) (q (q (q (q (w 0x28760a380c90196 0xddc50e81331b45 0x3be428d82eb135e 0x387c3e54133816a) (w 0x12346d049af8186 0x37cc4d7866d0196 0x212409984e109e2 0xda41b781051e8e)) (q (w 0x4ce1b78ef6820b 0x121c3114105820a 0x26be78685649093 0x41250ecf1d0fc5) (w 0x1534294410586ea 0xb0616081649453 0x416082836f1d95 0x2a25bec067192d))) (q (q (w 0xc043cd4c978092 0x1e763ce83aa8f37 0x1f9a6a8c18b0fd5 0x1b6a64bc7bf192e) (w 0x125c5104da1890a 0x2c02784950d22 0xfbc1f98120892f 0x387e68888b69b47)) (q (w 0x181a786c36f1b4d 0x19342d28d5508ee 0x1d443a98a3312d2 0x11de05a84e10ac2) (w 0x3af477d84f1131d 0xddc06c80fd1a56 0x367423b8df31b66 0x6c4314867f0816)))) (q (q (q (w 0x187c297854d19ae 0x2b54528852d0c4e 0x3cf405a85730a52 0xa2c6b7447786de) (w 0x335c23581c3038e 0xecc6ce8c7d0872 0x1d443a184c1075a 0x14ac29785490ac2)) (q (w 0x36f41bb8d2a931f 0xecc260874713b6 0xffc05a840b1b3a 0x11f42468df3131e) (w 0x4141b4836f1df2 0x6e46d2498f9e7e 0x13844c78d558376 0x3cf423b848d1be6))) (q (q (w 0x3cfc61f810506de 0x4161ba85731e1a 0x3c9223bc6db0871 0x1fd24c7cd710cd2) (w 0x3a2a789c8cb0a72 0x3c760828143028a 0x1a4e032805f0d25 0x189a78ecf1d1b4d)) (q (w 0x149a065c0c90196 0x13042b0847d0a5e 0x1b1c36187450ea2 0x4fc695808502da) (w 0x36741d9812300ca 0x13845248ef90d26 0x4141b780b51be6 0x1b340b58d2a9e4b)))))))))) (q (q (q (q (q (q (w 0x3af279ec5610eb6 0x36407e8f3d09e2 0x38f4297854915a2 0x6c403281350a4e) (w 0x32b41bb8b1114a2 0x32c0918f25091a 0xdd40828f1d0ae6 0x11fe240847e820b)) (q (w 0x15b2240c46b14bd 0xd8c3454a5188c2 0x101c56f4a5f990e 0x212631b88489623) (w 0x33425b5c63316d5 0x149a668c00b028a 0x4ec3b24e3d8812 0xe9c20d8b3a8ecb))) (q (q (w 0x173c2c085cc9e3b 0x173c1fd85cc8b9f 0x160c3034f2587ae 0x17cc3054f3d8b02) (w 0xf5608083d49e7f 0x3d0620481450a55 0x3d262058b330a55 0x3d2e4d082671385)) (q (w 0x273c64181b31971 0x123c55149cf8796 0x38f671e8b149907 0x13ca7a6c2670bf5) (w 0x102c6684f4f880e 0x3d4e13987149ea3 0x27ba70bc94f1c2d 0x119c22dc45b0a9e)))) (q (q (q (w 0x96c01581e89eab 0x18342d083fd14aa 0x122458a4f578b6e 0x33740d94f59874e) (w 0x6e46ba4f5b8ae6 0x32ec4a54d75835a 0x2bf457386209ebb 0xc7c52c4ae78cba)) (q (w 0x224a7afc1c90386 0x3d8644287ab19da 0x16d42ce82031a4d 0x332c7014d279b56) (w 0x4f43944ccb8c62 0xfb426741398272 0x3d8e55f8880827b 0x329a7b2c0790f85))) (q (q (w 0xbe46494f678206 0x1ec68985629927 0x18d45c24d138896 0x112c4ef8bba9ed3) (w 0x31e62e18c7893bf 0x187a16fc0c505bd 0x26b27b5c6590b2a 0x16044ce4f6d878e)) (q (w 0x24da4cec57f0386 0x28040b54f6f96ca 0x3dce17e86989ee3 0x33ee4d086a519f5) (w 0x27a27bac18d0211 0x26944624f7789f2 0x3de643b8384934b 0x28c2699c5bd1a65))))) (q (q (q (q (w 0x37346904f7b83a6 0xa041438d009b9b 0xd0410b833e9efb 0x3e0610285a09eff) (w 0x163a7c1c0dd1b8d 0x33a412a458f85ea 0x24bc0e988929f0b 0x27f606e89fc9f0f)) (q (w 0x2932500ca011b8d 0x1c3a7c4c07904e6 0x3745004f8b8d72 0x3e3e0e9858e9f1b) (w 0x24b43f181d31f19 0x2e7c3d54f8d9046 0x3bca5cfc80f1126 0x195456f4ef39afa))) (q (q (w 0x3e465a886868cab 0x2f6a7c9cb53104d 0x385c4074bdb9406 0x1d642604e178722) (w 0xf5c79e8b108eb3 0x2f6a7cac4fb08ce 0x131a4e6c631139a 0x9c1fe4f97940a)) (q (w 0x33dc44740278066 0x33da7ccc8f91042 0x2b8c2b64f9b99d2 0x221c6c688f89f3b) (w 0x374c3da4f9f9032 0x3e8603c816e9ba7 0x17fc2fe82391575 0x3e8e20389e68473)))) (q (q (q (w 0x27124bfc97f1379 0x1b347d04fa5839a 0x2f8e5f184309f4f 0x3ea603c82731395) (w 0x13ae27584ef0e45 0x10fa277c2c7063d 0x106c1d54fab810e 0x158c20a85fc9f5b)) (q (w 0x105622787510ef6 0x323a436c10710d9 0x323e330865d0b82 0x28a7d7c0850861) (w 0x28ec67c4fb188ae 0x3ed66f883849f67 0x1dc70ece1d02dd 0x129405687189f6f))) (q (q (w 0x26847c58116894b 0x8dc00b81fc8e33 0x28c0b680b100a2 0xabc03b816f0142) (w 0x8c0f98cae83fb 0x95c12a80b100b2 0x1b34354816f02da 0x16434f4237855e)) (q (w 0x95c12a80b10046 0x1b0c4ba8dc702da 0x17ac67f4caf810a 0x30a62f58c289f17) (w 0x2c7a7dcc63b1709 0xc92123cbb5048e 0x7fc55d4fbb983e 0xe1411b83829577)))))) (q (q (w 0x2b40b54fbd92c6 0x3ada056c0db022e 0x112460f40db8b4a 0x1c2c5498ae4983f) (w 0xc0c36386c312d2 0x3f0623e8a289f7f 0x1b0c4b4870b17dd 0x1c2c5f84bef8d8e)) (q (w 0x3f0e1b7889497e3 0x2de27e2c367118d 0x3d0c25182b9089e 0x19442b285610b5a) (w 0x1c4c4b489d30ca6 0xc0c4d087190e1e 0x2b984ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80273610948714),(13,2158003674857811199545077173846992892750257682380247670798),(14,103375480398456633684475911),(19,8560262142083443318919),(42,747805852612901954708832616486),(43,55497419007051623021921723318199173186),(54,39216363952735839507381492535377657994),(55,111611974123661),(70,932325396946477086),(86,86448526675474818955157523),(90,1425454),(91,282270278373146871828672757766),(94,134700644655253),(95,116560246309013),(101,133605830647955),(105,73752592536779443454320793),(106,1103480874954039442),(109,113647623771502378138214455),(130,9150620989088540336225),(133,12483747904),(134,963870386419859607),(135,131957301805227),(151,163425615864559321056148537350),(153,16107626608),(156,8855279415932480438384),(158,972895731106586825),(177,121508719665298),(186,1139544311555858619),(206,8301998709598199341071),(213,194621209395299),(214,91819019944070),(215,1026919682631098536),(216,98416089710726),(217,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,1982691),(234,2089335797133173826439968242941962),(235,10846928735012546469894),(236,10847144907794660253702),(237,1085494517078286505),(241,1044962122311065775),(244,819750800968704134),(245,1035927981531660455),(246,1035923583082487942),(250,1188999232510689289),(254,3189376807222061793794119817057447900182994961),(269,72542412014223955658661931),(270,2170465435547780508135207559380998),(271,123315045737123898500644930),(273,102266259734699),(274,95669055742090),(275,1499200),(278,3033037474736217297269997036726999103628779534),(281,25942769225122153660684405521167855167062856146970),(282,62476231120297846563851675032787419202),(283,71946493676245460195525294270208794638),(284,500915584819723041118006952914951292125218),(285,18112759891526742782501742838389424141),(286,97318457401482),(287,139104596893867),(291,1121528813870252205),(293,130302598029450),(294,8707655931444491026493),(318,7121262966551994310710),(321,7600878300365559554063),(326,1080969475564880016),(327,7084382990303170535576),(329,11289920815357093109778),(333,8966090515553747280019),(337,837769598330101906),(338,1089971177462849682),(345,1094493471136735379),(348,164715609380834053907656073093647085805590),(349,127243722429311588778786836),(351,139102986346675),(352,66497856869826268782346380),(353,133605831139509),(356,1139547609419407541),(357,134706416558269),(358,1080969473349263407),(367,102266997989527),(388,9150422813660022513722),(390,139104932995265),(401,1116998273120780440),(402,1441187618644942865),(403,1116998273120706712),(418,1441220604597854264),(420,123617277192009961460531234),(434,9039899997201130422428),(451,1585333595798167632),(453,1117015867454570701),(454,14765211731),(456,963870386016215063),(462,3579082725447916797974),(463,14794739153262386675778),(474,819754099772031030),(475,1121529913046376658),(476,12027664488512367419398),(477,12027736546106405347334),(478,12027736550504451858438),(490,8486470661088258187398),(491,8486479672687237652682),(500,1121528814205984944),(514,500954136914577836717814890513712176807946),(522,1855545175393804336),(531,133606300901530),(534,1585329197751664719),(539,7933032281490435760271),(557,76473524289234388137943247),(559,1026937277300465809),(568,1085492868750647441),(571,8892357580805170086086),(575,19109680895795185690677187267669344262),(576,132505043869835),(577,1522279351851835410),(587,329428892308288283059520311762498661531654),(591,931043344219167655751412285492),(594,16617236399593237087901235419493253126),(599,65289853522526062416937096),(604,9298239962829606625341),(605,139104530301141),(614,626466576583152734452417962123),(622,20106601897586841678289148997976522786),(629,123314123386405014953541657),(631,9039769388963176186008),(633,1026944424662982860),(634,133604220297363),(635,1026940026482163865),(643,1026944424662892697),(651,1117015867454570648),(653,36574175471422335386845231),(664,1585333595798102089),(669,307039356319737415769300418588),(679,9335147007962980720844),(680,1026944424931295389),(682,8412728726288929980573),(684,113808983597127),(687,113804889874447),(691,9335174030106943537182),(696,15906513073),(697,1884387),(698,136355885244595),(699,136355885326525),(711,1042418959786412277015595376678),(712,108202698242195238399959087),(724,13577312604388663763017),(727,226503757856816),(728,13282160193960348811304),(729,13282196222757367775272),(740,1117024664621465800),(741,1117024664621465768),(742,1135039612819472587),(743,76171477306276165937881288),(744,1117024664621220008),(745,9187564043225576104141),(755,1950157048700657686),(758,1121528812594897041),(760,131957301805228),(761,138554371711148),(770,4316799350066922192914),(786,4169432588351825379376),(791,13724936101522781667380),(799,76473708765689469635887285),(800,9335169527061702738093),(801,1117027414004367540),(802,1139540462862180509),(803,1135043461982617780),(810,626472924403031017717950521552),(818,2064626),(822,7748470262960195641433),(824,1837536825339363386),(840,14351864145614343323654),(841,8486466158036507517062),(842,14499438098204019736582),(843,1734183115005848895502),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,3449143),(850,3023169),(851,3514655),(852,3547439),(853,170978420686904),(855,1026919683100868776),(856,3350793),(857,3481873),(858,3514641),(859,3547409),(860,3449113),(861,3514649),(862,3547417),(863,6308998163283954548750),(864,3416349),(865,3383583),(869,1121530462063755417),(870,3547423),(871,14499591230488700059682),(872,14647165183078376472610),(873,14794739135668052885538),(874,14499591248083033849922),(875,1801508028320399418),(876,4612122915974116999197),(877,1085492868750647503),(880,3350823),(881,11031603344631304355874),(882,2398346971951317467174),(884,3481903),(886,34155991687194967395319822),(887,3186995),(890,3055923),(891,3187015),(892,2892087),(893,16624574905800796888285198),(896,3547447),(897,3350841),(899,2515266397298923014271456770277404),(900,711649014735487006),(906,4169432579004432842800),(907,1040449725516685447),(909,3285347),(910,3318087),(911,14942313105852063088706),(912,9664159760),(913,15052993570294320398402),(914,1089951383434608754),(916,1080944184179867760),(918,297137346941367964621597106216),(920,279805884750227058823260405774),(922,2951834876848101343246),(923,3514703),(926,3187027),(929,3383639),(930,3449175),(932,3514711),(934,1040449725516931207),(935,1116972981198831736),(939,3023201),(940,31435871780660690543067206),(942,4464634531228745654297),(945,3383655),(946,120960574546067),(947,3481959),(953,3383659),(955,1040455772629557383),(956,2066283061724846432270),(958,1044962122311327951),(959,1139544311153000629),(960,1099011914909311159),(965,1035945575999725773),(967,299616249371394748043229347865),(968,1819518576525467666),(969,133605428011155),(971,1441187618846343197),(972,4169450593402942357552),(973,1441218405574451217),(974,626472622171585122908642083016),(975,9335147001364232749195),(976,1040445877024571527),(978,8154411193433217228822),(980,4169432588351825109009),(997,684627416971264024),(998,72846340947973834312122568),(1012,1117015867252736089),(1015,1044962121035997319),(1022,8486340030308973068315),(1029,8929215041255417454797),(1030,1139543211977146575),(1046,9150634522432981614804),(1047,936862535436583047),(1049,819735405792378934),(1051,837749804301860922),(1053,864771402066083904),(1055,927840490828922958),(1057,963869287847886934),(1059,1008886590141939808),(1060,1139544310817661106),(1061,133605831188693),(1063,125359158263965),(1065,133605831123122),(1067,2914918868503522131982),(1069,9187568545176607203530),(1071,1135006073687965820),(1073,1094493471136932041),(1074,116009685147786),(1078,972895730905047175),(1079,76171514199763214113824972),(1080,12214837302),(1081,1085485721589465289),(1082,4612122915974116933661),(1083,1116992773347090489),(1084,2515308503280075497716417898545186),(1085,950373334117474446),(1104,9150593984536695742522),(1107,9335061411529963667552),(1142,16242032718),(1163,7453178213453494149142),(1167,1080962878159519856),(1187,1288061931101593614),(1189,133605160050886),(1190,8264925050529462878257),(1191,711652309847171095),(1192,12322934001327489499206),(1193,125359158403281),(1194,113813011112078),(1195,11142049619144025038865),(1196,176473696845838),(1197,62871780463815627174445190),(1198,9150621011627119288416),(1199,3088695),(1200,9150666047626010296409),(1201,3547457),(1202,1139544861445783740),(1203,157784281120816),(1204,3449209),(1205,36573843430029008950460454),(1206,1445722008624889912),(1207,4464634540573453647920),(1208,1292599621294161976),(1209,3579082729848245289008),(1210,3383599),(1211,8412683685340961161351),(1212,207272773689432),(1213,4464634536726706651192),(1214,13872496542763753201752),(1215,1589800907112128526),(1216,34155733486838173420216342),(1217,1950120765420929071),(1218,74962256293719262832951494),(1219,118211594469399),(1220,157786428866640),(1221,36574175471422335722389542),(1222,3579064711052628901902),(1223,9298194954326089850951),(1224,4464634531777360625712),(1225,3579064711049407315990),(1226,133605428486346),(1227,972895730972352647),(1228,1026940026280878283),(1229,8412692695292820635790),(1230,127008962429102),(1231,11142297321521979711530),(1232,1441214007528063023),(1233,6493907013966452818001),(1234,8855301932278463569979),(1235,103370832354878964826816527),(1236,1585329197751664657),(1237,8412670174545569169553),(1238,8412683683694915035271),(1239,12987435671676928139352),(1240,1094477525801844870),(1241,11437526296992653131814),(1242,118211527385238),(1243,72846267160992591470190726),(1244,1771099123350428139534),(1245,2250768515211653799950),(1246,1288059732078305294),(1247,837771247731761298),(1248,995401079087431744),(1249,1445681871819423758),(1250,1771099121151404851214),(1251,1121523864993988761),(1252,1139547611231568050),(1253,2398346971950243561486),(1254,76473745663681218024767700),(1255,8523368657784717525126),(1256,963850593868234838),(1257,3514721),(1258,34155733486838174628380719),(1259,176478126571600),(1260,3579082725450198777904),(1261,3481935),(1262,255041945181199821217651351566),(1263,3579082724898160984081),(1264,86322065752122),(1265,138548264124550),(1266,1026944424931369167),(1267,1040449725382910154),(1268,1139536065151606984),(1269,139102114128026),(1270,1139536612692541596),(1271,1026944424327389391),(1272,7822338331537795268742),(1273,3383607),(1274,36574286156372784414244886),(1275,4464634531777360658488),(1276,238048629981232),(1277,11843201539279130247199),(1278,2398324453952576544793),(1279,2810167),(1280,23878351220449002249248790),(1281,16980418780),(1282,2810143),(1283,1292581477405999126),(1284,1135039612819472588),(1285,2547999),(1286,1585335794821431325),(1287,1292563332980850710),(1288,1400667868462891030),(1289,1950085030084919310),(1290,2810191),(1291,9150548936445525671993),(1292,139103523545288),(1293,9150593984536427307062),(1294,16241590296),(1295,9150593972441799458873),(1296,14315123807345938333762),(1297,16980418748),(1298,1139547611231617208),(1299,16309330098),(1300,139102315061402),(1301,1445699466153213966),(1302,108203325431494843432378406),(1303,1139547611231699122),(1304,2398346971951317434382),(1305,3383631),(1306,4169401058206027431950),(1307,9298280537558256320614),(1308,1139547611231748312),(1309,2744607),(1310,3247018808625449869326),(1311,1139543210634641553),(1312,102266796220470),(1313,139104530219221),(1314,1139544861982859477),(1315,120960373612683),(1316,102264380407942),(1317,1134992875118403645),(1318,2398328957551734079502),(1319,1080959577744744497),(1320,1013430876934627529),(1321,1040449725315375251),(1322,132505111175335),(1323,9150670557827942449320),(1324,16711983288),(1325,132505715417264),(1326,3481969),(1327,76473561092630749182853276),(1328,1035929631336022183),(1329,64987400553562886739443847),(1330,68916704763853643288092822),(1331,1026938926702100680),(1332,113812742193233),(1333,138554371571884),(1334,175934544551992),(1335,1085492869623087313),(1336,2028404384168011861222355525255174),(1337,6862832853051513225232),(1338,13872496542762679066649),(1339,1116998267818156087),(1340,2398346971951317467150),(1341,936862532081139847),(1342,4464580488031405129753),(1343,1116976274834137143),(1344,4464548965583463874585),(1345,120960373448863),(1346,9150666051479267893455),(1347,13872496542762075086873),(1348,108202661326189092844003375),(1349,11843354666614263267366),(1350,36572404372303933834919974),(1351,11806461178466844139537),(1352,13872496541113814548536),(1353,11807055738833969094712),(1354,127006881923177),(1355,7084261359569871495198),(1356,1139536064144818376),(1357,1117027414004408500),(1358,34154552728568326877552662),(1359,2398346976349900914710),(1360,76473745663674071266033817),(1361,120960373448851),(1362,4464634540575601393744),(1363,139104060407989),(1364,1103514963975757970),(1365,1085481323139809415),(1366,139102986403949),(1367,1085497268072218825),(1368,8892375604000980631728),(1369,282280555201983913344918634514),(1370,1693488158186602552),(1371,1085491220020134095),(1372,9335169527061703000269),(1373,297137347494716231541116469282),(1374,9187406391946964574286),(1375,1116998270905163831),(1376,1040445877025054862),(1377,972895730905194646),(1378,1013428127551529110),(1379,133605092835482),(1380,3449191),(1381,1040449725315760270),(1382,1026944424931434711),(1383,118211594215559),(1384,8412710711340798935190),(1385,1085495067505270953),(1386,14094540954),(1387,74962293209726508034818248),(1388,1139536064614637756),(1389,968389382498336903),(1390,1026938926634582166),(1391,1121521666642092236),(1392,1026940026280837319),(1393,125359426871496),(1394,13872496542762007986201),(1395,616567893005251421378190950552),(1396,1085491219147604166),(1397,1441214007528095791),(1398,136905573728361),(1399,851282596369686674),(1400,133605160050838),(1401,1012721393541574235948121825294),(1402,133605831123098),(1403,1585320401323089945),(1404,139104597319868),(1405,1121530462063894697),(1406,136905573990569),(1407,118211594494102),(1408,2398328961401300058134),(1409,6715263390866586460175),(1410,6715398548333900587023),(1411,1013427573634023448),(1412,3247018815222519644182),(1413,1445681871819456526),(1414,6973675491067398676618),(1415,1288077324264357913),(1416,9187505493132019622091),(1417,127007620407462),(1418,120960373604556),(1419,2066283061724846407694),(1420,123615100291544634567647238),(1421,9187573055923462799573),(1422,1121523865060974745),(1423,1121528813870252208),(1424,3579064714901121007638),(1425,3579064714900986707990),(1426,132505110650929),(1427,931027632500442595834974445593),(1428,9298244508218461757648),(1429,3579064710499651502097),(1430,1288061931101593622),(1431,1040449725517127830),(1432,62871780463815627778539664),(1433,114363102093451),(1434,1121523315305160857),(1435,1589814654229102662),(1436,1292595222710714416),(1437,1089992070465749194),(1438,3209985700644520189978),(1439,2066283061724846440470),(1440,3247018815222519611406),(1441,3247018808625449877526),(1442,3247018808627060531226),(1443,1085494518957400233),(1444,122408351372412926619615298),(1445,6715326495144419672203),(1446,1121523315976560841),(1447,193528878342232),(1448,9187577559523492823249),(1449,1288077325875011598),(1450,1139544862318362829),(1451,26296534923594534450774047),(1452,118761685926023),(1453,114363102478471),(1454,1441220608355999797),(1455,1085491219147604103),(1456,76473745596118974592286888),(1457,8486475169637500305608),(1458,1585329197751697487),(1459,194065882890254),(1460,13577312604388260962352),(1461,5050921702712394336472547949453512),(1462,1121520017039089872),(1463,15906521293),(1464,1585329197751697425),(1465,1139544862318100653),(1466,1288077325875011610),(1467,130307229155533),(1468,2515308503280075497729613917339700),(1469,13208413754460270772294),(1470,114363102224523),(1471,1121523315976634537),(1472,8560329705974532849870),(1473,5030644245775963120674594247737542),(1474,1121530463808970968),(1475,936862535235461255),(1476,117269494144196338226946082),(1477,1139547611231781084),(1478,9335174031210750705864),(1479,8523422700980246069390),(1480,614085967264501865862003089479),(1481,9298276039463033012434),(1482,122105197422654854925770786),(1483,7711175920355039723542),(1484,12618036865563303231567),(1485,3579082725451138416654),(1486,3579082724901046706193),(1487,594266230811594686652995780634),(1488,115462278439051),(1489,1026942225639629000),(1490,193528878342224),(1491,139102986313901),(1492,3579060207452397232153),(1493,11437373169657520209951),(1494,1013409982253023262),(1495,4464580488581832212536),(1496,9335151509363786260680),(1497,1040450275608510671),(1498,1121528814205984976),(1499,95669055742095),(1500,72846488431799447537066040),(1501,1288072926217846801),(1502,11806425149669825175577),(1503,564568667998292496122727596176),(1504,133605831155925),(1505,240186967199489090452912824335),(1506,1139531665762771132),(1507,1139540462862344379),(1508,12618563786719705128982),(1509,5132046386646391757549858316468368),(1510,9187523510829668040878),(1511,120960373383315),(1512,1121529912979284173),(1513,3247018815222519644185),(1514,932356186829086859),(1515,9187573055923462873301),(1516,238056951521336),(1517,76473745663681218024734920),(1518,8892294512816187121750),(1519,139102516641946),(1520,1139544860908806301),(1521,100953275899579284265820174),(1522,12618009843415447429145),(1523,1026935627563204762),(1524,91819019985034),(1525,1121521666105204940),(1526,4464503924087350042638),(1527,86749762600709384699387960),(1528,124528694463666546408955960),(1529,103674724075314193145274424),(1530,2271889873848535090615370251567138),(1531,15532703509395867631641),(1532,14765605011),(1533,1085489020795486384),(1534,113813011087375),(1535,1139544860908757149),(1536,936862535235526815),(1537,76473745663681218561597640),(1538,86749319824808420141703193),(1539,9335174029561080512725),(1540,1139544862251253964),(1541,76473745650163272316977352),(1542,10552528517534444871711),(1543,14765604891),(1544,14764564507),(1545,7637771781922016583734),(1546,9335174027361922941128),(1547,14764630091),(1548,1121521666105114777),(1549,118211594018951),(1550,1139544311555858642),(1551,1445717609303179343),(1552,73450582312183234219262006),(1553,1121529913046163637),(1554,827042477460455760500823244872),(1555,931039717331005828323848421448),(1556,1139543210836074669),(1557,9335137998564367138989),(1558,9335169527061367455961),(1559,1085494518957662409),(1560,10552528449914211328031),(1561,132506990485680),(1562,74054676273597726984421512),(1563,175933739245624),(1564,1085495067505336465),(1565,1139544311555875029),(1566,1044962120432017577),(1567,1139544311555612853),(1568,7261830577983853547571568783458310),(1569,1135039612752437449),(1570,103375628089503363965288518),(1571,3579082729848245289016),(1572,8892371093253520957623),(1573,14352192925980401221638),(1574,8523422699330979070151),(1575,12323415917823766683662),(1576,1441220608087564344),(1577,127008761258150),(1578,1139540462862295195),(1579,76473081513324626279194778),(1580,8412683688093364199559),(1581,238054401105946),(1582,139103322177744),(1583,111612108570795),(1584,130305752416427),(1585,29319845722916825340444701),(1586,1085481872358776937),(1587,9335115471767922434203),(1588,1121523865061171353),(1589,1121528814205788361),(1590,990905181410640010),(1591,8929215041255417430220),(1592,9187564043226314375342),(1593,1139547609687875765),(1594,968388282986668167),(1595,1139536064144801946),(1596,1121528812863414441),(1597,1121520016703463627),(1598,1085481323207401670),(1599,1103514961828012178),(1600,9335151504963860373685),(1601,120960708993171),(1602,133605830877331),(1603,139104597278893),(1604,1288059732078313497),(1605,9335174031210213744855),(1606,1089992070465708237),(1607,75264524628593670587252920),(1608,13556752411),(1609,571996609764109550677863374870),(1610,1121529911972421813),(1611,4908858160339018662918310913572880),(1612,846849518089030855946956030024),(1613,123616834470152191827386402),(1614,1012731670370424791560442249250),(1615,819750800968704143),(1616,134156727894231),(1617,9335169526511208620205),(1618,8265082710607321956496),(1619,98416425255046),(1620,1026934528051200142),(1621,8966135548799832473746),(1622,133605831139506),(1623,1022662088029662530512739385375),(1624,8966135551548611543186),(1625,8523413684433464967302),(1626,67707557569739948162424879),(1627,1040450824424702118),(1628,1040455773166624934),(1629,8523422700980582056135),(1630,69823804979453883109982342),(1631,8855274904080005603375),(1632,15369437304),(1633,16913268832),(1634,1044962121573064870),(1635,128107534688406),(1636,1445686270402904102),(1637,76473745663669672883962008),(1638,127008760782983),(1639,139101778206877),(1640,1089988771125354635),(1641,13873054991866326212696),(1642,8486511180284925698087),(1643,9335147001364501561498),(1644,1135039611141693582),(1645,1121528813870399654),(1646,1040445877024710791),(1647,1040450824827379878),(1648,1139531665762648237),(1649,1121514518809747640),(1650,138554572750960),(1651,138552291049550),(1652,927828394320977935),(1653,12322888959833724805134),(1654,13577312602188029632529),(1655,31133086873890275574669337),(1656,12617969311018801094687),(1657,7600896314770914394139),(1658,8855274911783164182555),(1659,3209985700644520189966),(1660,12322934001327489499150),(1661,4178651781483469062619582400233519),(1662,7600923336362504347663),(1663,1089970077414260850),(1664,837768498281513018),(1665,810742502202261534),(1666,9335169527061367193780),(1667,864790096045736000),(1668,138554371612844),(1669,1135039612819210412),(1670,4464634536726975152184),(1671,8523328107792261324935),(1672,8486466149785069477952),(1673,3579082724901046837265),(1674,115462546604170),(1675,7896044219949998620695),(1676,8744783635362990448843),(1677,1139547611231781052),(1678,7600878270131204579382),(1679,1139544862250991788),(1680,65289927304997658451706002),(1681,1026944424327389329),(1682,1139540463399272636),(1683,76171514199764864320585902),(1684,111225640025577860217970735),(1685,12483543070),(1686,7490215850328657715346),(1687,1139547610761617589),(1688,9335174030111037751517),(1689,75264635322574957832405161),(1690,139104060121269),(1691,1121528812326559913),(1692,16241639454),(1693,120960373448861),(1694,8892357587952868196564),(1695,139104597409997),(1696,1117024664621359272),(1697,139104060145757),(1698,9150422813659485626426),(1699,9150404799260976144438),(1700,1117024664621293736),(1701,7896134288640320413774),(1702,8597218685024632193230),(1703,1008923974476578905),(1704,1134993427491946520),(1705,8892344068353730928655),(1706,837768496536436870),(1707,9298276039463032750258),(1708,238046347968526),(1709,1121522216330772632),(1710,10335526995),(1711,111230510447942460804562992),(1712,111230510303786039700488240),(1713,8855364996965891448886),(1714,918845935957803149),(1715,1008925627905581208),(1716,837756402579759239),(1717,1044962118284271751),(1718,963149692244623915106269544454),(1719,16175112368),(1720,9298194954321929101383),(1721,69521130766643865874161798),(1722,74962256293718157952106630),(1723,1085481323139948679),(1724,1117019159009247337),(1725,124808127209626),(1726,124806650757288),(1727,1026919682631073959),(1728,9150548930945954291766),(1729,931005871798895159290219675704),(1730,133605160050823),(1731,123615100178952994481725446),(1732,120959836577949),(1733,1044959922549473415),(1734,31131869213123432016953358),(1735,12618036865013211848726),(1736,16912728094),(1737,1504317179809021966),(1738,8486430102296889712670),(1739,1121521114201645228),(1740,98967590600810),(1741,8486430115490425069607),(1742,13825949774),(1743,837768498281513075),(1744,8892357582454706020559),(1745,7416487435122425118868),(1746,102266662387880),(1747,1982650),(1748,12987597822153831710808),(1749,75264524642109965081100456),(1750,9150620988537844391975),(1751,1139547611231748280),(1752,1085495067438088337),(1753,1094500068206264470),(1754,133606300901577),(1755,133605092892873),(1756,12322861933837510909966),(1757,12322780866295170981919),(1758,100949106358957323512569887),(1759,11437373169657520111647),(1760,3367548648892260790728930442054176270729756678),(1761,1441187618913443865),(1762,2914801762269296582678),(1763,1288072927291629590),(1764,2398328957001978265617),(1765,16711983320),(1766,65289927304997659861041304),(1767,9150688561780017922200),(1768,86446092020557445413068826),(1769,7895918111459421577231),(1770,14362320982),(1771,138552827273302),(1772,114363102445583),(1773,133605428256915),(1774,1040445877024596103),(1775,8892357580805170086023),(1776,130306893521050),(1777,963856642188509270),(1778,1121530463808970936),(1779,1121530462734844057),(1780,72846304049984285953097870),(1781,963876433397809238),(1782,75264598474125008059506897),(1783,117570471175457090184601610),(1784,97025631923314147166126128),(1785,14362820694),(1786,9335137994166387581104),(1787,2398346975798534291481),(1788,136904835883177),(1789,68916594069878398591811719),(1790,8412728728488490205391),(1791,9187577559522083152025),(1792,1396207697464320050),(1793,1139547611231649980),(1794,9335174027911947329752),(1795,9335174030110232223920),(1796,8929188015255713890442),(1797,9335137999114659856584),(1798,76473745672688417816322255),(1799,1085497268072161446),(1800,14757953769650516557876),(1801,122406174417886809864421391),(1802,950361788171845811),(1803,963870386419859479),(1804,123709823778905),(1805,73753441132027985081565363),(1806,1771099123350428106766),(1807,8486466157489234174016),(1808,1085497268072161425),(1809,1085494517279621265),(1810,9335174029558261653676),(1811,8892380107599735521449),(1812,1103502869280702668),(1813,16913465464),(1814,1441218405574606903),(1815,9150404801458388541468),(1816,16912924726),(1817,4612231005115496538168),(1818,12885925952),(1819,10588822942266880737311),(1820,1085494517682217105),(1821,76473745663674071198998696),(1822,120960373604491),(1823,1771099121151404851217),(1824,188030850195478),(1825,1441187618577784849),(1826,2398346971400487747601),(1827,8194885791725961331992154069131298),(1828,62871559003796005113151628),(1829,1982589),(1830,15237406969485557424159),(1831,1121515067961442473),(1832,1121528813870096557),(1833,9187527987483609186358),(1834,1292599620019126359),(1835,3210026235790281293849),(1836,75264635291046463315312792),(1837,1085495067505139857),(1838,1121528812259319953),(1839,10201571352),(1840,16912678936),(1841,26297051414413649717354527),(1842,1067478468093370536),(1843,138554706690072),(1844,10551929466763308425241),(1845,4868209151533800008629313022902289),(1846,1139547609419391129),(1847,1012654901145611788609271324687),(1848,75263602025642968384438417),(1849,1139543210835968173),(1850,70126220951324129169359015),(1851,8194885798074592952549515871928349),(1852,8892357563211104788625),(1853,289712426013869455805281026054),(1854,15369650290),(1855,1089951383434608747),(1856,133052987965608),(1857,2914878330610391531537),(1858,9150404794861318774800),(1859,96723215973965195295293487),(1860,111225344855148633803726895),(1861,133050705985670),(1862,16241918016),(1863,1982693),(1864,16242229350),(1865,34156139337732942140547119),(1866,123314123386407213708361757),(1867,1441187618644992029),(1868,960678044181284148693388820546),(1869,14362239062),(1870,36573585126071831024336951),(1871,4316911943906366947368),(1872,206716307021912),(1873,1121528813870317752),(1874,960671696029296936800586317853),(1875,26296534905579585715617823),(1876,12027736550505055838214),(1877,136123914217833424300824916365043906568202),(1878,1085481323140030609),(1879,282270278483854357868694290438),(1880,12322906970383876186126),(1881,1022417731935420554),(1882,16913399920),(1883,113643491624268673533354039),(1884,9150512902143969075257),(1885,1121530463137374361),(1886,12483493912),(1887,1396214294466838550),(1888,1121529913448792245),(1889,1026919682966642856),(1890,16242098262),(1891,16242180192),(1892,106113140604956),(1893,16644522104),(1894,106691651544554202632413198),(1895,136905372803299),(1896,1523837),(1897,2064570),(1898,12483739702),(1899,1080966172666880043),(1900,15033909344),(1901,7600896314764337471503),(1902,131953878499435),(1903,8855473044873370263623),(1904,76472970774313388866068634),(1905,708157923351705319768559403055),(1906,10551929455767118389273),(1907,1288055334031769617),(1908,102264246083600),(1909,1522279351851835399),(1910,9298122867041077305433),(1911,106394622792125097779667036),(1912,8929309614098476843024),(1913,76473745663674068514472104),(1914,5132066197314019215469570044534936),(1915,16107651184),(1916,15436562534),(1917,708163969013848120570935500822),(1918,9298276039463033053394),(1919,8523418197380820164758),(1920,34155733468823774910734358),(1921,614091710584567810178229362838),(1922,9150593986187239162008),(1923,1022435325195247754),(1924,34155733468823776722804767),(1925,1040450275608486038),(1926,1982647),(1927,74961665925842512922214550),(1928,69823878775441777262977166),(1929,9298023790046486437952),(1930,106113140604944),(1931,1035937327380496551),(1932,10469466140),(1933,163425616196627736531044589574),(1934,1090001416717254861),(1935,1094492917622554763),(1936,8560262142083443261511),(1937,15033172027),(1938,623996742093014356311664099535),(1939,1139543209493766261),(1940,106115355631712),(1941,15680196381248863199246),(1942,1117010367815549017),(1943,963853891262038105),(1944,16980418785),(1945,8486466127797655748697),(1946,1499182),(1947,9298167937122211668057),(1948,1080966725309087856),(1949,9150666047630171045977),(1950,16175112400),(1951,9298244502169805258924),(1952,120960037904523),(1954,1139544860908814445),(1955,12886425664),(1956,120960239394955),(1957,4169256925423617753102),(1958,13577312604388730609711),(1959,8412728726839155613899),(1960,1089988771460898955),(1961,4169432579004432842769),(1962,9335147001365910921423),(1963,72846304000435343800713398),(1964,133605428469966),(1965,8375758671996754477194),(1966,73450766964290252902662348),(1967,1121522214183026840),(1968,911196412064095052748571549750),(1969,9150449851754151936057),(1970,9297807599670978142223),(1971,968372336846889098),(1972,9187573055923462799541),(1973,75264635376620353927921863),(1974,8412683683695116361863),(1975,12987588750082719842383),(1976,2066283055127776673814),(1977,960678044181140015910979174434),(1978,58337386122903750878314630),(1979,9335079445721964552407),(1980,11807033199947460124720),(1981,31132238202052500923998222),(1982,8892168412026620747834),(1983,842270997188419627),(1984,1044962120432033961),(1985,10551893424772149927961),(1986,91281500151110780208930858),(1987,8855473083357954695207),(1988,34155069282441684479819793),(1989,76473487400254785128300658),(1990,569500176249437327708670844975),(1991,1042418959786412277015595376687),(1992,76473745668184817652138193),(1993,86447125038209080540717070),(1994,9187564042676491460815),(1995,1292580927314640918),(1996,569517102317950776764696772622),(1997,4178567610929197779327296697917471),(1998,1026944424595816648),(1999,4665484102188652691194403675619342),(2000,1288072926217814033),(2001,1040449725382910157),(2002,6161428719241707831310),(2003,1950102071441276945),(2004,34155069282443883503075345),(2005,936862535235281035),(2006,1067478470241116360),(2007,12322785372643577421855),(2008,82211125134830995513655304),(2009,10588940058398791647246),(2010,626454483561325360477209296944),(2011,1771099123350428106769),(2012,9335174030110903435477),(2013,29319698112935438443733009),(2014,8782530966338704686193726175043598),(2015,86749762600709384632279065),(2016,139098758266963),(2017,133053457252406),(2018,133053457252416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568070,get4 s2568070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c2227c5d51271 0x9540b685dd0666 0x1dec35486cd195e 0x236422785fd0f06) (w 0x2632227c42f10aa 0xd047a245ad8892 0x258c52e83831d12 0x99c2b2875b0eaa)) (q (w 0x1bd414947198892 0xce463b46f58c5e 0x12a41d189231b4e 0x263625984b10d16) (w 0x30162738c05161d 0x120a7a1c34f15d5 0x3f1e26284c709b6 0xb6c6df82a90525))) (q (q (w 0x74c7e3874b0e02 0x2cb4457836f112a 0x2252457c0ab104e 0x1cfc45780ed1e1a) (w 0x2ac70980030de6 0x102c47f89310e4a 0xeb41df83c30782 0x215446c843f12aa)) (q (w 0x1f4039854d1006 0x1dc3df84650102 0x1bce4918a19104e 0xd22457c26912ad) (w 0x24c61c2838103e2 0x2147448fbd0f05 0x3f1e3a184c292af 0x3f260a180c71a29)))) (q (q (q (w 0x10ea7e5c7430989 0x284416b4fcd8a46 0x3f3e162868a9423 0x1f0a7e8c5671051) (w 0x3f563f58fd38332 0x10f4054805d0495 0x2edc0028d728497 0xc5c0d74d73844a)) (q (w 0x170470241af863a 0x31ae6e58a1918d6 0x2aaa18bc3170cc5 0x385c0b54027804e) (w 0x8940338cd09c0b 0x3d8e43b8f6299a3 0x2ae27ebc54118dd 0x56c1b14fd98aa6))) (q (q (w 0x11f40918b0882b7 0x3f6e20d8b6f0a56 0x1ce20f1c1e30169 0x353432c4fa79f4e) (w 0x195c1fe4d4d970a 0x3f762f48b148caf 0x29ba522c63b1489 0x1cd27efcbb50b0a)) (q (w 0x149c63b83ff0246 0x2d4631d8b509fc3 0x11b42398a6f182a 0x3f8e2a0856d1406) (w 0x10ca111ccd10445 0x1d144ed84c7182e 0x2d4c07686c70d92 0xffc0918856982f))))) (q (q (q (q (w 0x1912668c52718ee 0x72c5bf46458bd6 0x198a5bfc5c31472 0x18046cc863d1f9e) (w 0x2e147dc8fde9f9f 0x274c6a185629fbf 0x9dc43483250e26 0xfa422187b311c2)) (q (w 0x91c2f68e511fbe 0x3ee445b883f0bd6 0xbac5c2863d16fe 0x2d344f84d439d46) (w 0x3c00680090bd2 0x1b6c1238bb51afa 0x2dfc2c2863d1a86 0x3a024f8cb851f72))) (q (q (w 0x19642f58d370c7a 0x350e51c86070cc2 0x17ac5b0cd7d16c1 0x3a066a185c31e7a) (w 0x350c2e18f3d16c1 0x182c6358ba69f73 0x1972635ce811f72 0x1704635863d1902)) (q (w 0x1d92635cf3d1a86 0x30523b2c3ab1432 0x31ac22e84631b96 0x3c51c8e7e88bb) (w 0x1a147e78009001a 0x11742c185eb0c02 0x2d4436d445d98d6 0x11742318a231a4a)))) (q (q (q (w 0x118c4b2445d98d6 0x2d460e186db0c76 0x1c4c4e985631d8d 0x2d441a08e8d0702) (w 0x28e431d866305d6 0x11740e185c30db6 0x117663584670886 0x11ac233835f0345)) (q (w 0x11740e4863d12ca 0x383222ecc6b08c6 0x30567c88b518b0a 0x1176635845d0a5e) (w 0x14bc1a0825f13b1 0x280c4838a231ade 0x118c50c49d9917e 0x3054221846713b2))) (q (q (w 0x34c434349d998d6 0x20fc2f588e50cb2 0x23b2164cc790592 0xb264ec82c90c62) (w 0x3345b983570545 0x187c3108e6d157a 0xb24512863115ce 0x27642b988ed13b2)) (q (w 0x33ec43442c993e2 0x1a2447083710bc2 0x20fc64383570a82 0x308c17585a50422) (w 0x36745128a390c62 0x23ac45b857311da 0x138c48b48698592 0x321c639883e93e3)))))) (q (q (q (q (q (w 0x18c42de85bb1432 0x23944768d9d1472 0x37bc0b5483f90d2 0x3ae445b486980fa) (w 0x139c06f84c291cb 0x2b9e13985fc957b 0x182a60ac18f0fad 0xdc405a4c6b88d6)) (q (w 0x259e4b3816c98f3 0xff2640c5b90c19 0x12dc06b4cfb806e 0x1c2c72389ca896f) (w 0x1592692c16f0d86 0x142426c87d912fe 0x11e423888f31636 0x99458f87b50886))) (q (q (w 0x3b024bfc8f704be 0x13bc3304315862a 0xd5c6eb44ef8cb2 0x22ba698c8fb1086) (w 0x297437485fd0bae 0x2c2a6a1c2690d92 0x2c2e13389a1010a 0x3a42198ea9085d)) (q (w 0x32bc6e385dd0e56 0x1b0c13380851616 0x26843858b0b9466 0x375e13389fc995f) (w 0x2892706c3731be5 0x16a41dc4e479832 0x176c2eb83b98b26 0x1a5439388fb0b53)))) (q (q (q (w 0x297412982d901c6 0x1c444ba89f30ec6 0x233c42089a10e16 0x214040807d03a6) (w 0x6ac1dc45db84ce 0x864117876314ba 0x2bac372870b0e22 0x1d7c0db87270696)) (q (w 0x1f40428e130d2a 0x28ba117c2670102 0x3d0c14889030ae6 0x1b0c351870b05b6) (w 0x494071816b0d8e 0xbb474d88ff045e 0x1fe42ed8a1705e2 0x22e46eb87d90316))) (q (q (w 0x161c467884111ea 0x20646e9888703a6 0x37cc1b3886b1c1a 0x6760ce886a845f) (w 0x2c1a1dcc3731ba5 0xee40c388191bae 0x8bc479819d1172 0x21ac44381d31be6)) (q (w 0x8be0938dee833b 0x210440c8f9f02da 0x5fc1dcc887119e 0x62c3fc834b0d32) (w 0xbb437587d90d4e 0x95c51882f305e2 0x23d445c82671e96 0x221c0e985871082))))) (q (q (q (q (w 0x37cc1b3875f90d6 0xfac01f4b07833a 0x3ec43768201007f 0x95c37586b508ae) (w 0xbb47a54e7f84d2 0x28c4721834b036e 0x1c2c42088f51172 0x37ac134825712ea)) (q (w 0x49c356869d1cfe 0x2c446788410772 0x95c37586a71ba2 0x3740748e1703a6) (w 0x1ed4134819d1f3e 0x221c2c3886b160e 0x115c6f143b99032 0x22e47a58a3103fa))) (q (q (w 0x385c1dc87f9031a 0x210447a88191f3e 0x1a9c35a8587119e 0x1ed413482570dd6) (w 0x21ac44381d3160e 0x62445c41fd833a 0x6260c187d9177a 0x1ac439143b990d6)) (q (w 0xfac08a849d1cfe 0x26a43768563002e 0x23cc22b84151f62 0x1ad446788f50772) (w 0x25d438586eb13a6 0x74c3da826904ae 0x127411d401790d6 0x158c050820107d6)))) (q (q (q (w 0x3ec44d486ed0bfa 0x274c35a8457082a 0x95c4ba877b0dd6 0x624479411584d2) (w 0xb6416d82a9022a 0x1a8c38581fd002e 0x9a412b86e712ea 0x74c0ce8b070f6a)) (q (w 0x221c467884111ea 0xd9c6f9401790d6 0x285c7238e168313 0x206447b8f4b138a) (w 0x62445c82671c1a 0x391c3ec419d90d6 0x23dc4438a1705e6 0xf0454a41fd9172))) (q (q (w 0x48c2eb8cd70bf6 0x2c2c0b6825511be 0x268438586c312ea 0x221c0ce81cd03fa) (w 0x1e0c00b88f911ee 0x383440c88f51f7a 0x22e41338841119e 0x67647d818910d6)) (q (w 0x5b446f812313d5 0x268438586c31616 0x34c20fec8cf1082 0x36bc7018c730b7a) (w 0x6742a481fd142e 0x23e44438df311f6 0x22e47068819002e 0x3754481818910d6))))))) (q (q (q (q (q (q (w 0x10fc2038c4c833b 0x3022100c45f087a 0x8041d385450c6e 0x8ee039808511be) (w 0x21ac2fa88f7033a 0x383440c801711f2 0x5e7628dd51206 0x1f6470b82f31499)) (q (w 0x240a1dcc819110e 0x374c0ce44159baa 0x3b144358e0d002e 0x26a40fa8fb0802f) (w 0x110c08f856c833b 0x17fc01f80a28d6b 0xfc2a086b4807f 0x37bc356819d11e6))) (q (q (w 0x16407480dd039e 0x372445783b91e96 0x210440c8dd31ba2 0x1b0c1338887119e) (w 0x1acc52e870b12ea 0x268438989d30e22 0x1ed4435801705d6 0x385a01fcdf306e6)) (q (w 0x221c0e982d90332 0xbac4d0870b13e6 0x383401f886b002e 0x27a4588856c833b) (w 0x11a421f843d0782 0xc8c6e3807311be 0xdf447b8e170772 0x67447c81991032)))) (q (q (q (w 0x268438586c304ce 0xfc435801705d6 0x175c2fd419d9c1a 0x23ec03985a504aa) (w 0x13641e0820107fa 0x158c2b088df0886 0x23cc47b852f16ca 0x376c4e843238746)) (q (w 0x237c6ee8f491d8a 0x361c589872f080a 0x95407481cd00b2 0x21045268f4b02da) (w 0x25d43618267119e 0x1c4452e870b1466 0x1664d0871313a6 0x237c202c4651581))) (q (q (w 0xc8c02c8073010a 0x2974385897504ce 0x268438989d30e22 0x37cc44387f911e6) (w 0x2064435801705d6 0x12c0ce818b1c1a 0x176c3af4059807e 0x5c175837d110e)) (q (w 0x23dc11d432390d6 0x335c0fe86708477 0x5b407481231b0e 0x210447f823b149a) (w 0xca447b8887119e 0x1b0c13386730bea 0x5c17589a10e16 0x1640c587f910d6))))) (q (q (q (q (w 0x674479832311f2 0x37cc01f8e0d1032 0x8ec76240179d36 0xc8c47c80170772) (w 0x383440c819d11e6 0x21ac2fa8267007e 0x5c1b388b8802f 0x2dc200bc4151be6)) (q (w 0xdc400b403f93a6 0x71471240179be6 0x302419d8de080b3 0x6763188e031716) (w 0x2fd20fecd351a09 0x3064331423b83f6 0x176e25885148647 0x181c12f85a512dd))) (q (q (w 0x14409746718c16 0xd261a4838080a3 0x1ab609181411ba1 0x34bc21186030645) (w 0x361a191cc730c7a 0x1ad60b6816f01d2 0x6a358c6b11d29 0x14c4132856314ea)) (q (w 0x237c3da88f300f6 0x28cc4b486b313a6 0x110c36d847114de 0x1c2c38787110e26) (w 0x1a041c087f90ce2 0x233c47a834106b2 0x2a3a00dc62911ee 0x29bc3da88f313ae)))) (q (q (q (w 0x19c4297844308e2 0x1832338c8f70d1a 0x1ed412f86ed88e2 0x1cbe47b8a8f070a) (w 0xbac50b85c31b5d 0x624762801711fa 0x1f66238860e8ebf 0x18dc4808a170ce1)) (q (w 0x17ac5b98d1b0c52 0x5c47e888706ae 0x21ac0c488b91d8a 0x14a23fccdf306e2) (w 0x14aa457c61b067a 0x1bb24b7c33f18be 0x22bc4b786ad17ba 0x1714397870b0d86))) (q (q (w 0x19c42f4867f0756 0x18dc4218901142e 0x221c31486390c62 0x3b1400b88fd11ee) (w 0xdc443581891172 0x3a62338c7f91be6 0x177c2b08def0802 0x1b0c3b989d31b8e)) (q (w 0x23d4397870b0e26 0xee2200c8cf1082 0x221c6d781af12fe 0x3b1400b88fd11ee) (w 0xdcc40c81891172 0x1fe46f9837110d6 0x240450b8400835f 0x237c4798085035e)))))) (q (q (q (q (q (w 0x13c0338ca90a82 0xcfc10b8bb7044a 0xeac1ec85b70a42 0x188c2b785730956) (w 0x22e447b88870c42 0x21ac1b988190312 0x108c29787f906e2 0x23ec2f08ec50d16)) (q (w 0x23f46f986710d12 0x8246d141af802e 0x2c4c2d080bf1902 0x36470b88f90a9a) (w 0xb5416b81cd03a6 0xe8c397870b13e6 0xdcc0c488b9110e 0x5c47e86710d16))) (q (q (w 0x1d7c148837110d6 0x37cc0d782991086 0x2862200c7f91d8a 0x171420046ad91ee) (w 0x23f4338868b0d5a 0x6bc14c8843002e 0x10063fc8ec51be6 0x28e41048ad917f5)) (q (w 0x100448085c31b5e 0x1a2c0d782991086 0x5c47e88f70ce2 0x6be3fc8df31d8a) (w 0x12a43048a5b1c15 0x36bc51c86230412 0x335a200c6310b86 0x18342b985e91626)))) (q (q (q (w 0x23dc10282090c12 0x237c6dc88f28ce3 0x11cc1ff87b51ba6 0x335c2958e2308c6) (w 0x18342b985e90d0a 0x11ce51988f70c12 0x68c2a08b550a0d 0x124c24480d70242)) (q (w 0x374c6e483b901b2 0x97c5ee820b0f6a 0x1884311867108e6 0x3b1400b88fd11ee) (w 0xdc443583731032 0x1c2c1ac83350672 0xd54421875f0702 0x6bc1a087f91be6))) (q (q (w 0x6a105c1891172 0x3e3c47c401b8c6e 0x6c10585a50b72 0xe0438784011202) (w 0xcd442181ef0ebe 0x1fe40d7834106aa 0x62445c837110d6 0x5c47e88f7110e)) (q (w 0x5e20a8df31d8a 0x5b200dcf611101 0x5bc407418980e6 0x95c0e68b12835f) (w 0x9a42b1875b0d52 0x118429788931112 0x1eac5f3852b08c6 0x24c043805f10c2))))) (q (q (q (q (w 0x1cc21c8443111a 0x124c5f4420b8882 0xee65f3852d1626 0x27431184b508bd) (w 0x32cc0d9813b0192 0x11044ce83b90a42 0xcf4311409d8872 0x213c1d58d69096a)) (q (w 0x27404b80311626 0x107c22083b90a42 0x204a04ec99d0872 0xb344a78a31138a) (w 0xd040b183670242 0x2d4c6954163867e 0x32fa1dcc6eb0d4e 0xee412b82590436))) (q (q (w 0x7340f4820502c6 0x44423183f91626 0x2f9c6bd80b5002e 0x82c6598953158e) (w 0x184048808700be 0x267404e80050016 0x27622080730872 0x15417881a70dc5)) (q (w 0x58e0e98385133e 0x82e26d84df0e45 0x223a10dcf771859 0x2c9a1dcc8971522) (w 0x31121fcc70b0f1a 0x1d04260849b0c26 0x123c24682a4882b 0x11ce271856488c3)))) (q (q (q (w 0x5411882b514e1 0xe14056811703f2 0x3dca0fcc16f0232 0xe0c1c0826b04de) (w 0x114422a8a2084d7 0x10fc1f78ba2856b 0x34b42944613887a 0x7e41c046718a4e)) (q (w 0x22c417a889a83f3 0x1bb67c988948d5b 0x231c4a282f51341 0x2eac40d472f912a) (w 0x92434285f28e83 0x6fc2f58a568be7 0x94e13382528ebf 0x23fa352c6a51d11))) (q (q (w 0x3e5c0b54773971e 0x1104091847d075a 0x1dca3dac52b0a4e 0x1dce49180d901da) (w 0x25123fcc4851629 0x248c17582f5191e 0x26e41978a789033 0x213e4ac83829083)) (q (w 0x214420832d0666 0x115c59c816c90d7 0x12c0d0488780ee 0x153450c80710152) (w 0x99c43548b98a82 0x23ce1b38da691bf 0x482352c6a515d5 0x30409048f5808e)))))))) (q (q (q (q (q (q (q (w 0xc744e38495018e 0xe8c1d0804d1832 0x3ef43ad48f78b8e 0x23e6042826716ca) (w 0x23fe17980dd1499 0x2147de8739089d 0x113e49088d910aa 0x28c2480c2f51519)) (q (w 0x1de2491c9cb05a2 0x1ac40fa477985e6 0x28c2b1856507be 0x1acc4e982570862) (w 0x1c4438989751466 0x19820fac44b0e16 0x1ac632d863b15c2 0x3744acc2f305b1))) (q (q (w 0x1dc4e1832492ff 0x1854328499d84ca 0x32424e1cbab09c2 0x123c0dc49d187fe) (w 0x3b47cb8b528373 0x285e4a98bfa891f 0x11fa52bc2cd1f09 0x10746b243af875e)) (q (w 0x154c1ab8ce0951b 0x231425c83829523 0x297438585fb0973 0x232a54ac6c90d86) (w 0x36ea560c94304ce 0x24d251dcdc71476 0x230a334c8a90cd2 0x17e456082670bc6)))) (q (q (q (w 0x5ac41245e38bfe 0x17e64b186cd1342 0x2c6c6f28509063d 0x6fc0e285ed0c66) (w 0x71c6f6824695c3 0x2c2e2268430960f 0x1452588c3e31575 0x2c7c2598a5b14de)) (q (w 0x2c6e6b78de51d46 0x2c9e27180e10989 0x10fa349c0050d25 0x206a59cc441082e) (w 0x2536486894d138a 0x7b60f68f17170d 0x2dc6478866711d1 0x204a5c3c47d1611))) (q (q (w 0x17e636685f902d6 0x150456f8a511fad 0x25fc7e24a518756 0x2e3e0b786c70d46) (w 0x26825dec5491919 0x12b4637496d92da 0x32225eecab9162a 0x2fbc5ba4be997de)) (q (w 0x369a5fac4e105ea 0xafc1524bfb86e2 0x31367138ab0985b 0x3b142b68d5316a5) (w 0x1b0c6268485131a 0xe042948cff0e16 0xd0419c835506ae 0x34e444a80b51d1e))))) (q (q (q (q (w 0x2fec786854106e6 0x34f2626c6651b4e 0x2c5262fc3ab14b6 0x1a2c4c684ad101a) (w 0x3c3444a82f5189a 0x15047ec8c5f128a 0x369c7e28e8f0cca 0x296c4c6851c989b)) (q (w 0x5c56d8b5901f6 0x291c091872517ea 0x22542948aa3162a 0x2ae4626890f128a) (w 0x199478683731a72 0x32466d383671d1a 0x21406c81d3171d 0x23b426a8e91143a))) (q (q (w 0x21cc1e38c2f1eda 0x149452d81bd1552 0xeac3218143028a 0x32442ba84ad12de) (w 0x3a3c0e5868b0c82 0x34e455c8895016a 0x369c5fd8f0d06e6 0x3bc447641bd8cca)) (q (w 0x1cc0428077192e 0x5146fb816d00e2 0x2fec05a8da70246 0x36c4109824a90e7) (w 0x1dc3df846b18d6 0x26b4392424b80e6 0x1f9c64184851dc2 0x92c37689bd002e)))) (q (q (q (w 0x14a41b988950816 0x110c64b424b8a56 0x10bc03189bd1b72 0x92c476840d010a) (w 0x21cc29583ff1aca 0xe0438586c31466 0xd647468cff05ea 0xd041a9835506ae)) (q (w 0x2ae41b98d39037a 0x2d43328da71d1e 0x2514786889517f6 0xef20decc4d121e) (w 0x964074872b03a6 0x371c37686b50862 0x1aa43668a330bba 0x1efc3ad87511a26))) (q (q (w 0x215422184710ac6 0x2140b3889511b2 0x3b466380168497 0x3a440e98a0101b2) (w 0x183474685b705ea 0x24e46d3824b06ce 0x3c3444a8bfb016a 0x14bc626890f128a)) (q (w 0x200c50c83d90a8a 0x199474781bd0a9a 0xa5c04581b0877b 0x2edc4ce833f0f7e) (w 0x10fc0e985230816 0xbd47488cff08ee 0x3a342db85c507e2 0x23b423183670c1a)))))) (q (q (q (q (q (w 0x2fec05a8da7077a 0x28644a28f0d112a 0x6f46fa86410a8a 0x209a0dec6651d1e) (w 0x369c0de829786e6 0xb24125860c837b 0xf642e0890f1006 0x15142a0854d142e)) (q (w 0x92e186852f1432 0x23dc13288ff1439 0x11c458a87bf19d2 0x22542e1860d16a2) (w 0x18ec1d5830d1d1a 0x92c34685e90d16 0x3c340de83731a72 0x3a3c49c8bfb016a))) (q (q (w 0x1a347c586651b4e 0xdcc69c824b18e6 0x24e45fd80b51e1a 0x369c33281bd1d1e) (w 0x118c57d8c6e877b 0x263432c46418746 0x108434086410756 0x33fc2e1860d0c12)) (q (w 0x92c63983bd06ae 0x3a3c0de83731a72 0x2d433289391b4e 0x3a320decf0d17f6) (w 0xdbc479889511fe 0x2d4042824b9b4e 0xef65fd81bd04be 0x92e0de825f0495)))) (q (q (q (w 0x3a441e08dab0c7d 0xdbc44a89fd03a6 0x10fc7468cff06aa 0x11ac1448281050e) (w 0x92c03980770f7e 0x369c0e583bd11da 0x6f412f80b50cca 0x74c753424b97f6)) (q (w 0xf041df8e911d8a 0x2d44a2863f05ea 0x369c332835517f6 0xef460c82c8877b) (w 0x33fc203836f112a 0xa1c21f843d1d1a 0x1efc23582890502 0x1cc042807711da))) (q (q (w 0x2d43328da71d1e 0x1f9c5fd81bd04be 0x140c5de43bd8496 0x3a3c47682c91832) (w 0x3a42164c665061a 0x74c2e1863f8b3a 0xd5c5188cff039a 0x1524697868d0682)) (q (w 0x2d46d381cb0bd2 0xef45fd81bd04be 0x1906332830d1d1a 0x1c2c26988190709) (w 0x3640768975002e 0x3a440e98dc504ae 0xb243208c1918e2 0x19940e5830d1d1a))))) (q (q (q (q (w 0x6f412f80b51d1e 0xef412587e717f6 0x299c2694641912a 0x13dc0e98e91185e) (w 0x3b44ba801704ae 0xe14526870b01b2 0x2d474781cb05ea 0x1f9c5fd81bd04be)) (q (w 0x251444a83bd0496 0x6f66d38fc50c82 0x19040de85491571 0x138448741bd8cca) (w 0x92e29785411b52 0xa5c6d3836f0379 0x51439241bd9b4e 0x231c0cb87be877b))) (q (q (w 0x2e3c13382690fce 0x3db400b4641938a 0xe8406e80ed0fce 0xd9c39746ed859e) (w 0x72c2cf85bb1007 0xb3c0de893f1b4e 0x74c3858e910792 0x5bc32086c3039a)) (q (w 0x369c0de86ed127e 0x13844be43c99d1e 0xf0c22f843e8ddb 0x21403b88ed0f7e) (w 0xe8c74783c900e6 0x1a221e4cda718f2 0x7f60fe8d05186a 0x3f0a40cc4490739)))) (q (q (q (w 0x369c14b8da70792 0x272c1a0868c852f 0x34e413380ed010a 0x23b45e38a831d1a) (w 0xe9c6468f1d092a 0x1c0de893f1b4e 0x199474782971432 0x2aa460443c99d8a)) (q (w 0x125650c800718ee 0x2dd4361870b1005 0xdcc69c84950246 0x2fec05a83c91816) (w 0x6f449f8da71d8a 0x199474782971432 0x101c21d43c9912a 0x23b43df845f079a))) (q (q (w 0x3a3c039808500ee 0x2db44874495874e 0x23b43858cf90e5e 0x2d6c36187390bba) (w 0x10840b68fbd1372 0x236442a84950836 0x34e41e489391242 0xa5c50c8c5506e6)) (q (w 0x3a3413386651d1e 0x2d46d3812306ce 0x2d6224ac1bd127e 0x12541d584850966) (w 0x28646d383390d16 0xf243328e8f052e 0x31ec224890e8673 0x34fc3218267089e))))))) (q (q (q (q (q (q (w 0x23b45e38aa71d1a 0x12141d589eb0836 0x34e419c8c770a56 0x369c72580b506e6) (w 0xa5c50c81bd127e 0xdc41e486651d1e 0xef214bcf0d1b4e 0x33244d043398286)) (q (w 0xb6c50586f2877b 0x3a4407681d30c82 0x29445a68ec5121e 0x31dc68a8ad515ba) (w 0x3346538bdf1546 0x3a3c0e58291066a 0x199419c81bd127e 0xdcc69c82970e4a))) (q (q (w 0x8bc1a843c99b4e 0x85c4dc8a791c3a 0x1b4419f8e130e0a 0x8a41ab81b70d32) (w 0x8be17682f10652 0x248c37280810439 0x8bc112833f0682 0x392c33282f105da)) (q (w 0x24e449088d910aa 0x99c1278da70672 0x3c3444a81bd127e 0x8be14b87250156) (w 0x36fc39385a9121d 0x297434a8199133e 0x1efc4ba89f30ec6 0x1c44042807d0102)))) (q (q (q (w 0x26847a5899d0e16 0x74c6eb87e7045e 0x99c49c88d910aa 0x3c3444a81bd127e) (w 0xd4614b87250156 0x27cc476877305b1 0x3d2c3858073010a 0x6f449f822f1342)) (q (w 0xf4a117cf0d112a 0x28646058c8313d6 0x32cc11781cd18a6 0x34e41e483511d22) (w 0x3a3c0e5872506e6 0x3c3444a824f037a 0x369c14b83390cca 0x28647a08c0a845f))) (q (q (w 0x16ec1f78bcc86a3 0x88419f43c99966 0x171c58e444f86ae 0x1f9c2888e6d001a) (w 0x24fc1b98d391bae 0xd441e48e9103a6 0x369c74781bd045e 0x72c14b824f0cca)) (q (w 0x113a006cf0d112a 0x2c00681c5054a 0xa5c19c8665045e 0x267a006cf0d1b4e) (w 0x8be1338d290bae 0x299a24aca851ea1 0xf1450c8c771e82 0xe841d18c6e8967))))) (q (q (q (q (w 0x12cc76283d30496 0xce449c8e8f0cca 0x12546598da7052e 0x93c6d382970396) (w 0x8bc748871313a6 0x1c2c4ba871114ba 0x344a2837d0e5e 0x6f449f8f0d112a)) (q (w 0x122c63b424b9272 0x123a24acc570782 0x34540428caf08fa 0xdcc69c849511da) (w 0x92c3928cb3075a 0x25d452e822f1d22 0x1cbc17a870b0e22 0x3c3444a800d128a))) (q (q (w 0x3a3c33281cb06fa 0x24fc49c88d910aa 0x369c14b8339037a 0x31e46d38fc5049e) (w 0x1cb402b400d9b4e 0x17fc24e853709be 0x1ce42248b650aca 0x31ba02bc7830eb6)) (q (w 0x17f42f08a451016 0x19942a0856d0886 0x130c09383ae837b 0x7406f8b0f098a) (w 0x143c20783ff143a 0x6f426c8adf10b6 0x1c2c36180571216 0xd041ac83830ffe)))) (q (q (q (w 0x24646d38e8f0cca 0x3433588d5109a 0x1d2c39c8429097a 0x294200ec6490f06) (w 0x15e2a0868d1e3a 0x242c2248d6116c9 0x7468f863b00ae 0x19ac7478665126e)) (q (w 0x1e0c3ad84bd001a 0x136458e8d4e803b 0x396c3dd41bd8b86 0x6f42b284430896) (w 0x12f4006866b0aba 0x3f8a0dec5c30eb6 0x3a3c332846d15be 0x8bc32a856c845f))) (q (q (w 0x740de890b0a82 0x3a3c3328d9903de 0x15a00ec00d0cd6 0x259202bcaf90c76) (w 0x3dba0dec3a30c76 0x8be3458b730a5e 0x170430782810f75 0x158c49b84430896)) (q (w 0x14bc50c867f16ca 0x17ac5b489368497 0x8bc125868d0bc2 0x19941ab80571216) (w 0x343358da71d1e 0x8be3c1875b097a 0x15843f184d9062d 0x28642e0890b15ee)))))) (q (q (q (q (q (w 0x18f402c80570a5e 0x8bc00e835518e6 0x19ac6d38e8f0cca 0x763ad84bd001a) (w 0x14bc117c4e10ac1 0x2be4345890b052f 0xc5e006866b0cca 0x11242978bdd126d)) (q (w 0x199427085650ac2 0x24ec3ad8429097a 0x17c219cc00d0cd6 0x15043468bdd1e3a) (w 0x199418b83391216 0x24ec3ad8429097a 0x38a21d7c00d0cd6 0x10a41658643074e))) (q (q (w 0x12566d3866506aa 0xf7c03584971c11 0x48c058843101d6 0x1e47d080a30142) (w 0x110c23c87bb1776 0x2c5424584a90ada 0x1a1c78e8fd71812 0x213448c86650a82)) (q (w 0x12f4006866b11aa 0x11fc260406b8852 0x2bcc03f80830856 0x15942b084451d2a) (w 0x1ac485853109c2 0x1c4436186b3092a 0xd641c187ff0e16 0x24646d386650682)))) (q (q (q (w 0x1d2c39c88d5109a 0x19ac00e893b0eb6 0x2a44714406b801a 0x71448586430a82) (w 0x1ac18b83af0672 0x369c332801d1276 0x1d6c214800d0cd6 0x1ae47c80b4803b)) (q (w 0x14203fc0851f79 0x28405880eb02a2 0x1465dd80791f42 0x99449b87d90f75) (w 0x12a4257408384ce 0xec1e183ab18ee 0x31da0a8c9eb008a 0x242a18bc3a3090a))) (q (q (w 0xebe29785411502 0x11a4691846f0ff1 0x242c2b68373033e 0x3a3c1d78f2f09e2) (w 0xd4c74683410226 0x19ac3328da706b2 0x302a1d7c4d9001a 0x67c23c847508de)) (q (w 0x10c62a0856d06e6 0x3a44237c20111d1 0x74c6e387bb00e6 0x25fc06e8dc902de) (w 0x2bf431d83731a72 0x3a3c26c83af1276 0x27cc1aa83571b32 0x1c2c3618bfb016a))))) (q (q (q (q (w 0x3c3444882f30702 0x369c1a98e8d0682 0xebe006866b0cca 0x37dc06e814f022d) (w 0x1c3c35c83731a72 0x3c3444882f30702 0x1ffc1a98e8d0682 0x19ac3328da706b2)) (q (w 0x23b223fc3af001a 0x34e42038ec51cd2 0xdcc56f84fb10b6 0x11fc2b0890b0862) (w 0x1c4c4e981131d1e 0x1c2c3618bfb016a 0x3c3444882f30702 0xd641a98e8d0682))) (q (q (w 0x3433586651b4e 0x74c31f4431875e 0x18542d289b3039a 0x10c449d89f70ca6) (w 0x25a45fd80b5075e 0xe04385870f13e6 0x3a341a081cb05e6 0x22443328da706a6)) (q (w 0xebe006866b1e1a 0x7340e985a50c7d 0x27cc4b489b30ca6 0xe0430a870b0e1e) (w 0xbd41a081cb13ee 0x343358f0d1122 0x369c33283531d1a 0x11fe1b98d388863)))) (q (q (q (w 0x24ec1b884310169 0x10c6006866b1b4e 0x3b4042825f1395 0xdcc20b8d390c1e) (w 0x142416586811676 0x3a3c330865b1832 0x22441a98e8d0682 0x3b1416480b51e1a)) (q (w 0x366418e85c3138e 0x369c332835506ae 0x3433583af0fc6 0x12565fd84310917) (w 0x288435a8e6f10d1 0x159469c84531d2a 0x14dc36189d306e6 0x25cc38587130a66))) (q (q (w 0x125449b826715d6 0x213448c8bfb016a 0xd4c746834111aa 0x19946d383590ffe) (w 0x343358f0d1122 0x99403b8f7a892b 0x60c69c8c79092f 0x66459a87bb1d22)) (q (w 0x10c424a890b0a1e 0x36641a98e8d0682 0x369c332835506ae 0xebc3f18f0d1122) (w 0x305a218c00d0cd6 0x11442b144958766 0x274c35a8e950e46 0xe0438587130d86))))))))) (q (q (q (q (q (q (q (w 0x127617a84ed09d2 0x8b40a5862b0575 0x1acc49d816d0142 0x1c3c3888b350d86) (w 0x248c1698e910e16 0x125c1c18a3114f2 0x34e41328e4500ee 0x6641b984430f76)) (q (w 0xd0448c85410ada 0x3c3444881ef0ffe 0x10c426c8bfb016a 0xd5c6cc83af0fc6) (w 0xd641a98e8d06aa 0x1994006866b1b4e 0x11fc03b849c8143 0x1ffc46a884d1232))) (q (q (w 0x2844858bfb016a 0xd642188f0d1122 0x3a341a0800d0cd6 0x52e6d3866506a6) (w 0x298c03889a30ac5 0x2884474840f0a6e 0x44039808501b2 0x5140b6816b10d2)) (q (w 0x213448c81230286 0x3c3444887ff11aa 0x1241ac8bfb016a 0x19941aa83571b32) (w 0x19ac1d787e31b4e 0x1ad43914049801a 0x23b40428faf088a 0x213448c83ad1dc2)))) (q (q (q (w 0x3c3444887ff11aa 0x369c1ac8bfb016a 0x1994747800d0cd6 0x23a426681b880e3) (w 0x135406c80fb1b8e 0x12418b8071099e 0x52c3dd817f1a72 0x1c4c3618a3313a6)) (q (w 0x13a41c080170e16 0xd0417a84e109da 0x242c05a8f0d1122 0x10c426c8bfb0142) (w 0xd5c6cc83af0fc6 0x369c1a98e8d06aa 0x1994747800d0cd6 0x35c07d8e708093))) (q (q (w 0xdcc64180110346 0x301c2e382cb06a2 0x2844e386cb0916 0x3a3c1ac835317f6) (w 0x12449d8b35063a 0x19941aa83571b32 0x19ac1d787e31b4e 0x1c621884d9001a)) (q (w 0x50c0608e4f18ed 0x37fc60540c181ae 0xe8c1d385450c76 0x39c41b981a28297) (w 0x23b40428d248373 0x103c5de8d390e3e 0x213448c83ab06e6 0x2d4448834111aa))))) (q (q (q (q (w 0x242c76284db09be 0x52c06081b901b2 0x12449d831d00e2 0x13647468bfb0142) (w 0x3c341d787e30862 0xd641aa83571b32 0x369c006866b06a6 0x3a2a116c6651d1e)) (q (w 0x68c205845f19f6 0xdcc59d8c6f1546 0x23dc02686630596 0x6e411683a10b8e) (w 0xc74038814b0182 0x136405080491276 0x36641d787e30862 0xd641a9835506ae))) (q (q (w 0x3a3c006866b1b4e 0x2fdc36340498cca 0x3cbc181878e809b 0x48c006866b143a) (w 0x3b146d381411a72 0x45c0a9838080e3 0x24ea060caf70143 0x52e50e8f6317d2)) (q (w 0x199426c84fd09f6 0x48c1be8f0d1122 0x50469c800d0cd6 0x11a43fc41b99b4e) (w 0xf3458a422d9a46 0x121462c42bb89a2 0x8b40cf80fb0576 0xdf40dc8b770ada)))) (q (q (q (w 0x51400881370282 0x1246d3868d0286 0x1994747800d0cd6 0x203413989368373) (w 0x66428383850f76 0x1b0c03882f50e16 0x3c745ba893b162a 0x6e476280571552)) (q (w 0x48c78688911d1e 0x34e4006866b0286 0x1a2c6d3868d0282 0x58a02bc6650092) (w 0x2d44d0826705da 0x24dc2f883710452 0x224448c8da70652 0x302038c00d0cd6))) (q (q (w 0xb2450e8d4f05e6 0xeac5a68e9100e2 0x1ae4374870b0ea2 0x1b243618429037a) (w 0x2dd458a893b0d8e 0x2aa478e8bf501da 0x224474781cb1d8a 0x1ffc0a181231e1a)) (q (w 0x1a340a08d39026e 0x1994024868b1b4e 0x3433580571216 0x3065f589d880e3) (w 0x3ec3068da109a1 0x29d432787e30b4a 0x19ac78688911d1e 0x13420b1c3cd001a)))))) (q (q (q (q (q (w 0x5b406c807310f6 0x58a0dcc12302d6 0x1b0c4b4870b186e 0x50469c81b90d8e) (w 0x1994024868b0c52 0x441e680571216 0x1c46d38143028a 0x19ac786889105ea)) (q (w 0x322450e4163801a 0x58c26c84f717de 0x1994060893b05ea 0xdf478688911d1e) (w 0x34e4006866b0246 0x3060388da70282 0x136427f84f70295 0x3c344488e8f0cca))) (q (q (w 0x34335812306fa 0x1c46d381411a72 0x1f8c07d88f48297 0x24ec3218a75058e) (w 0x3e3405a41638c52 0x3db4647837105d6 0x30bc78688911b4e 0x3433584850756)) (q (w 0x23d20dcc1cb1d1e 0x32240b587e301b2 0x58c16387950d9a 0xeac0a581b90c86) (w 0x3044768fdd090a 0x48c78688911d1e 0x34e40a181450022 0x1a2c05e868d0282)))) (q (q (q (w 0x369c09b86650092 0x3433580571216 0x3db40d040c180e2 0x52e5ac84850756) (w 0x7140a58beb1535 0xdf474780c10be2 0x1a2c0a081430022 0x51433280490d1a)) (q (w 0x19ac02b8da7026e 0x255a038c071001a 0x2d6c05a88ed04ce 0x2354426891906e2) (w 0x34e40a181450022 0x15c48585e10282 0x17a449b841b0842 0x1246d3868d00e2))) (q (q (w 0x15e006866b0cca 0x1c605480410341 0x23e4474808b12a9 0x213448c8371016a) (w 0x50c0a2801111aa 0x14bc6d381411a72 0x242c2918e8f1432 0x19ac33280570a82)) (q (w 0x22c55540c1801a 0x13641e383fc82c7 0x1d6c00e8561002e 0x180c13d80b500fe) (w 0x2354426891904be 0x6e6021800d0cd6 0x13442d285911d89 0x1d442b084d907fa))))) (q (q (q (q (w 0x2d436386c31592 0xcc0178e9102da 0x22e471180730112 0x11c40b188ed0372) (w 0x10c060893716e6 0xdf478688910092 0x50c0a280110246 0x14bc6d381411a72)) (q (w 0x15147478a190a92 0x19ac2a0890b0a42 0x15c332867f001a 0xdc444380b48087) (w 0xf0c23b893704e6 0x10c3dd89df11d2 0x51400881230bc2 0x369c0a08d390286))) (q (q (w 0x15147478a190a5e 0x15c2a0890b0a46 0x10e006866b0cca 0x1f8c00b83c714c9) (w 0x224406c80dd01da 0x7f432b81208113 0x1a242688d4f008e 0xbd432740c189b2)) (q (w 0x112449b85c11276 0xff47e685a511da 0x22440608029005e 0x10c34480bd0c52) (w 0x25a41ce84430092 0x1d442b084d90d8e 0x1484044816b0d86 0x51400885491432)))) (q (q (q (w 0x48c7478f0d0286 0x369c0a08d39026e 0x15c2a0890b0a5e 0xa6006866b0cca) (w 0x97c12588b90345 0x3b14476801d0672 0xa41e383c30066 0x1b0c36684430ea2)) (q (w 0x1a24044816b073a 0x1504290890b0086 0x15c29785491432 0x4dc0a28d390022) (w 0x199409181430282 0x343358da71d1e 0x761be8f0d0092 0x141e383c31c11))) (q (q (w 0xa650c84d5000e 0xdc405a83731f19 0xa45f584f71ec6 0x72c2248937185e) (w 0xdf478688911b4e 0x242c7478a190a92 0x3433586650a82 0x740038e0911da)) (q (w 0x13dc0144033800a 0x2d46e380dd0fc6 0x158c3ad86cd17f6 0x14bc4488e8f0066) (w 0x19ac2a0890b0a92 0xdcc69c88ed001a 0x7400280071c12 0xa63328da71e1a))))))) (q (q (q (q (q (q (w 0xdcc01484cb0295 0xdf46d38e091a2a 0x15047478549003a 0x1c00286650a9a) (w 0xce04581a28053 0x15342a0837d012e 0x1dc11b40438cca 0x1eec7da83830eb6)) (q (w 0x117c16685631be2 0x20bc05a8d390886 0x2aac49b837106e6 0x24646d380290086) (w 0x2f7c1be88d5109a 0x28642978049003a 0x19942a0890b1d1e 0xff2014c00d0cd6))) (q (q (w 0x8a46cc85c70d62 0x1eec0db804b08be 0x74c4e280771c26 0x16474880ed04ce) (w 0x27645a68d39126e 0x1f8c49d83731832 0xbcc17882ed05ea 0x213448c81cb05d6)) (q (w 0xdf4786889111aa 0x1524024801d17be 0x3b143328e8f1432 0x369c7a880110156) (w 0x2d4006866b0052 0x270c1e4893a8087 0x74c4f989691d22 0xe14753870b0e1e)))) (q (q (q (w 0x286478688910396 0x19942a0890b1d1e 0x2d4014800d0cd6 0x24dc2f58c6a8097) (w 0x12c12f82671172 0x3b46e487bb08be 0x3c344488e8f1a72 0x12400e8bdf06fa)) (q (w 0x3d4476286650a92 0x2d4006866b1b4e 0x369c1b983710086 0x266c28f84ce8087) (w 0x2f7c02183bf12aa 0x3a3c50c8049003a 0x1afc69c40438cca 0x369c06280ff067e))) (q (q (w 0x34e2025c0d90092 0x24423b8a4f138a 0x12c008840b010e 0x2d465e8e9103a6) (w 0x369c0e580d906e2 0x745ef8f0d1122 0x10c03980290092 0x19947478a19077e)) (q (w 0x452025c00d0cd6 0x34e449b8497068e 0x21c04884770f76 0x213448c8e8f0816) (w 0x12400e8bdf11aa 0x15343ff85411216 0x74c02180730cca 0x343358f0d1122))))) (q (q (q (q (w 0x15c21b801080af 0x72c05a8cbd1d22 0x10c014801d1e1a 0x19947478a19077e) (w 0xdc4025800d0cd6 0x26c0d1404b9b4e 0x15342a0837d011e 0x99c6c640578cca)) (q (w 0x27645a689371d22 0x158426c84e11276 0x3b45a986c30ea2 0x15c05a83731a72) (w 0x10c039804b1d8a 0x3c344488da70396 0x3a3c50c852f06fa 0x19ac33285411216))) (q (q (w 0x9046194043801a 0xcfc49b823d044a 0x345469c80cd11f2 0x213448c800b06e6) (w 0x3a3c50c852f11aa 0x23b433285411216 0x740218371016a 0x369c006866b0092)) (q (w 0x196417a893a8097 0x13dc12f867f070a 0x1f8c385860d0c0e 0x3744ba89b5198e) (w 0x74c34b825901b2 0x21449b8c2f1d22 0x85c1118d3911f2 0x72c19f844f06e6)))) (q (q (q (w 0x224446a884d1232 0x3a3c50c85490a5e 0x23b433285411216 0x740218371016a) (w 0x446d380491e1a 0x3433580290096 0xc8c480893a80af 0x31fc68f82bd04be)) (q (w 0x314c74881d3038a 0x19947478a190396 0x12c15281c103d2 0xa4444887790fc6) (w 0xdcc69c808500ae 0x10c1b880b511da 0x369c0248f0d0052 0x2c5a044c00d0cd6))) (q (q (w 0x24ec17a89011d56 0x2140e980891c0e 0xdcc6298d391d22 0x235442689190396) (w 0x23b47478a191122 0xa44008804f016a 0x199463f8d1f054e 0xa940e081e9038a)) (q (w 0x10c1b8804b00ae 0x19ac0248f0d0052 0x3182014cda7001a 0x30b2021c33f06e2) (w 0x14a42958043019a 0x199400e80290d1a 0x7678680491b4e 0x74014c3671185)))))) (q (q (q (q (q (w 0x36006866b1b4e 0x228200ec5831cc9 0x19246f984e11e46 0x123477f85728093) (w 0x2274097404b995a 0x15e00a814d106a 0x46408b832f00a6 0x1af41c0816f015a)) (q (w 0x130c3a589630d9a 0x4ba044c0df1612 0x14c00a814d106a 0x2b408c8117065e) (w 0x1b3435e816b02de 0x3b2c32889f70f2a 0xe5c31186290c62 0x3406f808908fa))) (q (q (w 0xdbc1bb8d2b1da6 0x13cc5e28a98811f 0x3c3c2698aff0a82 0x13c19780568137) (w 0x5ac0b78119022e 0x2b404d80d91e0e 0x1e541a086cd0d7a 0x18c4765865113ee)) (q (w 0x21242bf86230c52 0x23c6f98cad091a 0x34ac769800d1e8e 0xbac1b78ebd06ee) (w 0xf1450c8e3c80af 0x15fc2b981b30796 0x12341598d851296 0xdbc769800d195a)))) (q (q (q (w 0x321c2dd8a188137 0x28e46e58573017b 0x3cb451786311b2e 0xda402b84d90136) (w 0x15e1b78ed3001a 0x30246f980df1fb5 0xfec50c8b8d1916 0x36bc3188a5909b2)) (q (w 0x34ac769800d144a 0x15c1b78ebd06ee 0x23e181808e8183 0x3b2c75e8df31e5a) (w 0xdbc06083691e8e 0x2d44d08ef6822b 0x19443ca896306ea 0x26c31184d90c52))) (q (q (w 0x3d1c1818115091a 0x340608ecb06d2 0x2f12060c36f1d7a 0x286454c83ab0682) (w 0x188c3148c4913ee 0x1234424857f0ae6 0x340478df3195a 0x3af41818ed30182)) (q (w 0x26c796408f86de 0x42a08ac36f09b2 0xdbc7658115011e 0x36bc7678a2e811f) (w 0x3402b80c1011e 0x3f6a02bc36f1da6 0xeac2cb82e901b2 0x15cc6f98a19171a))))) (q (q (q (q (w 0x1b2c26c85090a22 0x36bc517863114b2 0x3b4c0068313144a 0x15c1b783771a56) (w 0x18dc2448622811f 0x48c5c385268183 0x28641d5879f0812 0x10e477d410b8afe)) (q (w 0x1d2c28f854d0d9a 0x11f430b84c31812 0x4566958ed3001a 0x36720a5cfab12b5) (w 0x1e54366814b1b8e 0x45431186290c9a 0x42c1d083f70b6e 0x23c76583771a56))) (q (q (w 0x341b78ed30182 0x2d42b985950b4a 0xfdc286856c8217 0x38f430b8bb0822b) (w 0x15b41d589ef0842 0x13640248541022a 0x3c46f981b30216 0xdd406c80f901fa)) (q (w 0x3b2c02b859705d2 0xdbc76980c1011e 0x42e2b9857f001a 0x73451882671ded) (w 0x36741e980850b42 0x2d541a084211e92 0x149c30b868b0d0e 0x340028409132a)))) (q (q (w 0x15fc50c85731a56 0x45605a8f471da6 0x3acc0d98d6b05d1 0x3b7404141b98ae6) (w 0x2145d38a3104ce 0x3674303800f0682 0x7340ef86390d1a 0x188c5b78407082e)) (q (w 0x3c42498bf905d2 0xdd405a81150372 0x15cc02b83771a56 0x15fc1d58a190216) (w 0x3d1c0068ed30182 0x7c36f06d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,242),(7,1022427078925410482),(8,80273610948714),(11,14362787926),(13,911196412064140109638250856502),(14,130304208887976),(19,72846340893923491622494343),(20,12550225984),(25,67707483715243749881798791),(31,1932106369059225617),(33,8744671025029327503514),(36,1008923976758403161),(37,1094492918897762454),(38,10588976097641707798553),(40,3189376805062066332831583849902155996778979345),(42,747805852612901954708832616486),(43,12282380440),(44,1139547611030061237),(53,28913001068224460577174149559170121759),(54,39216363952735839507381492535377657994),(55,111611974123661),(56,37222603098597377640277616519279640711),(63,8782530970267750569991162705494047),(68,460540294192295783837110362137),(70,932325396946477086),(71,16711606450),(77,118761685704882),(78,601708682713170795202264613038),(80,6491064347701306574378929165115414),(86,86448526675474818955157523),(90,1425454),(91,282270278373146871828672757766),(94,76473745668180420343922861),(95,116560246309013),(96,139104530112690),(101,133605830647955),(105,73752592536779443454320793),(106,1103480874954039442),(109,113647623771502378138214455),(130,9150620989088540336225),(133,1049463520096608434),(134,963870386419859607),(135,131957301805227),(151,163425615864559321056148537350),(153,16107626608),(156,8855279415932480438384),(158,972895731106586825),(165,62871780463815627174404230),(168,344403642520783996100906550309430838280327),(173,7084401006900703232155),(177,1085481323139833991),(186,1139544311555858619),(196,157239759593498),(206,76473745663680668268716211),(213,194621209395299),(214,91819019944070),(215,10552357352159087607822),(216,98416089710726),(217,124804368777350),(219,14905419600110310195234),(221,95117554827398),(234,2089335797133173826439968242941962),(235,10846928735012546469894),(236,10847144907794660253702),(237,1085494517078286505),(241,1044962122311065646),(244,819750800968704134),(245,1035927981531660455),(246,8486439136440018600103),(250,436939176444021644564850537494545839562766),(252,29233222134314316329596799643072931737703702249482),(256,8523422699330978586766),(261,123314123386405015691821122),(269,626472622208505632654697898199),(270,2170465435547780508135207559380998),(271,123315045737123898500644930),(274,95669055742090),(275,1499200),(279,1585333595798208599),(281,25942769225122153660684405521167855167062856146970),(282,62476231120297846563851675032787419202),(284,500915584819723041118006952914951292125218),(285,2271889873848535090615370587144226),(286,97318457401482),(287,139104596893867),(291,1121528813870252205),(294,8707655931444491026493),(297,11142342363015744405542),(309,960738189015586725194300145681),(318,7121262966551994310710),(321,7600878300365559554063),(326,1080969475564880016),(327,7084382990303170535576),(329,11289920815357093109778),(331,1585388572990251095),(333,8966090515553747280019),(337,837769598330101906),(346,117269494288329120636485649),(348,164715609380834053907656073093647085805590),(351,139102986346675),(352,66497856869826268782346380),(353,133605831139509),(358,1080969473349263407),(367,102266997989527),(388,9150422813660022513722),(390,139104932995265),(394,1121529913448865973),(395,1139536064480452762),(402,1441187618644942865),(403,1116998273120706712),(418,1441220604597854264),(420,1012731670813146649329471389730),(434,9039899997201130422428),(451,1585333595798167632),(453,1117015867454570701),(454,14765211731),(456,963870386016215063),(462,3579082725447916797974),(463,14794739153262386675778),(474,819754099772031030),(475,1121529913046376658),(476,931005871429744064899861381174),(477,12027736546106405347334),(478,34154552733074675485499430),(490,8486470661088258187398),(491,8486479672687237652682),(500,1121528814205984944),(508,124528251687765581851271193),(512,76473745663681218561327273),(514,1040445326866129038),(522,15054083459546891345990),(531,133606300901530),(534,1585329197751664719),(551,9334894772295497367691),(557,76473524289234388137943247),(558,76473745654660274002067614),(559,1026937277300465809),(560,968389930576674995),(567,69823878752885291520704590),(568,1085492868750647441),(569,1585320400987488281),(571,8892357580805170086086),(576,132505043869835),(577,1522279351851835410),(583,3210102802481504575502),(586,66494720499940390758244366),(591,931043344219167655751412285492),(594,16617236399593237087901235419493253126),(603,995394484165582994),(604,96723363809152957745594416),(605,139104530301141),(622,20106601897586841678289148997976522786),(629,123314123386405014953541657),(631,75264192533143952200892568),(633,1026944424662982860),(634,133604220297363),(635,1026940026482163865),(643,1026944424662892697),(651,1117015867454570648),(653,36574175471422335386845231),(664,1585333595798102089),(669,307039356319737415769300418588),(679,9335147007962980720844),(680,1026944424931295389),(682,8412728726288929980573),(684,113808983597127),(687,113804889874447),(691,9335174030106943537182),(696,15906513073),(697,1884387),(698,136355885244595),(699,136355885326525),(711,1042418959786412277015595376678),(726,4169401058206027399182),(727,226503757856816),(728,13282160193960348811304),(729,13282196222757367775272),(740,1117024664621465800),(741,1117024664621465768),(742,1135039612819472587),(743,76171477306276165937881288),(744,1117024664621220008),(745,9187564043225576104141),(749,8265136759850902552728),(753,911200040095977512602188775471),(755,1950157048700657686),(758,1121528812594897041),(760,131957301805228),(761,15906611389),(764,1072128616654577519648196214806),(770,4316799350066922192914),(777,8412710712440176369806),(786,4169432588351825379376),(791,13724936101522781667380),(802,1139543211641249949),(803,1135043461982617780),(820,138553901662310),(822,7748470262960195641433),(824,8117513250619136376978),(840,14351864145614343323654),(841,1035945575932190859),(842,14499438098204019736582),(843,1734183115005848895502),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,3449143),(850,34156139337725794375401519),(851,3514655),(852,3547439),(853,170978420686904),(854,9150449853946866901047),(855,1026919683100868776),(857,3481873),(859,3547409),(860,3449113),(861,3514649),(862,3547417),(864,3416349),(865,3383583),(870,3547423),(871,14499591230488700059682),(873,14794739135668052885538),(874,14499591248083033849922),(875,1801508028320399418),(876,4612122915974116999197),(877,1085492868750647503),(880,3350823),(881,11031603344631304355874),(884,3481903),(886,113643491678320666228826199),(887,3186995),(890,307044495029234019142147137554),(891,3187015),(892,2892087),(893,16624574905800796888285198),(896,3547447),(897,3350841),(899,2515266397298923014271456770277404),(900,711649014735487006),(906,4169432579004432842800),(907,1040449725516685447),(908,5132053810958133362695615984181295),(909,3285347),(910,3318087),(911,14942313105852063088706),(912,9664159760),(913,15052993570294320398402),(916,1080944184179867760),(920,279805884750227058823260405774),(922,2951834876848101343246),(923,3514703),(926,3187027),(928,767590530032437710360200798258),(929,3383639),(930,3449175),(932,3514711),(934,1040449725516931207),(935,1116972981198831736),(939,3023201),(940,31435871780660690543067206),(942,4464634531228745654297),(943,9335169526511208628397),(945,3383655),(946,9335079434175682699411),(947,3481959),(955,1040455772629557383),(956,2398324455051618361358),(958,1044962122311327951),(959,1139544311153000629),(960,1099011914909311159),(965,1035945575999725773),(968,1819518576525467666),(969,133605428011155),(971,1441187618846343197),(972,4169450593402942357552),(973,1441218405574451217),(974,626472622171585122908642083016),(975,9335147001364232749195),(976,1040445877024571527),(978,8154411193433217228822),(980,4169432588351825109009),(986,66498557940656316256346134),(997,684627416971264024),(998,72846340947973834312122568),(1012,1117015867252736089),(1015,1044962121035997319),(1022,8486340030308973068315),(1030,1139543211977146575),(1036,34155733486838172346433558),(1046,9150634522432981614804),(1047,936862535436583047),(1049,819735405792378934),(1051,837749804301860922),(1053,864771402066083904),(1055,9335174016365330169934),(1056,19647221500737045271928846),(1057,963869287847886934),(1059,1008886590141939808),(1060,1139544310817661106),(1061,133605831188693),(1063,2398346971950243594254),(1065,133605831123122),(1067,2914918868503522131982),(1071,1135006073687965820),(1073,1094493471136932041),(1074,116009685147786),(1076,7890565457472276409610088747319311),(1077,2914878330060702867487),(1078,972895730905047175),(1079,76171514199763214113824972),(1080,12214837302),(1082,4612122915974116933661),(1083,1116992773347090489),(1084,2515308503280075497716417898545186),(1091,279807093454510086037289779217),(1104,9150593984536695742522),(1107,9335061411529963667552),(1111,1103515514134028467),(1135,4169319980767008645151),(1138,9150512907648506642489),(1146,65289410679054060817121415),(1148,18777373921610477701906416211834716191),(1151,2398324453952106733582),(1152,4464404830053416173606),(1163,7453178213453494149142),(1167,1080962878159519856),(1176,1012731670813146649329471381538),(1187,1288061931101593614),(1189,133605160050886),(1190,39881383564149585715570954143646531598),(1191,711652309847171095),(1192,12322934001327489499206),(1193,125359158403281),(1194,113813011112078),(1196,11437274089914821189654),(1198,9150621011627119288416),(1199,3088695),(1200,9150666047626010296409),(1201,3547457),(1202,1139544861445783740),(1203,2398328957551734112270),(1204,3449209),(1205,36573843430029008950460454),(1206,36574286196931570010882095),(1207,66497856896847317931753626),(1208,1292599621294161976),(1209,3579082729848245289008),(1210,3383599),(1211,8412683685340961161351),(1212,207272773689432),(1213,4464634536726706651192),(1215,11437274089914821238809),(1216,34155733486838173420216342),(1217,1950120765420929071),(1218,74962256293719262832951494),(1219,118211594469399),(1220,157786428866640),(1221,36574175471422335722389542),(1223,9298194954326089850951),(1224,4464634531777360625712),(1225,3579064711049407315990),(1226,133605428486346),(1227,972895730972352647),(1228,1026940026280878283),(1229,8412692695292820635790),(1230,2398328957002448101393),(1231,11142297321521979711530),(1232,1441214007528063023),(1233,6493907013966452818001),(1234,8855301932278463569979),(1235,103370832354878964826816527),(1236,1585329197751664657),(1237,8412670174545569169553),(1239,12987435671676928139352),(1240,1094477525801844870),(1241,11437526296992653131814),(1243,72846267160992591470190726),(1244,1771099123350428139534),(1245,2250768515211653799950),(1246,1288059732078305294),(1247,837771247731761298),(1248,995401079087431744),(1250,1771099121151404851214),(1252,1139547611231568050),(1253,2398346971950243561486),(1254,76473745663681218024767700),(1255,8523368657784717525126),(1256,6241738779),(1257,3514721),(1258,34155733486838174628380719),(1259,176478126571600),(1261,3481935),(1262,255041945181199821217651351566),(1264,86322065752122),(1265,138548264124550),(1266,1026944424931369167),(1267,1040449725382910154),(1268,1139536065151606984),(1269,139102114128026),(1270,1139536612692541596),(1271,1026944424327389391),(1272,7453178213453426532374),(1273,3383607),(1274,36574286156372784414244886),(1275,4464634531777360658488),(1276,238048629981232),(1277,11843201539279130247199),(1278,2398324453952576544793),(1279,2810167),(1280,23878351220449002249248790),(1281,16980418780),(1282,2810143),(1283,1292581477405999126),(1284,1135039612819472588),(1285,2547999),(1286,1585335794821431325),(1287,1292563332980850710),(1288,26599578080273431238426646),(1289,1950085030084919310),(1290,2810191),(1291,1085492869354692784),(1292,139103523545288),(1293,9150593984536427307062),(1295,9150593972441799458873),(1296,14315123807345938333762),(1297,16980418748),(1298,1139547611231617208),(1299,16309330098),(1300,139102315061402),(1301,1445699466153213966),(1302,108203325431494843432378406),(1303,1139547611231699122),(1304,2398346971951317434382),(1305,3383631),(1306,4169401058206027431950),(1307,9298280537558256320614),(1308,1139547611231748312),(1309,2914918868504595914774),(1310,3247018808625449869326),(1311,1139543210634641553),(1312,102266796220470),(1313,139104530219221),(1315,120960373612683),(1316,102264380407942),(1317,1134992875118403645),(1318,2398328957551734079502),(1319,1080959577744744497),(1321,1040449725315375251),(1322,132505111175335),(1323,747788326878469900157426458666),(1325,132505715417264),(1326,3481969),(1327,76473561092630749182853276),(1328,1035929631336022183),(1332,113812742193233),(1333,138554371571884),(1334,175934544551992),(1335,1085492869623087313),(1336,2028404384168011861222355525255174),(1337,6862832853051513225232),(1339,1116998267818156087),(1340,2398346971951317467150),(1341,936862532081139847),(1342,4464580488031405129753),(1343,1116976274834137143),(1344,4464548965583463874585),(1345,120960373448863),(1347,13872496542762075086873),(1348,108202661326189092844003375),(1349,11843354666614263267366),(1350,111611974221965),(1351,11806461178466844139537),(1353,11807055738833969094712),(1354,710653753731745931708299280432),(1355,7084261359569871495198),(1356,1139536064144818376),(1358,34154552728568326877552662),(1359,2398346976349900914710),(1360,76473745663674071266033817),(1362,4464634540575601393744),(1363,139104060407989),(1365,1085481323139809415),(1366,139102986403949),(1367,1085497268072218825),(1368,8892375604000980631728),(1369,282280555201983913344918634514),(1370,1693488158186602552),(1371,1085491220020134095),(1373,297137347494716231541116469282),(1374,12618117929806504124441),(1375,1116998270905163831),(1376,9298239982621621100591),(1377,972895730905194646),(1378,1013428127551529110),(1379,133605092835482),(1380,3449191),(1381,1040449725315760270),(1382,1026944424931434711),(1383,118211594215559),(1384,8412710711340798935190),(1385,1085495067505270953),(1386,14094540954),(1387,74962293209726508034818248),(1388,1139536064614637756),(1389,968389382498336903),(1391,1121521666642092236),(1392,616567590700032046229385224337),(1393,125359426871496),(1394,13872496542762007986201),(1395,13577312604387119996945),(1396,1085491219147604166),(1397,1441214007528095791),(1398,136905573728361),(1399,851282596369686674),(1400,133605160050838),(1401,1012721393541574235948121825294),(1402,133605831123098),(1403,1585320401323089945),(1404,139104597319868),(1406,136905573990569),(1407,118211594494102),(1408,2398328961401300058134),(1409,6715263390866586460175),(1410,6715398548333900587023),(1411,9187573055923462873261),(1412,3247018815222519644182),(1413,12322933991431280402446),(1414,6973675491067398676618),(1416,297137347494756763937762803746),(1417,127007620407462),(1418,120960373604556),(1419,2066283061724846407694),(1420,123615100291544634567647238),(1421,75264524642103368145567896),(1423,1121528813870252208),(1424,3579064714901121007638),(1425,3579064714900986707990),(1426,132505110650929),(1427,12618009843414642122777),(1428,9298244508218461757648),(1429,3579064710499651502097),(1430,1288061931101593622),(1431,1040449725517127830),(1432,62871780463815627778539664),(1433,114363102093451),(1434,1121523315305160857),(1435,1589814654229102662),(1436,113813212414094),(1438,3209985700644520189978),(1439,2066283061724846440470),(1440,3247018815222519611406),(1441,3247018808625449877526),(1442,3247018808627060531226),(1443,1085494518957400233),(1444,122408351372412926619615298),(1445,6715326495144419672203),(1447,193528878342232),(1449,1288077325875011598),(1450,1139544862318362829),(1451,26296534923594534450774047),(1452,118761685926023),(1453,114363102478471),(1454,1441220608355999797),(1455,1085491219147604103),(1456,9335174022960654942376),(1457,8486475169637500305608),(1458,1585329197751697487),(1459,194065882890254),(1461,5050921702712394336472547949453512),(1462,1121520017039089872),(1463,15906521293),(1464,16913121358),(1466,1288077325875011610),(1467,130307229155533),(1468,2515308503280075497729613917339700),(1469,13208413754460270772294),(1470,114363102224523),(1471,9335174030110903435433),(1472,8560329705974532849870),(1473,5030644245775963120674594247737542),(1474,1121530463808970968),(1476,117269494144196338226946082),(1477,1139547611231781084),(1478,9335174031210750705864),(1480,614085967264501865862003089479),(1481,9298276039463033012434),(1482,122105197422654854925770786),(1483,7711175920355039723542),(1484,12618036865563303231567),(1485,3579082725451138416654),(1486,3579082724901046706193),(1487,594266230811594686652995780634),(1488,115462278439051),(1489,1026942225639629000),(1490,193528878342224),(1491,139102986313901),(1492,3579060207452397232153),(1493,11437373169657520209951),(1494,1013409982253023262),(1495,4464580488581832212536),(1496,9335151509363786260680),(1497,1040450275608510671),(1498,1121528814205984976),(1499,95669055742095),(1500,72846488431799447537066040),(1501,1288072926217846801),(1503,564568667998292496122727596176),(1504,133605831155925),(1505,240186967199489090452912824335),(1506,1139531665762771132),(1507,1139540462862344379),(1508,12618563786719705128982),(1509,5132046386646391757549858316468368),(1511,120960373383315),(1512,1121529912979284173),(1513,3247018815222519644185),(1514,932356186829086859),(1515,9187573055923462873301),(1516,238056951521336),(1517,76473745663681218024734920),(1519,139102516641946),(1520,1139544860908806301),(1521,100953275899579284265820174),(1522,12618009843415447429145),(1523,1026935627563204762),(1525,1121521666105204940),(1526,4464503924087350042638),(1527,86749762600709384699387960),(1528,124528694463666546408955960),(1529,103674724075314193145274424),(1530,5131994359914743288121347778273306),(1534,113813011087375),(1535,1139544860908757149),(1536,936862535235526815),(1537,76473745663681218561597640),(1538,596749967542677167959963811865),(1540,1139544862251253964),(1541,76473745650163272316977352),(1542,10552528517534444871711),(1543,14765604891),(1544,14764564507),(1545,7637771781922016583734),(1546,1013423176392753176),(1548,1121521666105114777),(1549,118211594018951),(1550,1139544311555858642),(1551,1445717609303179343),(1552,73450582312183234219262006),(1553,1121529913046163637),(1554,827042477460455760500823244872),(1555,931039717331005828323848421448),(1556,1139543210836074669),(1557,9335137998564367138989),(1560,10552528449914211328031),(1561,132506990485680),(1564,1085495067505336465),(1565,1139544311555875029),(1566,1044962120432017577),(1567,1139544311555612853),(1568,7261830577983853547571568783458310),(1569,1135039612752437449),(1570,103375628089503363965288518),(1571,3579082729848245289016),(1572,8892371093253520957623),(1573,14352192925980401221638),(1575,12323415917823766683662),(1576,1441220608087564344),(1577,127008761258150),(1578,1139540462862295195),(1579,76473081513324626279194778),(1581,238054401105946),(1582,139103322177744),(1583,72846193360509895997751472),(1585,29319845722916825340444701),(1586,1085481872358776937),(1587,9335115471767922434203),(1588,1121523865061171353),(1589,1085497266461343889),(1590,990905181410640010),(1594,968388282986668167),(1595,1139536064144801946),(1596,1531950),(1598,1085481323207401670),(1600,1085494517749383337),(1601,120960708993171),(1602,133605830877331),(1603,139104597278893),(1604,1288059732078313497),(1605,9335174031210213744855),(1607,75264524628593670587252920),(1609,571996609764109550677863374870),(1610,1121529911972421813),(1612,846849518089030855946956030024),(1613,123616834470152191827386402),(1614,1012731670370424791560442249250),(1615,819750800968704143),(1616,134156727894231),(1617,9335169526511208620205),(1618,8265082710607321956496),(1619,98416425255046),(1620,1026934528051200142),(1621,8966135548799832473746),(1622,133605831139506),(1624,8966135551548611543186),(1625,8523413684433464967302),(1626,67707557569739948162424879),(1627,1040450824424702118),(1628,1040455773166624934),(1629,8523422700980582056135),(1630,69823804979453883109982342),(1632,15369437304),(1633,16913268832),(1634,1044962121573064870),(1637,76473745663669672883962008),(1638,127008760782983),(1639,139101778206877),(1640,5132014196880455362742932077797390),(1641,13873054991866326212696),(1642,8486511180284925698087),(1643,9335147001364501561498),(1644,1135039611141693582),(1645,1121528813870399654),(1646,1040445877024710791),(1647,1040450824827379878),(1649,1121514518809747640),(1650,138554572750960),(1651,138552291049550),(1652,927828394320977935),(1653,12322888959833724805134),(1654,13577312602188029632529),(1655,31133086873890275574669337),(1656,12617969311018801094687),(1657,7600896314770914394139),(1658,8855274911783164182555),(1659,3209985700644520189966),(1662,7600923336362504347663),(1664,837768498281513018),(1665,810742502202261534),(1667,864790096045736000),(1668,138554371612844),(1669,1135039612819210412),(1670,4464634536726975152184),(1671,8523328107792261324935),(1672,8486466149785069477952),(1674,115462546604170),(1675,7896044219949998620695),(1676,8744783635362990448843),(1677,1139547611231781052),(1678,7600878270131204579382),(1679,1139544862250991788),(1680,65289927304997658451706002),(1681,1026944424327389329),(1683,76171514199764864320585902),(1685,12483543070),(1689,75264635322574957832405161),(1690,139104060121269),(1691,1121528812326559913),(1693,120960373448861),(1694,8892357587952868196564),(1696,1117024664621359272),(1697,86744597003439445391958033),(1698,9150422813659485626426),(1699,9150404799260976144438),(1700,1117024664621293736),(1701,7896134288640320413774),(1702,75264635367604908268863694),(1704,1134993427491946520),(1706,837768496536436870),(1707,9298276039463032750258),(1708,238046347968526),(1709,1121522216330772632),(1710,10335526995),(1711,111230510447942460804562992),(1713,8855364996965891448886),(1715,1008925627905581208),(1716,837756402579759239),(1718,963149692244623915106269544454),(1719,16175112368),(1720,9298194954321929101383),(1721,8486466158037782855851),(1722,74962256293718157952106630),(1723,1085481323139948679),(1724,1117019159009247337),(1725,124808127209626),(1726,124806650757288),(1727,1026919682631073959),(1728,9150548930945954291766),(1729,931005871798895159290219675704),(1730,133605160050823),(1731,123615100178952994481725446),(1732,120959836577949),(1733,1044959922549473415),(1734,31131869213123432016953358),(1735,12618036865013211848726),(1736,16912728094),(1737,1504317179809021966),(1738,8486430102296889712670),(1741,8486430115490425069607),(1742,13825949774),(1743,837768498281513075),(1745,7416487435122425118868),(1746,102266662387880),(1749,75264524642109965081100456),(1750,9150620988537844391975),(1751,1139547611231748280),(1753,1094500068206264470),(1754,133606300901577),(1755,133605092892873),(1757,12322780866295170981919),(1758,100949106358957323512569887),(1759,11437373169657520111647),(1760,3367548648892260790728930442054176270729756678),(1761,1441187618913443865),(1762,2914801762269296582678),(1763,1288072927291629590),(1764,2398328957001978265617),(1765,16711983320),(1766,65289927304997659861041304),(1767,9150688561780017922200),(1772,114363102445583),(1773,133605428256915),(1774,1040445877024596103),(1775,8892357580805170086023),(1776,130306893521050),(1778,1121530463808970936),(1779,1121530462734844057),(1780,72846304049984285953097870),(1785,14362820694),(1786,9335137994166387581104),(1787,2398346975798534291481),(1788,136904835883177),(1789,68916594069878398591811719),(1790,8412728728488490205391),(1792,1396207697464320050),(1793,1139547611231649980),(1794,86446092128651537480409114),(1799,1085497268072161446),(1800,14757953769650516557876),(1801,122406174417886809864421391),(1802,950361788171845811),(1803,963870386419859479),(1804,123709823778905),(1805,73753441132027985081565363),(1806,1771099123350428106766),(1807,8486466157489234174016),(1808,1085497268072161425),(1809,1085494517279621265),(1813,16913465464),(1814,1441218405574606903),(1815,9150404801458388541468),(1816,16912924726),(1817,4612231005115496538168),(1818,12885925952),(1819,10588822942266880737311),(1820,1085494517682217105),(1821,76473745663674071198998696),(1822,120960373604491),(1823,1771099121151404851217),(1824,188030850195478),(1825,1441187618577784849),(1826,2398346971400487747601),(1827,76473745663674070125183129),(1828,62871559003796005113151628),(1830,15237406969485557424159),(1832,1121528813870096557),(1833,9187527987483609186358),(1834,1292599620019126359),(1835,3210026235790281293849),(1836,75264635291046463315312792),(1838,1121528812259319953),(1839,10201571352),(1840,16912678936),(1841,26297051414413649717354527),(1843,138554706690072),(1845,4868209151533800008629313022902289),(1846,1139547609419391129),(1849,1139543210835968173),(1850,70126220951324129169359015),(1851,8194885798074592952549515871928349),(1852,8892357563211104788625),(1853,289712426013869455805281026054),(1854,15369650290),(1857,2914878330610391531537),(1858,9150404794861318774800),(1859,96723215973965195295293487),(1865,34156139337732942140547119),(1866,123314123386407213708361757),(1867,1441187618644992029),(1870,36573585126071831024336951),(1871,4316911943906366947368),(1872,206716307021912),(1873,1121528813870317752),(1874,960671696029296936800586317853),(1878,1085481323140030609),(1879,282270278483854357868694290438),(1880,12322906970383876186126),(1882,16913399920),(1883,113643491624268673533354039),(1884,9150512902143969075257),(1885,1121530463137374361),(1886,12483493912),(1887,1396214294466838550),(1889,1026919682966642856),(1892,106113140604956),(1893,16644522104),(1894,106691651544554202632413198),(1896,1523837),(1897,2064570),(1898,12483739702),(1899,1080966172666880043),(1900,15033909344),(1901,7600896314764337471503),(1903,8855473044873370263623),(1905,708157923351705319768559403055),(1906,10551929455767118389273),(1907,1288055334031769617),(1908,102264246083600),(1909,1522279351851835399),(1910,9298122867041077305433),(1911,106394622792125097779667036),(1913,76473745663674068514472104),(1914,5132066197314019215469570044534936),(1915,16107651184),(1916,15436562534),(1918,9298276039463033053394),(1920,34155733468823774910734358),(1921,614091710584567810178229362838),(1922,9150593986187239162008),(1924,34155733468823776722804767),(1925,1040450275608486038),(1927,74961665925842512922214550),(1928,69823878775441777262977166),(1929,9298023790046486437952),(1930,106113140604944),(1932,10469466140),(1933,163425616196627736531044589574),(1935,1094492917622554763),(1936,8560262142083443261511),(1938,623996742093014356311664099535),(1939,1139543209493766261),(1940,106115355631712),(1941,15680196381248863199246),(1942,1117010367815549017),(1943,963853891262038105),(1944,16980418785),(1945,8486466127797655748697),(1946,1499182),(1947,9298167937122211668057),(1948,1080966725309087856),(1949,9150666047630171045977),(1950,16175112400),(1951,9298244502169805258924),(1952,120960037904523),(1953,11806479219254303776797),(1954,1139544860908814445),(1955,12886425664),(1956,120960239394955),(1958,13577312604388730609711),(1959,8412728726839155613899),(1961,4169432579004432842769),(1962,9335147001365910921423),(1963,72846304000435343800713398),(1964,133605428469966),(1965,8375758671996754477194),(1966,73450766964290252902662348),(1967,1121522214183026840),(1969,1116998272919207993),(1970,9297807599670978142223),(1971,968372336846889098),(1972,9187573055923462799541),(1973,75264635376620353927921863),(1974,8412683683695116361863),(1976,2066283055127776673814),(1978,58337386122903750878314630),(1980,11807033199947460124720),(1982,8892168412026620747834),(1983,842270997188419627),(1984,1044962120432033961),(1985,10551893424772149927961),(1987,8855473083357954695207),(1988,34155069282441684479819793),(1994,9187564042676491460815),(1996,569517102317950776764696772622),(1997,4178567610929197779327296697917471),(1998,1026944424595816648),(2000,1288072926217814033),(2001,1040449725382910157),(2002,6161428719241707831310),(2003,1508749307958968337),(2004,34155069282443883503075345),(2006,1067478470241116360),(2007,12322785372643577421855),(2009,10588940058398791647246),(2011,1771099123350428106769),(2013,29319698112935438443733009),(2014,8782530966338704686193726175043598),(2015,86749762600709384632279065),(2016,139098758266963),(2019,1860035030454779926),(2020,927844337710162058),(2021,1860035030454681622),(2024,9335137963375833579550),(2025,1135030811424161808),(2026,1135030809477185552),(2029,71636972302845518765350934),(2030,9335137999114122969294),(2032,5132014196880455362743482437591054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96412b82671dad 0x302430b85288107 0x5b409185610a5e 0x20c37586a713a6) (w 0x1eb2078ced3001a 0x367410081158e42 0x15fc0398077010a 0x388c3dd41b98ae6)) (q (w 0x26ec518825f04ca 0x2cc46ce41bd8cde 0x1d6c2b284430896 0x34ac3d682651f7a) (w 0x229444e8835016a 0x1d6c5a7868a8383 0x28c47de86390682 0x704711825f1efa))) (q (q (w 0x6f441a889d114a 0x12c2cc804901e2 0x3d1c76581cd05ce 0x23c1b4800f0742) (w 0xdd405a81b91db2 0x3476980c10ae6 0x3c61b783771a56 0x5bc6f98049140d)) (q (w 0x168406c80fd075a 0x34ac0dc80f105d2 0x3b4c0608ecb06ee 0x23c1b780570216) (w 0x342b98375016a 0x302430b8b1481e3 0x14342b68d3d13de 0x3c1d080f10a82)))) (q (q (q (w 0xdbc76980c100ae 0x2c52007c57f001a 0x15b430b80f193de 0x341d0850d1812) (w 0x386207ec5410afe 0x185c54c89f7082e 0x1a345d883410c52 0x15042bf83ab0bde)) (q (w 0x143469e80fc8217 0x15fc00685410216 0x185c20b8a9881fb 0xeac5d386870c16) (w 0x17ac1708e0f1432 0x30c336410b8afe 0xd8463b867113ee 0x1a3431486170682))) (q (q (w 0x28641d585ef0d0e 0x26c02441bd8afe 0xc1c6d280fd09b2 0xbac1858f47061e) (w 0x3b2c00680c1001e 0xdbc7698057011e 0xadc428823a8137 0xe141c086531342)) (q (w 0xdd44b18969016a 0x14bc2b0875b0ea6 0x161c2be86291812 0x15cc085809b0452) (w 0x3b640de83d90742 0xc3c1838da501fa 0xbac02b830b1e8e 0x23c76580c1001e))))) (q (q (q (q (w 0x341b78ed306ee 0xf040c4843e8383 0x185c2948b150246 0x14bc2218c0917de) (w 0xe840e08d0d12f6 0x3d1c07e8ed9037a 0x23c76582eb0616 0x42c04d83771a56)) (q (w 0x15c18783071b4a 0x3b4c0608573001e 0x360a007c00d06de 0x1c3c4b48ba70ebe) (w 0xbac1878da5064a 0x18a47698c3f00ae 0x3d1c006800f0c42 0x2d41b7808f06d2))) (q (q (w 0x28b4260409b86ea 0x7343a5876b133a 0x26c41a82e900fe 0x994435889d114a) (w 0x3b4c2a08199022a 0x3b2c02b83771a56 0xda47a3862708fa 0xecc1ba80b5011e)) (q (w 0x3c6568df31df2 0x158204dc36f001a 0x1d440b6843313a2 0x1d1c3a186cd13b6) (w 0x3b6402484c10e96 0x3b2c77c83b30136 0x32b46f9862708fa 0x214047800d001e)))) (q (q (q (w 0x2d41b783771a56 0x3044219409b86ea 0x1d1c36689db02da 0x166a085c4c10e96) (w 0x1e3432681bd8b4a 0x36942f58c2a8383 0x10bc77b8443168e 0x48c29583ff1e12)) (q (w 0x7043618a3302da 0x3461f810b075a 0x20a0e5c0851da6 0x1aa40e681a31c42) (w 0x1584175875b05d2 0x28642a6867f1a1a 0x3b6402481cb0a5e 0x16143148ed31d96))) (q (q (w 0x37cc313847d0c42 0x3d1c006800f195a 0x34ac042808f06d2 0xdd405a836f06ee) (w 0xeb40de40838136 0x15b20dec10b0c9a 0x6f426c84bf1b26 0x229403f87390f2a)) (q (w 0x9944358835113a 0x20c2a08199022a 0x34ac76980850136 0x18a4765805706ee) (w 0x37cc313847d0c42 0x3d1c006800f195a 0x2d41b7808f06d2 0x51a0e5c0d906ea)))))) (q (q (q (q (q (w 0x15b428389eb1666 0x51e2a089ef031e 0x26840efc5eb1ded 0x1e541a089630d1a) (w 0xc3c32889f71b4a 0x7b20feced305d6 0x3d240d681e703ba 0x1d6c03b8a1283cf)) (q (w 0x1b6c2b28115149e 0x7340f3844308be 0x2d47a38d2b05d2 0x51c0248ed906ea) (w 0x161406c81cb1b3a 0x15c0608c850c42 0x32b47658ed306ee 0x23c1b4800d001e))) (q (q (w 0x18a461f81fd06de 0x1241ba80b51e8e 0x16140e58d9d028e 0x15c0608c850c42) (w 0x32b47658ed306ee 0x23c1b4800d001e 0x26ac0d141e786de 0x12dc68682eb1b46)) (q (w 0x14bc50c854d0a3e 0x51c76c804903ce 0xddc06c81cb1b3a 0x32140608ecb00ae) (w 0xdbc6568ed3187e 0x189c31085850c52 0x23c1b4800d001e 0x1b6c73581148397)))) (q (q (q (w 0x293a0f3c0b508be 0x20c6e2819914de 0xba40e681e71b3a 0x30402b83771a56) (w 0x3c31085851da6 0xdbc1b48f47001a 0x79e1ba80b50396 0x348c22f80831b39)) (q (w 0x79c1758dc9022a 0x3b4c06083771a56 0x3400786210b0a 0x72c1b783691e8e) (w 0x6f20f3c375016a 0x15042b6896909b2 0x371c04d80830d8e 0xddc6958ed3010a))) (q (q (w 0x1884314808f1d96 0x32b46f9862708fa 0x72c1b7800d001e 0x20e0f38375016a) (w 0xbac174882f0359 0x19441d5840b00e6 0x1e344f5891702de 0x1d2c3a181230d9a)) (q (w 0x3b6402484c31612 0x79c0418d9d028e 0x3b2c02b83771a56 0x18a46428ed30182) (w 0x189c23e86210b0a 0x340078cad1be6 0x20e0e5808f06de 0x1b3462b8dd902dd))))) (q (q (q (q (w 0x130c584874b0246 0x3b4c76c8049020a 0x15b204dcdf31d96 0x26c08ec541023a) (w 0x78a04dc0f91da6 0x7046e383d307e2 0x130c3a587430d9a 0x47476c8049020a)) (q (w 0x3b2c769809b1b3a 0x2c8204dc0f91be6 0x4766f98ed90092 0x1b241a08a5d1abd) (w 0x3bdc1398fa11f52 0x348c5378d9d022a 0x110c08e854113de 0x3d1c0e580830136))) (q (q (w 0x15c1bb8d2b06d2 0x3b4c060808f1d96 0x1614314836f195a 0x3c313847d0c42) (w 0x296c4e6400f801a 0x10842b885f10756 0x2e2c0608a03190e 0x15e769800d0c62)) (q (w 0x3b4c041c0c10019 0x26e23e8e4c811f 0x14aa0a3cf190fe5 0x4dc2a6868d0086) (w 0x18c430f41bd86b2 0x72e1d3854e8383 0x38f20f1c00707a9 0x291c58a41e7948e)))) (q (q (q (w 0x7f61d08f6c83db 0x3f22111c463004d 0x35bc50b422d8016 0x9061d48316846f) (w 0x2b5a125cf3d1651 0xe8c5b542a59e7a 0x8ee2bc823a8567 0x24c20a5c0050295)) (q (w 0x9a444342bb834a 0xb1e2118fda857b 0xae20fac07b03e9 0x28647f042b989e2) (w 0x41632481048593 0xaca0fec3a503f9 0x70c20042b38752 0xb4e27e8d848597))) (q (q (w 0x1eec72280ed002e 0x22446fb87e30332 0x99442742e18246 0x2dd400b42e780ee) (w 0x1c2c26c86c31b0a 0x268a183c38312e6 0x55c2b1807300d2 0x1b0c36089d302da)) (q (w 0x1a6385870d0e26 0x1c7a185c86902d9 0x158c25083e10826 0x1d440aa81570ac2) (w 0xc2c36286c30d82 0xe0417681b71712 0x97c130826300d2 0xb9c3dd8041060e))))))) (q (q (q (q (q (q (w 0x2d4170890b0a72 0x235448c884d06e2 0x1ffc1a78df70fc6 0x1a60918891026e) (w 0x135c0abc3d10ae5 0x3642468cad05c3 0x345ba816b002e 0x140c6c24307801e)) (q (w 0xc5e04c87b48617 0x3446180691279 0x5140a189e3001e 0xc5c43e40699da6) (w 0xeb46b884771582 0x11f42928521098e 0x342b9862710a6 0xc1c36387451256))) (q (q (w 0x3b4c0a2814313c6 0x199c44c80ed0246 0x342a191c00f00d2 0x2b0451b87c315c2) (w 0xdc405a826704ca 0x3c12f83230b0e 0x1a433388cb1da6 0x1e844784323801a)) (q (w 0x175c4dc8073010a 0x199c2ff8a950886 0x311219cc6c914ba 0x16cc1cd83dd07ce) (w 0xce41b8887c86a3 0x161c7518eb506a2 0x278c091800d0c22 0x1b1c3a281450286)))) (q (q (q (w 0x1b4c39f82eb0c92 0xd2c1a386cf0eda 0x3b4c09b88070706 0xe14178885d1252) (w 0x199c46586c30e16 0x74c5fe89c48673 0xeb46b88317016a 0x11f42928521098e)) (q (w 0x342b989350c4e 0x278c18386c70e8a 0x48c76981450286 0xc5e007889901da) (w 0x15844c983db1d29 0x13642878b431226 0xbc435083170672 0xe0c1c2834b068e))) (q (q (w 0xc2c00b80ed0646 0x4dc40388dd1196 0x1d44385892910ba 0x199c44c83070d86) (w 0x50c4f1800f00d2 0x340918ed3028a 0x13640578116862f 0x5c3788d850526)) (q (w 0xd1c0f883230da6 0x37416b83850462 0x1fac1798dc312fe 0xca40068611062e) (w 0x217409b88071196 0x1b1c35186b91252 0x226418386c30e16 0x278c00780690cce))))) (q (q (q (q (w 0x48c76981450286 0x188c26c8ab4862f 0x762191c48d1b0a 0x13942c5823b04ce) (w 0x127c05d8cf1098e 0x1bc43c286dd0526 0x2cf40f886d30d9e 0xc8c00b80ed1b7e)) (q (w 0xe141c08231068e 0x1c2c18b894905ea 0x1b0c4b486a30e8a 0x217449483070d8e) (w 0x199c46588071132 0x34308800f00d2 0x4c09b81230652 0x3b4c0a2814313c6))) (q (q (w 0x16c478083ba80d3 0x2ec16d858b03b2 0x1dbc39f86f70906 0x1c7c1cf8a210dc2) (w 0x158429b84991d2a 0xd9c769431787ba 0x194219cc0690647 0x14a21a8c4c31d3e)) (q (w 0x71411243538aee 0x14b425a80670c8e 0xd4c19f83710a52 0xd4e769800d0c46) (w 0xdc405a8dc91fa5 0x3b41d4c8cb05ea 0x2af43f543af8336 0x12f46788f37075e)))) (q (q (q (w 0x1fac0cd83a8875f 0x3b425e8f3709ce 0x194400f8e7a8753 0xf1e0298dbf1756) (w 0xf1c17a83671195 0x1e345ba8b530752 0x1d2c3a186cd0e02 0x25241a9847d075e)) (q (w 0x3b4c194800d0c22 0x23740078e310672 0xc420287c286a7 0x2b042d08fb703d2) (w 0x34541f481bf0782 0x19c0218225047a 0xd9c0768217066e 0x14b47698371016a))) (q (q (w 0xce456a83ab0b76 0x188c319800f1c62 0xd4c31385731256 0x10144784067801a) (w 0x2b044e58073010a 0x17cc72287c31c42 0xeac033833f0682 0x2b5429485730c66)) (q (w 0x3b419c86270c46 0xd4c495800f1c62 0x232c1b880b5001a 0x2c7a033ced306ce) (w 0x35c412f8ac108e2 0x23c4042848f1396 0xcde465892b01da 0x8046ee808713c5)))))) (q (q (q (q (q (w 0xeb426343a988be 0x1cc3a183af887e 0x2b0457589cb0e16 0xea43c5886f1d6a) (w 0x39143e1833708be 0x2d449580ed097a 0x3b4c1b388cb06e2 0x1f0c2038dfa866f)) (q (w 0x1a5c03980771952 0x35cc0e982210376 0x85c1b8892b126a 0x8861328fb68377) (w 0x17b42388f3f12dd 0xf26495825f1582 0x21447883a90375 0x8843e183c91c3a))) (q (q (w 0xcdc1a0833f042e 0x19c23e84930912 0xdc41b380b51196 0x3b4c006892b06a6) (w 0x38c40768339097a 0xf0c1d54067801e 0x2df421f878b13c6 0x214474845f0752)) (q (w 0x246c10b8e1d00e6 0x6ee00684890926 0x23a43a1845f075d 0xe0c03980850e16) (w 0x6ec19f83411396 0x3b4c006847d0912 0x38c40768339097a 0x19c333891b001e)))) (q (q (q (w 0x1cc042846e8377 0x3dfc70e43379236 0xcdc2b943539396 0x188c3138529096a) (w 0x3b41a9800d0376 0x3b4c0078e310672 0x34220ddc0670cce 0xcde1f48b1f15c2)) (q (w 0x1dc432784e50b61 0x2eac15d867706a2 0x24ec17a83811b7e 0xca40068587066e) (w 0x246471880ed1da6 0x25a475a86671186 0x1c2c36387450d46 0x1e2c64742bb8d86))) (q (q (w 0xecc26c893b11d2 0x123c67882eb05ea 0x74c23e84711b7e 0x15cc496862715ea) (w 0x1b1c35187450576 0xce425e800d02de 0x246c0078e3101da 0x3ad4130826304be)) (q (w 0x199c46181bb04ce 0x92453542bb80ce 0x31ac21e84070086 0x1cc04288e908d6) (w 0x97c1338eb50576 0xce476988c30376 0x3b4c1b380670cce 0x3b4c11080288377))))) (q (q (q (q (w 0x19c33381bb0f76 0xa60078e3101da 0xd041b38e451185 0x1eec0148217067e) (w 0x3b419c8ed30376 0x19c333800f1c62 0x242a014ced318f2 0x13cc49d8abf1a1a)) (q (w 0x3d7426c84f717d6 0x2b54294852f096a 0x289c718832300d2 0x188c3148cad0ae6) (w 0x3c0148017091a 0x34344894067801a 0x2fac2798949157e 0x12d47ae84d909ee))) (q (q (w 0x1a456a85290a5e 0x32b42b98a271c62 0x5c24686230c52 0x199c006800f0052) (w 0xa6769836700ce 0x3b4c01483731b21 0x129c05786f48053 0x2a1c08b82d7055a)) (q (w 0x1af427380e105f2 0x1d0c3c6874b0e02 0x2704270891680cf 0x2d3c76c40699192) (w 0x18a40ddcaf90d16 0x5dc1b142bb8ca2 0xaea191c1bf06fa 0x1c3c389896913a6)))) (q (q (q (w 0x4541bc80b5151e 0xc8c0c1817f0092 0x3b5476582f50052 0x26a40ef42bb801e) (w 0x1c4c1c589d300da 0x45406b8a8f0242 0x5fc0bb8ed90092 0x3d400380050306)) (q (w 0x1a1a036c24f1d96 0x3b6431485610a5e 0x274c0c184d90ca2 0x1c3c389812112d2) (w 0xd84124838101ae 0x262c77b41df8682 0x367477c8ca30766 0xec60081cd03ca))) (q (q (w 0x4842898da307ea 0x5dc0c180d70092 0x3d400384bd012a 0x3c9c32840959d96) (w 0x4840bf84d9051a 0x7940bb80d683cb 0x97c1c2870f12d2 0x77c04a80b500da)) (q (w 0xa415d83211b4a 0x3d4003837d097a 0x3b5476582f5011e 0x3bda036c00f06e6) (w 0x2ec45aa8ed91352 0x25a450c86510c52 0x25638989d30e1e 0x2d20efc1830091)))))))) (q (q (q (q (q (q (q (w 0x25454781e586f2 0x36940e383ab0bde 0x11c0208045022a 0x3b5417a808f00da) (w 0xdcc76581df001e 0xe02036c029097a 0x5fc1a08115012a 0x286400686390d1e)) (q (w 0x33746ce40958392 0x79428d87191df2 0x25421081831db2 0x28641d58b551dee) (w 0x7240078ed505ea 0x256014800d0c72 0x8ea0b8c1710a55 0x194c1a588350766))) (q (q (w 0xe041c287970982 0x1d4c4b1874312d2 0x6ec15dc75b0ea2 0x333c0a381710be6) (w 0x17d46bb8d9d081a 0x12f40ef80050be2 0x3431c82a7038a 0x15820b8c3d90742)) (q (w 0x15040a38ed90576 0x1a1c6ce835f0a5e 0xa9c2fa8d770d12 0xa9e1ec800d0c72) (w 0x9cc15dc17f0f59 0x1d6c4b183850f2e 0x10346678147085a 0x26840f243239b3a)))) (q (q (q (w 0xce638f8790866f 0x2cc1c984a30822 0x3a8432885610aca 0x274c4d982d90982) (w 0x1c4c4f9874312d2 0x73419b870b0e1e 0xc8c04b83c30076 0xa9c77b81831db2)) (q (w 0xe841ec804702e2 0x18e4311847d012a 0x23c17a81df00da 0x12f4014800d1d96) (w 0x141b9800f1daa 0x110c7ad406d81ea 0x274c21685651b3a 0x1c00289a10e26))) (q (q (w 0x300c2888b84811f 0x3d6c6ce40958c62 0x391c2a4871900ae 0x1c002808f05d6) (w 0x25477b8379016a 0x18c43118a2f0ae6 0x2560068029144e 0x28e459a80bd1af9)) (q (w 0x3b6404a84d91cda 0x18c451385730306 0xa4006806d145e 0xb14147406d86e6) (w 0x37945c28a5b0376 0x1d0c77b87511806 0xbcc2718be5011e 0x3d7c3188ed51d7a))))) (q (q (q (q (w 0xde405a847d06fa 0x3f1a047c00d0ae6 0xe042b6870b09b2 0x2be42a0834100ae) (w 0x188c23e808f1db2 0xa40068a2f0c62 0x1b475e82f301c2 0x15e00783731daa)) (q (w 0x258c3788e430da5 0xd0c3ca88a50526 0x2b944fb83470696 0x2ec0988629028e) (w 0xb5c2948623034a 0x27cc08a847d05b2 0x2fcc5f881870986 0xa400686110a82))) (q (q (w 0x3b5475e82f301c2 0x15c7968ecb001e 0x23e25e806d06e6 0x14a40508131028d) (w 0x11f429789630d7a 0x2b943ae8d0d0f2a 0xb5a04ac2f301c2 0x258c38083810656)) (q (w 0x11f4261874b00ce 0x3b6404a86290c46 0x15c7658f2d011e 0x1b475e80e105e6) (w 0xa4339800d0c22 0x3c1b98ed5097a 0x6dc44e871e80af 0xaac20884a307c6)))) (q (q (q (w 0x194c0d281f10656 0xb5c2b08ea10ca2 0x1c043a8878d05b2 0x474261874b0e86) (w 0x8c4270855d097a 0x23e625869880db 0x4204ac835106e 0x254337884d011e)) (q (w 0x23e0bf81148023 0x5dc0a3409584de 0x19bc4524097868e 0x1b41c240b39232) (w 0x130c3a589630702 0x2272036c4e105ea 0x3d646a80bd8cde 0xf6c20884a316f1))) (q (q (w 0x130432885610aca 0x1c4c3a1896913a6 0x476270870b0e1e 0xe1411880950021) (w 0x34308811d0702 0x6ca008c0f50166 0x1c8c2cf869f009e 0xf6c2d284111df2)) (q (w 0x15940e6858b075a 0xb5426086530ac2 0x27cc3a1896913a6 0x1c3c389862d055a) (w 0x25c1c089f70e16 0x3bc75e8011036a 0x124c03680e101ce 0x2cc339800d08fa)))))) (q (q (q (q (q (w 0x4627082f501ea 0x4ec0a38343106d 0x14bc0f385290262 0x188c31489f71a1a) (w 0xa400684e10022 0x3b5476582f500ae 0x3552008c00f06e6 0x14a40f386390276)) (q (w 0xa42a0800d0c46 0x2565f984c2809f 0x60c75e8f2d01c2 0x3b642a0804f08fa) (w 0xa476582f50022 0xdcc0078ed5097a 0x29b4701401180ae 0x245c3a5851f12c6))) (q (q (w 0x3b6475e80e117ca 0x13642858c1905d6 0xe842dd8a391b5e 0x124c0d9813f0f3e) (w 0x289c311857308fa 0x15c0088a2f0c62 0x3c76a8029001a 0x321c699401186e6)) (q (w 0x28bc3188e3b0ae6 0x13e0148a03001a 0x128c1f180af0671 0x1d74329811705ae) (w 0x10440278ecb05f2 0x1e342b085650a5e 0x1d0c35e87010ea2 0x3d40598be50e96)))) (q (q (q (w 0x3b5407080111e8e 0x15e271800f06e6 0x2c9c1ef80af1565 0x1d0c08c811705ae) (w 0x1e543c686bd0e02 0x343432884110932 0x188c17c862912f6 0x2cc00686111d96)) (q (w 0x3c76a80e101ea 0x272404bc47d09c6 0xa4006805708fa 0x289c550405786e6) (w 0xa4006831b009e 0x15c0c08ebc81df 0x3ca41b980111e8e 0x461b980111e8e))) (q (q (w 0x15e0e985a714f9 0x19c19887011755 0x25c6788bd30e96 0xa4339800d0c22) (w 0x44695800f1daa 0x1e94345411d8c92 0x1384014800d0c46 0x13c0778e5882e3)) (q (w 0x3be014800d0c62 0x343208ec2f90239 0x18a40b8417789c2 0x34ac0768ecb02ee) (w 0x14bc0078ed50022 0xd9c01485411db2 0x27c20b8c38f05d6 0x188c75e85210a3e))))) (q (q (q (q (w 0x340b886310636 0x3b540088d2b01da 0xa42a08ed9001e 0x1dc0ec417186ce) (w 0xb6c32681150b16 0x2dc31481970dbe 0xbdc3118ebd0d3a 0x11f404b802105de)) (q (w 0x49c09283c7106a 0x2d4c5968cf1098a 0x1c043a1896916ea 0x1d6c3a887530d9a) (w 0x3bc76584e10ac2 0x153476c814702e2 0x34308852f0a82 0x3b407a84bd0052))) (q (q (w 0xd9c76a80111a56 0x3bac18b4097801e 0xad439e865103fe 0x13142b085650a66) (w 0x1d143a8864d19e2 0x1b1c36189690d46 0x63408a8147181a 0x2cc0068611032e)) (q (w 0x3be27080ed01ea 0x1384007811d1da9 0xd9c04b804f1d96 0x14cc34882b4823b) (w 0x2d4c2b0856500ea 0x1d0c41a86cd0ea2 0x4a409381250e96 0x1d60768b090986)))) (q (q (q (w 0x11f4311862901dd 0x63408a814700ea 0x138408e8ebd032e 0x2cc0078ed5001a) (w 0x3b2c0088d2b01ea 0x1d61b38097009e 0x188c60686290099 0xbe40088d2b001a)) (q (w 0x1d476c819b1d7a 0x3b5404b804f1d96 0x19a026c00f06ce 0x11f458484c30252) (w 0x3af47968147009a 0x1d476c819b032a 0x3b404b804f1d96 0x3c1b38ed51a56))) (q (q (w 0xa4339800d0c22 0x222026c011097a 0x3e246ce404f89ce 0x34f42b68ef713de) (w 0x66408a809509b2 0x1504501804f1d7a 0x11f4244806d1db2 0x34ac0768029001a)) (q (w 0x3c76a82f50022 0x3c2036c04d1e8e 0x1504293856d082e 0x18dc2c284d90092) (w 0xa425e806d0c46 0xaac5384075801a 0x2e40298021034a 0x33c4262823103e2))))))) (q (q (q (q (q (q (w 0x2dd45a982d905ae 0x1b343808743070a 0x19443ca878d12c6 0x188c314807513ee) (w 0x2cc00682f500da 0x3b40268f4701ea 0x3c76a80111a56 0x3bdc4f589ae80db)) (q (w 0x379c6f28e471db2 0xe046e182eb1d7a 0x258c3a881bb0682 0x130c091874b0e86) (w 0x3431880ed1612 0xb141248da480eb 0x2bf42dd8965171a 0x1d426c8a251472))) (q (q (w 0x289c311857308fa 0x1b47658a2f0c62 0x3476a8d2b1e8e 0x1340088029001e) (w 0xd5c1aa8d7c80db 0x108c087833e80eb 0x1d43458d1b0a42 0x28e457e85730b6a)) (q (w 0xa40068a2f0c62 0x97c1a9408980da 0x1f044778e23010a 0x2d45db822112aa) (w 0xdc410b823f021e 0x148428f8a19067e 0xa434586890a92 0xa1c7114097924e)))) (q (q (q (w 0xdc405a8e450f82 0x122449383ab1812 0x3be03a83410ae6 0x48c21589eb11dd) (w 0x29745ba84c70bfa 0x1c2c38886c30e86 0x3c607683831396 0x2504078826718f1)) (q (w 0x17842f980ef16aa 0xd0444b80ed08fa 0x23bc0398ca881df 0x249c4c0826706a6) (w 0x3c47108f3a81e3 0xdc405a8e450f82 0x148428f8a191222 0x3bc343852f0a82))) (q (q (w 0x18842b980970682 0x1b425e8029001a 0x3b402688c9124e 0x22444b80111052) (w 0xcfa04bc00f09b2 0x14ac654836500c2 0x1860a2844f0816 0x25043e08d431dcd)) (q (w 0x249c22186db08be 0xeac019882e81df 0x2d6c28f84070ada 0x6f4030874f01de) (w 0x124c076893b124e 0x25c1b880b50912 0x20a40078897009a 0x1b426c80890022))))) (q (q (q (q (w 0x35a019c00d0052 0xd5c090833f02b2 0x35fc1908a7f042e 0x21940158a010d2e) (w 0x1404281cd03c2 0xecc49985a31966 0x11f4042848f075a 0x225c07688c9124e)) (q (w 0xcc477402b816a 0x18e430b83710056 0x20a42498489012e 0x3c00684d90112) (w 0x1b402680110052 0x102c1e1874e8057 0x27ac654843f0756 0x249c6e388ef01de))) (q (q (w 0x1b345a9807318f2 0x1224584874b0246 0x24ec0768cf10926 0x3c0068829112e) (w 0x11f403680110052 0x1d44b240338056 0x25e288831d00c3 0x2bdc1a08af91035)) (q (w 0x1af43a883810142 0x130c3a5874312c6 0xbac04b8e170f8e 0x16ec0304097897a) (w 0x1fb404b8daf0b7a 0x440078813037a 0xac23e806d009a 0x15cc51380890c62)))) (q (q (q (w 0xa40068033145e 0x1a2c2118d1a80c3 0x16ec03a83ab012f 0x7a2050c6310b7a) (w 0x89416585a1000a 0xdc411f810f07de 0x1484211833f0756 0x18c4007868b1a36)) (q (w 0x15cc04484a90142 0xa40368a2f144e 0x37845d840f1801a 0xeac28a81230aa6) (w 0x168470b83ef1612 0x3c403a8205063a 0x12a403080a11b5e 0x18c40448a270ae6))) (q (q (w 0x11f40158033145e 0x12f4014800f001a 0x14a2015c06d0022 0xce341868118aa) (w 0xac014862300da 0xc44cd4061801a 0x79c6ed8b15035a 0x15cc2d083ef0742)) (q (w 0xfbc1fd800d0c4e 0x23bc03986128113 0x1d6c13388f91f7a 0x25041b88561016a) (w 0x19fc2a08aaf1222 0x249c1fa80890a5e 0x2724492885911b6 0x189c2b980290c6e)))))) (q (q (q (q (q (w 0x1a32050c4d9001a 0x2841d58a1916de 0x20a4493806d00c2 0x18dc02688c90022) (w 0xa401589c90c46 0x11410a4061801a 0x14a45b78c5481e3 0x18dc1d5806d021f)) (q (w 0x27244938a190c46 0x47600680290056 0x24420accfb302dd 0x14bc2a0837100d6) (w 0x20a40368941162a 0x236c02688c90022 0xa44e4892510b2 0x4741d0800d0056))) (q (q (w 0x97c7d2406b8852 0x2d46198e0f010a 0xe8458a83710cfe 0x3b4036806b0852) (w 0x44414800f112e 0x15cc01489c90c46 0x474006802b0c4e 0x250415e87c080d7)) (q (w 0x15b47ab8ddd1222 0x315405a85e101de 0x376c09181b306e2 0x24ec007852903ce) (w 0x15cc1e080291392 0xd4a0b8c00d0c4e 0x10fc4a0807304ce 0x2740778523155e)))) (q (q (q (w 0x5c433f8371016a 0x47403588ef0782 0x1b4313857300c2 0x3b449d804d1192) (w 0x44414800f112e 0xac4e486230c6e 0x206a015c00d0052 0x186297854102ee)) (q (w 0x161431b810f0755 0x34014806d0c46 0x3be54b880e80d7 0xe041f382ab0475) (w 0x25a4385864f0ca2 0x1b0c0d2826104ce 0x28045268cf70d8e 0x43e07680851b8e))) (q (q (w 0x2c5208ec5e91771 0x1ae214806b0742 0x23e417e82610475 0x220c418888100fe) (w 0x25a45a98ea10c9a 0x2143ad87530d9a 0x287c07784e1045e 0x43c45d41718c92)) (q (w 0x5c403081771112 0x15041ec8371016a 0x161c035852f1432 0x18a42c286270ae6) (w 0xa4007800d0c46 0xac036804d0022 0x5dc087888880d7 0x97c71187aa82e3))))) (q (q (q (q (w 0x1d6c4b1807f064a 0x222447c822f1126 0x5c42be88831062 0x1e1424f41838b0e) (w 0x99c4b486d30476 0x6a415681cf04c2 0x33dc5008a4d0d8e 0x15f40c180ed16a6)) (q (w 0x161c1ec867302e2 0x3b40344171810a 0x192433981711102 0x8ea034c5410a5e) (w 0xe1432983470696 0x1d4c4b189690702 0x138411789d50eb6 0x204c404881b0fda))) (q (q (w 0x15342a0852f00d2 0x184463c858707b2 0x5c60768d8e80d3 0x222448483b3091d) (w 0x18a40308177010a 0x15cc1b88621016a 0x44007800d00d2 0x11f4015806d009a)) (q (w 0xa42a085210a5e 0x31e2030c06b0a3e 0x224a034c37f00fe 0x2d447c8e871c46) (w 0x222c418888306e2 0x223c034838304be 0x222c44084c10766 0x258c3a188831062)))) (q (q (q (w 0x245c3ad875101da 0x287c07784e1045e 0x134008800f00c2 0x11f4015864900da) (w 0xa42a085210a5e 0xeaa030c06b0a3e 0xa42a48061144e 0x186006806b0912)) (q (w 0x8c42be82b709b9 0x214526810f0702 0x1c2c50081cf034a 0x43e0768dc70d86) (w 0x168c5bb86170d0d 0x138408788c11176 0xeb43a28cf109b2 0x125436381cd0726))) (q (q (w 0x371c500840f091e 0x289c05a83ab010a 0x3b4244847d06e2 0x60e1e38b52821f) (w 0x1b4026810f0051 0x184006806b0056 0x105c6078b9e821f 0x351c2b68d3d0332)) (q (w 0x223425e84d91436 0x61c5f984c0830f 0x258c54941878c92 0x10b4224875b12f6) (w 0x105c62a8be6832f 0x136450d856d16ee 0x2ee45c1419b911a 0x14ac20d84170d0e))))))))) (q (q (q (q (q (q (q (w 0x66c5f7816d0246 0x223c1b880b5010a 0xeac0c383ad0766 0x3c087888d1102) (w 0x13400884bd0052 0x11f4015864900da 0x184006806b0912 0x29542df85a0821f)) (q (w 0x25bc30b80751812 0x1422784431966 0x14ac1ff840d085e 0x2d4042816d0246) (w 0x10a4014800f06e2 0xecc447800d0742 0x2fcc51984c1075a 0x1b40148bf117de))) (q (q (w 0x184035847d0056 0x1340078881021e 0xe1425f8a2a830f 0x224c1398f8900f2) (w 0x15b469e87ab0886 0x136450d8d470332 0x12f40078881030e 0x12240158649009a)) (q (w 0xe94030800d00d6 0x21463c4187821e 0x1b40dac48f0337 0x6ee0c3806b08fa) (w 0x12f479d859b12b9 0x77e2d284e10c92 0xdc40e68a010169 0x3e2449741ff8b3e)))) (q (q (q (w 0x11d40ff8d110f72 0x12f42d281df0ada 0xecc1d684d901da 0x1b346e38c7883bf) (w 0x77c327879503ff 0x302431486170376 0x1b40268029001a 0xe84030806b0056)) (q (w 0x6ee0c380ed021e 0x280445381db0169 0x168430b81cd0d16 0xecc48485b70b36) (w 0x34f40da80ed075a 0x11f403680290376 0x184006806b0912 0x13640c3810f074a))) (q (q (w 0x1d2a087c02b09c2 0x43c0daccf103fe 0x11f4036818701da 0x3ac452b410f80d6) (w 0x1e9c05a844d19d2 0x65c40d819906e2 0x28cc4ba8429104a 0x141a0c3c81317e2)) (q (w 0x6640cbc3711796 0x1a2a0ddca6f1a7a 0xa1c30b807580ea 0x16dc711859b03bf) (w 0x11c45dc85e90756 0x1d6c5ec868a83ff 0x112c4bd85650c52 0x6ec40d81ff0f4e))))) (q (q (q (q (w 0x13041d68d95030e 0x2544a78bf10e86 0x207c244847d0852 0x295c05a41879026) (w 0x29742fe83710bae 0xe14385871112ea 0x20943d3844304e6 0x206c69e81990ada)) (q (w 0x136427384e10f8e 0x207c4098823030e 0xa4007810f101e 0xac036804d0022) (w 0x3403584890852 0x1441c1410f80c2 0x9cc4b186cd0d6e 0x6c44984430f06))) (q (q (w 0x286c3258d3d0ada 0x220c21484bd09b2 0x3a1417a8831111a 0x48c627401b8c92) (w 0x350c03f8bbb0e72 0x20c44418371016a 0x113413980791116 0x3ac0728d6c80a3)) (q (w 0x28cc7d0826b085e 0x1d444b186cd00d2 0x1e422585650eb6 0x34f4537819680d3) (w 0x223c44680511126 0x222403c810b0766 0xca4742801b00d2 0x20c444186491ec6)))) (q (q (q (w 0x2e0200dc2f51116 0x20b42898a5b03be 0x2e9c143800880a3 0x2d5451f88330c72) (w 0x1447ab83ab1e82 0x2d4042810b075a 0x11f421484bd06e2 0x122444684710926)) (q (w 0xecc0cd810a8013 0x2623e8009111e 0x2d404282671d99 0x224c224842d06e2) (w 0x6c0cc88890012 0x18400880ef1122 0x34036847d0912 0x1ac02686491ec6))) (q (q (w 0xac08782f50052 0x6c0cc8a1b001e 0x12f401482f51122 0x1ac244847d00da) (w 0x19247b18061001a 0x134015810f01de 0x6d2004c00f0022 0x3b40cc88bb09c2)) (q (w 0x23146a180b48037 0x15b469e83710886 0x33c426c84e1143e 0x1ebc7d086c70e8a) (w 0x230c45f80ed0036 0x3d8c07780091102 0x11f42448061021e 0x44007800d00d6)))))) (q (q (q (q (q (w 0xac324806d009a 0x2adc22d856c8013 0x1f4c4f585068037 0x33c458480670246) (w 0x136407688bf0ce6 0x149c2038bbe80a3 0x6f400d805108fa 0xa400686110a82)) (q (w 0xac03683290022 0x22dc45f800f1102 0xc5a028c04d0012 0x1d44328864d05ee) (w 0x1b1c36189690d46 0x20ec5ba8b450026 0x79c31487f50246 0x11f43118d3b0a52))) (q (q (w 0x3b445e88b50c22 0xac270800f1102 0x34026806d1bb6 0x2aac4f58cd680c3) (w 0x102c03988c51076 0x1d442958b531352 0x1d2c3a181230d9a 0x376c0308cf11612)) (q (w 0x22fc0368029001a 0x22dc007888101da 0x22ec27087af0012 0x1a6015804d00a2) (w 0x1b345a9807718f1 0x1a4297822f0eb6 0x1b43d780511176 0x13400788810056)))) (q (q (q (w 0x1d0c4d38b5280a3 0x13843ad87510d9a 0x15144e0822f08be 0xac01486730a5e) (w 0x3c44080ed117e 0x1440268009116e 0x3d8c26c897080d3 0x48c0cc801b16ea)) (q (w 0x188c29488bb0c52 0xa4006847d00c2 0x3c440802b0c92 0x13400488b7117e) (w 0x20ea030c06900a2 0x102c2328073105e 0x27ac2958cd716a6 0x2c243a581230d9a))) (q (q (w 0x3b445f802919e2 0x376c028800f1102 0x2445b806d00d2 0x146030800d009a) (w 0x1364270801b1175 0x22fc45b806900a2 0xac0268029001a 0x3b9c63c40518012)) (q (w 0x1cc417845f0f6e 0x3b4270806d16a6 0xac324800f1436 0x10c3464061897a) (w 0x1b0c38583810682 0x1224205884700c2 0x27ac294852b19ae 0x287c0368ddb00a2))))) (q (q (q (q (w 0x3401484d90036 0x192400784e1009a 0x162c1dd40438056 0x18405d84c680c3) (w 0x1bbc24f829300c3 0x1a8434c871d0f12 0xaac1a581f1036e 0x1d143858381070a)) (q (w 0x1b1c361801312d2 0x2cf47b888470ff6 0x48c0a2813716ea 0x286c50f80ed0086) (w 0x3c00d8905108a 0x12f401486730c22 0x243248329009a 0x139427084d900a2))) (q (q (w 0x340368ddb0056 0x1ecc6e48c788087 0x221475c819901da 0x280c02188e10fae) (w 0xa400784e709c2 0x24015864900da 0x2fbc618404380a2 0x1ae0768069812a)) (q (w 0x18a405b82ab13ed 0x2eac010862300a6 0x27cc262847d16a6 0x2fc45f9809517de) (w 0xa4006861117ea 0x3b4015806d0652 0x221475c806a8177 0xac3248029001e)))) (q (q (q (w 0x1ae02180510012 0x114c74a89631939 0x25ec0bb8795068e 0x20ca085c65113ee) (w 0x115c7a487ab1bba 0x334c310410f8886 0x1e541a589f8830f 0x1c8c11a8c9b0d42)) (q (w 0x1594208853308a6 0x25a40c34197845e 0x223c2d381970ea6 0x19cc00686110ae6) (w 0x6f4717830105fa 0x220c324802900da 0x3c449888b1062 0x2c120c3c02b05ea))) (q (q (w 0x1d6c7de80730402 0x30405a856504ce 0x224c0c38371021e 0x1b40358ddb0086) (w 0x220c0148a03001a 0x14417a888b1062 0xb9a060c00f0056 0x1a846c380b50696)) (q (w 0x2aac74a8e850132 0x43e00983d902c6 0x2d6a0c3c0830051 0x65e01486870842) (w 0x10c44980c10215 0x1fc444588311106 0x20cc0cb8629037a 0x1444f5812317ea))))))) (q (q (q (q (q (q (w 0x376c7a080290056 0x101c007800d00da 0x2fd44198ddf00d6 0x101c7a089eb0246) (w 0x1440c3802b001e 0x34036806b1bb6 0x43a0cbc0291406 0xb9c5f782af0602)) (q (w 0x8bc74a8d8715e6 0x2d41328fbd0eb6 0x2aac3d580730132 0x3d24419801302c6) (w 0xf6450186490db6 0x43e44588311106 0x30460486290215 0x222c3f8810f1126))) (q (q (w 0xac00788831062 0x346ed804300a2 0x65c1d5806d037a 0x1ac0148a03030e) (w 0x2541cb80ba8183 0xa406080ed05ea 0x2ee02180510056 0xa407682f500d1)) (q (w 0x1a602180510056 0x101c09185071c09 0x622060c5270a52 0x101c4f5843b0246) (w 0x130c1d683910a0e 0x2fbc060847d0982 0x20ca060c4bd17e6 0x141c2038f4116b6)))) (q (q (q (w 0x6c4f780c11ec6 0x2ec50180691112 0x34021806b1bb6 0x1340088029001e) (w 0x61c015864900da 0x94c449404380a2 0x2d42d08609039a 0xf042d28217047a)) (q (w 0x15cc326833f06e2 0x189c31486830cfe 0x147c20585230c46 0x2864028806d001a) (w 0x25a43ad86a9111a 0x14bc444822f0ea6 0xa402185411436 0x2444284bd0c92))) (q (q (w 0x3a92034c02b001e 0x1e6c348826b068e 0x1eac07580e5024e 0x1cc609816f02da) (w 0x20c4441895509ea 0x258c36680691116 0x1fc450c822f0eb6 0x3444688851112)) (q (w 0x24015806d001e 0x15342a0852f00a2 0x60a034c0290086 0x1d2c46886cd0e02) (w 0x147c6788b09122e 0x18a4311847d0a42 0xca400686110ca2 0xa4021854100da))))) (q (q (q (q (w 0x14403482f501da 0x84757406b8056 0x2eac72084c500a6 0x1d0c1c08b5316ea) (w 0x1e344b186cd0e02 0x34308806b0f2a 0x3b40368329097a 0xac028806905ea)) (q (w 0x14c00f80b680d7 0x2dd46df8bab068e 0x1b34380838116a6 0x8843db401f92c6) (w 0xdc42028217016a 0x189c3418573067e 0x48c4aa851f0c46 0x345a98b7500e6))) (q (q (w 0x1a4076805100da 0x1ac27089071432 0x10c01485410056 0xa4c00080608177) (w 0x1c743c486ef093e 0xd2c0db86a10d32 0xe041c281f10556 0x1a8c3858dbf1756)) (q (w 0xbd407686c70d86 0x7c3a587950176 0x241446888450ff6 0x184403584e109ca) (w 0x1b41948673001a 0x10c2a685410012 0x14403482f50052 0x7c3ad40618056)))) (q (q (q (w 0x233447087f7045e 0x153403482f500c2 0x144021852f0a82 0xca4014800d0c22) (w 0x7e004802b00da 0xab42c58a8b0701 0x31143178c99068e 0x1bdc39e878708fa)) (q (w 0x288438f853b0c46 0x104425183e30c52 0x8bc2b286530ca2 0x18443a5875b0f2a) (w 0x240148673001a 0x207440a8813101e 0x44026801f01de 0x10e01584e1001e))) (q (q (w 0x1a8439d8e4308b1 0x104474a86d51936 0x28fc41240518a66 0x115422983ab0f4e) (w 0x8bc2b2805107b2 0x207440a8809103e 0x26ca028c25f09c2 0x3264073858b0c0a)) (q (w 0x105423e83dd0986 0x18a435086230e56 0x25a4329865103f6 0x1443a887530e86) (w 0xca4014800d068e 0x2024407818700da 0x1c042708009103a 0x258c1c083850462)))))) (q (q (q (q (w 0x7c07788130086 0x3c008804d0056 0x67c046882e8087 0x2d6c20385070756) (w 0x207c4f78f490e12 0x206c2a0801b1bb6 0x205c0de87ed0086 0x240c3801f103e)) (q (w 0x1340088029001a 0x1234311400980da 0x6e32880118c52 0x3c00480170f1a) (w 0x15cc656401f801a 0x9440ec85870087 0x1b3c34d86dd05aa 0x3c00480170c22))) (q (q (w 0x10c006404d801a 0x10e0078009002e 0x18e450c801d0d19 0x12c31183c504ba) (w 0x2d4021848d09ae 0x1cc02681ef04c6 0x5b406c80e301d2 0x7c36189f302d6)) (q (w 0xd041a3834b04be 0x289c0148381070a 0x340078009002e 0x1c3c4b4801a803b) (w 0x3c0048017003a 0x50c0d9401b801a 0x5ac06c8db3028a 0x1b34656801d860e)))) (q (q (w 0x6c4528ea10f2a 0x3c0048017144e 0x444fb401b801a 0x3c00480170686) (w 0xf440d94011801a 0x135c0a28143003f 0x1b340b580d91b66 0x15cc31486510f2a)) (w 0x21fc2468cad0c46 0x5c51380110036 0x6e006800f0012 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1458263),(6,242),(7,1499314),(8,53801663481269341282304029),(11,14362787926),(13,3610568517538270757960833313251354),(14,47524830039413702199562879832401633306),(15,8523418197380081795210),(19,72846340893923491622494343),(20,2064562),(21,11946360919),(25,1139545409993547963),(31,1932106369059225617),(36,1008923976758403161),(37,1094492918897762454),(39,460550267830307604527801688089),(42,747805852612901954708832616486),(43,36574175471421784959868953),(44,1139547611030061237),(51,849264348114804446113095409689),(55,111611974123661),(56,37222603098597377640277616519279640711),(58,9335151504415446753448),(63,8782530970267750569991162705494047),(65,16980287666),(68,564567156841054016531768762546),(71,102265252945936),(74,5131994359914411246737367526473750),(75,9335174031760976093372),(77,15237960912789815353375),(78,601708682713170795202264613038),(80,4969727682347731072063040603562015),(86,86448526675474818955157523),(89,1523813),(90,1425454),(91,282270278373146871828672757766),(94,12483125315),(95,116560246309013),(101,133605830647955),(105,73752592536779443454320793),(106,1103480874954039442),(109,113647623771502378138214455),(119,7084369466306188484638),(120,70124486732194071539032199),(122,1523779),(126,5132011722511607731920459000193080),(130,1035928528602734689),(134,963870386419859607),(138,12483428368),(142,626470505333803039619876921400),(151,163425615864559321056148537350),(153,16107626608),(156,8855279415932480438384),(158,972895731106586825),(163,12483526684),(165,7674777888649368551563),(168,344403642520783996100906550309430838280327),(171,124808999788679),(172,34155733428288628411514894),(173,7084401006900703232155),(177,1085481323139833991),(184,103366957998188231465033759),(186,1139544311555858619),(187,4464634536726975143992),(205,102809639051279),(206,76473745663680668268716211),(213,194621209395299),(214,91819019944070),(215,10552357352159087607822),(216,98416089710726),(217,124804368777350),(219,14905419600110310195234),(220,8375776674842874732559),(222,139100771729565),(224,1139547611231699154),(229,1139544312495481045),(234,2089335797133173826439968242941962),(235,10846928735012546469894),(236,10847144907794660253702),(237,1085494517078286505),(241,1035946125621125267),(242,1302574),(243,14765670539),(244,819750800968704134),(245,1035927981531660455),(246,120960373588107),(250,53337301812014360908795231627752177681),(252,29233222134314316329596799643072931737703702249482),(254,118210990121095),(256,8523422699330978586766),(261,123314123386405015691821122),(269,626472622208505632654697898199),(270,2170465435547780508135207559380998),(271,123315045737123898500644930),(272,2398288421856552861713),(273,8892375597402702815367),(275,1499200),(278,113262248255635),(279,1585333595798208599),(281,25942769225122153660684405521167855167062856146970),(282,62476231120297846563851675032787419202),(283,132505983983792),(284,500915584819723041118006952914951292125218),(288,139102651064474),(291,1121528813870252205),(293,1135039612819579088),(294,8707655931444491026493),(297,11142342363015744405542),(318,7121262966551994310710),(321,7600878300365559554063),(326,1080969475564880016),(331,1585388572990251095),(333,8966090515553747280019),(337,837769598330101906),(338,9150670557827942711496),(345,75264598469620858474914005),(348,20106885910746344471050343242298236950),(349,837756952133451792),(351,139102986346675),(352,66497856869826268782346380),(353,133605831139509),(355,8744679977246288764950),(356,626466576398653727831167852558),(358,1080969473349263407),(361,1094498418938814599),(367,102266997989527),(368,1022435327007178887),(371,2398346971400487780369),(387,10552339325116261589018),(388,9150422813660022513722),(389,1121529912307687559),(390,139104932995265),(394,1121529913448865973),(402,1441187618644942865),(403,1116998273120706712),(418,1441220604597854264),(420,1012731670813146649329471389730),(424,511841506800300719987525046715560516452374),(451,1585333595798167632),(454,14765211731),(462,3579082725447916797974),(463,14794739153262386675778),(474,819754099772031030),(475,1121529913046376658),(476,931005871429744064899861381174),(477,12027736546106405347334),(478,34154552733074675485499430),(491,8486479672687237652682),(500,1121528814205984944),(508,124528251687765581851271193),(514,1040445326866129038),(531,133606300901530),(534,1585329197751664719),(557,76473524289234388137943247),(558,76473745654660274002067614),(559,1026937277300465809),(560,968389930576674995),(568,1085492868750647441),(569,1585320400987488281),(571,8892357580805170086086),(576,132505043869835),(577,1522279351851835410),(583,3210102802481504575502),(594,16617236399593237087901235419493253126),(603,995394484165582994),(604,96723363809152957745594416),(605,139104530301141),(629,123314123386405014953541657),(631,75264192533143952200892568),(633,1026944424662982860),(635,1026940026482163865),(643,1026944424662892697),(651,1117015867454570648),(653,36574175471422335386845231),(664,1585333595798102089),(669,307039356319737415769300418588),(680,1026944424931295389),(682,8412728726288929980573),(684,113808983597127),(687,113804889874447),(691,9335174030106943537182),(697,1884387),(698,136355885244595),(711,1042418959786412277015595376678),(726,4169401058206027399182),(727,226503757856816),(728,13282160193960348811304),(740,1117024664621465800),(741,1117024664621465768),(742,1135039612819472587),(743,76171477306276165937881288),(744,1117024664621220008),(745,9187564043225576104141),(749,8265136759850902552728),(753,911200040095977512602188775471),(755,1950157048700657686),(760,131957301805228),(764,1072128616654577519648196214806),(777,8412710712440176369806),(786,4169432588351825379376),(802,1139543211641249949),(803,1135043461982617780),(820,138553901662310),(824,8117513250619136376978),(841,1035945575932190859),(842,14499438098204019736582),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(848,15089887040847405711394),(849,3449143),(850,34156139337725794375401519),(851,3514655),(852,3547439),(853,170978420686904),(854,9150449853946866901047),(855,1026919683100868776),(857,3481873),(860,3449113),(861,3514649),(862,3547417),(864,3416349),(865,3383583),(870,3547423),(871,14499591230488700059682),(875,1801508028320399418),(876,4612122915974116999197),(877,1085492868750647503),(881,11031603344631304355874),(884,3481903),(886,113643491678320666228826199),(892,2892087),(893,16624574905800796888285198),(896,3547447),(897,3350841),(899,2515266397298923014271456770277404),(900,711649014735487006),(906,4169432579004432842800),(907,1040449725516685447),(909,3285347),(910,3318087),(911,14942313105852063088706),(913,15052993570294320398402),(916,1080944184179867760),(920,279805884750227058823260405774),(922,2951834876848101343246),(923,3514703),(928,767590530032437710360200798258),(929,3383639),(930,3449175),(932,3514711),(934,1040449725516931207),(939,3023201),(940,31435871780660690543067206),(945,3383655),(946,9335079434175682699411),(947,3481959),(955,1040455772629557383),(956,2398324455051618361358),(958,1044962122311327951),(959,1139544311153000629),(960,1099011914909311159),(965,1035945575999725773),(968,1819518576525467666),(969,133605428011155),(971,1441187618846343197),(972,4169450593402942357552),(974,626472622171585122908642083016),(976,1040445877024571527),(980,4169432588351825109009),(997,684627416971264024),(998,72846340947973834312122568),(1012,1117015867252736089),(1015,1044962121035997319),(1022,8486340030308973068315),(1030,1139543211977146575),(1036,34155733486838172346433558),(1046,9150634522432981614804),(1047,936862535436583047),(1049,819735405792378934),(1053,864771402066083904),(1055,9335174016365330169934),(1056,19647221500737045271928846),(1057,963869287847886934),(1060,1139544310817661106),(1061,133605831188693),(1067,2914918868503522131982),(1071,1135006073687965820),(1073,1094493471136932041),(1077,2914878330060702867487),(1078,972895730905047175),(1079,76171514199763214113824972),(1080,12214837302),(1082,4612122915974116933661),(1083,1116992773347090489),(1084,2515308503280075497716417898545186),(1104,9150593984536695742522),(1111,1103515514134028467),(1135,4169319980767008645151),(1138,9150512907648506642489),(1146,65289410679054060817121415),(1148,18777373921610477701906416211834716191),(1151,2398324453952106733582),(1152,4464404830053416173606),(1163,7453178213453494149142),(1167,1080962878159519856),(1187,1288061931101593614),(1189,133605160050886),(1190,39881383564149585715570954143646531598),(1192,12322934001327489499206),(1193,125359158403281),(1194,113813011112078),(1196,11437274089914821189654),(1198,9150621011627119288416),(1199,3088695),(1200,9150666047626010296409),(1201,3547457),(1202,1139544861445783740),(1203,2398328957551734112270),(1204,3449209),(1205,36573843430029008950460454),(1206,36574286196931570010882095),(1209,3579082729848245289008),(1210,3383599),(1211,8412683685340961161351),(1212,207272773689432),(1216,34155733486838173420216342),(1217,1950120765420929071),(1218,74962256293719262832951494),(1219,118211594469399),(1220,157786428866640),(1223,9298194954326089850951),(1224,4464634531777360625712),(1225,3579064711049407315990),(1226,133605428486346),(1227,972895730972352647),(1228,1026940026280878283),(1229,8412692695292820635790),(1230,2398328957002448101393),(1231,11142297321521979711530),(1232,1441214007528063023),(1234,8855301932278463569979),(1236,1585329197751664657),(1240,1094477525801844870),(1241,11437526296992653131814),(1243,72846267160992591470190726),(1244,1771099123350428139534),(1246,1288059732078305294),(1247,837771247731761298),(1248,995401079087431744),(1250,1771099121151404851214),(1252,1139547611231568050),(1253,2398346971950243561486),(1255,8523368657784717525126),(1257,3514721),(1259,176478126571600),(1261,3481935),(1262,255041945181199821217651351566),(1264,86322065752122),(1265,138548264124550),(1266,1026944424931369167),(1267,1040449725382910154),(1268,1139536065151606984),(1269,139102114128026),(1270,1139536612692541596),(1271,1026944424327389391),(1273,3383607),(1274,36574286156372784414244886),(1275,4464634531777360658488),(1277,11843201539279130247199),(1278,2398324453952576544793),(1279,2810167),(1280,23878351220449002249248790),(1281,16980418780),(1282,2810143),(1284,1135039612819472588),(1285,2547999),(1286,1585335794821431325),(1287,1292563332980850710),(1288,26599578080273431238426646),(1290,2810191),(1292,139103523545288),(1293,9150593984536427307062),(1295,9150593972441799458873),(1297,16980418748),(1298,1139547611231617208),(1299,16309330098),(1300,139102315061402),(1303,1139547611231699122),(1304,2398346971951317434382),(1305,3383631),(1306,4169401058206027431950),(1308,1139547611231748312),(1309,2914918868504595914774),(1310,3247018808625449869326),(1311,1139543210634641553),(1312,102266796220470),(1313,139104530219221),(1316,102264380407942),(1317,1134992875118403645),(1318,2398328957551734079502),(1319,1080959577744744497),(1321,1040449725315375251),(1322,132505111175335),(1325,132505715417264),(1326,3481969),(1327,76473561092630749182853276),(1328,1035929631336022183),(1332,113812742193233),(1334,175934544551992),(1335,1085492869623087313),(1337,6862832853051513225232),(1339,1116998267818156087),(1340,2398346971951317467150),(1341,936862532081139847),(1343,1116976274834137143),(1344,4464548965583463874585),(1345,120960373448863),(1347,13872496542762075086873),(1348,108202661326189092844003375),(1350,111611974221965),(1351,11806461178466844139537),(1356,1139536064144818376),(1358,34154552728568326877552662),(1359,2398346976349900914710),(1362,4464634540575601393744),(1363,139104060407989),(1365,1085481323139809415),(1366,139102986403949),(1368,8892375604000980631728),(1371,1085491220020134095),(1373,297137347494716231541116469282),(1377,972895730905194646),(1378,1013428127551529110),(1379,133605092835482),(1380,3449191),(1381,1040449725315760270),(1382,1026944424931434711),(1383,118211594215559),(1384,8412710711340798935190),(1385,1085495067505270953),(1386,14094540954),(1388,1139536064614637756),(1389,968389382498336903),(1391,1121521666642092236),(1393,125359426871496),(1395,13577312604387119996945),(1396,1085491219147604166),(1397,1441214007528095791),(1398,136905573728361),(1399,851282596369686674),(1400,133605160050838),(1402,133605831123098),(1403,1585320401323089945),(1404,139104597319868),(1406,136905573990569),(1407,118211594494102),(1408,2398328961401300058134),(1409,6715263390866586460175),(1411,9187573055923462873261),(1412,3247018815222519644182),(1413,12322933991431280402446),(1414,6973675491067398676618),(1416,297137347494756763937762803746),(1417,127007620407462),(1418,120960373604556),(1419,2066283061724846407694),(1420,123615100291544634567647238),(1421,75264524642103368145567896),(1424,3579064714901121007638),(1425,3579064714900986707990),(1426,132505110650929),(1427,12618009843414642122777),(1429,3579064710499651502097),(1430,1288061931101593622),(1431,1040449725517127830),(1432,62871780463815627778539664),(1433,114363102093451),(1434,1121523315305160857),(1435,1589814654229102662),(1436,113813212414094),(1438,3209985700644520189978),(1439,2066283061724846440470),(1440,3247018815222519611406),(1442,3247018808627060531226),(1444,122408351372412926619615298),(1445,6715326495144419672203),(1449,1288077325875011598),(1450,1139544862318362829),(1451,26296534923594534450774047),(1452,118761685926023),(1453,114363102478471),(1454,1441220608355999797),(1455,1085491219147604103),(1456,9335174022960654942376),(1457,8486475169637500305608),(1458,1585329197751697487),(1459,194065882890254),(1462,1121520017039089872),(1463,15906521293),(1464,16913121358),(1466,1288077325875011610),(1469,13208413754460270772294),(1471,9335174030110903435433),(1474,1121530463808970968),(1477,1139547611231781084),(1480,614085967264501865862003089479),(1481,9298276039463033012434),(1482,122105197422654854925770786),(1483,7711175920355039723542),(1484,12618036865563303231567),(1485,3579082725451138416654),(1486,3579082724901046706193),(1488,115462278439051),(1489,1026942225639629000),(1490,193528878342224),(1491,139102986313901),(1492,3579060207452397232153),(1493,11437373169657520209951),(1494,1013409982253023262),(1495,4464580488581832212536),(1497,1040450275608510671),(1498,1121528814205984976),(1500,72846488431799447537066040),(1501,1288072926217846801),(1504,133605831155925),(1505,240186967199489090452912824335),(1506,1139531665762771132),(1507,1139540462862344379),(1508,12618563786719705128982),(1509,5132046386646391757549858316468368),(1511,120960373383315),(1512,1121529912979284173),(1514,932356186829086859),(1515,9187573055923462873301),(1517,76473745663681218024734920),(1519,139102516641946),(1520,1139544860908806301),(1521,100953275899579284265820174),(1522,12618009843415447429145),(1525,1121521666105204940),(1526,4464503924087350042638),(1527,86749762600709384699387960),(1528,124528694463666546408955960),(1529,103674724075314193145274424),(1535,1139544860908757149),(1537,76473745663681218561597640),(1538,596749967542677167959963811865),(1540,1139544862251253964),(1541,76473745650163272316977352),(1545,7637771781922016583734),(1546,1013423176392753176),(1548,1121521666105114777),(1549,118211594018951),(1550,1139544311555858642),(1551,1445717609303179343),(1552,73450582312183234219262006),(1553,1121529913046163637),(1554,827042477460455760500823244872),(1555,931039717331005828323848421448),(1556,1139543210836074669),(1561,132506990485680),(1564,1085495067505336465),(1565,1139544311555875029),(1566,1044962120432017577),(1567,1139544311555612853),(1568,7261830577983853547571568783458310),(1569,1135039612752437449),(1571,3579082729848245289016),(1572,8892371093253520957623),(1576,1441220608087564344),(1577,127008761258150),(1578,1139540462862295195),(1579,76473081513324626279194778),(1581,238054401105946),(1582,139103322177744),(1583,72846193360509895997751472),(1585,29319845722916825340444701),(1586,1085481872358776937),(1587,9335115471767922434203),(1588,1121523865061171353),(1590,990905181410640010),(1594,968388282986668167),(1595,1139536064144801946),(1596,1531950),(1598,1085481323207401670),(1600,1085494517749383337),(1601,120960708993171),(1603,139104597278893),(1604,1288059732078313497),(1605,9335174031210213744855),(1609,571996609764109550677863374870),(1610,1121529911972421813),(1615,819750800968704143),(1616,134156727894231),(1618,8265082710607321956496),(1619,98416425255046),(1620,1026934528051200142),(1621,8966135548799832473746),(1622,133605831139506),(1624,8966135551548611543186),(1625,8523413684433464967302),(1626,67707557569739948162424879),(1627,1040450824424702118),(1628,1040455773166624934),(1629,8523422700980582056135),(1630,69823804979453883109982342),(1632,15369437304),(1633,16913268832),(1634,1044962121573064870),(1637,76473745663669672883962008),(1638,127008760782983),(1639,139101778206877),(1640,5132014196880455362742932077797390),(1642,8486511180284925698087),(1643,9335147001364501561498),(1644,1135039611141693582),(1645,1121528813870399654),(1647,1040450824827379878),(1649,1121514518809747640),(1650,138554572750960),(1651,138552291049550),(1652,927828394320977935),(1653,12322888959833724805134),(1654,13577312602188029632529),(1655,31133086873890275574669337),(1656,12617969311018801094687),(1657,7600896314770914394139),(1658,8855274911783164182555),(1659,3209985700644520189966),(1662,7600923336362504347663),(1664,837768498281513018),(1665,810742502202261534),(1667,864790096045736000),(1670,4464634536726975152184),(1671,8523328107792261324935),(1674,115462546604170),(1675,7896044219949998620695),(1676,8744783635362990448843),(1677,1139547611231781052),(1678,7600878270131204579382),(1679,1139544862250991788),(1680,65289927304997658451706002),(1681,1026944424327389329),(1683,76171514199764864320585902),(1685,12483543070),(1690,139104060121269),(1691,1121528812326559913),(1693,120960373448861),(1694,8892357587952868196564),(1696,1117024664621359272),(1698,9150422813659485626426),(1700,1117024664621293736),(1701,7896134288640320413774),(1702,75264635367604908268863694),(1704,1134993427491946520),(1707,9298276039463032750258),(1708,238046347968526),(1709,1121522216330772632),(1710,10335526995),(1713,8855364996965891448886),(1715,1008925627905581208),(1716,837756402579759239),(1722,74962256293718157952106630),(1724,1117019159009247337),(1725,124808127209626),(1726,124806650757288),(1727,1026919682631073959),(1728,9150548930945954291766),(1730,133605160050823),(1731,123615100178952994481725446),(1732,120959836577949),(1733,1044959922549473415),(1734,31131869213123432016953358),(1736,16912728094),(1738,8486430102296889712670),(1741,8486430115490425069607),(1742,13825949774),(1743,837768498281513075),(1746,102266662387880),(1749,75264524642109965081100456),(1750,9150620988537844391975),(1751,1139547611231748280),(1753,1094500068206264470),(1754,133606300901577),(1755,133605092892873),(1757,12322780866295170981919),(1758,100949106358957323512569887),(1759,11437373169657520111647),(1760,3367548648892260790728930442054176270729756678),(1763,1288072927291629590),(1764,2398328957001978265617),(1765,16711983320),(1766,65289927304997659861041304),(1767,9150688561780017922200),(1772,114363102445583),(1773,133605428256915),(1774,1040445877024596103),(1778,1121530463808970936),(1779,1121530462734844057),(1780,72846304049984285953097870),(1785,14362820694),(1786,9335137994166387581104),(1787,2398346975798534291481),(1788,136904835883177),(1790,8412728728488490205391),(1792,1396207697464320050),(1793,1139547611231649980),(1799,1085497268072161446),(1800,14757953769650516557876),(1801,122406174417886809864421391),(1802,950361788171845811),(1803,963870386419859479),(1805,73753441132027985081565363),(1806,1771099123350428106766),(1807,8486466157489234174016),(1809,1085494517279621265),(1813,16913465464),(1814,1441218405574606903),(1815,9150404801458388541468),(1816,16912924726),(1817,4612231005115496538168),(1818,12885925952),(1819,10588822942266880737311),(1820,1085494517682217105),(1823,1771099121151404851217),(1826,2398346971400487747601),(1827,76473745663674070125183129),(1828,62871559003796005113151628),(1832,1121528813870096557),(1833,9187527987483609186358),(1834,1292599620019126359),(1835,3210026235790281293849),(1836,75264635291046463315312792),(1838,1121528812259319953),(1839,10201571352),(1840,16912678936),(1841,26297051414413649717354527),(1843,138554706690072),(1849,1139543210835968173),(1850,70126220951324129169359015),(1851,8194885798074592952549515871928349),(1852,8892357563211104788625),(1854,15369650290),(1857,2914878330610391531537),(1858,9150404794861318774800),(1865,34156139337732942140547119),(1866,123314123386407213708361757),(1867,1441187618644992029),(1870,36573585126071831024336951),(1878,1085481323140030609),(1882,16913399920),(1883,113643491624268673533354039),(1885,1121530463137374361),(1886,12483493912),(1887,1396214294466838550),(1889,1026919682966642856),(1892,106113140604956),(1893,16644522104),(1894,106691651544554202632413198),(1896,1523837),(1897,2064570),(1898,12483739702),(1900,15033909344),(1901,7600896314764337471503),(1903,8855473044873370263623),(1905,708157923351705319768559403055),(1906,10551929455767118389273),(1907,1288055334031769617),(1908,102264246083600),(1910,9298122867041077305433),(1911,106394622792125097779667036),(1913,76473745663674068514472104),(1914,5132066197314019215469570044534936),(1915,16107651184),(1916,15436562534),(1918,9298276039463033053394),(1920,34155733468823774910734358),(1921,614091710584567810178229362838),(1922,9150593986187239162008),(1925,1040450275608486038),(1927,74961665925842512922214550),(1928,69823878775441777262977166),(1929,9298023790046486437952),(1930,106113140604944),(1933,163425616196627736531044589574),(1935,1094492917622554763),(1936,8560262142083443261511),(1938,623996742093014356311664099535),(1941,15680196381248863199246),(1942,1117010367815549017),(1943,963853891262038105),(1944,16980418785),(1945,8486466127797655748697),(1946,1499182),(1947,9298167937122211668057),(1948,1080966725309087856),(1952,120960037904523),(1953,11806479219254303776797),(1954,1139544860908814445),(1955,12886425664),(1958,13577312604388730609711),(1959,8412728726839155613899),(1961,4169432579004432842769),(1962,9335147001365910921423),(1963,72846304000435343800713398),(1964,133605428469966),(1966,73450766964290252902662348),(1969,1116998272919207993),(1970,9297807599670978142223),(1971,968372336846889098),(1972,9187573055923462799541),(1973,75264635376620353927921863),(1976,2066283055127776673814),(1978,58337386122903750878314630),(1980,11807033199947460124720),(1982,8892168412026620747834),(1984,1044962120432033961),(1985,10551893424772149927961),(1987,8855473083357954695207),(1994,9187564042676491460815),(1996,569517102317950776764696772622),(1997,4178567610929197779327296697917471),(1998,1026944424595816648),(2000,1288072926217814033),(2001,1040449725382910157),(2003,1508749307958968337),(2006,1067478470241116360),(2007,12322785372643577421855),(2013,29319698112935438443733009),(2014,8782530966338704686193726175043598),(2015,86749762600709384632279065),(2016,139098758266963),(2021,1860035030454681622),(2024,9335137963375833579550),(2026,1135030809477185552),(2030,9335137999114122969294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568070 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a6420480c30365 0x15cc1e28f5d18ee 0x32b46c2894b09a6 0x289c0148849091a) (w 0x340078009002e 0x6e00d84d90087 0x5140a183070365 0x20d46d986a7195a)) (q (w 0x26cc33780d90dfe 0x694418884d1ee2 0x5c513801b0352 0x6e006800f0012) (w 0x3d0464187170365 0x15cc28084f71432 0x3b542468cad0086 0x289c0148f6305ea))) (q (q (w 0x340078009002e 0x1c22026c37d0c92 0x36cc26b814507a2 0x28fc27b4051891a) (w 0x9942fc87c70f4e 0x2bc36e81d9022e 0x7c434d86cf0002 0x13641be82d905ae)) (q (w 0x202412f87010d7a 0x50c0284001903a 0x203c00080d91b66 0x62c3861106e6) (w 0x36cc26b813b003d 0x1a6a00fc48d1e3e 0x3af40f88117015e 0x36407b82d905ae)))) (q (q (q (w 0x2cc6958835003e 0x1c041c280011daa 0xd1c1a589630d7a 0x4432889f70f2a) (w 0x188c2b984d90c52 0x18442468cad0086 0x2400b8a270052 0x13400d800d001e)) (q (w 0x4fc51481468003 0x40c07f81b306e6 0x12346568573003e 0x2400b8a270052) (w 0x6ca008c00d001e 0xc1c2a6879303ce 0xa476a8d2b028e 0x2400b8cad091a))) (q (q (w 0x1fc200dc00d001e 0x6c0de87ed003a 0x18a432887950d9a 0x32b4021862309b2) (w 0x5c5138029091a 0x134006800f0012 0x1a32000c0010022 0x21244ca80891f5a)) (q (w 0x5c2468043144e 0xa4006800f0012 0x13dc7b18d0c8023 0x4429785491382) (w 0xa433983670066 0x13640008649144e 0x123431186290086 0x340078009002e))))) (q (q (q (q (w 0x36742168ef68037 0x266420383890c1a 0x2dbc76c8a990d1a 0x13dc27e85010a92) (w 0x2a1c3268ebd0b4a 0x1b1c36189690ea2 0xdb469581b902da 0xdac05a84d9091a)) (q (w 0xbe4686401d801a 0x3b5400e8f46809b 0x10c31186290036 0x2124000848d195a) (w 0x2400b8a270052 0x42000c00d001e 0xdcc41480a11432 0x23243118043144e))) (q (q (w 0x12344e48ecb06ce 0xa40078009002e 0x188c7658033001a 0x5c014848d1392) (w 0x46006800f0012 0x29542d040018002 0x22ec0a683808037 0x258c35e8367022e)) (q (w 0x1e5476c87fb0fb6 0x28a400886511a1a 0x14bc6d980d909b2 0x13dc01485290a82) (w 0x40918ad5144e 0x123431186290086 0x340078009002e 0x3b5417c8ebc803b)))) (q (q (q (w 0x13dc00e8f6306ce 0x10c0088ad51392 0x289c0008123091a 0x3c0148009002e) (w 0x34642954001801a 0x1dfa007c5410436 0x3d94415401186b6 0xa61d98a3a803b)) (q (w 0x1aba021c6331ed5 0xc0c4584051857e 0x283c6e340618fa2 0x1244150862680d3) (w 0x2e2c12486ae80d7 0x20a2036ca2f1c06 0x1ab443f408981de 0x231417a8940811b))) (q (q (w 0xfb423d40a19126 0x182430685e908e2 0x380c1248b8a815f 0x30617a83448177) (w 0xfa071c8ff0fb5 0xe0c3cc87130cf2 0x834303403f84e6 0x38c44440e78c16)) (q (w 0x209404288ea81c7 0x3be31c8bfe81d3 0xeac31b83350d15 0x42e2b684cf07da) (w 0x26cc17a89f317e1 0x49e33388ca821f 0x50e16d89ff098d 0x20820a6cedf11d5)))))) (q (q (q (q (q (w 0x2d20c1c88f01da 0x97c11b418791be 0x2bdc3ad8963070a 0x3d1c76c8ebd1be6) (w 0x28e4175851109fe 0x346d7830d0a82 0x22620c4c5c10a5e 0x306463441979482)) (q (w 0x6260c48ed2836b 0x6e625889530f99 0x6ee334898f0eb1 0x6f650c857f1941) (w 0xc342a689ed1431 0xd8a0c4c1891da6 0x356c5118cc10636 0x28640de81c9038e))) (q (q (w 0x18c432485410a9a 0xb7476a41bd801a 0x2bdc3a8874317ca 0x123456841d98002) (w 0x14bc16f81d91be6 0x6f41d08001074a 0x76600685411db2 0x18c46d78db51cb1)) (q (w 0x380476a41df8a82 0xfbc38082dd0b42 0x16ec57b8a390eb6 0x70456885731be6) (w 0xbac16f81d908fa 0xe942978ebd03be 0x414881bd0742 0x76600685411db2)))) (q (q (q (w 0x16ec24985730381 0x391c1898a390546 0x402c81d90a22 0x6f41d283a10312) (w 0x5841b14189801a 0x34d40068ef30632 0xddc40d41618d0a 0x158445187fb1dca)) (q (w 0x1c2c38986c313a6 0x13fc6f9850b09b2 0x7641c08f4683b3 0x311c3ed41d985d6) (w 0xd7418f81d90fa6 0x142c0b081bf06c2 0xe9429784d90a22 0x34d41758341037a))) (q (q (w 0x3b620b0c1890d0a 0xe0438989d315ee 0xd042978ebd1e8e 0x2bf4779835d05d6) (w 0xe943428d350c62 0x36d46f985410312 0x340b08a39037a 0x42b98e1a83b3)) (q (w 0x76418981df801a 0x18c40b08a390b76 0x340de86851a6a 0xfec51241618312) (w 0x340de81611b5e 0x62677487c282c3 0x22b20b0c1611da5 0x97c63141bd8892))))) (q (q (q (q (w 0xda40ad852a83b3 0x16f460581df0836 0x2e2c6d783fb0b86 0xafc3578afd1c06) (w 0x58450180bb0002 0x56e0068ed30c62 0xc444df879306c5 0xafc357815b0632)) (q (w 0x3470180bb0002 0x56e76981611406 0x13046788d1d0305 0x5862608d950986) (w 0x15842b28447043d 0x77e1f082328307 0x13642708d851be5 0x7ee7ca8f9c83e3))) (q (q (w 0xee20ffc5a70e61 0xf479042179b02 0x33b40518b0b0b4a 0x113452e86b313b6) (w 0x16ec4f4403d84e6 0x86e3188afc8147 0xfe210fc2910001 0x86c779422589ce)) (q (w 0x8ce0cc87e48463 0x17f211dc44d15cd 0x18c4e7423d84ce 0x8fe4cb89e7087e) (w 0xe042b181df0ac1 0x1b0438587510706 0x77e1a186c50d86 0x158c2b284df1d29)))) (q (q (q (w 0x3414c80008493 0x9761b7811484a3 0x86c6e582c51de5 0x1a32135ce03144a) (w 0x7a2137c5e90a92 0x96c2468acf1892 0x16dc52d85a114aa 0x2b6413783ab078a)) (q (w 0x3cac36441e99446 0x96e7d0844b00f2 0x20ea147c3e50949 0x31b2149c0f301f6) (w 0xdbc0ad429996aa 0xaae2468c1a854f 0x9aa156c48f1101 0x80c6d5426b8176))) (q (q (w 0x396215accdb07d2 0x18c47238a2515be 0x99403b8fbc857b 0x1465018050858b) (w 0xfa165c4e10981 0x18c404b403f88ae 0xb7e0178a7a812f 0xe141c0825f0499)) (q (w 0xc1e246800c849b 0x69c452889d1f79 0x1aa44b98255065e 0x15843ad86cd02da) (w 0xc4626c8d2b061b 0xc4e199832d05cd 0x8742ef43179082 0x1944072858905fa))))))) (q (q (q (q (q (q (w 0x128c26184c10c9a 0x1594228853b0932 0x1d2c3ad87750f2a 0x20d445488ab1f7a) (w 0xc5c45288b1113a 0x1364792825d0ce6 0x2d41fa83d91be6 0x3b641888d2b06ea)) (q (w 0xffc14686070bc2 0x2d6c05a80730116 0xfd41ba882f04be 0x20b428987ef042a) (w 0xda4009836f044e 0xc3c0ee81ef054e 0x22c04c828c83df 0x22c442088288133))) (q (q (w 0x95437589d3045e 0x22c41898828844f 0xcb440842558f82 0x9542708973061a) (w 0xaac4bb4227844e 0x31dc0918c0484ab 0x372408a816308d6 0x37cc02780df08fa)) (q (w 0xc0c769800d04aa 0x71c6d2404f9a56 0xb94027825d8386 0x3af41ba80b506ee) (w 0xdbc14a8f471d96 0xa9c1b4800d0002 0x1dc1138ed8809f 0x2e9c08a852f0a82)))) (q (q (q (w 0x1b6c305825f1cf2 0x17ac12a84bb1be6 0x3b4c000800d038e 0x1b6c073430d9a56) (w 0x68a073c1c30976 0x88c28681ef0292 0x1140e183690756 0x15cc5218287041a)) (q (w 0x9541bb820d0fde 0x39c2f480f90386 0xeac2928c1c83df 0x17142b9822399ae) (w 0x70c5ad860d1902 0x85212ac0e70bd2 0x39c0f782550c02 0xb741868da5008a))) (q (q (w 0xdd405a837705c6 0xa7407c8f471da6 0x34000804f052a 0x149a022c2a706d2) (w 0x1ddc01d861d086a 0xfdc2e48a19079e 0x84c0ee81c3054e 0x57c0ae868c809f)) (q (w 0xeac1fd88f501ae 0x2d6c20385f10976 0x11400380f9009e 0x369410881c31da6) (w 0x340008295053a 0x13644368f2c809f 0x1c3c4b4865302bb 0x13c75e83031342))))) (q (q (q (q (w 0x3b2c1b48f470b4a 0xa740228ef7054e 0x572027c00d0002 0x34000829d054e) (w 0x3af4181851b02bb 0xa9c76583691e8e 0x34000829d1dee 0xc3c078415f808a)) (q (w 0x13c3f78ef902be 0x36940ee8375016a 0x340008295053a 0x35a40c5828c809f) (w 0x70c07c815106ea 0x8241b4809903ba 0x2640af8f348133 0x8343f783771df2))) (q (q (w 0xa540228da5009e 0x34000829d1da6 0x194c4c18794809f 0x3be43f785a50133) (w 0x3af40ae830302be 0xa9c76583691e8e 0xdd405a80451dee 0x3c60068001053a)) (q (w 0x23d4643854d01ad 0x3e61d180f9000e 0x3f438a84571db1 0x4541d180f905d6) (w 0x16942e88d410c32 0xa543f787771a1e 0x6fc1538ecb1da6 0xdd405a8267009e)))) (q (q (q (w 0xa7477b83691e8e 0x3c4022800d0002 0xf0c02383fc81f3 0x3b64024862481fb) (w 0x3b4c006844308b6 0x54677b8f4704ce 0x3f45ad84070445 0x2d41b4886d02a2)) (q (w 0x6fc2e5857306ea 0x3b2c07c8ef90b4e 0x3c40228ef7054e 0xa74769804f038e) (w 0x321a07ec00d0002 0x14a20a8c61f0a3e 0x18a42ba86ed12f2 0x5fc0c58d6902a2))) (q (q (w 0x3b646f987a9022a 0x2d6c203850709ee 0x3be42d38375016a 0x11477b82a71d96) (w 0x3b4c02781c701e2 0x3f426c8001053a 0x3c607c8573001a 0x110c22d86251db1)) (q (w 0x169c07e84d901e2 0x2d413380f91df2 0x3bdc02781c706ea 0xa747a38ed31d96) (w 0xa9c1b4800d0002 0x99c3124045808a 0xc0c2738098809f 0x3c614f80008133)))))) (q (q (q (q (q (w 0x3c452440f9801a 0x8ba078c04506de 0x3c400640fd93a6 0xa542ba8a5e81e3) (w 0x14ac09a80011da6 0xdbc0ad83690a4e 0x89c6f941518816 0x24478180b5149e)) (q (w 0x11dc5ea8073010e 0x3b6408283c112aa 0x3b2c2a28a190a82 0xda40008f471da6) (w 0x102c1b7815b008a 0x3c400681510a5e 0x1140e4825c808b 0x11600082e506de))) (q (q (w 0x3142078cefd16b1 0x5dc2b0875b12c6 0x57660f89a082a3 0x32c20afc4d919e1) (w 0x36cc00f813b0282 0x35fc6be8cda83bb 0x327c01a897683df 0x1982108ccb9197a)) (q (w 0x2d8a109c5c315a6 0x4fc0d9413d827a 0x77456a810301fe 0xb020eec57f091a) (w 0x133a10ac2a315de 0x10e5f583ab0086 0x88e1ab85eb0d19 0x89e18184f11f75)))) (q (q (q (w 0x9561d984e10989 0x14a41ff852f1735 0x2e94293425d8a5a 0x1cd436183ff0ea2) (w 0x97612e812302da 0xb9c53c80231e35 0x14e433e8a311396 0x994162875b0ac6)) (q (w 0xbe416c402380ee 0x26cc17a86aa851b 0x13142ac8564854f 0x1b1c36187450ea2) (w 0xe842f482a48583 0x3c2468c76854b 0x319a007c4f909f6 0xa74230800f16de))) (q (q (w 0x13cc0008ebd04a2 0x1fac27c87df13d2 0x4f2007c00d1cbe 0x2adc2b68d3d090e) (w 0x119c1e5823e827b 0x31417282a2847f 0x121c15f84d30216 0x15b469e846d1092)) (q (w 0x1214164410b8a82 0x2d6406187ca8593 0x121412081ed09a6 0x15042b68d3d08da) (w 0x30e730800f0fbe 0x28e20f6c3731d79 0x31e2051c26b0146 0x5ac361870b15d6))))) (q (q (q (q (w 0x1f940078af101b2 0x7b43e387d30186 0x31e2181ce671d7a 0xffc3eb830d9476) (w 0x2b1c1d683bf01b2 0x1f7c4a58af115c6 0x48c75e81ed0f8e 0xc0e1818e67001e)) (q (w 0xc0c1a785430f89 0xc0e2a087d30fd6 0x3022164c7df0591 0x66c164430f895a) (w 0x11a469184750fae 0x110c75e87c70fbe 0x7b400783030ada 0x1e0c1628c788337))) (q (q (w 0x2ab2164c2730bfa 0x67c22182c906b2 0x1f240cd856d0f46 0x1f1c3e987dd0faa) (w 0x1f9475e830303da 0x3e730800f0186 0x2f8c7d040c386ce 0x25c006419b80f2)) (q (w 0x151c5f58f5c812f 0x32b400641ed8a96 0x1eac03c88848593 0xecc2258b228607) (w 0x3b403b894c8623 0xc4e4448cd50f6e 0x3b64270875b1351 0x45403b8b530d9a)))) (q (q (q (w 0xc5e77b815b1d96 0xa8c06480cd0a51 0x3360008541057e 0x73c6df81f704ad) (w 0x1b2437486c70d46 0x385c06e80c283ef 0x24d41348d8c8187 0x33a218cc0771286)) (q (w 0x14a218ec073087e 0x119c21e43218a82 0xcae313800c8647 0x167219bc47d0ade) (w 0x13ec5b143399cea 0xd3e4e4800c867f 0x41a9c9b10019 0x232a1adc00b000e))) (q (q (w 0x3da40f7435d9c6a 0x199c49641ef848e 0xd8626c84c286bf 0x69c0d481a50df5) (w 0xd9602d869c8353 0x22a21bfcd79126d 0x56a1c4c8ad16f6 0xa54006438b86ce)) (q (w 0xe3e31a800c852b 0x321c8c61f0019 0x186400643a58c46 0xebe30e800c8753) (w 0x321dcc6310019 0x122400643c78c6e 0xf4e249800c8793 0x321eac61b0019)))))))) (q (q (q (q (q (q (q (w 0x18cc006429d853a 0xa86150800c87bb 0x3214fc29f0019 0x2bd400643df958e) (w 0xf8e5c9800c87c3 0x321f2cb8b0019 0x2f4400641cb8396 0xfa65eb800c87cf)) (q (w 0x321f6cc3b0019 0x12ec00643f59096 0xff64a5800c87f7 0x32200cc8b0019) (w 0x2f0400644099806 0xa6e14d800c881b 0x32209c8630019 0x1e4c006417582ea))) (q (q (w 0x106e658800c882b 0x32161c2c30019 0x335c00644219846 0x10ae610800c8847) (w 0x32218ca2f0019 0x361400644359aae 0x10e6650800c886f 0x32223c7810019)) (q (w 0x36bc006444f9a36 0x116664a800c88a7 0x3222dccab0019 0x36dc0064427884e) (w 0x11b66d9800c88d3 0x32237cdb50019 0x289400644759c06 0x11fe61f800c88f7)))) (q (q (q (w 0x32243cddb0019 0x3bd400644899e06 0xace159800c8917 0x32246c8490019) (w 0x3d6400640cb8196 0x124e4ca800c8923 0x3224acf5d0019 0x332c00644978b1e)) (q (w 0x7060e0800c893b 0x3224fca390019 0x67400644a197b6 0x128e723800c833b) (w 0x3218ac3150019 0x22bc006409d813a 0x129e583800c894b 0x32025c04b0019))) (q (q (w 0xc2c00644af8c22 0x7e00f800c8617 0x32259ca270019 0x2ec00643b7876e) (w 0x8c6118800c8177 0x32008c0110019 0x1b400640ef81de 0x86e10d800c80db)) (q (w 0x320f8c1f10019 0x7a4006406b80d6 0x39e073800c83d3 0x3215ec2bd0019) (w 0xb4c00640438086 0x9ae135800c85a7 0x3225dcaf10019 0x3d5400640f181e2))))) (q (q (q (q (w 0x7760ee800c897f 0x32155c2ab0019 0x42c006413d827a 0x28e051800c8217) (w 0x320f6c1ed0019 0x3a143d7400d83de 0x13064d288ac83df 0x17ea265c3071a29)) (q (w 0x2202266c5fd1622 0xe8478244d186ce 0x221422f87aa89ab 0x22043ad88f9058a) (w 0x11a41b38a1b0aca 0x20c444585451432 0x1574221888d1106 0x136e4498e310a5e))) (q (q (w 0x1eac26ec2c509a1 0x220c418888b08e2 0x222c26e44e5911a 0x134226ec8831062) (w 0x117c44284e991f2 0x139444984dd0f56 0x222c2a285630eb6 0x203c22188831062)) (q (w 0x13b676a888d0a5e 0xd9227ac3671da9 0x10bc5ca80b1004a 0x2d7403f8dc71f5e) (w 0x22044b186cd1466 0x158c27a875b0ea2 0x110c44188311116 0x13b444c88970a5e)))) (q (q (q (w 0x158c5b3880f010a 0x203c042852f0886 0x13d40118880804b 0x221426d846b0f56) (w 0xca42768899004a 0x220c418888b1daa 0x1d6a012c80f0886 0x117c2b187ab09ba)) (q (w 0x222429784430a8a 0x2c60ad888d13ca 0x151c4498f430fe1 0x1eac4b1845f08d6) (w 0x22042b180230eb6 0xca4058889906ce 0x2794444802502b6 0x223444188311116))) (q (q (w 0x2c6297880f0886 0x1eac23884ab04b9 0x222c47c80231126 0x203c22188831062) (w 0xa0c442888d0a5e 0x940ad83290162 0x940ad889909a2 0x1394274889286cb)) (q (w 0xd942a285630eb6 0x20c4445802502b6 0x14bc40784431106 0x38c2012c0b1110a) (w 0x94058c8890a82 0xc1c20b8b14804b 0x3d8c0fc43658926 0x3d8c1a244d19102)))))) (q (q (q (q (q (w 0x3340cb43459102 0x385c04a8e3089b7 0x11f44408f6302fa 0x150c26d8d3b032a) (w 0x25644b80171b02 0x36242428f4f1bf9 0x223426d85431a76 0x3d8c5364095812a)) (q (w 0x1e45d644859102 0xc1c69d8ed480f3 0x11f458a44db8a86 0x5c28c8bed0742) (w 0x225c3e7849109b6 0x2540be880f0a86 0x22140c987ab00f2 0x63c70b4079812a))) (q (q (w 0xbac2d2871489bb 0x224c32e865904e6 0x2ecc11f8dfd095a 0x8fe5b68443111a) (w 0x66e3618a330335 0x379444082eb1499 0x143c1c783151c2e 0x97c101800d076a)) (q (w 0x129c2d08a6f1562 0xecc4478e5307d2 0x17d4407888d075a 0xfa409e400d802e) (w 0x4f627d85431a7a 0x155410985c109dd 0x63c04a4213831e 0xc0a139c15b012b)))) (q (q (q (w 0x64c3d543158326 0xc1c29481231776 0x150c0be880f002e 0x5f418a880e871f) (w 0x13740b7431584e6 0x203c1c784bd062a 0xc56139888502fa 0x1b0c385818f0689)) (q (w 0x65443f815b062a 0x385c7df8fa0862b 0x225c25e818f0f9e 0x9cc0c987ab110a) (w 0x654440817d101e 0x56c18a88990aae 0x1e41b2856c871f 0xc5444c855704e6))) (q (q (w 0x63c1c7801702b6 0xc940cd870a84e7 0xdc42b688610886 0xc561b888608337) (w 0x150c0cd8e171b92 0x25403c8f63110a 0x1eac139817d101e 0x63c0ca88810326)) (q (w 0xffc2a18d8880f3 0x1b244ed82730866 0x4f40068e171f42 0x203c44688850606) (w 0x63c0c987ab02fa 0x1284718400d80f2 0x84c28585050ad2 0x223403c800d08ce))))) (q (q (q (q (w 0xacc6fe400d832a 0x1e644684fb047e 0xbec11588710e0d 0x37241108e4505fe) (w 0x21842a180791c2e 0x20c4445809506e2 0xca40be880f0292 0x22040c987ab04e6)) (q (w 0x340c787cf032a 0x10bc70b8fa680f3 0x362469d83ff060e 0x1134407830304e6) (w 0x344498079110a 0x63c0be81930f56 0x15a42b5803c812b 0x3e8404a86c90aa2))) (q (q (w 0x221418184db1c2e 0x2204006889300f2 0x64c3d58195031e 0x360be880f111a) (w 0xafc34583350545 0x113c1218df4807b 0x17ac0e380798176 0x11bc2348606812b)) (q (w 0xa441b98740827b 0x1c2c0048ed913e6 0xb3c45d8a1f049a 0x95c03b881282fb) (w 0x16c47a381d306e6 0x20e4367864d0eda 0xbbc3548969117a 0x1d4c17a82f703de)))) (q (q (q (w 0x138411781770eb6 0xb3c05a822902fa 0x7347078dac82fb 0xdcc41480ed1c7e) (w 0x1f0449d866f1162 0x2d4344862902fa 0x9dc7618243048a 0x17d412f828104fe)) (q (w 0x71c0df81c5059e 0xf642a0852f0bd6 0x65613289dc82fb 0xb3c00b817d1865) (w 0x4f40e38a190bd6 0x4f62f581c71432 0x3b2c76c80491549 0x29bc65285a50926))) (q (q (w 0x182422186db08e2 0x90c3148c331852 0x4f43468223190e 0x1e42f583fb038e) (w 0x2ea03cc5eb038e 0x32ec65940bb8a82 0xfbc65b413d800a 0x32c062846c82fb)) (q (w 0x3d8a0cdc41b0592 0x225c4448d0d06ce 0x136427b8beb09e6 0x22340cd84390c52) (w 0x14a42978ad50ae6 0x39e405441ef860e 0x112422588930f56 0x2cdc2b14213911a))))))) (q (q (q (q (q (q (w 0x18c02e80b10426 0x20cc1d683f3110a 0x7bc21b83fd0826 0xeac29783ff08d2) (w 0xf8429483df15aa 0xb2415082c3060e 0x2c644685730336 0x14fc5b78c6715a9)) (q (w 0xc1c27d84f307c6 0x10e20f7c40d0592 0x22340cd82c9094a 0x2fac24a80b08427) (w 0x886446830715aa 0xc0c054827d0341 0x1cc26b8adb005a 0x203c0b5816d01b2))) (q (q (w 0x15843a881410d86 0x109421b830b09b2 0x5142ad842b083e 0xf8c1108123026e) (w 0x22340cd82c3060e 0xb61fa852f0aba 0x15243ad8c5b15a1 0x7bc444802d0ac2)) (q (w 0x10ac407843709b2 0x66c18381450282 0x2c2016c52f111a 0x109c56780370b3e) (w 0x686183888d08da 0x20cc1b8813d0161 0xa841838ad50342 0xfd4446819b0592)))) (q (q (q (w 0x2c4091802c8163 0x14e440c402d8426 0xf945da88991126 0x2c6407855d0a3a) (w 0x22645e384850d19 0x5ac361870b0cce 0x3ec058888909f6 0x15cc1e884d701b2)) (q (w 0x101c20b88851122 0xb41d083a716de 0x10dc29481230926 0x2a0c4078d3b0fe2) (w 0x2e5c3d040b1860e 0x4f62948123162a 0xaac01680d90ae6 0xc1c541880f09b2))) (q (q (w 0x223405884f31112 0xa0c42b40b1886e 0xeb4442837110c2 0x203c05884d715b6) (w 0x48c24983ff1506 0xb82058c3070a52 0x224a0d0c02d060e 0x13544428bb5085a)) (q (w 0x15cc09e87a116de 0x22243a889930886 0x19c40b5800d0d86 0x36407d8103101e) (w 0x10dc26c80b10342 0x48c01680070556 0x3b52003c3070a52 0x1940038833090e))))) (q (q (q (q (w 0x1e18384930a52 0x16b4006c2830629 0xe744c38885075a 0x48c0cb8141101e) (w 0xc1c50c8ba307be 0x2b3444484490a5e 0x1364442888d000e 0x6cc5678d8a8163)) (q (w 0x39dc430413d828a 0xd9c38e83791102 0xffc0028c250212 0x161c09e83df0996) (w 0x20c44458573045a 0x258c224802d097a 0x10b43a88a330eb6 0x13644428acd1112))) (q (q (w 0x225c280846f07b2 0x2c41d08ad109fe 0x2c64468307000e 0x2c43f8854d1c61) (w 0x2c64498ed5000e 0x1fc411b81d91101 0x1364297813106da 0x22340038acd1112)) (q (w 0x2b442a48196827b 0x4f4407816b01b2 0x1d6c36683070246 0x223456688890ac2) (w 0x21fc003852f09b2 0x30e41a28898827b 0x2e743f887ab0a9a 0x3de20d0c52f165a)))) (q (q (q (w 0xdb411b888104be 0x2fac27b81a1101e 0xf7c56a80d907fe 0x21fc09e842708da) (w 0x1b344b18953060e 0x2b3444485610eb6 0x1c29784d9111a 0x134209ec0b1110a)) (q (w 0x5bc02987ab1872 0x3643e7816b173a 0x109c2368beb09ee 0x222c1ff85230832) (w 0x258c4a988831062 0x15843ad86bd0d9a 0x13644468acd1112 0x203c44280070a5e))) (q (q (w 0x2c6058813d06e6 0xf7c091800d02d9 0x4f41b9880f0162 0x22242b0875b0d9a) (w 0x14bc26c888d159a 0x3fc0d7400d800e 0x102c23681b301b2 0x1d6c366802d0a46)) (q (w 0x223456688890ac2 0x34003852f09b2 0x203a058c2ab00e6 0x2ccc0b681b30276) (w 0xaac05883df0246 0x254c016861300e6 0x22242b0875b0d9a 0x14bc26c888d159a)))))) (q (q (q (q (q (w 0x38c2006c00d000e 0xb42b983c51432 0x1c446800d07fa 0x363b78c26800f) (w 0x246a016cd4b11c1 0x70c058c85f0cce 0x4ee79881c9038e 0x33043ef811f093d)) (q (w 0x210c74e8e57124e 0x1604223888d0872 0x71c09d89071a0e 0x12cc14881c90386) (w 0x280c2978a230682 0xd8a08fc5850afe 0x288c501811f0a9a 0x70c05881c70392))) (q (q (w 0x39f2058c1c70392 0x47e0e484b31c2a 0x47a09dc52f16c9 0x2c41b483671b3e) (w 0x2c60e181c9038e 0x2ce458983c90755 0x47e058802f05be 0x27ba09eca4f0705)) (q (w 0x31c08882df0792 0x1eea0d0c0b1008a 0x1f0a0d7c8231dce 0x70e71886670632) (w 0x213449e80230f75 0x70c46188d51232 0x3b4c1948d910626 0xdc47694023816a)))) (q (q (q (w 0xfdc0da80238046 0x9ac1d5845f0db6 0x5c06c8c190792 0x110c59c81a1021a) (w 0xdc220851f05be 0x1140638111005e 0x3cdc4a441b58162 0x5c06c8022838f)) (q (w 0x41ea8c088047 0x2ce41e486db0046 0x110428f82df0886 0x31c088802f006e) (w 0x8e05881a1008a 0x1dc0e4c36b0169 0x206c3db81d982de 0x1b3406c81a10046))) (q (q (w 0x7643e042138eb6 0x130c10984e11052 0x1d6c3a886cd0e86 0x11400b81b50046) (w 0x3b2a0ecc0d908fa 0xd9c76c421386ce 0x882114c4e10443 0x76410982290aca)) (q (w 0xb7c22181a1002e 0x6d402280c70222 0xf2422f40238046 0x31c08882df0046) (w 0xd408f80b1008a 0x1140638111006e 0x74c1348e3e8047 0x70c44887bb125a))))) (q (q (q (q (w 0xc1c01140359d6a 0xafc151402382e6 0x3dd201bc0011da6 0x3482063c369000a) (w 0x3b4a088c0b117d6 0x2c41d5411f84a2 0x68605889b682e7 0x28620dac0b109ed)) (q (w 0x2c44f741c38162 0x84e05884f283b3 0x29ba110c0b11309 0x2c44cd42298162) (w 0x8fe0588ade846f 0x2faa121c0b110dd 0x2c460542458162 0x9a60588400849b))) (q (q (w 0x1022139c0b112a5 0x2c460c42778162 0x9fe0588ca884fb 0x108a140c0b10d5d) (w 0x2c454c42b38162 0xbbe0588c7685c3 0x34f217bc0b118ad 0x2c44f242ff8162)) (q (w 0xc5605886da8607 0x2b6218cc0b11745 0x2c423643258162 0xde60588f10868b) (w 0x11da1c7c0b10f39 0x2c47a743ab8162 0xf8e0588e7887c3 0x2b8a1f4c0b10929)))) (q (q (q (w 0x2c423843f38162 0x1006058896487f7 0x1d92204c0b119a1 0x2c4251441b8162) (w 0x1096058845e8847 0x2d8200fc0b1003d 0x2c411844478162 0x7ee05881fa8463)) (q (w 0x6e2036c0b100d9 0x2c405741b98162 0x8060588200815f 0x84215ec0b10579) (w 0x2c402142118162 0x117e05884be8087 0x317a051c0b10145 0x2c4085446d8162))) (q (q (w 0x7b605881ec8217 0x7ba0cdc0b10335 0x2c456641ef8162 0xa36070828c8163) (w 0x2eaa237c6290721 0xa3c08c4471943e 0x2f2147c411022e 0x8c785447786ce)) (q (w 0xdc407a44859766 0x28ec1688384892b 0x258c04288b504ae 0x20546dd87390d52) (w 0x1ec212bc3950726 0x97c132860d07f6 0xcf419a8bdf04ae 0xa042dc88b506e6))))))))) (q (q (q (q (q (q (q (q (w 0x412888dd00f2 0x125405a80f50cce 0x6a12bc477119a 0x16e45ef831505ee) (w 0x1e4140833d066a 0x199c000825111ba 0x233a12bc25701ea 0x91424242cb8596)) (q (w 0x235223bc5d305a3 0x61445a425784ae 0x1ec40bf87d505e6 0x10cc6dd807b102a) (w 0x164c3b48737072a 0xe4c1cc886703a6 0x22d20bfc25711a6 0x114c14288db05ea))) (q (q (w 0xc540b985c50c1a 0x233407381750bd2 0xb5414082eb02fe 0x94446e829100f2) (w 0x1dac38086670002 0x219c05e81d30b26 0x234c46a8573092a 0x39e1cc839304ae)) (q (w 0x23442a084a515f1 0x233424482ca82ff 0xe5c1ca839312a2 0x3640bf88db11ae) (w 0x27cc519874305ae 0xbd42d7829101ce 0x235c45a82670c92 0x9f418f417f81ce)))) (q (q (q (w 0x6fc2dd8453093e 0x67468f84010a92 0xb3c0bf88db0772 0x39c000833504a2) (w 0x17ec1dc8aec82ff 0xb542eb88db05d6 0x1c043bd899f1366 0x164c3b587630d52)) (q (w 0xe4c0bf88d303a6 0x235c45a82670732 0xa4433388dd01ce 0x3e0422940e78002) (w 0x8c41a785bd0992 0xd5c1aa8335088e 0x219c07388d482ff 0x3d41b880f506ce))) (q (q (w 0x2f414e800081cf 0x2f646a80e71106 0x352073c5450499 0x31d206ac165031e) (w 0x12c478740f588d6 0x37e4229416589a6 0x87c16b41858916 0xb84769419d8d46)) (q (w 0xf440d8814500ca 0xd1457f84d70192 0x22b2032c001060e 0x231444989410182) (w 0x8bc48640c19286 0x37da12bc52f0a82 0x2142c8c50982 0x13448640c98192))))) (q (q (q (q (w 0x136427f80b11282 0x2584686404d8a5e 0xa1214ec941121a 0xa742a1836b19ea) (w 0x20942978a3b016a 0x56c3f2894105f2 0xa6c26788eb075a 0x18a425a8173009a)) (q (w 0x3cc06287e5074a 0x2b541a280d901fe 0x324294852d07fe 0x28a4672404d87a6) (w 0x2cb207fc3d30192 0x243407f88011caa 0xf4c06485290a5e 0x20940768941115a))) (q (q (w 0x339207fc04d11fa 0xf4c06480ff0642 0x3a7451484c081ff 0x258c44988c50182) (w 0xdb44a0822f0eb6 0xf4c06485290a5e 0x13448680ff11fa 0x14a42a0815b1126)) (q (w 0x3e467283d30192 0x257c328404d86b6 0x7642b1890c8183 0x74c14640c98886) (w 0x3fe05e821c81f3 0x1a72001c0bd0005 0x2f429d41d9817a 0xa1605e839e843b)))) (q (q (q (w 0x1c8a14dc0bd0e3d 0x2f434a429d817a 0xb5605e8b188597 0x75211ac0bd0469) (w 0x2f46c341d5817a 0xdc605e8b4886af 0x384a1c9c0bd1b81 0x2f40974395817a)) (q (w 0x2de05e80b6825f 0x13aa1cbc0bd1f79 0x2f415c4399817a 0x7e605e81f88573) (w 0x1fa105c0bd0415 0x2f40fa407f817a 0x60e05e818283eb 0x77a124c0bd0491))) (q (q (w 0x2f416241df817a 0x2f605e828e858b 0xe92147cf390689 0xe7e314875b0bce) (w 0x7e44de805302d5 0x1d6c4b186cd0d7a 0x224c3f2856114fe 0x41c07d852f0222)) (q (w 0xd142948ad501b2 0x1341838851123a 0x4460b3843709b2 0x1d4408b81530ac1) (w 0x322436386c30d72 0x54e17980dd1bee 0x9d413c82c3123d 0x3a40388573016a)))))) (q (q (q (q (q (w 0xb843de8409083a 0x250c595854906ca 0x1b6447583ad07a2 0x6d40508adb09ae) (w 0x1f940fe830b01f6 0x48c09b880102a6 0xd9c46281670222 0x10dc26c82ab121a)) (q (w 0x1c6183836f1126 0x1c603883731049 0x6d426783ad0619 0x23ac1b988250212) (w 0x3641ff840b06de 0xa3c394852d15aa 0x13418380711e72 0xeb418688ea809b))) (q (q (w 0x2c41f984cf0826 0x134296852907fe 0x29fc0ce4071860e 0x41c36384fb1126) (w 0x3ce40b5843705a6 0xd9c46280710246 0x3ad2038c0d9009a 0x209408181390642)) (q (w 0x1c6026830700e2 0x12ec26b815703dd 0xc1c0268071051e 0xe4018843a809b) (w 0x1c600580c68073 0x33ba061c1670185 0x17d42f140c789c6 0x40e1e0814a81d3)))) (q (q (q (w 0x208c3dd82e71185 0x4e656283f28223 0xda0a9c5730335 0x1144aa800b07e6) (w 0x2e0a2840b0126 0x55e21e84250345 0x55e0ab83a7061d 0x70c0ab84810345)) (q (w 0x102c049895505c2 0x2c09a813f06d6 0x24c13f81451da6 0x102c13f400b8816) (w 0x2d4189881a8127 0x55e205852a826b 0x2c1f983030205 0xd40768e308207))) (q (q (w 0x364400b80b5006b 0x1142058ae903df 0x40c2a080870016 0x7f6049809102ae) (w 0x40c2a0808703dd 0x11400580930122 0x7f41f88a0902ae 0x150429f830307e6)) (q (w 0x8c09c410382ae 0x102c0ab81030a5a 0x4e620583de8207 0xc5c24783ad18f9) (w 0x3b4c76a8d2b0386 0x21c039800b016a 0x5c08180930122 0x11f429580450272))))) (q (q (q (q (w 0x68a0abc40b0a5a 0x244043854d06ce 0x102c29581030126 0x123c718410382ae) (w 0xd41d58157875a 0x5c049808700e6 0x14ac255847d0272 0x114205852d0206)) (q (w 0x27201ac00b016a 0x1cc005803502ae 0x4e402280170126 0x102c296852b08fa) (w 0x2440818d910206 0x66c349400b8126 0x15cc0058145008a 0x4fc0a28d2a806b))) (q (q (w 0x138476c40878016 0x56c765845f168a 0x5140918ed31daa 0x1145658017087a) (w 0x102c01a8441075a 0x2e043800b00be 0x2f201ac3070a51 0x1ac0cd405f85f2)) (q (w 0x240c7768310810f 0x24648187eb01c2 0x71a03dc07b0329 0x28cc3a8856502b6) (w 0x1ec0f240938aba 0x112c04881811196 0x3b412d407b9206 0x1ee481807b1056)))) (q (q (q (w 0x74675836f0125 0x2264481844b013e 0xddc44c401d80f6 0x1fa00ec01d00f6) (w 0x227a03dc0b504ce 0x66479740919dc6 0x35742b040938092 0x1c4c3a189d30986)) (q (w 0x54097409d8e16 0x560298119015a 0x262204fc44904b9 0xa1c640410389c2) (w 0x3cc0e186708273 0xc1c1fe84bb078a 0x6cc0d88434827f 0x65657f817282af))) (q (q (w 0x16820e3c023099d 0x66a0f7c203041a 0x7f62b9836906ce 0x4fa106c0fb15b5) (w 0xdc03881c30a02 0x3b4c07d80f3194e 0x6041b4800100ca 0x552038c36703fa)) (q (w 0x7cc18282b1055e 0x1b040768b3d05b6 0x2dd436386a30d8a 0x7ce2288f1482ab) (w 0xda0fec5391d91 0x130c23e8001179e 0x2cb436387450a5e 0xd9c455818d0ffe))))))) (q (q (q (q (q (q (w 0x224403888fb01da 0x96e0c0882306d2 0x1364270826b1275 0x14bc0fe893d04b6) (w 0x82a0fec07111f6 0xe740aa81f30e06 0xa441ea85290246 0x24640c687ff0002)) (q (w 0x2244076811306fa 0x7f40c0882306d2 0x138449d831b0cba 0x7ce26c807111f6) (w 0x1b343a18bc916e9 0x7cc2b0875b0ea2 0x224403888fb01da 0x7f40c0882306d2))) (q (q (w 0x74c75f800083e7 0xdac05a8dc70776 0x1c9c39f84830736 0x8405c82cb0006) (w 0x2dd426184c500a6 0x1b34380874316a6 0x21342b0875b0ea2 0x224403888fb01da)) (q (w 0x12bc0c0882306d2 0x48c0aa400383fa 0xa441ea870315aa 0x156c20780010416) (w 0x157448c818d0ffe 0x44c1b4889106fa 0x11ec0fe81811046 0x24ec18d865d096a)))) (q (q (q (w 0x136403888fb09c2 0x192001c1f30006 0xe7c0bb402181b2 0xe8c1f440718ac2) (w 0x2cfa021c2450086 0x2e606e82f9043e 0x2f20aac191035d 0xb642b285610032)) (q (w 0x1ae435187510232 0x13c417c86c70d86 0x213405c812d02aa 0x24ec1b580b51232) (w 0x208c06e87ff0716 0xc3f183691122 0x2e41b388aa8173 0x4205cc7ff02f6))) (q (q (w 0x116a008c11f0a9a 0xc1c2b980cb0282 0x23ec4118065068a 0x224406c80e101ba) (w 0x2f600187e306d2 0xfac20882851c21 0x2a1c32980d1019e 0x4642b28561141a)) (q (w 0x1aec4e9878d022e 0xa4416b86ff13e6 0x13c417c8001095e 0x24ec05c80bd0197) (w 0x224400187e30716 0x70a001c91906d2 0x2e6135849f0b76 0x2a2416d8291066d))))) (q (q (q (q (w 0x15343fd40bd83a6 0x3460ce8752819f 0xb642b0801900bd 0x1af438087510232) (w 0x2ea43a58743025a 0xfe200ccb27168a 0x53c2b0405f8886 0x1af43a88117002a)) (q (w 0x643a587430d9a 0xbe45938b45147a 0x661e483b6802b 0x1aec353870b03f1) (w 0x4660ec8b94822f 0x47e0d381a504b1 0x1c6038809b0ea1 0x26e22581031f41))) (q (q (w 0x35f2081ce3716a5 0x84a0a0c64501de 0x30f208ec4d9023a 0x3bc680414f8b72) (w 0x6b465c41558c8a 0x136424288a082ef 0x111429a856282f7 0x60e1cc81828303)) (q (w 0x6360c082fb0d42 0x8bc33a83710019 0x363ad87950a62 0x2dd2068c0d1070d) (w 0x1c3c3638e2d065e 0x61a0c8c2f5033a 0x674387418786ea 0x8bc45141f39c5a)))) (q (q (q (w 0x2e4420441f99162 0x2d40e180850922 0x7f618383751892 0x15347ee83650c15) (w 0x76c0a0420b860e 0x7e20a0c54d06f6 0x11f43a886710a5e 0x59c0b78b410d86)) (q (w 0x68c053860c83b7 0x16dc589817d0242 0x297a053c1c3096e 0x345c053867107aa) (w 0xb8c17282dd03b6 0x2140008295053e 0x7f405a8df31142 0x227c0b38ed306ea))) (q (q (w 0x1ce42258fae814f 0x97c7be8397022a 0x16e40a783ad015e 0x3bc2488155010a) (w 0x22941ba854d016a 0x3b4c451889f106a 0x3b6c79a40a7814e 0x59c183825d0243)) (q (w 0xdd403d4155913e 0x5546f983870eb6 0x228c05388ad0892 0x3b2c4528835113e) (w 0x388c248817280f7 0x77c0888a3f0a5e 0x4a41a1884d04be 0x51c337886b128e)))))) (q (q (q (q (q (w 0xdd405a80850166 0x29e6ce8ed302ce 0x97c2dc80af029d 0x1244077886b1b4a) (w 0x1ec053854d0c8a 0x3b4c1ba80b51b3a 0x6cc16440a79db2 0x153420a81e70362)) (q (w 0x237c09940af860e 0x1ec1ba80b51b3a 0x7a47ab407b814e 0x1514053c3c508d2) (w 0x31457780370386 0x446769800100ca 0x388c51f81230565 0x1eb4363827b16ea))) (q (q (w 0x3b404d819d1da6 0x21fc04681111be6 0x44603d8ecb113e 0x66c05783d10281) (w 0x3640948b3e8283 0x403281470522 0x1c17a81670282 0x3b40c841419da6)) (q (w 0x5566f98ed5029f 0x1ec76581110282 0x5061a28df28223 0x1ec0b3811106f5) (w 0x2bc09f41119db2 0x4fe26c81f10612 0x1943a980d90339 0x23443f813f085a)))) (q (q (q (w 0x37cc07680d0827f 0x2344568449027e 0x3b2c0b3889f10fe 0x7ca068c11100f6) (w 0xa4406c8b3f065e 0x1c17a800100ca 0x1ec76580d102aa 0x214203dced91da6)) (q (w 0x1ea068c1a504a6 0x2aac0e14111808a 0x329c01780c5007a 0x2c0cd80650752) (w 0x118c11b8f56805f 0x27ac1598bdf0782 0x7cc09180730682 0x37cc0768b3d19ee))) (q (q (w 0x2340008291005e 0x1ec0888ecb10fe 0x53c0178df2818b 0x3b2c0628ed50002) (w 0x316769811100f6 0x4fe1e084631ead 0x264c0d9844305bd 0x121426c812314a6)) (q (w 0x1c4117415581b2 0xb62038c0ed09c2 0x14bc0e685610df2 0x5542138035198a) (w 0x136417a8b2f01b2 0x66c2428007060e 0x44476a41918016 0x17dc3c68eb6834b))))) (q (q (q (q (w 0x2eac1c2838713e6 0x674148870f0ea6 0xbd40a788ad0002 0x6446f981a501da) (w 0x314765811100f6 0x1e8203dcf471db2 0x2d0441d831500e6 0x2c23e83d30792)) (q (w 0x12c19382e8818b 0x19c458683630202 0x2bc553868d09fa 0x1d340f38b6f0ada) (w 0xc1c1b28035162a 0x2c41f4404b8a82 0x2f2a058c53d0a7e 0x5f40b985190332))) (q (q (w 0x8a417f800105c6 0x150424881670096 0x293a080c07b06ea 0x44605a82670466) (w 0x2446a2806117dd 0x8ec2ea842e80c3 0x1840cc8115089a 0x22ac03f87390f06)) (q (w 0x21446f8267106a 0x3b2c6ce80b30266 0xdd46f980b50202 0x59c03d85410096) (w 0x12e0228f471da6 0x3b4c02580cd00f5 0x1ee1f084928097 0x1fea03fc4850162)))) (q (q (q (w 0x33a048c3211452 0x41c08240cf8a82 0xc8445181530203 0x22cc0918307068a) (w 0x14bc3a8822e8267 0xf545cc8a5f0e86 0x468a847f08fa 0x22a445981230ae6)) (q (w 0x37cc2708045113e 0x53e08280050266 0xffc5cc8a151b75 0x1534514852b08fa) (w 0xecc09184e1029e 0x4cc6f98045113e 0x22cc1ba80b51152 0x36ec1628738829f))) (q (q (w 0x1840cc83ff0f5a 0x53c45185410a56 0x48c0b38375016a 0xecc4598835114a) (w 0x4cc6f98045113e 0x18602588a91162 0x13842248bc30b59 0x1a2c1ea8528829f)) (q (w 0x403883410a5e 0x3b4270809d1c5a 0x1c406688a280e3 0x23443f8df31162) (w 0x22c4459813300c2 0xd12030c1230096 0x5a404e40718202 0x276091838314f2)))))))) (q (q (q (q (q (q (w 0x34542a683d50531 0x41400287ff0002 0x114094866f0246 0x64c7418114800b) (w 0x1476c87ff11d2 0x19bc1ba80b51d96 0x114199832f0252 0x14bc5408d50800b)) (q (w 0x1d9c6de8c408267 0x6ec3a385ab13b6 0x14ac23e83ff1732 0x1b7c0d581330a52) (w 0x7644c781890ec2 0x7c46f9801d05aa 0x48c08280710026 0xcbc095812d0cde))) (q (q (w 0x201c42e8935059e 0x760228ce70252 0x64c05a8e830f85 0x339c00e891306ea) (w 0x4a40028949100e 0x160228333065e 0x11447781871281 0x20041d9814e803b)) (q (w 0x4ce0b387fd19e6 0x28d422481691641 0x164c18081d6829f 0x276c3b383811b7a) (w 0x1d2c3a381ab12c6 0x7645cc87610dbe 0x2144497814d05aa 0x536095812d029e)))) (q (q (q (w 0x6dc05a826d0139 0x2ebc17e830106ea 0x238c41e85a703b2 0xffc0a688eb11ce) (w 0x1534514852b08fa 0x7c40098df30266 0x4a4091810500e2 0x1c6167812b025a)) (q (w 0x44204ec187125d 0x21ac014890d01be 0x2741ba80b511be 0x26460a402987fe) (w 0x23841ba85a7016a 0xa447588e70fee 0x33c183852b1be6 0x48c00e80710122))) (q (q (w 0xccc19781290cde 0x61c673401d808a 0x114002801d1286 0x1603084af0096) (w 0x2a7c06c80ed0281 0xa671787f1003b 0x1c62a68415006d 0x25240cb82f50039)) (q (w 0x2466b18386803b 0x1401480710039 0x1840948331065e 0x115c7a940058246) (w 0x268424b870e803b 0xd041ea868a8053 0xf1c555838e80c3 0x26619583910362))))) (q (q (q (q (w 0x27619581e70361 0x40404e85411145 0x33e2b98307020e 0x70c06fc3ad0811) (w 0x2140678aff09ae 0xc1c4588375016a 0x15040c98670819f 0x227c0f180ce820f)) (q (w 0x2c942c640cf808a 0x22ac2ee85d91372 0x2b244ed8faf0886 0x5b442b86c70d92) (w 0xecc1ba80b5010a 0x11444f80cf1be6 0x1c6c36b41119152 0x2b241c485d90356))) (q (q (w 0x4840b688570d8e 0x33c6f983b30222 0x59c45888a9113e 0x14bc06f40cf808a) (w 0x4042b08aff09ae 0x37e183810503e2 0x1eec06f81071db1 0x3b2c6ce886b04ca)) (q (w 0x59c0b686c30ea2 0xc1c1ba80b50cde 0x367206fc04503c6 0x11406f8101810a) (w 0xe0a06fc375016a 0x3b62082c841065a 0x149c0cc852f045e 0x2e641ff8ebd08fa)))) (q (q (q (w 0x36740498dbd19de 0x9943dd8ecb1df2 0x276c3858751020a 0x1b1c36486c30e8a) (w 0x19bc022804b02da 0x4046f98375016a 0x1141ba80b501be 0x12c2578005019e)) (q (w 0x2cf46f940459da6 0x3b540cd829105ea 0x1142b98ecb0002 0xc8a002c04b000a) (w 0x1162338cd90b9e 0x5ca002ced10009 0x245a025c1b51586 0x3d1a049c16b0246))) (q (q (w 0x18ec0b94005800a 0x1aa408f8396819f 0x406138838481bf 0x402082c1bd113d) (w 0x56c002410185e2 0xee41348d4c820f 0xffc6dd4111860e 0x4a62f583b48243)) (q (w 0x3b4a095c5bb02e5 0x4ce1b4812d819a 0x10e18383e70085 0x36407680651be5) (w 0x19bc0018ed88283 0xa2471181c28007 0x3b4c08a80af0ce2 0x3ec07988ad0896)))))) (q (q (q (q (w 0xc1c032809f04ba 0x319411a40af82ce 0x110c0828499001a 0x130c21684110f5a) (w 0x22840fc809b070e 0xbe43e880af1be6 0x22c4451819d0a62 0x1d143a88003114a)) (q (w 0x1b1c36186cd12d2 0xdac05a8dc7010a 0x50425781330b0e 0xda476a815b1b3a) (w 0x26e0d98176801b 0xa057c3691da9 0x2ac15140f38aba 0x20409780010022))) (q (q (w 0xda45a98b7500a6 0x872008c149106a 0x12641ed84111da2 0x33c426281f9070e) (w 0x1b1c36187450ea2 0x37cc07681490022 0x4645888a50aba 0x1eb476984050565)) (q (w 0x1cc03b8123080e 0x3b45a98b750126 0x14bc5e780008127 0x33c40fc81db08fa) (w 0xb043a2875100e6 0x157407686c70d86 0x5ec00880930157 0x15741b580b501e6)))) (w 0x3b640578df3001a 0x938266 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,178),(1,123158255845435),(2,136352328269855),(3,14429896758),(4,1458263),(5,1695883),(6,1040444776573779999),(7,1013428126544494616),(8,337595668749423816908571825268410034806815),(10,164713282907293163062530234141672109973526),(11,14362787926),(12,16711958741),(13,8892375605649107108009),(14,4169432588350281678865),(15,1040456322922045590),(16,15503908887),(17,14161666199),(18,8154402232967904018479),(19,72846340893923491622494343),(20,2454451367926602249264053113708582),(21,11946360919),(22,8265105228602035347534),(23,626470506182398350292367622323),(25,1139545409993547963),(26,14765711514),(27,120958762795154),(28,936862535503896711),(30,9335151500564605853842),(31,4612194978515957284881),(33,136904701649111),(34,76171477306276167078764686),(36,1008923976758403161),(37,7933054828629254676630),(38,131955825270896),(39,34155991763778153507987503),(40,1139531664017686696),(42,747805852612901954708832616486),(43,36574175471421784959868953),(44,1139547611030061237),(47,124528251295934271858417689),(48,1139531666165227581),(50,15503909014),(51,849264348114804446113095409689),(52,23878314304442856693293078),(53,124259243876499),(54,9335174021863827734696),(55,111611974123661),(56,139100704653469),(58,9335151504415446753448),(60,139104395567159),(61,1013430877001801935),(63,127008694264015),(65,16980287666),(67,124259243835539),(68,9150449851754554531870),(70,9150449853955188408377),(71,102265252945936),(72,871582330806962871306946273334),(73,9150625509734557892639),(74,139104932995245),(75,139104932700348),(76,344406966280489292627176345437597405921418),(77,8523364149782950002822),(78,1017934476158845062),(79,7748141471047520346126),(80,9150666030035837517881),(81,1139547610426384600),(83,626470506182398353042153373878),(85,390685367492026037250210036255319411580959),(86,86448526675474818955157523),(88,127008694313175),(89,1523813),(90,1425454),(91,34456525915544701768908806),(92,139104932913368),(93,139104932864173),(94,7261870192064704909931283600498710),(95,116560246309013),(96,1400686012351053880),(97,68008977255345157205909527),(98,40047679132112299780636741477941370902),(99,31133418915283602346598425),(100,106394327518120781819019356),(101,36573695829036676816248854),(102,139103321931958),(103,1139547611365736648),(104,11142914320168420458531),(105,73752592536779443454320793),(106,4969747492410194540301355496652940),(109,113647623771502378138214455),(111,130869909614858717284786190),(113,554652149332885408491537424398),(115,9335174029559939563720),(116,111230473428312291529064495),(119,139102986346653),(120,9298276030116445962375),(122,1085485721588998279),(124,93696215596118192817561625),(126,1932110767105736791),(127,264949393471234821048244518918),(128,1441214007528054825),(129,3209985700643714883598),(131,12886425631),(133,1139543211977146583),(134,963870386419859607),(135,626464155262989642046305091622),(136,1139547611097391310),(138,12483428368),(139,583992998906572183929797398953037060554762),(140,2028401908288117789427740214116358),(142,5132046384832892379190314190512184),(143,166029410197518),(144,12323339315397743992863),(147,138551350878272),(148,76473450488722002629951542),(149,1121524415823773900),(150,15101018294),(153,15101075642),(154,4868347825001033473649064211644503),(156,1085494517749325969),(157,1585388572453380175),(158,11806997166751857778748),(159,8892371093803075444918),(161,26297162157928486757777430),(163,12483526684),(165,7674777888649368551563),(168,309521583406471141107037642808),(170,4685798708208771885050417776435231),(171,9298276004823047422086),(172,34155733428288628411514894),(173,2039994),(174,34155733468823776118898735),(175,12618550275370731888671),(176,846820507706706249576388157522),(177,1085481323139833991),(178,74961665952865759953879190),(184,103366957998188231465033759),(185,14228750536),(186,139103389262011),(189,74961924220789191112073274),(190,127008157278374),(191,9335174024612271333563),(192,1585335794821357645),(193,1010265462141132823406800633881),(194,76473745578097979281449112),(198,479138343840596640478417246265181223534617),(202,968390482211733654),(205,124259243868342),(206,231450956193814),(208,8892366588004559020166),(212,247723820377620494),(214,91819019944070),(215,10552249258074939187222),(217,124804368777350),(218,119311441690777),(219,14905419600110310195234),(220,1085495068377948360),(224,139104932872402),(225,16980353224),(227,972895730905170071),(228,1581102),(229,139104328884437),(234,255045873156951779398740230154),(238,8523418197380484743327),(242,1302574),(243,14765670539),(244,76473450461719648668385468),(245,1035927981531660455),(246,1121523315641082013),(247,127006882013353),(249,4464404832802597953558),(250,6510901100099409209559073666826257),(251,86743637538542289527496718),(252,106394622720056504598847546),(253,75264524637605817443016904),(255,299615645461887276137289482254),(256,1040448076047851662),(261,9335137987018555261085),(262,968389382498361479),(264,69823804979453883109982376),(266,544749839051600474697813344396),(267,7626800098753644282063944331755574),(269,139104932790441),(270,37480390175749196260900892),(271,51),(272,9150666051479267770566),(273,1139543211641364653),(274,124528251687765581784162329),(275,36573585072016539659739153),(278,113262248255635),(279,1585333595798208599),(280,1139547609419382956),(283,977397681265098894),(284,500915584819723041118006952914951292125218),(286,13577312604387119996975),(287,136904298930380),(288,139102651064474),(289,9298280541962209190092),(290,136903762043084),(291,1121528813870252205),(292,123323420558933362234490909),(293,1135039612819579088),(294,9335174029560409325768),(296,1532085),(297,11142342363015744405542),(298,103367622153040725921095702),(299,106394807259574079132139607),(302,7748069404107633582094),(308,139104932798679),(309,139104932823256),(311,139104395829436),(313,14832836817),(315,1139547611097358536),(318,136903761952921),(320,98968060395688),(321,7600878300365559554063),(326,11437526309087280939033),(329,7932964726946336424000),(331,1585388572990251095),(333,1824012830304206920),(334,1837523629186318408),(336,12550824083),(337,837769598330101906),(338,9335169526511208890573),(339,4464404832802530803750),(341,14429577351),(342,475423984420481293670821388302),(345,139101912760474),(346,75264524664630714949877934),(348,2454453846526653377813211638865942),(349,837756952133451792),(350,9335174019114646208696),(351,139102986346675),(352,86748065148960638346387478),(353,15168364725),(354,130869909614858166656557073),(355,8744679977246288764950),(356,15168364722),(358,1080969473349263407),(360,1121523315238363340),(361,123709487784071),(367,114363102060679),(368,139102315430088),(375,139102315413658),(379,9335092949373081411738),(387,1761491),(389,136903627317383),(394,132505379938511),(396,121510599155912),(398,7674737334260475486223),(402,139102785249468),(412,8560329705972183736494),(415,75264118786712700272099528),(418,14429667478),(420,1012731670813146649329471389730),(423,139104932741298),(424,511841506800300719987525046715560516452374),(425,102816350814342),(427,15089589791726120427526),(429,1532051),(430,16913006656),(431,15436062822),(432,1540350375411466262),(444,8523373161384681005198),(447,1117024664419123305),(451,1585333595798167632),(454,14765211731),(455,76473708761179823500034248),(456,16376414418),(457,411077715827796721407849408258558233034758),(458,14942074387581001416719),(466,16376283314),(468,16443531443),(471,15235440819),(474,819754099772031030),(476,16980582645),(477,12027736546106405347334),(478,34154552733074675485499430),(483,16980549845),(484,1745107),(490,16443400371),(491,8486479672687237652682),(494,16712114389),(495,14430060698),(496,1013429227600077003),(497,1085466478256726161),(498,139104932954332),(499,136904298913997),(500,1040450275608527052),(502,139103389278421),(505,15101305032),(506,15168413909),(509,132505379938449),(510,14497276102),(514,1040445326866129038),(518,15168381141),(522,14765236371),(525,1139522869333844115),(528,136904365793461),(529,1139547608614109337),(530,116562259992721),(531,15638126746),(533,8338770594511855861814),(536,139104932872370),(540,16376414423),(551,139104932954300),(553,139104932921528),(556,136903292051637),(558,76473745654660274002067614),(559,139103322120399),(560,968389930576674995),(566,8892344074404670046384),(567,15168323701),(568,51512615428902368443526764086327394335),(569,1585320400987488281),(570,139104932823228),(571,1121528813870309583),(573,139104932790456),(578,127008090284239),(579,14765482131),(582,139102651064498),(585,14765711562),(590,9335174018565024432280),(591,139104932921560),(592,9335174030110165205192),(594,134704939884723),(595,1121528813870391469),(599,115),(604,96723363809152957745594416),(613,118211325673610),(614,61146921975065661993044060364001869858),(651,1117015867454570648),(687,113804889874447),(691,9335174030106943537182),(697,1884387),(742,1135039612819472587),(749,8265136759850902552728),(803,1135043461982617780),(848,15089887040847405711394),(849,3449143),(850,34156139337725794375401519),(851,3514655),(860,3449113),(865,3383583),(870,3547423),(881,11031603344631304355874),(884,3481903),(886,113643491678320666228826199),(896,3547447),(899,2515266397298923014271456770277404),(900,711649014735487006),(923,3514703),(929,3383639),(930,3449175),(932,3514711),(939,3023201),(956,2398324455051618361358),(958,1044962122311327951),(965,1035945575999725773),(968,1819518576525467666),(971,1441187618846343197),(972,4169450593402942357552),(976,1040445877024571527),(980,4169432588351825109009),(1012,1117015867252736089),(1030,1139543211977146575),(1047,936862535436583047),(1053,864771402066083904),(1055,9335174016365330169934),(1067,2914918868503522131982),(1082,4612122915974116933661),(1083,1116992773347090489),(1084,2515308503280075497716417898545186),(1104,9150593984536695742522),(1138,9150512907648506642489),(1146,65289410679054060817121415),(1152,4464404830053416173606),(1163,7453178213453494149142),(1196,11437274089914821189654),(1198,9150621011627119288416),(1201,3547457),(1203,2398328957551734112270),(1204,3449209),(1205,36573843430029008950460454),(1206,36574286196931570010882095),(1210,3383599),(1216,34155733486838173420216342),(1224,4464634531777360625712),(1225,3579064711049407315990),(1230,2398328957002448101393),(1231,11142297321521979711530),(1232,1441214007528063023),(1236,1585329197751664657),(1241,11437526296992653131814),(1244,1771099123350428139534),(1250,1771099121151404851214),(1253,2398346971950243561486),(1257,3514721),(1259,176478126571600),(1261,3481935),(1264,86322065752122),(1265,138548264124550),(1267,1040449725382910154),(1269,139102114128026),(1273,3383607),(1274,36574286156372784414244886),(1275,4464634531777360658488),(1277,11843201539279130247199),(1278,2398324453952576544793),(1280,23878351220449002249248790),(1282,2810143),(1284,1135039612819472588),(1285,2547999),(1288,26599578080273431238426646),(1293,9150593984536427307062),(1295,9150593972441799458873),(1300,139102315061402),(1309,2914918868504595914774),(1311,1139543210634641553),(1317,1134992875118403645),(1318,2398328957551734079502),(1325,132505715417264),(1326,3481969),(1327,76473561092630749182853276),(1328,1035929631336022183),(1332,113812742193233),(1337,6862832853051513225232),(1339,1116998267818156087),(1350,111611974221965),(1351,11806461178466844139537),(1358,34154552728568326877552662),(1359,2398346976349900914710),(1373,297137347494716231541116469282),(1380,3449191),(1386,14094540954),(1389,968389382498336903),(1397,1441214007528095791),(1404,139104597319868),(1407,118211594494102),(1408,2398328961401300058134),(1409,6715263390866586460175),(1412,3247018815222519644182),(1414,6973675491067398676618),(1418,120960373604556),(1419,2066283061724846407694),(1421,75264524642103368145567896),(1431,1040449725517127830),(1432,62871780463815627778539664),(1434,1121523315305160857),(1436,113813212414094),(1438,3209985700644520189978),(1439,2066283061724846440470),(1445,6715326495144419672203),(1449,1288077325875011598),(1450,1139544862318362829),(1451,26296534923594534450774047),(1455,1085491219147604103),(1463,15906521293),(1464,16913121358),(1466,1288077325875011610),(1471,9335174030110903435433),(1474,1121530463808970968),(1488,115462278439051),(1493,11437373169657520209951),(1495,4464580488581832212536),(1500,72846488431799447537066040),(1506,1139531665762771132),(1519,139102516641946),(1520,1139544860908806301),(1522,12618009843415447429145),(1529,103674724075314193145274424),(1540,1139544862251253964),(1545,7637771781922016583734),(1549,118211594018951),(1569,1135039612752437449),(1577,127008761258150),(1578,1139540462862295195),(1582,139103322177744),(1596,1531950),(1600,1085494517749383337),(1609,571996609764109550677863374870),(1626,67707557569739948162424879),(1628,1040455773166624934),(1633,16913268832),(1638,127008760782983),(1639,139101778206877),(1642,8486511180284925698087),(1645,1121528813870399654),(1647,1040450824827379878),(1649,1121514518809747640),(1652,927828394320977935),(1656,12617969311018801094687),(1659,3209985700644520189966),(1662,7600923336362504347663),(1665,810742502202261534),(1674,115462546604170),(1680,65289927304997658451706002),(1683,76171514199764864320585902),(1685,12483543070),(1691,1121528812326559913),(1693,120960373448861),(1700,1117024664621293736),(1708,238046347968526),(1713,8855364996965891448886),(1715,1008925627905581208),(1722,74962256293718157952106630),(1725,124808127209626),(1732,120959836577949),(1736,16912728094),(1741,8486430115490425069607),(1749,75264524642109965081100456),(1750,9150620988537844391975),(1759,11437373169657520111647),(1763,1288072927291629590),(1764,2398328957001978265617),(1766,65289927304997659861041304),(1767,9150688561780017922200),(1772,114363102445583),(1774,1040445877024596103),(1778,1121530463808970936),(1779,1121530462734844057),(1780,72846304049984285953097870),(1785,14362820694),(1803,963870386419859479),(1806,1771099123350428106766),(1807,8486466157489234174016),(1809,1085494517279621265),(1813,16913465464),(1816,16912924726),(1817,4612231005115496538168),(1820,1085494517682217105),(1828,62871559003796005113151628),(1832,1121528813870096557),(1835,3210026235790281293849),(1836,75264635291046463315312792),(1838,1121528812259319953),(1840,16912678936),(1841,26297051414413649717354527),(1849,1139543210835968173),(1865,34156139337732942140547119),(1867,1441187618644992029),(1870,36573585126071831024336951),(1878,1085481323140030609),(1882,16913399920),(1885,1121530463137374361),(1886,12483493912),(1893,16644522104),(1894,106691651544554202632413198),(1897,2064570),(1898,12483739702),(1900,15033909344),(1911,106394622792125097779667036),(1915,16107651184),(1916,15436562534),(1920,34155733468823774910734358),(1927,74961665925842512922214550),(1929,9298023790046486437952),(1945,8486466127797655748697),(1953,11806479219254303776797),(1954,1139544860908814445),(1955,12886425664),(1958,13577312604388730609711),(1969,1116998272919207993),(1971,968372336846889098),(1976,2066283055127776673814),(1980,11807033199947460124720),(1985,10551893424772149927961),(1987,8855473083357954695207),(1994,9187564042676491460815),(1996,569517102317950776764696772622),(1997,4178567610929197779327296697917471),(2001,1040449725382910157),(2015,86749762600709384632279065),(2016,139098758266963),(2021,1860035030454681622),(2024,9335137963375833579550),(2026,1135030809477185552),(2030,9335137999114122969294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568070 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xde43ad80731ab1 0xd429784b10ac2 0x121426c800b02aa 0x2be1838b2f01b2) (w 0x24c0cd807f1db2 0x360ad800d06d2 0xb6c16c82a9016d 0x14e02981d30102)) (q (w 0xefc0da81c70095 0x14c0b7404b82e6 0x24e366870102d6 0x13141c3855f02dd) (w 0x443a5875b0156 0x22a41b580b50126 0x56c45088b11146 0x12bc0cd8df301da))) (q (q (w 0xc43f800d0ae6 0x24c0e4401186d2 0x4444f82550e96 0x56c45888a31152) (w 0x12bc0cd8df301da 0xc43f800d0ae6 0x124a001c13306d2 0x367d18407083e)) (q (w 0x3bba008c44308e5 0x77407b8b150a5e 0x66c1838573003e 0xc1b68d2a803f) (w 0x15b42e0824a8007 0x2ae2338f9503f6 0x7aa05ac1b31ae9 0x93c14540b7849e)))) (q (q (q (w 0x4161278a6081e7 0x36aa097c24f1661 0x93c6934133849e 0x52e127814a8283) (w 0x8420a6c24f0569 0x93c19c414f849e 0x4f6127813c82a7 0x197209ac24f0269)) (q (w 0x4fa067c5bb019e 0x121400b41559886 0x226a0b3c4d909c6 0xc167808d0052) (w 0xa60e988b10b4e 0x33e13e80cf0cc1 0x932073c3a301cd 0x20420b4c1c313d6))) (q (q (w 0xc0ad800503ca 0x2c3a9801e82ef 0x19406c8f67033a 0x7e0ad8001059e) (w 0x3af2066c2cf0199 0x228407089a90576 0x7c0ce89d3002e 0x2684454870f0e26)) (q (w 0x1404680291022 0x226c4568177059e 0xf92014c8a30006 0x1c4c2f089d30276) (w 0x3a4a046caeb0d4a 0x11d4227852f0bc2 0xa2046c08d0682 0xa676980cd02b6))))) (q (q (q (q (w 0x2ebc1a18179028d 0x66c00e80490f76 0x19bc69582f506fe 0x3d1c7658ed91dee) (w 0x1401482cf0ae6 0x714037401d8006 0x10540bc82150546 0x3862a68131199e)) (q (w 0x274c75e89a9011d 0x1e5c1a187131cae 0x19bc77b80e10ffe 0x5c00082910052) (w 0xc7a382f5003e 0xbd400f8049059e 0x3d1c7658ed91a56 0x760018005003a))) (q (q (w 0x121200fc003020d 0x56c00e40298a06 0x20940468816803b 0x3b4a047c8131036) (w 0xf24069401d803a 0x8041ee85470a12 0x3860018f4681a7 0x7676980cd0039)) (q (w 0x33600180051a55 0xb3c038410783ca 0x1bfc29780fc80e3 0x5c02489b3021e) (w 0x15cc77c819b03a6 0x3b6408380e1059e 0x297a07ec0010522 0x3a74314852f057e)))) (q (q (q (w 0x38417a800313ee 0x10140e180508263 0x1e408a8a731c72 0x146214801d0002) (w 0x14cc29b84550535 0x73c1178387036e 0x994389890113a6 0xd2c1a38051151e)) (q (w 0xbc0bd80170262 0x3840018005003a 0xa440598ed9020e 0x3f403881470002) (w 0x3af2001c835059e 0x19406c80f70196 0x1c40a380b3019a 0x106c0e18036800b))) (q (q (w 0xb3c00e826f1c46 0x14bc4e981f8805f 0xf8c1c282bf0e26 0x38400e802f04be) (w 0x7d200ec001019a 0x2a3c132844b044e 0xc44f801d022a 0x2cc07082f5020e)) (q (w 0x5c0988341028e 0x3f40028049059e 0xd0c0008ed900e2 0x1400b80490262) (w 0x3b64038814701fa 0x3b2c07082cf0002 0x267a001c2cf025a 0x2c6a002c21904c2)))))) (q (q (q (q (q (w 0x2dfc10280cf048a 0x53409981530bd2 0x44200ec5b50b3a 0x56c001402f88ee) (w 0x12a40dc84a08007 0xa440e6834f02fa 0xbac24f8bab1b7e 0xbc00b85b508a6)) (q (w 0x6e45aa402f859e 0xc76940378742 0xc543c582428007 0x6cc0d68cda8093) (w 0x1c61d380e680a3 0x3ca001c0031da9 0x7c69540b3814a 0x159a001c00306ee))) (q (q (w 0x6040c1401f8176 0x91c72883248177 0x3362da8567093e 0xa067c3290005) (w 0xd5400140e186ce 0x3ce1a9800281cf 0xa07bc1450005 0xcec00140fd826e)) (q (w 0x4561ac8002820f 0xa096c36f0005 0xdcc001413198f2 0x4de19e80028267) (w 0xa09dc3350005 0x33c4f041458542 0x53662a8002828f 0xa0a9c1750005)))) (q (q (q (w 0x1084001415b9742 0x5de215800282eb 0x1520bccd3b0005 0x11640014055819e) (w 0x5f6243800282f7 0xa0c0c0cf0e0d 0x8b400141839b12 0x6262528002830f)) (q (w 0xa0c8c0cf06a1 0x33c03340338066 0x64e128800280cf 0xa03ac0750005) (w 0x2f84001406b80d6 0x66e1118002832f 0xa061c0c30005 0x5fc00141a586b6))) (q (q (w 0xe026800282ff 0x24a026c0cf00a5 0x14bc0c14053819e 0xbd4465409387fe) (w 0x3c40ab40cf8cce 0x21e18380870586 0x6540e18bc505c1 0x148423a40f195fe)) (q (w 0xfd40f34157820e 0x10e418380870c8e 0x5c447740878586 0x286c27088291266) (w 0x2c520b0c01702c2 0x2be434683d516de 0x150407b80fd161a 0x33e0678a7682e3))))) (q (q (q (q (w 0x60e1838ce3067d 0x55e21881570381 0x2ae0558f951019 0xb240c1811b1b99) (w 0x46e27d8307068a 0x22220c1c2171125 0x27ec1c0419588e2 0x6b606c8b168357)) (q (w 0x12e20d8c2f50205 0x1b0c52e870b0bfe 0x5840ca41b38d92 0x6d600b86a30e8a) (w 0x33f470f82ad1025 0x1b8c02a41b7802e 0x11ac21f40558456 0x2f426341b980e6))) (q (q (w 0x94c02a8aea817b 0x20e202ac2670202 0x302068c1a701a2 0x30614684e705f2) (w 0x32e43be8207029d 0x69e17e8e96829f 0x1620ddc0df0eb5 0x6341a4405981ce)) (q (w 0x2ee05d826104c6 0x39e6e38a0504a9 0x15e42bd8f4d1239 0x6f66a487a0831b) (w 0x76098801d0281 0x5066cd89590fad 0x1f3a05ec3b30179 0x2c5c7cc8889018e)))) (q (q (q (w 0x1f5c1798884838b 0x99c0ce8892838f 0x2146e38a4d0d8e 0x2ec49a41c98262) (w 0x33540e987e1122a 0x1c2c0428a4d1402 0x73e6e386c30ea2 0x22243e780bb1131)) (q (w 0x1d4408f81cf1116 0x1b2436186e90e16 0x2ee0428a4d1b8e 0x4c417980bd0fc1) (w 0x47e56487450d46 0x22243e780c7111d 0x4c46e386c7023e 0x34841348f62818f))) (q (q (w 0x694148846105ae 0x37408fc0010326 0x204c7c186c70d46 0x4c43e988b71102) (w 0x75e0c4803c839f 0x158400481a50a5e 0x22ec0e7801709c6 0x204c7c186c30ea2)) (q (w 0x4c43e988b71102 0x38a0e7c8c3024e 0x4440018267011a 0x1a071c131010a) (w 0x40328291035a 0x2140718f63035b 0x87c54e41d98262 0xf8c10587f683b7))))))) (q (q (q (q (q (q (w 0x23bc00081930196 0x1ecc0ed88eb0222 0x22140e380dd1b92 0x76447188e10fae) (w 0x268444941d98262 0x1d403641dd9756 0xee40c28e5900db 0x32041a0832480eb)) (q (w 0xe040ee8b7f0412 0x4c403a82eb063e 0x17c44b4185802e 0x7245d585650f9e) (w 0x6147b187e9032a 0xa44351870b0ea2 0x240c986c70d86 0x17e00b81311b8e))) (q (q (w 0x28fc71181370565 0x64c3d988eb07c6 0x71c6e481db0012 0x385c02f87d7110a) (w 0x73c09881d9002e 0x398417981ac80bf 0x2dc409880851c62 0x132c0c38b4a830b)) (q (w 0x6140e74187868a 0xa443bc418580be 0x21471880091cc2 0x5c0cac13116e2) (w 0x17e0e7805f030a 0x4c46e38a0b023d 0x3641838f0e823f 0x17c2b983ed023e)))) (q (q (q (w 0x38e00381cf01c6 0x3747b88123030d 0x1f5c4428d9b038e 0x17c0e7813101c6) (w 0x2ec1798e6081c7 0x2ec06e8e608177 0x38c5b88e310262 0x71205dc05f039e)) (q (w 0x21406380090522 0x31e70b80170262 0x1bfc4f9807d022d 0x71c01681410206) (w 0x20f43eb88851b36 0x5c70b80c711c6 0x73c098805f0176 0x409b8186805b))) (q (q (w 0x4dc7e08be480bf 0x32c00480670fda 0x209433980791fa2 0x5c70b81db1b22) (w 0x1f1c40d880f00be 0x12bc0e7802d103a 0x30c08f402d8262 0xb444088b700bf)) (q (w 0x17e02f800680fb 0x11e4477811d0215 0x76c3d980030222 0x22140e380c31b92) (w 0xb4007813100be 0x87c3bc405f80fa 0xd747188b71010a 0x17c016800f0262))))) (q (q (q (q (w 0x11f40af849c801f 0x1d1458b85291ec6 0x1b1c148854102e2 0x33f41ae8f830012) (w 0x4c444088b70fa6 0x3c70b8017005a 0x1364163823e80bf 0x21dc2a0847b07ca)) (q (w 0xa440428b1705d6 0x127203ec1310012 0x14a444b847d06c2 0x1f3c2a081711f7e) (w 0x24363874500fa 0x1f60ca81311b8e 0x5c454f80610a51 0x71c00482910a82))) (q (q (w 0x17c0ca807d110a 0x3c70b8017005a 0x40b88186801f 0x15040c48af880bf) (w 0xbcc0f983410012 0x76c412801f1052 0x4c402f80171c2e 0x204c6c8880f0f8e)) (q (w 0x4cc096802d001e 0xb5c1758074801f 0x199c38082911196 0x11cc3ad80090326) (w 0x7e46187d31176 0x15045aa823f04d5 0x840ed402d8772 0x8609887db1112)))) (q (q (q (w 0xb7a02fc0b10069 0x594690810904e6 0x4b41d483af0d16 0x15c4644061828a) (w 0x1f4c44088c51182 0x2b41ca879080af 0x1f84261849b149a 0x74c79989911042)) (q (w 0x60c16b82d91b5a 0x1d0c4b486b901a2 0x1c3c361897513e6 0x385c13389a10e16) (w 0x1f600b8f6300ae 0x25a056c13b0919 0x22ea058c2d102fe 0x26a05dc813015e))) (q (q (w 0x52c21f817d0556 0x15942b084430a5e 0x2684010871313a6 0x4c40a780030176) (w 0x3d8c24284d90796 0x1fc010c00f025a 0x25a04dc00f0162 0xee421c40978276)) (q (w 0x194a058c09b0ae6 0x14c2d384f10f2a 0x22ec46088c901ba 0x4c440987d31102) (w 0x30e257812d1ec6 0x27cc78780d905ad 0x1c2c1488007060e 0x4c406189a10002)))))) (q (q (q (q (q (w 0x3732061c12d1ec6 0x4183854100f6 0x15cc1f680b10186 0x3c09680030136) (w 0x4b405d814e80f7 0x204dc131001e 0x2bc3db80f501e6 0x4c4096814f1b92)) (q (w 0xc1c59780d90016 0xd0403080008163 0x53c058882903e6 0x4b400384770262) (w 0x1861838b2f01b2 0x2b618a80ad0649 0x11dc7b180610135 0xf84007807b025a))) (q (q (w 0x3c24280ad13ce 0x9a422e406180f6 0x26460d80f28137 0x26c00583070592) (w 0x15cc1f6806b062a 0x186007807b00c2 0x337c6b385db0499 0x1d418f82050436)) (q (w 0x1ee02c800f025a 0x28c11f80970055 0x18400b864900f6 0x3f4514402b825a) (w 0x32c67887f508fa 0x220445d88c900ce 0x4b440988bd0fa6 0x2684064407b8ce6)))) (q (q (q (w 0x1c2c21f852f0a8a 0x27cc039852913a6 0x2c5c1e781230dfe 0x3cc1d78b3f05ae) (w 0x2c09880090522 0x222415c88968133 0x4c444587cf1126 0x76c412409b895e)) (q (w 0x16fc6a440a38f8e 0x33342cd8221087e 0x2c04c80f3079e 0x26c05180998012) (w 0x385c00b87e900f6 0x1840158f630262 0x1ee257800f025a 0x10fc0be80310169))) (q (q (w 0x14641e08cdf0296 0x117c0e5854118ba 0x3c098802b00f6 0x245c09a402b80c2) (w 0x86c01d84d90116 0x147c082831f041e 0xf0c6048541057a 0x55c07989eb02d2)) (q (w 0xee421881c10016 0x385c00b813100b2 0x4b40158573021a 0x21e2018c061001e) (w 0x98c678849b056e 0x139c03380c104c2 0x25047c389fd0356 0x224c3f2891d10a2))))) (q (q (q (q (w 0x3d8c02b807d104a 0x19cc098802b0062 0x12bc0968061002e 0xa042218d368057) (w 0x3141a7817b003e 0xb409680171102 0x3c04a83b91bca 0xd045ef8236803f)) (q (w 0xe040398123075a 0x1c2c0b7816b098a 0x1bfc4f986a70e92 0x64c18f403189b2) (w 0xc401787ab1cba 0xee46f282eb025a 0x4c400b801f1b92 0xbac26c800f025a))) (q (q (w 0x117406683b91bca 0xac09680611c2e 0x4dc041401f801e 0x27aa017c1730566) (w 0x70c01785e9029a 0xac28b813f005f 0x3c0968061003e 0x8dc0f780b28063)) (q (w 0x15e1d183c114b6 0x12a4345813b0749 0x66c02b85191b9e 0xc422f854118ba) (w 0x3c0308131003e 0xc5469b401f8056 0x5d42068075063e 0x3c096845d005a)))) (q (q (q (w 0x7c2b9802b00c2 0xeb46ec8102805b 0x2304464801503a6 0x22f43e988811176) (w 0x567b188131072 0xa0407985c5004d 0x9e03c80090326 0x2ee475681930251)) (q (w 0x372401388970f56 0x9e005812d0262 0x20a411289f301f1 0x9c3e3880f1042) (w 0x54c18a838f002a 0x4c40158e17002e 0x4b47b1801f0ae6 0x18428b87e9001e))) (q (q (w 0x1d6c14b4015805a 0x3540cb4027821e 0x1bc08a80fd01de 0xfbc21f80a5033e) (w 0x14640cd846d02fa 0x20340a9854107ae 0x117c152857300c2 0xb400f800f002a)) (q (w 0x3416840158056 0x76c75a400d801e 0x4aa00fce610262 0xae32e866107ba) (w 0xd74096801f1c61 0x4b4006802d9c2e 0x37743d5400d802a 0x541ae40318886)))))))) (q (q (q (q (q (q (q (w 0x14a418c8b8480af 0xea41d78167122e 0x740048cc3026e 0x4b40aa8477002e) (w 0x2d7c02840619cc2 0x119c1f985cd02fa 0x2c09681550b6a 0x5423b8e1700c2)) (q (w 0x36007812d001a 0x101c21d82730925 0x3cc12283cd0556 0xc1c03582c91a42) (w 0xb4028c00b025a 0x54007812d0ae6 0x144024402d801a 0x3c01685730032))) (q (q (w 0x82006c00d002a 0x347b1807f0162 0x8602b800f025a 0x37a422183871969) (w 0x1cc649825f0f42 0x1d4c3bc83cf1ef2 0x67414880f30e1e 0x38ac730800909ce)) (q (w 0x38c40968131003e 0x2c01080171c2e 0x4b40068f63002a 0x546c88057001e) (w 0x542b980868043 0xb6096800d0042 0x25a43a284e70321 0x1b1c0fb8dad04c2)))) (q (q (q (w 0x2d4c67b8103149a 0x274c008843e80a3 0x11437f83ad1986 0xa440398bab1422) (w 0x3984004805109ce 0x4b4098801f1c56 0xb400b8e171c62 0x8402b8f63002a)) (q (w 0x3644007812d001a 0x27a004c133002a 0x384004400d810a 0x3e05e81308013) (w 0x2c5a008c35f1269 0x197421d82eb00e6 0x5614883d50a3e 0x7e45b8f131301))) (q (q (w 0x99c3fb887511e1 0x27a00fc01f1e02 0x33f445b81b708fa 0x39c46040218262) (w 0x542016c8b71192 0x2aea028c4e11c66 0x1345ba40578456 0x4c436189f3009b)) (q (w 0x7fa030c0ed095e 0x223c14182671ac6 0x222444b8893110a 0x275c7a140679102) (w 0x1a9c026406f8a72 0x4c437386eb0d46 0x3a026c0ed095e 0x1dac3a58dc71416))))) (q (q (q (q (w 0x12bc09880ed00a6 0x1d617a8dac801f 0x1b203dca4d138a 0xee413e8ebb0a92) (w 0x16600480590172 0x9f2036c8c3024e 0x2405c83b9006e 0x230c03681270b6a)) (q (w 0x3f40f68034806f 0x127c1fb801480db 0x144460483ad002b 0x3b40b489eb0286) (w 0xa4423e80170042 0x10c40e081570872 0x74c2b980090772 0x49c46281311182))) (q (q (w 0x144413b40219186 0x2403c81c10462 0x84093807d82ea 0x5a010c5731186) (w 0x1fe06c80ed068a 0x8645d80370041 0x2dc4006c00d0261 0x2401483070006)) (q (w 0xbb402b402980b2 0x33dc4e58e1d0366 0x2142248dc70352 0x3b400f8b7109be) (w 0x3ad413380010522 0x110c6ee87ba803f 0x1ffc525806f007e 0x1e0c2664037927a)))) (q (q (q (w 0xbb411585d7007f 0x33dc4e58e1d01be 0x92202bc26701da 0xbb42f289d30d42) (w 0x2a7c3cc871305e2 0x3a2037c0ed0706 0x1a842d282490eae 0x2c0417582f10cbe)) (q (w 0xf7403783470696 0x110c232827d02e6 0x1dc3d08b390f86 0x2174403805700e6) (w 0xf3c01b86671252 0x99c00f800b01e6 0x240008eb50522 0x16409885870c92))) (q (q (w 0x330c014801701da 0x2b5413e401f80b2 0xea41d78137170a 0x7600e80010012) (w 0x24c0ac401f803e 0x1f0a014c0851302 0x15c039807701a6 0x2449e892910ba)) (q (w 0x3ad409885870c92 0xde000829100b2 0x37c1a6867b007d 0x1eea01fc2671396) (w 0xfc039807701a6 0xdc333884d1232 0x2c04176802916e2 0x475a829104ce)))))) (q (q (q (q (q (w 0x4c42c386490012 0x1fc02c8cc300b2 0x7c036801701fa 0xbac731401f803a) (w 0x25c13e8423107e 0x10c414880090262 0xf0c00a40298ae6 0x27ac07985111812)) (q (w 0xee4004800b02d2 0x10e403f80170052 0xee421881c102ae 0x10642ad40158ae6) (w 0xc1c4f1809d02b6 0x69400c80090616 0x2dd409281808053 0x2bac1c982190cce))) (q (q (w 0x3444cf80550d4e 0x13437f818d0e16 0xb6c3c1808100c2 0x5c0768053138a) (w 0xef417882ed0052 0x3ad414881d304ce 0x15cc25780010022 0xde00f80150262)) (q (w 0xffc0258a3b16e1 0xff41ef8ad5075a 0x4c40048503060e 0x60201fc5730032) (w 0x15457582190cce 0x63438580d1133e 0xbc41768061009a 0x99c1de89c50f06)))) (q (q (q (w 0x3ad414881d300a6 0x4c425780010022 0x1fc01f801700ab 0x5401b814901fa) (w 0x109c5044015803e 0xa40a38ad50342 0xc2c281830707fa 0xa62b980190012)) (q (w 0x124008800f16e1 0x5403e8029002e 0x8400f85730032 0x7402c8e30802b) (w 0xec60981a2803b 0x23d41e18047020a 0x5a401181770a22 0x51405f88850016))) (q (q (w 0x10c40e08157011a 0x2409886671132 0x6444888891102 0x11d200fc8930ae6) (w 0x38c4010c1150a9a 0x170424f401f803e 0x240e082770a22 0x742b9801f1c62)) (q (w 0x1646c84015802a 0x3346c8401d802a 0xef200ec015003a 0x5a428888f505d6) (w 0x514011870901ae 0x1c401081570522 0x23c21881c10016 0x15cc0ba88130012))))) (q (q (q (q (w 0x2094098882103a6 0x1e42b3401f9b22 0x203c00e801f1b22 0x2c45b4015802a) (w 0x1941838293001a 0x22c3d7401d8012 0x2dd44c982c108ae 0xeec7e5401f81da)) (q (w 0xd5c117872b0ea2 0x14a43fa83d90a5e 0x138441c8a2905de 0x7840de40218246) (w 0xebc6298ccd0b36 0x48c4f580210566 0x20ec00983cf003e 0x138478088b70016))) (q (q (w 0x69400e801701da 0x232409885870002 0x239200ec8bb118a 0x3458080f30016) (w 0xc1c13380d901f6 0x24098800300ca 0x21402b401f8522 0xbd4472892510b2)) (q (w 0xa441338b0114ee 0x722010c0ed0002 0x161c01088eb0142 0x8e2010c0ed0262) (w 0x1bc36484df14ba 0x48c4028b751326 0xf242a282b302f2 0x1f04221842508ca)))) (q (q (q (w 0x1cc03b87a11672 0x249442c805704ce 0xbb417a80a1079e 0x26405a8a7705e2) (w 0x5c07680210016 0x6940988587003e 0x5a010c0010522 0x2c0406c80ed00ca)) (q (w 0x844868a1f04ce 0x7409880010522 0x6ec048401d802a 0x224c133888b0506) (w 0xe1c4d480308043 0xf1c7a2823c8053 0x1e841008443004a 0x2bac0398b030682))) (q (q (w 0x1d544b180df14ba 0x69405a80290eb6 0x2c44982671116 0x225c00380170042) (w 0x22040038a1b0262 0x7600e80151112 0xd74000801f1985 0x861338b00803f)) (q (w 0x475a82f50522 0x5c07680259c56 0x38c4098835d003e 0xbba00ec015003a) (w 0x4dc09d8241014e 0x4bc2d0401f860e 0xeb40908d7a8053 0xb6c0e685a10b3a))))))) (q (q (q (q (q (q (w 0x1b1c36486a313b6 0x4e2018c2911b8e 0x23947cd403787f6 0xc540f78c80807f) (w 0xc401b803f05ee 0x1fc5ef85b9002e 0x4dc09d8281003e 0x4c400081930522)) (q (w 0x9bc1f4403f80f2 0x20c1d2803303d2 0xfa00fc307003e 0xed2019c01d002a) (w 0xdc1fd83e31ce6 0x112c7668386807f 0x1261418885008f 0xc5417b85b70051))) (q (q (w 0x1eac1328049005e 0x4dc09d8bdf007e 0x224409880010326 0x220400e8007002e) (w 0xcc00a88971112 0x3dc2138030803b 0x3ec05789e316e2 0x4c4032808701b2)) (q (w 0xa60d280010012 0xe1a018c0cf1c55 0x1d4c1d68b7114d2 0x6745088073010a) (w 0x3b4270803119ee 0x330c1488029002e 0x540988e2b0002 0x7600e8e31003a)))) (q (q (q (w 0x36403f810701e1 0xc1c09880690053 0x2b6c41d40338522 0xcc45b800b0526) (w 0x2409888c103a6 0x366c1de4033860e 0x36098800d11ca 0x2140348075162d)) (q (w 0x12633f860e807f 0x97c2d283fb006a 0x2c044fa8ce90246 0x366c4778b17167e) (w 0xfb4098803f11ca 0xb2414884390c52 0xfb418380290ae6 0x25b2014c5730592))) (q (q (w 0x344ae8911143e 0x18a418380290006 0xb2401982910872 0x542b983ed00d6) (w 0x3ca001c01d0262 0xb24001800b041a 0x742b98009060e 0x1a9c1ab8b748007)) (q (w 0x104437f821d053a 0xb6c00984990762 0x33c4262822f070e 0x1d2c3ad82911076) (w 0x14c00081a50016 0x230401684e103a6 0x20e445e88bb1192 0x3607684af0262))))) (q (q (q (q (w 0x9a014c297021d 0x23bc470805309c2 0xa4401f88e71b36 0x3b425781310002) (w 0x60409280fe804f 0x141298b7515d6 0x27cc02686a70e16 0x1ec17882ed0dfe)) (q (w 0x36b413383bd05b6 0x24cc42c893b1282 0xa440768131124a 0x95c1c640058002) (w 0x99c3a489d319e2 0x2cf458086ff0246 0x1417a84e11756 0xa4407686730262))) (q (q (w 0x97c03d40058002 0xf0c0b1860d063a 0xa0418a838f0b8a 0x4c002807902a6) (w 0x15cc000819301e6 0x1600580ed0262 0xef415981631219 0x48c14880f313d6)) (q (w 0x37247b880010f6e 0x2c0028cd5143e 0x5c076800d004e 0x5400e81310006) (w 0x1d4c14b40038ce6 0x5c0b081b517e6 0x1c2c0d381d4800b 0x1fc436182610806)))) (q (q (q (w 0x3f40b6896710ae 0x3922006c88b0246 0xbbc296806300ba 0x341f180279a2a) (w 0x974221844b0f56 0x2204004800508fa 0xecc1418a1b1122 0x221407380e500ce)) (q (w 0x223c00a88971112 0x1c00b8131003a 0x414881930006 0x98402d81d4801b) (w 0x1ccc06f816d0866 0x5840da874b0d8e 0x462016c0170766 0xce42b89b90806))) (q (q (w 0xf8c0198123004d 0x974221844b0f56 0xbf407f802d08fa 0x20c400481d1001a) (w 0xa0c44888811116 0x39407583b300ce 0x225c444888501ce 0x4c400e888f002a)) (q (w 0x64c0018007002e 0xe42006c0010522 0xfec3078fdd0cfe 0x1eac23e85a507c6) (w 0x22044ce800512d6 0xecc50d88971112 0x19c0a9888f110a 0xc0038017002a)))))) (q (q (q (q (q (w 0x64c00e85730262 0x1600680010522 0x1cdc2c985d90865 0x96437386eb1592) (w 0x1418082fd01fe 0x2244440888b001a 0x39407583b30506 0x225c444888501ce)) (q (w 0x4c400e888f002a 0x160018007002e 0x48c1e189eb0565 0x11f40118b090076) (w 0x8e41782ee801b 0x1b1c4b4846f0dd9 0x110c011812302d6 0x8e2d38131009e))) (q (q (w 0x6fc054818b1519 0x4c405b80390406 0x8a013c0090082 0xf5401e400d801a) (w 0xe42016c1c30047 0xb842038173078e 0x36401d83c3005a 0x304c0208027001a)) (q (w 0x13c3d484430f56 0x15cc00481310b4e 0x5c44788971112 0x3cc0d280071436) (w 0x68a006c00b0002 0x8bc297802302f2 0x58c3d582c50eb6 0x224c0a98315071e)))) (q (q (q (w 0x40d280f3001a 0x20c4098801d0ae6 0x225c44488811116 0xc0038017002a) (w 0x6e2001c0050016 0x33dc47887c3075a 0x39c0288dc91422 0xc401284e10522)) (q (w 0x38ac0008cc30022 0x38c4098835d01da 0x15cc0018087002e 0x82001c015003a) (w 0x7c032882501b2 0x11a002c80f0262 0xdc3d38ce904ca 0x340c09b813b17be))) (q (q (w 0x205c0ae882500f2 0x1682003c4e10262 0x1c3c0e6896901b6 0x6a006c9a1077a) (w 0xbc68185b708c6 0xf3c006882500f2 0x5c003800b0e12 0xa444078131000a)) (q (w 0x2742d28048800b 0x18a406c80fb13ea 0x24183843901e2 0x1384014400782a6) (w 0x54c1fd8007002e 0xd0441289d30f4e 0xef437f825f04ca 0x74c4d98901054e))))) (q (q (q (q (w 0xa4400285731042 0x4c40008193034a 0x2244098823101e 0xc40d8d911052) (w 0x75a001c12d002a 0x69400080058a82 0x105c2b640078006 0xac1ea853f0a4e)) (q (w 0xb3458082eb1bce 0x5c14080ed094e 0x143c0218b350332 0x3614880090262) (w 0x17c16980f713c5 0x292a00ac1a50012 0x37240c78fd50cce 0x5400b80ed16ae))) (q (q (w 0x44c098800d0062 0xa440c980030012 0x1c1ae8e310002 0x278c07b811a801b) (w 0x241f3830b0096 0x562b98019034a 0xd1c092801301fd 0x5ac0d7813d0202)) (q (w 0x15416689e3133e 0x1ba4353870b1d6a 0x27cc055800b031a 0x2dc43c186fd0dfe) (w 0x3b4007805305b6 0x12bc0cc8015002e 0xa440d280030012 0x440e9835d0002)))) (q (q (w 0x4c40038e31001a 0x1cc0228b708013 0x3ad407681b1007e 0xc404383bd002e) (w 0x440e980091c56 0x38c41ae800d0ae6 0xa440018131000e 0x146c840078002)) (w 0xc00081a5000e 0x708133025a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h61 h80 h95 h97 h109 h117 h123 h125
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568070 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3957,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z986 18),Z1855,Z2897⟩,⟨⟨Z317,Z4035,Z317,Z317⟩,Z1224,Z2080,Z3221⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1412,Z2258,Z3579⟩,⟨(R u80 Z809 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3831⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3975,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z377 u16 16),Z4054,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1280,(R u34 Z2132 34),Z3328⟩,⟨⟨Z615,Z4147,Z615,Z615⟩,Z1442,(R u109 Z2309 109),Z3639⟩,⟨(R u80 Z826 80),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨Z172,Z3995,Z172,Z172⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z3013⟩,⟨⟨(R u65 Z441 65),Z4073,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨⟨(R u109 Z660 109),Z4163,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1500,(R u109 Z2358 109),Z3706⟩,⟨(R u82 Z907 82),Z1778,Z2690,Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4017,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1184,Z2042,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z522,Z4105,Z522,Z522⟩,(R u95 Z1372 95),Z2229,Z3506⟩,⟨(R u80 Z713 80),Z1546,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3774⟩,⟨Z953,(R u34 Z1810 34),Z2753,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1007 82),(R u109 Z1887 109),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z332,Z4041,Z332,Z332⟩,Z1228,(R u109 Z2096 109),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z559,Z4135,Z559,Z559⟩,Z1424,Z2265,Z3613⟩,⟨(R u80 Z813 80),(R u95 Z1634 95),Z2597,Z3849⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3979,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,Z1958,Z2965⟩,⟨⟨Z402,Z4059,Z402,Z402⟩,(R u18 Z1290 18),(R u98 Z2145 98),Z3339⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,Z1447,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3649⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2653,Z3900⟩⟩,⟨⟨⟨Z184,Z4004,Z184,Z184⟩,(R u82 Z1120 82),Z2019,Z3071⟩,⟨⟨(R u65 Z449 65),Z4077,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1331 82),Z2198,Z3464⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,Z1513,(R u109 Z2363 109),Z3722⟩,⟨(R u82 Z914 82),Z1782,Z2694,Z3920⟩⟩,⟨⟨⟨Z247,Z4022,Z247,Z247⟩,Z1192,Z2046,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z529,(R Z4109 u117 117),Z529,Z529⟩,(R Z1391 u123 123),Z2235,Z3540⟩,⟨Z735,(R u127 (R u95 Z1586 95) 127),(R u80 Z2474 80),Z3791⟩,⟨Z964,(R u34 Z1814 34),Z2793,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3965,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1011 82),(R u34 Z1916 34),Z2912⟩,⟨⟨Z341,(R Z4045 u117 117),Z341,Z341⟩,Z1235,Z2106,Z3317⟩,⟨⟨Z564,Z4139,Z564,Z564⟩,Z1429,Z2269,Z3617⟩,⟨(R u80 Z817 80),(R u80 Z1649 80),(R (R Z2619 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),(R (R Z1983 u47 47) u55 55),Z2992⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3359⟩,⟨⟨(R u109 Z648 109),Z4155,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u61 Z1466 61),Z2341,Z3680⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,Z2670,Z3904⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4009,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1135,Z2026,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,Z1349,(R Z2218 u111 111),Z3489⟩,⟨Z679,Z1525,Z2368,Z3758⟩,⟨Z924,Z1792,Z2699,Z3924⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4027,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1200,Z2053,(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z541,Z4113,Z541,Z541⟩,Z1399,Z2242,Z3559⟩,⟨(R u95 (R u80 Z753 80) 95),(R u127 (R u95 Z1594 95) 127),Z2513,Z3800⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),(R Z2802 u117 117),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3970,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R u98 Z1936 98),Z2947⟩,⟨⟨Z345,Z4049,Z345,Z345⟩,Z1268,(R u34 Z2122 34),Z3323⟩,⟨⟨(R Z590 u16 16),(R Z4143 u117 117),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1438,Z2273,Z3632⟩,⟨(R u80 Z821 80),(R u34 (R u1 Z1669 1) 34),Z2636,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨⟨(R u1 Z424 1),Z4068,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1308 18),(R u98 Z2163 98),Z3434⟩,⟨⟨Z656,(R Z4159 u117 117),Z656,Z656⟩,(R u95 Z1476 95),Z2345,Z3688⟩,⟨(R u82 Z901 82),Z1768,Z2680,Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),Z2034,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3496⟩,⟨(R u80 Z698 80),Z1536,Z2374,Z3763⟩,⟨Z940,Z1799,(R u61 Z2717 61),Z3929⟩⟩,⟨⟨⟨Z309,Z4031,Z309,Z309⟩,Z1214,Z2057,(R u61 Z3185 61)⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,Z1404,Z2254,Z3572⟩,⟨(R u80 Z805 80),(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u18 Z982 18),(R u98 Z1838 98),(R (R Z2880 u55 55) u64 64),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3958,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),Z1868,Z2898⟩,⟨⟨Z318,Z4036,Z318,Z318⟩,Z1225,(R Z2089 u45 45),Z3222⟩,⟨⟨Z556,Z4123,Z556,Z556⟩,Z1413,Z2259,Z3587⟩,⟨(R u80 Z810 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1071 u117 117),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z378 u16 16),Z4056,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1282,(R u34 Z2134 34),Z3333⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1443,(R u109 Z2311 109),Z3641⟩,⟨(R u80 Z827 80),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3895⟩⟩,⟨⟨⟨Z174,Z3996,Z174,Z174⟩,(R u82 Z1113 82),Z2011,Z3015⟩,⟨⟨(R u65 Z443 65),(R Z4074 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),(R (R Z2193 u47 47) u59 59),Z3460⟩,⟨⟨(R u109 Z663 109),Z4164,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1503,(R u109 Z2359 109),Z3716⟩,⟨(R u82 Z909 82),Z1779,Z2691,Z3917⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4018,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1187,Z2043,(R Z3123 u128 128)⟩,⟨⟨Z524,Z4106,Z524,Z524⟩,(R u95 Z1378 95),Z2230,Z3517⟩,⟨Z716,Z1547,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3784⟩,⟨Z961,(R u34 Z1811 34),Z2755,(R Z3935 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3962,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u109 Z1893 109),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,Z1229,(R u109 Z2097 109),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z560,(R Z4136 u117 117),Z560,Z560⟩,Z1426,Z2266,Z3614⟩,⟨(R u80 Z814 80),(R u95 Z1637 95),Z2604,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),Z1965,Z2969⟩,⟨⟨Z406,(R Z4060 u117 117),Z406,Z406⟩,(R u18 Z1293 18),(R u98 Z2148 98),Z3341⟩,⟨⟨Z630,Z4152,Z630,Z630⟩,(R u61 Z1454 61),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3651⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2656,Z3901⟩⟩,⟨⟨⟨Z185,Z4006,Z185,Z185⟩,(R u82 Z1121 82),Z2020,Z3091⟩,⟨⟨(R u65 Z450 65),Z4078,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1332 82),Z2200,Z3465⟩,⟨Z676,Z1514,(R u109 Z2364 109),Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),Z1789,Z2695,Z3921⟩⟩,⟨⟨⟨Z262,Z4023,Z262,Z262⟩,Z1196,Z2047,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z530,Z4110,Z530,Z530⟩,Z1394,Z2236,Z3542⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),(R u80 Z2476 80),Z3792⟩,⟨Z965,(R u34 Z1815 34),Z2794,Z3939⟩⟩⟩,⟨⟨⟨⟨Z88,Z3966,Z88,Z88⟩,(R u82 Z1012 82),(R u34 Z1918 34),(R u61 Z2918 61)⟩,⟨⟨Z342,Z4046,Z342,Z342⟩,Z1260,(R u109 Z2109 109),Z3318⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,Z1430,Z2270,Z3618⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1088 18),(R (R Z1984 u47 47) u55 55),Z2994⟩,⟨⟨(R u1 Z420 1),Z4064,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3395⟩,⟨⟨(R u109 Z651 109),Z4156,(R u109 Z651 109),(R u109 Z651 109)⟩,(R u61 Z1467 61),Z2342,Z3683⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2671,Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4010,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1151 u31 31) u55 55),Z2028,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,Z1355,(R (R Z2219 u111 111) u123 123),Z3491⟩,⟨Z690,Z1530,Z2369,Z3760⟩,⟨Z935,(R Z1794 u97 97),(R u61 Z2705 61),Z3925⟩⟩,⟨⟨⟨Z300,Z4028,Z300,Z300⟩,Z1202,Z2054,Z3177⟩,⟨⟨Z542,Z4115,Z542,Z542⟩,Z1400,Z2250,Z3560⟩,⟨(R u95 (R u80 Z756 80) 95),(R u127 (R u95 Z1595 95) 127),(R (R Z2537 u97 97) u117 117),Z3801⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),(R Z2804 u117 117),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3972,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u98 Z1937 98),Z2948⟩,⟨⟨Z346,Z4050,Z346,Z346⟩,Z1271,(R u34 Z2125 34),Z3324⟩,⟨⟨(R u80 Z597 80),(R Z4144 u117 117),(R u80 Z597 80),(R u80 Z597 80)⟩,Z1439,Z2274,Z3633⟩,⟨(R u80 Z822 80),(R u34 Z1720 34),(R (R Z2641 u119 119) u123 123),Z3870⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,(R u18 Z1095 18),(R Z2006 u111 111),Z3003⟩,⟨⟨(R u1 Z426 1),Z4070,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1311,Z2166,Z3437⟩,⟨⟨(R u109 Z657 109),(R Z4160 u117 117),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1479,(R Z2354 u45 45),Z3690⟩,⟨(R u82 Z902 82),Z1769,Z2681,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4014,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u95 Z1160 95),Z2039,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z513,Z4099,Z513,Z513⟩,(R (R Z1367 u31 31) u59 59),Z2224,Z3498⟩,⟨(R u80 Z700 80),Z1539,Z2381,Z3764⟩,⟨Z950,(R u34 Z1800 34),(R u61 Z2718 61),Z3931⟩⟩,⟨⟨⟨Z310,Z4032,Z310,Z310⟩,Z1218,Z2059,(R u61 Z3186 61)⟩,⟨⟨Z547,(R Z4119 u117 117),Z547,Z547⟩,Z1406,Z2255,Z3575⟩,⟨(R u80 Z806 80),(R u95 Z1600 95),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),(R (R Z2881 u55 55) u64 64),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3959,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R Z1877 u45 45),Z2901⟩,⟨⟨Z320,Z4038,Z320,Z320⟩,Z1226,(R u109 Z2091 109),Z3223⟩,⟨⟨Z557,Z4133,Z557,Z557⟩,Z1420,Z2261,Z3601⟩,⟨(R u80 Z811 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3847⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3977,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1072 u117 117),(R u98 Z1949 98),(R Z2963 u125 125)⟩,⟨⟨(R u80 Z387 80),Z4057,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1285,(R u34 Z2135 34),Z3335⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,Z1445,(R u109 Z2320 109),Z3642⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2647,Z3896⟩⟩,⟨⟨⟨Z175,Z3999,Z175,Z175⟩,(R u82 Z1114 82),Z2013,Z3016⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),(R (R Z2195 u47 47) u59 59),Z3462⟩,⟨⟨(R u109 Z664 109),Z4165,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1504,(R u109 Z2361 109),Z3719⟩,⟨(R u82 Z910 82),Z1780,Z2692,Z3918⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4019,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1190,Z2044,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z525,Z4107,Z525,Z525⟩,(R u95 Z1379 95),Z2231,Z3536⟩,⟨Z722,Z1552,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3787⟩,⟨Z962,(R u34 Z1812 34),Z2757,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3963,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R (R Z1901 u97 97) u117 117),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z335,Z4043,Z335,Z335⟩,Z1232,(R u109 Z2102 109),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z561,Z4137,Z561,Z561⟩,Z1427,Z2267,Z3615⟩,⟨(R u80 Z815 80),(R u95 (R u80 Z1640 80) 95),(R (R Z2615 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1082 18),(R (R Z1979 u47 47) u55 55),Z2981⟩,⟨⟨(R u1 Z411 1),Z4061,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1297 18),(R u98 Z2151 98),Z3351⟩,⟨⟨Z632,(R Z4153 u117 117),Z632,Z632⟩,(R u61 Z1456 61),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3661⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2664,Z3902⟩⟩,⟨⟨⟨Z187,(R Z4007 u117 117),Z187,Z187⟩,Z1126,Z2021,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4079,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1334 82),Z2211,Z3467⟩,⟨Z677,Z1515,(R u109 Z2365 109),Z3745⟩,⟨Z917,Z1790,Z2696,Z3922⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4025,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1197,Z2051,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z531,Z4111,Z531,Z531⟩,Z1395,Z2240,Z3543⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R (R Z2482 u111 111) u128 128),Z3794⟩,⟨Z966,(R u98 Z1826 98),Z2795,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3967,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1021,(R u34 Z1922 34),(R u61 Z2919 61)⟩,⟨⟨Z343,Z4047,Z343,Z343⟩,Z1265,(R Z2114 u97 97),Z3319⟩,⟨⟨Z574,Z4141,Z574,Z574⟩,Z1433,Z2271,Z3619⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1666 1) 34),Z2623,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z1988,Z2995⟩,⟨⟨(R u1 Z421 1),Z4065,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1305 18),(R u98 Z2160 98),Z3397⟩,⟨⟨(R u109 Z653 109),Z4157,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u95 Z1474 95),Z2343,Z3684⟩,⟨(R u18 Z887 18),Z1764,Z2678,Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4011,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1153 u31 31) u55 55),Z2029,Z3111⟩,⟨⟨(R Z509 u66 66),(R Z4093 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨(R Z694 u16 16),Z1533,Z2370,Z3761⟩,⟨Z936,(R Z1795 u97 97),(R u61 Z2708 61),Z3926⟩⟩,⟨⟨⟨Z305,(R Z4029 u117 117),Z305,Z305⟩,Z1211,Z2055,(R u61 Z3183 61)⟩,⟨⟨Z543,Z4116,Z543,Z543⟩,Z1401,Z2252,Z3561⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1597 95) 127),(R (R Z2539 u97 97) u117 117),Z3809⟩,⟨(R u18 Z973 18),(R u98 Z1836 98),Z2859,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3973,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R u98 Z1938 98),Z2958⟩,⟨⟨Z347,Z4051,Z347,Z347⟩,Z1274,(R u34 Z2128 34),Z3325⟩,⟨⟨(R u80 Z598 80),Z4145,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1440,Z2275,Z3635⟩,⟨(R u80 Z823 80),(R u34 Z1723 34),(R (R Z2642 u119 119) u123 123),Z3872⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,(R u82 Z1103 82),(R (R Z2008 u111 111) u119 119),Z3004⟩,⟨⟨(R u65 Z437 65),Z4071,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2170,Z3439⟩,⟨⟨Z658,(R Z4161 u117 117),Z658,Z658⟩,(R u95 Z1485 95),(R u109 Z2356 109),Z3697⟩,⟨(R u82 Z903 82),Z1770,Z2682,Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4015,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1178 u119 119),Z2040,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z518,Z4101,Z518,Z518⟩,(R u95 Z1368 95),Z2226,Z3500⟩,⟨(R u80 Z709 80),Z1541,Z2435,Z3771⟩,⟨Z951,(R u34 Z1802 34),(R u61 Z2720 61),Z3932⟩⟩,⟨⟨⟨Z314,Z4033,Z314,Z314⟩,Z1222,Z2064,(R u61 Z3187 61)⟩,⟨⟨Z548,Z4120,Z548,Z548⟩,Z1407,Z2256,Z3577⟩,⟨(R u80 Z807 80),Z1606,(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u18 Z984 18),Z1850,(R (R Z2883 u55 55) u64 64),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),(R u109 Z1880 109),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z330,Z4039,Z330,Z330⟩,Z1227,Z2093,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z558,Z4134,Z558,Z558⟩,Z1423,Z2262,Z3602⟩,⟨(R u80 Z812 80),(R u95 Z1633 95),Z2594,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1075 u117 117),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u80 Z396 80),Z4058,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1288,(R u34 Z2137 34),Z3337⟩,⟨⟨Z620,Z4150,Z620,Z620⟩,Z1446,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3644⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2652,Z3897⟩⟩,⟨⟨⟨Z176,Z4000,Z176,Z176⟩,(R u82 Z1115 82),Z2016,Z3017⟩,⟨⟨(R u65 Z447 65),Z4076,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),(R (R Z2196 u47 47) u59 59),Z3463⟩,⟨⟨Z665,Z4166,Z665,Z665⟩,Z1512,(R u109 Z2362 109),Z3721⟩,⟨(R u82 Z912 82),Z1781,Z2693,Z3919⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1191,Z2045,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z528,Z4108,Z528,Z528⟩,(R u95 Z1384 95),Z2233,Z3539⟩,⟨Z724,(R u127 (R u95 Z1583 95) 127),(R (R Z2461 u16 16) u64 64),Z3789⟩,⟨Z963,(R u34 Z1813 34),Z2778,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1010 82),Z1905,(R Z2911 u128 128)⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,Z1233,(R u109 Z2103 109),(R Z3228 u125 125)⟩,⟨⟨Z563,Z4138,Z563,Z563⟩,Z1428,Z2268,Z3616⟩,⟨(R u80 Z816 80),(R u80 Z1644 80),(R (R Z2616 u55 55) u59 59),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3982,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),(R (R Z1982 u47 47) u55 55),Z2990⟩,⟨⟨(R u1 Z414 1),Z4062,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1299 18),(R u98 Z2152 98),Z3357⟩,⟨⟨(R Z643 u45 45),Z4154,(R Z643 u45 45),(R Z643 u45 45)⟩,(R u61 Z1457 61),Z2329,Z3670⟩,⟨(R u82 (R u65 Z862 65) 82),Z1751,Z2665,Z3903⟩⟩,⟨⟨⟨Z194,(R Z4008 u117 117),Z194,Z194⟩,Z1129,Z2025,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z471,Z4081,Z471,Z471⟩,Z1341,(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨Z678,Z1516,Z2367,Z3756⟩,⟨Z922,Z1791,Z2697,Z3923⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4026,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1199,Z2052,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z532,Z4112,Z532,Z532⟩,Z1398,Z2241,Z3553⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),Z2488,Z3799⟩,⟨Z970,(R u98 Z1827 98),Z2799,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3969,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1023,(R u98 Z1932 98),Z2946⟩,⟨⟨Z344,Z4048,Z344,Z344⟩,Z1267,Z2117,Z3321⟩,⟨⟨(R Z588 u16 16),Z4142,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1436,Z2272,Z3620⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1668 1) 34),Z2624,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1093 18),Z1997,Z2997⟩,⟨⟨(R u1 Z423 1),Z4067,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3399⟩,⟨⟨(R u109 Z654 109),(R Z4158 u117 117),(R u109 Z654 109),(R u109 Z654 109)⟩,(R u95 Z1475 95),Z2344,Z3686⟩,⟨(R u18 (R Z900 u2 2) 18),Z1766,Z2679,Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4012,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),Z2031,Z3112⟩,⟨⟨(R Z510 u66 66),Z4095,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨(R Z695 u16 16),Z1535,Z2371,Z3762⟩,⟨Z938,(R Z1796 u97 97),(R u61 Z2709 61),Z3928⟩⟩,⟨⟨⟨Z308,Z4030,Z308,Z308⟩,Z1212,Z2056,(R u61 Z3184 61)⟩,⟨⟨Z545,Z4117,Z545,Z545⟩,Z1403,Z2253,Z3566⟩,⟨(R u80 Z804 80),(R u127 (R u95 Z1598 95) 127),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),Z2878,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3974,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z353,Z4053,Z353,Z353⟩,Z1277,(R u34 Z2131 34),Z3327⟩,⟨⟨(R u80 Z610 80),Z4146,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1441,(R u109 Z2307 109),Z3637⟩,⟨(R u80 Z824 80),(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3875⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3994,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1107 82),(R (R Z2009 u111 111) u119 119),Z3010⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),Z2179,Z3445⟩,⟨⟨(R u109 Z659 109),Z4162,(R u109 Z659 109),(R u109 Z659 109)⟩,(R Z1498 u125 125),(R u109 Z2357 109),Z3703⟩,⟨(R u82 Z906 82),Z1777,Z2683,Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4016,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,Z2041,(R Z3121 u123 123)⟩,⟨⟨Z519,Z4103,Z519,Z519⟩,Z1370,Z2228,Z3505⟩,⟨(R u80 Z710 80),Z1545,(R (R Z2456 u47 47) u64 64),Z3773⟩,⟨Z952,(R u34 Z1803 34),(R Z2723 u55 55),Z3933⟩⟩,⟨⟨⟨Z315,Z4034,Z315,Z315⟩,Z1223,Z2067,Z3220⟩,⟨⟨Z551,Z4121,Z551,Z551⟩,Z1411,Z2257,Z3578⟩,⟨(R u80 Z808 80),Z1617,(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨(R u18 Z985 18),Z1852,(R (R Z2884 u55 55) u64 64),(R Z3956 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
